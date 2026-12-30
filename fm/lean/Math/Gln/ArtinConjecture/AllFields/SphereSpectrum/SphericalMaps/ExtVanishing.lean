import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCalculus
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FamilyDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J] {T T' X Y : Cx p J} {e e' n : ℤ}

def Cx.Split (T : Cx p J) : Prop := ∃ (R : T.Res) (s : ∀ j, T.M j → R.P.M j), IsMap (𝟭 J) T R.P 0 s ∧ ∀ j x, R.ε j (s j x) = x

theorem Cx.split_of_choice (h : ∀ (X : Cx p J) (S : ∀ j, AddSubgroup (T.M j × X.M j)),
    (∀ i j (φ : i ⟶ j) y x, (y, x) ∈ S i → (T.map φ y, X.map φ x) ∈ S j) → (∀ j y, ∃ x, (y, x) ∈ S j) →
    ∃ H : ∀ j, T.M j →ₗ[ZMod p] X.M j, (∀ i j (φ : i ⟶ j) y, H j (T.map φ y) = X.map φ (H i y)) ∧ ∀ j y, (y, H j y) ∈ S j) : T.Split := by
  obtain ⟨R, hR⟩ := FreeDiagramCells.exists_res T
  let ε j : R.P.M j →ₗ[ZMod p] T.M j := R.isMap.lm j
  have εn i j (φ : i ⟶ j) x : ε j (R.P.map φ x) = T.map φ (ε i x) := R.isMap.nat φ x
  let Ok (n : ℤ) (H : ∀ j, T.M j →ₗ[ZMod p] R.P.M j) := (∀ i j (φ : i ⟶ j) y, H j (T.map φ y) = R.P.map φ (H i y)) ∧
    ∀ j y, H j y ∈ DifferentialGrading.X n ∧ d (H j (d y)) = 0 ∧ ε j (H j y) = (T.isDG j).part n y
  have step n H (ok : Ok (n - 1) H) : ∃ H', Ok n H' ∧ ∀ j y, d (H' j y) = H j (d y) := by
    obtain ⟨H', a, b⟩ := h R.P (fun j => .ofSub {z | z.2 ∈ DifferentialGrading.X n ∧ d z.2 = H j (d z.1) ∧ ε j z.2 = (T.isDG j).part n z.1} ⟨0, by simp⟩
      fun _ a _ b => ⟨add_mem a.1 (neg_mem b.1), by simp [a.2, b.2]⟩)
      (fun i j φ y x (a : x ∈ _ ∧ d x = _ ∧ ε i x = _) => ⟨FreeDiagramCells.map_mem _ φ a.1, by
        simp [Cx.d_map, εn, a.2, ok.1, (T.isHom φ).deg.map_part (T.isDG i) (T.isDG j)]⟩)
      fun j y => hR j n _ ((T.isDG j).part_mem n y) _ (ok.2 j (d y)).1 (ok.2 j y).2.1 (by rw [IsDifferentialGraded.d_part]; exact (ok.2 j _).2.2)
    exact ⟨H', ⟨a, fun j y => ⟨(b j y).1, (b j _).2.1.trans (by simp [(T.isDG j).dd]), (b j y).2.2⟩⟩, fun j y => (b j y).2.1⟩
  choose! nx h₁ h₂ using step
  let H (n : ℕ) : ∀ j, T.M j →ₗ[ZMod p] R.P.M j := n.rec 0 fun n => nx n
  have neg j n (h : n < 0) (y : T.M j) (m : y ∈ DifferentialGrading.X n) : y = 0 := by rwa [(T.isDG j).neg n h] at m
  have ok (n : ℕ) : Ok (n - 1) (H n) := by
    induction n with
    | zero => exact ⟨by simp [H], fun j y => by simp [H, neg j (-1) (by simp) _ ((T.isDG j).part_mem _ y)]⟩
    | succ n ih => rw [Nat.cast_succ, add_sub_cancel_right]; exact h₁ _ _ ih
  choose s hs using fun j => (T.isDG j).exists_glue fun n => H (n + 1).toNat j
  have key j n y (m : y ∈ DifferentialGrading.X n) : s j y ∈ DifferentialGrading.X n ∧ d (s j y) = s j (d y) ∧ ε j (s j y) = y := by
    by_cases hn : n < 0; · simp [neg j n hn y m]
    lift n to ℕ using not_lt.1 hn
    rw [hs j n y m, hs j _ _ ((T.isDG j).d_mem m), sub_add_cancel]
    have := (h₁ _ _ (ok n)).2 j y
    exact ⟨this.1, h₂ _ _ (ok n) j y, this.2.2.trans ((T.isDG j).part_self m)⟩
  have all j : ∀ y, (d (s j y) = s j (d y) ∧ ε j (s j y) = y) ∧ ∀ k (φ : j ⟶ k), s k (T.map φ y) = R.P.map φ (s j y) :=
    (T.isDG j).induct (fun n y m => ⟨(key j n y m).2, fun k φ => by rw [hs j n y m, hs k n _ (FreeDiagramCells.map_mem _ φ m), (ok _).1]⟩)
      (by simp +contextual)
  exact ⟨R, fun j => s j, ⟨⟨fun j => map_add (s j), fun j n y m => FreeDiagramCells.mem_cast (key j n y m).1, fun φ y => (all _ y).2 _ φ⟩,
    fun j y => (all j y).1.1⟩, fun j y => (all j y).1.2⟩

theorem Cx.Free.split (h : T.Free) : T.Split := Cx.split_of_choice fun X S nat ex => by
  obtain ⟨B, o, x, h⟩ := h
  choose y hy using fun b => ex _ (x b)
  obtain ⟨H, h₁, h₂⟩ := FreeDiagramCells.extend h (FreeDiagramCells.dg X) y
  exact ⟨H, h₁, fun j => FreeDiagramCells.induct h (by rw [map_zero]; exact zero_mem _) (fun _ _ a b => by simpa using add_mem a b)
    fun b φ => by simpa [h₁, h₂] using nat _ _ φ _ _ (hy b)⟩

theorem FreeDiagramCells.linear_choice {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (ZMod p) M] [Module (ZMod p) N]
    (S : AddSubgroup (M × N)) (h : ∀ y, ∃ x, (y, x) ∈ S) : ∃ σ : M →ₗ[ZMod p] N, ∀ y, (y, σ y) ∈ S := by
  obtain ⟨g, hg⟩ := (LinearMap.fst _ M N ∘ₗ (AddSubgroup.toZModSubmodule p S).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun y => let ⟨x, m⟩ := h y; ⟨⟨_, m⟩, rfl⟩)
  refine ⟨.snd _ M N ∘ₗ Submodule.subtype _ ∘ₗ g, fun y => ?_⟩
  have : ((g y).1.1, (g y).1.2) ∈ S := (g y).2
  rwa [show (g y).1.1 = y from LinearMap.congr_fun hg y] at this

theorem Cx.split_of_subsingleton [Subsingleton J] (h : ∀ (j : J) (φ : j ⟶ j), φ = 𝟙 j) (T : Cx p J) : T.Split :=
  Cx.split_of_choice fun X S _ ex => by
    choose σ hσ using fun j => FreeDiagramCells.linear_choice (p := p) (S j) (ex j)
    refine ⟨σ, fun i j φ y => ?_, hσ⟩
    obtain rfl := Subsingleton.elim i j
    rw [h i φ, T.map_id, X.map_id]

theorem Fam.split {G V : Type} [Group G] {A : SingleObj G → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)]
    [∀ j, Module (ZMod p) (A j)] (F : Fam p V A) (r : V → G) (hr : ∀ i j (g : G) x, r (F.act (i := i) (j := j) g x) = g * r x) :
    F.cx.Split := Cx.split_of_choice fun X S nat ex => by
  obtain ⟨o, ρ, hρ⟩ : ∃ (o : SingleObj G) (ρ : ∀ j, List V → (o ⟶ j)), ∀ i j (φ : i ⟶ j) s, s ≠ [] → ρ j (s.map (F.act φ)) = ρ i s ≫ φ :=
    ⟨SingleObj.star G, fun _ s => (s.map r).headD 1, fun i j φ s h => by
      obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil h; exact hr i j φ x⟩
  obtain ⟨σ, hσ⟩ := FreeDiagramCells.linear_choice (p := p) (S o) (ex o)
  let η j s a := X.map (ρ j s) (σ (F.cx.map (inv (ρ j s)) (F.of j s a)))
  have co j : F.IsCo j (η j) := ⟨fun a => by simp only [η, (F.isCo_of j).nil, map_zero],
    fun s _ a ha b hb => by simp only [η, Fam.of_add ha hb, map_add], fun s _ a _ h => by simp only [η, Fam.of_null h, map_zero]⟩
  refine ⟨fun j => (F.sys j).desc (η j), fun i j φ => Fam.ext _ _ (by simp) (by simp) fun s n a m => ?_, fun j y => ?_⟩
  · show (F.sys j).desc (η j) (F.push φ _) = X.map φ ((F.sys i).desc (η i) _)
    rw [Fam.push_of φ m, (co i).desc_of m, (co j).desc_of (F.sub_act φ s n a m)]
    simp only [η, hρ i j φ s n, ← Fam.push_of φ m, X.map_comp]
    congr 3
    exact (F.cx.map_comp _ _ _).symm.trans (by simp)
  · induction y using Fam.ind with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ a b => simpa using add_mem a b
    | of s n a m =>
      have := nat _ _ (ρ j s) _ _ (hσ (F.cx.map (inv (ρ j s)) (F.of j s a)))
      rw [← F.cx.map_comp, IsIso.inv_hom_id, F.cx.map_id] at this
      rwa [(co j).desc_of m]

theorem Cx.Split.exists_inv (h : T.Split) (R : T.Res) : ∃ s : ∀ j, T.M j → R.P.M j, IsMap (𝟭 J) T R.P 0 s ∧
    Null (𝟭 J) T T 0 (fun j x => x - R.ε j (s j x)) ∧ Null (𝟭 J) R.P R.P 0 fun j x => x - s j (R.ε j x) := by
  obtain ⟨Q, s, hs, e⟩ := h
  obtain ⟨f, hf, k⟩ := Q.free.exists_lift (u := 𝟭 J) (e := 0) R.isMap R.qis Q.isMap
  have m : IsMap (𝟭 J) T R.P 0 fun j x => f j (s j x) := hs.comp hf
  have a : Null (𝟭 J) T T 0 fun j x => x - R.ε j (f j (s j x)) := (hs.comp_null k).congr fun j x =>
    congrArg (fun y : T.M j => y - R.ε j (f j (s j x))) (e j x)
  exact ⟨_, m, a, R.free.null_of_comp (n := 0) R.isMap R.qis ((IsMap.id _).sub (R.isMap.comp m))
    ((R.isMap.comp_null a).congr fun j x => (R.isMap.map_sub j _ _).symm)⟩

theorem Cx.Split.exists_lift (sp : T.Split) {g : ∀ j, X.M j → Y.M j} {h : ∀ j, T.M j → Y.M j} (hg : IsMap (𝟭 J) X Y e' g)
    (q : ∀ j, IsQuasiIsomorphism (g j)) (hh : IsMap (𝟭 J) T Y n h) (s : e + e' = n := by omega) :
    ∃ f : ∀ j, T.M j → X.M j, IsMap (𝟭 J) T X e f ∧ Null (𝟭 J) T Y n fun j x => h j x - g j (f j x) := by
  obtain ⟨R, t, ht, k⟩ := sp
  obtain ⟨f, hf, a⟩ := R.free.exists_lift (u := 𝟭 J) hg q (R.isMap.comp hh (zero_add n)) s
  exact ⟨_, ht.comp hf, (ht.comp_null a).congr fun j x => congrArg (h j · - _) (k j x)⟩

theorem Cx.Split.null_of_comp (sp : T.Split) {g : ∀ j, X.M j → Y.M j} {f} (hg : IsMap (𝟭 J) X Y e' g) (q : ∀ j, IsQuasiIsomorphism (g j))
    (hf : IsMap (𝟭 J) T X e f) (h : Null (𝟭 J) T Y n fun j x => g j (f j x)) (s : e + e' = n := by omega) : Null (𝟭 J) T X e f := by
  obtain ⟨R, t, ht, k⟩ := sp
  exact (ht.comp_null (R.free.null_of_comp hg q (R.isMap.comp hf (zero_add e)) (R.isMap.comp_null h (zero_add n)) s)).congr
    fun j x => congrArg (f j) (k j x)

theorem FreeDiagramCells.null_cancel {t : ∀ j, T.M j → T.M j} {f} (h : Null (𝟭 J) T T 0 fun j x => x - t j x) (m : IsMap (𝟭 J) T X e f)
    (k : Null (𝟭 J) T X e fun j x => f j (t j x)) : Null (𝟭 J) T X e f :=
  ((h.comp m (zero_add e)).plus k).congr fun j _ => (m.add j _ _).symm.trans (congrArg (f j) (sub_add_cancel _ _))

def NoMaps (T X : Cx p J) (e : ℤ) : Prop := ∀ (R : T.Res) f, IsMap (𝟭 J) R.P X e f → Null (𝟭 J) R.P X e f

theorem Cx.Split.noMaps_iff (sp : T.Split) : NoMaps T X e ↔ ∀ f, IsMap (𝟭 J) T X e f → Null (𝟭 J) T X e f := by
  refine ⟨fun h f m => ?_, fun h R f m => ?_⟩
  · obtain ⟨s, hs, a, -⟩ := sp.exists_inv T.res
    exact FreeDiagramCells.null_cancel a m (hs.comp_null (h _ _ (T.res.isMap.comp m)))
  · obtain ⟨s, hs, -, a⟩ := sp.exists_inv R
    exact FreeDiagramCells.null_cancel a m (R.isMap.comp_null (h _ (hs.comp m)))

theorem noMaps_source {g} (m : IsMap (𝟭 J) T' T 0 g) (q : ∀ j, IsQuasiIsomorphism (g j)) : NoMaps T X e ↔ NoMaps T' X e := by
  refine ⟨fun h R => h ⟨R.P, _, R.free, R.isMap.comp m, fun j => R.isMap.quasiIso_comp_of_isMap₂ m (R.qis j) (q j)⟩, fun h R => ?_⟩
  obtain ⟨f, hf, k, hk, a⟩ := R.free.split.exists_lift (e := 0) m q R.isMap
  exact h ⟨R.P, f, R.free, hf, fun j => hf.quasiIso_of_comp_of_quasiIso m ((R.qis j).htpy (e := 0) ⟨hk.lm j, hk.deg j, a j⟩) (q j)⟩

theorem noMaps_target {g} (m : IsMap (𝟭 J) X Y e' g) (q : ∀ j, IsQuasiIsomorphism (g j)) (s : e + e' = n := by omega) : NoMaps T X e ↔ NoMaps T Y n := by
  refine ⟨fun h R k hk => ?_, fun h R f hf => R.free.null_of_comp m q hf (h R _ (hf.comp m s)) s⟩
  obtain ⟨f, hf, a⟩ := R.free.split.exists_lift m q hk s
  exact (a.plus ((h R f hf).comp m s)).congr fun _ _ => sub_add_cancel _ _

theorem Cx.Split.noMaps_of_bounded (sp : T.Split) (h : ∀ j n (x : T.M j), x ∈ DifferentialGrading.X n → n + e < 0 ∨ x = 0) : NoMaps T X e :=
  sp.noMaps_iff.2 fun f m => Null.zero.congr fun j => (T.isDG j).induct (fun n x hx => by
    obtain h | rfl := h j n x hx
    · exact (AddSubgroup.mem_bot.1 (((X.isDG j).neg _ h).le (m.deg j hx))).symm
    · exact (m.map_zero j).symm) fun x y a b => by rw [m.add, ← a, ← b, add_zero]

variable [StableData p] [Stable p] {t : Lift T} {x : Lift X} {f : ∀ j, T.M j → X.M j}

theorem sph_of_noMaps (h : ∀ n < e, NoMaps T X n) (m : IsMap (𝟭 J) T X e f) : Sph (𝟭 J) t x e f := by
  let u : Discrete Empty ⥤ J := Discrete.functor Empty.elim
  have nu (S U : Cx p (Discrete Empty)) n g : Null (𝟭 _) S U n g := Null.zero.congr fun i => i.as.elim
  refine (t.sph_res T.res).cancel_source T.res.qis m ?_ (zero_add e)
  exact (Stable.kan _ J).rigid T.res.free ⟨Empty, Empty.elim, fun b => b.elim, fun b => b.elim, fun i => i.as.elim⟩
    ((t.res T.res).sph_comap u) (x.sph_comap u) (sph_id _) (fun _ _ _ _ => ⟨_, .zero, nu _ _ _ _⟩) (fun n l g m _ => h n l _ g m)
    (T.res.isMap.comp m) (nu _ _ _ _).sph

theorem Cx.Split.rigid {u : I ⥤ J} {S U : Cx p I} {s : Lift S} {w : Lift U} {a} {c : ∀ i, X.M (u.obj i) → U.M i} (hT : T.Split)
    (hS : S.Split) (ha : Sph u s t 0 a) (hc : Sph (𝟭 I) (x.comap u) w 0 c)
    (surj : ∀ n ≤ e, ∀ h : ∀ i, S.M i → U.M i, IsMap (𝟭 I) S U n h → ∃ g : ∀ j, T.M j → X.M j, IsMap (𝟭 J) T X n g ∧
      Null (𝟭 I) S U n fun i y => h i y - c i (g _ (a i y)))
    (inj : ∀ n < e, ∀ g : ∀ j, T.M j → X.M j, IsMap (𝟭 J) T X n g → Null (𝟭 I) S U n (fun i y => c i (g _ (a i y))) → Null (𝟭 J) T X n g)
    (m : IsMap (𝟭 J) T X e f) (k : Sph (𝟭 I) s w e fun i y => c i (f _ (a i y))) : Sph (𝟭 J) t x e f := by
  have aux {K : Type} [SmallCategory K] {T : Cx p K} {R : T.Res} {s : ∀ j, T.M j → R.P.M j} (m : IsMap (𝟭 K) T R.P 0 s)
      (h : ∀ j x, R.ε j (s j x) = x) : Null (𝟭 K) R.P R.P 0 fun j x => x - s j (R.ε j x) :=
    R.free.null_of_comp (n := 0) R.isMap R.qis ((IsMap.id _).sub (R.isMap.comp m))
      (Null.zero.congr fun j x => ((R.isMap.map_sub j _ _).trans (sub_eq_zero.2 (h j _).symm)).symm)
  obtain ⟨R, σ, hσ, eσ⟩ := hT
  obtain ⟨Q, τ, hτ, eτ⟩ := hS
  have sσ : Sph (𝟭 J) t (t.res R) 0 σ := (t.sph_res R).cancel_target R.qis hσ ((sph_id t).congr fun j x => (eσ j x).symm)
  have sa : Sph u (s.res Q) (t.res R) 0 fun i y => σ _ (a i (Q.ε i y)) := (ha.pre (s.sph_res Q) (zero_add 0)).post sσ
  refine (t.sph_res R).cancel_source R.qis m ?_ (zero_add e)
  refine (Stable.kan I J).rigid R.free Q.free sa (x.sph_comap u) hc (fun n l h hh => ?_) (fun n l g hg z => ?_)
    (R.isMap.comp m) ((k.pre (s.sph_res Q)).congr fun i y => by rw [eσ])
  · obtain ⟨g, hg, z⟩ := surj n l (fun i y => h i (τ i y)) (hτ.comp hh)
    refine ⟨fun j y => g j (R.ε j y), R.isMap.comp hg,
      (((aux hτ eτ).comp hh (zero_add n)).plus (Q.isMap.comp_null z)).congr fun i y => ?_⟩
    simp only [eσ]
    exact (congrArg (· + _) (hh.map_sub i _ _)).trans (sub_add_sub_cancel _ _ _)
  · exact FreeDiagramCells.null_cancel (aux hσ eσ) hg (R.isMap.comp_null (inj n l (fun j y => g j (σ j y)) (hσ.comp hg)
      ((hτ.comp_null z).congr fun i y => congrArg (fun y => c i (g _ (σ _ (a i y)))) (eτ i y))))

end ArtinAllFields.SphereSpectrum
