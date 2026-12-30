import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.CapProductPullback
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.AlexanderWhitney
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch Function
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {I J K Γ V W : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K] [Group Γ]
  {A C : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]

def toSub {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (S : Submodule R M) (a : M) : S := if h : a ∈ S then ⟨a, h⟩ else 0

theorem toSub_eq {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {S : Submodule R M} {a} (h : a ∈ S) : toSub S a = ⟨a, h⟩ := dif_pos h

omit [Fact p.Prime] in
theorem Fam.hom_toSub {R : Type} [Ring R] [∀ j, Module R (A j)] (S : ∀ j, Submodule R (A j)) [c : ∀ j, MeanClosed p (S j : Set (A j))] (F : Fam p V A)
    (E : Fam p V fun j => S j) (act : ∀ {i j} (φ : i ⟶ j) x, F.act φ x = E.act φ x) (map : ∀ {i j} (φ : i ⟶ j) a, (E.map φ a).1 = F.map φ a.1)
    (top : ∀ j s a, a ∈ E.sub j s) (sub : ∀ {j s a}, a ∈ F.sub j s → a ∈ S j) (null : ∀ j s (a : S j), a.1 ∈ F.null j s → a ∈ E.null j s) :
    F.Hom E (𝟭 J) id fun j _ => toSub (S j) := by
  have z {j s} {a b : S j} (e : a.1 = b.1) : a - b ∈ E.null j s := by rw [Subtype.ext e, sub_self]; exact zero_mem _
  have v {j s a} (m : a ∈ F.sub j s) : (toSub (S j) a).1 = a := by rw [toSub_eq (sub m)]
  refine ⟨act, fun _ _ _ _ _ => top .., fun j s _ a m n => null j _ _ (by rwa [v m, List.map_id]), fun j s _ a m b n => z (j := j) ?_,
    fun _ _ _ _ _ _ _ => z rfl, fun {_ j} φ s n a m => z (j := j) ?_, fun j s n a m => z (j := j) ?_⟩
  · rw [v (add_mem m n), Submodule.coe_add, v m, v n]
  · rw [v (F.sub_act φ s n a m), map, v m]; rfl
  · rw [v ((F.pair j s n).closed.mem a m)]; exact congrArg mean (funext fun k => (v (m k)).symm)

namespace SystemDiagram
variable [∀ j, Module (ZMod p) (A j)] {Φ : ∀ j, Sys (ZMod p) Γ V (A j)} (D : SystemDiagram p Φ)

abbrev along (u : I ⥤ J) : SystemDiagram p fun i => Φ (u.obj i) where
  q φ := D.q (u.map φ)
  q_id := by simp [D.q_id]
  q_comp := by simp [D.q_comp]
  toAct := D.toAct.comap u
  toMeanDiagram := D.toMeanDiagram.comap u
  valid _ := D.valid _
  isMap _ := D.isMap _
  eqv _ := D.eqv _

abbrev fromAlong (u : I ⥤ J) : (D.along u).Tot ⥤ D.Tot := (D.along u).totMap D.toGAct u (.id _) fun _ _ => rfl

variable [StableData p] [Stable p] {L : OrientedSphereDiagram p D.Tot} {e e' : ℤ} {T : Act J W} {θ} (hθ : (Fam.bar T (.const p J (ZMod p))).SphCo 1 (𝟭 J) (D.lift L) e θ)
include hθ

theorem sphCo_along (u : I ⥤ J) :
    (Fam.bar (T.comap u) (.const p I (ZMod p))).SphCo 1 (𝟭 I) ((D.along u).lift (OrientedSphereDiagram.comap (D.fromAlong u) L)) e fun i => θ (u.obj i) := by
  have m (j) : (Φ j).IsMap (Φ j) (MonoidHom.id Γ) id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, by simp, by simp⟩
  have s : Sph u ((D.along u).lift (OrientedSphereDiagram.comap (D.fromAlong u) L)) (D.lift L) 0 fun _ x => x :=
    (D.sph_map L (D.along u) u (f := fun _ => id) (fun _ => m _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp)).congr
      fun i => Sys.Ch.ind (fun s a h => by simp [(m _).map_of h]) (by simp +contextual)
  obtain ⟨n, g, k, h⟩ := hθ.pull (Fam.hom_comap _ u)
  rw [map_one] at k
  exact ⟨n, g, s.cancel_target (u := 𝟭 I) (fun _ => quasiIso_id) (isMap_comap.2 k.isMap) k, fun j s n a m => (h j s n a m).trans (by rw [List.map_id])⟩

theorem exists_pull {A' B : D.Tot → Type} [∀ j, AddCommGroup (A' j)] [∀ j, Mean p (A' j)] [∀ j, Module (ZMod p) (A' j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Mean p (B j)] [∀ j, Module (ZMod p) (B j)] {F : Fam p V A'} {E : Fam p (V × W) B} {X : MeanDiagram p C} {f : ∀ x : D.Tot, A x.j → A' x} {μ}
    {v : J ⥤ K} {Z : Cx p K} {b : Lift Z} {η} (hom : D.cover.Hom F (𝟭 _) id fun x _ => f x) (pair : E.Pairing F ((Fam.bar T X).comap D.base) id μ)
    (hη : E.SphCo L (D.base ⋙ v) b e' η) : ∃ g : ∀ j, List W → C j → (Φ j).Ch →ₗ[ZMod p] Z.M (v.obj j),
    (∀ j u φ t, ∀ ψ ∈ (Φ j).sub t, g j u φ ((Φ j).of t ψ) = ez (η ⟨j⟩ · (μ ⟨j⟩ (f ⟨j⟩ ψ) φ)) t u) ∧
    (Fam.bar T X).SphCo 1 v b (e + e') fun j s φ => Shuffle.AlexanderWhitney (fun t u => (e * (u.length - 1)).negOnePow • g j u φ (θ j t 1)) s := by
  obtain ⟨_, ⟨β₁⟩⟩ : ∃ S, Nonempty (F.cx.Tens ((Fam.bar T X).comap D.base).cx S) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨S, ⟨β⟩⟩ : ∃ S, Nonempty (D.cover.cx.Tens ((Fam.bar T X).comap D.base).cx S) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨S', ⟨β'⟩⟩ : ∃ S, Nonempty (D.cx.Tens (Fam.bar T X).cx S) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨_, ⟨β₀⟩⟩ : ∃ S, Nonempty ((Fam.bar T (.const p J (ZMod p))).cx.Tens (Fam.bar T X).cx S) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨k, c, hk⟩ : ∃ k, Sph (D.base ⋙ v) (L • tens β D.cover.lift ((Fam.bar T X).comap D.base).lift) b e' k ∧ ∀ i u φ t, ∀ ψ ∈ D.cover.sub i t,
      k i (β.mul i (D.cover.of i t ψ) (((Fam.bar T X).comap D.base).of i u φ)) = ez (η i · (μ i (f i ψ) φ)) t u := by
    obtain ⟨m, sm, hm⟩ := pair.exists_sph β₁
    obtain ⟨r, sr, hr⟩ := β.exists_sph β₁ hom.sph (sph_id ((Fam.bar T X).comap D.base).lift)
    obtain ⟨k, sk, hk⟩ := hη.ex
    have c := sk.pre ((sm.pre sr (zero_add _)).twist' L) (zero_add _)
    refine ⟨_, c, fun i u φ t ψ h => ?_⟩
    obtain rfl | n := eq_or_ne t []
    · rw [(D.cover.isCo_of i).nil, LinearMap.map_zero₂, ez]; exact c.isMap.map_zero i
    have h' := hom.sub i t n ψ h
    rw [List.map_id] at h'
    rw [hr, hom.chainMap_of₂ h, List.map_id]
    refine (congrArg (k i) (hm i t u _ h' φ trivial)).trans ((Shuffle.map_eilenbergZilber₂ (sk.isMap.lm i) ..).trans (Shuffle.eilenbergZilber_congr₂ fun r n _ a _ => ?_))
    have := pair.sub i r n _ (F.sub_anti i (by simpa) (fun x => (a x).1) h') φ trivial
    rw [List.map_id] at this ⊢
    exact hk i r n _ this
  obtain ⟨l, hl⟩ : ∃ l : ∀ j, D.cover.FamilyChains ⟨j⟩ →ₗ[ZMod p] (Fam.bar T X).FamilyChains j →ₗ[ZMod p] Z.M (v.obj j), ∀ j x y, l j x y = k ⟨j⟩ (β.mul _ x y) :=
    ⟨fun j => (β.mul ⟨j⟩).compr₂ (c.isMap.lm ⟨j⟩), fun _ _ _ => rfl⟩
  have co (j) : (Φ j).IsCo fun t ψ => l j (D.cover.of ⟨j⟩ t ψ) := by
    refine ⟨by simp, fun t => linOn_of_add fun _ x _ y => by rw [D.cover.of_add x y, map_add], fun _ _ _ z => by rw [D.cover.of_null z, map_zero],
      fun γ t ψ m _ => LinearMap.ext fun y => ?_⟩
    have := c.isMap.nat (D.ι ⟨j⟩ γ) (β.mul _ (D.cover.of ⟨j⟩ t ψ) y)
    rw [β.nat] at this
    change k _ (β.mul _ (D.cover.push _ _) ((Fam.bar T X).cx.map (𝟙 j) y)) = Z.map (v.map (𝟙 j)) _ at this
    rw [v.map_id, Z.map_id, Cx.map_id, D.cover.push_of _ m] at this
    simpa [hl, GAct.ι, D.act_id, D.map_id] using this
  obtain ⟨G, hG⟩ : ∃ G : ∀ j, S'.M j →ₗ[ZMod p] Z.M (v.obj j), ∀ j y x, G j (β'.mul j (D.proj ⟨j⟩ x) y) = l j x y :=
    ⟨fun j => (β'.isTensorProduct j).lift ((Φ j).desc fun t ψ => l j (D.cover.of ⟨j⟩ t ψ)), fun j y => Fam.ext _ _ (by simp) (by simp) fun t _ ψ m => by
      rw [IsTensorProduct.lift_eq, D.proj_of m, (co j).desc_of m]⟩
  obtain ⟨t, st, ht⟩ := β.exists_sph β' (D.proj_sph L) ((Fam.bar T X).lift.sph_comap D.base)
  rw [smul_tens, Fam.comap_lift] at st
  have c' : Sph (D.base ⋙ v) _ b e' fun (i : D.Tot) x => G i.j (t i x) := c.congr fun i x => (β.isTensorProduct i).inductionOn x
    (fun x y => by rw [ht]; exact ((hG i.j y x).trans (hl ..)).symm)
    fun x y a b => by rw [st.isMap.add, map_add, ← a, ← b]; exact c.isMap.add ..
  have sG : Sph v (tens β' (D.lift L) (Fam.bar T X).lift) b e' fun j => G j := (D.isKan.tensor (W := (Fam.bar T X).cx) D.isQuot.isCofib β β' st.isMap ht).sph st
    (st.isMap.of_surjective D.isQuot.obj D.isQuot.full (fun i z => (β'.isTensorProduct _).inductionOn (motive := (· ∈ (st.isMap.lm i).range)) z
      ((D.proj_surjective i).forall.2 fun x φ => ⟨_, ht i x φ⟩) fun _ _ => add_mem) c'.isMap) c'
  refine ⟨fun j u φ => G j ∘ₗ (β'.mul j).flip ((Fam.bar T X).of j u φ), fun j u φ t ψ m => ?_, fun _ _ => rfl, ?_⟩
  · rw [← D.proj_of (x := ⟨j⟩) m]; exact ((hG ..).trans (hl ..)).trans (hk ⟨j⟩ u φ t ψ m)
  have pr : (Fam.bar T X).IsProd (.bar T (.const p J (ZMod p))) (.bar T X) id id fun _ => .lsmul _ _ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun φ => ZMod.map_smul (X.map φ), fun _ => .smul, fun _ _ _ => .one_left⟩
  obtain ⟨a, sa, ha⟩ := pr.exists_sph β₀
  obtain ⟨q, sq, hq⟩ := hθ.ex
  rw [one_smul] at sq ⊢
  obtain ⟨r, sr, hr⟩ := β₀.exists_sph₂ β' sq (sph_id (Fam.bar T X).lift) (add_zero e)
  refine ⟨_, (sG.pre sr rfl).pre sa (zero_add _), fun j s _ φ _ => ?_⟩
  have := ha j s 1 trivial φ trivial
  simp only [LinearMap.lsmul_apply, one_smul, List.map_id] at this
  rw [this]
  refine (Shuffle.map_alexanderWhitney₂ ((sG.pre sr rfl).isMap.lm j).toAddMonoidHom _ s).trans (congrArg (Shuffle.AlexanderWhitney · s) (funext₂ fun t u => ?_))
  have z : q j ((Fam.bar T (.const p J (ZMod p))).of j t 1) = θ j t 1 := by
    obtain rfl | n := eq_or_ne t []
    exacts [by rw [hθ.nil, (Fam.isCo_of _ j).nil, sq.isMap.map_zero], hq j t n 1 trivial]
  refine (congrArg (G j) (hr j (u.length - 1) _ (AddSubgroup.subset_closure ⟨u, φ, trivial, by simp, rfl⟩) _)).trans ?_
  rw [z]; exact map_zsmul (G j) _ _

end ArtinAllFields.SphereSpectrum.SystemDiagram
