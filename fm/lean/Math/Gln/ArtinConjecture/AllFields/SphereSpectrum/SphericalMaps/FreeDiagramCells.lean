import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.DiagramsOfComplexes
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum
open Ch
namespace FreeDiagramCells
variable {p : ℕ} {J : Type} [SmallCategory J]

theorem exists_fix {B : Type} {T : B → Type} [∀ b, Nonempty (T b)] (n : B → ℕ) (Φ : (∀ b, T b) → ∀ b, T b)
    (h : ∀ y z b, (∀ c, n c < n b → y c = z c) → Φ y b = Φ z b) : ∃ y, ∀ b, Φ y b = y b := by
  refine ⟨(measure n).wf.fix fun b y => Φ (fun c => if h : n c < n b then y c h else Classical.arbitrary _) b, fun b => ?_⟩
  rw [WellFounded.fix_eq]
  exact h _ _ _ fun c hc => by rw [dif_pos hc]

theorem of_parts {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) (S : AddSubgroup M) {x : M}
    (H : ∀ n, h.part n x ∈ S) : x ∈ S := by
  have : ∀ᶠ s : Finset ℤ in Filter.atTop, ∑ n ∈ s, h.part n x = x := by
    refine h.induct (p := fun x => ∀ᶠ s : Finset ℤ in Filter.atTop, ∑ n ∈ s, h.part n x = x) (fun n x m => ?_) (fun x y a b => ?_) x
    · exact (Filter.eventually_ge_atTop {n}).mono fun s hs => by simp [h.part_apply _ m, Finset.singleton_subset_iff.1 hs]
    · exact (a.and b).mono fun s hs => by simp [Finset.sum_add_distrib, hs]
  obtain ⟨s, hs⟩ := this.exists
  exact hs ▸ sum_mem fun n _ => H n

section Basis
variable [Fact p.Prime] {P : Cx p J} {B : Type} {o : B → J} {x : ∀ b, P.M (o b)} (h : P.IsBasis o x)
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)]
include h

theorem exists_deg (b : B) : ∃ n : ℕ, x b ∈ DifferentialGrading.X (n : ℤ) := by
  obtain ⟨n | n, m⟩ := h.deg b
  · exact ⟨n, m⟩
  · rw [(P.isDG _).neg _ (Int.negSucc_lt_zero n), AddSubgroup.mem_bot] at m
    exact ⟨0, m ▸ zero_mem _⟩

theorem induct {j} {Q : P.M j → Prop} (zero : Q 0) (add : ∀ y z, Q y → Q z → Q (y + z)) (of : ∀ b φ, Q (P.map φ (x b))) : ∀ y, Q y := by
  refine (h.basis j).2.forall.2 fun c => ?_
  induction c using Finsupp.induction_linear with
  | zero => simpa
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single s r =>
    rw [Finsupp.linearCombination_single, ← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
    exact AddSubmonoid.nsmul_mem ⟨⟨{y | Q y}, add _ _⟩, zero⟩ (of _ _) _

theorem induct_deg {n : B → ℕ} (hn : ∀ b, x b ∈ DifferentialGrading.X (n b : ℤ)) {j} {m : ℤ} {Q : P.M j → Prop} (zero : Q 0)
    (add : ∀ y z, Q y → Q z → Q (y + z)) (of : ∀ b φ, n b = m → Q (P.map φ (x b))) : ∀ y ∈ DifferentialGrading.X m, Q y := by
  have : ∀ y, Q ((P.isDG j).part m y) := induct h (by simpa) (fun y z => by simpa using add _ _) fun b φ => by
    rw [(P.isDG j).part_apply _ ((P.isHom φ).deg (hn b))]
    split_ifs with e; exacts [of b φ (by omega), zero]
  exact fun y hy => (P.isDG j).part_self hy ▸ this y

theorem extend (N : Dg A) (y : ∀ b, A (o b)) : ∃ H : ∀ j, P.M j →ₗ[ZMod p] A j,
    (∀ i j (φ : i ⟶ j) z, H j (P.map φ z) = N.map φ (H i z)) ∧ ∀ b, H _ (x b) = y b := by
  have (j : J) : ∃ H : P.M j →ₗ[ZMod p] A j, ∀ b φ, H (P.map φ (x b)) = N.map φ (y b) := by
    let e := LinearEquiv.ofBijective _ (h.basis j)
    refine ⟨Finsupp.linearCombination _ (fun s : Σ b, o b ⟶ j => N.map s.2 (y s.1)) ∘ₗ e.symm.toLinearMap, fun b φ => ?_⟩
    rw [show P.map φ (x b) = e (.single ⟨b, φ⟩ 1) by simp [e]]; simp
  choose H hH using this
  exact ⟨H, fun i j φ => induct h (by simp) (by simp +contextual) fun b ψ => by rw [← P.map_comp, hH, hH, N.map_comp],
    fun b => by simpa [P.map_id, N.map_id] using hH _ b (𝟙 _)⟩

theorem isMap_of {K : Type} [SmallCategory K] {u : J ⥤ K} {X : Cx p K} {e : ℤ} {n : B → ℕ} (hn : ∀ b, x b ∈ DifferentialGrading.X (n b : ℤ))
    (H : ∀ j, P.M j →ₗ[ZMod p] X.M (u.obj j)) (nat : ∀ i j (φ : i ⟶ j) z, H j (P.map φ z) = X.map (u.map φ) (H i z))
    (deg : ∀ b, H _ (x b) ∈ DifferentialGrading.X (n b + e)) (comm : ∀ b, d (H _ (x b)) = H _ (d (x b))) : IsMap u P X e fun j => H j :=
  ⟨⟨by simp, fun j m => induct_deg h hn (by simp) (fun _ _ a b => by simpa using add_mem a b) fun b φ e => by
    simpa [nat, e] using (X.isHom (u.map φ)).deg (deg b), nat _ _⟩,
    fun j => induct h (by simp) (by simp +contextual) fun b φ => by rw [P.d_map, nat, nat, X.d_map, comm]⟩

omit h in
theorem _root_.ArtinAllFields.SphereSpectrum.Cx.Free.recurse (fr : P.Free) (N : Dg A) (S : ∀ j, ℤ → P.M j → A j → A j → Prop) (zero : ∀ j n, S j n 0 0 0)
    (add : ∀ j n y a a' z b b', S j n y a a' → S j n z b b' → S j n (y + z) (a + b) (a' + b'))
    (nat : ∀ i j (φ : i ⟶ j) n y a a', S i n y a a' → S j n (P.map φ y) (N.map φ a) (N.map φ a'))
    (step : ∀ j n, ∀ y ∈ DifferentialGrading.X n, ∀ a', S j (n - 1) (d y) a' 0 → ∃ a, S j n y a a') :
    ∃ H : ∀ j, P.M j →ₗ[ZMod p] A j, (∀ i j (φ : i ⟶ j) y, H j (P.map φ y) = N.map φ (H i y)) ∧
      ∀ j n, ∀ y ∈ DifferentialGrading.X n, S j n y (H j y) (H j (d y)) := by
  obtain ⟨B, o, x, h⟩ := fr
  choose n hn using exists_deg h
  choose H h₁ h₂ using extend h N
  choose! s hs using fun b => step _ _ _ (hn b)
  obtain ⟨y, hy⟩ := exists_fix n (fun y b => s b (H y _ (d (x b)))) fun y z b e => congrArg _ <|
    induct_deg h hn (Q := fun w => H y _ w = H z _ w) (by simp) (by simp +contextual)
      (fun c φ hc => by simp only [h₁, h₂, e c (by omega)]) _ ((P.isDG _).d_mem (hn b))
  have key j (m : ℤ) (k : ∀ b, n b = m → S _ m (x b) (y b) (H y _ (d (x b)))) : ∀ z ∈ DifferentialGrading.X m, S j m z (H y j z) (H y j (d z)) :=
    induct_deg h hn (by simpa using zero j m) (fun _ _ => by simpa using add _ _ _ _ _ _ _ _) fun b φ e => by
      simpa only [P.d_map, h₁, h₂] using nat _ _ φ _ _ _ _ (k b e)
  have all b : S _ (n b) (x b) (y b) (H y _ (d (x b))) := by
    induction b using (measure n).wf.induction with
    | _ b ih => exact hy b ▸ hs b _ (by
        simpa [(P.isDG _).dd] using key _ _ (fun c e => e ▸ ih c (show n c < n b by omega)) _ ((P.isDG _).d_mem (hn b)))
  exact ⟨H y, h₁ y, fun j m => key j m fun b e => e ▸ all b⟩
end Basis

section Cells
variable {B : Type} (p) (o : B → J)

abbrev Fr (j : J) : Type := (Σ b, o b ⟶ j) →₀ ZMod p

def fr : Dg (Fr p o) where
  map φ := Finsupp.mapDomain.addMonoidHom fun s => ⟨s.1, s.2 ≫ φ⟩
  map_id j x := by simp only [Category.comp_id]; exact Finsupp.mapDomain_id
  map_comp φ ψ x := by simp [← Finsupp.mapDomain_comp, comp_def]

def gr (n : B → ℕ) (j : J) (m : ℤ) : Submodule (ZMod p) (Fr p o j) := Finsupp.supported _ _ {s | (n s.1 : ℤ) = m}

variable {p o} {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)] (N : Dg A) (y : ∀ b, A (o b)) {n : B → ℕ}

@[simp] theorem fr_single {i j} (φ : i ⟶ j) (s r) : (fr p o).map φ (.single s r) = .single ⟨s.1, s.2 ≫ φ⟩ r := Finsupp.mapDomain_single

def lin (j : J) : Fr p o j →ₗ[ZMod p] A j := Finsupp.linearCombination _ fun s => N.map s.2 (y s.1)

@[simp] theorem lin_single {j} (s) (r : ZMod p) : lin N y j (.single s r) = r • N.map s.2 (y s.1) := by simp [lin]

theorem lin_nat {i j} (φ : i ⟶ j) (z : Fr p o i) : lin N y j ((fr p o).map φ z) = N.map φ (lin N y i z) := by
  induction z using Finsupp.induction_linear <;> simp [*, N.map_comp, ZMod.map_smul]

theorem single_mem {j} {s : Σ b, o b ⟶ j} {r : ZMod p} {m : ℤ} (h : n s.1 = m) : .single s r ∈ gr p o n j m :=
  Finsupp.single_mem_supported _ _ h

theorem gr_le {j m} (S : AddSubgroup (Fr p o j)) (h : ∀ s r, (n s.1 : ℤ) = m → .single s r ∈ S) {z} (hz : z ∈ gr p o n j m) : z ∈ S :=
  z.sum_single ▸ sum_mem fun s hs => h _ _ (hz hs)

theorem map_gr {i j m} (φ : i ⟶ j) {z} (hz : z ∈ gr p o n i m) : (fr p o).map φ z ∈ gr p o n j m :=
  gr_le ((gr p o n j m).toAddSubgroup.comap ((fr p o).map φ)) (fun s r h => by
    rw [AddSubgroup.mem_comap, fr_single]; exact single_mem (s := ⟨s.1, s.2 ≫ φ⟩) h) hz

theorem lin_congr {j m} {y y' : ∀ b, A (o b)} {z} (hz : z ∈ gr p o n j m) (h : ∀ b, (n b : ℤ) = m → y b = y' b) :
    lin N y j z = lin N y' j z := Finsupp.sum_congr fun s hs => by simp [h _ (hz hs)]

variable (δ : ∀ b, Fr p o (o b)) (hδ : ∀ b, δ b ∈ gr p o n _ (n b - 1) ∧ lin (fr p o) δ _ (δ b) = 0)

abbrev cx : Cx p J :=
  letI (j : J) : DifferentialGrading (Fr p o j) := ⟨(lin (fr p o) δ j).toAddMonoidHom, fun m => (gr p o n j m).toAddSubgroup⟩
  { M := Fr p o, map := (fr p o).map, map_id := (fr p o).map_id, map_comp := (fr p o).map_comp
    isHom φ := ⟨fun m z h => by rw [add_zero]; exact map_gr φ h, lin_nat _ _ φ⟩
    isDG j := by
      refine ⟨map_smul (lin (fr p o) δ j), fun r m z => (gr p o n j m).smul_mem r, fun z => ?_, fun {m z} => ?_,
        internal_of_part (fun m => ?_) fun S h z => ?_, fun m h => le_bot_iff.1 fun z => gr_le _ fun _ _ _ => by omega⟩
      · show lin (fr p o) δ j (lin (fr p o) δ j z) = 0
        induction z using Finsupp.induction_linear <;> simp [*, lin_nat]
      · refine gr_le ((gr p o n j (m - 1)).comap (lin (fr p o) δ j)).toAddSubgroup fun s r h => ?_
        simpa [h] using Submodule.smul_mem _ r (map_gr s.2 (hδ s.1).1)
      · refine ⟨Finsupp.filterAddHom fun s => n s.1 = m, fun i z hz => Finsupp.ext fun s => ?_⟩
        have : (n s.1 : ℤ) ≠ i → z s = 0 := (Finsupp.mem_supported' (ZMod p) z).1 hz s
        show Finsupp.filter _ z s = _
        rw [Finsupp.filter_apply]; split_ifs
        exacts [rfl, this (by omega), (this (by omega)).symm, rfl]
      · exact z.sum_single ▸ sum_mem fun s _ => h _ (single_mem rfl) }

theorem isBasis : (cx δ hδ).IsBasis o fun b => .single ⟨b, 𝟙 _⟩ 1 := by
  refine ⟨fun b => ⟨n b, single_mem rfl⟩, fun j => ?_⟩
  convert bijective_id (α := Fr p o j)
  funext z
  induction z using Finsupp.induction_linear <;> simp_all
end Cells

inductive Gen (X : Cx p J) : J → Type
  | base {j} (n : ℕ) (x : X.M j) : Gen X j
  | cons {i j} (g : Gen X i) (φ : i ⟶ j) (r : ZMod p) (t : Gen X j) : Gen X j

def Gen.val {X : Cx p J} : ∀ {j}, Gen X j → Fr p (fun b : Σ j, Gen X j => b.1) j × ℕ × X.M j
  | _, .base n x => (0, n, x)
  | _, .cons g φ r t => (.single ⟨⟨_, g⟩, φ⟩ r + t.val.1, t.val.2)

theorem Gen.surj (X : Cx p J) (j) : Surjective (Gen.val (X := X) (j := j)) := by
  rintro ⟨z, n, x⟩
  induction z using Finsupp.induction with
  | zero => exact ⟨.base n x, rfl⟩
  | single_add s r z _ _ ih => obtain ⟨t, h⟩ := ih; exact ⟨.cons s.1.2 s.2 r t, by simp [Gen.val, h]⟩

@[simps] def dg (X : Cx p J) : Dg X.M := ⟨X.map, X.map_id, X.map_comp⟩

theorem exists_res [Fact p.Prime] (X : Cx p J) : ∃ R : X.Res, ∀ j n, ∀ x ∈ DifferentialGrading.X n, ∀ z ∈ DifferentialGrading.X (n - 1), d z = 0 → R.ε j z = d x →
    ∃ w ∈ DifferentialGrading.X n, d w = z ∧ R.ε j w = x := by
  suffices ∃ (P : Cx p J) (ε : ∀ j, P.M j →ₗ[ZMod p] X.M j), P.Free ∧ IsMap (𝟭 J) P X 0 (fun j => ε j) ∧ ∀ j (n : ℕ),
      ∀ x ∈ DifferentialGrading.X n, ∀ z ∈ DifferentialGrading.X (n - 1), d z = 0 → ε j z = d x → ∃ w ∈ DifferentialGrading.X n, d w = z ∧ ε j w = x by
    obtain ⟨P, ε, fr, m, h⟩ := this
    replace h j n : ∀ x ∈ DifferentialGrading.X n, ∀ z ∈ DifferentialGrading.X (n - 1), d z = 0 → ε j z = d x → ∃ w ∈ DifferentialGrading.X n, d w = z ∧ ε j w = x := by
      by_cases hn : n < 0
      · simp [(X.isDG j).neg n hn, (P.isDG j).neg n hn, (P.isDG j).neg (n - 1) (by omega)]
      · lift n to ℕ using not_lt.1 hn; exact h j n
    refine ⟨⟨P, _, fr, m, fun j => ⟨fun z x hz hx => of_parts (P.isDG j) d.range fun n => ?_, fun x hx => ?_⟩⟩, h⟩
    · obtain ⟨w, -, hw, -⟩ := h j (n + 1) _ ((X.isDG j).part_mem _ x) _ ((P.isDG j).part_mem _ z) (by simp [IsDifferentialGraded.d_part, hz])
        (by simp [IsDifferentialGraded.d_part, hx, Deg.map_part (N := X.M j) (f := ε j) (m.deg j) (P.isDG j) (X.isDG j)])
      exact ⟨w, by simpa using hw⟩
    · obtain ⟨w, a, b⟩ : x ∈ d.ker.map (ε j).toAddMonoidHom := of_parts (X.isDG j) _ fun n =>
        (h j n _ ((X.isDG j).part_mem _ x) 0 (zero_mem _) (by simp) (by simp [IsDifferentialGraded.d_part, hx])).imp fun _ h => h.2
      exact ⟨w, 0, a, by simpa using b⟩
  let o (b : Σ j, Gen X j) := b.1
  let n (b : Σ j, Gen X j) := b.2.val.2.1
  let δ (V : _ → Prop) b : Fr p o (o b) := if V b then b.2.val.1 else 0
  let ε (V : _ → Prop) b : X.M (o b) := if V b then b.2.val.2.2 else 0
  obtain ⟨V, hV⟩ := exists_fix (T := fun _ => Prop) n (fun V b => b.2.val.1 ∈ gr p o n (o b) (n b - 1) ∧ b.2.val.2.2 ∈ DifferentialGrading.X (n b) ∧
    lin (fr p o) (δ V) (o b) b.2.val.1 = 0 ∧ lin (dg X) (ε V) (o b) b.2.val.1 = d b.2.val.2.2) fun V W b h =>
      propext (and_congr_right fun m => by
        rw [lin_congr (y' := δ W) _ m fun c e => by simp only [δ, h c (by omega)],
          lin_congr (y' := ε W) (dg X) m fun c e => by simp only [ε, h c (by omega)]])
  have H b : δ V b ∈ gr p o n _ (n b - 1) ∧ ε V b ∈ DifferentialGrading.X (n b) ∧ lin (fr p o) (δ V) _ (δ V b) = 0 ∧
      lin (dg X) (ε V) _ (δ V b) = d (ε V b) := by
    by_cases h : V b
    · rw [show δ V b = _ from if_pos h, show ε V b = _ from if_pos h]; exact (hV b).mpr h
    · rw [show δ V b = _ from if_neg h, show ε V b = _ from if_neg h]; simp
  have hδ b := And.intro (H b).1 (H b).2.2.1
  have e₁ b : lin (p := p) (fr p o) (δ V) _ (.single ⟨b, 𝟙 _⟩ 1) = δ V b := by simp [Dg.map_id]
  have e₂ b : lin (p := p) (dg X) (ε V) _ (.single ⟨b, 𝟙 _⟩ 1) = ε V b := by simp [X.map_id]
  refine ⟨cx _ hδ, lin (dg X) (ε V), ⟨_, _, _, isBasis _ hδ⟩, isMap_of (u := 𝟭 J) (isBasis _ hδ) (n := n) (fun b => single_mem rfl) _
    (fun _ _ => lin_nat _ _) (fun b => ?_) (fun b => ?_), fun j m x hx z hz h₁ h₂ => ?_⟩
  · rw [add_zero]; exact (e₂ b).symm ▸ (H b).2.1
  · have := (H b).2.2.2.symm
    rwa [← e₁, ← e₂] at this
  obtain ⟨g, hg⟩ := Gen.surj X j (z, m, x)
  have hn : n ⟨j, g⟩ = m := congrArg (·.2.1) hg
  have : V ⟨j, g⟩ := (hV _).mp (by simp only [hn, hg]; exact ⟨hz, hx, h₁, h₂⟩)
  exact ⟨.single ⟨⟨j, g⟩, 𝟙 _⟩ 1, single_mem (congrArg _ hn), (e₁ ⟨j, g⟩).trans ((if_pos this).trans (congrArg (·.1) hg)),
    (e₂ ⟨j, g⟩).trans ((if_pos this).trans (congrArg (·.2.2) hg))⟩

@[simps] def prod {A B : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] (M : Dg A) (N : Dg B) : Dg fun j => A j × B j :=
  ⟨fun φ => (M.map φ).prodMap (N.map φ), by simp [Dg.map_id], by simp [Dg.map_comp]⟩

theorem map_mem (X : Cx p J) {i j} (φ : i ⟶ j) {n x} (h : x ∈ DifferentialGrading.X n) : X.map φ x ∈ DifferentialGrading.X n := by simpa using (X.isHom φ).deg h

theorem mem_cast {M : Type} [AddCommGroup M] [DifferentialGrading M] {x : M} {m n} (h : x ∈ DifferentialGrading.X m) (e : m = n := by omega) : x ∈ DifferentialGrading.X n := e ▸ h

theorem cone_fill {K : Type} [SmallCategory K] {v : J ⥤ K} {X : Cx p J} {Y : Cx p K} {e : ℤ} {g} (hg : IsMap v X Y e g) {j} (q : IsQuasiIsomorphism (g j))
    (n : ℤ) (z y) (hz : z ∈ DifferentialGrading.X (n - 1)) (hy : y ∈ DifferentialGrading.X (n + e)) (h₁ : d z = 0) (h₂ : g j z = d y) :
    ∃ z' ∈ DifferentialGrading.X n, ∃ y' ∈ DifferentialGrading.X (n + e + 1), d z' = z ∧ g j z' = y + d y' := by
  obtain ⟨⟨a, b⟩, h⟩ := (IsQuasiIsomorphism.iff_cone (hg.isHom j)).1 q (z, y) (Prod.ext h₁ (sub_eq_zero.2 h₂))
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  refine ⟨_, (X.isDG j).part_mem _ a, _, (Y.isDG _).part_mem _ b, by rw [IsDifferentialGraded.d_part, ha, IsDifferentialGraded.part_self _ hz], ?_⟩
  refine ((hg.isHom j).deg.map_part _ (Y.isDG _) _ _).trans ?_
  rw [sub_eq_iff_eq_add.1 hb, map_add, IsDifferentialGraded.part_self _ hy, IsDifferentialGraded.d_part, add_sub_cancel_right]

end FreeDiagramCells
end ArtinAllFields.SphereSpectrum
