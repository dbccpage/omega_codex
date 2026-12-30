import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.GenEigenspaceDimension
open InertHeckeOperators (IsLocalProductDecomposition)
open UnitaryBaseChange.UnitaryDescentAscent
variable {Γ G : Type} [Group Γ] [Group G] {R : Rp G} {J : Subgroup G}
theorem one_place {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p) (hσ : IsSchurIrreducible σ)
    {j : σ.Y →ₗ[ℂ] R.Y} (hj : j ∈ IntertwinersAlong σ R i) (j0 : j ≠ 0) (hR : IsIrreducibleSubrepresentation R ⊤) (ne : fx R J ≠ ⊥)
    [FiniteDimensional ℂ (fx σ Jv)] (D : Submodule ℂ σ.Y) (le : D ≤ fx σ Jv) :
    ∃ (d : ProjectorPlaceData R J (fun g => i (p g))) (a : Module.End ℂ R.Y), d.T a (Module.finrank ℂ D) ∧ a * a = a ∧
      ∀ y, a y = y ↔ y ∈ up R i D := by
  have top : up R i (⊤ : Submodule ℂ σ.Y) = ⊤ := top_le_iff.1 (le_up P hR hj j0 fun _ => trivial)
  obtain ⟨Λ, L⟩ := lift (M := R) (i := i) hσ
  have t : ∀ y, y ∈ up R i (⊤ : Submodule ℂ σ.Y) := fun y => top ▸ trivial
  have fne : fx σ Jv ≠ ⊥ := fun e => ne (eq_bot_iff.2 fun y hy => by
    have h := L.mem_isotypic_fixed_of_fixed P (t y) hy
    rw [e] at h
    exact (up_le (X := ⊥) fun j _ u hu => by simp [(Submodule.mem_bot ℂ).1 hu]) h)
  obtain ⟨d, h1, h2, -⟩ := exists_placeData P L top fne
  obtain ⟨f, hf⟩ := D.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype D)
  let δ : Module.End ℂ σ.Y := D.subtype ∘ₗ f
  have δm : ∀ u, δ u ∈ D := fun u => (f u).2
  have δi : ∀ u ∈ D, δ u = u := fun u hu => by
    have := LinearMap.congr_fun hf ⟨u, hu⟩
    show (f u).1 = u
    exact congrArg Subtype.val this
  have st : PreservesSubmodule (fx σ Jv) δ := fun u _ => le (δm u)
  have := Submodule.finiteDimensional_of_le le
  have tr : trOn (fx σ Jv) δ = Module.finrank ℂ D := by
    have k := trOn_idem (V := fx σ Jv) (U := D) (P := δ) (B := 1) le (fun y _ => δm y) δi PreservesSubmodule.one
    rw [one_mul] at k
    rw [k, trOn_one]
  refine ⟨d, Λ δ, tr ▸ h2 δ st, ?_, fun y => ⟨fun e => ?_, fun h => ?_⟩⟩
  · rw [← L.mul]
    congr 1
    exact LinearMap.ext fun u => δi _ (δm u)
  · rw [← e]
    exact L.maps (fun u _ => δm u) y (t y)
  · exact (L.congr (B := 1) δi y h).trans (L.one y (t y))
theorem exists_idempotent_fixing_fixed_vectors {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p) (hσ : IsSchurIrreducible σ)
    {j : σ.Y →ₗ[ℂ] R.Y} (hj : j ∈ IntertwinersAlong σ R i) (j0 : j ≠ 0) (hR : IsIrreducibleSubrepresentation R ⊤) (ne : fx R J ≠ ⊥)
    [FiniteDimensional ℂ (fx σ Jv)] :
    ∃ (d : ProjectorPlaceData R J (fun g => i (p g))) (a : Module.End ℂ R.Y), d.T a (Module.finrank ℂ (fx σ Jv)) ∧ a * a = a ∧
      ∀ y ∈ fx R J, (a y = y ↔ y ∈ (⊤ : Submodule ℂ R.Y)) := by
  obtain ⟨d, a, h1, h2, h3⟩ := one_place P hσ hj j0 hR ne (fx σ Jv) le_rfl
  have top : up R i (⊤ : Submodule ℂ σ.Y) = ⊤ := top_le_iff.1 (le_up P hR hj j0 fun _ => trivial)
  obtain ⟨Λ, L⟩ := lift (M := R) (i := i) hσ
  exact ⟨d, a, h1, h2, fun y hy => iff_of_true ((h3 y).2 (L.mem_isotypic_fixed_of_fixed P (top ▸ trivial) hy)) trivial⟩
theorem place_gen {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p) (hσ : IsSchurIrreducible σ)
    {j : σ.Y →ₗ[ℂ] R.Y} (hj : j ∈ IntertwinersAlong σ R i) (j0 : j ≠ 0) (hR : IsIrreducibleSubrepresentation R ⊤) (ne : fx R J ≠ ⊥)
    [FiniteDimensional ℂ (fx σ Jv)] (hv : Fin' Jv) {X : Type} (Λ' : Set X) (s : X → Γ) (χ : X → ℂ) :
    ∃ (d : ProjectorPlaceData R J (fun g => i (p g))) (a : Module.End ℂ R.Y), d.T a (Module.finrank ℂ (gen σ Jv Λ' s χ)) ∧ a * a = a ∧
      ∀ y ∈ fx R J, (a y = y ↔ y ∈ restrictedGenHeckeEigenspace R i Jv Λ' s χ) := by
  obtain ⟨d, a, h1, h2, h3⟩ := one_place P hσ hj j0 hR ne (gen σ Jv Λ' s χ) (gen_le hv)
  have top : up R i (⊤ : Submodule ℂ σ.Y) = ⊤ := top_le_iff.1 (le_up P hR hj j0 fun _ => trivial)
  obtain ⟨Λ, L⟩ := lift (M := R) (i := i) hσ
  exact ⟨d, a, h1, h2, fun y _ => (h3 y).trans (L.gen hv (top ▸ trivial))⟩
theorem tr_fin {P : Type} [Fintype P] {e : P → G → G} (ec : ∀ p q, p ≠ q → ∀ g g', Commute (e p g) (e q g'))
    [FiniteDimensional ℂ (fx R J)] (ne : fx R J ≠ ⊥) (t : P → ℕ) (Q : P → Submodule ℂ R.Y)
    (H : ∀ p, ∃ (d : ProjectorPlaceData R J (e p)) (a : Module.End ℂ R.Y), d.T a (t p) ∧ a * a = a ∧ ∀ y ∈ fx R J, (a y = y ↔ y ∈ Q p))
    (V : Submodule ℂ R.Y) (hV : ∀ y, y ∈ V ↔ y ∈ fx R J ∧ ∀ p, y ∈ Q p) :
    ∃ m : ℕ, 1 ≤ m ∧ Module.finrank ℂ V = m * ∏ p, t p := by
  choose d a h1 h2 h3 using H
  let l := (Finset.univ : Finset P).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have ml : ∀ p, p ∈ l := fun p => Finset.mem_toList.2 (Finset.mem_univ _)
  obtain ⟨m, m1, hm⟩ := tr_G d ec ne l nd
  have hk := hm a (fun p => (t p : ℂ)) fun p _ => h1 p
  refine ⟨m, m1, ?_⟩
  have c : ∀ p q, Commute (a p) (a q) := fun p q => by
    by_cases e : p = q
    · subst e; exact Commute.refl _
    · exact d_comm d ec e (h1 p).1 (h1 q).1
  have st : ∀ p, PreservesSubmodule (fx R J) (a p) := fun p => (d p).st _ (h1 p).1
  have le : V ≤ fx R J := fun y hy => ((hV y).1 hy).1
  have := Submodule.finiteDimensional_of_le le
  have sA := (st_prod a l fun p _ => st p).1
  have k := trOn_idem (B := 1) (P := (l.map a).prod) le (fun y hy => (hV _).2 ⟨sA y hy,
    fun p => (h3 p _ (sA y hy)).1 (LinearMap.congr_fun (prod_abs' a l (ml p) (fun q _ => c p q) (h2 p)) y)⟩)
    (fun y hy => prod_fix a l fun p _ => (h3 p y (le hy)).2 (((hV y).1 hy).2 p)) PreservesSubmodule.one
  rw [one_mul, trOn_one, hk, Finset.prod_map_toList] at k
  have k' : ((m * ∏ p, t p : ℕ) : ℂ) = (Module.finrank ℂ V : ℂ) := by
    rw [← k]; push_cast; ring
  exact (Nat.cast_injective k').symm
section sub
variable {M : Rp G} {N : Submodule ℂ M.Y}
abbrev subrepOfInvariant (M : Rp G) (N : Submodule ℂ M.Y) (h : ∀ g, ∀ y ∈ N, M.π g y ∈ N) : Rp G :=
  ⟨N, { toFun := fun g => (M.π g).restrict (h g)
        map_one' := by ext y; simp
        map_mul' := fun a b => by ext y; simp [Module.End.mul_apply] }⟩
variable (h : ∀ g, ∀ y ∈ N, M.π g y ∈ N)
theorem irr_top (hN : IsIrreducibleSubrepresentation M N) : IsIrreducibleSubrepresentation (subrepOfInvariant M N hN.2.1) ⊤ := by
  refine ⟨fun e => hN.1 (eq_bot_iff.2 fun y hy => ?_), fun _ _ _ => trivial, fun W _ hW => ?_⟩
  · have : (⟨y, hy⟩ : N) ∈ (⊤ : Submodule ℂ N) := trivial
    rw [e, Submodule.mem_bot] at this
    exact (Submodule.mem_bot _).2 (congrArg Subtype.val this)
  · rcases hN.2.2 (W.map N.subtype) (Submodule.map_subtype_le N W) (fun g y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨_, hW g z hz, rfl⟩) with e | e
    · refine .inl (eq_bot_iff.2 fun z hz => ?_)
      have : z.1 ∈ W.map N.subtype := ⟨z, hz, rfl⟩
      rw [e, Submodule.mem_bot] at this
      exact (Submodule.mem_bot _).2 (Subtype.ext this)
    · refine .inr (eq_top_iff.2 fun z _ => ?_)
      have : z.1 ∈ W.map N.subtype := by rw [e]; exact z.2
      obtain ⟨z', hz', e'⟩ := this
      exact (Subtype.ext e' : z' = z) ▸ hz'
theorem mem_fixed_subrep_iff {J : Subgroup G} {y : N} : y ∈ fx (subrepOfInvariant M N h) J ↔ y.1 ∈ fx M J := by
  rw [mem_fx_iff₂, mem_fx_iff₂]
  exact forall₂_congr fun k _ => Subtype.ext_iff
theorem fd_sub {J : Subgroup G} [FiniteDimensional ℂ (fx M J)] : FiniteDimensional ℂ (fx (subrepOfInvariant M N h) J) :=
  Module.Finite.of_injective (N.subtype.restrict (p := fx (subrepOfInvariant M N h) J) (q := fx M J) fun x hx => (mem_fixed_subrep_iff h).1 hx)
    fun x y e => by
      have h := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext h)
theorem ne_sub {J : Subgroup G} (ne : N ⊓ fx M J ≠ ⊥) : fx (subrepOfInvariant M N h) J ≠ ⊥ := by
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 ne
  exact (Submodule.ne_bot_iff _).2 ⟨⟨y, hy.1⟩, (mem_fixed_subrep_iff h).2 hy.2, fun e => y0 (congrArg Subtype.val e)⟩
theorem gen_sub {i : Γ →* G} {Jv : Subgroup Γ} (hv : Fin' Jv) {X : Type} {Λ' : Set X} {s : X → Γ} {χ : X → ℂ}
    {y : N} : y ∈ restrictedGenHeckeEigenspace (subrepOfInvariant M N h) i Jv Λ' s χ ↔ y.1 ∈ restrictedGenHeckeEigenspace M i Jv Λ' s χ :=
  ⟨fun e => gen_map (ρ := rs (subrepOfInvariant M N h) i) (ρ' := rs M i) hv N.subtype (fun _ _ => rfl) e,
    fun e => gen_inj (ρ := rs (subrepOfInvariant M N h) i) (ρ' := rs M i) hv N.subtype (fun _ _ => rfl) N.injective_subtype e⟩
theorem codRestrict_mem_hom_subrep {σ : Rp Γ} {i : Γ →* G} {j : σ.Y →ₗ[ℂ] M.Y} (jN : ∀ y, j y ∈ N)
    (hj : ∀ a y, j (σ.π a y) = M.π (i a) (j y)) : LinearMap.codRestrict N j jN ∈ IntertwinersAlong σ (subrepOfInvariant M N h) i :=
  fun a y => Subtype.ext (hj a y)
theorem codRestrict_ne_zero {Y : Type} [AddCommGroup Y] [Module ℂ Y] {j : Y →ₗ[ℂ] M.Y} (jN : ∀ y, j y ∈ N) (j0 : j ≠ 0) :
    LinearMap.codRestrict N j jN ≠ 0 := fun e => j0 (LinearMap.ext fun y => by
  simpa using congrArg Subtype.val (LinearMap.congr_fun e y))
end sub
theorem fd_of {σ : Rp G} [TopologicalSpace G] (h : SymplecticTransfer.Admis σ.π) {J : Subgroup G} (hJ : IsOpen (J : Set G)) :
    FiniteDimensional ℂ (fx σ J) := by
  obtain ⟨W, w, h⟩ := h.2 J hJ
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => h y (mem_fx_iff₂.1 hy)
theorem adm_of [TopologicalSpace G] {Q : Rp G → Prop}
    (h : (∃ ρ, Q ρ ∧ SymplecticTransfer.Admis ρ.π) ∧ ∀ ρ ρ', Q ρ → Q ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {ρ : Rp G} (hρ : Q ρ) (sm : SymplecticTransfer.Smooth ρ.π) :
    SymplecticTransfer.Admis ρ.π := by
  obtain ⟨⟨ρ', q, a⟩, r⟩ := h
  obtain ⟨e, he⟩ := r ρ ρ' hρ q
  refine ⟨sm, fun J hJ => ?_⟩
  obtain ⟨W, w, hW⟩ := a.2 J hJ
  refine ⟨W.map e.symm.toLinearMap, inferInstance, fun ξ hξ => ⟨e ξ, hW _ fun j hj => ?_, by simp⟩⟩
  rw [← he, hξ j hj]
theorem schur_of_admissible_irreducible [TopologicalSpace G] {ρ : Rp G} (ha : SymplecticTransfer.Admis ρ.π) (hi : SymplecticTransfer.Irred ρ.π) : IsSchurIrreducible ρ :=
  ⟨hi, fun T hT => LocalHarmonicAnalysis.schur_adm ha hi T hT⟩
end UnitaryBaseChange.GenEigenspaceDimension
