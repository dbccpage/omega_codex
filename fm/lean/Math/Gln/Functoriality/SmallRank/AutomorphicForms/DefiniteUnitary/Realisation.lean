import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.AdelicConjugationUnique
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.LocalComponents
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]
abbrev GG (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B] [StarRing B]
  [StarModule E B] : Type := DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA E)
theorem proj_finAdelicUnitaryEquiv (w : Pl E) (g : FiniteAdelicUnitaryGroup₃ E B) : DefiniteUnitaryGroup.prG (UnitaryLift.cA E) w (finAdelicUnitaryEquiv g) = prW w g.1 := rfl
theorem finAdelicUnitaryEquiv_mem_local_iff (w : Pl E) (g : FiniteAdelicUnitaryGroup₃ E B) :
    finAdelicUnitaryEquiv g ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B (UnitaryLift.cA E) w ↔ ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1 := by
  simp only [DefiniteUnitaryGroup.LocalUnitarySubgroup₂, Subgroup.mem_iInf, MonoidHom.mem_ker, Set.mem_ofPred_eq]
  exact ⟨fun h u a b => h u ⟨a, b⟩, fun h u ab => h u ab.1 ab.2⟩
structure IsFormRealisation (M : Rp (FiniteAdelicUnitaryGroup₃ E B)) (Φ : M.Y →ₗ[ℂ] (GG E B → κ → ℂ)) : Prop where
  inj : Function.Injective Φ
  eqv : ∀ x y, Φ (M.π x y) = act t1 (finAdelicUnitaryEquiv x) (Φ y)
def IsIrreducibleUnderTranslation (π : Submodule ℂ (GG E B → κ → ℂ)) : Prop := π ≠ ⊥ ∧ (∀ g, ∀ f ∈ π, act t1 g f ∈ π) ∧
  ∀ π' ≤ π, (∀ g, ∀ f ∈ π', act t1 g f ∈ π') → π' = ⊥ ∨ π' = π
variable {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {Φ : M.Y →ₗ[ℂ] (GG E B → κ → ℂ)} {π : Submodule ℂ (GG E B → κ → ℂ)}
theorem map_comap (hπ : π ≤ LinearMap.range Φ) : (π.comap Φ).map Φ = π := Submodule.map_comap_eq_of_le hπ
theorem irreducible_comap_of_isFormRealisation (h : IsFormRealisation M Φ) (hπ : π ≤ LinearMap.range Φ) (hi : IsIrreducibleUnderTranslation π) : IsIrreducibleSubrepresentation M (π.comap Φ) := by
  refine ⟨fun e => hi.1 ?_, fun g y hy => ?_, fun N' hN' hinv => ?_⟩
  · rw [← map_comap hπ, e, Submodule.map_bot]
  · change Φ _ ∈ π
    rw [h.eqv]; exact hi.2.1 _ _ hy
  · have hle : N'.map Φ ≤ π := Submodule.map_le_iff_le_comap.2 hN'
    rcases hi.2.2 _ hle (fun g f hf => by
      obtain ⟨y, hy, rfl⟩ := hf
      obtain ⟨x, rfl⟩ := finAdelicUnitaryEquiv.surjective g
      exact ⟨_, hinv x y hy, h.eqv x y⟩) with e | e
    · exact .inl (Submodule.map_injective_of_injective h.inj (by rw [e, Submodule.map_bot]))
    · refine .inr ?_
      rw [← e, Submodule.comap_map_eq_of_injective h.inj]
theorem irreducible_map_of_isFormRealisation (h : IsFormRealisation M Φ) {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) : IsIrreducibleUnderTranslation (N.map Φ) := by
  have inv : ∀ g, ∀ f ∈ N.map Φ, act t1 g f ∈ N.map Φ := fun g f hf => by
    obtain ⟨y, hy, rfl⟩ := hf
    obtain ⟨x, rfl⟩ := finAdelicUnitaryEquiv.surjective g
    exact ⟨_, hN.2.1 x y hy, h.eqv x y⟩
  refine ⟨fun e => hN.1 (Submodule.map_injective_of_injective h.inj (by rw [e, Submodule.map_bot])), inv, fun π' hle hinv => ?_⟩
  have hr : π' ≤ LinearMap.range Φ := hle.trans (LinearMap.map_le_range)
  have hc : π'.comap Φ ≤ N := fun y hy => by
    obtain ⟨z, hz, e⟩ := hle hy
    rwa [← h.inj e]
  rcases hN.2.2 _ hc (fun g y hy => by
    change Φ _ ∈ π'
    rw [h.eqv]; exact hinv _ _ hy) with e | e
  · exact .inl (by rw [← map_comap hr, e, Submodule.map_bot])
  · exact .inr (by rw [← map_comap hr, e])
theorem lift (h : IsFormRealisation M Φ) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (j₀ : Y →ₗ[ℂ] (GG E B → κ → ℂ))
    (hj : ∀ y, j₀ y ∈ LinearMap.range Φ) : ∃ j : Y →ₗ[ℂ] M.Y, ∀ y, Φ (j y) = j₀ y :=
  ⟨(LinearEquiv.ofInjective Φ h.inj).symm.toLinearMap ∘ₗ j₀.codRestrict _ hj, fun y => by
    have := (LinearEquiv.ofInjective Φ h.inj).apply_symm_apply ⟨j₀ y, hj y⟩
    exact congrArg Subtype.val this⟩
theorem matrixRepOnFin_apply {G : Type} [Group G] {d : ℕ} (r : G →* Mat d ℂ) (g : G) (y : Fin d → ℂ) :
    (matrixRepOnFin r).π g y = r g *ᵥ y := rfl
theorem good_matrixRepOnFin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ} {r : G →* Mat d ℂ}
    (ho : IsOpen {g | r g = 1}) (hi : WeilDeligneTheory.Irred r) : SymplecticTransfer.Smooth (matrixRepOnFin r).π ∧ SymplecticTransfer.Irred (matrixRepOnFin r).π := by
  refine ⟨fun ξ => isOpen_iff_mem_nhds.2 fun h hh => ?_, ?_, fun W hW => hi.2 W hW⟩
  · have h1 : {g | r g = 1} ∈ 𝓝 (h⁻¹ * h) := by
      rw [inv_mul_cancel]; exact ho.mem_nhds (by simp)
    have h2 : Filter.Tendsto (fun x => h⁻¹ * x) (𝓝 h) (𝓝 (h⁻¹ * h)) := (continuous_const.mul continuous_id).tendsto h
    refine Filter.mem_of_superset (h2 h1) fun x hx => ?_
    have e : r x = r h := by
      have e1 : r (h⁻¹ * x) = 1 := hx
      rw [map_mul] at e1
      have e2 := congrArg (r h * ·) e1
      simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_one] at e2
      exact e2
    show r x *ᵥ ξ = ξ
    rw [e]; exact hh
  · have : Nonempty (Fin d) := ⟨⟨0, hi.1⟩⟩
    show Nontrivial (Fin d → ℂ)
    exact Function.nontrivial
theorem isOpen_ker_and_irred_of_matrixRepOnFin {G : Type} [Group G] [TopologicalSpace G] {d : ℕ} {r : G →* Mat d ℂ}
    (hg : SymplecticTransfer.Smooth (matrixRepOnFin r).π ∧ SymplecticTransfer.Irred (matrixRepOnFin r).π) : IsOpen {g | r g = 1} ∧ WeilDeligneTheory.Irred r := by
  refine ⟨?_, ?_, fun W hW => hg.2.2 W hW⟩
  · have : {g | r g = 1} = ⋂ j : Fin d, {g | (matrixRepOnFin r).π g (Pi.single j 1) = Pi.single j 1} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, matrixRepOnFin_apply]
      refine ⟨fun e j => by rw [e, Matrix.one_mulVec], fun h => ?_⟩
      ext a b
      have := congrFun (h b) a
      simpa [Matrix.one_apply, Pi.single_apply] using this
    rw [this]
    exact isOpen_iInter_of_finite fun j => hg.1 _
  · refine Nat.pos_of_ne_zero fun e => ?_
    subst e
    have : Nontrivial (Fin 0 → ℂ) := hg.2.1
    exact not_subsingleton (Fin 0 → ℂ) inferInstance
variable {N : Submodule ℂ M.Y} {w : Pl E}
theorem locG_of_localJacquetLanglandsComponent (h : IsFormRealisation M Φ) (hπ : π ≤ LinearMap.range Φ) {σ : Rp (GLv (Fin (2 * n + 1)) w)}
    (hl : LocalJacquetLanglandsComponent (C := UnitaryLift.cA E) π w σ) : ∃ ρ, IsSplitLocalComponent₂ M (π.comap Φ) w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ σ := by
  obtain ⟨sc, d, r, ⟨ro, ri⟩, jl, j₀, j0, jπ, jh⟩ := hl
  obtain ⟨j, hj⟩ := lift h j₀ fun y => hπ (jπ y)
  have gd := good_matrixRepOnFin ro ri
  have a0 : j ≠ 0 := fun e => j0 (LinearMap.ext fun y => by rw [← hj, e]; simp)
  have a1 : ∀ y, j y ∈ π.comap Φ := fun y => by
    change Φ _ ∈ π
    rw [hj]; exact jπ y
  have a2 : ∀ g : FiniteAdelicUnitaryGroup₃ E B, (∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1) → ∀ y, j (r (prW w g.1) *ᵥ y) = M.π g (j y) :=
    fun g hg y => by
      apply h.inj
      rw [h.eqv, hj, hj]
      exact jh _ ((finAdelicUnitaryEquiv_mem_local_iff w g).2 hg) y
  exact ⟨matrixRepOnFin r, ⟨gd.1, gd.2, j, a0, a1, a2⟩, sc, d, r, ⟨.refl _ _, fun _ _ => rfl⟩, jl⟩
theorem localJacquetLanglandsComponent_of_locG (h : IsFormRealisation M Φ) {ρ : Rp (LocalisedAlgebra B w)ˣ} {σ : Rp (GLv (Fin (2 * n + 1)) w)}
    (hl : IsSplitLocalComponent₂ M N w ρ) (hj : IsJacquetLanglandsSupercuspidal (n := n) ρ σ) : LocalJacquetLanglandsComponent (C := UnitaryLift.cA E) (N.map Φ) w σ := by
  obtain ⟨s, i, j, j0, jN, jh⟩ := hl
  obtain ⟨sc, d, r, ⟨e, he⟩, jl⟩ := hj
  let t : (Fin d → ℂ) →ₗ[ℂ] ρ.Y := e.symm.toLinearMap
  have ht : ∀ g y, t (r g *ᵥ y) = ρ.π g (t y) := fun g y => by
    have h0 : e (ρ.π g (e.symm y)) = (matrixRepOnFin r).π g y :=
      (he g (e.symm y)).trans (congrArg ((matrixRepOnFin r).π g) (e.apply_symm_apply y))
    exact (LinearEquiv.symm_apply_eq e).2 h0.symm
  have hs : SymplecticTransfer.Smooth (matrixRepOnFin r).π := fun y => by
    have : {g | (matrixRepOnFin r).π g y = y} = {g | ρ.π g (e.symm y) = e.symm y} := Set.ext fun g => by
      simp only [Set.mem_ofPred_eq]
      rw [← e.injective.eq_iff, he, e.apply_symm_apply]
    rw [this]; exact s _
  have hi : SymplecticTransfer.Irred (matrixRepOnFin r).π := by
    refine ⟨e.toEquiv.nontrivial_congr.1 i.1, fun W hW => ?_⟩
    rcases i.2 (W.map e.symm.toLinearMap) (fun g x hx => by
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨_, hW g z hz, ht g z⟩) with a | a
    · exact .inl (Submodule.map_injective_of_injective e.symm.injective (by rw [a, Submodule.map_bot]))
    · refine .inr (eq_top_iff.2 fun z _ => ?_)
      obtain ⟨z', hz', ez⟩ : e.symm z ∈ W.map e.symm.toLinearMap := by rw [a]; trivial
      rwa [← e.symm.injective ez]
  refine ⟨sc, d, r, isOpen_ker_and_irred_of_matrixRepOnFin ⟨hs, hi⟩, jl, Φ ∘ₗ j ∘ₗ t, fun z => j0 (LinearMap.ext fun y => ?_), fun y => ⟨_, jN _, rfl⟩, fun g hg y => ?_⟩
  · have this : Φ (j (t (e y))) = 0 := LinearMap.congr_fun z (e y)
    have e2 : t (e y) = y := e.symm_apply_apply y
    rw [e2] at this
    apply h.inj
    rw [this]; simp
  · obtain ⟨x, rfl⟩ := finAdelicUnitaryEquiv.surjective g
    have hx := jh x ((finAdelicUnitaryEquiv_mem_local_iff w x).1 hg) (t y)
    simp only [LinearMap.comp_apply]
    rw [← h.eqv, ← hx, ht]; rfl
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (act)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ]
abbrev arcOf (A : UnitaryTraceComparison.Arch (2 * n + 1) (E := E) B) (hc : Algebra.IsCentral E B)
    (hd : Module.finrank E B = (2 * n + 1) ^ 2) : Arc (E := E) B (2 * n + 1) where
  I := A.I
  φ := A.φ
  bij := A.bij
  ψ := A.ψ
  scal := A.scal
  sg _ _ := 1
  adj i b := by simp [A.adj, Matrix.diagonal_one]
  central := hc
  simple := inferInstance
  dim := hd
variable {A : UnitaryTraceComparison.Arch (2 * n + 1) (E := E) B} {hc : Algebra.IsCentral E B} {hd : Module.finrank E B = (2 * n + 1) ^ 2}
abbrev archWeightOf (l : HighestWeightDatum A) (hc : Algebra.IsCentral E B) (hd : Module.finrank E B = (2 * n + 1) ^ 2) :
    AlgebraicWeight (arcOf A hc hd) := ⟨l.a, l.anti, l.cj, l.d, l.ξ, l.hw⟩
def toUnitaryElem (γ : UnitarySubgroupOfUnits B) : unitary B := ⟨γ.1.val, by
  have h : star γ.1 * γ.1 = 1 := γ.2
  have h1 : star (γ.1.val) * γ.1.val = 1 := congrArg Units.val h
  have h2 : γ.1.val * star γ.1.val = 1 := by
    have h3 : γ.1 * star γ.1 = 1 := by rw [eq_inv_of_mul_eq_one_left h, mul_inv_cancel]
    exact congrArg Units.val h3
  exact Unitary.mem_iff.2 ⟨h1, h2⟩⟩
def ofUnitaryElem (x : unitary B) : UnitarySubgroupOfUnits B := ⟨Unitary.toUnits x, Units.ext (Unitary.mem_iff.1 x.2).1⟩
theorem toUn_ofUn_eq_self (x : unitary B) : toUnitaryElem (ofUnitaryElem x) = x := rfl
theorem ofUn_toUn_eq_self (γ : UnitarySubgroupOfUnits B) : ofUnitaryElem (toUnitaryElem γ) = γ := Subtype.ext (Units.ext rfl)
theorem unitary_toUnits_toUn_eq_val (γ : UnitarySubgroupOfUnits B) : Unitary.toUnits (toUnitaryElem γ) = γ.1 := Units.ext rfl
theorem rho_eq (l : HighestWeightDatum A) (γ : UnitarySubgroupOfUnits B) : (archWeightOf l hc hd).ρ γ = l.ρ (toUnitaryElem γ) := by
  ext a b
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : (l.ξ i).comp (((arcOf A hc hd).gl i).comp (UnitarySubgroupOfUnits B).subtype) γ =
      (l.ξ i).comp ((Units.map (A.ψ i).toMonoidHom).comp Unitary.toUnits) (toUnitaryElem γ) := by
    simp only [MonoidHom.comp_apply, unitary_toUnits_toUn_eq_val]; rfl
  exact congrFun (congrFun e _) _
theorem finAdelicUnitaryEquiv_rational_mul (γ : UnitarySubgroupOfUnits B) (g : FiniteAdelicUnitaryGroup₃ E B) : finAdelicUnitaryEquiv (rationalUnitaryInclusion γ * g) = DefiniteUnitaryGroup.jG B (UnitaryLift.cA E) (toUnitaryElem γ) * finAdelicUnitaryEquiv g := by
  rw [map_mul]; congr 1; exact Subtype.ext (Units.ext rfl)
def phiOf (M : Rp (FiniteAdelicUnitaryGroup₃ E B)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E B → κ → ℂ)) : M.Y →ₗ[ℂ] (GG E B → κ → ℂ) :=
  LinearMap.funLeft ℂ (κ → ℂ) finAdelicUnitaryEquiv.symm ∘ₗ i
theorem phiOf_apply (M : Rp (FiniteAdelicUnitaryGroup₃ E B)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E B → κ → ℂ)) (y) (g : FiniteAdelicUnitaryGroup₃ E B) :
    phiOf M i y (finAdelicUnitaryEquiv g) = i y g := by
  simp [phiOf, LinearMap.funLeft]
theorem act_t1 (u : GG E B) (F : GG E B → κ → ℂ) (g) : act t1 u F g = F (g * u) := by
  simp [act, t1]
theorem isFormRealisation_of_injective {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E B → κ → ℂ)} (h1 : Function.Injective i)
    (h2 : ∀ x y g, i (M.π x y) g = i y (g * x)) : IsFormRealisation M (phiOf M i) where
  inj y y' e := h1 (funext fun g => by rw [← phiOf_apply, ← phiOf_apply, e])
  eqv x y := funext fun g => by
    obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
    rw [phiOf_apply, h2, act_t1, ← map_mul, phiOf_apply]
theorem algebraicAutomorphicForms_eq_range (l : HighestWeightDatum A) {M : Rp (FiniteAdelicUnitaryGroup₃ E B)} {i} (h : IsAlgebraicAutomorphicSpace (archWeightOf l hc hd) M i) :
    AlgebraicAutomorphicForms (UnitaryLift.cA E) l = LinearMap.range (phiOf M i) := by
  have key : {F : GG E B → l.κ → ℂ | (∀ γ g, F (DefiniteUnitaryGroup.jG B (UnitaryLift.cA E) γ * g) = l.ρ γ *ᵥ F g) ∧
      ∃ U : Subgroup (GG E B), IsOpen (U : Set (GG E B)) ∧ ∀ u ∈ U, act t1 u F = F} =
      (LinearMap.range (phiOf M i) : Set _) := by
    ext F
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨h1, U, ho, hU⟩
      obtain ⟨y, hy⟩ := (h.2.1 (F ∘ finAdelicUnitaryEquiv)).2 ⟨fun γ g => by
        simp only [Function.comp_apply]
        rw [finAdelicUnitaryEquiv_rational_mul, h1, rho_eq], U.comap finAdelicUnitaryEquiv.toMulEquiv.toMonoidHom, ho.preimage finAdelicUnitaryEquiv.continuous,
        fun u hu g => by
          simp only [Function.comp_apply, map_mul]
          have := congrFun (hU _ hu) (finAdelicUnitaryEquiv g)
          rwa [act_t1] at this⟩
      refine ⟨y, funext fun g => ?_⟩
      obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
      rw [phiOf_apply, hy]; rfl
    · rintro ⟨y, rfl⟩
      obtain ⟨c1, U, ho, hU⟩ := (h.2.1 (i y)).1 ⟨y, rfl⟩
      refine ⟨fun x g => ?_, U.comap finAdelicUnitaryEquiv.symm.toMulEquiv.toMonoidHom, ho.preimage finAdelicUnitaryEquiv.symm.continuous,
        fun u hu => funext fun g => ?_⟩
      · obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
        have := c1 (ofUnitaryElem x) g
        rw [rho_eq, toUn_ofUn_eq_self] at this
        rw [phiOf_apply, ← this, ← phiOf_apply, finAdelicUnitaryEquiv_rational_mul, toUn_ofUn_eq_self]
      · obtain ⟨g, rfl⟩ := finAdelicUnitaryEquiv.surjective g
        obtain ⟨u, rfl⟩ := finAdelicUnitaryEquiv.surjective u
        rw [act_t1, ← map_mul, phiOf_apply, phiOf_apply]
        have hu' : finAdelicUnitaryEquiv.symm (finAdelicUnitaryEquiv u) ∈ U := hu
        rw [ContinuousMulEquiv.symm_apply_apply] at hu'
        exact hU u hu' g
  rw [AlgebraicAutomorphicForms, key, Submodule.span_coe_eq_restrictScalars]
  rfl
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup
open AutomorphyLiftingStatement (AdConj conjPlace cPl_cPl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : Frame N B C S} {w : Pl E}
theorem localUnitaryGroup_conjPlace (w : Pl E) : LocalUnitarySubgroup₂ B C (conjPlace E w) = LocalUnitarySubgroup₂ B C w := by
  ext g
  simp only [LocalUnitarySubgroup₂, Subgroup.mem_iInf, Set.mem_ofPred_eq, cPl_cPl]
  exact ⟨fun h u a => h u ⟨a.2, a.1⟩, fun h u a => h u ⟨a.2, a.1⟩⟩
theorem exists_localConjugation (C : AdConj E) (w : Pl E) : ∃ e, IsInducedByConjugation E C w e :=
  ⟨{ toFun := cw C rfl, invFun := cw C (cPl_cPl w), left_inv := localConj_localConj₂ C rfl _, right_inv := localConj_localConj₂ C _ rfl,
     map_mul' := map_mul _, map_add' := map_add _ }, valuation_localConj C rfl, fun x => c_apply C rfl x⟩
theorem jacquetLanglands_of_isStar (H : FrameFacts F) (Nf : ReducedNormProperties N E B) (hn : 0 < N) (ne : conjPlace E w ≠ w) {e} (hc : IsInducedByConjugation E C w e)
    {θ : (LocalisedAlgebra B w)ˣ → ℂ} {θ' : (LocalisedAlgebra B (conjPlace E w))ˣ → ℂ}
    (hθ : ∀ g ∈ LocalUnitarySubgroup₂ B C w, θ' (prG C _ g) = θ (prG C w g)) {σ : Rp (GLv (Fin N) w)} {σ' : Rp (GLv (Fin N) (conjPlace E w))}
    (hs : IsStar e σ σ') (h : SimpleTraceFormula.JLs (v := w) θ σ) : SimpleTraceFormula.JLs (v := conjPlace E w) θ' σ' := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun g g' m => ?_⟩
  let Φ := conjInverseTransposeEquiv (n := N) e hc.1
  obtain ⟨g, rfl⟩ := Φ.surjective g
  obtain ⟨ι, -, i2, h1, -⟩ := H.iota (conjPlace E w) (by rw [cPl_cPl]; exact ne.symm)
  have ce : ∀ a, cw C rfl a = e.toRingHom a := fun a => by
    have := c_apply C (w := w) rfl (singleTerm₂ w a)
    rw [hc.2, singleAdele_apply_self] at this; exact this.symm
  have d : localDagger C rfl (prG C w (ι g') : LocalisedAlgebra B w) = (g'⁻¹ : (LocalisedAlgebra B (conjPlace E w))ˣ) := by
    rw [coe_unitaryComponent, ← pr_dagger_eq_localDagger, dagger_eq_inv_of_unitary, ← coe_unitaryComponent, map_inv, h1]
  have m' := m.inv Nf hn
  have : Match g (prG C w (ι g')) := by
    refine .of Nf hn m.dim ?_ fun r hr => ?_
    · exact (separable_map e.toRingHom).1 (charpoly_conjInverseTransposeEquiv_inv e hc.1 g ▸ m'.1)
    · rw [← map_dvd_map' e.toRingHom]
      refine charpoly_conjInverseTransposeEquiv_inv e hc.1 g ▸ m'.2.dvd hn m'.1 ?_
      rw [← d, ← localDagger_aeval C rfl _ ce, hr, map_zero]
  have := (h _ _ this).tr Φ (.refl ℂ) f.toAddEquiv (fun z y => f.map_smul z y)
    (.of_forall fun k y => (hf k y).symm) (c := 1) (g' := Φ g) fun y => by rw [one_smul]; exact (hf g y).symm
  have hg' : ι g' ∈ LocalUnitarySubgroup₂ B C w := by rw [← localUnitaryGroup_conjPlace, ← i2]; exact ⟨_, rfl⟩
  rwa [one_mul, ← hθ _ hg', h1] at this
theorem blk_rev {N : ℕ} (c c₂ a b : Fin N) (hc : c₂.val + c.val + 2 = N)
    (l : (if a ≤ c then (1 : ℤ) else 0) ≤ if b ≤ c then 1 else 0) :
    (if Fin.rev b ≤ c₂ then (1 : ℤ) else 0) ≤ if Fin.rev a ≤ c₂ then 1 else 0 := by
  have ha := Fin.val_rev a
  have hb := Fin.val_rev b
  have ha' := a.2
  have hb' := b.2
  simp only [Fin.le_def] at l ⊢
  split_ifs at l ⊢ <;> omega
theorem sc_star {u : Pl E} (e : Ew E w ≃+* Ew E u) (he : ∀ x, Valued.v (e x) = Valued.v x)
    {σ : Rp (GLv (Fin N) w)} {σ' : Rp (GLv (Fin N) u)} (hs : IsStar e σ σ') (sc : AutomorphicRepresentationsGL.SC σ) : AutomorphicRepresentationsGL.SC σ' := by
  obtain ⟨f, hf⟩ := hs
  obtain ⟨n0, ⟨sm, ir⟩, cu⟩ := sc
  let Φ := conjInverseTransposeEquiv (n := N) e he
  have hf' : ∀ g y, f (σ.π g y) = σ'.π (Φ g) (f y) := hf
  refine ⟨n0, ⟨fun ξ => ?_, ?_, fun W hW => ?_⟩, fun c ⟨b, hb⟩ y => ?_⟩
  · have : {h | σ'.π h ξ = ξ} = Φ.symm ⁻¹' {g | σ.π g (f.symm ξ) = f.symm ξ} := Set.ext fun h => by
      obtain ⟨g, rfl⟩ := Φ.surjective h
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ContinuousMulEquiv.symm_apply_apply]
      rw [← f.injective.eq_iff, hf', f.apply_symm_apply]
    rw [this]
    exact (sm _).preimage Φ.symm.continuous
  · exact f.toEquiv.nontrivial_congr.1 ir.1
  · rcases ir.2 (W.comap f.toLinearMap) (fun g x hx => by
      change f _ ∈ W
      rw [hf']; exact hW _ _ hx) with a | a
    · refine .inl (eq_bot_iff.2 fun z hz => ?_)
      have : f.symm z ∈ W.comap f.toLinearMap := by
        change f _ ∈ W
        rwa [f.apply_symm_apply]
      rw [a, Submodule.mem_bot] at this
      rw [Submodule.mem_bot, ← f.apply_symm_apply z, this, map_zero]
    · refine .inr (eq_top_iff.2 fun z _ => ?_)
      have : f.symm z ∈ W.comap f.toLinearMap := by rw [a]; trivial
      have h2 : f (f.symm z) ∈ W := this
      rwa [f.apply_symm_apply] at h2
  · have hcb : c.val + 1 < N := by have := Fin.lt_def.1 hb; omega
    let c₂ : Fin N := Fin.rev ⟨c.val + 1, hcb⟩
    have h2 := cu c₂ ⟨Fin.rev c, Fin.lt_def.2 (by simp only [c₂, Fin.val_rev]; omega)⟩ (f.symm y)
    have h3 := Submodule.mem_map_of_mem (f := f.toLinearMap) h2
    rw [Submodule.map_span] at h3
    have h4 : f.toLinearMap (f.symm y) = y := f.apply_symm_apply y
    rw [h4] at h3
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨_, ⟨v, hv, y', rfl⟩, rfl⟩
    refine ⟨Φ v, ?_, f y', ?_⟩
    · refine SymplecticTransfer.mem_unipotentRadicalGL.2 fun a b l => ?_
      have hv' := (SymplecticTransfer.unipotentRadicalGL _ _).inv_mem hv
      have h5 := SymplecticTransfer.mem_unipotentRadicalGL.1 hv' (Fin.rev b) (Fin.rev a) (blk_rev c c₂ a b (by simp only [c₂, Fin.val_rev]; omega) l)
      have e1 : (Φ v).val a b = e ((v⁻¹).val (Fin.rev b) (Fin.rev a)) := by
        change (SymplecticTransfer.starGL _).val a b = _
        rw [SymplecticTransfer.starGL_val, ← map_inv]; rfl
      rw [e1, h5]
      by_cases hab : a = b
      · subst hab; simp
      · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne (fun q => hab (Fin.rev_injective q).symm), map_zero]
    · simp only [LinearEquiv.coe_coe, map_sub]
      rw [hf']
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup
open AutomorphyLiftingStatement (AdConj conjPlace cPl_cPl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : Frame N B C S} {w : Pl E} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem star_ex {u : Pl E} (e : Ew E w ≃+* Ew E u) (he : ∀ x, Valued.v (e x) = Valued.v x) (σ : Rp (GLv (Fin N) w)) :
    ∃ σ', IsStar e σ σ' :=
  ⟨⟨σ.Y, σ.π.comp (conjInverseTransposeEquiv (n := N) e he).symm.toMulEquiv.toMonoidHom⟩, .refl _ _, fun g y =>
    congrArg (fun g => σ.π g y) ((conjInverseTransposeEquiv (n := N) e he).symm_apply_apply g).symm⟩
theorem localJacquetLanglandsComponent_of_isStar (H : FrameFacts F) (Nf : ReducedNormProperties N E B) (hn : 0 < N) (ne : conjPlace E w ≠ w) {e} (hc : IsInducedByConjugation E C w e)
    {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {σ : Rp (GLv (Fin N) w)} {σ' : Rp (GLv (Fin N) (conjPlace E w))}
    (hs : IsStar e σ σ') (hl : LocalJacquetLanglandsComponent (C := C) π w σ) : LocalJacquetLanglandsComponent (C := C) π (conjPlace E w) σ' := by
  obtain ⟨sc, d, r, ⟨ro, ri⟩, jl, j, j0, jπ, jh⟩ := hl
  obtain ⟨ι, ic, i2, i1, -⟩ := H.iota (conjPlace E w) (by rw [cPl_cPl]; exact ne.symm)
  obtain ⟨ι₂, -, j2, j1, -⟩ := H.iota w ne
  let θ : (LocalisedAlgebra B (conjPlace E w))ˣ →* (LocalisedAlgebra B w)ˣ := (prG C w).comp ι
  have θs : Function.Surjective θ := fun b => by
    have h : ι₂ b ∈ LocalUnitarySubgroup₂ B C (conjPlace E w) := by rw [localUnitaryGroup_conjPlace, ← j2]; exact ⟨b, rfl⟩
    rw [← i2] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by simp [θ, ha, j1]⟩
  have θc : Continuous θ := (H.projectionContinuous₂ w).comp ic
  have hpr : ∀ g ∈ LocalUnitarySubgroup₂ B C w, θ (prG C (conjPlace E w) g) = prG C w g := fun g hg => by
    have h : g ∈ ι.range := by rw [i2, localUnitaryGroup_conjPlace]; exact hg
    obtain ⟨a, rfl⟩ := h
    simp [θ, i1]
  let r' := r.comp θ
  refine ⟨sc_star e hc.1 hs sc, d, r', ⟨ro.preimage θc, ri.1, fun W hW => ri.2 W fun g v hv => ?_⟩, ?_, j, j0, jπ,
    fun g hg y => ?_⟩
  · obtain ⟨a, rfl⟩ := θs g
    exact hW a v hv
  · exact jacquetLanglands_of_isStar H Nf hn ne hc (θ := fun g => (r g).trace) (θ' := fun g => (r' g).trace)
      (fun g hg => by simp only [r', MonoidHom.comp_apply, hpr g hg]) hs jl
  · have hg' : g ∈ LocalUnitarySubgroup₂ B C w := localUnitaryGroup_conjPlace (B := B) (C := C) w ▸ hg
    have e1 : r' (prG C (conjPlace E w) g) = r (prG C w g) := by simp only [r', MonoidHom.comp_apply, hpr g hg']
    rw [e1]; exact jh g hg' y
end DefiniteUnitaryForms₃
end UnitaryBaseChange
end
end
