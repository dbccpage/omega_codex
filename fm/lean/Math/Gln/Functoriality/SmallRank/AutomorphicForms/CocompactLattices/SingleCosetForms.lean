import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.UnitaryLattice
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
section
open scoped Topology Classical Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
section fo
variable {G Γ κ : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ] {j : Γ →* G} {ρ : Γ →* Matrix κ κ ℂ}
  {U : Subgroup G}
def SingleCosetForm (j : Γ →* G) (ρ : Γ →* Matrix κ κ ℂ) (U : Subgroup G) (ξ : κ → ℂ) (φ : G → ℂ) (g : G) : κ → ℂ :=
  if h : ∃ γ, (j γ)⁻¹ * g ∈ U then φ ((j h.choose)⁻¹ * g) • (ρ h.choose *ᵥ ξ) else 0
variable (hU : ∀ γ, j γ ∈ U → γ = 1) (ξ : κ → ℂ) (φ : G → ℂ)
include hU
theorem uniq_γ {g : G} {γ γ' : Γ} (h : (j γ)⁻¹ * g ∈ U) (h' : (j γ')⁻¹ * g ∈ U) : γ = γ' := by
  have := hU (γ⁻¹ * γ') (by
    have e : j (γ⁻¹ * γ') = ((j γ)⁻¹ * g) * ((j γ')⁻¹ * g)⁻¹ := by rw [map_mul, map_inv]; group
    rw [e]
    exact mul_mem h (inv_mem h'))
  exact (mul_right_injective γ⁻¹) (by simpa using this.symm)
theorem singleCosetForm_apply (γ : Γ) {u : G} (hu : u ∈ U) : SingleCosetForm j ρ U ξ φ (j γ * u) = φ u • (ρ γ *ᵥ ξ) := by
  have h : ∃ γ', (j γ')⁻¹ * (j γ * u) ∈ U := ⟨γ, by simpa using hu⟩
  have e : h.choose = γ := uniq_γ hU h.choose_spec (by simpa using hu)
  rw [SingleCosetForm, dif_pos h, e]
  simp
theorem Fo_eq_zero_of_notMem {g : G} (h : ∀ γ, (j γ)⁻¹ * g ∉ U) : SingleCosetForm j ρ U ξ φ g = 0 := by
  rw [SingleCosetForm, dif_neg (by push Not; exact h)]
theorem Fo_mul_left_eq_mulVec (γ : Γ) (g : G) : SingleCosetForm j ρ U ξ φ (j γ * g) = ρ γ *ᵥ SingleCosetForm j ρ U ξ φ g := by
  by_cases h : ∃ γ', (j γ')⁻¹ * g ∈ U
  · obtain ⟨γ', hγ'⟩ := h
    have e : g = j γ' * ((j γ')⁻¹ * g) := by group
    rw [e, ← mul_assoc, ← map_mul, singleCosetForm_apply hU _ _ _ hγ', singleCosetForm_apply hU _ _ _ hγ', map_mul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  · push Not at h
    rw [Fo_eq_zero_of_notMem hU _ _ h, Fo_eq_zero_of_notMem hU _ _ fun γ' => ?_, Matrix.mulVec_zero]
    have := h (γ⁻¹ * γ')
    simpa [mul_assoc, map_mul] using this
theorem Fo_mul_right_of_mem {u₀ : G} (h₀ : u₀ ∈ U) (g : G) : SingleCosetForm j ρ U ξ φ (g * u₀) = SingleCosetForm j ρ U ξ (fun u => φ (u * u₀)) g := by
  by_cases h : ∃ γ', (j γ')⁻¹ * g ∈ U
  · obtain ⟨γ', hγ'⟩ := h
    have e : g = j γ' * ((j γ')⁻¹ * g) := by group
    rw [e, mul_assoc, singleCosetForm_apply hU _ _ _ (mul_mem hγ' h₀), singleCosetForm_apply hU _ _ _ hγ']
  · push Not at h
    rw [Fo_eq_zero_of_notMem hU _ _ h, Fo_eq_zero_of_notMem hU _ _ fun γ' m => h γ' ?_]
    have := mul_mem m (inv_mem h₀)
    simpa [mul_assoc] using this
theorem Fo_congr_of_eqOn {φ φ' : G → ℂ} (e : ∀ u ∈ U, φ u = φ' u) : SingleCosetForm j ρ U ξ φ = SingleCosetForm j ρ U ξ φ' := funext fun g => by
  by_cases h : ∃ γ', (j γ')⁻¹ * g ∈ U
  · obtain ⟨γ', hγ'⟩ := h
    have e' : g = j γ' * ((j γ')⁻¹ * g) := by group
    rw [e', singleCosetForm_apply hU _ _ _ hγ', singleCosetForm_apply hU _ _ _ hγ', e _ hγ']
  · push Not at h
    rw [Fo_eq_zero_of_notMem hU _ _ h, Fo_eq_zero_of_notMem hU _ _ h]
theorem Fo_fun_add (φ' : G → ℂ) : SingleCosetForm j ρ U ξ (fun u => φ u + φ' u) = SingleCosetForm j ρ U ξ φ + SingleCosetForm j ρ U ξ φ' := funext fun g => by
  by_cases h : ∃ γ', (j γ')⁻¹ * g ∈ U
  · obtain ⟨γ', hγ'⟩ := h
    have e' : g = j γ' * ((j γ')⁻¹ * g) := by group
    rw [e', Pi.add_apply, singleCosetForm_apply hU _ _ _ hγ', singleCosetForm_apply hU _ _ _ hγ', singleCosetForm_apply hU _ _ _ hγ', add_smul]
  · push Not at h
    rw [Pi.add_apply, Fo_eq_zero_of_notMem hU _ _ h, Fo_eq_zero_of_notMem hU _ _ h, Fo_eq_zero_of_notMem hU _ _ h, add_zero]
theorem Fo_const_mul_eq_smul (c : ℂ) : SingleCosetForm j ρ U ξ (fun u => c * φ u) = c • SingleCosetForm j ρ U ξ φ := funext fun g => by
  by_cases h : ∃ γ', (j γ')⁻¹ * g ∈ U
  · obtain ⟨γ', hγ'⟩ := h
    have e' : g = j γ' * ((j γ')⁻¹ * g) := by group
    rw [e', Pi.smul_apply, singleCosetForm_apply hU _ _ _ hγ', singleCosetForm_apply hU _ _ _ hγ', mul_smul]
  · push Not at h
    rw [Pi.smul_apply, Fo_eq_zero_of_notMem hU _ _ h, Fo_eq_zero_of_notMem hU _ _ h, smul_zero]
end fo
section occ
variable {H G1 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] {j1 : G1 →* H} {p : H →* G1}
theorem exists_occurs_equivariant_map (hs : LocA.Spl j1 p) {M : AutomorphicComparison.Rp H} {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hM : IsSmoothAdmissibleUnitarisable M) {X : Type}
    [AddCommGroup X] [Module ℂ X] (t : X →ₗ[ℂ] M.Y) (tN : ∀ x, t x ∈ N) {x₀ : X} (h0 : t x₀ ≠ 0) (J : Subgroup G1)
    (r : G1 → X →ₗ[ℂ] X) (hJ : ∀ k ∈ J, ∀ x, t (r k x) = M.π (j1 k) (t x)) :
    ∃ ρ : AutomorphicComparison.Rp G1, LocA.OccursAlong j1 M N ρ ∧ ∃ t' : X →ₗ[ℂ] ρ.Y, t' ≠ 0 ∧ ∀ k ∈ J, ∀ x, t' (r k x) = ρ.π k (t' x) := by
  obtain ⟨ip, i1, i2, i3⟩ := hM.2.2
  let τ := LocA.invariantSubrepresentation₂ M N hN.2.1
  let ipN : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ := (ip.comp N.subtype).compl₂ N.subtype
  have pd : LocalHarmonicAnalysis.PD ipN := ⟨fun x hx => i1 x.1 (by simpa using hx), fun x y => i2 x.1 y.1⟩
  have inv : ∀ g x y, ipN (τ g x) (τ g y) = ipN x y := fun g x y => i3 g x.1 y.1
  obtain ⟨⟨U, _, _, υ, u1, u2⟩, h2⟩ := LocalHarmonicAnalysis.smoothFlathProperty_holds _ _ _ _ hs.fl2 N τ ipN (LocA.sub_adm M N hN hM) (LocA.sub_irr M N hN) pd inv
  obtain ⟨ipU, ipH, pk⟩ := h2 U υ u1 u2
  obtain ⟨T, hT, T0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u2
  let y : N := ⟨t x₀, tN x₀⟩
  obtain ⟨m, ι, q, -, q1, -, -, q4⟩ := pk.split {y}
  have q4' := q4 y (by simp)
  obtain ⟨a, ha⟩ : ∃ a, q a y ≠ 0 := by
    by_contra h
    push Not at h
    have e0 : y = 0 := q4'.symm.trans (by simp [h])
    exact h0 (congrArg Subtype.val e0)
  refine ⟨⟨U, υ⟩, ⟨pk.admU.1, u1, N.subtype ∘ₗ T, fun e => T0 ?_, fun y => (T y).2, fun a y => ?_⟩,
    q a ∘ₗ LinearMap.codRestrict N t tN, fun e => ha ?_, fun k hk x => ?_⟩
  · exact LinearMap.ext fun y => Subtype.ext (by simpa using LinearMap.congr_fun e y)
  · show (T (υ a y)).1 = _; rw [hT a y]; rfl
  · exact LinearMap.congr_fun e x₀
  · show q a _ = υ k (q a _)
    rw [← q1]
    congr 1
    exact Subtype.ext (hJ k hk x)
end occ
section ss
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : AutomorphicComparison.Rp G}
theorem ex_irr (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hM : IsSmoothAdmissibleUnitarisable M) {m : M.Y} (m0 : m ≠ 0) :
    ∃ N p, IsIrreducibleSubrepresentation M N ∧ UnitaryDescentAscent.Eqv M p ∧ (∀ y, p y ∈ N) ∧ p m ≠ 0 := by
  have S := UnitaryDescentAscent.ss lg hM
  let Y : Submodule ℂ M.Y := Submodule.span ℂ (Set.range fun g => M.π g m)
  have iY : UnitaryDescentAscent.IsInvariantSubmodule M Y := fun g y hy => by
    refine Submodule.span_induction (p := fun y _ => M.π g y ∈ Y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨g * h, by simp⟩
    · simp
    · intro a b _ _ ha hb; simpa using add_mem ha hb
    · intro c a _ ha; simpa using Submodule.smul_mem _ c ha
  have mY : m ∈ Y := Submodule.subset_span ⟨1, by simp⟩
  obtain ⟨N, le, hN⟩ := S.2 Y iY (fun e => m0 ((Submodule.eq_bot_iff _).1 e m mY))
  obtain ⟨p, a, b, c⟩ := S.1 N hN.2.1
  refine ⟨N, p, hN, a, b, fun e => hN.1 ((Submodule.eq_bot_iff _).2 fun y hy => ?_)⟩
  have k : Y ≤ LinearMap.ker p := Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩
    show p _ = 0
    rw [a, e, map_zero])
  rw [← c y hy]
  exact k (le hy)
end ss
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CocompactLatticeForms
open InertHeckeOperators AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅)
theorem mem_spherical_iff_inclusion_mem_integral {v : V E} (hv : ¬ Split v) (s : LocalOddUnitary n v) : s ∈ UnitaryLift.OddUnitaryIntegralPoints n v ↔ inG s ∈ IntegralLevelSubgroup n v := by
  rw [mem_integralLevelSubgroup_of_inert hv (chosenPlaceAbove₂ v), ev'_mem]
  constructor
  · intro h
    exact Subgroup.mem_iInf.1 h (chosenPlaceAbove₂ v)
  · intro h
    refine Subgroup.mem_iInf.2 fun u => ?_
    have e : u = chosenPlaceAbove₂ v := Subtype.ext (inert_eq hv u.2 (chosenPlaceAbove₂ v).2)
    subst e; exact h
theorem loc_inj (w : Pl E) {b : 𝔅ˣ} (h : prW w (rat (E := E) b) = 1) : b = 1 := by
  have h1 : (1 : Fv E w) ⊗ₜ[E] b.val = (1 : Fv E w) ⊗ₜ[E] (1 : 𝔅) := by
    have := congrArg Units.val h
    simpa [prW, rat, Algebra.TensorProduct.one_def] using this
  let e := Module.finBasis E 𝔅
  refine Units.ext (e.ext_elem fun k => (algebraMap E (Fv E w)).injective ?_)
  have := congrArg (fun z => (e.baseChange (Fv E w)).repr z k) h1
  simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using this
def IntegralUnitSubgroup : Subgroup (FiniteAdelicUnits₃ E 𝔅) := ⨅ w, (Z.K w).comap (prW w)
theorem mem_integralUnitSubgroup {x : FiniteAdelicUnits₃ E 𝔅} : x ∈ IntegralUnitSubgroup Z ↔ ∀ w, prW w x ∈ Z.K w := by simp [IntegralUnitSubgroup, Subgroup.mem_iInf]
theorem ex_lvl (hs : ∀ i a, A.sg i a = 1) (T : Finset (Pl E)) (w₀ : Pl E) (hT : ∀ w ∈ T, cP w ≠ w ∧ cP w ∉ T)
    (hw₀ : cP w₀ ≠ w₀) (h1 : w₀ ∉ T) (h2 : cP w₀ ∉ T) :
    ∃ U : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅), IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧ IsCompact (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧ (∀ γ, rationalUnitaryInclusion γ ∈ U → γ = 1) ∧
      (∀ v (hv : ¬ Split v), ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, iG Z hv k ∈ U) ∧
      ∀ w (hw : cP w ≠ w), w ∈ T → ∀ k ∈ Z.K w, LocB.jG Z w hw k ∈ U := by
  have hop := Z.lev Z.K (fun w => ⟨Z.K_open w, le_rfl⟩) (.of_forall fun _ => rfl)
  have eH : (IntegralUnitSubgroup Z : Set (FiniteAdelicUnits₃ E 𝔅)) = {x | ∀ w, prW w x ∈ Z.K w} := Set.ext fun x => mem_integralUnitSubgroup Z
  rw [← eH] at hop
  let U₀ : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅) := (IntegralUnitSubgroup Z).subgroupOf (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅))
  have m0 : ∀ x : FiniteAdelicUnitaryGroup₃ E 𝔅, x ∈ U₀ ↔ ∀ u, prW u x.1 ∈ Z.K u := fun x => Iff.trans Subgroup.mem_subgroupOf (mem_integralUnitSubgroup Z)
  have o₀ : IsOpen (U₀ : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := hop.1.preimage continuous_subtype_val
  have c₀ : IsCompact (U₀ : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) :=
    (Sf.isClosed_unitarySubgroupOfUnits (E := E) (𝔅 := 𝔅)).isClosedEmbedding_subtypeVal.isCompact_preimage hop.2
  have L := lat A (by omega) hs
  let S := (L.disc _ c₀).toFinset
  have spl := LocB.localSplitting_unitary_split Z hw₀
  let jw := LocB.jG Z w₀ hw₀
  let pw : FiniteAdelicUnitaryGroup₃ E 𝔅 →* (LocalisedAlgebra 𝔅 w₀)ˣ := LocB.pG w₀
  let B : Finset (FiniteAdelicUnitaryGroup₃ E 𝔅) := (S.filter (· ≠ 1)).image fun γ => jw (pw (rationalUnitaryInclusion γ))
  have oO : IsOpen (jw ⁻¹' (B : Set (FiniteAdelicUnitaryGroup₃ E 𝔅))ᶜ) := (B.finite_toSet.isClosed.isOpen_compl).preimage spl.c1
  have one : (1 : (LocalisedAlgebra 𝔅 w₀)ˣ) ∈ jw ⁻¹' (B : Set (FiniteAdelicUnitaryGroup₃ E 𝔅))ᶜ := fun hB => by
    obtain ⟨γ, hγ, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB)
    have e1 : pw (rationalUnitaryInclusion γ) = 1 := by
      have := congrArg pw e
      rw [map_one, map_one] at this
      rwa [spl.pj] at this
    exact (Finset.mem_filter.1 hγ).2 (Subtype.ext (loc_inj w₀ e1))
  obtain ⟨J, oJ, cJ, sJ⟩ := spl.lg1 _ (oO.mem_nhds one)
  refine ⟨U₀ ⊓ J.comap pw, o₀.inter (oJ.preimage spl.cp), c₀.inter_right ((J.isClosed_of_isOpen oJ).preimage spl.cp),
    fun γ hγ => ?_, fun v hv k hk => ⟨?_, ?_⟩, fun w hw hwT k hk => ⟨?_, ?_⟩⟩
  · by_contra ne
    have m : γ ∈ S := by
      rw [Set.Finite.mem_toFinset]
      exact hγ.1
    exact sJ hγ.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨γ, Finset.mem_filter.2 ⟨m, ne⟩, rfl⟩))
  · refine (m0 _).2 fun u => ?_
    by_cases hu : u ∈ v.1
    · refine (K_iff Z hv hu _).2 ?_
      rw [coe_iG_eq_iH_inG, prI_iH_eq_self]
      exact (mem_spherical_iff_inclusion_mem_integral hv k).1 hk
    · rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ hu]
      exact one_mem _
  · show pw _ ∈ J
    have : pw (iG Z hv k) = 1 := prW_iH_eq_one Z hv _ fun e => hw₀ (conjPlace_eq_of_inert hv e)
    rw [this]
    exact one_mem _
  · refine (m0 _).2 fun u => ?_
    by_cases e1 : u = w
    · subst e1
      rw [LocB.localProj_splitEmbedding]
      exact hk
    by_cases e2 : u = cP w
    · subst e2
      rw [LocB.splitEmbedding_val, map_mul, map_inv, Z.inc_ne _ _ _ hw, one_mul]
      exact inv_mem (Z.K_star w _ (by rwa [Z.inc_self]))
    · rw [LocB.localProj_splitEmbedding_of_ne Z hw k u e1 e2]
      exact one_mem _
  · show pw _ ∈ J
    have : pw (LocB.jG Z w hw k) = 1 := LocB.localProj_splitEmbedding_of_ne Z hw k w₀ (fun e => h1 (e ▸ hwT)) fun e => h2 (by
      rw [e, LocB.conjPlace_conjPlace_eq_self]; exact hwT)
    rw [this]
    exact one_mem _
end UnitaryBaseChange.CocompactLatticeForms
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex cP Split LocalOddUnitary chosenPlaceAbove₂)
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace CocompactLatticeForms
open InertHeckeOperators AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
def l0 (d : ℕ) : (Fin d → ℂ) →ₗ[ℂ] ℂ := if h : 0 < d then LinearMap.proj ⟨0, h⟩ else 0
theorem l0_one {d : ℕ} (h : 0 < d) : l0 d (fun _ => 1) = 1 := by simp [l0, h]
section phi
variable {d : Pl E → ℕ} (r : ∀ w, (LocalisedAlgebra 𝔅 w)ˣ →* Mat (d w) ℂ) (T : Finset (Pl E))
def phi (y : ∀ w, Fin (d w) → ℂ) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : ℂ := ∏ w ∈ T, l0 (d w) (r w (LocB.pG w g) *ᵥ y w)
variable {r T}
theorem phi_split {w : Pl E} (hw : w ∈ T) (y : ∀ w, Fin (d w) → ℂ) (x : Fin (d w) → ℂ) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) :
    phi r T (Function.update y w x) g = l0 (d w) (r w (LocB.pG w g) *ᵥ x) *
      ∏ u ∈ T.erase w, l0 (d u) (r u (LocB.pG u g) *ᵥ y u) := by
  rw [phi, ← Finset.mul_prod_erase T _ hw, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
theorem phi_add {w : Pl E} (hw : w ∈ T) (y : ∀ w, Fin (d w) → ℂ) (x x' : Fin (d w) → ℂ) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) :
    phi r T (Function.update y w (x + x')) g = phi r T (Function.update y w x) g + phi r T (Function.update y w x') g := by
  simp only [phi_split hw, Matrix.mulVec_add, map_add, add_mul]
theorem phi_smul {w : Pl E} (hw : w ∈ T) (y : ∀ w, Fin (d w) → ℂ) (c : ℂ) (x : Fin (d w) → ℂ) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) :
    phi r T (Function.update y w (c • x)) g = c * phi r T (Function.update y w x) g := by
  simp only [phi_split hw, Matrix.mulVec_smul, map_smul, smul_eq_mul, mul_assoc]
end phi
end CocompactLatticeForms
open CocompactLatticeForms InertHeckeOperators AdelicMatching in
theorem exf : ExistsFormWithTypes := by
  intro E _ _ _ n 𝔅 _ _ _ _ _ A Z l M i hUnr hn hs hAF hM T w₀ d r hT hw₀ h1 h2 hr
  obtain ⟨U, oU, cU, hU, hI, hJ⟩ := ex_lvl A Z hs T w₀ hT hw₀ h1 h2
  let κ := ∀ i, Fin (l.d i)
  have ne₀ : ∀ i, Nonempty (Fin (l.d i)) := fun i => by
    obtain ⟨v, v0, -⟩ := (l.hw i).2.2
    obtain ⟨k, -⟩ := Function.ne_iff.1 v0
    exact ⟨k⟩
  have ne : Nonempty κ := ⟨fun i => Classical.choice (ne₀ i)⟩
  let ξ : κ → ℂ := fun _ => 1
  have ξ0 : ξ ≠ 0 := fun e => one_ne_zero (congrFun e (Classical.arbitrary κ))
  let F : (∀ w, Fin (d w) → ℂ) → FiniteAdelicUnitaryGroup₃ E 𝔅 → κ → ℂ := fun y => SingleCosetForm rationalUnitaryInclusion l.ρ U ξ (phi r T y)
  let K₁ : ∀ w, Subgroup (LocalisedAlgebra 𝔅 w)ˣ := fun w =>
    { carrier := {g | r w g = 1}
      one_mem' := map_one _
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        rw [ha, hb, one_mul]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        have := map_mul (r w) a⁻¹ a
        rw [inv_mul_cancel, map_one, ha, mul_one] at this
        exact this.symm }
  have spl : ∀ w (hw : w ∈ T), LocA.Spl (LocB.jG Z w (hT w hw).1) (LocB.pG w) := fun w hw => LocB.localSplitting_unitary_split Z _
  let U₁ : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅) := U ⊓ ⨅ w ∈ T, (K₁ w).comap (LocB.pG w)
  have oU₁ : IsOpen (U₁ : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := by
    simp only [U₁, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact oU.inter (T.finite_toSet.isOpen_biInter fun w hw => ((hr w hw).2.preimage (spl w hw).cp))
  have inF : ∀ y, F y ∈ LinearMap.range i := fun y => (hAF.2.1 _ |>.2) ⟨fun γ g => Fo_mul_left_eq_mulVec hU ξ _ γ g, U₁, oU₁, fun u hu g => by
    show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ (g * u) = _
    rw [Fo_mul_right_of_mem hU ξ _ hu.1 g]
    refine congrFun (Fo_congr_of_eqOn hU ξ fun x _ => ?_) g
    refine Finset.prod_congr rfl fun w hw => ?_
    have : r w (LocB.pG w u) = 1 := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu.2 w) hw)
    rw [map_mul, map_mul, this, mul_one]⟩
  choose m hm using inF
  have inj := hAF.1
  have act : ∀ x y g, i (M.π x y) g = i y (g * x) := hAF.2.2
  let y₀ : ∀ w, Fin (d w) → ℂ := fun _ _ => 1
  have F1 : F y₀ 1 = ξ := by
    have := singleCosetForm_apply (ρ := l.ρ) hU ξ (phi r T y₀) 1 (one_mem U)
    rw [map_one, one_mul, map_one, Matrix.one_mulVec] at this
    refine this.trans ?_
    have : phi r T y₀ 1 = 1 := Finset.prod_eq_one fun w hw => by
      simpa [y₀] using l0_one (hr w hw).1
    simp [this]
  have m0 : m y₀ ≠ 0 := fun e => ξ0 (by
    rw [← F1, ← hm y₀, e, map_zero]
    rfl)
  obtain ⟨N, p, hN, pe, pN, p0⟩ := ex_irr Sf.locallyProfinite_finAdelicUnitary hM m0
  refine ⟨N, hN, fun v hv => ?_, fun w hwT => ?_⟩
  · have fixm : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, M.π (iG Z hv k) (m y₀) = m y₀ := fun k hk => inj (funext fun g => by
      rw [act, hm]
      show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ (g * _) = SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ g
      rw [Fo_mul_right_of_mem hU ξ _ (hI v hv k hk) g]
      refine congrFun (Fo_congr_of_eqOn hU ξ fun x _ => ?_) g
      refine Finset.prod_congr rfl fun w hw => ?_
      have e : LocB.pG w (iG Z hv k) = 1 := prW_iH_eq_one Z hv _ fun e => (hT w hw).1 (conjPlace_eq_of_inert hv e)
      rw [map_mul, e, mul_one])
    let t : ℂ →ₗ[ℂ] M.Y := LinearMap.toSpanSingleton ℂ _ (p (m y₀))
    obtain ⟨ρ, ho, t', t0, ht⟩ := exists_occurs_equivariant_map (LocC.localSplitting_unitary_inert Z hv) hN hM t (fun c => by
        show c • p (m y₀) ∈ N
        exact N.smul_mem _ (pN _)) (x₀ := 1) (by simpa [t] using p0) (UnitaryLift.OddUnitaryIntegralPoints n v) (fun _ => LinearMap.id) (fun k hk c => by
        show c • p (m y₀) = M.π _ (c • p (m y₀))
        rw [map_smul, ← pe, fixm k hk])
    refine ⟨ρ, (LocC.localComponent_inert_iff_occurs Z hv M N ρ).2 ho, t' 1, fun e => t0 (LinearMap.ext_ring e), fun k hk => ?_⟩
    exact (ht k hk 1).symm
  · have hw := (hT w hwT).1
    let L : (Fin (d w) → ℂ) →ₗ[ℂ] M.Y :=
      { toFun := fun x => m (Function.update y₀ w x)
        map_add' := fun x x' => inj (funext fun g => by
          rw [map_add, Pi.add_apply, hm, hm, hm]
          show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ g = _
          have := Fo_fun_add (ρ := l.ρ) hU ξ (phi r T (Function.update y₀ w x)) (phi r T (Function.update y₀ w x'))
          rw [← funext (phi_add hwT y₀ x x')] at this
          exact congrFun this g)
        map_smul' := fun c x => inj (funext fun g => by
          rw [RingHom.id_apply, map_smul, Pi.smul_apply, hm, hm]
          show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ g = _
          have := Fo_const_mul_eq_smul (ρ := l.ρ) hU ξ (phi r T (Function.update y₀ w x)) c
          rw [← funext (phi_smul hwT y₀ c x)] at this
          exact congrFun this g) }
    have key : ∀ k ∈ Z.K w, ∀ x, L (r w k *ᵥ x) = M.π (LocB.jG Z w hw k) (L x) := fun k hk x => inj (funext fun g => by
      rw [act]
      show i (m _) g = i (m _) _
      rw [hm, hm]
      show SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ g = SingleCosetForm rationalUnitaryInclusion l.ρ U ξ _ (g * _)
      rw [Fo_mul_right_of_mem hU ξ _ (hJ w hw hwT k hk) g]
      refine congrFun (Fo_congr_of_eqOn hU ξ fun u _ => ?_) g
      simp only [phi_split hwT]
      have e1 : LocB.pG w (u * LocB.jG Z w hw k) = LocB.pG w u * k := by
        rw [map_mul]
        congr 1
        exact LocB.localProj_splitEmbedding Z hw k
      rw [e1, map_mul, Matrix.mulVec_mulVec]
      congr 1
      refine Finset.prod_congr rfl fun w' hw' => ?_
      have n1 : w' ≠ w := Finset.ne_of_mem_erase hw'
      have n2 : w' ≠ cP w := fun e => (hT w hwT).2 (e ▸ Finset.mem_of_mem_erase hw')
      have e2 : LocB.pG w' (LocB.jG Z w hw k) = 1 := LocB.localProj_splitEmbedding_of_ne Z hw k w' n1 n2
      rw [map_mul, e2, mul_one])
    have h0 : (p ∘ₗ L) (y₀ w) ≠ 0 := by
      show p (m (Function.update y₀ w (y₀ w))) ≠ 0
      rwa [Function.update_eq_self]
    obtain ⟨ρ, ho, t', t0, ht⟩ := exists_occurs_equivariant_map (LocB.localSplitting_unitary_split Z hw) hN hM (p ∘ₗ L) (fun x => pN _) h0 (Z.K w)
      (fun k => Matrix.mulVecLin (r w k)) (fun k hk x => by
        show p (L (r w k *ᵥ x)) = M.π _ (p (L x))
        rw [key k hk, pe])
    exact ⟨ρ, (LocB.localComponent_unitary_iff_occurs Z M N hw ρ).2 ho, t', t0, fun k hk y => ht k hk y⟩
end UnitaryBaseChange
end
end
