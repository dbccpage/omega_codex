import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.StableLatticeStatement
import Gln.AnabelianGeometry.Foundations.Lattices.StableLattice.ColumnSpan
import Gln.AnabelianGeometry.Foundations.Lattices.StableLattice.BasisMatrix
import Gln.AnabelianGeometry.Foundations.Lattices.StableLattice.CongruenceSubgroupOpen

noncomputable section

namespace PadicSections

open G AffineCurveCorrespondences FunctionFieldLFunctionRoots PadicIntegerEmbedding ColumnSpanLattice StableLatticeBasisMatrix StableLatticeCongruenceOpen

attribute [local instance] G.CoefficientRingDVR.padicIntAlgebra₃

theorem existsStableLattice_holds : PadicSections.G.AffineCurveCorrespondences.ExistsStableLattice := by
  intro l _ G _ _ _ _ m _ _ W hc hL0
  obtain ⟨L, hfd, hL⟩ := hL0
  have : FiniteDimensional ℚ_[l] L := hfd
  let j : L →ₐ[ℚ_[l]] EllAdicAlgClosure l := L.val
  have hE : ∀ g i k, ∃ x : L, j x = (W g).val i k := fun g i k => ⟨⟨_, hL g i k⟩, rfl⟩
  obtain ⟨N, hN⟩ := bound W hc
  let a : integralClosure ℤ_[l] L := ((l : ℕ) : integralClosure ℤ_[l] L) ^ N
  have ha : a ≠ 0 := by
    intro h0
    have h1 := congrArg (integersEmbedding₂ j) h0
    rw [map_zero, map_pow, map_natCast] at h1
    exact pow_ne_zero _ (norm_pos_iff.mp (norm_prime_Om_pos l)) h1
  have hmem : ∀ i, (Pi.single i a : m → _) ∈ lat j W N := fun i => ev_mem j W N i
  obtain ⟨b⟩ := basis_ex (lat j W N) a ha hmem
  have hdet := isUnit_det_bmat j b a ha hmem
  let P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l) := Matrix.nonsingInvUnit (latticeBasisMatrix j b) hdet
  have hPv : P.val = latticeBasisMatrix j b := rfl
  have hPi : (P⁻¹).val = (latticeBasisMatrix j b)⁻¹ := by rw [Matrix.coe_units_inv P, hPv]
  have hconj : ∀ g, ∃ D : Matrix m m (integralClosure ℤ_[l] L), (P⁻¹ * W g * P).val = D.map (integersEmbedding₂ j) := by
    intro g
    obtain ⟨D, hD⟩ := conj_ex j b (W g).val (stable j W hE N hN g)
    refine ⟨D, ?_⟩
    rw [Units.val_mul, Units.val_mul, hPi, hPv, Matrix.mul_assoc, hD, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  let V : G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l) :=
    { toFun := fun g => P⁻¹ * W g * P
      map_one' := by simp
      map_mul' := by intro x y; simp only [map_mul]; group }
  have hVv : ∀ g, (V g).val = (P⁻¹ * W g * P).val := fun g => rfl
  have hV : ∀ g i k, ‖(V g).val i k‖ ≤ 1 := by
    intro g i k
    obtain ⟨D, hD⟩ := hconj g
    rw [hVv, hD, Matrix.map_apply]
    exact norm_jO_le_one j _
  have hcV : ∀ i k, Continuous fun g => (V g).val i k := by
    intro i k
    have e : (fun g => (V g).val i k) =
        fun g => ∑ t, (∑ s, (P⁻¹).val i s * (W g).val s t) * P.val t k := by
      funext g
      rw [hVv, Units.val_mul, Units.val_mul, Matrix.mul_apply]
      simp only [Matrix.mul_apply]
    rw [e]
    exact continuous_finsetSum _ fun t _ =>
      (continuous_finsetSum _ fun s _ => continuous_const.mul (hc s t)).mul continuous_const
  have h1 : ∀ i k, integersEmbedding₂ j ((1 : Matrix m m (integralClosure ℤ_[l] L)) i k) = (1 : Matrix m m (EllAdicAlgClosure l)) i k := by
    intro i k
    by_cases h : i = k
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  refine ⟨integralClosure ℤ_[l] L, inferInstance, inferInstance, _root_.PadicSections.G.CoefficientRingDVR.isDiscreteValuationRing_integerRing, inferInstance,
    _root_.PadicSections.G.CoefficientRingDVR.integerRing_finite_padicInt, integersEmbedding₂ j, P, jO_injective j, fun o c => ideal_iff j o c, fun g i k => ?_, fun c => ?_⟩
  · obtain ⟨D, hD⟩ := hconj g
    exact ⟨D i k, by rw [hD, Matrix.map_apply]⟩
  · have hr : 0 < ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ c := pow_pos (norm_prime_Om_pos l) c
    refine ⟨cong V hV _ hr.le, cong_open V hV hcV _ hr, fun u hu i k => ?_⟩
    obtain ⟨D, hD⟩ := hconj u
    have hu' : ‖((V u).val - 1) i k‖ ≤ ‖((l : ℕ) : EllAdicAlgClosure l)‖ ^ c := hu i k
    have he : ((P⁻¹ * W u * P).val - 1) i k = integersEmbedding₂ j (D i k - (1 : Matrix m m _) i k) := by
      rw [Matrix.sub_apply, hD, map_sub, h1, Matrix.map_apply]
    refine ⟨D i k - (1 : Matrix m m _) i k, (ideal_iff j _ c).mpr ?_, he⟩
    rw [← he]
    exact hu'

end PadicSections
