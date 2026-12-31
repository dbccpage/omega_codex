import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.ArithmeticGeometricMean
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Adeles.LevelSubgroups.ConjugateStandard
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.LatticeLengthInvariance
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z4bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem tri (w : RamanujanSelberg.Pl K) (g : GL (Fin N) (w.adicCompletion K)) :
    ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ∀ i j : Fin N, j < i → (g * k).val i j = 0 := by
  obtain ⟨k, hk, h⟩ := SymplecticTransfer.exists_upper g N
  exact ⟨k, hk, fun i j hij => h i j hij (by omega)⟩

section tr
variable {F : Type} [Field F]

theorem det_tri (T : GL (Fin N) F) (hT : ∀ i j : Fin N, j < i → T.val i j = 0) :
    T.val.det = ∏ i, T.val i i :=
  Matrix.det_of_upperTriangular (M := T.val) fun i j h => hT i j h

theorem diag_ne (T : GL (Fin N) F) (hT : ∀ i j : Fin N, j < i → T.val i j = 0) (k : Fin N) :
    T.val k k ≠ 0 := by
  intro h
  apply T.det_ne_zero
  rw [det_tri T hT]
  exact Finset.prod_eq_zero (Finset.mem_univ k) h

theorem inv_tri (T : GL (Fin N) F) (hT : ∀ i j : Fin N, j < i → T.val i j = 0) :
    ∀ i j : Fin N, j < i → (T⁻¹).val i j = 0 := by
  have hb : T.val.BlockTriangular id := fun i j h => hT i j h
  have hb' : (T.val)⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hb
  intro i j h
  rw [Matrix.coe_units_inv]
  exact hb' h

theorem inv_diag (T : GL (Fin N) F) (hT : ∀ i j : Fin N, j < i → T.val i j = 0) (k : Fin N) :
    (T⁻¹).val k k * T.val k k = 1 := by
  have h1 : ((T⁻¹).val * T.val) k k = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
  · exact h1
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [inv_tri T hT k j h, zero_mul]
    · rw [hT j k h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

end tr

theorem loc_bound {F : Type} [NormedField F] (T : GL (Fin N) F) (hT : ∀ i j : Fin N, j < i → T.val i j = 0)
    (u : Fin N → F) (hu : ∀ i, ‖((T⁻¹).val *ᵥ u) i‖ ≤ 1) (k : Fin N) (hk : ∀ j, k < j → u j = 0) :
    ‖u k‖ ≤ ‖T.val k k‖ := by
  have e : ((T⁻¹).val *ᵥ u) k = (T⁻¹).val k k * u k := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [inv_tri T hT k j h, zero_mul]
      · rw [hk j h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have h1 := hu k
  rw [e] at h1
  have hd := inv_diag T hT k
  have h0 : T.val k k ≠ 0 := diag_ne T hT k
  have hi : (T⁻¹).val k k = (T.val k k)⁻¹ := eq_inv_of_mul_eq_one_left hd
  rw [hi, norm_mul, norm_inv] at h1
  have hp : 0 < ‖T.val k k‖ := norm_pos_iff.2 h0
  rwa [inv_mul_le_iff₀ hp, mul_one] at h1

def LocalTriangularForm (a : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) : GL (Fin N) (w.adicCompletion K) :=
  cpt w a * (tri w (cpt w a)).choose

theorem Tw_tri (a : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) : ∀ i j : Fin N, j < i → (LocalTriangularForm a w).val i j = 0 :=
  (tri w (cpt w a)).choose_spec.2

theorem Tw_k (a : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) : (tri w (cpt w a)).choose ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) :=
  (tri w (cpt w a)).choose_spec.1

def dd (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) (w : RamanujanSelberg.Pl K) : ℝ := ‖(LocalTriangularForm a w).val k k‖

theorem triangularDiagonalNorm_pos (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) (w : RamanujanSelberg.Pl K) : 0 < dd a k w :=
  norm_pos_iff.2 (diag_ne _ (Tw_tri a w) k)

theorem prod_triangularDiagonalNorm (a : FiniteAdelicGeneralLinear₂ K N) (w : RamanujanSelberg.Pl K) : ∏ k, dd a k w = ‖(cpt w a).val.det‖ := by
  unfold dd
  rw [← norm_prod, ← det_tri _ (Tw_tri a w), LocalTriangularForm, Units.val_mul, Matrix.det_mul, norm_mul,
    SymplecticTransfer.norm_det_integralGLSubgroup (Tw_k a w), mul_one]

theorem ev_one (a : FiniteAdelicGeneralLinear₂ K N) : ∀ᶠ w in cofinite, ∀ k, dd a k w = 1 := by
  filter_upwards [ArtinGaloisProofs.z4conj.eventually_cofinite_intg_cpt a] with w hw
  have hA : cpt w a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := SymplecticTransfer.mem_integralGLSubgroup.2
    ⟨fun i j => Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hw.1 i j)),
     fun i j => Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hw.2 i j))⟩
  have hT : LocalTriangularForm a w ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := mul_mem hA (Tw_k a w)
  have hle : ∀ k, dd a k w ≤ 1 := fun k => (SymplecticTransfer.mem_integralGLSubgroup.1 hT).1 k k
  have hp : ∏ k, dd a k w = 1 := by rw [prod_triangularDiagonalNorm, SymplecticTransfer.norm_det_integralGLSubgroup hA]
  intro k
  refine le_antisymm (hle k) ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)] at hp
  have : ∏ j ∈ Finset.univ.erase k, dd a j w ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => (triangularDiagonalNorm_pos a j w).le) (fun j _ => hle j)
  nlinarith [triangularDiagonalNorm_pos a k w]

theorem fin_bad (a : FiniteAdelicGeneralLinear₂ K N) : {w : RamanujanSelberg.Pl K | ¬ ∀ k, dd a k w = 1}.Finite :=
  Filter.eventually_cofinite.1 (ev_one a)

def R (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) : ℝ := ∏ᶠ w, dd a k w

theorem R_eq (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) : R a k = ∏ w ∈ (fin_bad a).toFinset, dd a k w :=
  finprod_eq_prod_of_mulSupport_subset _ fun w hw => by
    rw [Set.Finite.coe_toFinset]; exact fun h => hw (h k)

theorem R_pos (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) : 0 < R a k := by
  rw [R_eq]; exact Finset.prod_pos fun w _ => triangularDiagonalNorm_pos a k w

theorem prod_R (a : FiniteAdelicGeneralLinear₂ K N) : ∏ k, R a k = Setup.adet a := by
  simp only [R_eq]
  rw [Finset.prod_comm, Setup.adet, finprod_eq_prod_of_mulSupport_subset _ (s := (fin_bad a).toFinset)]
  · exact Finset.prod_congr rfl fun w _ => prod_triangularDiagonalNorm a w
  · intro w hw
    rw [Set.Finite.coe_toFinset]
    intro h
    apply hw
    show ‖(cpt w a).val.det‖ = 1
    rw [← prod_triangularDiagonalNorm]; exact Finset.prod_eq_one fun k _ => h k

theorem lat_bound (a : FiniteAdelicGeneralLinear₂ K N) {v : Fin N → K} (hv : Setup.InLat a v) (k : Fin N) (hk0 : v k ≠ 0)
    (hk : ∀ j, k < j → v j = 0) : |(Algebra.norm ℚ (v k) : ℝ)|⁻¹ ≤ R a k := by
  have hloc : ∀ w : RamanujanSelberg.Pl K, ‖algebraMap K (w.adicCompletion K) (v k)‖ ≤ dd a k w := by
    intro w
    refine loc_bound (LocalTriangularForm a w) (Tw_tri a w) (fun j => algebraMap K _ (v j)) (fun i => ?_) k
      (fun j hj => by simp [hk j hj])
    have hki := (SymplecticTransfer.mem_integralGLSubgroup.1 (Tw_k a w)).2
    rw [LocalTriangularForm, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
    exact ArtinGaloisProofs.z4trunc.mulVec_int hki (hv w) i
  have hf : (Function.mulSupport fun w : RamanujanSelberg.Pl K => ‖(algebraMap K (w.adicCompletion K) (v k))‖).Finite :=
    ArtinGaloisProofs.CuspCutOff.ev_norm_one (algebraMap K (FiniteAdeles₈ K) (v k)) (algebraMap K (FiniteAdeles₈ K) (v k)⁻¹) (by
      rw [← map_mul, mul_inv_cancel₀ hk0, map_one])
  rw [← ArtinGaloisProofs.CuspCutOff.finprod_t _ hk0, R,
    finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset ∪ (fin_bad a).toFinset) (by
      intro w hw; simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl hw),
    finprod_eq_prod_of_mulSupport_subset _ (s := hf.toFinset ∪ (fin_bad a).toFinset) (by
      intro w hw; simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr fun h => hw (h k))]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => hloc w)

end ArtinGaloisProofs.z4bump
