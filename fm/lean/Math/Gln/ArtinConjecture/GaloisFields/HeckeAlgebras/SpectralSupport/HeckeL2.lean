import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.HeckeOperatorsL2
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralSesquilinearForm
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.S3

theorem emb_comm {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (ι' : A' →ₙ+* B)
    (h1 : ∀ x y, ι x * ι' y = 0) (h2 : ∀ x y, ι' y * ι x = 0) (a : GL (Fin n) A) (b : GL (Fin n) A') :
    RamanujanSelberg.emb ι a * RamanujanSelberg.emb ι' b = RamanujanSelberg.emb ι' b * RamanujanSelberg.emb ι a := by
  apply Units.ext
  show (1 + ((a : Matrix (Fin n) (Fin n) A) - 1).map ι) * (1 + ((b : Matrix (Fin n) (Fin n) A') - 1).map ι') =
    (1 + ((b : Matrix (Fin n) (Fin n) A') - 1).map ι') * (1 + ((a : Matrix (Fin n) (Fin n) A) - 1).map ι)
  have e1 : ((a : Matrix (Fin n) (Fin n) A) - 1).map ι * ((b : Matrix (Fin n) (Fin n) A') - 1).map ι' = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun c _ => h1 _ _
  have e2 : ((b : Matrix (Fin n) (Fin n) A') - 1).map ι' * ((a : Matrix (Fin n) (Fin n) A) - 1).map ι = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun c _ => h2 _ _
  simp only [mul_add, add_mul, one_mul, mul_one, e1, e2]; abel

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem single_mul_single {v p : RamanujanSelberg.Pl k} (h : v ≠ p) (s : v.adicCompletion k) (t : p.adicCompletion k) :
    RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v s *
      RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) p t = 0 := by
  ext j
  by_cases hj : j = v
  · subst hj; simp [h]
  · simp [hj]

theorem jFin_comm {v p : RamanujanSelberg.Pl k} (h : v ≠ p) (a : GL (Fin r) (v.adicCompletion k)) (b : GL (Fin r) (p.adicCompletion k)) :
    RamanujanSelberg.finitePlaceEmbedding v a * RamanujanSelberg.finitePlaceEmbedding p b = RamanujanSelberg.finitePlaceEmbedding p b * RamanujanSelberg.finitePlaceEmbedding v a :=
  emb_comm _ _ (fun x y => by
      show ((0, _) : RamanujanSelberg.Ad k) * (0, _) = 0
      exact Prod.ext (mul_zero _) (single_mul_single h x y))
    (fun x y => by
      show ((0, _) : RamanujanSelberg.Ad k) * (0, _) = 0
      exact Prod.ext (mul_zero _) (single_mul_single h.symm y x)) a b

theorem orbit_fin (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)) :
    (MulAction.orbit (RamanujanSelberg.KO p r) ((y : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r)).Finite :=
  CyclicBaseChange.A.DistinguishedPeriods.orbit_fin (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact) (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open) y

theorem hecke_sum (p : RamanujanSelberg.Pl k) (y : GL (Fin r) (p.adicCompletion k)) (u : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.hecke p y u g = ∑ h ∈ (orbit_fin p y).toFinset, u (g * RamanujanSelberg.finitePlaceEmbedding p h.out) :=
  finsum_mem_eq_finite_toFinset_sum _ (orbit_fin p y)

theorem hecke_K {p : RamanujanSelberg.Pl k} (y : GL (Fin r) (p.adicCompletion k)) {u : RamanujanSelberg.G k r → ℂ}
    (hK : ∀ x ∈ RamanujanSelberg.KO p r, ∀ g, u (g * RamanujanSelberg.finitePlaceEmbedding p x) = u g) (x : GL (Fin r) (p.adicCompletion k))
    (hx : x ∈ RamanujanSelberg.KO p r) (g : RamanujanSelberg.G k r) : RamanujanSelberg.hecke p y u (g * RamanujanSelberg.finitePlaceEmbedding p x) = RamanujanSelberg.hecke p y u g := by
  rw [hecke_sum, hecke_sum]
  let xk : RamanujanSelberg.KO p r := ⟨x, hx⟩
  refine Finset.sum_nbij' (fun h => xk • h) (fun h => xk⁻¹ • h) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [Set.Finite.mem_toFinset] at hh ⊢
    obtain ⟨k', rfl⟩ := hh
    exact ⟨xk * k', mul_smul _ _ _⟩
  · intro h hh
    rw [Set.Finite.mem_toFinset] at hh ⊢
    obtain ⟨k', rfl⟩ := hh
    exact ⟨xk⁻¹ * k', mul_smul _ _ _⟩
  · intro h _; exact inv_smul_smul xk h
  · intro h _; exact smul_inv_smul xk h
  · intro h _
    obtain ⟨kk, hkk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO p r) (x * h.out)
    have e : xk • h = ((x * h.out : GL (Fin r) (p.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO p r) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    show u (g * RamanujanSelberg.finitePlaceEmbedding p x * RamanujanSelberg.finitePlaceEmbedding p h.out) = u (g * RamanujanSelberg.finitePlaceEmbedding p (xk • h).out)
    rw [e, hkk, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hK _ kk.2]

theorem countable_rationalPoints₄ : Countable (RationalGeneralLinear k r) := by
  have : Countable (GL (Fin r) k) := Function.Injective.countable
    (f := fun g : GL (Fin r) k => (fun i j => g.val i j : Fin r → Fin r → k))
    fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  exact (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype

instance borelSpace_adelicGL : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

theorem eLpNorm_two_eq_lintegral_enorm_sq_rpow {Y : Type} [MeasurableSpace Y] {μ : Measure Y} (f : Y → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp

theorem memLp_two_comp_mul_right_of_invariant (Z : Fix k r) [Z.μ.IsMulRightInvariant] {u : RamanujanSelberg.G k r → ℂ} (hi : ∀ (a : RationalGeneralLinear k r) g, u (a.1 * g) = u g)
    (hm : MemLp u 2 (Z.μ.restrict Z.D)) (y : RamanujanSelberg.G k r) : MemLp (fun g => u (g * y)) 2 (Z.μ.restrict Z.D) := by
  have := Z.h
  have := countable_rationalPoints₄ (k := k) (r := r)
  have : SMulInvariantMeasure (RamanujanSelberg.G k r) (RamanujanSelberg.G k r) Z.μ :=
    MeasureTheory.Measure.IsMulLeftInvariant.smulInvariantMeasure
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := Subgroup.smulInvariantMeasure _
  have h0 : AEStronglyMeasurable u Z.μ := by
    rw [← Z.fd.sum_restrict, aestronglyMeasurable_sum_measure_iff]
    intro γ
    have hp := (measurePreserving_smul γ⁻¹ Z.μ).restrict_preimage_emb (measurableEmbedding_const_smul γ⁻¹) Z.D
    rw [Set.preimage_smul_inv] at hp
    refine (hm.aestronglyMeasurable.comp_measurePreserving hp).congr (Filter.Eventually.of_forall fun x => ?_)
    show u ((γ⁻¹ : RationalGeneralLinear k r).1 * x) = u x
    exact hi _ x
  have h1 : AEStronglyMeasurable (fun g => u (g * y)) (Z.μ.restrict Z.D) :=
    (h0.comp_measurePreserving (measurePreserving_mul_right Z.μ y)).restrict
  have e : eLpNorm (fun g => u (g * y)) 2 (Z.μ.restrict Z.D) = eLpNorm u 2 (Z.μ.restrict Z.D) := by
    have hD' : IsFundamentalDomain (RationalGeneralLinear k r) ((· * y) ⁻¹' Z.D) Z.μ :=
      Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ y).quasiMeasurePreserving Function.bijective_id
        fun g x => mul_assoc g.1 x y
    rw [eLpNorm_two_eq_lintegral_enorm_sq_rpow _ h1, eLpNorm_two_eq_lintegral_enorm_sq_rpow _ hm.aestronglyMeasurable]
    congr 1
    rw [Z.fd.setLIntegral_eq hD' (fun x => ‖u (x * y)‖ₑ ^ 2)
      fun g x => by show ‖u (g.1 * x * y)‖ₑ ^ 2 = _; rw [mul_assoc, hi]]
    exact (measurePreserving_mul_right Z.μ y).setLIntegral_comp_preimage_emb
      (measurableEmbedding_mulRight y) (fun x => ‖u x‖ₑ ^ 2) Z.D
  exact memLp_iff.2 (e.trans_lt (memLp_iff.1 hm))

theorem hecke_preserves_sphericalL2 : HeckePreservesSphericalL2 := by
  intro k _ _ _ r Z hr Sg u p y hu hp
  have := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  have hf : RamanujanSelberg.hecke p y u = fun g => ∑ h ∈ (orbit_fin p y).toFinset, u (g * RamanujanSelberg.finitePlaceEmbedding p h.out) :=
    funext (hecke_sum p y u)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf]; exact continuous_finsetSum _ fun h _ => hu.1.comp (continuous_mul_const _)
  · intro a g; rw [hecke_sum, hecke_sum]; exact Finset.sum_congr rfl fun h _ => by rw [mul_assoc, hu.2.1]
  · intro v hv x hx g
    by_cases hvp : v = p
    · subst hvp; exact hecke_K y (hu.2.2.1 v hv) x hx g
    · rw [hecke_sum, hecke_sum]; refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_assoc, jFin_comm hvp, ← mul_assoc, hu.2.2.1 v hv x hx]
  · rw [hf]; exact memLp_finsetSum _ fun h _ => memLp_two_comp_mul_right_of_invariant Z hu.2.1 hu.2.2.2 _

end ArtinGaloisProofs.SpectralSesquilinearForm
