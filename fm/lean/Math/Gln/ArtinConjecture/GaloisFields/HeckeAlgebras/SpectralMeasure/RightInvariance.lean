import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Statement
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Averages
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
open NumberField Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borel₂ : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩

theorem exists_finset_hecke_eq_sum (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ∃ S : Finset (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r),
      (S : Set _) = MulAction.orbit (RamanujanSelberg.KO v r) (g : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) ∧
      ∀ (φ : RamanujanSelberg.G k r → ℂ) x, RamanujanSelberg.hecke v g φ x = ∑ c ∈ S, φ (x * RamanujanSelberg.finitePlaceEmbedding v c.out) := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ
  have e := RamanujanSelberg.HeckeCosetSatake.orbit_eq (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ
  refine ⟨J.image fun x => (QuotientGroup.mk x : _ ⧸ RamanujanSelberg.KO v r), e.symm, fun φ x => ?_⟩
  unfold RamanujanSelberg.hecke
  rw [e, finsum_mem_coe_finset]

theorem hecke_smul_add₂ (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) (a : ℂ) (φ ψ : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.hecke v g (a • φ + ψ) = a • RamanujanSelberg.hecke v g φ + RamanujanSelberg.hecke v g ψ := by
  obtain ⟨S, -, hS⟩ := exists_finset_hecke_eq_sum v g
  funext x
  simp only [hS, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem heckeWord_smul_add (l : LocalElementWord k r) (a : ℂ) (φ ψ : RamanujanSelberg.G k r → ℂ) : hkW l (a • φ + ψ) = a • hkW l φ + hkW l ψ := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show RamanujanSelberg.hecke p.1 p.2 (hkW l (a • φ + ψ)) = a • RamanujanSelberg.hecke p.1 p.2 (hkW l φ) + RamanujanSelberg.hecke p.1 p.2 (hkW l ψ)
    rw [ih, hecke_smul_add₂]

theorem emb_comm {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {n : ℕ} (ι : A →ₙ+* B)
    (ι' : A' →ₙ+* B) (h : ∀ x y, ι x * ι' y = 0) (a : GL (Fin n) A) (b : GL (Fin n) A') :
    RamanujanSelberg.emb ι a * RamanujanSelberg.emb ι' b = RamanujanSelberg.emb ι' b * RamanujanSelberg.emb ι a := by
  apply Units.ext
  show (1 + ((a : Matrix (Fin n) (Fin n) A) - 1).map ι) * (1 + ((b : Matrix (Fin n) (Fin n) A') - 1).map ι') =
    (1 + ((b : Matrix (Fin n) (Fin n) A') - 1).map ι') * (1 + ((a : Matrix (Fin n) (Fin n) A) - 1).map ι)
  set M := ((a : Matrix (Fin n) (Fin n) A) - 1).map ι
  set N := ((b : Matrix (Fin n) (Fin n) A') - 1).map ι'
  have h1 : M * N = 0 := by
    ext i j; simp only [M, N, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => h _ _
  have h2 : N * M = 0 := by
    ext i j; simp only [M, N, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => by rw [mul_comm]; exact h _ _
  have e1 : (1 + M) * (1 + N) = 1 + M + N + M * N := by noncomm_ring
  have e2 : (1 + N) * (1 + M) = 1 + M + N + N * M := by noncomm_ring
  rw [e1, e2, h1, h2]

theorem jFin_comm {v v' : RamanujanSelberg.Pl k} (h : v ≠ v') (a : GL (Fin r) (v.adicCompletion k))
    (b : GL (Fin r) (v'.adicCompletion k)) : RamanujanSelberg.finitePlaceEmbedding v a * RamanujanSelberg.finitePlaceEmbedding v' b = RamanujanSelberg.finitePlaceEmbedding v' b * RamanujanSelberg.finitePlaceEmbedding v a := by
  unfold RamanujanSelberg.finitePlaceEmbedding
  apply emb_comm
  intro x y
  refine Prod.ext (zero_mul (0 : InfiniteAdeleRing k)) ?_
  have hz : RestrictedProduct.single (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers k) v x *
      RestrictedProduct.single (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers k) v' y = 0 := by
    rw [← RestrictedProduct.single_mul, RestrictedProduct.single_eq_of_ne' _ _ h.symm, mul_zero,
      RestrictedProduct.single_zero]
  exact hz

theorem hecke_right_invariant (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) {φ : RamanujanSelberg.G k r → ℂ}
    (hφ : ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding v x) = φ y) :
    ∀ x ∈ RamanujanSelberg.KO v r, ∀ y, RamanujanSelberg.hecke v g φ (y * RamanujanSelberg.finitePlaceEmbedding v x) = RamanujanSelberg.hecke v g φ y := by
  obtain ⟨S, hSo, hS⟩ := exists_finset_hecke_eq_sum v g
  intro x hx y
  rw [hS, hS]
  let kx : RamanujanSelberg.KO v r := ⟨x, hx⟩
  have mem : ∀ c, c ∈ S ↔ c ∈ MulAction.orbit (RamanujanSelberg.KO v r) (g : _ ⧸ RamanujanSelberg.KO v r) := fun c => by
    rw [← hSo]; rfl
  have step : ∀ c : GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r,
      φ (y * RamanujanSelberg.finitePlaceEmbedding v x * RamanujanSelberg.finitePlaceEmbedding v c.out) = φ (y * RamanujanSelberg.finitePlaceEmbedding v (kx • c).out) := by
    intro c
    obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v r) (x * c.out)
    have e1 : kx • c = (QuotientGroup.mk (x * c.out) : _ ⧸ RamanujanSelberg.KO v r) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [e1, hk', map_mul, map_mul, ← mul_assoc, hφ _ k'.2, mul_assoc]
  rw [Finset.sum_congr rfl fun c _ => step c]
  refine Finset.sum_nbij' (fun c => kx • c) (fun c => kx⁻¹ • c) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    obtain ⟨m, hm⟩ := (mem c).1 hc
    exact (mem _).2 ⟨kx * m, by simp only at hm ⊢; rw [mul_smul, hm]⟩
  · intro c hc
    obtain ⟨m, hm⟩ := (mem c).1 hc
    exact (mem _).2 ⟨kx⁻¹ * m, by simp only at hm ⊢; rw [mul_smul, hm]⟩
  · intro c _; simp
  · intro c _; simp

section meas
variable (Z : Fix k r)

instance countable_numberField : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable

instance cntQ : Countable (RationalGeneralLinear k r) := by
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  have : Countable (GL (Fin r) k) := Units.val_injective.countable
  exact (Set.countable_range _).to_subtype

instance auxiliaryInstance : MeasurableConstSMul (RationalGeneralLinear k r) (RamanujanSelberg.G k r) := ⟨fun c => measurable_const_mul (c : RamanujanSelberg.G k r)⟩

theorem lintegral_fundamentalDomain_mul_right [Z.μ.IsMulRightInvariant] {f : RamanujanSelberg.G k r → ℝ≥0∞}
    (hf : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (h : RamanujanSelberg.G k r) :
    ∫⁻ y in Z.D, f (y * h) ∂Z.μ = ∫⁻ y in Z.D, f y ∂Z.μ := by
  have := Z.h
  have : SMulInvariantMeasure (RationalGeneralLinear k r) (RamanujanSelberg.G k r) Z.μ := ⟨fun c s hs => measure_preimage_mul Z.μ (c : RamanujanSelberg.G k r) s⟩
  have e := (measurePreserving_mul_right Z.μ h).setLIntegral_comp_emb
    (MeasurableEquiv.mulRight h).measurableEmbedding f Z.D
  rw [e]
  have fd : IsFundamentalDomain (RationalGeneralLinear k r) ((fun y => y * h) '' Z.D) Z.μ :=
    Z.fd.image_of_equiv (MeasurableEquiv.mulRight h).toEquiv
      (measurePreserving_mul_right Z.μ h⁻¹).quasiMeasurePreserving (Equiv.refl _)
      (fun g x => by simp [Subgroup.smul_def, mul_assoc])
  exact fd.setLIntegral_eq Z.fd f fun g x => hf g x

theorem memLp_fundamentalDomain_mul_right [Z.μ.IsMulRightInvariant] {f : RamanujanSelberg.G k r → ℂ} (hc : Continuous f)
    (hi : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (hm : MemLp f 2 (Z.μ.restrict Z.D)) (h : RamanujanSelberg.G k r) :
    MemLp (fun y => f (y * h)) 2 (Z.μ.restrict Z.D) := by
  have hmeas : AEStronglyMeasurable (fun y => f (y * h)) (Z.μ.restrict Z.D) :=
    (hc.comp (continuous_mul_const h)).aestronglyMeasurable
  rw [MeasureTheory.memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hmeas]
  have := lintegral_fundamentalDomain_mul_right Z (f := fun y => ‖f y‖ₑ ^ (2 : ℝ≥0∞).toReal) (fun a g => by simp only [hi]) h
  rw [this, ← eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  exact hm.eLpNorm_lt_top

theorem sphericalL2_hecke [Z.μ.IsMulRightInvariant] {Sg : Finset (RamanujanSelberg.Pl k)} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg)
    (g : GL (Fin r) (v.adicCompletion k)) {f : RamanujanSelberg.G k r → ℂ} (hf : Z.L2 Sg f) : Z.L2 Sg (RamanujanSelberg.hecke v g f) := by
  obtain ⟨S, -, hS⟩ := exists_finset_hecke_eq_sum v g
  have e : RamanujanSelberg.hecke v g f = fun x => ∑ c ∈ S, f (x * RamanujanSelberg.finitePlaceEmbedding v c.out) := funext (hS f)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; exact continuous_finsetSum _ fun c _ => hf.1.comp (continuous_mul_const _)
  · intro a x; rw [e]; simp only [mul_assoc, hf.2.1]
  · intro v' hv' x hx y
    by_cases hvv : v' = v
    · subst hvv; exact hecke_right_invariant v' g (hf.2.2.1 v' hv') x hx y
    · rw [e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_assoc, jFin_comm hvv, ← mul_assoc, hf.2.2.1 v' hv' x hx]
  · rw [e]; exact memLp_finsetSum _ fun c _ => memLp_fundamentalDomain_mul_right Z hf.1 hf.2.1 hf.2.2.2 _

end meas

theorem heckeWordsPreserveSphericalL2_of (hR : AdelicHaarRightInvariant) : HeckeWordsPreserveSphericalL2 := by
  intro k _ _ _ r Z hr Sg l w w₁ a hl hw hw₁
  refine ⟨?_, heckeWord_smul_add l a w w₁⟩
  haveI := hR k r Z hr
  induction l with
  | nil => exact hw
  | cons p l ih =>
    exact sphericalL2_hecke Z (hl p List.mem_cons_self) p.2 (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

theorem adelicHaarRightInvariant_of (h : Unimod) : AdelicHaarRightInvariant := fun k _ _ _ r Z _ => (h k r Z).1

end ArtinGaloisProofs.HeckeSpectralMeasurePair
