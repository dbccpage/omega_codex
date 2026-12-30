import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.HeckeAdjoint
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.SatakeParameters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PeterssonAdjoint
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinGaloisProofs.IntegralityThetaTwist (w0 transposeInverse_diagonal map_w0 dia_top_mul_comm out_eq)

section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

theorem blockScalar_inv_eq_longElement_conj {R : Type} [CommRing R] (i : ℕ) (hi : i ≤ n) (t : Rˣ) :
    (RamanujanSelberg.blockScalarDiagonal i t : GL (Fin n) R)⁻¹ = w0 n R * (RamanujanSelberg.blockScalarDiagonal n t⁻¹ * RamanujanSelberg.blockScalarDiagonal (n - i) t) * w0 n R := by
  rw [← transposeInverse_diagonal i hi t]
  apply Units.ext
  rw [ArtinGaloisProofs.IntegralityThetaTwist.th_val]
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem top_inv {φ : RamanujanSelberg.G F n → ℂ} (hne : φ ≠ 0) {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a)
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) :
    ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹)) = (a.esymm n)⁻¹ * φ x := by
  have top : ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) = a.esymm n * φ x := fun x => by
    have e := h.2.2 ϖ hϖ n le_rfl x
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun y => dia_top_mul_comm ϖ y) φ h.2.1 x, Nat.sub_self, Nat.mul_zero, pow_zero] at e
    simpa using e
  have hd : (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ * RamanujanSelberg.blockScalarDiagonal n ϖ : GL (Fin n) (v.adicCompletion F)) = 1 := by
    rw [show (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ : GL (Fin n) (v.adicCompletion F)) = (RamanujanSelberg.blockScalarDiagonal n ϖ)⁻¹ from Units.ext rfl, inv_mul_cancel]
  have e : ∀ x, φ x = a.esymm n * φ (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹)) := fun x => by
    have := top (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹))
    rwa [mul_assoc, ← map_mul, hd, map_one, mul_one] at this
  have en : a.esymm n ≠ 0 := fun e0 => hne (funext fun x => by rw [e x, e0, zero_mul]; rfl)
  intro x
  rw [e x, inv_mul_cancel_left₀ en]

theorem hecke_inv {φ : RamanujanSelberg.G F n → ℂ} (hne : φ ≠ 0) {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a)
    {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) {i : ℕ} (hi : i ≤ n) (x : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹ φ x =
      ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) * (a.esymm (n - i) * (a.esymm n)⁻¹) * φ x := by
  have hk := h.2.1
  set d : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal (n - i) ϖ with hd
  set c : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ with hc
  have hw : (w0 n (v.adicCompletion F)) ∈ RamanujanSelberg.KO v n := ⟨w0 n _, map_w0 _⟩
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := F) (n := n) (v := v) (c * d)
  obtain ⟨J', hJ'⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := F) (n := n) (v := v) d
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ hJ'
  have e1 : RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹ φ x = RamanujanSelberg.hecke v (c * d) φ x := by
    rw [ArtinGaloisProofs.a12_satake.hecke_J hk hw hw (blockScalar_inv_eq_longElement_conj i hi ϖ) hJ x,
      ArtinGaloisProofs.a12_satake.hecke_J hk (one_mem _) (one_mem _) (show c * d = 1 * (c * d) * 1 by group) hJ x]
  have e2 : RamanujanSelberg.hecke v (c * d) φ x = RamanujanSelberg.hecke v d φ (x * RamanujanSelberg.finitePlaceEmbedding v c) := by
    let Q := GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n
    have ob : MulAction.orbit (RamanujanSelberg.KO v n) ((c * d : GL (Fin n) (v.adicCompletion F)) : Q) =
        (fun h : Q => c • h) '' MulAction.orbit (RamanujanSelberg.KO v n) (d : Q) := by
      have hh : ∀ k : RamanujanSelberg.KO v n, k • ((c * d : GL (Fin n) (v.adicCompletion F)) : Q) = c • (k • (d : Q)) := fun k => by
        show (((k : GL (Fin n) (v.adicCompletion F)) * (c * d) : GL (Fin n) (v.adicCompletion F)) : Q) =
          ((c * ((k : GL (Fin n) (v.adicCompletion F)) * d) : GL (Fin n) (v.adicCompletion F)) : Q)
        rw [← mul_assoc, ← dia_top_mul_comm, mul_assoc]
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k • (d : Q), ⟨k, rfl⟩, (hh k).symm⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, hh k⟩
    unfold RamanujanSelberg.hecke
    rw [ob]
    refine (finsum_mem_image (MulAction.injective c).injOn).trans (finsum_mem_congr rfl fun y _ => ?_)
    conv_lhs => rw [← QuotientGroup.out_eq' y]
    rw [MulAction.Quotient.smul_mk, out_eq hk, smul_eq_mul, map_mul, mul_assoc]
  rw [e1, e2, h.2.2 ϖ hϖ (n - i) (Nat.sub_le n i), top_inv hne h hϖ, Nat.sub_sub_self hi, Nat.mul_comm (n - i) i]
  ring

theorem ex_unif (v : RamanujanSelberg.Pl F) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hv : Valued.v (algebraMap F (v.adicCompletion F) π) = WithZero.exp (-1 : ℤ) := by
    rw [← hπ]; exact v.valuedAdicCompletion_eq_valuation' π
  refine ⟨Units.mk0 _ (fun h0 => ?_), hv⟩
  rw [h0, map_zero] at hv
  exact WithZero.exp_ne_zero hv.symm

theorem esymm_eq {a b : Multiset ℂ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  have e : (a.map fun t => Polynomial.X - Polynomial.C t).prod = (b.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rw [← Polynomial.roots_multiset_prod_X_sub_C a, e, Polynomial.roots_multiset_prod_X_sub_C]

end loc

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem pet_eq_zero_of_pet_self_eq_zero (hF : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB) (g : GlobalChoices k) {φ ψ : RamanujanSelberg.G k N → ℂ}
    (hψ : RamanujanSelberg.IsCuspForm ψ) (h0 : peterssonProduct g ψ ψ = 0) : peterssonProduct g φ ψ = 0 := by
  set μ := (g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)
  have e : ∀ x, ψ x * conj (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [Complex.mul_conj']; simp
  have hi : Integrable (fun x => ‖ψ x‖ ^ 2) μ := by
    have := (int_pair hF g hψ hψ 1 1).re
    simpa [μ, e, ← Complex.ofReal_pow] using this
  have h1 : ∫ x, ‖ψ x‖ ^ 2 ∂μ = 0 := by
    unfold peterssonProduct at h0
    simp only [e, integral_complex_ofReal] at h0
    exact_mod_cast h0
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖ψ x‖) hi).1 h1
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h2] with x hx
  have : ψ x = 0 := by simpa using hx
  simp [this]

theorem pair_eig (hF : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB) (g : GlobalChoices k) (hN : 0 < N) {φ ψ : RamanujanSelberg.G k N → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (hψ : RamanujanSelberg.IsCuspForm ψ) (hs : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.SameCen φ ψ) {v : RamanujanSelberg.Pl k} {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v ψ b) (hp : peterssonProduct g φ ψ ≠ 0) {i : ℕ} (hi : i ≤ N) :
    a.esymm i = conj (b.esymm (N - i) * (b.esymm N)⁻¹) := by
  obtain ⟨ϖ, hϖ⟩ := ex_unif v
  have e := adj hF g hN hφ hψ hs ha.2.1 hb.2.1 (RamanujanSelberg.blockScalarDiagonal i ϖ)
  set s : ℂ := ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (N - i)) with es
  have hs0 : s ≠ 0 := by
    refine pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have e1 : RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ = fun x => (s * a.esymm i) * φ x := funext fun x => by
    rw [ha.2.2 ϖ hϖ i hi x]
  have e2 : RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹ ψ = fun x => (s * (b.esymm (N - i) * (b.esymm N)⁻¹)) * ψ x :=
    funext fun x => hecke_inv hψ.ne hb hϖ hi x
  have l1 : ∀ c : ℂ, peterssonProduct g (fun x => c * φ x) ψ = c * peterssonProduct g φ ψ := fun c => by
    simp only [peterssonProduct, mul_assoc, integral_const_mul]
  have l2 : ∀ c : ℂ, peterssonProduct g φ (fun x => c * ψ x) = conj c * peterssonProduct g φ ψ := fun c => by
    simp only [peterssonProduct, map_mul, mul_left_comm _ (conj c), integral_const_mul]
  rw [e1, e2, l1, l2] at e
  have := mul_right_cancel₀ hp e
  rw [map_mul, show conj s = s by simp [s]] at this
  exact mul_left_cancel₀ hs0 this

end ArtinGaloisProofs.PeterssonAdjoint

open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

theorem ArtinGalois.AutomorphicHeckeAnalysis.PtR2.peterssonOrthogonalOfSatakeNe_holds : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.PeterssonOrthogonalOfSatakeNe := by
  intro hF k _ _ g N Sg φ ψ a b hN hφ hψ ha hb hex hs
  obtain ⟨w, hw, hne⟩ := hex
  by_contra hp
  have hq : peterssonProduct g ψ ψ ≠ 0 := fun h0 => hp (ArtinGaloisProofs.PeterssonAdjoint.pet_eq_zero_of_pet_self_eq_zero hF g hψ h0)
  have hs' : ArtinGalois.AutomorphicHeckeAnalysis.PtR2.SameCen ψ ψ := fun z => by
    obtain ⟨c, hc⟩ := hs z
    exact ⟨c, fun x => ⟨(hc x).2, (hc x).2⟩⟩
  refine hne (ArtinGaloisProofs.PeterssonAdjoint.esymm_eq (ha w hw).1 (hb w hw).1 fun i hi => ?_)
  rw [ArtinGaloisProofs.PeterssonAdjoint.pair_eig hF g hN hφ hψ hs (ha w hw) (hb w hw) hp hi,
    ArtinGaloisProofs.PeterssonAdjoint.pair_eig hF g hN hψ hψ hs' (hb w hw) (hb w hw) hq hi]
