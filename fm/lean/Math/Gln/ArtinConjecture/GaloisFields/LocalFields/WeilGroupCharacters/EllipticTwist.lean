import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.FixedVectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EllipticTwist
open LocalCorrespondence

variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev O (x : LocalCorrespondence.LF) := x.v.adicCompletionIntegers x.F

theorem unif_lt {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) < 1 := by
  rw [h, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

theorem norm_eq {ϖ ϖ' : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (h' : RamanujanSelberg.Unif x.v ϖ') : ‖(ϖ : x.K)‖ = ‖(ϖ' : x.K)‖ :=
  le_antisymm (Valued.toNormedField.norm_le_iff.2 (le_of_eq (h.trans h'.symm)))
    (Valued.toNormedField.norm_le_iff.2 (le_of_eq (h'.trans h.symm)))

theorem norm_lt {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ < 1 :=
  Valued.toNormedField.norm_lt_one_iff.2 (unif_lt h)

theorem norm_O (a : O x) : ‖(a : x.K)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 a.2

def pO {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : O x :=
  ⟨ϖ, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (le_of_lt (unif_lt h))⟩

theorem res_dvd {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (d : O x) (hd : IsLocalRing.residue (O x) d = 0) :
    ‖(d : x.K)‖ ≤ ‖(ϖ : x.K)‖ := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hd
  refine Valued.toNormedField.norm_le_iff.2 ?_
  rw [h]
  have h1 : Valued.v (d : x.K) < 1 := lt_of_le_of_ne d.2 hd
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, show (-1 : ℤ) + 1 = 0 by norm_num, WithZero.exp_zero]

theorem det_exp (X : Matrix (Fin n) (Fin n) (O x)) (p : O x) :
    ∃ r : O x, (1 + p • X).det = 1 + p * (X.trace + p * r) :=
  ⟨(1 + (Polynomial.X : (O x)[X]) • X.map Polynomial.C).det.divX.divX.eval p, by
    rw [Matrix.det_one_add_smul]; ring⟩

def u {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (t : O x) : x.Kˣ :=
  Units.mk0 (1 + (ϖ : x.K) ^ m * (t : x.K)) (fun e => by
    have e1 : (ϖ : x.K) ^ m * (t : x.K) = -1 := by linear_combination e
    have e2 : ‖(ϖ : x.K) ^ m * (t : x.K)‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
        (pow_lt_one₀ (norm_nonneg _) (norm_lt h) (by omega)) (norm_O t)
    rw [e1, norm_neg, norm_one] at e2
    exact lt_irrefl _ e2)

theorem u_val {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (t : O x) :
    (u h hm t : x.K) = 1 + (ϖ : x.K) ^ m * (t : x.K) := rfl

theorem norm_u {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (t : O x) : ‖(u h hm t : x.K)‖ = 1 := by
  have e2 : ‖(ϖ : x.K) ^ m * (t : x.K)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (norm_lt h) (by omega)) (norm_O t)
  rw [u_val, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_gt e2), norm_one,
    max_eq_left e2.le]

theorem exists_residue_addChar_eq {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (μ : x.Kˣ →* ℂˣ)
    (hμ : ∀ z : x.Kˣ, ‖(z : x.K) - 1‖ ≤ ‖(ϖ : x.K) ^ (m + 1)‖ → μ z = 1) :
    ∃ η : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ, ∀ t : O x, η (IsLocalRing.residue (O x) t) = (μ (u h hm t) : ℂ) := by
  have key : ∀ t t' s : O x, IsLocalRing.residue (O x) s = IsLocalRing.residue (O x) t + IsLocalRing.residue (O x) t' →
      (μ (u h hm s) : ℂ) = (μ (u h hm t) : ℂ) * (μ (u h hm t') : ℂ) := by
    intro t t' s hs
    have hd : IsLocalRing.residue (O x) (t + t' + pO h ^ m * (t * t') - s) = 0 := by
      have hp : IsLocalRing.residue (O x) (pO h) = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
        exact ne_of_lt (unif_lt h)
      rw [map_sub, map_add, map_add, map_mul, map_pow, hp, zero_pow (by omega), zero_mul, add_zero, hs, sub_self]
    have hd' := res_dvd h _ hd
    have h1 : μ (u h hm t * u h hm t' * (u h hm s)⁻¹) = 1 := by
      refine hμ _ ?_
      have hne := (u h hm s).ne_zero
      have e : ((u h hm t * u h hm t' * (u h hm s)⁻¹ : x.Kˣ) : x.K) - 1 =
          (ϖ : x.K) ^ m * ((t + t' + pO h ^ m * (t * t') - s : O x) : x.K) / (u h hm s : x.K) := by
        push_cast
        field_simp
        simp only [u_val, pO]
        ring
      rw [e, norm_div, norm_u, div_one, pow_succ, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hd' (norm_nonneg _)
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h1
    rw [← h1, Units.val_mul]
  have hu0 : u h hm (0 : O x) = 1 := Units.ext (by simp [u_val])
  have hc := Function.surjInv_eq (IsLocalRing.residue_surjective (R := O x))
  let c := Function.surjInv (IsLocalRing.residue_surjective (R := O x))
  refine ⟨⟨fun a => (μ (u h hm (c a)) : ℂ), ?_, fun a b => key _ _ _ (by simp only [c, hc])⟩, fun t => ?_⟩
  · have e := key 0 0 (c 0) (by simp [c, hc])
    simpa [hu0] using e
  · have e := key t 0 (c (IsLocalRing.residue (O x) t)) (by simp [c, hc])
    simpa [hu0] using e

theorem shift (ψ₀ η : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (hψ : ψ₀ ≠ 1) : ∃ c, ∀ t, η t = ψ₀ (c * t) := by
  have : Finite (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := Nat.finite_of_card_ne_zero (by
    rw [AutomorphyLiftingStatement.card_res x.v]; exact fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
  have : Fintype (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := Fintype.ofFinite _
  have hb : Function.Bijective (AddChar.mulShift ψ₀) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ), AddChar.card_eq.symm⟩
  obtain ⟨c, hc⟩ := hb.2 η
  exact ⟨c, fun t => by rw [← hc, AddChar.mulShift_apply]⟩

theorem irr_shift (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (c : ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) (h : Irreducible β.charpoly) :
    Irreducible (β + Matrix.scalar (Fin n) c).charpoly := by
  rw [show β + Matrix.scalar (Fin n) c = β - Matrix.scalar (Fin n) (-c) by rw [map_neg, sub_neg_eq_add],
    Matrix.charpoly_sub_scalar]
  have e := (MulEquiv.irreducible_iff (Polynomial.algEquivAevalXAddC (-c)) (x := β.charpoly)).2 h
  rwa [Polynomial.algEquivAevalXAddC_apply, ← Polynomial.comp_eq_aeval] at e

theorem isOpen_dker {ϖ : x.Kˣ} {e : ℕ} (μ : x.Kˣ →* ℂˣ)
    (hμ : ∀ z : x.Kˣ, ArtinGalois.EllipticPrimeRank.Congr x ϖ e (z : x.K) → μ z = 1) :
    IsOpen ((ArtinGaloisProofs.FixedVectorsInvariantFunctionals.characterDetKer (n := n) μ : Subgroup (x.G n)) : Set (x.G n)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hc : Continuous fun g : x.G n => g.val.det := Units.continuous_val.matrix_det
  have hb : IsOpen (Metric.ball (1 : x.K) ‖(ϖ : x.K) ^ e‖) := Metric.isOpen_ball
  refine Filter.mem_of_superset ((hb.preimage hc).mem_nhds ?_) ?_
  · simp [Metric.mem_ball, ϖ.ne_zero]
  · intro g hg
    show μ (GeneralLinearGroup.det g) = 1
    refine hμ _ ?_
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hg
    exact hg.le

theorem det_g {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) (X : Matrix (Fin n) (Fin n) (O x)) (g : x.G n)
    (hg : g.val = 1 + ϖ.val ^ m • X.map (fun y => (y : x.K))) :
    ∃ t : O x, GeneralLinearGroup.det g = u h hm t ∧
      IsLocalRing.residue (O x) t = (X.map (IsLocalRing.residue (O x))).trace := by
  obtain ⟨r, hr⟩ := det_exp X (pO h ^ m)
  refine ⟨X.trace + pO h ^ m * r, Units.ext ?_, ?_⟩
  · rw [GeneralLinearGroup.val_det_apply, hg, u_val]
    have e : (1 : Matrix (Fin n) (Fin n) x.K) + ϖ.val ^ m • X.map (fun y => (y : x.K)) =
        (O x).subtype.mapMatrix (1 + pO h ^ m • X) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [pO]
      · simp [pO, hij]
    rw [e, ← RingHom.map_det, hr]
    simp [pO]
  · have hp : IsLocalRing.residue (O x) (pO h) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
      exact ne_of_lt (unif_lt h)
    rw [map_add, map_mul, map_pow, hp, zero_pow (by omega), zero_mul, add_zero]
    simp [Matrix.trace, map_sum]

theorem main (x : LocalCorrespondence.LF) (n e : ℕ) (σ : LocalCorrespondence.Irr x n) (μ : x.Kˣ →* ℂˣ) (ϖ : x.Kˣ) (hσ : ArtinGalois.EllipticPrimeRank.Ell e σ)
    (hϖ : RamanujanSelberg.Unif x.v ϖ) (hμ : ∀ z : x.Kˣ, ArtinGalois.EllipticPrimeRank.Congr x ϖ e (z : x.K) → μ z = 1) :
    ∃ τ : LocalCorrespondence.Irr x n, σ.IsDetCharacterTwist μ τ ∧ ArtinGalois.EllipticPrimeRank.Ell e τ := by
  obtain ⟨he, ϖ₁, ψ₀, β, a, h₁, hψ, hβ, ha, hiso⟩ := hσ
  refine ⟨ArtinGaloisProofs.FixedVectorsInvariantFunctionals.twist σ μ (isOpen_dker μ hμ), ⟨LinearEquiv.refl ℂ σ.V, fun g b => rfl⟩, he, ?_⟩
  have hm : 1 ≤ e - 1 := by omega
  obtain ⟨η, hη⟩ := exists_residue_addChar_eq h₁ hm μ (fun z hz => hμ z (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e), norm_pow, norm_eq h₁ hϖ, ← norm_pow] at hz
    exact hz))
  obtain ⟨c, hc⟩ := shift ψ₀ η hψ
  refine ⟨ϖ₁, ψ₀, β + Matrix.scalar (Fin n) c, a, h₁, hψ, irr_shift β c hβ, ha, fun X g hg => ?_⟩
  obtain ⟨t, ht, htr⟩ := det_g h₁ hm X g hg
  have e1 : (Matrix.scalar (Fin n) c * X.map (IsLocalRing.residue (O x))).trace =
      c * (X.map (IsLocalRing.residue (O x))).trace := by
    simp [Matrix.trace, Matrix.diagonal_mul, Finset.mul_sum]
  show (μ (GeneralLinearGroup.det g) : ℂ) • σ.π g a = _
  rw [ht, ← hη, hc, htr, hiso X g hg, smul_smul, add_mul, Matrix.trace_add, e1, AddChar.map_add_eq_mul, mul_comm]
  rfl

end ArtinGaloisProofs.EllipticTwist

theorem ArtinGalois.EllipticWhittakerLocal.twistEllipticClaim_holds : ArtinGalois.EllipticWhittakerLocal.TwistEllipticClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.TwistEllipticClaim ArtinGalois.EllipticWhittakerLocal.TwEllSt
  intro x n e σ μ ϖ _ hσ hϖ hμ
  exact ArtinGaloisProofs.EllipticTwist.main x n e σ μ ϖ hσ hϖ hμ
