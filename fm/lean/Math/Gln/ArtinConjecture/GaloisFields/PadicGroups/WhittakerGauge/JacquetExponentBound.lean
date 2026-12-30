import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.AnnihilatingPolynomial
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeRecursion
open LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB

variable {x : LocalCorrespondence.LF} {n : ℕ}

def HasJacquetExponentBound (σ : LocalCorrespondence.Irr x n) : Prop := ∃ ϖ' : x.Kˣ, ‖ϖ'.val‖ = (qv x.v)⁻¹ ∧ ∀ i : ℕ, i + 1 < n → ∃ A : Multiset ℂ,
  (∀ a ∈ A, ‖a‖ ≤ (x.q : ℝ) ^ (((i : ℝ) + 1) / 2)) ∧
  ∀ y, aeval (σ.π (dg fun l => ϖ' ^ wI n i l)) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr A) y ∈ cv σ.π (unipotentRadicalGL (wI n i) x.K)

theorem diagonalElement_pow (f : Fin n → x.Kˣ) (j : ℕ) : (dg f) ^ j = dg (f ^ j) := by
  induction j with
  | zero => exact Units.ext (by simp [dg])
  | succ j ih => rw [pow_succ, ih, ← diagonalGL_mul₂, pow_succ]

theorem diagonalElement_comm (f f' : Fin n → x.Kˣ) : dg f * dg f' = dg f' * dg f := by
  rw [← diagonalGL_mul₂, ← diagonalGL_mul₂, mul_comm]

theorem sum_eq (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (i : ℕ) (Z : x.G n)
    (hZ : Z = dg fun l => D.ϖ ^ wI n i l) (Q : ℂ[X]) (ν : Fin n → ℤ) (k : x.G n) :
    ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * LocalCorrespondence.ev (fun g => Λ (σ.π g a))
      (diagonal (fun l => (D.ϖ ^ (ν l + (j : ℤ) * (if l.val ≤ i then 1 else 0))).val) * k.val) =
    Λ (σ.π (uniformizerPowerDiagonal₂ D ν) (aeval (σ.π Z) Q (σ.π k a))) := by
  have e : ∀ j : ℕ, diagonal (fun l => (D.ϖ ^ (ν l + (j : ℤ) * (if l.val ≤ i then 1 else 0))).val) * k.val =
      (uniformizerPowerDiagonal₂ D ν * Z ^ j * k).val := fun j => by
    rw [hZ, diagonalElement_pow, uniformizerPowerDiagonal₂, ← diagonalGL_mul₂, Units.val_mul]
    congr 1
    show _ = diagonal _
    congr 1; funext l
    simp only [Pi.mul_apply, Pi.pow_apply, wI]
    congr 1
    rw [← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add]; congr 1; ring
  simp only [e, LocalFunctionalEquation.ev_val, map_mul, Module.End.mul_apply, map_pow]
  rw [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul]


theorem recI (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x n) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (hE : HasJacquetExponentBound σ) {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : IsWhittakerFunctional₃ ψ σ Λ) (a : σ.V) (i : Fin n) (hi : i.val + 1 < n) :
    ∃ Q : ℂ[X], Q.Monic ∧ (∀ ζ ∈ Q.roots, ‖ζ‖ ≤ (x.q : ℝ) ^ (((i.val : ℝ) + 1) / 2)) ∧
      ∃ c : ℕ, ArtinGalois.EllipticWhittakerLocal.RecDir D (fun g => Λ (σ.π g a)) i c Q := by
  have g0 := GenericIrreducibleCharacters.good σ
  have hs : Smooth σ.π := g0.1
  obtain ⟨ϖ', hϖ', hE'⟩ := hE
  let μ := wI n i.val
  obtain ⟨A, hAb, hA2⟩ := hE' i.val hi
  let t : x.G n := dg fun l => ϖ' ^ μ l
  let e : x.Kˣ := ϖ'⁻¹ * D.ϖ
  have he : ‖e.val‖ = 1 := by
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hϖ', LocalFunctionalEquation.norm_pi, inv_inv,
      mul_inv_cancel₀ (residueCard_pos₃ x.v).ne']
  let u : Fin n → x.Kˣ := fun l => e ^ μ l
  have hu1 : ∀ l, ‖(u l).val‖ = 1 := fun l => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, he, _root_.one_zpow]
  have hu2 : t * dg u = dg fun l => D.ϖ ^ μ l := by
    rw [← diagonalGL_mul₂]; congr 1; funext l
    simp only [Pi.mul_apply, u, e, ← mul_zpow, mul_inv_cancel_left]
  have hg : dg u ∈ IntegralGLSubgroup x.v (Fin n) := diagonal_mem_integralGL_iff.2 hu1
  have fin := LocalHarmonicAnalysis.Jac.orb_fin hs (integralGLSubgroup_compact (v := x.v) (ι := Fin n)) a
  obtain ⟨N, hN, hfix⟩ := pow_fix hs hg fin.toFinset
  have hU : ∀ w ∈ unipotentRadicalGL μ x.K, t * w * t⁻¹ ∈ unipotentRadicalGL μ x.K := fun w hw => rad_conj (fun l => ϖ' ^ μ l) hw
  have tg : t * dg u = dg u * t := diagonalElement_comm _ _
  have ann : ∀ y ∈ fin.toFinset, aeval (σ.π (t * dg u)) (RecurrencePowerPolynomial A N) y ∈ cv σ.π (unipotentRadicalGL μ x.K) := fun y hy =>
    aeval_RP_mem_cv σ.π hU tg hA2 (hfix y hy)
  have kl : ∀ y ∈ fin.toFinset, ∃ m : ℕ, ∀ ν : Fin n → ℤ, ν ⟨i.val + 1, hi⟩ + m ≤ ν i →
      Λ (σ.π (uniformizerPowerDiagonal₂ D ν) (aeval (σ.π (t * dg u)) (RecurrencePowerPolynomial A N) y)) = 0 := fun y hy => kill D σ hc h1 hΛ i hi (ann y hy)
  choose! m hm using kl
  refine ⟨RecurrencePowerPolynomial A N, monic_RP A hN, fun ζ hζ => ?_, fin.toFinset.sup m, fun ν k hν => ?_⟩
  · obtain ⟨b, hb, e⟩ := exists_norm_eq_of_mem_roots_RP A hN hζ
    rw [e]; exact hAb b hb
  · rw [sum_eq D σ Λ a i.val (t * dg u) hu2 (RecurrencePowerPolynomial A N) ν k.1]
    have hk : k.1 ∈ IntegralGLSubgroup x.v (Fin n) := (LocalFunctionalEquation.KO_eq_integralGL x n) ▸ k.2
    have hy : σ.π k.1 a ∈ fin.toFinset := (Set.Finite.mem_toFinset _).2 ⟨k.1, hk, rfl⟩
    refine hm _ hy ν ?_
    have h1' := hν hi
    have h2 : (m (σ.π k.1 a) : ℤ) ≤ (fin.toFinset.sup m : ℕ) := Nat.cast_le.2 (Finset.le_sup hy)
    omega

theorem recurrence_bound_of_hasJacquetExponentBound (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x n) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (hE : HasJacquetExponentBound σ) {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) : ArtinGalois.EllipticWhittakerLocal.HasNoncentralRecurrences D W := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have key : ∀ i : Fin n, ∃ c : ℕ, i.val + 1 < n → ∃ Q : ℂ[X], Q.Monic ∧
      (∀ ζ ∈ Q.roots, ‖ζ‖ ≤ (x.q : ℝ) ^ (((i.val : ℝ) + 1) / 2)) ∧
      ArtinGalois.EllipticWhittakerLocal.RecDir D (fun g => Λ (σ.π g a)) i c Q := fun i => by
    by_cases hi : i.val + 1 < n
    · obtain ⟨Q, h1', h2, c, h3⟩ := recI D σ hc h1 hE hΛ a i hi
      exact ⟨c, fun _ => ⟨Q, h1', h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc' using key
  refine ⟨Finset.univ.sup c, fun i hi => ?_⟩
  obtain ⟨Q, h1', h2, h3⟩ := hc' i hi
  refine ⟨Q, h1', h2, fun ν k hν => h3 ν k fun h => ?_⟩
  have := hν h
  have h4 : (c i : ℤ) ≤ (Finset.univ.sup c : ℕ) := Nat.cast_le.2 (Finset.le_sup (Finset.mem_univ i))
  omega

def GenericJacquetExponentBound : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), σ.Generic → ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σ → HasJacquetExponentBound σ

theorem whittakerJacquetRecurrenceClaim_of (h : GenericJacquetExponentBound) : ArtinGalois.EllipticWhittakerLocal.WhittakerJacquetRecurrenceClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.WhittakerJacquetRecurrenceClaim ArtinGalois.EllipticWhittakerLocal.WhittakerJacquetRecurrence
  intro x D n σ ψ hc h1 hg he W hW
  exact recurrence_bound_of_hasJacquetExponentBound D σ hc h1 (h x n σ hg he) hW

end ArtinGaloisProofs.WhittakerGaugeRecursion
