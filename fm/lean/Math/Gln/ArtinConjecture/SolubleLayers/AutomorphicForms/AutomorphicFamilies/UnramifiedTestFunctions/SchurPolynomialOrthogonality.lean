import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.TorusContinuity
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
open MeasureTheory Matrix ArtinGalois.AW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.BaseChangeLemmaOfInputs ArtinGaloisProofs.MatchedMeanOne
open scoped Classical ComplexConjugate
namespace ArtinSoluble.X.Fr.Out.WhittakerMean
variable {n : ℕ}

open MvPolynomial in
theorem sym_mem (A : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (h : ∀ k, psum _ _ k ∈ A) {P : MvPolynomial (Fin n) ℂ} (s : P.IsSymmetric) : P ∈ A := by
  have es (k) : esymm _ _ k ∈ A := by
    induction k using Nat.strong_induction_on with | _ k ih => ?_
    obtain rfl | k0 := eq_or_ne k 0; · simp
    rw [← inv_smul_smul₀ ((Nat.cast_ne_zero (R := ℂ)).2 k0) (esymm _ _ k), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum]
    have sg := pow_mem (neg_mem A.one_mem)
    exact A.smul_mem (mul_mem (sg _) (sum_mem fun a m => mul_mem (mul_mem (sg _) (ih _ (Finset.mem_filter.1 m).2)) (h _))) _
  obtain ⟨V, e⟩ := esymmAlgHom_surjective ℂ le_rfl ⟨P, s⟩
  rw [← show _ = P from congrArg Subtype.val e, esymmAlgHom_apply]
  exact eval₂_mem (fun _ _ => A.algebraMap_mem _) fun _ => es _

theorem schur_mem {α : Type} (A : Subalgebra ℂ (α → ℂ)) {e : α → Fin n → ℂ} (h : ∀ k : ℕ, (fun o => ∑ i, e o i ^ k) ∈ A) {z} (d : ∀ o, ∏ i, e o i = z) (μ) :
    (fun o => SymplecticTransfer.schur μ (e o)) ∈ A := by
  simp only [SymplecticTransfer.schur, d, det_apply', of_apply]
  have sm (c : ℂ) (f : α → ℂ) (m : f ∈ A) : (fun o => c * f o) ∈ A := A.smul_mem m c
  apply sm; rw [← Finset.sum_fn]; refine sum_mem fun σ _ => ?_
  apply sm; rw [← Finset.prod_fn]; refine prod_mem fun i _ => ?_
  unfold SymplecticTransfer.hc; split_ifs
  · exact sym_mem (A.comap (Pi.algHom _ _ fun o => MvPolynomial.aeval (e o))) (fun k => by
      rw [Subalgebra.mem_comap]; convert h k; simp [MvPolynomial.psum]) (MvPolynomial.hsymm_isSymmetric _ _ _)
  exact A.zero_mem

theorem schur_congr {x y : Fin n → ℂ} (h : ∀ k : ℕ, ∑ i, x i ^ k = ∑ i, y i ^ k) (d : ∏ i, x i = ∏ i, y i) (μ) : SymplecticTransfer.schur μ x = SymplecticTransfer.schur μ y :=
  schur_mem (AlgHom.equalizer (Pi.evalAlgHom ℂ _ false) (Pi.evalAlgHom ℂ _ true)) (e := fun b => bif b then y else x) h (Bool.rec d rfl) μ

variable {μ ν : Fin (2 * n + 1) → ℤ} (hμ : Antitone μ) (hν : Antitone ν)
include hμ hν

theorem orth_alt : ∫ θ, weylNumeratorGL μ (snocInvProd (ep θ)) * conj (weylNumeratorGL ν (snocInvProd (ep θ))) ∂nu (2 * n) = if ∃ c, ∀ i, μ i = ν i + c then ((2 * n + 1).factorial : ℂ) else 0 := by
  let d (l : Fin (2 * n + 1) → ℤ) (i) : ℤ := l i + (2 * n + 1 : ℕ) - 1 - i.val
  have anti {l} (h : Antitone l) : StrictAnti (d l) := fun i j lt => by have := h lt.le; simp only [d]; omega
  have ex (θ) : weylNumeratorGL μ (snocInvProd (ep θ)) * conj (weylNumeratorGL ν (snocInvProd (ep θ))) = ∑ s : Equiv.Perm (Fin (2 * n + 1)) × Equiv.Perm (Fin (2 * n + 1)),
      ((s.1.sign : ℤ) : ℂ) * ((s.2.sign : ℤ) : ℂ) * ∏ j, snocInvProd (ep θ) j ^ (d μ (s.1 j) + -d ν (s.2 j)) := by
    rw [alternantA_eq_sum_perm, alternantA_eq_sum_perm, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [map_mul, map_intCast, map_prod, conj_zpow_of_norm (norm_snocInvProd_torusExp θ _), zpow_add₀ (snocInvProd_torusExp_ne_zero θ _), Finset.prod_mul_distrib]
    exact mul_mul_mul_comm ..
  have key (σ τ : Equiv.Perm (Fin (2 * n + 1))) : (∀ i : Fin (2 * n), d μ (σ i.castSucc) + -d ν (τ i.castSucc) = d μ (σ (.last _)) + -d ν (τ (.last _))) ↔
      σ = τ ∧ ∃ c, ∀ i, μ i = ν i + c := by
    refine ⟨fun h => ?_, by rintro ⟨rfl, c, h⟩ i; simp only [d, h]; ring⟩
    generalize e : d μ (σ (.last _)) + -d ν (τ (.last _)) = c at h
    exact (perm_shift _ _ (anti hμ) (anti hν) σ τ c (Fin.lastCases (by omega) fun i => by have := h i; omega)).imp_right
      fun h => ⟨c, fun i => by have := h i; simp only [d] at this; omega⟩
  simp only [ex]
  rw [integral_finsetSum _ fun _ _ => (monoSU_int _).const_mul _]
  simp only [integral_const_mul, int_monoSU, key]
  by_cases h : ∃ c, ∀ i, μ i = ν i + c <;> simp [h, Fintype.sum_prod_type, sign_sq, Fintype.card_perm]

theorem orth (W : WeylSU) {sp : Prop} (s : sp) (m : Measure (grp n sp)) [IsProbabilityMeasure m] [m.IsMulLeftInvariant] {ζ : Circle} {e : grp n sp → Fin (2 * n + 1) → ℂ}
    (h : ∀ o, ((ζ : ℂ) • o.val.val).charpoly = ∏ i, (Polynomial.X - Polynomial.C (e o i))) :
    Integrable (fun o => SymplecticTransfer.schur μ (e o) * SymplecticTransfer.schur ν fun i => conj (e o i)) m ∧
    ∫ o, SymplecticTransfer.schur μ (e o) * SymplecticTransfer.schur ν (fun i => conj (e o i)) ∂m = if ∃ c, ∀ i, μ i = ν i + c then (ζ : ℂ) ^ (∑ i, μ i - ∑ i, ν i) else 0 := by
  have rt (o : grp n sp) : ((ζ : ℂ) • o.val.val).charpoly.roots = Finset.univ.val.map (e o) := by
    rw [h, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (e o)), Multiset.map_map]; rfl
  have tr (o) (k : ℕ) : ∑ i, e o i ^ k = (ζ : ℂ) ^ k * (o.val.val ^ k).trace := by
    rw [← smul_eq_mul ((ζ : ℂ) ^ k), ← trace_smul, ← smul_pow, ArtinGaloisProofs.SpecialUnitaryWeylMoments.trace_pow', rt, Multiset.map_map]; rfl
  have dt (o) : ∏ i, e o i = (ζ : ℂ) ^ (2 * n + 1) := by
    rw [Finset.prod_eq_multiset_prod, ← rt, ← det_eq_prod_roots_charpoly, det_smul, show o.val.val.det = 1 from (if_pos s).mp o.2]; simp
  have mem : (fun o => SymplecticTransfer.schur μ (e o) * SymplecticTransfer.schur ν fun i => conj (e o i)) ∈ TracePolynomials n sp := mul_mem
    (schur_mem (TracePolynomials n sp) (fun k => by simp only [tr]; exact (TracePolynomials n sp).smul_mem (Algebra.subset_adjoin ⟨k, .inl rfl⟩) _) dt μ)
    (schur_mem (TracePolynomials n sp) (e := fun o i => conj (e o i)) (fun k => by
      simp only [← map_pow (starRingEnd ℂ), ← map_sum, tr, map_mul]; exact (TracePolynomials n sp).smul_mem (Algebra.subset_adjoin ⟨k, .inr rfl⟩) _)
      (fun o => (map_prod ..).symm.trans (congrArg _ (dt o))) ν)
  have : BorelSpace (grp n sp) := ⟨rfl⟩
  obtain ⟨ct, C, bd⟩ := continuous_bounded_of_mem_tracePolynomials _ mem
  refine ⟨.of_bound ct.aestronglyMeasurable C (.of_forall bd), ?_⟩
  rw [W n sp s m ‹_› ‹_› _ mem, torusMean_eq, integral_congr_ae (g := fun θ => (ζ : ℂ) ^ (∑ i, μ i - ∑ i, ν i) * (weylNumeratorGL μ (snocInvProd (ep θ)) * conj (weylNumeratorGL ν (snocInvProd (ep θ))))),
    integral_const_mul, orth_alt hμ hν]
  · have := (Nat.cast_ne_zero (R := ℂ)).2 (2 * n + 1).factorial_ne_zero
    split_ifs; field_simp; simp
  refine .of_forall fun θ => ?_
  have dg := val_mk_diagonal_snocInvProd s θ
  dsimp only
  generalize ArtinGalois.PW.mkG n sp _ = o at dg ⊢
  have a (k : ℕ) : ∑ i, e o i ^ k = ∑ i, (ζ * snocInvProd (ep θ) i) ^ k := by rw [tr, dg]; simp [diagonal_pow, mul_pow, Finset.mul_sum]
  have b : ∏ i, e o i = ∏ i, ζ * snocInvProd (ep θ) i := by simp [dt, Finset.prod_mul_distrib, prod_snocInvProd_exp_eq_one]
  have cj (l) : conj (weylNumeratorGL l (snocInvProd (ep θ))) = weylNumeratorGL l fun i => conj (snocInvProd (ep θ) i) := by simp [alternantA_eq_sum_perm]
  rw [schur_congr a b, schur_congr (x := fun i => conj (e o i)) (y := fun i => conj (ζ : ℂ) * conj (snocInvProd (ep θ) i)) (fun k => by simpa using congrArg conj (a k))
    (by simpa using congrArg conj b), SymplecticTransfer.LC.schur_mul (by simp), SymplecticTransfer.LC.schur_mul (by simp), ofReal_norm_sq_eq_mul_conj, cj, cj, ← schur_mul_alternantA_zero μ hμ _ (snocInvProd_torusExp_ne_zero θ),
    ← schur_mul_alternantA_zero ν hν _ (by simp [snocInvProd_torusExp_ne_zero]), zpow_sub₀ (by simp), ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow]
  ring

end ArtinSoluble.X.Fr.Out.WhittakerMean
