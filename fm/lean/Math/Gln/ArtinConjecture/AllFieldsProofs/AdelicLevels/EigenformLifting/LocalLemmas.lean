import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenformStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.CongruenceSubgroupIndex
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.ElementarySymmetricInverse
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.SphericalEigenvalues
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EigenformLifting
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section num
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_one_of_mem_integers₃ {E : LocalLiftingRing.Cf p} {x : AutomorphyLiftingStatement.Ql p} (h : x ∈ LocalLiftingRing.OE E) : ‖x‖ ≤ 1 := by
  have h2 : x ∈ AutomorphyLiftingStatement.Ol p := h.2
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def] at h2
  exact h2

theorem nat_norm_le (m : ℕ) : ‖(m : AutomorphyLiftingStatement.Ql p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ m

theorem nat_norm_one {m : ℕ} (h : ¬ p ∣ m) : ‖(m : AutomorphyLiftingStatement.Ql p)‖ = 1 := by
  have : (m : AutomorphyLiftingStatement.Ql p) = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) (m : ℚ_[p]) := by simp
  rw [this]
  exact (PadicAlgCl.norm_extends p (m : ℚ_[p])).trans
    (Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))

theorem dot_le {ι : Type} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {a b : ι → AutomorphyLiftingStatement.Ql p} (ha : ∀ s, ‖a s‖ ≤ 1)
    (hb : ∀ s, ‖b s‖ ≤ C) : ‖∑ s, a s * b s‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun s _ => by
    rw [norm_mul]
    calc ‖a s‖ * ‖b s‖ ≤ 1 * C := mul_le_mul (ha s) (hb s) (norm_nonneg _) zero_le_one
      _ = C := one_mul C

theorem norm_sub_max {c l : AutomorphyLiftingStatement.Ql p} (hc : ‖c‖ ≤ 1) (h : 1 ≤ ‖c - l‖) : max 1 ‖l‖ ≤ ‖c - l‖ := by
  refine max_le h ?_
  have e : l = c - (c - l) := by ring
  calc ‖l‖ = ‖c + -(c - l)‖ := by rw [← sub_eq_add_neg, ← e]
    _ ≤ max ‖c‖ ‖-(c - l)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ‖c - l‖ := by rw [norm_neg]; exact max_le (hc.trans h) le_rfl
end num

section places
variable {k : Type} [Field k] [NumberField k]

theorem mem_of_dvd (w : Pl k) {p : ℕ} [Fact p.Prime] (hd : p ∣ Ideal.absNorm w.asIdeal) : (p : 𝓞 k) ∈ w.asIdeal := by
  by_contra hp
  let _ := Ideal.Quotient.field w.asIdeal
  have hd' : p ∣ Nat.card (𝓞 k ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  have fin : Finite (𝓞 k ⧸ w.asIdeal) := by
    refine Nat.finite_of_card_ne_zero fun h0 => ?_
    have := Ideal.absNorm_eq_zero_iff.1 (show Ideal.absNorm w.asIdeal = 0 by
      rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply])
    exact w.ne_bot this
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd'
  have hx0 : x ≠ 0 := fun e => by
    rw [e, addOrderOf_zero] at hx
    exact (Fact.out : p.Prime).one_lt.ne hx
  have h1 : (p : 𝓞 k ⧸ w.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  rcases mul_eq_zero.1 h1 with e | e
  · exact hp (Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_natCast]))
  · exact hx0 e

theorem prime_mem_conjPlace_iff [IsCMField k] (p : ℕ) (w : Pl k) : (p : 𝓞 k) ∈ (cP w).asIdeal ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  change IsCMField.ringOfIntegersComplexConj k (p : 𝓞 k) ∈ w.asIdeal ↔ _
  rw [map_natCast]

theorem card_reps {n : ℕ} (w : Pl k) {j : ℕ} (hj : j ≤ 2 * n + 1) {J : Finset (GLv (Fin (2 * n + 1)) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j) J) :
    (J.card : ℂ) = UnitaryTraceFormula.ev w (2 * n + 1) j (EligibleFormCount.Count.trivialSatakeParameters n w) := by
  obtain ⟨k1, h1, k2, h2, e⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := w) (N := 2 * n + 1) (j := j) hj
  rw [ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.heckeElement_eq_cocharacter₂] at hJ
  have hJ' : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (ArtinGaloisProofs.HeckeSpectralMeasurePair.gi w (2 * n + 1) j) J :=
    ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.reps_conv _ h1 h2 e hJ
  have h := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := w) (t := ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 w (2 * n + 1)) (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0_ne w)).2 j hj J hJ' 1
  simp only [ArtinGaloisProofs.HeckeSpectralMeasurePair.sphF_t0, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  have e2 : ArtinGaloisProofs.a12_satake.cc w (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 w (2 * n + 1)) j =
      UnitarySimilitudeShimura.HeckePolynomialTransfer.cT w (2 * n + 1) (ArtinGaloisProofs.HeckeSpectralMeasurePair.t0 w (2 * n + 1)) j := rfl
  rw [e2, ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.cT_eq_ev_ms hj]
  congr 1
  unfold AutomorphicRepresentationsGL.ms EligibleFormCount.Count.trivialSatakeParameters
  have er : Multiset.range (2 * n + 1) = (Finset.univ : Finset (Fin (2 * n + 1))).val.map Fin.val := by
    rw [Fin.univ_val_map, List.ofFn_eq_map, List.map_coe_finRange_eq_range]; rfl
  rw [er]
  simp only [Multiset.pure_def, Multiset.bind_def, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun i _ => ?_
  unfold ArtinGaloisProofs.HeckeSpectralMeasurePair.t0
  have ex : (((2 * n + 1 : ℕ) : ℝ) - 1) / 2 - ((i : ℕ) : ℝ) = (((n : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [ex, Real.rpow_intCast, Complex.ofReal_zpow]

end places

section rep
variable {G H : Type} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem fix_comp {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (σ : Representation ℂ H W) (hs : SymplecticTransfer.Smooth σ) (φ : H → G) (C : Subgroup H)
    (hC : IsCompact (C : Set H)) {y : V} (hy : y ≠ 0) (hfix : ∀ c ∈ C, π (φ c) y = y)
    (T : Set (W →ₗ[ℂ] V)) (hT : ∀ t ∈ T, ∀ c ∈ C, ∀ v, t (σ c v) = π (φ c) (t v))
    (hspan : y ∈ Submodule.span ℂ {z | ∃ t ∈ T, ∃ v, z = t v}) :
    ∃ v : W, v ≠ 0 ∧ ∀ c ∈ C, σ c v = v := by
  obtain ⟨m, a, z, e⟩ := Submodule.mem_span_set'.1 hspan
  choose t htT v hv using fun s : Fin m => (z s).2
  let S : Subgroup H :=
    { carrier := {h | ∀ s, σ h (v s) = v s}
      one_mem' := fun s => by simp
      mul_mem' := fun {x y} hx hy s => by rw [map_mul, Module.End.mul_apply, hy s, hx s]
      inv_mem' := fun {x} hx s => by
        nth_rewrite 1 [← hx s]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hS : IsOpen (S : Set H) := by
    have : (S : Set H) = ⋂ s, {h | σ h (v s) = v s} := by ext h; simp [S]
    rw [this]; exact isOpen_iInter_of_finite fun s => hs (v s)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : Finite (C ⧸ S.subgroupOf C) :=
    Subgroup.quotient_finite_of_isOpen _ (hS.preimage continuous_subtype_val)
  have := Fintype.ofFinite (C ⧸ S.subgroupOf C)
  let P : Fin m → W := fun s => ∑ q : C ⧸ S.subgroupOf C, σ (q.out : H) (v s)
  have hP : ∀ c ∈ C, ∀ s, σ c (P s) = P s := fun c hc s => by
    simp only [P, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨c, hc⟩ : C)) _ _ fun q => ?_
    have hq : ((⟨c, hc⟩ : C) • q).out⁻¹ * (⟨c, hc⟩ * q.out) ∈ S.subgroupOf C :=
      QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq']; (conv_lhs => rw [← QuotientGroup.out_eq' q]); rfl)
    have h3 : σ ((((⟨c, hc⟩ : C) • q).out⁻¹ * (⟨c, hc⟩ * q.out) : C) : H) (v s) = v s := hq s
    rw [← Module.End.mul_apply, ← map_mul]
    conv_rhs => rw [show ((MulAction.toPerm (⟨c, hc⟩ : C)) q) = (⟨c, hc⟩ : C) • q from rfl, ← h3,
      ← Module.End.mul_apply, ← map_mul]
    congr 2
    push_cast
    group
  by_contra hno
  push Not at hno
  have hP0 : ∀ s, P s = 0 := fun s => by
    by_contra hs0
    obtain ⟨c, hc, hne⟩ := hno _ hs0
    exact hne (hP c hc s)
  have : (Fintype.card (C ⧸ S.subgroupOf C) : ℂ) • y = 0 := by
    calc (Fintype.card (C ⧸ S.subgroupOf C) : ℂ) • y
        = ∑ q : C ⧸ S.subgroupOf C, π (φ (q.out : H)) y := by
          rw [Finset.sum_congr rfl (fun (q : C ⧸ S.subgroupOf C) _ => hfix (q.out : H) q.out.2), Finset.sum_const,
            Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ s, a s • t s (P s) := by
          simp only [P, map_sum, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          conv_lhs => rw [← e, map_sum]
          exact Finset.sum_congr rfl fun s _ => by
            rw [map_smul, hv s, hT _ (htT s) _ q.out.2]
      _ = 0 := by simp [hP0]
  rcases smul_eq_zero.1 this with h | h
  · exact Nat.cast_ne_zero.2 Fintype.card_ne_zero h
  · exact hy h

end rep
end ArtinAllFieldsProofs.EigenformLifting
