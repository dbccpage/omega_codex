import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IntegralShift.DeterminantCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IntegralShift.CharacterMultiplication
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain ArtinGalois.ZCoh Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormDetTwistShift

def detTw {n d : ℕ} (m : ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ where
  toFun g := g.val.det ^ m • ξ g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, Units.val_mul, Matrix.det_mul, mul_zpow, smul_mul_smul_comm]

theorem isHighestWeight_detTwist {n d : ℕ} (m : ℤ) {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    DefiniteUnitaryGroup.IsHighestWeightRep (fun i => a i + m) (detTw m ξ) := by
  obtain ⟨⟨N, P, hP⟩, ⟨hd, hir⟩, v, hv, hvb⟩ := h
  refine ⟨⟨N + m.natAbs, fun i j => (MvPolynomial.X (R := ℂ) |> fun X =>
      (Matrix.of fun a b => X (a, b)).det) ^ (m + m.natAbs).toNat * P i j, fun g i j => ?_⟩, ⟨hd, fun V hV => hir V ?_⟩,
    v, hv, fun b hb => ?_⟩
  · have hg : g.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    have hk : g.val.det ^ m * g.val.det ^ m.natAbs = g.val.det ^ (m + m.natAbs).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hg]
      congr 1
      omega
    rw [map_mul, map_pow, ← hP, RingHom.map_det,
      show (MvPolynomial.eval fun p : Fin n × Fin n => g.val p.1 p.2).mapMatrix (Matrix.of fun a b => MvPolynomial.X (a, b)) = g.val from
        Matrix.ext fun a b => MvPolynomial.eval_X _, ← hk]
    show g.val.det ^ m * ξ g i j * g.val.det ^ (N + m.natAbs) = _
    rw [pow_add]
    ring
  · intro g x hx
    have h1 := V.smul_mem (g.val.det ^ m)⁻¹ (hV g x hx)
    have hg : g.val.det ^ m ≠ 0 := zpow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero g)
    rwa [show detTw m ξ g = g.val.det ^ m • ξ g from rfl, Matrix.smul_mulVec, smul_smul,
      inv_mul_cancel₀ hg, one_smul] at h1
  · show (b.val.det ^ m • ξ b) *ᵥ v = _
    rw [Matrix.smul_mulVec, hvb b hb, smul_smul]
    congr 1
    rw [Matrix.det_of_upperTriangular hb, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : b.val i i ≠ 0 := fun h0 => Matrix.GeneralLinearGroup.det_ne_zero b (by
      rw [Matrix.det_of_upperTriangular hb]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
    rw [← zpow_add₀ this, add_comm]

def normDetTwistWeight {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (m : ℤ) (l : ArtinGalois.RCt.WeightWithModels E N) : ArtinGalois.RCt.WeightWithModels E N where
  a τ i := l.a τ i + m
  anti τ := fun i j h => add_le_add_left (l.anti τ h) m
  d := l.d
  d' := l.d'
  ξ i := detTw m (l.ξ i)
  ξ' i := detTw m (l.ξ' i)
  hw i := isHighestWeight_detTwist m (l.hw i)
  hw' i := isHighestWeight_detTwist m (l.hw' i)

theorem prod_complexPlaces_mul_conj_eq_abs_norm {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsTotallyComplex K] (x : K) :
    ∏ i : AutomorphicRepresentationsGL.CP K, (AutomorphicRepresentationsGL.coE i x * (starRingEnd ℂ) (AutomorphicRepresentationsGL.coE i x)) = ((|Algebra.norm ℚ x| : ℚ) : ℂ) := by
  rw [← Complex.ofReal_ratCast, ← InfinitePlace.prod_eq_abs_norm, Complex.ofReal_prod]
  refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w) _ _ fun i => ?_
  rw [IsTotallyComplex.mult_eq, Complex.mul_conj', Complex.ofReal_pow]
  show _ = ((i.1 x : ℝ) : ℂ) ^ 2
  rw [← InfinitePlace.norm_embedding_eq]
  rfl

theorem isWt_tw (L : NumberFieldOddRank) [IsTotallyComplex L.K] (m : ℤ) {wt : (L.K →+* ℂ) → Fin L.N → ℤ} {V : Type} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ (GL (Fin L.N) L.K) V) (h : ArtinGalois.RCt.IsWt wt σ) :
    ∃ σ' : Representation ℂ (GL (Fin L.N) L.K) V, (∀ γ v, σ' γ v = (detNormPowerCharacter L (-m) (iK L γ) : ℂ) • σ γ v) ∧
      ArtinGalois.RCt.IsWt (fun τ i => wt τ i + m) σ' := by
  obtain ⟨l, e, rfl, he⟩ := h
  let σ' : Representation ℂ (GL (Fin L.N) L.K) V :=
    { toFun := fun γ => (detNormPowerCharacter L (-m) (iK L γ) : ℂ) • σ γ
      map_one' := by simp
      map_mul' := fun a b => by simp only [map_mul, Units.val_mul, smul_mul_smul_comm] }
  refine ⟨σ', fun γ v => rfl, normDetTwistWeight m l, e, rfl, fun γ v (p : l.δ) => ?_⟩
  show e ((detNormPowerCharacter L (-m) (iK L γ) : ℂ) • σ γ v) p = ∑ q : l.δ, (normDetTwistWeight m l).ent _ p q * e v q
  rw [map_smul, Pi.smul_apply, smul_eq_mul, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [detCharacter_rational_eq_abs_norm_zpow, neg_neg, ← prod_complexPlaces_mul_conj_eq_abs_norm, ← Finset.prod_zpow]
  show _ * (∏ i, _) = ∏ i, _
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det = AutomorphicRepresentationsGL.coE i γ.val.det := (RingHom.map_det _ _).symm
  have h2 : (GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)).val.det =
      (starRingEnd ℂ) (AutomorphicRepresentationsGL.coE i γ.val.det) := by
    rw [← h1]; exact (RingHom.map_det _ _).symm
  show _ = ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ).val.det ^ m • l.ξ i (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) (p i).1 (q i).1 *
    ((GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)).val.det ^ m •
      l.ξ' i (GeneralLinearGroup.map (starRingEnd ℂ) (GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ))) (p i).2 (q i).2
  simp only [Matrix.smul_apply, smul_eq_mul, h1, h2, mul_zpow]
  ring

theorem regAlg_of {L : NumberFieldOddRank} {f : RamanujanSelberg.Form L.K} {m : ℤ} (h : RegAlgX L f (m : ℝ)) : UnitaryTraceFormula.RegAlg f := fun τ => by
  obtain ⟨l, h1, h2, h3⟩ := h τ
  refine ⟨l, h1, h2, fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := h3 z hz
  refine ⟨k - m, ?_⟩
  rw [Complex.ofReal_intCast] at hk
  push_cast
  linear_combination hk

theorem ev_shift (L : NumberFieldOddRank) (m : ℤ) (w : RamanujanSelberg.Pl L.K) (j : ℕ) (hj : j ≤ L.N) {ϖ : (w.adicCompletion L.K)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ)
    {t : FiniteAdelicGL₁₂ L} (ht : IsLoc L w j ϖ t) (a : Multiset ℂ) :
    ev L w j a = (detNormPowerCharacter L (-m) t : ℂ) * ev L w j (shift L w (m : ℝ) a) := by
  rw [detCharacter_of_isLoc L (-m) w j hj hϖ ht, ev, ev, shift]
  have e : (a.map (· * ((RamanujanSelberg.q w ^ (-(m : ℝ)) : ℝ) : ℂ))).esymm j = ((RamanujanSelberg.q w : ℂ) ^ (-m)) ^ j * a.esymm j := by
    rw [← smul_eq_mul, Multiset.pow_smul_esymm]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    rw [smul_eq_mul, mul_comm, ← Int.cast_neg, Real.rpow_intCast, Complex.ofReal_zpow]
  rw [e]
  have hq : (RamanujanSelberg.q w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (q_pos L w).ne'
  have h1 : (((RamanujanSelberg.q w)⁻¹ ^ j : ℝ) : ℂ) ^ (-m) * ((RamanujanSelberg.q w : ℂ) ^ (-m)) ^ j = 1 := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv, ← zpow_natCast _ j, ← zpow_natCast ((RamanujanSelberg.q w : ℂ) ^ (-m)) j, ← _root_.zpow_mul, ← _root_.zpow_mul,
      _root_.inv_zpow', ← zpow_add₀ hq]
    rw [show -((j : ℤ) * -m) + -m * (j : ℤ) = 0 by ring, zpow_zero]
  linear_combination -((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (L.N - j)) * a.esymm j) * h1

end ArtinGaloisProofs.NormDetTwistShift

open ArtinGaloisProofs.NormDetTwistShift in
theorem ArtinGalois.ZCoh.integralShiftOfNormTwist_holds : ArtinGalois.ZCoh.IntegralShiftOfNormTwist := by
  unfold ArtinGalois.ZCoh.IntegralShiftOfNormTwist
  intro L _ hP m wt V _ _ σ hσ U Uw S f A hn hLev hsph hra hA hne
  obtain ⟨σ', hσ', hwt'⟩ := isWt_tw L m σ hσ
  have T : CharacterTwist U σ σ' (detNormPowerCharacter L (-m)) := ⟨fun u hu => detCharacter_eq_one_of_mem_level L _ hLev.1 (fun w => (hLev.2.2.2.1 w).2) hu, hσ'⟩
  let A' : RamanujanSelberg.Pl L.K → Multiset ℂ := fun w => if hw : w ∉ S then (hA w hw).choose else 0
  have hsat : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A' w) ∧ A w = shift L w m (A' w) := fun w hw => by
    simp only [A', dif_pos hw]
    exact (hA w hw).choose_spec
  have hev : ∀ w ∉ S, ∀ j : Fin (L.N + 1), ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ t, IsLoc L w j ϖ t →
      ev L w j (A' w) = (detNormPowerCharacter L (-m) t : ℂ) * ev L w j (A w) := fun w hw j ϖ hϖ t ht => by
    rw [(hsat w hw).2]
    exact ev_shift L m w j (Nat.le_of_lt_succ j.2) hϖ ht _
  have hev' : ∀ w ∉ S, ∀ j : Fin (L.N + 1), ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ t, IsLoc L w j ϖ t →
      ev L w j (A w) = ((detNormPowerCharacter L (-m))⁻¹ t : ℂˣ) * ev L w j (A' w) := fun w hw j ϖ hϖ t ht => by
    rw [hev w hw j ϖ hϖ t ht, ← mul_assoc, MonoidHom.inv_apply, Units.inv_mul, one_mul]
  have hGE : ∀ i, (GeneralisedEigenspace L U σ S A i).map (twistCohomologyEquiv T i : HcV L U σ i →ₗ[ℂ] HcV L U σ' i) = GeneralisedEigenspace L U σ' S A' i := fun i => by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => GE_le T S A A' i hev x hx) fun y hy => ?_
    refine ⟨twistCohomologyEquiv T.symm i y, GE_le T.symm S A' A i hev' y hy, ?_⟩
    show twistCohomologyEquiv T i _ = y
    rw [← hpsi_symm_eq T, LinearEquiv.apply_symm_apply]
  have hbot : ∀ i, GeneralisedEigenspace L U σ' S A' i = ⊥ ↔ GeneralisedEigenspace L U σ S A i = ⊥ := fun i => by
    rw [← hGE, Submodule.map_eq_bot_iff]
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨h1, h2, h3⟩ := hP _ σ' hwt' U Uw S f A' hn hLev hsph (regAlg_of hra) (fun w hw => (hsat w hw).1)
    ⟨i₀, fun h => hi₀ ((hbot i₀).1 h)⟩
  refine ⟨fun i hi => (hbot i).1 (h1 i hi), fun d hd => ?_, fun W hW hWs => ?_⟩
  · rw [← h2 d hd, ← hGE]
    exact (LinearEquiv.finrank_map_eq _ _).symm
  · have := h3 (W.map (twistCohomologyEquiv T (β L) : HcV L U σ (β L) →ₗ[ℂ] HcV L U σ' (β L))) (hGE (β L) ▸ Submodule.map_mono hW) ?_
    · rw [← hGE] at this
      rcases this with h | h
      · exact Or.inl (Submodule.map_eq_bot_iff.1 h)
      · exact Or.inr (Submodule.map_injective_of_injective (twistCohomologyEquiv T (β L)).injective h)
    · rintro _ ⟨t, φ', hc, hφ', rfl⟩ _ ⟨x, hx, rfl⟩
      have hx' := hWs _ ⟨t, _, hc, isHk_conjOp T.symm t φ' hφ', rfl⟩ x hx
      obtain ⟨z, rfl⟩ := (twistCohomologyEquiv T.symm (β L)).surjective x
      rw [cohomologyEnd_conjOp_twistCohomologyEquiv] at hx'
      refine ⟨twistCohomologyEquiv T.symm (β L) (CohomologyEndomorphism₃ L U σ' φ' (β L) z), ?_, ?_⟩
      · have h5 := W.smul_mem (detNormPowerCharacter L (-m) t : ℂ) hx'
        rwa [smul_smul, MonoidHom.inv_apply, Units.mul_inv, one_smul] at h5
      · show twistCohomologyEquiv T _ _ = CohomologyEndomorphism₃ L U σ' φ' _ (twistCohomologyEquiv T _ _)
        rw [← hpsi_symm_eq T, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
