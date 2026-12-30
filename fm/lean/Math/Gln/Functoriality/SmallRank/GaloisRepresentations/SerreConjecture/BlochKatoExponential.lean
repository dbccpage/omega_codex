import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.ART PerfectRingCohomology.CrystallineLiftingDimension Matrix
noncomputable section
namespace TotallyRealModularity.H.qa
variable {p : ℕ} [Fact p.Prime]
theorem hilbert90_padicComplex {U V : Subgroup (Γ p)} (o : IsOpen (U : Set (Γ p))) {χ : Γ p → ℂ_[p]}
    (mul : ∀ a ∈ V, ∀ b ∈ V, χ (a * b) = χ a * χ b) (fix : ∀ a ∈ V, ∀ b ∈ V, σC a (χ b) = χ b)
    (ne : ∀ a ∈ V, χ a ≠ 0) {x : ℂ_[p]} (x0 : x ≠ 0) (h : ∀ u ∈ U, χ u * σC u x = x) :
    ∃ z ≠ 0, ∀ u ∈ V, χ u * σC u z = z := by
  obtain ⟨K, -, hK⟩ := ex_fld o
  have := U.quotient_finite_of_isOpen o
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (V ⧸ U.subgroupOf V)
  let m : V ⧸ U.subgroupOf V → K →* ℂ_[p] := fun q =>
    ((cA (p := p)).comp ((q.out.1 : Qp p →ₐ[ℚ_[p]] Qp p).comp K.val) : K →* ℂ_[p])
  have mi : Function.Injective m := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 ((hK _).2 fun a ha => q.out.1.symm_apply_eq.2
      (cA.toRingHom.injective (DFunLike.congr_fun e ⟨a, ha⟩)).symm)
  have li := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K ℂ_[p]).comp m mi)
    fun q => χ q.out * σC q.out x
  obtain ⟨a, ha⟩ : ∃ a : K, ∑ q : V ⧸ U.subgroupOf V, χ q.out * σC q.out (x * ((a : Qp p) : ℂ_[p])) ≠ 0 := by
    by_contra! c
    refine mul_ne_zero (ne _ (Subtype.prop _)) ((_root_.map_ne_zero _).2 x0) (li (funext fun a => ?_) (1 : V))
    rw [Finset.sum_apply, Pi.zero_apply, ← c a]
    exact Finset.sum_congr rfl fun q _ => by rw [map_mul, σC_coe, ← mul_assoc]; rfl
  refine ⟨_, ha, fun u hu => ?_⟩
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm (⟨u, hu⟩ : V)) _)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf V) (⟨u, hu⟩ * q.out)
  have e : MulAction.toPerm (⟨u, hu⟩ : V) q = ↑((⟨u, hu⟩ : V) * q.out) := by
    rw [MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  have w1 : σC w.1.1 ((a : Qp p) : ℂ_[p]) = (a : Qp p) := (σC_coe _ _).trans (congrArg _ ((hK _).1 w.2 _ a.2))
  rw [e, hw, Subgroup.coe_mul, mul _ (Subtype.prop _) _ (Subtype.prop _), σC_mul, mul_assoc,
    ← fix _ (Subtype.prop _) _ w.1.2, ← map_mul, map_mul (σC w.1.1), ← mul_assoc, h w.1.1 w.2, w1,
    Subgroup.coe_mul, mul u hu _ (Subtype.prop _), σC_mul, map_mul, fix u hu _ (Subtype.prop _), mul_assoc]

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem frob (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : ∃ f, 0 < f ∧ ∀ r ∈ K0 A K, (fB A)^[f] r = r := by
  classical
  have := GaloisInvariantsOfPeriods.fin_k K
  have := Fintype.ofFinite (GaloisInvariantsOfPeriods.kS K)
  choose n n0 hn using fun x : GaloisInvariantsOfPeriods.kS K => x.2.1
  refine ⟨∏ x, n x, Finset.prod_pos fun x _ => n0 x, fun r ⟨c, hc⟩ => ?_⟩
  have e : ∀ m (w : Ainf p) i, (φA^[m] w).coeff i = w.coeff i ^ p ^ m := fun m w i => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]; rfl
  have e' : ∀ m a (w : Ainf p), (fB A)^[m] (aB A a * iB A w) = aB A a * iB A (φA^[m] w) := fun m a w => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_mul, f_aB, GaloisInvariantsOfPeriods.B_i]; rfl
  simp only [← RingHom.coe_pow] at e' ⊢
  have := (AddSubgroup.closure_le (K := ((fB A ^ ∏ x, n x).eqLocus (RingHom.id _)).toAddSubgroup)).2 (by
    rintro _ ⟨a, w, hw, rfl⟩
    refine (e' _ a w).trans (congrArg (fun w => _ * iB A w) (WittVector.ext fun i => ?_))
    rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨_, hw i⟩)]
    exact pow_fix (hn ⟨_, hw i⟩) _) hc
  refine (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (Eq.trans ?_ this)
  rw [map_mul, map_pow, map_natCast]
theorem slope (hA : FF p A) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {ψ : Γ p → A} {P Q b : BmaxPlusWithCoefficients p A}
    (PQ : P * Q = 1) (iP : ∀ g ∈ K.fixingSubgroup, aB A (ψ g) * gB A g P = P)
    (ib : ∀ g ∈ K.fixingSubgroup, aB A (ψ g) * gB A g b = b) (φb : fB A b = p * b) : b = 0 := by
  obtain ⟨r, r1, r2⟩ := (iv' p A K hA inferInstance).B 0 (Q * b) fun g hg => by
    have := congrArg (gB A g) PQ
    rw [map_mul, map_one] at this
    rw [map_mul, pow_zero, one_mul]
    linear_combination Q * ib g hg - gB A g Q * gB A g b * PQ - Q * gB A g Q * gB A g b * iP g hg +
      Q * aB A (ψ g) * gB A g b * this
  obtain ⟨f, f0, hf⟩ := frob (A := A) K
  obtain ⟨k, z, hz⟩ := exists_p_pow_mul_eq_mB Q
  obtain ⟨k', z', hz'⟩ := exists_p_pow_mul_eq_mB b
  have e : ∀ m, (fB A)^[m] (mB p A (z * z')) = mB p A (p ^ m * ((mφ p A).M^[m] z * z')) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have e : mB p A ((mφ p A).M z') = p * mB p A z' := by
        rw [← hz', mul_left_comm, ← φb, ← map_natCast (fB A), ← map_pow, ← map_mul, hz']
        exact (Mor.B_alg _ _).symm
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      refine (Mor.B_alg _ _).trans ?_
      change mB p A _ = _
      simp only [map_mul, map_pow, map_natCast, e]; ring
  have y : mB p A (z * z') = p ^ (k + k') * r := by rw [map_mul, ← hz, ← hz', ← one_mul r, ← pow_zero, ← r2]; ring
  have y' : (fB A)^[f] (mB p A (z * z')) = mB p A (z * z') := by
    rw [y, ← RingHom.coe_pow, map_mul, map_pow, map_natCast, RingHom.coe_pow, hf r r1]
  have z0 : z * z' = 0 := M_haus fun n => (pow_dvd_pow _ (Nat.le_mul_of_pos_left n f0)).trans
    ⟨_, amax_to_bmaxPlus_injective (by rw [← e, Function.iterate_mul, Function.iterate_fixed y'])⟩
  rw [z0, map_zero, eq_comm, (isUnit_p_bmaxPlusWithCoefficients.pow _).mul_right_eq_zero] at y
  rw [← one_mul b, ← PQ, mul_assoc, r2, y, mul_zero, mul_zero]
end

variable {H : Subgroup (Γ p)}
theorem hasHodgeTateWeights_twisted_extension {ρ : LRep p 2} (hρ : IsHodgeTateLocal H ρ) {c : Γ p → Qp p} {ψ : Γ p → (Qp p)ˣ} {δ}
    (hψ : HasWeightEigenbasis₂ (c1 ψ) δ fun _ => 0) (e : ∀ g ∈ H, (ρ g).val = !![1, c g; 0, ((epsL g : Qp p) * ψ g)⁻¹]) :
    HasHT H ρ δ (Finset.univ.val.map fun i : Fin 2 => (i.val : ℤ)) := by
  obtain ⟨a, ha⟩ := (isHodgeTateLocal_iff_exists_hodgeTateBasis.1 hρ).2 δ
  have r := ha.has hρ.1
  obtain ⟨U, A, hU, h⟩ := ha
  obtain ⟨V, B, hV, k⟩ := hψ
  have B0 : B.val 0 0 ≠ 0 := by simpa using B.det_ne_zero
  have T : ∀ (x : ℂ_[p]) (m : ℤ), x ≠ 0 →
      (∀ g ∈ H ⊓ U, (eC g * cI δ (ψ g))⁻¹ * σC g x * eC g ^ m = x) → m = 1 := fun x m h0 h =>
    by_contra fun c => mul_ne_zero h0 B0 ((tate (H ⊓ U ⊓ V) ((hρ.1.1.inter hU).inter hV) _).2 (1 - m) (by omega) fun g hg => by
      have := cyclotomicCharacter_padicComplex_ne_zero g
      have k : cI δ (ψ g) * σC g (B.val 0 0) = B.val 0 0 := by
        simpa [mul_apply, dgL] using congrFun (congrFun (k g hg.2) 0) 0
      rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ this, zpow_one, map_mul]
      conv_rhs => rw [← h g hg.1, ← k]
      have := zpow_ne_zero m this
      have := (_root_.map_ne_zero (cI δ)).2 (ψ g).ne_zero
      field_simp)
  have ce : ∀ g, cI δ ((epsL g : Qp p) * ψ g)⁻¹ = (eC g * cI δ (ψ g))⁻¹ := fun g => by
    rw [map_inv₀, map_mul]
    exact congrArg (fun x => (((x : Qp p) : ℂ_[p]) * _)⁻¹) ((δ⁻¹).commutes (chi g : ℚ_[p]))
  have d : a 0 + a 1 = 1 := T A.val.det _ A.det_ne_zero fun g hg => by
    have := congrArg det (h g hg.2)
    rw [det_mul, det_mul, det_diagonal, e g hg.1, Fin.prod_univ_two, ← zpow_add₀ (cyclotomicCharacter_padicComplex_ne_zero g)] at this
    erw [← RingHom.map_det, ← RingHom.map_det] at this
    rwa [det_fin_two_of, one_mul, mul_zero, sub_zero, ce] at this
  have l : ∀ j, A.val 1 j ≠ 0 → a j = 1 := fun j z => T _ _ z fun g hg => by
    have := congrFun (congrFun (h g hg.2) 1) j
    rw [mul_diagonal, e g hg.1] at this
    simpa [mul_apply, ← ce] using this
  convert r using 1
  have : (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 1 ∧ a 1 = 0) := by
    by_cases z : A.val 1 0 = 0
    · have := l 1 fun z' => A.det_ne_zero (by simp [det_fin_two, z, z'])
      omega
    · have := l 0 z
      omega
  rcases this with ⟨s, t⟩ | ⟨s, t⟩ <;> simp [s, t, List.Perm.swap]

variable {E : PadicCoeffField p}
theorem small {f : Γ p → OE E} (o : IsOpen (H : Set (Γ p))) (h : ContinuousOn (fun g => (f g : Qp p)) H) (f1 : f 1 = 1)
    (k : ℕ) : ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, (p : OE E) ^ k ∣ f g - 1 := by
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (h.continuousAt (o.mem_nhds H.one_mem)
    (Metric.closedBall_mem_nhds _ (pow_pos (norm_pos_iff.2 (p_ne_zero (p := p))) k)))
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg => (p_pow_dvd_integers_iff_norm_le E k _).2 ?_⟩
  simpa [f1, dist_eq_norm] using h3 hg
theorem cont {c χ : Γ p → OE E} (h : ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + χ g * c g')
    (s : ∀ k : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → (p : OE E) ^ k ∣ c g) :
    ContinuousOn (fun g => (c g : Qp p)) H := fun g hg => Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt (p := p))
  obtain ⟨U, hU, u⟩ := s k
  have h1 : (fun x => g⁻¹ * x) ⁻¹' U ∈ nhds g :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [U.one_mem])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with x hx hxH
  have h2 : g⁻¹ * x ∈ H := mul_mem (inv_mem hg) hxH
  have e := h g hg _ h2
  rw [mul_inv_cancel_left, ← sub_eq_iff_eq_add'] at e
  rw [dist_eq_norm]
  have := (u _ hx h2).mul_left (χ g)
  rw [← e] at this
  exact ((p_pow_dvd_integers_iff_norm_le E k _).1 this).trans_lt hk
end TotallyRealModularity.H.qa
end
end
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.ART PerfectRingCohomology.CrystallineLiftingDimension Matrix
noncomputable section
namespace TotallyRealModularity.H.qa
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H U : Subgroup (Γ p)}
  {ψ : Γ p → (OE E)ˣ} {P Q : BmaxPlusWithCoefficients p (OE E)}
attribute [local instance] algebraBdRPlus algB
def thetaConj₂ (s : Γ p) : BmaxPlusWithCoefficients p (OE E) →+* ℂ_[p] := (thD p).comp (cF E s)
theorem thetaConj_coeff_field (s : Γ p) (a : E) : thetaConj₂ s (coefficientFieldToPeriodRing₂ E a) = (a : Qp p) := (congrArg (thD p) (cF_aF s a)).trans (thetaBdR_algClosureToBdRPlus _)
theorem thetaConj_coeff_integers (s : Γ p) (a : OE E) : thetaConj₂ s (aB _ a) = (a : Qp p) := (congrArg (thD p) (cF_aB s a)).trans (thetaBdR_algClosureToBdRPlus _)
theorem thetaConj_galois_action (s g : Γ p) (y : BmaxPlusWithCoefficients p (OE E)) : thetaConj₂ s (gB _ g y) = thetaConj₂ (s * g) y := congrArg (thD p) (cF_gB s g y)
theorem thetaConj_period_eq_zero (s : Γ p) : thetaConj₂ s (tB p (OE E)) = 0 :=
  (congrArg (thD p) (cF_tB s)).trans (by rw [map_mul, th_t, mul_zero])
theorem exists_frobenius_eigen_thetaConj_eq {x : Γ p → ℂ_[p]} (h : ∀ u ∈ E.fixingSubgroup, ∀ s, x (u * s) = σC u (x s)) :
    ∃ b : BmaxPlusWithCoefficients p (OE E), fB _ b = p * b ∧ ∀ s, thetaConj₂ s b = x s := by
  choose s hs using ex_γ (F := E)
  choose l hl using thetaBdR_surjective (p := p)
  obtain ⟨y, hy⟩ := deRhamProj_bijective.2 fun σ => σDp (s σ)⁻¹ (l (x (s σ)))
  obtain ⟨b, b1, b2⟩ := fs1' 1 0 y
  refine ⟨b, by simpa [sub_eq_zero] using b1, fun γ => ?_⟩
  have hy : ∀ σ, piD σ y = _ := congrFun hy
  obtain ⟨v, hv⟩ := t_pow_dvd_deRhamComponent_of_xi_pow_dvd b2 γ
  have := congrArg (thD p) hv
  rw [map_sub, map_sub, map_mul, pow_one, th_t, zero_mul, sub_eq_zero] at this
  refine this.trans ?_
  rw [cD_eq_piD, hy, ← σDp_mul, thetaBdR_galois, hl, ← h, inv_mul_cancel_right]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_
  have := AlgHom.congr_fun (hs (((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val)) ⟨a, ha⟩
  exact (congrArg γ this).trans (γ.apply_symm_apply a)
structure BlochKatoExponentialSetup (H U : Subgroup (Γ p)) (ψ : Γ p → (OE E)ˣ) (P Q : BmaxPlusWithCoefficients p (OE E)) : Prop where
  oH : IsOpen (H : Set (Γ p))
  oU : IsOpen (U : Set (Γ p))
  le : U ≤ H
  hom : ∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g * ψ h
  cts : ContinuousOn (fun g => ((ψ g : OE E) : Qp p)) H
  big : ∀ s, ∀ u ∈ E.fixingSubgroup, s⁻¹ * u * s ∈ H
  PQ : P * Q = 1
  inv : ∀ g ∈ U, aB _ (ψ g).val * gB _ g P = P
theorem BlochKatoExponentialSetup.exists_frobenius_eigen_thetaConj_ne_zero (S : BlochKatoExponentialSetup H U ψ P Q) (γ : Γ p) : ∃ b : BmaxPlusWithCoefficients p (OE E), fB _ b = p * b ∧ thetaConj₂ γ b ≠ 0 ∧
    (∀ s, γ⁻¹ * s ∉ H → thetaConj₂ s b = 0) ∧ ∀ s, ∀ g ∈ H, thetaConj₂ s (aB _ (ψ g).val * gB _ g b) = thetaConj₂ s b := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (OE E)ˣ →* ℂ_[p], ∀ s (a : (OE E)ˣ), thetaConj₂ s (aB _ a.val) = f a :=
    ⟨(cA.toRingHom.comp (OE E).val.toRingHom).toMonoidHom.comp (Units.coeHom _), fun s a => thetaConj_coeff_integers s _⟩
  have fx : ∀ u ∈ E.fixingSubgroup, ∀ a, σC u (f a) = f a := fun u hu a => by
    rw [← hf 1, thetaConj_coeff_integers, σC_coe, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ a.val.2.1]
  obtain ⟨z, z0, hz⟩ := hilbert90_padicComplex (U := E.fixingSubgroup ⊓ U.comap (MulAut.conj γ⁻¹).toMonoidHom)
    (V := E.fixingSubgroup) (E.fixingSubgroup_isOpen.inter
      (S.oU.preimage ((continuous_const.mul continuous_id).mul continuous_const)))
    (χ := fun u => f (ψ (γ⁻¹ * u * γ))) (fun a ha b hb => by
      rw [← map_mul, ← S.hom _ (S.big γ a ha) _ (S.big γ b hb)]; congr 2; group) (fun a ha b _ => fx a ha _)
    (fun a _ => ((Group.isUnit _).map f).ne_zero) ((IsUnit.of_mul_eq_one _ S.PQ).map (thetaConj₂ γ)).ne_zero
    fun u hu => by
      have := congrArg (thetaConj₂ γ) (S.inv (γ⁻¹ * u * γ) (by simpa using hu.2))
      rw [map_mul, hf] at this
      exact (congrArg _ ((congrArg (thD p) (cF_gB_conj hu.1 γ P)).trans (thetaBdR_galois _ _)).symm).trans this
  have m : ∀ s, ∀ g ∈ H, (γ⁻¹ * (s * g) ∈ H ↔ γ⁻¹ * s ∈ H) := fun s g hg => by
    rw [← mul_assoc, H.mul_mem_cancel_right hg]
  obtain ⟨b, b1, b2⟩ := exists_frobenius_eigen_thetaConj_eq (E := E) (x := fun s => if γ⁻¹ * s ∈ H then f (ψ (γ⁻¹ * s))⁻¹ * z else 0)
    fun u hu s => by
      have e : γ⁻¹ * (u * s) = γ⁻¹ * u * γ * (γ⁻¹ * s) := by group
      simp only [e, H.mul_mem_cancel_left (S.big γ u hu)]
      split_ifs with c
      · rw [map_mul, fx u hu, S.hom _ (S.big γ u hu) _ c, mul_inv, map_mul]
        conv_lhs => rw [← hz u hu]
        rw [mul_comm (f _) (f _), mul_assoc, ← mul_assoc (f _) (f _) (σC u z), ← map_mul, inv_mul_cancel, map_one, one_mul]
      · simp
  refine ⟨b, b1, ?_, fun s h => by rw [b2, if_neg h], fun s g hg => ?_⟩
  · rw [b2, if_pos (by simp)]
    exact mul_ne_zero ((Group.isUnit _).map f).ne_zero z0
  · rw [map_mul, hf, thetaConj_galois_action, b2, b2]
    simp only [m s g hg]
    split_ifs with c
    · rw [← mul_assoc γ⁻¹, S.hom _ c g hg, ← mul_assoc, ← map_mul]; simp [mul_comm]
    · simp
def eψ (ψ : Γ p → (OE E)ˣ) (g : Γ p) : OE E := algebraMap ℤ_[p] _ (chi g) * ψ g
omit [FiniteDimensional ℚ_[p] E] in
theorem g_t (g : Γ p) : aB _ (ψ g).val * gB _ g (tB p _) = tB p _ * aB _ (eψ ψ g) := by
  rw [eψ, W.σ_t, map_mul, GaloisInvariantsOfPeriods.aB_alg]; ring
theorem BlochKatoExponentialSetup.exc (S : BlochKatoExponentialSetup H U ψ P Q) {b : BmaxPlusWithCoefficients p (OE E)} (φb : fB _ b = p * b)
    (h : ∀ s, ∀ g ∈ H, thetaConj₂ s (aB _ (ψ g).val * gB _ g b) = thetaConj₂ s b) : ∃ (N : ℕ) (c : Γ p → OE E),
    (∀ g ∈ H, aB _ (ψ g).val * gB _ g ((p : BmaxPlusWithCoefficients p (OE E)) ^ N * b) - (p : BmaxPlusWithCoefficients p (OE E)) ^ N * b = tB p _ * aB _ (c g)) ∧
    ContinuousOn (fun g => (c g : Qp p)) H ∧ ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + eψ ψ g * c g' := by
  have M := max _ (integers_isCoefficientRing E)
  have ga : ∀ (g : Γ p) (a : OE E), gB (OE E) g (aB _ a) = aB _ a := W.σ_a
  choose! y hy using fun g (hg : g ∈ H) => eq_t_pow_mul_of_frobenius_eigen (c := 1) (x := aB _ (ψ g).val * gB _ g b - b)
    (by rw [map_sub, map_mul, f_aB, ← σB_φB, φb, map_mul, map_natCast]; ring)
    fun s => by rw [pow_one]; exact t_dvd ((map_sub (thetaConj₂ s) _ _).trans (sub_eq_zero.2 (h s g hg)))
  obtain ⟨k, z, hz⟩ := exists_p_pow_mul_eq_mB b
  obtain ⟨κ, hκ⟩ := intF (F := E) 1
  let α : OE E →+* AmaxWithCoefficients p (OE E) := (algebraMap (AinfWithCoefficients p _) _).comp (aR p _)
  have e0 : ∀ g ∈ H, aB _ (ψ g).val * gB _ g ((p : BmaxPlusWithCoefficients p (OE E)) ^ (κ + k) * b) - (p : BmaxPlusWithCoefficients p (OE E)) ^ (κ + k) * b =
      tB p _ ^ 1 * coefficientFieldToPeriodRing₂ E (p ^ (κ + k) * y g) := fun g hg => by
    simp only [map_mul, map_pow, map_natCast]
    linear_combination (p : BmaxPlusWithCoefficients p (OE E)) ^ (κ + k) * hy g hg
  have hZ : ∀ g ∈ H, mB p _ ((p : AmaxWithCoefficients p (OE E)) ^ κ * (α (ψ g).val * (mσ _ g).M z - z)) =
      tB p _ ^ 1 * coefficientFieldToPeriodRing₂ E (p ^ (κ + k) * y g) := fun g hg => by
    have e : mB p _ ((mσ _ g).M z) = gB _ g (mB p _ z) := (Mor.B_alg _ _).symm
    rw [← e0 g hg]
    simp only [map_mul, map_pow, map_natCast, map_sub, e, ← hz, show mB p _ (α (ψ g).val) = aB _ _ from rfl]
    ring
  choose! c hc using fun g hg => hκ 0 _ _ (by simp) (hZ g hg)
  simp only [pow_zero, one_mul] at hc
  have e1 : ∀ g ∈ H, aB _ (ψ g).val * gB _ g ((p : BmaxPlusWithCoefficients p (OE E)) ^ (κ + k) * b) - (p : BmaxPlusWithCoefficients p (OE E)) ^ (κ + k) * b = tB p _ * aB _ (c g) :=
    fun g hg => by rw [e0 g hg, hc g hg, aF_toE, pow_one]
  have co : ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + eψ ψ g * c g' := fun g hg g' hg' => by
    have ai : Function.Injective (aB (p := p) (OE E)) := M.inj.comp (coord _ (integers_isCoefficientRing E)).inj
    refine ai ((mul_cancel_left_mem_nonZeroDivisors M.t_nzd).1 ?_)
    have := congrArg (gB _ g) (e1 g' hg')
    rw [map_sub, map_mul, map_mul _ (tB p _), ga, ga] at this
    rw [← e1 _ (mul_mem hg hg'), S.hom g hg g' hg', σB_mul, map_add, mul_add, ← e1 g hg, map_mul (aB _) (eψ _ _),
      ← mul_assoc, ← g_t, Units.val_mul, map_mul (aB _)]
    linear_combination (exp := 1) aB _ (ψ g).val * this
  refine ⟨_, c, e1, cont co fun m => ?_, co⟩
  obtain ⟨V, v1, v2⟩ := small S.oH S.cts (by
    simpa using S.hom 1 H.one_mem 1 H.one_mem) m
  obtain ⟨V', w1, w2⟩ := M.cont z m
  refine ⟨V ⊓ V', v1.inter w1, fun g hg hH => ?_⟩
  obtain ⟨d, hd⟩ := hκ m _ _ (by
    rw [pow_add, mul_comm]
    refine mul_dvd_mul_left _ ?_
    have := dvd_add ((map_dvd α (v2 g hg.1)).mul_right ((mσ _ g).M z)) (by simpa using w2 g hg.2)
    simpa [sub_mul] using this) (hZ g hH)
  exact ⟨d, Subtype.ext (congrArg (fun y : E => (y : Qp p)) ((hc g hH).symm.trans hd))⟩
theorem BlochKatoExponentialSetup.loc (S : BlochKatoExponentialSetup H U ψ P Q) {ι : Type} [Fintype ι] (γ : ι → Γ p)
    (uq : ∀ i i', (γ i)⁻¹ * γ i' ∈ H → i = i') : ∃ (b : ι → BmaxPlusWithCoefficients p (OE E)) (c : ι → Γ p → OE E),
    (∀ i, (∀ g ∈ H, aB _ (ψ g).val * gB _ g (b i) - b i = tB p _ * aB _ (c i g)) ∧
      ContinuousOn (fun g => (c i g : Qp p)) H ∧ ∀ g ∈ H, ∀ g' ∈ H, c i (g * g') = c i g + eψ ψ g * c i g') ∧
    ∀ (a : ι → Qp p) (β : Qp p), (∀ g ∈ H, ∑ i, a i * c i g = (eψ ψ g - 1) * β) → a = 0 := by
  choose b b1 b2 b3 b4 using fun i => S.exists_frobenius_eigen_thetaConj_ne_zero (γ i)
  choose N c hc using fun i => S.exc (b1 i) (b4 i)
  refine ⟨_, c, hc, fun a β h => funext fun i => (Module.forall_dual_apply_eq_zero_iff E _).1 fun l => ?_⟩
  have h' : ∀ g ∈ H, ∑ i, toE E (c i g) * l (a i) = (toE E (eψ ψ g) - 1) * l β := fun g hg => by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum]
    exact congrArg l ((Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (h g hg))
  obtain ⟨K, hK, rfl⟩ := (trans p).fixed U S.oU
  have z := slope (PointClosedness.ffO inferInstance) (b := ∑ i, coefficientFieldToPeriodRing₂ E (l (a i)) * ((p : BmaxPlusWithCoefficients p (OE E)) ^ N i * b i) - coefficientFieldToPeriodRing₂ E (l β) * tB p _)
    S.PQ S.inv (fun g hg => by
      have := congrArg (coefficientFieldToPeriodRing₂ E) (h' g (S.le hg))
      have ga : ∀ x, gB _ g (coefficientFieldToPeriodRing₂ E x) = coefficientFieldToPeriodRing₂ E x := (gF E g).commutes
      simp only [map_sum, map_mul, map_sub, map_one, aF_toE] at this
      rw [map_sub, map_sum, mul_sub, Finset.mul_sum, map_mul, ga, mul_left_comm, g_t, ← sub_eq_zero]
      refine Eq.trans ?_ (by rw [sub_eq_zero.2 this, mul_zero] : tB p _ * (_ - _) = 0)
      rw [mul_sub, Finset.mul_sum, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, ga]
        linear_combination coefficientFieldToPeriodRing₂ E (l (a i)) * (hc i).1 g (S.le hg)
      · ring) (by
      have fa : ∀ x, fB _ (coefficientFieldToPeriodRing₂ E x) = coefficientFieldToPeriodRing₂ E x := (fF E).commutes
      simp only [map_sum, map_mul, map_sub, map_pow, map_natCast, fa, b1, (max _ (integers_isCoefficientRing E)).t_phi,
        mul_sub, Finset.mul_sum, mul_left_comm])
  have := congrArg (thetaConj₂ (γ i)) z
  rw [map_sub, map_mul, thetaConj_period_eq_zero, mul_zero, sub_zero, map_sum, map_zero, Finset.sum_eq_single i (fun j _ c => by
    rw [map_mul, map_mul, b3 j _ fun e => c (uq _ _ e), mul_zero, mul_zero]) (by simp), map_mul, map_mul,
    map_pow, map_natCast, thetaConj_coeff_field] at this
  simpa [b2, (Fact.out : p.Prime).ne_zero, PadicComplex.coe_eq] using this
omit [FiniteDimensional ℚ_[p] E] in
theorem adm {τ : Γ p → GL (Fin 2) (OE E)} {b : BmaxPlusWithCoefficients p (OE E)} {y : Γ p → E} (PQ : P * Q = 1)
    (inv : ∀ g ∈ U, aB _ (ψ g).val * gB _ g P = P)
    (h : ∀ g ∈ U, aB _ (ψ g).val * gB _ g b - b = tB p _ * coefficientFieldToPeriodRing₂ E (y g))
    (e : ∀ g ∈ U, (toL τ g).val = !![1, y g * (eψ ψ g : Qp p)⁻¹; 0, (eψ ψ g : Qp p)⁻¹]) : IsCrystallineWithBasis U τ 1 := by
  refine ⟨!![1, -(Q * b); 0, Q * tB p _], !![tB p _, b; 0, P], fun g hg => ?_, ?_⟩
  · have u : (eψ ψ g : Qp p) ≠ 0 := fun c => by simpa [e g hg, c] using (toL τ g).det_ne_zero
    have e : ∀ i j, ((τ g).val i j : Qp p) = _ := fun i j => congrFun (congrFun (e g hg) i) j
    have e0 : (τ g).val 0 0 = 1 := Subtype.ext (e 0 0)
    have e1 : (τ g).val 1 0 = 0 := Subtype.ext (e 1 0)
    have e2 : (τ g).val 1 1 * eψ ψ g = 1 := Subtype.ext ((congrArg (· * _) (e 1 1)).trans (inv_mul_cancel₀ u))
    have e3 : toE E ((τ g).val 0 1 * eψ ψ g) = y g :=
      Subtype.ext ((congrArg (· * _) (e 0 1)).trans (inv_mul_cancel_right₀ u _))
    have q : gB _ g Q = Q * aB _ (ψ g).val := by
      have := congrArg (gB _ g) PQ
      rw [map_mul, map_one] at this
      linear_combination Q * aB _ (ψ g).val * this - gB _ g Q * PQ - Q * gB _ g Q * inv g hg
    have t := g_t (ψ := ψ) g
    have h := h g hg
    rw [← e3, aF_toE, map_mul] at h
    replace e2 := congrArg (aB (p := p) _) e2
    rw [map_mul, map_one] at e2
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, e0, e1, q]
    · linear_combination aB _ ((τ g).val 0 1) * Q * t - Q * h
    · linear_combination aB _ ((τ g).val 1 1) * Q * t + Q * tB p _ * e2
  · ext1 i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply]
    · linear_combination -b * PQ
    · linear_combination tB p _ * PQ
end TotallyRealModularity.H.qa
end
end
section
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.ART PerfectRingCohomology.CrystallineLiftingDimension Matrix
noncomputable section
namespace TotallyRealModularity.H.qa
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H U : Subgroup (Γ p)}
  {ψ : Γ p → (OE E)ˣ} {P Q : BmaxPlusWithCoefficients p (OE E)}
attribute [local instance] algB
def ψQ (ψ : Γ p → (OE E)ˣ) (g : Γ p) : (Qp p)ˣ := Units.map (OE E).val.toRingHom.toMonoidHom (ψ g)
theorem per (o : IsOpen (H : Set (Γ p))) (hom : ∀ g ∈ H, ∀ h ∈ H, ψ (g * h) = ψ g * ψ h)
    (cts : ContinuousOn (fun g => ((ψ g : OE E) : Qp p)) H) {m : ℕ} (m0 : 0 < m)
    (hm : ∀ g ∈ H, Deg g 0 0 → ψ g ^ m = 1) : ∃ (V : Subgroup (Γ p)) (P Q : BmaxPlusWithCoefficients p (OE E)),
    IsOpen (V : Set (Γ p)) ∧ V ≤ H ∧ P * Q = 1 ∧ (∀ g ∈ V, aB _ (ψ g).val * gB _ g P = P) ∧
    ∀ δ, HasWeightEigenbasis₂ (c1 (ψQ ψ)) δ fun _ => 0 := by
  classical
  have f : {x : Qp p | x ^ m = 1 ∧ x ≠ 1}.Finite := (Polynomial.nthRoots m (1 : Qp p)).toFinset.finite_toSet.subset
    fun x h => by simpa [Polynomial.mem_nthRoots m0] using h.1
  have ψ1 : ψ 1 = 1 := by simpa using hom 1 H.one_mem 1 H.one_mem
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (cts.continuousAt (o.mem_nhds H.one_mem)
    (f.isClosed.isOpen_compl.mem_nhds (by simp [ψ1])))
  have oV : IsOpen ((H ⊓ K.fixingSubgroup : Subgroup (Γ p)) : Set (Γ p)) := o.inter K.fixingSubgroup_isOpen
  let ρ : Γ p → GL (Fin 1) (OE E) := fun g => GeneralLinearGroup.scalar _ (ψ g)
  have e : toL ρ = c1 (ψQ ψ) := funext fun g => Units.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl)
  have r : IsRepL (H ⊓ K.fixingSubgroup) (toL ρ) := e ▸ isLocalRep_diagonal_iff.2 ⟨oV, fun _ =>
    ⟨fun a ha b hb => by rw [ψQ, hom a ha.1 b hb.1, map_mul]; rfl, cts.mono fun _ h => h.1⟩⟩
  obtain ⟨c, w⟩ := (local_admissibility_laws p).unr 1 _ _ r fun g hg d => by
    have : ψ g = 1 := Units.ext (Subtype.ext (by_contra fun c => h3 hg.2
      ⟨by simpa using congrArg (fun u : (OE E)ˣ => (u.val : Qp p)) (hm g hg.1 d), c⟩))
    simp [toL, ρ, this]
  obtain ⟨P, Q, iP, PQ⟩ := (int' p E 1 0 _ ρ inferInstance r).2 ⟨c, fun γ i h => by
    rw [← w γ i] at h
    obtain rfl : i = 0 := by simpa using h
    simp⟩
  refine ⟨_, P 0 0, Q 0 0, oV, inf_le_left, by simpa [mul_apply] using congrFun (congrFun PQ 0) 0,
    fun g hg => by simpa [mul_apply, ρ] using congrFun (congrFun (iP g hg) 0) 0, fun δ => ?_⟩
  obtain ⟨a, a1, a2⟩ := exists_hodgeTateBasis_of_card_eq oV (w δ) (by simp)
  obtain rfl : a = fun _ => 0 := funext fun i => by simpa [Subsingleton.elim i 0] using a1
  exact e ▸ a2
theorem exf {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') :
    ∃ f : BmaxPlusWithCoefficients p A →+* BmaxPlusWithCoefficients p A', (∀ {g a a' b}, x a = a' → aB A a * gB A g b = b → aB A' a' * gB A' g (f b) = f b) ∧
      ∀ {g a a' b c}, x a = a' → aB A a * gB A g b - b = tB p A * aB A c →
        aB A' a' * gB A' g (f b) - f b = tB p A' * aB A' (x c) := by
  refine ⟨(mx x).B, fun e h => ?_, fun e h => ?_⟩ <;> have := congrArg (mx x).B h
  · rwa [map_mul, x_aB, coeffMap_galois_comm, e] at this
  · rwa [map_sub, map_mul, map_mul, x_aB, x_aB, coeffMap_period_t, coeffMap_galois_comm, e] at this
omit [FiniteDimensional ℚ_[p] E] in
theorem comb {ι : Type} [Fintype ι] {g : Γ p} {b : ι → BmaxPlusWithCoefficients p (OE E)} {c : ι → OE E}
    (h : ∀ i, aB _ (ψ g).val * gB _ g (b i) - b i = tB p _ * aB _ (c i)) (a : ι → E) (β : E) :
    aB _ (ψ g).val * gB _ g (∑ i, coefficientFieldToPeriodRing₂ E (a i) * b i + coefficientFieldToPeriodRing₂ E β * tB p _) - (∑ i, coefficientFieldToPeriodRing₂ E (a i) * b i + coefficientFieldToPeriodRing₂ E β * tB p _) =
      tB p _ * coefficientFieldToPeriodRing₂ E (∑ i, a i * toE E (c i) + (toE E (eψ ψ g) - 1) * β) := by
  have ga : ∀ x, gB _ g (coefficientFieldToPeriodRing₂ E x) = coefficientFieldToPeriodRing₂ E x := fun x => (gF E g).commutes x
  simp only [map_add, map_sum, map_mul, map_sub, map_one, ga, aF_toE, mul_add, Finset.mul_sum]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by linear_combination coefficientFieldToPeriodRing₂ E (a i) * h i
  · linear_combination coefficientFieldToPeriodRing₂ E β * g_t (ψ := ψ) g
omit [FiniteDimensional ℚ_[p] E] in
theorem BlochKatoExponentialSetup.admissible_extension_of_cocycle_sum (S : BlochKatoExponentialSetup H U ψ P Q) {ι : Type} [Fintype ι] {b : ι → BmaxPlusWithCoefficients p (OE E)} {c : ι → Γ p → OE E}
    (h : ∀ i, ∀ g ∈ H, aB _ (ψ g).val * gB _ g (b i) - b i = tB p _ * aB _ (c i g)) {F : PadicCoeffField p}
    (le : E ≤ F) (a : ι → F) (β : F) {τ : Γ p → GL (Fin 2) (OE F)}
    (e : ∀ g ∈ U, (toL τ g).val = !![1, (∑ i, (a i : Qp p) * c i g + (eψ ψ g - 1) * β) * (eψ ψ g : Qp p)⁻¹;
      0, (eψ ψ g : Qp p)⁻¹]) : IsCrystallineWithBasis U τ 1 := by
  obtain ⟨ψ', e'⟩ : ∃ ψ' : Γ p → (OE F)ˣ, ∀ g, inc le (ψ g).val = (ψ' g).val :=
    ⟨fun g => Units.map (inc le).toRingHom.toMonoidHom (ψ g), fun _ => rfl⟩
  have ee : ∀ g, (eψ ψ' g : Qp p) = eψ ψ g := fun g => by
    rw [eψ, ← e', ← (inc le).commutes, ← map_mul]; rfl
  obtain ⟨f, f1, f2⟩ := exf (p := p) (inc le)
  refine adm (ψ := ψ') (P := f P) (Q := f Q) ((f.map_mul _ _).symm.trans ((congrArg f S.PQ).trans f.map_one))
    (fun g hg => f1 (e' g) (S.inv g hg)) (fun g hg => comb (b := fun i => f (b i)) (c := fun i => inc le (c i g))
      (fun i => f2 (e' g) (h i g (S.le hg))) a β) fun g hg => ?_
  have : ((∑ i, a i * toE F (inc le (c i g)) + (toE F (eψ ψ' g) - 1) * β : F) : Qp p) =
      ∑ i, (a i : Qp p) * c i g + (eψ ψ' g - 1) * β := by
    push_cast
    rfl
  rw [e g hg, this, ee]
theorem BlochKatoExponentialSetup.crys (S : BlochKatoExponentialSetup H U ψ P Q) (hb : ∀ δ, HasWeightEigenbasis₂ (c1 (ψQ ψ)) δ fun _ => 0) {ι : Type} [Fintype ι]
    {b : ι → BmaxPlusWithCoefficients p (OE E)} {c : ι → Γ p → OE E}
    (h : ∀ i, ∀ g ∈ H, aB _ (ψ g).val * gB _ g (b i) - b i = tB p _ * aB _ (c i g)) (a : ι → Qp p) (β : Qp p)
    {ρ : LRep p 2} (r : IsRepL H ρ) (i : IsIntegralRepOn H ρ) (e : ∀ g ∈ H, (ρ g).val =
      !![1, (∑ i, a i * c i g + (eψ ψ g - 1) * β) * (eψ ψ g : Qp p)⁻¹; 0, (eψ ψ g : Qp p)⁻¹]) :
    PointClosedness.SL H U (fun _ => Finset.univ.val.map fun i : Fin 2 => (i.val : ℤ)) ρ := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (insert β (Set.range a))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨F, τ, le, fd, hτ⟩ := (trans p).fld 2 H ρ r i
    (E ⊔ IntermediateField.adjoin ℚ_[p] (insert β (Set.range a))) inferInstance
  have m : ∀ x ∈ insert β (Set.range a), x ∈ F := fun x hx =>
    le (le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ hx))
  replace le : E ≤ F := le_sup_left.trans le
  have A : IsCrystallineWithBasis U τ 1 := S.admissible_extension_of_cocycle_sum h le (fun i => ⟨a i, m _ (.inr ⟨i, rfl⟩)⟩) ⟨β, m _ (.inl rfl)⟩ fun g hg => by
    rw [hτ g (S.le hg), e g (S.le hg)]
  have l := local_properties_restrict_iso (local_admissibility_laws p) (ρ := toL τ) (ρ' := ρ) (X := 1) S.oU le_rfl fun g hg => by simp [hτ g (S.le hg)]
  have c := l.1 ((int' p F 2 1 U τ fd ⟨S.oU, fun x hx y hy => by
    rw [hτ x (S.le hx), hτ y (S.le hy), hτ _ (S.le (mul_mem hx hy)), r.2.1 x (S.le hx) y (S.le hy)],
    (r.2.2.mono S.le).congr fun g hg => by rw [hτ g (S.le hg)]⟩).1 A).1
  exact PointClosedness.SL.desc S.le r c fun δ => hasHodgeTateWeights_twisted_extension (isHodgeTateLocal_of_deRham (deRham_of_crystalline c)) (hb δ) fun g hg => e g (S.le hg)
end TotallyRealModularity.H.qa
end
end
