import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.PowerCongruence
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section q
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem pa_le_maximalIdeal {a : ℕ} (ha : 1 ≤ a) : pa p a S.𝔞 ≤ IsLocalRing.maximalIdeal S.B.R := by
  refine (pa_antitone S.𝔞 ha).trans (Ideal.mul_le_left.trans ?_)
  rw [pow_one, Ideal.span_singleton_le_iff_mem]; exact p_mem_max S

theorem mk_jac (h𝔟 : 𝔟 ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) {x : S.B.R} (hx : x ∈ IsLocalRing.maximalIdeal S.B.R) :
    Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 k) x ∈ Ring.jacobson (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k) := by
  rw [← jac_quot _ (Ik_ne_top_of_one_le S 𝔟 h𝔟 hk), IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ hx

theorem quotQuotEquivQuotOfLE_symm_mk_eq {I K : Ideal S.B.R} (h : I ≤ K) (x : S.B.R) :
    (DoubleQuot.quotQuotEquivQuotOfLE h).symm (Ideal.Quotient.mk K x) =
      Ideal.Quotient.mk (K.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I x) := by
  rw [RingEquiv.symm_apply_eq]
  exact (DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk x h).symm

theorem lift_q0 (h𝔟 : 𝔟 ≠ ⊤) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {k n : ℕ} (hk : S.m ≤ k) (hkn : k ≤ n) {ι : Type}
    {Q : FrobeniusTameData ι} (hQ : Q.Ok p n S.F) (hf : S.Full Q.φ) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hl : IsLift S.δ S.s S.F ρ) (hLQ : LocQ) (i : ι) {d0 : S.B.R} (hd0 : d0 - 1 ∈ pa p S.m S.𝔞)
    (hb : IsTameProjectorForm (ρ (Q.φ i)) (ρ (Q.τ i)) (Ideal.Quotient.mk _ d0)) :
    ∃ σ, LL S 𝔟 (Nat.le_add_right k S.m) (loc S.F (Q.P i)) σ ρ ∧
      IsTameProjectorForm (σ (Q.φ i)) (σ (Q.τ i)) (Ideal.Quotient.mk _ d0) := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  have hle : FiltrationIdeal₂ S 𝔟 (k + S.m) ≤ FiltrationIdeal₂ S 𝔟 k := filtrationIdeal_antitone S 𝔟 (Nat.le_add_right k S.m)
  let e := DoubleQuot.quotQuotEquivQuotOfLE hle
  let ρA : Rep p ((S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m)) ⧸ (FiltrationIdeal₂ S 𝔟 k).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m)))) :=
    push e.symm.toRingHom ρ
  let Q' : FrobeniusTameData Unit := ⟨fun _ => Q.P i, fun _ => Q.φ i, fun _ => Q.τ i⟩
  have hQ' : Q'.Ok p n S.F := ⟨fun _ => hQ.max i, fun _ _ _ => rfl, fun _ => hQ.frob i,
    fun _ => hQ.tame i, fun _ => hQ.norm i⟩
  have hjac : Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m)) d0 - 1 ∈ Ring.jacobson (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 (k + S.m)) := by
    rw [← map_one (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m))), ← map_sub]
    exact mk_jac S 𝔟 h𝔟 (by omega) (pa_le_maximalIdeal S hm1 hd0)
  have hpow : Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m)) d0 ^ p ^ n = 1 := by
    rw [← map_pow, ← map_one (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m))), Ideal.Quotient.eq]
    have := one_add_pow_prime_pow_sub_one_mem_powMulIdeal S.𝔞 hm1 hd0 n
    rw [add_sub_cancel] at this
    exact Ideal.mem_sup_right (pa_antitone S.𝔞 (by omega) this)
  have hb' : IsTameProjectorForm (ρA (Q'.φ ())) (ρA (Q'.τ ()))
      (Ideal.Quotient.mk ((FiltrationIdeal₂ S 𝔟 k).map (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m))))
        (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 (k + S.m)) d0)) := by
    have := auxiliaryPrimeCondition_map (f := e.symm.toRingHom) e.symm.surjective hb
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, quotQuotEquivQuotOfLE_symm_mk_eq] at this
  obtain ⟨σ, h1, h2, h3⟩ := hLQ p S.δ S.s S.F _ (TransitionKernel S 𝔟 k (k + S.m)) S.mod.p7 S.mod.ok
    (isComplete_baseRing_quotient_level S 𝔟 h𝔟 (by omega)) (finite_transitionKernel S 𝔟 hfin hfree k) (Jk_mul_Jk_eq_bot S 𝔟 (by omega)) ρA Q' n
    (Ideal.Quotient.mk _ d0) (push_isLift (f := e.symm.toRingHom) e.symm.surjective hl) hQ' (loc_le_Gal_kF S hQ hf i)
    (phi_fix S hf i).2 (inertia_fixes_of_prime_notMem S (hQ.max i).1 (hQ.max i).2) hjac hpow hb'
  exact ⟨σ, ⟨h1, (over_iff hle σ ρ).1 h2⟩, h3⟩

theorem lift_all (h𝔟 : 𝔟 ≠ ⊤) (hfin : Module.Finite (OE S.E) (S.B.R ⧸ 𝔟))
    (hfree : Module.Free (OE S.E) (S.B.R ⧸ 𝔟)) {k n : ℕ} (hk : S.m ≤ k) (hkn : k ≤ n) {ι : Type}
    {Q : FrobeniusTameData ι} (hQ : Q.Ok p n S.F) (hf : S.Full Q.φ) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (htq : S.IsTameProjectorLift Q (FiltrationIdeal₂ S 𝔟 k) ρ) (hLQ : LocQ) {P : Ideal Zb} (hP : P.IsMaximal) (hS : Q.S p S.F P) :
    ∃ σ, LL S 𝔟 (Nat.le_add_right k S.m) (loc S.F P) σ ρ := by
  have hm1 : 1 ≤ S.m := by unfold NewtonLiftingData.m; omega
  rcases hS with hp | ⟨i, g, hg, rfl⟩
  · exact lift_p S 𝔟 h𝔟 (by omega) _ ρ htq.lift.hom htq.std hP hp
  · obtain ⟨d0, hd0, hb⟩ := htq.loc i
    obtain ⟨σ, hσ, -⟩ := lift_q0 S 𝔟 h𝔟 hfin hfree hk hkn hQ hf ρ htq.lift hLQ i hd0 hb
    obtain ⟨d, -, hd⟩ := S.mod.ok.im
    exact lift_conj S 𝔟 h𝔟 (by omega) _ ρ htq.lift.hom hd (apply_delta_eq_of_mem_loc S hQ hf i) hσ hg

end q
end ArtinGaloisProofs.LiftingIterationStep
