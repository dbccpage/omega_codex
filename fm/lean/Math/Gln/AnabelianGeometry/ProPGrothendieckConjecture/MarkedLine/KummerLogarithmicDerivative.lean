import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.WeightOneForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.GaussFieldPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TheoremsRestated
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.EtaAdditive

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CrossedProductTowers PadicInt
open AbsoluteGrothendieck.L0 (Qb form)
variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {S : Finset (Place (Qb p) M)} {r : ℕ → AlgebraicClosure M} {c : GaM M → ℤ_[p]}
theorem ep_epsK : IsCompatiblePrimitiveRootSystem₄ p (algClosureRootOfUnity p) := fun m => ⟨GA.epsK_isPrimitiveRoot p m, GA.epsK_succ_pow p m⟩
theorem genOver_self_zero_X₃ (G : L0.GaussField₂ p 1) : GaussFieldAbelConverse.GenOver G.FF G.FF 0 Polynomial.X :=
  ⟨Polynomial.monic_X, fun n => by rw [Polynomial.coeff_X]; split_ifs <;> simp, by simp, fun q q0 _ e => by
    rw [Polynomial.natDegree_X]; exact Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root q0 e), by
    rw [Set.union_eq_left.2 (by simp), Subfield.closure_eq]⟩
theorem exists_eq_primitiveRoot_pow_mul_of_pow_eq₄ {κ : Type} [Field κ] {ζ : ℕ → κ} (h : IsCompatiblePrimitiveRootSystem₄ p ζ) {m} {a b : κ} (b0 : b ≠ 0) (e : a ^ p ^ m = b ^ p ^ m) : ∃ i, a = ζ m ^ i * b :=
  let ⟨i, _, o⟩ := (h m).1.eq_pow_of_pow_eq_one (ξ := a / b) (by rw [div_pow, e, div_self (pow_ne_zero _ b0)]); ⟨i, by rw [o, div_mul_cancel₀ _ b0]⟩
variable (r0 : ∀ m, r m ≠ 0) (km : ∀ γ, Km p (fun m => algebraMap (Qb p) _ (algClosureRootOfUnity p m)) (c γ) γ r)
include r0 km
omit [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] in
theorem ch_of_vanishing_on_stabilizers (ru : CompatibleRootsOfUnityExist₃) (B) (hB : ∀ σ τ, MetabelianQuotients.LiesOverAndFixes₂ p σ τ B → ∀ m, τ (r m ^ p ^ m) = r m ^ p ^ m)
    (hS : ∀ V ∉ S, ∀ O : ValuationSubring (AlgebraicClosure M), O.comap (algebraMap M _) = V.1 → ∀ δ : GaM M, (∀ z, z ∈ O ↔ δ z ∈ O) → c δ = 0) :
    MetabelianQuotients.IsWeightOneUnramifiedHom p S ![1] fun γ _ => c γ := by
  have hq : p.Prime := Fact.out
  have ep := ep_epsK.map (algebraMap (Qb p) (AlgebraicClosure M))
  obtain ⟨-, u1, -, -, u2⟩ := (ru p (Qb p)).2 _ ep_epsK
  have fx : ∀ (γ : GaM M) a, γ (algebraMap (Qb p) _ a) = algebraMap (Qb p) _ a := fun γ a => γ.commutes (algebraMap (Qb p) M a)
  have ad : ∀ γ δ, c (γ * δ) = c γ + c δ := fun γ δ => hasKummerValue_unique ep r0 (km _) fun m => by
    rw [AlgEquiv.mul_apply, km, map_mul, km, map_pow, fx]
    simp only [← map_pow, (u1 ..).1, map_mul]; ring
  have lc : ∀ m, IsLocallyConstant fun γ => toZModPow m (c γ) := fun m => (IsLocallyConstant.iff_eventually_eq _).2 fun γ =>
    ((isLocallyConstant_algEquiv_apply₃ (A := M) (r m)).eventually_eq γ).mono fun δ e => ZMod.val_injective _ ((ep m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (mul_right_cancel₀ (r0 m) ((km δ m).symm.trans (e.trans (km γ m)))))
  refine ⟨fun _ => ⟨(continuous_iff_continuousAt.2 fun γ => Metric.tendsto_nhds.2 fun e he => ?_).continuousOn, fun a _ b _ => ad a b⟩,
    fun γ hγ => funext fun _ => ext_of_toZModPow.1 fun e => ?_, B, fun σ τ s γ γ' o => ?_⟩
  · obtain ⟨m, hm⟩ := exists_pow_neg_lt p he
    refine ((lc m).eventually_eq γ).mono fun δ o => lt_of_le_of_lt ?_ hm
    rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker, map_sub, o, sub_self]
  · let φ : GaM M →* Multiplicative (ZMod (p ^ e)) := .mk' (fun γ => .ofAdd (toZModPow e (c γ))) fun a b => by rw [ad, map_add]; rfl
    have hc : Nat.card (Multiplicative (ZMod (p ^ e))) = p ^ e := by simp
    exact (hγ φ.ker inferInstance (lc e {0}) (by
      rw [Subgroup.index_ker]
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).1 (hc ▸ Subgroup.card_subgroup_dvd_card φ.range)
      exact ⟨k, hk⟩) fun V O a b δ d => show toZModPow e (c δ) = 0 by rw [hS V a O b δ d, map_zero]).trans (map_zero (toZModPow e)).symm
  have : c γ' = ck p σ * c γ := hasKummerValue_unique ep r0 (km _) fun m => by
    obtain ⟨i, e⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq₄ ep (r0 m) ((map_pow ..).symm.trans (hB σ τ s m))
    have := o (r m)
    rw [km γ, map_mul, map_pow, s.1, u2, e, map_mul, map_pow, fx, mul_left_comm, ← map_pow, ← map_pow, ← (u1 ..).2] at this
    exact (mul_left_cancel₀ ((map_ne_zero _).2 (pow_ne_zero _ ((ep_epsK m).1.ne_zero (pow_ne_zero _ hq.ne_zero)))) this).trans (by rw [map_pow])
  simp only [form, this, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one, OM.smul_zc_eq_self, map_mul]
  rfl
theorem exists_logDeriv_form_of_kummer (hp : p ≠ 2) (ch : MetabelianQuotients.IsWeightOneUnramifiedHom p S ![1] fun γ _ => c γ) (G : L0.GaussField₂ p 1) (io : AlgebraicClosure M →+* G.CC)
    (hio : ∀ s, io (algebraMap (Qb p) _ s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hM : ∀ z, io (algebraMap M _ z) ∈ G.FF) {D : Fin 1 → _} (hD : isLogDerivations (G.ext (genOver_self_zero_X₃ G)) D)
    {t : M} (ht : D 0 (io (algebraMap M _ t)) ≠ 0) {U} (hU : U ∈ G.FF) (h : ∀ m, ∃ w ∈ G.FF, io (r m) ^ p ^ m = U * w ^ p ^ m) :
    (∃ g : M, io (algebraMap M _ g) * D 0 (io (algebraMap M _ t)) * U = D 0 U) ∧ (U = 1 → ∀ γ, c γ = 0) := by
  have hq : p.Prime := Fact.out
  obtain ⟨⟨g, fm, -⟩, fe⟩ := MetabelianQuotients.weight_one_forms_of_padicFunctionFieldFirstProperty MetabelianQuotients.padicFunctionFieldFirstProperty_holds p M hp S 1 _ _ ch
  choose q hσ using fun σ : G.De => MetabelianQuotients.exists_algEquiv_intertwining_ringAut_key (M := M) io σ.1 fun z => σ.2.2 _ (hM z)
  have cn : D 0 (io (algebraMap M _ t)) = io (algebraMap M _ (dx (Qb p) M t)) * D 0 (io (algebraMap M _ (MetabelianQuotients.xM p M))) :=
    MetabelianQuotients.logDerivation_map_chain_rule G (io.comp (algebraMap M _)) hio (genOver_self_zero_X₃ G) (hM _) hD t (hM t) 0
  rw [cn] at ht ⊢
  have e := (fm 1 G io q _ _ _ _ D hio (fun o => right_ne_zero_of_mul ht ((hD (0 : Fin 1)).2.2.2.1 _ o)) (hM _) hD ⟨∅, by simp [finsetAlgebraicOver], fun σ _ => ⟨trivial, hσ σ⟩⟩).2 0
  have i0 := fun m => (map_ne_zero io).2 (r0 m)
  have U0 : U ≠ 0 := let ⟨w, _, o⟩ := h 0; left_ne_zero_of_mul (o ▸ pow_ne_zero _ (i0 0))
  obtain ⟨rf, hr⟩ := exists_isCompatiblePowRoots (p := p) U
  have ep := ep_epsK.map (G.io.comp (algebraMap (Qb p) ℂ_[p]))
  obtain ⟨u, hu⟩ := kummerLogDerivCoboundary_thm p G.CC (G.ext (genOver_self_zero_X₃ G)) _ _ _ D U rf (fun σ => c (q σ)) (W71.GaussFieldEmbeddings.isKummerData_ext_of_genOver G (genOver_self_zero_X₃ G)) hD hU U0 hr fun (σ : G.De) m => by
    obtain ⟨w, a, b⟩ := h m
    obtain ⟨i, e⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq₄ ep (i0 m) (a := rf m * w) (by rw [mul_pow, compatiblePowRoots_pow_prime_pow hr, b])
    refine mul_right_cancel₀ (b := w) (by rintro rfl; exact r0 m (by simpa [hq.ne_zero] using b)) ?_
    rw [mul_assoc, ← σ.2.2 w a, ← map_mul, σ.2.2 w a, e, map_mul, map_pow, hσ σ, km, map_mul, map_pow, hio, GA.algebraMap_epsK, RingHom.comp_apply,
      σ.2.2 _ (GA.mem_gaussField_of_mem_constants G ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)), mul_left_comm]
  have θ0 := W71.GaussFieldEmbeddings.gaussField_theta_ne_zero₃ G 0
  rw [W71.GaussFieldEmbeddings.hy_eq_of_isEtaFormOf G GaussFieldAbelConverse.Mx.isometric_embedding_extension GaussFieldAbelConverse.gaussField_theoremD_holds GaussFieldAbelConverse.etaFormProperties_holds _ (fun _ k => D k U / U / G.θ k) ⟨fun _ => u, ∅, by simp [finsetAlgebraicOver], fun σ _ =>
    ⟨fun _ k => σ.2.2 _ (div_mem (div_mem ((hD k).1 U hU) hU) (GA.theta_mem_gaussField₄ G k)), fun _ => by
      simp only [div_mul_cancel₀ _ (W71.GaussFieldEmbeddings.gaussField_theta_ne_zero₃ G _)]; exact hu σ⟩⟩] at e
  simp only [L0.GaussField₂.frm, Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul, div_mul_cancel₀ _ θ0, div_eq_iff U0] at e
  refine ⟨⟨g / dx (Qb p) M t, by rw [map_div₀, map_div₀, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul ht), e]⟩, fun o γ => ?_⟩
  rw [o, (hD (0 : Fin 1)).2.2.2.1 _ (one_mem _), mul_one] at e
  have := (fe S 0 0 0 g 0 ⟨fun i => i.elim0, fun _ _ => rfl, ∅, fun σ _ _ _ _ _ => by simpa [form] using .inr (smul_zero σ)⟩ fm (fun _ G _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨⟨∅, by simp [finsetAlgebraicOver], by simp, fun _ => ⟨∅, by simp [finsetAlgebraicOver], by simp⟩⟩, by simp [L0.GaussField₂.frm]⟩)).1
    (by simpa [right_ne_zero_of_mul ht] using e) γ
  exact Subtype.ext (show Coe.ringHom (c γ) = 0 by simpa [form, GaussFieldAbelConverse.zc] using this)
end ProPGrothendieck.MarkedLine
