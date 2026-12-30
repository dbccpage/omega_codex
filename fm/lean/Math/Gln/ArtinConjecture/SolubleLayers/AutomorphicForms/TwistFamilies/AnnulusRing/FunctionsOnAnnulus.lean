import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TensorShapiro
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusRing
open PadicHodge PadicHodge.G BreuilKisin
open PadicHodge.W (dD bT βT)
open PadicHodge.Z (ιp φT κT)
open ArtinSoluble.P (BdRScalarExtension BcrisFrobeniusInvariants Bplus)
open ArtinSoluble.P.DeRhamPeriods₂ (spn ga)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {T U : Type} [CommRing T] [CommRing U]

theorem morphism_comm_inclusion (m : PadicHodge.Mor p ℤ_[p] ℤ_[p]) (a) : m.M (aM p _ (iR p _ a)) = aM p _ (iR p _ (m.f a)) := open PadicHodge.Mor in (M_alg m _).trans (congrArg _ (morphism_map_ainf m a))

theorem B_m (m : PadicHodge.Mor p ℤ_[p] ℤ_[p]) (z) : m.B (mB p _ z) = mB p _ (m.M z) := m.B_alg z

theorem φ_σ (g : Γ p) : ∀ y, fB ℤ_[p] ((mσ ℤ_[p] g).B y) = (mσ ℤ_[p] g).B (fB ℤ_[p] y) := by
  refine RingHom.congr_fun (f := (mφ p ℤ_[p]).B.comp (mσ ℤ_[p] g).B) (g := (mσ ℤ_[p] g).B.comp (mφ p ℤ_[p]).B)
    (IsLocalization.ringHom_ext (.powers (p : AmaxWithCoefficients p ℤ_[p])) (RingHom.ext fun z => ?_))
  simp only [RingHom.comp_apply, B_m]
  refine congrArg _ (P.DeRhamPeriods₂.Frob.ringHom_ext_bmax_integral P.DeRhamPeriods₂.Frob.bmax_integral_eq_zero_of_prime_mul_eq_zero (fun _ => M_haus) ((mφ p ℤ_[p]).M.comp (mσ ℤ_[p] g).M) ((mσ ℤ_[p] g).M.comp (mφ p ℤ_[p]).M) (fun a => ?_) z)
  simp only [RingHom.comp_apply, morphism_comm_inclusion, mφ, mσ, σA_φA]

theorem frobenius_ainf_inclusion (a : Ainf p) : fB ℤ_[p] (iB _ a) = iB _ (φA a) := (B_m ..).trans (congrArg _ (morphism_comm_inclusion ..))

theorem frobenius_teichmuller₄ (a : Fl p) : φA (tm a) = tm a ^ p := (WittVector.map_teichmuller ..).trans (map_pow _ a p)

theorem φ_surj : Function.Surjective (φA (p := p)) := WittVector.map_surjective _ (surjective_frobenius _ _)

theorem t_dvd {a : Ainf p} (e : φA a = mu1 p) {k : ℕ} {b} (h : xiBdRPlus p ^ k ∣ ιp (fB ℤ_[p] b)) : tB p ℤ_[p] ^ k ∣ iB _ (a * xi p) ^ k * b := by
  have t := ((PadicHodge.t_mu (p := p) (A := ℤ_[p])).trans ((PadicHodge.ai (p := p)).mu.map (iB ℤ_[p]))).pow_pow (n := k) |>.dvd
  rw [map_mul, mul_pow] at t ⊢
  rw [mul_right_comm]
  refine t.trans (mul_dvd_mul_right (CoefficientPeriodRings.mu1 coef_padicInt₂ k _ (t.trans ?_)) _)
  rw [map_mul, map_pow, frobenius_ainf_inclusion, e]; exact mul_dvd_mul_left _ (BoundedProjections.xi_div h)

structure IsAnn (s : Ainf p →+* T) : Prop where
  complete : IsAdicComplete (Ideal.span {(p : T)}) T
  reg : ∀ x : T, p * x = 0 → x = 0
  inner : s (tm (pb p)) ∣ p ^ 2
  outer : Associated (p : T) (p - s (tm (pb p)) ^ p)

variable {s : Ainf p →+* T}

theorem IsAnn.mu_dvd (h : IsAnn s) (h7 : 7 ≤ p) : s (mu1 p) ∣ p ^ 2 := by
  have := h.complete
  obtain ⟨c, hc⟩ := (p_dvd_iff (tm (c0 (mu1 p)) - mu1 p)).2 (by rw [map_sub, sub_eq_zero]; exact WittVector.teichmuller_coeff_zero p _)
  obtain ⟨w, e⟩ := (map_dvd s (map_dvd (WittVector.teichmuller p) ((map_dvd c0 (pow_dvd_pow (mu1 p) (show 3 ≤ p - 1 by omega))).trans CoefficientPeriodRings.associated_mu_one_pow_pFlat.dvd))).trans h.inner
  rw [map_pow, map_pow, show WittVector.teichmuller p _ = _ from sub_eq_iff_eq_add.1 hc, map_pow, map_add, map_mul, map_natCast] at e
  exact (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : T))) (-s c ^ 3 * w)).dvd_mul_right.1
    ⟨w * (3 * (p * s c) ^ 2 + 3 * p * s c * s (mu1 p) + s (mu1 p) ^ 2), by linear_combination e⟩

open PadicHodge.W PeriodModulesAndTowers in
theorem IsAnn.exists_beta (h : IsAnn s) (j : T →+* U) (u : IsUnit (p : U)) : ∃ β : BmaxPlusWithCoefficients p ℤ_[p] →+* U, (∀ a, β (iB _ a) = j (s (φA a))) ∧
    ∀ g (γ : T →+* T) (δ : U →+* U), (∀ a, γ (s a) = s (σA g a)) → (∀ a, δ (j a) = j (γ a)) → ∀ b, β ((mσ _ g).B b) = δ (β b) := by
  have := h.complete
  let e : Ainf p ≃+* AinfWithCoefficients p ℤ_[p] := RingEquiv.ofBijective (iR p ℤ_[p]) (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p))
  obtain ⟨g0, g1⟩ : ∃ g0 : AinfWithCoefficients p ℤ_[p] →+* T, ∀ b, g0 (iR p _ b) = s (φA b) :=
    ⟨(s.comp φA.toRingHom).comp e.symm.toRingHom, fun b => congrArg (fun z => s (φA z)) (e.symm_apply_apply b)⟩
  obtain ⟨G, Ga⟩ := ex_M h.reg g0 fun b m => by
    obtain ⟨a, c, rfl⟩ := Ideal.mem_span_pair.1 (J0_eq.le m)
    rw [g1]; simp only [map_add, map_mul, map_natCast, frobenius_teichmuller₄, map_pow]
    exact (dvd_mul_left _ _).add ((dvd_sub_self_left.1 h.outer.dvd).mul_left _)
  obtain ⟨β, hβ⟩ : ∃ β : BmaxPlusWithCoefficients p ℤ_[p] →+* U, ∀ z, β (mB p _ z) = j (G z) :=
    ⟨_, IsLocalization.Away.lift_eq (p : AmaxWithCoefficients p ℤ_[p]) (g := j.comp G) (by rwa [map_natCast])⟩
  refine ⟨β, fun a => (hβ _).trans (congrArg j ((Ga _).trans (g1 a))), fun g γ δ a b => RingHom.congr_fun (f := β.comp (mσ ℤ_[p] g).B) (g := δ.comp β)
    (IsLocalization.ringHom_ext (.powers (p : AmaxWithCoefficients p ℤ_[p])) (RingHom.ext fun z => ?_))⟩
  change β ((mσ _ g).B (mB p _ z)) = δ (β (mB p _ z))
  rw [B_m, hβ, hβ, b]
  refine congrArg j (P.DeRhamPeriods₂.Frob.ringHom_ext_bmax_integral h.reg (fun x k => this.haus' x fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using k n) (G.comp (mσ ℤ_[p] g).M) (γ.comp G) (fun c => ?_) z)
  rw [RingHom.comp_apply, RingHom.comp_apply, morphism_comm_inclusion, Ga, Ga, g1, g1, a, σA_φA]; rfl

theorem baer [Algebra T U] (u : ∀ a ≠ 0, IsUnit (algebraMap T U a)) : Module.Baer T U := fun I g => by
  cases subsingleton_or_nontrivial I
  · exact ⟨0, fun x m => by rw [Subsingleton.elim (⟨x, m⟩ : I) 0, map_zero]; rfl⟩
  obtain ⟨a, n⟩ := exists_ne (0 : I)
  replace u := u a (by simpa)
  obtain ⟨w, e⟩ := u.dvd (a := g a)
  refine ⟨.toSpanSingleton _ _ w, fun x m => u.mul_left_cancel ?_⟩
  rw [LinearMap.toSpanSingleton_apply, mul_smul_comm, ← e, ← Algebra.smul_def, ← map_smul, ← map_smul]
  exact congrArg g (Subtype.ext (mul_comm _ _))

variable (p) in
def frobeniusBmax : Subalgebra ℤ_[p] (BdR p) := (κT.comp φT).range

theorem κφ (b : BmaxPlusWithCoefficients p ℤ_[p]) : κT (φT (bT p _ b)) = dD p (ιp (fB _ b)) := by rw [PadicHodge.Z.φT_b, PadicHodge.Z.κT_b]

theorem deRham_frobenius_ainf (a : Ainf p) : dD p (ιp (fB _ (iB _ a))) = P.DeRhamPeriods₂.ai (φA a) := by
  rw [frobenius_ainf_inclusion, P.DeRhamPeriods₂.ai_eq_dD_aD]; exact congrArg _ (PadicHodge.Z.ιp_i _)

theorem ai_mem : ∀ a, P.DeRhamPeriods₂.ai a ∈ frobeniusBmax p := φ_surj.forall.2 fun a => ⟨_, (κφ _).trans (deRham_frobenius_ainf a)⟩

theorem be_subset_frobeniusBmax : BcrisFrobeniusInvariants p ⊆ frobeniusBmax p := fun x m => by
  obtain ⟨b, e, rfl⟩ := P.Cris.mem_bcrisFrobeniusInvariants_iff.1 m
  obtain ⟨k, m, r⟩ := PadicHodge.Z.T_rep (βT ℤ_[p] b)
  refine ⟨βT ℤ_[p] b, show κT (φT _) = _ from ?_⟩
  rw [← PadicHodge.Z.βT_φ, e, P.DeRhamPeriods₂.incl_eq r, ← PadicHodge.Z.κT_b, r, map_mul, map_pow, PadicHodge.Z.κT_b, ← PadicHodge.Z.tD, ← P.DeRhamPeriods₂.tt_nat, ← mul_assoc, P.DeRhamPeriods₂.tt_neg, one_mul]

theorem IsAnn.exists_lin (h : IsAnn s) (h7 : 7 ≤ p) (j : T →+* U) [Algebra ℤ_[p] U] (zp : ∀ a, j (s (algebraMap _ _ a)) = algebraMap ℤ_[p] U a)
    (u : ∀ a ≠ 0, IsUnit (algebraMap ℤ_[p] U a)) : ∃ L : BdR p →ₗ[ℤ_[p]] U, (∀ a, L (P.DeRhamPeriods₂.ai a) = j (s a)) ∧
    ∀ g (γ : T →+* T) (δ : U →+* U), (∀ a, γ (s a) = s (σA g a)) → (∀ a, δ (j a) = j (γ a)) → ∀ x ∈ frobeniusBmax p, x ∈ Bplus p → L (σD g x) = δ (L x) := by
  have up : IsUnit (p : U) := by simpa using u p (NeZero.ne _)
  obtain ⟨β, βi, βg⟩ := h.exists_beta j up
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p ℤ_[p] →+* BdR p × U, ∀ b, F b = (dD p (ιp (fB _ b)), β b) :=
    ⟨((algebraMap _ (BdR p)).comp ((ιp : BmaxPlusWithCoefficients p ℤ_[p] →+* BdRPlus p).comp (fB _))).prod β, fun _ => rfl⟩
  have inf : ∀ a, ∃ y z, IsUnit (β z) ∧ F y = F z * (P.DeRhamPeriods₂.ai a, j (s a)) := φ_surj.forall.2 fun a => ⟨iB _ a, 1, isUnit_one.map β, by rw [map_one, one_mul, hF, deRham_frobenius_ainf, βi]⟩
  obtain ⟨G, hG⟩ : ∃ G : Submodule ℤ_[p] (BdR p × U), ∀ v, v ∈ G ↔ ∃ y z, IsUnit (β z) ∧ F y = F z * v :=
    ⟨⟨⟨⟨{v | ∃ y z, IsUnit (β z) ∧ F y = F z * v}, fun ⟨y, z, a, b⟩ ⟨y', z', c, d⟩ => ⟨y * z' + y' * z, z * z', β.map_mul .. ▸ a.mul c, by simp only [map_add, map_mul, b, d]; ring⟩⟩,
      0, 1, by simp⟩, fun r v ⟨y, z, a, b⟩ => by
        obtain ⟨y', z', c, d⟩ := inf (algebraMap _ _ r)
        rw [zp, AlgHom.commutes] at d
        exact ⟨y' * y, z' * z, β.map_mul .. ▸ c.mul a, by rw [map_mul, map_mul, b, d, mul_mul_mul_comm, Algebra.smul_def]; rfl⟩⟩, fun _ => .rfl⟩
  obtain ⟨L, hL⟩ := (baer u).extension_property (.fst _ _ _ ∘ₗ G.subtype) ((injective_iff_map_eq_zero _).2 (by
    rintro ⟨⟨x, q⟩, m⟩ (rfl : x = 0)
    obtain ⟨y, z, a, e⟩ := (hG _).1 m
    simp only [hF, Prod.mk_mul_mk, Prod.mk.injEq, mul_zero] at e
    obtain rfl : y = 0 := CoefficientPeriodRings.phi_inj coef_padicInt₂ (PadicHodge.Z.ιp_inj (PadicHodge.W.dD_injective (by simp only [e.1, map_zero])))
    exact Subtype.ext (Prod.ext rfl (a.mul_right_eq_zero.1 (e.2.symm.trans β.map_zero))))) (.snd _ _ _ ∘ₗ G.subtype)
  replace hL (x q m) : L x = q := LinearMap.congr_fun hL ⟨(x, q), (hG _).2 m⟩
  refine ⟨L, fun a => hL _ _ (inf a), fun g γ δ a b x ⟨w, (hw : κT (φT w) = x)⟩ ⟨v, (hv : dD p v = x)⟩ => ?_⟩
  simp only [hF, Prod.mk_mul_mk, Prod.mk.injEq] at hL
  obtain ⟨y, z, uz, e⟩ : ∃ y z, IsUnit (β z) ∧ dD p (ιp (fB _ y)) = dD p (ιp (fB _ z)) * x := by
    obtain ⟨k, m, r⟩ := PadicHodge.Z.T_rep w
    obtain ⟨c, hc⟩ := φ_surj (mu1 p)
    obtain ⟨y, e⟩ := t_dvd hc (b := m) ((pow_dvd_pow_of_dvd (PadicHodge.Z.associated_tBdRPlus_xi.dvd'.trans (map_dvd ιp (Dvd.intro_left _ (t_phi (p := p) (A := ℤ_[p])).symm))) k).trans
      ⟨v, PadicHodge.W.dD_injective (by simpa only [map_mul, map_pow, κφ, hw, hv] using congr(κT (φT $r)))⟩)
    refine ⟨y, iB _ (c * xi p) ^ k, ?_, ?_⟩
    · rw [map_pow, βi, map_mul, map_mul, map_mul, hc, xi, map_sub, frobenius_teichmuller₄, map_sub, map_natCast, map_natCast, map_pow]
      exact ((isUnit_of_dvd_unit (map_dvd j (h.mu_dvd h7)) (by simpa)).mul ((h.outer.map j).isUnit (by simpa))).pow k
    rw [← κφ, ← κφ, ← hw, ← map_mul, ← map_mul]
    exact congrArg _ (congrArg _ ((PadicHodge.W.tT_unit.pow k).mul_left_cancel (by rw [mul_left_comm, ← r, ← map_mul, e, map_mul, map_pow])))
  obtain ⟨q, eq⟩ := uz.dvd (a := β y)
  have σ (y) : dD p (ιp (fB _ ((mσ ℤ_[p] g).B y))) = σD g (dD p (ιp (fB _ y))) := by
    rw [PadicHodge.W.sD_d, ← PadicHodge.Z.ιp_σ, φ_σ]
  rw [hL x q ⟨y, z, uz, e, eq⟩]
  refine hL _ _ ⟨(mσ _ g).B y, (mσ _ g).B z, ?_⟩
  simp only [σ, βg g γ δ a b, e, eq, map_mul, and_self, uz.map δ]

theorem mem_spn_inter {x : BdRScalarExtension p} (a : x ∈ spn (frobeniusBmax p)) (b : x ∈ spn (Bplus p)) : x ∈ spn (frobeniusBmax p ∩ Bplus p) := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[p] (BdR p), ∀ x, x ∈ Bplus p ↔ x ∈ N :=
    ⟨⟨(P.DeRhamPeriods₂.Fil p 0).toAddSubmonoid, fun r x m => by rw [Algebra.smul_def, ← P.DeRhamPeriods₂.al_algebraMap_padicInt]; exact P.DeRhamPeriods₂.fil_smul _ m⟩, fun _ => P.DeRhamPeriods₂.mem_Bplus⟩
  have := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  have := Module.Flat.trans ℤ_[p] ℚ_[p] (Qp p)
  rw [← (frobeniusBmax p).coe_toSubmodule] at a ⊢
  generalize Subalgebra.toSubmodule (frobeniusBmax p) = M at a ⊢
  replace b : N.mkQ.lTensor (Qp p) x = 0 := by
    obtain ⟨n, a, b, m, rfl⟩ := P.DeRhamPeriods₂.mem_spn_iff_exists_sum_tmul.1 b
    simp [fun i => (Submodule.Quotient.mk_eq_zero N).2 ((hN _).1 (m i))]
  obtain ⟨x, rfl⟩ : ∃ y, M.subtype.lTensor (Qp p) y = x := by
    obtain ⟨n, u, v, m, rfl⟩ := P.DeRhamPeriods₂.mem_spn_iff_exists_sum_tmul.1 a
    exact ⟨∑ i, u i ⊗ₜ ⟨_, m i⟩, by simp⟩
  obtain ⟨x, rfl⟩ := (Module.Flat.lTensor_exact (Qp p) (N.mkQ ∘ₗ M.subtype).exact_subtype_ker_map x).1 (by rwa [LinearMap.lTensor_comp_apply])
  exact CompatibilityTheory.TensorProduct.induction_on x (by (try (simp))) (fun a y => P.DeRhamPeriods₂.tmul_mem a ⟨y.1.2, (hN _).2 ((Submodule.Quotient.mk_eq_zero N).1 y.2)⟩)
    fun _ _ a b => by simpa only [map_add] using add_mem a b

theorem IsAnn.exists_map (h : IsAnn s) (h7 : 7 ≤ p) (j : T →+* U) {O : Type} [CommRing O] (ι : O →+* Qp p) (inj : Function.Injective ι) (k : O →+* T)
    (u : ∀ a ≠ 0, IsUnit (j (k a))) (zp : ∀ a : ℤ_[p], ∃ o, algebraMap _ _ a = ι o ∧ s (algebraMap _ _ a) = k o) :
    ∃ L : BdRScalarExtension p →+ U, (∀ a, L (1 ⊗ₜ P.DeRhamPeriods₂.ai a) = j (s a)) ∧ (∀ o x, L (ι o • x) = j (k o) * L x) ∧
      ∀ g (γ : T →+* T) (δ : U →+* U), (∀ a, γ (s a) = s (σA g a)) → (∀ a, δ (j a) = j (γ a)) → (∀ o, γ (k o) = k o) →
        ∀ x ∈ spn (frobeniusBmax p), x ∈ spn (Bplus p) → L (ga g x) = δ (L x) := by
  have := inj.isDomain ι
  obtain ⟨r, r1, ro, rδ⟩ : ∃ r : Qp p →+ U, r 1 = 1 ∧ (∀ o x, r (ι o * x) = j (k o) * r x) ∧ ∀ δ : U →+* U, (∀ o, δ (j (k o)) = j (k o)) → ∀ x, δ (r x) = r x := by
    let _ := ι.toAlgebra
    obtain ⟨r, e⟩ := (baer (T := O) (U := FractionRing O) (by simp)).extension_property (Algebra.linearMap O (Qp p)) inj (Algebra.linearMap _ _)
    obtain ⟨l, hl⟩ : ∃ l : FractionRing O →+* U, ∀ o, l (algebraMap O _ o) = j (k o) :=
      ⟨_, IsLocalization.lift_eq (M := nonZeroDivisors O) (g := j.comp k) fun a => u a (nonZeroDivisors.coe_ne_zero a)⟩
    exact ⟨l.toAddMonoidHom.comp r.toAddMonoidHom, by simpa using congr(l ($e 1)), fun o x => (congrArg l (r.map_smul o x)).trans (by rw [Algebra.smul_def, map_mul, hl]; rfl),
      fun δ e x => RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors O) (j := δ.comp l) (k := l) (RingHom.ext (by simpa [hl] using e))) (r x)⟩
  choose o e1 e2 using zp
  let _ := ((j.comp s).comp (algebraMap ℤ_[p] _)).toAlgebra
  replace e2 (a) : algebraMap ℤ_[p] U a = j (k (o a)) := congrArg j (e2 a)
  obtain ⟨L, Li, Lg⟩ := h.exists_lin h7 j (fun _ => rfl) fun a n => e2 a ▸ u _ fun z => n (by
    simpa [z, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)] using e1 a)
  obtain ⟨Λ, e⟩ : ∃ Λ : BdRScalarExtension p →+ U, ∀ a x, Λ (a ⊗ₜ x) = r a * L x := ⟨TensorProduct.liftAddHom ((AddMonoidHom.mul.comp r).compl₂ L.toAddMonoidHom)
    fun z a x => show r (z • a) * L x = r a * L (z • x) by rw [L.map_smul, Algebra.smul_def, Algebra.smul_def, e1, e2, ro]; ring, fun _ _ => rfl⟩
  refine ⟨Λ, fun a => by rw [e, r1, Li, one_mul], fun o x => ?_, fun g γ δ a b c x m1 m2 => ?_⟩
  · exact CompatibilityTheory.TensorProduct.induction_on x (by (try (simp))) (fun a x => by rw [TensorProduct.smul_tmul', e, e, smul_eq_mul, ro, mul_assoc]) fun _ _ a b => by (try (simp only [smul_add, map_add, a, b, mul_add]))
  obtain ⟨n, x, y, m, rfl⟩ := P.DeRhamPeriods₂.mem_spn_iff_exists_sum_tmul.1 (mem_spn_inter m1 m2)
  simp only [map_sum, P.DeRhamPeriods₂.galoisAction_tmul, e, map_mul, rδ δ (by simp [b, c]), fun i => Lg g γ δ a b _ (m i).1 (m i).2]

end ArtinSoluble.X.CohomologyInFamilies.AnnulusRing
