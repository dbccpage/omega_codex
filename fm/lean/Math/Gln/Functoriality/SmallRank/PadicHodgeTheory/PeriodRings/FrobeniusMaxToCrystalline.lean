import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
section

open Ideal
open scoped Nat TensorProduct Classical

namespace PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lift_inj {R T T' : Type} [CommRing R] [CommRing T] [CommRing T'] (i : T →+* T')
    (hi : Function.Injective i) (G : R →+* T') (h : ∀ r, ∃ t, i t = G r) :
    ∃ g : R →+* T, ∀ r, i (g r) = G r := by
  choose g hg using h
  exact ⟨⟨⟨⟨g, hi (by simp [hg])⟩, fun a b => hi (by simp [hg])⟩, hi (by simp [hg]),
    fun a b => hi (by simp [hg])⟩, hg⟩

instance fin_OE (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Module.Finite ℤ_[p] (OE E) := by
  obtain ⟨I, e, l, h1, h2⟩ := ex_coord (integers_isCoefficientRing E)
  have hd : ∀ i k a, (p : OE E) ^ k ∣ a → (p : ℤ_[p]) ^ k ∣ l i a := by
    rintro i k _ ⟨a, rfl⟩
    exact ⟨l i a, by rw [← smul_eq_mul (α := ℤ_[p]), ← map_smul]; simp [Algebra.smul_def]⟩
  have : Finite I := by
    by_contra hI
    rw [not_finite_iff_infinite] at hI
    let u := Infinite.natEmbedding I
    obtain ⟨m, n, hmn, h⟩ := pigeonE E (fun n => e (u n)) (norm_p_padicComplex_pos (p := p))
    have := hd (u m) 1 _ ((p_pow_dvd_integers_iff_norm_le E 1 (e (u m) - e (u n))).2 (by simpa using h.le))
    rw [map_sub, h1, h1, if_pos rfl, if_neg (u.injective.ne hmn.ne'), sub_zero, pow_one] at this
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one this)
  refine Module.Finite.of_injective (LinearMap.pi l) ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  have := (integers_isCoefficientRing E).2
  refine haus_dvd (p : OE E) fun k => ?_
  obtain ⟨f, hf⟩ := h2 k a
  have h3 : ∀ i, l i (Finsupp.linearCombination ℤ_[p] e f) = f i := fun i => by
    simp [Finsupp.linearCombination_apply, h1, Finsupp.sum]
    exact fun h => h.symm
  rw [← sub_add_cancel a (Finsupp.linearCombination ℤ_[p] e f)]
  refine dvd_add hf ?_
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.dvd_sum fun i _ => ?_
  obtain ⟨c, hc⟩ := hd i k _ hf
  rw [map_sub, h3, show l i a = 0 from congrFun ha i, zero_sub, neg_eq_iff_eq_neg] at hc
  exact ⟨-(c • e i), by simp [hc, Algebra.smul_def, mul_assoc]⟩
instance isTorsionFree_padicAlgClosure : Module.IsTorsionFree ℤ_[p] (Qp p) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (Qp p)]
    exact (algebraMap ℚ_[p] (Qp p)).injective.comp Subtype.val_injective)
instance free_coeffFieldIntegers (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Module.Free ℤ_[p] (OE E) :=
  Module.free_of_finite_type_torsion_free'

theorem isAdicComplete_tensor_and_torsionFree {O C : Type} [CommRing O] [CommRing C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C]
    [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O] [IsAdicComplete (span {(p : C)}) C]
    (hC : ∀ x : C, p * x = 0 → x = 0) : IsAdicComplete (span {(p : O ⊗[ℤ_[p]] C)}) (O ⊗[ℤ_[p]] C) ∧
    ∀ x : O ⊗[ℤ_[p]] C, p * x = 0 → x = 0 := by
  let e := (TensorProduct.equivFinsuppOfBasisLeft (N := C) (Module.Free.chooseBasis ℤ_[p] O)).trans
    (Finsupp.linearEquivFunOnFinite _ _ _)
  have h0 : ∀ k x i, e ((p : O ⊗[ℤ_[p]] C) ^ k * x) i = p ^ k * e x i := fun k x i => by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul]; simp
  have h : ∀ k x, (p : O ⊗[ℤ_[p]] C) ^ k ∣ x ↔ ∀ i, (p : C) ^ k ∣ e x i := fun k x =>
    ⟨by rintro ⟨y, rfl⟩ i; exact ⟨_, h0 k y i⟩, fun h => by
      choose y hy using h
      exact ⟨e.symm y, e.injective (funext fun i => by rw [h0, hy]; simp)⟩⟩
  refine ⟨complete_of _ (fun x hx => e.injective (funext fun i => ?_)) fun x hx => ?_,
    fun x hx => e.injective (funext fun i => hC _ ?_)⟩
  · simp only [mem_span_singleton_pow_iff_pow_dvd, h] at hx
    simpa using haus_dvd (p : C) fun n => hx n i
  · simp only [mem_span_singleton_pow_iff_pow_dvd, h] at hx ⊢
    choose L hL using fun i => prec_dvd (p : C) (fun n => e (x n) i) fun n => by
      simpa using (hx n (n + 1) n.le_succ i).neg_right
    exact ⟨e.symm L, fun n i => by simpa using (hL i n).neg_right⟩
  · simpa [hx] using (h0 1 x i).symm

instance algC : Algebra ℤ_[p] (Acris p) :=
  ((algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] (Ainf p))).toAlgebra
def aC : Ainf p →ₐ[ℤ_[p]] Acris p := ⟨algebraMap _ _, fun _ => rfl⟩
def cB : Acris p →ₐ[ℤ_[p]] Bcris p := ⟨algebraMap _ _, fun _ => rfl⟩
def eA {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Acris p →ₐ[ℤ_[p]] Acris p :=
  ⟨extA h, fun a => (ainfExtension_algebraMap_of_good h _).trans (congrArg _ (f.commutes a))⟩
theorem eA_aC_eq_aC_map {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) (a) : eA h (aC a) = aC (f a) := ainfExtension_algebraMap_of_good h a
theorem extendBcris_acrisToBcris {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) (a) : extB h (cB a) = cB (eA h a) :=
  by
  simp only [extB, cB, eA, AlgHom.coe_mk]
  exact IsLocalization.map_eq _ _
theorem acris_eq_zero_of_p_mul_eq_zero₂ (x : Acris p) (h : p * x = 0) : x = 0 :=
  isCpl_cc_span_p.nzd (fun x h => Subtype.ext ((isUnit_of_mul_isUnit_left (y := ((p - 1)! : AinfP p)) (by
    have := isUnit_factorial (p := p) p
    rwa [← Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero, Nat.cast_mul] at this)).mul_left_cancel
      (by simpa using congrArg Subtype.val h))) x (by rwa [map_natCast])
theorem φJ {b : Ainf p} (h : b ∈ J0 p) : (p : Acris p) ∣ aC (φA b) := by
  have : J0 p ≤ (span {(p : Acris p)}).comap (aC.comp φA) := by
    refine sup_le (by simp [span_le]) fun x hx => mem_span_singleton.2 ?_
    obtain ⟨w, hw⟩ := φA_sub x
    obtain ⟨s, hs⟩ := ex_γ hx p
    have h1 := congrArg (cc p) hs
    rw [← Nat.mul_factorial_pred (Fact.out : p.Prime).ne_zero] at h1
    simp only [map_mul, map_natCast, map_pow, Nat.cast_mul] at h1
    refine ⟨(p - 1)! * cc p s + aC w, ?_⟩
    rw [AlgHom.comp_apply, hw, map_add, map_pow, map_mul, map_natCast, mul_add, ← mul_assoc, h1]; rfl
  exact mem_span_singleton.1 (this h)

variable (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
def eR : IntegersTensorAinf E ≃+* AinfWithCoefficients p (OE E) := RingEquiv.ofBijective _ (integersTensorAinf_to_completedAinf_bijective E)
theorem eR_tmul_eq_aR_mul_iR (a b) : eR E (a ⊗ₜ b) = aR p _ a * iR p _ b := alg_tmul a b
theorem M_ext {T : Type} [CommRing T] (h0 : ∀ x : T, p * x = 0 → x = 0)
    (h1 : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0) (f g : AmaxWithCoefficients p (OE E) →+* T)
    (ha : ∀ a, f (aM p _ (aR p _ a)) = g (aM p _ (aR p _ a)))
    (hb : ∀ a, f (aM p _ (iR p _ a)) = g (aM p _ (iR p _ a))) (z) : f z = g z := by
  have e1 : ∀ r, f (aM p _ r) = g (aM p _ r) := fun r => by
    obtain ⟨x, rfl⟩ := (eR E).surjective r
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [eR_tmul_eq_aR_mul_iR, ha, hb]
    | add a b h h' => simp [h, h']
  have e2 : ∀ y, f (m0 p _ y) = g (m0 p _ y) := fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, -, e⟩ := hn n le_rfl
    have := e1 j
    rw [← m0_a0, ← e] at this
    simp only [map_mul, map_pow, map_natCast] at this
    exact sub_eq_zero.1 (Reg.eq_zero_of_pow_mul_eq_zero₃ (a := (p : T)) (b := 1) ⟨h0, by simp⟩ n _ (by linear_combination this))
  refine sub_eq_zero.1 (h1 _ fun n => ?_)
  obtain ⟨y, c, hc⟩ := M_dense z n
  exact ⟨f c - g c, by simp [sub_eq_iff_eq_add'.1 hc, e2]; ring⟩

theorem ex_M {A T : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing T] [IsAdicComplete (span {(p : T)}) T]
    (ht : ∀ x : T, p * x = 0 → x = 0) (g0 : AinfWithCoefficients p A →+* T) (h : ∀ b ∈ J0 p, (p : T) ∣ g0 (iR p A b)) :
    ∃ G : AmaxWithCoefficients p A →+* T, ∀ r, G (aM p A r) = g0 r := by
  have gJ : ∀ r ∈ CompletedAinfIdeal p A, g0 r ∈ span {(p : T)} := fun r hr =>
    (map_le_iff_le_comap.2 fun b hb => mem_span_singleton.2 (h b hb) :
      CompletedAinfIdeal p A ≤ (span {(p : T)}).comap g0) hr
  let i : T →+* Localization.Away (p : T) := algebraMap _ _
  have hi : Function.Injective i := IsLocalization.injective _
    (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 ht))
  have hu : IsUnit (p : Localization.Away (p : T)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : T)) (p : T)
  let G1 : RP p A →+* Localization.Away (p : T) :=
    IsLocalization.Away.lift (p : AinfWithCoefficients p A) (g := i.comp g0) (by simpa using hu)
  have G1a : ∀ r, G1 (aP p _ r) = i (g0 r) := IsLocalization.Away.lift_eq _ _
  obtain ⟨g, hg⟩ := lift_inj i hi (G1.comp (M0 p A).val.toRingHom) fun y => by
    obtain ⟨n, hn⟩ := M0_rep y
    obtain ⟨j, hj, e⟩ := hn n le_rfl
    obtain ⟨c, hc⟩ := mem_span_singleton_pow_iff_pow_dvd.1 (map_mem_pow g0 gJ hj)
    refine ⟨c, (hu.pow n).mul_left_cancel ?_⟩
    have := congrArg (G1.comp (M0 p A).val.toRingHom) e
    rw [map_mul, map_pow, map_natCast] at this
    exact Eq.trans (by rw [hc]; simp) (this.trans (G1a j)).symm
  obtain ⟨G, hG⟩ := ext_ring (m0 p A) p g (p : T) M_dense fun n r h => by
    have := map_dvd g (M_mem h)
    rwa [map_pow, map_natCast] at this
  refine ⟨G, fun r => ?_⟩
  rw [← m0_a0, sub_eq_zero.1 (haus_dvd (p : T) fun n => hG n _ (a0 p _ r) (by simp))]
  exact hi ((hg _).trans (G1a r))
theorem ex_psi : ∃ G : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p,
    (∀ a, G (aM p _ (aR p _ a)) = a ⊗ₜ 1) ∧ (∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b)) ∧
    ∀ g z, G ((mσ _ g).M z) = coeffTensorMap _ (eA (good_σ g)) (G z) := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  obtain ⟨g0, g0t⟩ : ∃ g0 : AinfWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p,
      ∀ a b, g0 (aR p _ a * iR p _ b) = a ⊗ₜ aC (φA b) :=
    ⟨(coeffTensorMap (OE E) (aC.comp φA)).toRingHom.comp (eR E).symm.toRingHom, fun a b => by
      simp [← eR_tmul_eq_aR_mul_iR, coeffTensorMap]⟩
  obtain ⟨G, Ga⟩ := ex_M ht g0 fun b hb => by
    obtain ⟨c, hc⟩ := φJ hb
    have := g0t 1 b
    rw [map_one, one_mul, hc] at this
    exact ⟨1 ⊗ₜ c, by rw [this, ← nsmul_eq_mul, ← nsmul_eq_mul, TensorProduct.tmul_smul]⟩
  have a1 : ∀ a, G (aM p _ (aR p _ a)) = a ⊗ₜ 1 := fun a => by
    have := g0t a 1
    rwa [map_one, mul_one, map_one, map_one, ← Ga] at this
  have a2 : ∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b) := fun b => by
    have := g0t 1 b
    rwa [map_one, one_mul, ← Ga] at this
  refine ⟨G, a1, a2, fun g => M_ext E ht (fun _ => haus_dvd _) (G.comp (mσ _ g).M)
    ((coeffTensorMap _ (eA (good_σ g))).toRingHom.comp G) (fun a => ?_) fun b => ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mσ]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]
    simp [coeffTensorMap, mσ, eA_aC_eq_aC_map, σA_φA]

theorem p_unit_T {B : Type} [CommRing B] [Algebra ℤ_[p] B] : IsUnit (p : Qp p ⊗[ℤ_[p]] B) := by
  simpa using (show IsUnit (p : Qp p) from (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit).map
    (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] B))
theorem mu_unit {y} (h : y ∈ muSet p) : IsUnit (cB (aC y)) :=
  IsLocalization.map_units (Bcris p) (⟨_, y, Submonoid.subset_closure h, rfl⟩ : muMon p)
theorem ex_Psi : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    ∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_))⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
end
end PadicHodge.W
end
section

open Ideal
open scoped Nat TensorProduct Classical Matrix

namespace PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable (p A) in
def BmaxInvertT : Type := Localization.Away (tB p A)
instance : CommRing (BmaxInvertT p A) := inferInstanceAs (CommRing (Localization.Away (tB p A)))
instance : Algebra (BmaxPlusWithCoefficients p A) (BmaxInvertT p A) := inferInstanceAs (Algebra _ (Localization.Away (tB p A)))
instance : IsLocalization.Away (tB p A) (BmaxInvertT p A) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (tB p A)))
variable (p A) in
abbrev bT : BmaxPlusWithCoefficients p A →+* BmaxInvertT p A := algebraMap _ _
variable (p A) in
def zB : ℤ_[p] →+* BmaxPlusWithCoefficients p A := (rB p A).comp ((iR p A).comp (algebraMap _ _))
instance : Algebra ℤ_[p] (BmaxInvertT p A) := ((bT p A).comp (zB p A)).toAlgebra
theorem tT_unit : IsUnit (bT p A (tB p A)) := IsLocalization.Away.algebraMap_isUnit _
theorem chi_ne (g : Γ p) : chi g ≠ 0 := Units.ne_zero _
theorem σ_t (g : Γ p) : (mσ A g).B (tB p A) = zB p A (chi g) * tB p A := t_σ g
theorem σ_z (g : Γ p) (a) : (mσ A g).B (zB p A a) = zB p A a := by
  simp [zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mσ]
theorem σ_a (g : Γ p) (a) : (mσ A g).B (rB p A (aR p A a)) = rB p A (aR p A a) := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]
variable (A) in
def σT (g : Γ p) : BmaxInvertT p A →ₐ[ℤ_[p]] BmaxInvertT p A where
  toRingHom := IsLocalization.Away.lift (tB p A) (g := (bT p A).comp (mσ A g).B) (by
    rw [RingHom.comp_apply, σ_t, map_mul]; exact ((isUnit_bmaxPlus_padicInt_of_ne_zero (chi_ne g)).map _).mul tT_unit)
  commutes' a := (IsLocalization.Away.lift_eq _ _ _).trans (congrArg (bT p A) (σ_z g a))
theorem σT_b (g : Γ p) (y) : σT A g (bT p A y) = bT p A ((mσ A g).B y) := by
  simp only [σT, AlgHom.coe_mk]
  exact IsLocalization.Away.lift_eq _ _ _
theorem bT_injective (hA : Coef p A) : Function.Injective (bT p A) := IsLocalization.injective _
  (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 (eq_zero_of_t_mul_eq_zero₂ hA)))
variable (A) in
def βT : Bcris p →ₐ[ℤ_[p]] BmaxInvertT p A where
  toRingHom := IsLocalization.lift (M := muMon p) (g := (bT p A).comp ((mB p A).comp (cM p A))) (by
    rintro ⟨_, y, hy, rfl⟩
    simp only [RingHom.comp_apply, cM_alg]
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact ((t_set y hy).map (bT p A)).isUnit_iff.1 tT_unit
    | one => simp
    | mul a b _ _ h h' => simp only [map_mul]; exact h.mul h')
  commutes' a := (IsLocalization.lift_eq _ _).trans
    (congrArg (fun z => bT p A (mB p A z)) (cM_alg _))
theorem βT_c (y) : βT A (cB y) = bT p A (mB p A (cM p A y)) := IsLocalization.lift_eq (M := muMon p) _ _
theorem βT_σ (g : Γ p) (y) : βT A (σB g y) = σT A g (βT A y) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (βT A).toRingHom.comp (σB g).toRingHom)
    (k := (σT A g).toRingHom.comp (βT A).toRingHom) (RingHom.ext fun z => by
      change βT A (extB _ (cB z)) = σT A g (βT A (cB z))
      rw [extendBcris_acrisToBcris, βT_c, βT_c, σT_b, Mor.B_alg, Mor.M_cM _ (good_σ g)]; rfl)) y

theorem clear {ι : Type} [Finite ι] (x : ι → BmaxInvertT p A) :
    ∃ (d : ℕ) (y : ι → BmaxPlusWithCoefficients p A), ∀ i, bT p A (y i) = bT p A (tB p A) ^ d * x i := by
  obtain ⟨⟨_, d, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (tB p A)) x
  choose y hy using h
  exact ⟨d, y, fun i => by rw [hy, Algebra.smul_def, map_pow]⟩

theorem exists_extend_integers_of_isUnit_p (E : PadicCoeffField p) {T : Type} [CommRing T] (f : OE E →+* T) (h : IsUnit (p : T)) :
    ∃ j : E →+* T, ∀ a : OE E, j ⟨a, a.2.1⟩ = f a := by
  let i : OE E →+* E := (OE E).val.toRingHom.codRestrict E fun a => a.2.1
  let _ := i.toAlgebra
  have : IsLocalization.Away (p : OE E) E := IsLocalization.Away.mk _
    (by rw [map_natCast]; exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit) (fun s => by
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (norm_p_lt (p := p))).const_mul ‖(s : Qp p)‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
      exact ⟨n, ⟨s * p ^ n, mul_mem s.2 (pow_mem (natCast_mem _ _) _), by
        rwa [norm_mul, norm_pow, npQ]⟩, Subtype.ext (by simp; rfl)⟩)
    fun a b h => ⟨0, congrArg _ (Subtype.ext (congrArg (fun z : E => z.1) h))⟩
  exact ⟨IsLocalization.Away.lift (p : OE E) (g := f) (by rwa [map_natCast]),
    IsLocalization.Away.lift_eq _ _⟩

section
variable {B : Type} [CommRing B] [Algebra ℤ_[p] B]
instance (E : PadicCoeffField p) : IsScalarTower ℤ_[p] E (Qp p) := .of_algebraMap_eq fun _ => rfl
def eQ (E : PadicCoeffField p) : E ⊗[ℤ_[p]] B →ₐ[ℤ_[p]] Qp p ⊗[ℤ_[p]] B :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom _ _ _) (AlgHom.id _ _)
theorem eQ_inj (E : PadicCoeffField p) : Function.Injective (eQ (B := B) E) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap E (Qp p))
    (LinearMap.ker_eq_bot.2 (algebraMap E (Qp p)).injective)
  refine Function.LeftInverse.injective (g := (r.restrictScalars ℤ_[p]).rTensor B) fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => simpa [eQ] using congrArg (· ⊗ₜ[ℤ_[p]] b) (LinearMap.congr_fun hr a)
  | add a b h h' => simp only [map_add, h, h']
theorem eQ_mono {E E' : PadicCoeffField p} (h : E ≤ E') {x : Qp p ⊗[ℤ_[p]] B} (hx : ∃ y, eQ E y = x) :
    ∃ y, eQ E' y = x := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul a b => exact ⟨(⟨a, h a.2⟩ : E') ⊗ₜ b, rfl⟩
  | add a b h h' => obtain ⟨u, h⟩ := h; obtain ⟨v, h'⟩ := h'; exact ⟨u + v, by simp [h, h']⟩
theorem eQ_ex (x : Qp p ⊗[ℤ_[p]] B) : ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∃ y, eQ E y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    exact ⟨_, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
      IntermediateField.AdjoinSimple.gen _ a ⊗ₜ b, rfl⟩
  | add a b h h' =>
    obtain ⟨E, e, h⟩ := h; obtain ⟨E', e', h'⟩ := h'
    obtain ⟨u, h⟩ := eQ_mono (le_sup_left (b := E')) h
    obtain ⟨v, h'⟩ := eQ_mono (le_sup_right (a := E)) h'
    exact ⟨E ⊔ E', inferInstance, u + v, by simp [h, h']⟩
theorem eQ_fin {ι : Type} [Finite ι] (x : ι → Qp p ⊗[ℤ_[p]] B) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    ∃ E' : PadicCoeffField p, E ≤ E' ∧ FiniteDimensional ℚ_[p] E' ∧ ∃ y : ι → _, ∀ i, eQ E' (y i) = x i := by
  choose F hF h using fun i => eQ_ex (x i)
  choose y hy using fun i => eQ_mono ((le_iSup F i).trans (le_sup_right (a := E))) (h i)
  exact ⟨_, le_sup_left, inferInstance, y, hy⟩
end

theorem adm_max {B : Type} [CommRing B] [Algebra ℤ_[p] B] (σ : Γ p → B →ₐ[ℤ_[p]] B)
    (β : ∀ E : PadicCoeffField p, B →ₐ[ℤ_[p]] BmaxInvertT p (OE E)) (hβ : ∀ E g y, β E (σ g y) = σT _ g (β E y))
    {n : ℕ} (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)) [FiniteDimensional ℚ_[p] E]
    (h : Adm σ H (toL ρ)) : ∃ (E' : PadicCoeffField p) (h : E ≤ E') (W : GL (Fin n) (BmaxInvertT p (OE E'))),
      FiniteDimensional ℚ_[p] E' ∧ ∀ g ∈ H, (ρ g).val.map ((bT p _).comp ((rB p _).comp ((aR p _).comp
        (inc h).toRingHom))) * W.val.map (σT _ g) = W.val := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨E', le, fd, y, hy⟩ := eQ_fin (ι := Bool × Fin n × Fin n)
    (fun i => if i.1 then W.val i.2.1 i.2.2 else W⁻¹.val i.2.1 i.2.2) E
  obtain ⟨j, hj⟩ := exists_extend_integers_of_isUnit_p E' ((bT p _).comp ((rB p _).comp (aR p (OE E'))))
    (by simpa using isUnit_p_bmaxPlusWithCoefficients.map (bT p (OE E')))
  let ja : E' →ₐ[ℤ_[p]] BmaxInvertT p (OE E') := ⟨j, fun a => (hj (algebraMap _ _ a)).trans
    (congrArg (fun z => bT p _ (rB p _ z)) (aR_alg a))⟩
  have jσ : ∀ g a, σT _ g (j a) = j a := fun g a => by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (norm_p_lt (p := p))).const_mul ‖(a : Qp p)‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
    have e := hj ⟨a * p ^ n, mul_mem a.2 (pow_mem (natCast_mem _ _) _), by rwa [norm_mul, norm_pow, npQ]⟩
    have e' := congrArg (σT _ g) e
    simp only [RingHom.comp_apply] at e e'
    rw [σT_b, σ_a, ← e, show (⟨_, _⟩ : E') = a * p ^ n from Subtype.ext (by simp)] at e'
    simp only [map_mul, map_pow, map_natCast] at e'
    exact (IsUnit.pow n (by simpa using isUnit_p_bmaxPlusWithCoefficients.map (bT p (OE E')))).mul_right_cancel e'
  obtain ⟨F, hF⟩ : ∃ F : E' ⊗[ℤ_[p]] B →+* BmaxInvertT p (OE E'), ∀ a b, F (a ⊗ₜ b) = j a * β E' b :=
    ⟨(Algebra.TensorProduct.productMap ja (β E')).toRingHom, fun _ _ => rfl⟩
  let U : Matrix (Fin n) (Fin n) _ := fun a b => y (true, a, b)
  let V : Matrix (Fin n) (Fin n) _ := fun a b => y (false, a, b)
  have hU : U.map (eQ E') = W.val := by ext a b; exact hy (true, a, b)
  have hV : V.map (eQ E') = W⁻¹.val := by ext a b; exact hy (false, a, b)
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) (eQ_inj (B := B) E')
  have UV : U * V = 1 := inj (by simp [Matrix.map_mul, hU, hV])
  have h1 : U.map F * V.map F = 1 := by rw [← Matrix.map_mul, UV]; simp
  refine ⟨E', le, ⟨_, _, h1, mul_eq_one_comm.1 h1⟩, fd, fun g hg => ?_⟩
  let s := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] E') (σ g)
  have s1 : ∀ x, eQ E' (s x) = algClosureTensorMap (σ g) (eQ E' x) := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add a b h h' => simp only [map_add, h, h']
  have s2 : ∀ x, F (s x) = σT _ g (F x) := fun x => by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [s, hF, jσ, hβ]
    | add a b h h' => rw [map_add, F.map_add, F.map_add, map_add, h, h']
  have : (ρ g).val.map (fun a => (⟨a, le a.2.1⟩ : E') ⊗ₜ[ℤ_[p]] (1 : B)) * U.map s = U := inj (by
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, s1]
    rw [hU, ← hW g hg, act, ← hU]; congr 1)
  have := congrArg (·.map F) this
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, s2, hF, map_one, mul_one] at this
  refine Eq.trans ?_ this
  congr 2
  exact (funext fun a => (hj (inc le a)).symm)

theorem gl_of {T : Type} [CommRing T] {n : ℕ} {P Q : Matrix (Fin n) (Fin n) T} {u : T} (hu : IsUnit u)
    (h : P * Q = u • 1) : ∃ W : GL (Fin n) T, W.val = P := by
  obtain ⟨v, rfl⟩ := hu
  have : P * (v⁻¹.val • Q) = 1 := by rw [Matrix.mul_smul, h, smul_smul]; simp
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, rfl⟩

theorem crysMax : T.CrysMax p := fun n E H ρ _ hρ => by
  constructor
  · intro h
    obtain ⟨E', le, W, fd, hW⟩ := adm_max σB (fun E => βT (OE E)) (fun _ => βT_σ) E H ρ h.2
    obtain ⟨d, P, hP⟩ := clear fun i : Fin n × Fin n => W.val i.1 i.2
    obtain ⟨e, Q, hQ⟩ := clear fun i : Fin n × Fin n => W⁻¹.val i.1 i.2
    have i0 : Function.Injective (bT p (OE E')) := bT_injective (integers_isCoefficientRing E')
    have inj := Matrix.map_injective (m := Fin n) (n := Fin n) i0
    let P' : Matrix (Fin n) (Fin n) _ := fun a b => P (a, b)
    let Q' : Matrix (Fin n) (Fin n) _ := fun a b => Q (a, b)
    have p1 : P'.map (bT p _) = bT p (OE E') (tB p _) ^ d • W.val := by ext a b; exact hP (a, b)
    have q1 : Q'.map (bT p _) = bT p (OE E') (tB p _) ^ e • W⁻¹.val := by ext a b; exact hQ (a, b)
    refine ⟨E', le, P', Q', d + e, d, fd, inj ?_, fun g hg => inj ?_⟩
    · simp only [Matrix.map_mul, p1, q1, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.mul_inv]
      ext a b; simp [Matrix.one_apply, pow_add, mul_comm, apply_ite (bT p (OE E'))]
    · have : (P'.map (mσ _ g).B).map (bT p _) =
          (bT p (OE E') (zB p _ (chi g)) ^ d * bT p (OE E') (tB p _) ^ d) • W.val.map (σT _ g) := by
        ext a b
        have := congrArg (σT _ g) (hP (a, b))
        rw [σT_b, map_mul, map_pow, σT_b, σ_t, map_mul, mul_pow] at this
        exact this
      simp only [Matrix.map_mul]
      rw [this, Matrix.mul_smul, Matrix.map_map, ← RingHom.coe_comp, hW g hg, mul_smul, ← p1]
      ext a b; simp [zB, chi]
  · rintro ⟨E', le, P, Q, c, d, fd, h1, h2⟩
    obtain ⟨G, a1, ⟨u, hu⟩, a3⟩ := ex_Psi E'
    have az : ∀ a, G (rB p _ (iR p _ (algebraMap _ _ a))) = algebraMap (Qp p) _ (algebraMap _ _ a) :=
      fun a => by rw [← aR_alg, a1]; rfl
    obtain ⟨W, hW⟩ := gl_of (P := (u⁻¹ ^ d).val • P.map G) (Q := Q.map G) (u := (u⁻¹ ^ d * u ^ c).val)
      (Units.isUnit _) (by
        rw [Matrix.smul_mul, ← Matrix.map_mul, h1]
        ext a b; simp [Matrix.one_apply, apply_ite G, hu])
    refine ⟨hρ, W, fun g hg => ?_⟩
    have e1 := congrArg (·.map G) (h2 g hg)
    have e2 : algClosureTensorMap (σB g) u.val = algebraMap (Qp p) _ (algebraMap _ _ (chi g)) * u := by
      rw [hu, ← a3, t_σ, map_mul, az]; rfl
    have e3 : algClosureTensorMap (σB g) (u⁻¹ ^ d).val * algebraMap (Qp p) _ (algebraMap _ _ (chi g)) ^ d = (u⁻¹ ^ d).val := by
      rw [Units.val_pow_eq_pow_val, map_pow, ← mul_pow]
      congr 1
      rw [← Units.mul_left_inj u, mul_assoc, ← e2, ← map_mul]
      simp
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, a3, RingHom.comp_apply, a1] at e1
    rw [act, hW, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, Matrix.map_map]
    refine (congrArg _ e1).trans ?_
    ext a b
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow, az]
    rw [← mul_assoc]; exact congrArg (· * _) e3
end
end PadicHodge.W
end
section

open Ideal
open scoped Classical

namespace PadicHodge.Z
open G W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cosets {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ (ι : Type) (_ : Fintype ι)
    (s : ι → Γ p), (∃ i, s i ∈ U) ∧ ∀ g, ∃ e : ι ≃ ι, ∀ i, ∃ u ∈ U, g * s i = s (e i) * u := by
  have := U.quotient_finite_of_isOpen hU
  refine ⟨Γ p ⧸ U, Fintype.ofFinite _, Quotient.out, ⟨(1 : Γ p), ?_⟩, fun g =>
    ⟨MulAction.toPerm g, fun i => ⟨_, ?_, (mul_inv_cancel_left _ _).symm⟩⟩⟩
  · simpa using U.inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : Γ p) : Γ p ⧸ U)))
  · refine QuotientGroup.eq.1 ?_
    rw [QuotientGroup.out_eq', MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
theorem ex_norm {R : Type} [CommRing R] [IsDomain R] (σ : Γ p → R →+* R)
    (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x)) (h1 : ∀ x, σ 1 x = x) {U : Subgroup (Γ p)}
    (hU : IsOpen (U : Set (Γ p))) {x : R} (h0 : x ≠ 0) (hx : ∀ g ∈ U, σ g x = x) :
    ∃ y, x * y ≠ 0 ∧ ∀ g, σ g (x * y) = x * y := by
  obtain ⟨ι, _, s, ⟨i, hi⟩, h⟩ := cosets hU
  refine ⟨∏ j ∈ Finset.univ.erase i, σ (s j) x, ?_⟩
  rw [show x * _ = ∏ j, σ (s j) x by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hx _ hi]]
  refine ⟨Finset.prod_ne_zero_iff.2 fun j _ e => h0 ?_, fun g => ?_⟩
  · rw [← h1 x, ← inv_mul_cancel (s j), hσ, e, map_zero]
  · obtain ⟨e, he⟩ := h g
    rw [map_prod, ← e.prod_comp fun j => σ (s j) x]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨u, hu, e⟩ := he j
    rw [← hσ, e, hσ, hx u hu]

variable (p) in
abbrev B0 : Type := BmaxPlusWithCoefficients p ℤ_[p]
variable (p) in
abbrev B1 : Type := BmaxInvertT p ℤ_[p]
def eD : BdRPlus p ≃+* BdRPlusWithCoefficients p ℤ_[p] := RingEquiv.ofBijective _ jD_padicInt_bijective
def ιp : B0 p →+* BdRPlus p := eD.symm.toRingHom.comp (io coef_padicInt₂)
theorem jD_iota_eq_io (y : B0 p) : jD p _ (ιp y) = io coef_padicInt₂ y := eD.apply_symm_apply _
theorem ιp_inj : Function.Injective (ιp (p := p)) := eD.symm.injective.comp (bmaxToDeRham_injective coef_padicInt₂)
instance : IsDomain (B0 p) := ιp_inj.isDomain _
theorem ιp_σ (g : Γ p) (y) : ιp ((mσ _ g).B y) = σDp g (ιp y) :=
  jD_padicInt_bijective.1 (by rw [← jσ, jD_iota_eq_io, jD_iota_eq_io]; exact io_naturality _ _ _ _ y)
theorem ιp_i (a : Ainf p) : ιp (rB p _ (iR p _ a)) = aD p a := jD_padicInt_bijective.1 (by rw [jD_iota_eq_io, io_rB_eq_rD, jD_aD_eq_rD_iR])
theorem ιp_z (a : ℤ_[p]) : ιp (zB p _ a) = fD p (algebraMap _ _ a) := (ιp_i _).trans (algClosureToBdRPlus_padicInt a).symm
theorem dvd_ι (k : ℕ) (y : B0 p) : xiBdRPlus p ^ k ∣ ιp y ↔ xiD p ℤ_[p] ^ k ∣ io coef_padicInt₂ y := by
  rw [← map_dvd_iff eD, map_pow, ← jD_iota_eq_io, ← jD_xB_eq_xiD]; rfl
variable (p) in
def tD : BdRPlus p := ιp (tB p _)
theorem associated_tBdRPlus_xi : Associated (tD p) (xiBdRPlus p) := by
  have := (associated_io_tB_xiD (coef_padicInt₂ (p := p))).map eD.symm
  rwa [← jD_xB_eq_xiD, show jD p ℤ_[p] (xiBdRPlus p) = eD (xiBdRPlus p) from rfl, eD.symm_apply_apply] at this
theorem galois_tBdRPlus_eq_cyclotomic_mul (g : Γ p) : σDp g (tD p) = fD p (epsL g) * tD p := by
  rw [tD, ← ιp_σ, σ_t, map_mul, ιp_z, cyclotomicCharacter_val_eq_algebraMap]
theorem tBdRPlus_ne_zero : tD p ≠ 0 := associated_tBdRPlus_xi.ne_zero_iff.2 xB_ne_zero
theorem tBmax_ne_zero : tB p ℤ_[p] ≠ 0 := fun h => tBdRPlus_ne_zero (p := p) (by rw [tD, h, map_zero])
theorem th_t : thD p (tD p) = 0 := (thetaBdR_eq_zero_iff_xi_dvd _).2 associated_tBdRPlus_xi.symm.dvd
theorem t_dvd {x : BdRPlus p} (h : thD p x = 0) : tD p ∣ x := associated_tBdRPlus_xi.dvd.trans ((thetaBdR_eq_zero_iff_xi_dvd _).1 h)
instance : IsDomain (B1 p) := IsLocalization.isDomain_of_le_nonZeroDivisors
  (M := Submonoid.powers (tB p ℤ_[p])) _ (powers_le_nonZeroDivisors_of_noZeroDivisors tBmax_ne_zero)

theorem tate_dvd {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (d N : ℕ) (x : BdRPlus p)
    (h : ∀ g ∈ U, tD p ^ N ∣ σDp g x - fD p (epsL g) ^ d * x) (k : ℕ) (hk : k ≤ N)
    (hd : k ≤ d ∨ tD p ^ (d + 1) ∣ x) : tD p ^ k ∣ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h1 : k = d
    · exact h1 ▸ hd.resolve_left (by omega)
    obtain ⟨y, rfl⟩ := ih (by omega) (hd.imp_left (by omega))
    rw [pow_succ]
    refine mul_dvd_mul_left _ (t_dvd ((tate U hU _).2 (d - k) (by omega) fun g hg => ?_))
    obtain ⟨c, hc⟩ := (pow_dvd_pow _ hk).trans (h g hg)
    have e : fD p (epsL g) ^ k * σDp g y - fD p (epsL g) ^ d * y = tD p * c :=
      mul_left_cancel₀ (pow_ne_zero k tBdRPlus_ne_zero) (by
        rw [map_mul, map_pow, galois_tBdRPlus_eq_cyclotomic_mul] at hc; linear_combination hc)
    have e2 := congrArg (thD p) e
    simp only [map_sub, map_mul, map_pow, thetaBdR_algClosureToBdRPlus, th_t, zero_mul, thetaBdR_galois, sub_eq_zero] at e2
    rw [coe_epsL_zpow_eq_eC_zpow, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)), mul_comm]
    exact_mod_cast e2
theorem th_inv {x : BdRPlus p} (h : ∀ g, tD p ∣ σDp g x - x) : ∃ a : ℚ_[p], tD p ∣ x - qD p a := by
  obtain ⟨a, h1, h2⟩ := (tate ⊤ isOpen_univ (thD p x)).1 fun g _ => by
    obtain ⟨c, hc⟩ := h g
    have := congrArg (thD p) hc
    rwa [map_sub, map_mul, th_t, zero_mul, sub_eq_zero, thetaBdR_galois] at this
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := ℚ_[p]) a).2 fun g => h1 g trivial
  exact ⟨b, t_dvd (by rw [map_sub, h2, ← algClosureToBdRPlus_padic, thetaBdR_algClosureToBdRPlus, sub_eq_zero]; rfl)⟩
theorem D_inv (d : ℕ) {x : BdRPlus p} (h : ∀ g, σDp g x = fD p (epsL g) ^ d * x) :
    ∃ a : ℚ_[p], x = qD p a * tD p ^ d := by
  obtain ⟨y, rfl⟩ := tate_dvd (U := ⊤) isOpen_univ d d x (fun g _ => by simp [h]) d le_rfl (.inl le_rfl)
  have h1 : ∀ g, σDp g y = y := fun g => mul_left_cancel₀
    (pow_ne_zero d (mul_ne_zero ((map_ne_zero (fD p)).2 (epsL g).ne_zero) tBdRPlus_ne_zero)) (by
      have := h g
      rw [map_mul, map_pow, galois_tBdRPlus_eq_cyclotomic_mul] at this; linear_combination this)
  obtain ⟨a, ha⟩ := th_inv (x := y) fun g => by simp [h1]
  refine ⟨a, ?_⟩
  rw [mul_comm, sub_eq_zero.1 (haus_dvd (xiBdRPlus p) (x := y - qD p a) fun N => (associated_tBdRPlus_xi.symm.pow_pow.dvd).trans
    (tate_dvd (U := ⊤) isOpen_univ 0 N _ (fun g _ => by simp [h1, galois_padicToBdRPlus]) N le_rfl
      (.inr (by simpa using ha))))]

def padicToBmaxPlus : ℚ_[p] →+* B0 p := IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := zB p _)
  fun y => isUnit_bmaxPlus_padicInt_of_ne_zero (nonZeroDivisors.ne_zero y.2)
theorem qB_coe_eq_zB (a : ℤ_[p]) : padicToBmaxPlus (a : ℚ_[p]) = zB p _ a := IsLocalization.lift_eq _ a
theorem ιp_q (a : ℚ_[p]) : ιp (padicToBmaxPlus a) = qD p a :=
  RingHom.congr_fun (padic_ringHom_ext_padicInt (f := ιp.comp padicToBmaxPlus) fun a => by rw [RingHom.comp_apply, qB_coe_eq_zB, qD_eq_aD_algebraMap]; exact ιp_i _) a
theorem mor_q (m : Mor p ℤ_[p] ℤ_[p]) (a : ℚ_[p]) : m.B (padicToBmaxPlus a) = padicToBmaxPlus a :=
  RingHom.congr_fun (padic_ringHom_ext_padicInt (f := m.B.comp padicToBmaxPlus) fun a => by
    simp [qB_coe_eq_zB, zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]) a
theorem B_inv (d : ℕ) {x : B0 p} (h : ∀ g, (mσ _ g).B x = zB p _ (chi g) ^ d * x) :
    ∃ a : ℚ_[p], x = padicToBmaxPlus a * tB p _ ^ d := by
  obtain ⟨a, ha⟩ := D_inv d (x := ιp x) fun g => by rw [← ιp_σ, h, map_mul, map_pow, ιp_z, cyclotomicCharacter_val_eq_algebraMap]
  exact ⟨a, ιp_inj (by rw [ha, map_mul, map_pow, ιp_q, tD])⟩

variable (p) in
def mP : Mor p ℤ_[p] ℤ_[p] := ⟨AlgHom.id _ _, piA p, pi_J⟩
def πB : B0 p →+* B0 p := (mP p).B
theorem πB_π (x : B0 p) : πB (πB x) = πB x := Mor.B_comp _ _ _ (fun _ => rfl)
  (fun a => WittVector.ext fun _ => pi0_eq (pi0_spec _).2
    ((congrArg nF (sub_self _)).trans_lt (by simp [tiltNorm_zero]))) x
theorem πB_σ (g : Γ p) (x : B0 p) : πB ((mσ _ g).B x) = (mσ _ g).B (πB x) :=
  (Mor.sq (mσ _ g) (mP p) (mP p) (mσ _ g) (fun _ => rfl)
    fun _ => WittVector.ext fun _ => fl1.pi0_σ g _).2.2.1 x
theorem inertia_fixes_residue_section {g : Γ p} (hg : Deg g 0 0) (x : Fl p) : σF g (pi0 p x) = pi0 p x := by
  refine IsFrobeniusPeriodic.eq (IsFrobeniusPeriodic.σ (pi0_spec x).2 g) (pi0_spec x).2 ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_norm_sub_lt ((pi0 p x).untilt : ℂ_[p]) one_pos
  have h1 : ‖((pi0 p x).untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  rw [untilt_σF]
  change ‖σC g ((pi0 p x).untilt : ℂ_[p]) - _‖ < 1
  generalize ((pi0 p x).untilt : ℂ_[p]) = a at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖b‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max a (-(a - b))).trans (max_le h1 (by rw [norm_neg]; exact hb.le))
    rwa [show a + -(a - b) = b by ring, PadicComplex.norm_extends] at this
  have h3 := hg b h2
  rw [pow_zero, pow_one, pow_one, ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub,
    ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← σC_coe] at h3
  have := U (U ((norm_σC g _).trans_lt hb) h3) ((norm_neg _).trans_lt hb)
  rwa [show σC g (a - b) + (σC g b - b) + -(a - b) = σC g a - a by rw [map_sub]; ring] at this
theorem inertia_fixes_bmax_projection {g : Γ p} (hg : Deg g 0 0) (x : B0 p) : (mσ _ g).B (πB x) = πB x :=
  Mor.B_comp _ _ _ (fun _ => rfl) (fun _ => WittVector.ext fun _ => inertia_fixes_residue_section hg _) x
theorem π_inv {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {x : B0 p}
    (hx : ∀ g ∈ U, (mσ _ g).B x = x) : πB x = x := by
  by_contra h
  obtain ⟨y, h1, h2⟩ := ex_norm (fun g => (mσ _ g).B) σB_mul σB_one hU (sub_ne_zero.2 h)
    fun g hg => by rw [map_sub, ← πB_σ, hx g hg]
  obtain ⟨a, ha⟩ := B_inv 0 (x := (πB x - x) * y) (by simpa using h2)
  have := congrArg πB ha
  rw [map_mul, map_sub, πB_π, sub_self, zero_mul, pow_zero, mul_one, πB, mor_q] at this
  exact h1 (by rw [ha, ← this, zero_mul])

def φT : B1 p →ₐ[ℤ_[p]] B1 p where
  toRingHom := IsLocalization.Away.lift (tB p _) (g := (bT p _).comp (mφ p _).B) (by
    rw [RingHom.comp_apply, t_phi, map_mul]; exact (isUnit_p_bmaxPlusWithCoefficients.map _).mul tT_unit)
  commutes' a := (IsLocalization.Away.lift_eq _ _ _).trans (congrArg (bT p _) (by
    simp [zB, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]))
theorem φT_b (y) : φT (bT p _ y) = bT p _ ((mφ p _).B y) := by
  simp only [φT, AlgHom.coe_mk]
  exact IsLocalization.Away.lift_eq _ _ _
theorem T_ext {R : Type} [CommRing R] {f g : B1 p →+* R} (h : ∀ y, f (bT p _ y) = g (bT p _ y)) (x) :
    f x = g x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (tB p _)) (RingHom.ext h)) x
theorem σT_φ (g : Γ p) (x) : σT _ g (φT x) = φT (σT _ g x) :=
  T_ext (f := (σT _ g).toRingHom.comp φT.toRingHom) (g := φT.toRingHom.comp (σT _ g).toRingHom)
    (fun y => by simp [φT_b, σT_b, σB_φB]) x
theorem σT_mul (g h : Γ p) (x : B1 p) : σT _ (g * h) x = σT _ g (σT _ h x) :=
  T_ext (f := (σT _ (g * h)).toRingHom) (g := (σT _ g).toRingHom.comp (σT _ h).toRingHom)
    (fun y => by simp [σT_b, σB_mul]) x
theorem σT_one (x : B1 p) : σT _ 1 x = x :=
  T_ext (f := (σT _ 1).toRingHom) (g := RingHom.id _) (fun y => by simp [σT_b, σB_one]) x
theorem βT_φ (y) : βT _ (φB y) = φT (p := p) (βT _ y) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (βT _).toRingHom.comp φB.toRingHom)
    (k := φT.toRingHom.comp (βT _).toRingHom) (RingHom.ext fun z => by
      change βT _ (extB _ (cB z)) = φT (βT _ (cB z))
      rw [extendBcris_acrisToBcris, βT_c, βT_c, φT_b, Mor.B_alg, Mor.M_cM _ good_φ]; rfl)) y
theorem T_rep (y : B1 p) : ∃ d b, bT p _ b = bT p _ (tB p _) ^ d * y := by
  obtain ⟨d, b, h⟩ := clear fun _ : Unit => y
  exact ⟨d, b (), h ()⟩
theorem σ_rep {y : B1 p} {d b} (h : bT p _ b = bT p _ (tB p _) ^ d * y) (g : Γ p) :
    bT p _ ((mσ _ g).B b) = bT p _ (zB p _ (chi g)) ^ d * bT p _ (tB p _) ^ d * σT _ g y := by
  rw [← σT_b, h, map_mul, map_pow, σT_b, σ_t, map_mul, mul_pow]
theorem T_unit {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {x : B1 p} (h0 : x ≠ 0)
    (hx : ∀ g ∈ U, σT _ g x = x) : IsUnit x := by
  obtain ⟨y, h1, h2⟩ := ex_norm (fun g => (σT _ g).toRingHom) σT_mul σT_one hU h0 hx
  obtain ⟨d, b, h⟩ := T_rep (x * y)
  obtain ⟨a, rfl⟩ := B_inv d (x := b) fun g => bT_injective coef_padicInt₂ (by
    rw [σ_rep h, show σT _ g _ = _ from h2 g, map_mul, map_pow, h, mul_assoc])
  rw [map_mul, map_pow, mul_comm, (tT_unit.pow d).mul_right_inj] at h
  refine isUnit_of_mul_isUnit_left (h ▸ ((IsUnit.mk0 a ?_).map _).map _)
  rintro rfl
  exact h1 (by simp [← h])
def Fil (y : B1 p) : Prop := ∃ d b, bT p _ b = bT p _ (tB p _) ^ d * y ∧ tD p ^ d ∣ ιp b
theorem Fil.rep {y : B1 p} (hy : Fil y) {d b} (h : bT p _ b = bT p _ (tB p _) ^ d * y) : tD p ^ d ∣ ιp b := by
  obtain ⟨d', b', h', c, hc⟩ := hy
  have := congrArg ιp (bT_injective coef_padicInt₂ (show bT p _ (tB p _ ^ d' * b) = bT p _ (tB p _ ^ d * b') by
    simp only [map_mul, map_pow, h, h']; ring))
  simp only [map_mul, map_pow, hc] at this
  exact ⟨c, mul_left_cancel₀ (pow_ne_zero d' tBdRPlus_ne_zero) (this.trans (by rw [tD]; ring))⟩
theorem Fil.of_inv {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {y : B1 p}
    (hy : ∀ g ∈ U, ∃ c, σT _ g y - y = bT p _ c) : Fil y := by
  obtain ⟨d, b, h⟩ := T_rep y
  refine ⟨d, b, h, tate_dvd hU d d _ (fun g hg => ?_) d le_rfl (.inl le_rfl)⟩
  obtain ⟨c, hc⟩ := hy g hg
  have := congrArg ιp (bT_injective coef_padicInt₂ (show bT p _ ((mσ _ g).B b - zB p _ (chi g) ^ d * b) =
    bT p _ (tB p _ ^ d * (zB p _ (chi g) ^ d * c)) by
      simp only [map_mul, map_pow, map_sub, σ_rep h, h, ← hc]; ring))
  simp only [map_mul, map_pow, map_sub, ιp_σ, ιp_z] at this
  exact ⟨_, this⟩
theorem φ_rep {y : B1 p} {d b} (h : bT p _ b = bT p _ (tB p _) ^ d * y) (m : ℕ) :
    bT p _ (padicToBmaxPlus ((p : ℚ_[p])⁻¹ ^ (d * m)) * (mφ p _).B^[m] b) = bT p _ (tB p _) ^ d * φT^[m] y := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := congrArg φT ih
    have e := congrArg (fun a => bT p _ (padicToBmaxPlus a)) (inv_mul_cancel₀
      (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    simp only [φT_b, map_mul, map_pow, mor_q, t_phi, map_natCast, Function.iterate_succ_apply', mul_add,
      pow_add, mul_one, map_one] at this e ⊢
    rw [mul_right_comm, this, mul_right_comm, ← mul_pow, mul_right_comm, mul_comm (p : B1 p), e, one_mul]
theorem to_plus {y : B1 p} (hy : ∀ m, Fil (φT^[m] y)) : ∃ j w, φT^[j] y = bT p _ w := by
  obtain ⟨d, b, h⟩ := T_rep y
  induction d generalizing y b with
  | zero => exact ⟨0, b, by simpa using h.symm⟩
  | succ d ih =>
    have u : ∀ k, IsUnit (padicToBmaxPlus ((p : ℚ_[p])⁻¹ ^ k)) := fun k => (IsUnit.mk0 _ (pow_ne_zero _ (inv_ne_zero
      (by exact_mod_cast (Fact.out : p.Prime).ne_zero)))).map _
    obtain ⟨b', hb⟩ := fs4 coef_padicInt₂ b fun m => by
      have := (associated_tBdRPlus_xi.symm.dvd.trans (dvd_pow_self _ d.succ_ne_zero)).trans ((hy _).rep (φ_rep h (m + 1)))
      rw [map_mul, ((u _).map _).dvd_mul_left, ← pow_one (xiBdRPlus p), dvd_ι, pow_one] at this
      exact this
    have h1 := φ_rep h 1
    rw [Function.iterate_one, hb, mul_left_comm, map_mul, pow_succ' (bT p _ _), mul_assoc,
      tT_unit.mul_right_inj] at h1
    obtain ⟨j, w, e⟩ := ih (y := φT^[1] y) (fun m => by rw [← Function.iterate_add_apply]; exact hy _) _ h1
    exact ⟨j + 1, w, by rw [Function.iterate_add_apply, e]⟩
theorem σT_φm (g : Γ p) (m : ℕ) (x) : σT _ g (φT^[m] x) = φT^[m] (σT _ g x) :=
  Function.Semiconj.iterate_right (f := σT _ g) (σT_φ g) m x
theorem φm_b (m : ℕ) (y) : φT^[m] (bT p _ y) = bT p _ ((mφ p _).B^[m] y) :=
  (Function.Semiconj.iterate_right (f := bT p _) (fun y => (φT_b y).symm) m y).symm
theorem inv_plus {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {y : B1 p}
    (hy : ∀ g ∈ U, ∃ c, σT _ g y - y = bT p _ c) : ∃ j w, φT^[j] y = bT p _ w :=
  to_plus fun m => Fil.of_inv hU fun g hg => by
    obtain ⟨c, hc⟩ := hy g hg
    exact ⟨_, by rw [σT_φm, ← iterate_map_sub, hc, φm_b]⟩
theorem inertia_fixes_of_open_subgroup_fixes {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {y : B1 p}
    (hy : ∀ g ∈ U, σT _ g y = y) {g : Γ p} (hg : Deg g 0 0) : σT _ g y = y := by
  obtain ⟨j, w, e⟩ := inv_plus (y := y) hU fun g hg => ⟨0, by simp [hy g hg]⟩
  have h1 := π_inv hU (x := w) fun g hg => bT_injective coef_padicInt₂ (by rw [← σT_b, ← e, σT_φm, hy g hg])
  by_contra h
  have := (T_unit (U := U ⊓ U.comap (MulAut.conj g⁻¹).toMonoidHom) (hU.inter (hU.preimage
    (by change Continuous fun x => g⁻¹ * x * g⁻¹⁻¹; fun_prop))) (sub_ne_zero.2 h) fun u hu => by
      rw [map_sub, hy u hu.1, ← σT_mul, show u * g = g * (g⁻¹ * u * g⁻¹⁻¹) by group, σT_mul,
        hy (g⁻¹ * u * g⁻¹⁻¹) hu.2]).map (φT ^ j)
  refine this.ne_zero ?_
  rw [AlgHom.coe_pow, iterate_map_sub, ← σT_φm, e, σT_b, ← h1, inertia_fixes_bmax_projection hg, sub_self]
theorem fs_T {y : B1 p} (h : φT y = y) (hy : Fil y) : ∃ a, y = bT p _ (padicToBmaxPlus a) := by
  obtain ⟨d, b, e, h1⟩ := hy
  obtain ⟨a, c, h2⟩ := fs2 coef_padicInt₂ d b (bT_injective coef_padicInt₂ (by
    rw [← φT_b, e, map_mul, map_pow, φT_b, t_phi, h, map_mul, map_mul, e, mul_pow, mul_assoc, map_pow]))
    ((dvd_ι _ _).1 (associated_tBdRPlus_xi.symm.pow_pow.dvd.trans h1))
  refine ⟨(p : ℚ_[p])⁻¹ ^ c * a, ((isUnit_p_bmaxPlusWithCoefficients.map (bT p _)).pow c).mul_left_cancel
    ((tT_unit.pow d).mul_left_cancel ?_)⟩
  have h3 : (p : B0 p) ^ c * padicToBmaxPlus ((p : ℚ_[p])⁻¹ ^ c * (a : ℚ_[p])) = rB p _ (aR p _ a) := by
    rw [← map_natCast padicToBmaxPlus, ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), one_pow, one_mul, qB_coe_eq_zB, zB,
      RingHom.comp_apply, RingHom.comp_apply, ← aR_alg]
    rfl
  rw [mul_left_comm, ← e, ← map_pow, ← map_mul, h2, ← map_mul, h3, map_mul, map_pow]
end
end PadicHodge.Z
end
section

open Ideal
open scoped Classical Nat

namespace PadicHodge.Z
open G W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem kummerCocycle_mul₅ (g h : Γ p) : kummerCocycle₃ (g * h) = kummerCocycle₃ g * σF g (kummerCocycle₃ h) := mul_right_cancel₀ pFlat_ne_zero₇ (by
  rw [← (galois_pb_eq_kum_mul_and_untilt_kum _).1, σF_mul, (galois_pb_eq_kum_mul_and_untilt_kum h).1, map_mul, (galois_pb_eq_kum_mul_and_untilt_kum g).1]; ring)
theorem logTeichmuller_kummerCocycle_mul (g h : Γ p) : logT (kummerCocycle₃ (g * h)) = logT (kummerCocycle₃ g) + extA (good_σ g) (logT (kummerCocycle₃ h)) := by
  rw [kummerCocycle_mul₅, logTeichmuller_mul (galois_pb_eq_kum_mul_and_untilt_kum g).2 (by rw [untilt_σF, (galois_pb_eq_kum_mul_and_untilt_kum h).2, map_one]),
    galois_logTeichmuller g (galois_pb_eq_kum_mul_and_untilt_kum h).2]
def cK (g : Γ p) : B0 p := mB p _ (cM p _ (logT (kummerCocycle₃ g)))
theorem logKummerCocycle_bmax_mul (g h : Γ p) : cK (g * h) = cK g + (mσ _ g).B (cK h) := by
  rw [cK, cK, cK, logTeichmuller_kummerCocycle_mul, map_add, map_add, Mor.B_alg, Mor.M_cM _ (good_σ g)]; rfl
theorem frobenius_cK_eq_p_mul (g : Γ p) : (mφ p _).B (cK g) = p * cK g := by
  rw [cK, Mor.B_alg, Mor.M_cM _ good_φ]
  exact (congrArg (fun y => mB p _ (cM p _ y)) (frobenius_logTeichmuller (galois_pb_eq_kum_mul_and_untilt_kum g).2)).trans (by simp)

def sL (N : ℕ) (x : BdRPlus p) : BdRPlus p := qD p (N ! : ℚ_[p])⁻¹ * TruncatedLogSeries N x
theorem fac_sL (N : ℕ) (x : BdRPlus p) : N ! * sL N x = TruncatedLogSeries N x := by
  rw [sL, ← mul_assoc, ← map_natCast (qD p), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 N.factorial_ne_zero),
    map_one, one_mul]
theorem nat_unit {n : ℕ} (h : n ≠ 0) : IsUnit (n : BdRPlus p) := by
  simpa using (IsUnit.mk0 (n : ℚ_[p]) (Nat.cast_ne_zero.2 h)).map (qD p)
theorem sL_succ (N : ℕ) (x : BdRPlus p) :
    ((N + 1 : ℕ) : BdRPlus p) * sL (N + 1) x = (N + 1 : ℕ) * sL N x + (-1) ^ N * x ^ (N + 1) :=
  (nat_unit N.factorial_ne_zero).mul_left_cancel (by
    have h1 := fac_sL (N + 1) x
    rw [LS_succ_eq_mul_add, ← fac_sL N x, Nat.factorial_succ] at h1
    push_cast at h1 ⊢
    linear_combination h1)
theorem sL_dvd {x : BdRPlus p} (hx : xiBdRPlus p ∣ x) {N M : ℕ} (h : N ≤ M) : xiBdRPlus p ^ (N + 1) ∣ sL M x - sL N x := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    rw [← sub_add_sub_cancel _ (sL M x)]
    refine dvd_add ((nat_unit M.succ_ne_zero).dvd_mul_left.1 ?_) ih
    rw [mul_sub, sL_succ, add_sub_cancel_left]
    exact ((pow_dvd_pow _ (by omega)).trans (pow_dvd_pow_of_dvd hx _)).mul_left _
theorem log_D {e : Fl p} (h : e.untilt = 1) (N : ℕ) :
    xiBdRPlus p ^ (N + 1) ∣ ιp (mB p _ (cM p _ (logT e))) - sL N (aD p (tm e - 1)) := by
  rw [← map_dvd_iff eD, map_pow, show eD (xiBdRPlus p) = xiD p ℤ_[p] from jD_xB_eq_xiD]
  refine D_sep coef_padicInt₂ _ _ fun m => ?_
  obtain ⟨N₀, h1⟩ := (isLog_iff e _).1 (isLog_logTeichmuller h) (N + 1 + m)
  obtain ⟨s, h2, c, h3⟩ := h1 (N₀ + N) (by omega)
  obtain ⟨r, d, h4⟩ := smD_io_mB_p_pow_mul coef_padicInt₂ (N + 1) m (cM p _ c)
  obtain ⟨d', h5⟩ := sL_dvd (map_dvd (aD p) ((xi_dvd _).2 (theta_teichmuller_sub_one h))) (N.le_add_left N₀)
  have h6 : ιp (mB p _ (cM p _ (cc p s))) = sL (N₀ + N) (aD p (tm e - 1)) :=
    (nat_unit (N₀ + N).factorial_ne_zero).mul_left_cancel (by
      have := congrArg (fun y => ιp (mB p _ (cM p ℤ_[p] (cc p y)))) h2
      simp only [map_mul, map_natCast] at this
      rw [this, fac_sL, ← map_truncatedLogSeries]
      exact (congrArg (fun y => ιp (mB p _ y)) (cM_alg _)).trans (ιp_i _))
  refine ⟨r, d + jD p _ d', ?_⟩
  have h7 := congrArg (fun y => jD p ℤ_[p] (ιp (mB p _ (cM p ℤ_[p] y)))) h3
  have h8 := congrArg (jD p ℤ_[p]) h5
  rw [← jD_iota_eq_io] at h4
  simp only [map_mul, map_pow, map_sub _ (logT e), map_sub (jD p ℤ_[p]), map_sub ιp, map_sub (mB p ℤ_[p]),
    map_natCast, h6, jD_xB_eq_xiD] at h4 h7 h8
  change jD p _ _ = _
  rw [map_sub]
  linear_combination h7 + h4 + h8
variable (p) in
def x0 : BdRPlus p := -(qD p (p : ℚ_[p])⁻¹ * xiBdRPlus p)
theorem p_x0 : p * x0 p = -xiBdRPlus p := by
  rw [x0, mul_neg, ← mul_assoc, ← map_natCast (qD p), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), map_one, one_mul]
theorem x0_dvd : xiBdRPlus p ∣ x0 p := (dvd_mul_left _ _).neg_right
theorem x0_σ (g : Γ p) : σDp g (x0 p) = aD p (tm (kummerCocycle₃ g) - 1) + x0 p + aD p (tm (kummerCocycle₃ g) - 1) * x0 p :=
  G.isUnit_p_bdRPlus.mul_left_cancel (by
    have h1 := congrArg (σDp g) (p_x0 (p := p))
    have h2 := p_x0 (p := p)
    simp only [map_mul, map_natCast, map_neg, galois_ainfToBdRPlus, xiBdRPlus, xi, map_sub, galois_teichmuller_ainf, (galois_pb_eq_kum_mul_and_untilt_kum g).1, map_one] at h1 h2 ⊢
    linear_combination h1 - aD p (tm (kummerCocycle₃ g)) * h2)
theorem ex_ell : ∃ l : BdRPlus p, (∀ N, xiBdRPlus p ^ (N + 1) ∣ l - sL N (x0 p)) ∧ ∀ g, σDp g l = l + ιp (cK g) := by
  obtain ⟨l, hl⟩ := prec_dvd (xiBdRPlus p) (fun N => sL N (x0 p)) fun N =>
    (pow_dvd_pow _ N.le_succ).trans (sL_dvd x0_dvd N.le_succ)
  have h : ∀ N, xiBdRPlus p ^ (N + 1) ∣ l - sL N (x0 p) := fun N => by
    simpa using dvd_add (hl (N + 1)) (sL_dvd x0_dvd N.le_succ)
  refine ⟨l, h, fun g => sub_eq_zero.1 (haus_dvd (xiBdRPlus p) fun N => (pow_dvd_pow _ N.le_succ).trans ?_)⟩
  have : CharZero (BdRPlus p) := (thD p).charZero
  have h1 := (pow_dvd_pow_of_dvd (σDp_xi g) _).trans (map_pow (σDp g) _ _ ▸ map_dvd (σDp g) (h N))
  have h2 := (mem_span_singleton_pow_iff_pow_dvd.1 (LS_add_add_mul_sub_mem_pow (span {xiBdRPlus p}) N (mem_span_singleton.2 (map_dvd (aD p) ((xi_dvd _).2
    (theta_teichmuller_sub_one (galois_pb_eq_kum_mul_and_untilt_kum g).2)))) (mem_span_singleton.2 x0_dvd))).mul_left (qD p (N ! : ℚ_[p])⁻¹)
  rw [map_sub, sL, map_mul, galois_padicToBdRPlus, map_truncatedLogSeries, x0_σ] at h1
  have := dvd_sub (dvd_sub (dvd_add h1 h2) (h N)) (log_D (galois_pb_eq_kum_mul_and_untilt_kum g).2 N)
  convert this using 1
  simp only [sL, cK]; ring

theorem exists_mul_eq_p_pow_pow_sub {r i : ℕ} (h0 : i ≠ 0) (h : i < p ^ r) : ∃ z : ℤ_[p], i * z = p ^ (p ^ r - i) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  have h1 : p ^ v ∣ p ^ r := pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hp.one_lt).1
    ((Nat.le_of_dvd (by omega) ⟨m, e⟩).trans_lt h)).le
  have h2 := (Nat.lt_pow_self (n := v) hp.one_lt).trans_le
    (Nat.le_of_dvd (by omega) (Nat.dvd_sub h1 ⟨m, e⟩))
  obtain ⟨u, hu⟩ : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2
    (PadicInt.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 hm))
  refine ⟨u⁻¹ * p ^ (p ^ r - i - v), ?_⟩
  conv_lhs => rw [e]
  push_cast
  rw [← e, ← hu, mul_assoc, Units.mul_inv_cancel_left, ← pow_add, Nat.add_sub_cancel' h2.le]
theorem sL_int (r k : ℕ) (h : k < p ^ r) : ∃ a, (p : BdRPlus p) ^ p ^ r * sL k (x0 p) = aD p a := by
  induction k with
  | zero => exact ⟨0, by simp [sL, TruncatedLogSeries]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := exists_mul_eq_p_pow_pow_sub k.succ_ne_zero h
    refine ⟨a + algebraMap _ _ z * (-1) ^ k * (-xi p) ^ (k + 1),
      (nat_unit k.succ_ne_zero).mul_left_cancel ?_⟩
    have := congrArg (fun y => aD p (algebraMap _ _ y)) hz
    simp only [map_mul, map_pow, map_natCast, map_add, map_neg, map_one] at this ⊢
    rw [mul_left_comm, sL_succ, ← ha, ← p_x0, mul_add, mul_add, ← mul_assoc _ (_ * _), ← mul_assoc _ (aD p _),
      this, mul_pow]
    nth_rw 2 [show p ^ r = p ^ r - (k + 1) + (k + 1) by omega]
    rw [pow_add]; ring
theorem no_log {M : ℕ} (hM : M ≠ 0) (w : B0 p) : ¬ ∀ g, (mσ _ g).B w + M * cK g = w := fun hw => by
  have hp := (Fact.out : p.Prime)
  obtain ⟨l, l1, l2⟩ := ex_ell (p := p)
  obtain ⟨a, ha⟩ := D_inv 0 (x := ιp w + (M : BdRPlus p) * l) fun g => by
    have := congrArg ιp (hw g)
    simp only [map_add, map_mul, map_natCast, ιp_σ, l2] at this ⊢
    linear_combination this
  obtain ⟨c, z, hz⟩ := exists_p_pow_mul_eq_mB (w - padicToBmaxPlus a)
  obtain ⟨e, m, hm, hK⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero hM (pow_ne_zero (c + 1) hp.ne_zero))
    p hp.ne_one
  obtain ⟨N, hN⟩ : ∃ N, p ^ (e + 1) = N + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (pow_pos hp.pos _)).symm⟩
  obtain ⟨r, d, h1⟩ := (isIota_bmaxToDeRham coef_padicInt₂).2 (N + 1 + 1) _ ⟨z, rfl⟩
  obtain ⟨b, hb⟩ := sL_int (p := p) (e + 1) N (by omega)
  obtain ⟨d', h2⟩ := l1 (N + 1)
  have h3 := sL_succ N (x0 p)
  have h4 : (-1 : BdRPlus p) ^ N * (p * x0 p) ^ (N + 1) = - xiBdRPlus p ^ (N + 1) := by
    rw [p_x0, neg_pow (xiBdRPlus p), ← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨N, by ring⟩]; ring
  have h5 : (M : BdRPlus p) * p ^ (c + 1) = p ^ e * m := by exact_mod_cast congrArg (Nat.cast (R := BdRPlus p)) hK
  have h6 : ((N + 1 : ℕ) : BdRPlus p) = p ^ (e + 1) := by rw [← hN]; simp
  rw [hN] at hb
  rw [h6] at h3
  have h7 : (p : BdRPlus p) ^ (e + 1) * (p ^ (N + 1 + 1) * ιp (mB p _ z) + p ^ e * m * aD p b) =
      xiBdRPlus p ^ (N + 1) * (p ^ e * m - xiBdRPlus p * (p ^ (e + 1) * p ^ (N + 1) * p ^ e * m * d')) := by
    rw [← hz, map_mul, map_pow, map_natCast, map_sub, ιp_q, ← hb, ← h5]
    rw [mul_pow] at h4
    generalize (p : BdRPlus p) = P at *
    generalize (M : BdRPlus p) = M at *
    linear_combination P ^ (e + 1) * P ^ (N + 2) * P ^ c * ha -
      M * P ^ (c + 1) * P ^ (e + 1) * P ^ (N + 1) * h2 - M * P ^ (c + 1) * P ^ (N + 1) * h3 - M * P ^ (c + 1) * h4
      - P ^ (e + 1) * P ^ (N + 1) * xiBdRPlus p ^ (N + 2) * d' * h5
  have h8 := congrArg (jD p ℤ_[p]) h7
  simp only [map_mul, map_pow, map_natCast, map_add, map_sub, jD_iota_eq_io, jD_aD_eq_rD_iR] at h8 h1
  rw [h1] at h8
  generalize jD p ℤ_[p] d' = d' at h8
  obtain ⟨s, hs⟩ := D_int coef_padicInt₂ (k := N + 1) (r := r + (p : AinfWithCoefficients p ℤ_[p]) ^ e * (m : AinfWithCoefficients p ℤ_[p]) * iR p _ b)
    ((PadicHodge.isUnit_p_bdRPlusWithCoefficients.pow (e + 1)).dvd_mul_left.1 ⟨(p : BdRPlusWithCoefficients p ℤ_[p]) ^ e * (m : BdRPlusWithCoefficients p ℤ_[p]) - xiD p _ *
      ((p : BdRPlusWithCoefficients p ℤ_[p]) ^ (e + 1) * (p : BdRPlusWithCoefficients p ℤ_[p]) ^ (N + 1) * (p : BdRPlusWithCoefficients p ℤ_[p]) ^ e * (m : BdRPlusWithCoefficients p ℤ_[p]) * d'
      + (p : BdRPlusWithCoefficients p ℤ_[p]) ^ (e + 1) * d), by
        simp only [map_mul, map_pow, map_natCast, map_add, xiD] at h8 ⊢; linear_combination h8⟩)
  have h9 := congrArg (coeffAinfToBdRPlus p _) hs
  simp only [map_mul, map_pow, map_natCast, map_add] at h9
  have k1 := D_int coef_padicInt₂ (k := 1) (r := (p : AinfWithCoefficients p ℤ_[p]) ^ e * ((p : AinfWithCoefficients p ℤ_[p]) * s - (m : AinfWithCoefficients p ℤ_[p])))
    ⟨-((p : BdRPlusWithCoefficients p ℤ_[p]) ^ (e + 1) * (p : BdRPlusWithCoefficients p ℤ_[p]) ^ (N + 1) * (p : BdRPlusWithCoefficients p ℤ_[p]) ^ e * (m : BdRPlusWithCoefficients p ℤ_[p]) * d'
      + (p : BdRPlusWithCoefficients p ℤ_[p]) ^ (e + 1) * d), sub_eq_zero.1 (Reg.eq_zero_of_pow_mul_eq_zero₃ (b := 1) ⟨deRham_eq_zero_of_xi_mul_eq_zero coef_padicInt₂, by simp⟩ (N + 1) _ (by
    simp only [map_mul, map_pow, map_natCast, map_sub, xiD] at h8 ⊢
    simp only [xR] at h9
    linear_combination h8 - (p : BdRPlusWithCoefficients p ℤ_[p]) ^ (e + 1) * h9))⟩
  obtain ⟨y, hy⟩ := (Rxp coef_padicInt₂).reg_pow e _ (pow_one (xR p ℤ_[p]) ▸ k1)
  obtain ⟨u, hu⟩ : IsUnit (m : AinfWithCoefficients p ℤ_[p]) := by
    simpa using (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      (hp.coprime_iff_not_dvd.2 hm))).map (aR p ℤ_[p])
  have := isAdicComplete_completedAinfIdeal (p := p) (A := ℤ_[p])
  have k2 := unit_one_add (CompletedAinfIdeal p ℤ_[p]) (x := -(u⁻¹.val * m)) (neg_mem (mul_mem_left _ _ (by
    rw [show (m : AinfWithCoefficients p ℤ_[p]) = (p : AinfWithCoefficients p ℤ_[p]) * s - xR p _ * y by rw [← hy]; ring]
    exact sub_mem (mul_mem_right _ _ p_mem_completedAinfIdeal) (mul_mem_right _ _ xR_mem_JR))))
  rw [← hu, Units.inv_mul, add_neg_cancel, isUnit_zero_iff] at k2
  exact zero_ne_one (coeffToCompletedAinf_injective coef_padicInt₂ (by simpa using k2))
theorem eq_zero_of_invariant_of_add_mul_cK_eq_via_kummer {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {b b' : B1 p}
    (h : ∀ g ∈ U, σT _ g b = b) (h' : ∀ g ∈ U, σT _ g b' + b * bT p _ (cK g) = b') : b = 0 := by
  by_contra h0
  obtain ⟨v, rfl⟩ := T_unit hU h0 h
  have h1 : ∀ g ∈ U, σT _ g (v⁻¹.val * b') = v⁻¹.val * b' - bT p _ (cK g) := fun g hg =>
    v.isUnit.mul_left_cancel (by
      rw [mul_sub, Units.mul_inv_cancel_left, ← congrArg (· * _) (h g hg), ← map_mul, Units.mul_inv_cancel_left]
      exact eq_sub_of_add_eq (h' g hg))
  generalize v⁻¹.val * b' = y at h1
  obtain ⟨ι, _, s, ⟨i, -⟩, hs⟩ := cosets hU
  have h2 : ∀ g, σT _ g (∑ i, (σT _ (s i) y + bT p _ (cK (s i)))) - ∑ i, (σT _ (s i) y + bT p _ (cK (s i))) =
      bT p _ (-((Fintype.card ι : B0 p) * cK g)) := fun g => by
    obtain ⟨e, he⟩ := hs g
    rw [map_sum, ← e.sum_comp fun i => σT _ (s i) y + bT p _ (cK (s i)), ← Finset.sum_sub_distrib, map_neg,
      map_mul, map_natCast, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨u, hu, e1⟩ := he j
    have := congrArg (fun x => bT p _ (cK x)) e1
    simp only [logKummerCocycle_bmax_mul, map_add] at this
    rw [map_add, ← σT_mul, e1, σT_mul, h1 u hu, map_sub, σT_b, σT_b]
    linear_combination this
  obtain ⟨j, w, e⟩ := inv_plus (U := ⊤) isOpen_univ fun g _ => ⟨_, h2 g⟩
  have : Nonempty ι := ⟨i⟩
  refine no_log (M := Fintype.card ι * p ^ j)
    (mul_ne_zero Fintype.card_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) w fun g => bT_injective coef_padicInt₂ ?_
  have h3 : ∀ j, (mφ p _).B^[j] (-((Fintype.card ι : B0 p) * cK g)) =
      -((Fintype.card ι : B0 p) * (p : B0 p) ^ j * cK g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [frobenius_cK_eq_p_mul, pow_succ, mul_assoc]
  have := congrArg φT^[j] (h2 g)
  rw [iterate_map_sub, ← σT_φm, e, φm_b, h3, σT_b] at this
  simp only [map_add, map_mul, map_neg, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow] at this ⊢
  linear_combination this
end
end PadicHodge.Z
end
