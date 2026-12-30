import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Triangularization
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkRamifiedWittVectors
variable {p : ℕ} [Fact p.Prime] (E : ℤ[X]) {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
abbrev la (p : ℕ) [Fact p.Prime] (E : ℤ[X]) (R : Type) [CommRing R] : RamifiedWittVector₂ p E R := AdjoinRoot.root _
abbrev te (p : ℕ) [Fact p.Prime] (E : ℤ[X]) {R : Type} [CommRing R] (a : R) : RamifiedWittVector₂ p E R := AdjoinRoot.of _ (WittVector.teichmuller p a)
theorem aeval_ramifiedRoot_eq_zero : aeval (la p E R) E = 0 := by
  have := AdjoinRoot.eval₂_root (E.map (Int.castRingHom (WittVector p R)))
  rw [eval₂_map] at this
  rw [aeval_def, ← this]
  congr 1
def lf {T : Type} [CommRing T] (i : WittVector p R →+* T) (x : T) (h : aeval x E = 0) : RamifiedWittVector₂ p E R →+* T :=
  AdjoinRoot.lift i x (by rw [eval₂_map, ← h, aeval_def]; congr 1; exact RingHom.ext_int _ _)
theorem ramifiedWittLift_root {T : Type} [CommRing T] (i : WittVector p R →+* T) (x : T) (h : aeval x E = 0) : lf E i x h (la p E R) = x := AdjoinRoot.lift_root _
theorem ramifiedWittLift_of {T : Type} [CommRing T] (i : WittVector p R →+* T) (x : T) (h : aeval x E = 0) (w) : lf E i x h (AdjoinRoot.of _ w) = i w := AdjoinRoot.lift_of _
theorem ext' {T : Type} [CommRing T] {F G : RamifiedWittVector₂ p E R →+* T} (h1 : F (la p E R) = G (la p E R)) (h2 : ∀ w, F (AdjoinRoot.of _ w) = G (AdjoinRoot.of _ w)) : F = G :=
  AdjoinRoot.ringHom_ext (RingHom.ext h2) h1
def mp (f : R →+* R') : RamifiedWittVector₂ p E R →+* RamifiedWittVector₂ p E R' := lf E ((AdjoinRoot.of _).comp (WittVector.map f)) _ (aeval_ramifiedRoot_eq_zero E)
theorem ramifiedWittMap_root (f : R →+* R') : mp E f (la p E R) = la p E R' := ramifiedWittLift_root ..
theorem mp_of (f : R →+* R') (w : WittVector p R) : mp E f (AdjoinRoot.of _ w) = AdjoinRoot.of _ (WittVector.map f w) := ramifiedWittLift_of ..
theorem ovr_mp (f : R →+* R') : IsRamifiedWittMapOver f (mp (p := p) E f) := ⟨ramifiedWittMap_root E f, mp_of E f⟩
theorem ramifiedWittMap_teichmuller (f : R →+* R') (a : R) : mp E f (te p E a) = te p E (f a) := by rw [mp_of, WittVector.map_teichmuller]
theorem mp_mp (f : R →+* R') (g : R' →+* R'') (x : RamifiedWittVector₂ p E R) : mp E g (mp E f x) = mp E (g.comp f) x := by
  refine DFunLike.congr_fun (ext' E (F := (mp E g).comp (mp E f)) ?_ fun w => ?_) x
  · rw [RingHom.comp_apply, ramifiedWittMap_root, ramifiedWittMap_root, ramifiedWittMap_root]
  · rw [RingHom.comp_apply, mp_of, mp_of, mp_of]; congr 1
theorem mp_id (x : RamifiedWittVector₂ p E R) : mp E (RingHom.id R) x = x := by
  refine DFunLike.congr_fun (ext' E (G := RingHom.id _) (ramifiedWittMap_root ..) fun w => ?_) x
  rw [mp_of, RingHom.id_apply]; congr 1
def sg (σ : R ≃+* R) : RamifiedWittVector₂ p E R ≃+* RamifiedWittVector₂ p E R := RingEquiv.ofRingHom (mp E σ) (mp E σ.symm)
  (RingHom.ext fun x => by rw [RingHom.comp_apply, mp_mp, RingEquiv.comp_symm]; exact mp_id E x)
  (RingHom.ext fun x => by rw [RingHom.comp_apply, mp_mp, RingEquiv.symm_comp]; exact mp_id E x)
theorem ramifiedWittEquiv_apply (σ : R ≃+* R) (x : RamifiedWittVector₂ p E R) : sg E σ x = mp E σ x := rfl
theorem sg_iterate_eq_mp_pow (σ : R ≃+* R) (i : ℕ) (x : RamifiedWittVector₂ p E R) : (sg E σ)^[i] x = mp E ((σ : R →+* R) ^ i) x := by
  induction i with
  | zero => exact (mp_id E x).symm
  | succ i ih => rw [Function.iterate_succ_apply', ih, ramifiedWittEquiv_apply, mp_mp, pow_succ']; rfl
def up (k : ℕ) (R : Type) [CommRing R] : RamifiedWittVector₂ p E R →+* RamifiedWittVector₂ p (expand ℤ k E) R :=
  lf E (AdjoinRoot.of _) (la p _ R ^ k) (by rw [← expand_aeval]; exact aeval_ramifiedRoot_eq_zero _)
theorem ramifiedExtensionMap_root_eq_pow (k : ℕ) : up E k R (la p E R) = la p _ R ^ k := ramifiedWittLift_root ..
theorem up_of (k : ℕ) (w : WittVector p R) : up E k R (AdjoinRoot.of _ w) = AdjoinRoot.of _ w := ramifiedWittLift_of ..
theorem up_mp (k : ℕ) (f : R →+* R') (x : RamifiedWittVector₂ p E R) : up E k R' (mp E f x) = mp _ f (up E k R x) := by
  refine DFunLike.congr_fun (ext' E (F := (up E k R').comp (mp E f)) (G := (mp _ f).comp (up E k R)) ?_ fun w => ?_) x
  · rw [RingHom.comp_apply, RingHom.comp_apply, ramifiedWittMap_root, ramifiedExtensionMap_root_eq_pow, ramifiedExtensionMap_root_eq_pow, map_pow, ramifiedWittMap_root]
  · rw [RingHom.comp_apply, RingHom.comp_apply, mp_of, up_of, up_of, mp_of]
omit [Fact p.Prime] in
theorem eis_expand (h : Eis p E) {k : ℕ} (hk : 1 ≤ k) : Eis p (expand ℤ k E) := by
  refine ⟨(monic_expand_iff hk).2 h.1, by rw [natDegree_expand]; exact Nat.mul_pos h.2.1 hk, ?_, fun {n} hn => ?_, ?_⟩
  · rw [leadingCoeff_expand hk]; exact h.2.2.leading
  · rw [coeff_expand hk]
    split_ifs with hd
    · rw [natDegree_expand] at hn
      exact h.2.2.mem (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
    · exact zero_mem _
  · rw [coeff_expand hk]; simpa using h.2.2.notMem
theorem em_up (em : RamifiedWittVector₂ p E R →+* PadicAlgCl p) (h : ∀ x, ‖em x‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ em' : RamifiedWittVector₂ p (expand ℤ k E) R →+* PadicAlgCl p, (∀ x, ‖em' x‖ ≤ 1) ∧ ∀ x, em' (up E k R x) = em x := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (em (la p E R)) hk
  have h0 : aeval μ (expand ℤ k E) = 0 := by
    rw [expand_aeval, hμ]
    have := aeval_algHom_apply em.toIntAlgHom (la p E R) E
    rw [aeval_ramifiedRoot_eq_zero, map_zero] at this
    exact this
  have h1 : ‖μ‖ ≤ 1 := by
    have := h (la p E R)
    rwa [← hμ, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (by omega)] at this
  refine ⟨lf _ (em.comp (AdjoinRoot.of _)) μ h0, fun x => ?_, fun x => ?_⟩
  · induction x using AdjoinRoot.induction_on with
    | ih g =>
      refine (congrArg norm (AdjoinRoot.lift_mk _ g)).trans_le ?_
      induction g using Polynomial.induction_on' with
      | add a b ha hb => rw [eval₂_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      | monomial n a =>
        rw [eval₂_monomial, norm_mul, norm_pow]
        exact mul_le_one₀ (h _) (by positivity) (pow_le_one₀ (norm_nonneg _) h1)
  · refine DFunLike.congr_fun (ext' E (F := (lf _ (em.comp (AdjoinRoot.of _)) μ h0).comp (up E k R)) ?_ fun w => ?_) x
    · rw [RingHom.comp_apply, ramifiedExtensionMap_root_eq_pow, map_pow, ← hμ]; exact congrArg (· ^ k) (ramifiedWittLift_root ..)
    · rw [RingHom.comp_apply, up_of]; exact ramifiedWittLift_of ..
structure Dg (p : ℕ) [Fact p.Prime] (E : ℤ[X]) (R : Type) [CommRing R] : Prop where
  dom : IsDomain (RamifiedWittVector₂ p E R)
  ne : la p E R ≠ 0
  isAdicComplete₃ : IsAdicComplete (Ideal.span {la p E R}) (RamifiedWittVector₂ p E R)
  dvd : (p : RamifiedWittVector₂ p E R) ∣ la p E R ^ E.natDegree
  dig : ∀ x, ∃ a y, x = te p E a + la p E R * y
  inj : ∀ a b, la p E R ∣ te p E a - te p E b → a = b
theorem dg (h1 : D1) (hE : Eis p E) (R : Type) [CommRing R] [IsDomain R] [CharP R p] (h : Function.Bijective fun x : R => x ^ p) : Dg p E R := by
  have : PerfectRing R p := ⟨h⟩
  obtain ⟨-, a, b, c, d, red, e, f⟩ := h1 p E hE R
  have g : ∀ x, la p E R ∣ x ↔ red x = 0 := fun x => by rw [← Ideal.mem_span_singleton, ← f, RingHom.mem_ker]
  refine ⟨a, b, c, d.symm.dvd, fun x => ?_, fun a b h => ?_⟩
  · obtain ⟨y, hy⟩ := (g (x - te p E (red x))).2 (by rw [map_sub, e, sub_self])
    exact ⟨red x, y, by rw [← hy]; ring⟩
  · rwa [g, map_sub, e, e, sub_eq_zero] at h
variable {E}
theorem ramifiedTeichmuller_zero₂ : te p E (0 : R) = 0 := by rw [te, WittVector.teichmuller_zero, map_zero]
theorem Dg.desc (h : Dg p E R) (h' : Dg p E R') (f : R →+* R') (hf : Function.Injective f) (x : RamifiedWittVector₂ p E R)
    (hx : mp E f (la p E R) ∣ mp E f x) : la p E R ∣ x := by
  obtain ⟨a, y, rfl⟩ := h.dig x
  rw [map_add, map_mul, ramifiedWittMap_root, ramifiedWittMap_teichmuller, dvd_add_left (Dvd.intro _ rfl)] at hx
  have := h'.inj (f a) 0 (by rwa [ramifiedTeichmuller_zero₂, sub_zero])
  rw [hf (this.trans f.map_zero.symm), ramifiedTeichmuller_zero₂, zero_add]
  exact Dvd.intro _ rfl
theorem Dg.unit (h : Dg p E R) {a : R} (ha : IsUnit a) (y) : IsUnit (te p E a + la p E R * y) := by
  have := h.isAdicComplete₃
  exact isUnit_of_dvd_sub_of_isAdicComplete (la p E R) ((ha.map (WittVector.teichmuller p)).map (AdjoinRoot.of _)) (by simp)
theorem Dg.nu [Nontrivial R] (h : Dg p E R) : ¬ IsUnit (la p E R) := fun hu => one_ne_zero (h.inj 1 0 hu.dvd)
theorem Dg.exists_finset_approx_mod_pow (h : Dg p E R) (N : ℕ) : ∀ x : RamifiedWittVector₂ p E R, ∃ T : Finset R, ∀ (A : Type) [CommRing A] (f : A →+* R),
    (∀ a ∈ T, ∃ b, f b = a) → ∃ y, la p E R ^ N ∣ mp E f y - x := by
  induction N with
  | zero => exact fun x => ⟨∅, fun _ _ _ _ => ⟨0, by simp⟩⟩
  | succ N ih =>
    intro x
    obtain ⟨a, y, rfl⟩ := h.dig x
    obtain ⟨T, hT⟩ := ih y
    refine ⟨insert a T, fun A _ f hf => ?_⟩
    obtain ⟨b, rfl⟩ := hf a (by simp)
    obtain ⟨z, hz⟩ := hT A f fun a ha => hf a (by simp [ha])
    refine ⟨te p E b + la p E A * z, ?_⟩
    rw [map_add, map_mul, ramifiedWittMap_root, ramifiedWittMap_teichmuller, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hz
theorem Dg.irreducible_and_complete_discreteValuationRing (h : Dg p E R) (hR : IsField R) : Irreducible (la p E R) ∧ ∀ [IsDomain (RamifiedWittVector₂ p E R)], ∃ _ : IsDiscreteValuationRing (RamifiedWittVector₂ p E R),
    IsAdicComplete (IsLocalRing.maximalIdeal (RamifiedWittVector₂ p E R)) (RamifiedWittVector₂ p E R) := by
  have := hR.nontrivial
  have := h.dom
  have := h.isAdicComplete₃
  have hu : ∀ x, ¬ la p E R ∣ x → IsUnit x := fun x hx => by
    obtain ⟨a, y, rfl⟩ := h.dig x
    have ha : a ≠ 0 := fun e => hx (by rw [e, ramifiedTeichmuller_zero₂, zero_add]; exact Dvd.intro _ rfl)
    obtain ⟨b, hb⟩ := hR.mul_inv_cancel ha
    exact h.unit (IsUnit.of_mul_eq_one _ hb) y
  have hi : Irreducible (la p E R) := Prime.irreducible ⟨h.ne, h.nu, fun a b hab => by
    by_contra hc
    rw [not_or] at hc
    exact h.nu (isUnit_of_dvd_unit hab ((hu a hc.1).mul (hu b hc.2)))⟩
  refine ⟨hi, fun [_] => ?_⟩
  have : IsDiscreteValuationRing (RamifiedWittVector₂ p E R) := IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨_, hi, fun {x} hx => by
    by_contra hc
    refine hx (eq_zero_of_forall_pow_dvd_of_isAdicComplete (la p E R) x fun c => ?_)
    induction c with
    | zero => simp
    | succ c ih =>
      obtain ⟨y, rfl⟩ := ih
      rw [pow_succ]
      refine mul_dvd_mul_left _ ?_
      by_contra hy
      exact hc ⟨c, (hu y hy).unit, rfl⟩⟩
  exact ⟨this, by rw [hi.maximalIdeal_eq]; exact h.isAdicComplete₃⟩
end PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkRamifiedWittVectors
