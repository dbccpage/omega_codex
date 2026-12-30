import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Coordinates
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains
open Matrix Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  (X : Side p K) {S : Set (Pl K)} [Algebra (ZMod p) R]
namespace RankOneCoordinates
open Wang
attribute [local irreducible] Side.wt
set_option maxHeartbeats 500000

section
variable {M ι : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] {κ : ι → Module.End R M} {e : ι → ℤ}

omit [DifferentialGrading M] in
theorem word_eq (ξ : List ι) (x) : (ξ.map κ).prod x = ξ.foldr (κ · ·) x := by induction ξ <;> simp [*]

omit [DifferentialGrading M] in
theorem comp_eq {N P : Type} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : N →ₗ[R] P) (g : M →ₗ[R] N) (x) : (f ∘ₗ g) x = f (g x) := by
  rw [LinearMap.comp_apply]

theorem isHom_word (h : ∀ a, IsHom (-e a) (κ a)) : ∀ ξ : List ι, IsHom (-(ξ.map e).sum) (ξ.map κ).prod
  | [] => .id
  | a :: ξ => ((h a).comp (isHom_word h ξ)).cast (by simp)

theorem word_comm (h : ∀ a, IsHom (-e a) (κ a)) {Z : M → M} (k : ∀ a, Htpy R (-e a) (Z ∘ κ a) (κ a ∘ Z)) {x} (c : d x = 0) :
    ∀ ξ : List ι, ∃ y, (ξ.map κ).prod (Z x) = Z ((ξ.map κ).prod x) + d y
  | [] => ⟨0, by simp⟩
  | a :: ξ => by
    obtain ⟨y, hy⟩ := word_comm h k c ξ
    obtain ⟨z, hz : κ a _ = _⟩ := (k a).symm.cycle (x := (ξ.map κ).prod x) (by rw [(isHom_word h ξ).comm, c, map_zero])
    exact ⟨z + κ a y, by simp [hy, hz, (h a).comm, add_assoc]⟩
end

variable (lev : IsLev p S)
include lev

section
variable {τ : Chr q K} (hτ : IsRetr p S τ) {u : Fin (rk S) → Kˣ} {t : Fin (rk S) → Kˣ →* Multiplicative (ZMod p)}
  (du : IsDual (S.unit K ⊓ (onK S τ).ker) u t) {ω ω' : Fix R q (X.one S (univ R τ)).Ch}

variable (t) in
def top : (X.one S (univ R τ)).Ch →ₗ[R] Pic X S → R := eval R X S (cl fr t (.finRange _)) ∘ₗ red R X S τ

include hτ
theorem top_tr (g c) (x : (X.one S (univ R τ)).Ch) : top X t (tr X S _ g x) c = top X t x (g • c) := by
  have ok := ok_univ_of_isLocallyConstant R lev hτ.smooth
  have : ∀ x, red R X S τ (tr X S _ g x) = tr X S 1 g (red R X S τ x) :=
    gen_ind X ok (by simp [red_smul, tr_gen X ok, tr_gen X (admissible_trivialCharacter R lev), red_gen X lev hτ]) (by simp +contextual)
  simp only [top, LinearMap.comp_apply, this, cl_tr X lev]

theorem exact_above : ∀ m > (rk S : ℤ), ExactAt (X.one S (univ R τ)).Ch m := fun _ h =>
  let ⟨_, _, du⟩ := exists_dual lev.finite hτ; (coords R X lev hτ du).exact (by simpa using h)

theorem exists_fix {x : (X.one S (univ R τ)).Ch} (m : x ∈ DifferentialGrading.X (rk S)) (c : d x = 0) : ∃ ω : Fix R q _, ω ∈ DifferentialGrading.X (rk S) ∧ d ω = 0 ∧ ω 0 = x :=
  let ⟨_, _, du⟩ := exists_dual lev.finite hτ
  Fix.top_surj (isDifferentialGraded_one X) (isCyc R hτ) (exact_above X lev hτ) m c ((coords R X lev hτ du).inj _ (by simp [c]) (by simp [red_smul, (isCyc R hτ).aug_per]))

include du
theorem top_d (x : (X.one S (univ R τ)).Ch) : top X t (d x) = 0 := (coords R X lev hτ du).co_d _ x
theorem top_inj (x : (X.one S (univ R τ)).Ch) (m : x ∈ DifferentialGrading.X (rk S)) : d x = 0 → top X t x = 0 → ∃ y, d y = x :=
  (coords R X lev hτ du).inj_top (by simpa using m)
theorem top_surj (f : Pic X S → R) : ∃ x : (X.one S (univ R τ)).Ch, x ∈ DifferentialGrading.X (rk S) ∧ d x = 0 ∧ top X t x = f :=
  ((coords R X lev hτ du).surj_deg _ fun _ => f).imp fun _ h => ⟨h.1, h.2.1, h.2.2 _ (.refl _) (by simp)⟩

theorem fix_eq (m : ω ∈ DifferentialGrading.X (rk S)) (c : d ω = 0) (m' : ω' ∈ DifferentialGrading.X (rk S)) (c' : d ω' = 0) (a : R) :
    (∃ y, ω' = a • ω + d y) ↔ top X t (ω' 0) = a • top X t (ω 0) := by
  have m₁ := sub_mem m' (Fix.smul_mem (isDifferentialGraded_one X) a m)
  have c₁ : d (ω' - a • ω) = 0 := by rw [map_sub, Fix.d_smul (isDifferentialGraded_one X), c, c', smul_zero, sub_zero]
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  simp only [← sub_eq_iff_eq_add']
  change _ ↔ top X t ((ω' - a • ω) 0) = 0
  generalize ω' - a • ω = z at m₁ c₁
  exact ⟨fun ⟨y, e⟩ => by rw [e, Fix.d_zero, top_d X lev hτ du], fun e => (Fix.top_inj (isDifferentialGraded_one X) (isCyc R hτ) (exact_above X lev hτ) m₁ c₁
    (top_inj X lev hτ du _ (by simpa using Fix.mem_iff.1 m₁ 0) (by rw [← Fix.d_zero, c₁]; rfl) e)).imp fun _ => Eq.symm⟩

theorem isInv_iff (m : ω ∈ DifferentialGrading.X (rk S)) (c : d ω = 0) : IsInv X S τ ω ↔ ∃ a : R, top X t (ω 0) = fun _ => a := by
  have k (g) : (∃ y, Fix.map (tr X S _ g) ω = ω + d y) ↔ ∀ c, top X t (ω 0) (g • c) = top X t (ω 0) c := by
    have h := Fix.isHom_map (isHom_tr X (ok_univ_of_isLocallyConstant R lev hτ.smooth) g)
    have := fix_eq X lev hτ du m c (ω' := Fix.map (tr X S _ g) ω) (by simpa using h.deg m) (by rw [h.comm, c, map_zero]) 1
    simp only [one_smul, ← top_tr X lev hτ] at this ⊢
    exact this.trans funext_iff
  exact ⟨fun h => ⟨top X t (ω 0) (1 : GA K 1), funext (QuotientGroup.forall_mk.2 fun g =>
    (congrArg (fun g : GA K 1 => top X t (ω 0) g) (mul_one g).symm).trans ((k g).1 (h.inv g) (1 : GA K 1)))⟩,
    fun ⟨a, e⟩ => ⟨m, c, fun g => (k g).2 (by simp [e])⟩⟩

theorem isTop_iff (m : ω ∈ DifferentialGrading.X (rk S)) (c : d ω = 0) : IsTop X S τ ω ↔ ∃ a : Rˣ, top X t (ω 0) = fun _ => a.val := by
  refine ⟨fun h => ?_, fun ⟨a, e⟩ => ⟨(isInv_iff X lev hτ du m c).2 ⟨a, e⟩, fun ω' h => ?_⟩⟩
  · obtain ⟨a, e⟩ := (isInv_iff X lev hτ du m c).1 h.1
    obtain ⟨x, mx, cx, e'⟩ := top_surj X lev hτ du fun _ => (1 : R)
    obtain ⟨ω', m', c', rfl⟩ := exists_fix X lev hτ mx cx
    obtain ⟨b, hb⟩ := h.gen ω' ((isInv_iff X lev hτ du m' c').2 ⟨1, e'⟩)
    rw [fix_eq X lev hτ du m c m' c', e, e'] at hb
    exact ⟨(Units.mkOfMulEqOne b a (congrFun hb 1).symm)⁻¹, e⟩
  · obtain ⟨b, e'⟩ := (isInv_iff X lev hτ du h.deg h.cycle).1 h
    exact ⟨b * a⁻¹.val, (fix_eq X lev hτ du m c h.deg h.cycle _).2 (by ext; simp [e, e'])⟩
end

variable {u : Fin (rk S + 1) → Kˣ} {σ : Fin (rk S + 1)} {τ : Fin (rk S + 1) → Chr q K} {ψ : Fin (rk S + 1) → Chr p K} (hτ : IsBasis S u σ τ ψ)

def reductionModP₂ : ZMod q →+* ZMod p := ZMod.castHom (by obtain ⟨e, rfl⟩ := hτ.pow; exact dvd_pow_self _ e.succ_ne_zero) _
def chars (a : Fin (rk S)) : Kˣ →* Multiplicative (ZMod p) := (reductionModP₂ hτ).toAddMonoidHom.toMultiplicative.comp (onK S (τ (σ.succAbove a)))

include hτ
omit lev in
theorem retr : IsRetr p S (τ σ) := ⟨hτ.pow, hτ.smooth σ, u σ, hτ.root, by simp [hτ.dual]⟩

theorem dual : IsDual (S.unit K ⊓ (onK S (τ σ)).ker) (u ∘ σ.succAbove) (chars hτ) :=
  isDual lev.finite (retr hτ) (fun _ => ⟨sUnit_princ.1 (hτ.unit _), by simp [onK, hτ.dual]⟩) (by simp [chars, onK, hτ.dual])

theorem card_pic : ¬ p ∣ Nat.card (Pic X S) := fun c => by
  have := finite_pic X S
  obtain ⟨m, hm, k⟩ := hτ.pic
  obtain ⟨x, hx⟩ := QuotientGroup.exists_mk.1 (exists_prime_orderOf_dvd_card' p c)
  obtain ⟨a, ha⟩ := k (X.cls x)
  refine hm (hx.symm.dvd.trans (orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (x ^ m)).2 ?_)))
  refine (mul_mem_cancel_right (Subgroup.mem_sup_right (MonoidHom.mem_range.2 ⟨GeneralLinearGroup.scalar (Fin 1) a, rfl⟩))).1 (Subgroup.mem_sup_left ?_)
  rwa [mem_latOne X lev, map_mul, map_pow, X.cls_emb, det_scalar]

section
variable {cap : CyclicPatchedModules.Cap (rk S) → Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch} (hc : ∀ i, IsCap X S 1 (τ (i.getD σ)) (if i = none then 2 else 1) (cap i))
  (κ : X.KroneckerData R) {la : (Af K)ˣ → R}

omit hτ in
theorem isStdZ_kernel_of_isClassFn (c : IsClassFn S la) : X.IsStdZ S (kernel κ 1 1) la := Side.isStdZ lev (admissible_trivialCharacter R lev).nil (isKernel κ 1 1) c
omit hτ in
theorem isHom_zeta (c : IsClassFn S la) (χ) : IsHom 0 (X.zeta S (kernel κ 1 1) la (X.one S χ)) :=
  (isStdZ_kernel_of_isClassFn X lev κ c).isHom (.sys _ _ fun _ _ _ _ => trivial)

attribute [local irreducible] Side.zeta kernel Sys.desc Cx.change zetaOne massAt mass

include hc
theorem isHom_caps (i) : IsHom (-CyclicPatchedModules.capDeg i) (cap i) :=
  (isHom_cap X (admissible_trivialCharacter R lev) (isCyc R (retr hτ)) (hτ.smooth _) (hc i)).cast (by simp [CyclicPatchedModules.capDeg])

theorem zeta_word (c : IsClassFn S la) {x} (cy : d x = 0) (ξ : List _) :
    ∃ y, (ξ.map cap).prod (X.zeta S (kernel κ 1 1) la _ x) = X.zeta S (kernel κ 1 1) la _ ((ξ.map cap).prod x) + d y :=
  word_comm (isHom_caps X lev hτ hc) (fun i => (zeta_cap X (admissible_trivialCharacter R lev) κ c char hτ.pow (hτ.smooth _) (hc i)).cast (by simp [CyclicPatchedModules.capDeg])) cy ξ

theorem exists_word (η) : ∃ (e : R) (ξ : _), CyclicPatchedModules.deg ξ = η.length ∧
    ∀ x c, d x = 0 → eval R X S (cl fr (chars hτ) η) x c = e * massAt R X S c ((ξ.map cap).prod x) := by
  have ok := admissible_trivialCharacter R lev
  have i : ∀ x, chg X S 1 (.id R) 1 x = x := gen_ind X ok (fun _ _ _ => by rw [map_smul, chg_gen X ok fun _ => rfl]) (by simp +contextual)
  have C : Caps (fun η => eval R X S (cl fr (chars hτ) η)) fun a => cap (some (σ.succAbove a)) :=
    ⟨fun a => isHom_caps X lev hτ hc (some _), fun _ => map_zero _, fun a η x c => by
      simpa only [i] using cl_cap X lev ok (isCyc R (retr hτ)) (.id R) (fun _ => rfl) (hτ.smooth (σ.succAbove a)) (reductionModP₂ hτ) (t := chars hτ) (a := a)
        (fun _ => rfl) (hc (some (σ.succAbove a))) η x c⟩
  obtain ⟨e, he⟩ := C.word η.reverse []
  rw [List.reverse_reverse, List.append_nil] at he
  refine ⟨((-1) ^ e : ℤ), η.reverse.map fun a => some (σ.succAbove a), by simp [CyclicPatchedModules.deg, Function.comp_def, CyclicPatchedModules.capDeg], fun x c cy => ?_⟩
  rw [he x cy, Pi.smul_apply, cl_mass X lev, word_eq, List.foldr_map, zsmul_eq_mul]

omit hτ hc in
theorem massAt_d (c x) : massAt R X S c (d x) = 0 := by rw [← cl_mass X lev (t := fun _ : Unit => 1), cl_d X lev]; rfl

theorem zeta_polar (po : IsPolar p S la) :
    ∃ (e : List (CyclicPatchedModules.Cap (rk S)) → (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch) (F : Module.End R _), (∀ η, e η ∈ DifferentialGrading.X (CyclicPatchedModules.deg η) ∧ d (e η) = 0) ∧
      Htpy R 0 (X.zeta S (kernel κ 1 1) la (X.one S 1)) F ∧
      ∀ (W : Finset _) i, (∀ η, CyclicPatchedModules.deg η = i → η ∈ W) → ∀ x ∈ DifferentialGrading.X i, F x = ∑ η ∈ W, mass R X S ((η.map cap).prod x) • e η := by
  have ok := admissible_trivialCharacter R lev
  have := projective X ok
  have h := isRed_red R X lev (retr hτ)
  have cy := isCyc R (retr hτ)
  have C := coords R X lev (retr hτ) (dual lev hτ)
  have hw (ξ) : IsHom (-CyclicPatchedModules.deg ξ) (ξ.map cap).prod := isHom_word (isHom_caps X lev hτ hc) ξ
  have bock {k κ} (b : IsCap (R := R) X S 1 (τ σ) k κ) : IsIteratedBockstein R q (red R X S (τ σ)) k κ := by
    obtain ⟨χ, e, b⟩ := b
    obtain rfl : χ = univ R (τ σ) := MonoidHom.ext fun x => Units.ext (e x)
    exact b
  have rs (i x) : red R X S (τ σ) (per R q i • x) = 0 := by rw [red_smul, cy.aug_per, zero_smul]
  have (k : ℕ) : ∃ ξ, CyclicPatchedModules.deg ξ = k ∧ ∀ i x, IsElementZigzag R q i x → ∃ y, (ξ.map cap).prod (red R X S (τ σ) (x 0)) = red R X S (τ σ) (x k) + d y := by
    induction k using Nat.twoStepInduction with
    | zero => exact ⟨[], rfl, fun _ _ _ => ⟨0, by simp⟩⟩
    | one => exact ⟨[some σ], rfl, fun _ _ z => h.bockstein_eq_of_zigzag cy (bock (hc (some σ))) z.mem z.eq⟩
    | more k ih _ =>
      obtain ⟨ξ, l, ih⟩ := ih
      refine ⟨ξ ++ [none], by simpa [CyclicPatchedModules.deg, CyclicPatchedModules.capDeg] using l, fun i x z => ?_⟩
      obtain ⟨y, hy⟩ := h.bockstein_eq_of_zigzag cy (bock (hc none)) z.mem z.eq
      obtain ⟨y', hy'⟩ := ih (i - 2) (fun j => x (j + 2)) ⟨fun j => by convert z.mem (j + 2) using 2; omega, fun j => by
        rw [z.eq, (Int.negOnePow_eq_iff i (i - 2)).2 (by simp), show per R q (j + 2) = per R q j by simp [per, Nat.even_add]]⟩
      rw [zero_add] at hy'
      exact ⟨y' + (ξ.map cap).prod y, by simp [hy, hy', (hw ξ).comm, add_assoc]⟩
  choose β βd hβ using this
  replace hβ {i x} (z : IsElementZigzag R q i x) (k η) : eval R X S (cl fr (chars hτ) η) (((β k).map cap).prod (red R X S (τ σ) (x 0))) =
      eval R X S (cl fr (chars hτ) η) (red R X S (τ σ) (x k)) := by obtain ⟨y, e⟩ := hβ k i x z; rw [e, map_add, cl_d X lev, add_zero]
  have fa := factor (isDifferentialGraded_one X) (isHom_zeta X lev κ po.cls 1) (fun η : List (CyclicPatchedModules.Cap (rk S)) => mass R X S ∘ₗ (η.map cap).prod) CyclicPatchedModules.deg
  simp only [comp_eq] at fa
  refine fa (fun η x => ?_) (fun η i x m ne => ?_) fun i => ?_
  · rw [← (hw η).comm, mass_d X ok]
  · exact mass_deg X ok (i := i + -CyclicPatchedModules.deg η) (by omega) ((hw η).deg m)
  have := finite_pic X S
  have : Fintype {η : List _ // η.Sublist (.finRange (rk S)) ∧ η.length ≤ i} := .subtype {η ∈ (List.finRange (rk S)).sublists.toFinset | η.length ≤ i} (by simp)
  refine ⟨{η : List _ // η.Sublist (.finRange (rk S)) ∧ η.length ≤ i} × Pic X S, .ofFinite _,
    fun j => LinearMap.proj (φ := fun _ => R) j.2 ∘ₗ eval R X S (cl fr (chars hτ) j.1) ∘ₗ ((β (i - j.1.1.length).toNat).map cap).prod, ?_⟩
  simp only [comp_eq, LinearMap.proj_apply]
  refine ⟨fun j x => by rw [← (hw _).comm, cl_d X lev]; rfl, fun x m c z => ?_, fun w => ?_, fun j => ?_⟩
  · rcases lt_or_ge i 0 with l | l
    · exact ⟨0, .symm (by simpa [h.down.neg i l] using m)⟩
    obtain ⟨x, hx, rfl⟩ : ∃ y, IsElementZigzag R q i y ∧ red R X S (τ σ) (y 0) = x := by
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le l
      obtain ⟨s, dg, s0, -, hs⟩ := bock (hc none)
      exact ⟨(s · x), ⟨fun k => dg k m, fun k => by rw [Int.coe_negOnePow_natCast, ← hs k i x m, c, map_zero, sub_zero]⟩, congrFun s0 x⟩
    obtain ⟨w, w', e⟩ := C.zigzag_eq_d_add_per_smul_of_co_eq_zero h.up cy (by simp [rs]) hx (fun k η s l => funext fun c => by
      have := z (⟨η, s, by omega⟩, c)
      rwa [hβ hx, show (i - η.length).toNat = k by omega] at this) 0
    exact ⟨red R X S (τ σ) w, by rw [e, map_add, rs, add_zero, h.hom.comm]⟩
  · obtain ⟨x, hx, e⟩ := C.exists_isElementZigzag_co_eq h.up cy (by simp [rs]) i fun _ η c => if h : _ then w (⟨η, h⟩, c) else 0
    refine ⟨red R X S (τ σ) (x 0), by simpa using h.hom.deg (hx.mem 0), by rw [h.hom.comm, hx.eq, map_zsmul, rs, smul_zero], fun j => ?_⟩
    rw [hβ hx]
    exact (congrFun (e _ j.1 j.1.2.1 (by have := j.1.2.2; omega)) j.2).trans (dif_pos j.1.2)
  · obtain ⟨a, ha⟩ := massAt_zeta X ok κ char hτ.pic po
    obtain ⟨e, ξ, l, he⟩ := exists_word X lev hτ hc j.1
    refine ⟨e * a, ξ ++ β (i - j.1.1.length).toNat, ?_, fun x c => ?_⟩
    · rw [CyclicPatchedModules.deg, List.map_append, List.sum_append, ← CyclicPatchedModules.deg, ← CyclicPatchedModules.deg, l, βd]; have := j.1.2.2; omega
    obtain ⟨y, hy⟩ := zeta_word X lev hτ hc κ po.cls c (ξ ++ β (i - j.1.1.length).toNat)
    rw [he _ _ (by rw [(hw _).comm, (isHom_zeta X lev κ po.cls 1).comm, c, map_zero, map_zero]), ← Module.End.mul_apply (ξ.map cap).prod,
      ← List.prod_append, ← List.map_append, hy, map_add, massAt_d X lev, ha]
    ring
end

variable (κ : X.KroneckerData (Cyc R q)) {la : (Af K)ˣ → Cyc R q} {ω : Fix R q (X.one S (univ R (τ σ))).Ch}

omit lev hτ in
theorem cls_aug (c : IsClassFn S la) : IsClassFn S (Cyc.aug R q ∘ la) :=
  ⟨c.smooth.comp _, by simp [c.princ], fun x u h => by simp [c.unram x u h]⟩

theorem top_zeta (c : IsClassFn S la) (cy : d ω = 0) : ∃ (κ' : X.KroneckerData R) (y : _), zetaOne κ' S (Cyc.aug R q ∘ la) = Cyc.aug R q (zetaOne κ S la) ∧
    (∀ c, top X (chars hτ) (ω 0) c = massAt R X S c y) ∧
    ∀ c, top X (chars hτ) (Fix.map (X.zeta S (kernel κ 1 1) la _) ω 0) c = massAt R X S c (X.zeta S (kernel κ' 1 1) (Cyc.aug R q ∘ la) _ y) := by
  have ok (a) := ok_univ_of_isLocallyConstant R lev (hτ.smooth a)
  obtain ⟨κ', hκ⟩ := exists_kernel_eq_map κ ((Cyc.aug R q).restrictScalars ℤ_[p])
  have (i : CyclicPatchedModules.Cap (rk S)) : ∃ κ, IsCap (R := R) X S 1 (τ (i.getD σ)) (if i = none then 2 else 1) κ :=
    ((isRed X (ok (i.getD σ)) fun _ => aug_univ _).exists_isIteratedBockstein (isCyc R (retr hτ)) _).imp fun _ b => ⟨_, val_univ, b⟩
  choose cap hc using this
  obtain ⟨e, ξ, -, he⟩ := exists_word X lev hτ hc (.finRange _)
  have z : d (red R X S (τ σ) (ω 0)) = 0 := by rw [(isRed_red R X lev (retr hτ)).hom.comm, ← Fix.d_zero, cy]; exact (red R X S (τ σ)).map_zero
  obtain ⟨y, hy⟩ := zeta_word X lev hτ hc κ' (cls_aug c) z ξ
  have k : red R X S (τ σ) (Fix.map (X.zeta S (kernel κ 1 1) la _) ω 0) = X.zeta S (kernel κ' 1 1) (Cyc.aug R q ∘ la) _ (red R X S (τ σ) (ω 0)) := by
    rw [show kernel κ' 1 1 = ((Cyc.aug R q).toRingHom ∘ kernel κ 1 1 ·) from funext₂ (hκ 1 1)]
    exact chg_zeta X (ok σ) (isStdZ_kernel_of_isClassFn X lev κ c) (fun _ => aug_univ _) _
  refine ⟨κ', e • (ξ.map cap).prod (red R X S (τ σ) (ω 0)), zetaOne_map κ lev (ok σ).nil ((Cyc.aug R q).restrictScalars ℤ_[p]) (hκ 1 1) c, fun b => (he _ b z).trans (by simp), fun b => ?_⟩
  rw [top, LinearMap.comp_apply, k, he _ _ (by rw [(isHom_zeta X lev κ' (cls_aug c) 1).comm, z, map_zero]), hy]
  simp [massAt_d X lev]

theorem isInv_zeta (po : IsPolar p S la) (m : ω ∈ DifferentialGrading.X (rk S)) (cy : d ω = 0) : IsInv X S (τ σ) (Fix.map (X.zeta S (kernel κ 1 1) la _) ω) := by
  have h := Fix.isHom_map (isHom_zeta X lev κ po.cls (univ R (τ σ)))
  obtain ⟨κ', y, -, -, e⟩ := top_zeta X lev hτ κ po.cls cy
  obtain ⟨a, ha⟩ := massAt_zeta X (admissible_trivialCharacter R lev) κ' char hτ.pic ⟨cls_aug po.cls, fun x h => by
    have := congrArg (Cyc.aug R q).toAddMonoidHom (po.kills x h)
    rw [AddMonoidHom.map_finsum_mem _ _ lev.finite.powerset] at this
    simpa using this, po.pro.imp fun _ h => by simp [h]⟩
  exact (isInv_iff X lev (retr hτ) (dual lev hτ) (by simpa using h.deg m) (by rw [h.comm, cy, map_zero])).2 ⟨_, funext fun c => (e c).trans (ha c y)⟩

theorem zeta_inv (c : IsClassFn S la) (i : IsInv X S (τ σ) ω) :
    ∃ y, Fix.map (X.zeta S (kernel κ 1 1) la _) ω = Cyc.aug R q (zetaOne κ S la) • ω + d y := by
  have := finite_pic X S
  have := Fintype.ofFinite (Pic X S)
  have ok := admissible_trivialCharacter R lev
  have h := Fix.isHom_map (isHom_zeta X lev κ c (univ R (τ σ)))
  have ht := zeta_tr X (ok_univ_of_isLocallyConstant R lev (hτ.smooth σ)) (isStdZ_kernel_of_isClassFn X lev κ c) subset_rfl
  obtain ⟨κ', y, e₀, e₁, e₂⟩ := top_zeta X lev hτ κ c i.cycle
  generalize X.zeta S (kernel κ 1 1) la (X.one S (univ R (τ σ))) = Z at h ht e₂
  have i' : IsInv X S (τ σ) (Fix.map Z ω) := ⟨by simpa using h.deg i.deg, by rw [h.comm, i.cycle, map_zero], fun g => by
    obtain ⟨y, hy⟩ := i.inv g
    obtain ⟨z, hz⟩ := (Fix.htpy_map (F := Z ∘ₗ tr X S _ g) (F' := tr X S _ g ∘ₗ Z) (ht g)).symm.cycle i.cycle
    exact ⟨Fix.map Z y + z, by rw [map_add, h.comm, ← add_assoc, ← map_add, ← hy]; exact hz⟩⟩
  obtain ⟨a, ha⟩ := (isInv_iff X lev (retr hτ) (dual lev hτ) i.deg i.cycle).1 i
  obtain ⟨b, hb⟩ := (isInv_iff X lev (retr hτ) (dual lev hτ) i'.deg i'.cycle).1 i'
  have sum : ∀ x, mass R X S x = ∑ c, massAt R X S c x :=
    gen_ind X ok (by simp [mass_gen X ok, massAt_gen X ok, ite_and]) (by simp +contextual [Finset.sum_add_distrib])
  have e := mass_zeta X ok κ' lev subset_rfl (cls_aug c) y
  simp only [sum, ← e₁, ← e₂, ha, hb, e₀, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at e
  have un := (Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ p).1 (card_pic X lev hτ))).map (algebraMap (ZMod p) R)
  rw [map_natCast] at un
  rw [fix_eq X lev (retr hτ) (dual lev hτ) i.deg i.cycle i'.deg i'.cycle, ha, hb]
  exact funext fun _ => un.mul_left_cancel (e.trans (mul_left_comm ..))

end ArtinAllFields.Zeta.RankOneChains.RankOneCoordinates
