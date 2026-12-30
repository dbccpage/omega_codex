import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.SolenoidTracePeriod
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionFunctions
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Bd.LatticeCount
open Matrix Ch ArtinAllFields.Cx Lc Topology ArtinAllFields.Bd.LatticeCount₂
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
open Zeta (lat)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈)
variable {p n n' N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S : Set (Pl K)} {la : (Af K)ˣ → R} {m m₀ e : LA n n' K} {y : LeviMatrix₃ n n' K} {k : LA n n' K → W}

theorem sum_fibres {Y Q : Type} [TopologicalSpace Y] {q : Y → Q} (l : IsLocallyConstant q) {μ : Set Y → R} (d : IsDist .univ μ) {F : Y → W} (h : IsSch .univ F) :
    (∀ L, IsSch .univ ({t | q t = L}.indicator F)) ∧ ∑ᶠ L ∈ Set.range q, integ μ ({t | q t = L}.indicator F) = integ μ F := by
  have s (L) : IsSch .univ ({t | q t = L}.indicator F) := h.of_le (l.comp₂ h.smooth fun a x => if a = L then x else 0) (by simp +contextual)
  obtain ⟨C, hC⟩ := h.compact.elim_finite_subcover (fun L => {t | q t = L}) l.isOpen_fiber fun t _ => by simp
  have z (t) (k : q t ∉ C) : F t = 0 := image_eq_zero_of_notMem_tsupport fun m => k (by simpa using hC m)
  have o {L} (k : ∀ t, q t = L → F t = 0) : integ μ ({t | q t = L}.indicator F) = 0 :=
    (congrArg _ (funext fun t => Set.indicator_apply_eq_zero.2 (k t))).trans (integ_zero d.empty)
  refine ⟨s, ?_⟩
  rw [finsum_mem_def, Set.indicator_eq_self.2 (Function.support_subset_iff'.2 fun L k => o fun t e => (k (by exact ⟨t, e⟩)).elim),
    finsum_eq_sum_of_support_subset (s := C) _ (Function.support_subset_iff'.2 fun L k => o fun t e => z t (e ▸ k)), ← integ_sum d fun L _ => s L]
  exact congrArg _ (funext fun t => by simp +contextual [Set.indicator_apply, z t])

theorem zetaKernel_eq_zero {f : GA K N → W} {U a Y} {Φ : _ → R} (h : ∀ x : GA K N, idem S • x.val = idem S • (Y * Units.val a) → f x = 0) : X.zetaKernel S U Φ la f (a, Y) = 0 := by
  rw [Cv.zetaKernel_eq_finsum]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [Cv.term]; split_ifs with c; exacts [by rw [h _ c, smul_zero], zero_smul ..]

theorem zetaKernel_stdTest_eq_smul (lev : IsLev p S) (un : ∀ x u, IsSUnit S u → la (x * part Sᶜ u) = la x) {f : GA K N → W} {x a : GA K N} {Y}
    (h : idem S • x.val = idem S • (Y * a.val)) (inv : ∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) (su : ∀ a, x⁻¹ * a ∉ lat p N S → f a = 0) :
    X.zetaKernel S (cong p K N) stdTest la f (a, Y) = (la (X.cls a / X.cls x) * X.orientationGenerator R a x * stdTest (idem Sᶜ • (x⁻¹.val * Y * a.val))) • f x := by
  have i {u} (hu : u ∈ cong p K N) {Y} (h : Int' Y) : Int' (u.val * Y) := fun i j => by
    rw [Matrix.mul_apply]; exact sum_mem fun _ _ => mul_mem (entry_mem_integers_of_mem_cong hu _ _) (h _ _)
  have st : ∀ u ∈ cong p K N, ∀ Y : Mat K N N, (stdTest (u.val * Y) : R) = stdTest Y := fun u hu Y =>
    if_congr ⟨fun h => by simpa [Int'] using i (inv_mem hu) h, i hu⟩ rfl rfl
  rw [Cv.zetaKernel_eq_finsum, finsum_eq_single _ (QuotientGroup.mk x) fun c ne => ?_, Cv.out_eq (f := fun x => Cv.term X S stdTest la a Y x • f x)
    fun u hu x => by rw [inv u hu, Cv.term_inv X lev un isLv_congruence_group st a Y u hu], Cv.term, if_pos h]
  rw [Cv.term]; split_ifs with k
  · rw [su _ fun m => ne ?_, smul_zero]
    have : part Sᶜ (x⁻¹ * c.out) = _ := Cv.off_eq (by simp [part_eq_iff.2 (k.trans h.symm)])
    rw [← QuotientGroup.out_eq' c, eq_comm, QuotientGroup.eq]
    exact ⟨_, Md.mem_lat.1 m, by rw [this, this]⟩
  · exact zero_smul ..

variable (S la X m m₀ y) in
def const : R := (eps p .univ R (X.cls m.1 / X.cls m₀.1)⁻¹ : R) ^ n' * la (X.cls m.1 / X.cls m₀.1 * (X.cls m.2 / X.cls m₀.2)) * (X.orientationGenerator R m.1 m₀.1 * X.orientationGenerator R m.2 m₀.2) *
  (stdTest (idem Sᶜ • (m₀.1⁻¹.val * y.1 * m.1.val)) * stdTest (idem Sᶜ • (m₀.2⁻¹.val * y.2 * m.2.val)))

theorem exists_shift (X : Side p K) (b w₀ w) (m₀ m : LA n n' K) (y) : ∃ z, ∀ t, ∃ ξ, ((cell X b t m)⁻¹ * cell X b w m).val = blockMat X b 1 ξ ∧
    (cell X b w₀ m₀)⁻¹.val * blockMat X b y (z + zt X b (m * m₀⁻¹) t) * (cell X b w m).val = blockMat X b (vl m₀⁻¹ * y * vl m) ξ := by
  have r (z) : RightKroneckerFactor X b (vl m) *ᵥ RightKroneckerFactor X b (vl m⁻¹) *ᵥ z = z := by
    simpa only [← map_inv, levi_val_eq_blockMat X b, blockMat_mul_blockMat, offDiagBlock_blockMat, mulVec_zero, zero_add] using congrArg zOf (Units.inv_mul_cancel_right (blockMat X b 0 z) (levi m))
  have l (z) : LeftKroneckerFactor X b (vl m₀⁻¹) *ᵥ LeftKroneckerFactor X b (vl m₀) *ᵥ z = z := by simp [← lm_val]
  have z (t) : zt X b (m * m₀⁻¹) t = LeftKroneckerFactor X b (vl m₀) *ᵥ zt X b m t := by simp [← lm_val, offDiagEquiv_apply]
  obtain ⟨c, hc⟩ : ∃ c, (cell X b w m).val = blockMat X b (vl m) c := ⟨_, cell_val_eq_blockMat ..⟩
  refine ⟨LeftKroneckerFactor X b (vl m₀) *ᵥ (RightKroneckerFactor X b (vl m⁻¹) *ᵥ (LeftKroneckerFactor X b (vl m⁻¹) *ᵥ c - LeftKroneckerFactor X b (vl m₀⁻¹ * y) *ᵥ c) - RightKroneckerFactor X b y *ᵥ zt X b m₀ w₀), fun t =>
    ⟨_, by rw [Units.val_mul, cell_inv, hc, blockMat_mul_blockMat, ← map_mul, inv_mul_cancel, map_one], ?_⟩⟩
  rw [cell_inv, hc, blockMat_mul_blockMat, blockMat_mul_blockMat]
  refine congrArg _ ?_
  rw [z, ← mulVec_add, l, mulVec_add, mulVec_add, mulVec_sub, r]; abel

theorem idem_on_off (z : Fin n × Fin n' → Af K) : idem S • idem Sᶜ • z = 0 := by rw [smul_smul, idem_compl, mul_sub, idem_sq, mul_one, sub_self, zero_smul]

variable (lev : IsLev p S)
include lev

theorem mem_lattice_iff_of_val_eq_blockMat {u : GA K (n + n')} {ξ} (h : u.val = blockMat X b 1 ξ) : u ∈ lat p _ S ↔ ∀ i, (idem Sᶜ • ξ) i ∈ integralFiniteAdeles₈ K := by
  have e : u = X.nat (rad b (-(sg X • ξ))) := Units.ext (by rw [h, radical_val_eq_blockMat, neg_neg, sign_smul_sign_smul])
  have a : (part Sᶜ u).val = blockMat X b 1 (idem Sᶜ • ξ) := by rw [e, ← X.nat_part, part_rad, radical_val_eq_blockMat]; simp [smul_comm (sg X) (idem Sᶜ)]
  have c : (part Sᶜ u)⁻¹.val = blockMat X b 1 (-(idem Sᶜ • ξ)) := by
    rw [e, ← X.nat_part, part_rad, ← map_inv, ← rad_neg, radical_val_eq_blockMat]; simp [smul_comm (sg X) (idem Sᶜ)]
  have o {N} : Int' (1 : Mat K N N) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨fun k => ((integral_blockMat_iff X b 1 _).1 (a ▸ entry_mem_integers_of_mem_cong k)).2, fun k => ?_⟩
  simpa [Md.mem_lat, part_part] using part_mem_cong_of_tame (p := p) (T := Sᶜ) (a := part Sᶜ u) (fun v h k => h (lev.wild k))
    (mem_cong_one.2 (by rw [a, c]; exact ⟨(integral_blockMat_iff ..).2 ⟨⟨o, o⟩, k⟩, (integral_blockMat_iff ..).2 ⟨⟨o, o⟩, fun i => neg_mem (k i)⟩⟩))

variable {χ : Kˣ →* R} (hl : IsTwFn S χ la) (hk : Md.IsUnr p S k) (hm : idem S • vl m₀ = idem S • (y * vl m))
include hm

omit lev in
theorem y_on : idem S • y = idem S • vl (m * m₀⁻¹)⁻¹ := by
  rw [_root_.mul_inv_rev, inv_inv, map_mul, ← smul_mul_assoc, hm, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
omit lev in
theorem idem_smul_blockMat_eq_cell_inv (z t) : idem S • blockMat X b y (idem Sᶜ • z + zt X b (m * m₀⁻¹) t) = idem S • (cell X b t (m * m₀⁻¹))⁻¹.val := by
  rw [cell_inv, smul_blockMat, smul_blockMat, y_on hm, smul_add, idem_on_off, zero_add]

include hl hk

theorem leviKer_one (su : ∀ a : LA n n' K, ¬ (m₀.1⁻¹ * a.1 ∈ lat p n S ∧ m₀.2⁻¹ * a.2 ∈ lat p n' S) → k a = 0) :
    leviKer X S (fun x y => (eps p .univ R x⁻¹ : R) ^ n' * la (x * y)) k (m, y) = const X S la m m₀ y • k m₀ := by
  have e (c : (Af K)ˣ) (x) := zetaKernel_stdTest_eq_smul (X := X) (la := fun y => (eps p .univ R c⁻¹ : R) ^ n' * la (c * y)) (f := fun a => k (x, a)) (x := m₀.2) (a := m.2) (Y := y.2) lev
    (fun _ u h => by simp only [← mul_assoc, hl.unram _ u h]) (congrArg Prod.snd hm)
    (fun u h a => by simpa [Sh.Face.leviPart_apply] using hk (1, u) ⟨one_mem _, h⟩ (x, a)) fun a h => su _ (h ·.2)
  simp only [leviKer, e]
  rw [zetaKernel_stdTest_eq_smul (la := (1 : (Af K)ˣ → R)) (x := m₀.1) (a := m.1) (Y := y.1) lev (fun _ _ _ => rfl) (congrArg Prod.fst hm) (fun u h a => ?_) fun a h => ?_]
  · rw [smul_smul, const, Pi.one_apply]; exact congrArg (· • _) (by ring)
  · have s := isSUnit_cls X S (inv_mem h)
    have : X.cls m.1 / X.cls (a * part Sᶜ u) = X.cls m.1 / X.cls a * part Sᶜ (X.cls u⁻¹) := by
      rw [map_mul, cls_part, map_inv, map_inv, ← div_div, div_eq_mul_inv]
    rw [this, mul_right_comm _ (part Sᶜ _), hl.unram _ _ s, show k (a * part Sᶜ u, m₀.2) = k (a, m₀.2) by
      simpa [Sh.Face.leviPart_apply] using hk (u, 1) ⟨h, one_mem _⟩ (a, m₀.2)]
    simp only [Side.orientationGenerator, map_mul, map_inv, map_div, map_pow, cls_part, fun T => eps_unit (R := R) T S lev.wild (isSUnit_cls X S h), inv_one, mul_one]
  · rw [su (a, m₀.2) (h ·.1), smul_zero]

theorem zetaKernel_inflation (w₀ w) : ∃ z, ∀ t, (tw R X b m).val • X.zetaKernel S (cong p K _) stdTest la (infl X S b k (cell X b w₀ m₀))
      (cell X b w m, blockMat X b y (idem Sᶜ • z + zt X b (m * m₀⁻¹) t)) =
    if (cell X b t m)⁻¹ * cell X b w m ∈ lat p _ S then (wt R X b (m * m₀⁻¹)).val • const X S la m m₀ y • (tw R X b m₀).val • k m₀ else 0 := by
  refine (exists_shift X b w₀ w m₀ m y).imp fun z H t => ?_
  obtain ⟨ξ, e1, e2⟩ := H t
  obtain ⟨w', m', e⟩ := exists_parabolicCell_eq (pp S ((pc X b t (m * m₀⁻¹))⁻¹ * pc X b w m) * pp Sᶜ (pc X b w₀ m₀))
  obtain rfl : m' = m₀ := by simpa [Sh.Face.leviPart_apply, part_mul_compl] using congrArg lv e
  replace e : cell X b w' m' = _ := congrArg Subtype.val e
  have a : part S (cell X b w' m') = part S ((cell X b t (m * m'⁻¹))⁻¹ * cell X b w m) := by simp [e, part_part]
  have c : part Sᶜ (cell X b w' m') = part Sᶜ (cell X b w₀ m') := by simp [e, part_part]
  have d (A B C : Mat K (n + n') (n + n')) : idem Sᶜ • (A * B * C) = (idem Sᶜ • A) * (idem Sᶜ • B) * C := by rw [smul_mul_smul_comm, idem_sq, smul_mul_assoc]
  have st (y : LeviMatrix₃ n n' K) : (stdTest (blockMat X b y (idem Sᶜ • ξ)) : R) = if (cell X b t m)⁻¹ * cell X b w m ∈ lat p _ S then stdTest y.1 * stdTest y.2 else 0 := by
    simp only [stdTest, ite_zero_mul_ite_zero, ← ite_and, mul_one]
    exact if_congr (by rw [mem_lattice_iff_of_val_eq_blockMat lev e1]; exact (integral_blockMat_iff ..).trans and_comm) rfl rfl
  rw [Md.infl_congr (a := cell X b w' m') (by simp [Md.mem_lat, c]), zetaKernel_stdTest_eq_smul (x := cell X b w' m') lev hl.unram
    (by rw [← smul_mul_assoc, idem_smul_blockMat_eq_cell_inv hm, part_eq_iff.1 a, Units.val_mul, smul_mul_assoc]) (fun u h _ => Md.infl_right h) fun _ => Md.infl_off,
    Md.infl_eq hk Md.over_cell, if_pos (by simp), d, (part_eq_iff (y := (cell X b w₀ m')⁻¹)).1 (by rw [map_inv, map_inv, c]), smul_blockMat, smul_add,
    smul_smul (idem Sᶜ), idem_sq, ← smul_add, ← smul_blockMat, ← d, e2, smul_blockMat, st]
  split_ifs
  swap; · simp
  simp only [smul_smul (b := k m')]
  refine congrArg (· • _) ?_
  rw [const, show X.cls (cell X b w m) / X.cls (cell X b w' m') = X.cls m.1 / X.cls m'.1 * (X.cls m.2 / X.cls m'.2) by
    simp only [cell, map_mul, cls_nat, det_rad, cls_levi, one_mul, div_mul_div_comm]]
  simp only [leviVal_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
  generalize (stdTest (_ : Mat K n n) : R) = A, (stdTest (_ : Mat K n' n') : R) = B, la _ = C
  linear_combination A * B * C * orientation_cell (R := R) X b w' w m m'

variable {T : List (GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n')) → LeviMatrix₃ n n' K → Set (Fin n × Fin n' → Af K) → R} {t₀ : Fin (2 * (deg K * (n * n'))) → Fin n × Fin n' → K} (hT : IsRadTrace X b t₀ T) {ψ : BlockAdelicParabolic n n' X b → R} (hψ : IsSch .univ ψ)
  {φ : Pt (n + n') (n + n') K → R} (hφ : ∀ (x : BlockAdelicParabolic n n' X b) a Y, idem S • Y = idem S • x.1⁻¹.val → x.1⁻¹ * a ∈ lat p _ S → φ (a, Y) = ψ x)
  {h : GA K (n + n') → (Fin n × Fin n' → Af K) → W} (inv : ∀ u ∈ cong p K _, ∀ a, h (a * part Sᶜ u) = h a)
include hT hψ hφ inv

theorem count_one {w₀} (hh : ∀ a z, h a z = φ (a, blockMat X b y z) • X.zetaKernel S (cong p K _) stdTest la (infl X S b k (cell X b w₀ m₀)) (a, blockMat X b y z))
    (e1 : pm S e = pm S (m * m₀⁻¹)) (e2 : pm Sᶜ e = pm Sᶜ m) (s) :
    count R X S b (fun a => integ (T s y) (h a)) m = sol X b T s ψ e • const X S la m m₀ y • (tw R X b m₀).val • k m₀ := by
  have Z := zetaKernel_inflation (X := X) (b := b) lev hl hk hm w₀
  generalize const X S la m m₀ y • (tw R X b m₀).val • k m₀ = B at Z ⊢
  have d := dist_image (zt X b (m * m₀⁻¹)).isHomeomorph (hT.dist s y)
  have := QuotientGroup.discreteTopology (N := lat p (n + n') S) ((isOpen_cong (p := p)).preimage (continuous_part Sᶜ))
  let L := LinearMap.toSpanSingleton R W ((tw R X b m)⁻¹.val • (wt R X b (m * m₀⁻¹)).val • B)
  obtain ⟨sc, E⟩ := sum_fibres (q := fun t => (cell X b t m : GA K (n + n') ⧸ lat p (n + n') S)) ((IsLocallyConstant.iff_continuous _).2
    (QuotientGroup.continuous_mk.comp (((continuous_nat X).comp (continuous_rad b)).mul continuous_const))) d ((isSchwartz_unipotent_slice hψ e).comp L L.map_zero)
  rw [integ_map d (isSchwartz_unipotent_slice hψ e)] at E
  refine (congrArg ((tw R X b m).val • ·) ((finsum_mem_congr rfl ?_).trans E)).trans ?_
  · rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (lat p (n + n') S) (cell X b w m)
    have o : part Sᶜ (cell X b (idem Sᶜ • w) m) = part Sᶜ (cell X b w m) := by simp only [part_cell, smul_smul, idem_sq]
    obtain ⟨z, hz⟩ := Z (idem Sᶜ • w)
    beta_reduce
    rw [hu, show mix S (levi m, cell X b w m * u.1) = cell X b (idem Sᶜ • w) m * part Sᶜ (part Sᶜ u.1) by
      rw [← part_mul_compl S (cell X b (_ • w) m), o, part_cell X b (_ • w), idem_on_off, Md.cell_zero]
      simp [mix_eq, part_part, Sh.Face.part_levi_eq_levi_leviPart, mul_assoc], inv _ u.2,
      ← integ_image (e := (idem Sᶜ • z + ·) ∘ zt X b (m * m₀⁻¹)) ((add_left_surjective _).comp (zt X b _).surjective) (T s y)]
    refine (congrArg _ (funext fun t => ?_)).trans (integ_congr (sc _) fun U t _ => by
      rw [Set.image_comp]; exact T_tame hT (test_image (zt X b _).isHomeomorph t) rfl (wild_off lev.wild z))
    rw [hh, Function.comp_apply, (eq_inv_smul_iff (g := tw R X b m)).2 (hz t), smul_ite, smul_ite, Set.indicator_apply]
    refine .symm (if_ctx_congr (by simp only [Set.mem_setOf, QuotientGroup.eq, Md.mem_lat, map_mul, o]) (fun c => ?_) fun _ => by simp)
    rw [hφ (pc X b t e) _ _ ((idem_smul_blockMat_eq_cell_inv hm _ _).trans (part_eq_iff.1 (by simp only [parabolicCell_val, map_inv, part_cell, e1])))
      (by simpa only [Md.mem_lat, parabolicCell_val, map_mul, map_inv, part_cell, e2] using c)]
    rfl
  have w {y y' : LeviMatrix₃ n n' K} (h : idem S • y = idem S • y') : idem (wild p K) • y = idem (wild p K) • y' := by
    rw [show idem (wild p K) = idem (wild p K) * idem S from ArtinSoluble.Z.K.Ad.ev_ext fun v => by
      by_cases h : v ∈ wild p K; simp [ArtinSoluble.Z.K.Ad.ev_idem, lev.wild h]; simp [ArtinSoluble.Z.K.Ad.ev_idem, h], ← smul_smul, h, smul_smul]
  rw [sol, integ_congr (μ := tau X b T s e) (μ' := fun U => wt R X b (m * m₀⁻¹) * T s y (zt X b (m * m₀⁻¹) '' U)) (isSchwartz_unipotent_slice hψ e) fun U t _ => by
    rw [tau_wild hT t ((leviPart_eq_iff ..).2 (w ((leviPart_eq_iff ..).1 e1))), tau, T_wild hT (test_image (zt X b _).isHomeomorph t) (w (y_on hm))],
    integ_mul_left (μ := fun U => T s y (zt X b (m * m₀⁻¹) '' U)) d.empty (isSchwartz_unipotent_slice hψ e)]
  simp only [L, LinearMap.toSpanSingleton_apply, smul_smul]
  rw [mul_left_comm, Units.mul_inv_cancel_left, mul_comm, smul_eq_mul]

omit hm in
theorem count_zetaKernel {x} (hh : ∀ a z, h a z = φ (a, blockMat X b y z) • X.zetaKernel S (cong p K _) stdTest la (infl X S b k x) (a, blockMat X b y z))
    (un : Md.IsUnr p S (count R X S b (infl X S b k x)))
    (he : ∀ m₀ : LA n n' K, idem S • vl m₀ = idem S • (y * vl m) → pm S e = pm S (m * m₀⁻¹) ∧ pm Sᶜ e = pm Sᶜ m) (s) :
    count R X S b (fun a => integ (T s y) (h a)) m =
      sol X b T s ψ e • leviKer X S (fun x y => (eps p .univ R x⁻¹ : R) ^ n' * la (x * y)) (count R X S b (infl X S b k x)) (m, y) := by
  by_cases c : ∃ m₀ : LA n n' K, idem S • vl m₀ = idem S • (y * vl m)
  · obtain ⟨w₀, m₀, hm, l⟩ : ∃ w₀ m₀, idem S • vl m₀ = idem S • (y * vl m) ∧ (cell X b w₀ m₀)⁻¹ * x ∈ lat p _ S := by
      obtain ⟨m₁, c⟩ := c
      obtain ⟨w, m₂, l⟩ := Md.exists_lat X b lev x
      exact ⟨w, pm S m₁ * pm Sᶜ m₂, ((leviPart_eq_iff ..).1 (by simp [Sh.Face.leviPart_apply, part_part])).trans c,
        by simpa [Md.mem_lat, part_cell, Sh.Face.leviPart_apply, part_part] using l⟩
    rw [← Md.infl_congr l] at hh un ⊢
    rw [count_one lev hl hk hm hT hψ hφ inv hh (he _ hm).1 (he _ hm).2,
      leviKer_one lev hl un hm fun a h => by rw [Md.count_infl hk, if_neg (Md.exists_cell_lat.not.2 h)], Md.count_infl hk, if_pos ⟨w₀, by simp⟩]
  have (a : GA K (n + n')) : h (mix S (levi m, a)) = fun _ => 0 := funext fun z => by
    rw [hh, zetaKernel_eq_zero, smul_zero]
    refine fun g e => Md.infl_of_not fun ⟨m₀, w, u, _, k⟩ => c ⟨m₀, ?_⟩
    rw [(part_eq_iff (T := S) (x := g) (y := cell X b w m₀)).1 (by simp [k, part_part]), ← mul_smul_comm,
      (part_eq_iff (T := S) (x := mix S (levi m, a)) (y := levi m)).1 (by simp [mix_eq, part_part]), mul_smul_comm, cell_val_eq_blockMat, levi_val_eq_blockMat X b, blockMat_mul_blockMat, smul_blockMat, smul_blockMat] at e
    simpa only [diagBlocks_blockMat] using congrArg dg e
  rw [show leviKer X S _ (count R X S b (infl X S b k x)) (m, y) = 0 from zetaKernel_eq_zero fun x₁ a => zetaKernel_eq_zero fun x₂ k => (c ⟨(x₁, x₂), Prod.ext a k⟩).elim]
  simp only [count, this, integ_zero (hT.dist s y).empty, finsum_zero, smul_zero]

end ArtinAllFields.EF.Op.Bd.LatticeCount
