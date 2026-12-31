import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectorDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PointsLattices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Existence
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Topology Function Filter
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
open Ch ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  (𝔰 : Stage Q K F) {S T : Set (Pl K)} {y z : Mat K N N} {Y : Set (Mat K N N)} {U : ∀ v, Set (GL (Fin N) (𝒦 v))} {u : P}

theorem mem_wild {w} : w ∈ wild p K ↔ ∃ v, 𝔰.X.pl v = w := ((Set.ext_iff.1 𝔰.X.range_place w).trans not_not).symm

def cp (w : Pl K) := (ev w).mapMatrix (m := Fin N)
def lo (v : P) := (𝔰.X.π v).mapMatrix (m := Fin N)

theorem component_ext₂ (h : ∀ w, cp w y = cp w z) : y = z := Matrix.ext fun i j => Subtype.ext (funext fun w => congrFun₂ (h w) i j)
theorem component_idem_smul (w) : cp w (idem T • y) = if w ∈ T then cp w y else 0 := by
  split_ifs with h <;> ext1 <;> simp [cp, ArtinSoluble.Z.K.Ad.ev_idem, h]
theorem cp_idem_smul_add_eq_ite (w) : cp w (idem T • y + idem Tᶜ • z) = if w ∈ T then cp w y else cp w z := by by_cases h : w ∈ T <;> simp [component_idem_smul, h]
theorem cp_part_eq_ite (w) (a : GA K N) : cp w (part T a).val = if w ∈ T then cp w a.val else 1 := (cp_idem_smul_add_eq_ite (z := 1) w).trans (by rw [map_one]; rfl)
theorem lo_eq (v) : lo 𝔰 v y = (𝔰.X.iso v).mapMatrix (cp (𝔰.X.pl v) y) := Matrix.ext fun _ _ => 𝔰.X.π_eq _ _
theorem lo_mix (v) : lo 𝔰 v (idem T • y + idem Tᶜ • z) = if 𝔰.X.pl v ∈ T then lo 𝔰 v y else lo 𝔰 v z := by simp only [lo_eq, cp_idem_smul_add_eq_ite]; exact apply_ite ..
theorem lo_part (v) (a : GA K N) : lo 𝔰 v (part T a).val = if 𝔰.X.pl v ∈ T then lo 𝔰 v a.val else 1 := (lo_mix 𝔰 (z := 1) v).trans (by rw [map_one]; rfl)
theorem mem_invOn : y ∈ invOn N S ↔ ∀ w ∈ S, IsUnit (cp w y) := forall₂_congr fun w _ => by rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, RingHom.map_det]; rfl
theorem isUnit_lo {v} : IsUnit (lo 𝔰 v y) ↔ IsUnit (cp (𝔰.X.pl v) y) := by rw [lo_eq, MulEquiv.isUnit_map]

variable (N) in
theorem exists_single (v) : ∃ e : SquareMatrix₁₃ N (𝒦 v) → Mat K N N, Continuous e ∧ (∀ x, cp (𝔰.X.pl v) (e x) = (𝔰.X.iso v).mapMatrix.symm x) ∧ ∀ w, ¬ w = 𝔰.X.pl v → ∀ x, cp w (e x) = 0 := by
  obtain ⟨e, c, h⟩ : ∃ e : (𝔰.X.pl v).adicCompletion K → Af K, Continuous e ∧ ∀ x w, ev w (e x) = Pi.single (M := fun w : Pl K => w.adicCompletion K) _ x w := by
    have le : cofinite ≤ 𝓟 ({𝔰.X.pl v}ᶜ : Set (Pl K)) := by simp
    exact ⟨fun x => RestrictedProduct.inclusion _ _ le ⟨Pi.single (𝔰.X.pl v) x, eventually_principal.2 fun w (h : w ≠ _) => by simp [h]⟩,
      (RestrictedProduct.continuous_inclusion le).comp (RestrictedProduct.continuous_rng_of_principal.2 (continuous_single (A := fun w : Pl K => w.adicCompletion K) _)), fun _ _ => rfl⟩
  exact ⟨(·.map (e ∘ (𝔰.X.iso v).symm)), continuous_id.matrix_map (c.comp ((𝔰.X.iso v).toEquiv.continuous_symm_iff.2 (𝔰.X.homeo v).isOpenMap)),
    fun x => Matrix.ext fun _ _ => (h _ _).trans (Pi.single_eq_same ..), fun w n x => Matrix.ext fun _ _ => (h _ _).trans (Pi.single_eq_of_ne n _)⟩

variable (N u) in
theorem exists_at : ∃ L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}, L.loc = GeneralLinearGroup.map (𝔰.X.π u) := by
  obtain ⟨e, c, a, b⟩ := exists_single N 𝔰 u
  let f : SquareMatrix₁₃ N (𝒦 u) →* Mat K N N := by
    refine ⟨⟨fun x => e (x - 1) + 1, component_ext₂ fun w => ?_⟩, fun x y => component_ext₂ fun w => ?_⟩ <;> obtain rfl | n := eq_or_ne w (𝔰.X.pl u)
    all_goals first | simp only [map_add, map_mul, a, map_sub, map_one, sub_add_cancel]; done | simp [b w n]
  refine ⟨⟨GeneralLinearGroup.map (𝔰.X.π u), Units.map f, .units_map _ (continuous_id.matrix_map (𝔰.X.cont u)), .units_map _ ((c.comp (continuous_sub_right 1)).add continuous_const),
    fun g => Units.ext ?_, fun g => Units.ext (component_ext₂ fun w => ?_)⟩, rfl⟩
  · change lo 𝔰 u (e (g - 1) + 1) = _
    rw [map_add, map_one, lo_eq, a, RingEquiv.apply_symm_apply, sub_add_cancel]
  · change cp w (e (lo 𝔰 u g - 1) + 1) = _
    obtain rfl | n := eq_or_ne w (𝔰.X.pl u); swap; simp [cp_part_eq_ite, n, b]
    rw [map_add, a, map_sub, lo_eq, RingEquiv.symm_apply_apply, map_one]; simp [cp_part_eq_ite]

variable (T) in
def sl (y : Mat K N N) : Mat K N N := idem T • 1 + idem Tᶜ • y

theorem component_slice (w) : cp w (sl T y) = if w ∈ T then 1 else cp w y := by rw [sl, cp_idem_smul_add_eq_ite, map_one]
theorem cont_sl : Continuous (sl (N := N) T) := continuous_const.add (continuous_const_smul _)
theorem sl_sl {T'} (le : T ⊆ T') : sl T' (sl T y) = sl T' y := component_ext₂ fun w => by simp only [component_slice]; exact if_ctx_congr .rfl (fun _ => rfl) fun h => if_neg (mt (@le _) h)

theorem mem_box : y ∈ 𝔰.box Y U ↔ sl (wild p K) y ∈ Y ∧ ∀ v, ∃ g ∈ U v, lo 𝔰 v y = g.val := by
  rw [show sl (wild p K) y = idem (wild p K)ᶜ • (y - 1) + 1 from component_ext₂ fun w => by by_cases h : w ∈ wild p K <;> simp [component_slice, component_idem_smul, h]]; rfl

theorem sl_ext (a : sl (wild p K) y = sl (wild p K) z) (b : ∀ v, lo 𝔰 v y = lo 𝔰 v z) : y = z := component_ext₂ fun w => by
  by_cases h : w ∈ wild p K
  · obtain ⟨v, rfl⟩ := (mem_wild 𝔰).1 h
    exact (𝔰.X.iso v).mapMatrix.injective (by rw [← lo_eq, b, lo_eq])
  · simpa [component_slice, h] using congrArg (cp w) a

variable (N) in
theorem exists_mk : ∃ f : Mat K N N × (∀ v, GL (Fin N) (𝒦 v)) → Mat K N N, Continuous f ∧ (∀ x, sl (wild p K) (f x) = sl (wild p K) x.1) ∧ ∀ x v, lo 𝔰 v (f x) = (x.2 v).val := by
  choose e c a b using exists_single N 𝔰
  refine ⟨fun x => sl (wild p K) x.1 + ∑ v, e v ((x.2 v).val - 1), cont_sl.fst'.add (continuous_finsetSum _ fun v _ => (c v).comp ((Units.continuous_val.comp (continuous_apply v).snd').sub continuous_const)), fun x => component_ext₂ fun w => ?_, fun x v => ?_⟩
  · by_cases h : w ∈ wild p K <;> simp [component_slice, h]
    exact Finset.sum_eq_zero fun v _ => b _ _ (fun e => h ((mem_wild 𝔰).2 ⟨v, e.symm⟩)) _
  · rw [lo_eq, map_add, component_slice, if_pos ((mem_wild 𝔰).2 ⟨v, rfl⟩), map_sum, Fintype.sum_eq_single v fun w n => b _ _ (𝔰.X.pl.injective.ne n.symm) _, a, map_add,
      RingEquiv.apply_symm_apply, map_one, add_sub_cancel]

theorem open_lo {V : Set (GL (Fin N) (𝒦 u))} (o : IsOpen V) : IsOpen {y | ∃ g ∈ V, lo 𝔰 u y = g.val} := by
  have : IsOpen (Units.val '' V) := by
    let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := 𝒦 u)
    have := FiniteDimensional.complete ℚ_[p] (𝒦 u)
    have : HasSummableGeomSeries (SquareMatrix₁₃ N (𝒦 u)) := @instHasSummableGeomSeriesOfCompleteSpace _ _ (inferInstanceAs (CompleteSpace (Fin N → Fin N → 𝒦 u)))
    exact Units.isOpenMap_val _ o
  simp only [eq_comm (a := lo 𝔰 u _)]; exact this.preimage (continuous_id.matrix_map (𝔰.X.cont u))

theorem test_box (hY : Kron.IsTest (invOn N S) Y) (hU : ∀ v, Kron.IsTest .univ (U v)) : Kron.IsTest (invOn N S) (𝔰.box Y U) := by
  refine ⟨?_, ?_, fun y m => mem_invOn.2 fun w s => ?_⟩
  · obtain ⟨f, c, a, b⟩ := exists_mk N 𝔰
    convert ((hY.1.inter_right (isClosed_eq (cont_sl (T := wild p K)) continuous_id')).prod (isCompact_univ_pi fun v => (hU v).1)).image c using 1
    refine Set.ext fun y => (mem_box 𝔰).trans ⟨fun ⟨m, h⟩ => ?_, ?_⟩
    · choose g h e using h
      exact ⟨(_, g), ⟨⟨m, sl_sl le_rfl⟩, fun v _ => h v⟩, sl_ext 𝔰 ((a _).trans (sl_sl le_rfl)) fun v => by rw [b, e]⟩
    · rintro ⟨x, ⟨⟨m, (e : _ = _)⟩, h⟩, rfl⟩
      exact ⟨by rwa [a, e], fun v => ⟨_, h v trivial, b _ _⟩⟩
  · convert (hY.2.preimage (cont_sl (T := wild p K))).inter (isOpen_iInter_of_finite fun v => open_lo 𝔰 (hU v).2) using 1
    ext y; simp [mem_box]
  · rw [mem_box] at m
    by_cases h : w ∈ wild p K
    · obtain ⟨v, rfl⟩ := (mem_wild 𝔰).1 h
      exact (isUnit_lo 𝔰).1 ((m.2 v).imp fun _ h => h.2.symm)
    · simpa [component_slice, h] using mem_invOn.1 (hY.3 m.1) w s

variable (N 𝒦 S) in
structure Box where
  Y : Set (Mat K N N)
  U : ∀ v, Set (GL (Fin N) (𝒦 v))
  hY : Kron.IsTest (invOn N S) Y
  hU : ∀ v, Kron.IsTest .univ (U v)

theorem box_inter (a b : Box 𝒦 N S) : ∃ c : Box 𝒦 N S, 𝔰.box c.Y c.U = 𝔰.box a.Y a.U ∩ 𝔰.box b.Y b.U := by
  refine ⟨⟨_, _, a.hY.inter b.hY.isClopen, fun v => (a.hU v).inter (b.hU v).isClopen⟩, Set.ext fun y => ?_⟩
  simp only [Set.mem_inter_iff, mem_box]
  rw [and_and_and_comm, ← forall_and]
  exact and_congr_right' (forall_congr' fun v => ⟨fun ⟨g, m, e⟩ => ⟨⟨g, m.1, e⟩, g, m.2, e⟩, fun ⟨⟨g, m, e⟩, h, n, f⟩ => ⟨g, ⟨m, Units.ext (f.symm.trans e) ▸ n⟩, e⟩⟩)

section
variable (le : wild p K ⊆ S)
include le

theorem box_cover (Y) (hY : Kron.IsTest (invOn N S) Y) (y) (m : y ∈ Y) : ∃ b : Box 𝒦 N S, y ∈ 𝔰.box b.Y b.U ∧ 𝔰.box b.Y b.U ⊆ Y := by
  obtain ⟨f, c, a, b⟩ := exists_mk N 𝔰
  have eq {y} {g : ∀ v, GL (Fin N) (𝒦 v)} (e : ∀ v, lo 𝔰 v y = (g v).val) : f (sl (wild p K) y, g) = y := sl_ext 𝔰 ((a _).trans (sl_sl le_rfl)) fun v => by rw [b, e]
  choose g e using fun v => (isUnit_lo 𝔰).2 (mem_invOn.1 (hY.3 m) _ (le ((mem_wild 𝔰).2 ⟨v, rfl⟩)))
  obtain ⟨O, V, oO, oV, mO, mV, sub⟩ := isOpen_prod_iff.1 (hY.2.preimage c) (sl (wild p K) y) g (by rwa [Set.mem_preimage, eq fun v => (e v).symm])
  obtain ⟨W, hW, sW⟩ := isOpen_pi_iff'.1 oV g mV
  choose U hU mU using fun v => Kron.exists_test ((hW v).1.mem_nhds (hW v).2)
  obtain ⟨Z, hZ, mZ⟩ := Kron.exists_test ((oO.inter (isOpen_iInter_of_finite fun v => open_lo 𝔰 (u := v) isOpen_univ)).mem_nhds
    ⟨mO, Set.mem_iInter.2 fun v => ⟨1, trivial, by rw [sl, lo_mix, if_pos ((mem_wild 𝔰).2 ⟨v, rfl⟩), map_one]; rfl⟩⟩)
  refine ⟨⟨Z, U, hZ.of_sub fun z m => mem_invOn.2 fun w s => ?_, fun v => (hU v).univ⟩, (mem_box 𝔰).2 ⟨mZ, fun v => ⟨_, mU v, (e v).symm⟩⟩, fun z m => ?_⟩
  · by_cases h : w ∈ wild p K
    · obtain ⟨v, rfl⟩ := (mem_wild 𝔰).1 h
      exact (isUnit_lo 𝔰).1 ((Set.mem_iInter.1 (hZ.3 m).2 v).imp fun _ h => h.2.symm)
    · have := congrArg (cp w) (a (z, g))
      simp only [component_slice, if_neg h] at this
      exact this ▸ mem_invOn.1 (hY.3 (@sub (z, g) ⟨(hZ.3 m).1, mV⟩)) w s
  · choose m g h e using (mem_box 𝔰).1 m
    rw [← eq e]; exact sub ⟨(hZ.3 m).1, sW fun v _ => (hU v).3 (h v)⟩

theorem box_ext {M : Type} [AddCommGroup M] {m m' : Set (Mat K N N) → M} (h : Kron.IsDist (invOn N S) m) (h' : Kron.IsDist (invOn N S) m')
    (hY : Kron.IsTest (invOn N S) Y) (e : ∀ b : Box 𝒦 N S, m (𝔰.box b.Y b.U) = m' (𝔰.box b.Y b.U)) : m Y = m' Y :=
  sub_eq_zero.1 ((h.sub h').mem_of_cover hY (Q := ⊥) (𝓑 := .range fun b : Box 𝒦 N S => 𝔰.box b.Y b.U)
    (Set.forall_mem_range.2 fun a => Set.forall_mem_range.2 (box_inter 𝔰 a)) (Set.forall_mem_range.2 fun b => ⟨test_box 𝔰 b.hY b.hU, sub_eq_zero.2 (e b)⟩)
    fun y m => Set.exists_range_iff.2 (box_cover 𝔰 le Y hY y m))
end

theorem box_rel {A : Type} [CommRing A] {J : Set (Mat K N N) → A} (hJ : Kron.IsDist (invOn N S) J)
    (su : ∀ Y, Kron.IsTest (invOn N S) Y → (∀ y ∈ Y, idem (wild p K) • (y - 1) ≠ 0) → J Y = 0) {m : ∀ v, Set (GL (Fin N) (𝒦 v)) → A} (hm : ∀ v, Kron.IsDist .univ (m v))
    {s : Finset (Box 𝒦 N S)} {n : Box 𝒦 N S → ℤ} (rel : ∀ y, ∑ b ∈ s, (if y ∈ 𝔰.box b.Y b.U then n b else 0) = 0) : ∑ b ∈ s, n b * (J b.Y * ∏ v, m v (b.U v)) = 0 := by
  refine Kron.sum_eq_zero_of_local (fun b _ => (hJ.mul_const (∏ v, m v (b.U v))).const_mul (n b : A)) (fun b _ => b.hY) fun y => ?_
  by_cases h : idem (wild p K) • (y - 1) = 0; swap
  · refine (s.eventually_all.2 fun b _ => ?_).mono fun _ => Finset.sum_eq_zero
    by_cases k : y ∈ b.Y; swap; simp [k]
    filter_upwards [Kron.eventually_isTest (b.hY.2.mem_nhds k),
      Kron.eventually_isTest (((continuous_sub_right (1 : Mat K N N)).const_smul (idem (wild p K))).continuousAt.eventually_ne h)] with W a c
    simp [su W (a.mono b.hY.3) c.3]
  have fix : sl (wild p K) y = y := by rw [smul_sub, sub_eq_zero] at h; rw [sl, ← h, ← add_smul, idem_add_compl, one_smul]
  have key (t : Finset P) (g : ∀ v, GL (Fin N) (𝒦 v)) : ∑ b ∈ s, (if y ∈ b.Y ∧ ∀ v ∉ t, g v ∈ b.U v then n b * ∏ v ∈ t, m v (b.U v) else 0) = 0 := by
    induction t using Finset.induction_on generalizing g with
    | empty =>
      obtain ⟨f, -, a, b⟩ := exists_mk N 𝔰
      simpa [mem_box, a, b, fix, Units.val_inj] using congrArg (Int.cast (R := A)) (rel (f (y, g)))
    | insert u t nu ih =>
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((hm u).sum_eq_zero (s := s) (fun b _ => b.hU u)
        (fun b => if y ∈ b.Y ∧ ∀ v ∉ insert u t, g v ∈ b.U v then n b * ∏ v ∈ t, m v (b.U v) else 0) fun x => (Finset.sum_congr rfl fun b _ => ?_).trans (ih (update g u x)))
      · rw [Finset.prod_insert nu, smul_eq_mul]; split_ifs <;> ring
      · rw [← ite_and]; refine if_congr ?_ rfl rfl
        rw [forall_update_iff g fun v x => v ∉ t → x ∈ b.U v]; simp [nu, and_left_comm]
  exact .of_forall fun W => by simpa [Finset.mul_sum, mul_left_comm (J W)] using congrArg (J W * ·) (key .univ 1)

theorem test_move (h : Kron.IsTest (invOn N S) Y) (T γ) : Kron.IsTest (invOn N S) (move T γ '' Y) := h.image (moveHomeo T γ) fun _ => (move_invOn γ).2

def ra (v : P) : GeneralLinearOver K N →* GL (Fin N) (𝒦 v) := (GeneralLinearGroup.map (𝔰.X.π v)).comp rat

variable (u) in
theorem move_box (b : Box 𝒦 N S) (γ) : ∃ c : Box 𝒦 N S, move {𝔰.X.pl u}ᶜ γ '' 𝔰.box b.Y b.U = 𝔰.box c.Y c.U ∧ c.Y = move (wild p K)ᶜ γ '' b.Y ∧ c.U u = b.U u ∧
    ∀ v ≠ u, (ra 𝔰 v γ.2 * · * (ra 𝔰 v γ.1)⁻¹) ⁻¹' c.U v = b.U v := by
  obtain ⟨r, hr⟩ : ∃ r : ∀ v, GeneralLinearOver K N → GL (Fin N) (𝒦 v), ∀ v g, r v g = if v = u then 1 else ra 𝔰 v g := ⟨_, fun _ _ => rfl⟩
  have e (v g) : lo 𝔰 v (part {𝔰.X.pl u}ᶜ (rat g)).val = (r v g).val := by by_cases h : v = u <;> simp [lo_part, hr, h]; rfl
  have bij (T) : Bijective (move T γ) := (moveHomeo T γ).bijective
  refine ⟨⟨_, fun v => (r v γ.2 * · * r v γ.1⁻¹) '' b.U v, test_move b.hY _ γ, fun v => (b.hU v).image ((Homeomorph.mulLeft _).trans (.mulRight _)) (Set.mapsTo_univ _ _)⟩,
    Set.ext ((bij {𝔰.X.pl u}ᶜ).2.forall.2 fun y => ?_), rfl, by simp [hr], fun v n => by ext; simp [hr, n]⟩
  have : sl (wild p K) (move {𝔰.X.pl u}ᶜ γ y) = move (wild p K)ᶜ γ (sl (wild p K) y) := component_ext₂ fun w => by
    simp only [move, component_slice, map_mul, cp_part_eq_ite]
    by_cases h : w ∈ wild p K; simp [h]
    simp [h, show w ≠ 𝔰.X.pl u from fun e => h ((mem_wild 𝔰).2 ⟨u, e.symm⟩)]
  simp only [(bij _).1.mem_set_image, mem_box, this, Set.exists_mem_image]
  simp only [move, map_mul, e, Units.val_mul, Units.mul_left_inj, Units.mul_right_inj]

variable {𝔰} {L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}} (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u)) {V : Set (GL (Fin N) (𝒦 u))}
include hL

theorem at_box : L.box (𝔰.box Y U) V = if 1 ∈ U u then 𝔰.box Y (update U u V) else ∅ := by
  have e (g) : lo 𝔰 u (L.inc g).val = g.val := congrArg Units.val ((DFunLike.congr_fun hL _).symm.trans (L.loc_inc g))
  have a (g y) : sl (wild p K) (L.put g y) = sl (wild p K) y := component_ext₂ fun w => by
    simp only [component_slice, At.put, cp_idem_smul_add_eq_ite]
    by_cases h : w ∈ wild p K; simp [h]
    simp [show w ≠ 𝔰.X.pl u from fun e => h ((mem_wild 𝔰).2 ⟨u, e.symm⟩)]
  have b (g y) : lo 𝔰 u (L.put g y) = g.val := by rw [At.put, lo_mix]; simp [e]
  have c (g y v) (n : ¬ v = u) : lo 𝔰 v (L.put g y) = lo 𝔰 v y := by rw [At.put, lo_mix]; simp [n]
  have d (g y) : L.put g y = y ↔ lo 𝔰 u y = g.val := ⟨fun h => by rw [← h, b], fun h => sl_ext 𝔰 (a g y) ((and_forall_ne u).1 ⟨by rw [b, h], c g y⟩)⟩
  ext y
  have m (y : Mat K N N) (U) := (mem_box 𝔰 (y := y) (Y := Y) (U := U)).trans (and_congr_right' (and_forall_ne u).symm)
  simp +contextual [At.box, m, a, b, c, d, Units.val_inj, eq_comm (a := (1 : SquareMatrix₁₃ N (𝒦 u)))]
  exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨b, a, d, c⟩, fun ⟨b, a, d, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩

theorem dist_at (le : wild p K ⊆ S) {M : Type} [AddCommGroup M] {m : Set (Mat K N N) → M} (h : Kron.IsDist (invOn N S) m) (hV : Kron.IsTest .univ V) :
    Kron.IsDist (invOn N S) fun Y => m (L.box Y V) := by
  have un (Y Z) : L.box (Y ∪ Z) V = L.box Y V ∪ L.box Z V := Set.ext fun _ => or_and_right
  have t {Y} (hY : Kron.IsTest (invOn N S) Y) : Kron.IsTest (invOn N S) (L.box Y V) := by
    obtain ⟨Z, a, b, c⟩ := hY.1.induction_on (p := fun C => ∃ Z, C ⊆ Z ∧ Z ⊆ Y ∧ Kron.IsTest (invOn N S) (L.box Z V)) ⟨∅, by simp [At.box, Kron.IsTest.empty]⟩
      (fun _ _ l => .imp fun _ => .imp_left l.trans) (fun _ _ ⟨Z, a, b, c⟩ ⟨W, d, e, f⟩ => ⟨_, Set.union_subset_union a d, Set.union_subset b e, un Z W ▸ c.union f⟩) fun y m => by
        obtain ⟨b, m, s⟩ := box_cover 𝔰 le Y hY y m
        refine ⟨_, nhdsWithin_le_nhds ((test_box 𝔰 b.hY b.hU).2.mem_nhds m), _, subset_rfl, s, ?_⟩
        rw [at_box hL]; split_ifs
        exacts [test_box 𝔰 b.hY ((forall_update_iff b.U fun _ => Kron.IsTest .univ).2 ⟨hV, fun v _ => b.hU v⟩), .empty]
    rwa [a.antisymm b]
  exact fun Y Z a b d => (congrArg m (un Y Z)).trans (h _ _ (t a) (t b) (Set.disjoint_left.2 fun _ x y => Set.disjoint_left.1 d x.1 y.1))

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
