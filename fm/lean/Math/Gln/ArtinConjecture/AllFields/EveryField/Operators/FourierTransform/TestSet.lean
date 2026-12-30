import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.BoundedMatrices
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsTest)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem ev_ext)
open ArtinSoluble.L.Op (away)
variable {K C : Type} [Field K] [NumberField K] [Field C] [CharZero C] {p j a b N n m : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {T T' : Set (Pl K)} {r : ℚ}

def adelicBall (T : Set (Pl K)) (r : ℚ) : AddSubgroup (Mx (Af K) a b) where
  carrier := {x | ∀ i k, ∀ v ∈ T, val v (x i k) ≤ v.valuation K r}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h h' i k v m := Valuation.map_add_le _ (h i k v m) (h' i k v m)

def al : Mx K a b →+ Mx (Af K) a b := (algebraMap K (Af K)).toAddMonoidHom.mapMatrix
theorem toAdelic_eq_map (x : Mx K a b) : al x = x.map (algebraMap K (Af K)) := rfl
theorem mem_adelicBall {x : Mx (Af K) a b} : x ∈ adelicBall T r ↔ ∀ i k, ∀ v ∈ T, val v (x i k) ≤ v.valuation K r := .rfl
theorem toAdelic_mem_adelicBall_iff {x : Mx K a b} : al x ∈ adelicBall T r ↔ x ∈ ball T r := by simp only [mem_adelicBall, toAdelic_eq_map, Matrix.map_apply, val_alg]; rfl

theorem exists_near (n0 : n ≠ 0) (y : Mx (Af K) a b) : ∃ x, ∀ T, al x - y ∈ adelicBall T n := by
  choose x h using fun i => ArtinSoluble.Z.K.Ad.approx_box (y i) (m := (n : K)) (Nat.cast_ne_zero.2 n0)
  exact ⟨.of x, fun T i k v _ => by rw [Rat.cast_natCast]; exact ArtinSoluble.Z.K.Ad.mem_box.1 (h i) k v trivial⟩

theorem chineseRemainder_ball (n0 : n ≠ 0) (d : T ⊆ T'ᶜ) (y : Mx K a b) : ∃ x ∈ ball T n, x - y ∈ ball T' n := by
  obtain ⟨x, h⟩ := exists_near n0 (idem T' • al y)
  refine ⟨x, toAdelic_mem_adelicBall_iff.1 fun i k v m => ?_, toAdelic_mem_adelicBall_iff.1 fun i k v m => ?_⟩
  · simpa [val_eq, ev_idem, show v ∉ T' from d m] using h _ i k v m
  · simpa [val_eq, ev_idem, m] using h _ i k v m

theorem closure_divOn : AddSubgroup.closure (divOn a b T n) = adelicBall T n := by
  rw [← (adelicBall T n).closure_eq]
  refine congrArg _ (Set.ext fun x => forall₂_congr fun i k => exists_eq_mul.trans (forall_congr' fun v => ?_))
  by_cases m : v ∈ T <;> simp [val_eq, ev_idem, m]

theorem cs_adele (n0 : n ≠ 0) {f : Mx (Af K) a b → C} {s} (per : ∀ z ∈ adelicBall T n, Periodic f z) (h : HasCosetSum (ball T n) (fun x => f (al x)) s) :
    cosetSum (divOn a b T n) f = s := by
  rw [show ball T n = (adelicBall (a := a) (b := b) T n).comap al from AddSubgroup.ext fun _ => toAdelic_mem_adelicBall_iff.symm] at h
  obtain ⟨F, k, e⟩ := cs_lift h
  obtain rfl : F = f := funext fun y => (exists_near n0 y).elim fun x m => by rw [← cs_eq k (m T), e, ← per _ (m T) y, add_sub_cancel]
  exact k.eq closure_divOn

variable (p) in
theorem big_neBot : (big p).NeBot := by
  have : Tendsto (fun n : ℕ => ordCompl[p] n.factorial) atTop (big p) := tendsto_iInf.2 fun m => tendsto_iInf.2 fun h => tendsto_principal.2 <|
    (eventually_ge_atTop m).mono fun n le => ⟨Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero p)) le) h,
      Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero⟩
  exact this.neBot

variable (K p) in
theorem big_val (m0 : m ≠ 0) : ∀ᶠ n : ℕ in big p, n ≠ 0 ∧ ∀ v ∉ wild p K, v.valuation K n ≤ v.valuation K m := by
  obtain ⟨i, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.1.ne_one
  refine (big_dvd c).mono ?_
  rintro _ ⟨⟨d, rfl⟩, np⟩
  refine ⟨fun z => np (z ▸ dvd_zero p), fun v h => ?_⟩
  simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, valuation_tame h, one_pow, one_mul]
  exact mul_le_of_le_one_right' (valuation_nat_le v d)

variable {Y : Set (Mat K N N)} {l x : SquareMatrix₁₃ N K}

variable (p) in
theorem big_per {O} (t : IsTest O Y) : ∀ᶠ n : ℕ in big p, ∀ T ⊆ (wild p K)ᶜ, ∀ z ∈ adelicBall T n, ∀ y, y + idem T • z ∈ Y ↔ y ∈ Y := by
  obtain ⟨V, v, le⟩ := compact_open_separated_add_right t.compact t.isOpen le_rfl
  have c : Continuous fun x : Fin N × Fin N → Af K => Matrix.of fun i k => x (i, k) := continuous_matrix fun _ _ => continuous_apply _
  obtain ⟨m, m0, sub⟩ := (ArtinSoluble.Z.K.Ad.hasBasis_box _).mem_iff.1 (c.tendsto' 0 0 rfl v)
  filter_upwards [big_val K p m0] with n h T s
  have this (z : Mat K N N) (k : z ∈ adelicBall T n) : idem T • z ∈ V := sub (a := fun i => idem T * z i.1 i.2) <| ArtinSoluble.Z.K.Ad.mem_box.2 fun i v _ => by
    by_cases m : v ∈ T
    exacts [.trans (by simpa [val_eq, ev_idem, m] using k i.1 i.2 v m) (h.2 v (s m)), by simp [val_eq, ev_idem, m]]
  exact fun z m y => ⟨fun h => le ⟨_, h, _, this _ (neg_mem m), by simp⟩, fun h => le ⟨_, h, _, this z m, rfl⟩⟩

variable (p) in
theorem big_bdd (c : IsCompact Y) : ∀ᶠ n : ℕ in big p, ∀ y ∈ Y, ∀ T ⊆ (wild p K)ᶜ, ∀ x, idem T • y = idem T • al x → x ∈ ball T (n : ℚ)⁻¹ := by
  obtain ⟨m, m0, sub⟩ := ArtinSoluble.Z.K.Ad.exists_subset_box (c.image (f := fun y (i : Fin N × Fin N) => y i.1 i.2) (continuous_pi fun _ => continuous_id.matrix_elem _ _))
  filter_upwards [big_val K p m0] with n h y hy T s x e
  refine toAdelic_mem_adelicBall_iff.1 fun i k v mv => ?_
  have e : ev v (y i k) = ev v (al x i k) := by simpa [ev_idem, mv] using congr(ev v ($e i k))
  have := ArtinSoluble.Z.K.Ad.mem_box.1 (sub ⟨y, hy, rfl⟩) (i, k) v trivial
  rw [Pi.zero_apply, sub_zero, map_inv₀] at this
  rw [val_eq, ← e, Rat.cast_inv, Rat.cast_natCast, map_inv₀]
  exact this.trans (inv_anti₀ (zero_lt_iff.2 (by simp [h.1])) (h.2 v (s mv)))

variable (p j) in
def qt (l x : SquareMatrix₁₃ N K) : Mat K N N := idem (wild p K) • 1 + idem (wild j K) • al x + idem (wild (p * j) K)ᶜ • al l

variable (C p j Y) in
def den (l ξ : SquareMatrix₁₃ N K) : C := if qt p j l ξ⁻¹ ∈ Y then nd C j ξ ^ N else 0

theorem den_ne (h : den C p j Y l x ≠ 0) : qt p j l x⁻¹ ∈ Y := (ite_ne_right_iff.1 h).1

theorem compl_wild_mul_subset_left : (wild (p * j) K)ᶜ ⊆ (wild p K)ᶜ := by simp [MayerVietoris₅.wild_mul]
theorem compl_wild_mul_subset_right : (wild (p * j) K)ᶜ ⊆ (wild j K)ᶜ := by simp [MayerVietoris₅.wild_mul]

variable (p j n Y) in
structure Lev : Prop where
  ne : n ≠ 0
  per : ∀ T ⊆ (wild p K)ᶜ, ∀ z ∈ adelicBall T n, ∀ y, y + idem T • z ∈ Y ↔ y ∈ Y
  pT {z} : z ∈ ball (wild (p * j) K)ᶜ n → ∀ l x, qt p j (l + z) x ∈ Y ↔ qt p j l x ∈ Y
  pJ {z} : z ∈ ball (wild j K) n → ∀ l x, qt p j l (x + z) ∈ Y ↔ qt p j l x ∈ Y
  bT {l x : SquareMatrix₁₃ N K} : qt p j l x ∈ Y → l ∈ ball (wild (p * j) K)ᶜ (n : ℚ)⁻¹
  bJ {l x : SquareMatrix₁₃ N K} : qt p j l x ∈ Y → x ∈ ball (wild j K) (n : ℚ)⁻¹
  bI {l x : SquareMatrix₁₃ N K} : qt p j l x ∈ Y → x⁻¹ ∈ ball (wild j K) (n : ℚ)⁻¹
  det {l x : SquareMatrix₁₃ N K} : qt p j l x ∈ Y → x.det ≠ 0

theorem Lev.den_add (h : Lev p j n Y) {z} (m : z ∈ ball (wild (p * j) K)ᶜ n) (l) : den C p j Y (l + z) = den C p j Y l := funext fun _ => by simp only [den, h.pT m]

theorem Lev.sch_den_of_lev (h : Lev p j n Y) (l) : IsSchwartzOfLevel j (dirs K N N) (n ^ 3 * j) (den C p j Y l) := by
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne
  have j0 := NeZero.ne (j : ℚ)
  have u {ξ : SquareMatrix₁₃ N K} (m : qt p j l ξ⁻¹ ∈ Y) : IsUnit ξ.det := Matrix.isUnit_nonsing_inv_det_iff.1 (h.det m).isUnit
  have key {δ ξ : SquareMatrix₁₃ N K} (s : δ ∈ ball (wild j K) (n ^ 3 * j)) (m : qt p j l ξ⁻¹ ∈ Y) : den C p j Y l (ξ + δ) = den C p j Y l ξ := by
    have s := ball_mul (h.bJ m) s
    obtain ⟨c, hc, e, d⟩ := near_one (C := C) (ball_le s (n ^ 2) (by push_cast; field_simp))
    have k : c * ξ⁻¹ + c * (ξ⁻¹ * δ) * ξ⁻¹ = ξ⁻¹ := by rw [← add_mul, ← mul_one_add, e, one_mul]
    rw [show ξ + δ = ξ * (1 + ξ⁻¹ * δ) by rw [mul_one_add, Matrix.mul_nonsing_inv_cancel_left _ _ (u m)], den, den, if_pos m, map_mul, d, mul_one, if_pos]
    rwa [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv e, ← h.pJ (ball_le (ball_mul (ball_mul hc s) (h.bJ m)) j (by field_simp)), k]
  refine isSchwartzOfLevel_of_periodic_of_bounded (mul_ne_zero (pow_ne_zero _ n0) (NeZero.ne _)) (fun δ s ξ => ?_) fun ξ z => ?_
  · by_cases m : qt p j l ξ⁻¹ ∈ Y; · exact key s m
    by_cases m' : qt p j l (ξ + δ)⁻¹ ∈ Y
    exacts [by rw [← key (neg_mem s) m', add_neg_cancel_right], by rw [den, den, if_neg m, if_neg m']]
  · simpa only [ξ.nonsing_inv_nonsing_inv (u (den_ne z))] using ball_le (t := (n ^ 3 * j : ℚ)⁻¹) (h.bI (den_ne z)) (n ^ 2 * j) (by push_cast; field_simp)

variable (cop : ¬ p ∣ j)
include cop

theorem sub_J : wild j K ⊆ (wild p K)ᶜ := MayerVietoris₅.wild_coprime (hp.out.coprime_iff_not_dvd.2 cop)

theorem ball_split : ball (a := a) (b := b) (wild p K)ᶜ r = ball (wild (p * j) K)ᶜ r ⊓ ball (wild j K) r := AddSubgroup.ext fun _ =>
  ⟨fun h => ⟨ball_sub h compl_wild_mul_subset_left, ball_sub h (sub_J cop)⟩, fun h i k v m => (em _).elim (h.2 i k v) fun n => h.1 i k v (by rw [MayerVietoris₅.wild_mul]; exact not_or.2 ⟨m, n⟩)⟩

theorem idem_smul_qt_eq_idem_smul_al : idem (wild j K) • qt p j l x = idem (wild j K) • al x ∧ idem (wild (p * j) K)ᶜ • qt p j l x = idem (wild (p * j) K)ᶜ • al l := by
  constructor <;> refine Matrix.ext fun i k => ev_ext fun v => ?_ <;> by_cases a : v ∈ wild j K <;> by_cases b : v ∈ wild p K <;>
    first | exact (sub_J cop a b).elim | simp [qt, ev_idem, MayerVietoris₅.wild_mul, a, b]

theorem det_ne_zero_of_qt_mem_dom (h : qt p j l x ∈ dom p j K N) : x.det ≠ 0 := fun z => by
  obtain ⟨v, m⟩ := EpsilonCharacter.wild_nonempty j K
  have e := congrArg (·.map (ev v)) (idem_smul_qt_eq_idem_smul_al cop (l := l) (x := x)).1
  simp only [map_idem_smul, if_pos m] at e
  refine h.1 v (MayerVietoris₅.wild_mul.superset (.inr m)) ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, toAdelic_eq_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, map_zero]

theorem idem_smul_inv_qt_eq_al_inv (d : x.det ≠ 0) : idem (wild j K) • (idem (wild j K) • (qt p j l x - 1) + 1)⁻¹ = idem (wild j K) • al x⁻¹ := by
  obtain ⟨g, rfl⟩ := x.isUnit_iff_isUnit_det.2 d.isUnit
  have : idem (wild j K) • (qt p j l g.val - 1) + 1 = (part (wild j K) (rat g)).val := by rw [val_part', smul_sub, (idem_smul_qt_eq_idem_smul_al cop).1, ← smul_sub, add_comm]; rfl
  rw [this, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv, ← map_inv, ← map_inv, val_part', smul_add, smul_smul, idem_sq, ← smul_add, add_sub_cancel]; rfl

theorem tri_qt_eq_qt_tri (l x : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (w) : tri (qt p j l.1 x.1, qt p j l.2 x.2) (idem (wild p K)ᶜ • al w) = qt p j (tri l w) (tri x w) := by
  have : idem (wild p K)ᶜ = idem (wild j K) + idem (wild (p * j) K)ᶜ := ev_ext fun v => by
    by_cases a : v ∈ wild j K <;> by_cases b : v ∈ wild p K <;> first | exact (sub_J cop a b).elim | simp [ev_idem, MayerVietoris₅.wild_mul, a, b]
  simp only [qt, toAdelic_eq_map, tri_map, ← tri_one, tri_smul, tri_add, smul_zero, zero_add, this, add_smul]; rfl

theorem big_lev (t : IsTest (dom p j K N) Y) : ∀ᶠ n in big p, Lev p j n Y := by
  filter_upwards [big_val K p one_ne_zero, big_per p t, big_bdd p t.1, big_bdd p (t.1.image_of_continuousOn (MayerVietoris₅.continuousOn_xi.mono t.3))] with n z per bd bi
  refine ⟨z.1, per, fun m l x => ?_, fun m l x => ?_, fun m => bd _ m _ compl_wild_mul_subset_left _ (idem_smul_qt_eq_idem_smul_al cop).2, fun m => bd _ m _ (sub_J cop) _ (idem_smul_qt_eq_idem_smul_al cop).1,
    fun m => bi _ ⟨_, m, rfl⟩ _ (sub_J cop) _ (idem_smul_inv_qt_eq_al_inv cop (det_ne_zero_of_qt_mem_dom cop (t.3 m))), fun m => det_ne_zero_of_qt_mem_dom cop (t.3 m)⟩
  · rw [← per _ compl_wild_mul_subset_left _ (toAdelic_mem_adelicBall_iff.2 m) (qt p j l x), qt, qt, map_add, smul_add, ← add_assoc]
  · rw [← per _ (sub_J cop) _ (toAdelic_mem_adelicBall_iff.2 m) (qt p j l x), qt, qt, map_add, smul_add, ← add_assoc, add_right_comm]

variable (K C N) in
theorem eventually_big_sch_mono (r) : ∀ᶠ n : ℕ in big p, ∀ f : _ → C, IsSchwartzOfLevel j (dirs K N N) r f → IsSchwartzOfLevel j (dirs K N N) n f := by
  obtain ⟨m, h⟩ := ((small_pow j).eventually (small_mem j r⁻¹)).exists
  refine (big_dvd (m := j ^ m) (mt hp.out.dvd_of_dvd_pow cop)).mono ?_
  rintro _ ⟨⟨d, rfl⟩, np⟩ f s
  exact s.mono (Nat.cast_ne_zero.2 fun z => np (z ▸ dvd_zero p)) (by rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm]; exact mul_mem h (natCast_mem _ _))

end ArtinAllFields.EF.Op.FourierTransform₂
