import Gln.GaussianModel.AllRanks.Variety.AmbientSpace
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Set

variable {K F R R' I : Type} [OpField K] [OpField F] [OpField R] [OpField R'] {ε ω : ℝ}

structure IsSub (S : Subring F) : Prop where
  closed : IsClosed (S : Set F)
  inv {u : Fˣ} : ↑u ∈ S → ↑u⁻¹ ∈ S

def field (s : Set F) : Subring F := sInf {S | IsSub S ∧ s ⊆ S}

theorem subset_field (s : Set F) : s ⊆ field s := fun _ m => Subring.mem_sInf.2 fun _ h => h.2 m

theorem field_le {s : Set F} {S} (h : IsSub S) (l : s ⊆ S) : field s ≤ S := sInf_le ⟨h, l⟩

theorem isSub_field (s : Set F) : IsSub (field s) :=
  ⟨by rw [field, Subring.coe_sInf]; exact isClosed_biInter fun _ h => h.1.1, fun m => Subring.mem_sInf.2 fun _ h => h.1.2 (field_le h.1 h.2 m)⟩

theorem field_mono {s t : Set F} (l : s ⊆ t) : field s ≤ field t := field_le (isSub_field t) (l.trans (subset_field t))

theorem isometry_hom (φ : F →+* R) : Isometry φ := AddMonoidHomClass.isometry_of_norm φ (norm_hom φ)

theorem IsSub.comap {S : Subring R} (h : IsSub S) (φ : F →+* R) : IsSub (S.comap φ) := ⟨h.1.preimage (isometry_hom φ).continuous, fun {u} => h.2 (u := u.map φ.toMonoidHom)⟩

theorem isSub_range (φ : F →+* R) : IsSub φ.range := ⟨(isometry_hom φ).isClosedEmbedding.isClosed_range, fun {u} ⟨a, e⟩ => by
  obtain ⟨v, rfl⟩ : IsUnit a := by rw [isUnit_iff_rank, ← norm_hom φ, e, ← isUnit_iff_rank]; simp
  exact Units.ext (u := v.map φ.toMonoidHom) e ▸ ⟨v.inv, rfl⟩⟩

theorem isSub_eq (φ ψ : F →+* R) : IsSub (φ.eqLocus ψ) := ⟨isClosed_eq (isometry_hom φ).continuous (isometry_hom ψ).continuous,
  fun {u} e => congrArg Units.inv (Units.ext (u := u.map φ.toMonoidHom) (v := u.map ψ.toMonoidHom) e)⟩

variable (c : K →+* R)

def weight (ω : ℝ) (v : R) : ℝ := ⨅ a, ‖a‖ + ‖v - v * c a‖ / |ω|

variable {c} {u v h z : R}

theorem weight_le (a) : weight c ω v ≤ ‖a‖ + ‖v - v * c a‖ / |ω| := ciInf_le ⟨0, forall_mem_range.2 fun _ => by positivity⟩ a

theorem weight_le_rank : weight c ω v ≤ ‖v‖ / |ω| := by simpa using weight_le (c := c) 0

theorem weight_left : weight c ω (u * v) ≤ weight c ω v := le_ciInf fun a => by grw [weight_le a, mul_assoc, ← mul_sub, rank_mul_le_right]

theorem weight_const (b) : weight c ω (v * c b) ≤ ‖b‖ := by
  obtain ⟨w, e⟩ := OpField.regular b
  grw [weight_le (w * b), mul_assoc, ← map_mul, ← mul_assoc b, e, rank_quasi_mul e]; simp

theorem weight_add : weight c ω (u + v) ≤ weight c ω u + weight c ω v := le_ciInf_add_ciInf fun a b => by
  obtain ⟨y, e, f, l⟩ := exists_gcd_left a b
  have : u + v - (u + v) * c y = (u - u * c a + (v - v * c b)) * (1 - c y) := by
    simp only [mul_one_sub, add_mul, sub_mul, mul_assoc, ← map_mul, e, f]; abel
  grw [weight_le y, this, rank_mul_le_left, norm_add_le, l]; exact le_of_eq (by ring)

theorem weight_right (b) : weight c ω (v * c b) ≤ weight c ω v := le_ciInf fun a => by
  grw [show v * c b = v * c (a * b) + (v - v * c a) * c b by simp [sub_mul, mul_assoc], weight_add, weight_const, weight_le_rank, rank_mul_le_left, rank_mul_le_left]

theorem weight_sub : weight c ω (u - v) ≤ weight c ω u + weight c ω v := by grw [sub_eq_add_neg, weight_add, ← neg_one_mul, weight_left]

theorem exists_ker (a : K) : ∃ k, a * k = 0 ∧ ‖k‖ = 1 - ‖a‖ := let ⟨w, e⟩ := OpField.regular a
  ⟨1 - w * a, by simp [mul_sub, ← mul_assoc, e], by rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc a, e]), rank_quasi_mul e]⟩

theorem exists_coker (a : K) : ∃ w, (1 - a * w) * a = 0 ∧ ‖1 - a * w‖ = 1 - ‖a‖ := let ⟨w, e⟩ := OpField.regular a
  ⟨w, by simp [sub_mul, e], by rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e]⟩

def Beside (ω : ℝ) (z h : R) : Prop := ∃ p, p ∣ z ∧ ‖p‖ = ω ∧ ‖h * p‖ = ω * ‖h‖

theorem Beside.le : Beside ω z h → ‖h * z‖ ≤ ω * ‖h‖ | ⟨p, ⟨w, e⟩, _, n⟩ => by grw [e, ← mul_assoc, rank_mul_le_left, n]

theorem Beside.abs_le (b : Beside ω z h) (pos : 0 < ω) (rich : ∀ a, ω * (‖a‖ - ε) ≤ ‖z * c a‖) (Φ) : |‖h‖ - ‖Φ‖| ≤ ε + weight c ω (h * z - z * c Φ) := by
  refine sub_le_iff_le_add'.1 (le_ciInf fun a => ?_)
  set v := h * z - z * c Φ with eq
  have small {k} (e : a * k = 0) : ‖h * z * c k - z * c (Φ * k)‖ ≤ ‖v - v * c a‖ := by
    simpa [sub_mul, mul_assoc, ← map_mul, e, eq] using rank_mul_le_left (v - v * c a) (c k)
  suffices ω * (‖h‖ - ‖Φ‖ - ε - ‖a‖) ≤ ‖v - v * c a‖ ∧ ω * (‖Φ‖ - ‖h‖ - ε - ‖a‖) ≤ ‖v - v * c a‖ by
    simp only [← le_div_iff₀' pos, abs_of_pos pos] at this ⊢; grind
  constructor
  · obtain ⟨y, e, f, l⟩ := exists_gcd_left a Φ
    obtain ⟨⟨k, o, n⟩, p, ⟨w, rfl⟩, r, s⟩ := And.intro (exists_ker y) b
    have one := small (k := k) (by rw [← e, mul_assoc, o, mul_zero])
    rw [show Φ * k = 0 by rw [← f, mul_assoc, o, mul_zero], map_zero, mul_zero, sub_zero] at one
    have two := rank_frobenius h p (w * c k)
    have three := rich k
    simp only [mul_assoc] at one two three; nlinarith
  · obtain ⟨k, o, n⟩ := exists_ker a
    nlinarith [small o, rich (Φ * k), rank_sylvester Φ k, b.le, rank_mul_le_left (h * z) (c k), norm_le_insert (h * z * c k) (z * c (Φ * k))]

variable (c) in
structure AreFrames (l : Filter I) (ω : I → ℝ) (z : I → R) : Prop where
  pos (i) : 0 < ω i
  beside (h : R) : ∀ᶠ i in l, Beside (ω i) (z i) h
  rich : ∀ ε > 0, ∀ᶠ i in l, ∀ a, ω i * (‖a‖ - ε) ≤ ‖z i * c a‖

variable (c) in
def error (ω : ℝ) (z h : R) (Φ : K) : ℝ := weight c ω (h * z - z * c Φ)

theorem error_add (Φ Ψ) : error c ω z (u + v) (Φ + Ψ) ≤ error c ω z u Φ + error c ω z v Ψ :=
  weight_add.trans' (congrArg (weight c ω) (by rw [map_add]; noncomm_ring)).le

theorem error_mul (Φ Ψ) : error c ω z (u * v) (Φ * Ψ) ≤ error c ω z u Φ + error c ω z v Ψ :=
  (weight_add.trans (add_le_add (weight_right Ψ) (weight_left (u := u)))).trans' (congrArg (weight c ω) (by rw [map_mul]; noncomm_ring)).le

theorem error_const {Φ} (e : Commute (c Φ) z) : error c ω z (c Φ) Φ ≤ 0 := by simpa [e.eq, error] using weight_le_rank (v := 0) (c := c)

theorem error_inv (u : Rˣ) (Φ Ψ) : error c ω z ↑u⁻¹ Ψ ≤ ‖1 - Φ * Ψ‖ + error c ω z u Φ := by
  grw [error, show ↑u⁻¹ * z - z * c Ψ = ↑u⁻¹ * (z * c (1 - Φ * Ψ) - (u * z - z * c Φ) * c Ψ) by simp [mul_sub, sub_mul, mul_assoc], weight_left, weight_sub,
    weight_const, weight_right]; rfl

theorem error_near (b : Beside ω z (u - v)) (pos : 0 < ω) (Φ) : error c ω z u Φ ≤ ‖u - v‖ + error c ω z v Φ := by
  grw [error, show u * z - z * c Φ = (u - v) * z + (v * z - z * c Φ) by noncomm_ring, weight_add, weight_le_rank, b.le, abs_of_pos pos, mul_div_cancel_left₀ _ pos.ne']; rfl

variable {c' : K →+* R'} {l : Filter I} {ω : I → ℝ} {z : I → R} {z' : I → R'}

variable (c c' l ω z z') in
def Paired (h : R × R') : Prop := ∀ ε > 0, ∀ᶠ i in l, ∃ Φ, error c (ω i) (z i) h.1 Φ ≤ ε ∧ error c' (ω i) (z' i) h.2 Φ ≤ ε

variable (a : AreFrames c l ω z) (b : AreFrames c' l ω z') [l.NeBot]
include a b

theorem Paired.rank {h} (p : Paired c c' l ω z z' h) : ‖h.1‖ = ‖h.2‖ := eq_of_forall_dist_le fun ε q => by
  have q := div_pos q four_pos
  obtain ⟨i, ⟨Φ, _⟩, x, y, r, s⟩ := ((p _ q).and <| (a.beside h.1).and <| (b.beside h.2).and <| (a.rich _ q).and (b.rich _ q)).exists
  have := x.abs_le (a.pos i) r Φ; have := y.abs_le (a.pos i) s Φ
  rw [Real.dist_eq]; grind [error]

theorem exists_hom_of_frames (top : field (Prod.fst '' {h | Paired c c' l ω z z' h}) = ⊤) : ∃ φ : R →+* R', ∀ h, Paired c c' l ω z z' h → φ h.1 = h.2 := by
  have int (n : ℤ) : Paired c c' l ω z z' n := fun ε q => .of_forall fun i => ⟨n,
    by simpa using (error_const (c := c) (Φ := n) (by simpa using Int.cast_commute ..)).trans q.le,
    by simpa using (error_const (c := c') (Φ := n) (by simpa using Int.cast_commute ..)).trans q.le⟩
  have mul {g h} (x : Paired c c' l ω z z' g) (y : Paired c c' l ω z z' h) : Paired c c' l ω z z' (g * h) := fun ε q =>
    ((x _ (half_pos q)).and (y _ (half_pos q))).mono fun i ⟨⟨Φ, _, _⟩, Ψ, _, _⟩ => ⟨_, (error_mul Φ Ψ).trans (by linarith), (error_mul Φ Ψ).trans (by linarith)⟩
  let S : Subring (R × R') := ⟨⟨⟨⟨{h | Paired c c' l ω z z' h}, mul⟩, by simpa using int 1⟩, fun x y ε q =>
    ((x _ (half_pos q)).and (y _ (half_pos q))).mono fun i ⟨⟨Φ, _, _⟩, Ψ, _, _⟩ => ⟨_, (error_add Φ Ψ).trans (by linarith), (error_add Φ Ψ).trans (by linarith)⟩,
    by simpa using int 0⟩, fun x => by simpa using mul (int (-1)) x⟩
  have closed : IsClosed (S : Set (R × R')) := isClosed_of_closure_subset fun h m ε q => by
    obtain ⟨g, x, near⟩ := Metric.mem_closure_iff.1 m _ (half_pos q)
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at near
    filter_upwards [x _ (half_pos q), a.beside (h.1 - g.1), b.beside (h.2 - g.2)] with i ⟨Φ, _, _⟩ r s
    exact ⟨Φ, by linarith [error_near (c := c) r (a.pos i) Φ], by linarith [error_near (c := c') s (a.pos i) Φ]⟩
  let π := (RingHom.fst R R').comp S.subtype
  have iso : Isometry π := .of_dist_eq fun g h => by
    simpa [π, Subtype.dist_eq, dist_eq_norm, Prod.norm_def] using (Paired.rank a b (g - h).2).ge
  have : CompleteSpace S := closed.completeSpace_coe
  have onto : Function.Surjective π := RingHom.range_eq_top.1 <| top_unique <| top ▸ field_le ⟨iso.isClosedEmbedding.isClosed_range, by
    rintro u ⟨⟨⟨_, v⟩, x⟩, rfl⟩
    obtain ⟨v, rfl⟩ : IsUnit v := isUnit_iff_rank.2 ((Paired.rank a b x).symm.trans (isUnit_iff_rank.1 u.isUnit))
    refine ⟨⟨(↑u⁻¹, ↑v⁻¹), fun ε q => ?_⟩, rfl⟩
    have q := div_pos q three_pos
    filter_upwards [x _ q, a.beside u, a.rich _ q] with i ⟨Φ, e, f⟩ r s
    obtain ⟨Ψ, -, n⟩ := exists_coker Φ
    have : ‖u.1‖ - ‖Φ‖ ≤ _ + error c (ω i) (z i) u Φ := le_of_abs_le (r.abs_le (a.pos i) s Φ)
    rw [isUnit_iff_rank.1 u.isUnit] at this
    exact ⟨Ψ, (error_inv u Φ Ψ).trans (by linarith), (error_inv v Φ Ψ).trans (by linarith)⟩⟩ fun _ ⟨h, m, e⟩ => ⟨⟨h, m⟩, e⟩
  let e := RingEquiv.ofBijective π ⟨iso.injective, onto⟩
  exact ⟨((RingHom.snd R R').comp S.subtype).comp e.symm, fun h m => congrArg (·.1.2) (e.symm_apply_apply ⟨h, m⟩)⟩

end FormsAsCovers.Summit.Diagonal.True
