import Gln.GaussianModel.Cohomology.State.Koszul
import Gln.GaussianModel.Cohomology.GenericBundles.Defs
import Gln.GaussianModel.Cohomology.Formula.Basic
import Gln.GaussianModel.Cohomology.Formula.ApproximateHomomorphisms

noncomputable section

namespace GaussianCohomology.State
open GaussianFoundations GaussianFoundations.Laurent Formula Angles Filter Topology
variable {k R N J ι : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Norm N] [Neumann N] {l : Filter ι}

def LimsupLE (l : Filter ι) (u : ι → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ x in l, u x ≤ a + ε

namespace LimsupLE
variable {u v : ι → ℝ} {a b c : ℝ}

theorem of_tendsto (h : Tendsto u l (𝓝 a)) : LimsupLE l u a := fun _ p => h.eventually_le_const (by linarith)

theorem mono (h : LimsupLE l u a) (e : ∀ x, v x ≤ u x) (le : a ≤ b) : LimsupLE l v b := fun ε p => (h ε p).mono fun x _ => by linarith [e x]

theorem add (h : LimsupLE l u a) (h' : LimsupLE l v b) : LimsupLE l (fun x => u x + v x) (a + b) := fun ε p => by
  filter_upwards [h _ (half_pos p), h' _ (half_pos p)] with x _ _; linarith

theorem const_mul (h : LimsupLE l u a) (p : 0 ≤ c) : LimsupLE l (c * u ·) (c * a) := fun ε q => by
  obtain ⟨δ, d, e⟩ := exists_pos_mul_lt q c
  exact (h δ d).mono fun x _ => by nlinarith

theorem le [l.NeBot] (h : LimsupLE l u a) (t : Tendsto u l (𝓝 b)) : b ≤ a := le_of_forall_pos_le_add fun ε p => le_of_tendsto t (h ε p)

end LimsupLE

variable {S : Set Site} {z : J → R} {f : R} {U V : Submodule R R}

variable (k R) in
def lyingAlg (S : Set Site) : Subalgebra k R := { (lying R S).toSubsemiring with algebraMap_mem' c := Lies.of_fixed (RamanujanBound.smul_algebraMap · c) }

variable (k S z) in
def homAlg : Subalgebra k R := lyingAlg k R S ⊓ .centralizer k (.range z)

theorem mem_homAlg : f ∈ homAlg k S z ↔ Lies S f ∧ ∀ j, Commute (z j) f := and_congr_right' Set.forall_mem_range

omit [Norm N] [Neumann N] in
theorem commute_words {z : J → N} {Λ : Set N} {f : N} (a : ∀ j, Commute (z j) f) (b : ∀ x ∈ Λ, Commute x f) : ∀ x ∈ words z Λ, Commute x f := fun _ m =>
  (words_le (B := .centralizer {f}) (by rintro j _ rfl; exact (a j).symm) (by rintro x h _ rfl; exact (b x h).symm) m f rfl).symm

theorem keeps_of_hom (m : f ∈ homAlg k S z) (h : Definable (ratWords S z) U) : f ∈ keeping U :=
  h.keeps (commute_words (mem_homAlg.1 m).2 fun _ l => (Apart.commute ⟨S, m.1, l⟩).symm)

theorem formula_copy (g : Laurent.Sym) {x y : R} {M ε : ℝ} (h : IsFormula (ratWords (g '' S) (g • z)) U V)
    (m : Moderate (ratWords (g '' S) (g • z)) (g • x) (g • y) M ε U V) : letI j := MulSemiringAction.toRingHom _ R g⁻¹
    IsFormula (ratWords S z) (along j U) (along j V) ∧ Moderate (ratWords S z) x y M ε (along j U) (along j V) := by
  let j (g : Laurent.Sym) := MulSemiringAction.toRingHom _ R g
  have mem (g : Laurent.Sym) (S) (z : J → R) : ∀ b ∈ ratWords S z, j g b ∈ ratWords (g '' S) (g • z) :=
    words_le (B := (ratWords _ _).comap (j g)) (arrow_mem_words (g • z) _) fun b l => mem_words (by simpa [j, Equiv.image_compl] using Lies.image l g)
  refine ⟨h.along (by simpa [j] using mem g⁻¹ (g '' S) (g • z)), fun W d a b => ?_⟩
  have inv (g W) : along (j g⁻¹) (along (j g) W) = W := by rw [along_along, show (j g⁻¹).comp (j g) = .id R by ext; simp [j], along_id]
  have d' := d.along (mem g S z)
  have := m _ d' (inv g⁻¹ V ▸ along_mono a) (inv g⁻¹ U ▸ along_mono b)
  have e {A C} (a : Definable (ratWords (g '' S) (g • z)) A) (c : Definable (ratWords (g '' S) (g • z)) C) (x : R) :
      exc (img A (g • x)) C = exc (img (along (j g⁻¹) A) x) (along (j g⁻¹) C) := by
    rw [← ((a.mono le_top).img (Subring.mem_top _)).relDim_along (j := j g⁻¹) c, along_img]; simp [j]
  simpa only [e h.top d', e d' h.bot, inv] using this

variable {r L : ℕ} (K : GenericBundleRepresentationTester k R r L) {n : ℕ}

theorem e_mem (a) : K.e a ∈ homAlg k K.S K.z := mem_homAlg.2 ⟨K.lies_e a, (K.commute_e · a)⟩
theorem x_mem (s) : K.x s ∈ homAlg k K.S K.z := mem_homAlg.2 ⟨K.lies_x s, (K.commute_x · s)⟩
theorem pos_mem : K.pos ∈ homAlg k K.S K.z := mem_homAlg.2 ⟨(lies_prod.1 (lies_prod.1 K.rep.lies).2).1, K.rep.commute_x⟩
theorem neg_mem : K.neg ∈ homAlg k K.S K.z := mem_homAlg.2 ⟨(lies_prod.1 (lies_prod.1 K.rep.lies).2).2, K.rep.commute_y⟩

structure Obeys (n : ℕ) (ω : R → N) : Prop where
  add (f g : R) : ω (f + g) = ω f + ω g
  mul {f g : R} : f ∈ homAlg k K.S K.z → g ∈ homAlg k K.S K.z → ω f * ω g = ω (f * g)
  rel : ‖ω (K.e 1)‖ ≤ ‖ω K.pos‖ + ‖ω K.neg‖
  onto {a : ℕ} : a ≤ n → ∃ y : Fin (r + 1) → N, ∑ s, y s * ω (K.e a * K.x s) = ω (K.e (a + 1))

variable {K} in
theorem Obeys.near {ω : R → N} (h : Obeys K n ω) (long : n < L) {c : ι → ℝ} {p q : ι → R} (pos : ∀ x, 0 < c x) (dim : Tendsto (fun x => c x * ‖p x * q x‖) l (𝓝 ‖ω 1‖))
    (formula : ∀ ε > 0, ∀ᶠ x in l, ∃ U V, Presents U V (p x) (q x) ∧ IsFormula (ratWords K.S K.z) U V ∧ Moderate (ratWords K.S K.z) K.pos K.neg 6 (ε / c x) U V)
    (rank : ∀ {μ ν : Type} [Fintype μ] [Fintype ν] (F : Matrix μ ν R), (∀ a b, F a b ∈ homAlg k K.S K.z) →
      LimsupLE l (fun x => c x * mrank (F.map (p x * · * q x))) (mrank (F.map ω))) {a : ℕ} (small : a < n) (j : ℕ) :
    LimsupLE l (fun x => c x * defectAt (p x * · * q x) K.e K.x a j) 0 := by
  obtain ⟨ω, rfl⟩ : ∃ ω' : R →+ N, ω' = ω := ⟨.mk' ω h.add, rfl⟩
  have up {f} (m : f ∈ homAlg k K.S K.z) : LimsupLE l (fun x => c x * ‖p x * f * q x‖) ‖ω f‖ := by
    simpa [mrank_unique] using rank (.of fun _ _ : Unit => f) fun _ _ => m
  have down {f} (m : f ∈ homAlg k K.S K.z) (i : f * f = f) : LimsupLE l (fun x => -(c x * ‖p x * f * q x‖)) (-‖ω f‖) := by
    have m' := sub_mem (one_mem _) m
    have := Neumann.add (e := ω f) (f := ω (1 - f)) (by rw [h.mul m m, i]) (by rw [h.mul m' m', (IsIdempotentElem.one_sub i).eq])
      (by rw [h.mul m m']; simp [mul_sub, i]) (by rw [h.mul m' m]; simp [sub_mul, i])
    rw [← map_add, add_sub_cancel] at this
    refine ((up m').add (.of_tendsto dim.neg)).mono (fun x => ?_) (by linarith)
    have := norm_add_le (p x * f * q x) (p x * (1 - f) * q x)
    rw [← add_mul, ← mul_add, add_sub_cancel, mul_one] at this
    nlinarith [pos x]
  have step (a) := Step.of (K.homs.idem.idem (a + 1)).eq (K.homs.next a) K.homs.commute
  have ex (a s) := mul_mem (e_mem K a) (x_mem K s)
  have rel : LimsupLE l (fun x => c x * (‖p x * K.e 1 * q x‖ - (‖p x * K.pos * q x‖ + ‖p x * K.neg * q x‖))) 0 :=
    ((up (e_mem K 1)).add ((down (pos_mem K) K.rep.idem_x).add (down (neg_mem K) K.rep.idem_y))).mono (fun x => by linarith) (by linarith [h.rel])
  have syz (a) (m : a ∈ Finset.range n) : LimsupLE l (fun x => c x * (mrank (linear (into r) fun s => p x * (K.e a * K.x s) * q x) + ‖p x * K.e (a + 2) * q x‖ -
      Fintype.card (Wedge (Fin (r + 1)) r) * ‖p x * K.e (a + 1) * q x‖)) 0 := by
    have := rank (linear (into r) fun s => K.e a * K.x s) fun _ _ => by rw [linear, Matrix.of_apply]; exact sum_mem fun s _ => zsmul_mem (ex a s) _
    have e (x) := linear_map ((AddMonoidHom.mulRight (q x)).comp (.mulLeft (p x))) (into r) fun s => K.e a * K.x s
    simp only [AddMonoidHom.coe_comp, Function.comp_def, AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft] at e
    simp only [e, linear_map ω] at this
    refine ((this.add (up (e_mem K (a + 2)))).add ((down (e_mem K (a + 1)) (step a).idem).const_mul (Fintype.card (Wedge (Fin (r + 1)) r)).cast_nonneg)).mono
      (fun x => by linarith) ?_
    have s : Step (ω (K.e (a + 1))) (fun s => ω (K.e a * K.x s)) fun s => ω (K.e (a + 1) * K.x s) :=
      ⟨by rw [h.mul (e_mem ..) (e_mem ..), (step a).idem], fun s => by rw [h.mul (ex ..) (e_mem ..), (step a).left],
        fun s => by rw [h.mul (e_mem ..) (ex ..), (step a).right], fun s t => by rw [h.mul (ex ..) (ex ..), h.mul (ex ..) (ex ..), (step a).comm]⟩
    obtain ⟨y, e⟩ := h.onto (a := a + 1) (Finset.mem_range.1 m)
    have := e ▸ le_mrank_last r (Fintype.card_fin _) y fun s => ω (K.e (a + 1) * K.x s)
    have d := s.nonneg r
    unfold defect at d; linarith
  obtain ⟨C, -, H⟩ := K.regular
  let _ : Unique (Wedge (Fin (r + 1)) (r + 1)) := ⟨⟨.univ, by simp⟩, fun T => Subtype.ext (T.1.eq_univ_of_card (by simp [T.2]))⟩
  intro ε ep
  obtain ⟨δ, dp, lt⟩ := exists_pos_mul_lt ep (C * (Fintype.card (Finset (Fin (r + 1))) + 2 * Fintype.card (Wedge (Fin (r + 1)) r) + 1) ^ L *
    (Fintype.card (Finset (Fin (r + 1))) + Fintype.card (Wedge (Fin (r + 1)) j) + Fintype.card (Wedge (Fin (r + 1)) (j + 1))))
  filter_upwards [formula δ dp, rel δ dp, (eventually_all_finset _).2 fun a m => syz a m δ dp] with x ⟨U, V, pr, fo, mo⟩ rel syz
  simp only [zero_add, ← le_div_iff₀' (pos x), sub_le_iff_le_add'] at rel syz
  have := H (div_pos dp (pos x)).le fo pr mo rel (isPiece r) (L' := n + 1) long (fun a l => syz a (by simp; omega)) (isPiece j) a (by omega)
  rw [← mul_div_assoc] at this
  rw [zero_add, ← le_div_iff₀' (pos x), defectAt, defect]
  linarith [div_le_div_of_nonneg_right lt.le (pos x).le]

end GaussianCohomology.State
