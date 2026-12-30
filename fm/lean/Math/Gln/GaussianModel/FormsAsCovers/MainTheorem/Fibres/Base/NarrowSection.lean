import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.SiuInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits

noncomputable section
namespace FormsAsCovers.Summit.Cover
open Grand.Limit FormsAsCovers.Graph Filter Topology

variable {P : Type} {d : ℕ} [Meets d P] {fast slow g A B G H : P → ℝ} {a b a' b' : ℝ}

variable (fast slow) in
structure ArePencils : Prop where
  convex : IsConvex fast ∧ IsConvex slow
  nonneg : 0 ≤ fast ∧ 0 ≤ slow
  square : cl fast * cl fast = 0 ∧ cl slow * cl slow = 0
  pos : ∃ g : P → ℝ, IsConvex g ∧ 0 < deg (cl fast * cl slow * cl g ^ (d - 1))

variable (fast slow) in
structure HasDegrees (a b : ℝ) (G : P → ℝ) : Prop where
  convex : IsConvex G
  nonneg : 0 ≤ G
  le : ∃ v ∈ units P, G ≤ v + (a • fast + b • slow)

theorem HasDegrees.add : HasDegrees fast slow a b A → HasDegrees fast slow a' b' B → HasDegrees fast slow (a + a') (b + b') (A + B) :=
  fun ⟨c, p, _, m, l⟩ ⟨c', p', _, m', l'⟩ => ⟨c.add c', add_nonneg p p', _, add_mem m m', (add_le_add l l').trans_eq (by module)⟩

theorem HasDegrees.smul {t : ℝ} (z : 0 ≤ t) : HasDegrees fast slow a b A → HasDegrees fast slow (t * a) (t * b) (t • A) :=
  fun ⟨c, p, _, m, l⟩ => ⟨Divisors.smul_mem z c, smul_nonneg z p, _, Submodule.smul_mem _ t m, (smul_le_smul_of_nonneg_left l z).trans_eq (by module)⟩

variable (fast slow) in
structure HasNumbers (a b : ℝ) (G : P → ℝ) : Prop where
  convex : IsConvex G
  nonneg : 0 ≤ G
  le {x} : Nef x → deg (cl G * (cl fast * x)) ≤ b * deg (cl fast * cl slow * x) ∧ deg (cl G * (cl slow * x)) ≤ a * deg (cl fast * cl slow * x) ∧
    deg (cl G * (cl G * x)) ≤ 2 * a * b * deg (cl fast * cl slow * x)

theorem HasNumbers.zero : HasNumbers fast slow 0 0 0 := ⟨.zero, le_rfl, by simp⟩

theorem HasNumbers.smul {t : ℝ} (z : 0 ≤ t) (k : HasNumbers fast slow a b A) : HasNumbers fast slow (t * a) (t * b) (t • A) := by
  refine ⟨Divisors.smul_mem z k.1, smul_nonneg z k.2, fun n => ?_⟩
  obtain ⟨p, q, r⟩ := k.le n
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  exact ⟨by grw [p, mul_assoc t], by grw [q, mul_assoc t], by grw [r]; linarith⟩

theorem continuous_volume (A g : P → ℝ) : Continuous fun t : ℝ => Tests.volume (A + t • g) := by
  simp only [Tests.volume, map_add, map_smul, add_pow, smul_pow, mul_smul_comm, smul_mul_assoc, map_sum]; fun_prop

namespace ArePencils
variable (h : ArePencils fast slow)
include h

theorem deg_mem (k : HasDegrees fast slow a b G) {x} (nef : Nef x) : deg (cl G * x) ∈ Set.Icc 0 (deg ((a • cl fast + b • cl slow) * x)) := by
  obtain ⟨v, m, l⟩ := k.le
  have : deg _ ≤ deg (cl (v + (a • fast + b • slow)) * x) :=
    nef.mono k.1.isDivisor ((IsDivisor.of_unit m).add ((h.1.1.isDivisor.const_mul a).add (h.1.2.isDivisor.const_mul b))) l
  exact ⟨nef.nonneg k.1.isDivisor k.2, by simpa only [map_add, map_smul, cl_unit m, zero_add] using this⟩

theorem numbers (k : HasDegrees fast slow a b G) (z : 0 ≤ a) : HasNumbers fast slow a b G := by
  have p {x} (n : Nef x) : deg (cl G * (cl fast * x)) ∈ Set.Icc 0 (b * deg (cl fast * cl slow * x)) := by
    simpa [add_mul, ← mul_assoc, h.square, mul_comm (cl slow)] using h.deg_mem k (n.cons h.1.1)
  obtain ⟨g, c, pos⟩ := h.pos
  have b0 : 0 ≤ b := nonneg_of_mul_nonneg_left ((p (.pow c _)).1.trans (p (.pow c _)).2) pos
  refine ⟨k.1, k.2, fun {x} n => ?_⟩
  have q : deg (cl G * (cl slow * x)) ≤ a * deg (cl fast * cl slow * x) := by simpa [add_mul, ← mul_assoc, h.square] using (h.deg_mem k (n.cons h.1.2)).2
  refine ⟨(p n).2, q, (h.deg_mem k (n.cons k.1)).2.trans ?_⟩
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
  grw [mul_left_comm (cl fast), mul_left_comm (cl slow), (p n).2, q]; linarith

theorem of_le (k : HasNumbers fast slow a b A) (c : IsConvex B) (z : 0 ≤ B) (l : B ≤ A) : HasNumbers fast slow a b B :=
  have m {x} (n : Nef x) := n.mono c.isDivisor k.1.isDivisor l
  ⟨c, z, fun {x} n => ⟨(m (n.cons h.1.1)).trans (k.le n).1, (m (n.cons h.1.2)).trans (k.le n).2.1,
    (m (n.cons c)).trans (mul_left_comm (cl B) _ x ▸ (m (n.cons k.1)).trans (k.le n).2.2)⟩⟩

theorem more (k : HasNumbers fast slow a b G) (p : 0 ≤ a') (q : 0 ≤ b') (e : A = G + a' • fast + b' • slow) : HasNumbers fast slow (a + a') (b + b') A := by
  subst e
  refine ⟨(k.1.add (h.1.1.const_mul p)).add (h.1.2.const_mul q), add_nonneg (add_nonneg k.2 (smul_nonneg p h.2.1)) (smul_nonneg q h.2.2), fun n => ?_⟩
  obtain ⟨x, y, z⟩ := k.le n
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h.square, mul_comm (cl slow) (cl fast), mul_comm (cl slow) (cl G),
    mul_comm (cl fast) (cl G), zero_mul, map_zero, smul_eq_mul] at x y z ⊢
  exact ⟨by linarith, by linarith, by linarith [mul_le_mul_of_nonneg_left x p, mul_le_mul_of_nonneg_left y q]⟩

theorem cube (k : HasNumbers fast slow a b G) {x} (nef : Nef x) : deg (cl G ^ 3 * x) = 0 := by
  have zero : deg (cl fast * cl slow * (cl G * x)) = 0 := .trans (by ring_nf) <| le_antisymm
    ((k.le (nef.cons h.1.2)).1.trans (by simp [mul_assoc (cl fast), ← mul_assoc (cl slow), h.square])) (((nef.cons h.1.2).cons h.1.1).nonneg k.1.isDivisor k.2)
  exact .trans (by ring_nf) (le_antisymm ((k.le (nef.cons k.1)).2.2.trans (by simp [zero])) (((nef.cons k.1).cons k.1).nonneg k.1.isDivisor k.2))

variable {X : Model P (d + 1)} (vol : X.vol = Tests.volume) (big : X.IsBig H)
include vol big

theorem effective (x : HasNumbers fast slow a b A) (y : HasNumbers fast slow a' b' (A + B)) (cB : IsConvex B) (c : IsConvex g)
    (lt : deg (cl (A + B) ^ 2 * cl g ^ (d - 1)) < 2 * deg (cl A ^ 2 * cl g ^ (d - 1))) : X.Effective (A - B + H) := by
  obtain _ | e := d
  · have (u : P → ℝ) : deg (cl u ^ 2) = 0 := by simpa using Meets.graded (fun _ : Fin 2 => u) (by simp)
    simp [-map_add, this] at lt
  have expand {a b G} (k : HasNumbers fast slow a b G) (t : ℝ) : deg (cl (G + t • g) ^ (e + 1 + 1)) =
      t ^ e * ((e + 2).choose 2 * deg (cl G ^ 2 * cl g ^ e) + t * ((e + 2).choose 1 * deg (cl G * cl g ^ (e + 1)) + t * deg (cl g ^ (e + 2)))) := by
    simp only [map_add, map_smul, add_pow, smul_pow, mul_smul_comm, ← nsmul_eq_mul', map_sum, map_nsmul]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [show i + 1 + 1 + 1 = 3 + i by ring, pow_add, mul_assoc, h.cube k ((Made.pow k.1 _).mul (.pow c _))]; simp]
    simp; ring
  obtain ⟨s, s0, small⟩ := (((continuous_volume H g).tendsto 0).eventually_lt_const (u := 2 * Tests.volume H) (by simpa [vol] using lt_two_mul_self big.pos) |>.and <|
    ContinuousAt.eventually_lt (f := fun t : ℝ => (e + 2).choose 2 * deg (cl (A + B) ^ 2 * cl g ^ e) +
      t * ((e + 2).choose 1 * deg (cl (A + B) * cl g ^ (e + 1)) + t * deg (cl g ^ (e + 2))))
      (g := fun t => 2 * ((e + 2).choose 2 * deg (cl A ^ 2 * cl g ^ e) + t * ((e + 2).choose 1 * deg (cl A * cl g ^ (e + 1)) + t * deg (cl g ^ (e + 2)))))
      (by fun_prop) (by fun_prop) (by
        simp only [zero_mul, add_zero, mul_left_comm (2 : ℝ)]; exact mul_lt_mul_of_pos_left lt (mod_cast Nat.choose_pos (by simp)))).exists_gt
  have k : IsConvex (s • g) := Divisors.smul_mem s0.le c
  refine ((Model.Effective.sub (A := A + s • g) (x.1.add k) cB ?_).add (.sub big.1 k (vol ▸ small.1))).mono (le_of_eq (by abel))
  rw [vol, add_right_comm, Tests.volume, Tests.volume, expand y, expand x, ← mul_div_assoc, mul_left_comm (2 : ℝ)]
  gcongr _ * ?_ / _; exact small.2

theorem narrow' (k : HasNumbers fast slow a b G) (c : IsConvex g) (pos : 0 < deg (cl fast * cl slow * cl g ^ (d - 1))) {s w p : ℝ} (range : s ∈ Set.Icc 0 b)
    (eq : deg (cl G * (cl fast * cl g ^ (d - 1))) = s * deg (cl fast * cl slow * cl g ^ (d - 1))) (z : 0 ≤ a) (w0 : 0 ≤ w) (lt : (2 * b + w) * a < w * p) :
    X.Effective (s • slow - G + (w • slow + p • fast + H)) ∧ X.Effective (G - s • slow + (w • slow + p • fast + H)) := by
  have b0 := range.1.trans range.2
  have p0 := (pos_of_mul_pos_right (lt.trans_le' (by positivity)) w0).le
  have s0 := add_nonneg range.1 w0
  have n := Made.pow c (d - 1)
  have x := And.intro ((n.cons h.1.2).nonneg k.1.isDivisor k.2) (k.le n).2.1; have y := And.intro ((n.cons k.1).nonneg k.1.isDivisor k.2) (k.le n).2.2
  refine ⟨(h.effective (A := s • slow + (w • slow + p • fast)) vol big (h.more .zero p0 s0 (by module)) (h.more k p0 s0 (by module)) k.1 c ?_).mono (le_of_eq (by abel)),
    (h.effective (A := G + (w • slow + p • fast)) (B := s • slow) vol big (h.more k p0 w0 (by module)) (h.more k p0 s0 (by module)) (h.1.2.const_mul range.1) c ?_).mono
      (le_of_eq (by abel))⟩
  all_goals
    generalize cl g ^ (d - 1) = e at *
    simp only [map_add, map_smul, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h.square, mul_comm (cl slow) (cl fast), mul_comm (cl slow) (cl G),
      mul_comm (cl fast) (cl G), zero_mul, map_zero, smul_eq_mul] at eq x y ⊢
    rw [eq]
    nlinarith [mul_lt_mul_of_pos_right lt pos, mul_le_mul_of_nonneg_left x.2 range.1, mul_le_mul_of_nonneg_left x.2 w0, mul_le_mul_of_nonneg_left x.2 b0, y.1, y.2,
      mul_le_mul_of_nonneg_right range.2 (mul_nonneg z pos.le), mul_nonneg w0 x.1, mul_nonneg b0 x.1]

omit big in
theorem narrow (k : HasNumbers fast slow a b G) (z : 0 ≤ a) : ∃ s ∈ Set.Icc 0 b, ∀ ⦃w p N : ℝ⦄ ⦃H⦄, 0 ≤ w → (2 * b + w) * a < w * p → 0 < N → X.IsBig H →
    X.Effective (N • (s • slow - G + (w • slow + p • fast)) + H) ∧ X.Effective (N • (G - s • slow + (w • slow + p • fast)) + H) := by
  obtain ⟨g, c, pos⟩ := h.pos
  have m := Made.pow c (d - 1)
  have range : deg (cl G * (cl fast * cl g ^ (d - 1))) / deg (cl fast * cl slow * cl g ^ (d - 1)) ∈ Set.Icc 0 b :=
    ⟨div_nonneg ((m.cons h.1.1).nonneg k.1.isDivisor k.2) pos.le, (div_le_iff₀ pos).2 (k.le m).1⟩
  refine ⟨_, range, fun w p N H w0 lt n big => (h.narrow' vol big (k.smul n.le) c pos (w := N * w) (p := N * p)
    ⟨mul_nonneg n.le range.1, mul_le_mul_of_nonneg_left range.2 n.le⟩ (by simp [mul_assoc N, pos.ne']) (by positivity) (by positivity)
      (by linarith [mul_lt_mul_of_pos_left lt (mul_pos n n)])).imp (·.mono (le_of_eq (by module))) (·.mono (le_of_eq (by module)))⟩

end ArePencils
end Cover

open Grand.Limit in
def Transport.Polar.move {P : Type} [Divisors P] {d n e : ℕ} {X : Model P d} {H : (Summit.convex P).Convex} {w : ℝ} {h h' f Z : Deg H} (p : Polar X n e w h f Z) (small : w ≤ 1)
    (pos : 0 ≤ h'.1) (dom : Dom (X.self.all.rich H) (2 • h' + 3 • f) p.h₀) (le : h.1 ≤ 2 • h'.1 + f.1)
    (near : X.Effective (h.1 - h'.1 + (w • h'.1 + f.1)) ∧ X.Effective (h'.1 - h.1 + (w • h'.1 + f.1))) : Polar X n e (3 * w) h' (3 • f) Z :=
  have f0 (y) : 0 ≤ f.1 y := (le_max_left ..).trans_eq (p.fibre y).symm
  have w0 := p.nonneg.2.2.2
  have more (y) : w * h.1 y ≤ 2 * (w * h'.1 y) + f.1 y := by have := le y; simp at this; nlinarith [f0 y]
  { p with
    φ := 3 • p.φ
    fibre y := by simp [p.fibre, mul_max_of_nonneg]
    wide := by
      have q : IsConvex p.Q := funext p.polytope ▸ .sup' p.nonempty (f := fun φ y => X.val n y φ) fun φ _ => Divisors.unit_mem (X.unit n φ)
      have c : f.1 ∈ (Summit.convex P).Convex := funext p.fibre ▸ Divisors.sup_mem (Divisors.unit_mem (zero_mem _)) (Divisors.unit_mem (X.unit n p.φ))
      exact p.wide.trans (Free.vol_mono (X := X) (q.add c) (q.add (nsmul_mem c 3)) fun y => by simp; linarith [f0 y])
    dom := dom
    nonneg := ⟨pos, p.nonneg.2.1, p.nonneg.2.2.1, by positivity⟩
    denominator := p.denominator.mono fun y => by simp; linarith [more y, f0 y, mul_nonneg w0 (pos y)]
    compare := ⟨(p.compare.1.add near.1).mono fun y => by simp; linarith [more y], (p.compare.2.add near.2).mono fun y => by simp; linarith [more y]⟩ }

end FormsAsCovers.Summit
