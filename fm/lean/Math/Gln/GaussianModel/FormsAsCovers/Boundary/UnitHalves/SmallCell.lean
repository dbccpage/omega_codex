import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Halves
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.WeightTransfer

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Grand.𝔸 Support Set Filter Topology
open Grand.Chain (box)
variable {n D M : ℕ} {P : Type} [Divisors P] {S : Support P n} {c : P → Chain n} {w r r' : ℝ} {x y : Euc (Fin n)} {χ g : Test (Fin n) ℝ} {u ω : P → ℝ}
  {v v' : Fin n → 𝔸} {s t : Finset (Euc (Fin n))}

structure IsLocal (r : ℝ) (D : ℕ) (x : Euc (Fin n)) (χ : Test (Fin n) ℝ) : Prop where
  zero : χ 0 = 0
  near {v : Fin n → 𝔸} : χ v ≠ 0 → ‖real v - x‖ ≤ r
  den {v : Fin n → 𝔸} : χ v ≠ 0 → finite v ∈ lattice (Fin n) (D : ℚ)⁻¹

structure IsPlateau (r : ℝ) (D : ℕ) (x : Euc (Fin n)) (χ : Test (Fin n) ℝ) : Prop extends IsLocal (r / 4) D x χ where
  mem (v : Fin n → 𝔸) : χ v ∈ Icc 0 1

theorem IsLocal.mono (h : IsLocal r D x χ) (l : r ≤ r') (s : ∀ v, g v ≠ 0 → χ v ≠ 0) : IsLocal r' D x g :=
  ⟨not_imp_not.1 (s 0) h.zero, fun z => (h.near (s _ z)).trans l, fun z => h.den (s _ z)⟩

omit [Divisors P] in
theorem IsPlateau.nonneg (h : IsPlateau r D x χ) : 0 ≤ halves c w χ := fun _ => half_nonneg _ (h.mem · |>.1) h.zero

theorem abs_half_le (c : Chain n) {B : ℝ} (z : χ 0 = 0) (l : ∀ v, |g v| ≤ B * χ v) : |half c w g| ≤ B * half c w χ := by
  have o : g 0 = 0 := by simpa [z] using l 0
  have a := half_nonneg (w := w) c (φ := B • χ - g) (fun v => sub_nonneg.2 (le_of_abs_le (l v))) (by simp [z, o])
  have b := half_nonneg (w := w) c (φ := B • χ + g) (fun v => neg_le_iff_add_nonneg'.1 (abs_le.1 (l v)).1) (by simp [z, o])
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_isPlateau [NeZero D] (hr : 0 < r) (z : v ≠ 0) (m : finite v ∈ lattice (Fin n) (D : ℚ)⁻¹) {U} (o : U ∈ 𝓝 v) :
    ∃ χ, IsPlateau r D (real v) χ ∧ (∀ᶠ y in 𝓝 v, χ y = 1) ∧ ∀ y, χ y ≠ 0 → y ∈ U := by
  obtain ⟨K, k, χ, b⟩ := Chain.exists_bump_nhds <| inter_mem (inter_mem o (compl_singleton_mem_nhds z)) <|
    inter_mem (((isOpen_lattice (inv_ne_zero (NeZero.ne (D : ℚ)))).preimage continuous_finite).mem_nhds m)
      (continuous_real.tendsto v (Metric.closedBall_mem_nhds _ (by positivity : 0 < r / 4)))
  have H {y} (z : χ y ≠ 0) := not_imp_comm.1 b.eq_zero z
  exact ⟨χ, ⟨⟨b.eq_zero (·.1.2 rfl), fun z => mem_closedBall_iff_norm.1 (H z).2.2, fun z => (H z).2.1⟩, fun y => ⟨b.nonneg y, b.le_one y⟩⟩,
    mem_of_superset k fun _ => b.eq_one, fun _ z => (H z).1.1⟩

theorem exists_cell [NeZero M] (d : χ.level ∣ M) (one : ∀ᶠ y in 𝓝 v, χ y = 1) (hr : 0 < r) : ∃ g : Test (Fin n) ℝ, (∀ y, g y ∈ Icc 0 1) ∧ g v = 1 ∧
    (∀ y, g y ≠ 0 → χ y = 1) ∧ (∀ x y, g x ≠ 0 → g y ≠ 0 → x - y ∈ box r M) ∧ ∀ x y, x - y ∈ box 0 M → g x = g y := by
  obtain ⟨δ, hδ, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    (((show Continuous (vec · (finite v)) by fun_prop).tendsto' _ _ (vec_real_finite v)).eventually one).and
    (Metric.closedBall_mem_nhds (real v) (half_pos hr))
  have B := Entry.isBump_round (E := Euc (Fin n)) hδ
  have L := B.lives M v
  replace near {y} (z : Entry.bump (Entry.round _ δ) M v y ≠ 0) := near (mem_closedBall_iff_norm.2 (L.near z))
  refine ⟨Entry.bump (Entry.round _ δ) M v, fun y => ⟨B.bump_nonneg v y, le_of_abs_le (L.abs_le y)⟩, by simp [B.zero],
    fun y z => (χ.hasLevel.periodic (x := y) (y := vec (real y) (finite v)) rfl (lattice_le_of_dvd d (L.mem z))).trans (near z).1,
    fun x y a b => ⟨?_, by simpa using sub_mem (L.mem a) (L.mem b)⟩, fun x y m => ?_⟩
  · grw [map_sub, ← dist_eq_norm, dist_triangle_right _ _ (real v), Metric.mem_closedBall.1 (near a).2, Metric.mem_closedBall.1 (near b).2, add_halves]
  · simpa [Entry.bump] using (Entry.fits_bump (.int M) (Entry.round _ δ)).periodic (x := x - v) (y := y - v)
      (by simpa [sub_eq_zero] using m.1) (by simpa using m.2)

namespace AtomFamily
variable (C : AtomFamily c w r D M)

include C in
theorem hasLevel (d : χ.level ∣ M) : Test.HasLevel χ M := Test.hasLevel_iff.2 ⟨ne_zero_of_dvd_ne_zero C.mod_ne_zero C.dvd, d⟩

include C in
theorem periodic (d : χ.level ∣ M) (b : v - v' ∈ box 0 M) : χ v = χ v' := (C.hasLevel d).periodic (by simpa [sub_eq_zero] using b.1) b.2

theorem tiny_local (h : IsLocal (r / 2) D x χ) (d : χ.level ∣ M) : Tiny c fun p => half (c p) w χ - χ (C.label x p) * C.life x p :=
  (C.sum (fun _ => h.den) fun _ _ b => C.periodic d ⟨b.1, lattice_le_of_dvd C.dvd b.2⟩).congr fun p => by
    simp [h.zero, (C.hasSum_local (fun _ => h.near) p).tsum_eq]

theorem tiny_plateau (h : IsPlateau r D x χ) (d : χ.level ∣ M) : Tiny c fun p => half (c p) w χ - χ (C.label x p) * C.life x p :=
  C.tiny_local (h.mono (by linarith [C.radius_pos]) fun _ => id) d

theorem tiny_mul (h : IsPlateau r D x χ) (d : χ.level ∣ M) (d' : g.level ∣ M) (one : ∀ v, g v ≠ 0 → χ v = 1) :
    Tiny c fun p => half (c p) w g - g (C.label x p) * half (c p) w χ :=
  ((C.tiny_local (h.mono (by linarith [C.radius_pos]) fun v z => by simp [one v z]) d').sub (((C.tiny_plateau h d).abs.mul (g.seminorm 0)).of_le
    (v := fun p => g (C.label x p) * (half (c p) w χ - χ (C.label x p) * C.life x p)) fun p => by
      grw [abs_mul, ← g.norm_le_seminorm 0 (C.label x p)]; rfl)).congr fun p => by have := one (C.label x p); grind

def weights (s : Finset (Euc (Fin n))) : Set (P → ℝ) := {ω | (∃ B, ∀ p, |ω p| ≤ B) ∧ ∃ K, C.Lipschitz s K ω}

theorem weights_mono (h : s ⊆ t) : C.weights s ⊆ C.weights t := fun _ => .imp_right (.imp fun _ l p q d o m => l p q d o fun x e => m x (h e))

theorem isWeights (s) : IsWeights (C.weights s) where
  const r := ⟨⟨_, fun _ => le_rfl⟩, 0, by simp [Lipschitz]⟩
  add := fun ⟨⟨A, a⟩, K, k⟩ ⟨⟨B, b⟩, L, l⟩ => ⟨⟨A + B, fun p => by grw [Pi.add_apply, abs_add_le, a, b]⟩, K + L, fun p q d o m => by
    grw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, abs_add_le, k p q d o m, l p q d o m, add_mul]⟩
  mul {u v} := fun ⟨⟨A, a⟩, K, k⟩ ⟨⟨B, b⟩, L, l⟩ => ⟨⟨A * B, fun p => norm_mul_le_of_le (α := ℝ) (a p) (b p)⟩, K * B + A * L, fun p q d o m => by
    convert norm_add_le_of_le (norm_mul_le_of_le (α := ℝ) (k p q d o m) (b p)) (norm_mul_le_of_le (α := ℝ) (a q) (l p q d o m)) using 1
    exacts [congrArg abs (by dsimp; ring), by ring]⟩
  sup := fun ⟨⟨A, a⟩, K, k⟩ ⟨⟨B, b⟩, L, l⟩ => ⟨⟨max A B, fun p => abs_max_le_max_abs_abs.trans (max_le_max (a p) (b p))⟩, max K L, fun p q d o m =>
    (abs_max_sub_max_le_max ..).trans ((max_le_max (k p q d o m) (l p q d o m)).trans (max_mul_of_nonneg _ _ o).ge)⟩
  bounded := (·.1)

theorem test_mem (d : g.level ∣ M) {f : P → Fin n → 𝔸} (k : ℝ)
    (h : ∀ p q d, (∀ x ∈ s, C.label x p - C.label x q ∈ box d M) → f p - f q ∈ box (k * d) M) : (fun p => g (f p)) ∈ C.weights s :=
  ⟨⟨_, fun _ => g.norm_le_seminorm 0 _⟩, g.seminorm 1 * k, fun p q e _ m => by
    have b := h p q e m
    simpa [mul_assoc] using abs_sub_le_seminorm (x := real (f q)) (C.hasLevel d) 0 b le_rfl (by simp)⟩

theorem label_mem (d : g.level ∣ M) (m : x ∈ s) : (fun p => g (C.label x p)) ∈ C.weights s := C.test_mem d 1 fun _ _ _ h => by simpa using h x m

theorem label_sub {z : Euc (Fin n)} {p} (h : IsPlateau r D z χ) (d : χ.level ∣ M) (l : C.Z p < min (C.life x p) (C.life y p))
    (e : χ (C.label x p - C.label y p) = 1) :
    C.label z p - (C.label x p - C.label y p) ∈ box 0 M ∧ min (C.life x p) (C.life y p) ≤ χ (C.label z p) * C.life z p + C.Z p := by
  obtain ⟨o, o'⟩ := lt_min_iff.1 ((C.nonneg p).trans_lt l)
  obtain ⟨a, -, a₁, a₂⟩ := (C.duration_eq_zero_or_exists_atom x p).resolve_left o.ne'
  obtain ⟨b, -, b₁, b₂⟩ := (C.duration_eq_zero_or_exists_atom y p).resolve_left o'.ne'
  simp only [a₁, a₂, b₁, b₂] at l e ⊢
  obtain ⟨f, m, le⟩ := C.sub (by rintro rfl; simp [h.zero] at e) l
  rw [← C.periodic d m] at e
  obtain ⟨f₁, f₂⟩ := C.label_eq (a := f) (x := z) (by linarith [h.near (e.trans_ne one_ne_zero), C.radius_pos])
  rw [f₁, f₂, e, one_mul]; exact ⟨m, le⟩

end AtomFamily

variable (S) in
def FlatOn (e f : P → ℝ) : Prop :=
  ∃ y y' Z, IsConvex y ∧ IsConvex y' ∧ Small S.chain Z ∧ ∀ p, Z p < |e p| → |f p - y p| ≤ Z p ∧ |y p + y' p| ≤ Z p

theorem FlatOn.deg_eq {E : Type*} [Values E] (I : Degree S E) {e f Y : P → ℝ} {l} (h : FlatOn S e f) (Q : S.Proper l) (d : S.IsDiv f) (m : u ∈ l)
    (s : Small S.chain Y) (B : ℝ) (le : ∀ p, |u p| ≤ B * |e p| + Y p) : I.deg (f ::ₘ l) = 0 := by
  obtain ⟨y, y', Z, a, b, z, H⟩ := h
  have null {v : P → ℝ} (h : ∀ p, Z p < |e p| → |v p| ≤ Z p) : S.Null (v ::ₘ l) := by
    refine ⟨_, S.nonempty.some_mem, _, z.abs.add ((z.smul |B|).add s).abs, fun p => .inr ?_⟩
    obtain k | k := lt_or_ge (Z p) |e p|
    · exact ⟨v, by simp, le_add_of_le_of_nonneg ((h p k).trans (le_abs_self _)) (abs_nonneg _)⟩
    · exact ⟨u, by simp [m], le_add_of_nonneg_of_le (abs_nonneg _) (le_trans (by dsimp; grw [le, ← k, ← le_abs_self B]) (le_abs_self _))⟩
  rw [deg_congr I (proper_cons Q (.of_divisor a.isDivisor)) d (null fun p k => (H p k).1), I.flat Q a b (null fun p k => (H p k).2)]

end FormsAsCovers.Boundary.Half

namespace FormsAsCovers.Boundary.Leg
open Grand Grand.Limit Grand.𝔸 Support Set Filter Topology Half
open Grand.Chain (box)
variable {n D : ℕ} [HasField n] {P : Type} [Divisors P] {S : Support P n} {c : P → Chain n} {w r : ℝ} {u : P → ℝ} (h : Leg S c w)
include h

theorem exists_clouds {K : Set (Fin n → 𝔸)} (k : IsCompact K) :
    ∃ r > 0, ∃ D : ℕ, NeZero D ∧ (∀ v ∈ K, finite v ∈ lattice (Fin n) (D : ℚ)⁻¹) ∧ ∀ M ≠ 0, Nonempty (AtomFamily c w r D M) := by
  obtain ⟨ρ, C⟩ := exists_atomFamily h.units h.fixed h.pos
  obtain ⟨D, z, m⟩ := (divisible_ne_zero.and (eventually_subset_lattice (k.image continuous_finite))).exists
  have : NeZero D := ⟨z⟩
  exact ⟨_, (C D 1).some.radius_pos, D, this, forall_mem_image.1 m, fun M z => @C D M _ ⟨z⟩⟩

theorem exists_weighs [NeZero D] (hr : 0 < r) (s : Finset (Euc (Fin n))) (d : S.IsDiv u) (o : 0 ≤ u) : ∃ H, S.Convex H ∧ ∀ {M} (C : AtomFamily c w r D M), D ∣ M →
    (∀ x ∈ s, ∃ χ, IsPlateau r D x χ ∧ χ.level ∣ M ∧ u ≤ halves c w χ) → ∀ ω ∈ C.weights s, (∀ p, |ω p| ≤ 1) → S.Dom H (ω * u) := by
  classical
  have big (x : Euc (Fin n)) : ∃ ψ, IsLocal (r / 2) D x ψ ∧ ψ.level ∣ D ∧ (∀ v, 0 ≤ ψ v) ∧
      ∀ v, finite v ∈ lattice (Fin n) (D : ℚ)⁻¹ → r < ‖real v‖ → ‖real v - x‖ ≤ 3 / 8 * r → ψ v = 1 := by
    obtain ⟨φ, b⟩ := Chain.exists_bump (((isCompact_closedBall x (3 / 8 * r)).diff (Metric.isOpen_ball (x := 0) (ε := r))).image
      (f := (vec · 0)) (by fun_prop)) (((Metric.isOpen_ball (x := x) (ε := r / 2)).sdiff (isClosed_singleton (x := 0))).preimage continuous_real)
      (forall_mem_image.2 fun y m => ⟨Metric.closedBall_subset_ball (by linarith) m.1, fun z => m.2 (by simp_all)⟩)
    have e := Test.cell_apply (φ.slice 0) 0 (inv_ne_zero (NeZero.ne (D : ℚ)))
    simp only [sub_zero, Test.slice_apply] at e
    refine ⟨Test.cell (φ.slice 0) 0 (D : ℚ)⁻¹, ⟨?_, fun {v} z => ?_, fun {v} z => by_contra fun m => z (by simp [e, m])⟩,
      Test.level_cell_inv_dvd _ (zero_mem _) dvd_rfl, fun v => e v ▸ ite_nonneg (b.nonneg _) le_rfl, fun v m l k => ?_⟩
    · rw [e, b.eq_zero (·.2 (by simp)), ite_self]
    · exact (mem_ball_iff_norm.1 (not_imp_comm.1 (b.eq_zero (x := vec (real v) 0)) fun m => z (by simp [e, m])).1).le
    · rw [e, ite_eq_left (by simpa using m), b.eq_one ⟨_, ⟨mem_closedBall_iff_norm.2 k, by simpa using l.le⟩, rfl⟩]
  choose ψ loc lev pos one using big
  obtain ⟨H, R, dom, sR⟩ := (d.add (h.isDiv_cutTime.smul s.card)).sub (h.isDiv (∑ x ∈ s, ψ x))
  obtain ⟨G, du⟩ := d.exists_dom
  refine ⟨G + u + (2 : ℝ) • H, du.1.add (.smul (.of_convex dom.convex) zero_le_two), fun {M} C dvd hχ => ?_⟩
  choose! χ pl dM le using hχ
  obtain ⟨E, sE, hR, hE⟩ : ∃ E, Small S.chain E ∧ (∀ p, |R p - u p - ∑ x ∈ s, (cutTime (c p) w - ψ x (C.label x p) * C.life x p)| ≤ E p) ∧
      ∀ x ∈ s, ∀ p, u p ≤ χ x (C.label x p) * C.life x p + E p := by
    refine ⟨_, (sR.add (h.small (.sum s fun x => C.tiny_local (loc x) ((lev x).trans dvd)))).neg.abs.add
      (h.small (.sum .univ fun x : s => (C.tiny_plateau (pl x x.2) (dM x x.2)).abs)),
      fun p => le_add_of_le_of_nonneg (le_of_eq (congrArg abs (by simp; ring))) (by positivity), fun x m p => ?_⟩
    rw [← sub_le_iff_le_add']
    refine le_add_of_nonneg_of_le (abs_nonneg _) (le_trans ?_ (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨x, m⟩)))
    exact (sub_le_sub_right (le x m p) _).trans (le_abs_self _)
  have key {ω} (m : ω ∈ C.weights s) (l : ∀ p, |ω p| ≤ 1) : S.Convex (G + u + (2 : ℝ) • H + ω * u) := by
    obtain ⟨K, lip⟩ := ((C.isWeights s).smul 2⁻¹ ((C.isWeights s).add m ((C.isWeights s).const 1))).2
    obtain ⟨A, W⟩ := C.exists_convex h.units s.card K
    obtain ⟨_, _, a, b⟩ := d
    obtain ⟨_, a⟩ := a.exists_size
    obtain ⟨_, b⟩ := h.size (b.add sE)
    have near {x} (m : x ∈ s) {p} (lt : E p < u p) : ∃ a : C.Atom p, ‖real (C.pos a) - x‖ ≤ r / 4 := by
      obtain ⟨y, z⟩ := mul_ne_zero_iff.1 (by linarith [hE x m p] : 0 < χ x (C.label x p) * C.life x p).ne'
      obtain ⟨a, -, e, -⟩ := (C.duration_eq_zero_or_exists_atom x p).resolve_left z
      exact ⟨a, e ▸ (pl x m).near y⟩
    have eq {x p} (a : C.Atom p) (l : ‖real (C.pos a) - x‖ ≤ 3 / 8 * r) : C.age a = ψ x (C.label x p) * C.life x p := by
      simp [C.label_eq (a := a) (x := x) (by linarith), one x _ (C.mem a) (C.far a) l]
    obtain ⟨V, cV, hV⟩ := W (b := fun x p => ψ x (C.label x p) * C.life x p) rfl dom.convex (dom.1.congr fun _ => add_comm ..)
      ⟨_, fun p => le_of_eq_of_le (by simp; ring) ((a.add b).le p)⟩ o (fun p => by constructor <;> dsimp <;> linarith [abs_le.1 (l p)]) lip
      (fun x m p => by
        have o := mul_nonneg (pos x (C.label x p)) (C.duration_nonneg x p)
        refine ⟨o, (le_or_gt (u p) (E p)).elim (le_add_of_nonneg_of_le o) fun lt => ?_, eq⟩
        obtain ⟨a, l⟩ := near m lt
        grw [← eq a (by linarith), ← (C.label_eq (a := a) (x := x) (by linarith)).2, hE x m p,
          mul_le_of_le_one_left (C.duration_nonneg ..) ((pl x m).mem _).2]) (fun p _ lt x m => near m lt) hR
    exact (du.convex.add (Support.Convex.smul (u := fun p => 2⁻¹ * (ω p + 1) * u p + H p)
      ⟨V, cV, ((sE.smul 8).add ((h.small C.tiny).smul A)).of_le fun p => (hV p).trans (le_abs_self _)⟩ zero_le_two)).congr fun p => by dsimp; ring
  exact fun ω m l => ⟨key m l, (key ((C.isWeights s).smul (-1) m) (by simpa)).congr (by simp [sub_eq_add_neg])⟩

theorem exists_dom_compact {K : Set (Fin n → 𝔸)} (k : IsCompact K) (z : 0 ∉ K) :
    ∃ H, ∀ φ : Test (Fin n) ℝ, (∀ v, φ v ≠ 0 → v ∈ K) → (∀ v, |φ v| ≤ 1) → S.Dom H (halves c w φ) := by
  suffices ∃ (ω : Test (Fin n) ℝ) (H : P → ℝ), (∀ v, ω v ∈ Icc 0 1) ∧ (∀ v ∈ K, ω v = 1) ∧
      ∀ φ : Test (Fin n) ℝ, (∀ v, |φ v| ≤ 1) → S.Dom H (halves c w (ω.mul φ)) by
    obtain ⟨ω, H, -, one, d⟩ := this
    exact ⟨H, fun φ m l => (show ω.mul φ = φ by ext v; have := m v; have := one v; simp only [Test.mul_apply, smul_eq_mul]; grind) ▸ d φ l⟩
  have small {a b : ℝ} (m : a ∈ Icc 0 1) (l : |b| ≤ 1) : |a * b| ≤ 1 := by grw [abs_mul, l, abs_of_nonneg m.1, m.2, one_mul]
  refine k.induction_on ⟨0, 0, by simp, by simp, fun φ _ => ?_⟩ (fun s t l ⟨ω, H, a, b, d⟩ => ⟨ω, H, a, fun v m => b v (l m), d⟩)
    (fun s t ⟨ω, H, a, b, d⟩ ⟨ω', H', a', b', d'⟩ => ⟨ω + ω' - ω.mul ω', H + H', fun v => ?_, ?_, fun φ l => ?_⟩) fun v m => ?_
  · rw [show (0 : Test (Fin n) ℝ).mul φ = 0 by ext; simp, map_zero]
    exact .of_dominates IsConvex.zero.dominates_zero (Small.zero.congr (by simp))
  · have := Icc.one_sub_mem (unitInterval.mul_mem (Icc.one_sub_mem (a v)) (Icc.one_sub_mem (a' v)))
    convert this using 1; simp; ring
  · rintro v (m | m) <;> simp [b v, b' v, m]
  · convert (d φ l).add (d' (φ - ω.mul φ) fun v => by simpa [sub_mul] using small (Icc.one_sub_mem (a v)) (l v)) using 1
    rw [← map_add]; congr 1; ext; simp; ring
  obtain ⟨r, hr, D, _, den, C⟩ := h.exists_clouds k
  have ne : v ≠ 0 := ne_of_mem_of_not_mem m z
  obtain ⟨χ, pl, one, -⟩ := exists_isPlateau hr ne (den v m) univ_mem
  obtain ⟨ω, pl', one, sub⟩ := exists_isPlateau hr ne (den v m) one
  obtain ⟨H, -, W⟩ := h.exists_weighs (D := D) hr {real v} (h.isDiv χ) pl.nonneg
  refine ⟨_, mem_nhdsWithin_of_mem_nhds one, ω, H, pl'.mem, fun _ => id, fun φ l => ?_⟩
  obtain ⟨C⟩ := C (D * χ.level * (ω.mul φ).level) (NeZero.ne _)
  have dχ := (dvd_mul_left χ.level D).mul_right (ω.mul φ).level
  have d := W C ((dvd_mul_right ..).mul_right _) (by simpa using ⟨χ, pl, dχ, le_rfl⟩) _
    (C.label_mem (dvd_mul_left ..) (Finset.mem_singleton_self _)) fun p => small (pl'.mem _) (l _)
  have s := h.small (C.tiny_mul pl dχ (dvd_mul_left ..) fun y z => sub y (left_ne_zero_of_mul z))
  exact ⟨d.1.of_small (s.congr (by simp)), d.2.of_small (s.neg.congr (by simp))⟩

theorem exists_flatOn {x v χ} (C : ∀ M ≠ 0, Nonempty (AtomFamily c w r D M)) (pl : IsPlateau r D x χ) (one : ∀ᶠ y in 𝓝 v, χ y = 1) :
    ∃ g : Test (Fin n) ℝ, (∀ y, 0 ≤ g y) ∧ g 0 = 0 ∧ g v = 1 ∧ FlatOn S (halves c w g) ((fun p => cutTime (c p) w) - halves c w χ) := by
  obtain ⟨C⟩ := C _ χ.level_ne_zero
  have : NeZero C.mod := ⟨C.mod_ne_zero⟩
  have hr := C.radius_pos
  obtain ⟨ε, hε, F, pr, flat⟩ := C.flat
  obtain ⟨g, hg, centre, one, close, per⟩ := exists_cell C.dvd one hε
  let X := {y // g y ≠ 0}
  have ne (y : X) := (one _ y.2).trans_ne one_ne_zero
  have mem (y : X) : y.1 ∈ box (‖x‖ + r / 4) (D : ℚ)⁻¹ := ⟨by grw [← pl.near (ne y)]; exact norm_le_norm_add_norm_sub' .., pl.den (ne y)⟩
  have loc : IsLocal (r / 2) D x g := pl.mono (by linarith) fun y z => ne ⟨y, z⟩
  obtain ⟨Z, tZ, flat⟩ := flat (‖x‖ + r / 4)
  have f₁ := pr mem 1
  have f₂ := C.probes 2 (u := fun y : {y : X // r < ‖real y.1‖} => y.1.1) (mem ·.1) (-1)
  have t := C.sum (fun _ => loc.den) per
  simp only [loc.zero, zero_mul, sub_zero, (C.hasSum_local (fun _ => loc.near) _).tsum_eq, one_mul, neg_mul] at t f₁ f₂
  refine ⟨g, (hg · |>.1), loc.zero, centre, _, _, _, f₁.convex, f₂.convex,
    h.small (t.abs.add ((C.tiny_plateau pl dvd_rfl).abs.add (tZ.abs.add (C.tiny.mul 3)))), fun p lt => ?_⟩
  simp only [halves_apply, Pi.sub_apply] at lt ⊢
  have o := C.nonneg p
  have big : |Z p| + 3 * C.Z p < |g (C.label x p) * C.life x p| := by
    linarith only [lt, abs_nonneg (half (c p) w χ - χ (C.label x p) * C.life x p), abs_sub_abs_le_abs_sub (half (c p) w g) (g (C.label x p) * C.life x p)]
  obtain ⟨z, z'⟩ := mul_ne_zero_iff.1 (abs_pos.1 (lt_of_le_of_lt (by positivity) big))
  obtain ⟨a, near, e, e'⟩ := (C.duration_eq_zero_or_exists_atom x p).resolve_left z'
  replace big := big.trans_le ((abs_of_nonneg (mul_nonneg (hg _).1 (C.duration_nonneg x p))).trans_le (mul_le_of_le_one_left (C.duration_nonneg x p) (hg _).2))
  rw [e] at z
  have F (y : X) := flat p a (by linarith only [big, e', o, le_abs_self (Z p)]) _ (mem y) (close _ _ y.2 z)
  have : Nonempty X := ⟨_, z⟩
  have : Nonempty {y : X // r < ‖real y.1‖} := ⟨⟨_, z⟩, C.far a⟩
  have a₁ := ciSup_le fun y => (F y).1
  have a₂ := le_ciSup_of_le (f₁.bddAbove p) ⟨_, z⟩ ((F ⟨_, z⟩).2 rfl)
  have a₃ := ciSup_le fun y : {y : X // r < ‖real y.1‖} => neg_le_neg <| C.lower 2 (p := p) (mem y).2 y.2 (C.age_pos a).le fun b m => by
    rw [C.eq_of_near (b := b) near (by grw [norm_sub_le_norm_sub_add_norm_sub _ (real y.1.1), ← map_sub, m.1, pl.near (ne y)]; linarith only)]
  have a₄ := le_ciSup_of_le (f₂.bddAbove p) ⟨⟨_, z⟩, C.far a⟩ (neg_le_neg (C.upper 2 a (by push_cast; linarith only [big, e', abs_nonneg (Z p)])))
  rw [e, e', one _ z, one_mul]
  push_cast at a₃ a₄
  constructor <;> refine le_add_of_nonneg_of_le (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
    linarith only [a₁, a₂, a₃, a₄, o, le_abs_self (Z p), abs_le.1 (le_refl |half (c p) w χ - C.age a|)]

end FormsAsCovers.Boundary.Leg
