import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GenericPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs

namespace FormsAsCovers.Summit
open Filter Topology Set
open Grand.Limit (Divisors IsConvex SizeLE majorant majorant_pos)
open Fibres (Fits)

variable {P Q : Type} [Divisors P] [Divisors Q] {d e : ℕ} {X : Model P d} {Z u v w G : P → ℝ}

namespace Model

theorem Pseudo.closed (h : ∀ ε > (0 : ℝ), X.Pseudo (w + ε • majorant)) : X.Pseudo w := fun t H t0 big => by
  obtain ⟨C, C0, k⟩ := big.exists_pseudo Divisors.majorant_mem
  have pos : 0 < (2 * t * C)⁻¹ := by positivity
  exact (((h _ pos).add (k.smul pos.le)) t0 (big.smul one_half_pos)).mono (le_of_eq (by match_scalars <;> field_simp <;> ring))

theorem Pseudo.covers (h : X.Pseudo (Z - v)) : X.Covers Z v := ⟨1, fun _ big => (h one_pos big).mono (le_of_eq (by module))⟩

variable (X Z) in
def lows : PointedCone ℝ (P → ℝ) where
  carrier := {G | IsConvex G ∧ 0 ≤ G ∧ ∃ c ≥ (0 : ℝ), X.Pseudo (c • Z - G)}
  zero_mem' := ⟨.zero, le_rfl, 0, le_rfl, .of_nonneg (by simp)⟩
  add_mem' := fun ⟨a, b, _, p, h⟩ ⟨a', b', _, q, k⟩ => ⟨a.add a', add_nonneg b b', _, add_nonneg p q, (h.add k).mono (le_of_eq (by module))⟩
  smul_mem' := fun ⟨t, z⟩ G ⟨a, b, _, p, h⟩ => ⟨Divisors.smul_mem z a, smul_nonneg z b, _, mul_nonneg z p, (h.smul z).mono (le_of_eq (show _ = _ - t • G by module))⟩

variable (X Z u) in
def IsLow : Prop := ∃ G ∈ X.lows Z, Fits G u

namespace IsLow

theorem of_le (m : G ∈ X.lows Z) (c : IsConvex u) (l : |u| ≤ G) : X.IsLow Z u := ⟨G, m, u, ⟨c.add c, (sub_self u).symm ▸ zero_mem _⟩, fun p => ⟨l p, l p⟩⟩

theorem of_mem (m : G ∈ X.lows Z) : X.IsLow Z G := of_le m m.1 (abs_of_nonneg m.2.1).le

theorem add : X.IsLow Z u → X.IsLow Z v → X.IsLow Z (u + v) := fun ⟨_, m, h⟩ ⟨_, n, k⟩ => ⟨_, add_mem m n, h.add k⟩

theorem smul (c : ℝ) : X.IsLow Z u → X.IsLow Z (c • u) := fun ⟨_, m, h⟩ => ⟨_, (X.lows Z).smul_mem (abs_nonneg c) m, h.smul c⟩

theorem neg (h : X.IsLow Z u) : X.IsLow Z (-u) := neg_one_smul ℝ u ▸ h.smul (-1)

theorem sub (h : X.IsLow Z u) (k : X.IsLow Z v) : X.IsLow Z (u - v) := sub_eq_add_neg u v ▸ h.add k.neg

theorem posPart : X.IsLow Z u → X.IsLow Z u⁺ := fun ⟨_, m, h⟩ => ⟨_, (X.lows Z).smul_mem zero_le_three m, h.posPart⟩

theorem sup (h : X.IsLow Z u) (k : X.IsLow Z v) : X.IsLow Z (u ⊔ v) := sup_eq_add_posPart_sub u v ▸ k.add (h.sub k).posPart

theorem dominated : X.IsLow Z u → ∃ G ∈ X.lows Z, (convex P).Dominates G u := fun ⟨G, ⟨c, _, x, p, h⟩, H, dom, le⟩ =>
  ⟨H + G, ⟨Divisors.add_mem dom.convex c, fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (le p).1), x + x, add_nonneg p p,
    (h.add h).mono fun p => by dsimp; linarith [le_of_abs_le (le p).1]⟩, dom.mono (Y := convex P) ((add_sub_cancel_left H G).symm ▸ c)⟩

end IsLow

theorem exists_low (Z0 : 0 ≤ Z) {G : ℕ → P → ℝ} (h : ∀ j, G j ∈ X.lows Z) : ∃ B ∈ X.lows Z, ∀ j, ∃ x > (0 : ℝ), IsConvex (x • B - G j) := by
  have each (j) : ∃ t > (0 : ℝ), SizeLE (t • G j) ((1 / 2) ^ j) ∧ X.Pseudo ((1 / 2 : ℝ) ^ j • Z - t • G j) := by
    obtain ⟨⟨M, size⟩, c, -, k⟩ := And.intro (Divisors.exists_le (h j).1) (h j).2.2
    have p : (0 : ℝ) < (1 / 2) ^ j := by positivity
    obtain ⟨t, (t0 : 0 < t), a, b⟩ := (eventually_mem_nhdsWithin.and ((Layers.Family.eventually_mul M p).and (Layers.Family.eventually_mul c p))).exists
    exact ⟨t, t0, (SizeLE.const_mul size t0.le).mono (by linarith), (k.smul t0.le).mono (by grw [smul_sub, smul_smul, mul_comm, b])⟩
  choose t t0 size low using each
  have part (s : Set ℕ) : IsConvex fun p => ∑' j : s, (t j • G j) p := .tsum (fun j => Divisors.smul_mem (t0 j).le (h j).1) (size ·.1) (summable_geometric_two.subtype s)
  have conv (p) : Summable fun j => (t j • G j) p := (summable_geometric_two.mul_right _).of_norm_bounded (size · p)
  refine ⟨_, ⟨part univ, fun p => tsum_nonneg fun j => mul_nonneg (t0 j).le ((h j).2.1 p), 2, zero_le_two, .closed fun ε ε0 => ?_⟩, fun j => ⟨(t j)⁻¹, inv_pos.2 (t0 j), ?_⟩⟩
  · obtain ⟨n, small⟩ := ((tendsto_sum_nat_add ((1 / 2 : ℝ) ^ ·)).eventually_le_const ε0).exists
    refine (Pseudo.sum (s := .range n) fun j _ => low j).mono fun p => ?_
    have := majorant_pos p
    have tail := hasSum_le (fun j => le_of_abs_le (size (j + n) p)) ((summable_nat_add_iff n).2 (conv p)).hasSum
      (((summable_nat_add_iff n).2 summable_geometric_two).hasSum.mul_right _)
    grw [small] at tail
    rw [Pi.add_apply, Pi.sub_apply, tsum_univ (fun j => (t j • G j) p), ← (conv p).sum_add_tsum_nat_add n]
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul] at tail ⊢
    linarith only [tail, mul_le_mul_of_nonneg_right (sum_geometric_two_le n) (Z0 p)]
  refine Eq.subst (motive := IsConvex) (funext fun p => ?_) (Divisors.smul_mem (inv_pos.2 (t0 j)).le (part {j}ᶜ))
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, tsum_univ (fun j => (t j • G j) p), ← (conv p).tsum_subtype_add_tsum_subtype_compl {j},
    tsum_singleton j (fun j => (t j • G j) p), smul_add, Pi.smul_apply, inv_smul_smul₀ (t0 j).ne', add_sub_cancel_left]

theorem exists_lattice (Z0 : 0 ≤ Z) {s : Set (P → ℝ)} (count : s.Countable) (sub : ∀ u ∈ s, X.IsLow Z u) : ∃ base : AddSubgroup (P → ℝ), s ⊆ base ∧
    (∀ u ∈ base, u⁺ ∈ base) ∧ ∃ B ∈ X.lows Z, ∀ u ∈ base, ∃ x > (0 : ℝ), (convex P).Dominates (x • B) u := by
  have := count.to_subtype
  have each (t : Hecke.Term s) : X.IsLow Z fun p => t.eval (·.1 p) := by
    induction t with
    | zero => exact .of_mem (zero_mem _)
    | of u => exact sub _ u.2
    | sub _ _ a b => exact a.sub b
    | sup _ _ a b => exact a.sup b
  have : Nonempty (Hecke.Term s) := ⟨.zero⟩
  obtain ⟨t, onto⟩ := exists_surjective_nat (Hecke.Term s)
  choose G mem dom using fun j => (each (t j)).dominated
  obtain ⟨B, low, more⟩ := exists_low Z0 mem
  refine ⟨Hecke.lattice fun p (u : s) => u.1 p, fun u m => ⟨.of ⟨u, m⟩, rfl⟩, by rintro _ ⟨t, rfl⟩; exact ⟨t.sup .zero, rfl⟩, B, low, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨j, rfl⟩ := onto u
  exact (more j).imp fun _ => .imp_right (dom j).mono

end Model

namespace Boundary

variable (X Z) in
def scales : Filter (Scale X) := .countableGenerate (range fun u : (convex P).Div => {S | u.1 ∈ Deg S.H ∧ (X.IsLow Z u → u.1 ∈ S.base)})

instance : CountableInterFilter (scales X Z) := inferInstanceAs (CountableInterFilter (.countableGenerate _))

theorem scales_deg (m : u ∈ (convex P).Div) : ∀ᶠ S in scales X Z, u ∈ Deg S.H :=
  mem_of_superset (f := scales X Z) (CountableGenerateSets.basic ⟨⟨u, m⟩, rfl⟩) fun _ h => h.1

theorem scales_polars {p : (convex P).Convex → Prop} (h : ∀ᶠ H in Fibres.polars P, p H) : ∀ᶠ S in scales X Z, p S.H :=
  let ⟨_, c, k⟩ := Fibres.exists_polar h; (scales_deg (Tests.Space.mem_div (Y := convex P) c)).mono fun _ => k _

theorem scales_base (h : X.IsLow Z u) : ∀ᶠ S in scales X Z, u ∈ S.base :=
  mem_of_superset (f := scales X Z) (CountableGenerateSets.basic ⟨⟨u, h.choose_spec.2.div⟩, rfl⟩) fun _ k => k.2 h

theorem Scale.mem_deg (S : Scale X) (m : u ∈ S.base) : u ∈ Deg S.B := let ⟨x, _, k⟩ := S.sub m; ⟨x, k⟩

theorem exists_scales (Z0 : 0 ≤ Z) {p : Scale X → Prop} (h : ∀ᶠ S in scales X Z, p S) : ∃ base : AddSubgroup (P → ℝ), (∀ u ∈ base, u⁺ ∈ base) ∧
    ∃ B ∈ X.lows Z, (∀ u ∈ base, ∃ x > (0 : ℝ), (convex P).Dominates (x • B) u) ∧ ∀ᶠ H in Fibres.polars P, ∀ S : Scale X, S.H = H → S.base = base → p S := by
  obtain ⟨T, sub, count, le⟩ := mem_countableGenerate_iff.1 h
  have := count.to_subtype
  choose u eq using fun A : T => sub A.2
  obtain ⟨base, mem, pos, B, low, dom⟩ := X.exists_lattice Z0 (s := {v ∈ range (u · |>.1) | X.IsLow Z v}) ((countable_range _).mono (sep_subset ..)) fun _ h => h.2
  refine ⟨base, pos, B, low, dom, (eventually_countable_forall.2 fun A => Fibres.polars_mem (u A).2).mono ?_⟩
  rintro _ deg S rfl rfl
  exact le fun A m => (eq ⟨A, m⟩).le ⟨deg _, fun h => mem ⟨⟨_, rfl⟩, h⟩⟩

end Boundary
end FormsAsCovers.Summit
