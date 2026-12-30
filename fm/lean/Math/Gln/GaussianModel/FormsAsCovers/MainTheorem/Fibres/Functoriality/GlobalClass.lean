import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.CycleSeries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CutoffWeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Scaling

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Exact (Pulls Term scalar scale)
open FormsAsCovers.Tests.Cusp (weight IsTame)

variable {n N d m : ℕ} [NeZero d] {P Q : Type} [Divisors P] [Divisors Q] {W W' D L Z : P → ℝ} {ζ ξ : Exact.Class P}

theorem term_null {t : Term P} (h : t.IsValid m) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (zero : ∀ p, 0 < L p → t.e p ≤ 0) : (whole P).toChow L (t.poly D) = 0 := by
  rw [Term.poly, map_mul, mk_X, cls_congr (v := 0) (fun p q => ?_) (h.first div pos), cls_zero, zero_mul]
  exact mul_eq_zero_of_right _ ((min_le_of_right_le (zero p q)).antisymm (le_min (pos p) (h.nonneg p)))

theorem tendsto_of_chow {ι : Type} {x : ℕ → Tests.Poly P} {y : ι → Tests.Poly P} {a : ι → ℝ} {s : ℕ → Finset ι} (all : ∀ i, ∀ᶠ j in atTop, i ∈ s j) (div : L ∈ (whole P).Div)
    (h : ∀ j, (whole P).toChow L (x j) = ∑ i ∈ s j, (whole P).toChow L (a i • y i)) : ∀ᶠ T in theories P d, ∀ ⦃b χ M c⦄, T.IsTest (T.LiesOn L) b χ → T.LiesOn L M →
      HasSum (fun i => a i * T.op (y i) χ M) c → Tendsto (fun j => T.op (x j) χ M) atTop (𝓝 c) := by
  simp only [← map_sum, toChow_eq] at h
  filter_upwards [eventually_theories_of_rich (eventually_countable_forall.2 fun j => eventually_null (h j) div)] with T h b χ M c t o sum
  exact (sum.comp (tendsto_atTop.2 fun b => (eventually_all_finset b).2 fun i _ => all i)).congr fun j => .symm (by simpa [sub_eq_zero] using h j t o)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] {pr pr' : P → Pair n} {F F' : Lattices n N → ℝ} {σ σ' : ℝ}

def Extends (pr : P → Pair n) (W : P → ℝ) (ζ : Exact.Class P) (F : Lattices n N → ℝ) (σ : ℝ) : Prop := ∃ (a : ℕ → ℝ) (t : ℕ → Term P) (s : ℕ → Finset ℕ),
  (∀ i, (t i).IsValid (frank n - 1) ∧ ∀ᶠ j in atTop, i ∈ s j) ∧ AreCycles pr W a (t · |>.e) (t · |>.f) (t · |>.Θ) F σ ∧
    ∀ j, ∃ r : Multiset (Term P), (∀ t ∈ r, t.IsValid (frank n - 1) ∧ ∀ p ∈ sharp pr, t.e p = 0) ∧ ζ.terms j = (s j).1.map (fun i => a i • t i) + r

namespace Extends
variable (h : Extends pr W ζ F σ)
include h

theorem pull {ρ : Q → P} (k : Pulls ρ) (U : Flat.IsUnits fun p => (pr (ρ p)).chain) : Extends (fun p => pr (ρ p)) (W ∘ ρ) (ζ.pull ρ) F σ := by
  obtain ⟨a, t, s, v, c, h⟩ := h
  refine ⟨a, (t · |>.pull ρ), s, fun i => (v i).imp_left (·.pull k), c.pull k U, fun j => ?_⟩
  obtain ⟨r, z, e⟩ := h j
  exact ⟨r.map (·.pull ρ), Multiset.forall_mem_map_iff.2 fun t m => by exact ⟨(z t m).1.pull k, fun p => (z t m).2 (ρ p)⟩, by simp [Exact.Class.pull, e, Term.pull_smul]⟩

theorem smul (c : ℝ) : Extends pr W (c • ζ) (c • F) σ := by
  obtain ⟨a, t, s, v, k, h⟩ := h
  refine ⟨_, t, s, v, k.smul c, fun j => ?_⟩
  obtain ⟨r, z, e⟩ := h j
  have assoc (b : ℝ) (t : Term P) : (c * b) • t = c • b • t := congrArg (Term.mk _ _) (mul_smul ..)
  exact ⟨r.map (c • ·), Multiset.forall_mem_map_iff.2 fun t m => ⟨(z t m).1.smul c, (z t m).2⟩, by simp [Exact.Class.smul_terms, e, assoc]⟩

theorem add (h' : Extends pr W ξ F' σ) : Extends pr W (ζ + ξ) (F + F') σ := by
  obtain ⟨⟨a, t, s, v, k, h⟩, a', t', s', v', k', h'⟩ := And.intro h h'
  have e : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm
  refine ⟨Sum.elim a a' ∘ e, Sum.elim t t' ∘ e, fun j => ((s j).disjSum (s' j)).map e.symm.toEmbedding, fun i => ?_, ?_, fun j => ?_⟩
  · simp only [Function.comp_apply, Finset.mem_map_equiv, Equiv.symm_symm]
    cases e i <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] <;> [exact v _; exact v' _]
  · convert (k.sum k').equiv e using 2 with i i i <;> dsimp only [Function.comp_apply] <;> cases e i <;> rfl
  obtain ⟨⟨r, z, x⟩, r', z', y⟩ := And.intro (h j) (h' j)
  exact ⟨r + r', fun t m => (Multiset.mem_add.1 m).elim (z t) (z' t), by simp [Exact.Class.add_terms, x, y, Multiset.disjSum, add_add_add_comm]⟩

theorem exists_sum (node : IsNode (sharp pr) L) : ζ.IsValid (frank n - 1) ∧ ∃ (a : ℕ → ℝ) (t : ℕ → Term P) (s : ℕ → Finset ℕ),
    (∀ i, (t i).IsValid (frank n - 1) ∧ ∀ᶠ j in atTop, i ∈ s j) ∧ AreCycles pr W a (t · |>.e) (t · |>.f) (t · |>.Θ) F σ ∧ ∀ j (Φ : Term P → (whole P).Chow L),
      (∀ t : Term P, t.IsValid (frank n - 1) → (∀ p, 0 < L p → t.e p ≤ 0) → Φ t = 0) → ((ζ.terms j).map Φ).sum = ∑ i ∈ s j, Φ (a i • t i) := by
  obtain ⟨a, t, s, v, k, h⟩ := h
  choose r z e using h
  refine ⟨fun j u m => ?_, a, t, s, v, k, fun j Φ zero => ?_⟩
  · rw [e, Multiset.mem_add, Multiset.mem_map] at m
    obtain ⟨i, -, rfl⟩ | m := m
    exacts [(v i).1.smul _, (z j u m).1]
  rw [e, Multiset.map_add, Multiset.sum_add, Multiset.sum_eq_zero (s := (r j).map Φ) (Multiset.forall_mem_map_iff.2 fun t m =>
    zero t (z j t m).1 fun p q => ((z j t m).2 p (node.mem p q)).le), add_zero, Multiset.map_map]; rfl

variable [NeZero n]

theorem move {x} (m : IsMoved (fun p => (pr p).chain) (fun p => (pr' p).chain) (fun p => graph (pr p).det) (fun p => graph (pr' p).det) x) :
    Extends pr' W ζ (moved x F) (σ - spot (span N x.1)) :=
  let ⟨a, t, s, v, k, h⟩ := h; ⟨a, t, s, v, k.move m, (show sharp pr = sharp pr' from Set.ext fun p => by simp [m.1 p]) ▸ h⟩

omit [NeZero n] in
theorem isFinite [IsGauss (Fld n)] (z : IsSpecial Z N pr) {j t p} (mem : t ∈ ζ.terms j) (sharp : p ∈ sharp pr) (pos : 0 < t.e p) : Graph.IsFinite (pr p).det := by
  obtain ⟨a, u, s, -, ⟨g, -, k⟩, h⟩ := h
  obtain ⟨r, zero, e⟩ := h j
  rw [e, Multiset.mem_add, Multiset.mem_map] at mem
  obtain ⟨i, -, rfl⟩ := mem.resolve_right fun m => pos.ne' ((zero t m).2 p sharp)
  obtain ⟨C, k⟩ := k _ rfl i
  have lt := C.lt_graph z.fibre.toPlaces (p := ⟨p, sharp⟩) (lt_of_lt_of_le (b := (u i).e p) pos (k.mem ⟨p, sharp⟩).2)
  generalize spot (C.point _) = x at lt
  exact Graph.isFinite_of_graph (σ := x) (pr p).det_fixed (((pr p).chain.fibreWeight_nonneg N).trans_lt lt).ne'

variable (z : IsSpecial Z N pr) (w : IsShort F σ) (node : IsNode (sharp pr) L) (div : D ∈ (whole P).Div) (pos : 0 ≤ D) (meet : Below (L ⊓ D) Z) (le : D ≤ W ⊔ 0)
include z w node div pos meet le

theorem tendsto : ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn L) b χ → T.IsTest (T.LiesOn Z) b χ → ∀ M, T.LiesOn L M →
    Tendsto (fun j => T.op (ζ.poly D j) χ M) atTop (𝓝 (T.res D (test pr T F Z χ) M)) := by
  obtain ⟨-, a, t, s, v, k, sum⟩ := h.exists_sum node
  filter_upwards [k.hasSum z w node div pos meet le fun i => (v i).1.poly div pos,
    tendsto_of_chow (x := ζ.poly D) (a := a) (y := (t · |>.poly D)) (v · |>.2) node.div fun j => by
      simpa only [Exact.Class.poly, map_multiset_sum, Multiset.map_map, Function.comp_def, Term.smul_poly] using sum j _ fun _ v => term_null v div pos]
    with T k lim b χ x y M o using lim x o (k x y M o)

theorem tendsto_mul (h' : Extends pr' W' ξ F' σ') (z' : IsSpecial Z N pr') (w' : IsShort F' σ') (le' : D ≤ W' ⊔ 0) (same : sharp pr = sharp pr') :
    ∀ᶠ T in theories P d, ∀ ⦃b χ⦄, T.IsTest (T.LiesOn L) b χ → T.IsTest (T.LiesOn Z) b χ → ∀ M, T.LiesOn L M →
      Tendsto (fun j => T.op ((ζ * ξ).poly D j) χ M) atTop (𝓝 (T.res D (test pr T F Z (test pr' T F' Z χ)) M)) := by
  obtain ⟨⟨-, a, t, s, v, k, sum⟩, valid, a', t', s', v', k', sum'⟩ := And.intro (h.exists_sum node) (h'.exists_sum (same ▸ node))
  filter_upwards [k.hasSum_mul z w node div pos meet le k' z' w' le' same fun i j => ((v i).1.mul (v' j).1).poly div pos, z.comm w (z'.isLocal w'),
    eventually_theories_of_rich ((eventually_div div).and (eventually_inf node.div div)), tendsto_of_chow (x := (ζ * ξ).poly D) (a := fun x : ℕ × ℕ => a x.1 * a' x.2)
      (y := fun x => (t x.1 * t' x.2).poly D) (s := fun j => s j ×ˢ s' j) (fun x => by simpa only [Finset.mem_product] using (v x.1).2.and (v' x.2).2) node.div fun j => by
      simp only [Exact.Class.mul_poly, map_multiset_sum, Multiset.map_map, Function.comp_def, Finset.sum_product]
      refine (sum j _ fun _ v z => Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun u m => term_null (v.mul (valid j u m)) div pos fun p q => min_le_of_left_le (z p q))).trans
        (Finset.sum_congr rfl fun i _ => (sum' j _ fun _ u z => term_null (((v i).1.smul _).mul u) div pos fun p q => min_le_of_right_le (z p q)).trans
          (Finset.sum_congr rfl fun l _ => congrArg _ ((congrArg (_ * ·) (smul_mul_smul_comm ..)).trans (mul_smul_comm ..))))] with T k comm ⟨div, inf⟩ lim b χ x y M o
  rw [(thick_liesOn L).res_congr ⟨div, pos⟩ (fun M a b => comm y M ((inf M a b).of_isBelow meet)) o]
  exact lim x o (k x y M o)

end Extends

variable [NeZero n] [IsGauss (Fld n)] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {s : ℝ}

variable (n) in
def cutoffAt (ρ : ℝ → ℝ) (s x : ℝ) : ℝ := ρ (s - x) * Real.exp ((frank n - 1) / 2 * (x - s))

omit [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] in
theorem IsCutoff.cutoffAt (h : IsCutoff 0 ρ) (s) : IsCutoff s (cutoffAt n ρ s) :=
  .mul (ρ := (ρ <| s - ·)) ⟨h.1.comp ((LocallyLipschitz.const s).sub .id), fun z => by simpa [abs_sub_comm] using h.2 z⟩ (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop))

theorem exists_phase {S α} (form : Grand.Cusp.IsForm S α φ) (tame : IsTame N φ) (s : ℝ) : ∃ c : ℂ, ‖c‖ = Real.exp ((frank n - 1) / 2 * -s) ∧
    ∀ {P : Type} [Divisors P] {pr : P → Pair n} {W ζ ξ} {ρ : ℝ → ℝ}, Extends (fun p => scale (-s) (pr p)) W ζ (weight N φ (ρ ·)) 0 →
      Extends (fun p => scale (-s) (pr p)) W ξ (weight N (Complex.I • φ) (ρ ·)) 0 → Extends pr W (c.re • ζ + c.im • ξ) (weightOf N φ (cutoffAt n ρ s)) (-s) := by
  obtain ⟨⟨ω, central⟩, g, e⟩ := And.intro (Grand.Cusp.exists_character S α) (Cusp.mem_frames.1 (Exact.scalar_mem (n := n) s))
  have mem : g⁻¹ ∈ Subgroup.center _ := inv_mem (Subgroup.mem_center_iff.2 fun _ => Cusp.rep_injective (by simp only [map_mul, e, Exact.adelic_scalar_comm]))
  obtain ⟨z, ez⟩ := Matrix.GeneralLinearGroup.center_eq_range_scalar.le mem
  have eq h : φ (h * g⁻¹) = ω z * φ h := by rw [Subgroup.mem_center_iff.1 mem, ← ez]; exact central φ form z h
  have value (c : ℂ) (y : Lattices n N) : Cusp.value N (fun h => c * φ h) y = c * Cusp.value N φ y := by
    simpa [Cusp.value, Function.comp_def, Pi.zero_def] using (Function.apply_extend (c * ·) (Cusp.lattice N) (g := (φ ·⁻¹)) 0 y).symm
  obtain ⟨c, ec⟩ : ∃ c : ℂ, c * ω z = Real.exp ((frank n - 1) / 2 * -s) := ⟨_, div_mul_cancel₀ _ (ω z).coe_ne_zero⟩
  refine ⟨c, by simpa [-Complex.ofReal_exp] using congrArg norm ec, fun {P _ pr W ζ ξ ρ} a b => ?_⟩
  convert ((a.smul c.re).add (b.smul c.im)).move (pr' := pr) (x := ⟨_, Exact.scalar_mem s⟩) ⟨by simp [Exact.scale_chain, look, Exact.scalar_toGL, Exact.scalar_neg],
    by simp [Exact.scale_graph, position_toGL, Exact.scalar_det]⟩ using 1
  swap; simp
  rw [show c.re • weight N φ (ρ ·) + c.im • weight N (Complex.I • φ) (ρ ·) = weight (n := n) N φ (c * ρ ·) by ext; simp [weight, Pi.smul_def, value]; ring, moved_weight tame e]
  ext y
  simp only [weightOf, weight, cutoffAt, eq, value, Exact.scalar_spot, sub_neg_eq_add]
  rw [mul_mul_mul_comm, ec, mul_assoc (ρ _), ← Real.exp_add, ← mul_assoc, ← Complex.ofReal_mul]; ring_nf

end FormsAsCovers.Summit.Fibres
