import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.PoleOrderBasisStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.RiemannRochFiltration
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.ClearingDenominators
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.PoleOrderFamilySpans

noncomputable section

open Classical

namespace PadicSections.G.PoleOrderBasis

open PadicSections.B PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace PadicSections.G.ExactPoleOrder₂ PadicSections.G.LargePoleOrderExistence PadicSections.G.PoleOrderFamily
  PadicSections.G.PoleOrderFamilySpans PadicSections.G.FractionAuxiliary PadicSections.G.PoleOrderBasisStatement

theorem str : Str := by
  intro k Fk _ _ _ g hK hF hg v
  have := hK
  obtain ⟨-, hu, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k Fk hF
  obtain ⟨π, hπ⟩ := hu v
  set n := 2 * g + 1 with harderNarasimhan_def
  have hn : 0 < n := by omega
  obtain ⟨t, ht⟩ := exists_pole_order_of_two_mul_genus_le hK hF hg hπ (m := n) (by omega)
  have hexist : ∀ i, ∃ m, (∃ f, HasExactPoleOrder v π f m) ∧ m % n = i % n := fun i =>
    ⟨i % n + n * (2 * g), exists_pole_order_of_two_mul_genus_le hK hF hg hπ (le_add_left (Nat.le_mul_of_pos_left _ hn)),
      by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]⟩
  let mi : ℕ → ℕ := fun i => Nat.find (hexist i)
  have hmod : ∀ i, mi i % n = i % n := fun i => (Nat.find_spec (hexist i)).2
  have hmin : ∀ i m, (∃ f, HasExactPoleOrder v π f m) → m % n = i % n → mi i ≤ m := fun i m h1 h2 =>
    Nat.find_min' (hexist i) ⟨h1, h2⟩
  let b : ℕ → Fk := fun i => if i = 0 then 1 else Classical.choose (Nat.find_spec (hexist i)).1
  have hb0 : b 0 = 1 := if_pos rfl
  have hb : ∀ i, HasExactPoleOrder v π (b i) (mi i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hb0, mi_zero_eq_zero hmin]
      exact ex_one
    · have : b i = Classical.choose (Nat.find_spec (hexist i)).1 := if_neg hi
      rw [this]
      exact Classical.choose_spec (Nat.find_spec (hexist i)).1
  have hspan := W_span hK hF hπ hn ht hb hmod hmin hb0
  have spanR : ∀ (N : ℕ) (f : Fk), f ∈ LSp ((N : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk) →
      f ∈ Submodule.span k (Set.range (PoleOrderFamily₂ n t b)) := fun N f hf =>
    Submodule.span_mono (Set.image_subset_range _ _) (hspan N f hf)
  refine ⟨PoleOrderFamily₂ n t b, odf n mi, W_zero hb0, odf_injective hn hmod,
    fun j => (ex_iff hK hF hπ _ _).1 (W_ex hπ ht hb j), hspan, ?_, ?_, ?_, ?_⟩
  · have hpq : ∀ p q : ℕ, ∃ (M : ℕ) (c : ℕ → k),
        b p * b q = ∑ l ∈ Finset.range M, c l • PoleOrderFamily₂ n t b l := by
      intro p q
      have hmem := ((ex_iff hK hF hπ _ _).1 (ex_mul hπ (hb p) (hb q))).1
      obtain ⟨T, hT⟩ := PadicSections.G.RiemannRochFiltration.span_to_A (K := k) (spanR _ _ hmem)
      obtain ⟨M, c, -, hc⟩ := hT ⊤ (fun x _ => IntermediateField.mem_top)
      exact ⟨M, c, hc⟩
    choose Mpq cpq hpq using hpq
    let S : Finset k := insert 0 (((Finset.range n) ×ˢ (Finset.range n)).biUnion
      fun pq => (Finset.range (Mpq pq.1 pq.2)).image (cpq pq.1 pq.2))
    refine ⟨S, fun i j => ?_⟩
    set p := i % n with hp
    set q := j % n with hq
    set s := i / n + j / n with hs
    set ns := n * s with hns
    have hij : PoleOrderFamily₂ n t b i * PoleOrderFamily₂ n t b j = t ^ s * (b p * b q) := by
      simp only [PoleOrderFamily₂, hs, pow_add]
      ring
    refine ⟨ns + Mpq p q, fun l => if ns ≤ (l : ℕ) then cpq p q ((l : ℕ) - ns) else 0,
      fun l => ?_, ?_⟩
    · beta_reduce
      split_ifs with h
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨(p, q), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hn),
          Finset.mem_range.2 (Nat.mod_lt _ hn)⟩, Finset.mem_image.2 ⟨(l : ℕ) - ns, ?_, rfl⟩⟩
        have := l.2
        rw [Finset.mem_range]
        show (l : ℕ) - ns < Mpq p q
        omega
      · exact Finset.mem_insert_self _ _
    · rw [hij, hpq p q, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun l : ℕ => (if ns ≤ l then cpq p q (l - ns) else 0) • PoleOrderFamily₂ n t b l),
        Finset.sum_range_add]
      have hz : ∑ x ∈ Finset.range ns, (if ns ≤ x then cpq p q (x - ns) else 0) • PoleOrderFamily₂ n t b x = 0 :=
        Finset.sum_eq_zero (fun l hl => by
          rw [Finset.mem_range] at hl
          rw [if_neg (by omega), zero_smul])
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, mul_smul_comm, W_shift hn,
        add_comm l]
  · refine ⟨Finset.range (n + 1), fun T hT j => ?_⟩
    have htT : t ∈ T := by
      have := hT n (Finset.mem_range.2 (by omega))
      simpa [PoleOrderFamily₂, Nat.div_self hn, Nat.mod_self, hb0] using this
    have hbT : ∀ i < n, b i ∈ T := fun i hi => by
      have := hT i (Finset.mem_range.2 (by omega))
      simpa [PoleOrderFamily₂, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] using this
    show t ^ (j / n) * b (j % n) ∈ T
    exact mul_mem (pow_mem htT _) (hbT _ (Nat.mod_lt _ hn))
  · obtain ⟨f1, hf1⟩ := exists_pole_order_of_two_mul_genus_le hK hF hg hπ (m := 2 * g) le_rfl
    obtain ⟨f2, hf2⟩ := exists_pole_order_of_two_mul_genus_le hK hF hg hπ (m := 2 * g + 1) (by omega)
    obtain ⟨j₁, hj₁⟩ := hit hn hmod hmin hf1
    obtain ⟨j₂, hj₂⟩ := hit hn hmod hmin hf2
    exact ⟨j₁, j₂, by rw [hj₁, hj₂]⟩
  · intro s
    obtain ⟨h, hh0, N, N', hN, hN'⟩ := frac_aux hK hF hg v s
    exact ⟨h * s, spanR N' _ hN', h, spanR N _ hN, hh0, (mul_div_cancel_left₀ s hh0).symm⟩

end PadicSections.G.PoleOrderBasis
