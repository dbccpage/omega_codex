import Gln.AnabelianGeometry.Foundations.Curves.Nets.DivisorUniqueness

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
def MembersThroughPointHyperplaneEff : Prop := ∀ (y g : F) (F0 : HDiv k F), IsFunField k F → IsAlgClosed k → 0 ≤ F0 →
  LinearIndependent k ![(1 : F), y, g] → InL F0 y → InL F0 g →
  (∀ x : HPlace k F, ∃ s D, s ≠ 0 ∧ IsNetMember y g F0 s D ∧ D x = 0) →
  ∀ x : HPlace k F, ∃ l : Module.Dual k (Fin 3 → k), l ≠ 0 ∧
    (∀ s, s ≠ 0 → (l s = 0 ↔ ∃ D, IsNetMember y g F0 s D ∧ 1 ≤ D x)) ∧
    (F0 x = 0 → ∀ s, (l s = 0 ↔
      x.1.valuation (algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g) < 1))

theorem netExistsOddChar_of_choice_effective (p : ℕ) (hC : GoodNetChoice k F p) (hF : MembersThroughPointHyperplaneEff k F)
    (hS : DivisorConstMul k F) (hU : DivisorUniqueAlgClosed k F) : NetExistsOddChar k F p := by
  intro hFF hk hc hp hp2 y Z B0 hy hZ hZB hB0 hB0ne
  obtain ⟨g, W, hW, hWB, hli, hyL, hgL, hN⟩ := hC hFF hk hc hp hp2 y Z B0 hy hZ hZB hB0 hB0ne
  choose l hl0 hl1 hl2 using hF y g (B0 + W) hFF hk (add_nonneg hB0.1 hW.1) hli hyL hgL hN.basePointFree₄
  choose sx hsx using hN.tan
  obtain ⟨De, hDi, hDd, hDs, hDdiv⟩ := hN.De
  have memS : ∀ (s : Fin 3 → k) (c : k), c ≠ 0 → ∀ D,
      (IsNetMember y g (B0 + W) (c • s) D ↔ IsNetMember y g (B0 + W) s D) := by
    intro s c hc D
    unfold IsNetMember
    have e : algebraMap k F ((c • s) 0) + algebraMap k F ((c • s) 1) * y +
        algebraMap k F ((c • s) 2) * g = algebraMap k F c *
        (algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g) := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    rw [e]
    exact hS _ c _ hc
  have uniq : ∀ s D D', IsNetMember y g (B0 + W) s D → IsNetMember y g (B0 + W) s D' → D = D' :=
    fun s D D' h h' => sub_left_inj.1 (hU hFF hk _ _ _ h h')
  let N : VectorNetData k :=
    { X := HPlace k F
      Red := HasReducedMember y g (B0 + W)
      Red_ne := fun s h => h.1
      Red_cone := fun s c hc h => ⟨smul_ne_zero hc h.1, h.2.choose, (memS s c hc _).2 h.2.choose_spec.1,
        h.2.choose_spec.2⟩
      l := l
      l_ne := hl0
      sx := sx
      point_ne_zero₂ := fun x => (hsx x).1
      point_on_line := fun x => (hl1 x (sx x) (hsx x).1).2
        ⟨(hsx x).2.choose, (hsx x).2.choose_spec.1, by have := (hsx x).2.choose_spec.2; omega⟩
      RedX := HasReducedResidualMember y g (B0 + W)
      RedX_on := fun x s h => ⟨(hl1 x s h.1).2 ⟨h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.1⟩, h.1⟩
      RedX_cone := fun x s c hc h => ⟨smul_ne_zero hc h.1, h.2.choose,
        (memS s c hc _).2 h.2.choose_spec.1, h.2.choose_spec.2⟩
      nonred := by
        intro s hs hnr
        obtain ⟨D, hm, hD0⟩ := hN.mem s hs
        have hex : ∃ V, 2 ≤ D V := by
          by_contra h
          push_neg at h
          exact hnr ⟨hs, D, hm, hD0, fun V => by have := h V; omega⟩
        obtain ⟨V, hV⟩ := hex
        obtain ⟨c, hc⟩ := hN.tan_uniq V s (sx V) ⟨hs, D, hm, hV⟩ (hsx V)
        exact ⟨V, c, hc⟩
      redX_of_red := by
        classical
        intro x s hls hr
        obtain ⟨hs, D, hm, hD0, hD1⟩ := hr
        obtain ⟨D', hm', h1⟩ := (hl1 x s hs).1 hls
        obtain rfl := uniq s D D' hm hm'
        refine ⟨hs, D, hm, h1, ?_, ?_⟩
        · rw [Finsupp.le_def]
          intro V
          have h0 : 0 ≤ D V := by simpa using (Finsupp.le_def.1 hD0) V
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_cases h : x = V
          · subst h; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_apply, if_neg h]; omega
        · intro V
          have := hD1 V
          simp only [Finsupp.coe_sub, Pi.sub_apply]
          by_cases h : x = V
          · subst h; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_apply, if_neg h]; omega
      finite_exceptional_points := hN.finiteNonreducedTangent.subset (fun x hx => ⟨sx x, hsx x, hx⟩)
      De := De
      Form_irreducible := hDi
      Form_homogeneous_degree := hDd
      Form_vanishes_at_point := fun x => hDs x _ (hsx x)
      Form_divisibility := fun G hG hinf => hDdiv G hG (hinf.mono (fun x hx => ⟨sx x, hsx x, hx⟩)) }
  exact ⟨g, W, N, id, hW, hWB, Function.surjective_id, hli, hyL, hgL, fun s => Iff.rfl,
    fun x s => Iff.rfl, fun x s hs => hl1 x s hs, fun x s h0 => hl2 x h0 s, hN.line⟩

end G
end PadicSections
