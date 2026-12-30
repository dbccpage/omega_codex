import Gln.GaussianModel.AllRanks.HodgeSign.Nullity

namespace Grand.Sign.Nullity
open Chow (of)
open Set Filter
variable {U J : Type} [AddCommGroup U] {ω D : Val U → ℝ} (N : Nullity U)

structure Moves (ω : Val U → ℝ) (l : Filter U) : Prop where
  neBot : l.NeBot
  le : ∀ᶠ c in l, ∀ᶠ G : Val U in N.places, G c ≤ ω G
  null {Z ζ} : IsBasic Z → of ω * ζ ∈ N.null Z → ∀ᶠ c in l, ζ ∈ N.null (Z ∩ {G | G c ≠ ω G})

def HasGenericMembers : Prop := ∀ a b : U, ∃ l, N.Moves (fun G => max (G a) (G b)) l

theorem neBot_bind {α β : Type} {l : Filter α} {m : α → Filter β} (a : l.NeBot) (b : ∀ x, (m x).NeBot) : (l.bind m).NeBot :=
  ⟨fun e => let ⟨x, h⟩ := (eventually_bind.1 (eventually_false_iff_eq_bot.2 e)).exists; (b x).ne (eventually_false_iff_eq_bot.1 h)⟩

namespace HasGenericMembers
variable {N} (rich : N.HasGenericMembers)
include rich

theorem sup (t : IsToric ω) {l} (h : N.Moves ω l) (b : U) : ∃ l, N.Moves (fun G => max (G b) (ω G)) l := by
  choose m g using rich b
  refine ⟨l.bind m, neBot_bind h.neBot fun a => (g a).neBot, eventually_bind.2 ?_, fun {Z ζ} z n => eventually_bind.2 ?_⟩
  · exact h.le.mono fun a x => (g a).le.mono fun c y => (x.and y).mono fun G e => e.2.trans (max_le_max le_rfl e.1)
  have z' := z.inter (.lt (isToric_unit b) t)
  have n' := (Submodule.sub_mem_iff_right _ (N.mono n inter_subset_left)).1
    (N.congr z' ((isToric_unit b).max t) t (N.mem_empty ζ) (.of_forall fun G m _ => max_eq_right (le_of_lt m.2)))
  filter_upwards [h.le, h.null z' n'] with a x u
  have e : ∀ᶠ G : Val U in N.places, G ∈ Z → G ∉ Z ∩ {G | G b < ω G} ∩ {G | G a ≠ ω G} → max (G b) (ω G) = max (G b) (G a) :=
    x.mono fun G => by simp only [mem_inter_iff, mem_ofPred_eq]; grind
  filter_upwards [(g a).null z ((Submodule.sub_mem_iff_right _ n).1 (N.congr z ((isToric_unit b).max t) (by fun_prop) u e))] with c v
  exact N.subset (N.union u v le_rfl) (e.mono fun G => by simp only [mem_inter_iff, mem_union, mem_ofPred_eq]; grind)

theorem moves (p : IsPolytope ω) : ∃ l, N.Moves ω l := by
  obtain ⟨s, h, rfl⟩ := p
  induction h using Finset.Nonempty.cons_induction with
  | singleton a => simpa using rich a a
  | cons b s _ h ih => simpa only [Finset.sup'_cons h] using rich.sup (IsPolytope.toric ⟨s, h, rfl⟩) ih.choose_spec b

theorem members [Finite J] {L : J → Val U → ℝ} (p : ∀ j, IsPolytope (L j)) : ∃ l : Filter (J → U), l.NeBot ∧
    (∀ᶠ c in l, ∀ j, ∀ᶠ G : Val U in N.places, G (c j) ≤ L j G) ∧ ∀ {I : Type} [Fintype I] (e : I → J), e.Injective → ∀ {Z ζ}, IsBasic Z →
      (∏ i, of (L (e i))) * ζ ∈ N.null Z → ∀ᶠ c in l, ζ ∈ N.null (Z ∩ {G | ∀ i, G (c (e i)) ≠ L (e i) G}) := by
  classical
  have := Fintype.ofFinite J
  suffices ∀ t : Finset J, ∃ l : Filter (J → U), l.NeBot ∧ (∀ᶠ c in l, ∀ j ∈ t, ∀ᶠ G : Val U in N.places, G (c j) ≤ L j G) ∧ ∀ s ⊆ t, ∀ {Z ζ},
      IsBasic Z → (∏ j ∈ s, of (L j)) * ζ ∈ N.null Z → ∀ᶠ c in l, ζ ∈ N.null (Z ∩ {G | ∀ j ∈ s, G (c j) ≠ L j G}) by
    obtain ⟨l, n, a, b⟩ := this .univ
    exact ⟨l, n, by simpa using a, fun e i _ _ z h => by simpa using b (.map ⟨e, i⟩ .univ) (Finset.subset_univ _) z (by simpa using h)⟩
  intro t
  induction t using Finset.induction with
  | empty => exact ⟨⊤, inferInstance, by simp, by simp +contextual⟩
  | insert j t nj ih =>
    obtain ⟨l, n, a, b⟩ := ih
    obtain ⟨m, h⟩ := rich.moves (p j)
    refine ⟨l.bind fun c => m.map (Function.update c j), neBot_bind n fun _ => h.neBot.map _, ?_, fun s sub Z ζ z u => ?_⟩ <;>
      simp only [eventually_bind, eventually_map]
    · refine a.mono fun c x => h.le.mono fun v y i mi => ?_
      obtain rfl | n := eq_or_ne i j
      · simpa using y
      · simpa [n] using x i (by simpa [n] using mi)
    by_cases mj : j ∈ s
    · rw [← Finset.prod_erase_mul _ _ mj, mul_assoc] at u
      refine (b _ (Finset.subset_insert_iff.1 sub) z u).mono fun c x =>
        (h.null (z.inter (.all _ fun i => .ne (isToric_unit (c i)) (p i).toric)) x).mono fun v y => N.mono y fun G g => ?_
      exact ⟨⟨g.1, fun i mi => by simpa [Finset.ne_of_mem_erase mi] using g.2 i (Finset.mem_of_mem_erase mi)⟩, by simpa using g.2 j mj⟩
    · exact (b s ((Finset.subset_insert_iff_of_notMem mj).1 sub) z u).mono fun c x => .of_forall fun v => N.mono x fun G g =>
        ⟨g.1, fun i mi => by simpa [ne_of_mem_of_not_mem mi mj] using g.2 i mi⟩

theorem lefschetz {φ q} (p : IsPolytope ω) (e : IsEffective D) (p' : IsPolytope (ω - D)) (x : of ω * φ ∈ N.null univ)
    (y : of (ω - D) * q ∈ N.null {G | 0 < D G}) : of D * q * φ ∈ N.zero := by
  obtain ⟨l, h⟩ := rich.moves p
  obtain ⟨l', h'⟩ := rich.moves p'
  have := h.neBot
  have := h'.neBot
  obtain ⟨b, lb, nb⟩ := (h.le.and (h.null .univ x)).exists
  obtain ⟨a, la, na⟩ := (h'.le.and (h'.null (.lt .zero e.toric) y)).exists
  have e₁ := e.inf (isEffective_poles (b - a))
  have u := N.congr .univ (p.sub_unit a).toric (isToric_poles (b - a)) nb (la.mono fun G => by
    have : 0 ≤ D G := e.nonneg G
    simp only [poles, map_sub, Pi.sub_apply, mem_inter_iff, mem_ofPred_eq]; grind)
  have v := N.congr .univ e.toric e₁.toric nb (la.mono fun G => by
    simp only [poles, map_sub, Pi.sub_apply, Pi.inf_apply, mem_inter_iff, mem_ofPred_eq]; grind)
  rw [Chow.of_sub_unit p.toric, Submodule.sub_mem_iff_right _ x] at u
  have w := N.lefschetz (φ := φ) (q := q) (one_mem _) e₁ ⟨(isToric_poles (b - a)).sub e₁.toric, sub_nonneg.2 inf_le_right⟩ (add_sub_cancel ..)
    (by rwa [one_mul]) (N.subset (by rwa [one_mul]) (lb.mono fun G => by
      simp only [poles, map_sub, Pi.sub_apply, Pi.inf_apply, Pi.zero_apply, mem_inter_iff, mem_ofPred_eq]; grind))
  convert add_mem w (N.mem_zero (Ideal.mul_mem_left _ q v)) using 1
  ring

end HasGenericMembers
end Grand.Sign.Nullity
