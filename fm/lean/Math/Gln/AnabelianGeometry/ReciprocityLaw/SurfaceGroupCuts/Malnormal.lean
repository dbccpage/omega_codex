import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Heisenberg

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.MalnormalCuspGroups
open Filter Topology Subgroup

variable {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
  (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n)
include h hgn

theorem exists_characters : ∃ x : G, ∀ y ∈ insert 1 (Set.range c),
    ∃ ψ : G →* Multiplicative (ZMod 3), IsLocallyConstant ψ ∧ ψ y = 1 ∧ ψ x ≠ 1 := by
  have key (γ : Fin n → Multiplicative (ZMod 3)) (hγ : ∏ i, γ i = 1) :
      ∃ ψ : G →* Multiplicative (ZMod 3), IsLocallyConstant ψ ∧ (∀ i, ψ (a i) = .ofAdd 1) ∧
        ∀ i, ψ (c i) = γ i := by
    obtain ⟨ψ, ⟨hψ, ha, -, hc⟩, -⟩ := h.2 _ (fun _ => .ofAdd 1) 1 γ
      (by simpa [surfaceWord, List.prod_ofFn] using hγ)
    exact ⟨ψ, hψ, congrFun ha, congrFun hc⟩
  obtain rfl | hg := g.eq_zero_or_pos
  swap
  · obtain ⟨ψ, hψ, ha, hc⟩ := key 1 (by simp)
    refine ⟨a ⟨0, hg⟩, fun y hy => ⟨ψ, hψ, ?_, by rw [ha]; decide⟩⟩
    obtain rfl | ⟨i, rfl⟩ := hy
    exacts [map_one ψ, hc i]
  obtain ⟨i, j, k, hij, hik, hjk⟩ :=
    (Fintype.two_lt_card_iff (α := Fin n)).1 (by simpa using hgn)
  have two (u v : Fin n) := key (Pi.mulSingle u (.ofAdd 1) / Pi.mulSingle v (.ofAdd 1)) (by simp)
  have main (l : Fin n) : ∃ ψ : G →* Multiplicative (ZMod 3),
      IsLocallyConstant ψ ∧ ψ (c l) = 1 ∧ ψ (c i / c j) ≠ 1 := by
    obtain rfl | hi := eq_or_ne l i
    · exact (two j k).imp fun ψ ⟨hψ, _, hc⟩ => ⟨hψ, by simp [hc, hij, hik, hjk]⟩
    obtain rfl | hj := eq_or_ne l j
    · exact (two i k).imp fun ψ ⟨hψ, _, hc⟩ => ⟨hψ, by simp [hc, hi, hik, hjk]⟩
    · exact (two i j).imp fun ψ ⟨hψ, _, hc⟩ => ⟨hψ, by simp +decide [hc, hi, hj, hij, hij.symm]⟩
  refine ⟨c i / c j, ?_⟩
  rintro _ (rfl | ⟨l, rfl⟩)
  exacts [(main i).imp fun ψ H => ⟨H.1, map_one ψ, H.2.2⟩, main l]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_not_cuspidal : ∃ y : G, y ≠ 1 ∧ IsProP 3 y ∧ ∀ i d, d⁻¹ * y * d ∉ procyclicClosure (c i) := by
  obtain ⟨x, hx⟩ := exists_characters h hgn
  obtain ⟨y, -, hy, H⟩ := exists_proP Nat.prime_three x
  have key (z) (hz : z ∈ insert 1 (Set.range c)) (d : G) : d⁻¹ * y * d ∉ procyclicClosure z := fun hd => by
    obtain ⟨ψ, hψ, hz, hx⟩ := hx z hz
    obtain ⟨k, hk, e⟩ := H _ ψ hψ
    have h3 : ∀ u : Multiplicative (ZMod 3), u ^ 3 = 1 := by decide
    exact hk (orderOf_eq_prime (h3 _) hx ▸ orderOf_dvd_of_pow_eq_one
      (by simpa [hz, e] using map_mem_zpowers hψ hd))
  exact ⟨y, fun e => key 1 (.inl rfl) 1 (by simp [e]), hy, fun i => key _ (.inr ⟨i, rfl⟩)⟩

theorem exists_proP_cusp (i : Fin n) {p : ℕ} (hp : p.Prime) :
    ∃ y ∈ procyclicClosure (c i), y ≠ 1 ∧ IsProP p y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨C, _, _, f, hf, -, hi, -⟩ := Heisenberg.exists_lift (1 : Multiplicative (ZMod p) →* Unit)
    h hgn (fun _ => ⟨1, rfl⟩) (q := 1) .one (w := fun _ => .ofAdd 1) (fun _ => rfl) i i
  obtain ⟨y, hy, h1, hyp⟩ := exists_proP_of_dvd (x := c i) hp hf
    (by simp [hi, orderOf_injective _ Heisenberg.constant_injective])
  exact ⟨y, hy, ne_one_of_map h1, hyp⟩

theorem eq_and_mem [T2Space G] {i j : Fin n} {x d : G} (hx : x ≠ 1) (hi : x ∈ procyclicClosure (c i))
    (hj : d⁻¹ * x * d ∈ procyclicClosure (c j)) : j = i ∧ d ∈ procyclicClosure (c i) := by
  have key {Q : Type} [Group Q] [Finite Q] (q : G →* Q) (hq : IsLocallyConstant q) (hx : q x ≠ 1) :
      j = i ∧ q d ∈ zpowers (q (c i)) := by
    obtain ⟨W, _, _, π, w, hπ, hw, H⟩ := Heisenberg.exists_malnormal_lifts (fun l => q (c l)) i
    obtain ⟨C, _, _, f, hf, hq, fi, fj⟩ := Heisenberg.exists_lift π h hgn hπ hq hw i j
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (map_mem_zpowers hf hi)
    obtain ⟨l, hl⟩ := mem_powers_iff_mem_zpowers.2 (map_mem_zpowers hf hj)
    simp only [fi, fj, ← map_pow] at hk hl
    have e : f d * Heisenberg.constant (w j ^ l) = Heisenberg.constant (w i ^ k) * f d := by
      rw [hk, hl]; simp [mul_assoc]
    rw [← hq x 1, ← hk, Heisenberg.constant_apply_left, map_pow, hw] at hx
    exact hq d 1 ▸ H j _ k l hx (by simpa [SemiconjBy, -map_pow] using congr(($e).left 1))
  obtain ⟨N, hN⟩ := exists_openNormal (eventually_ne_nhds hx.symm)
  have hN : (x : G ⧸ N.toSubgroup) ≠ 1 := fun e => hN x ((QuotientGroup.eq_one_iff x).1 e) rfl
  refine ⟨(key _ (isLocallyConstant_mk N) hN).1, mem_procyclicClosure_iff.2 fun M => ?_⟩
  obtain ⟨-, k, hk⟩ := key ((QuotientGroup.mk' N.toSubgroup).prod (QuotientGroup.mk' M.toSubgroup))
    ((isLocallyConstant_mk N).prodMk (isLocallyConstant_mk M)) fun e => hN (congrArg Prod.fst e)
  exact ⟨k, congrArg Prod.snd hk⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.MalnormalCuspGroups
