import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter Complex ComplexConjugate AutomorphicGLn.Statement SteinbergRankThree.Full.Cases

namespace GeneralLinearForms.Link.R
namespace MemP

theorem to_large {P : ℕ → Prop} (h : ∀ᶠ v : Place ℚ in cofinite, P (ResidueFieldSize v)) : ∀ᶠ p in large, P p := large_place.2 h

theorem EigenformSums.unit {a : Place ℚ → Multiset ℂ} (h : Eig a) : ∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ = 1 := by
  obtain ⟨n, -, f, hf⟩ := h
  filter_upwards [hf, FormsAsCovers.Close.tempered_params f] with v e t
  rw [e]; exact t

theorem forms {Q : RationalCuspForms} (hC : FormsAsCovers.Statement.Complete Q) (l : Multiset (Place ℚ → Multiset ℂ)) (hl : ∀ c ∈ l, Eig c) :
    ∃ L : Multiset Q.Form, (∀ σ ∈ L, Eig fun p : Place ℚ => Q.α σ (ResidueFieldSize p)) ∧
      ∀ᶠ p : Place ℚ in cofinite, l.bind (· p) = Q.params L (ResidueFieldSize p) ∧ ∀ z ∈ Q.params L (ResidueFieldSize p), ‖z‖ ≤ 1 := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨0, by simp, .of_forall fun p => by simp [RationalCuspForms.params]⟩
  | cons c l ih =>
    obtain ⟨L, hL, e⟩ := ih fun c hc => hl c (Multiset.mem_cons_of_mem hc)
    obtain ⟨n, hn, f, hf⟩ := hl c (Multiset.mem_cons_self c l)
    obtain ⟨σ, hσ⟩ := hC n hn f
    have hE : Eig fun p : Place ℚ => Q.α σ (ResidueFieldSize p) := ⟨n, hn, f, hσ⟩
    refine ⟨σ ::ₘ L, fun τ hτ => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hτ with rfl | h
      exacts [hE, hL τ h]
    · filter_upwards [e, hf, hσ, EigenformSums.unit hE] with p e a b u
      simp only [RationalCuspForms.params, Multiset.cons_bind] at e ⊢
      refine ⟨by rw [e.1, a, b], fun z hz => ?_⟩
      rcases Multiset.mem_add.1 hz with h | h
      exacts [(u z h).le, e.2 z h]

end MemP
open MemP

theorem s_mem : St_mem := by
  classical
  intro k _ _ _ Q F hQ hB hC π δ hπ ⟨l, hl, hδ⟩ e
  obtain ⟨L, hL, hp⟩ := forms hC l hl
  by_contra hne
  have hmem : π ∉ L := fun h => hne (hL π h)
  obtain ⟨π', hπ'⟩ := hB.twist π
  have u : ∀ᶠ p in large, ∀ z ∈ Q.α π p, ‖z‖ = 1 := to_large hπ
  have tw : ∀ᶠ p in large, ‖quadChar k p‖ = 1 ∧ Q.α π' p = (Q.α π p).map (quadChar k p * ·) := by
    filter_upwards [large_prime, large_le (AutomorphicGLn.Converse.Rational.eventually_unramified k)] with p hp hd
    refine ⟨?_, hπ' p hp (.inr (AutomorphicGLn.Converse.Rational.quadChar_ne_zero hp hd))⟩
    rcases mul_self_eq_one_iff.1 (AutomorphicGLn.Converse.Rational.quadChar_mul_self (k := k) hp hd) with h | h <;> simp [h]
  have t : Tame (Q.α π) := tame_of_le (u.mono fun p h z hz => (h z hz).le)
  have t' : Tame (Q.α π') := tame_of_le <| by
    filter_upwards [u, tw] with p h w z hz
    rw [w.2] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, w.1, h y hy, mul_one]
  have d0 := orthogonal_sum hQ t hmem (to_large (P := fun p => ∀ z ∈ Q.params L p, ‖z‖ ≤ 1) (hp.mono fun p h => h.2))
  have s : ∀ᶠ p in large, (Q.params L p).sum = (1 + quadChar k p) * (Q.α π p).sum := by
    refine to_large (P := fun p => (Q.params L p).sum = (1 + quadChar k p) * (Q.α π p).sum) ?_
    filter_upwards [hp, hδ, e] with p a b c
    rw [← a.1, ← b, c]
  have d1 := ((orthogonal hQ t t).add (orthogonal hQ t t')).congr (g := fun p => ((Q.α π p).sum * conj (Q.params L p).sum).re) <| by
    filter_upwards [s, tw] with p a w
    rw [a, w.2, Multiset.sum_map_mul_left, Multiset.map_id', add_mul, one_mul, map_add, mul_add, add_re]
  have := d0.unique d1
  split_ifs at this with h1 h2 <;> first | exact h1 rfl | norm_num at this

end GeneralLinearForms.Link.R
