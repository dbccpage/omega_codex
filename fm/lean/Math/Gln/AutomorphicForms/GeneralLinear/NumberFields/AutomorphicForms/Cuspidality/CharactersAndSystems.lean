import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InducedCharacterMeans

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)

namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

namespace CharactersAndSystems
variable {K : Type} [Field K] [NumberField K] {M : Model} {φ ψ : C(M.H K, ℂ)} {γ δ : Sys K}

theorem dim {f : Form K} (h : HasSatakeSystem f γ) (t : M.Tr φ γ) : IsChar f.n φ := by
  simpa [RealIsobaricSum.rank] using ((s_rules M K).2.2.1.dim φ γ ⟨1, fun _ => f, 0⟩ t ⟨fun _ => rfl, h.mono fun v a => ⟨fun _ => γ v, fun _ => a, by simp⟩⟩).1

theorem add (a : M.Tr φ γ) (b : M.Tr ψ δ) : M.Tr (φ + ψ) (γ + δ) :=
  ⟨a.1.elim fun _ x => b.1.elim fun _ y => ⟨_, x.add y⟩, (a.2.and b.2).mono fun v h u f j => by
    rw [ContinuousMap.add_apply, h.1 u f, h.2 u f, Pi.add_apply, FunctorialLifts₂.ps_add]⟩

theorem zero : M.Tr (K := K) 0 0 := ⟨⟨0, 1, continuous_const, fun _ => one_mem _, fun _ => by simp⟩, .of_forall fun _ _ _ _ => by simp [FunctorialLifts₂.ps]⟩

theorem isCuspidalSystem_of_eventuallyEq (h : IsCuspidalSystem γ) (e : γ =ᶠ[cofinite] δ) : IsCuspidalSystem δ := h.imp fun _ a => (e.and a).mono fun _ x => x.1 ▸ x.2

theorem card {d : ℕ} (t : M.Tr φ γ) (h : IsChar d φ) : ∀ᶠ v in cofinite, (γ v).card = d := by
  filter_upwards [t.2, M.ex K] with v a ⟨u, f⟩
  have := a u f 0
  rw [pow_zero, h.map_one] at this
  simpa [FunctorialLifts₂.ps] using this.symm

theorem sys {φ : M.H K → ℂ} (h : Eff φ) : ∃ (ψ : C(M.H K, ℂ)) (γ : Sys K), M.Tr ψ γ ∧ ⇑ψ = φ :=
  have ⟨d, h⟩ := h
  have ⟨γ, t⟩ := M.sys K ⟨φ, h.continuous⟩ d h
  ⟨_, γ, t, rfl⟩
end CharactersAndSystems
open CharactersAndSystems

theorem characterSystemCorrespondenceAllFields_holds : CharacterSystemCorrespondenceAllFields := fun c m M P x K _ _ => by
  have T := (s_rules M K).2.2.1
  have c := c (M.H K)
  have m := m K
  have eq (φ ψ) (γ δ : Sys K) (a : M.Tr φ γ) (b : M.Tr ψ δ) : φ = ψ ↔ γ =ᶠ[cofinite] δ := by
    refine ⟨fun e => (T.congr _ _ _ a).1 (e ▸ b), fun e => ?_⟩
    obtain ⟨⟨d, hd⟩, a⟩ := (T.congr _ _ _ a).2 e
    obtain ⟨⟨d', hd'⟩, b⟩ := b
    exact DFunLike.coe_injective (x.dense K _ _ _ _ hd hd' ((a.and b).mono fun v h u f => by simpa using (h.1 u f 1).trans (h.2 u f 1).symm))
  have ne (φ) (γ : Sys K) (t : M.Tr φ γ) (h : IsCuspidalSystem γ) : ⇑φ ≠ 0 := fun e => by
    obtain ⟨f, h⟩ := h
    have := (dim h t).map_one
    rw [e] at this
    exact f.2.ne' (Nat.cast_eq_zero.1 this.symm)
  have mem (φ) (γ : Sys K) (t : M.Tr φ γ) (h : ⇑φ ≠ 0) : ∃ α, Member α γ := by
    obtain ⟨s, -, e, h'⟩ := m.split γ ((M.aut K γ).2 ⟨φ, t⟩)
    rcases s.empty_or_exists_mem with rfl | ⟨α, a⟩
    · exact absurd (by rw [(eq _ _ _ _ t zero).2 e.symm]; rfl) h
    · exact ⟨α, (h' α).2 ⟨α, a, .rfl⟩⟩
  have cu (φ) (γ : Sys K) (t : M.Tr φ γ) : IsCuspidalSystem γ ↔ Irred ⇑φ := by
    rw [c.atom φ t.1]
    refine ⟨fun h => ⟨ne φ γ t h, fun ψ a b => or_iff_not_imp_left.2 fun z => ?_⟩, fun ⟨z, h⟩ => ?_⟩
    · obtain ⟨ψ, α, ta, rfl⟩ := sys a
      obtain ⟨χ, ε, te, e⟩ := sys b
      obtain rfl : φ = ψ + χ := DFunLike.coe_injective (by simp [e])
      have e := (eq _ _ _ _ t (add ta te)).1 rfl
      obtain ⟨β, cb, ε', w, e'⟩ := mem ψ α ta z
      obtain ⟨χ', te'⟩ := (M.aut K ε').1 w
      have e2 : γ =ᶠ[cofinite] β + (ε' + ε) := by
        filter_upwards [e, e'] with v a b
        simp only [Pi.add_apply] at a b ⊢
        rw [a, b, add_assoc]
      obtain ⟨n, -, -, p, q⟩ := m.pair β γ ((m.cu β).1.1 cb).1 ((m.cu γ).1.1 h).1
      have := p.2 ⟨β, ⟨cb, 0, (M.aut K 0).2 ⟨0, zero⟩, by simp⟩, cb, _, (M.aut K _).2 ⟨_, add te' te⟩, e2⟩
      rw [q cb h] at this
      have e3 : β =ᶠ[cofinite] γ := by by_contra n; simp [n] at this
      rw [(eq _ _ _ _ te zero).2, add_zero]
      filter_upwards [e2, e3] with v a b
      rw [← b] at a
      have : ε' v + ε v = 0 := by simpa using a
      simpa using (add_eq_zero.1 this).2
    · obtain ⟨α, ca, ε, w, e⟩ := mem φ γ t z
      obtain ⟨ψ, ta⟩ := (M.aut K α).1 ((m.cu α).1.1 ca).1
      obtain ⟨χ, te⟩ := (M.aut K ε).1 w
      have e' := (eq _ _ _ _ t (add ta te)).2 e
      exact isCuspidalSystem_of_eventuallyEq ca ((eq _ _ _ _ ta t).1 (DFunLike.coe_injective ((h ψ ta.1 (by simpa [e', Eff] using te.1)).resolve_left (ne ψ α ta ca))))
  refine ⟨fun φ ψ γ δ a b => ⟨eq _ _ _ _ a b, add a b⟩, cu, fun n ρ γ => ⟨fun h => ⟨⟨trc ρ, (ModelCorollaries.Statement.isChar_mat ρ).continuous⟩, ⟨⟨n, ModelCorollaries.Statement.isChar_mat ρ⟩,
    h.mono fun v h u f j => ?_⟩, rfl⟩, fun ⟨φ, t, e⟩ => t.2.mono fun v h u f => Rules.ps_inj fun j => ?_⟩, fun ξ h => ?_, fun e h => ?_⟩
  · rw [← h u f, FunctorialLifts₂.ps, uni_pow, ← map_pow]; rfl
  · rw [← h u f, FunctorialLifts₂.ps, uni_pow, ← map_pow, e]; rfl
  · obtain ⟨γ, t⟩ := M.sys K ξ 1 h
    have t' : M.Tr ξ (ch fun v => (γ v).sum) := (T.congr _ _ _ t).2 <| (card t h).mono fun v a => by
      obtain ⟨z, e⟩ := Multiset.card_eq_one.1 a
      simp [ch, e]
    refine ⟨_, t', (cu _ _ t').2 ⟨⟨1, h⟩, Unit, Finset.univ, 1, 1, by simp, fun x y => ?_⟩⟩
    simp [Complex.mul_conj', h.norm_eq]
  · obtain ⟨ξ, t⟩ := (M.aut K _).1 ((m.cu _).1.1 h).1
    obtain ⟨d, hd⟩ := t.1
    obtain ⟨v, -, a⟩ := ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).inf.and_eventually (card t hd)).exists
    exact ⟨ξ, t, (show 1 = d by simpa [ch] using a) ▸ hd⟩

end GeneralLinearForms.Cuspidal
