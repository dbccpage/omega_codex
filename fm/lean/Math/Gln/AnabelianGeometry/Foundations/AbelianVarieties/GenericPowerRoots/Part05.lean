import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Finiteness
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem divisorClassAlongMultiple_of_parts (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) : DivisorClassAlongMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ n a a' D hn hK hy
  obtain ⟨D₀, -, e₀, hv₀, -⟩ := hKta p K k Ω hp hU C hC h T hT π hπ a'
  obtain ⟨c₀, hc₀⟩ := hv₀
  have hA : ∀ m : ℕ, 1 ≤ m → ∃ e c, Kvc C T (fun V => m • π V) a' (m • D₀) e c := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨e₀, c₀, ?_⟩
      have e1 : (fun V => (1 : ℕ) • π V) = π := funext fun V => one_smul ℕ _
      rw [e1, one_smul]
      exact hc₀
    | succ m hm ih =>
      obtain ⟨e, c, hv⟩ := ih
      have hmor := morphismAlongMultiple_holds p K k Ω hp hU C hC h T hT π hπ m
      obtain ⟨e'', c'', hv'', -⟩ := hKtd p K k Ω hp hU C hC h T hT π hπ _ hmor a' D₀ (m • D₀) e₀ e c₀ c hc₀ hv
      refine ⟨e'', c'', ?_⟩
      have e1 : (fun V => (m + 1) • π V) = π + fun V => m • π V := by
        funext V; simp only [Pi.add_apply]; rw [succ_nsmul']
      rw [e1, succ_nsmul']
      exact hv''
  have hB : ∀ m : ℕ, 1 ≤ m → ∃ e c, Kvc C T π (m • a') (m • D₀) e c := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨e₀, c₀, by rw [one_smul, one_smul]; exact hc₀⟩
    | succ m hm ih =>
      obtain ⟨e, c, hv⟩ := ih
      obtain ⟨e'', hv''⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ a' (m • a') D₀ (m • D₀) e₀ e c₀ c hc₀ hv
      exact ⟨e'', c₀ * c, by rw [succ_nsmul', succ_nsmul']; exact hv''⟩
  obtain ⟨e₁, c₁, hv₁⟩ := hB n hn
  have hl : a - n • a' ∈ T.Λ := by
    have := T.Λ.neg_mem hy
    rwa [neg_sub] at this
  obtain ⟨e₂, c₂, hv₂⟩ := hKtf p K k Ω hp hU C hC h T hT π hπ (a - n • a') (Or.inl hl)
  obtain ⟨e₃, hv₃⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ (n • a') (a - n • a') (n • D₀) 0 e₁ e₂ c₁ c₂ hv₁ hv₂
  have hKa : HasThetaPullbackDatum C T π a (n • D₀) := by
    refine ⟨e₃, c₁ * c₂, ?_⟩
    have e1 : n • a' + (a - n • a') = a := by abel
    rw [e1, add_zero] at hv₃
    exact hv₃
  have hP : D - n • D₀ ∈ B.Prin Ω C.F := ((hKtb p K k Ω hp hU C hC h T hT π hπ a D hK).2 _).1 hKa
  obtain ⟨e₄, c₄, hv₄⟩ := hA n hn
  have hmorn := morphismAlongMultiple_holds p K k Ω hp hU C hC h T hT π hπ n
  refine ((hKtb p K k Ω hp hU C hC h T hT _ hmorn a' (n • D₀) ⟨e₄, c₄, hv₄⟩).2 D).2 ?_
  have := (B.Prin Ω C.F).neg_mem hP
  rwa [neg_sub] at this

end PadicSections.G.Mv
