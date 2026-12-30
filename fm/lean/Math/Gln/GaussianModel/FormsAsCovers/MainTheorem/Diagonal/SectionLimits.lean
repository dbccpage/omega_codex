import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.LimitRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Model.Over

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) {D D' : P → ℝ}

def termwise : X.self.Fn →ₒ X.self.flat.Fn := UltraPower.map late (UltraPower.map late ((UltraPower.diag late).comp X.self.embed))

def secs (D : P → ℝ) : AddSubgroup X.self.Fn := (X.self.wideSec D).comap (termwise X).toRingHom.toAddMonoidHom

variable {X} {s t : X.self.Fn}

theorem mem_sections_iff_termwise : s ∈ secs X D ↔ termwise X s ∈ X.self.wideSec D := .rfl

theorem sections_mono₂ (l : D ≤ D') : secs X D ≤ secs X D' := AddSubgroup.comap_mono (wideSec_mono l)

theorem one_mem_secs_of_nonneg (l : 0 ≤ D) : 1 ∈ secs X D := mem_sections_iff_termwise.2 (map_one (termwise X) ▸ X.self.wide.one l)

theorem mul_mem_sections₂ (a : s ∈ secs X D) (b : t ∈ secs X D') : s * t ∈ secs X (D + D') := mem_sections_iff_termwise.2 (map_mul (termwise X) s t ▸ mul_mem_wideSec a b)

theorem smul_mem_sections₃ (γ : 𝔖) : s ∈ secs X D → γ • s ∈ secs X D := by
  rw [mem_sections_iff_termwise, mem_sections_iff_termwise, map_smul]
  refine Or.imp (fun e => by rw [e, smul_zero]) fun ⟨V, c, l, a, e, t⟩ => ⟨V, c, l, _, (smul_mk₃ γ a).symm.trans (congrArg _ e), ?_⟩
  rw [(hasBasis_nearby V).tendsto_right_iff] at t ⊢
  refine fun ε p => (t ε p).mono fun q ⟨τ, m, b, n, h⟩ => ?_
  obtain ⟨τ', m, e : X.self.fn τ' = γ • X.self.fn τ⟩ := Model.Over.smul_mem_sections_of_mem γ ⟨τ, m, rfl⟩
  obtain ⟨b', n, f : X.self.fn b' = γ • X.self.fn b⟩ := Model.Over.smul_mem_sections_of_mem γ ⟨b, n, rfl⟩
  exact ⟨τ', m, b', n, by rwa [e, f, ← smul_mul', ← smul_sub, rank_smul, rank_smul]⟩

end FormsAsCovers.Summit.Diagonal
