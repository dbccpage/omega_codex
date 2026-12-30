import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.AdditiveFunctions

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Module
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ps_HF (G : Type) [Group G] [TopologicalSpace G] : Submodule (ZMod p) (G → ZMod p) where
  carrier := {l | ps_Add l ∧ IsLocallyConstant l}
  add_mem' := fun {a b} ha hb => ⟨fun x y => by
    simp only [Pi.add_apply, ha.1 x y, hb.1 x y]; ring, ha.2.add hb.2⟩
  zero_mem' := ⟨fun _ _ => by simp, IsLocallyConstant.const 0⟩
  smul_mem' := fun c l hl => ⟨fun x y => by simp only [Pi.smul_apply, smul_eq_mul, hl.1 x y, mul_add],
    show IsLocallyConstant ((fun z => c * z) ∘ l) from hl.2.comp _⟩

section
variable {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {α β : Fin g → G} {x : Fin n → G}

def ps_ev (α β : Fin g → G) (x : Fin n → G) : ps_HF (p := p) G →ₗ[ZMod p] (Fin g ⊕ Fin g ⊕ Fin n → ZMod p) :=
  LinearMap.pi fun i => (LinearMap.proj (Sum.elim α (Sum.elim β x) i)).comp (ps_HF G).subtype

theorem ps_ev_inj (hM : MarkSys p α β x) : Function.Injective (ps_ev (p := p) α β x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro l hl
  have h := fun i => congrFun hl i
  apply Subtype.ext
  exact ps_mark_uniq hM l.2.1 (fun _ _ => by simp) l.2.2 (IsLocallyConstant.const 0)
    (fun i => h (Sum.inl i)) (fun i => h (Sum.inr (Sum.inl i))) (fun c => h (Sum.inr (Sum.inr c)))

theorem ps_HF_fd (hM : MarkSys p α β x) : FiniteDimensional (ZMod p) (ps_HF (p := p) G) :=
  Module.Finite.of_injective _ (ps_ev_inj hM)

theorem ps_HF_rank (hM : MarkSys p α β x) : 2 * g + n - 1 ≤ finrank (ZMod p) (ps_HF (p := p) G) := by
  have := ps_HF_fd (G := G) hM
  let σ : (Fin g ⊕ Fin g ⊕ Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    ∑ c : Fin n, LinearMap.proj (Sum.inr (Sum.inr c))
  have hσ : LinearMap.range σ = ⊤ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
    refine LinearMap.range_eq_top.2 fun t => ⟨Pi.single (Sum.inr (Sum.inr 0)) t, ?_⟩
    simp [σ, Pi.single_apply]
  have hrn := LinearMap.finrank_range_add_finrank_ker σ
  rw [hσ, finrank_top, finrank_self, Module.finrank_fintype_fun_eq_card] at hrn
  simp only [Fintype.card_sum, Fintype.card_fin] at hrn
  have hle : LinearMap.ker σ ≤ LinearMap.range (ps_ev (p := p) α β x) := by
    intro w hw
    have hw' : ∑ c : Fin n, w (Sum.inr (Sum.inr c)) = 0 := by
      simpa [σ] using hw
    obtain ⟨l, hl, hlc, h1, h2, h3⟩ := ps_mark_ex hM (fun i => w (Sum.inl i))
      (fun i => w (Sum.inr (Sum.inl i))) (fun c => w (Sum.inr (Sum.inr c))) hw'
    refine ⟨⟨l, hl, hlc⟩, funext fun i => ?_⟩
    rcases i with i | i | c
    · exact h1 i
    · exact h2 i
    · exact h3 c
  have h2 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (ps_ev_inj hM)] at h2
  omega
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
