import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CharacterValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.RelationsIndependent

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n k : ℕ} {α β : Fin g → F}
  {x : Fin n → F}

def ps_W (G : CuspidalGraphOfGroups F k n) (c : ∀ v : Fin (G.r + 1), G.D v → ZMod p) (z : Fin k → ZMod p) : ps_I G → ZMod p
  | Sum.inl ⟨v, i⟩ => c v (G.α v i)
  | Sum.inr (Sum.inl ⟨v, i⟩) => c v (G.β v i)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl e))) => c _ (G.yD (Sum.inl (e, false)))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))) => c _ (G.yD (Sum.inr j))
  | Sum.inr (Sum.inr (Sum.inr e)) => z e

theorem ps_eps_W (G : CuspidalGraphOfGroups F k n) (c : ∀ v : Fin (G.r + 1), G.D v → ZMod p) (z : Fin k → ZMod p)
    (hc : ∀ e, c (G.vo e) (G.yD (Sum.inl (e, false))) + c (G.vt e) (G.yD (Sum.inl (e, true))) = 0)
    (b : GraphFlag k n) : flagValueMap G b (ps_W G c z) = c (G.vx b) (G.yD b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · rfl
  · show -c (G.vo e) (G.yD (Sum.inl (e, false))) = c (G.vt e) (G.yD (Sum.inl (e, true)))
    linear_combination -(hc e)
  · rfl

theorem exists_character_extending_vertex_characters (hP : ProP p F) (hM : MarkSys p α β x) (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x)
    (hC : G.Conn p) (hN : G.Cnt g) (c : ∀ v : Fin (G.r + 1), G.D v → ZMod p) (z : Fin k → ZMod p)
    (ha : ∀ v, ps_Add (c v)) (hlc : ∀ v, IsLocallyConstant (c v))
    (hc : ∀ e, c (G.vo e) (G.yD (Sum.inl (e, false))) + c (G.vt e) (G.yD (Sum.inl (e, true))) = 0) :
    ∃ (l : F → ZMod p) (q : Fin (G.r + 1) → ZMod p), ps_Add l ∧ IsLocallyConstant l ∧ q 0 = 0 ∧
      (∀ (v : Fin (G.r + 1)) (d : G.D v), l d = c v d) ∧ ∀ e, l (G.t e) = q (G.vt e) + z e - q (G.vo e) := by
  choose Λ hΛ using ps_lam hP hM G hS
  have hfd := ps_HF_fd (p := p) (G := F) hM
  have hinj := ps_L_inj (p := p) G hS hC Λ hΛ
  have hle : LinearMap.range (ps_L (p := p) G) ≤ LinearMap.ker (vertexRelationMap G Λ) := by
    rintro _ ⟨⟨⟨l, hl, hlc'⟩, q⟩, rfl⟩
    rw [LinearMap.mem_ker]
    funext v
    rw [ps_R_apply]
    have := vertex_flag_sum_eq_zero G hS Λ hΛ v (fun d => l d) (fun a b => hl a b)
    rw [Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show ps_L G ⟨⟨l, hl, hlc'⟩, q⟩ = characterValueVector G l (ps_Q q) from rfl, flagValueMap_characterValueVector G hS hl]
    rfl
  have hdim : finrank (ZMod p) (LinearMap.ker (vertexRelationMap G Λ)) ≤ finrank (ZMod p) (LinearMap.range (ps_L (p := p) G)) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
    have h1 := ps_R_ker G hC hM.1 Λ fun b => (hΛ b).1
    have h2 := ps_HF_rank (p := p) (G := F) hM
    have h3 := hM.2.1
    unfold CuspidalGraphOfGroups.Cnt at hN
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle hdim
  have hW : ps_W G c z ∈ LinearMap.ker (vertexRelationMap G Λ) := by
    rw [LinearMap.mem_ker]
    funext v
    rw [ps_R_apply]
    have := vertex_flag_sum_eq_zero G hS Λ hΛ v (c v) (ha v)
    rw [Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ps_eps_W G c z hc, vertex_family_at_flag G c v b]
  rw [← heq] at hW
  obtain ⟨⟨⟨l, hl, hlc'⟩, q⟩, hLW⟩ := hW
  have hco : ∀ i, characterValueVector G l (ps_Q q) i = ps_W G c z i := fun i => congrFun hLW i
  have hy : ∀ b, l (G.y b) = c (G.vx b) (G.yD b) := fun b => by
    rw [← flagValueMap_characterValueVector G hS hl (ps_Q q) b, ← ps_eps_W G c z hc b]
    exact congrArg (flagValueMap G b) hLW
  have hD : ∀ (v : Fin (G.r + 1)) (d : G.D v), l d = c v d := by
    intro v d
    have := vertex_character_ext G hS Λ hΛ v (fun d => l d) (c v) (fun a b => hl a b) (ha v)
      (hlc'.comp_continuous continuous_subtype_val) (hlc v)
      (fun i => hco (Sum.inl ⟨v, i⟩)) (fun i => hco (Sum.inr (Sum.inl ⟨v, i⟩)))
      (fun b => by rw [vertex_family_at_flag G c v b]; exact hy b.1)
    exact congrFun this d
  refine ⟨l, ps_Q q, hl, hlc', by simp [ps_Q], hD, fun e => ?_⟩
  have := hco (Sum.inr (Sum.inr (Sum.inr e)))
  simp only [characterValueVector, ps_W] at this
  linear_combination this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
