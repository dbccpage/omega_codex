import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.ValueSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.CharacterDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.VertexCharacterDetermined

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights Module
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {n k : ℕ} {x : Fin n → F}

def ps_Q {r : ℕ} (q : Fin r → ZMod p) : Fin (r + 1) → ZMod p := Fin.cons 0 q

theorem ps_Q_add {r : ℕ} (q q' : Fin r → ZMod p) : ps_Q (q + q') = ps_Q q + ps_Q q' := by
  funext v; refine Fin.cases ?_ (fun i => ?_) v <;> simp [ps_Q]

theorem ps_Q_smul {r : ℕ} (c : ZMod p) (q : Fin r → ZMod p) : ps_Q (c • q) = c • ps_Q q := by
  funext v; refine Fin.cases ?_ (fun i => ?_) v <;> simp [ps_Q]

def characterValueVector (G : CuspidalGraphOfGroups F k n) (l : F → ZMod p) (q : Fin (G.r + 1) → ZMod p) : ps_I G → ZMod p
  | Sum.inl ⟨v, i⟩ => l (G.α v i)
  | Sum.inr (Sum.inl ⟨v, i⟩) => l (G.β v i)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl e))) => l (G.y (Sum.inl (e, false)))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr j))) => l (G.y (Sum.inr j))
  | Sum.inr (Sum.inr (Sum.inr e)) => l (G.t e) - q (G.vt e) + q (G.vo e)

def ps_L (G : CuspidalGraphOfGroups F k n) : (ps_HF (p := p) F × (Fin G.r → ZMod p)) →ₗ[ZMod p] (ps_I G → ZMod p) where
  toFun a := characterValueVector G a.1.1 (ps_Q a.2)
  map_add' a b := by
    funext i
    rcases i with ⟨v, i⟩ | ⟨v, i⟩ | (e | j) | e <;> simp [characterValueVector, ps_Q_add] ; ring
  map_smul' c a := by
    funext i
    rcases i with ⟨v, i⟩ | ⟨v, i⟩ | (e | j) | e <;> simp [characterValueVector, ps_Q_smul] ; ring

theorem ps_edge_add (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) {l : F → ZMod p} (hl : ps_Add l) (e : Fin k) :
    l (G.y (Sum.inl (e, true))) = -l (G.y (Sum.inl (e, false))) := by
  have h := congrArg l (hS.2.1 e)
  rw [hl, ps_add_conj hl, ps_add_one hl] at h
  linear_combination h

theorem flagValueMap_characterValueVector (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) {l : F → ZMod p} (hl : ps_Add l)
    (q : Fin (G.r + 1) → ZMod p) (b : GraphFlag k n) : flagValueMap G b (characterValueVector G l q) = l (G.y b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · rfl
  · show -l (G.y (Sum.inl (e, false))) = _
    rw [ps_edge_add G hS hl e]
  · rfl


theorem ps_L_inj (G : CuspidalGraphOfGroups F k n) (hS : G.Str p x) (hC : G.Conn p) (Λ : GraphFlag k n → ZMod p)
    (hΛ : ∀ b, Λ b ≠ 0 ∧ ∀ c : G.D (G.vx b) → ZMod p, ps_Add c → c (flagCusp G b) = Λ b * c (G.yD b)) :
    Function.Injective (ps_L (p := p) G) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨⟨l, hl, hlc⟩, q⟩ h0
  have hc : ∀ i, characterValueVector G l (ps_Q q) i = 0 := fun i => congrFun h0 i
  have hy : ∀ b, l (G.y b) = 0 := fun b => by
    rw [← flagValueMap_characterValueVector G hS hl (ps_Q q) b]
    show flagValueMap G b (ps_L G ⟨⟨l, hl, hlc⟩, q⟩) = 0
    rw [h0, map_zero]
  have hD : ∀ v : Fin (G.r + 1), ∀ d ∈ G.D v, l d = 0 := by
    intro v d hd
    have := vertex_character_ext G hS Λ hΛ v (fun d => l d) 0 (fun a b => hl a b) (fun _ _ => by simp)
      (hlc.comp_continuous continuous_subtype_val) (IsLocallyConstant.const 0)
      (fun i => hc (Sum.inl ⟨v, i⟩)) (fun i => hc (Sum.inr (Sum.inl ⟨v, i⟩))) (fun b => hy b.1)
    exact congrFun this ⟨d, hd⟩
  have hC' := ps_conn_add G hC l (ps_Q q) hl hlc (by simp [ps_Q]) hD (fun e => by
    have := hc (Sum.inr (Sum.inr (Sum.inr e)))
    simp only [characterValueVector] at this
    linear_combination this)
  refine Prod.ext (Subtype.ext hC'.1) (funext fun i => ?_)
  have := congrFun hC'.2 i.succ
  simpa [ps_Q] using this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
