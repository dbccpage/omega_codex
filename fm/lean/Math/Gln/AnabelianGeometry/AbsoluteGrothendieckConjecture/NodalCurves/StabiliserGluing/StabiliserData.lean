import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.CompatibleMapsKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexCurve

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {E' : Type} [Group E'] {π' : E' →* Γ}

theorem ex_dec {Γ E : Type} [Group Γ] [Group E] {π : E →* Γ} {A B : Subgroup E} (h : A.map π = B.map π)
    (x : E) (hx : x ∈ B) : ∃ (f : π.ker) (γ : A), x = f * γ := by
  obtain ⟨γ, hγ, e⟩ : π x ∈ A.map π := by rw [h]; exact ⟨x, hx, rfl⟩
  exact ⟨⟨x * γ⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]⟩, ⟨γ, hγ⟩,
    (inv_mul_cancel_right x γ).symm⟩

def stabiliserMapsAgreeOnEdges (G : CuspidalGraphOfGroups π.ker k n) (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E') (s : Fin k → π'.ker) : Prop :=
  ∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
    (η : E) = (G.t e : E)⁻¹ * γ * G.t e → Θ _ γ = s e * Θ _ η * (s e : E')⁻¹

theorem ex_cmp (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    {Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E'} {φ : ∀ v : Fin (G.r + 1), G.D v →* π'.ker} {s : Fin k → π'.ker}
    (hφ : ∀ (v : Fin (G.r + 1)) (d : G.D v), Θ v (inc G v d) = φ v d) (h : stabiliserMapsAgreeOnEdges G Θ s) : G.Cmp φ s := fun e => by
  have h1 : (G.y (Sum.inl (e, true)) : E) ∈ St G (Sum.inl (e, true)) ⊓ π.ker := by
    rw [((hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2.1 _).2.2.2.1]
    exact ⟨_, CuspGroups₂.grp_self _, rfl⟩
  have h2 := h e (inc G _ (G.yD (Sum.inl (e, true)))) (inc G _ (G.yD (Sum.inl (e, false))))⁻¹ h1.1 (by
    change (G.y (Sum.inl (e, false)) : E)⁻¹ = (G.t e : E)⁻¹ * G.y (Sum.inl (e, true)) * G.t e
    rw [eq_inv_of_mul_eq_one_right (hG.1.2.1 e)]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
  have h3 : (φ _ (G.yD (Sum.inl (e, true))) : E') =
      s e * (φ _ (G.yD (Sum.inl (e, false))) : E')⁻¹ * (s e : E')⁻¹ := by
    rw [← hφ, ← hφ, ← map_inv]; exact h2
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one]
  rw [h3]; group

theorem ex_dat (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    {Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E'} {φ : ∀ v : Fin (G.r + 1), G.D v →* π'.ker}
    {s : Fin k → π'.ker} (hπ : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v), π' (Θ v γ) = π γ)
    (hφ : ∀ (v : Fin (G.r + 1)) (d : G.D v), Θ v (inc G v d) = φ v d) (h : stabiliserMapsAgreeOnEdges G Θ s) {ψ : π.ker →* π'.ker}
    {q : Fin (G.r + 1) → π'.ker} (ho : G.Over φ s ψ q) :
    ex_Dat G (E1 G) (VertexStabiliser₂ G) (fun v => (MulAut.conj (q v : E')).toMonoidHom.comp (Θ v)) ψ := by
  obtain ⟨-, -, -, -, hK, hE, hF, hD⟩ := hS hp Γ E π g n α β x k G hH hG hN
  refine ⟨hK, fun _ => inf_le_left, fun v => ex_dec (hE v).2.1, fun v a ha => (inc G v ⟨a, ha⟩).2,
    fun v γ => ?_, fun v a γ e => ?_, fun e z hz => ?_⟩
  · change π' (q v * Θ v γ * (q v : E')⁻¹) = _
    rw [map_mul, map_mul, map_inv, (q v).2, hπ, one_mul, inv_one, mul_one]
  · have h2 : (a : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨e ▸ γ.2, a.2⟩
    rw [(hE v).2.2] at h2
    obtain ⟨d, hd, e1⟩ := h2
    obtain rfl : d = a := Subtype.ext e1
    obtain rfl : γ = inc G v ⟨d, hd⟩ := Subtype.ext e
    change q v * Θ v _ * (q v : E')⁻¹ = _
    rw [hφ, ho.1 v ⟨d, hd⟩]; rfl
  · obtain ⟨f, γ, e0⟩ := ex_dec (hF (Sum.inl (e, true))).2.2.1 z hz
    have h2 := ((hD _ _ _ ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩).2 γ).1 γ.2
    refine ⟨f, ⟨γ, (hF _).2.1 γ.2⟩, ⟨_, (hF _).2.1 h2⟩, e0, rfl, ?_⟩
    have h3 := h e ⟨γ, (hF _).2.1 γ.2⟩ ⟨_, (hF _).2.1 h2⟩ γ.2 rfl
    change q (G.vt e) * Θ (G.vt e) _ * (q (G.vt e) : E')⁻¹ =
      ψ (G.t e) * (q (G.vo e) * Θ (G.vo e) _ * (q (G.vo e) : E')⁻¹) * (ψ (G.t e) : E')⁻¹
    rw [h3, ho.2 e]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
