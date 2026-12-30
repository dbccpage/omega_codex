import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ}

def ex_Rel (G : CuspidalGraphOfGroups F k n) : Prop :=
  ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1

theorem ex_uniq {G : CuspidalGraphOfGroups F k n} (hP : G.IsProPPresentation p) (hR : ex_Rel G) {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (hp : ProP p P)
    (ψ1 ψ2 : F →* P) (h1 : Continuous ψ1) (h2 : Continuous ψ2) (r : Fin (G.r + 1) → P)
    (hd : ∀ (v : Fin (G.r + 1)) (d : F), d ∈ G.D v → ψ2 d = r v * ψ1 d * (r v)⁻¹)
    (ht : ∀ e : Fin k, ψ2 (G.t e) = r (G.vt e) * ψ1 (G.t e) * (r (G.vo e))⁻¹) :
    (∀ v : Fin (G.r + 1), r v = r 0) ∧ ∀ f : F, ψ2 f = r 0 * ψ1 f * (r 0)⁻¹ := by
  have hc : G.Cmp (fun v => ψ1.comp (G.D v).subtype) (fun e => ψ1 (G.t e)) := fun e => by
    have h := congrArg ψ1 (hR e)
    rw [map_mul, map_mul, map_mul, map_inv, map_one] at h
    exact h
  obtain ⟨a, -, ha⟩ := hP P hp _ _ (fun v => h1.comp continuous_subtype_val) hc
  have e1 := ha (ψ1, fun _ => 1) ⟨h1, rfl, fun v d => by simp, fun e => by simp⟩
  have e2 := ha ((MulAut.conj (r 0)⁻¹).toMonoidHom.comp ψ2, fun v => (r 0)⁻¹ * r v)
    ⟨(continuous_const.mul h2).mul continuous_const, inv_mul_cancel _, fun v d => by
      change (r 0)⁻¹ * ψ2 d * (r 0)⁻¹⁻¹ = (r 0)⁻¹ * r v * ψ1 d * ((r 0)⁻¹ * r v)⁻¹
      rw [hd v d d.2]; group, fun e => by
      change (r 0)⁻¹ * ψ2 (G.t e) * (r 0)⁻¹⁻¹ = (r 0)⁻¹ * r _ * ψ1 (G.t e) * ((r 0)⁻¹ * r _)⁻¹
      rw [ht e]; group⟩
  have e3 := e2.trans e1.symm
  refine ⟨fun v => (inv_mul_eq_one.1 (congrFun (congrArg Prod.snd e3) v)).symm, fun f => ?_⟩
  have h : (r 0)⁻¹ * ψ2 f * (r 0)⁻¹⁻¹ = ψ1 f := DFunLike.congr_fun (congrArg Prod.fst e3) f
  rw [← h]; group

def ex_T (G : CuspidalGraphOfGroups F k n) : GraphFlag k n → F
  | Sum.inl (e, true) => G.t e
  | Sum.inl (e, false) => (G.t e)⁻¹
  | Sum.inr _ => 1

theorem graphFlag_flip_flip (b : GraphFlag k n) : flip (flip b) = b := by
  rcases b with ⟨e, _ | _⟩ | j <;> rfl

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem ex_T_flip (G : CuspidalGraphOfGroups F k n) (b : GraphFlag k n) : ex_T G (flip b) = (ex_T G b)⁻¹ := by
  rcases b with ⟨e, _ | _⟩ | j
  · exact (inv_inv _).symm
  · rfl
  · exact inv_one.symm

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem ex_T_rel {G : CuspidalGraphOfGroups F k n} (hR : ex_Rel G) (a : Fin k × Bool) :
    ex_T G (Sum.inl a) * G.y (flip (Sum.inl a)) * (ex_T G (Sum.inl a))⁻¹ * G.y (Sum.inl a) = 1 := by
  rcases a with ⟨e, _ | _⟩
  · change (G.t e)⁻¹ * G.y (Sum.inl (e, true)) * (G.t e)⁻¹⁻¹ * G.y (Sum.inl (e, false)) = 1
    rw [eq_inv_of_mul_eq_one_right (hR e)]; group
  · exact hR e

theorem ex_half {Q : GraphFlag k n → Prop} (hf : ∀ b : GraphFlag k n, Q b → Q (flip b)) (h : ∀ e : Fin k, Q (Sum.inl (e, true)))
    (a : Fin k × Bool) : Q (Sum.inl a) := by
  rcases a with ⟨e, _ | _⟩
  · exact hf _ (h e)
  · exact h e

theorem ex_leg {F' : Type} [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k' : ℕ} {G : CuspidalGraphOfGroups F k n}
    {G' : CuspidalGraphOfGroups F' k' n} {I : CuspidalGraphOfGroups.Iso G G'} (hL : Legs I) :
    (∀ a : Fin k × Bool, ∃ a' : Fin k' × Bool, I.τ (Sum.inl a) = Sum.inl a') ∧
    ∀ a' : Fin k' × Bool, ∃ a : Fin k × Bool, I.τ (Sum.inl a) = Sum.inl a' := by
  refine ⟨fun a => ?_, fun a' => ?_⟩
  · rcases h : I.τ (Sum.inl a) with a' | j
    · exact ⟨a', rfl⟩
    · exact absurd (I.τ.injective (h.trans (hL j).symm)) Sum.inl_ne_inr
  · obtain ⟨a | j, h⟩ := I.τ.surjective (Sum.inl a')
    · exact ⟨a, h⟩
    · exact absurd (h.symm.trans (hL j)) Sum.inl_ne_inr

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
