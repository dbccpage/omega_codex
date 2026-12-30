import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.RemarkingLemmas

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def singleVertexGraphShape (g n : ℕ) : NodalGraphShape 0 n where
  r := 0
  vx _ := 0
  gv _ := g
  nv _ := n
  ev v := ⟨fun j => ⟨Sum.inr j, Subsingleton.elim (α := Fin 1) _ _⟩, fun b => Sum.elim (fun a => a.1.elim0) id b.1,
    fun _ => rfl, fun ⟨b, _⟩ => by
      rcases b with a | j
      · exact a.1.elim0
      · rfl⟩

theorem reMarking_of_markingTheorem (hF : Flow_Cut) (hN : CupProductNondegenerateOnGraph p) (hK : CurveSurfaceGroup.MarkingTheorem p) : ReMarking p := by
  intro F _ _ _ _ _ _ g n α β x u hP hM
  have hnd := hN hF 0 n (singleVertexGraphShape g n) (fun _ => F) (fun v b => x (((singleVertexGraphShape g n).ev v).symm b)) (fun _ => α) (fun _ => β) F
    (fun _ => MonoidHom.id F) Fin.elim0
    ⟨hM.1, fun _ => hM.2.1, fun A h _ v => Subsingleton.elim (α := Fin 1) 0 v ▸ h⟩ (fun _ => ⟨hP, hM⟩) hP
    ⟨fun _ => continuous_id, fun e => e.elim0, fun P _ _ _ φ s hφ _ => ⟨(φ 0, 1), ⟨hφ 0, rfl, fun v d => by
      rw [Subsingleton.elim (α := Fin 1) v 0]; change φ 0 d = 1 * φ 0 d * 1⁻¹; group, fun e => e.elim0⟩, fun b hb => Prod.ext
      (MonoidHom.ext fun d => by have := hb.2.2.1 0 d; rw [hb.2.1] at this; simpa using this)
      (funext fun v => by rw [Subsingleton.elim (α := Fin 1) v 0]; exact hb.2.1)⟩⟩
  change ∀ c0, CurveSurfaceGroup.CupProductNondegenerateAt p x c0 at hnd
  choose w hw using fun c => exists_padicPower hP (x c) u
  have hc := fun c => cyc_eq_of_padicPower_unit (hw c)
  have hv : CurveSurfaceGroup.Vals p w := fun e a => by
    have hu : IsUnit (PadicInt.toZModPow e (u : ℤ_[p])) := u.isUnit.map _
    obtain ⟨U, hU⟩ := hu
    have h1 := cusp_character_values_of_markingSystem hM e fun c => ↑U⁻¹ * a c
    rw [← Finset.mul_sum, Units.mul_right_eq_zero] at h1
    rw [← h1]
    refine exists_congr fun l => and_congr_right fun hl => forall_congr' fun c => ?_
    rw [additive_padicPower_eq_toZModPow_mul e l (fun a b => hl.2 a trivial b trivial) (hw c), ← hU, Units.eq_inv_mul_iff_mul_eq]
  have hd : ∀ c0, CurveSurfaceGroup.CupProductNondegenerateAt p w c0 := fun c0 κ hκ h0 hz => by
    have a1 : ∀ {l : F → ZMod p}, CurveSurfaceGroup.IsLocallyConstantCharacter p ⊤ l → ∀ {a b : F}, l a = 0 → b ∈ Cyc a → l b = 0 := fun hl a b =>
      additive_eq_zero_on_cyclicClosure _ (isLocallyConstant_comp_top_iff.1 hl.1) fun a _ b _ => hl.2 a trivial b trivial
    have hx : ∀ c, κ (x c) = 0 := fun c => a1 hκ (hz c) (hc c ▸ grp_self _)
    obtain ⟨κ', μ, b1, b2, b3, b4⟩ := hnd c0 κ hκ h0 hx
    have a2 : ∀ c, ∀ a ∈ Cyc (x c), ∀ b ∈ Cyc (x c), μ (a * b) = μ a + μ b := fun c a ha b _ => by
      rw [b1.2.2.2, a1 hκ (hx c) ha, zero_mul, add_zero]
    exact ⟨κ', μ, b1, fun c => a1 b1.2.1 (b2 c) (power_mem_aux (hw c)),
      fun h => b3 (additive_eq_zero_on_cyclicClosure μ b1.2.2.1 (hc c0 ▸ a2 c0) h (hc c0 ▸ grp_self _)),
      fun c h => additive_eq_zero_on_cyclicClosure μ b1.2.2.1 (a2 c) (b4 c h) (power_mem_aux (hw c))⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain ⟨e, he⟩ := GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p α β x hM
  obtain ⟨g', α', β', x', h1, h2, h3⟩ := hK F _ _ e w hP he hM.1 hv hd
  obtain rfl : g' = g := by omega
  exact ⟨α', β', x', ⟨hM.1, hM.2.1, h3⟩, fun c => ⟨w c, hw c, h2 c⟩⟩

end
end AbsoluteGrothendieck.NodalDataConverse
