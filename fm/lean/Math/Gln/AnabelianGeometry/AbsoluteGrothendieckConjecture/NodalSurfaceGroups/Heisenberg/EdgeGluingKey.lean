import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Heisenberg.Products

namespace AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} {L : F → Fin 4 → ℤ_[p]}

theorem cochain_padicPow (hL : IsCharacterQuadruple L) {D : Subgroup F} (hD : IsClosed (D : Set F)) {c : F → ℤ_[p]} (hc : IsCochainWithCoboundary (PulledBackHeisenbergForm L) D c)
    {y w : F} {u : ℤ_[p]} (hy : y ∈ D) (h : IsPadicPower₄ p y u w) : w ∈ D ∧ c w = u * c y := by
  have hw : w ∈ D := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hy) hD (power_mem_aux h)
  exact ⟨hw, heisenberg_snd_padicPow (padicPower_map (coHom hL hc) (coHom_cont hL hc) (padicPower_restrict_closed hD hy hw h))⟩

theorem characterQuadruple_padicPow (hL : IsCharacterQuadruple L) {y w : F} {u : ℤ_[p]} (h : IsPadicPower₄ p y u w) : L w = u • L y :=
  funext fun i => character_padicPower (hL i) h

def dl (G : CuspidalGraphOfGroups F k 0) (W : F → F → ℤ_[p]) (c : Fin (G.r + 1) → F → ℤ_[p]) (e : Fin k) : ℤ_[p] :=
  c (G.vo e) (G.y (Sum.inl (e, false))) + c (G.vt e) (G.y (Sum.inl (e, true))) +
    2 * W (G.t e) (G.y (Sum.inl (e, false)))

theorem characterQuadruple_edge_eq_neg (hL : IsCharacterQuadruple L) {t y y' : F} (h : t * y * t⁻¹ * y' = 1) : L y' = -L y := by
  have h3 := congrArg L h
  rw [characterQuadruple_map_mul hL, characterQuadruple_map_mul hL, characterQuadruple_map_mul hL, characterQuadruple_map_inv hL, characterQuadruple_map_one hL] at h3
  linear_combination h3

theorem sum_cocycle_eq_zero_of_cochains_glue (G : CuspidalGraphOfGroups F k 0) (hS : G.Str p (nl F)) (hPP : G.IsProPPresentation p) (hL : IsCharacterQuadruple L)
    (c : Fin (G.r + 1) → F → ℤ_[p]) (hc : ∀ v : Fin (G.r + 1), IsCochainWithCoboundary (PulledBackHeisenbergForm L) (G.D v) (c v))
    (hd : ∀ e : Fin k, dl G (PulledBackHeisenbergForm L) c e = 0) {g : ℕ} (a b : Fin g → F)
    (hr : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) : ∑ i, PulledBackHeisenbergForm L (a i) (b i) = 0 := by
  let φ : ∀ v : Fin (G.r + 1), G.D v →* PadicHeisenbergGroup₂ p := fun v => coHom hL (hc v)
  let s : Fin k → PadicHeisenbergGroup₂ p := fun e => hm (L (G.t e)) 0
  have hφ : ∀ v, Continuous (φ v) := fun v => coHom_cont hL (hc v)
  have hcmp : G.Cmp φ s := by
    intro e
    have h3 := characterQuadruple_edge_eq_neg hL (hS.2.1 e)
    have h4 := hd e
    change hm (L (G.t e)) 0 * hm (L (G.y (Sum.inl (e, false)))) (c (G.vo e) (G.y (Sum.inl (e, false)))) *
      (hm (L (G.t e)) 0)⁻¹ * hm (L (G.y (Sum.inl (e, true)))) (c (G.vt e) (G.y (Sum.inl (e, true)))) = 1
    rw [h3]
    refine hs_ext (by simp) ?_
    simp only [dl, PulledBackHeisenbergForm, wf] at h4
    simp [wf]
    linear_combination h4
  obtain ⟨⟨ψ, q⟩, ⟨hψ, hq, hO⟩, -⟩ := hPP (PadicHeisenbergGroup₂ p) hs_prop φ s hφ hcmp
  have hψL : ∀ x, h1 (ψ x) = L x := fun x => funext fun i => by
    obtain ⟨a0, -, hu⟩ := hPP (Multiplicative ℤ_[p]) (ActionOnDouble.proP_multiplicative_padicInt p) (fun v => (hpr i).comp (φ v))
      (fun e => hpr i (s e)) (fun v => (continuous_hpr i).comp (hφ v)) (fun e => by
        have h := congrArg (hpr i) (hcmp e)
        rwa [map_mul, map_mul, map_mul, map_inv, map_one] at h)
    have e1 := hu ((hpr i).comp ψ, fun v => hpr i (q v)) ⟨(continuous_hpr i).comp hψ,
      (congrArg (hpr i) hq).trans (map_one _), fun v d => by
        have h := congrArg (hpr i) (hO.1 v d)
        rwa [map_mul, map_mul, map_inv] at h, fun e => by
        have h := congrArg (hpr i) (hO.2 e)
        rwa [map_mul, map_mul, map_inv] at h⟩
    have e2 := hu (lHom (hL i), fun _ => 1) ⟨lHom_cont (hL i), rfl, fun v d => by
      simp only [one_mul, inv_one, mul_one]; rfl, fun e => by simp only [one_mul, inv_one, mul_one]; rfl⟩
    exact Multiplicative.ofAdd.injective (DFunLike.congr_fun (congrArg Prod.fst (e1.trans e2.symm)) x)
  have h := congrArg ψ hr
  rw [map_list_prod, List.map_ofFn, map_one] at h
  simp only [Function.comp_def, map_mul, map_inv] at h
  rw [hs_comm] at h
  have h5 := congrArg h2 h
  simp only [heisenberg_mk_snd, h2_one, hψL, ← Finset.mul_sum] at h5
  exact (mul_eq_zero.1 h5).resolve_left two_ne_zero

end
end AbsoluteGrothendieck.NodalSurfaceGroup.HeisenbergCochains
