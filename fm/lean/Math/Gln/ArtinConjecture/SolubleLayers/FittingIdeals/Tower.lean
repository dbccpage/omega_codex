import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.CohomologyClasses
namespace ArtinSoluble.R.Setting.Tower
open DiscreteCohomology
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B L : D.Layer} {Z : Set (Place p)}
  {A M M' : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  {ρ : Representation A D.GK M} {ρ' : Representation A D.GK M'}

theorem exists_bot (T : D.Tower) : ∃ B, T.Bot B ∧ ∀ v ∈ pPlaces p, v.Split D.K B.U :=
  LayerTower.exists_bot T

theorem Mem.exists_over (hL : T.Mem L) (hB : T.Bot B) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ T.Over B' (L ⊓ B') :=
  LayerTower.mem_exists_over hL hB

theorem Bot.exists_over (hB : T.Bot B) (U : LimitField p) (hN : D.N ≤ U)
    (hU : UnramOutside B.U U (pPlaces p)) : ∃ L, T.Over B L ∧ L.U ≤ U :=
  LayerTower.bot_exists_over hB U hN hU

theorem exists_bot_subset (T : D.Tower) {C U : Set (𝔾 p)} (hC : IsClosed C) (hU : IsOpen U)
    (h : ∀ g ∈ T.H, g ∈ C → g ∈ U) : ∃ B, T.Bot B ∧ ∀ g ∈ B.U, g ∈ C → g ∈ U :=
  LayerTower.exists_bot_subset T hC hU h

theorem exists_mem_H_rot (T : D.Tower) (a : ZMod p) : ∃ g ∈ T.H, D.rot g = a :=
  LayerTower.exists_mem_H_rot T a

theorem Bot.absorb (hB : T.Bot B) (hZ : IsPrimeSet D.K Z) (hc : D.CStable Z) {Q : Set (Place p)}
    (hQ : (Place.char '' Q).Finite) (hnew : ∀ w ∈ Q, D.Good w ∧ w.IsMoving ∧ w ∉ T.Φ ∧ w ∉ Z) :
    ∃ B', T.Ext Z B B' ∧ ∀ w ∈ Q, ∀ x ∈ w.I, x ∈ B'.U → ∃ y ∈ w.I, y ^ p = x :=
  LayerTower.absorb hB (LayerTower.isPrimeSet_Kc_of_cStable hZ hc) hQ hnew

theorem Bot.exists_degree (hB : T.Bot B) (hZ : IsPrimeSet D.K Z) (hc : D.CStable Z) :
    ∃ B', T.Ext Z B B' ∧ ∀ v ∈ pPlaces p, v ∉ Z → p ∣ B'.U.toSubgroup.relIndex (v.D ⊓ B.U) :=
  LayerTower.exists_degree hB (LayerTower.isPrimeSet_Kc_of_cStable hZ hc)

theorem IsModule.exists_over (hρ : T.IsModule ρ) (hL : T.Over B L) {h : D.GK → M} (hh : h ∈ Z1p ρ L.U) :
    ∃ L' ≤ L, T.Over B L' ∧ ∀ g : D.GK, (g : 𝔾 p) ∈ L'.U → h g = 0 :=
  LayerTower.module_exists_over hρ hL hh

theorem Over.mem_Z1p_of_cocycle (hL : T.Over B L) {h : D.GK → M} (h0 : ∀ g : D.GK, (g : 𝔾 p) ∈ L.U → h g = 0)
    (hh : ∀ a b : D.GK, (a : 𝔾 p) ∈ B.U → (b : 𝔾 p) ∈ B.U → h (a * b) = h a + ρ a (h b)) :
    h ∈ Z1p ρ B.U := by
  obtain ⟨U, hU, hn⟩ := L.U.exists_normal_le
  exact ⟨⟨⟨⟨U, hn⟩, fun a u ha hu e => by simp [hh a u ha hu, h0 u (hU e)]⟩, hh⟩,
    fun w hw g hg e => h0 g (hL.unram w hw ⟨hg, e⟩)⟩

theorem IsModule.lift_of_local (hρ : T.IsModule ρ) (hB : T.Bot B) (hZ : Z = ∅ ∨ Z = pPlaces p)
    (f : M →ₗ[A] M') (hf : ∀ g m, f (ρ g m) = ρ' g (f m)) {h : D.GK → M'} (hh : h ∈ Z1p ρ' B.U)
    (hs : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∃ m, f m = h g)
    (hloc : ∀ v ∈ Z, ∃ k ∈ Z1 ρ (v.D ⊓ B.U), ∀ g : D.GK, (g : 𝔾 p) ∈ v.D ⊓ B.U → f (k g) = h g) :
    ∃ B', T.Ext Z B B' ∧ ∃ k ∈ Z1p ρ B'.U, ∀ g : D.GK, (g : 𝔾 p) ∈ B'.U → f (k g) = h g := by
  refine LayerTower.lift_of_local hρ hB ?_ ?_ f hf hh hs hloc <;> rcases hZ with rfl | rfl
  exacts [isPrimeSet_empty _, (isLevel_pPlaces _).1, Set.empty_subset _, subset_rfl]

theorem IsModule.lift (hρ : T.IsModule ρ) (hB : T.Bot B) (f : M →ₗ[A] M')
    (hf : ∀ g m, f (ρ g m) = ρ' g (f m)) {h : D.GK → M'} (hh : h ∈ Z1p ρ' B.U)
    (hs : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∃ m, f m = h g) :
    ∃ B' ≤ B, T.Bot B' ∧ ∃ k ∈ Z1p ρ B'.U, ∀ g : D.GK, (g : 𝔾 p) ∈ B'.U → f (k g) = h g :=
  let ⟨B', e, r⟩ := hρ.lift_of_local hB (.inl rfl) f hf hh hs fun _ h => h.elim
  ⟨B', e.le, e.bot, r⟩

theorem IsModule.exists_global (hρ : T.IsModule ρ) (hB : T.Bot B) (x : Place p → D.GK → M)
    (hx : ∀ v ∈ pPlaces p, x v ∈ Z1 ρ (v.D ⊓ B.U))
    (he : ∀ v ∈ pPlaces p, ∀ g : D.GK, (g : 𝔾 p) ∈ B.U →
      (fun a => ρ g (x v (g⁻¹ * a * g))) - x ((g : 𝔾 p) • v) ∈ B1 ρ (((g : 𝔾 p) • v).D ⊓ B.U)) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ h ∈ Z1p ρ B'.U, ∀ v ∈ pPlaces p, h - x v ∈ B1 ρ (v.D ⊓ B.U) := by
  obtain ⟨B', e, h, hh, k⟩ := LayerTower.exists_global hρ hB (ι := pPlaces p) (·.1) (·.2) (fun v => x v) (fun v => hx v v.2)
    fun i j g hg e => e ▸ he i i.2 g hg
  exact ⟨B', e, h, hh, fun v hv => by simpa using k ⟨v, hv⟩ 1 (one_mem _)⟩

theorem IsModule.exists_global_reps (hρ : T.IsModule ρ) (hB : T.Bot B) {ι : Type} (v : ι → Place p)
    (hv : ∀ i, v i ∈ pPlaces p) (hinj : ∀ i j, ∀ g ∈ B.U, g • v i = v j → i = j) (x : ι → D.GK → M)
    (hx : ∀ i, x i ∈ Z1 ρ ((v i).D ⊓ B.U)) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ h ∈ Z1p ρ B'.U, ∀ i, ∀ g : D.GK, (g : 𝔾 p) ∈ B.U →
      (fun a => ρ g (h (g⁻¹ * a * g))) - x i ∈ B1 ρ ((v i).D ⊓ B.U) := by
  refine LayerTower.exists_global hρ hB v hv x hx fun i j g hg e => ?_
  obtain rfl := hinj i j g hg e
  have hg : g ∈ LayerTower.loc B (v i) := ⟨Place.mem_D.2 e, hg⟩
  refine ⟨x i g, fun a (ha : a ∈ LayerTower.loc B (v i)) => ?_⟩
  have ha' : g⁻¹ * a * g ∈ LayerTower.loc B (v i) := mul_mem (mul_mem (inv_mem hg) ha) hg
  have := (hx i).2 g (g⁻¹ * a * g) hg ha'
  rw [show g * (g⁻¹ * a * g) = a * g by group, (hx i).2 a g ha hg] at this
  simp only [Pi.sub_apply]
  linear_combination (norm := abel) -this

theorem IsModule.exists_sub_one (hρ : T.IsModule ρ) (hp : ∀ m : M, p • m = 0) (hB : T.Bot B)
    (hu : ∀ v ∉ pPlaces p, TrivialOn ρ (v.I ⊓ B.U)) {w : Place p} (hw : T.New B w) {h : D.GK → M}
    (hh : h ∈ Z1p ρ B.U) (h0 : ∀ v ∈ w.prime D.Kc, h ∈ B1 ρ (v.D ⊓ B.U)) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ k ∈ Z1p ρ B'.U, ∀ v ∈ w.prime D.Kc,
      (∀ x ∈ v.D ⊓ B.U, ∃ t ∈ v.I ⊓ B.U, x * t ∈ B'.U) ∧ ∃ τ : D.GK, (τ : 𝔾 p) ∈ v.I ⊓ B.U ∧
        (fun a => ρ τ (k (τ⁻¹ * a * τ))) - k - h ∈ B1 ρ B'.U :=
  LayerTower.exists_sub_one hρ hp hB hu hw hh h0

end ArtinSoluble.R.Setting.Tower
