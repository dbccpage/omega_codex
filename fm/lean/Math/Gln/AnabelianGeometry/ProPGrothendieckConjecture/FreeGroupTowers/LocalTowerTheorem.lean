import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.WeightUnderLifts

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] (r : ℕ)
  (K : Type) [Field K] [Algebra K k]
example : (∀ (T : BranchedGaloisCover k G) (ι : k →+* Qb p), T.SmallAutomorphismsLiftToTowers p T K (fun _ _ => True) → Fr p G r →
    Module.Finite ℚ_[p] (adjoin ℚ_[p] (Set.range (ι ∘ algebraMap K k))) → ∃ wt : Subgroup G → ℕ,
      (∀ (V : Subgroup G) (w : ℕ), IsOpen (V : Set G) → (InertiaActsOnTopPowerTower p T ι V (V.index * (r - 1) + 1) w ↔ w = wt V)) ∧
      (Unr T → ∃ N : Subgroup G, IsOpen (N : Set G) ∧ ∀ V ≤ N, IsOpen (V : Set G) → V.Normal → 2 * wt V ≤ V.index * (r - 1)) ∧
      ((∃ K1, Sol T r K1) → ∃ N : Subgroup G, IsOpen (N : Set G) ∧ ∀ V ≤ N, IsOpen (V : Set G) → V.index * (r - 1) + 2 ≤ 2 * wt V) ∧
      ((∀ K1, ¬ Sol T r K1) → ∃ N : Subgroup G, IsOpen (N : Set G) ∧ ∀ V ≤ N, IsOpen (V : Set G) → V.Normal →
        2 * wt V ≤ V.index * (r - 1) + 1)) ↔ LocalFreeTowerTheorem p k G r K := by
  classical
  constructor
  · intro h hF ι T hf hS
    obtain ⟨wt, h1, h2, h3, h4⟩ := h T ι hS hF hf
    refine ⟨fun V hV => ⟨wt V, (h1 V _ hV).2 rfl, fun w hw => (h1 V w hV).1 hw⟩, fun c => ?_, fun K1 s => ?_, fun c u => ?_⟩
    · by_contra n
      obtain ⟨N, o, hN⟩ := h4 fun K1 s => n ⟨K1, s⟩
      obtain ⟨V, l, oV, nV, w, a, b⟩ := c N o
      have := hN V l oV nV
      rw [(h1 V w oV).1 b, rk] at a
      omega
    · obtain ⟨N, o, hN⟩ := h3 ⟨K1, s⟩
      exact ⟨N, o, fun V l oV => ⟨wt V, hN V l oV, (h1 V _ oV).2 rfl⟩⟩
    · obtain ⟨N, o, hN⟩ := h2 u
      obtain ⟨V, l, oV, nV, w, a, b⟩ := c N o
      have := hN V l oV nV
      rw [(h1 V w oV).1 b, rk] at a
      omega
  · intro h T ι hS hF hf
    obtain ⟨h1, h2, h3, h4⟩ := h hF ι T hf hS
    choose! wt a b using h1
    refine ⟨wt, fun V w o => ⟨b V o w, fun e => e ▸ a V o⟩, fun u => ?_, fun ⟨K1, s⟩ => ?_, fun n => ?_⟩
    · by_contra! c
      exact h4 (fun N o => (c N o).imp fun V ⟨l, oV, nV, x⟩ => ⟨l, oV, nV, wt V, x, a V oV⟩) u
    · obtain ⟨N, o, hN⟩ := h3 K1 s
      refine ⟨N, o, fun V l oV => ?_⟩
      obtain ⟨w, x, y⟩ := hN V l oV
      exact b V oV w y ▸ x
    · by_contra! c
      obtain ⟨K1, s⟩ := h2 fun N o => (c N o).imp fun V ⟨l, oV, nV, x⟩ => ⟨l, oV, nV, wt V, x, a V oV⟩
      exact n K1 s
end

theorem allLocalTowerTheorem_of_towerStability (hB : allHomologyCoordinates) (hE : allConstantExtension) (hD : allDeterminantCharacter) (hM : allFreeTowerLevelFamilyExists) (hG : allFreeGaloisSubtowerOfLevelFamily) (hI : allFreeTowerIsomorphism) (hR : allRamificationBound) (hS : allTowerStability) (hU : allFreeTowerSolutionUnique) : allLocalTowerTheorem := by
  classical
  intro p _ k _ _ _ G _ _ _ _ _ _ r K _ _ _ hF ι T hf hT
  obtain ⟨U, J, e⟩ := bcx_holds k (Qb p) G ι T
  have hU' := cofinal_open_subgroups_property p k G K ι T T U U J J hf e e hT
  obtain ⟨-, x2, x3, x4⟩ := hE k (Qb p) G r ι T U J e
  have key : ∀ V : Subgroup G, IsOpen (V : Set G) → ∃ w, (∀ w', Dim p U V w' ↔ w' ≤ w) ∧ ∀ w', InertiaActsOnTopPowerTower p T ι V (rk V r) w' ↔ w' = w := by
    intro V hV
    obtain ⟨w, -, h1, h2⟩ := hD p G r hF U V hU' hV
    have h3 := inertiaActsOnTopPowerTower_of_extension (hB p G r) hF hV e ((h2 w).2 rfl)
    refine ⟨w, h1, fun w' => ⟨fun ⟨B', h4⟩ => ?_, fun h => h ▸ h3⟩⟩
    obtain ⟨B, h3⟩ := h3
    obtain ⟨σ, hσ, σ0, τ, κ, hs, o, -, hi⟩ := exists_lift_inertia_infinite_order hF.1 hf hT (B ∪ B')
    exact hi _ _ (topPowerAction_unique (hB p G r) hF hV ((ga_holds₂ k G T).2.2.1 _ _ _ _ o)
      (h4 σ hσ σ0 τ κ hs ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩)
      (h3 σ hσ σ0 τ κ hs ⟨o.1, o.2.1, fun z hz => o.2.2 z (by simp [hz])⟩))
  have dim : ∀ V : Subgroup G, IsOpen (V : Set G) → ∀ w, InertiaActsOnTopPowerTower p T ι V (rk V r) w → Dim p U V w := fun V hV w h => by
    obtain ⟨w0, h1, h2⟩ := key V hV
    exact (h1 w).2 ((h2 w).1 h).le
  have n0 : Nonempty (Qb p →+* Qb p) := ⟨RingHom.id _⟩
  refine ⟨fun V hV => ?_, fun c => ?_, fun K1 s => ?_, fun c u => ?_⟩
  · obtain ⟨w, -, h⟩ := key V hV
    exact ⟨w, (h w).2 rfl, fun w' => (h w').1⟩
  · obtain ⟨Y, hY⟩ := (hM p G r hF U hU').1 fun N o => (c N o).imp fun V ⟨l, oV, nV, w, a, b⟩ => ⟨l, oV, nV, w, a, dim V oV w b⟩
    obtain ⟨T1, θ, m, -, g⟩ := hG p (Qb p) G r hF U _ Y hY
    have s : Sol U r θ.fieldRange := ⟨T1, θ, hR p (Qb p) G r hF n0 T1 g, m, rfl⟩
    exact x4 ⟨_, s, fun K2 s2 => hU p (Qb p) G r hF n0 U _ _ s2 s⟩
  · obtain ⟨N, o, hN⟩ := (hS p G r hF U _ (x3 K1 s)).2.2
    refine ⟨N, o, fun V l oV => ?_⟩
    obtain ⟨w, a, b⟩ := hN V l oV
    obtain ⟨w0, h1, h2⟩ := key V oV
    have := (h1 w).1 b
    exact ⟨w0, by omega, (h2 w0).2 rfl⟩
  · obtain ⟨Y, hY⟩ := (hM p G r hF U hU').2 fun N o => (c N o).imp fun V ⟨l, oV, nV, w, a, b⟩ => ⟨l, oV, nV, w, a, dim V oV w b⟩
    obtain ⟨T1, θ, -, v, g⟩ := hG p (Qb p) G r hF U _ Y hY
    obtain ⟨V, -, oV, -, n, a, b⟩ := g ⊤ (by simp)
    exact absurd (hI p (Qb p) G r hF n0 T1 V n (v (x2.1 u)) oV b) (not_le.2 a)
end ProPGrothendieck.FreeGroupTowers
