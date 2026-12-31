import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Blocks.FieldAutomorphisms

namespace AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n b : ℕ}
  {L : LeafModule₂ p CC 1 h R f} {wt : Fin n → ℤ} (c : EigenbasisCoordinates L wt)

theorem Wc_le_W1 (r : Fin 2 → ℝ) (μ : ℝ) (x : CC) : L.GrowthClassSpan r μ x ≤ L.W1 := Submodule.span_le.2 fun _ hψ => hψ.1

theorem coord_mem_map_iff {W : Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)} (h0 : L.W0 ≤ W) (h1 : W ≤ L.W1)
    {φ : Fin R → LeafSeriesFractionField 1 CC} (hφ : φ ∈ L.W1) : c.co φ ∈ W.map c.co ↔ φ ∈ W := by
  refine ⟨?_, fun hW => ⟨φ, hW, rfl⟩⟩
  rintro ⟨φ', h', e⟩
  have : φ - φ' ∈ L.W0 := (c.ker _ (L.W1.sub_mem hφ (h1 h'))).1 (by rw [map_sub, e, sub_self])
  simpa using W.add_mem (h0 this) h'

theorem symmetry_mem_map_coord_iff {j : L.Iso} {G : (Fin n → LeafSeriesFractionField 1 CC) ≃+ (Fin n → LeafSeriesFractionField 1 CC)} (hG : c.IsCoordinateMapOf j G)
    {W W' : Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)} (h0 : L.W0 ≤ W) (h1 : W ≤ L.W1) (h0' : L.W0 ≤ W')
    (h1' : W' ≤ L.W1) (hW : ∀ ψ : Fin R → LeafSeriesFractionField 1 CC, (fun i => ∑ l, j.γK (ψ l) * ik (j.J' l i)) ∈ W' ↔ ψ ∈ W)
    (g : Fin n → LeafSeriesFractionField 1 CC) : G g ∈ W'.map c.co ↔ g ∈ W.map c.co := by
  obtain ⟨ψ, hψ, rfl⟩ : g ∈ L.W1.map c.co := by rw [c.sur]; trivial
  rw [hG.1 ψ hψ, coord_mem_map_iff c h0' h1' ((j.map_W1 ψ).2 hψ), coord_mem_map_iff c h0 h1 hψ, hW]

theorem ThK_mem_map_coord {W : Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)} (h1 : W ≤ L.W1) (hW : ∀ ψ ∈ W, L.LeafThetaConnection ψ ∈ W) :
    ∀ g ∈ W.map c.co, ThK L.w wt g ∈ W.map c.co := by
  rintro _ ⟨ψ, hψ, rfl⟩
  exact ⟨L.LeafThetaConnection ψ, hW ψ hψ, c.th ψ (h1 hψ)⟩

theorem map_coord_eq_bot_of_finrank_eq_one (hd : L.dK ≠ 0) {W : Submodule (LeafSeriesFractionField 1 CC) (Fin R → LeafSeriesFractionField 1 CC)} (h0 : L.W0 ≤ W) (h1 : W ≤ L.W1)
    (hr : Module.finrank (LeafSeriesFractionField 1 CC) W = 1) : W.map c.co = ⊥ := by
  have e : L.W0 = W := Submodule.eq_of_le_of_finrank_eq h0 (by rw [hr]; exact finrank_span_singleton hd)
  rw [eq_bot_iff]
  rintro _ ⟨ψ, hψ, rfl⟩
  exact (c.ker ψ (h1 hψ)).2 (e ▸ hψ)

theorem semilinearSymmetry_of_iso {r : Fin 2 → ℝ} (Q : Rg L.β r b) {j : L.Iso} {G : (Fin n → LeafSeriesFractionField 1 CC) ≃+ (Fin n → LeafSeriesFractionField 1 CC)}
    (hG : c.IsCoordinateMapOf j G) {La : Submodule Q.k (Fin n → LeafSeriesFractionField 1 CC)} (hLa : ∀ g, G g ∈ La ↔ g ∈ La)
    (hs : j.γK (sK 1 CC) = ik (MvPowerSeries.C (j.u 0)) * sK 1 CC)
    (hk : ∀ a : Q.k, j.γK (algebraMap Q.k (LeafSeriesFractionField 1 CC) a) = algebraMap Q.k (LeafSeriesFractionField 1 CC) (Q.τ j.γ (j.u 1) a)) :
    isSemilinearSymmetry (ThK L.w wt) (sK 1 CC) La G (Q.τ j.γ (j.u 1)) (Q.cst (j.a 1) * Q.s1) := by
  refine ⟨fun a v => ?_, ⟨Q.cst (j.u 0), ?_, fun v => ?_⟩, hLa, Q.cst (j.a 0), fun v => ?_⟩
  · rw [← algebraMap_smul (LeafSeriesFractionField 1 CC) a v, hG.2.1, hk, algebraMap_smul]
  · rw [Ne, map_eq_zero, ← norm_eq_zero, j.u_norm]; exact one_ne_zero
  · rw [hG.2.1, hs, ← algebraMap_smul (LeafSeriesFractionField 1 CC) (Q.cst _), Q.cst_eq, smul_smul, mul_comm]
  · rw [hG.2.2.2, Fin.sum_univ_two, ← algebraMap_smul (LeafSeriesFractionField 1 CC) (Q.cst _ * Q.s1),
      ← algebraMap_smul (LeafSeriesFractionField 1 CC) (Q.cst _), map_mul (algebraMap Q.k (LeafSeriesFractionField 1 CC)), Q.cst_eq, Q.cst_eq, Q.s1_eq,
      smul_smul, map_add, map_mul, map_mul, add_smul, mul_comm (sK 1 CC), add_assoc]
    exact congrArg _ (add_comm _ _)

theorem near_symm₂ {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β (Pi.single l 1)) {μ : ℝ} {x x' : CC} (hx : Near β μ x x') :
    Near β μ x' x := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨-a, ?_⟩
  have : β (-a) = -β a := by
    rw [hβ (-a), hβ a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp
  rw [this, ← norm_neg, show -(x - x' - -β a) = x' - x - β a by ring]
  exact ha

theorem biSup_eq_biSup_finset_representatives {A α : Type} [CompleteLattice α] (V : A → α) (XX : Finset A) (S : Set A)
    (hS : ∀ x ∈ S, V x = ⊥ ∨ ∃ x0 ∈ XX, x0 ∈ S ∧ V x = V x0) :
    ⨆ x ∈ S, V x = ⨆ x ∈ {x : XX | x.1 ∈ S}, V x.1 := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => le_iSup₂_of_le x.1 hx le_rfl)
  rcases hS x hx with e | ⟨x0, h0, h1, e⟩
  · rw [e]; exact bot_le
  · exact le_iSup₂_of_le ⟨x0, h0⟩ h1 e.le

theorem nu_biSup_union (hN : WeightNumberNu) [CharZero CC] (w : Fin 2 → ℤ) (b : ℤ) {X : Type}
    (V : X → Submodule (LeafSeriesFractionField 1 CC) (Fin n → LeafSeriesFractionField 1 CC)) (hV : ∀ x, ∀ g ∈ V x, ThK w wt g ∈ V x) (hi : iSupIndep V)
    (ht : iSup V = ⊤) (S S' : Set X) (hd : Disjoint S S') (h1 : Spl (⨆ x ∈ S, V x) (⨆ x ∉ S, V x))
    (h2 : Spl (⨆ x ∈ S', V x) (⨆ x ∉ S', V x)) :
    nu wt b (⨆ x ∈ S ∪ S', V x) = nu wt b (⨆ x ∈ S, V x) + nu wt b (⨆ x ∈ S', V x) := by
  have hc : ∀ T : Set X, IsCompl (⨆ x ∈ T, V x) (⨆ x ∈ Tᶜ, V x) := fun T =>
    ⟨hi.disjoint_biSup_biSup disjoint_compl_right, by
      rw [codisjoint_iff, ← iSup_union, Set.union_compl_self, iSup_univ, ht]⟩
  have e1 : (⨆ x ∈ S', V x) ⊔ (⨆ x ∈ (S ∪ S')ᶜ, V x) = ⨆ x ∈ Sᶜ, V x := by
    rw [← iSup_union]
    have e : S' ∪ (S ∪ S')ᶜ = Sᶜ := by
      ext x
      have : x ∈ S → x ∉ S' := fun hx => Set.disjoint_left.1 hd hx
      simp only [Set.mem_union, Set.mem_compl_iff]; tauto
    rw [e]
  have e2 : (⨆ x ∈ S, V x) ⊔ (⨆ x ∈ (S ∪ S')ᶜ, V x) = ⨆ x ∈ S'ᶜ, V x := by
    rw [← iSup_union]
    have e : S ∪ (S ∪ S')ᶜ = S'ᶜ := by
      ext x
      have : x ∈ S → x ∉ S' := fun hx => Set.disjoint_left.1 hd hx
      simp only [Set.mem_union, Set.mem_compl_iff]; tauto
    rw [e]
  rw [iSup_union]
  refine (hN CC 1 n w wt b).2.2.1 _ _ (⨆ x ∈ (S ∪ S')ᶜ, V x) (ThK_mem_biSup w wt V hV _) (ThK_mem_biSup w wt V hV _)
    (ThK_mem_biSup w wt V hV _) ?_ ?_ ?_ ?_
  · rw [e1]; exact hc S
  · rw [e2]; exact hc S'
  · rw [e1]; exact h1
  · rw [e2]; exact h2

end
end AbsoluteGrothendieck.HolonomyTower.PlaneBlocks
