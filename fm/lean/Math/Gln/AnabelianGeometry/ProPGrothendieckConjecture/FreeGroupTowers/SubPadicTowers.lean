import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.WeightUnderLifts

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] (r : ℕ)
  (K : Type) [Field K] [Algebra K k]
example : (∀ (T : BranchedGaloisCover k G) (A : Set (Subgroup G × ℕ)), IsSubPadic p K → Fr p G r →
    T.SmallAutomorphismsLiftToTowers p T K (fun u κ => ∀ a ∈ A, ∃ y : ℤ_[p], y ^ (p - 1) = (u : ℤ_[p]) ^ (a.2 * (p - 1)) ∧ ActsOnExteriorPowerBy p a.1 (a.1.index * (r - 1) + 1) κ y) →
    (∀ N : OpenSubgroup G, ∃ a ∈ A, a.1.Normal ∧ IsOpen (a.1 : Set G) ∧ a.1 ≤ N ∧ a.1.index * (r - 1) + 2 ≤ 2 * a.2) →
    ∃ (T1 : BranchedGaloisCover k G) (θ : T1.KK →ₐ[k] T.KK), T1.Mor T θ ∧ Max T1 r) ↔ SubPadicFreeTowerProperty p k G r K := by
  constructor
  · intro h hF hK T P c s
    obtain ⟨T1, θ, a, b⟩ := h T {a | P a.1 a.2} hK hF (by simpa only [Set.mem_ofPred_eq, Prod.forall, pow_mul, and_comm] using s) fun N => by
      obtain ⟨V, l, o, n, w, x, y⟩ := c N N.isOpen
      exact ⟨(V, w), y, n, o, l, x⟩
    exact ⟨_, T1, θ, b, a, rfl⟩
  · intro h T A hK hF s c
    obtain ⟨_, T1, θ, b, a, -⟩ := h hF hK T (fun V w => (V, w) ∈ A) (fun N o => by
      obtain ⟨a, y, n, o, l, x⟩ := c ⟨N, o⟩
      exact ⟨a.1, l, o, n, a.2, x, y⟩) (by simpa only [Prod.forall, pow_mul, and_comm] using s)
    exact ⟨T1, θ, a, b⟩
end

theorem aTS_of_localTowerTheorem (hC : allFreeProPSchreier) (hB : allHomologyCoordinates) (hE : allConstantExtension) (hL : allLocalTowerTheorem) : aTS := by
  intro p _ k _ _ _ G _ _ _ _ _ _ r K _ _ _ hF hK T P c h
  obtain ⟨K0, k0, _, _, _, _, _, _, hc, j, ι, T0, T0', J, -, e, -, h0⟩ := exists_tower_descent_countable (hC p G r hF).2.1 p K T T _ h
  obtain ⟨ι0, hf⟩ := (emb p k0 K0 (subPadic_of_ringHom p j hK)).2 hc
  obtain ⟨h1, h2, -⟩ := hL p k0 G r K0 hF ι0 T0 hf (tower_stable_self_of_stable p h0)
  obtain ⟨K1, s⟩ := h2 fun N o => (c N o).imp fun V ⟨l, oV, nV, w, a, b⟩ => ⟨l, oV, nV, w, a, by
    obtain ⟨w0, ⟨B, h3⟩, -⟩ := h1 V oV
    obtain ⟨σ, hσ, σ0, τ, κ, hs, o, hR, hi⟩ := exists_lift_inertia_infinite_order hF.1 hf h0 B
    obtain ⟨y, hy, h4⟩ := hR V w b
    rw [topPowerAction_unique (hB p G r) hF oV ((ga_holds₂ k0 G T0).2.2.1 _ _ _ _ o) hy (h3 σ hσ σ0 τ κ hs o), ← pow_mul, ← pow_mul] at h4
    have := (Fact.out : p.Prime).one_lt
    obtain rfl : w0 = w := Nat.eq_of_mul_eq_mul_right (by omega) (hi _ _ h4)
    exact ⟨B, h3⟩⟩
  exact ⟨_, (hE k0 k G r ι T0 T J e).2.2.1 K1 s⟩
end ProPGrothendieck.FreeGroupTowers
