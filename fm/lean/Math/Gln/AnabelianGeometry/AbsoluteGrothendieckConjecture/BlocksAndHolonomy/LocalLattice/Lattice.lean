import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalLattice.Env

namespace AbsoluteGrothendieck.HolonomyTower.LocalLattice
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h R f n b : ℕ}

def integralRowSpace {k : Type} [Field k] [Algebra k (LeafSeriesFractionField 1 CC)] (L : LeafModule₂ p CC 1 h R f) (O : Subring (LeafSeriesFractionField 1 CC))
    (hk : ∀ a : k, algebraMap k (LeafSeriesFractionField 1 CC) a ∈ O) : Submodule k (Fin R → LeafSeriesFractionField 1 CC) where
  carrier := {ψ | ψ ∈ L.W1 ∧ ∀ i, ψ i ∈ O}
  add_mem' := fun ha hb => ⟨L.W1.add_mem ha.1 hb.1, fun i => O.add_mem (ha.2 i) (hb.2 i)⟩
  zero_mem' := ⟨L.W1.zero_mem, fun _ => O.zero_mem⟩
  smul_mem' := fun a ψ hψ => by
    rw [← algebraMap_smul (LeafSeriesFractionField 1 CC) a ψ]
    exact ⟨L.W1.smul_mem _ hψ.1, fun i => by
      simpa only [Pi.smul_apply, smul_eq_mul] using O.mul_mem (hk a) (hψ.2 i)⟩

section
variable {L : LeafModule₂ p CC 1 h R f} {r : Fin 2 → ℝ} {Q : Rg L.β r b} {O O' : Subring (LeafSeriesFractionField 1 CC)}
  {red : LeafSeriesFractionField 1 CC →ₗ[Q.k] Q.k} {wt : Fin n → ℤ}

def localLatticeSubspace (E : la_Env L r Q O O' red) (c : EigenbasisCoordinates L wt) : Submodule Q.k (Fin n → LeafSeriesFractionField 1 CC) :=
  (integralRowSpace L O E.D.alg).map (c.co.restrictScalars Q.k)

theorem mem_integralRowSpace (E : la_Env L r Q O O' red) (ψ : Fin R → LeafSeriesFractionField 1 CC) :
    ψ ∈ integralRowSpace L O E.D.alg ↔ ψ ∈ L.W1 ∧ ∀ i, ψ i ∈ O := Iff.rfl

theorem mem_localLattice_iff (E : la_Env L r Q O O' red) (c : EigenbasisCoordinates L wt) (g : Fin n → LeafSeriesFractionField 1 CC) :
    g ∈ localLatticeSubspace E c ↔ ∃ ψ ∈ L.W1, (∀ i, ψ i ∈ O) ∧ c.co ψ = g := by
  constructor
  · rintro ⟨ψ, ⟨h1, h2⟩, e⟩
    exact ⟨ψ, h1, h2, e⟩
  · rintro ⟨ψ, h1, h2, e⟩
    exact ⟨ψ, ⟨h1, h2⟩, e⟩

theorem coe_localLatticeSubspace (E : la_Env L r Q O O' red) (c : EigenbasisCoordinates L wt) :
    (localLatticeSubspace E c : Set (Fin n → LeafSeriesFractionField 1 CC)) = c.CoordinateLattice r := by
  ext g
  rw [SetLike.mem_coe, mem_localLattice_iff]
  simp only [EigenbasisCoordinates.CoordinateLattice, Set.mem_setOf_eq]
  have : ∀ x, x ∈ O ↔ x ∈ MeromorphicLocalRing L.β r := fun x => by rw [← E.hO]; rfl
  simp only [this]

theorem th_apply_mem_of_nice {io : ℂ_[p] →+* CC} (E : la_Env L r Q O O' red) (hN : Nice io L r)
    {ψ : Fin R → LeafSeriesFractionField 1 CC} (hψ : ∀ i, ψ i ∈ O) (i : Fin R) : L.LeafThetaConnection ψ i ∈ O := by
  rw [rowTheta_apply]
  exact O.sub_mem (E.ek _ (hψ i)).1 (O.sum_mem fun l _ => O.mul_mem (hψ l) (E.hl _ (hN.T_hol l i)))

theorem stable_localLatticeSubspace {io : ℂ_[p] →+* CC} (E : la_Env L r Q O O' red) (hN : Nice io L r) (c : EigenbasisCoordinates L wt) :
    IsStableSubmodule₈ (ThK L.w wt) (localLatticeSubspace E c) := by
  intro v hv
  obtain ⟨ψ, h1, h2, e⟩ := (mem_localLattice_iff E c v).1 hv
  rw [← e, ← c.th ψ h1]
  exact (mem_localLattice_iff E c _).2 ⟨_, hN.th_W1 ψ h1, th_apply_mem_of_nice E hN h2, rfl⟩

theorem smul_mem_localLatticeSubspace (E : la_Env L r Q O O' red) (c : EigenbasisCoordinates L wt) :
    ∀ x ∈ MeromorphicLocalRing L.β r, ∀ g ∈ localLatticeSubspace E c, x • g ∈ localLatticeSubspace E c := by
  intro x hx g hg
  have hxO : x ∈ O := by rw [← SetLike.mem_coe, E.hO]; exact hx
  obtain ⟨ψ, h1, h2, e⟩ := (mem_localLattice_iff E c g).1 hg
  refine (mem_localLattice_iff E c _).2 ⟨x • ψ, L.W1.smul_mem x h1, fun i => ?_, by rw [map_smul, e]⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using O.mul_mem hxO (h2 i)

theorem iso_mem_localLatticeSubspace_iff (E : la_Env L r Q O O' red) (c : EigenbasisCoordinates L wt) :
    ∀ (j : L.Iso) G, c.IsCoordinateMapOf j G → ∀ g, G g ∈ localLatticeSubspace E c ↔ g ∈ localLatticeSubspace E c := by
  intro j G hG g
  constructor
  · intro hg
    obtain ⟨ψ, h1, h2, e⟩ := (mem_localLattice_iff E c _).1 hg
    set φ : Fin R → LeafSeriesFractionField 1 CC := fun r => j.γK.symm (∑ l, ψ l * ik (j.J l r)) with hφ
    have hact : (fun r => ∑ l, j.γK (φ l) * ik (j.J' l r)) = ψ := by
      funext r
      simp only [hφ, RingEquiv.apply_symm_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ m, ∑ l, ψ m * ik (j.J m l) * ik (j.J' l r) = ψ m * ik ((j.J * j.J') m r) := by
        intro m
        rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul]; ring
      simp_rw [this, j.inv, Matrix.one_apply]
      simp
    have hφW : φ ∈ L.W1 := (j.map_W1 φ).1 (by rw [hact]; exact h1)
    have hφO : ∀ i, φ i ∈ O := fun i => by
      rw [← E.iso j]
      simp only [hφ, RingEquiv.apply_symm_apply]
      exact O.sum_mem fun l _ => O.mul_mem (h2 l) (E.localLatticeField1 j l i).1
    have : G (c.co φ) = G g := by rw [hG.1 φ hφW, hact, e]
    rw [← G.injective this]
    exact (mem_localLattice_iff E c _).2 ⟨φ, hφW, hφO, rfl⟩
  · intro hg
    obtain ⟨ψ, h1, h2, e⟩ := (mem_localLattice_iff E c _).1 hg
    rw [← e, hG.1 ψ h1]
    refine (mem_localLattice_iff E c _).2 ⟨_, (j.map_W1 ψ).2 h1, fun i => ?_, rfl⟩
    exact O.sum_mem fun l _ => O.mul_mem ((E.iso j _).2 (h2 l)) (E.localLatticeField1 j l i).2
end

end
end AbsoluteGrothendieck.HolonomyTower.LocalLattice
