import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.Main
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.GenericMaps.Conjugacy
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Lattice.Main
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Characters.Annihilator
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Density.Main
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.LocalStep.Main
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Main
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Walls.Main

set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
theorem gg0 : GG := gg deep0 A.basedRingLatticeTheorem_holds (psi deep0) (sub deep0)
theorem basedRingLatticeStatement_holds : BasedRingLatticeStatement := lat deep0 A.basedRingLatticeTheorem_holds gg0
theorem la0 (D : BasedRingWithPoints n) (L : D.Lat n) (R : Rho D L) : ∀ a, a ∈ R.RegularWeights₂ := by
  have ω := BasedRingCharacters.basedRingOmegaBound_holds n D L (BasedRingCharacters.de n _ L)
  have b1 : L.Big 1 := fun r g => (deep0.all (L.val.and (deep_chamber n g)) (Fintype.piFinset fun _ => Finset.Icc (-r : ℤ) r)).exists.imp fun z p a m => by
    have := p (a - z) (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (m i)))
    rw [add_sub_cancel] at this; exact ⟨⟨_, .inl this.1⟩, this.2⟩
  have bg : ∀ σ, L.Big σ := fun σ => by
    cases n with
    | zero => exact Subsingleton.elim 1 σ ▸ b1
    | succ n => exact Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ n) σ b1 fun σ _ ⟨i, e⟩ q => e ▸ let ⟨g, t⟩ := lp _ D L R ω σ q; Wall.wall _ D L R ω σ g t _ _ (by simp)
  obtain ⟨g, hg⟩ := basedRingFarCase_holds n D L R fun σ => lp _ D L R ω σ (bg σ)
  have la : ∀ r, R.ρ (L.Ψ (r * D.s r)) = D.ip r r ↔ R.N1 r r ≤ 0 := fun r => by
    have := R.pN.2 r; rw [R.N1_eq', ← D.basedInner_eq_trace] at this ⊢; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  refine hole n _ g hg fun a i ⟨r, p, q⟩ h => ?_
  choose! t t1 t2 using h
  refine ⟨D.x * r - ∑ k ∈ Finset.univ.erase i, t k, ?_, (la _).2 ?_⟩
  · rw [map_sub, map_mul, p, L.jx, map_sum, Finset.sum_congr rfl fun k m => t1 k (Finset.ne_of_mem_erase m), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
  · have := R.pN.sum (s := Finset.univ.erase i) fun k m => (la _).1 (t2 k (Finset.ne_of_mem_erase m))
    have := mul_le_mul_of_nonneg_left ((la _).1 q) (sq_nonneg (n : ℝ))
    linarith [R.pN.sub (D.x * r) (∑ k ∈ Finset.univ.erase i, t k), R.N1_x r]
theorem dvd_vandermonde (D : BasedRingWithPoints n) (L : D.Lat n) (R : Rho D L) : L.h ∣ van n := by
  have cs : ∀ r, R.N1 r r = 0 → ∀ t, R.N1 r t = 0 := fun r z t => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa [z] using R.pN.cs r t) (sq_nonneg _))
  have n1 : ∀ r, R.N1 r 1 = D.ε r - R.ρ (L.Ψ r) := fun r => by rw [R.N1_eq', map_one, mul_one]
  exact R.int fun a => let ⟨r, p, q⟩ := la0 D L R a; ⟨D.ε r, by
    have := cs r (by rw [R.N1_eq', q]; exact sub_self _) 1
    rw [← p]; linarith [n1 r]⟩
theorem weyl (D : BasedRingWithPoints n) (Φ : D.A →+* WeightLaurentPolynomials n) (gn : D.IsGenericMap₂ Φ) : ∃ (L : D.Lat n) (g : WeightLaurentPolynomials n), L.DensityCondition ∧ van n = g * L.h ∧
    (∀ r, (∀ p ∈ D.Pt, 0 ≤ (tr (p.1 r)).re) → (((g * bar g * L.Ψ r).coeff 0 : ℤ) : ℝ) ≤ Nat.card L.W * (D.ε r : ℝ)) ∧
    (∀ k, ∃ r r', L.Ψ r ≠ 0 ∧ L.Ψ r * es n k = L.Ψ r') ∧
    ∃ a, D.x * D.b (L.io a) = ∑ i, D.b (L.io (a + e1 i)) ∧ L.Ψ (D.b (L.io a)) = L.j (tm a) ∧ ∀ i, L.Ψ (D.b (L.io (a + e1 i))) = L.j (tm (a + e1 i)) := by
  obtain ⟨L⟩ := basedRingLatticeStatement_holds n _ Φ gn
  have δ := BasedRingCharacters.de n _ L
  obtain ⟨R⟩ := basedRingRhoStatement_of_deepChamber deep0 n D L δ
  obtain ⟨g, hg⟩ := dvd_vandermonde D L R
  rw [mul_comm] at hg
  refine ⟨L, g, δ, hg, fun r p => ?_, (gg0 n _ _ L.gn).2, ?_⟩
  · rw [← R.fin g hg]; exact mul_le_mul_of_nonneg_left (R.dom r p) (Nat.cast_nonneg _)
  · have := (deep0 n).1
    refine ((L.hs.2 D.x).and (L.val.and (eventually_all.2 fun i => deep0.sh L.val (e1 i)))).exists.imp fun a p => ⟨?_, p.2⟩
    rw [p.1, sh_eq, L.px, map_sum]; simp only [shiftAction_monomial]
end UnramifiedPlaces.BasedRingRigidity
