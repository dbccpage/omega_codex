import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {D : PH} {k : Fld} {P : Ideal Zb} {H : Subgroup G}
  {ρ₁ ρ₂ : Rep n (Ol l)}

lemma red_conjRep₂ (X : GL (Fin n) (Ol l)) (σ : Rep n (Ol l)) :
    red (cj X σ) = cj (Matrix.GeneralLinearGroup.map (residue (Ol l)) X) (red σ) := by
  funext g; simp [red, cj]

lemma Conn.choice (a : Alg) (hH : Good l H) {S : Rep n (Ol l) → Prop} {X X' : GL (Fin n) (Ol l)}
    (hS : ∀ σ Y, IsRep H σ → S σ → S (cj Y σ)) (c : Conn H S ρ₁ (cj X ρ₂))
    (e : ∀ g ∈ H, red (cj X' ρ₂) g = red ρ₁ g) : Conn H S ρ₁ (cj X' ρ₂) := by
  have r := c.red_eq
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c
  refine ⟨_, ?_, ?_, indep a n l H ρ₁ 1 hH (z1 z4).1 (by simp [conjRep_one₂]) Z z1 z3,
    ⟨1, by simp [conjRep_one₂], _, z4, (conjRep_one₂ _).symm⟩, X' * X⁻¹, fun g hg => ?_, _, z5, by simp [conjRep_conjRep₂]⟩
  · rintro _ ⟨Y, y, σ, x, rfl⟩
    refine ⟨isRep_conjRep₂ (z1 x).1 Y, fun g hg => ?_⟩
    rw [← y g hg, red_conjRep₂, red_conjRep₂, cj, cj, (z1 x).2 g hg]
  · rintro _ ⟨Y, -, σ, x, rfl⟩; exact hS σ Y (z1 x).1 (z2 σ x)
  · refine Eq.trans ?_ (e g hg)
    rw [red_conjRep₂, cj, ← r g hg, red_conjRep₂, red_conjRep₂]
    simp only [cj, map_mul, map_inv]; group

theorem LiftingRingHypotheses.sim_all (Q : LiftingRingHypotheses D) (h : simB D n l k P ρ₁ ρ₂) : ∃ k₀, k ≤ k₀ ∧ FiniteDimensional ℚ k₀ ∧
    ∀ (X : GL (Fin n) (Ol l)) (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R),
      (∀ g ∈ loc k P, red (cj X ρ₂) g = red ρ₁ g) → FiniteDimensional ℚ_[l] E →
      IsUniv E (loc k P) (red ρ₁) R ρ →
      ((l : Zb) ∉ P → ∃ x₁ x₂ : R.R →ₐ[OE E] Ql l, IsPt (loc k P) ρ (x₁ : R.R →+* Ql l) ρ₁ ∧
        IsPt (loc k P) ρ (x₂ : R.R →+* Ql l) (cj X ρ₂) ∧ OnComp x₁ x₂) ∧
      ((l : Zb) ∈ P → ∀ w k' I, D.dR n l k P ρ₁ w → k₀ ≤ k' → FiniteDimensional ℚ k' →
        IsQuot (loc k P) R ρ (D.S k k' P w) I → OnQuot (loc k P) R ρ I ρ₁ (cj X ρ₂)) := by
  obtain ⟨fd, hP, Y, h1, h2⟩ := (Q.si n l k P _ _).1 h
  have g := Q.good (l := l) fd hP
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨v, k₀, le, f, c⟩ := h2 hl
    have t : At l k P := ⟨fd, hP, hl⟩
    refine ⟨k₀, le, f, fun X E R ρ e fE u => ⟨fun z => (z hl).elim, fun _ w k' I d le' f' q =>
      ((bridge Q.a l n E _ _ _ R ρ fE g u).2.2 _ I q).2 (Conn.choice Q.a g
        (fun σ Y r s => Q.L.cj t r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y σ).gen (le.trans le') f' s)
        (c.mono fun σ r s => ?_) e)⟩⟩
    exact Q.S_res (X := 1) t t le_rfl le f' le' (le.trans le') f r ⟨(Q.L.uniq n l k P σ v w t r s.1).2
      ((Q.L.uniq n l k P _ v w t c.rep₁ c.S₁.1).1 d), s.2⟩ (by simp)
  · exact ⟨k, le_rfl, fd, fun X E R ρ e fE u => ⟨fun _ => (bridge Q.a l n E _ _ _ R ρ fE g u).1.2
      (Conn.choice Q.a g (fun _ _ _ _ => trivial) (h1 hl) e), fun z => (hl z).elim⟩⟩

end LocalLiftingRing
