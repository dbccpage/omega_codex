import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.InducedEndomorphism

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis)
theorem q3_p5 {l : ℕ} [Fact l.Prime] {U Z E : Type} [AddCommGroup U] [Module ℚ_[l] U] [AddCommGroup Z] [Module ℚ_[l] Z] [AddCommGroup E] [Module ℚ_[l] E]
    {L : AddSubgroup (Z →ₗ[ℚ_[l]] E)} {ι : U →ₗ[ℚ_[l]] Z} {D : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)} (hm : ∀ x, x ∈ D ↔ ∃ N : ℤ, N ≠ 0 ∧ ∃ j ∈ L, N • x = j ∘ₗ ι)
    {g : End ℚ_[l] U} {s : End ℚ_[l] Z} (g2 : ι ∘ₗ g = s ∘ₗ ι) {A : End ℚ_[l] E} (s2 : ∀ j ∈ L, PadicSections.G.LocalCurveModels.IsInSaturation L (A ∘ₗ j ∘ₗ s)) : ∀ j ∈ D, A ∘ₗ j ∘ₗ g ∈ D := fun x hx => by
  obtain ⟨N, n0, j, m, e⟩ := (hm x).1 hx
  obtain ⟨N', n1, m'⟩ := s2 j m
  exact (hm _).2 ⟨N' * N, mul_ne_zero n1 n0, _, m', ((induced_endomorphism_comp_relations e A).2 g s g2).2 N'⟩
theorem q3_u2 {R : Type} [Monoid R] (P : R → R → Prop) (H : ∀ w : Rˣ, P w.1 (w⁻¹).1) {A A' : R} (h : A * A' = 1) (h' : A' * A = 1) : P A A' := H ⟨A, A', h, h'⟩
theorem boundedHomSpace_action_mul_inv {l : ℕ} [Fact l.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l G E) {σ : G} (h : σ ∈ C.I) : C.t σ * C.t σ⁻¹ = 1 ∧ C.t σ⁻¹ * C.t σ = 1 :=
  ⟨by rw [← C.mul.2 _ h _ (inv_mem h), mul_inv_cancel, C.mul.1], by rw [← C.mul.2 _ (inv_mem h) _ h, inv_mul_cancel, C.mul.1]⟩
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F}
  {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {M : GaussModel b F} (c : Lc τ T Λ M)
theorem q3_p6 (σ : Au l) (s : ConstantPreservingAut₃ Ω F) (o : AutLiesOver b s σ) (ht : s.σ M.t = M.t) (W : IsInverseFrobeniusPowerLift k σ 0) (w : (End ℚ_[l] Λ.E.toSv.Z)ˣ)
    (lf : Λ.E.C.LiftsCoefficientMap Λ.E.C (fun x => σ x ^ l ^ 0) Λ.ρ w.1.toAddMonoidHom) : ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ c.lat, (w⁻¹).1 ∘ₗ j ∘ₗ g ∈ c.lat :=
  o.elim fun g o => (weil_twist_saturation_La Pf.hU5 Λ.E Λ.Y M τ c.S c.X s g σ 0 w o.1 o.2 W ht lf).elim fun s' h => 
    (q3_res c _ s' h.1).elim fun g e => ⟨g, e.1, q3_p5 (q3_mem c) e.2 h.2⟩
theorem q3_p4 (σ : Au l) (s : ConstantPreservingAut₃ Ω F) (o : AutLiesOver b s σ) (ht : s.σ M.t = M.t) (W : IsInverseFrobeniusPowerLift k σ 0) (A A' : End ℚ_[l] Λ.E.toSv.Z) (h : A * A' = 1) (h' : A' * A = 1)
    (lf : Λ.E.C.LiftsCoefficientMap Λ.E.C σ Λ.ρ A.toAddMonoidHom) : ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ c.lat, A' ∘ₗ j ∘ₗ g ∈ c.lat :=
  have e0 : σ = fun x => σ x ^ l ^ 0 := funext fun x => by rw [pow_zero, pow_one]
  q3_u2 (fun A A' : End ℚ_[l] Λ.E.toSv.Z => Λ.E.C.LiftsCoefficientMap Λ.E.C (fun x => σ x ^ l ^ 0) Λ.ρ A.toAddMonoidHom → ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ c.lat, A' ∘ₗ j ∘ₗ g ∈ c.lat)
    (q3_p6 c σ s o ht W) h h' ((congrArg (fun f => Λ.E.C.LiftsCoefficientMap Λ.E.C f Λ.ρ A.toAddMonoidHom) e0).mp lf)
variable {k₀ : FinitePadicSubfield l} {C : Cy l (Au l) Λ.E.toSv.Z} (h : Λ.IsCompatibleCyclotomicDatum k₀ C)
include h
theorem q3_r2 : ∀ j ∈ c.lat, ∀ i, C.q i ∘ₗ j ∈ c.lat := (congrArg (fun q : Fin 2 → End ℚ_[l] Λ.E.toSv.Z => ∀ j ∈ c.lat, ∀ i, q i ∘ₗ j ∈ c.lat) h.2.1).mpr (q3_p2 c)
theorem exists_endomorphism_intertwining_lattice : ∀ σ ∈ C.H, ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T (τ σ) v) ∧ ∀ j ∈ c.lat, j ∘ₗ g = C.t σ ∘ₗ j := fun σ hσ =>
  (congrArg (fun A : End ℚ_[l] Λ.E.toSv.Z => ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T (τ σ) v) ∧ ∀ j ∈ c.lat, j ∘ₗ g = A ∘ₗ j) ((h.2.2 σ).2.2.1 hσ)).mpr (q3_p3 c σ ((h.2.2 σ).1.1 hσ))
theorem exists_endomorphism_twist_mem_lattice : ∀ σ ∈ C.I, ∀ s, AutLiesOver b s σ → s.σ M.t = M.t → ∃ g : End ℚ_[l] c.U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ c.lat, C.t σ⁻¹ ∘ₗ j ∘ₗ g ∈ c.lat := fun σ hσ s o ht =>
  have i := (h.2.2 σ).2.1.1 hσ
  q3_p4 c σ s o ht ⟨i.1.1, h.1.2 σ i.1, fun x hx => by rw [pow_zero, pow_one]; exact i.2 x hx⟩ (C.t σ) (C.t σ⁻¹) (boundedHomSpace_action_mul_inv C hσ).1 (boundedHomSpace_action_mul_inv C hσ).2 ((h.2.2 σ).2.2.2 hσ)
end
theorem q3_holds : Q3 := by
  intro l _ Ω κ F _ _ _ _ b a ε _ τ T _ _ _ k₀ k Λ C M c h
  exact ⟨q3_p1 c, q3_r2 c h, exists_endomorphism_intertwining_lattice c h, exists_endomorphism_twist_mem_lattice c h⟩
end ProPGrothendieck.AbsoluteGenusZero.N
