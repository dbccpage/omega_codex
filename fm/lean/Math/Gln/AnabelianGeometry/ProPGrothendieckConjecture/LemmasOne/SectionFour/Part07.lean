import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFour.Part06

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function Filter PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} (E : El P b a ε)
  {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B)
theorem p0_core (n1 : ∀ e : Fin 3 → E.toSv.Z, (∀ i, lg0 _ (e i) = 0) → ¬ LinearIndependent ℚ_[l] e) (n2 : ∃ e ≠ 0, lg0 E.toSv e = 0) {W : E.toSv.Z →+ R} (hW : p0U E W) (i : Fin 2)
    (hI : p0U E ((E.V.lg (0, 0)).comp (Y.I i).toAddMonoidHom)) (hL : p0U E (E.V.lg (0, 0)))
    (hi : ∀ d : k.1, ∃ e, lg0 _ e = 0 ∧ E.V.lg (0, 0) (Y.I i e) ≠ P.al d * E.V.lg (0, 0) e) :
    ∃ c : Fin 2 → k.1, ∀ e, W e = P.al (c 0) * E.V.lg (0, 0) e + P.al (c 1) * E.V.lg (0, 0) (Y.I i e) := by
  have k1 : ∀ (Z : Type) (A₀ A₁ A₂ : Z → R) (Q Q₀ : Z → Prop) (c : Fin 3 → k.1), c ≠ 0 →
      (∀ v, Q v → P.al (c 0) * A₀ v + P.al (c 1) * A₁ v + P.al (c 2) * A₂ v = 0) → (∀ e, Q₀ e → Q e) →
      (∀ d : k.1, ∃ e, Q₀ e ∧ A₁ e ≠ P.al d * A₀ e) → (∃ e, Q₀ e ∧ A₀ e ≠ 0) → c 2 ≠ 0 := by
    intro Z A₀ A₁ A₂ Q Q₀ c hc0 rel inV hi n2 c2
    have rel2 : ∀ v, Q v → P.al (c 0) * A₀ v + P.al (c 1) * A₁ v = 0 := fun v hv => by
      have := rel v hv
      rwa [c2, map_zero, zero_mul, add_zero] at this
    have c1 : c 1 = 0 := by
      by_contra c1
      refine Exists.elim (hi (-(c 0) / c 1)) fun e he => ?_
      have h := rel2 e (inV e he.1)
      have e3 : P.al (c 1) * P.al (-(c 0) / c 1) = -P.al (c 0) := by
        rw [← map_mul, ← map_neg]; congr 1; field_simp
      exact he.2 (sub_eq_zero.1 (sectionFour_lemma2 P c1 (by rw [mul_sub, ← mul_assoc, e3]; linear_combination h)))
    have c0 : c 0 = 0 := by
      by_contra c0
      refine Exists.elim n2 fun e₀ h0 => h0.2 (sectionFour_lemma2 P c0 ?_)
      have := rel2 e₀ (inV _ h0.1)
      rwa [c1, map_zero, zero_mul, add_zero] at this
    exact hc0 (funext fun t => by fin_cases t <;> simp [c0, c1, c2])
  have k2 : ∀ (c₀ c₁ c₂ : k.1) (x y w : R), c₂ ≠ 0 → P.al c₀ * x + P.al c₁ * y + P.al c₂ * w = 0 →
      w + P.al (c₀ / c₂) * x + P.al (c₁ / c₂) * y = 0 := by
    intro c₀ c₁ c₂ x y w c2 h
    have e4 : ∀ d : k.1, P.al c₂ * P.al (d / c₂) = P.al d := fun d => by
      rw [← map_mul]; congr 1; field_simp
    refine sectionFour_lemma2 P c2 ?_
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, e4, e4]
    linear_combination h
  have k3 : ∀ (Z : Type) (A₀ A₁ A₂ : Z → R) (d₀ d₁ : k.1), (∀ e, A₂ e + P.al d₀ * A₀ e + P.al d₁ * A₁ e = 0) →
      ∃ c : Fin 2 → k.1, ∀ e, A₂ e = P.al (c 0) * A₀ e + P.al (c 1) * A₁ e := by
    intro Z A₀ A₁ A₂ d₀ d₁ h
    refine ⟨![-d₀, -d₁], fun e => ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    linear_combination h e
  have inV : ∀ e, lg0 E.toSv e = 0 → p0L E e = 0 := fun e h =>
    (((E.V.pe (0, 0)).2 e).2.1).trans (by rw [show E.V.L (E.C.toCe.at e 0) = 0 from h, map_zero]; rfl)
  have k4 := fun (c : Fin 3 → k.1) (hc0 : c ≠ 0)
      (rel : ∀ v, p0L E v = 0 → P.al (c 0) * E.V.lg (0, 0) v + P.al (c 1) * E.V.lg (0, 0) (Y.I i v) + P.al (c 2) * W v = 0) =>
    have c2 : c 2 ≠ 0 := k1 E.toSv.Z (fun v => E.V.lg (0, 0) v) (fun v => E.V.lg (0, 0) (Y.I i v)) (fun v => W v)
      (fun v => p0L E v = 0) (fun v => lg0 E.toSv v = 0) c hc0 rel inV hi
      (Exists.elim n2 fun e₀ h0 => ⟨e₀, h0.2, fun h => p0_inj E Y h0.1 h⟩)
    have hu := p0U_add (p0U_add hW (sectionFour_lemma1 hL (c 0 / c 2))) (sectionFour_lemma1 hI (c 1 / c 2))
    have van := p0_van E hu fun e he => k2 (c 0) (c 1) (c 2) (E.V.lg (0, 0) e) (E.V.lg (0, 0) (Y.I i e)) (W e) c2 (rel e he)
    k3 E.toSv.Z (fun v => E.V.lg (0, 0) v) (fun v => E.V.lg (0, 0) (Y.I i v)) (fun v => W v) (c 0 / c 2) (c 1 / c 2) fun e => van e
  exact Exists.elim (p0_rel E n1 ![E.V.lg (0, 0), (E.V.lg (0, 0)).comp (Y.I i).toAddMonoidHom, W]
    (Fin.forall_fin_succ.2 ⟨hL.1, Fin.forall_fin_succ.2 ⟨hI.1, Fin.forall_fin_succ.2 ⟨hW.1, fun t => t.elim0⟩⟩⟩)) fun c hc => k4 c hc.1 hc.2
end ProPGrothendieck.ProPGrothendieckLemmas
