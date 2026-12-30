import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime]
theorem q2_mul {k : FinitePadicSubfield l} {σ σ' : Au l} (h : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ) (h' : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ') : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k (σ * σ') := by
  refine ⟨Gk_mul₂ h.1 h'.1, fun c hc => ?_⟩
  have e : (σ * σ') c - c = (σ (σ' c) - σ' c) + (σ' c - c) := by
    show σ (σ' c) - c = _
    ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h.2 _ (by rw [h'.1.1]; exact hc)) (h'.2 c hc))
theorem q2_inv {k : FinitePadicSubfield l} {σ : Au l} (h : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ) : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ⁻¹ := by
  refine ⟨Gk_inv₂ h.1, fun c hc => ?_⟩
  have e : σ (σ⁻¹ c) = c := σ.apply_symm_apply c
  have := h.2 (σ⁻¹ c) (by rw [(Gk_inv₂ h.1).1]; exact hc)
  rw [e] at this
  rwa [norm_sub_rev]
theorem q2_one (k : FinitePadicSubfield l) : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k (1 : Au l) := ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun c _ => by
  show ‖c - c‖ < 1
  rw [sub_self, norm_zero]; exact one_pos⟩
def q2_H (k : FinitePadicSubfield l) : Subgroup (Au l) where
  carrier := {σ | IsIsometryFixingField k σ}
  mul_mem' := Gk_mul₂
  one_mem' := (q2_one k).1
  inv_mem' := Gk_inv₂
def q2_I (k : FinitePadicSubfield l) : Subgroup (Au l) where
  carrier := {σ | PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ}
  mul_mem' := q2_mul
  one_mem' := q2_one k
  inv_mem' := q2_inv
variable {f : ℕ} {k₀ k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε)
theorem q2_pos (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)) P.ul.2.2.1
theorem endomorphism_lift_unique_of_inertial (n : FieldPairCondition k₀ k) {σ : Au l} (h : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ) (x y : End ℚ_[l] E.toSv.Z) (hx : E.C.LiftsCoefficientMap E.C σ ρ x.toAddMonoidHom) (hy : E.C.LiftsCoefficientMap E.C σ ρ y.toAddMonoidHom) : x = y := by
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by rw [norm_prime_padicComplex₂]; exact P.ul.2.2.1
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := lt_of_le_of_lt hlρ hρ1
  have hc : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖σ (E.C.ι c) - E.C.ι c‖ ≤ ρ := by
    intro c _
    have hι : E.C.ι c = c.1 := by rw [E.V.md.1]; rfl
    rw [hι]
    obtain ⟨hck, hcn⟩ := Ob_mem_and_norm_le_one c
    exact (P.cs ⟨_, sub_mem ((n.2 σ h.1 c.1).2 hck) hck⟩).2.2.2.1 (h.2 c.1 hcn)
  obtain ⟨ψ, -, u⟩ := Pf.hW2 l 0 (IntegerSubring₃ k) ℂ_[l] E.K ℂ_[l] E.K E.D E.C E.C σ ρ Fact.out hl1 hl1 (q2_pos P) hρ1 (nearHom_of_isometry σ h.1.1 (q2_pos P).le) hc
  exact LinearMap.ext fun z => DFunLike.congr_fun ((u _ hx).trans (u _ hy).symm) z
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem q2_holds : Q2 := by
  intro l _ Ω κ F _ _ _ _ b a ε _ _ _ _ _ _ k₀ k Λ n
  have g4 := Pf.hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y
  have z0 : ∀ σ : Au l, (fun c => σ c ^ l ^ 0) = ⇑σ := fun σ => by funext c; simp
  have key : ∀ σ : Au l, ∃ g : End ℚ_[l] Λ.E.toSv.Z, (IsIsometryFixingField k σ → g = Λ.E.V.g σ) ∧
      (PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ → Λ.E.C.LiftsCoefficientMap Λ.E.C σ Λ.ρ g.toAddMonoidHom ∧ ∀ s, Commute g (Λ.Y.I s)) := by
    intro σ
    by_cases h : IsIsometryFixingField k σ
    · exact ⟨Λ.E.V.g σ, fun _ => rfl, fun _ => ⟨Λ.E.V.md.2.2.2.2 σ h, fun s => g4.2.2.2.1 σ s h⟩⟩
    by_cases h' : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ
    · obtain ⟨g, g1, g2⟩ := g4.2.2.2.2 σ 0 ⟨h'.1.1, n.2 σ h'.1, fun c hc => by simpa using h'.2 c hc⟩
      rw [z0] at g1
      exact ⟨g.1, fun x => absurd x h, fun _ => ⟨g1, g2⟩⟩
    · exact ⟨0, fun x => absurd x h, fun x => absurd x h'⟩
  choose t t1 t2 using key
  have un : ∀ i, IsUnit (Λ.Y.I i) := by
    intro i
    fin_cases i
    · simpa using g4.2.2.1 ![0, 1, 0, 0] (by decide)
    · simpa using g4.2.2.1 ![0, 0, 1, 0] (by decide)
  have an : Λ.Y.I 0 * Λ.Y.I 1 = -(Λ.Y.I 1 * Λ.Y.I 0) := by
    refine LinearMap.ext fun z => Λ.Y.be.1 (funext fun m => ?_)
    show Λ.Y.β (Λ.Y.I 0 (Λ.Y.I 1 z)) m = Λ.Y.β (-(Λ.Y.I 1 (Λ.Y.I 0 z))) m
    have h := Λ.Y.tt.2.2
    have e : ∀ i j, Λ.Y.β (Λ.Y.I i (Λ.Y.I j z)) m = (Λ.Y.I' i * Λ.Y.I' j) (Λ.Y.β z m) := fun i j => (h i _ m).trans (congrArg (Λ.Y.I' i) (h j z m))
    exact (e 0 1).trans ((DFunLike.congr_fun Λ.Y.tt.2.1.2.2.1 _).trans ((congrArg Neg.neg (e 1 0).symm).trans (congrFun (map_neg Λ.Y.β _) m).symm))
  have o1 : t 1 = 1 := by
    have := Lf_one₂ Pf.hN1 Λ.E
    rw [z0] at this
    exact endomorphism_lift_unique_of_inertial Λ.E n (q2_one k₀) _ _ (t2 1 (q2_one k₀)).1 this
  have mu : ∀ σ σ', PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ → PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ' → t (σ * σ') = t σ * t σ' := fun σ σ' h h' =>
    endomorphism_lift_unique_of_inertial Λ.E n (q2_mul h h') _ _ (t2 _ (q2_mul h h')).1 (lifts_comp₂ Pf.hN1 Λ.E.C Λ.E.C Λ.E.C σ' σ (q2_pos Λ.P) Λ.P.ul.2.2.2.1
      (nearHom_of_isometry σ' h'.1.1 (q2_pos Λ.P).le) (nearHom_of_isometry σ h.1.1 (q2_pos Λ.P).le) _ _ (t2 _ h').1 (t2 _ h).1)
  refine ⟨⟨q2_H k, q2_I k₀, t, Λ.Y.I, ⟨fun i => ⟨un i, fun σ h => (t2 σ h).2 i⟩, an⟩, ⟨o1, fun σ h σ' h' => mu σ σ' h h'⟩, fun M _ _ _ g m j hg li => ?_⟩,
    n, rfl, fun σ => ⟨Iff.rfl, Iff.rfl, t1 σ, fun h => (t2 σ h).1⟩⟩
  have := card_le_two_mul_finrank_of_equivariant Pf.hC3 Pf.hBd Pf.hG4 Λ.E Λ.Y g j (fun σ h => (hg σ h).1) (fun i σ h => by rw [← t1 σ h]; exact (hg σ h).2 i) li
  rwa [Fintype.card_fin] at this
end ProPGrothendieck.AbsoluteGenusZero.N
