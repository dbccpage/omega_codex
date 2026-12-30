import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.BiInvariantFunctions
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConvolutionBiinvariantFunctions
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M}

theorem morph_ext {ψ ψ' : FuR D U ρ ⟶ FuR D U ρ}
    (h : ∀ F g, (ArtinGalois.Fam.Rep.fn D ψ F).1 g = (ArtinGalois.Fam.Rep.fn D ψ' F).1 g) : ψ = ψ' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext (h F))))

def IsAdmissibleConvolutionMonoid (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (m : FiniteAdelicGL₁₁ D → M →ₗ[R] M) (S : Set (FiniteAdelicGL₁₁ D)) : Prop :=
  (∀ u ∈ U, u ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, m (x * y) = m x ∘ₗ m y) ∧
    ∀ u : U, m u = ρ u

variable {m : FiniteAdelicGL₁₁ D → M →ₗ[R] M} {S : Set (FiniteAdelicGL₁₁ D)}

def actF (m : FiniteAdelicGL₁₁ D → M →ₗ[R] M) (U : Subgroup (FiniteAdelicGL₁₁ D)) (f : FiniteAdelicGL₁₁ D → R) (F : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : M :=
  ∑ᶠ c : FiniteAdelicGL₁₁ D ⧸ U, f c.out • m c.out (F (g * c.out))

theorem convolutionSummand_finiteSupport {f : FiniteAdelicGL₁₁ D → R} (hf : HasFiniteCosetSupport₂ U f) (F : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) :
    Function.HasFiniteSupport fun c : FiniteAdelicGL₁₁ D ⧸ U => f c.out • m c.out (F (g * c.out)) :=
  hf.subset fun c hc h => hc (by simp [h])

theorem mv (hM : IsAdmissibleConvolutionMonoid U ρ m S) {x : FiniteAdelicGL₁₁ D} (hx : x ∈ S) (v : U) (y : M) : m (x * v) y = m x (ρ v y) := by
  rw [hM.2.2.1 x hx _ (hM.1 _ v.2), LinearMap.comp_apply, hM.2.2.2]

theorem um (hM : IsAdmissibleConvolutionMonoid U ρ m S) {x : FiniteAdelicGL₁₁ D} (hx : x ∈ S) (v : U) (y : M) : m (v * x) y = ρ v (m x y) := by
  rw [hM.2.2.1 _ (hM.1 _ v.2) x hx, LinearMap.comp_apply, hM.2.2.2]

theorem cancel (v : U) (y : M) : ρ v (ρ v⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem cancel' (v : U) (y : M) : ρ v⁻¹ (ρ v y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem term_gen (hM : IsAdmissibleConvolutionMonoid U ρ m S) (F : Fu D U ρ) (g h : FiniteAdelicGL₁₁ D) (r : R) (hr : r ≠ 0 → h ∈ S) :
    r • m (QuotientGroup.mk h : FiniteAdelicGL₁₁ D ⧸ U).out (F.1 (g * (QuotientGroup.mk h : FiniteAdelicGL₁₁ D ⧸ U).out)) =
      r • m h (F.1 (g * h)) := by
  by_cases h0 : r = 0
  · simp [h0]
  have hv := out_mem U h
  set v : U := ⟨_, hv⟩
  have e : (QuotientGroup.mk h : FiniteAdelicGL₁₁ D ⧸ U).out = h * (v : FiniteAdelicGL₁₁ D) := by simp [v]
  rw [e, mv hM (hr h0), ← mul_assoc, F.2 v, cancel]

theorem term_eq (hM : IsAdmissibleConvolutionMonoid U ρ m S) {f : FiniteAdelicGL₁₁ D → R} (hf : BiI U f) (hs : SupI S f) (F : Fu D U ρ) (g h : FiniteAdelicGL₁₁ D) :
    f (QuotientGroup.mk h : FiniteAdelicGL₁₁ D ⧸ U).out • m (QuotientGroup.mk h : FiniteAdelicGL₁₁ D ⧸ U).out
      (F.1 (g * (QuotientGroup.mk h : FiniteAdelicGL₁₁ D ⧸ U).out)) = f h • m h (F.1 (g * h)) := by
  rw [out_val hf]
  exact term_gen hM F g h _ (hs h)

theorem convolutionAction_mul_right (hM : IsAdmissibleConvolutionMonoid U ρ m S) {f : FiniteAdelicGL₁₁ D → R} (hf : Good U S f) (F : Fu D U ρ) (u : U) (g : FiniteAdelicGL₁₁ D) :
    actF m U f F.1 (g * u) = ρ u⁻¹ (actF m U f F.1 g) := by
  unfold actF
  have hR := (ρ u⁻¹).toAddMonoidHom.map_finsum (convolutionSummand_finiteSupport (m := m) hf.2.1 F.1 g)
  simp only [LinearMap.toAddMonoidHom_coe] at hR
  rw [hR]
  refine finsum_eq_of_bijective (fun c : FiniteAdelicGL₁₁ D ⧸ U => (u : FiniteAdelicGL₁₁ D) • c) (MulAction.bijective (u : FiniteAdelicGL₁₁ D)) fun c => ?_
  show f c.out • m c.out (F.1 (g * (u : FiniteAdelicGL₁₁ D) * c.out)) =
    ρ u⁻¹ (f ((u : FiniteAdelicGL₁₁ D) • c).out • m ((u : FiniteAdelicGL₁₁ D) • c).out (F.1 (g * ((u : FiniteAdelicGL₁₁ D) • c).out)))
  rw [mk_smul, term_eq hM hf.1 hf.2.2, biInvariant_mul_left hf.1 u.2]
  by_cases h0 : f c.out = 0
  · simp [h0]
  rw [um hM (hf.2.2 _ h0), map_smul, cancel', mul_assoc]

def convolutionActionLinearMap (m : FiniteAdelicGL₁₁ D → M →ₗ[R] M) (S : Set (FiniteAdelicGL₁₁ D)) (f : FiniteAdelicGL₁₁ D → R) : Fu D U ρ →ₗ[R] Fu D U ρ :=
  if h : IsAdmissibleConvolutionMonoid U ρ m S ∧ Good U S f then
    { toFun := fun F => ⟨actF m U f F.1, fun u g => convolutionAction_mul_right h.1 h.2 F u g⟩
      map_add' := fun F F' => Subtype.ext (funext fun g => by
        show actF m U f (F.1 + F'.1) g = actF m U f F.1 g + actF m U f F'.1 g
        unfold actF
        rw [← finsum_add_distrib (convolutionSummand_finiteSupport h.2.2.1 F.1 g) (convolutionSummand_finiteSupport h.2.2.1 F'.1 g)]
        simp only [Pi.add_apply, map_add, smul_add])
      map_smul' := fun r F => Subtype.ext (funext fun g => by
        show actF m U f (r • F.1) g = r • actF m U f F.1 g
        unfold actF
        rw [smul_finsum' r (convolutionSummand_finiteSupport h.2.2.1 F.1 g)]
        simp only [Pi.smul_apply, map_smul, smul_comm r]) }
  else 0

theorem convolutionActionLinearMap_val (hM : IsAdmissibleConvolutionMonoid U ρ m S) {f : FiniteAdelicGL₁₁ D → R} (hf : Good U S f) (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (convolutionActionLinearMap (U := U) (ρ := ρ) m S f F).1 g = actF m U f F.1 g := by
  unfold convolutionActionLinearMap; rw [dif_pos ⟨hM, hf⟩]; rfl

def act (m : FiniteAdelicGL₁₁ D → M →ₗ[R] M) (S : Set (FiniteAdelicGL₁₁ D)) (f : FiniteAdelicGL₁₁ D → R) : FuR D U ρ ⟶ FuR D U ρ :=
  Rep.ofHom ⟨convolutionActionLinearMap m S f, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => by
    by_cases h : IsAdmissibleConvolutionMonoid U ρ m S ∧ Good U S f
    · show (convolutionActionLinearMap m S f (EquivariantFunctionsRep D U ρ γ F)).1 g = (EquivariantFunctionsRep D U ρ γ (convolutionActionLinearMap m S f F)).1 g
      rw [convolutionActionLinearMap_val h.1 h.2]
      show actF m U f (fun g' => F.1 ((iK D γ)⁻¹ * g')) g = (convolutionActionLinearMap m S f F).1 ((iK D γ)⁻¹ * g)
      rw [convolutionActionLinearMap_val h.1 h.2]
      simp only [actF, mul_assoc]
    · unfold convolutionActionLinearMap; rw [dif_neg h]; simp)⟩

theorem act_val (hM : IsAdmissibleConvolutionMonoid U ρ m S) {f : FiniteAdelicGL₁₁ D → R} (hf : Good U S f) (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (ArtinGalois.Fam.Rep.fn D (act (U := U) (ρ := ρ) m S f) F).1 g = actF m U f F.1 g := convolutionActionLinearMap_val hM hf F g

end ArtinGaloisProofs.ConvolutionBiinvariantFunctions
