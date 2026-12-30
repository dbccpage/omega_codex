import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.Subfamily
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.DenseArithmeticForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.LinearEmbedding

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.W71.GaussFieldEmbeddings

variable {p : ℕ} [Fact p.Prime]

theorem isGaussFamilyOver_fieldRange {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {g : ℕ}
    (f : ℂ_[p] →+* CC) (hf : ∀ a, ‖f a‖ = ‖a‖) (w : Fin g → CC)
    (hw : ∀ P : MvPolynomial (Fin g) ℂ_[p], ‖MvPolynomial.eval₂ f w P‖ = coeffSupNormCp P) :
    isGaussFamilyOver f.fieldRange w := by
  intro P hP
  choose c hc using fun m => RingHom.mem_fieldRange.1 (hP m)
  have h0 : MvPolynomial.map f (∑ m ∈ P.support, MvPolynomial.monomial m (c m)) = P := by
    rw [map_sum]
    simp only [MvPolynomial.map_monomial, hc]
    exact P.support_sum_monomial_coeff
  generalize (∑ m ∈ P.support, MvPolynomial.monomial m (c m)) = P0 at h0
  subst h0
  rw [MvPolynomial.eval_map, hw]
  exact iSup_congr fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map, hf]

theorem gh_side {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {g g0 r : ℕ} (G0 : GaussField₂ p g0)
    (f : ℂ_[p] →+* CC) (hf : ∀ a, ‖f a‖ = ‖a‖) (w : Fin g → CC)
    (hw : ∀ P : MvPolynomial (Fin g) ℂ_[p], ‖MvPolynomial.eval₂ f w P‖ = coeffSupNormCp P)
    (ι : Fin g0 → Fin g) (e : Fin r → Fin g) (he : Function.Injective e) (hι : ∀ j, ι j ∉ Set.range e)
    (χ : G0.CC →+* CC) (hχ : ∀ a, ‖χ a‖ = ‖a‖) (hio : ∀ a, χ (G0.io a) = f a)
    (hθ : ∀ j, χ (G0.θ j) = w (ι j)) (a : MvPolynomial (Fin r) G0.CC) :
    ‖MvPolynomial.eval₂ χ (w ∘ e) a‖ = mvPolynomialGaussNorm₂ a := by
  have hG := gh_gen hp f.fieldRange w (isGaussFamilyOver_fieldRange f hf w hw) r e he
  have hc : Continuous χ := (AddMonoidHomClass.isometry_of_norm χ hχ).continuous
  have hcl : IsClosed (χ ⁻¹' (gh_B f.fieldRange (w '' (Set.range e)ᶜ) : Set CC)) :=
    (gh_Ab_closed _).preimage hc
  have h1 : Subfield.closure ((G0.C' : Set G0.CC) ∪ Set.range G0.θ) ≤
      (gh_B f.fieldRange (w '' (Set.range e)ᶜ)).comap χ := by
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | ⟨j, rfl⟩)
    · obtain ⟨b, rfl⟩ := (G0.memIffMemRangeEmbedding y).mp hy
      exact gh_B_mem _ _ (Or.inl ⟨b, (hio b).symm⟩)
    · exact gh_B_mem _ _ (Or.inr ⟨ι j, hι j, (hθ j).symm⟩)
  have h2 : (G0.FF : Set G0.CC) ⊆ χ ⁻¹' (gh_B f.fieldRange (w '' (Set.range e)ᶜ) : Set CC) := by
    rw [G0.FF_eq]; exact closure_minimal h1 hcl
  have h3 : Set.univ ⊆ χ ⁻¹' (gh_B f.fieldRange (w '' (Set.range e)ᶜ) : Set CC) := by
    rw [← G0.dense]
    refine closure_minimal ?_ hcl
    rintro s ⟨q, hq0, hqc, hqs⟩
    refine gh_Ab_mem _ hp (χ s) ⟨q.map χ, (Polynomial.map_ne_zero_iff χ.injective).2 hq0, fun n => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact h2 (hqc n)
    · rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hqs, map_zero]
  have h4 := hG (MvPolynomial.map χ a) fun m => by
    rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact h3 (Set.mem_univ _)
  rw [MvPolynomial.eval_map] at h4
  rw [h4]
  exact iSup_congr fun m => by rw [CompatibilityTheory.MvPolynomial.coeff_map, hχ]

theorem gh_glue {g g' : ℕ} (G : GaussField₂ p g) (G' : GaussField₂ p g') {A : Type} [CommRing A] [IsDomain A]
    (u : A →+* G.CC) (v : A →+* G'.CC) (hu : Function.Injective u) (huv : ∀ a, ‖v a‖ = ‖u a‖)
    (hio : ∀ c, ∃ a, u a = G.io c) (hθ : ∀ k, ∃ a, u a = G.θ k) :
    ∃ φ : G.CC →+* G'.CC, (∀ c, ‖φ c‖ = ‖c‖) ∧ ∀ a, φ (u a) = v a := by
  have hv : Function.Injective v := by
    rw [injective_iff_map_eq_zero]; intro a ha
    apply hu; rw [map_zero, ← norm_eq_zero, ← huv, ha, norm_zero]
  let R := FractionRing A
  let iR : R →+* G.CC := IsFractionRing.lift hu
  let jR : R →+* G'.CC := IsFractionRing.lift hv
  have hi : ∀ a, iR (algebraMap _ R a) = u a := fun a => IsFractionRing.lift_algebraMap hu a
  have hj : ∀ a, jR (algebraMap _ R a) = v a := fun a => IsFractionRing.lift_algebraMap hv a
  have hn : ∀ r : R, ‖jR r‖ = ‖iR r‖ := fun r => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) r
    rw [map_div₀, map_div₀, hi, hi, hj, hj, norm_div, norm_div, huv, huv]
  let T := iR.fieldRange
  let e := iR.rangeRestrictFieldEquiv
  let φT : T →+* G'.CC := jR.comp e.symm.toRingHom
  have hφT : ∀ t : T, ‖φT t‖ = ‖(t : G.CC)‖ := fun t => by
    change ‖jR (e.symm t)‖ = _
    rw [hn]; congr 1; exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply iR t
  have hmT : ∀ a, u a ∈ T := fun a => ⟨algebraMap _ R a, hi a⟩
  have hT : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤ T.topologicalClosure := by
    rw [Subfield.closure_le]
    rintro _ (hc | ⟨k, rfl⟩)
    · obtain ⟨c, rfl⟩ := (G.memIffMemRangeEmbedding _).1 hc
      obtain ⟨a, ha⟩ := hio c
      exact T.le_topologicalClosure (ha ▸ hmT a)
    · obtain ⟨a, ha⟩ := hθ k
      exact T.le_topologicalClosure (ha ▸ hmT a)
  have hFF : G.FF ≤ T.topologicalClosure := by
    change (G.FF : Set G.CC) ⊆ (T.topologicalClosure : Set G.CC)
    rw [G.FF_eq]; exact closure_minimal hT T.isClosed_topologicalClosure
  have hd : closure {s : G.CC | isAlgebraicOverSubfield T.topologicalClosure s} = Set.univ :=
    Set.eq_univ_of_univ_subset (G.dense ▸ closure_mono fun s hs => GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono hFF hs)
  obtain ⟨ψ, hψ, hψT⟩ := exists_isometric_extension_closure T T.topologicalClosure rfl φT hφT
  obtain ⟨φ, hφ, hφψ⟩ := exists_isometric_extension_algebraic (p := p) T.topologicalClosure ψ G.norm_p
    T.isClosed_topologicalClosure hd hψ
  refine ⟨φ, hφ, fun a => ?_⟩
  have hmF : u a ∈ T.topologicalClosure := T.le_topologicalClosure (hmT a)
  have h1 : φ (u a) = ψ ⟨_, hmF⟩ := hφψ ⟨_, hmF⟩
  have h2 : ψ ⟨_, hmF⟩ = φT ⟨_, hmT a⟩ := hψT ⟨_, hmT a⟩ hmF
  have he : (⟨_, hmT a⟩ : T) = e (algebraMap _ R a) := Subtype.ext (hi a).symm
  rw [h1, h2, he]
  change jR (e.symm (e _)) = _
  rw [RingEquiv.symm_apply_apply, hj]

end AbsoluteGrothendieck.W71.GaussFamilies
