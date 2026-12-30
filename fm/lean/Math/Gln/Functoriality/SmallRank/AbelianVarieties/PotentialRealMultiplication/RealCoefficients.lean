import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.OrdinaryPieces
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualSystem
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open AbelianSurfaceModularity AbelianSurfaceModularity.BetaCaseModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.RealCoefficientsOfPiece
variable {M : Fld} {l : ℕ} [Fact l.Prime] {S : Sys}

theorem real_of {b : ℤ} (b0 : 0 < b) {z : ℂ} (h : z ^ 2 = b) : (starRingEnd ℂ) z = z := by
  refine Complex.conj_eq_iff_im.2 ?_
  have e1 := congrArg Complex.im h
  have e2 := congrArg Complex.re h
  simp only [sq, Complex.mul_im, Complex.mul_re, Complex.intCast_im, Complex.intCast_re] at e1 e2
  by_contra y0
  have x0 : z.re = 0 := by
    have : z.im * (2 * z.re) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · exact absurd e y0
    · linarith
  have b1 : (0 : ℝ) < b := by exact_mod_cast b0
  rw [x0] at e2
  nlinarith [mul_self_nonneg z.im]

theorem conj_z {z : ℂ} {q : ℕ} (h : ‖z‖ = √(q : ℝ)) : z * (starRingEnd ℂ) z = q := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, Real.sq_sqrt (by positivity)]
  simp

theorem ad_c (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (b0 : 0 < b) (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (hδ : δ ^ 2 = b) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P)
    (σ : M →+* ℂ) : σ (aP S t F δ P) * (σ (dP S t F δ P) - normOfPlaceUnder F P) = 0 := by
  obtain ⟨z₁, z₂, -, -, n₁, n₂, e₁, e₂⟩ := pts hP h q fk hf hδ hm ho σ
  have r : (starRingEnd ℂ) (σ δ) = σ δ := real_of b0 (by rw [← map_pow, hδ, map_intCast])
  have ra : (starRingEnd ℂ) (σ (aP S t F δ P)) = σ (aP S t F δ P) := by
    simp only [aP, aw, map_div₀, map_add, map_intCast, map_ofNat, r]
  have c₁ := conj_z n₁
  have c₂ := conj_z n₂
  rw [e₁, map_add] at ra
  rw [e₂, e₁]
  linear_combination (-(z₁ * z₂)) * ra + z₂ * c₁ + z₁ * c₂

theorem ad (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (b0 : 0 < b) (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (hδ : δ ^ 2 = b) {P : Ideal Zb} (hm : P.IsMaximal) (ho : Off S.B P) :
    aP S t F δ P * (dP S t F δ P - normOfPlaceUnder F P) = 0 := by
  let σ : M →+* ℂ := ((IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ) : Qb →+* ℂ).comp (algebraMap M Qb)
  have := ad_c hP h b0 q fk hf hδ hm ho σ
  refine σ.injective ?_
  simpa using this

theorem coefficients_q (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (b0 : 0 < b) (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) (fM : FiniteDimensional ℚ M) {δ : M} (hδ : δ ^ 2 = b) :
    IsIntegralPureCoefficients F M (aP S t F δ) (fun P => normOfPlaceUnder F P) S.B := by
  obtain ⟨-, I, -⟩ := cf hP h q fk hf fM hδ
  refine ⟨fM, fun P => ⟨(I P).1, by simpa using isIntegral_algebraMap (R := ℤ) (A := M) (x := ((normOfPlaceUnder F P : ℕ) : ℤ))⟩, fun P hm ho σ α ha => ?_⟩
  obtain ⟨z₁, z₂, -, -, n₁, n₂, e₁, e₂⟩ := pts hP h q fk hf hδ hm ho σ
  have A := ad_c hP h b0 q fk hf hδ hm ho σ
  simp only [map_natCast] at ha
  rcases mul_eq_zero.1 A with e | e
  · rw [e] at ha
    have e3 : α ^ 2 = -(normOfPlaceUnder F P : ℂ) := by linear_combination ha
    have e4 : ‖α‖ ^ 2 = (normOfPlaceUnder F P : ℝ) := by
      rw [← norm_pow, e3, norm_neg]; simp
    rw [← e4, Real.sqrt_sq (norm_nonneg _)]
  · rw [e₁] at ha
    have e3 : σ (dP S t F δ P) = normOfPlaceUnder F P := by linear_combination e
    rw [e₂] at e3
    have : (α - z₁) * (α - z₂) = 0 := by linear_combination ha + e3
    rcases mul_eq_zero.1 this with e | e
    · rw [sub_eq_zero.1 e, n₁]
    · rw [sub_eq_zero.1 e, n₂]

theorem trace_det_piece_at_frobenius (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (lam : M →+* ℚ_[l]) {β : ℤ_[l]} (hl : lam δ = β) (hβ : β ^ 2 = b)
    {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') {P : Ideal Zb} (hm : P.IsMaximal)
    (ho : Off S.B P) (hp : (l : Zb) ∉ P) {φ : G} (f : IsFrob F P φ) :
    (((s φ).val.trace : ℤ_[l]) : ℚ_[l]) = lam (aP S t F δ P) ∧ (((s φ).val.det : ℤ_[l]) : ℚ_[l]) = lam (dP S t F δ P) := by
  obtain ⟨R, T, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  have b0 : zq l β ≠ 0 := fun z => q.1 (by
    have : (zq l β) ^ 2 = b := by rw [← map_pow, hβ, map_intCast]
    rw [z] at this
    exact_mod_cast (by simpa using this.symm : (b : Ql l) = 0))
  rcases wt_spec h t fk P with ⟨-, -, hw⟩ | ⟨n, -⟩
  swap
  · exact absurd ⟨hm, ho⟩ n
  obtain ⟨p1, p2⟩ := piece h.toOk hw f hp ((algebraMap ℚ_[l] (Ql l)).comp lam) (β := zq l β)
    (by show algebraMap _ _ (lam δ) = _; rw [hl]; rfl) b0 R.hom (fun g hg => (T g hg).2)
  refine ⟨(algebraMap ℚ_[l] (Ql l)).injective ?_, (algebraMap ℚ_[l] (Ql l)).injective ?_⟩
  · exact (tr_map (zq l) _).symm.trans p1
  · exact ((RingHom.map_det _ _).trans p2)

theorem trace_mul_det_sub_cyclotomic_eq_zero (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (b0 : 0 < b) (q : S.IsTraceZeroSquareRoot t b) {F : Fld} (fk : FiniteDimensional ℚ F)
    (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (hδ : δ ^ 2 = b) (lam : M →+* ℚ_[l]) {β : ℤ_[l]} (hl : lam δ = β)
    (hβ : β ^ 2 = b) {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') :
    ∀ g ∈ Gal F, (s g).val.trace * ((s g).val.det - ez l g) = 0 := fun g hg => by
  obtain ⟨R, -, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  have c : Continuous fun g : Gal F => (s (g⁻¹ : Gal F)).val :=
    (cont_of R.cont).domRestrict.comp continuous_inv
  have hZ : IsClosed {g : Gal F | (s (g⁻¹ : Gal F)).val.trace * ((s (g⁻¹ : Gal F)).val.det - ez l (g⁻¹ : Gal F)) = 0} :=
    isClosed_eq (c.matrix_trace.mul (c.matrix_det.sub
      (EllipticTateModule.InertiaCyclotomicReciprocity.continuous_ez.comp (continuous_subtype_val.comp continuous_inv)))) continuous_const
  have all := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := F) (insert l (S.B.filter Nat.Prime))
    (by simp +contextual [(Fact.out : l.Prime)]) hZ fun P hm off φ hφ => by
      have ho : Off S.B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      simp only [Set.mem_ofPred_eq, inv_inv]
      rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob fk hm lP hφ]
      obtain ⟨p1, p2⟩ := trace_det_piece_at_frobenius hP h q fk hf lam hl hβ ps ps' hm ho lP hφ
      have a := congrArg lam (ad hP h b0 q fk hf hδ hm ho)
      rw [map_mul, map_sub, ← p1, ← p2, map_zero, map_natCast] at a
      refine Subtype.ext ?_
      simpa using a
  simpa using all (⟨g, hg⟩ : Gal F)⁻¹

end ModularityOverCMFields.RealCoefficientsOfPiece
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open AbelianSurfaceModularity AbelianSurfaceModularity.BetaCaseModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.RealCoefficientsOfPiece
variable {l : ℕ} [Fact l.Prime]

theorem ezm (a b : G) : ez l (a * b) = ez l a * ez l b := map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

theorem hom_one {A : Type} [CommRing A] {n : ℕ} {H : Subgroup G} {s : Rep n A} (hs : IsHom H s) : s 1 = 1 := by
  have := hs 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem potentiallyAbelian_or_det_eq_cyclotomic (hA : T.PotentiallyAbelianCriterion) {F : Fld} (fk : FiniteDimensional ℚ F) {s : Rep 2 ℤ_[l]} (R : IsContinuousFinitelyRamified F (up s))
    (T : ∀ g ∈ Gal F, (s g).val.trace * ((s g).val.det - ez l g) = 0) :
    PAb F (up s) ∨ ∀ g ∈ Gal F, (s g).val.det = ez l g := by
  by_cases all : ∀ g ∈ Gal F, (s g).val.det = ez l g
  · exact .inr all
  left
  push Not at all
  obtain ⟨g₀, m₀, n₀⟩ := all
  have hs := hom_of R.hom
  have s1 := hom_one hs
  have dm : ∀ g ∈ Gal F, ∀ h ∈ Gal F, (s (g * h)).val.det = (s g).val.det * (s h).val.det := fun g hg h hh => by
    rw [hs g hg h hh, Units.val_mul, Matrix.det_mul]
  have em : ∀ g h : G, ((ez l (g * h) : ℤ_[l]ˣ) : ℤ_[l]) = ez l g * ez l h := fun g h => by rw [ezm, Units.val_mul]
  have tr0 : ∀ g ∈ Gal F, (s g).val.det ≠ ez l g → (s g).val.trace = 0 := fun g hg n =>
    (mul_eq_zero.1 (T g hg)).resolve_right (sub_ne_zero.2 n)
  have dne : ∀ g, (s g).val.det ≠ 0 := fun g => ((Matrix.isUnit_iff_isUnit_det _).1 (s g).isUnit).ne_zero
  have pm : ∀ g ∈ Gal F, (s g).val.det ≠ ez l g → (s g).val.det = -ez l g := fun g hg e => by
    have t0 := tr0 g hg e
    have u : (s (g * g)).val = (s g).val * (s g).val := by rw [hs g hg g hg, Units.val_mul]
    have d2 := two_mul_det_eq_trace_sq_sub_trace_mul_self (s g).val
    have t2 := T (g * g) (mul_mem hg hg)
    rw [dm g hg g hg, em, u] at t2
    have n2 : ((s g).val * (s g).val).trace ≠ 0 := fun z => by
      rw [z, t0] at d2
      exact dne g (by simpa using d2)
    have e2 := (mul_eq_zero.1 t2).resolve_left n2
    have : ((s g).val.det - ez l g) * ((s g).val.det + ez l g) = 0 := by linear_combination e2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 e))
  let H : Subgroup G :=
    { carrier := {g | g ∈ Gal F ∧ (s g).val.det = ez l g}
      one_mem' := ⟨one_mem _, by
        show (s 1).val.det = ((ez l 1 : ℤ_[l]ˣ) : ℤ_[l])
        have : ez l (1 : G) = 1 := map_one (cyclotomicCharacter Qb l)
        rw [s1, this]; simp⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        show (s (a * b)).val.det = _
        rw [dm a ha.1 b hb.1, em, ha.2, hb.2]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have e1 := dm a ha.1 a⁻¹ (inv_mem ha.1)
        have e2 := em a a⁻¹
        have o : ((ez l (1 : G) : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by
          have : ez l (1 : G) = 1 := map_one (cyclotomicCharacter Qb l)
          rw [this]; rfl
        rw [mul_inv_cancel, s1] at e1
        rw [mul_inv_cancel, o] at e2
        simp only [Units.val_one, Matrix.det_one] at e1
        rw [ha.2] at e1
        exact mul_left_cancel₀ (ez l a).ne_zero (e1.symm.trans e2)⟩ }
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal F ∧ (s g).val.det = ez l g := fun g => Iff.rfl
  have cs : Continuous fun x : Gal F => (s x).val := (cont_of R.cont).domRestrict
  have ce : Continuous fun x : Gal F => ((ez l x : ℤ_[l]ˣ) : ℤ_[l]) := EllipticTateModule.InertiaCyclotomicReciprocity.continuous_ez.comp continuous_subtype_val
  have hZ : IsClosed {x : Gal F | (s x).val.det = -(ez l x : ℤ_[l])} := isClosed_eq cs.matrix_det ce.neg
  have hC : {x : Gal F | (s x).val.det = -(ez l x : ℤ_[l])} = {x : Gal F | (s x).val.det = ez l x}ᶜ := by
    ext x
    refine ⟨fun a b => ?_, fun a => pm x x.2 a⟩
    have a' : (s x).val.det = -(ez l x : ℤ_[l]) := a
    have b' : (s x).val.det = (ez l x : ℤ_[l]) := b
    have : (2 : ℤ_[l]) * ez l x = 0 := by linear_combination a' - b'
    exact (ez l (x : G)).ne_zero ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  have hO : IsOpen {x : Gal F | (s x).val.det = ez l x} := by
    rw [← isClosed_compl_iff, ← hC]; exact hZ
  have hH : IsOpen (H : Set G) := by
    have := (isOpen_Gal F).isOpenMap_subtype_val _ hO
    convert this using 1
    ext g
    exact ⟨fun a => ⟨⟨g, a.1⟩, a.2, rfl⟩, fun ⟨x, a, e⟩ => e ▸ ⟨x.2, a⟩⟩
  let K : Fld := IntermediateField.fixedField H
  have e : Gal K = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have fK : FiniteDimensional ℚ K := (InfiniteGalois.isOpen_iff_finite K).1 (by
    have : IsOpen (Gal K : Set G) := e ▸ hH
    exact this)
  have qd : IsQuadraticExtensionFld F K := ⟨fun a ha => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 hg.1 a ha, fK,
    fun g hg h hh ng nh => by
      rw [e] at ng nh ⊢
      have a := pm g hg fun z => ng ⟨hg, z⟩
      have b := pm h hh fun z => nh ⟨hh, z⟩
      refine ⟨mul_mem hg hh, ?_⟩
      rw [dm g hg h hh, em, a, b]
      ring, g₀, m₀, fun z => n₀ (by rw [e] at z; exact z.2)⟩
  obtain ⟨B₁, hB₁⟩ := R.fin
  refine (hA l 2 F (up s) R fk).2 rfl F K (insert l B₁) le_rfl qd fun P hm ho nl φ f => ?_
  have lP : (l : Zb) ∉ P := ho l (Finset.mem_insert_self _ _) Fact.out
  by_cases m : φ ∈ H
  · exfalso
    refine nl fun g hg => ?_
    obtain ⟨m', i, y, hi, hy, rfl⟩ := (EllipticTateModule.InertiaCyclotomicReciprocity.decomposition_eq_frobenius_pow_mul_inertia_mul_gal F K P φ fk fK hm f).2 g hg
    have u := hB₁ P hm (fun p hp => ho p (Finset.mem_insert_of_mem hp)) i hi
    have iH : i ∈ H := ⟨hi.2, by
      rw [TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one hm lP hi.1]
      refine padicIntCast_algClosure_injective ?_
      have : (up s i).val.det = 1 := by rw [u]; simp
      exact ((RingHom.map_det _ _).trans this).trans (by simp)⟩
    rw [e] at hy ⊢
    exact mul_mem (mul_mem (pow_mem m _) iH) hy
  · have := tr0 φ f.1 fun z => m ⟨f.1, z⟩
    exact (tr_map (zq l) _).trans (by rw [this, map_zero])

end ModularityOverCMFields.RealCoefficientsOfPiece
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open AbelianSurfaceModularity AbelianSurfaceModularity.BetaCaseModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.RealCoefficientsOfPiece
variable {l : ℕ} [Fact l.Prime] {S : Sys}

theorem v_conj (h : S.SystemConsequences) {t : S.E} {c : G} (hct : S.a c t = -t) (g : G) :
    (S.ρ l (c * g * c⁻¹)).val.trace = (S.ρ l g).val.trace ∧
    (S.τ l t * (S.ρ l (c * g * c⁻¹)).val).trace = -(S.τ l t * (S.ρ l g).val).trace := by
  have hh := h.hom l
  have s1 := hom_one hh
  have e0 : (S.ρ l (c * g * c⁻¹)).val = (S.ρ l c).val * (S.ρ l g).val * (S.ρ l c⁻¹).val := by
    rw [hh _ trivial _ trivial, hh _ trivial _ trivial, Units.val_mul, Units.val_mul]
  have e1 : (S.ρ l c⁻¹).val * (S.ρ l c).val = 1 := by
    rw [← Units.val_mul, ← hh _ trivial _ trivial, inv_mul_cancel, s1, Units.val_one]
  have e2 : S.τ l t * (S.ρ l c).val = -((S.ρ l c).val * S.τ l t) := by
    have := h.eqv l c t
    rw [hct, map_neg, Matrix.neg_mul] at this
    rw [← this, neg_neg]
  rw [e0]
  generalize (S.ρ l c).val = C at *
  generalize (S.ρ l c⁻¹).val = D at *
  generalize (S.ρ l g).val = A at *
  generalize S.τ l t = X at *
  constructor
  · rw [Matrix.trace_mul_cycle, e1, one_mul]
  · have : X * (C * A * D) = -(C * (X * A) * D) := by
      rw [← mul_assoc, ← mul_assoc, e2]
      simp [mul_assoc]
    rw [this, Matrix.trace_neg, Matrix.trace_mul_cycle, e1, one_mul]

theorem trace_piece_eq_trace_conj (hP : T.EndomorphismActionPieces) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} {c : G} (hct : S.a c t = -t)
    (hf : ∀ g ∈ Gal F, S.a g t = t) (nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F) {β : ℤ_[l]} (hβ : β ^ 2 = b)
    {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') {g : G} (hg : g ∈ Gal F) :
    (up s' g).val.trace = (up s (c * g * c⁻¹)).val.trace := by
  have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
  have ps'' : S.IsEigenlatticeAction (Gal F) t (- -β) s := by rwa [neg_neg]
  obtain ⟨-, T₁, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  obtain ⟨-, T₂, -⟩ := pieces_trace_and_induced hP h q hf hβ' ps' ps''
  have b0 : zq l β ≠ 0 := fun z => q.1 (by
    have : (zq l β) ^ 2 = b := by rw [← map_pow, hβ, map_intCast]
    rw [z] at this
    exact_mod_cast (by simpa using this.symm : (b : Ql l) = 0))
  have a := (T₁ _ (nc g hg)).2
  have a' := (T₂ g hg).2
  obtain ⟨v1, v2⟩ := v_conj (l := l) h hct g
  rw [up_tr, up_mul_tr, v1, v2, map_neg, ← up_tr, ← up_mul_tr] at a
  rw [map_neg] at a'
  have : (2 * zq l β) * (up s' g).val.trace = (2 * zq l β) * (up s (c * g * c⁻¹)).val.trace := by
    linear_combination -a - a'
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero b0) this

theorem charpoly_eq_charpoly_conj_of_trace_eq {F : Fld} {c : G} {r r' : Rep 2 (Ql l)} (hr : IsHom (Gal F) r) (hr' : IsHom (Gal F) r')
    (nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F)
    (tr : ∀ g ∈ Gal F, (r' g).val.trace = (r (c * g * c⁻¹)).val.trace) {g : G} (hg : g ∈ Gal F) :
    (r' g).val.charpoly = (r (c * g * c⁻¹)).val.charpoly := by
  have m := nc g hg
  have d1 := two_mul_det_eq_trace_sq_sub_trace_mul_self (r' g).val
  have d2 := two_mul_det_eq_trace_sq_sub_trace_mul_self (r (c * g * c⁻¹)).val
  have t2 := tr (g * g) (mul_mem hg hg)
  have e : c * (g * g) * c⁻¹ = (c * g * c⁻¹) * (c * g * c⁻¹) := by group
  rw [e, hr _ m _ m, hr' g hg g hg, Units.val_mul, Units.val_mul] at t2
  rw [t2, tr g hg] at d1
  have : (2 : Ql l) * (r' g).val.det = 2 * (r (c * g * c⁻¹)).val.det := d1.trans d2.symm
  have dd := mul_left_cancel₀ two_ne_zero this
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, dd, tr g hg]

theorem potentiallyAbelian_of_trace_eq_conj {F : Fld} {c : G} {r r' : Rep 2 (Ql l)} (hr : IsHom (Gal F) r) (hr' : IsHom (Gal F) r')
    (nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F)
    (tr : ∀ g ∈ Gal F, (r' g).val.trace = (r (c * g * c⁻¹)).val.trace) (pa : PAb F r) : PAb F r' := by
  obtain ⟨N, χ, le, fN, hχ, e⟩ := pa
  obtain ⟨X, fX, lX, nX, -⟩ := exists_normal' fN
  have cm : ∀ g ∈ Gal X, c * g * c⁻¹ ∈ Gal N := fun g hg => gm lX (nX c g hg)
  refine ⟨X, fun i g => χ i (c * g * c⁻¹), le.trans lX, fX, fun i => ⟨fun a ha b hb => ?_, ?_⟩, fun g hg => ?_⟩
  · have : c * (a * b) * c⁻¹ = (c * a * c⁻¹) * (c * b * c⁻¹) := by group
    show χ i (c * (a * b) * c⁻¹) = χ i (c * a * c⁻¹) * χ i (c * b * c⁻¹)
    rw [this]
    exact (hχ i).1 _ (cm a ha) _ (cm b hb)
  · exact (hχ i).2.comp (by fun_prop) cm
  · rw [charpoly_eq_charpoly_conj_of_trace_eq hr hr' nc tr (gm (le.trans lX) hg), e _ (cm g hg)]

end ModularityOverCMFields.RealCoefficientsOfPiece
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open AbelianSurfaceModularity AbelianSurfaceModularity.BetaCaseModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.RealCoefficientsOfPiece
variable {M : Fld} {l : ℕ} [Fact l.Prime] {S : Sys}

def IsOrdinarySqrtPiece (S : Sys) (t : S.E) (F : Fld) (b : ℤ) (l : ℕ) [Fact l.Prime] (s : Rep 2 ℤ_[l]) : Prop :=
  S.Ord l ∧ ∃ (β : ℤ_[l]) (s' : Rep 2 ℤ_[l]), β ^ 2 = b ∧ S.IsEigenlatticeAction (Gal F) t β s ∧ S.IsEigenlatticeAction (Gal F) t (-β) s'

theorem Mb_and_OD_of_Pz (hP : T.EndomorphismActionPieces) (hR : T.PiecesOrdinary) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld}
    (fk : FiniteDimensional ℚ F) (hf : ∀ g ∈ Gal F, S.a g t = t) {δ : M} (lam : M →+* ℚ_[l]) {β : ℤ_[l]}
    (hl : lam δ = β) (hβ : β ^ 2 = b) (so : S.Ord l) (sd : S.IsDistinguishedAt₂ l) (sp : SplC l F) {s s' : Rep 2 ℤ_[l]}
    (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s') (hd : ∀ g ∈ Gal F, (s g).val.det = ez l g) :
    TotallyRealModularity.LatticeSystemMember F M (aP S t F δ) S.B lam s ∧ IsOrdinaryDistinguished₂ F s := by
  obtain ⟨R, -, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  have od : IsOrdinaryDistinguished₂ F s := hR S l F t b β s s' h so sd q hβ fk sp hf ps ps' fun P hm hp g hg =>
    hd g (sp P hm hp (Ine_le_Dec P hg))
  refine ⟨⟨hom_of R.hom, cont_of R.cont, hd, fun P hm ho hp => ?_, fun P hm hp => ?_⟩, od⟩
  · have un : Unram F P s := fun g hg => by
      obtain ⟨j, ji, -, jh⟩ := ps
      have e := jh g hg.2
      rw [(h.frob l P hm ho hp).1 g ⟨hg.1, gb g⟩] at e
      refine Units.ext (inj_mul ji ?_).symm
      simpa using e
    exact ⟨un, fun φ f => (trace_det_piece_at_frobenius hP h q fk hf lam hl hβ ps ps' hm ho hp f).1⟩
  · obtain ⟨X, a, c, -⟩ := od P hm hp
    exact ⟨X, a, c⟩

theorem Md_of_PAb (hP : T.EndomorphismActionPieces) (hd : T.ORD) (hA : T.PotentiallyAbelianCase) (h : S.SystemConsequences) {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) {F : Fld} {c : G}
    (hct : S.a c t = -t) (hf : ∀ g ∈ Gal F, S.a g t = t) (nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F) (so : S.Ord l)
    {β : ℤ_[l]} (hβ : β ^ 2 = b) {s s' : Rep 2 ℤ_[l]} (ps : S.IsEigenlatticeAction (Gal F) t β s) (ps' : S.IsEigenlatticeAction (Gal F) t (-β) s')
    (ι : Ql l ≃+* ℂ) (pa : PAb F (up s)) : S.IsModularSystem := by
  obtain ⟨R, T, -⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
  have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
  have ps'' : S.IsEigenlatticeAction (Gal F) t (- -β) s := by rwa [neg_neg]
  obtain ⟨R', -, -⟩ := pieces_trace_and_induced hP h q hf hβ' ps' ps''
  have pa' := potentiallyAbelian_of_trace_eq_conj R.hom R'.hom nc (fun g hg => trace_piece_eq_trace_conj hP h q hct hf nc hβ ps ps' hg) pa
  exact ⟨l, _, ι, mod_of_ordinary_potentiallyAbelian hd hA h so ι (potentiallyAbelian_of_charpoly_eq_mul (fun g hg => (T g hg).1) pa pa')⟩

theorem t_ne {t : S.E} {b : ℤ} (q : S.IsTraceZeroSquareRoot t b) : t ≠ -t := fun e => by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e1 : S.τ 2 t = -S.τ 2 t := by
    rw [← map_neg, ← e]
  have e2 : S.τ 2 t = 0 := by
    ext i j
    have a : S.τ 2 t i j = -S.τ 2 t i j := congrFun (congrFun e1 i) j
    have : (2 : ℤ_[2]) * S.τ 2 t i j = 0 := by linear_combination a
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have e3 : S.τ 2 (t * t) = 0 := by rw [map_mul, e2, zero_mul]
  rw [q.2.1, map_intCast, ← Matrix.diagonal_intCast] at e3
  have a := congrFun (congrFun e3 0) 0
  rw [Matrix.diagonal_apply_eq] at a
  have a2 : ((b : ℤ) : ℤ_[2]) = 0 := a
  exact q.1 (by exact_mod_cast a2)

end ModularityOverCMFields.RealCoefficientsOfPiece
namespace ModularityOverCMFields.S
open ModularityOverCMFields.RealCoefficientsOfPiece

theorem deltaOf : DeltaSystemModularityReduction := by
  intro hG hP hs hd hA hR hC hS S h ⟨t, b, c, q, b0, hc, hct, hall⟩
  obtain ⟨⟨A0, A1, A2, A3⟩, -⟩ := hP S h
  have neg : ∀ g x, S.a g (-x) = - S.a g x := fun g x => by
    obtain ⟨f, hf⟩ := A0 g
    rw [hf, hf, map_neg]
  obtain ⟨F, fF, hF⟩ := A3 t
  have hn : ∀ g, g ∉ Gal F → S.a g t = -t := fun g hg => (hall g).resolve_left (mt (hF g).2 hg)
  have hf : ∀ g ∈ Gal F, S.a g t = t := fun g hg => (hF g).1 hg
  have cF : c ∉ Gal F := fun m => t_ne q ((hf c m).symm.trans hct)
  have two : ∀ g k, g ∉ Gal F → k ∉ Gal F → g * k ∈ Gal F := fun g k hg hk =>
    (hF _).2 (by rw [A2, hn k hk, neg, hn g hg, neg_neg])
  have qd : IsQuadraticExtensionFld ⊥ F := ⟨bot_le, fF, fun g _ k _ hg hk => two g k hg hk, c, gb c, cF⟩
  have D : IndexTwoCharacterInduction.I2 F c := ⟨cx2 hc, cF, two⟩
  have := PerfectRingCohomology.Z.nf F
  have cE : AbelianSurfaceModularity.IsCMSubfield₂ F := IndexTwoCharacterInduction.cmf qd D hc
  have cm : IsCMField F := ModularSumsAndInduction.isCMField_of_isCMSubfield cE
  have nc : ∀ g ∈ Gal F, c * g * c⁻¹ ∈ Gal F := fun g hg => EllipticTateModule.TeichmullerQuadraticTwisting.q_conj qd (gb c) cF hg
  have tb : TR ⊥ := TotallyRealModularity.SLTwoPerfect.tr_of inferInstance fun c _ => gb c
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ : Qb, δ ^ 2 = b := IsAlgClosed.exists_pow_nat_eq (b : Qb) (by norm_num)
  let M : Fld := IntermediateField.adjoin ℚ {δ₀}
  have fM : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ₀)
  let δ : M := ⟨δ₀, IntermediateField.mem_adjoin_simple_self ℚ δ₀⟩
  have hδ : δ ^ 2 = b := Subtype.ext (by simpa [δ] using hδ₀)
  have fN : FiniteDimensional ℚ ↥(M ⊔ F) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨c₀, hc₀⟩ := hs S (M ⊔ F) S.B h fN
  by_cases E : ∃ (l : ℕ) (_ : Fact l.Prime) (s s' : Rep 2 ℤ_[l]) (β : ℤ_[l]), β ^ 2 = b ∧ S.Ord l ∧
      S.IsEigenlatticeAction (Gal F) t β s ∧ S.IsEigenlatticeAction (Gal F) t (-β) s' ∧ PAb F (up s)
  · obtain ⟨l, _, s, s', β, hβ, so, ps, ps', pa⟩ := E
    obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
    exact Md_of_PAb hP hd hA h q hct hf nc so hβ ps ps' ι pa
  have H : ∀ b' : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]), b' < l ∧ SplC l F ∧
      Bdd S.B c₀ l ∧ TotallyRealModularity.LatticeSystemMember F M (aP S t F δ) S.B lam s ∧ IsOrdinaryDistinguished₂ F s ∧ IsOrdinarySqrtPiece S t F b l s := fun b' => by
    obtain ⟨l, lp, lb, sN, sB, so, sd⟩ := hc₀ b'
    have : Fact l.Prime := ⟨lp⟩
    have sF : SplC l F := spl le_sup_right sN
    have sM : SplC l M := spl le_sup_left sN
    obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam fM sM
    have e2 : (lam δ) ^ 2 = b := by rw [← map_pow, hδ, map_intCast]
    have n1 : ‖lam δ‖ ≤ 1 := by
      have : ‖lam δ‖ ^ 2 ≤ 1 := by
        rw [← norm_pow, e2]
        exact Padic.norm_int_le_one b
      nlinarith [norm_nonneg (lam δ)]
    let β : ℤ_[l] := ⟨lam δ, n1⟩
    have hl : lam δ = β := rfl
    have e3 : (β : ℚ_[l]) ^ 2 = b := e2
    have hβ : β ^ 2 = b := Subtype.ext (by push_cast; exact e3)
    have hβ' : (-β) ^ 2 = b := by rwa [neg_sq]
    obtain ⟨⟨s₁, p₁⟩, -⟩ := ((hP S h).2 l F t b q hf).2 β hβ
    obtain ⟨⟨s₂, p₂⟩, -⟩ := ((hP S h).2 l F t b q hf).2 (-β) hβ'
    obtain ⟨R, -, -⟩ := pieces_trace_and_induced hP h q hf hβ p₁ p₂
    rcases potentiallyAbelian_or_det_eq_cyclotomic hC fF R (trace_mul_det_sub_cyclotomic_eq_zero hP h b0 q fF hf hδ lam hl hβ p₁ p₂) with pa | dd
    · exact absurd ⟨l, _, s₁, s₂, β, hβ, so, p₁, p₂, pa⟩ E
    · obtain ⟨m, o⟩ := Mb_and_OD_of_Pz hP hR h q fF hf lam hl hβ so sd sF p₁ p₂ dd
      exact ⟨l, _, lam, s₁, lb, sF, sB, m, o, so, β, s₂, hβ, p₁, p₂⟩
  obtain ⟨l, _, s, ι, ⟨so, β, s', hβ, ps, ps'⟩, r⟩ :=
    hG F M (aP S t F δ) S.B c₀ (IsOrdinarySqrtPiece S t F b) (coefficients_q hP h b0 q fF hf fM hδ) H
  rcases r with pa | md
  · exact Md_of_PAb hP hd hA h q hct hf nc so hβ ps ps' ι pa
  · obtain ⟨R, -, I⟩ := pieces_trace_and_induced hP h q hf hβ ps ps'
    exact ⟨l, _, ι, (hS l 4 2 ι 1 ⊥ _ (up s)).2.2 F tb bot_le (.inr cE) (hd S l h).1.1 R (I qd hn) md⟩

end ModularityOverCMFields.S
end
end
