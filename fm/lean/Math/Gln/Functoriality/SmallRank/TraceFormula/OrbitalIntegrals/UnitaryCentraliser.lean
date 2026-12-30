import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.Properness
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CharacteristicPolynomial
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)

def g0 (b : 𝔅ˣ) : GL (Fin N) E :=
  ⟨q.α b.val, q.α (b⁻¹).val, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩

theorem e'_val (x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅) : (TwistedFrameProperness.e' q x) = q.x₀⁻¹ * q.e x * q.x₀ := rfl

theorem e'_rat (b : 𝔅ˣ) : TwistedFrameProperness.e' q (rat b) = gA (g0 q b) := Units.ext (TwistedFrameProperness.rat_e' q b)

theorem Fi_basePoint_apply (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : ConjugatedFrameEmbedding q q.x₀ g = TwistedFrameProperness.e' q g.1 := by rw [conjugatedFrameEmbedding_apply, e'_val]

theorem Fi_ratU_eq_gA (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : ConjugatedFrameEmbedding q q.x₀ (rationalUnitaryInclusion b) = gA (g0 q b.1) := by
  rw [Fi_basePoint_apply]; exact e'_rat q b.1

def FrameGramElement : SimpleTraceFormula.GF E N := star q.x₀ * q.x₀
theorem val_frameGramElement : (FrameGramElement q).val = q.D.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := q.nrm

theorem range_x (t : SimpleTraceFormula.GF E N) : t ∈ (ConjugatedFrameEmbedding q q.x₀).range ↔ star t * FrameGramElement q * t = FrameGramElement q := by
  constructor
  · rintro ⟨a, rfl⟩
    have hy : star (phi q a).1 * (phi q a).1 = 1 := (phi q a).2
    rw [conjugatedFrameEmbedding_apply, FrameGramElement, ← phi_val]
    simp only [star_mul, star_inv]
    calc _ = star q.x₀ * (star (phi q a).1 * (phi q a).1) * q.x₀ := by group
      _ = _ := by rw [hy, mul_one]
  · intro h
    have hy : q.x₀ * t * q.x₀⁻¹ ∈ FiniteAdelicUnitaryGroup₂ E N := by
      show star (q.x₀ * t * q.x₀⁻¹) * (q.x₀ * t * q.x₀⁻¹) = 1
      simp only [star_mul, star_inv]
      rw [FrameGramElement] at h
      calc _ = (star q.x₀)⁻¹ * (star t * (star q.x₀ * q.x₀) * t) * q.x₀⁻¹ := by group
        _ = 1 := by rw [h]; group
    refine ⟨(phi q).symm ⟨_, hy⟩, ?_⟩
    have : q.e ((phi q).symm ⟨_, hy⟩).1 = _ := congrArg Subtype.val ((phi q).apply_symm_apply ⟨_, hy⟩)
    rw [conjugatedFrameEmbedding_apply, this]; group

theorem star_aeval (g u D : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (h : star g * D = D * u) (p : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X]) :
    star (aeval g p) * D = D * aeval u (p.map (starRingEnd _)) := by
  have hs : SemiconjBy D u (star g) := h.symm
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, star_add, add_mul, mul_add, Polynomial.map_add, hp, hr]
  | monomial n a =>
    have e1 := (hs.pow_right n).eq
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, star_pow,
      Matrix.smul_mul, Matrix.mul_smul, e1]
    rfl

variable {q}
theorem poly_of (hN : 0 < N) {γ : 𝔅ˣ} (hr : IsRegularSemisimpleUnit (E := E) N γ) (he : A.EllI γ) {t : SimpleTraceFormula.GF E N}
    (ht : Commute t (gA (g0 q γ))) : ∃ p : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X], t.val = aeval (gA (g0 q γ)).val p := by
  obtain ⟨T⟩ := UnitaryBaseChange.UnitaryTorusNorm.exTorF A hN hr he
  set x : UnitaryBaseChange.FiniteAdelicUnits₃ E 𝔅 := (TwistedFrameProperness.e' q).symm t with hx
  have hxt : TwistedFrameProperness.e' q x = t := by simp [hx]
  have hc : Commute x (rat γ) := by
    show x * rat γ = rat γ * x
    apply (TwistedFrameProperness.e' q).injective
    rw [map_mul, map_mul, hxt, e'_rat]; exact ht.eq
  have hc' : Commute x.val ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] γ.val) := congrArg Units.val hc.eq
  obtain ⟨s, hs⟩ := T.j_range A hN hr x.val hc'
  have hz : x.val = T.AdelicTorusAlgHom (UnitaryBaseChange.UnitaryTorusNorm.Th.symm s) := by
    rw [← T.j_Th, RingEquiv.apply_symm_apply]; exact hs.symm
  have key : ∀ z, ∃ p : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X], UnitaryBaseChange.MatrixLatticeDatum.BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (T.AdelicTorusAlgHom z) = aeval (gA (g0 q γ)).val p := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨r, hr'⟩ := hb
      exact ⟨p + r, by rw [map_add, map_add, map_add, hp, hr']⟩
    | tmul a y =>
      have hy : y ∈ Algebra.adjoin E {T.g} := T.gen ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p₀, rfl⟩ := hy
      refine ⟨C a * p₀.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ?_⟩
      have e1 : T.AdelicTorusAlgHom (a ⊗ₜ[E] (aeval T.g p₀)) = a ⊗ₜ[E] (aeval γ.val p₀) := by
        rw [← T.hg, aeval_algHom_apply]; rfl
      let f : Matrix (Fin N) (Fin N) E →ₐ[E] Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (Algebra.ofId E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).mapMatrix
      have e2 : (q.α (aeval γ.val p₀)).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = aeval (gA (g0 q γ)).val p₀ := by
        have : (gA (g0 q γ)).val = f (q.α γ.val) := rfl
        rw [this, aeval_algHom_apply f]
        show _ = f _
        rw [show aeval (q.α γ.val) p₀ = q.α (aeval γ.val p₀) from aeval_algHom_apply q.α.toAlgHom _ _]
        rfl
      change UnitaryBaseChange.MatrixLatticeDatum.BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (T.AdelicTorusAlgHom (a ⊗ₜ[E] (aeval T.g p₀))) = _
      rw [e1, UnitaryBaseChange.MatrixLatticeDatum.Ph_tmul_eq_smul_map, e2, map_mul, aeval_C, aeval_map_algebraMap, Algebra.smul_def]
  obtain ⟨p, hp⟩ := key (UnitaryBaseChange.UnitaryTorusNorm.Th.symm s)
  refine ⟨p, ?_⟩
  rw [← hp, ← hz, ← hxt, e'_val, Units.val_mul, Units.val_mul, q.e_val]
  have a : (q.x₀⁻¹).val * q.x₀.val = 1 := by simp
  calc _ = ((q.x₀⁻¹).val * q.x₀.val) * UnitaryBaseChange.MatrixLatticeDatum.BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val * ((q.x₀⁻¹).val * q.x₀.val) := by
        simp only [mul_assoc]
    _ = _ := by rw [a, one_mul, mul_one]

variable (q)
variable (γ : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅)

theorem star_g : star (gA (g0 q γ.1)).val * (FrameGramElement q).val = (FrameGramElement q).val * (gA (g0 q γ.1)⁻¹).val := by
  have h := (range_x q _).1 ⟨_, Fi_ratU_eq_gA q γ⟩
  have h2 : star (gA (g0 q γ.1)) * FrameGramElement q = FrameGramElement q * gA (g0 q γ.1)⁻¹ := by
    have hi : gA (g0 q γ.1)⁻¹ = (gA (g0 q γ.1))⁻¹ := map_inv (Matrix.GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) _
    rw [hi]
    conv_rhs => rw [← h]
    group
  exact congrArg Units.val h2

theorem comm_aeval (g : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (p : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)[X]) : Commute (aeval g p) g := by
  show aeval g p * g = g * aeval g p
  have : aeval g (p * X) = aeval g (X * p) := by rw [mul_comm]
  simpa using this

theorem adelicNormOneTorus_frame_eq (hN : 0 < N) (hr : RE A γ.1) : AdelicNormOneTorus (g0 q γ.1) = (T1 (E := E) γ).map (ConjugatedFrameEmbedding q q.x₀) := by
  apply le_antisymm
  · rw [AdelicNormOneTorus, Subgroup.closure_le]
    rintro t ⟨p, h1, h2⟩
    refine (map_T1 q γ q.x₀ t).2 ⟨(range_x q t).2 (Units.ext ?_), ?_⟩
    · have e := star_aeval _ _ _ (star_g q γ) p
      rw [← h1] at e
      show star t.val * (FrameGramElement q).val * t.val = (FrameGramElement q).val
      rw [e, mul_assoc, h2, mul_one]
    · rw [Fi_ratU_eq_gA]
      refine Units.ext ?_
      show t.val * _ = _ * t.val
      rw [h1]; exact (comm_aeval _ p).eq
  · intro t ht
    obtain ⟨h1, h2⟩ := (map_T1 q γ q.x₀ t).1 ht
    rw [Fi_ratU_eq_gA] at h2
    obtain ⟨p, hp⟩ := poly_of (q := q) hN hr.1 hr.2 h2
    refine Subgroup.subset_closure ⟨p, hp, ?_⟩
    have e := star_aeval _ _ _ (star_g q γ) p
    rw [← hp] at e
    have h3 : star t.val * (FrameGramElement q).val * t.val = (FrameGramElement q).val := congrArg Units.val ((range_x q t).1 h1)
    rw [e, mul_assoc] at h3
    have h4 := congrArg ((FrameGramElement q)⁻¹.val * ·) h3
    simpa [← mul_assoc] using h4

theorem adelicNormOneTorusCompact_eq_map_conjugatedFrame (hN : 0 < N) (hr : RE A γ.1) : AdelicNormOneTorusCompact (g0 q γ.1) = (T0' q γ).map (ConjugatedFrameEmbedding q q.x₀) := by
  rw [map_T0, AdelicNormOneTorusCompact]
  congr 1
  ext t
  show t ∈ AdelicNormOneTorus (g0 q γ.1) ∧ _ ↔ _ ∧ HasIntegralCharpoly t
  rw [adelicNormOneTorus_frame_eq q γ hN hr, map_T1]
  rfl

theorem rationalTorus_eq_map_centralizer (S : SoftAt A) (hN : 0 < N) (hr : RE A γ.1) :
    Tq (g0 q γ.1) = ((Subgroup.centralizer {γ}).map (rationalUnitaryInclusion (E := E))).map (ConjugatedFrameEmbedding q q.x₀) := by
  have hinj : Function.Injective (rat (E := E) (𝔅 := 𝔅)) := S.2.2.2.2.2.2.1
  apply le_antisymm
  · rintro t ⟨h1, β, rfl⟩
    rw [SetLike.mem_coe, adelicNormOneTorus_frame_eq q γ hN hr] at h1
    obtain ⟨g, hg, e⟩ := h1
    let b : 𝔅ˣ := ⟨q.α.symm β.val, q.α.symm (β⁻¹).val, by rw [← map_mul]; simp, by rw [← map_mul]; simp⟩
    have hb : g0 q b = β := Units.ext (by simp [g0, b])
    have e2 : g.1 = rat b := by
      rw [Fi_basePoint_apply] at e
      apply (TwistedFrameProperness.e' q).injective
      rw [e, e'_rat, hb]
      rfl
    have hu : star b * b = 1 := by
      apply hinj
      rw [map_mul, map_one, UnitaryBaseChange.Ct.rat_star, ← e2]
      exact g.2
    have hcm : b * γ.1 = γ.1 * b := by
      apply hinj
      have := congrArg Subtype.val ((mem_T1 γ).1 hg).eq
      rw [map_mul, map_mul, ← e2]
      exact this
    refine ⟨rationalUnitaryInclusion ⟨b, hu⟩, ⟨⟨b, hu⟩, ?_, rfl⟩, ?_⟩
    · exact Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext hcm)
    · rw [Fi_ratU_eq_gA]
      show gA (g0 q b) = gA β
      rw [hb]
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨?_, g0 q b.1, (Fi_ratU_eq_gA q b).symm⟩
    rw [SetLike.mem_coe, adelicNormOneTorus_frame_eq q γ hN hr]
    refine ⟨_, (mem_T1 γ).2 ?_, rfl⟩
    have := Subgroup.mem_centralizer_singleton_iff.1 hb
    exact Commute.map (show Commute b γ from this) rationalUnitaryInclusion
end UnitaryTraceFormula.UnitaryOrbitalIntegral
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.UnitaryOrbitalIntegral
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)

theorem Ig_of_mem_Kf {k : SimpleTraceFormula.GF E N} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) : HasIntegralCharpoly k := fun w n => by
  have h : ∀ i j, ‖(cp w k).val i j‖ ≤ 1 := (SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 hk w)).1
  let o' : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers E) := fun i j => ⟨(cp w k).val i j, (SymplecticTransfer.mem_int_iff _).2 (h i j)⟩
  have e : (cp w k).val = o'.map (w.adicCompletionIntegers E).subtype := rfl
  rw [e, Matrix.charpoly_map, coeff_map]
  exact (SymplecticTransfer.mem_int_iff _).1 (o'.charpoly.coeff n).2

theorem isUnitCircleSeparable_minpoly (hN : 0 < N) {γ : 𝔅ˣ} (hr : RE A γ) : IsUnitCircleSeparable N (minpoly E γ.val) := by
  refine ⟨minpoly.monic (Algebra.IsIntegral.isIntegral _), hr.1.2, hr.1.1, fun φ z hz => ?_⟩
  obtain ⟨i, hi⟩ := A.bij.2 (InfinitePlace.mk φ)
  have hc := UnitaryBaseChange.UnitaryGeometricSide.charpoly_psi A hN i γ.val hr.1.2
  rcases InfinitePlace.mk_eq_iff.1 hi with e | e
  · refine hr.2 i z ?_
    rw [hc]; rw [← e] at hz; exact hz
  · have hz' : (((minpoly E γ.val).map (A.φ i)).map (starRingEnd ℂ)).IsRoot z := by
      rw [Polynomial.map_map]; rw [← e] at hz; exact hz
    have h2 : (A.ψ i γ.val).charpoly.IsRoot (starRingEnd ℂ z) := by
      rw [hc, IsRoot]
      have h3 := Polynomial.eval_map_apply (p := (minpoly E γ.val).map (A.φ i)) (starRingEnd ℂ) (starRingEnd ℂ z)
      rw [Complex.conj_conj, show eval z (((minpoly E γ.val).map (A.φ i)).map (starRingEnd ℂ)) = 0 from hz'] at h3
      simpa using h3.symm
    simpa using hr.2 i _ h2

theorem char_g0 {b : 𝔅ˣ} (hd : (minpoly E b.val).natDegree = N) : (g0 q b).val.charpoly = minpoly E b.val := by
  show (q.α b.val).charpoly = _
  rw [← minpoly.algEquiv_eq q.α b.val]
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (Matrix.charpoly_monic _) (Matrix.minpoly_dvd_charpoly _) ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, minpoly.algEquiv_eq, hd]

theorem char_conj (z t : SimpleTraceFormula.GF E N) : (z⁻¹ * t * z).val.charpoly = t.val.charpoly := by
  simpa [Matrix.coe_units_inv] using Matrix.charpoly_units_conj z⁻¹ t.val

variable (γ : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅)

theorem val_rationalUnitary (b : UnitaryBaseChange.UnitarySubgroupOfUnits 𝔅) : (rationalUnitaryInclusion (E := E) b).1 = rat b.1 := rfl

theorem char_c (hd : (minpoly E γ.1.val).natDegree = N) :
    (q.e (rat γ.1)).val.charpoly = (minpoly E γ.1.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  have e := Fi_ratU_eq_gA q γ
  rw [conjugatedFrameEmbedding_apply, val_rationalUnitary] at e
  rw [← char_conj q.x₀ (q.e (rat γ.1)), e]
  show ((g0 q γ.1).val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).charpoly = _
  rw [Matrix.charpoly_map, char_g0 q hd]

theorem hasPolynomial_minpoly_orbitPoint (hd : (minpoly E γ.1.val).natDegree = N) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : HasRationalCharpoly (minpoly E γ.1.val) (yx q γ x) := by
  have e : (yx q γ x).1 = (q.e x.1)⁻¹ * q.e (rat γ.1) * q.e x.1 := by
    rw [← Fi_ratU_eq_yx, conjugatedFrameEmbedding_apply]; rfl
  rw [HasRationalCharpoly, e, char_conj, char_c q γ hd]

theorem hU1 (u : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : u ∈ U1 q ↔ phi q u ∈ (AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).subgroupOf (FiniteAdelicUnitaryGroup₂ E N) := Iff.rfl

theorem hcj (x y : FiniteAdelicUnitaryGroup₂ E N) : (cjA E N).r x y ↔ ∃ k ∈ (AutomorphicRepresentationsGL.Loc.Kf E (Fin N)).subgroupOf (FiniteAdelicUnitaryGroup₂ E N), y = k * x * k⁻¹ := by
  constructor
  · rintro ⟨k, hk, e⟩; rw [closure_KA_eq_Kf] at hk; exact ⟨k, hk, e⟩
  · rintro ⟨k, hk, e⟩; exact ⟨k, by rw [closure_KA_eq_Kf]; exact hk, e⟩

theorem testFunction_eq_of_conj_rel (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {x y : FiniteAdelicUnitaryGroup₂ E N} (h : (cjA E N).r x y) : fG W τ x.1 = fG W τ y.1 := by
  obtain ⟨k, hk, rfl⟩ := (hcj x y).1 h
  exact (productTestFunction_conj_of_mem_maximalCompact W τ hk x.1).symm

theorem rel_char {x y : FiniteAdelicUnitaryGroup₂ E N} (h : (cjA E N).r x y) : x.1.val.charpoly = y.1.val.charpoly := by
  obtain ⟨k, hk, rfl⟩ := (hcj x y).1 h
  have := char_conj k.1⁻¹ x.1
  rw [inv_inv] at this
  exact this.symm

def hh (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (y : FiniteAdelicUnitaryGroup₂ E N) : ℂ := (1 : FiniteAdelicUnitaryGroup₂ E N → ℂ) y * adelicTorusIndex y * fG W τ y.1

theorem hh_eq_of_cjA_rel (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (x y : FiniteAdelicUnitaryGroup₂ E N) (h : (cjA E N).r x y) : hh W τ x = hh W τ y := by
  have a := testFunction_eq_of_conj_rel W τ h
  obtain ⟨k, hk, rfl⟩ := (hcj x y).1 h
  rw [hh, hh, a, adelicCentraliserIndex_conj hk]
  rfl

include q in
theorem comm_T (hN : 0 < N) (hr : RE A γ.1) : ∀ s ∈ (Subgroup.centralizer {rationalUnitaryInclusion (E := E) γ} : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)),
    ∀ t ∈ (Subgroup.centralizer {rationalUnitaryInclusion (E := E) γ} : Subgroup (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)), s * t = t * s := fun s hs t ht => by
  have a := ((map_T1 q γ q.x₀ _).1 ⟨s, hs, rfl⟩).2
  have b := ((map_T1 q γ q.x₀ _).1 ⟨t, ht, rfl⟩).2
  rw [Fi_ratU_eq_gA] at a b
  obtain ⟨p, hp⟩ := poly_of (q := q) hN hr.1 hr.2 a
  obtain ⟨r, hr'⟩ := poly_of (q := q) hN hr.1 hr.2 b
  apply Fi_injective q q.x₀
  rw [map_mul, map_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, hp, hr']
  exact ((Commute.all p r).map (aeval (gA (g0 q γ.1)).val)).eq

theorem T0_of (x t : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) (ht : t ∈ T1 (E := E) γ) (hu : x⁻¹ * t * x ∈ U1 q) : t ∈ T0' q γ := by
  refine Subgroup.subset_closure ⟨ht, ?_⟩
  have h := Ig_of_mem_Kf (mem_adelicMaximalCompact_iff₂.1 ((mem_U1 q).1 hu))
  have e : q.e (x⁻¹ * t * x).1 = (q.e x.1)⁻¹ * q.e t.1 * q.e x.1 := by simp [map_mul]
  rw [e] at h
  exact (Ig_conj_iff _ _).1 h

def UnitaryOrbitIntegrand (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) : ℂ := fG W τ (q.e (g⁻¹ * rationalUnitaryInclusion γ * g).1)

theorem unitaryOrbitIntegrand_mul_left (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (t : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) (ht : t ∈ T1 (E := E) γ) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) :
    UnitaryOrbitIntegrand q γ W τ (t * x) = UnitaryOrbitIntegrand q γ W τ x := by
  have c : t * rationalUnitaryInclusion γ = rationalUnitaryInclusion γ * t := ((mem_T1 γ).1 ht).eq
  have : (t * x)⁻¹ * rationalUnitaryInclusion (E := E) γ * (t * x) = x⁻¹ * rationalUnitaryInclusion γ * x := by
    calc _ = x⁻¹ * t⁻¹ * (rationalUnitaryInclusion γ * t) * x := by group
      _ = x⁻¹ * t⁻¹ * (t * rationalUnitaryInclusion γ) * x := by rw [c]
      _ = _ := by group
  rw [UnitaryOrbitIntegrand, UnitaryOrbitIntegrand, this]

theorem unitaryOrbitIntegrand_mul_right (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (u : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) (hu : u ∈ U1 q) (x : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) :
    UnitaryOrbitIntegrand q γ W τ (x * u) = UnitaryOrbitIntegrand q γ W τ x := by
  have hk : (q.e u.1)⁻¹ ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N) := inv_mem (mem_adelicMaximalCompact_iff₂.1 ((mem_U1 q).1 hu))
  have := productTestFunction_conj_of_mem_maximalCompact W τ hk (q.e (x⁻¹ * rationalUnitaryInclusion γ * x).1)
  rw [UnitaryOrbitIntegrand, UnitaryOrbitIntegrand, ← this]
  congr 1
  simp [map_mul, mul_assoc]
end UnitaryTraceFormula.UnitaryOrbitalIntegral
end
end
