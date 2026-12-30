import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.CocompactLattice
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SmoothExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.TrivialWeight
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.CocompactLatticeData
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
section cent
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
def trivialCentralDirections : CentralDirections S 0 where
  z := Fin.elim0
  orth i := i.elim0
  Z := Fin.elim0
  hZ j := j.elim0
  comm j := j.elim0
  l _ := 0
  l_mul _ _ := by simp
  l_smooth := smooth_const_lieGroup _
  l_K _ _ := rfl
  l_Y _ _ j := j.elim0
theorem eq_one_of_mem_trivialCentralDirections₂ {s : G} (hs : s ∈ (trivialCentralDirections S).CentralFlowSubgroup) : s = 1 := by
  have e : {x | ∃ (j : Fin 0) (t : ℝ), x = S.ex ((trivialCentralDirections S).Z j) t} = (∅ : Set G) := by
    ext x; simp
  unfold CentralDirections.CentralFlowSubgroup at hs
  rw [e, Subgroup.closure_empty] at hs
  exact Subgroup.mem_bot.1 hs
theorem latticeImage_discrete (g : Glob G Gf) : Disc (latticeImage g) := fun Q hQ =>
  ((g.disc (g.e.symm '' Q) (hQ.image g.e.symm.continuous)).image g.e).subset (by
    rintro x ⟨hx, γ, hγ, rfl⟩
    exact ⟨γ, ⟨⟨_, hx, g.e.toMulEquiv.symm_apply_apply γ⟩, hγ⟩, rfl⟩)
end cent
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem rat_inj : Function.Injective (unitaryRationalToAdelic E) := fun a b h => by
  have e : a.1.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = b.1.val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    congrArg (fun x : UUa E => x.1.val) h
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  exact (FaithfulSMul.algebraMap_injective E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (congrFun (congrFun e i) j)
theorem exists_rational_of_latticeImage (u : UnitaryTwoTwo E) (γ : latticeImage u.g) : ∃ b : UnitarySubgroupOfUnits u.𝔅, (∀ i, (γ.1.1 i).1 = u.A.gl i b.1) ∧ γ.1.2 = rationalUnitaryInclusion b := by
  obtain ⟨x, hx, e⟩ := γ.2
  obtain ⟨b, h1, h2⟩ := (u.set.mem x).1 hx
  have e' : u.g.e x = γ.1 := e
  rw [e'] at h1 h2
  exact ⟨b, h1, h2⟩
theorem exists_ratUU_eq_of_latticeImage (u : UnitaryTwoTwo E) (γ : latticeImage u.g) : ∃ y, unitaryRationalToAdelic E y = u.ef γ.1.2 := by
  obtain ⟨b, -, h⟩ := exists_rational_of_latticeImage u γ
  exact ⟨u.eq b, by rw [h, u.rat]⟩
def piL (u : UnitaryTwoTwo E) : latticeImage u.g →* UUq E :=
  MonoidHom.mk' (fun γ => (exists_ratUU_eq_of_latticeImage u γ).choose) fun a b => rat_inj (by
    rw [map_mul, (exists_ratUU_eq_of_latticeImage u a).choose_spec, (exists_ratUU_eq_of_latticeImage u b).choose_spec, (exists_ratUU_eq_of_latticeImage u (a * b)).choose_spec]
    exact map_mul u.ef _ _)
theorem ratUU_latticeProjection (u : UnitaryTwoTwo E) (γ : latticeImage u.g) : unitaryRationalToAdelic E (piL u γ) = u.ef γ.1.2 := (exists_ratUU_eq_of_latticeImage u γ).choose_spec
theorem quot22 (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (hO : OpenLev (u.lev L)) (hK : IsCompact (L.K : Set (UUa E))) :
    Quot (latticeImage u.g) (trivialCentralDirections u.S) (unitaryRationalToAdelic E) u.ef.toMulEquiv.toMonoidHom (piL u) L where
  ps := u.ef.surjective
  πs := fun y => by
    let b := u.eq.symm y
    have m : u.g.e.symm (UnitaryTraceFormula.AnisotropicLatticeDatum.gam u.A b) ∈ u.g.Γ := (u.set.mem _).2 ⟨b, fun i => by
      rw [ContinuousMulEquiv.apply_symm_apply]; rfl, by rw [ContinuousMulEquiv.apply_symm_apply]; rfl⟩
    refine ⟨⟨UnitaryTraceFormula.AnisotropicLatticeDatum.gam u.A b, _, m, ContinuousMulEquiv.apply_symm_apply _ _⟩, rat_inj ?_⟩
    rw [ratUU_latticeProjection]
    show u.ef (rationalUnitaryInclusion b) = _
    rw [u.rat]
    simp [b]
  cmp γ := ratUU_latticeProjection u γ
  kerLeCenter := fun x hx => by
    have : x = 1 := u.ef.injective ((show u.ef x = 1 from hx).trans (map_one _).symm)
    rw [this]; exact Subgroup.one_mem _
  ker γ h := by
    obtain ⟨b, h1, h2⟩ := exists_rational_of_latticeImage u γ
    have e2 : u.ef γ.1.2 = 1 := by rw [← ratUU_latticeProjection, h, map_one]
    have e3 : γ.1.2 = 1 := u.ef.injective (e2.trans (map_one _).symm)
    have e4 : b = 1 := by
      apply u.eq.injective
      apply rat_inj
      rw [← u.rat, ← h2, e2, map_one, map_one]
    refine ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, ?_, Subgroup.one_mem _⟩
    rw [mul_one]
    refine funext fun i => Subtype.ext ?_
    rw [h1, e4]
    simp
  opn := hO
  cpt := ⟨u.ef ⁻¹' L.K, u.ef.toHomeomorph.isCompact_preimage.2 hK, fun v hv => ⟨v, hv, rfl⟩⟩
  prop Q hQ := by
    refine (((latticeImage_discrete u.g _ (hQ.mul hQ.inv)).preimage (f := Subtype.val) Subtype.val_injective.injOn).image (piL u)).subset ?_
    rintro _ ⟨γ, rfl, q, hq, q', hq', s, hs, h1, h2⟩
    refine ⟨γ, ⟨?_, γ.2⟩, rfl⟩
    have e : (γ : _ × _) = q' * q⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      rw [eq_one_of_mem_trivialCentralDirections₂ _ hs, mul_one] at h1
      exact Prod.ext h1 (u.ef.injective h2)
    show (γ : _ × _) ∈ Q * Q⁻¹
    rw [e]
    exact Set.mul_mem_mul hq' (Set.inv_mem_inv.2 hq)
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
def wq0 (j : ℕ) (i : Fin 2 ⊕ Fin 2) : ℤ :=
  if ((2 : ℕ) : ℤ) - j < SymplecticTransfer.wtB 2 i then 1 else if SymplecticTransfer.wtB 2 i < j - ((2 : ℕ) : ℤ) then -1 else 0
def wc0 (c a : Fin 4) : ℤ := if a ≤ c then 1 else 0
set_option maxRecDepth 100000 in
theorem wt_a : ∀ c : Fin 4, c.val ≤ 1 → ∀ p q : Fin 2 ⊕ Fin 2, wq0 (c.val + 1) p ≤ wq0 (c.val + 1) q →
    wc0 c (ix4 p) ≤ wc0 c (ix4 q) := by decide
set_option maxRecDepth 100000 in
theorem wt_b : ∀ c : Fin 4, c.val ≤ 1 → ∀ p q : Fin 2 ⊕ Fin 2, wq0 (c.val + 1) p ≤ wq0 (c.val + 1) q →
    wc0 c (ix4 q.swap) ≤ wc0 c (ix4 p.swap) := by decide
section
variable {A : Type} [CommRing A]
theorem hyperbolicForm_mul_apply (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) (a b) : (UnitaryLift.EvenFormMatrix 2 A * M) a b = M a.swap b := by
  rcases a with a | a <;> simp [UnitaryLift.EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
theorem mul_hyperbolicForm_apply (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) (a b) : (M * UnitaryLift.EvenFormMatrix 2 A) a b = M a b.swap := by
  rcases b with b | b <;> simp [UnitaryLift.EvenFormMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
theorem adj_eq [StarRing A] {Y Yi : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A} (hY : Y * UnitaryLift.EvenFormMatrix 2 A * Yᴴ = UnitaryLift.EvenFormMatrix 2 A) (hi : Yi * Y = 1) (p q) :
    Y p q = star (Yi q.swap p.swap) := by
  have h1 : UnitaryLift.EvenFormMatrix 2 A * Yᴴ = Yi * UnitaryLift.EvenFormMatrix 2 A := by
    calc _ = Yi * (Y * UnitaryLift.EvenFormMatrix 2 A * Yᴴ) := by simp only [← Matrix.mul_assoc, hi, Matrix.one_mul]
      _ = _ := by rw [hY]
  have := congrFun (congrFun h1 q.swap) p
  rw [hyperbolicForm_mul_apply, mul_hyperbolicForm_apply, Sum.swap_swap, Matrix.conjTranspose_apply] at this
  rw [← this, star_star]
end
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem ent (v : Pl E) (y : UUa E) (a b) : AutomorphicRepresentationsGL.ev v (y.1.val a b) = (unitaryComponent v y).val (ix4 a) (ix4 b) := by
  show AutomorphicRepresentationsGL.ev v (y.1.val a b) = (y.1.val.map (AutomorphicRepresentationsGL.ev v)) (ix4.symm (ix4 a)) (ix4.symm (ix4 b))
  simp
theorem one_ent (v : Pl E) (p q : UnitaryLift.EvenUnitaryIndex 2) :
    AutomorphicRepresentationsGL.ev v ((1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) p q) = (1 : Matrix (Fin 4) (Fin 4) (Fv E v)) (ix4 p) (ix4 q) := by
  by_cases e : p = q
  · subst e; simp
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun h => e (ix4.injective h)), map_zero]
theorem rad_of (y : UUa E) {w : Pl E} {c : Fin 4} (hc : c.val ≤ 1) (hy : unitaryComponent w y ∈ MaximalUnipotentRadical w c)
    (ho : ∀ v, v ≠ w → v ≠ cP w → unitaryComponent v y = 1) (p q : UnitaryLift.EvenUnitaryIndex 2) (h : wq0 (c.val + 1) p ≤ wq0 (c.val + 1) q) :
    y.1.val p q = (1 : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) p q := by
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  rw [one_ent, ent]
  by_cases e : v = w
  · subst e
    exact SymplecticTransfer.mem_unipotentRadicalGL.1 hy _ _ (wt_a c hc p q h)
  by_cases e' : v = cP w
  · subst e'
    have hu : y.1.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := y.2
    have i1 : (y⁻¹).1.val * y.1.val = 1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
    have e3 : ∀ t : AutomorphicRepresentationsGL.FiniteAdeles₄ E, AutomorphicRepresentationsGL.ev (cP w) (star t) = UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev w t) := fun t => DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl t
    rw [← ent, adj_eq hu i1 p q, e3, ent, map_inv]
    have := SymplecticTransfer.mem_unipotentRadicalGL.1 (inv_mem hy) _ _ (wt_b c hc p q h)
    rw [show ((unitaryComponent w y)⁻¹).val (ix4 q.swap) (ix4 p.swap) = _ from this]
    by_cases e2 : p = q
    · subst e2; simp
    · have n1 : ix4 q.swap ≠ ix4 p.swap := fun h' => e2 (Sum.swap_leftInverse.injective (ix4.injective h')).symm
      rw [Matrix.one_apply_ne n1, Matrix.one_apply_ne (fun h' => e2 (ix4.injective h')), map_zero]
  · rw [ho v e e']; rfl
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem re_one (u : UnitaryTwoTwo E) (x : u.g.H) (h1 : (u.g.e x).1 = 1) (i) :
    (ArithmeticGroupCohomology.reindexGLFour (u.eH x).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) = 1 := by
  have e := u.inf x i
  rw [h1] at e
  have e' : (1 : Matrix (Fin 4) (Fin 4) ℂ) = u.c.val * (ArithmeticGroupCohomology.reindexGLFour (u.eH x).1).val.map (LocalHarmonicAnalysis.FlathNumberField.eC (u.pl i)) * (u.c⁻¹).val := e
  have e2 := congrArg (fun M => (u.c⁻¹).val * M * u.c.val) e'
  simpa [Matrix.mul_assoc, ← Units.val_mul] using e2.symm
theorem mem_rad (u : UnitaryTwoTwo E) (x : u.g.H) (h1 : (u.g.e x).1 = 1) {w : Pl E} {c : Fin 4} (hc : c.val ≤ 1)
    (hy : unitaryComponent w (u.ef (u.g.e x).2) ∈ MaximalUnipotentRadical w c) (ho : ∀ v, v ≠ w → v ≠ cP w → unitaryComponent v (u.ef (u.g.e x).2) = 1) :
    u.eH x ∈ UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ (c.val + 1)) := by
  refine UnitaryWhittaker.mem_unipotentRadical_iff.2 fun p q h => ?_
  have hf := u.fin x
  have e2 := rad_of _ hc hy ho p q h
  rw [hf] at e2
  refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) ?_
  · exact absurd v.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · have r := re_one u x h1 (u.pl.symm v)
    rw [Equiv.apply_symm_apply] at r
    have r2 := congrFun (congrFun r (ix4 p)) (ix4 q)
    have r3 : LocalHarmonicAnalysis.FlathNumberField.eC v (UnitaryLift.mat (u.eH x) p q) = (1 : Matrix (Fin 4) (Fin 4) ℂ) (ix4 p) (ix4 q) := by
      rw [← r2]
      show _ = LocalHarmonicAnalysis.FlathNumberField.eC v ((u.eH x).1.val (ix4.symm (ix4 p)) (ix4.symm (ix4 q)))
      simp [UnitaryLift.mat]
    refine r3.trans ?_
    by_cases e : p = q
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun h' => e (ix4.injective h'))]; rfl
  · refine e2.trans ?_
    by_cases e : p = q
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e]; rfl
theorem step_e {H G Gf : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group Gf] [TopologicalSpace Gf]
    (e : H ≃ₜ* G × Gf) {Y : H} {J : Gf} (eY : e Y = (1, J)) (a : H) : e (a * Y) = ((e a).1, (e a).2 * J) := by
  rw [map_mul, eY]
  exact Prod.ext (mul_one _) rfl
set_option maxHeartbeats 1000000 in
theorem cusp_lev (u : UnitaryTwoTwo E) (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) {w : Pl E} (hT : TypeAt L w) : CuspLev (u.lev L) u.g := by
  obtain ⟨j, hj, hx⟩ := hT
  intro f hf hΓ hL U hU ν E' hq gg
  have lcU : LocallyCompactSpace U := (u.g.closed U hU).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨U', ⟨j', h1, h2, rfl⟩, rfl⟩ := (u.rad U).1 hU
  have h2' : j' ≤ 2 := h2
  let c : Fin 4 := ⟨j' - 1, by omega⟩
  have hc : c.val ≤ 1 := by show j' - 1 ≤ 1; omega
  have hcj : c.val + 1 = j' := by show j' - 1 + 1 = j'; omega
  obtain ⟨x, h, hxN, hne⟩ := hx (unitaryComponent w (u.ef (u.g.e gg).2))⁻¹ c ⟨3, by show j' - 1 < 3; omega⟩
  rw [inv_inv] at hxN
  let J : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 := u.ef.symm (j x)
  have eJ : u.ef J = j x := u.ef.apply_symm_apply _
  let Y : u.g.H := u.g.e.symm (1, J)
  have eY : u.g.e Y = (1, J) := u.g.e.apply_symm_apply _
  let n : u.g.H := gg * Y * gg⁻¹
  have en : u.g.e n = u.g.e gg * (1, J) * (u.g.e gg)⁻¹ := by simp only [n, map_mul, map_inv, eY]
  have en1 : (u.g.e n).1 = 1 := by rw [en]; simp
  have en2 : u.ef (u.g.e n).2 = u.ef (u.g.e gg).2 * j x * (u.ef (u.g.e gg).2)⁻¹ := by
    rw [en]; simp [map_mul, map_inv, eJ]
  have hn : n ∈ (UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom := by
    have := mem_rad u n en1 (w := w) (c := c) hc (by
      rw [en2, map_mul, map_mul, map_inv, hj.self]; exact hxN) (fun v a b => by
      rw [en2, map_mul, map_mul, map_inv, hj.other x v a b]; simp)
    rwa [hcj] at this
  have hJ : J ∈ (u.lev L).K := by
    show u.ef J ∈ L.K
    rw [eJ]; exact h
  refine hq.integral_eq_zero (f := fun v => f (u.g.e (v.1 * gg))) (x := ⟨n, hn⟩)
    (c := ((u.lev L).χ ⟨J, hJ⟩ : ℂ)) (fun γ hγ v => ?_) ?_ (fun v => ?_)
  · have m : u.g.e γ.1 ∈ latticeImage u.g := ⟨γ.1, hγ, rfl⟩
    have := hΓ _ m (u.g.e (v.1 * gg))
    simpa only [Subgroup.coe_mul, mul_assoc, map_mul] using this
  · intro e1
    apply hne
    have e2 : (u.lev L).χ ⟨J, hJ⟩ = 1 := Units.ext e1
    have e3 : (⟨j x, h⟩ : L.K) = u.ef.toMulEquiv.toMonoidHom.subgroupComap L.K ⟨J, hJ⟩ := Subtype.ext eJ.symm
    rw [e3]
    exact e2
  · have e5 : v.1 * n * gg = v.1 * gg * Y := by simp only [n, mul_assoc, inv_mul_cancel, mul_one]
    exact (congrArg f ((congrArg u.g.e e5).trans (step_e u.g.e eY _))).trans (hL ⟨J, hJ⟩ (u.g.e (v.1 * gg)))
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
section cont
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem ent_c (y : UUa E) (w : Pl E) (a b : Fin 4) : (unitaryComponent (cP w) y).val a b =
    UnitaryLift.cL rfl (((unitaryComponent w y)⁻¹).val (ix4 (ix4.symm b).swap) (ix4 (ix4.symm a).swap)) := by
  have hu : y.1.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := y.2
  have i1 : (y⁻¹).1.val * y.1.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have e3 : ∀ t : AutomorphicRepresentationsGL.FiniteAdeles₄ E, AutomorphicRepresentationsGL.ev (cP w) (star t) = UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev w t) := fun t => DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl t
  have := ent (cP w) y (ix4.symm a) (ix4.symm b)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  rw [← this, adj_eq hu i1, e3, ent, map_inv]
theorem j_cont {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin 4) w →* UUa E} (hj : IsUnitaryLocalEmbedding w j) : Continuous j := by
  have cG : Continuous fun g : GLv (Fin 4) w => unitaryComponent (cP w) (j g) := by
    refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
    · show Continuous fun g => (unitaryComponent (cP w) (j g)).val a b
      simp only [ent_c, hj.self]
      exact (UnitaryLift.cL_cont rfl).comp (Units.continuous_coe_inv.matrix_elem _ _)
    · show Continuous fun g => (unitaryComponent (cP w) (j g))⁻¹.val a b
      simp only [← map_inv, ent_c, hj.self, inv_inv]
      exact (UnitaryLift.cL_cont rfl).comp (Units.continuous_val.matrix_elem _ _)
  have e : (fun g => rU (j g)) = fun g => (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g).2 * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL (cP w) (unitaryComponent (cP w) (j g))).2 := funext fun g => by
    refine AutomorphicRepresentationsGL.Loc.gl_ext fun v => ?_
    rw [localComponent_unitaryMatrix, map_mul]
    by_cases h1 : v = w
    · subst h1
      rw [hj.self, AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ hw.symm, mul_one]
    by_cases h2 : v = cP w
    · subst h2
      rw [AutomorphicRepresentationsGL.Loc.cp_jF_snd, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h1, one_mul]
    · rw [hj.other g v h1 h2, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h1, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h2, one_mul]
  refine isClosedEmbedding_rU.isInducing.continuous_iff.2 ?_
  show Continuous fun g => rU (j g)
  rw [e]
  exact (continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)).mul ((continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (cP w))).comp cG)
end cont
theorem isMulRightInvariant_of_map₃ {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y] (φ : X ≃ₜ* Y) (ν : Measure X)
    (h : (ν.map φ).IsMulRightInvariant) : ν.IsMulRightInvariant := ⟨fun g => by
  let m := φ.toHomeomorph.toMeasurableEquiv
  have e : (ν.map φ).map (· * φ g) = ν.map φ := Measure.IsMulRightInvariant.map_mul_right_eq_self (φ g)
  apply m.map_measurableEquiv_injective
  show Measure.map φ (ν.map (· * g)) = Measure.map φ ν
  have mφ : Measurable φ := m.measurable
  rw [Measure.map_map mφ (measurable_mul_const g)]
  have c : φ ∘ (· * g) = (· * φ g) ∘ φ := funext fun x => map_mul φ x g
  rw [c, ← Measure.map_map (measurable_mul_const _) mφ]
  exact e⟩
set_option maxRecDepth 100000 in
theorem parabolicWeight_one_swap : ∀ i : Fin 2 ⊕ Fin 2, wq0 1 i.swap = -wq0 1 i := by decide
set_option maxRecDepth 100000 in
theorem parabolicWeight_two_swap : ∀ i : Fin 2 ⊕ Fin 2, wq0 2 i.swap = -wq0 2 i := by decide
set_option maxRecDepth 100000 in
theorem parabolicWeight_one_mono : ∀ a b : Fin 2 ⊕ Fin 2, SymplecticTransfer.wtB 2 a ≤ SymplecticTransfer.wtB 2 b → wq0 1 a ≤ wq0 1 b := by decide
set_option maxRecDepth 100000 in
theorem parabolicWeight_two_mono : ∀ a b : Fin 2 ⊕ Fin 2, SymplecticTransfer.wtB 2 a ≤ SymplecticTransfer.wtB 2 b → wq0 2 a ≤ wq0 2 b := by decide
theorem parabolicWeight_swap₂ (j : ℕ) (h1 : j ≤ 2) (h2 : 1 ≤ j) : ∀ i : Fin 2 ⊕ Fin 2, wq0 j i.swap = -wq0 j i := by
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · exact parabolicWeight_one_swap
  · exact parabolicWeight_two_swap
theorem parabolicWeight_mono₂ (j : ℕ) (h1 : j ≤ 2) (h2 : 1 ≤ j) : ∀ a b : Fin 2 ⊕ Fin 2, SymplecticTransfer.wtB 2 a ≤ SymplecticTransfer.wtB 2 b → wq0 j a ≤ wq0 j b := by
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · exact parabolicWeight_one_mono
  · exact parabolicWeight_two_mono
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem symm_mem_comap_adelicUnitary₂ (u : UnitaryTwoTwo E) (R : Subgroup (AdelicUnitaryGroupTwoTwo E)) (y : R) : u.eH.symm y.1 ∈ R.comap u.eH.toMulEquiv.toMonoidHom := by
  show u.eH (u.eH.symm y.1) ∈ R
  rw [ContinuousMulEquiv.apply_symm_apply]; exact y.2
def comapSubgroupAdelicUnitaryEquiv (u : UnitaryTwoTwo E) (R : Subgroup (AdelicUnitaryGroupTwoTwo E)) : (R.comap u.eH.toMulEquiv.toMonoidHom) ≃ₜ* R :=
  { toFun := fun x => ⟨u.eH x.1, x.2⟩
    invFun := fun y => ⟨u.eH.symm y.1, symm_mem_comap_adelicUnitary₂ u R y⟩
    left_inv := fun x => Subtype.ext (u.eH.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (u.eH.apply_symm_apply _)
    map_mul' := fun x y => Subtype.ext (map_mul u.eH _ _)
    continuous_toFun := Continuous.subtype_mk (u.eH.continuous.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (u.eH.symm.continuous.comp continuous_subtype_val) _ }
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
theorem unitaryTwoTwoSupertrace_holds₂ : UnitaryTwoTwoSupertrace := by
  intro h1 hGeo hlef hOk hTM hLoc E _ _ bs u M i I h H
  obtain ⟨h0, hHL, hTRF, hSEP, hBOX, hHCT, hEU, hLocalTraceProperties, hIND, hPOS, hFR, hGPK, hGD, hMU, hCnt, hTr, hHp, hSys, hStrongMultiplicityOneSplit, hTwi, -, -⟩ := h1
  have hU : UnitaryLift.Unr E := bs.1.1
  have hcard : 0 < Fintype.card (AutomorphicRepresentationsGL.CP E) := by have := bs.2.2; omega
  have hne : Nonempty u.ι := by
    apply Fintype.card_pos_iff.1
    rw [u.dim]; omega
  refine ⟨sign_eq H hne, fun W τ hreg hcu => ?_⟩
  have hN : 0 < 4 := by norm_num
  have hSo := h0.2.2.2.2.1
  have SA : SoftAt u.A := hSo E u.𝔅 4 u.A hN
  have hS : SimpleTraceFormula.Soft E 4 := h0.2.2.2.1 E 4
  obtain ⟨-, -, lgH, lgF, -, lpF, -⟩ := id SA
  have := ConjSelfDualComponents.locallyCompactGroup_archLinear u.A
  obtain ⟨prp, fin⟩ := h0.2.2.2.2.2 h0.2.2.2.1 hSo E 4 u.𝔅 u.A u.q hN
  obtain ⟨u0, hu0, hur⟩ := hreg
  have hlcc := unitaryGroup_locallyCompact u.q hS SA W τ
  obtain ⟨V, hV, hKV, hgeo⟩ := (hGeo hlef hSo E u.𝔅 4 u.A hN prp fin _ u.ι u.κ Unit).2 u.g u.S (trivialCoefficients u.S) _ u.set
    (fun x => UnitaryTraceFormula.fG W τ (u.q.e x)) hlcc (fun b x hb => UnitaryTraceFormula.DefiniteSpectralSide.reg_of u.q b x u0 (hur _ (UnitaryTraceFormula.DefiniteSpectralSide.local_ne_zero_of_productTestFunction_ne_zero₂ hS hu0 hb)))
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := H.tr V hV hKV
  have pk := eulerPoincare_continuous_hasCompactSupport (trivialCoefficients u.S) hΦ (1 : u.A.ArchimedeanUnitaryProduct)⁻¹
  have key := (hid _ hlcc (((hOk h0 hTM hLoc E hU u).1 _ W τ pk.1 pk.2 hcu))).symm.trans (hgeo Φ hΦ hsupp)
  rw [key, ← trivialWeight_character u.A]
  have := u.g.hf
  rw [hCnt E 4 u.𝔅 u.A u.q hN hU u.emb.1 (wg0 u.A) u.g.μf inferInstance inferInstance W τ, trivialWeight_weight]
  obtain ⟨μ, hμ⟩ := hMU E hU
  have e13 := endoscopicTerm_eq_zero_of_regular_of_cuspidal (a := 1) (b := 3) h0 hEU hTRF hTr W hμ bs.1 (by norm_num) (by norm_num) 0 τ ⟨u0, hu0, hur⟩ hcu
  have e22 := endoscopicTerm_eq_zero_of_regular_of_cuspidal (a := 2) (b := 2) h0 hEU hTRF hTr W hμ bs.1 (by norm_num) (by norm_num) 0 τ ⟨u0, hu0, hur⟩ hcu
  have e31 := endoscopicTerm_eq_zero_of_regular_of_cuspidal (a := 3) (b := 1) h0 hEU hTRF hTr W hμ bs.1 (by norm_num) (by norm_num) 0 τ ⟨u0, hu0, hur⟩ hcu
  obtain ⟨s0, s4⟩ := (hTr E W).1 4 hU 0 τ
  rw [sum_range_five_eq_two_mul_six_pow u.A.p u.sig (fun a => UnitaryTraceFormula.EndoscopicKappaSum W a 0 τ) e13 e22 e31 _ s0 s4, Fintype.card_congr u.pl]
  ring
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ReindexWeightContinuity
theorem unipotent_mul_comm_four {E : Type} [Field E] [NumberField E] {w : Pl E} (c : Fin 4) (a b : MaximalUnipotentRadical w c) : a * b = b * a := by
  refine Subtype.ext (Units.ext ?_)
  exact UnitarySmoothExtensions.rad_comm (wt := fun a => if a ≤ c then 1 else 0) (fun x => by by_cases h : x ≤ c <;> simp [h])
    (SymplecticTransfer.mem_unipotentRadicalGL.1 a.2) (SymplecticTransfer.mem_unipotentRadicalGL.1 b.2)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
def jH (u : UnitaryTwoTwo E) {w : Pl E} (j : GLv (Fin 4) w →* UUa E) : GLv (Fin 4) w →* u.g.H where
  toFun t := u.g.e.symm (1, u.ef.symm (j t))
  map_one' := by apply u.g.e.injective; simp
  map_mul' a b := by apply u.g.e.injective; simp
theorem split_localEmbedding (u : UnitaryTwoTwo E) {w : Pl E} (j : GLv (Fin 4) w →* UUa E) (t) : u.g.e (jH u j t) = (1, u.ef.symm (j t)) :=
  u.g.e.apply_symm_apply _
theorem isClosedEmbedding_localEmbedding₂ (u : UnitaryTwoTwo E) {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin 4) w →* UUa E} (hj : IsUnitaryLocalEmbedding w j) :
    Topology.IsClosedEmbedding (jH u j) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun x => unitaryComponent w (u.ef (u.g.e x).2)) (fun t => ?_)
    ((cmp_cont w).comp (u.ef.continuous.comp (continuous_snd.comp u.g.e.continuous))) ?_
  · simp [split_localEmbedding, hj.self]
  · exact u.g.e.symm.continuous.comp (continuous_const.prodMk (u.ef.symm.continuous.comp (j_cont hw hj)))
theorem core (u : UnitaryTwoTwo E) (hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumH E 2)) {w : Pl E} (hw : cP w ≠ w) {j : GLv (Fin 4) w →* UUa E}
    (hj : IsUnitaryLocalEmbedding w j) {φ : u.g.H → ℂ} (hφ : Continuous φ)
    (hin : ∀ c : Fin 4, c.val ≤ 1 → ∀ ν : Measure (MaximalUnipotentRadical w c), ν.IsHaarMeasure → ∀ X Y, ∫ t, φ (X * jH u j t.1 * Y) ∂ν = 0) :
    CuspFn u.g.𝒩 φ := by
  intro U hU ν hν x y
  have Uc := u.g.closed U hU
  obtain ⟨U', ⟨j', h1, h2, rfl⟩, rfl⟩ := (u.rad U).1 hU
  have h2' : j' ≤ 2 := h2
  let c₀ : Fin 4 := ⟨j' - 1, by omega⟩
  have hc : c₀.val ≤ 1 := by show j' - 1 ≤ 1; omega
  have hcj : c₀.val + 1 = j' := by show j' - 1 + 1 = j'; omega
  have lU : LG ((UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom) := UnitarySmoothExtensions.locallyCompactGroup_of_isClosed _ Uc
  have lT : LG (MaximalUnipotentRadical w c₀) := by
    have : LG (GLv (Fin 4) w) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL w
    exact UnitarySmoothExtensions.locallyCompactGroup_of_isClosed _ (SymplecticTransfer.isClosed_unipotentRadicalGL _)
  have hR : ν.IsMulRightInvariant := isMulRightInvariant_of_map₃ (comapSubgroupAdelicUnitaryEquiv u _) ν
    ((hM.2.2.2.2 ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j') (parabolicWeight_swap₂ j' h2' h1) (parabolicWeight_mono₂ j' h2' h1)).2 _ ((comapSubgroupAdelicUnitaryEquiv u _).isHaarMeasure_map ν))
  have : IsTwoSidedHaarMeasure ν := LatticeDatumSpectrum.unimodularHaar_of_isMulRightInvariant ν
  let ν' : Measure (MaximalUnipotentRadical w c₀) := Measure.haar
  have : ν'.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (MaximalUnipotentRadical w c₀)).IsHaarMeasure
  have : IsTwoSidedHaarMeasure ν' := UnitarySmoothExtensions.unimodularHaar_of_comm (unipotent_mul_comm_four c₀) ν'
  let i : MaximalUnipotentRadical w c₀ →* ((UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom) :=
    ((jH u j).comp (MaximalUnipotentRadical w c₀).subtype).codRestrict _ fun t => by
      have m := mem_rad u (jH u j t.1) (by rw [split_localEmbedding]) (w := w) (c := c₀) hc (by simpa [split_localEmbedding, hj.self] using t.2)
        (fun v a b => by simpa [split_localEmbedding] using hj.other t.1 v a b)
      rwa [hcj] at m
  have hi : Topology.IsClosedEmbedding i := by
    have e : Topology.IsClosedEmbedding (Subtype.val ∘ i) :=
      (isClosedEmbedding_localEmbedding₂ u hw hj).comp (SymplecticTransfer.isClosed_unipotentRadicalGL _).isClosedEmbedding_subtypeVal
    exact (Topology.IsClosedEmbedding.of_comp_iff Uc.isClosedEmbedding_subtypeVal).1 e
  obtain ⟨-, -, -, -, h5, -⟩ := SimpleTraceFormula.qm' _ _ ν' ν i hi
  let f : _ → ℂ := fun v : ((UnitaryLift.unitaryUnipotentRadical (UnitaryLift.EvenFormMatrix 2 (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ((UnitaryWhittaker.unitaryDatumH E 2).maximalParabolicCocharacter₂ j')).comap u.eH.toMulEquiv.toMonoidHom) => φ (x * v.1 * y)
  have mf : Measurable f := (hφ.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).measurable
  by_cases hI : Integrable f ν
  · show ∫ v, f v ∂ν = 0
    rw [← (h5 f mf hI).2]
    have z : ∀ v, ∫ t, f (i t * v) ∂ν' = 0 := fun v => by
      have := hin c₀ hc ν' inferInstance x (v.1 * y)
      have e : ∀ t, f (i t * v) = φ (x * jH u j t.1 * (v.1 * y)) := fun t => by
        show φ (x * (jH u j t.1 * v.1) * y) = _
        simp only [mul_assoc]
      simp only [e]
      exact this
    refine (integral_congr_ae (Filter.Eventually.of_forall z)).trans ?_
    exact integral_zero _ _
  · exact integral_undef hI
theorem globalTestFunction_split_at_place (hS : SimpleTraceFormula.Soft E 4) (W : UnitaryTraceComparison.Half E) (τ : UnitaryTraceFormula.ProductTestFunction₅ E 4) {w : Pl E} (hw : w ∈ W.W) (A1 A2 B : SimpleTraceFormula.GF E 4)
    (hB : ∀ v, v ≠ w → v ≠ cP w → SimpleTraceFormula.cp v B = 1) :
    UnitaryTraceFormula.fG W τ (A1 * B * A2) = (if ∀ v, cP v = v → SimpleTraceFormula.cp v (A1 * A2) ∈ UnitaryTraceFormula.Kw v 4 then
      ∏ᶠ v ∈ W.W \ {w}, τ.f v (SimpleTraceFormula.cp v (A1 * A2)) else 0) * τ.f w (SimpleTraceFormula.cp w A1 * SimpleTraceFormula.cp w B * SimpleTraceFormula.cp w A2) := by
  have hwc : cP w ≠ w := OrbitalEulerProduct.W_ne W hw
  have e : ∀ v, v ≠ w → v ≠ cP w → SimpleTraceFormula.cp v (A1 * B * A2) = SimpleTraceFormula.cp v (A1 * A2) := fun v a b => by
    simp only [map_mul, hB v a b, mul_one]
  have n : ∀ v, cP v = v → v ≠ w ∧ v ≠ cP w := fun v h => ⟨fun a => hwc (a ▸ h), fun a => hwc (by
    rw [a] at h
    exact ((AutomorphyLiftingStatement.cPl_cPl w).symm.trans h).symm)⟩
  unfold UnitaryTraceFormula.fG
  have c : (∀ v, cP v = v → SimpleTraceFormula.cp v (A1 * B * A2) ∈ UnitaryTraceFormula.Kw v 4) ↔ ∀ v, cP v = v → SimpleTraceFormula.cp v (A1 * A2) ∈ UnitaryTraceFormula.Kw v 4 :=
    forall_congr' fun v => forall_congr' fun h => by rw [e v (n v h).1 (n v h).2]
  simp only [c]
  split_ifs with hc
  · have fs : (W.W \ {w} ∩ Function.mulSupport fun v => τ.f v (SimpleTraceFormula.cp v (A1 * B * A2))).Finite :=
      (Filter.eventually_cofinite.1 (OrbitalEulerProduct.f_ae hS τ (A1 * B * A2))).subset Set.inter_subset_right
    have ins : W.W = insert w (W.W \ {w}) := by
      ext v; by_cases h : v = w <;> simp [h, hw]
    conv_lhs => rw [ins]
    rw [finprod_mem_insert' _ (by simp) fs, mul_comm]
    congr 1
    · exact finprod_mem_congr rfl fun v hv => by
        rw [e v hv.2 fun a => W.disj w hw (by show cP w ∈ W.W; rw [← a]; exact hv.1)]
  · simp
theorem e3 {H G Gf : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group Gf] [TopologicalSpace Gf]
    (e : H ≃ₜ* G × Gf) {T : H} {J : Gf} (eT : e T = (1, J)) (X Y : H) :
    (e (X * T * Y)).1 = (e X).1 * (e Y).1 ∧ (e (X * T * Y)).2 = (e X).2 * J * (e Y).2 := by
  rw [map_mul, map_mul, eT]
  simp
set_option maxHeartbeats 1000000 in
theorem cusp_fn (h0 : UnitaryTraceFormula.LocalInputs₃) (hTM : UnitaryWhittaker.UnitaryMeasureAll) (hLoc : ArithmeticGroupCohomology.UnitaryLocalEmbeddingExists) (hU : UnitaryLift.Unr E) (u : UnitaryTwoTwo E) (a : u.A.ArchimedeanUnitaryProduct → ℂ) (W : UnitaryTraceComparison.Half E)
    (τ : UnitaryTraceFormula.ProductTestFunction₅ E 4) (ac : Continuous a) (hc : ∃ w ∈ W.W, CuspLoc (τ.f w)) :
    CuspFn u.g.𝒩 (u.g.tensorTestFunction₂ a fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) := by
  obtain ⟨w, hw, cu⟩ := hc
  have hwc : cP w ≠ w := OrbitalEulerProduct.W_ne W hw
  obtain ⟨j, hj, -⟩ := hLoc E w hwc
  have hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumH E 2) := hTM E _ _ (UnitaryWhittaker.unitaryDatumH E 2) hU
  have SA : SoftAt u.A := h0.2.2.2.2.1 E u.𝔅 4 u.A (by norm_num)
  have hS : SimpleTraceFormula.Soft E 4 := h0.2.2.2.1 E 4
  have lcf := (unitaryGroup_locallyCompact u.q hS SA W τ).1
  have hφ : Continuous (u.g.tensorTestFunction₂ a fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) :=
    (ac.comp (continuous_fst.comp u.g.e.continuous)).mul (lcf.continuous.comp (continuous_snd.comp u.g.e.continuous))
  refine core u hM hwc hj hφ fun c hc ν hν X Y => ?_
  have eB : ∀ (v : Pl E) (t : GLv (Fin 4) w), SimpleTraceFormula.cp v (u.q.e (u.ef.symm (j t)).1) =
      SimpleTraceFormula.cp v u.q.x₀ * unitaryComponent v (j t) * (SimpleTraceFormula.cp v u.q.x₀)⁻¹ := fun v t => by
    rw [u.qe, ContinuousMulEquiv.apply_symm_apply]
  have e1 : ∀ t : MaximalUnipotentRadical w c, u.g.tensorTestFunction₂ a (fun x => UnitaryTraceFormula.fG W τ (u.q.e x.1)) (X * jH u j t.1 * Y) =
      a ((u.g.e X).1 * (u.g.e Y).1) * ((if ∀ v, cP v = v → SimpleTraceFormula.cp v (u.q.e (u.g.e X).2.1 * u.q.e (u.g.e Y).2.1) ∈ UnitaryTraceFormula.Kw v 4 then
        ∏ᶠ v ∈ W.W \ {w}, τ.f v (SimpleTraceFormula.cp v (u.q.e (u.g.e X).2.1 * u.q.e (u.g.e Y).2.1)) else 0) *
      τ.f w ((SimpleTraceFormula.cp w (u.q.e (u.g.e X).2.1) * SimpleTraceFormula.cp w u.q.x₀) * t.1 * ((SimpleTraceFormula.cp w u.q.x₀)⁻¹ * SimpleTraceFormula.cp w (u.q.e (u.g.e Y).2.1)))) := fun t => by
    have s := globalTestFunction_split_at_place hS W τ hw (u.q.e (u.g.e X).2.1) (u.q.e (u.g.e Y).2.1) (u.q.e (u.ef.symm (j t.1)).1) (fun v a b => by
      rw [eB, hj.other t.1 v a b]; simp)
    rw [eB, hj.self] at s
    obtain ⟨p1, p2⟩ := e3 u.g.e (split_localEmbedding u j t.1) X Y
    show a (u.g.e (X * jH u j t.1 * Y)).1 * UnitaryTraceFormula.fG W τ (u.q.e (u.g.e (X * jH u j t.1 * Y)).2.1) = _
    have p3 : u.q.e ((u.g.e X).2 * u.ef.symm (j t.1) * (u.g.e Y).2).1 =
        u.q.e (u.g.e X).2.1 * u.q.e (u.ef.symm (j t.1)).1 * u.q.e (u.g.e Y).2.1 := by
      simp only [Subgroup.coe_mul, map_mul]
    rw [p1, p2, p3, s]
    simp only [mul_assoc]
  simp only [e1, integral_const_mul]
  rw [cu c ⟨3, by show c.val < 3; omega⟩ ν hν _ _]
  simp
end LocallySymmetricDeRham.ReindexWeightContinuity
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator Pointwise
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (UUa UUq unitaryRationalToAdelic unitaryComponent IsUnitaryLocalEmbedding unitaryProductLevel₃ IsLev ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
theorem unitaryTwoTwoSupertrace_holds : UnitaryTwoTwoSupertrace := ReindexWeightContinuity.unitaryTwoTwoSupertrace_holds₂
open ReindexWeightContinuity in
theorem unitaryTwoTwoCuspidality_holds : UnitaryTwoTwoCuspidality := by
  intro h0 hTM hLoc E _ _ hU u
  refine ⟨fun a W τ ac as hc => cusp_fn h0 hTM hLoc hU u a W τ ac hc, fun L S hL => ?_⟩
  obtain ⟨J, hJ, hK, hJS⟩ := hL.prod
  obtain ⟨J', hJ', hJS', hk⟩ := hL.ker
  have hKc : IsCompact (L.K : Set (UUa E)) := hK ▸ prod_cpt hJ
  have hO : OpenLev (u.lev L) := openLev_of u.ef L hKc (unitaryProductLevel₃ J ⊓ unitaryProductLevel₃ J') ((prod_open hJ).inter (prod_open hJ'))
    ((prod_cpt hJ).inter_right (prod_closed hJ')) (hK ▸ inf_le_left) (fun x hx => hk x hx.2)
  refine ⟨hO, u.ef.toHomeomorph.isCompact_preimage.2 hKc, fun x hx => ?_, ⟨trivialCentralDirections u.S, piL u, quot22 u L hO hKc⟩,
    fun w hwS hT => ⟨cusp_lev u L hT, fun j hj ρ hg ⟨y, y0, hy⟩ => ?_⟩⟩
  · have m : u.ef x ∈ unitaryProductLevel₃ J := hK ▸ hx
    exact mem_prod.2 fun w => (hJ.1 w).2 (mem_prod.1 m w)
  · obtain ⟨j', hj', hx⟩ := hT
    obtain rfl : j = j' := (hLoc E w (hL.split w hwS).1).unique hj hj'
    exact sc_of hx ρ hg y y0 hy
end LocallySymmetricDeRham
end
end
