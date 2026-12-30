import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.LocalMatching
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.JacquetLanglands
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
section
open scoped Topology Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match reducedNorm₂ IsUnramifiedTwist)
open WeilDeligneTheory (Mat)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep SC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.LocalJacquetLanglandsExistence
open AutomorphicRepresentationsGL.Ld
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
theorem mp_map {K L A A' : Type} [Field K] [Field L] [Ring A] [Ring A'] [Algebra K A] [Algebra L A'] [FiniteDimensional K A]
    [Nontrivial A] (hu : ∀ x : A, x ≠ 0 → IsUnit x) (c : K ≃+* L) (e : A ≃+* A')
    (ce : ∀ a, e (algebraMap _ _ a) = algebraMap _ _ (c a)) (x : A) : (minpoly K x).map c = minpoly L (e x) := by
  have : NoZeroDivisors A := ⟨fun {a b} z => or_iff_not_imp_left.2 fun a0 => (hu a a0).mul_right_eq_zero.1 z⟩
  have := NoZeroDivisors.to_isDomain A
  have := e.symm.toMulEquiv.isDomain A
  exact minpoly.map_eq_of_equiv_equiv (f := c) (g := e) (RingHom.ext fun a => (ce a).symm) _
theorem transport {E : Type} [Field E] [NumberField E] {w : Pl E} {D' : Type} [Ring D'] [Algebra (Fv E w) D']
    [FiniteDimensional (Fv E w) D'] [TopologicalSpace D'] [IsModuleTopology (Fv E w) D'] (h : DivisionAlgebraHypotheses v n D) (h' : DivisionAlgebraHypotheses w n D')
    (c : Fv F v ≃+* Fv E w) (e : D ≃+* D') (t : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (ce : ∀ a, e (algebraMap _ _ a) = algebraMap _ _ (c a))
    {σ : Rp (GLv (Fin n) v)} (j : ExistsJacquetLanglandsTransfer D' (pull c.symm σ)) : ExistsJacquetLanglandsTransfer D σ := by
  let u : Dˣ ≃* D'ˣ := Units.mapEquiv e.toMulEquiv
  have cu : Continuous u := by
    have := IsModuleTopology.toContinuousSMul (Fv E w) D'
    have := IsModuleTopology.toContinuousAdd (Fv E w) D'
    exact Continuous.units_map e.toMonoidHom (IsModuleTopology.continuous_of_linearMapₛₗ (σ := c.toRingHom) t.cont
      (⟨⟨e, e.map_add⟩, fun a x => by simp [Algebra.smul_def, ce]⟩ : D →ₛₗ[c.toRingHom] D'))
  have M : ∀ (g : GLv (Fin n) v) (g' : Dˣ), Match g g' ↔ Match (gm c g) (u g') := fun g g' => by
    have m : (minpoly (Fv F v) g'.val).map c = minpoly (Fv E w) (u g').val :=
      have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (h.hf ▸ pow_pos h.hn 2)
      mp_map h.hu c e ce _
    have p : (gm c g).val.charpoly = g.val.charpoly.map c := charpoly_map g.val c.toRingHom
    rw [h.iff, h'.iff, IsEllipticRegularDivision, IsEllipticRegularDivision, ← m, p, natDegree_map, (map_injective _ (c : Fv F v →+* Fv E w).injective).eq_iff]
  let Φ : GLv (Fin n) v ≃ₜ* GLv (Fin n) w :=
    { toFun := gm c, invFun := gm c.symm, left_inv := gm_gm (c := c.symm), right_inv := gm_gm, map_mul' := map_mul _
      continuous_toFun := t.gcont, continuous_invFun := t.symm.gcont }
  have H : ∀ (ρ : Rp (GLv (Fin n) v)) g a, HasChar ρ g a ↔ HasChar (pull c.symm ρ) (gm c g) a := fun ρ g a => ⟨fun k => by
      simpa using k.tr (σ' := pull c.symm ρ) Φ (.refl ℂ) (.refl ρ.Y) (fun _ _ => rfl)
        (.of_forall fun k y => congrArg (ρ.π · y) (gm_gm (c := c.symm) k)) (c := 1) (g' := gm c g)
        fun y => (congrArg (ρ.π · y) (gm_gm (c := c.symm) g)).trans (one_smul _ _).symm, fun k => by
      simpa using k.tr (σ' := ρ) Φ.symm (.refl ℂ) (.refl ρ.Y) (fun _ _ => rfl) (.of_forall fun k y => rfl) (c := 1) (g' := g)
        fun y => ((one_smul _ _).trans (congrArg (ρ.π · y) (gm_gm (c := c.symm) g))).symm⟩
  obtain ⟨d, r, i, ⟨a, a1, j⟩, nr, uq⟩ := j
  refine ⟨d, r.comp u.toMonoidHom, ⟨i.1.preimage cu, i.2.1, fun V hV => i.2.2 V fun g y hy => ?_⟩,
    ⟨a, a1, fun g g' m => (H _ _ _).2 (j _ _ ((M _ _).1 m))⟩, fun hn ⟨χ, k, x⟩ => nr hn
      ⟨χ.comp (Units.map c.symm.toMonoidHom), k.comp (Continuous.units_map _ t.symm.cont), fun g g' m => ?_⟩,
    fun σ' s' ⟨b, b1, j'⟩ => ?_⟩
  · obtain ⟨g, rfl⟩ := u.surjective g; exact hV g y hy
  · obtain ⟨g, rfl⟩ := gm_surj (c := c) g
    obtain ⟨g', rfl⟩ := u.surjective g'
    refine (x g g' ((M _ _).2 m)).trans (congrArg (fun z => (χ z : ℂ)) (Units.ext ?_))
    exact (c.symm_apply_apply _).symm.trans (congrArg c.symm (gm_det g).symm)
  · obtain ⟨φ, hφ⟩ := uq (pull c.symm σ') (t.symm.sc s') ⟨b, b1, fun g g' m => by
      obtain ⟨g, rfl⟩ := gm_surj (c := c) g
      obtain ⟨g', rfl⟩ := u.surjective g'
      exact (H _ _ _).1 (j' _ _ ((M _ _).2 m))⟩
    refine ⟨φ, fun g y => ?_⟩
    obtain ⟨g, rfl⟩ := gm_surj (c := c.symm) g
    exact hφ g y
theorem one (h : DivisionAlgebraHypotheses v 1 D) {σ : Rp (GLv (Fin 1) v)} (s : SC σ) : ExistsJacquetLanglandsTransfer D σ := by
  have hd : Module.finrank (Fv F v) D = 1 := h.hf
  have nt : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by omega)
  have sj : ∀ y : D, ∃ a : Fv F v, algebraMap _ _ a = y := fun y =>
    ((finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).1 hd y).imp fun a e => by rwa [Algebra.algebraMap_eq_smul_one]
  have sf : Function.Surjective (LocalCoefficients.Loc.fD (w := v) D) := fun y => by
    obtain ⟨a, e⟩ := sj y
    exact ⟨Units.mk0 a fun z => y.ne_zero (by rw [← e, z, map_zero]), Units.ext e⟩
  have M := LocalCoefficients.Loc.match_iff hd sf
  let l : Fv F v ≃ₗ[Fv F v] D := LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨(algebraMap (Fv F v) D).injective, sj⟩
  let e : Fv F v ≃+* D := RingEquiv.ofBijective (algebraMap _ _) l.bijective
  let u : Dˣ →* (Fv F v)ˣ := Units.map e.symm.toMonoidHom
  have cu : Continuous u := Continuous.units_map _ ((IsModuleTopology.continuous_of_linearMap l.symm.toLinearMap).congr
    fun x => e.injective ((l.apply_symm_apply x).trans (e.apply_symm_apply x).symm))
  have := (div F v 1 D h.hn h.hu h.hc h.hf).1
  have uf : ∀ a, u (LocalCoefficients.Loc.fD (w := v) D a) = a := fun a => Units.ext (e.symm_apply_apply _)
  obtain ⟨χ, k, i⟩ := exists_iso_character_twist_of_gl_one s.2.1
  let r : Dˣ →* Mat 1 ℂ := (scalar (Fin 1) : ℂ →+* _).toMonoidHom.comp ((Units.coeHom ℂ).comp (χ.comp u))
  have tr : ∀ x, (r x).trace = χ (u x) := fun x => by simp [r]
  have dt : ∀ a : (Fv F v)ˣ, GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) a) = a := fun a =>
    Units.ext (by simp [GeneralLinearGroup.scalar])
  refine ⟨1, r, ⟨Subgroup.isOpen_of_mem_nhds r.ker (g := 1) ?_, one_pos, fun V _ => ?_⟩,
    ⟨1, norm_one, fun g g' m => ?_⟩, fun x => absurd x (lt_irrefl _), fun σ' s' ⟨b, b1, j⟩ => ?_⟩
  · have c : Continuous fun x : Dˣ => GeneralLinearGroup.scalar (Fin 1) (u x) :=
      (Continuous.units_map (scalar (Fin 1) : Fv F v →+* _).toMonoidHom (continuous_matrix fun a b => by
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact continuous_id)).comp cu
    filter_upwards [c.continuousAt.eventually (p := fun g => χ (GeneralLinearGroup.det g) = 1)
      (by simp only [map_one]; exact LocalCoefficients.Loc.nh k)] with x hx
    rw [dt] at hx
    show scalar (Fin 1) (χ (u x) : ℂ) = 1
    simp [hx]
  · have := (isSimpleModule_iff_finrank_eq_one (R := ℂ) (M := Fin 1 → ℂ)).2 (by simp)
    exact eq_bot_or_eq_top V
  · beta_reduce; rw [one_mul, tr, (M g g').1 m, uf]; exact (LocalCoefficients.Loc.hasChar_chE k g).iso i
  · obtain ⟨χ', k', i'⟩ := exists_iso_character_twist_of_gl_one s'.2.1
    have q : ∀ a, (χ' a : ℂ) = b * χ a := fun a => by
      have := ((LocalCoefficients.Loc.hasChar_chE k' (GeneralLinearGroup.scalar _ a)).iso i').uniq s'.2.1.1 (j _ _ ((M _ _).2 rfl))
      simpa only [tr, uf, dt] using this
    have b1 : b = 1 := by simpa using (q 1).symm
    obtain rfl : χ' = χ := MonoidHom.ext fun a => Units.ext (by rw [q, b1, one_mul])
    exact AutomorphicRepresentationsGL.Loc.RIso.trans (AutomorphicRepresentationsGL.Loc.RIso.symm i) i'
section
open LocalHarmonicAnalysis SymplecticTransfer InnerProductSpace
variable {H G G' G₁ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [Group G₁] [TopologicalSpace G₁]
  [IsTopologicalGroup G₁]
open scoped ComplexOrder in
theorem mult (e : H ≃ₜ* G × G') (X : URep G) (π : UnitaryContinuousRep H) (p : G₁ →* G') (cp : Continuous p) (lg : HasCompactOpenSubgroupBasis G₁)
    [FiniteDimensional ℂ (BoundedIntertwiners X π (e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)))] :
    ∃ R : Representation ℂ G₁ (BoundedIntertwiners X π (e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _))),
      (∀ x, R x = MultiplicitySpaceRep e X π (p x)) ∧ (∀ᶠ x in 𝓝 1, R x = 1) ∧
      ∀ x (c : ℂ), (∀ y, R.character (x * y) = c * R.character y) → R x = c • 1 := by
  let j : G₁ →* H := (e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)).comp p
  have cj : Continuous j := (e.symm.continuous.comp (Continuous.prodMk_right 1)).comp cp
  let R : Representation ℂ G₁ (BoundedIntertwiners X π (e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _))) :=
    { toFun := fun x => MultiplicitySpaceRep e X π (p x)
      map_one' := LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => by
        show π.ρ (j 1) _ = _
        rw [map_one, π.one]; rfl)
      map_mul' := fun a b => LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => by
        show π.ρ (j (a * b)) _ = _
        rw [map_mul, π.mul]; rfl) }
  have := X.nontriv
  obtain ⟨u, u0⟩ := exists_ne (0 : X.E)
  let ι : BoundedIntertwiners X π (e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)) →ₗ[ℂ] π.E :=
    ⟨⟨fun T => T.1 u, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective ι := (injective_iff_map_eq_zero _).2 fun T z => Subtype.ext (by
    refine ContinuousLinearMap.ext fun y => ?_
    have := (X.irr T.1.ker T.1.isClosed_ker fun g x hx => by
      show T.1 _ = 0
      rw [T.2 g x, show T.1 x = 0 from hx, map_zero]).resolve_left fun k => u0 (k.le (show u ∈ T.1.ker from z))
    exact this.ge (Submodule.mem_top (x := y)))
  have eq : ∀ x T, ι (R x T) = π.ρ (j x) (ι T) := fun _ _ => rfl
  obtain ⟨m, b, hb⟩ := Sep.exists_orthonormal_basis_of_injective ι inj
  refine ⟨R, fun _ => rfl, ?_, fun x c hc => ?_⟩
  · have : ∀ᶠ x in 𝓝 1, ∀ k, (π.comp j cj).ρ x (ι (b k)) = ι (b k) := eventually_all.2 fun k =>
      LocalHarmonicAnalysis.GlobalFlathSymplectic.nss lg _ univ_mem (Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ι) (Submodule.span_le.2 (by
        rintro _ ⟨x, -, rfl⟩; exact ⟨_, eq x _⟩)))
    exact this.mono fun x hx => b.ext fun k => inj (hx k)
  · let A := fun x => LinearMap.toMatrix b b (R x)
    have a1 : ∀ x, (A x)ᴴ = A x⁻¹ := fun x => by
      ext i k
      simp only [A, conjTranspose_apply, LinearMap.toMatrix_apply, ← hb, eq, RCLike.star_def, inner_conj_symm]
      rw [← (π.ρ (j x)).inner_map_map (ι (b i)), ← π.mul, ← map_mul, mul_inv_cancel, map_one, π.one]
    have a2 : ∀ x, (A x).trace = R.character x := fun x => (LinearMap.trace_eq_matrix_trace ℂ b _).symm
    have a3 : ∀ x y, A x * A y = A (x * y) := fun x y => by simp only [A, map_mul, LinearMap.toMatrix_mul]
    have a4 : A 1 = 1 := by simp only [A, map_one, LinearMap.toMatrix_one]
    have z : A x - c • 1 = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
      have h1 := hc x⁻¹
      have h2 := hc 1
      rw [mul_one] at h2
      simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, a1, sub_mul, mul_sub, a3, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul, a2, h1, h2]
      rw [← a4, a2]; ring)
    exact (LinearMap.toMatrix b b).injective (by rw [map_smul, LinearMap.toMatrix_one]; exact sub_eq_zero.1 z)
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} (ij : i ≠ j) (all : ∀ k, k = i ∨ k = j)
include ij all
theorem ex2 {X : ι → Type} (a : X i) (b : X j) : ∃ x : ∀ k, X k, x i = a ∧ x j = b :=
  ⟨fun k => if h : k = i then h ▸ a else ((all k).resolve_left h) ▸ b, by simp, by simp [ij.symm]⟩
theorem int2 {X : ι → Type} [∀ k, Group (X k)] [∀ k, MeasurableSpace (X k)] (m : ∀ k, Measure (X k)) [∀ k, SigmaFinite (m k)]
    (φ : (∀ k, X k) → ℂ) : ∫ b, φ b ∂Measure.pi m =
      ∫ x : X i × X j, φ (Pi.mulSingle i x.1 * Pi.mulSingle j x.2) ∂(m i).prod (m j) := by
  let e : Fin 2 ≃ ι := Equiv.ofBijective ![i, j] ⟨fun a b => by fin_cases a <;> fin_cases b <;> simp [ij, ij.symm],
    fun k => (all k).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩
  rw [← ((measurePreserving_piCongrLeft m e).comp (measurePreserving_piFinTwo fun k => m (e k)).symm).integral_comp
    ((MeasurableEquiv.piCongrLeft X e).measurableEmbedding.comp (MeasurableEquiv.piFinTwo _).symm.measurableEmbedding) φ]
  refine integral_congr_ae (.of_forall fun x => congrArg φ (funext fun k => ?_))
  rcases all k with rfl | rfl
  · exact (Equiv.piCongrLeft_apply_apply X e _ 0).trans (by simp [Pi.mulSingle_eq_of_ne ij])
  · exact (Equiv.piCongrLeft_apply_apply X e _ 1).trans (by simp [Pi.mulSingle_eq_of_ne ij.symm])
theorem prod_eq_mul_of_two_elements (a : ι → ℂ) : ∏ k, a k = a i * a j := by
  rw [← Finset.prod_pair ij]; congr 1; ext k; simpa using all k
end
end SimpleTraceFormula.LocalJacquetLanglandsExistence
end
end
section
open scoped Topology Classical
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (HasChar Match reducedNorm₂ IsUnramifiedTwist)
open WeilDeligneTheory (Mat)
open AutomorphicRepresentationsGL (twC IsIsomorphicRep SC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SimpleTraceFormula.LocalJacquetLanglandsExistence
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ρ ρ' : Rp (GLv (Fin n) v)}
theorem exists_unramifiedTwist_equiv (u : IsUnramifiedTwist ρ' ρ) : ∃ (χ : (Fv F v)ˣ →* ℂˣ) (φ : ρ.Y ≃ₗ[ℂ] ρ'.Y), (∀ a : (Fv F v)ˣ, ‖a.val‖ = 1 → χ a = 1) ∧
    ∀ g y, ρ'.π g (φ y) = (χ (GeneralLinearGroup.det g) : ℂ) • φ (ρ.π g y) := by
  obtain ⟨χ, u, i⟩ := u
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.Loc.RIso.symm i
  exact ⟨χ, φ, unr_norm u, fun g y => (hφ g y).symm.trans (φ.map_smul _ _)⟩
theorem supercuspidal_of_unramifiedTwist₃ (s : SC ρ) (g : ρ'.Good) (u : IsUnramifiedTwist ρ' ρ) : SC ρ' := by
  obtain ⟨χ, φ, -, hφ⟩ := exists_unramifiedTwist_equiv u
  refine ⟨s.1, g, fun c hc y => ?_⟩
  obtain ⟨y, rfl⟩ := φ.surjective y
  refine Submodule.mem_comap.1 (Submodule.span_le (p := Submodule.comap φ.toLinearMap _) |>.2 ?_ (s.2.2 c hc y))
  rintro _ ⟨a, ha, y, rfl⟩
  refine Submodule.subset_span ⟨a, ha, φ y, ?_⟩
  rw [hφ, show GeneralLinearGroup.det a = 1 from Units.ext (SymplecticTransfer.mem_unipotentRadicalGL.1 ha).det, map_one, Units.val_one, one_smul]
  exact φ.map_sub _ _
theorem simpleSupercuspidalType_unramifiedTwist {t : SimpleSupercuspidalType v n} {l} (i : t.In ρ l) (u : IsUnramifiedTwist ρ' ρ) : ∃ l', t.In ρ' l' := by
  obtain ⟨χ, φ, u, hφ⟩ := exists_unramifiedTwist_equiv u
  obtain ⟨y, y0, a, b⟩ := i
  refine ⟨χ (GeneralLinearGroup.det t.g) * l, φ y, φ.map_ne_zero_iff.2 y0, fun g hg => ?_, by rw [hφ, b, map_smul, smul_smul]⟩
  rw [hφ, a g hg, u (GeneralLinearGroup.det g) (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (t.le hg)).2, Units.val_one, one_smul, map_smul]
theorem ex_ne [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] (hn : 0 < n) {t : SimpleSupercuspidalType v n} {l} (g : ρ.Good)
    (i : t.In ρ l) : SC ρ ∧ ∃ x, Ell x ∧ chr ρ x ≠ 0 := by
  obtain ⟨-, a, b⟩ := (simpleSupercuspidal_types F v n μ hn).2 t
  obtain ⟨l0, s, -, tr, -⟩ := (b ρ g).2 l i
  refine ⟨s, by_contra fun k => ?_⟩
  push Not at k
  have el : ∀ x, t.f 1 x ≠ 0 → Ell x := fun x hx => by
    have := t.ell 1 isCoprime_one_left _ (not_not.1 fun z => hx (if_neg z))
    rwa [mul_inv_cancel_left] at this
  have := ((supercuspidalCoefficients_holds F v n μ hn).2 ρ s).2.2.2.1 _ (a 1).1 fun x hx => el x (by
    rwa [tsupport, (show IsClosed (Function.support (t.f 1)) from ((a 1).1.1.isClopen_fiber 0).compl.isClosed).closure_eq] at hx)
  rw [tr, show (fun x => t.f 1 x * chr ρ x) = fun _ => 0 from funext fun x => by
    by_cases z : t.f 1 x = 0
    · rw [z, zero_mul]
    · rw [k x (el x z), mul_zero], integral_zero] at this
  exact mul_ne_zero (SmoothConvolutionOperator.vol_ne t.op t.cpt) (zpow_ne_zero _ l0) this
end loc
theorem continuous_mulSingle_mul_mulSingle {ι : Type} [DecidableEq ι] (X : ι → Type) [∀ k, Group (X k)] [∀ k, TopologicalSpace (X k)]
    [∀ k, IsTopologicalGroup (X k)] (i j : ι) :
    Continuous fun x : X i × X j => (Pi.mulSingle i x.1 * Pi.mulSingle j x.2 : ∀ k, X k) :=
  ((continuous_mulSingle i).comp continuous_fst).mul ((continuous_mulSingle j).comp continuous_snd)
set_option maxHeartbeats 800000 in
theorem core (soft : AdelicGroupProperties) (smt : SmoothedCuspFormsBounded₂) (brg : CuspidalModelComparison) (arb : ArchimedeanDataExist₂) (sfb : DivisionIdeleGroupProperties) (emb : EllipticElementsEmbed) (clozel_harris_taylor : MatchingFunctionsIntegralEq) (glob : SupercuspidalGlobalises)
    (finb : FiniteMultiplicityAwayFromS) (jacquetLanglands_component_identity : JacquetLanglandsComponentIdentity) {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {B : Type}
    [DivisionRing B] [Algebra E B] [FiniteDimensional E B] (S : Finset (Pl E)) (hn : 1 < n) (hc : Algebra.IsCentral E B)
    (hf : Module.finrank E B = n ^ 2) (hS : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) (sp : ∀ w ∉ S, Nonempty (Spl B n w))
    {i j : S} (ij : i ≠ j) (all : ∀ k, k = i ∨ k = j) : IsModuleTopology (Fv E i.1) (LocalAlgebraAt B i.1) ∧ DivisionAlgebraHypotheses i.1 n (LocalAlgebraAt B i.1) ∧
      ∀ σ : Rp (GLv (Fin n) i.1), SC σ → ExistsJacquetLanglandsTransfer (LocalAlgebraAt B i.1) σ := by
  have n0 : 0 < n := by omega
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨A⟩ := arb n E B hc hf
  obtain ⟨⟨fr⟩, lgB, lgw, mt, cf, uhB, uhw, cnt, -, -, ⟨D', -, -, hD'⟩, -⟩ := sfb n E B A S hn hc hf hS sp
  have sf := soft E n
  have := sf.lgA; have := sf.lgI; have := sf.lgF; have := sf.lgS S; have := sf.hasCompactOpenSubgroupBasis_local; have := sf.cnt (Real.log 2)
  have da : ∀ k : S, DivisionAlgebraHypotheses k.1 n (LocalAlgebraAt B k.1) := fun k => ⟨n0, hS _ k.2, (cf _).1, (cf _).2⟩
  obtain ⟨μ', _⟩ : ∃ μ' : Measure (DivisionAlgebraAdelicUnits A), IsTwoSidedHaarMeasure μ' := ⟨Measure.haar, uhB _ inferInstance⟩
  obtain ⟨μ, _⟩ : ∃ μ : Measure (GA E (Fin n)), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.uhA _ inferInstance⟩
  obtain ⟨m, hm⟩ : ∃ m : ∀ w : Pl E, Measure (GLv (Fin n) w), ∀ w, IsTwoSidedHaarMeasure (m w) :=
    ⟨fun _ => Measure.haar, fun w => sf.localHaarTwoSided w _ inferInstance⟩
  obtain ⟨m', hm'⟩ : ∃ m : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ, ∀ w, IsTwoSidedHaarMeasure (m w) :=
    ⟨fun _ => Measure.haar, fun w => uhw w w.2 _ inferInstance⟩
  obtain ⟨D, hD⟩ := (sf.fd n0 _ l2 μ inferInstance).1
  obtain ⟨e₀, he₀⟩ := sf.spl S
  let e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1 :=
    { toFun := fun g => ((g.1, (e₀ g.2).1), (e₀ g.2).2), invFun := fun x => (x.1.1, e₀.symm (x.1.2, x.2))
      left_inv := fun g => Prod.ext rfl (e₀.symm_apply_apply g.2)
      right_inv := fun x => by simp
      map_mul' := fun a b => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : IsSplA S e := fun g => ⟨rfl, (he₀ g.2).2, (he₀ g.2).1⟩
  clear_value e
  refine ⟨mt _, da i, fun σ => (da i).jl0 (μ := m i) (μ' := m' i) clozel_harris_taylor (fun σ s => ?_)⟩
  have : Infinite (Pl E) := inferInstance
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset S
  have ex : ∀ w : Pl E, ∃ (t : SimpleSupercuspidalType w n) (ρ : Rp (GLv (Fin n) w)), ρ.Good ∧ t.In ρ 1 := fun w => by
    obtain ⟨⟨t⟩, a⟩ := simpleSupercuspidal_types E w n (m w) n0
    obtain ⟨ρ, a, b, -⟩ := (a t).1 1 one_ne_zero
    exact ⟨t, ρ, a, b⟩
  choose t ρ g1 g2 using ex
  obtain ⟨P, tr, -, ut, -⟩ := glob E n _ (insert u S) (Function.update ρ i.1 σ) n0 l2 (Finset.insert_nonempty _ _) fun w _ => by
    by_cases k : w = i.1
    · subst k; rwa [Function.update_self]
    · rw [Function.update_of_ne k]; exact (ex_ne (m w) n0 (g1 w) (g2 w)).1
  have b := brg E n _ μ D hD n0 l2
  have lc := b.2.2.2.2.2.2.1 P tr
  have ui := ut i (Finset.mem_insert_of_mem i.2)
  have uj := ut j (Finset.mem_insert_of_mem j.2)
  have uu := ut u (Finset.mem_insert_self _ _)
  rw [Function.update_self] at ui
  rw [Function.update_of_ne fun k => ij (Subtype.ext k).symm] at uj
  rw [Function.update_of_ne fun k : u = i.1 => hu (k ▸ i.2)] at uu
  have si := supercuspidal_of_unramifiedTwist₃ s (lc i).1.1 ui
  have su := supercuspidal_of_unramifiedTwist₃ (ex_ne (m u) n0 (g1 u) (g2 u)).1 (lc u).1.1 uu
  obtain ⟨l, hl⟩ := simpleSupercuspidalType_unramifiedTwist (g2 j) uj
  obtain ⟨sj, x₂, el, n₂⟩ := ex_ne (m j) n0 (lc j).1.1 hl
  obtain ⟨x₂', m₂⟩ := emb E j n (LocalAlgebraAt B j.1) n0 (da j).hu (da j).hc (da j).hf x₂ el
  refine (da i).tw s.2.1.1 si.2.1.1 ui ?_
  have hZ := (b.2.2.1 _).2 ⟨P, tr, rfl⟩
  have : NeZero n := ⟨n0.ne'⟩
  have ca := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals E n) hD) hD (sf.disc n0 _ l2) ((sf.fd n0 _ l2 μ inferInstance).2 D hD)
    (CuspidalSpectrum.smoother sf (smt E n _ μ D hD n0 l2))
  obtain ⟨X, hX⟩ := exX (j := TensorTestFunction.j1 e) (j' := TensorTestFunction.j2 e) ⟨TensorTestFunction.generates_factorInclusions e, JacquetLanglandsIdentity.lGrp_pi_of_lGrp fun _ => lGrp_GLv, fun J o =>
    Filter.mem_of_superset ((o.preimage e.continuous.snd).mem_nhds (by simp)) fun x hx =>
      ⟨(e x).1, (e x).2, hx, by rw [TensorTestFunction.j_mul]; simp⟩⟩ (LC (AdelicUnipotentRadicals E n) hD) hZ μ (CuspidalSpectrum.compactApproximateIdentity_sub ca hZ.1)
  obtain ⟨-, φ, φ0, iφ, it⟩ := lc u
  obtain ⟨ψ, ψ0, hψ⟩ := JacquetLanglandsIdentity.to_X e X ca.disc hZ hX φ φ0 iφ
  have hψ' : ∀ g y, ψ ((P.loc u).π g y) = X.ρ (e (finitePlaceEmbeddingGL u g)).1 (ψ y) := fun g y => hψ _ _ _ (by
    rw [it]; exact congrArg (fun a => (LC (AdelicUnipotentRadicals E n) hD).ρ a (φ y)) (JacquetLanglandsIdentity.splitting_symm_fst_localEmbedding sf he hu g).symm)
  have nt : ∃ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 ∧ X.ρ g ≠ 1 := by
    by_contra! k
    refine ψ0 (sc_zero su hn ψ fun g hg y => ?_)
    have : (((e (finitePlaceEmbeddingGL u g)).1.1, (e (finitePlaceEmbeddingGL u g)).1.2.1) : GA E (Fin n)) = finitePlaceEmbeddingGL u g :=
      Prod.ext (he _).1 (sf.ext _ _ (JacquetLanglandsIdentity.splitting_localEmbedding_of_notMem he hu g).2.2)
    rw [hψ', k _ (by rw [this, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.Loc.ideleNorm_localEmbedding, GeneralLinearGroup.val_det_apply, hg, norm_one])]; rfl
  have fd : FiniteDimensional ℂ (LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ (hD' μ')) (fr.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _))) :=
    finb n E B A S hn hc hf hS sp μ' D' (hD' μ') fr X nt
  obtain ⟨R, r1, r2, r3⟩ := mult fr.e X (LC ∅ (hD' μ')) ((MonoidHom.mulSingle (fun k : S => (LocalAlgebraAt B k.1)ˣ) i).noncommCoprod
    (MonoidHom.mulSingle _ j) fun a b => Pi.mulSingle_commute (f := fun k : S => (LocalAlgebraAt B k.1)ˣ) ij a b)
    (continuous_mulSingle_mul_mulSingle (fun k : S => (LocalAlgebraAt B k.1)ˣ) i j)
    (JacquetLanglandsIdentity.lGrp_prod_of_lGrp (da i).lg (da j).lg)
  refine two (μ₂ := m j) (μ₂' := m' j) (da i) (da j) clozel_harris_taylor si sj m₂ n₂ R r2 r3 fun f f' f₂ f₂' a1 a2 a3 b1 b2 b3 el => ?_
  obtain ⟨Φ, rfl, rfl⟩ := ex2 (X := fun k : S => GLv (Fin n) k.1 → ℂ) ij all f f₂
  obtain ⟨Φ', rfl, rfl⟩ := ex2 (X := fun k : S => (LocalAlgebraAt B k.1)ˣ → ℂ) ij all f' f₂'
  have := (jacquetLanglands_component_identity n E B A S hn hc hf hS sp μ' D' (hD' μ') fr e he μ D hD (fun w => m w) m' (fun w => inferInstance)
    (fun w => inferInstance) X nt Φ Φ' (fun k => by rcases all k with rfl | rfl; exacts [⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩])
    (el.elim (fun k => ⟨i, k⟩) fun k => ⟨j, k⟩) (.inr ⟨u, hu, _, ψ, su, ψ0, hψ'⟩)).1 P tr hX
  rw [int2 ij all, prod_eq_mul_of_two_elements ij all] at this
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) this
  simp only [prod_eq_mul_of_two_elements ij all, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne ij, Pi.mulSingle_eq_of_ne ij.symm,
    mul_one, one_mul, Representation.character, r1]
  rfl
end LocalJacquetLanglandsExistence
open scoped DefiniteUnitaryGroup in
open LocalJacquetLanglandsExistence in
theorem localJacquetLanglandsTransfer_of_componentIdentity : AutomorphicRepresentationsGL.StrongMultiplicityOne₃ → AdelicGroupProperties → SmoothedCuspFormsBounded₂ → CuspidalModelComparison → ArchimedeanDataExist₂ → DivisionIdeleGroupProperties → DivisionAlgebraUnitsProperties → EllipticElementsEmbed → SupercuspidalCoefficients → MatchingFunctionsIntegralEq → GlobalDivisionAlgebraExists → SupercuspidalGlobalises → FiniteMultiplicityAwayFromS → IrreducibleIsotypicUnderFactor → JacquetLanglandsComponentIdentity → LocalJacquetLanglandsTransfer := by
  intro _ soft smt brg arb sfb _ emb _ clozel_harris_taylor aux glob finb _ jacquetLanglands_component_identity F _ _ v n D _ _ _ _ _ hn hu hc hf σ s
  have h : DivisionAlgebraHypotheses v n D := ⟨hn, hu, hc, hf⟩
  have : ExistsJacquetLanglandsTransfer D σ := by
    rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | h1
    · exact LocalJacquetLanglandsExistence.one h s
    obtain ⟨E, _, _, B, _, _, _, w₁, w₂, c, e, a1, a2, ne, a3, a4, a5, a6, a7⟩ := aux F v n D hn hu hc hf h1
    obtain ⟨_, h', k⟩ := core soft smt brg arb sfb emb clozel_harris_taylor glob finb jacquetLanglands_component_identity (B := B) {w₁, w₂} h1 a1 a2 (fun w hw x x0 => by
        rcases Finset.mem_insert.1 hw with rfl | hw
        · obtain ⟨x, rfl⟩ := e.surjective x
          exact (hu x fun z => x0 (by rw [z, map_zero])).map e
        · obtain rfl := Finset.mem_singleton.1 hw; exact a6 x x0)
      (fun w hw => a7 w (fun z => hw (by simp [z])) fun z => hw (by simp [z]))
      (i := ⟨w₁, by simp⟩) (j := ⟨w₂, by simp⟩) (fun z => ne (congrArg Subtype.val z))
      fun k => (Finset.mem_insert.1 k.2).imp Subtype.ext fun z => Subtype.ext (Finset.mem_singleton.1 z)
    have t : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨a3, a4.symm⟩
    exact transport h h' c e t a5 (k _ (t.symm.sc s))
  obtain ⟨d, r, i, j, nr, uq⟩ := this
  exact ⟨d, r, i, j, fun h1 ⟨χ, k, x⟩ => nr h1 ⟨χ, k, fun g g' m => x g' _ (h.m m).2.2.2.1⟩, uq,
    fun d' r' i' j' => h.uq s.2.1.1 i i' j j'⟩
end SimpleTraceFormula
end
end
