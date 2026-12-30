import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.L2Derivatives
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (int_coe mem_int_iff isCompact_int IntegralGLSubgroup mem_integralGLSubgroup IsIntegralMatrix₃)
variable {K : Type} [Field K] [NumberField K]
theorem int_open (v : Pl K) : IsOpen (v.adicCompletionIntegers K : Set (Fv K v)) :=
  Valued.isOpen_valuationSubring _
instance instT2SpaceFiniteAdeles : T2Space (FiniteAdeles₄ K) := inferInstanceAs <|
  T2Space (Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K])
instance finiteAdelesLocallyCompact : LocallyCompactSpace (FiniteAdeles₄ K) :=
  haveI : Fact (∀ v : Pl K, IsOpen (v.adicCompletionIntegers K : Set (Fv K v))) := ⟨int_open⟩
  RestrictedProduct.locallyCompactSpace_of_addGroup (fun v : Pl K => Fv K v)
    (B := fun v => v.adicCompletionIntegers K)
    (.of_forall fun v => by rw [int_coe]; exact isCompact_int v)
theorem ev_int (x : FiniteAdeles₄ K) : ∀ᶠ v in cofinite, ‖ev v x‖ ≤ 1 :=
  Filter.Eventually.mono x.2 fun _ h => (mem_int_iff _).1 h
theorem cof_le (T : Finset (Pl K)) : cofinite ≤ 𝓟 ((T : Set (Pl K))ᶜ) :=
  le_principal_iff.2 T.finite_toSet.compl_mem_cofinite
def AfT (T : Finset (Pl K)) : Set (FiniteAdeles₄ K) := {x | ∀ v ∉ T, ‖ev v x‖ ≤ 1}
theorem isOpen_integralOutside₄ (T : Finset (Pl K)) : IsOpen (AfT T) := by
  have := RestrictedProduct.isOpen_forall_imp_mem (R := fun v : Pl K => Fv K v) int_open
    (p := fun v => v ∉ T)
  have e : AfT T = {f : Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K] | ∀ v, v ∉ T →
      f.1 v ∈ (v.adicCompletionIntegers K : Set (Fv K v))} :=
    Set.ext fun x => forall₂_congr fun v _ => (mem_int_iff _).symm
  rw [e]; exact this
theorem exists_mem_integralOutside₂ (x : FiniteAdeles₄ K) : ∃ T, x ∈ AfT T :=
  ⟨(ev_int x).toFinset, fun v hv => by simpa using hv⟩
instance finiteAdelesSecondCountable : SecondCountableTopology (FiniteAdeles₄ K) := by
  have (T : Finset (Pl K)) : SecondCountableTopology (AfT T) := by
    have h1 := (RestrictedProduct.isEmbedding_coe_of_principal (R := fun v : Pl K => Fv K v)
      (A := fun v => v.adicCompletionIntegers K)
      (S := (T : Set (Pl K))ᶜ)).secondCountableTopology
    have h2 := (RestrictedProduct.isEmbedding_inclusion_principal (R := fun v : Pl K => Fv K v)
      (A := fun v => v.adicCompletionIntegers K) (cof_le T)).toHomeomorph.symm.secondCountableTopology
    rw [RestrictedProduct.range_inclusion] at h2
    have e : AfT T = {x : Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K] |
        ∀ᶠ v in 𝓟 ((T : Set (Pl K))ᶜ), x v ∈ (v.adicCompletionIntegers K : Set (Fv K v))} := by
      ext x; exact forall₂_congr fun v _ => (mem_int_iff _).symm
    rw [e]; exact h2
  exact TopologicalSpace.secondCountableTopology_of_countable_cover isOpen_integralOutside₄
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (exists_mem_integralOutside₂ x))
theorem ev_cont (v : Pl K) : Continuous (ev v) := RestrictedProduct.continuous_eval v
theorem isCompact_integralFiniteAdeles₅ : IsCompact {x : FiniteAdeles₄ K | ∀ v, ‖ev v x‖ ≤ 1} := by
  have (v : Pl K) : CompactSpace (v.adicCompletionIntegers K : Set (Fv K v)) :=
    isCompact_iff_compactSpace.1 (by rw [int_coe]; exact isCompact_int v)
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : Pl K => Fv K v) (A := fun v => v.adicCompletionIntegers K)
    (𝓕 := cofinite)).continuous
  rw [RestrictedProduct.range_structureMap] at h
  have e : {x : FiniteAdeles₄ K | ∀ v, ‖ev v x‖ ≤ 1} = {f : Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K] |
      ∀ v, f.1 v ∈ (v.adicCompletionIntegers K : Set (Fv K v))} :=
    Set.ext fun x => forall_congr' fun v => (mem_int_iff _).symm
  rw [e]; exact h
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev cp (v : Pl K) : GL ι (FiniteAdeles₄ K) →* GL ι (Fv K v) := GeneralLinearGroup.map (ev v)
theorem gl_ext {g h : GL ι (FiniteAdeles₄ K)} (e : ∀ v, cp v g = cp v h) : g = h :=
  Units.ext (Matrix.ext fun i j => ext_ev fun v => congrArg (fun x : GL ι _ => x.val i j) (e v))
theorem continuous_localComponent₂ (v : Pl K) : Continuous (cp (ι := ι) v) := SymplecticTransfer.glMap_cont (ev_cont v)
theorem cp_jF_snd (v : Pl K) (g : GL ι (Fv K v)) : cp v (finitePlaceEmbeddingGL v g).2 = g :=
  Units.ext (Matrix.ext fun _ _ => ev_update_self _ _ _)
theorem localComponent_finiteEmbedding_of_ne₂ {v w : Pl K} (h : w ≠ v) (g : GL ι (Fv K v)) : cp w (finitePlaceEmbeddingGL v g).2 = 1 :=
  Units.ext (Matrix.ext fun a b => (ev_update_ne h _ _).trans (by simp [one_apply, apply_ite (ev w)]))
theorem finiteEmbedding_fst (v : Pl K) (g : GL ι (Fv K v)) : (finitePlaceEmbeddingGL v g).1 = 1 := rfl
def Kf (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι (FiniteAdeles₄ K)) := ⨅ v, (IntegralGLSubgroup v ι).comap (cp v)
theorem mem_Kf {g : GL ι (FiniteAdeles₄ K)} : g ∈ Kf K ι ↔ ∀ v, cp v g ∈ IntegralGLSubgroup v ι := Subgroup.mem_iInf
theorem Kf_compact : IsCompact (Kf K ι : Set (GL ι (FiniteAdeles₄ K))) := by
  have h := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => isCompact_integralFiniteAdeles₅ (K := K)
  refine ((SymplecticTransfer.gl_closedEmb (ι := ι)).isCompact_preimage (h.prod h)).of_isClosed_subset ?_ fun g hg =>
    ⟨fun i _ j _ v => (mem_integralGLSubgroup.1 (mem_Kf.1 hg v)).1 i j, fun i _ j _ v => (mem_integralGLSubgroup.1 (mem_Kf.1 hg v)).2 i j⟩
  rw [Kf, Subgroup.coe_iInf]
  exact isClosed_iInter fun v => SymplecticTransfer.integralGLSubgroup_compact.isClosed.preimage (continuous_localComponent₂ v)
theorem eventually_localComponent_mem_integral₂ (g : GL ι (FiniteAdeles₄ K)) : ∀ᶠ v in cofinite, cp v g ∈ IntegralGLSubgroup v ι := by
  have (M : Matrix ι ι (FiniteAdeles₄ K)) : ∀ᶠ v in cofinite, IsIntegralMatrix₃ v (M.map (ev v)) :=
    eventually_all.2 fun i => eventually_all.2 fun j => ev_int _
  filter_upwards [this g.val, this (g⁻¹).val] with v a b using mem_integralGLSubgroup.2 ⟨a, b⟩
theorem gl_ind {P : GL ι (FiniteAdeles₄ K) → Prop} (h1 : ∀ k ∈ Kf K ι, P k)
    (h2 : ∀ v g x, P x → P ((finitePlaceEmbeddingGL v g).2 * x)) (g) : P g := by
  classical
  suffices ∀ (S : Finset (Pl K)) g, (∀ v ∉ S, cp v g ∈ IntegralGLSubgroup v ι) → P g from
    this (eventually_localComponent_mem_integral₂ g).toFinset g fun v hv => by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun g h => h1 g (mem_Kf.2 fun v => h v (by simp))
  | insert v S hv ih =>
    intro g h
    have := h2 v (cp v g) _ (ih ((finitePlaceEmbeddingGL v (cp v g)).2⁻¹ * g) fun w hw => ?_)
    · simpa using this
    by_cases e : w = v
    · subst e; rw [map_mul, map_inv, cp_jF_snd, inv_mul_cancel]; exact one_mem _
    · rw [map_mul, map_inv, localComponent_finiteEmbedding_of_ne₂ e, inv_one, one_mul]; exact h w (by simp [e, hw])
section ku
variable {𝕜 : Type} [RCLike 𝕜]
theorem mem_unitaryMaximalCompact {k : GL ι 𝕜} : k ∈ UnitaryMaximalCompact 𝕜 ι ↔ k.valᴴ * k.val = 1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => simp
  | mul x y _ _ a b => rw [Units.val_mul, conjTranspose_mul, mul_assoc, ← mul_assoc _ x.val, a, one_mul, b]
  | inv x _ a =>
    have : (x⁻¹).val = x.valᴴ := by
      rw [← one_mul (x⁻¹).val, ← a, mul_assoc, x.mul_inv, mul_one]
    rw [this, conjTranspose_conjTranspose, mul_eq_one_comm.1 a]
theorem isCompact_unitaryMaximalCompact : IsCompact (UnitaryMaximalCompact 𝕜 ι : Set (GL ι 𝕜)) := by
  have h := isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_closedBall (0 : 𝕜) 1
  have b : ∀ k ∈ UnitaryMaximalCompact 𝕜 ι, ∀ i j, ‖k.val i j‖ ≤ 1 := fun k hk i j =>
    entry_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 (mem_unitaryMaximalCompact.1 hk)) i j
  refine ((SymplecticTransfer.gl_closedEmb (ι := ι)).isCompact_preimage (h.prod h)).of_isClosed_subset ?_ fun g hg =>
    ⟨fun i _ j _ => by simpa using b g hg i j, fun i _ j _ => by simpa using b _ (inv_mem hg) i j⟩
  convert isClosed_eq ((Units.continuous_val (M := Matrix ι ι 𝕜)).matrix_conjTranspose.matrix_mul
    Units.continuous_val) (continuous_const (y := 1)) using 1
  ext k; exact mem_unitaryMaximalCompact
end ku
variable {n : ℕ}
theorem mem_adelicMaximalCompact {g : GA K (Fin n)} : g ∈ StandardMaximalCompactAdelic K n ↔ (∀ w, g.1.1 w ∈ UnitaryMaximalCompact ℝ _) ∧ (∀ w, g.1.2 w ∈ UnitaryMaximalCompact ℂ _) ∧
    g.2 ∈ Kf K (Fin n) := by
  have : StandardMaximalCompactAdelic K n = ((Subgroup.pi Set.univ fun _ => UnitaryMaximalCompact ℝ _).prod (Subgroup.pi Set.univ fun _ => UnitaryMaximalCompact ℂ _)).prod
      (Kf K (Fin n)) := by
    rw [StandardMaximalCompactAdelic, ← Subgroup.closure_eq (Subgroup.prod _ _)]; congr 1; ext g
    simp [Subgroup.mem_prod, Subgroup.mem_pi, mem_Kf, and_assoc]
  rw [this]; simp [Subgroup.mem_prod, Subgroup.mem_pi, and_assoc]
theorem isCompact_adelicMaximalCompact₄ : IsCompact (StandardMaximalCompactAdelic K n : Set (GA K (Fin n))) := by
  convert ((isCompact_univ_pi fun _ : RP K => isCompact_unitaryMaximalCompact (𝕜 := ℝ) (ι := Fin n)).prod
    (isCompact_univ_pi fun _ : CP K => isCompact_unitaryMaximalCompact (𝕜 := ℂ) (ι := Fin n))).prod (Kf_compact (K := K) (ι := Fin n))
  ext g; simp [mem_adelicMaximalCompact, and_assoc]
example : LocallyCompactSpace (GA K ι) := inferInstance
example : SecondCountableTopology (GA K ι) := inferInstance
example : IsTopologicalGroup (GA K ι) := inferInstance
example : T2Space (GA K ι) := inferInstance
end AutomorphicRepresentationsGL.Loc
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Loc
open AdelicSymplecticBasics (Pl Fv toV)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
def adelicDetHom₂ : GA K ι →* IdeleGroup₃ K where
  toFun := adelicDet
  map_one' := by simp [adelicDet]; exact ⟨rfl, rfl⟩
  map_mul' g h := by simp [adelicDet]; exact ⟨rfl, rfl⟩
theorem adelicDet_mul₂ (g h : GA K ι) : adelicDet (g * h) = adelicDet g * adelicDet h := adelicDetHom₂.map_mul g h
theorem continuous_adelicDet₂ : Continuous (adelicDet : GA K ι → IdeleGroup₃ K) :=
  ((continuous_pi fun w => SymplecticTransfer.continuous_generalLinearGroup_det.comp (by fun_prop)).prodMk
    (continuous_pi fun w => SymplecticTransfer.continuous_generalLinearGroup_det.comp (by fun_prop))).prodMk (SymplecticTransfer.continuous_generalLinearGroup_det.comp continuous_snd)
def scH : IdeleGroup₃ K →* GA K ι where
  toFun := scA
  map_one' := by simp [scA]; exact ⟨rfl, rfl⟩
  map_mul' g h := by simp [scA]; exact ⟨rfl, rfl⟩
theorem scalar_comm {A : Type} [CommRing A] (z : Aˣ) (g : GL ι A) :
    g * GeneralLinearGroup.scalar ι z = GeneralLinearGroup.scalar ι z * g :=
  Units.ext ((Matrix.scalar_commute z.val (fun _ => Commute.all _ _) g.val).symm.eq)
theorem mul_adelicScalar_comm (z : IdeleGroup₃ K) (g : GA K ι) : g * scA z = scA z * g :=
  Prod.ext (Prod.ext (funext fun _ => scalar_comm _ _) (funext fun _ => scalar_comm _ _)) (scalar_comm _ _)
theorem det_scalar {A : Type} [CommRing A] (z : Aˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar ι z) = z ^ Fintype.card ι := by
  ext; simp [GeneralLinearGroup.scalar]
theorem adelicDet_adelicScalar₂ (z : IdeleGroup₃ K) : adelicDet (scA (ι := ι) z) = z ^ Fintype.card ι :=
  Prod.ext (Prod.ext (funext fun _ => det_scalar _) (funext fun _ => det_scalar _)) (det_scalar _)
theorem realExpIdele_add₂ (s t : ℝ) : aI (K := K) (s + t) = aI s * aI t := by
  refine Prod.ext (Prod.ext (funext fun _ => Units.ext ?_) (funext fun _ => Units.ext ?_)) (one_mul _).symm
  · exact Real.exp_add s t
  · simp [aI, Complex.exp_add]
theorem realExpIdele_zero : aI (K := K) 0 = 1 := by
  have := realExpIdele_add₂ (K := K) 0 0
  rw [add_zero] at this; exact left_eq_mul.1 this
theorem continuous_realExpIdele₂ : Continuous (aI (K := K)) := by
  refine ((continuous_pi fun _ => ?_).prodMk (continuous_pi fun _ => ?_)).prodMk continuous_const <;>
  refine Units.continuous_iff.2 ⟨by simp only [Function.comp_def, Units.val_mk0]; fun_prop, ?_⟩ <;>
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  · exact Real.continuous_exp.inv₀ fun _ => Real.exp_ne_zero _
  · exact Continuous.inv₀ (by fun_prop) fun _ => Complex.exp_ne_zero _
variable (K) in
def dg : ℝ := Fintype.card (RP K) + 2 * Fintype.card (CP K)
theorem fieldDegree_pos₃ : 0 < dg K := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  unfold dg
  rcases w.isReal_or_isComplex with h | h
  · have : 0 < Fintype.card (RP K) := Fintype.card_pos_iff.2 ⟨⟨w, h⟩⟩
    positivity
  · have : 0 < Fintype.card (CP K) := Fintype.card_pos_iff.2 ⟨⟨w, h⟩⟩
    positivity
theorem ideleNorm_realExpIdele (t : ℝ) : abI (aI (K := K) t) = Real.exp (dg K * t) := by
  simp [abI, aI, dg, add_mul, Real.exp_add, ← Real.exp_nat_mul, Complex.norm_exp, mul_assoc, mul_left_comm]
theorem ideleNorm_nonneg (x : IdeleGroup₃ K) : 0 ≤ abI x :=
  mul_nonneg (by positivity) (finprod_nonneg fun _ => norm_nonneg _)
variable (hA : T.HeckeAbs)
include hA
theorem ab_ex : ∃ χ : IdeleGroup₃ K →* ℝ≥0, Continuous χ ∧ ∀ x, (χ x : ℝ) = abI x := by
  obtain ⟨χ, h⟩ := (hA K).1 1
  refine ⟨(nnnormHom (α := ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ.χ),
    continuous_nnnorm.comp (Units.continuous_val.comp χ.cont), fun x => ?_⟩
  show ‖(χ.χ x : ℂ)‖ = _
  rw [h]; simp [abs_of_nonneg (ideleNorm_nonneg x)]
theorem ideleNorm_mul₄ (x y : IdeleGroup₃ K) : abI (x * y) = abI x * abI y := by
  obtain ⟨χ, -, h⟩ := ab_ex (K := K) hA; simp [← h]
theorem ideleNorm_one₃ : abI (1 : IdeleGroup₃ K) = 1 := by obtain ⟨χ, -, h⟩ := ab_ex (K := K) hA; simp [← h]
theorem ideleNorm_pow (x : IdeleGroup₃ K) (n : ℕ) : abI (x ^ n) = abI x ^ n := by
  obtain ⟨χ, -, h⟩ := ab_ex (K := K) hA; simp [← h]
theorem ideleNorm_pos₃ (x : IdeleGroup₃ K) : 0 < abI x := by
  obtain ⟨χ, -, h⟩ := ab_ex (K := K) hA
  rw [← h]; exact NNReal.coe_pos.2 ((Group.isUnit x).map χ).ne_zero.pos
theorem continuous_ideleNorm₄ : Continuous (abI : IdeleGroup₃ K → ℝ) := by
  obtain ⟨χ, c, h⟩ := ab_ex (K := K) hA
  exact (NNReal.continuous_coe.comp c).congr h
theorem mem_normOneSubgroup₂ {g : GA K ι} : g ∈ G1 K ι ↔ abI (adelicDet g) = 1 := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x h => exact h
  | one => rw [show adelicDet (1 : GA K ι) = 1 from adelicDetHom₂.map_one, ideleNorm_one₃ hA]
  | mul x y _ _ a b => rw [adelicDet_mul₂, ideleNorm_mul₄ hA, a, b, one_mul]
  | inv x _ a =>
    have := ideleNorm_mul₄ hA (adelicDet x) (adelicDet x⁻¹)
    rw [← adelicDet_mul₂, mul_inv_cancel, show adelicDet (1 : GA K ι) = 1 from adelicDetHom₂.map_one, ideleNorm_one₃ hA, a,
      one_mul] at this
    exact this.symm
theorem isClosed_normOneSubgroup₂ : IsClosed (G1 K ι : Set (GA K ι)) := by
  convert isClosed_eq ((continuous_ideleNorm₄ hA).comp (continuous_adelicDet₂ (K := K) (ι := ι))) (continuous_const (y := 1))
  ext g; exact mem_normOneSubgroup₂ hA
theorem KA_le_G1 {n : ℕ} : StandardMaximalCompactAdelic K n ≤ G1 K (Fin n) := fun k hk => by
  obtain ⟨χ, c, h⟩ := ab_ex (K := K) hA
  obtain ⟨B, hB⟩ := ((isCompact_adelicMaximalCompact₄ (K := K) (n := n)).image (c.comp continuous_adelicDet₂)).bddAbove
  rw [mem_normOneSubgroup₂ hA, ← h]
  exact congrArg _ (WhittakerFunctionals.char_one (χ.comp adelicDetHom₂) (B := B) fun m => hB ⟨_, zpow_mem hk m, rfl⟩)
omit hA
def tau (g : GA K ι) : ℝ := Real.log (abI (adelicDet g)) / (Fintype.card ι * dg K)
def aa (t : ℝ) : GA K ι := scA (aI t)
theorem splitCentre_add (s t : ℝ) : (aa (s + t) : GA K ι) = aa s * aa t := by
  rw [aa, realExpIdele_add₂]; exact scH.map_mul _ _
theorem splitCentre_zero : (aa 0 : GA K ι) = 1 := by rw [aa, realExpIdele_zero]; exact scH.map_one
theorem mul_splitCentre_comm (t : ℝ) (g : GA K ι) : g * aa t = aa t * g := mul_adelicScalar_comm _ _
include hA
theorem tau_mul (g h : GA K ι) : tau (g * h) = tau g + tau h := by
  simp only [tau, adelicDet_mul₂, ideleNorm_mul₄ hA, Real.log_mul (ideleNorm_pos₃ hA _).ne' (ideleNorm_pos₃ hA _).ne', add_div]
theorem proj_mem₂ (g : GA K ι) : aa (-tau g) * g ∈ G1 K ι := by
  rw [mem_normOneSubgroup₂ hA, adelicDet_mul₂, ideleNorm_mul₄ hA, aa, adelicDet_adelicScalar₂, ideleNorm_pow hA, ideleNorm_realExpIdele]
  rcases isEmpty_or_nonempty ι with h | h
  · have : g = 1 := Prod.ext (Prod.ext (funext fun _ => Units.ext (Subsingleton.elim _ _))
      (funext fun _ => Units.ext (Subsingleton.elim _ _))) (Units.ext (Subsingleton.elim _ _))
    rw [this, show adelicDet (1 : GA K ι) = 1 from adelicDetHom₂.map_one, ideleNorm_one₃ hA]; simp
  · have h1 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 := (fieldDegree_pos₃ (K := K)).ne'
    rw [← Real.exp_nat_mul, show Fintype.card ι * (dg K * -tau g) = -Real.log (abI (adelicDet g)) by
      unfold tau; field_simp, Real.exp_neg, Real.exp_log (ideleNorm_pos₃ hA _), inv_mul_cancel₀ (ideleNorm_pos₃ hA _).ne']
def pr : GA K ι →* G1 K ι := MonoidHom.mk' (fun g => ⟨aa (-tau g) * g, proj_mem₂ hA g⟩) fun g h => by
  ext1
  show aa (-tau (g * h)) * (g * h) = aa (-tau g) * g * (aa (-tau h) * h)
  rw [tau_mul hA, neg_add, splitCentre_add, mul_assoc (aa _) g, ← mul_assoc g, mul_splitCentre_comm _ g]; simp only [mul_assoc]
theorem eq_splitCentre_mul_normOnePart (g : GA K ι) : g = aa (tau g) * (pr hA g).1 := by
  show _ = _ * (_ * _)
  rw [← mul_assoc, ← splitCentre_add, add_neg_cancel, splitCentre_zero, one_mul]
theorem pr_coe_G1 (g : G1 K ι) : pr hA g.1 = g := Subtype.ext (by
  show aa (-tau g.1) * g.1 = _
  rw [tau, (mem_normOneSubgroup₂ hA).1 g.2]; simp [splitCentre_zero])
theorem normOneSubgroup_isMulRightInvariant {n : ℕ} (μ : Measure (G1 K (Fin n))) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  classical
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_normOneSubgroup₂ (K := K) (ι := Fin n) hA)
  have : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
  let χ := (modularCharacter (G := G1 K (Fin n))).comp (pr hA)
  have cen : ∀ z, (∀ g, g * z = z * g) → χ z = 1 := fun z hz => SymplecticTransfer.mod_central fun g => by
    rw [← pr_coe_G1 hA g, ← map_mul, hz, map_mul]
  have sc : ∀ {A : Type} [CommRing A] (c : Aˣ) (g : GL (Fin n) A),
      g * SymplecticTransfer.dg (fun _ => c) = SymplecticTransfer.dg (fun _ => c) * g := fun c g => by
    ext i j; simp [SymplecticTransfer.diagonalGL_val, mul_comm]
  have hR : ∀ w x, χ (jR w x) = 1 := fun w => WhittakerFunctionals.char_GL (χ.comp (jR w)) fun c => cen _ fun g =>
    Prod.ext (Prod.ext (funext fun w' => by
      by_cases e : w' = w
      · subst e; simpa [jR] using sc c _
      · simp [jR, e]) (by simp [jR])) (by simp [jR])
  have hC : ∀ w x, χ (jC w x) = 1 := fun w => WhittakerFunctionals.char_GL (χ.comp (jC w)) fun c => cen _ fun g =>
    Prod.ext (Prod.ext (by simp [jC]) (funext fun w' => by
      by_cases e : w' = w
      · subst e; simpa [jC] using sc c _
      · simp [jC, e])) (by simp [jC])
  have hF : ∀ v x, χ (finitePlaceEmbeddingGL v x) = 1 := fun v => WhittakerFunctionals.char_GL (χ.comp (finitePlaceEmbeddingGL v)) fun c => cen _ fun g =>
    Prod.ext (by simp [finiteEmbedding_fst]) (gl_ext fun w => by
      by_cases e : w = v
      · subst e; simpa [cp_jF_snd] using sc c _
      · simp [localComponent_finiteEmbedding_of_ne₂ e])
  have hK : ∀ k ∈ StandardMaximalCompactAdelic K n, χ k = 1 := fun k hk => by
    refine WhittakerFunctionals.mod_compact (K := (StandardMaximalCompactAdelic K n).subgroupOf (G1 K (Fin n)))
      ((isClosed_normOneSubgroup₂ hA).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_adelicMaximalCompact₄) ?_
    rw [show pr hA k = ⟨k, KA_le_G1 hA hk⟩ from pr_coe_G1 hA ⟨k, _⟩]; exact hk
  have h3 : ∀ x, χ (1, x) = 1 := gl_ind (fun k hk => hK _ (mem_adelicMaximalCompact.2 ⟨fun _ => one_mem _, fun _ => one_mem _, hk⟩))
    fun v g x hx => by
      rw [show ((1, (finitePlaceEmbeddingGL v g).2 * x) : GA K (Fin n)) = finitePlaceEmbeddingGL v g * (1, x) from Prod.ext (by simp [finiteEmbedding_fst]) rfl,
        map_mul, hF, hx, one_mul]
  have h1 : χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inl _ _)) = 1 := MonoidHom.pi_ext fun w x => by
    convert hR w x using 2; simp [jR]
  have h2 : χ.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _)) = 1 := MonoidHom.pi_ext fun w x => by
    convert hC w x using 2; simp [jC]
  refine SymplecticTransfer.right_of_mod μ fun g => ?_
  rw [← pr_coe_G1 hA g]
  obtain ⟨⟨⟨a, b⟩, c⟩, -⟩ := g
  change χ ((a, b), c) = 1
  rw [show (((a, b), c) : GA K (Fin n)) = ((a, 1), 1) * ((1, b), 1) * (1, c) by simp, map_mul, map_mul, h3,
    mul_one]
  exact (congrArg₂ (· * ·) (DFunLike.congr_fun h1 a) (DFunLike.congr_fun h2 b)).trans (by simp)
variable [LinearOrder ι]
theorem mem_of_res {V : Submodule ℂ (GA K ι → ℂ)} {s : ℂ} (hV : Cen V s) {φ : GA K ι → ℂ}
    (h1 : ∀ t g, φ (aa t * g) = Complex.exp (s * t) * φ g) (h2 : res1 φ ∈ V.map res1) : φ ∈ V := by
  obtain ⟨ψ, h, e⟩ := h2
  suffices φ = ψ from this ▸ h
  ext g
  rw [eq_splitCentre_mul_normOnePart hA g, h1, aa, hV ψ h]
  exact congrArg _ (congrFun e _).symm
omit hA in
instance Γ1_count : Countable (Γ1 K ι) := by
  have : Countable (Matrix ι ι K) := inferInstanceAs (Countable (ι → ι → K))
  have : Countable (GL ι K) := (Units.val_injective (α := Matrix ι ι K)).countable
  have : Countable (rationalToAdelicGL₄ K ι).range := (Set.countable_range _).to_subtype
  exact Function.Injective.countable (f := fun x : Γ1 K ι => (⟨x.1.1, x.2⟩ : (rationalToAdelicGL₄ K ι).range))
    fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : (rationalToAdelicGL₄ K ι).range => z.1) h))
theorem conv_mem {n : ℕ} (π : Cusp K (Fin n)) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {j : X → GA K (Fin n)}
    (hj : Continuous j) (hK : ∀ x, j x ∈ StandardMaximalCompactAdelic K n) {α : X → ℂ} (hα : Continuous α) {φ} (hφ : φ ∈ π.1) :
    (fun g => ∫ x, α x * φ (g * j x) ∂ν) ∈ π.1 := by
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, hσ, -⟩ := π.2
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup (isClosed_normOneSubgroup₂ (K := K) (ι := Fin n) hA)
  have : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
  have := normOneSubgroup_isMulRightInvariant hA μ
  refine mem_of_res hA hs (fun t g => ?_) ?_
  · simp only [aa, mul_assoc, hs φ hφ, ← integral_const_mul, mul_left_comm]
  let j' : X → G1 K (Fin n) := fun x => ⟨j x, KA_le_G1 hA (hK x)⟩
  have c : Continuous j' := hj.subtype_mk _
  have m : res1 φ ∈ π.1.map res1 := ⟨φ, hφ, rfl⟩
  refine SymplecticTransfer.WhittakerL2Bounds.conv_mem (ν := ν) (j := j') hD c.measurable
    (hα.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun C hC => ?_) hσ m
  obtain ⟨B, hB⟩ := (hC.mul (isCompact_range c)).exists_bound_of_continuousOn (hσ.1 m).1.continuousOn
  exact ⟨B, fun g hg x _ => hB _ (Set.mul_mem_mul hg ⟨x, rfl⟩)⟩
end AutomorphicRepresentationsGL.Loc
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev MM (ι : Type) := ι → ι → ℝ
theorem expG_val (X : Matrix ι ι ℝ) (t : ℝ) : (matrixExpGL X t).val = NormedSpace.exp (t • X) := rfl
theorem expG_add (X : Matrix ι ι ℝ) (s t : ℝ) : matrixExpGL X (s + t) = matrixExpGL X s * matrixExpGL X t := Units.ext (by
  rw [Units.val_mul, expG_val, expG_val, expG_val, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _))
theorem expG_zero (X : Matrix ι ι ℝ) : matrixExpGL X 0 = 1 := Units.ext (by simp [expG_val])
theorem expG_neg (X : Matrix ι ι ℝ) (t : ℝ) : matrixExpGL X (-t) = (matrixExpGL X t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← expG_add, neg_add_cancel, expG_zero])
def mv : Matrix ι ι ℝ →ₗ[ℝ] MM ι where
  toFun m a b := m a b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
open scoped Matrix.Norms.Operator in
theorem exp_der (X : Matrix ι ι ℝ) (s : ℝ) :
    HasDerivAt (fun t => mv (matrixExpGL X t).val) (mv ((matrixExpGL X s).val * X)) s :=
  hasDerivAt_exp_smul_const X s
theorem exp_cont (X : Matrix ι ι ℝ) : Continuous (matrixExpGL X) := by
  have c' : Continuous fun t => mv (matrixExpGL X t).val :=
    continuous_iff_continuousAt.2 fun s => (exp_der X s).continuousAt
  have c : Continuous fun t => (matrixExpGL X t).val := c'
  refine Units.continuous_iff.2 ⟨c, (c.comp continuous_neg).congr fun t => ?_⟩
  simp [expG_neg]
theorem expG_conj (k : GL ι ℝ) (X : Matrix ι ι ℝ) (t : ℝ) :
    matrixExpGL (k.val * X * (k⁻¹).val) t = k * matrixExpGL X t * k⁻¹ := Units.ext (by
  rw [Units.val_mul, Units.val_mul, expG_val, expG_val, ← Matrix.exp_units_conj]; simp)
def lr (A B : Matrix ι ι ℝ) : MM ι →L[ℝ] MM ι := LinearMap.toContinuousLinearMap
  (mv ∘ₗ (LinearMap.mulLeftRight ℝ (A, B)) ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap)
theorem lr_ap (A B x : Matrix ι ι ℝ) : lr A B (mv x) = mv (A * x * B) := rfl
theorem exp_eq {X : Matrix ι ι ℝ} {γ : ℝ → Matrix ι ι ℝ} (h0 : γ 0 = 1)
    (h : ∀ s a b, HasDerivAt (fun t => γ t a b) ((γ s * X) a b) s) (t : ℝ) : (matrixExpGL X t).val = γ t := by
  have d (a b s) : HasDerivAt (fun t => (γ t * (matrixExpGL X (-t)).val) a b) 0 s := by
    have e (c) : HasDerivAt (fun t => (matrixExpGL X (-t)).val c b) (((matrixExpGL X (-s)).val * X) c b * (-1)) s :=
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 (exp_der X (-s)) c) b).comp s (hasDerivAt_neg s)
    have cm : (matrixExpGL X (-s)).val * X = X * (matrixExpGL X (-s)).val :=
      (((Commute.refl X).smul_left (-s)).exp_left).eq
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (h s a c).fun_mul (e c)).congr_deriv ?_
    simp only [Finset.sum_add_distrib, mul_neg, mul_one, Finset.sum_neg_distrib, ← mul_apply, cm,
      Matrix.mul_assoc, add_neg_cancel]
  have : γ t * (matrixExpGL X (-t)).val = 1 := Matrix.ext fun a b => by
    rw [is_const_of_deriv_eq_zero (fun s => (d a b s).differentiableAt) (fun s => (d a b s).deriv) t 0]
    simp [h0, expG_zero]
  rw [expG_neg] at this
  exact (Units.mul_inv_eq_one.1 this).symm
def Om (ι : Type) [Fintype ι] [DecidableEq ι] : Set (MM ι) := {x | (Matrix.of x).det ≠ 0}
theorem isOpen_invertibleRealMatrixSet : IsOpen (Om ι) := isOpen_ne_fun (continuous_id.matrix_det) continuous_const
theorem mv_mem_Om (g : GL ι ℝ) : mv g.val ∈ Om ι := g.det_ne_zero
def Rep (f : GL ι ℝ → ℂ) (F : MM ι → ℂ) : Prop := ContDiffOn ℝ ∞ F (Om ι) ∧ ∀ g, f g = F (mv g.val)
theorem Rep.at {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (g : GL ι ℝ) : ContDiffAt ℝ ∞ F (mv g.val) :=
  h.1.contDiffAt (isOpen_invertibleRealMatrixSet.mem_nhds (mv_mem_Om g))
theorem Rep.hf {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (g : GL ι ℝ) :
    HasFDerivAt F (fderiv ℝ F (mv g.val)) (mv g.val) :=
  ((h.at g).differentiableAt (by simp)).hasFDerivAt
abbrev LieDerivativeGL (X : Matrix ι ι ℝ) (f : GL ι ℝ → ℂ) : GL ι ℝ → ℂ := lieDerivativeAlong (MonoidHom.id _) X f
theorem curve (g g' : GL ι ℝ) (X : Matrix ι ι ℝ) :
    HasDerivAt (fun t => mv (g * matrixExpGL X t * g').val) (mv (g.val * X * g'.val)) 0 := by
  have := (lr g.val g'.val).hasFDerivAt.comp_hasDerivAt 0 (exp_der X 0)
  rw [expG_zero, Units.val_one, Matrix.one_mul] at this
  exact this
theorem Rep.der {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (g g' : GL ι ℝ) (X : Matrix ι ι ℝ) :
    HasDerivAt (fun t => f (g * matrixExpGL X t * g')) (fderiv ℝ F (mv (g * g').val) (mv (g.val * X * g'.val))) 0 := by
  simp only [h.2]
  exact HasFDerivAt.comp_hasDerivAt_of_eq 0 (h.hf (g * g')) (curve g g' X) (by rw [expG_zero, mul_one])
theorem Rep.lieDerivativeGL_eq_fderiv {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (X : Matrix ι ι ℝ) (g) :
    LieDerivativeGL X f g = fderiv ℝ F (mv g.val) (mv (g.val * X)) := by
  have := (h.der g 1 X).deriv
  simp only [mul_one, Units.val_one] at this
  exact this
theorem Rep.ld {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (X : Matrix ι ι ℝ) :
    Rep (LieDerivativeGL X f) fun x => fderiv ℝ F x (lr 1 X x) :=
  ⟨(h.1.fderiv_of_isOpen isOpen_invertibleRealMatrixSet (m := ∞) (by simp)).clm_apply (lr 1 X).contDiff.contDiffOn, fun g => by
    simp only [h.lieDerivativeGL_eq_fderiv, lr_ap, one_mul]⟩
theorem fd2 {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (L : MM ι →L[ℝ] MM ι) (g : GL ι ℝ) (v) :
    fderiv ℝ (fun x => fderiv ℝ F x (L x)) (mv g.val) v =
      fderiv ℝ (fderiv ℝ F) (mv g.val) v (L (mv g.val)) + fderiv ℝ F (mv g.val) (L v) := by
  rw [fderiv_clm_apply (((h.at g).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))
    L.differentiableAt, L.fderiv]
  simp [add_comm]
theorem Rep.ld2 {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (X Y : Matrix ι ι ℝ) (g) :
    LieDerivativeGL X (LieDerivativeGL Y f) g = fderiv ℝ (fderiv ℝ F) (mv g.val) (mv (g.val * X)) (mv (g.val * Y)) +
      fderiv ℝ F (mv g.val) (mv (g.val * X * Y)) := by
  rw [(h.ld Y).lieDerivativeGL_eq_fderiv, fd2 h]; simp only [lr_ap, one_mul]
theorem Rep.symm {f : GL ι ℝ → ℂ} {F} (h : Rep f F) (g : GL ι ℝ) (v w) :
    fderiv ℝ (fderiv ℝ F) (mv g.val) v w = fderiv ℝ (fderiv ℝ F) (mv g.val) w v :=
  ((h.at g).isSymmSndFDerivAt (by simp)).eq v w
variable {f f' : GL ι ℝ → ℂ}
theorem hasDerivAt_lieDerivativeGL (h : SmoothG f) (X : Matrix ι ι ℝ) (g) :
    HasDerivAt (fun t => f (g * matrixExpGL X t)) (LieDerivativeGL X f g) 0 := by
  obtain ⟨F, h⟩ := h
  have := Rep.der h g 1 X
  simp only [mul_one] at this
  exact this.differentiableAt.hasDerivAt
theorem smoothG_LD (h : SmoothG f) (X : Matrix ι ι ℝ) : SmoothG (LieDerivativeGL X f) := let ⟨_, h⟩ := h; ⟨_, Rep.ld h X⟩
theorem continuous_of_smoothG₃ (h : SmoothG f) : Continuous f := by
  obtain ⟨F, h⟩ := h
  rw [funext h.2]
  have c : Continuous fun g : GL ι ℝ => g.val := Units.continuous_val
  exact h.1.continuousOn.comp_continuous (f := fun g : GL ι ℝ => mv g.val) c mv_mem_Om
theorem smoothG_rightTranslate_real (h : SmoothG f) (k : GL ι ℝ) : SmoothG (SymplecticTransfer.rt k f) := by
  obtain ⟨F, h⟩ := h
  let L := lr (1 : Matrix ι ι ℝ) k.val
  refine ⟨F ∘ L, h.1.comp L.contDiff.contDiffOn fun x hx => ?_, fun g => ?_⟩
  · have e (m : Matrix ι ι ℝ) (hm : m.det ≠ 0) : (1 * m * k.val).det ≠ 0 := by
      rw [one_mul, det_mul]; exact mul_ne_zero hm k.det_ne_zero
    exact e (of x) hx
  · show f (g * k) = F (mv (1 * g.val * k.val))
    rw [h.2, Matrix.one_mul]; rfl
def SmoothFunctionsGL (ι : Type) [Fintype ι] [DecidableEq ι] : Submodule ℂ (GL ι ℝ → ℂ) where
  carrier := {f | SmoothG f}
  zero_mem' := ⟨0, contDiffOn_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F + G, a.add c, fun g => by simp [b, d]⟩
  smul_mem' := fun c _ ⟨F, a, b⟩ => ⟨c • F, a.const_smul c, fun g => by simp [b]⟩
theorem lieDerivativeGL_add (h : SmoothG f) (h' : SmoothG f') (X : Matrix ι ι ℝ) : LieDerivativeGL X (f + f') = LieDerivativeGL X f + LieDerivativeGL X f' :=
  funext fun g => ((hasDerivAt_lieDerivativeGL h X g).add (hasDerivAt_lieDerivativeGL h' X g)).deriv
theorem lieDerivativeGL_smul₂ (h : SmoothG f) (c : ℂ) (X : Matrix ι ι ℝ) : LieDerivativeGL X (c • f) = c • LieDerivativeGL X f :=
  funext fun g => ((hasDerivAt_lieDerivativeGL h X g).const_smul c).deriv
theorem lieDerivativeGL_zero (X : Matrix ι ι ℝ) : LieDerivativeGL X (0 : GL ι ℝ → ℂ) = 0 := funext fun g => by simp [lieDerivativeAlong]
theorem LD_add_left (h : SmoothG f) (X Y : Matrix ι ι ℝ) : LieDerivativeGL (X + Y) f = LieDerivativeGL X f + LieDerivativeGL Y f := by
  obtain ⟨F, h⟩ := h
  ext g
  simp only [Pi.add_apply, Rep.lieDerivativeGL_eq_fderiv h, Matrix.mul_add, map_add]
theorem LD_smul_left (h : SmoothG f) (c : ℝ) (X : Matrix ι ι ℝ) : LieDerivativeGL (c • X) f = (c : ℂ) • LieDerivativeGL X f := by
  obtain ⟨F, h⟩ := h
  ext g
  simp only [Pi.smul_apply, Rep.lieDerivativeGL_eq_fderiv h, Matrix.mul_smul, map_smul]
  rfl
theorem LD_LD_commutator (h : SmoothG f) (X Y : Matrix ι ι ℝ) :
    LieDerivativeGL X (LieDerivativeGL Y f) = LieDerivativeGL Y (LieDerivativeGL X f) + LieDerivativeGL (X * Y - Y * X) f := by
  obtain ⟨F, h⟩ := h
  ext g
  simp only [Pi.add_apply, Rep.ld2 h, Rep.lieDerivativeGL_eq_fderiv h (X * Y - Y * X), Matrix.mul_sub, ← Matrix.mul_assoc, map_sub]
  rw [Rep.symm h g (mv (g.val * X))]
  ring
theorem rt_LD_eq_LD_conj (k : GL ι ℝ) (X : Matrix ι ι ℝ) (f : GL ι ℝ → ℂ) :
    SymplecticTransfer.rt k (LieDerivativeGL X f) = LieDerivativeGL (k.val * X * (k⁻¹).val) (SymplecticTransfer.rt k f) := by
  ext g; simp only [SymplecticTransfer.rt, lieDerivativeAlong, expG_conj]; simp [mul_assoc]
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev G2R := GL (Fin 2) ℝ
def UpperNilpotentMatrix : M2 := !![0, 1; 0, 0]
def LowerNilpotentMatrix : M2 := !![0, 0; 1, 0]
def HalfCartanMatrixElement : M2 := !![1 / 2, 0; 0, -1 / 2]
def RotationGeneratorMatrix : M2 := !![0, 1; -1, 0]
def SymmetricSwapMatrix : M2 := !![0, 1; 1, 0]
theorem exp_N (t : ℝ) : (matrixExpGL UpperNilpotentMatrix t).val = !![1, t; 0, 1] := by
  refine exp_eq (γ := fun t => !![1, t; 0, 1]) (by simp [one_fin_two]) (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [UpperNilpotentMatrix, hasDerivAt_const, hasDerivAt_id']
theorem exp_W (t : ℝ) : (matrixExpGL RotationGeneratorMatrix t).val = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  refine exp_eq (γ := fun t => !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]) (by simp [one_fin_two])
    (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [RotationGeneratorMatrix, Real.hasDerivAt_cos, Real.hasDerivAt_sin]
  exact (Real.hasDerivAt_sin s).neg
theorem exp_D (p q t : ℝ) : (matrixExpGL !![p, 0; 0, q] t).val = !![Real.exp (t * p), 0; 0, Real.exp (t * q)] := by
  refine exp_eq (γ := fun t => !![Real.exp (t * p), 0; 0, Real.exp (t * q)]) (by simp [one_fin_two])
    (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [hasDerivAt_const] <;>
  simpa using (hasDerivAt_mul_const _).exp
def LeftEq (f : G2R → ℂ) (Y : M2) (c : ℂ) : Prop := ∀ (t : ℝ) g, f (matrixExpGL Y t * g) = Complex.exp (t * c) * f g
variable {f : G2R → ℂ} {F : MM (Fin 2) → ℂ}
theorem fderiv_left_mul_eq_of_leftEq (h : Rep f F) {Y c} (e : LeftEq f Y c) (g : G2R) :
    fderiv ℝ F (mv g.val) (mv (Y * g.val)) = c * f g := by
  have a := h.der 1 g Y
  simp only [one_mul, Units.val_one, e _ g] at a
  have b : HasDerivAt (fun t : ℝ => Complex.exp (t * c) * f g) (c * f g) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp).mul_const (f g)
  exact a.unique b
theorem second_fderiv_left_mul_eq_of_leftEq (h : Rep f F) {Y c} (e : LeftEq f Y c) (g : G2R) (Z : M2) :
    fderiv ℝ (fderiv ℝ F) (mv g.val) (mv (Z * g.val)) (mv (Y * g.val)) + fderiv ℝ F (mv g.val) (mv (Y * Z * g.val))
      = c * fderiv ℝ F (mv g.val) (mv (Z * g.val)) := by
  have a := fd2 h (lr Y 1) g (mv (Z * g.val))
  simp only [lr_ap, mul_one, ← Matrix.mul_assoc] at a
  have b : (fun x => fderiv ℝ F x (lr Y 1 x)) =ᶠ[𝓝 (mv g.val)] fun x => c • F x := by
    filter_upwards [isOpen_invertibleRealMatrixSet.mem_nhds (mv_mem_Om g)] with x hx
    have := fderiv_left_mul_eq_of_leftEq h e (GeneralLinearGroup.mkOfDetNeZero (of x) hx)
    rw [h.2, ← mul_one (Y * _), ← lr_ap] at this
    exact this
  rw [← a, b.fderiv_eq, ((h.hf g).fun_const_smul c).fderiv]; rfl
theorem bil (B : MM (Fin 2) →L[ℝ] MM (Fin 2) →L[ℝ] ℂ) (x y : M2) : B (mv x) (mv y) =
    ∑ a, ∑ b, ∑ c, ∑ d, (x a b : ℂ) * y c d * B (mv (single a b 1)) (mv (single c d 1)) := by
  have e (x : M2) : x = ∑ a, ∑ b, x a b • single a b (1 : ℝ) := by
    simpa using matrix_eq_sum_single x
  conv_lhs => rw [e x, e y]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    Complex.real_smul, Fin.sum_univ_two, map_add, ContinuousLinearMap.add_apply]
  ring
def CasimirGL2 (f : G2R → ℂ) : G2R → ℂ :=
  LieDerivativeGL HalfCartanMatrixElement (LieDerivativeGL HalfCartanMatrixElement f) + (1 / 2 : ℂ) • (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL LowerNilpotentMatrix f) + LieDerivativeGL LowerNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix f))
theorem casimir (hf : SmoothG f) {a z : ℂ} (hN : LeftEq f UpperNilpotentMatrix 0) (hA : LeftEq f HalfCartanMatrixElement a) (hZ : LeftEq f 1 z) :
    CasimirGL2 f = (a ^ 2 - a) • f := by
  obtain ⟨F, h⟩ := hf
  have h : Rep f F := h
  ext g
  have t : ∀ B : MM (Fin 2) →L[ℝ] MM (Fin 2) →L[ℝ] ℂ, B (mv (g.val * HalfCartanMatrixElement)) (mv (g.val * HalfCartanMatrixElement)) +
      1 / 2 * (B (mv (g.val * UpperNilpotentMatrix)) (mv (g.val * LowerNilpotentMatrix)) + B (mv (g.val * LowerNilpotentMatrix)) (mv (g.val * UpperNilpotentMatrix))) =
      B (mv (HalfCartanMatrixElement * g.val)) (mv (HalfCartanMatrixElement * g.val)) +
      1 / 2 * (B (mv (UpperNilpotentMatrix * g.val)) (mv (LowerNilpotentMatrix * g.val)) + B (mv (LowerNilpotentMatrix * g.val)) (mv (UpperNilpotentMatrix * g.val))) := fun B => by
    simp only [bil B (_ * _)]
    simp [Fin.sum_univ_two, mul_apply, HalfCartanMatrixElement, UpperNilpotentMatrix, LowerNilpotentMatrix]
    ring
  have t := t (fderiv ℝ (fderiv ℝ F) (mv g.val))
  have a1 := fderiv_left_mul_eq_of_leftEq h hA g
  have z1 := fderiv_left_mul_eq_of_leftEq h hZ g
  have a2 := second_fderiv_left_mul_eq_of_leftEq h hA g HalfCartanMatrixElement
  have n2 := second_fderiv_left_mul_eq_of_leftEq h hN g LowerNilpotentMatrix
  have s := h.symm g (mv (UpperNilpotentMatrix * g.val)) (mv (LowerNilpotentMatrix * g.val))
  have AA : HalfCartanMatrixElement * HalfCartanMatrixElement = (1 / 4 : ℝ) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, mul_apply]
  have NM : UpperNilpotentMatrix * LowerNilpotentMatrix = HalfCartanMatrixElement + (1 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, UpperNilpotentMatrix, LowerNilpotentMatrix, mul_apply]
  have MN : LowerNilpotentMatrix * UpperNilpotentMatrix = -HalfCartanMatrixElement + (1 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, UpperNilpotentMatrix, LowerNilpotentMatrix, mul_apply]
  simp only [CasimirGL2, Pi.add_apply, Pi.smul_apply, h.ld2, smul_eq_mul, Matrix.mul_assoc, AA, NM, MN, add_mul,
    mul_add g.val, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, map_add, map_neg, map_smul, one_mul, mul_one,
    Complex.real_smul] at *
  push_cast at *
  linear_combination t + a2 + n2 + 1 / 2 * s + (a - 1) * a1
theorem realChar_exp (e : ℕ) (u : ℂ) (x : ℝ) : chR e u (Real.exp x) = Complex.exp (x * u) := by
  simp [chR, Real.exp_pos, abs_of_pos, Complex.cpow_def_of_ne_zero, ← Complex.ofReal_exp,
    ← Complex.ofReal_log (Real.exp_pos x).le]
theorem leftEq_diagonal_of_mem_prin {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) (p q : ℝ) :
    LeftEq f !![p, 0; 0, q] (p * (u 0 + 1 / 2) + q * (u 1 - 1 / 2)) := fun t g => by
  rw [h.2.2 _ _ (by
    intro i j; rw [exp_D]; fin_cases i <;> fin_cases j <;> simp), exp_D]
  have c (x : ℝ) (w : ℂ) : ((‖Real.exp x‖ : ℝ) : ℂ) ^ w = Complex.exp (x * w) := by
    simpa [chR] using realChar_exp 0 w x
  simp only [Fin.prod_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, realChar_exp, c,
    ← Complex.exp_add]
  congr 2
  simp [rhoB]
  ring
theorem cas_eq_smul_of_mem_prin {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) :
    CasimirGL2 f = (((u 0 - u 1) / 2) ^ 2 - 1 / 4) • f := by
  rw [casimir h.1 (fun t g => ?_) (leftEq_diagonal_of_mem_prin h _ _) (one_fin_two (α := ℝ) ▸ leftEq_diagonal_of_mem_prin h 1 1)]
  · congr 1; push_cast; ring
  · rw [h.2.2 _ _ (by intro i j; rw [exp_N]; fin_cases i <;> fin_cases j <;> simp), exp_N]
    simp [chR]
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : GL ι ℝ → ℂ}
theorem finiteUnder_of_translates_mem {H : Type} [Group H] {S : Set H} {f : H → ℂ} (W : Submodule ℂ (H → ℂ)) [FiniteDimensional ℂ W]
    (h : ∀ k ∈ S, SymplecticTransfer.rt k f ∈ W) : IsRightTranslationFinite S f :=
  Submodule.finiteDimensional_of_le (Submodule.span_le.2 (by rintro _ ⟨k, a, rfl⟩; exact h k a))
theorem rightTranslate_mem_span_image {H : Type} [Group H] {S : Set H} (f : H → ℂ) {k} (h : k ∈ S) :
    SymplecticTransfer.rt k f ∈ Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' S) := Submodule.subset_span ⟨k, h, rfl⟩
def lieDerivLinearInFunction (X : Matrix ι ι ℝ) : SmoothFunctionsGL ι →ₗ[ℂ] (GL ι ℝ → ℂ) where
  toFun f := LieDerivativeGL X f.1
  map_add' a b := lieDerivativeGL_add a.2 b.2 X
  map_smul' c a := lieDerivativeGL_smul₂ a.2 c X
def lieDerivLinearInMatrix (h : SmoothG f) : Matrix ι ι ℝ →ₗ[ℝ] (GL ι ℝ → ℂ) where
  toFun X := LieDerivativeGL X f
  map_add' := LD_add_left h
  map_smul' := LD_smul_left h
theorem finiteUnder_lieDerivativeGL (h : SmoothG f) (hk : IsRightTranslationFinite (UnitaryMaximalCompact ℝ ι : Set _) f) (X) : IsRightTranslationFinite (UnitaryMaximalCompact ℝ ι : Set _) (LieDerivativeGL X f) := by
  let U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (UnitaryMaximalCompact ℝ ι : Set _))
  have : FiniteDimensional ℂ U := hk
  have le : U ≤ SmoothFunctionsGL ι := Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; exact smoothG_rightTranslate_real h k)
  have : FiniteDimensional ℂ (U.comap (SmoothFunctionsGL ι).subtype) := (Submodule.comapSubtypeEquivOfLe le).symm.finiteDimensional
  refine finiteUnder_of_translates_mem (⨆ p : ι × ι, (U.comap (SmoothFunctionsGL ι).subtype).map (lieDerivLinearInFunction (single p.1 p.2 1))) fun k hk => ?_
  rw [rt_LD_eq_LD_conj]
  generalize k.val * X * (k⁻¹).val = Y
  have e : Y = ∑ a, ∑ b, Y a b • single a b (1 : ℝ) := by simpa using matrix_eq_sum_single Y
  have := congrArg (lieDerivLinearInMatrix (smoothG_rightTranslate_real h k)) e
  simp only [map_sum, map_smul] at this
  show lieDerivLinearInMatrix (smoothG_rightTranslate_real h k) Y ∈ _
  rw [this]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_of_tower_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (a, b) ⟨⟨_, smoothG_rightTranslate_real h k⟩, rightTranslate_mem_span_image f hk, rfl⟩
end gen
variable {n : ℕ} {χ : Fin n → ℝ → ℂ}
def RealPrincipalSeriesSubmodule (χ : Fin n → ℝ → ℂ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := principalSeriesKFinite χ
  zero_mem' := ⟨(SmoothFunctionsGL _).zero_mem, finiteUnder_of_translates_mem ⊥ fun _ _ => rfl, by simp⟩
  add_mem' := fun {f g} a b => ⟨(SmoothFunctionsGL _).add_mem a.1 b.1, by
    have := a.2.1; have := b.2.1
    unfold IsRightTranslationFinite at *
    exact finiteUnder_of_translates_mem (_ ⊔ _) fun k hk => Submodule.add_mem_sup (rightTranslate_mem_span_image f hk) (rightTranslate_mem_span_image g hk),
    fun x y h => by simp [a.2.2 x y h, b.2.2 x y h, mul_add]⟩
  smul_mem' := fun c f a => ⟨(SmoothFunctionsGL _).smul_mem c a.1, by
    have := a.2.1
    unfold IsRightTranslationFinite at *
    exact finiteUnder_of_translates_mem _ fun k hk => Submodule.smul_mem _ c (rightTranslate_mem_span_image f hk),
    fun x y h => by simp [a.2.2 x y h, mul_left_comm]⟩
theorem rightTranslate_mem_principalSeries_real {f} (h : f ∈ principalSeriesKFinite χ) {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) : SymplecticTransfer.rt k f ∈ principalSeriesKFinite χ :=
  ⟨smoothG_rightTranslate_real h.1 k, by
    have := h.2.1
    unfold IsRightTranslationFinite at *
    refine finiteUnder_of_translates_mem (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _))) fun k' hk' => ?_
    convert rightTranslate_mem_span_image f (S := (UnitaryMaximalCompact ℝ (Fin n) : Set _)) (mul_mem hk' hk) using 1
    ext g; simp [SymplecticTransfer.rt, mul_assoc],
   fun b g hb => by simpa only [SymplecticTransfer.rt, mul_assoc] using h.2.2 b (g * k) hb⟩
theorem LD_mem_prin₂ {f} (h : f ∈ principalSeriesKFinite χ) (X) : LieDerivativeGL X f ∈ principalSeriesKFinite χ :=
  ⟨smoothG_LD h.1 X, finiteUnder_lieDerivativeGL h.1 h.2.1 X, fun b g hb => by
    simp only [lieDerivativeAlong, mul_assoc, h.2.2 b _ hb, deriv_const_mul_field]⟩
theorem std_le (β : SymplecticTransfer.Blocks n) (φ ε) : realStandardModule β φ ε ≤ RealPrincipalSeriesSubmodule (realInducingCharacter β φ ε) :=
  Submodule.span_le.2 fun _ h => h.1
abbrev rot (θ : ℝ) : G2R := matrixExpGL RotationGeneratorMatrix θ
theorem isRot (θ) : IsRot 0 1 θ (rot θ) := fun i j => by
  rw [exp_W]; fin_cases i <;> fin_cases j <;> simp
theorem fourier_integral_lieDerivativeGL_eq_zero {f : G2R → ℂ} (h : SmoothG f) {e : ℝ → ℂ} (he : Continuous e)
    (h0 : ∀ g, ∫ θ in (0 : ℝ)..2 * Real.pi, f (rot θ * g) * e θ = 0) (X g) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, LieDerivativeGL X f (rot θ * g) * e θ = 0 := by
  have c1 := continuous_of_smoothG₃ h
  have c2 := continuous_of_smoothG₃ (smoothG_LD h X)
  have c3 := exp_cont X
  have c4 := exp_cont RotationGeneratorMatrix
  have c : Continuous fun p : ℝ × ℝ => LieDerivativeGL X f (rot p.2 * g * matrixExpGL X p.1) * e p.2 := by fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))
    ).exists_bound_of_continuousOn c.continuousOn
  have d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0)
    (b := 2 * Real.pi) (F := fun t θ => f (rot θ * g * matrixExpGL X t) * e θ)
    (F' := fun t θ => LieDerivativeGL X f (rot θ * g * matrixExpGL X t) * e θ) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun θ a t b => hB (t, θ) ⟨b, Set.uIoc_subset_uIcc a⟩) intervalIntegrable_const
    (.of_forall fun θ _ t _ => (Der.at (expG_add X) (hasDerivAt_lieDerivativeGL h X) _ t).mul_const _)).2
  simp only [mul_assoc (rot _), h0, expG_zero, mul_one] at d
  exact d.unique (hasDerivAt_const _ _)
theorem isLieKModule_realStandardModule (β : SymplecticTransfer.Blocks 2) (φ ε) : IsGK (realStandardModule β φ ε) := fun f hf => by
  have p := std_le β φ ε hf
  refine ⟨p.1, p.2.1, fun k hk => ?_, fun X => ?_⟩
  · clear p
    induction hf using Submodule.span_induction with
    | mem f h => exact Submodule.subset_span ⟨rightTranslate_mem_principalSeries_real h.1 hk, fun a b c x h1 h2 h3 r hr m g hm => by
        simpa only [SymplecticTransfer.rt, mul_assoc] using h.2 a b c x h1 h2 h3 r hr m (g * k) hm⟩
    | zero => exact zero_mem _
    | add a b _ _ x y => exact add_mem x y
    | smul c a _ x => exact Submodule.smul_mem _ c x
  · clear p
    induction hf using Submodule.span_induction with
    | mem f h =>
      refine Submodule.subset_span ⟨LD_mem_prin₂ h.1 X, fun a b c x h1 h2 h3 r hr m g hm => ?_⟩
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
      obtain rfl : r = rot := funext fun θ => Units.ext (Matrix.ext fun i j => (hr θ i j).trans (isRot θ i j).symm)
      exact fourier_integral_lieDerivativeGL_eq_zero h.1.1 (by fun_prop) (fun g => h.2 _ _ c x h1 h2 h3 _ hr m g hm) X g
    | zero => show LieDerivativeGL X _ ∈ _; rw [lieDerivativeGL_zero]; exact zero_mem _
    | add a b a' b' x y => 
      show LieDerivativeGL X _ ∈ _; rw [lieDerivativeGL_add (std_le _ _ _ a').1 (std_le _ _ _ b').1]; exact add_mem x y
    | smul c a a' x => 
      show LieDerivativeGL X _ ∈ _; rw [lieDerivativeGL_smul₂ (std_le _ _ _ a').1]; exact Submodule.smul_mem _ c x
theorem exists_mul_cos_add_mul_sin_eq_zero (p q : ℝ) : ∃ θ, p * Real.cos θ + q * Real.sin θ = 0 := by
  refine ⟨Complex.arg ⟨q, -p⟩, ?_⟩
  by_cases h : (⟨q, -p⟩ : ℂ) = 0
  · have := Complex.ext_iff.1 h; simp at this; simp [this]
  · rw [Complex.cos_arg h, Complex.sin_arg]; simp only []; ring
def NoFix (f : G2R → ℂ) : Prop := ∀ g, ∫ θ in (0 : ℝ)..2 * Real.pi, f (g * rot θ) = 0
theorem std_nofix {β : SymplecticTransfer.Blocks 2} {φ ε c x} (h1 : β.blk 0 = β.blk 1) (h2 : φ (β.blk 0) = (.inr c, x))
    {f} (hf : f ∈ realStandardModule β φ ε) : NoFix f := fun g => by
  have ci {f} (h : f ∈ realStandardModule β φ ε) : IntervalIntegrable (fun θ => f (g * rot θ)) volume 0 (2 * Real.pi) :=
    ((continuous_of_smoothG₃ (std_le _ _ _ h).1).comp (continuous_const.mul (exp_cont RotationGeneratorMatrix))).intervalIntegrable _ _
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨t, ht⟩ := exists_mul_cos_add_mul_sin_eq_zero (g.val 1 0) (-g.val 1 1)
    have e (θ) : g * rot θ = g * rot t * (rot θ * rot (-t)) := by
      rw [mul_assoc, ← expG_add, ← expG_add]; congr 2; ring
    have := h.2 0 1 c x (by simp) h1 h2 rot isRot 0 (rot (-t)) (by simp)
    have b : (g * rot t).val.BlockTriangular id := fun i j => by
      rw [Units.val_mul, exp_W]
      fin_cases i <;> fin_cases j <;> simp [mul_apply]
      linarith
    simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at this
    rw [funext fun θ => (congrArg f (e θ)).trans (h.1.2.2 _ _ b)]
    simp only [intervalIntegral.integral_const_mul, this, mul_zero]
  | zero => simp
  | add a b a' b' x y => simp only [Pi.add_apply]; rw [intervalIntegral.integral_add (ci a') (ci b'), x, y, add_zero]
  | smul c a a' x => simp [x]
end AutomorphicRepresentationsGL.CM
end
end
