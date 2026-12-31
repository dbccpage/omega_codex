import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.JacquetLanglands
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FiniteLevels
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.EpsilonStability
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.ScholzeTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.PrincipalSeriesHecke
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup UnitaryTraceComparison Filter Matrix
open AutomorphicRepresentationsGL (IdeleGroup₃ principalIdele₂ aI localIdeleEmbedding₂ adelicDet Hecke I1)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Loc
def Lam : Subgroup (Multiplicative ℝ) := (AddSubgroup.zmultiples (Real.log 2)).toSubgroup
instance : IsClosed (Lam : Set (Multiplicative ℝ)) := AddSubgroup.isClosed_of_discrete (U := AddSubgroup.zmultiples (Real.log 2))
instance : CompactSpace (Multiplicative ℝ ⧸ Lam) := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨((isCompact_Icc (a := (0 : ℝ)) (b := Real.log 2)).image
      (f := fun t => (QuotientGroup.mk (Multiplicative.ofAdd t) : Multiplicative ℝ ⧸ Lam))
      (QuotientGroup.continuous_mk.comp continuous_ofAdd)).of_isClosed_subset isClosed_univ fun q _ => ?_⟩
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨toIcoMod l 0 τ.toAdd, Set.Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico l 0 τ.toAdd),
    QuotientGroup.eq.2 ⟨toIcoDiv l 0 τ.toAdd, by
      show _ = -toIcoMod l 0 τ.toAdd + τ.toAdd
      rw [toIcoMod]; ring⟩⟩
def aH {E : Type} [Field E] [NumberField E] : Multiplicative ℝ →* IdeleGroup₃ E := MonoidHom.mk' (fun t => aI t.toAdd) fun a b => AutomorphicRepresentationsGL.archimedeanScalarIdele_add _ _
theorem exists_scalar_rightTranslate {E : Type} [Field E] [NumberField E] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] {D σ} (hD : IsFundamentalDomain Γ D μ) (h : SymplecticTransfer.CuspRep Γ ∅ μ D σ) (s : IdeleGroup₃ E →* H)
    (hs : Continuous s) (hc0 : ∀ a b : H, a * b = b * a) (hr : ∀ a, s (principalIdele₂ E a) ∈ Γ) (ht : ∀ k : ℤ, s (aI (k * Real.log 2)) ∈ Γ) (z) :
    ∃ c : ℂ, ∀ φ ∈ σ, SymplecticTransfer.rt (s z) φ = c • φ := by
    have d : (AutomorphicRepresentationsGL.dK E : ℝ) ≠ 0 := by exact_mod_cast (AutomorphicRepresentationsGL.dK_pos (K := E)).ne'
    set t := Real.log (AutomorphicRepresentationsGL.abI z) / AutomorphicRepresentationsGL.dK E
    obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.central_scalar hD h (s.comp (I1 E).subtype) (hs.comp continuous_subtype_val)
      (fun a g => hc0 _ _) (AutomorphicRepresentationsGL.Λ1 E) (by rintro x ⟨a, e⟩; exact (congrArg s e) ▸ hr a) ⟨aI (-t) * z, by
      change AutomorphicRepresentationsGL.abI _ = 1
      rw [AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, mul_neg, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (AutomorphicRepresentationsGL.ideleNorm_pos₂ _),
        inv_mul_cancel₀ (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']⟩
    obtain ⟨c', hc'⟩ := AutomorphicRepresentationsGL.central_scalar hD h (s.comp aH) (hs.comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele)
      (fun a g => hc0 _ _) Lam (by
        rintro x ⟨k, e⟩
        show s (aI x.toAdd) ∈ _
        rw [show x.toAdd = k * Real.log 2 from e.symm.trans (zsmul_eq_mul _ _)]; exact ht k) (Multiplicative.ofAdd t)
    refine ⟨c' * c, fun φ m => funext fun g => ?_⟩
    have a := congrFun (hc φ m) (g * s (aI t))
    have b := congrFun (hc' φ m) g
    change φ (g * s (aI t) * s (aI (-t) * z)) = c * φ (g * s (aI t)) at a
    change φ (g * s (aI t)) = c' * φ g at b
    rw [mul_assoc, ← map_mul, AutomorphicRepresentationsGL.aI_neg_eq_inv, mul_inv_cancel_left, b] at a
    exact a.trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (hd : Module.finrank E B = 1 ^ 2) (A : Arch 1 (E := E) B)
include hd
theorem sjB : Function.Surjective (algebraMap E B) := fun y =>
  ((finrank_eq_one_iff_of_nonzero' (1 : B) one_ne_zero).1 hd y).imp fun a e => by rwa [Algebra.algebraMap_eq_smul_one]
def nu (R : Type) [CommRing R] [Algebra E R] : R ≃ₐ[R] R ⊗[E] B := (Algebra.TensorProduct.rid E R R).symm.trans
  (Algebra.TensorProduct.congr .refl (AlgEquiv.ofBijective (Algebra.ofId E B) ⟨(algebraMap E B).injective, sjB hd⟩))
theorem nu_eq (R : Type) [CommRing R] [Algebra E R] (a : R) : nu hd R a = a ⊗ₜ 1 := (nu hd R).commutes a
def uu (R : Type) [CommRing R] [Algebra E R] : (R ⊗[E] B)ˣ ≃* Rˣ := Units.mapEquiv (nu hd R).symm.toMulEquiv
theorem uu_val_tmul_one {R : Type} [CommRing R] [Algebra E R] (x : (R ⊗[E] B)ˣ) : (uu hd R x).val ⊗ₜ 1 = x.val :=
  (nu_eq hd R _).symm.trans ((nu hd R).apply_symm_apply _)
theorem uu_val_eq_of_tmul {R : Type} [CommRing R] [Algebra E R] {x : (R ⊗[E] B)ˣ} {a : R} (h : a ⊗ₜ 1 = x.val) : (uu hd R x).val = a :=
  (nu hd R).injective (by rw [nu_eq, nu_eq, uu_val_tmul_one, h])
theorem continuous_uu₂ (R : Type) [CommRing R] [Algebra E R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (uu hd R) :=
  Continuous.units_map (nu hd R).symm.toMulEquiv.toMonoidHom (linHomeo (nu hd R).symm.toLinearEquiv).continuous
theorem uu_prF_val (w : Pl E) (x : FiniteAdelicUnits E B) : (uu hd _ (prF w x)).val = (uu hd (Ad E) x).val w :=
  uu_val_eq_of_tmul hd (by rw [AdelicTopologyLemmas.unitsProj_val, ← uu_val_tmul_one hd x, localComponent_tmul])
theorem det_splitting_eq_uu {w : Pl E} (ψ : Spl B 1 w) (y : (LocalAlgebraAt B w)ˣ) :
    GeneralLinearGroup.det (Units.map ψ.toRingEquiv.toRingHom.toMonoidHom y : GL (Fin 1) _) = uu hd _ y := Units.ext (by
  show (ψ y.val).det = _
  rw [← uu_val_tmul_one hd y, show (uu hd _ y).val ⊗ₜ[E] (1 : B) = algebraMap _ (LocalAlgebraAt B w) (uu hd _ y).val from rfl, ψ.commutes]
  simp [Algebra.algebraMap_eq_smul_one])
omit hd in
def ar : (A.I → GL (Fin 1) ℂ) →* ((AutomorphicRepresentationsGL.RP E → ℝˣ) × (AutomorphicRepresentationsGL.CP E → ℂˣ)) := MonoidHom.mk' (fun g => (adelicDet (iA A g)).1) fun a b =>
  Prod.ext (by simp [adelicDet, iA]; rfl) (funext fun w => by
    simp only [adelicDet, iA, Prod.snd_mul, Pi.mul_apply]
    split_ifs <;> simp only [map_mul])
def th : AdelicAlgebraUnits A →* IdeleGroup₃ E := (ar A).prodMap (uu hd (Ad E)).toMonoidHom
omit hd
instance : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩
theorem infinitePlace_mk_ix₂ (w : AutomorphicRepresentationsGL.CP E) : InfinitePlace.mk (A.φ (A.ix w)) = w.1 := (A.bij.2 w.1).choose_spec
theorem bijective_ix : Function.Bijective A.ix := ⟨fun a b e => Subtype.ext (by rw [← infinitePlace_mk_ix₂ A, e, infinitePlace_mk_ix₂]),
  fun i => ⟨⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk (A.φ i))⟩, A.bij.1 (infinitePlace_mk_ix₂ A _)⟩⟩
theorem ar_snd_coe_eq_ite (g w) : ((ar A g).2 w : ℂ) = if A.φ (A.ix w) = AutomorphicRepresentationsGL.coE w then (g (A.ix w)).val 0 0 else star ((g (A.ix w)).val 0 0) := by
  show (GeneralLinearGroup.det (if _ then _ else _) : ℂˣ).val = _
  split_ifs <;> simp
theorem units_prod_ext_complexPlaces {a b : (AutomorphicRepresentationsGL.RP E → ℝˣ) × (AutomorphicRepresentationsGL.CP E → ℂˣ)} (h : ∀ w, (a.2 w : ℂ) = b.2 w) : a = b :=
  Prod.ext (Subsingleton.elim _ _) (funext fun w => Units.ext (h w))
theorem continuous_ar : Continuous (ar A) := by
  refine Continuous.prodMk (continuous_pi fun w => isEmptyElim w) (continuous_pi fun w => AutomorphicRepresentationsGL.det_cont.comp ?_)
  simp only [iA]
  split_ifs
  · exact continuous_apply _
  · exact (Continuous.units_map _ (continuous_id.matrix_map Complex.continuous_conj)).comp (continuous_apply _)
theorem bijective_ar : Function.Bijective (ar A) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun g e => funext fun i => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (bijective_ix A).2 i
    have := ar_snd_coe_eq_ite A g w
    rw [e] at this
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    split_ifs at this
    · exact this.symm
    · simpa using congrArg star this.symm
  · let e := Equiv.ofBijective _ (bijective_ix A)
    refine ⟨fun i => GeneralLinearGroup.scalar _ (if A.φ i = AutomorphicRepresentationsGL.coE (e.symm i) then z.2 (e.symm i) else star (z.2 (e.symm i))),
      units_prod_ext_complexPlaces fun w => ?_⟩
    rw [ar_snd_coe_eq_ite, show e.symm (A.ix w) = w from e.symm_apply_apply w]
    split_ifs <;> simp [GeneralLinearGroup.scalar]
include hd
theorem th_cont : Continuous (th hd A) := (continuous_ar A).prodMap (continuous_uu₂ hd _)
theorem th_bij : Function.Bijective (th hd A) := (bijective_ar A).prodMap (uu hd _).bijective
theorem th_arch (g) : th hd A (g, 1) = adelicDet (iA A g) := Prod.ext rfl (by simp [th, adelicDet, iA])
theorem th_two : th hd A (two A) = aI (Real.log 2) := Prod.ext (units_prod_ext_complexPlaces fun w => by
  refine (ar_snd_coe_eq_ite A _ w).trans ?_
  show _ = Complex.exp (Real.log 2 : ℝ)
  rw [← Complex.ofReal_exp, Real.exp_log two_pos]
  split_ifs <;> simp [two, GeneralLinearGroup.scalar]) (map_one (uu hd _))
theorem th_rat (a : Eˣ) : th hd A (rationalToAdelicUnits A (Units.map (algebraMap E B).toMonoidHom a)) = principalIdele₂ E a := by
  refine Prod.ext (units_prod_ext_complexPlaces fun w => (ar_snd_coe_eq_ite A _ w).trans ?_) (Units.ext (uu_val_eq_of_tmul hd ?_))
  · have e : ∀ i, ((rationalToAdelicUnits A (Units.map (algebraMap E B).toMonoidHom a)).1 i).val 0 0 = A.φ i a := fun i => by
      show A.ψ i (algebraMap E B a) 0 0 = _
      rw [A.scal]; simp
    rw [MonoidHom.coe_fst, e]
    show _ = AutomorphicRepresentationsGL.coE w a
    split_ifs with h
    · rw [h]
    · have := InfinitePlace.mk_eq_iff.1 ((infinitePlace_mk_ix₂ A w).trans w.1.mk_embedding.symm)
      exact DFunLike.congr_fun (this.resolve_left h) a.val
  · show algebraMap E (Ad E) a ⊗ₜ[E] (1 : B) = 1 ⊗ₜ algebraMap E B a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
theorem th_loc {w : Pl E} {x : FiniteAdelicUnits E B} (h : ∀ u, u ≠ w → prF u x = 1) : th hd A (1, x) = localIdeleEmbedding₂ w (uu hd _ (prF w x)) :=
  Prod.ext (map_one (ar A)) (Units.ext (AutomorphicRepresentationsGL.ext_ev fun u => by
    by_cases e : u = w
    · subst e; exact (uu_prF_val hd u x).symm.trans (AutomorphicRepresentationsGL.ev_update_self _ _ _).symm
    · exact ((uu_prF_val hd u x).symm.trans (by rw [h u e, map_one]; rfl)).trans (AutomorphicRepresentationsGL.ev_update_ne e _ _).symm))
theorem ex_loc (w : Pl E) (y : (LocalAlgebraAt B w)ˣ) : ∃ x : FiniteAdelicUnits E B, (∀ u, u ≠ w → prF u x = 1) ∧ prF w x = y :=
  let ⟨j, _, a, b⟩ := AdelicTopologyLemmas.inc (B := B) w; ⟨j y, b y, a y⟩
def si : IdeleGroup₃ E ≃* AdelicAlgebraUnits A := (MulEquiv.ofBijective _ (th_bij hd A)).symm
theorem th_si_apply (z) : th hd A (si hd A z) = z := (MulEquiv.ofBijective _ (th_bij hd A)).apply_symm_apply z
theorem si_th_eq_self (z) : si hd A (th hd A z) = z := (MulEquiv.ofBijective _ (th_bij hd A)).symm_apply_apply z
theorem continuous_si : Continuous (si hd A) :=
  ((MulEquiv.ofBijective _ (th_bij hd A)).toEquiv.toHomeomorphOfContinuousOpen (th_cont hd A)
    ((th hd A).isOpenMap_of_sigmaCompact (th_bij hd A).2 (th_cont hd A))).continuous_invFun
theorem comm (a b : AdelicAlgebraUnits A) : a * b = b * a := (th_bij hd A).1 (by rw [map_mul, map_mul, mul_comm])
theorem si_ratI_mem_Gam (a : Eˣ) : si hd A (principalIdele₂ E a) ∈ Gam A := by
  rw [← th_rat hd A, si_th_eq_self]; exact Subgroup.mem_sup_left ⟨_, rfl⟩
theorem si_aI_int_mul_log_two_mem_Gam (k : ℤ) : si hd A (aI (k * Real.log 2)) ∈ Gam A := by
  have := map_zpow (aH (E := E)) (Multiplicative.ofAdd (Real.log 2)) k
  rw [show aI (k * Real.log 2) = aI (Real.log 2) ^ k from (congrArg aI (zsmul_eq_mul _ _).symm).trans this, map_zpow,
    ← th_two hd A, si_th_eq_self]
  exact Subgroup.mem_sup_right ⟨k, rfl⟩
theorem cocpt : ∃ C : Set (AdelicAlgebraUnits A), IsCompact C ∧ ∀ x, ∃ γ ∈ Gam A, γ * x ∈ C := by
  obtain ⟨C, hC, h⟩ := AutomorphicRepresentationsGL.idele_cpt (K := E)
  refine ⟨_, ((isCompact_Icc (a := 0) (b := Real.log 2)).prod hC).image (f := fun p => si hd A (aI (-p.1) * p.2))
    ((continuous_si hd A).comp ((AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele.comp continuous_fst.neg).mul continuous_snd)), fun x => ?_⟩
  obtain ⟨q, τ, m⟩ := h (th hd A x)
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨_, mul_mem (si_ratI_mem_Gam hd A q) (si_aI_int_mul_log_two_mem_Gam hd A (toIcoDiv l 0 τ)), (toIcoMod l 0 τ, _),
    ⟨Set.Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico l 0 τ), m⟩, ?_⟩
  rw [← map_mul, ← si_th_eq_self hd A x, ← map_mul, th_si_apply]
  refine congrArg _ ?_
  rw [mul_assoc, mul_left_comm, ← mul_assoc (aI _), ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, mul_assoc, toIcoMod, zsmul_eq_mul]
  congr 3; ring
def fn (χ : Hecke E) (h : AdelicAlgebraUnits A) : ℂ := χ.χ (th hd A h)
theorem rightTranslate_fn (χ : Hecke E) (g) : SymplecticTransfer.rt g (fn hd A χ) = (χ.χ (th hd A g) : ℂ) • fn hd A χ := funext fun x => by
  simp [SymplecticTransfer.rt, fn, mul_comm]
theorem fn_ne (χ : Hecke E) : fn hd A χ ≠ 0 := fun e => (χ.χ _).ne_zero (congrFun e 1)
variable {A} {μ : Measure (AdelicAlgebraUnits A)} {D : Set (AdelicAlgebraUnits A)}
instance : BorelSpace (AdelicAlgebraUnits A) := ⟨rfl⟩
theorem cusp_fn (hμ : μ.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ) {χ : Hecke E} (t : χ.χ (aI (Real.log 2)) = 1) :
    SymplecticTransfer.CuspRep (Gam A) ∅ μ D (Submodule.span ℂ {fn hd A χ}) := by
  have := AdelicTopologyLemmas.cnt A
  obtain ⟨C, a, b⟩ := cocpt hd A
  refine cusp_chr hD a b (χ.χ.comp (th hd A)) (χ.cont.comp (th_cont hd A)) fun γ h =>
    (show Gam A ≤ (χ.χ.comp (th hd A)).ker from sup_le ?_ (Subgroup.zpowers_le.2 ((congrArg χ.χ (th_two hd A)).trans t))) h
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, e⟩ := sjB hd b
  rw [show b = Units.map (algebraMap E B).toMonoidHom (Units.mk0 a fun z => b.ne_zero (by rw [← e, z, map_zero])) from Units.ext e.symm]
  exact (congrArg χ.χ (th_rat hd A _)).trans (χ.triv _)
theorem scal (hμ : μ.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ) {σ} (h : SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ) (z) :
    ∃ c : ℂ, ∀ φ ∈ σ, SymplecticTransfer.rt (si hd A z) φ = c • φ := by
    have := AdelicTopologyLemmas.cnt A
    exact exists_scalar_rightTranslate hD h (si hd A).toMonoidHom (continuous_si hd A) (comm hd A) (si_ratI_mem_Gam hd A) (si_aI_int_mul_log_two_mem_Gam hd A) z
theorem line (hμ : μ.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ) {σ} (h : SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ) :
    ∃ χ : Hecke E, χ.χ (aI (Real.log 2)) = 1 ∧ σ = Submodule.span ℂ {fn hd A χ} := by
  choose c hc using scal hd hμ hD h
  replace hc : ∀ z, ∀ φ ∈ σ, ∀ g, φ (g * si hd A z) = c z * φ g := fun z φ m g => congrFun (hc z φ m) g
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  obtain ⟨g, h0⟩ := Function.ne_iff.1 h0
  replace h0 : φ g ≠ 0 := h0
  have p := h.1.1 hφ
  have tr : ∀ z, si hd A z ∈ Gam A → c z = 1 := fun z m => mul_right_cancel₀ h0 (by
    rw [← hc _ φ hφ, comm hd A, p.2.1 _ m, one_mul])
  refine ⟨Hecke.mk' c ?_ (fun x y => mul_right_cancel₀ h0 ?_) fun a => tr _ (si_ratI_mem_Gam hd A a),
    Units.ext (tr _ (by simpa using si_aI_int_mul_log_two_mem_Gam hd A 1)), ((nonzero_span_atom _ (fn_ne hd A _)).le_iff.1 fun ψ m =>
      Submodule.mem_span_singleton.2 ⟨ψ 1, funext fun x => ?_⟩).resolve_left h.2.1⟩
  · rw [show c = fun z => φ (g * si hd A z) / φ g from funext fun z => by rw [hc z φ hφ, mul_div_cancel_right₀ _ h0]]
    exact (p.1.comp (continuous_const.mul (continuous_si hd A))).div_const _
  · rw [← hc _ φ hφ, map_mul, ← mul_assoc, hc _ φ hφ, hc _ φ hφ]; ring
  · have := hc (th hd A x) ψ m 1
    rw [si_th_eq_self, one_mul] at this
    exact (mul_comm _ _).trans this.symm
end LocalCoefficients.Loc
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Stab
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n k j : ℕ}
def cs {A : Type} (t : A) (e : ℕ → A) : ℕ → A := fun i => Nat.casesOn i t e
@[simp] lemma cs0 {A : Type} (t : A) (e) : cs t e 0 = t := rfl
@[simp] lemma cs1 {A : Type} (t : A) (e i) : cs t e (i + 1) = e i := rfl
def Gm' (n k : ℕ) (e : ℕ → Fv F v) : Matrix (Fin n) (Fin n) (Fv F v) := of fun a b =>
  if a.val < k then (if a.val = b.val then 1 else 0) else if a.val + 1 < n then (if b.val = a.val + 1 then 1 else 0)
  else if k ≤ b.val then e (b.val - k) else 0
def AuxiliaryGLElement (n k : ℕ) (e : ℕ → Fv F v) : GG n v := AutomorphicRepresentationsGL.toGL (Gm' n k e)
lemma Gg_val_eq_Gm (h : k < n) {e : ℕ → Fv F v} (e0 : e 0 ≠ 0) : (AuxiliaryGLElement n k e).val = Gm' n k e := by
  refine Classical.epsilon_spec (p := fun g : GG n v => g.val = Gm' n k e)
    (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (Gm' n k e).mulVecLin).2 fun y hy => ?_))
  have H : ∀ b : Fin n, b.val ≠ k → y b = 0 := fun b hb => by
    have := b.2
    have := congrFun hy ⟨if b.val < k then b else b - 1, by split_ifs <;> omega⟩
    rw [mulVecLin_apply, mulVec, dotProduct, Finset.sum_eq_single b (fun c _ hc => by
      simp only [Gm', of_apply, Fin.ext_iff, ne_eq] at hc ⊢; split_ifs <;> first | omega | simp) (by simp)] at this
    simp only [Gm', of_apply] at this
    split_ifs at this <;> first | omega | simpa using this
  funext b
  by_cases hb : b.val = k
  swap; · exact H b hb
  have := congrFun hy ⟨n - 1, by omega⟩
  rw [mulVecLin_apply, mulVec, dotProduct, Finset.sum_eq_single b (fun c _ hc => by
    rw [H c fun e => hc (Fin.ext (e.trans hb.symm)), mul_zero]) (by simp)] at this
  simp only [Gm', of_apply, hb, Nat.sub_self] at this
  split_ifs at this <;> first | omega | simpa [e0] using this
def DiagonalSingleUnit (n k : ℕ) (t : (Fv F v)ˣ) : GG n v := dg fun i => if i.val = k then t else 1
lemma mul_diagonalSingleUnit_apply (M : Matrix (Fin n) (Fin n) (Fv F v)) (t : (Fv F v)ˣ) (a b : Fin n) :
    (M * (DiagonalSingleUnit n k t).val) a b = M a b * if b.val = k then t.val else 1 := by
  rw [DiagonalSingleUnit, diagonalGL_val, mul_diagonal]; split_ifs <;> rfl
lemma mul_transvection_apply₂ (M : Matrix (Fin n) (Fin n) (Fv F v)) {p q : Fin n} (h : p ≠ q) (t a b) :
    (M * (WhittakerFunctionals.tv h t).val) a b = M a b + if b = q then t * M a p else 0 := by
  split_ifs with e
  · rw [e]; exact mul_transvection_apply_same ..
  · rw [add_zero]; exact mul_transvection_apply_of_ne _ _ _ _ e _ _
def LowerSimpleTransvection (h : k + 1 < n) (t : Fv F v) : GG n v := WhittakerFunctionals.tv (i := ⟨k + 1, h⟩) (j := ⟨k, by omega⟩) (by simp) t
def N1 (h : 1 < n) (t : Fv F v) : GG n v := WhittakerFunctionals.tv (i := ⟨0, by omega⟩) (j := ⟨1, h⟩) (by simp) t
lemma G_scale (h : k < n) (c u : (Fv F v)ˣ) (e) : AuxiliaryGLElement n k (cs (c * u : Fv F v) e) = AuxiliaryGLElement n k (cs c.val e) * DiagonalSingleUnit n k u :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, mul_diagonalSingleUnit_apply, Gg_val_eq_Gm h (by simp), Gg_val_eq_Gm h (by simp)]
    have := a.2
    simp only [Gm', of_apply]
    by_cases e : b.val = k
    · simp only [e, Nat.sub_self, cs0]; split_ifs <;> first | omega | simp
    · rw [if_neg e, mul_one]; split_ifs <;> try rfl
      rw [show b.val - k = (b.val - k - 1) + 1 by omega, cs1, cs1])
lemma G_step (h : k + 1 < n) (c t : (Fv F v)ˣ) (e : ℕ → Fv F v) (s : e (n - k - 2) = -1) : ∃ u : GG n v, UniT u ∧
    supA u.val = -e 0 / t ∧ AuxiliaryGLElement n k (cs c.val (cs t.val e)) = u * AuxiliaryGLElement n (k + 1) (cs t.val e) * DiagonalSingleUnit n k (-c / t) *
      LowerSimpleTransvection h (c.val / t.val) := by
  let r : Fin n → Fv F v := fun a => if k < a.val then -e (a - k - 1) / t else 0
  let M : Matrix (Fin n) (Fin n) (Fv F v) := 1 + vecMulVec (Pi.single ⟨k, by omega⟩ 1) r
  have hr : ∀ b : Fin n, (r ᵥ* Gm' n (k + 1) (cs t.val e)) b = if b.val = k + 1 then 1 else 0 := fun b => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := b.2
    have t0 := t.ne_zero
    rw [vecMul, dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_single ⟨b.val - 1, by omega⟩ (fun c _ hc => by
      have := c.2
      simp only [r, Gm', of_apply, Fin.ext_iff, ne_eq, Fin.val_castSucc] at hc ⊢; split_ifs <;> first | omega | simp)
      (by simp)]
    simp only [r, Gm', of_apply, Fin.val_castSucc, Fin.val_last, show n - k - 1 = n + 1 - k - 2 by omega, s]
    split_ifs <;> first | omega | simp
    · rw [show b.val - (k + 1) = (b.val - 1 - k - 1) + 1 by omega, cs1]; field_simp; simp
    · rw [show b.val - (k + 1) = 0 by omega, cs0]; field_simp
  have key : M * (AuxiliaryGLElement n (k + 1) (cs t.val e) * DiagonalSingleUnit n k (-c / t) *
      LowerSimpleTransvection h (c.val / t.val)).val = (AuxiliaryGLElement n k (cs c.val (cs t.val e))).val := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gg_val_eq_Gm h (by simp),
      Gg_val_eq_Gm (by omega) (by simp), Matrix.add_mul, Matrix.one_mul, vecMulVec_mul]
    refine Matrix.ext fun a b => ?_
    have := a.2
    have := b.2
    have t0 := t.ne_zero
    simp only [LowerSimpleTransvection, mul_transvection_apply₂, mul_diagonalSingleUnit_apply, Matrix.add_apply, vecMulVec_apply, hr]
    simp only [Gm', of_apply, Pi.single_apply, Fin.ext_iff,
      Nat.sub_self, cs0, Nat.succ_ne_self, if_false, if_true, le_refl, mul_one]
    rcases lt_trichotomy a.val k with l | l | l
    · simp only [if_pos l, if_pos (show a.val < k + 1 by omega), if_neg l.ne, if_neg (show ¬ a.val = k + 1 by omega),
        zero_mul, add_zero, mul_zero, ite_self]
      split_ifs <;> first | omega | simp only [mul_one, zero_mul] | skip
    · simp only [l, lt_irrefl, Nat.lt_succ_self, h, if_true, if_false, one_mul, Nat.succ_ne_self, (Nat.succ_ne_self k).symm,
        zero_add, mul_one]
      split_ifs <;> first | omega | simp only [mul_one, zero_mul, add_zero, zero_add, one_mul] | skip
      simp [neg_div]
    · simp only [if_neg l.not_gt, if_neg (show ¬ a.val < k + 1 by omega), if_neg l.ne', zero_mul, add_zero]
      split_ifs <;> first | omega | simp only [mul_one, zero_mul, add_zero, zero_add, one_mul, mul_zero] | skip
      · rw [show b.val - k = b.val - (k + 1) + 1 by omega, cs1]
      · rw [show b.val - k = 0 by omega, cs0, div_mul_cancel₀ _ t0]

  refine ⟨AuxiliaryGLElement n k (cs c.val (cs t.val e)) * (AuxiliaryGLElement n (k + 1) (cs t.val e) * DiagonalSingleUnit n k (-c / t) *
      LowerSimpleTransvection h (c.val / t.val))⁻¹, ?_, ?_, by group⟩
  · intro a b l
    rw [Units.val_mul, ← key, Units.mul_inv_cancel_right]
    have : b.val ≤ a.val := l
    simp only [M, r, Matrix.add_apply, vecMulVec_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  · rw [Units.val_mul, ← key, Units.mul_inv_cancel_right, superdiagonalSum_eq_sum, Finset.sum_eq_single ⟨k, by omega⟩ (fun a _ ha => ?_)
      (by simp)]
    · simp [M, r, h, vecMulVec_apply, one_apply, Fin.ext_iff]
    · simp [M, vecMulVec_apply, one_apply, Fin.ext_iff, Pi.single_apply, ha]
lemma G_last (c : (Fv F v)ˣ) (e) : AuxiliaryGLElement (n + 1) n (cs c.val e) = DiagonalSingleUnit (n + 1) n c := Units.ext (Matrix.ext fun a b => by
  rw [Gg_val_eq_Gm (by omega) (by simp), ← Matrix.one_mul (DiagonalSingleUnit _ _ _).val, mul_diagonalSingleUnit_apply]
  have := a.2
  have := b.2
  simp only [Gm', of_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
  rw [show b.val - n = 0 by omega, cs0])
lemma auxiliaryGLElement_mul_transvection (h : 1 < n) (c : (Fv F v)ˣ) (t e) : AuxiliaryGLElement n 0 (cs c.val (cs 0 e)) *
    N1 h t = AuxiliaryGLElement n 0 (cs c.val (cs (c.val * t) e)) :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, N1, mul_transvection_apply₂, Gg_val_eq_Gm (by omega) (by simp), Gg_val_eq_Gm (by omega) (by simp)]
    obtain ⟨b, hb⟩ := b
    simp only [Gm', of_apply, Fin.ext_iff, Nat.sub_zero]
    rcases b with _ | _ | b <;> simp [mul_comm]
    split_ifs <;> simp)
def ex (y : Fin j → Fv F v) (i : ℕ) : Fv F v := if h : i < j then y ⟨i, h⟩ else -1
lemma ex_cons (t) (y : Fin j → Fv F v) : ex (Fin.cons t y : Fin (j + 1) → _) = cs t (ex y) := funext fun i => by
  rcases i with _ | i
  · simp [ex]
  · simp only [ex, cs1, Nat.add_lt_add_iff_right]; split_ifs <;> rfl
lemma G_base (h : 1 ≤ j + 2) (y : Fin j → Fv F v) :
    Jn (j + 2) _ * invTranspose (lw h (of fun a (_ : Fin 1) => -y a.rev)) * invTranspose (partialLongWeylElement₂ (j + 2) 1 v) =
      AuxiliaryGLElement (j + 2) 0 (cs ((1 : (Fv F v)ˣ) : Fv F v) (cs 0 (ex y))) := Units.ext (Matrix.ext fun a b => by
  have w : invTranspose (partialLongWeylElement₂ (j + 2) 1 v) = permGL _ (sg h) := Units.ext (Matrix.ext fun a b => by
    rw [weylElement_eq_inv_tailReversal h]
    have := a.2
    have := b.2
    simp only [invTranspose, inv_inv, permGL, transpose_apply, submatrix_apply, id, one_apply, Fin.ext_iff, tailReversal_val]
    split_ifs <;> first | rfl | omega)
  have i : (lw h (of fun a (_ : Fin 1) => -y a.rev))⁻¹ = lw h (of fun a (_ : Fin 1) => y a.rev) :=
    inv_eq_of_mul_eq_one_right (by rw [← lowerUnipotent_add₃, ← lowerUnipotent_zero₃ h (j := j)]; congr 1; ext; simp)
  rw [w, mul_permGL, Gg_val_eq_Gm (by omega) (by simp), Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a.rev
    (fun c _ hc => by rw [Jn_val, if_neg hc, zero_mul]) (by simp), Jn_val, if_pos rfl, one_mul]
  obtain ⟨b, hb⟩ := b
  have := a.2
  simp only [invTranspose, i, transpose_apply, lowerUnipotent_val₃, Matrix.add_apply, lowerBlockMatrix_apply, one_apply, Fin.ext_iff, tailReversal_val, Fin.val_rev,
    Gm', of_apply, Nat.sub_zero]
  rcases b with _ | _ | b <;> simp only [cs0, cs1, ex] <;> split_ifs <;> first | omega | contradiction | rfl | skip
  all_goals try simp only [add_zero, zero_add, Units.val_one]
  refine Eq.trans ?_ ((if_neg (by omega)).trans ((if_neg (by omega)).trans ((if_pos (by omega)).trans
    (dif_pos (by omega))))).symm
  exact congrArg y (Fin.ext (by simp only [Fin.val_rev]; omega)))
end LocalCoefficients.Stab
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Stab
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {χ : x.Kˣ →* ℂˣ} {m n k j : ℕ} {γ : x.Kˣ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GG n x.v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
lemma pm (g h) (y : V) : ρ (g * h) y = ρ g (ρ h y) := by rw [map_mul]; rfl
lemma Dk_map_mul (t u : x.Kˣ) : DiagonalSingleUnit n k (t * u) = DiagonalSingleUnit n k t * DiagonalSingleUnit n k u := by
  rw [DiagonalSingleUnit, DiagonalSingleUnit, DiagonalSingleUnit, ← diagonalGL_mul₂]; congr 1; funext i; simp only [Pi.mul_apply]; split_ifs <;> simp
lemma Lk_mul_Dk_comm {i} (h : i + 1 < n) (l : k < i) (t : x.Kˣ) (z) : LowerSimpleTransvection h z * DiagonalSingleUnit n k t = DiagonalSingleUnit n k t * LowerSimpleTransvection h z :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, Units.val_mul, mul_diagonalSingleUnit_apply, LowerSimpleTransvection, mul_transvection_apply₂, WhittakerFunctionals.transvectionGL_val_apply, DiagonalSingleUnit, diagonalGL_val]
    simp only [diagonal_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp)
variable (ρ m) in
def Inv (k : ℕ) (y : V) : Prop := (∀ i (u : x.Kˣ), U m (u : x.K) → ρ (DiagonalSingleUnit n i u) y = y) ∧
  ∀ i (h : i + 1 < n) z, k ≤ i → Valued.v z ≤ exp (-(m : ℤ)) → ρ (LowerSimpleTransvection h z) y = y
lemma Inv.step (I : Inv m ρ k y) (t) : Inv m ρ (k + 1) (ρ (DiagonalSingleUnit n k t) y) :=
  ⟨fun i u hu => by rw [← pm, DiagonalSingleUnit, DiagonalSingleUnit, diagonalGL_comm₂, pm]; exact congrArg _ (I.1 i u hu),
    fun i h z l hz => by rw [← pm, Lk_mul_Dk_comm h l, pm, I.2 i h z (by omega) hz]⟩
variable [dx.IsAddHaarMeasure]
lemma inner (D : Dat ψ χ m γ) (o : (m : ℤ) ≤ od γ) (w : IsWhittakerFunctionalGL ρ ψ Λ) (I : Inv m ρ k y) (h : k + 1 < n) (c : x.Kˣ)
    (e : ℕ → x.K) (s : e (n - k - 2) = -1) :
    ∫ t, fU χ⁻¹ m (-γ * (t / c)) * Wf ρ Λ y (AuxiliaryGLElement n k (cs c.val (cs t e))) ∂dx =
      (x.q : ℂ) ^ (-od (-c / γ)) * kap dx ψ χ m γ * (fU χ⁻¹ m (-γ * (e 0 / (-c / γ : x.Kˣ))) *
        Wf ρ Λ (ρ (DiagonalSingleUnit n k γ) y) (AuxiliaryGLElement n (k + 1) (cs (-c / γ : x.Kˣ).val e))) := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  have k1 := int_mul (dx := dx) (-c / γ) fun t => fU χ⁻¹ m (-γ * (t / c)) * Wf ρ Λ y (AuxiliaryGLElement n k (cs c.val (cs t e)))
  have e1 : ∀ u : x.K, fU χ⁻¹ m (-γ * ((-c / γ : x.Kˣ) * u / c)) * Wf ρ Λ y (AuxiliaryGLElement n k (cs c.val (cs ((-c / γ : x.Kˣ) * u) e))) =
      fU χ⁻¹ m u * ψ ((-e 0 / (-c / γ : x.Kˣ)) / u) *
        Wf ρ Λ (ρ (DiagonalSingleUnit n k γ) y) (AuxiliaryGLElement n (k + 1) (cs (-c / γ : x.Kˣ).val e)) := fun u => by
    rw [show (-γ * ((-c / γ : x.Kˣ) * u / c) : x.K) = u by simp; field_simp]
    by_cases a : U m u
    swap; · simp [fU, a]
    lift u to x.Kˣ using (a.ne m0).isUnit
    obtain ⟨r, r1, r2, r3⟩ := G_step h c (-c / γ * u) e s
    rw [← Units.val_mul, r3, mul_assoc r, mul_assoc r, mul_assoc (fU _ _ _), Wf, pm, w _ r1, r2, Units.val_mul, div_div,
      G_scale h, show -c / (-c / γ * u) = γ * u⁻¹ by simp [div_eq_mul_inv, mul_comm, mul_left_comm], Dk_map_mul]
    simp only [pm, Wf]
    rw [I.2 k h _ le_rfl, I.1 k u⁻¹ (by simpa using a.inv m0), (I.step γ).1 _ u a]
    rw [show (c / ((-c / γ : x.Kˣ) * u) : x.K) = -γ * (u : x.K)⁻¹ by simp; field_simp, map_mul, (a.inv m0).val m0, mul_one,
      Valuation.map_neg, completion_valued_eq_exp_neg_ord₂]
    exact exp_le_exp.2 (by omega)
  simp only [e1, integral_mul_const, gauss' D] at k1
  rw [zpow_neg, mul_assoc, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ (q_ne x)), ← k1, neg_div (_ : x.K), mul_neg, neg_mul]
  ring
variable (dx ψ χ m γ) in
def vl : ℕ → x.Kˣ → ℂ
  | 0, c => fU χ⁻¹ m (γ / c)
  | j + 1, c => (x.q : ℂ) ^ (-od (-c / γ)) * kap dx ψ χ m γ * vl j (-c / γ)
omit [dx.IsAddHaarMeasure] in
lemma auxValue_eq_pow_mul (m0 : 0 < m) (j) : ∀ c : x.Kˣ, vl ψ dx χ m γ j c = kap dx ψ χ m γ ^ j *
    (x.q : ℂ) ^ (-(od γ * (j + 1).choose 2)) * fU χ⁻¹ m ((-γ) ^ j * γ / c : x.Kˣ) := by
  induction j with
  | zero => intro c; simp [vl]
  | succ j ih =>
    intro c
    rw [vl, ih, show (-γ) ^ j * γ / (-c / γ) = (-γ) ^ (j + 1) * γ / c by
      simp [div_eq_mul_inv, pow_succ, mul_comm, mul_left_comm, mul_assoc]]
    by_cases a : U m (((-γ) ^ (j + 1) * γ / c : x.Kˣ) : x.K)
    swap; · simp only [fU, if_neg a, mul_zero]
    have n1 : ∀ b : x.Kˣ, od (-b) = od b := fun b => by simp [od]
    have := a.od (by omega)
    rw [div_eq_mul_inv, completion_ord_mul, completion_ord_mul, ← _root_.zpow_natCast, completion_ord_zpow, ← zpow_neg_one, completion_ord_zpow, n1] at this
    rw [show -(od γ * ((j + 1 + 1).choose 2 : ℕ)) = -od (-c / γ) + -(od γ * (j + 1).choose 2) by
      rw [div_eq_mul_inv, completion_ord_mul, ← zpow_neg_one, completion_ord_zpow, n1, Nat.choose_succ_succ' (j + 1) 1, Nat.choose_one_right]
      push_cast at this ⊢; linear_combination -this, zpow_add₀ (q_ne x)]
    ring
def Dge (n k : ℕ) (γ : x.Kˣ) : GG n x.v := dg fun i => if k ≤ i.val then γ else 1
lemma Dge_succ : Dge n k γ = Dge n (k + 1) γ * DiagonalSingleUnit n k γ := by
  rw [Dge, Dge, DiagonalSingleUnit, ← diagonalGL_mul₂]; congr 1; funext i; simp only [Pi.mul_apply]; split_ifs <;> first | omega | simp
instance : BorelSpace x.K := ⟨rfl⟩
lemma recur (D : Dat ψ χ m γ) (o : (m : ℤ) ≤ od γ) (w : IsWhittakerFunctionalGL ρ ψ Λ) (j : ℕ) : ∀ k y (c : x.Kˣ), n = k + j + 1 → Inv m ρ k y →
    Integrable (fun z : Fin j → x.K => fU χ⁻¹ m (-γ * (ex z 0 / c)) * Wf ρ Λ y (AuxiliaryGLElement n k (cs c.val (ex z))))
      (Measure.pi fun _ => dx) →
    ∫ z : Fin j → x.K, fU χ⁻¹ m (-γ * (ex z 0 / c)) * Wf ρ Λ y (AuxiliaryGLElement n k (cs c.val (ex z))) ∂(Measure.pi fun _ => dx) =
      vl ψ dx χ m γ j c * Λ (ρ (Dge n k γ) y) := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  induction j with
  | zero =>
    rintro k y c rfl I -
    rw [Measure.pi_of_empty, integral_dirac, vl, show ∀ z : Fin 0 → x.K, ex z 0 = -1 from fun _ => rfl,
      show (-γ * (-1 / c) : x.K) = γ / c by ring]
    by_cases a : U m (γ / c : x.K)
    swap; · simp [fU, a]
    have := I.1 k (γ / c)⁻¹ (by simpa using a.inv m0)
    rw [G_last, Wf, show Dge (k + 0 + 1) k γ = DiagonalSingleUnit (k + 1) k γ from congrArg dg (funext fun i : Fin (k + 1) => by
      have := i.2; exact if_congr (by omega) rfl rfl), ← this, ← pm (g := DiagonalSingleUnit _ _ γ), ← Dk_map_mul, this]
    simp
  | succ j ih =>
    intro k y c hn I i
    have P := (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => dx) 0).symm
    have i' := (P.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i
    rw [← P.integral_comp']
    have e : ∀ p : x.K × (Fin j → x.K), ex ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => x.K) 0).symm p) =
      cs p.1 (ex p.2) := fun p => by rw [← ex_cons]; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    simp only [Function.comp_def, e, cs0] at i' ⊢
    have i2 := i'.integral_prod_right
    rw [integral_prod_symm _ i']
    have s : ∀ z : Fin j → x.K, ex z (n - k - 2) = -1 := fun z => dif_neg (by omega)
    simp only [inner D o w I (by omega) c _ (s _)] at i2 ⊢
    rw [integral_const_mul, ih _ _ _ (by omega) (I.step γ) ((integrable_const_mul_iff (Ne.isUnit (mul_ne_zero
      (zpow_ne_zero _ (q_ne x)) (right_ne_zero_of_mul (left_ne_zero_of_mul ((kap_inv D).trans_ne (mul_ne_zero
      (zpow_ne_zero _ (q_ne x)) (pow_ne_zero _ vol_ne))))))) _).1 i2), vl, Dge_succ (k := k), pm]
    ring
lemma to_pi (g : GoodPsi x ψ) (f : (Fin j → Fin 1 → x.K) → ℂ) (i : Integrable f (mM x.v j 1)) :
    Integrable (fun z : Fin j → x.K => f fun a _ => -z a.rev) (Measure.pi fun _ => sd x ψ) ∧
    (selfDualVolume₂ ψ ^ (j * 1) : ℝ) * ∫ z, f z ∂mM x.v j 1 = ∫ z : Fin j → x.K, f (fun a _ => -z a.rev) ∂Measure.pi fun _ => sd x ψ := by
  have S := Loc.WeilGroupRankOne.psi.sd x ψ g
  have := S.1
  have p : 0 < selfDualVolume₂ ψ ^ j := pow_pos (Loc.selfDualVolume_eq g ▸ Real.rpow_pos_of_pos (q_pos x) _) j
  have : ((selfDualVolume₂ ψ ^ j).toNNReal • mM x.v j 1).IsAddHaarMeasure := Measure.IsAddHaarMeasure.nnreal_smul _ (by simpa using p)
  let e : (Fin j → x.K) ≃ₜ+ (Fin j → Fin 1 → x.K) :=
    { toFun := fun z a _ => -z a.rev, invFun := fun z a => -z a.rev 0, left_inv := fun z => by simp
      right_inv := fun z => by funext a b; simp [Subsingleton.elim b 0], map_add' := fun _ _ => by funext a b; simp [add_comm]
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have f1 : sd x ψ x.O ≠ ⊤ := (compact_O x.v).measure_lt_top.ne
  have e1 : sd x ψ x.O = ENNReal.ofReal (selfDualVolume₂ ψ) := by rw [Loc.selfDualVolume_eq g, ← S.2, Measure.real, ENNReal.ofReal_toReal f1]
  have e2 : ((selfDualVolume₂ ψ ^ j).toNNReal • mM x.v j 1) (MatrixNormBall x.v j 1 0) = ENNReal.ofReal (selfDualVolume₂ ψ ^ j) := by
    rw [Measure.smul_apply, isAddHaarMeasure_and_matrixNormBall_zero.2]; simp [ENNReal.ofReal, ENNReal.smul_def]
  obtain ⟨a, b⟩ := Ld.map_eq_and_integral_comp_of_measure_preimage e (μ := Measure.pi fun _ => sd x ψ) (μ' := (selfDualVolume₂ ψ ^ j).toNNReal • mM x.v j 1) (B := MatrixNormBall x.v j 1 0)
    (isCompact_matrixNormBall 0).measurableSet (by
      rw [e2, show e ⁻¹' MatrixNormBall x.v j 1 0 = Set.univ.pi fun _ => x.O from Set.ext fun z => ⟨fun h a _ => by
        simpa [e, Pt.O] using (Loc.k _ 0).1 (h a.rev 0), fun h a b => (Loc.k _ 0).2 (by
        simpa [e, Pt.O] using h a.rev trivial)⟩, Measure.pi_pi, e1, Finset.prod_const, Finset.card_fin,
        ENNReal.ofReal_pow (by rw [Loc.selfDualVolume_eq g]; positivity)]) (by rw [e2]; simpa using p) (by rw [e2]; simp) f
  refine ⟨?_, b.symm ▸ ?_⟩
  · exact (integrable_map_equiv e.toHomeomorph.toMeasurableEquiv f).1 (a.symm ▸ i.smul_measure_nnreal)
  · rw [integral_smul_nnreal_measure, mul_one, NNReal.smul_def, Real.coe_toNNReal _ p.le, Complex.real_smul]
end LocalCoefficients.Stab
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalCoefficients.Loc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Stab
variable {x : Pt} {ψ : AddChar x.K Circle} {χ : x.Kˣ →* ℂˣ} {m n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GG n x.v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
def sc (a : x.Kˣ) : GG 1 x.v := GeneralLinearGroup.scalar (Fin 1) a
lemma dt_sc_eq_self (a : x.Kˣ) : dt (sc a) = a := dt_scalar a
lemma det_rankOne_mul (g h : GG 1 x.v) : dt (g * h) = dt g * dt h := map_mul _ _ _
lemma embedding_rank_one_eq_diagonalSingleUnit (h : 1 ≤ n) (g : GG 1 x.v) : emb h g = DiagonalSingleUnit n 0 (dt g) := Units.ext (Matrix.ext fun a b => by
  rw [emb_val, upperLeftEmbedMatrix_apply, DiagonalSingleUnit, diagonalGL_val]
  simp only [diagonal_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | rfl | simp [det_fin_one, Subsingleton.elim (⟨a.val, _⟩ : Fin 1) 0, Subsingleton.elim (⟨b.val, _⟩ : Fin 1) 0])
lemma eq_one_of_unitriangular_GL_one {u : GG 1 x.v} (hu : UniT u) : u = 1 := Units.ext (Matrix.ext fun a b => hu a b (Subsingleton.elim b a).le)
lemma od_dt_torus_mul_integral (μ : Fin 1 → ℤ) {k} (hk : k ∈ IntegralGLSubgroup x.v (Fin 1)) : od (dt (tμ 1 x.v μ * k)) = μ 0 := by
  rw [det_rankOne_mul, completion_ord_mul, od_dt_integral_eq_zero ⟨k, hk⟩, show dt (tμ 1 x.v μ) = unif x.v ^ μ 0 from Units.ext (by simp [tμ, diagonalGL_val]), completion_ord_zpow,
    od_uniformizer]; simp
lemma cs_of {f : GG 1 x.v → ℂ} (c : Continuous f) {A B : ℤ} (h : ∀ g, f g ≠ 0 → A ≤ od (dt g) ∧ od (dt g) ≤ B) : HasCompactSupportModN f :=
  ⟨c, (Set.finite_Icc (fun _ => A) fun _ => B).subset fun μ ⟨k, a, b⟩ => by
    have := h _ b
    rw [od_dt_torus_mul_integral μ a] at this
    exact ⟨fun i => Subsingleton.elim 0 i ▸ this.1, fun i => Subsingleton.elim 0 i ▸ this.2⟩⟩
lemma convergent_of_compactSupport {f : GG 1 x.v → ℂ} (h : HasCompactSupportModN f) : Cv f := h.cv fun u hu g => by rw [eq_one_of_unitriangular_GL_one hu, one_mul]
lemma whittaker_chr (c : Continuous χ) (g : GoodPsi x ψ) : WhittakerFunctionalData (chr x χ).π ψ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
  ⟨g.1, g.2, (sc_chr c).2.1.1, (sc_chr c).2.1.2, fun u hu y => by rw [eq_one_of_unitriangular_GL_one hu]; simp [supA], fun e => by
    simpa using LinearMap.congr_fun e 1⟩
lemma convergent_whittaker_mul_character (S : WhittakerFunctionalData ρ ψ Λ) (h : 1 < n) (c : Continuous χ) (y a) : Cv fun g => Wf ρ Λ y (emb h.le g) * wf χ a g := by
  convert convergent_f0 S (whittaker_chr c (good_inv ⟨S.c, S.c1⟩)) h (y, a) using 2 with g
  exact congrArg _ (mul_comm a _)
lemma U_cong {u : x.K} (h : Valued.v u ≤ exp (-(m : ℤ))) : ‖u‖ ≤ (qv x.v)⁻¹ ^ m := qn (v := x.v) m ▸ (Loc.k _ _).2 h
lemma Dk_mem_principalCongruenceSubgroup (m0 : 0 < m) (i) {u : x.Kˣ} (h : U m (u : x.K)) : DiagonalSingleUnit n i u ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) m :=
  (mem_principalCongruenceSubgroupGL_pos m0).2 fun a b => by
    have p : 0 ≤ (qv x.v)⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (residueCard_pos₃ _).le) _
    rw [Matrix.sub_apply, DiagonalSingleUnit, diagonalGL_val, diagonal_apply, one_apply]
    split_ifs
    exacts [U_cong h, by simpa using p, by simpa using p]
lemma Lk_mem_principalCongruenceSubgroup (m0 : 0 < m) {i} (h : i + 1 < n) {z} (hz : Valued.v z ≤ exp (-(m : ℤ))) : LowerSimpleTransvection h z ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) m :=
  (mem_principalCongruenceSubgroupGL_pos m0).2 fun a b => by
    rw [Matrix.sub_apply, LowerSimpleTransvection, WhittakerFunctionals.transvectionGL_val_apply, add_sub_cancel_left]
    split_ifs
    exacts [U_cong hz, by simpa using pow_nonneg (inv_nonneg.2 (residueCard_pos₃ x.v).le) m]
lemma ex_lev (S : WhittakerFunctionalData ρ ψ Λ) : ∃ y0, Λ y0 = 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ k ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) m, ρ k y0 = y0 := by
  obtain ⟨y, hy⟩ := S.one
  obtain ⟨m, h⟩ := exists_principalCongruenceSubgroupGL (Jac.smooth_iff.1 S.s y)
  exact ⟨y, hy, (eventually_ge_atTop m).mono fun m' l k hk => h k (principalCongruenceSubgroupGL_anti l hk)⟩
lemma Dk_zero_mul_N1 (h : 1 < n) (c : x.Kˣ) (t : x.K) : DiagonalSingleUnit n 0 c * N1 h t = N1 h ((c : x.K) * t) * DiagonalSingleUnit n 0 c :=
  Units.ext (Matrix.ext fun a b => by
    rw [Units.val_mul, Units.val_mul, mul_diagonalSingleUnit_apply, N1, N1, mul_transvection_apply₂, WhittakerFunctionals.transvectionGL_val_apply, DiagonalSingleUnit, diagonalGL_val]
    simp only [diagonal_apply, one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp [mul_comm])
lemma w_N1 (S : WhittakerFunctionalData ρ ψ Λ) (h : 1 < n) (c : x.Kˣ) (t : x.K) (y) :
    Λ (ρ (DiagonalSingleUnit n 0 c) (ρ (N1 h t) y)) = ψ ((c : x.K) * t) * Λ (ρ (DiagonalSingleUnit n 0 c) y) := by
  rw [← pm, Dk_zero_mul_N1, pm, N1, S.w _ (GelfandKazhdan.unitriangular_transvection (by simp [Fin.lt_def]) _), GelfandKazhdan.supA_tv_eq_ite_mul]; simp
lemma lev (S : WhittakerFunctionalData ρ ψ Λ) (h : 1 < n) : ∀ᶠ m : ℕ in atTop, ∀ u : x.Kˣ, U m (u : x.K) → ∀ y, ∀ᶠ B : ℤ in atTop, ∀ c : x.Kˣ,
    B ≤ od c → Λ (ρ (DiagonalSingleUnit n 0 (c * u)) y) = Λ (ρ (DiagonalSingleUnit n 0 c) y) := by
  obtain ⟨y0, h1, h2⟩ := ex_lev S
  filter_upwards [h2, eventually_gt_atTop 0] with m hm m0 u hu
  let T : Submodule ℂ V :=
    { carrier := {y | ∀ᶠ B : ℤ in atTop, ∀ c : x.Kˣ, B ≤ od c → Λ (ρ (DiagonalSingleUnit n 0 (c * u)) y) = Λ (ρ (DiagonalSingleUnit n 0 c) y)}
      zero_mem' := by simp
      add_mem' := fun a b => (a.and b).mono fun B e c l => by simp only [map_add, e.1 c l, e.2 c l]
      smul_mem' := fun r _ a => a.mono fun B e c l => by simp only [map_smul, e c l] }
  have N : ∀ w, UniT w → ∀ y ∈ T, ρ w y ∈ T := fun w hw => isUnipotentTrivialColumns_induction (k := 1) (fun w => ∀ y ∈ T, ρ w y ∈ T)
    (by simp) (fun a b _ _ p q y hy => pm a b y ▸ p _ (q y hy)) (fun a b l t l' y hy => by
      by_cases e : 2 ≤ b.val
      · refine Eventually.mono hy fun B k c l1 => ?_
        have := fun g => whittakerFunctionOfVector_transvection S h.le l t e y g
        have a1 := this (sc (c * u))
        have a2 := this (sc c)
        simp only [Wf, embedding_rank_one_eq_diagonalSingleUnit, dt_sc_eq_self] at a1 a2
        rw [a1, a2, k c l1]
      · have : a.val < b.val := l
        obtain ⟨a, ha⟩ := a
        obtain ⟨b, hb⟩ := b
        obtain rfl : a = 0 := by simp only at *; omega
        obtain rfl : b = 1 := by simp only at *; omega
        obtain ⟨M, hM⟩ : ∃ M : ℤ, Valued.v t ≤ exp M := by
          by_cases z : t = 0
          exacts [⟨0, by simp [z]⟩, ⟨_, (le_exp_iff z).2 le_rfl⟩]
        filter_upwards [show ∀ᶠ B : ℤ in atTop, _ from hy, eventually_ge_atTop (M - nPsi x ψ)] with B k l1 c l2
        have := hu.od (by omega)
        refine (w_N1 S h _ t y).trans (.trans ?_ (w_N1 S h _ t y).symm)
        rw [k c l2, psi_one ⟨S.c, S.c1⟩ (mul_le_exp (completion_valued_eq_exp_neg_ord₂ _).le hM (by rw [completion_ord_mul]; omega)),
          psi_one ⟨S.c, S.c1⟩ (mul_le_exp (completion_valued_eq_exp_neg_ord₂ _).le hM (by omega))]) (Yk_one_of_uniT hw)
  intro y
  refine Jac.gen_le' (A := T) (fun g z hz => ?_) (Jac.irr_gen S.i (x := y0) (fun e => by simp [e] at h1) ▸ Submodule.mem_top)
  obtain ⟨w, μ, k, hk, hw, rfl⟩ := iwasawa_GL g
  rw [show z = y0 from hz, mul_assoc, pm]
  refine N w hw _ (.of_forall fun B c _ => ?_)
  have := hm _ (principalCongruenceSubgroupGL_conj (inv_mem hk) (Dk_mem_principalCongruenceSubgroup m0 0 hu))
  rw [inv_inv, pm, pm] at this
  rw [Dk_map_mul, pm, pm (g := tμ n x.v μ), ← pm (g := DiagonalSingleUnit n 0 u), DiagonalSingleUnit, DiagonalSingleUnit, tμ, diagonalGL_comm₂, pm]
  exact congrArg (fun z => Λ (ρ _ (ρ _ z))) ((Jac.pi_inv' k _).symm.trans (congrArg _ this))
lemma eventually_exists_zeta_quotient_of_conductor (S : WhittakerFunctionalData ρ ψ Λ) (h : 1 < n) : ∀ᶠ N : ℕ in atTop, ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → N ≤ cond x χ → ∀ y a c,
    ∃ e, Quot x.v 1 (MirabolicRankinSelberg.QuotientZetaIntegral c fun g => Wf ρ Λ y (emb h.le g) * wf χ a g) e := by
  obtain ⟨m, hm, m0⟩ := ((lev S h).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_gt_atTop m] with N hN χ cχ l y a c
  obtain ⟨u, -, h2, h3⟩ : ∃ u : x.Kˣ, Valued.v (u : x.K) = 1 ∧ U (cond x χ - 1) (u : x.K) ∧ χ u ≠ 1 := by
    by_contra! e; exact not_tr (χ := χ) (by omega) e
  have hu : U m (u : x.K) := h2.mono (by omega)
  have u0 := hu.od (by omega)
  obtain ⟨B, hB⟩ := (hm u hu y).exists
  have cv := convergent_whittaker_mul_character S h cχ y a
  obtain ⟨L, C, A, -, H⟩ := cv.2.2
  set f := fun g => Wf ρ Λ y (emb h.le g) * wf χ a g with hf
  have lo : ∀ g, f g ≠ 0 → -(L : ℤ) ≤ od (dt g) := fun g e => by
    obtain ⟨w, μ, k, hk, hw, rfl⟩ := iwasawa_GL g
    rw [eq_one_of_unitriangular_GL_one hw, one_mul] at e ⊢
    exact od_dt_torus_mul_integral μ hk ▸ (H μ k hk).1 e 0
  have cs : HasCompactSupportModN fun g => χ u * f g + -1 * f (g * sc u) := cs_of (A := -L) (B := B)
    ((continuous_const.mul cv.1).add (continuous_const.mul (cv.1.comp (continuous_mul_const _)))) fun g e => ⟨by
      by_contra z
      have := mt (lo (g * sc u)) (by rwa [det_rankOne_mul, completion_ord_mul, dt_sc_eq_self, u0, add_zero])
      rw [not_not.1 this, not_not.1 (mt (lo g) z)] at e; simp at e, by
      by_contra z
      refine e ?_
      simp only [hf, Wf, embedding_rank_one_eq_diagonalSingleUnit, det_rankOne_mul, dt_sc_eq_self, Loc.wf, hB _ (not_le.1 z).le, map_mul χ, Units.val_mul]; ring⟩
  have ne : (χ u : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by simpa using h3)
  refine ⟨_, quot_iff.2 ⟨(isLaurentPolynomialIn_const (χ u - 1 : ℂ)⁻¹).mul (cs.la c),
    (Zt_linear_quasi_invariant (convergent_of_compactSupport cs) cv cv _ _ c _ fun _ => rfl).mono fun s e => ?_⟩⟩
  have : ‖(sc u).val.det‖ = 1 := by
    rw [show (sc u).val.det = u from congrArg Units.val (dt_sc_eq_self u), norm_eq_qv_zpow_neg_od, u0]; simp
  rw [Pi.mul_apply, e, E2.nd, this]; simp; field_simp; ring
lemma P_one {I P} (G : GeneratesLFactorIdeal x.v I P) (h : ∀ Ψ ∈ I, ∃ e, Quot x.v 1 Ψ e) : P = 1 :=
  WhittakerTypeLFactors.eq_of_dvd (WhittakerTypeLFactors.lGenerator_dvd_of_quotient G h) (one_dvd _) G.1 (by simp)
def iU (m : ℕ) (g : GG 1 x.v) : ℂ := if U m (dt g : x.K) then 1 else 0
lemma CS_const_mul_iU_mul_sc (m0 : 0 < m) (b : x.Kˣ) (C : ℂ) : HasCompactSupportModN fun g => C * iU m (g * sc b) := by
  refine cs_of (A := -od b) (B := -od b) (continuous_const.mul ?_) fun g e => ?_
  · have : Continuous fun g : GG 1 x.v => (dt (g * sc b) : x.K) - 1 :=
      ((Units.continuous_val.comp (continuous_mul_const _)).matrix_det).sub continuous_const
    exact ((hasLevel_indicator₂ (-(m : ℤ))).cont.comp this).congr fun g => if_congr Iff.rfl rfl rfl
  · have a : U m (dt (g * sc b) : x.K) := by_contra fun z => e (by rw [iU, if_neg z, mul_zero])
    have := a.od (by omega)
    rw [det_rankOne_mul, dt_sc_eq_self, completion_ord_mul] at this; omega
lemma exists_zeta_indicator_quot_eq (m0 : 0 < m) : ∃ a : ℂ, a ≠ 0 ∧ ∀ (C c : ℂ) (b : x.Kˣ),
    Quot x.v 1 (MirabolicRankinSelberg.QuotientZetaIntegral c fun g => C * iU m (g * sc b)) fun s => C * nt b (c - s) * a := by
  have cv : Cv (iU (x := x) m) := by simpa [sc] using convergent_of_compactSupport (CS_const_mul_iU_mul_sc m0 (1 : x.Kˣ) 1)
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const cv ⟨by simp [iU, U], fun g => by
    unfold iU; split_ifs with e
    · exact .inr ⟨rfl, by simpa using (norm_eq_qv_zpow_neg_od (dt g)).trans (by rw [e.od (by omega)]; simp)⟩
    · exact .inl rfl⟩ 0
  refine ⟨a, a0, fun C c b => quot_iff.2 ⟨((isLaurentPolynomialIn_const C).mul (La_nt_sub b c)).mul (isLaurentPolynomialIn_const a), ?_⟩⟩
  have k : ∀ c s, MirabolicRankinSelberg.QuotientZetaIntegral c (iU (x := x) m) s = MirabolicRankinSelberg.QuotientZetaIntegral 0 (iU (x := x) m) 0 := fun c s => congrArg intN (funext fun g => by
    unfold iU; split_ifs with e
    · have : ‖g.val.det‖ = 1 := (norm_eq_qv_zpow_neg_od (dt g)).trans (by rw [e.od (by omega)]; simp)
      simp only [E2.nd, this]; simp
    · simp)
  obtain ⟨s0, h0⟩ := ha.exists
  refine (Zt_linear_quasi_invariant (convergent_of_compactSupport (CS_const_mul_iU_mul_sc m0 b C)) cv cv 0 C c (sc b) fun _ => by simp).mono fun s e => ?_
  rw [e, k, ← k 0 s0, h0, E2.nd, show (sc b).val.det = b from congrArg Units.val (dt_sc_eq_self b)]; simp [MirabolicRankinSelberg.nt]
end LocalCoefficients.Stab
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup UnitaryTraceComparison Filter Matrix
open AutomorphicRepresentationsGL (IdeleGroup₃ principalIdele₂ aI localIdeleEmbedding₂ adelicDet Hecke I1 chV)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Loc
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (hd : Module.finrank E B = 1 ^ 2) (A : Arch 1 (E := E) B) (χ : Hecke E)
theorem locGL_character (w : Pl E) : IsLocalComponentGL (chV χ) w (chE (χ.loc w)) :=
  ⟨good_chE (χ.loc_cont w), LinearMap.toSpanSingleton ℂ _ fun g => (χ.χ (adelicDet g) : ℂ),
    fun e => (χ.χ (adelicDet (1 : AutomorphicRepresentationsGL.GA E (Fin 1)))).ne_zero (by simpa using congrFun (LinearMap.congr_fun e (1 : ℂ)) 1),
    fun _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun g (y : ℂ) => funext fun h => by
      show ((χ.loc w (GeneralLinearGroup.det g) : ℂ) * y) * χ.χ (adelicDet h) = y * χ.χ (adelicDet (h * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w g))
      rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, map_mul, χ.loc_apply, Units.val_mul]; ring⟩
include hd
theorem fn_loc {w : Pl E} {x : FiniteAdelicUnits E B} (h : ∀ u, u ≠ w → prF u x = 1) :
    SymplecticTransfer.rt ((1, x) : AdelicAlgebraUnits A) (fn hd A χ) = (χ.loc w (uu hd _ (prF w x)) : ℂ) • fn hd A χ := by
  rw [rightTranslate_fn, th_loc hd A h, χ.loc_apply]
theorem locB_span_character {w : Pl E} (ψ : Spl B 1 w) : IsLocalComponentSplitPlace (Submodule.span ℂ {fn hd A χ}) ψ (chE (χ.loc w)) :=
  ⟨good_chE (χ.loc_cont w), LinearMap.toSpanSingleton ℂ _ (fn hd A χ),
    fun e => fn_ne hd A χ (by simpa using LinearMap.congr_fun e (1 : ℂ)),
    fun _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun x h (y : ℂ) => by
      show ((χ.loc w (GeneralLinearGroup.det _) : ℂ) * y) • fn hd A χ = y • SymplecticTransfer.rt ((1, x) : AdelicAlgebraUnits A) (fn hd A χ)
      rw [det_splitting_eq_uu hd, fn_loc hd A χ h, smul_smul, mul_comm]⟩
theorem locB_span_scalar_eq_smul_one {w : Pl E} {ψ : Spl B 1 w} {ρ} (h : IsLocalComponentSplitPlace (Submodule.span ℂ {fn hd A χ}) ψ ρ) (a) :
    ρ.π (GeneralLinearGroup.scalar _ a) = (χ.loc w a : ℂ) • 1 := by
  obtain ⟨g, j, j0, m, e⟩ := h
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.Ld.ex_cc g a
  obtain ⟨x, h1, h2⟩ := ex_loc hd w ((uu hd _).symm a)
  obtain ⟨y, hy⟩ : ∃ y, j y ≠ 0 := by by_contra! z; exact j0 (LinearMap.ext z)
  have := e x h1 y
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (m y)
  rw [← AutomorphicRepresentationsGL.scalar_det (Units.map _ _), det_splitting_eq_uu hd, ← hb, show SymplecticTransfer.rt ((1, x) : AdelicAlgebraUnits A) (b • fn hd A χ) = b • SymplecticTransfer.rt (1, x) (fn hd A χ) from rfl,
    fn_loc hd A χ h1, smul_comm, hb, h2, MulEquiv.apply_symm_apply, hc, LinearMap.smul_apply, map_smul] at this
  rw [hc, smul_left_injective ℂ hy this]
theorem exists_locD_jacquetLanglands_character (w : Pl E) : ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), IsFiniteDimLocalComponent (Submodule.span ℂ {fn hd A χ}) w r ∧
    IsJacquetLanglandsTransfer₂ (fun g => (r g).trace) (chE (χ.loc w)) := by
  let r : (LocalAlgebraAt B w)ˣ →* Mat 1 ℂ := (scalar (Fin 1) : ℂ →+* _).toMonoidHom.comp
    ((Units.coeHom ℂ).comp ((χ.loc w).comp (uu hd _).toMonoidHom))
  have tr : ∀ g, (r g).trace = χ.loc w (uu hd _ g) := fun g => by simp [r]
  have : Nontrivial (LocalAlgebraAt B w) := (nu hd _).injective.nontrivial
  have sf : ∀ a, uu hd _ (fD (w := w) (LocalAlgebraAt B w) a) = a := fun a => Units.ext (uu_val_eq_of_tmul hd rfl)
  refine ⟨1, r, ⟨?_, ⟨one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩,
    LinearMap.toSpanSingleton ℂ _ (fn hd A χ) ∘ₗ LinearMap.proj 0, fun e => fn_ne hd A χ (by simpa using LinearMap.congr_fun e 1),
    fun _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), fun x h y => ?_⟩, essSq_chE (χ.loc_cont w), fun g g' m => ?_⟩
  · refine r.ker.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [((continuous_uu₂ hd _).tendsto' 1 1 (map_one _)).eventually (Lift.loc_ev χ w)] with g e
    show r g = 1
    simp [r, e]
  · show (r (prF w x) *ᵥ y) 0 • fn hd A χ = y 0 • SymplecticTransfer.rt ((1, x) : AdelicAlgebraUnits A) (fn hd A χ)
    rw [fn_loc hd A χ h, smul_smul]
    simp [r, mul_comm]
  · have := (match_iff (D := LocalAlgebraAt B w) ((nu hd _).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _))
      (fun y => ⟨uu hd _ y, (uu hd _).injective (sf _)⟩) g g').1 m
    simpa [this, tr, sf] using hasChar_chE (χ.loc_cont w) g
end
theorem badulescu_jacquetLanglands_rank_one : BadulescuJacquetLanglandsRank 1 := by
  rintro E _ _ _ B _ _ _ _ - - hd A σ ⟨μ, D, hμ, hD, h⟩
  have : FiniteDimensional E B := Module.finite_of_finrank_pos (by omega)
  obtain ⟨χ, t, rfl⟩ := line hd hμ hD h
  obtain ⟨-, μ', D', a, b, c⟩ := AutomorphicRepresentationsGL.charCusp E χ
  obtain ⟨s, hs⟩ := χ.exp
  refine ⟨chV χ, ⟨⟨s, ?_, fun φ m u g => ?_⟩, μ', D', a, b, ?_⟩, fun w ψ => ⟨_, locB_span_character hd A χ ψ, locGL_character χ w⟩⟩
  · have := congrArg norm (hs (Real.log 2))
    rw [t, Complex.norm_exp, Units.val_one, norm_one, eq_comm, Real.exp_eq_one_iff, Complex.re_mul_ofReal] at this
    exact (mul_eq_zero.1 this).resolve_right (Real.log_pos one_lt_two).ne'
  · rw [← hs]; exact AutomorphicRepresentationsGL.Cusp.IsChar.isCentralCharacter_of_isChar (π := ⟨_, AutomorphicRepresentationsGL.charCusp E χ⟩) rfl φ m _ g
  · rwa [show AutomorphicRepresentationsGL.𝒩 E (Fin 1) = ∅ from Set.eq_empty_of_forall_notMem fun U ⟨c, ⟨b, hb⟩, _⟩ => hb.ne (Subsingleton.elim _ _)] at c
theorem badB : BadB_ 1 := fun E _ _ _ B _ _ _ _ _ _ hd A μ D hμ hD σ σ' h h' X o o' => by
  have : FiniteDimensional E B := Module.finite_of_finrank_pos (by omega)
  obtain ⟨χ, -, rfl⟩ := line hd hμ hD h
  obtain ⟨χ', -, rfl⟩ := line hd hμ hD h'
  obtain ⟨y, y0⟩ := @exists_ne _ X.nontriv 0
  rw [show fn hd A χ = fn hd A χ' from funext fun g => smul_left_injective ℂ y0
    ((scalar_action_of_occ_span eLpNorm_zero (rightTranslate_fn hd A χ) o g y).symm.trans (scalar_action_of_occ_span eLpNorm_zero (rightTranslate_fn hd A χ') o' g y))]
theorem badM {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
    [StarModule E B] (hd : Module.finrank E B = 1 ^ 2) {A : Arch 1 (E := E) B} {μ D} (hμ : μ.IsHaarMeasure)
    (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ) {σ σ'} (h : SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ) (h' : SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ')
    (e : ∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B 1 w) (ρ : Rp (GLv (Fin 1) w)), IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentSplitPlace σ' ψ ρ) : σ = σ' := by
  have : FiniteDimensional E B := Module.finite_of_finrank_pos (by omega)
  obtain ⟨χ, -, rfl⟩ := line hd hμ hD h
  obtain ⟨χ', -, rfl⟩ := line hd hμ hD h'
  rw [Lift.heckeChar_eq_of_loc_eq (a := χ) (b := χ') (eventually_cofinite.1 e).toFinset fun w hw a => ?_]
  obtain ⟨ψ, ρ, p, q⟩ := not_not.1 fun n => hw ((Set.Finite.mem_toFinset _).2 n)
  obtain ⟨y, y0⟩ := @exists_ne _ p.1.2.1 0
  exact Units.ext (smul_left_injective ℂ y0 (LinearMap.congr_fun ((locB_span_scalar_eq_smul_one hd A χ p a).symm.trans (locB_span_scalar_eq_smul_one hd A χ' q a)) y))
theorem badC : BadC_ 1 := fun E _ _ _ B _ _ _ _ _ _ hd A μ D hμ hD σ σ' h h' e => by
  obtain rfl := badM hd hμ hD h h' e
  exact ⟨fun _ _ _ => id, fun _ _ _ => id, fun _ => id⟩
theorem badS : BadS_ 1 := fun E _ _ _ B _ _ _ _ _ _ _ hd A Pi c _ μ D hμ hD => by
  obtain ⟨χ, e, -⟩ := AutomorphicRepresentationsGL.gl1.2 E Pi
  obtain ⟨V, hV⟩ := Pi
  obtain rfl : V = chV χ := e
  have m := Submodule.mem_span_singleton_self (R := ℂ) fun g : AutomorphicRepresentationsGL.GA E (Fin 1) => (χ.χ (adelicDet g) : ℂ)
  have t : ∀ u, χ.χ (aI u) = 1 := fun u => Units.ext (by
    simpa [AutomorphicRepresentationsGL.adelicDet_adelicScalar_fin_one, AutomorphicRepresentationsGL.adelicDet_one] using c _ m u 1)
  have h := cusp_fn hd hμ hD (t _)
  have n : ∀ z, ‖(χ.χ z : ℂ)‖ = 1 := by
    obtain ⟨C, hC, k⟩ := AutomorphicRepresentationsGL.idele_cpt (K := E)
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (Units.continuous_val.comp χ.cont).continuousOn
    have a : ∀ z, ‖(χ.χ z : ℂ)‖ ≤ 1 := fun z => le_of_not_gt fun l => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M l
      obtain ⟨q, τ, p⟩ := k (z ^ n)
      exact hn.not_ge (by simpa [t, χ.triv] using hM _ p)
    refine fun z => (a z).antisymm ?_
    have := a z⁻¹
    rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at this
  have := AdelicTopologyLemmas.cnt A
  refine ⟨_, h, fun w ψ => ⟨_, locB_span_character hd A χ ψ, locGL_character χ w⟩, fun w _ => ?_,
    uch ((χ.χ.comp (th hd A)).comp (MonoidHom.inl _ _)) (χ.cont.comp ((th_cont hd A).comp (continuous_id.prodMk continuous_const)))
      fun g => n _, occ_uch_of_eigenfunction (Submodule.mem_span_singleton_self _) (fun g => rightTranslate_fn hd A χ _) (fun a => eLpNorm_const_smul ..)
      (nrm_ne hD h (Submodule.mem_span_singleton_self _) (fn_ne hd A χ)), ?_⟩
  · obtain ⟨d, r, a, b⟩ := exists_locD_jacquetLanglands_character hd A χ w
    exact ⟨d, r, a, _, locGL_character χ w, b⟩
  · obtain ⟨-, μ', D', a, b, k⟩ := hV
    refine ⟨μ', D', a, b, occ_uch_of_eigenfunction m (fun g => funext fun x => ?_) (fun a => by rw [map_smul]; exact eLpNorm_const_smul ..)
      (nrm_ne b k ⟨_, m, rfl⟩ fun z => (χ.χ _).ne_zero (congrFun z 1))⟩
    show (χ.χ (adelicDet (x * iA A g)) : ℂ) = χ.χ (th hd A (g, 1)) * χ.χ (adelicDet x)
    rw [th_arch, AutomorphicRepresentationsGL.adelicDet_mul, map_mul, Units.val_mul, mul_comm]
end LocalCoefficients.Loc
end
end
section
namespace LocalCoefficients
theorem tate11 : Tate11 := Loc.tate11 ClassFieldsTheory.deligne41
theorem scholze_localLanglandsRankOne : LocalLanglandsRankOne := fun x => ⟨_, Loc.isLocalLanglandsRankOne_of_tate tate11 x⟩
theorem local_jacquetLanglands_rank_one : LocalJacquetLanglandsRank 1 := Loc.local_jacquetLanglands_rank_one
theorem badulescu_jacquetLanglands_rank_one_holds : BadulescuJacquetLanglandsRank 1 := Loc.badulescu_jacquetLanglands_rank_one
theorem badS1 : BadS_ 1 := Loc.badS
theorem badB1 : BadB_ 1 := Loc.badB
theorem badC1 : BadC_ 1 := Loc.badC
end LocalCoefficients
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalCoefficients.Loc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Stab
variable {x : Pt} {ψ : AddChar x.K Circle} {χ : x.Kˣ →* ℂˣ} {m n j : ℕ} {γ : x.Kˣ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
lemma isLocallyConstant_and_hasCompactSupport_of_level {k : ℤ} {f : x.K → ℂ} (h : HasSupportAndPeriodLevel k f) : IsLocallyConstant f ∧ HasCompactSupport f :=
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    filter_upwards [((open_le x.v (-k)).preimage (continuous_sub_right y)).mem_nhds (show y ∈ _ by simp)] with z hz
    simpa using h.1 y (z - y) hz, HasCompactSupport.of_support_subset_isCompact (cpt_le x k) h.2⟩
lemma test {ρ : Representation ℂ (GG n x.v) V} (s : Smooth ρ) (h : 1 < n) (D : Dat ψ χ m γ) (y0 : V) :
    ∃ y, ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ y = ∫ t, fU χ⁻¹ m (-γ * t) * ℓ (ρ (N1 h t) y0) ∂sd x ψ := by
  have := (WeilGroupRankOne.psi.sd x ψ D.g).1
  have l := isLocallyConstant_and_hasCompactSupport_of_level ((Lv_fU (χ := χ⁻¹) D.c.inv (m := m) (by exact_mod_cast D.m0)).scale (-γ))
  have cs : Continuous fun t : x.K => single (⟨0, by omega⟩ : Fin n) (⟨1, h⟩ : Fin n) t := continuous_matrix fun a b => by
    simp only [single_apply]; split_ifs <;> fun_prop
  have c : Continuous (N1 (v := x.v) h) := Units.continuous_iff.2
    ⟨continuous_const.add cs, continuous_const.add (cs.comp continuous_neg)⟩
  simpa using ex_int' (φ := fun t => fU χ⁻¹ m (((-γ : x.Kˣ) : x.K) * t) • ρ (N1 h t) y0)
    ((l.1.prodMk ((LB.orb_lc s y0).comp_continuous c)).comp fun p => p.1 • p.2)
    (l.2.mono fun u hu c => hu (by simp only [c, zero_smul])) (sd x ψ)
variable {ρ : Representation ℂ (GG (j + 2) x.v) V} {Λ : V →ₗ[ℂ] ℂ} {y y0 : V}
lemma lhs (S : WhittakerFunctionalData ρ ψ Λ) (D : Dat ψ χ m γ) (h1 : Λ y0 = 1) (I : Inv m ρ 0 y0)
    (T : ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ y = ∫ t, fU χ⁻¹ m (-γ * t) * ℓ (ρ (N1 (by omega) t) y0) ∂sd x ψ) (g : GG 1 x.v) :
    Wf ρ Λ y (emb (by omega) g) * Loc.wf χ 1 g = (x.q : ℂ) ^ od γ * kap (sd x ψ) ψ⁻¹ χ⁻¹ m γ * iU m (g * sc 1) := by
  have := (WeilGroupRankOne.psi.sd x ψ D.g).1
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  have := T (Λ ∘ₗ ρ (DiagonalSingleUnit _ 0 (dt g)))
  simp only [LinearMap.comp_apply, w_N1 S, ← mul_assoc, integral_mul_const] at this
  have k := int_mul (dx := sd x ψ) (-γ) fun u => fU χ⁻¹ m u * ψ⁻¹ (u * (dt g / γ))
  have e : ∀ t : x.K, -(-γ * t * (dt g / γ)) = dt g * t := fun t => by field_simp
  simp only [Units.val_neg, AddChar.inv_apply, e] at k
  simp only [← AddChar.inv_apply] at k
  rw [gauss D.inv, show χ⁻¹⁻¹ = χ from MonoidHom.ext fun _ => inv_inv _, mul_div_cancel₀ _ γ.ne_zero, show od (-γ) = od γ by simp [od]] at k
  rw [Wf, embedding_rank_one_eq_diagonalSingleUnit, this, k, Loc.wf, iU, det_rankOne_mul, dt_sc_eq_self, mul_one, fU]
  split_ifs with a
  · rw [I.1 0 _ a, h1, invCharacterExtendZero_coe]; field_simp
  · simp
lemma rhs (S : WhittakerFunctionalData ρ ψ Λ) (D : Dat ψ χ m γ) (o : (m : ℤ) ≤ od γ) {w : ℂ} (h1 : Λ (ρ (Dge _ 0 γ) y0) = w) (I : Inv m ρ 0 y0)
    (T : ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ y = ∫ t, fU χ⁻¹ m (-γ * t) * ℓ (ρ (N1 (by omega) t) y0) ∂sd x ψ) (g : GG 1 x.v) :
    (selfDualVolume₂ ψ ^ (j * 1) : ℝ) * LowerUnipotentIntegral j (tρ ρ) (tΛ ρ Λ) (by omega) (tρ ρ (partialLongWeylElement₂ (j + 2) 1 x.v) y) g * Loc.wf χ⁻¹ 1 g =
      kap (sd x ψ) ψ χ m γ ^ (j + 1) * (x.q : ℂ) ^ (od γ * ((j + 2) * (j + 1) - (j + 2).choose 2)) *
        χ ((-γ) ^ (j + 1) * γ) * w * iU m (g * sc ((-γ) ^ (j + 1) * γ)) := by
  have := (WeilGroupRankOne.psi.sd x ψ D.g).1
  have m0 : (0 : ℤ) < m := by exact_mod_cast D.m0
  have h : 1 ≤ j + 2 := by omega
  have k0 : kap (sd x ψ) ψ χ m γ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ((kap_inv D).trans_ne (mul_ne_zero
    (zpow_ne_zero _ (q_ne x)) (pow_ne_zero _ vol_ne))))
  have q0 := q_ne x
  set c := (dt g)⁻¹ with hc
  set Y := tρ ρ (emb h g) (tρ ρ (partialLongWeylElement₂ (j + 2) 1 x.v) y) with hY
  have e1 := IJ_apply_emb (j := j) (ρ := tρ ρ) (Λ := tΛ ρ Λ) h g (tρ ρ (partialLongWeylElement₂ (j + 2) 1 x.v) y) 1
  obtain ⟨i, e2⟩ := to_pi D.g _ ((lowerUnipotentIntegral_eq_whittakerFunction S.tilde_whittakerData h (by omega : 1 + j < j + 2) Y).2 1)
  have P : ∀ z : Fin j → x.K, Wf (tρ ρ) (tΛ ρ Λ) Y (emb h 1 * lw h (of fun a (_ : Fin 1) => -z a.rev)) =
      (x.q : ℂ) ^ od c * ((x.q : ℂ) ^ (-od (-c / γ)) * kap (sd x ψ) ψ χ m γ * (fU χ⁻¹ m (-γ * (ex z 0 / (-c / γ : x.Kˣ))) *
        Wf ρ Λ (ρ (DiagonalSingleUnit _ 0 γ) y0) (AuxiliaryGLElement _ (0 + 1) (cs (-c / γ : x.Kˣ).val (ex z))))) := fun z => by
    rw [← inner D o S.w I (by omega) c _ (dif_neg (by omega)), ← int_mul c, map_one, one_mul, hY,
      ← pm (g := emb h g), ← w_emb, pm, Wf, tΛ, LinearMap.comp_apply, tρ_app, tρ_app, tρ_app,
      ← pm, ← pm, G_base, inverseTranspose_embed, embedding_rank_one_eq_diagonalSingleUnit, ← pm,
      show dt (invTranspose g) = c from Units.ext (by simp [hc, invTranspose]), ← G_scale (by omega), Units.val_one, one_mul]
    refine (T (Λ ∘ₗ ρ _)).trans ?_
    simp only [LinearMap.comp_apply, ← pm, auxiliaryGLElement_mul_transvection, mul_div_cancel_left₀ _ c.ne_zero, Wf]
  simp only [P] at i e2
  rw [integral_const_mul, integral_const_mul, recur D o S.w j 1 _ _ (by omega) (I.step γ)
    ((integrable_const_mul_iff (Ne.isUnit (mul_ne_zero (zpow_ne_zero _ q0) k0)) _).1
    ((integrable_const_mul_iff (Ne.isUnit (zpow_ne_zero _ q0)) _).1 i)), ← pm, ← Dge_succ, h1, ← mul_assoc,
    ← mul_assoc, mul_assoc _ _ (vl _ _ _ _ _ _ _), ← vl, auxValue_eq_pow_mul D.m0] at e2
  have nd : ‖g.val.det‖ = (x.q : ℝ) ^ od c := by
    rw [show g.val.det = dt g from rfl, norm_eq_qv_zpow_neg_od, hc, ← zpow_neg_one, completion_ord_zpow, residueCard_cast_eq]; simp
  rw [one_mul, nd, ← hY, LowerUnipotentIntegral] at e1
  push_cast at e1
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (zpow_ne_zero _ q0))] at e1
  rw [e1, mul_left_comm, e2, Loc.wf, iU, det_rankOne_mul, dt_sc_eq_self, fU, hc, div_inv_eq_mul, mul_comm (dt g)]
  split_ifs with a
  swap; · simp
  have n1 : od (-γ) = od γ := by simp [od]
  have := a.od m0
  rw [completion_ord_mul, completion_ord_mul, ← _root_.zpow_natCast, completion_ord_zpow, n1] at this
  rw [invCharacterExtendZero_coe, ← zpow_neg_one (dt g), completion_ord_zpow, show -1 * od (dt g) = (j + 2) * od γ by push_cast at this; linear_combination -this,
    ← _root_.zpow_natCast, ← zpow_mul, show od γ * ((j + 2) * (j + 1) - (j + 2).choose 2) =
      (j + 2) * od γ * j + (j + 2) * od γ + -(od γ * (j + 1 + 1).choose 2) by ring, zpow_add₀ q0, zpow_add₀ q0]
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_mul χ _ (dt g), Units.val_mul]
  field_simp
end LocalCoefficients.Stab
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open WeilDeligneTheory hiding ind dg
open Matrix hiding zpow_neg zpow_neg_one zpow_mul zpow_add
open WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Filter MeasureTheory WithZero SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg LocalHarmonicAnalysis.Ja LocalCoefficients.Loc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Stab
variable {x : Pt} {ψ : AddChar x.K Circle} {χ : x.Kˣ →* ℂˣ} {m n j : ℕ} {γ : x.Kˣ}
lemma gen_of {ρ : AutomorphicComparison.Rp (GG n x.v)} {ρ' : AutomorphicComparison.Rp (GG 1 x.v)} {P}
    (G : GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P) : AutomorphicRepresentationsGL.Generic ρ ψ := by
  by_contra h
  obtain ⟨-, -, Ψ, a, b⟩ := G
  obtain rfl : Ψ = 0 := (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 (by
    rintro _ ⟨W, c, W', -, rfl⟩
    obtain rfl : W = 0 := by_contra fun e => h ⟨W, c, e⟩
    funext s; simp [PsiJ, intN])) a)
  obtain ⟨y, hy⟩ := b.2
  simpa using hy (y + 1 : ℝ) (by simp)
lemma eps_lt {ρ : AutomorphicComparison.Rp (GG (j + 2) x.v)} {Λ ω} (S : WhittakerFunctionalData ρ.π ψ Λ) (c : IsLocalCentralCharacter ρ ω) : ∀ᶠ m : ℕ in atTop, ∀ χ γ ρ' ε,
    Dat ψ χ m γ → (m : ℤ) ≤ od γ → IsIsomorphicRep ρ' (chr x χ) → LEpsilonFactorsOfLt ρ ρ' ψ 1 1 ε →
    ∀ s, ε s = ω γ * tate x (χ * E.om x s) ψ (sd x ψ) ^ (j + 2) := by
  obtain ⟨y0, h1, h2⟩ := ex_lev S
  filter_upwards [h2, eventually_gt_atTop 0] with m hm m0 χ γ ρ' ε D o i L s
  have := (WeilGroupRankOne.psi.sd x ψ D.g).1
  have I : Inv m ρ.π 0 y0 := ⟨fun k u hu => hm _ (Dk_mem_principalCongruenceSubgroup m0 k hu), fun k h z _ hz => hm _ (Lk_mem_principalCongruenceSubgroup m0 h hz)⟩
  obtain ⟨y, T⟩ := test S.s (by omega : 1 < j + 2) D y0
  obtain ⟨a, a0, Z⟩ := exists_zeta_indicator_quot_eq (x := x) m0
  have w : Λ (ρ.π (Dge _ 0 γ) y0) = ω γ := by
    rw [show Dge (j + 2) 0 γ = GeneralLinearGroup.scalar _ γ from Units.ext (by
      rw [Dge, diagonalGL_val]; simp [GeneralLinearGroup.scalar]), c γ]; simp [h1]
  have g' : (chr x χ).Good := (sc_chr D.c).2.1
  have sg : centralCharacterNegOne ρ' = χ (-1) := by
    have : Nontrivial ρ'.Y := i.elim fun e _ => e.toEquiv.nontrivial_congr.2 g'.2.1
    refine Ld.sgn_eq (LinearMap.ext fun z => ?_)
    rw [sc_of (Lc.RIso.symm i), dt_scalar]; rfl
  have := L.2.2 _ (S.wh.2 ⟨y, rfl⟩) _ ((mem_whittaker_iff_eq_wf i).2 ⟨1, rfl⟩) _ _ (by
      rw [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
      simp only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul, lhs S D h1 I T]
      exact Z _ _ _) (by
      rw [tilde_Wf, rt_Wf_eq_Wf_apply, tilde_whittaker_eq_inv, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
      exact (funext (rhs S D o w I T) ▸ Z _ _ _ :)) s
  have k := kap_inv (dx := sd x ψ) D
  have q0 := q_ne x
  rw [(WeilGroupRankOne.psi.sd x ψ D.g).2, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (q_pos x).le,
    show -(nPsi x ψ : ℝ) / 2 * (2 : ℕ) = (-nPsi x ψ : ℤ) by push_cast; ring, Real.rpow_intCast, Complex.ofReal_zpow,
    Complex.ofReal_natCast, ← zpow_add₀ q0, add_neg_cancel, zpow_zero] at k
  have n1 : od (-γ) = od γ := by simp [od]
  have nb : ∀ z, MirabolicRankinSelberg.nt ((-γ) ^ (j + 1) * γ) z = (x.q : ℂ) ^ (-((j + 2) * od γ) * z) := fun z => by
    rw [MirabolicRankinSelberg.nt, norm_eq_qv_zpow_neg_od, completion_ord_mul, ← _root_.zpow_natCast, completion_ord_zpow, n1, Lc.zpow_cpow (residueCard_pos₃ _), ← residueCard_cast_eq]
    congr 1; push_cast; ring
  have m1 : (χ (-1) : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  rw [sg, nb, show -γ = -1 * γ by simp, mul_pow, map_mul χ, map_mul χ, map_pow, map_pow] at this
  simp only [MirabolicRankinSelberg.nt, Units.val_one, norm_one, Complex.ofReal_one, Complex.one_cpow, mul_one, Units.val_mul,
    Units.val_pow_eq_pow_val, Nat.add_succ_sub_one] at this
  rw [E.tate_mul_normQuasicharacter, tate_kap D, ← D.od, Lc.zpow_cpow (q_pos x)]
  have ch : (((j + 2).choose 2 : ℕ) : ℂ) = (j + 2) * (j + 1) / 2 := by rw [Nat.cast_choose_two]; push_cast; ring
  have e : (x.q : ℂ) ^ (od γ * ((j + 2) * (j + 1) - (j + 2).choose 2)) *
      (x.q : ℂ) ^ (-((j + 2) * od γ : ℂ) * ((((j + 2 : ℕ) : ℂ) - (1 : ℕ)) / 2 - (1 - s))) =
      ((x.q : ℂ) ^ od γ * (x.q : ℂ) ^ (((-od γ : ℤ) : ℂ) * s)) ^ (j + 2) := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ q0, ← Complex.cpow_add _ _ q0,
      ← Complex.cpow_nat_mul]
    congr 1; push_cast; rw [ch]; ring
  apply mul_left_cancel₀ (mul_ne_zero m1 a0)
  rw [Complex.ofReal_natCast]
  linear_combination -(χ (-1) : ℂ) ^ (j + 1) * a * ε s * k - kap (sd x ψ) ψ χ m γ * this +
    kap (sd x ψ) ψ χ m γ ^ (j + 2) * (χ (-1) : ℂ) ^ (j + 1) * (χ γ : ℂ) ^ (j + 2) * ω γ * a * e
lemma ev_one {P : Polynomial ℂ} (h : ∀ s, evq x.v P s = 1) : P = 1 :=
  Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((qv x.v ^ k : ℝ) : ℂ))
    (Complex.ofReal_injective.comp (pow_right_injective₀ (residueCard_pos₃ _) (q1 x).ne')) fun k => by
      simpa [evq] using h (-k))
theorem stability_rank_add_two (j : ℕ) : Stab_ (j + 2) := fun x ρ ω σ ψ g c h hω G => by
  by_cases gn : AutomorphicRepresentationsGL.Generic ρ ψ
  swap
  · refine ⟨0, fun χ ρ' _ _ _ => ⟨?_, ?_⟩⟩
    · rintro P (⟨-, a⟩ | ⟨l, -⟩ | ⟨l, -⟩)
      exacts [absurd (gen_of a) gn, by omega, by omega]
    · rintro P Pd ε (⟨-, a⟩ | ⟨l, -⟩ | ⟨l, -⟩)
      exacts [absurd (gen_of a.1) gn, by omega, by omega]
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic G.1 G.2 g gn
  obtain ⟨m, hm, m0⟩ := ((eps_lt S c).and (eventually_gt_atTop 0)).exists
  obtain ⟨N, h1, h2, h3, h4, h5, h6⟩ := ((eventually_exists_zeta_quotient_of_conductor S (by omega)).and ((eventually_exists_zeta_quotient_of_conductor S.tilde_whittakerData (by omega)).and ((eps_stab G h hω).and
    ((L_stab h).and ((eventually_ge_atTop (2 * m)).and (eventually_ge_atTop (m - nPsi x ψ).toNat)))))).exists
  refine ⟨N, fun χ ρ' cχ l i => ?_⟩
  have A : ∀ P, GeneratesLFactorIdeal x.v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P → P = 1 := fun P a => P_one a (by
    rintro _ ⟨W, b, W', d, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 b
    obtain ⟨z, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 d
    rw [psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
    simpa only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul] using h1 χ cχ l y z _)
  refine ⟨?_, ?_⟩
  · rintro P (⟨-, a⟩ | ⟨l, -⟩ | ⟨l, -⟩)
    exacts [by obtain rfl := A P a; exact ⟨rfl, fun z => by rw [h4 χ cχ l, evq, Polynomial.eval_one]⟩, by omega, by omega]
  rintro P Pd ε (⟨-, a⟩ | ⟨l, -⟩ | ⟨l, -⟩)
  rotate_left; omega; omega
  obtain rfl := A P a.1
  obtain rfl : Pd = 1 := P_one a.2.1 (by
    rintro _ ⟨W, b, W', d, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 b
    obtain ⟨z, rfl⟩ := (mem_whittaker_iff_eq_wf i).1 d
    rw [tilde_Wf, tilde_whittaker_eq_inv, psi_eq_quotientZetaIntegral_lowerUnipotentIntegral ψ (by omega : 1 ≤ j + 2)]
    simpa only [IJ_zero_eq_Wf, zero_mul, pow_zero, Complex.ofReal_one, one_mul] using
      h2 χ⁻¹ cχ.inv (cond_inv.symm ▸ l) y z _)
  obtain ⟨γ, hγ⟩ := (ClassFieldsTheory.stab x ψ _ χ G (WeilGroupRankOne.psi.sd x ψ G).1 cχ (by omega)).1
  have D : Dat ψ χ m γ := ⟨G, cχ, m0, by omega, hγ⟩
  exact ⟨rfl, rfl, fun z => (hm χ γ ρ' ε D (by rw [D.od]; omega) i a z).trans (h3 χ cχ l γ hγ z).symm⟩
theorem stability_rank_one : Stab_ 1 := fun x ρ ω σ ψ g c h hω G => by
  obtain ⟨cω, i⟩ := ch1_spec g
  obtain rfl : ω = ch1 ρ := IsCharacterOfDet.uniq g (fun a y => by
    rw [show a = GeneralLinearGroup.scalar _ (dt a) from Units.ext (Matrix.ext fun p q => by
      simp [GeneralLinearGroup.scalar, Subsingleton.elim p 0, Subsingleton.elim q 0]), c, dt_scalar]; rfl) (sc_of i)
  have e : ch σ = chQ x (ch1 ρ) := congrArg subgroupExtendByZero₃ (funext fun w => by
    rw [← hω w]; simp [Matrix.trace, det_fin_one])
  refine ⟨cond x (ch1 ρ) + 1, fun χ ρ' cχ l i' => ?_⟩
  have c0 : cond x (ch1 ρ * χ) ≠ 0 := by rw [ClassFieldsTheory.H.cond_mul cχ cω (by omega)]; omega
  have L := linv (ω := ch1 ρ * χ) (cω.mul cχ : Continuous ⇑(ch1 ρ * χ))
  have L' := linv (ω := (ch1 ρ * χ)⁻¹) (cω.mul cχ : Continuous ⇑(ch1 ρ * χ)).inv
  simp only [Loc.al, cond_inv, if_neg c0, zero_mul, sub_zero] at L L'
  obtain ⟨a, b⟩ := LocalCoefficients.tate11 x _ _ ρ ρ' ψ cω cχ (Lc.RIso.symm i) i' G
  rw [e, ← chQ_mul]
  exact ⟨fun P p => ⟨ev_one fun s => (a P p s).trans (L s), a P p⟩, fun P Pd ε p =>
    ⟨ev_one fun s => (b P Pd ε p s).1.trans (L s), ev_one fun s => (b P Pd ε p s).2.1.trans (L' s), fun s => (b P Pd ε p s).2.2⟩⟩
end LocalCoefficients.Stab
namespace LocalCoefficients
theorem stab : ∀ n, 0 < n → Stab_ n
  | 1, _ => Stab.stability_rank_one
  | j + 2, _ => Stab.stability_rank_add_two j
theorem pair_factors_stable_range (n : ℕ) : PairFactorsStableRange n := fun x s h ρ ψ => by
  by_cases H : SC ρ ∧ GoodPsi x ψ
  · obtain ⟨ω, c⟩ := Lt.exists_isLocalCentralCharacter H.1.2.1
    obtain ⟨N, hN⟩ := stab n H.1.1 x ρ ω (s n ρ) ψ H.1.2.1 c (h.1 n ρ H.1) (h.2 n ρ ω H.1 c) H.2
    refine ⟨N, fun χ ρ' cχ l i => ?_⟩
    have e : SC ρ' → ch (s 1 ρ') = chQ x χ := fun a => congrArg subgroupExtendByZero₃ (funext fun w => by
      rw [← h.2 1 ρ' χ a (fun z => LinearMap.ext fun y => by rw [sc_of (Lc.RIso.symm i), dt_scalar]; rfl) w]
      simp [Matrix.trace, det_fin_one])
    exact ⟨fun P _ a _ p => e a ▸ ((hN χ ρ' cχ l i).1 P p).2, fun P Pd ε _ a _ p => e a ▸ ((hN χ ρ' cχ l i).2 P Pd ε p).2.2⟩
  · exact ⟨0, fun _ _ _ _ _ => ⟨fun _ a _ b => absurd ⟨a, b⟩ H, fun _ _ _ a _ b => absurd ⟨a, b⟩ H⟩⟩
end LocalCoefficients
end
end
section
namespace LocalCoefficients
open AutomorphicRepresentationsGL WeilDeligneTheory
theorem PrincipalSeriesSegments.fact_weilGroupTheorems : Fact WeilGroupTheorems := ⟨_root_.LocalCoefficients.wlf⟩
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
theorem z98 : SegmentProductWhittakerType := PrincipalSeriesSegments.z98
theorem psPair (T : Tate11) : PsPair := PrincipalSeriesSegments.pair ClassFieldsTheory.deligne41 T
theorem psRec : PsRec := PrincipalSeriesSegments.psRec
theorem psChar (T : Tate11) : PsChar := PrincipalSeriesSegments.psChar ClassFieldsTheory.deligne41 T
theorem stChar (T : Tate11) : StChar := PrincipalSeriesSegments.stChar ClassFieldsTheory.deligne41 T
theorem stSt (T : Tate11) : StSt := PrincipalSeriesSegments.stSt ClassFieldsTheory.deligne41 T
theorem isStChar (T : Tate11) : IsStChar := PrincipalSeriesSegments.isStChar ClassFieldsTheory.deligne41 T
theorem psPair_link (h : LocalLanglandsGL) : PsPair := fun x n m ρ ρ' φ φ' ψ P Pd ε hn hm S S' gp w w' l => by
  obtain ⟨r, R, -⟩ := h
  rw [← psRec x _ (R x) n ρ φ S, ← psRec x _ (R x) m ρ' φ' S']
  exact (R x).pair n m ρ ρ' ψ P Pd ε hn hm S.1 S'.1 gp w w' l
theorem rec_std (S : SupercuspidalCorrespondenceExists) (x : Pt) (n : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) (φ) (h : CharStd x ρ φ) :
    rec' x _ ρ = φ := psRec x _ ((recs S).1 x) n ρ φ h
theorem specialWeilDeligneParameter_holds : SpecialWeilDeligneParameter := PrincipalSeriesSegments.specialWeilDeligneParameter_principalSeries
theorem recTwistedSteinberg_of_supercuspidal (S : SupercuspidalCorrespondenceExists) : RecTwistedSteinberg := PrincipalSeriesSegments.recTwistedSteinberg_holds (ht S)
theorem recUnramifiedTwistSteinberg_of_supercuspidal (S : SupercuspidalCorrespondenceExists) : RecUnramifiedTwistSteinberg := PrincipalSeriesSegments.recUnramifiedTwistSteinberg_holds (ht S)
theorem hecke_recUnramifiedFrobenius_of_supercuspidal (S : SupercuspidalCorrespondenceExists) : HeckeRecUnramifiedFrobenius := PrincipalSeriesSegments.hecke_recUnramifiedFrobenius_holds (ht S)
theorem recAbsDet_of_supercuspidal (S : SupercuspidalCorrespondenceExists) : RecAbsDet := PrincipalSeriesSegments.recAbsDet_holds (ht S)
theorem ps_all : PsPair ∧ PsChar ∧ StChar ∧ StSt ∧ IsStChar :=
  ⟨psPair tate11, psChar tate11, stChar tate11, stSt tate11, isStChar tate11⟩
theorem psUnl : UnlinkedSegmentInduction := PrincipalSeriesSegments.psUnl
theorem psIrr : PsIrr := PrincipalSeriesSegments.psIrr
theorem psAll : PsAll := PrincipalSeriesSegments.psAll
theorem psProd : PsProd := PrincipalSeriesSegments.psProd ClassFieldsTheory.deligne41 tate11
theorem psGen : PsGen := PrincipalSeriesSegments.psGen ClassFieldsTheory.deligne41 tate11
theorem pairFactorsWeilDeligne_holds : PairFactorsWeilDeligne := fun x n m _ ρ ρ' φ φ' ψ P Pd ε U hn hm S S' G w w' h e s => by
  have := psPair tate11 x n m ρ ρ' φ φ' ψ P Pd ε hn hm S S' G w w' h s
  rw [← e] at this
  exact ⟨this.1.trans (wlf.par.L x _ U s), this.2.2.trans (E.parEps ClassFieldsTheory.deligne41 psi' x _ U ψ s G)⟩
theorem steinbergFactorsWeilDeligne_holds : SteinbergFactorsWeilDeligne := fun x k χ χ' ψ c c' G => by
  have d : Continuous (χ * χ') := c.mul c'
  have b := PrincipalSeriesSegments.seg_chr c' Lc.RIso.refl
  refine ⟨?_, fun n ρ V Vd P Pd ε a v vd h s => ?_⟩
  · obtain ⟨ρ, a⟩ := ZelevinskyClassification.seg_ex (k := k) (PrincipalSeriesSegments.sc_chr c) (one_mul _).symm
    obtain ⟨V, v⟩ := (specialWeilDeligneParameter_holds x _ k d).1
    exact ⟨ρ, V, a, v, LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x _ _ _ _ ψ k.succ_pos one_pos a.2.1 b.2.1 G (PrincipalSeriesSegments.gen_seg G a) (PrincipalSeriesSegments.gen_seg G b)⟩
  · have := (stSt tate11 x n 1 k 0 χ χ' ρ _ ψ P Pd ε c c' a b G h).1 s
    simp only [Nat.zero_le, min_eq_right, zero_add, Finset.range_one, Finset.sum_singleton, add_zero, mul_zero,
      Nat.sub_zero, PrincipalSeriesSegments.dual_specialParameter d] at this
    rw [← (specialWeilDeligneParameter_holds x _ k d).2 V v, ← (specialWeilDeligneParameter_holds x (χ * χ')⁻¹ k d.inv).2 Vd vd] at this
    exact ⟨this.1.trans (wlf.par.L x _ V s), this.2.1.trans (wlf.par.L x _ Vd s),
      this.2.2.trans (E.parEps ClassFieldsTheory.deligne41 psi' x _ V ψ s G)⟩
end LocalCoefficients
end
