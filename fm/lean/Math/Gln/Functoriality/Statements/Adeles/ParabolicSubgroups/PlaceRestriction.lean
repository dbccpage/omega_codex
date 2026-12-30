import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.LeviSubgroup
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent Fa Fin')
open RamanujanSelberg (GK)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ}
theorem levi_one {A : Type} [CommRing A] : HasLeviBlocks (1 : GL (Fin (∑ i, m i)) A) (fun _ => 1) := by
  have := levi_leviMatrix₂ (1 : ∀ i, GL (Fin (m i)) A)
  rwa [map_one] at this
def cut {A : Type} [CommRing A] (J : GL (Fin n) A →* GK K n) (R : GK K n →* GL (Fin n) A) (sec : ∀ a, R (J a) = a)
    (com : ∀ a g, R g = 1 → J a * g = g * J a) : GK K n →* GK K n where
  toFun g := g * (J (R g))⁻¹
  map_one' := by simp
  map_mul' g h := by
    have x : R (h * (J (R h))⁻¹) = 1 := by rw [map_mul, map_inv, sec, mul_inv_cancel]
    have e := com (R g)⁻¹ _ x
    rw [map_inv] at e
    rw [map_mul, map_mul, _root_.mul_inv_rev, mul_assoc g (J (R g))⁻¹, e]
    simp only [mul_assoc]
theorem smooth_comp_of_contDiff_archimedean (c : GK K n →* GK K n) (L : ArchimedeanMatrixAlgebra₂ K n → ArchimedeanMatrixAlgebra₂ K n) (hL : ContDiff ℝ ∞ L)
    (e : ∀ h : ArchimedeanGL₃ K n, ∃ h', c (h, 1) = (h', 1) ∧ rI h' = L (rI h)) {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    RankinSelbergTheory.Sm fun g => φ (c g) := fun g => by
  have m : Set.MapsTo L (Set.range (rI (K := K) (n := n))) (Set.range (rI (K := K) (n := n))) := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨h', -, e2⟩ := e h
    exact ⟨h', e2⟩
  refine ((hs (c g)).comp hL.contDiffOn m).congr ?_
  rintro _ ⟨h, rfl⟩
  obtain ⟨h', e1, e2⟩ := e h
  rw [Function.comp_apply, e2.symm, RankinSelbergTheory.A1.localChart_matrixRealisation, RankinSelbergTheory.A1.localChart_matrixRealisation, map_mul, e1]
theorem fin_of (c : GK K n →* GK K n)
    (hk : ∀ k ∈ ArchimedeanMaximalCompactGL K n, ∃ k' ∈ ArchimedeanMaximalCompactGL K n, c (k, 1) = (k', 1))
    (hU : ∀ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) → ∃ U' : Subgroup (GF K n), IsOpen (U' : Set (GF K n)) ∧
      ∀ u ∈ U', ∃ u' ∈ U, c (1, u) = (1, u'))
    (hs : ∀ φ : Fa K n, RankinSelbergTheory.Sm φ → RankinSelbergTheory.Sm fun g => φ (c g)) {φ : Fa K n} (h : Fin' φ) : Fin' fun g => φ (c g) where
  sm := hs _ h.sm
  lev := by
    obtain ⟨U, o, hf⟩ := h.lev
    obtain ⟨U', o', e⟩ := hU U o
    refine ⟨U', o', fun u hu g => ?_⟩
    obtain ⟨u', hu', e'⟩ := e u hu
    show φ (c (g * (1, u))) = φ (c g)
    rw [map_mul, e']
    exact hf u' hu' _
  kf := by
    have := h.kf
    unfold IsRightTranslationFinite at this ⊢
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k φ) ''
      ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n))).map (LinearMap.funLeft ℂ ℂ c)) ?_
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨k, hk', rfl⟩, rfl⟩
    obtain ⟨k', h1, h2⟩ := hk k hk'
    refine ⟨SymplecticTransfer.rt ((k', 1) : GK K n) φ, Submodule.subset_span ⟨_, ⟨k', h1, rfl⟩, rfl⟩, ?_⟩
    funext g
    show φ (c g * (k', 1)) = φ (c (g * (k, 1)))
    rw [map_mul, h2]
end InducedModule.Grp
end
end
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent Fa Fin')
open RamanujanSelberg (GK)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ} (w : RP K)
theorem realPlaceInclusion_apply_same (a : GL (Fin n) ℝ) : (jR w a : GK K n).1.1 w = a := Pi.mulSingle_eq_same _ _
theorem realPlaceInclusion_apply_of_ne {u : RP K} (h : u ≠ w) (a : GL (Fin n) ℝ) : (jR w a : GK K n).1.1 u = 1 := Pi.mulSingle_eq_of_ne h _
theorem sec_R (a : GL (Fin n) ℝ) : pRe w (jR w a : GK K n) = a := realPlaceInclusion_apply_same w a
theorem realPlaceInclusion_commute (a : GL (Fin n) ℝ) (g : GK K n) (h : pRe w g = 1) : jR w a * g = g * jR w a := by
  refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
  · show (jR w a : GK K n).1.1 u * g.1.1 u = g.1.1 u * (jR w a : GK K n).1.1 u
    by_cases e : u = w
    · subst e
      have h' : g.1.1 u = 1 := h
      rw [h', one_mul, mul_one]
    · rw [realPlaceInclusion_apply_of_ne w e, one_mul, mul_one]
  · show (1 : CP K → GL (Fin n) ℂ) * g.1.2 = g.1.2 * 1
    rw [one_mul, mul_one]
  · show (1 : GL (Fin n) (FiniteAdeles₄ K)) * g.2 = g.2 * 1
    rw [one_mul, mul_one]
abbrev cR : GK K n →* GK K n := cut (jR w) (pRe w) (sec_R w) (realPlaceInclusion_commute w)
theorem awayFromRealPlace_apply (g : GK K n) : cR w g = g * (jR w (pRe w g))⁻¹ := rfl
theorem cR_mk_one_right (h : ArchimedeanGL₃ K n) : cR w ((h, 1) : GK K n) = ((fun u => if u = w then 1 else h.1 u, h.2), 1) := by
  rw [awayFromRealPlace_apply]
  refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
  · show h.1 u * ((jR w (h.1 w) : GK K n).1.1 u)⁻¹ = if u = w then 1 else h.1 u
    by_cases e : u = w
    · subst e
      rw [realPlaceInclusion_apply_same, mul_inv_cancel, if_pos rfl]
    · rw [realPlaceInclusion_apply_of_ne w e, inv_one, mul_one, if_neg e]
  · show h.2 * (1 : CP K → GL (Fin n) ℂ)⁻¹ = h.2
    rw [inv_one, mul_one]
  · show (1 : GL (Fin n) (FiniteAdeles₄ K)) * 1⁻¹ = 1
    rw [inv_one, mul_one]
theorem cR_mk_one_left (u : GF K n) : cR w ((1, u) : GK K n) = (1, u) := by
  rw [awayFromRealPlace_apply, show pRe w ((1, u) : GK K n) = 1 from rfl, map_one, inv_one, mul_one]
def lR (M : ArchimedeanMatrixAlgebra₂ K n) : ArchimedeanMatrixAlgebra₂ K n := (fun u => if u = w then 1 else M.1 u, M.2)
theorem contDiff_awayFromRealPlace_lift : ContDiff ℝ ∞ (lR (n := n) w) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun u => ?_) contDiff_snd
  by_cases e : u = w
  · simp only [if_pos e]; exact contDiff_const
  · simp only [if_neg e]; exact (contDiff_pi.1 contDiff_id u).comp contDiff_fst
theorem fin_R {φ : Fa K n} (h : Fin' φ) : Fin' fun g => φ (g * (jR w (pRe w g))⁻¹) := by
  refine fin_of (cR w) (fun k hk => ⟨(fun u => if u = w then 1 else k.1 u, k.2), ?_, cR_mk_one_right w k⟩)
    (fun U o => ⟨U, o, fun u hu => ⟨u, hu, cR_mk_one_left w u⟩⟩) (fun φ hs => smooth_comp_of_contDiff_archimedean (cR w) (lR w) (contDiff_awayFromRealPlace_lift w) (fun y => ⟨_, cR_mk_one_right w y, ?_⟩) hs) h
  · refine ⟨fun u _ => ?_, hk.2⟩
    by_cases e : u = w
    · simp only [if_pos e]; exact (UnitaryMaximalCompact ℝ (Fin n)).one_mem
    · simp only [if_neg e]; exact hk.1 u (Set.mem_univ u)
  · refine Prod.ext (funext fun u => ?_) rfl
    show ((if u = w then (1 : GL (Fin n) ℝ) else y.1 u) : GL (Fin n) ℝ).val = if u = w then (1 : Matrix (Fin n) (Fin n) ℝ) else (y.1 u).val
    split_ifs <;> rfl
theorem placeInclusionData_real : PlaceInclusionData (K := K) (fun _ => jR w) (fun _ => pRe w) fun n => UnitaryMaximalCompact ℝ (Fin n) where
  cJ n := LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w
  cR n := (continuous_apply w).comp (continuous_fst.comp continuous_fst)
  sec n a := sec_R w a
  commuteOfEqOne₂ n a g h := realPlaceInclusion_commute w a g h
  kJ n a ha := by
    refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun u => ?_, fun u => one_mem _, one_mem _⟩
    by_cases e : u = w
    · subst e; rw [realPlaceInclusion_apply_same]; exact ha
    · rw [realPlaceInclusion_apply_of_ne w e]; exact one_mem _
  kR n k hk := (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hk).1 w
  levJ r m p y h := by
    refine ⟨fun u => ?_, fun u => levi_one, levi_one⟩
    by_cases e : u = w
    · subst e; simp only [realPlaceInclusion_apply_same]; exact h
    · simp only [realPlaceInclusion_apply_of_ne w e]; exact levi_one
  levR r m p y h := h.1 w
  fin n φ h := fin_R w h
end InducedModule.Grp
end
end
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent Fa Fin')
open RamanujanSelberg (GK)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ} (w : CP K)
theorem complexPlaceInclusion_apply_same (a : GL (Fin n) ℂ) : (jC w a : GK K n).1.2 w = a := Pi.mulSingle_eq_same _ _
theorem complexPlaceInclusion_apply_of_ne₂ {u : CP K} (h : u ≠ w) (a : GL (Fin n) ℂ) : (jC w a : GK K n).1.2 u = 1 := Pi.mulSingle_eq_of_ne h _
theorem sec_C (a : GL (Fin n) ℂ) : complexPlaceProjection w (jC w a : GK K n) = a := complexPlaceInclusion_apply_same w a
theorem complexPlaceInclusion_commute (a : GL (Fin n) ℂ) (g : GK K n) (h : complexPlaceProjection w g = 1) : jC w a * g = g * jC w a := by
  refine Prod.ext (Prod.ext ?_ (funext fun u => ?_)) ?_
  · show (1 : RP K → GL (Fin n) ℝ) * g.1.1 = g.1.1 * 1
    rw [one_mul, mul_one]
  · show (jC w a : GK K n).1.2 u * g.1.2 u = g.1.2 u * (jC w a : GK K n).1.2 u
    by_cases e : u = w
    · subst e
      have h' : g.1.2 u = 1 := h
      rw [h', one_mul, mul_one]
    · rw [complexPlaceInclusion_apply_of_ne₂ w e, one_mul, mul_one]
  · show (1 : GL (Fin n) (FiniteAdeles₄ K)) * g.2 = g.2 * 1
    rw [one_mul, mul_one]
abbrev cC : GK K n →* GK K n := cut (jC w) (complexPlaceProjection w) (sec_C w) (complexPlaceInclusion_commute w)
theorem cC_apply (g : GK K n) : cC w g = g * (jC w (complexPlaceProjection w g))⁻¹ := rfl
theorem cC_h (h : ArchimedeanGL₃ K n) : cC w ((h, 1) : GK K n) = ((h.1, fun u => if u = w then 1 else h.2 u), 1) := by
  rw [cC_apply]
  refine Prod.ext (Prod.ext ?_ (funext fun u => ?_)) ?_
  · show h.1 * (1 : RP K → GL (Fin n) ℝ)⁻¹ = h.1
    rw [inv_one, mul_one]
  · show h.2 u * ((jC w (h.2 w) : GK K n).1.2 u)⁻¹ = if u = w then 1 else h.2 u
    by_cases e : u = w
    · subst e
      rw [complexPlaceInclusion_apply_same, mul_inv_cancel, if_pos rfl]
    · rw [complexPlaceInclusion_apply_of_ne₂ w e, inv_one, mul_one, if_neg e]
  · show (1 : GL (Fin n) (FiniteAdeles₄ K)) * 1⁻¹ = 1
    rw [inv_one, mul_one]
theorem cC_f (u : GF K n) : cC w ((1, u) : GK K n) = (1, u) := by
  rw [cC_apply, show complexPlaceProjection w ((1, u) : GK K n) = 1 from rfl, map_one, inv_one, mul_one]
def lC (M : ArchimedeanMatrixAlgebra₂ K n) : ArchimedeanMatrixAlgebra₂ K n := (M.1, fun u => if u = w then 1 else M.2 u)
theorem contDiff_awayFromComplexPlace_lift : ContDiff ℝ ∞ (lC (n := n) w) := by
  refine ContDiff.prodMk contDiff_fst (contDiff_pi.2 fun u => ?_)
  by_cases e : u = w
  · simp only [if_pos e]; exact contDiff_const
  · simp only [if_neg e]; exact (contDiff_pi.1 contDiff_id u).comp contDiff_snd
theorem fin_C {φ : Fa K n} (h : Fin' φ) : Fin' fun g => φ (g * (jC w (complexPlaceProjection w g))⁻¹) := by
  refine fin_of (cC w) (fun k hk => ⟨(k.1, fun u => if u = w then 1 else k.2 u), ?_, cC_h w k⟩)
    (fun U o => ⟨U, o, fun u hu => ⟨u, hu, cC_f w u⟩⟩) (fun φ hs => smooth_comp_of_contDiff_archimedean (cC w) (lC w) (contDiff_awayFromComplexPlace_lift w) (fun y => ⟨_, cC_h w y, ?_⟩) hs) h
  · refine ⟨hk.1, fun u _ => ?_⟩
    by_cases e : u = w
    · simp only [if_pos e]; exact (UnitaryMaximalCompact ℂ (Fin n)).one_mem
    · simp only [if_neg e]; exact hk.2 u (Set.mem_univ u)
  · refine Prod.ext rfl (funext fun u => ?_)
    show ((if u = w then (1 : GL (Fin n) ℂ) else y.2 u) : GL (Fin n) ℂ).val = if u = w then (1 : Matrix (Fin n) (Fin n) ℂ) else (y.2 u).val
    split_ifs <;> rfl
theorem placeInclusionData_complex : PlaceInclusionData (K := K) (fun _ => jC w) (fun _ => complexPlaceProjection w) fun n => UnitaryMaximalCompact ℂ (Fin n) where
  cJ n := LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w
  cR n := (continuous_apply w).comp (continuous_snd.comp continuous_fst)
  sec n a := sec_C w a
  commuteOfEqOne₂ n a g h := complexPlaceInclusion_commute w a g h
  kJ n a ha := by
    refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun u => one_mem _, fun u => ?_, one_mem _⟩
    by_cases e : u = w
    · subst e; rw [complexPlaceInclusion_apply_same]; exact ha
    · rw [complexPlaceInclusion_apply_of_ne₂ w e]; exact one_mem _
  kR n k hk := (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hk).2.1 w
  levJ r m p y h := by
    refine ⟨fun u => levi_one, fun u => ?_, levi_one⟩
    by_cases e : u = w
    · subst e; simp only [complexPlaceInclusion_apply_same]; exact h
    · simp only [complexPlaceInclusion_apply_of_ne₂ w e]; exact levi_one
  levR r m p y h := h.2.1 w
  fin n φ h := fin_C w h
end InducedModule.Grp
end
end
section
open NumberField IsDedekindDomain Matrix Topology
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.Grp
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ gl_ext continuous_localComponent₂ finiteEmbedding_fst)
open AutomorphicRepresentation (HasLeviBlocks)
open AutomorphicRepComparison (HasAdelicLeviComponent Fa Fin')
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (GLv)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ} (v : Pl K)
theorem sec_F (a : GLv (Fin n) v) : finitePlaceProjection v (finitePlaceEmbeddingGL v a : GK K n) = a := cp_jF_snd v a
theorem finitePlaceInclusion_commute (a : GLv (Fin n) v) (g : GK K n) (h : finitePlaceProjection v g = 1) : finitePlaceEmbeddingGL v a * g = g * finitePlaceEmbeddingGL v a := by
  refine Prod.ext ?_ (gl_ext fun u => ?_)
  · show (1 : ArchimedeanGL₃ K n) * g.1 = g.1 * 1
    rw [one_mul, mul_one]
  · show cp u ((finitePlaceEmbeddingGL v a : GK K n).2 * g.2) = cp u (g.2 * (finitePlaceEmbeddingGL v a : GK K n).2)
    rw [map_mul, map_mul]
    by_cases e : u = v
    · subst e
      have h' : cp u g.2 = 1 := h
      rw [h', one_mul, mul_one]
    · rw [localComponent_finiteEmbedding_of_ne₂ e, one_mul, mul_one]
abbrev cF : GK K n →* GK K n := cut (finitePlaceEmbeddingGL v) (finitePlaceProjection v) (sec_F v) (finitePlaceInclusion_commute v)
theorem cF_eq_mul_inv_jF (g : GK K n) : cF v g = g * (finitePlaceEmbeddingGL v (finitePlaceProjection v g))⁻¹ := rfl
theorem cF_mk_one_right (h : ArchimedeanGL₃ K n) : cF v ((h, 1) : GK K n) = (h, 1) := by
  rw [cF_eq_mul_inv_jF, show finitePlaceProjection v ((h, 1) : GK K n) = 1 from map_one (GeneralLinearGroup.map (ev v)), map_one, inv_one, mul_one]
theorem continuous_awayFromFinitePlace : Continuous (cF (n := n) v) :=
  continuous_id.mul (((LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v).comp ((continuous_localComponent₂ v).comp continuous_snd)).inv)
def fF : GF K n →* GF K n := (MonoidHom.snd _ _).comp ((cF v).comp (MonoidHom.inr _ _))
theorem continuous_placeRestriction_aux : Continuous (fF (n := n) v) :=
  continuous_snd.comp ((continuous_awayFromFinitePlace v).comp (Continuous.prodMk_right 1))
theorem cF_mk_one_left (u : GF K n) : cF v ((1, u) : GK K n) = (1, fF v u) := by
  refine Prod.ext ?_ rfl
  show (1 : ArchimedeanGL₃ K n) * ((finitePlaceEmbeddingGL v (finitePlaceProjection v ((1, u) : GK K n)) : GK K n).1)⁻¹ = 1
  rw [finiteEmbedding_fst, inv_one, mul_one]
theorem fin_F {φ : Fa K n} (h : Fin' φ) : Fin' fun g => φ (g * (finitePlaceEmbeddingGL v (finitePlaceProjection v g))⁻¹) :=
  fin_of (cF v) (fun k hk => ⟨k, hk, cF_mk_one_right v k⟩)
    (fun U o => ⟨U.comap (fF v), o.preimage (continuous_placeRestriction_aux v), fun u hu => ⟨_, hu, cF_mk_one_left v u⟩⟩)
    (fun φ hs => smooth_comp_of_contDiff_archimedean (cF v) id contDiff_id (fun y => ⟨y, cF_mk_one_right v y, rfl⟩) hs) h
theorem levi_of_forall_finite_place {p : GL (Fin (∑ i, m i)) (FiniteAdeles₄ K)} {y : ∀ i, GL (Fin (m i)) (FiniteAdeles₄ K)}
    (h : ∀ u : Pl K, HasLeviBlocks (cp u p) fun i => cp u (y i)) : HasLeviBlocks p y :=
  ⟨fun c d hcd => ext_ev fun u => ((h u).1 hcd).trans (map_zero (ev u)).symm, fun i a b => ext_ev fun u => (h u).2 i a b⟩
theorem placeInclusionData_finite : PlaceInclusionData (K := K) (fun _ => finitePlaceEmbeddingGL v) (fun _ => finitePlaceProjection v) fun n => SymplecticTransfer.IntegralGLSubgroup v (Fin n) where
  cJ n := LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v
  cR n := (continuous_localComponent₂ v).comp continuous_snd
  sec n a := sec_F v a
  commuteOfEqOne₂ n a g h := finitePlaceInclusion_commute v a g h
  kJ n a ha := by
    refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun u => (UnitaryMaximalCompact ℝ (Fin n)).one_mem, fun u => (UnitaryMaximalCompact ℂ (Fin n)).one_mem, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun u => ?_⟩
    by_cases e : u = v
    · subst e; rw [cp_jF_snd]; exact ha
    · rw [localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _
  kR n k hk := AutomorphicRepresentationsGL.Loc.mem_Kf.1 (AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hk).2.2 v
  levJ r m p y h := by
    refine ⟨fun u => levi_one, fun u => levi_one, levi_of_forall_finite_place fun u => ?_⟩
    by_cases e : u = v
    · subst e; simp only [cp_jF_snd]; exact h
    · simp only [localComponent_finiteEmbedding_of_ne₂ e]; exact levi_one
  levR r m p y h := levi_map (ev v) h.2.2
  fin n φ h := fin_F v h
end InducedModule.Grp
end
end
section
noncomputable section
namespace InducedModule
theorem placeStructure_holds : PlaceStructureHolds := fun K _ _ => ⟨⟨fun w => Grp.placeInclusionData_real w, fun w => Grp.placeInclusionData_complex w⟩, fun v => Grp.placeInclusionData_finite v⟩
end InducedModule
end
end
