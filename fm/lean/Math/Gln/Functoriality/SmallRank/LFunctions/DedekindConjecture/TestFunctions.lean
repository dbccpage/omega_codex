import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.CharacterConvolution
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI AdelicUnipotentRadicals CuspFn cv adj BiInv)
open RankinSelbergTheory (GF ArchimedeanGL₃)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.convolutionStatement_holds
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {S : Finset (Pl F)} {m : ℕ} {γ : GL (Fin n) F}
theorem localMatrix_one (u : Pl F) : gv u (1 : GL (Fin n) F) = 1 := by simp [gv]
theorem Yv_eq_zero_or_one (a : GLv (Fin n) v) (g) : MatrixCongruenceIndicator a m g = 0 ∨ MatrixCongruenceIndicator a m g = 1 := by
  unfold MatrixCongruenceIndicator; split_ifs <;> simp
theorem Yv_one_eq_indicator {u : Pl F} (h : ∀ g : GLv (Fin n) u, MatrixCongruenceIndicator 1 m g ≠ 0 ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m) :
    MatrixCongruenceIndicator (1 : GLv (Fin n) u) m = (SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m : Set (GLv (Fin n) u)).indicator fun _ => 1 := by
  funext g
  by_cases hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m
  · rw [Set.indicator_of_mem (by exact hg)]
    exact (Yv_eq_zero_or_one _ _).resolve_left ((h g).2 hg)
  · rw [Set.indicator_of_notMem (by exact hg)]
    exact not_not.1 fun c => hg ((h g).1 c)
theorem ind_lc {X : Type} [TopologicalSpace X] {U : Set X} (h : IsClopen U) (c : ℂ) :
    IsLocallyConstant (U.indicator fun _ => c) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases hx : x ∈ U
  · filter_upwards [h.isOpen.mem_nhds hx] with y hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
  · filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
theorem lev_one (hl : Lev S m γ) : Lev S m (1 : GL (Fin n) F) := fun u hu => by
  have h3 := (hl u hu).2.2
  have e := Yv_one_eq_indicator h3
  rw [localMatrix_one]
  have hop : IsOpen (SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m : Set (GLv (Fin n) u)) := SymplecticTransfer.principalCongruenceSubgroupGL_open m
  have hcp : IsCompact (SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m : Set (GLv (Fin n) u)) := SymplecticTransfer.principalCongruenceSubgroupGL_compact m
  have hcl : IsClosed (SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m : Set (GLv (Fin n) u)) := Subgroup.isClosed_of_isOpen _ hop
  refine ⟨⟨?_, ?_⟩, fun k hk x => ?_, h3⟩
  · rw [e]; exact ind_lc ⟨hcl, hop⟩ 1
  · rw [e]
    refine hcp.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_) hcl)
    by_contra c
    exact hx (Set.indicator_of_notMem c _)
  · rw [e]
    simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hk,
      Subgroup.mul_mem_cancel_right _ hk, and_self]
variable (v S m γ) in
def TestFunctionAwayFrom (g : GF F n) : ℂ :=
  (∏ u ∈ S, MatrixCongruenceIndicator (gv u γ) m (cp u g)) * if ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) then 1 else 0
theorem testFunction_eq_mul_awayFrom (t : SimpleSupercuspidalType v n) (g : GF F n) : FiniteCongruenceTestFunction t S m γ g = t.f 0 (cp v g) * TestFunctionAwayFrom v S m γ g := by
  simp only [FiniteCongruenceTestFunction, TestFunctionAwayFrom, mul_assoc]
variable (S m) in
def LevelSubgroup₅ (t : SimpleSupercuspidalType v n) : Subgroup (GF F n) where
  carrier := {g | cp v g ∈ t.J ∧ (∀ u ∈ S, cp u g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m) ∧ ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)}
  mul_mem' ha hb := ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1,
    fun u hu => by rw [map_mul]; exact mul_mem (ha.2.1 u hu) (hb.2.1 u hu),
    fun u hu => by rw [map_mul]; exact mul_mem (ha.2.2 u hu) (hb.2.2 u hu)⟩
  one_mem' := ⟨by rw [map_one]; exact one_mem _, fun u hu => by rw [map_one]; exact one_mem _,
    fun u hu => by rw [map_one]; exact one_mem _⟩
  inv_mem' ha := ⟨by rw [map_inv]; exact inv_mem ha.1, fun u hu => by rw [map_inv]; exact inv_mem (ha.2.1 u hu),
    fun u hu => by rw [map_inv]; exact inv_mem (ha.2.2 u hu)⟩
theorem f_mem (t : SimpleSupercuspidalType v n) {x : GLv (Fin n) v} (h : x ∈ t.J) : t.f 0 x = conj (t.χ x) := by
  simp [SimpleSupercuspidalType.f, h]
theorem f_notMem (t : SimpleSupercuspidalType v n) {x : GLv (Fin n) v} (h : x ∉ t.J) : t.f 0 x = 0 := by
  simp [SimpleSupercuspidalType.f, h]
theorem f_l (t : SimpleSupercuspidalType v n) {a : GLv (Fin n) v} (ha : a ∈ t.J) (x) : t.f 0 (a * x) = conj (t.χ a) * t.f 0 x :=
  t.ty.f_l 0 ha x
theorem f_r (t : SimpleSupercuspidalType v n) {a : GLv (Fin n) v} (ha : a ∈ t.J) (x) : t.f 0 (x * a) = t.f 0 x * conj (t.χ a) :=
  t.ty.f_r 0 ha x
theorem ind_l {t : SimpleSupercuspidalType v n} {a g : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) :
    (∀ u ∉ insert v S, cp u (a * g) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) ↔ ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) :=
  forall_congr' fun u => imp_congr_right fun hu => by
    rw [map_mul]; exact Subgroup.mul_mem_cancel_left _ (ha.2.2 u hu)
theorem ind_r {t : SimpleSupercuspidalType v n} {a g : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) :
    (∀ u ∉ insert v S, cp u (g * a) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) ↔ ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) :=
  forall_congr' fun u => imp_congr_right fun hu => by
    rw [map_mul]; exact Subgroup.mul_mem_cancel_right _ (ha.2.2 u hu)
theorem Rs_mul_left_of_mem_UU {t : SimpleSupercuspidalType v n} (hl : Lev S m γ) {a : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) (g : GF F n) :
    TestFunctionAwayFrom v S m γ (a * g) = TestFunctionAwayFrom v S m γ g := by
  unfold TestFunctionAwayFrom
  rw [if_congr (ind_l ha) rfl rfl]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [map_mul]; exact ((hl u hu).2.1 _ (ha.2.1 u hu) _).1
theorem Rs_mul_right_of_mem_UU {t : SimpleSupercuspidalType v n} (hl : Lev S m γ) {a : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) (g : GF F n) :
    TestFunctionAwayFrom v S m γ (g * a) = TestFunctionAwayFrom v S m γ g := by
  unfold TestFunctionAwayFrom
  rw [if_congr (ind_r ha) rfl rfl]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [map_mul]; exact ((hl u hu).2.1 _ (ha.2.1 u hu) _).2
theorem Rs_mul_jF_of_notMem (hv : v ∉ S) (x : GLv (Fin n) v) (g : GF F n) : TestFunctionAwayFrom v S m γ (g * (finitePlaceEmbeddingGL v x).2) = TestFunctionAwayFrom v S m γ g := by
  have e : ∀ u, u ≠ v → cp u (g * (finitePlaceEmbeddingGL v x).2) = cp u g := fun u hu => by
    rw [map_mul, SimpleTraceFormula.Glob.cp_jF_of_ne hu, mul_one]
  unfold TestFunctionAwayFrom
  have e2 : (∀ u ∉ insert v S, cp u (g * (finitePlaceEmbeddingGL v x).2) ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) ↔ ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) :=
    forall_congr' fun u => imp_congr_right fun hu => by
      rw [e u fun c => hu (c ▸ Finset.mem_insert_self _ _)]
  rw [if_congr e2 rfl rfl]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [e u fun c => hv (c ▸ hu)]
theorem TF_mul_jF_eq_conj_mul (hv : v ∉ S) (t : SimpleSupercuspidalType v n) {j : GLv (Fin n) v} (hj : j ∈ t.J) (g : GF F n) :
    FiniteCongruenceTestFunction t S m γ (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * FiniteCongruenceTestFunction t S m γ g := by
  rw [testFunction_eq_mul_awayFrom, testFunction_eq_mul_awayFrom, Rs_mul_jF_of_notMem hv, map_mul, SimpleTraceFormula.Glob.cp_jF_self₂, f_r t hj]; ring
theorem TF_mul_left_of_mem_UU {t : SimpleSupercuspidalType v n} (hl : Lev S m γ) {a : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) (g : GF F n) :
    FiniteCongruenceTestFunction t S m γ (a * g) = conj (t.χ (cp v a)) * FiniteCongruenceTestFunction t S m γ g := by
  rw [testFunction_eq_mul_awayFrom, testFunction_eq_mul_awayFrom, Rs_mul_left_of_mem_UU hl ha, map_mul, f_l t ha.1]; ring
theorem TF_mul_right_of_mem_UU {t : SimpleSupercuspidalType v n} (hl : Lev S m γ) {a : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) (g : GF F n) :
    FiniteCongruenceTestFunction t S m γ (g * a) = conj (t.χ (cp v a)) * FiniteCongruenceTestFunction t S m γ g := by
  rw [testFunction_eq_mul_awayFrom, testFunction_eq_mul_awayFrom, Rs_mul_right_of_mem_UU hl ha, map_mul, f_r t ha.1]; ring
theorem B_mem {t : SimpleSupercuspidalType v n} (hl : Lev S m (1 : GL (Fin n) F)) {a : GF F n} (ha : a ∈ LevelSubgroup₅ S m t) :
    FiniteCongruenceTestFunction t S m 1 a = conj (t.χ (cp v a)) := by
  have hp : ∏ u ∈ S, MatrixCongruenceIndicator (gv u (1 : GL (Fin n) F)) m (cp u a) = 1 := Finset.prod_eq_one fun u hu => by
    have h3 := (hl u hu).2.2
    rw [localMatrix_one]
    exact (Yv_eq_zero_or_one _ _).resolve_left ((h3 _).2 (ha.2.1 u hu))
  rw [FiniteCongruenceTestFunction, hp, if_pos ha.2.2, f_mem t ha.1]; ring
theorem B_notMem {t : SimpleSupercuspidalType v n} (hl : Lev S m (1 : GL (Fin n) F)) {x : GF F n} (hx : x ∉ LevelSubgroup₅ S m t) :
    FiniteCongruenceTestFunction t S m 1 x = 0 := by
  by_contra c
  rw [FiniteCongruenceTestFunction] at c
  simp only [mul_eq_zero, not_or] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  refine hx ⟨?_, fun u hu => ?_, ?_⟩
  · exact not_not.1 fun h => c1 (f_notMem t h)
  · have := (Finset.prod_ne_zero_iff.1 c2) u hu
    rw [localMatrix_one] at this
    exact ((hl u hu).2.2 _).1 this
  · by_contra h
    exact c3 (if_neg h)
theorem ac (t : SimpleSupercuspidalType v n) (h1 : Lev S m (1 : GL (Fin n) F)) (hl : Lev S m γ) :
    Ac (LevelSubgroup₅ S m t) (FiniteCongruenceTestFunction t S m 1) (FiniteCongruenceTestFunction t S m γ) where
  h0 _ hx := B_notMem h1 hx
  h1 u hu := by
    rw [B_mem h1 hu, B_mem h1 (inv_mem hu), map_inv, ← map_mul, mul_comm]
    rw [show t.χ (cp v u)⁻¹ * t.χ (cp v u) = 1 from t.ty.chi_inv hu.1, map_one]
  hl u hu g := by rw [B_mem h1 hu, TF_mul_left_of_mem_UU hl hu]
  hr u hu g := by rw [B_mem h1 hu, TF_mul_right_of_mem_UU hl hu]
theorem adjoint_testFunction_one (t : SimpleSupercuspidalType v n) (h1 : Lev S m (1 : GL (Fin n) F)) : adj (FiniteCongruenceTestFunction t S m 1) = FiniteCongruenceTestFunction t S m 1 := by
  funext x
  show conj (FiniteCongruenceTestFunction t S m 1 x⁻¹) = _
  by_cases hx : x ∈ LevelSubgroup₅ S m t
  · rw [B_mem h1 hx, B_mem h1 (inv_mem hx), map_inv]
    rw [show conj (t.χ (cp v x)⁻¹) = t.χ (cp v x) from t.ty.conj_inv hx.1]
  · rw [B_notMem h1 hx, B_notMem h1 (fun c => hx (by simpa using inv_mem c)), map_zero]
theorem B_ne {t : SimpleSupercuspidalType v n} (h1 : Lev S m (1 : GL (Fin n) F)) (x : GF F n) : FiniteCongruenceTestFunction t S m 1 x ≠ 0 ↔ x ∈ LevelSubgroup₅ S m t := by
  refine ⟨fun c => not_not.1 fun h => c (B_notMem h1 h), fun h c => ?_⟩
  have := (ac t h1 h1).h1 x h
  rw [c, zero_mul] at this
  exact zero_ne_one this
end DedekindConjecture.convolutionStatement_holds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI AdelicUnipotentRadicals CuspFn cv adj)
open RankinSelbergTheory (G GF ArchimedeanGL₃)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.convolutionStatement_holds
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {S : Finset (Pl F)} {m : ℕ} {γ : GL (Fin n) F}
theorem ind_W (T : Finset (Pl F)) :
    IsLocallyConstant fun g : GF F n => if ∀ u ∉ T, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) then (1 : ℂ) else 0 := by
  have sf := SimpleTraceFormula.soft F n
  obtain ⟨e, he⟩ := sf.spl T
  have := (sf.one_locConstCompact T).1.comp_continuous (continuous_fst.comp e.continuous)
  convert this using 1
  funext g
  simp only [Function.comp_apply, SimpleTraceFormula.one]
  refine if_congr ⟨fun h w => ?_, fun h w hw => ?_⟩ rfl rfl
  · show cp w (e g).1.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)
    by_cases hw : w ∈ T
    · have h2 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (e g).1.2 w) hw
      rw [MonoidHom.mem_ker.1 h2]; exact one_mem _
    · rw [(he g).2 w hw]; exact h w hw
  · rw [← (he g).2 w hw]; exact h w
theorem f_lc (t : SimpleSupercuspidalType v n) : IsLocallyConstantCompactSupport₂ (t.f 0) := by
  letI : MeasurableSpace (GLv (Fin n) v) := borel _
  haveI : SimpleTraceFormula.LG (GLv (Fin n) v) := (SimpleTraceFormula.soft F n).hasCompactOpenSubgroupBasis_local v
  exact t.ty.testFunction_locallyConstant_compactSupport 0
theorem isLocallyConstant_Rs (hl : Lev S m γ) : IsLocallyConstant (TestFunctionAwayFrom v S m γ) := by
  have sf := SimpleTraceFormula.soft F n
  have hp := Finset.prod_induction (s := S) (fun u g => MatrixCongruenceIndicator (gv u γ) m (cp u g)) IsLocallyConstant
    (fun a b ha hb => ha.mul hb) (IsLocallyConstant.const 1)
    (fun u hu => (hl u hu).1.1.comp_continuous (sf.continuousLocalComponent u))
  have e : (∏ u ∈ S, fun g : GF F n => MatrixCongruenceIndicator (gv u γ) m (cp u g)) = fun g => ∏ u ∈ S, MatrixCongruenceIndicator (gv u γ) m (cp u g) := by
    funext g; rw [Finset.prod_apply]
  rw [e] at hp
  exact hp.mul (ind_W _)
theorem isLocallyConstant_TF (t : SimpleSupercuspidalType v n) (hl : Lev S m γ) : IsLocallyConstant (FiniteCongruenceTestFunction t S m γ) := by
  have sf := SimpleTraceFormula.soft F n
  rw [show FiniteCongruenceTestFunction t S m γ = fun g => t.f 0 (cp v g) * TestFunctionAwayFrom v S m γ g from funext (testFunction_eq_mul_awayFrom t)]
  exact ((f_lc t).1.comp_continuous (sf.continuousLocalComponent v)).mul (isLocallyConstant_Rs hl)
theorem hasCompactSupport_TF (t : SimpleSupercuspidalType v n) (hv : v ∉ S) (hl : Lev S m γ) : HasCompactSupport (FiniteCongruenceTestFunction t S m γ) := by
  have sf := SimpleTraceFormula.soft F n
  let Q : ∀ u : Pl F, Set (GLv (Fin n) u) := fun u =>
    if u ∈ S then tsupport (MatrixCongruenceIndicator (gv u γ) m) else (SymplecticTransfer.IntegralGLSubgroup u (Fin n) : Set (GLv (Fin n) u))
  have hQ : ∀ u, IsCompact (Q u) ∧ IsClosed (Q u) := fun u => by
    by_cases hu : u ∈ S
    · simp only [Q, if_pos hu]; exact ⟨(hl u hu).1.2, isClosed_closure⟩
    · simp only [Q, if_neg hu]; exact ⟨SymplecticTransfer.integralGLSubgroup_compact, Subgroup.isClosed_of_isOpen _ SymplecticTransfer.integralGLSubgroup_open⟩
  have hK1 : IsCompact {g : GF F n | ∀ u, cp u g ∈ Q u} :=
    sf.cptS S Q (fun u => (hQ u).1) fun u hu => by simp only [Q, if_neg hu]; exact subset_rfl
  have hK1c : IsClosed {g : GF F n | ∀ u, cp u g ∈ Q u} := by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun u => (hQ u).2.preimage (sf.continuousLocalComponent u)
  have hK2c : IsClosed ((cp v) ⁻¹' (t.J : Set (GLv (Fin n) v))) :=
    (Subgroup.isClosed_of_isOpen _ t.op).preimage (sf.continuousLocalComponent v)
  have hsub : Function.support (FiniteCongruenceTestFunction t S m γ) ⊆ {g : GF F n | ∀ u, cp u g ∈ Q u} ∩ (cp v) ⁻¹' (t.J : Set _) := by
    intro x hx
    have c : FiniteCongruenceTestFunction t S m γ x ≠ 0 := hx
    rw [FiniteCongruenceTestFunction] at c
    simp only [ne_eq, mul_eq_zero, not_or] at c
    obtain ⟨⟨c1, c2⟩, c3⟩ := c
    have hJ : cp v x ∈ t.J := not_not.1 fun h => c1 (f_notMem t h)
    refine ⟨fun u => ?_, hJ⟩
    by_cases hu : u ∈ S
    · simp only [Q, if_pos hu]
      exact subset_tsupport _ ((Finset.prod_ne_zero_iff.1 c2) u hu)
    · simp only [Q, if_neg hu]
      by_cases huv : u = v
      · subst huv; exact t.le hJ
      · have h3 : ∀ u ∉ insert v S, cp u x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := not_not.1 fun h => c3 (if_neg h)
        exact h3 u (by simp [huv, hu])
  exact (hK1.inter_right hK2c).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (hK1c.inter hK2c))
theorem hasCompactSupport_tensorFunction {α : ArchimedeanGL₃ F n → ℂ} {A : GF F n → ℂ} (hα : HasCompactSupport α) (hA : HasCompactSupport A) :
    HasCompactSupport (tf α A) := by
  refine (hα.prod hA).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => ?_) (isClosed_closure.prod isClosed_closure))
  have c : α x.1 * A x.2 ≠ 0 := hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul c), subset_tsupport _ (right_ne_zero_of_mul c)⟩
theorem cusp (t : SimpleSupercuspidalType v n) (hv : v ∉ S) (hl : Lev S m γ) (α : ArchimedeanGL₃ F n → ℂ) (hα : SmI α) :
    CuspFn (AdelicUnipotentRadicals F n) (tf α (FiniteCongruenceTestFunction t S m γ)) := by
  have sf := SimpleTraceFormula.soft F n
  have e : (fun g : G F n => (α g.1 * TestFunctionAwayFrom v S m γ g.2) * t.f 0 (cp v g.2)) = tf α (FiniteCongruenceTestFunction t S m γ) := by
    funext g; rw [tf, testFunction_eq_mul_awayFrom]; ring
  have hc : Continuous fun g : G F n => (α g.1 * TestFunctionAwayFrom v S m γ g.2) * t.f 0 (cp v g.2) :=
    (((sf.smoothInverse α hα).1.comp continuous_fst).mul ((isLocallyConstant_Rs hl).continuous.comp continuous_snd)).mul
      (((f_lc t).1.continuous.comp (sf.continuousLocalComponent v)).comp continuous_snd)
  have hcs : HasCompactSupport fun g : G F n => (α g.1 * TestFunctionAwayFrom v S m γ g.2) * t.f 0 (cp v g.2) := by
    rw [e]; exact hasCompactSupport_tensorFunction hα.1 (hasCompactSupport_TF t hv hl)
  have := sf.cuspFn v (fun g => α g.1 * TestFunctionAwayFrom v S m γ g.2) (t.f 0) (fun g x => by
    show α (g * finitePlaceEmbeddingGL v x).1 * TestFunctionAwayFrom v S m γ (g * finitePlaceEmbeddingGL v x).2 = α g.1 * TestFunctionAwayFrom v S m γ g.2
    rw [Prod.fst_mul, Prod.snd_mul, Rs_mul_jF_of_notMem hv, show (finitePlaceEmbeddingGL v x).1 = 1 from rfl, mul_one]) (t.cuspLoc 0) hc hcs
  rwa [e] at this
end DedekindConjecture.convolutionStatement_holds
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (cp SimpleSupercuspidalType)
open RankinSelbergTheory (G GF ArchimedeanGL₃)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.convolutionStatement_holds
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {S : Finset (Pl F)} {m : ℕ} {γ : GL (Fin n) F}
theorem B_open (t : SimpleSupercuspidalType v n) (h1 : Lev S m (1 : GL (Fin n) F)) : IsOpen (LevelSubgroup₅ S m t : Set (GF F n)) := by
  have e : (LevelSubgroup₅ S m t : Set (GF F n)) = (FiniteCongruenceTestFunction t S m 1 ⁻¹' {0})ᶜ := by
    ext x; exact (B_ne h1 x).symm
  rw [e]; exact ((isLocallyConstant_TF t h1).isClosed_fiber 0).isOpen_compl
theorem B_closed (t : SimpleSupercuspidalType v n) (h1 : Lev S m (1 : GL (Fin n) F)) : IsClosed (LevelSubgroup₅ S m t : Set (GF F n)) :=
  have := (SimpleTraceFormula.soft F n).tdF
  Subgroup.isClosed_of_isOpen _ (B_open t h1)
theorem B_compact (t : SimpleSupercuspidalType v n) (hv : v ∉ S) (h1 : Lev S m (1 : GL (Fin n) F)) :
    IsCompact (LevelSubgroup₅ S m t : Set (GF F n)) :=
  (hasCompactSupport_TF t hv h1).of_isClosed_subset (B_closed t h1) fun x hx => subset_tsupport _ ((B_ne h1 x).2 hx)
end DedekindConjecture.convolutionStatement_holds
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open DedekindConjecture.convolutionStatement_holds in
theorem DedekindConjecture.convolutionStatement_holds : Cnv := by
  intro F _ _ n v t S m γ hn hv hl
  have h1 := lev_one hl
  refine ⟨⟨isLocallyConstant_TF t hl, hasCompactSupport_TF t hv hl⟩, ⟨isLocallyConstant_TF t h1, hasCompactSupport_TF t hv h1⟩, fun j hj g => TF_mul_jF_eq_conj_mul hv t hj g,
    fun α hα => ⟨cusp t hv hl α hα, cusp t hv h1 α hα⟩, fun μ ν hμ hν => ?_⟩
  have sf := SimpleTraceFormula.soft F n
  letI mF : MeasurableSpace (GF F n) := borel _
  haveI : SimpleTraceFormula.LG (GF F n) := sf.lgF
  haveI : SimpleTraceFormula.LG (ArchimedeanGL₃ F n) := sf.lgI
  let ρ : Measure (GF F n) := Measure.haar
  obtain ⟨c0, hc0, hc⟩ := haar_prod μ ν ρ
  have hUo := B_open t h1
  have hpos : 0 < ρ.real (LevelSubgroup₅ S m t : Set (GF F n)) :=
    ENNReal.toReal_pos (hUo.measure_pos ρ ⟨1, one_mem _⟩).ne' (B_compact t hv h1).measure_lt_top.ne
  refine ⟨(c0 * ρ.real (LevelSubgroup₅ S m t : Set (GF F n))) ^ 3, pow_pos (mul_pos hc0 hpos) 3, fun α β υ _ _ _ => ?_⟩
  exact cv4 hc hUo.measurableSet (ac t h1 hl) (ac t h1 h1) (adjoint_testFunction_one t h1) α β υ
end
end
