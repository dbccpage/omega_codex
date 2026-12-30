import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def SiegelDoubleCoset (r : LocalEvenUnitary n v) (J : Subgroup (LocalEvenUnitary n v)) : Set (LocalEvenUnitary n v) := {x | ∃ a b, ∃ j ∈ J, x = mH a * nH b * r * j}
variable {r : LocalEvenUnitary n v} {J : Subgroup (LocalEvenUnitary n v)}
theorem self_mem_PC : r ∈ SiegelDoubleCoset r J := ⟨1, 0, 1, J.one_mem, by simp [siegelUnipotent_zero]⟩
theorem siegelParabolic_mul_mem_siegelDoubleCoset {x} (hx : x ∈ SiegelDoubleCoset r J) (a b) : mH a * nH b * x ∈ SiegelDoubleCoset r J := by
  obtain ⟨a', b', j, hj, rfl⟩ := hx
  exact ⟨a * a', sk a' b + b', j, hj, by rw [← s_P_mul]; simp only [mul_assoc]⟩
theorem mH_mul_nH_mul_mem_PC_iff {x} (a b) : mH a * nH b * x ∈ SiegelDoubleCoset r J ↔ x ∈ SiegelDoubleCoset r J := by
  refine ⟨fun h => ?_, fun h => siegelParabolic_mul_mem_siegelDoubleCoset h a b⟩
  have := siegelParabolic_mul_mem_siegelDoubleCoset h a⁻¹ (sk a⁻¹ (-b))
  rwa [← s_P_inv, ← mul_assoc, inv_mul_cancel, one_mul] at this
theorem mul_mem_PC_of_mem {x j} (hx : x ∈ SiegelDoubleCoset r J) (hj : j ∈ J) : x * j ∈ SiegelDoubleCoset r J := by
  obtain ⟨a', b', j', hj', rfl⟩ := hx
  exact ⟨a', b', j' * j, J.mul_mem hj' hj, by simp only [mul_assoc]⟩
theorem mul_mem_PC_iff_of_mem {x j} (hj : j ∈ J) : x * j ∈ SiegelDoubleCoset r J ↔ x ∈ SiegelDoubleCoset r J := by
  refine ⟨fun h => ?_, fun h => mul_mem_PC_of_mem h hj⟩
  have := mul_mem_PC_of_mem h (J.inv_mem hj); rwa [mul_inv_cancel_right] at this
theorem PC_subset_of_mem {x} (hx : x ∈ SiegelDoubleCoset r J) : SiegelDoubleCoset x J ⊆ SiegelDoubleCoset r J := by
  rintro y ⟨a, b, j, hj, rfl⟩
  exact mul_mem_PC_of_mem (siegelParabolic_mul_mem_siegelDoubleCoset hx a b) hj
theorem PC_eq_of_mem {x} (hx : x ∈ SiegelDoubleCoset r J) : SiegelDoubleCoset x J = SiegelDoubleCoset r J := by
  refine subset_antisymm (PC_subset_of_mem hx) (PC_subset_of_mem ?_)
  obtain ⟨a, b, j, hj, rfl⟩ := hx
  have := mul_mem_PC_of_mem (siegelParabolic_mul_mem_siegelDoubleCoset (self_mem_PC (r := mH a * nH b * r * j) (J := J)) a⁻¹ (sk a⁻¹ (-b))) (J.inv_mem hj)
  rw [← s_P_inv] at this
  have e : (mH a * nH b)⁻¹ * (mH a * nH b * r * j) * j⁻¹ = r := by group
  rwa [e] at this
theorem PC_eq_of_mem_of_mem {x r'} (h : x ∈ SiegelDoubleCoset r J) (h' : x ∈ SiegelDoubleCoset r' J) : SiegelDoubleCoset r J = SiegelDoubleCoset r' J := (PC_eq_of_mem h).symm.trans (PC_eq_of_mem h')
theorem absDet_eq_one_of_mem_integralPoints (hI : IwasawaProperties n v) {c d} (h : mH c * nH d ∈ EvenUnitaryIntegralPoints n v) : abA c = 1 := by
  have e1 := hI.2.2.2.1 c d 1 (EvenUnitaryIntegralPoints n v).one_mem
  have e2 := hI.2.2.2.1 1 0 _ h
  rw [map_one, siegelUnipotent_zero, one_mul, one_mul] at e2
  rw [mul_one] at e1
  rw [← e1, e2, absDet_one₃]

def IsStabilizerInvariant (r : LocalEvenUnitary n v) (J : Subgroup (LocalEvenUnitary n v)) (G : FnL n v) : Prop :=
  ∀ c d, ∀ j ∈ J, mH c * nH d * r = r * j → rt c G = G
open Classical in
def fcl (r : LocalEvenUnitary n v) (J : Subgroup (LocalEvenUnitary n v)) (s : ℂ) (G : FnL n v) (x : LocalEvenUnitary n v) : FnL n v :=
  if h : x ∈ SiegelDoubleCoset r J then ((abA h.choose : ℂ) ^ (s + n / 2)) • rt h.choose G else 0
theorem absDet_mul_cpow (a a' : LocalSiegelLevi n v) (s : ℂ) :
    ((abA (a * a') : ℝ) : ℂ) ^ s = ((abA a : ℝ) : ℂ) ^ s * ((abA a' : ℝ) : ℂ) ^ s := by
  rw [absDet_mul₂, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ _).le (absDet_pos₃ _).le]
variable {G : FnL n v} {s : ℂ}
theorem fcl_apply_mH_nH_mul_mem (hI : IwasawaProperties n v) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v) (hG : IsStabilizerInvariant r J G) (a b) {j} (hj : j ∈ J) :
    fcl r J s G (mH a * nH b * r * j) = ((abA a : ℂ) ^ (s + n / 2)) • rt a G := by
  have h : mH a * nH b * r * j ∈ SiegelDoubleCoset r J := ⟨a, b, j, hj, rfl⟩
  rw [fcl, dif_pos h]
  obtain ⟨b', j', hj', e⟩ := h.choose_spec
  set a' := h.choose
  have key : mH (a'⁻¹ * a) * nH (sk a (sk a'⁻¹ (-b')) + b) * r = r * (j' * j⁻¹) := by
    rw [← s_P_mul, ← s_P_inv]
    calc _ = (mH a' * nH b')⁻¹ * (mH a * nH b * r * j) * j⁻¹ := by group
      _ = (mH a' * nH b')⁻¹ * (mH a' * nH b' * r * j') * j⁻¹ := by rw [e]
      _ = _ := by group
  have hc := hG _ _ _ (J.mul_mem hj' (J.inv_mem hj)) key
  have hK : mH (a'⁻¹ * a) * nH (sk a (sk a'⁻¹ (-b')) + b) ∈ EvenUnitaryIntegralPoints n v := by
    have : mH (a'⁻¹ * a) * nH (sk a (sk a'⁻¹ (-b')) + b) = r * (j' * j⁻¹) * r⁻¹ := by
      rw [← key]; group
    rw [this]
    exact (EvenUnitaryIntegralPoints n v).mul_mem ((EvenUnitaryIntegralPoints n v).mul_mem hr (hJ (J.mul_mem hj' (J.inv_mem hj)))) ((EvenUnitaryIntegralPoints n v).inv_mem hr)
  have habs := absDet_eq_one_of_mem_integralPoints hI hK
  have ea : a = a' * (a'⁻¹ * a) := by group
  conv_rhs => rw [ea, rightTranslate_mul₂, hc, absDet_mul₂, habs, mul_one]
theorem rt_zero_fun {H X : Type} [Group H] [Zero X] (h : H) : rt h (0 : H → X) = 0 := rfl
theorem fcl_mH_mul_nH_mul (hI : IwasawaProperties n v) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v) (hG : IsStabilizerInvariant r J G) (a b x) :
    fcl r J s G (mH a * nH b * x) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (fcl r J s G x) := by
  by_cases hx : x ∈ SiegelDoubleCoset r J
  · obtain ⟨a', b', j, hj, rfl⟩ := hx
    rw [show mH a * nH b * (mH a' * nH b' * r * j) = mH (a * a') * nH (sk a' b + b') * r * j by
      rw [← s_P_mul]; simp only [mul_assoc]]
    rw [fcl_apply_mH_nH_mul_mem hI hr hJ hG _ _ hj, fcl_apply_mH_nH_mul_mem hI hr hJ hG _ _ hj, rightTranslate_smul, smul_smul, rightTranslate_rightTranslate, absDet_mul_cpow]
  · have h2 : mH a * nH b * x ∉ SiegelDoubleCoset r J := fun h => hx ((mH_mul_nH_mul_mem_PC_iff a b).1 h)
    rw [fcl, fcl, dif_neg hx, dif_neg h2, rt_zero_fun, smul_zero]
theorem rt_fcl_of_mem (hI : IwasawaProperties n v) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v) (hG : IsStabilizerInvariant r J G) {j} (hj : j ∈ J) :
    rt j (fcl r J s G) = fcl r J s G := by
  funext x
  rw [rightTranslate_apply₂]
  by_cases hx : x ∈ SiegelDoubleCoset r J
  · obtain ⟨a, b, j', hj', rfl⟩ := hx
    rw [mul_assoc _ j', fcl_apply_mH_nH_mul_mem hI hr hJ hG _ _ (J.mul_mem hj' hj), fcl_apply_mH_nH_mul_mem hI hr hJ hG _ _ hj']
  · rw [fcl, fcl, dif_neg hx, dif_neg (fun h => hx ((mul_mem_PC_iff_of_mem hj).1 h))]
theorem isSec_fcl (hI : IwasawaProperties n v) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v) (hJo : IsOpen (J : Set (LocalEvenUnitary n v)))
    (hG : IsStabilizerInvariant r J G) : IsSec ⊤ s (fcl r J s G) :=
  ⟨fun _ => Submodule.mem_top, fcl_mH_mul_nH_mul hI hr hJ hG, smooth_iff_exists_open_subgroup.2 ⟨J, hJo, fun j hj => rt_fcl_of_mem hI hr hJ hG hj⟩⟩
theorem fcl_eq_zero_of_notMem_PC (h : x ∉ SiegelDoubleCoset r J) : fcl r J s G x = 0 := by rw [fcl, dif_neg h]

theorem classes (hI : IwasawaProperties n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v) (hJo : IsOpen (J : Set (LocalEvenUnitary n v))) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → LocalEvenUnitary n v), (∀ i, r i ∈ EvenUnitaryIntegralPoints n v) ∧ ∀ x, ∃! i, x ∈ SiegelDoubleCoset (r i) J := by
  have hopen : IsOpen ((J.subgroupOf (EvenUnitaryIntegralPoints n v)) : Set (EvenUnitaryIntegralPoints n v)) := hJo.preimage continuous_subtype_val
  have : Finite (EvenUnitaryIntegralPoints n v ⧸ J.subgroupOf (EvenUnitaryIntegralPoints n v)) := Subgroup.quotient_finite_of_isOpen _ hopen
  let s : (EvenUnitaryIntegralPoints n v ⧸ J.subgroupOf (EvenUnitaryIntegralPoints n v)) → LocalEvenUnitary n v := fun q => (Quotient.out q : EvenUnitaryIntegralPoints n v).1
  have hcov : ∀ k (hk : k ∈ EvenUnitaryIntegralPoints n v), k ∈ SiegelDoubleCoset (s (⟨k, hk⟩ : EvenUnitaryIntegralPoints n v)) J := fun k hk => by
    have e := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨k, hk⟩ : EvenUnitaryIntegralPoints n v) : EvenUnitaryIntegralPoints n v ⧸ J.subgroupOf (EvenUnitaryIntegralPoints n v)))
    rw [Subgroup.mem_subgroupOf] at e
    refine ⟨1, 0, _, e, ?_⟩
    simp only [map_one, siegelUnipotent_zero, one_mul, Subgroup.coe_mul, Subgroup.coe_inv, s]
    group
  let T : Set (Set (LocalEvenUnitary n v)) := Set.range (fun q => SiegelDoubleCoset (s q) J)
  have hT : T.Finite := Set.finite_range _
  have spec : ∀ i : T, SiegelDoubleCoset (s (Classical.choose i.2)) J = i.1 := fun i => Classical.choose_spec i.2
  refine ⟨T, hT.fintype, fun i => s (Classical.choose i.2), fun i => (Quotient.out (Classical.choose i.2)).2, fun x => ?_⟩
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  have hx := siegelParabolic_mul_mem_siegelDoubleCoset (hcov k hk) a b
  let i0 : T := ⟨SiegelDoubleCoset (s (⟨k, hk⟩ : EvenUnitaryIntegralPoints n v)) J, _, rfl⟩
  refine ⟨i0, ?_, fun i hi => ?_⟩
  · show _ ∈ SiegelDoubleCoset (s (Classical.choose i0.2)) J
    rw [spec]; exact hx
  · apply Subtype.ext
    rw [← spec i]
    exact PC_eq_of_mem_of_mem hi hx
variable {f : LocalEvenUnitary n v → FnL n v}
theorem sec_val (hP : ∀ a b x, f (mH a * nH b * x) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (f x))
    (hJ' : ∀ j ∈ J, rt j f = f) (a b) {j} (hj : j ∈ J) :
    f (mH a * nH b * r * j) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (f r) := by
  rw [show f (mH a * nH b * r * j) = rt j f (mH a * nH b * r) from rfl, hJ' j hj, hP]
theorem sInv_apply_of_equivariant (hI : IwasawaProperties n v) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v)
    (hP : ∀ a b x, f (mH a * nH b * x) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (f x))
    (hJ' : ∀ j ∈ J, rt j f = f) : IsStabilizerInvariant r J (f r) := fun c d j hj e => by
  have hK : mH c * nH d ∈ EvenUnitaryIntegralPoints n v := by
    rw [show mH c * nH d = r * j * r⁻¹ by rw [← e]; group]
    exact (EvenUnitaryIntegralPoints n v).mul_mem ((EvenUnitaryIntegralPoints n v).mul_mem hr (hJ hj)) ((EvenUnitaryIntegralPoints n v).inv_mem hr)
  have e2 := hP c d r
  rw [e, show f (r * j) = rt j f r from rfl, hJ' j hj, absDet_eq_one_of_mem_integralPoints hI hK, Complex.ofReal_one, Complex.one_cpow, one_smul] at e2
  exact e2.symm
theorem sec_decomp (hI : IwasawaProperties n v) {ι : Type} [Fintype ι] {r : ι → LocalEvenUnitary n v} (hr : ∀ i, r i ∈ EvenUnitaryIntegralPoints n v)
    (hu : ∀ x, ∃! i, x ∈ SiegelDoubleCoset (r i) J) (hJ : J ≤ EvenUnitaryIntegralPoints n v)
    (hP : ∀ a b x, f (mH a * nH b * x) = ((abA a : ℂ) ^ (s + n / 2)) • rt a (f x))
    (hJ' : ∀ j ∈ J, rt j f = f) : f = ∑ i, fcl (r i) J s (f (r i)) := by
  funext x
  obtain ⟨i, hi, hu'⟩ := hu x
  rw [Finset.sum_apply, Finset.sum_eq_single i (fun i' _ hne => fcl_eq_zero_of_notMem_PC (fun h => hne (hu' _ h)))
    (fun h => absurd (Finset.mem_univ i) h)]
  obtain ⟨a, b, j, hj, rfl⟩ := hi
  rw [fcl_apply_mH_nH_mul_mem hI (hr i) hJ (sInv_apply_of_equivariant hI (hr i) hJ hP hJ') _ _ hj, sec_val hP hJ' _ _ hj]
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem mat_siegelParabolic_inl_inl (c : LocalSiegelLevi n v) (d : Skew n (SemilocalCompletion v)) (i j) : mat (mH c * nH d) (.inl i) (.inl j) = c.val i j := by
  simp [s_mat_mul, mat_siegelLevi_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks, fromBlocks_multiply]
theorem levi_mem_integral_of_siegelParabolic_mem {c : LocalSiegelLevi n v} {d} (h : mH c * nH d ∈ EvenUnitaryIntegralPoints n v) : c ∈ SemilocalIntegralGL (Fin n) v := by
  rw [mem_KA']
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have := mem_evenUnitaryIntegralPoints_iff.1 h (.inl i) (.inl j); rwa [mat_siegelParabolic_inl_inl] at this
  · have h2 := (EvenUnitaryIntegralPoints n v).inv_mem h
    rw [s_P_inv] at h2
    have := mem_evenUnitaryIntegralPoints_iff.1 h2 (.inl i) (.inl j); rwa [mat_siegelParabolic_inl_inl] at this
section gen
variable {H Z X : Type} [Group H] [TopologicalSpace H] [ContinuousMul H] [AddCommGroup X] [Module ℂ X]
theorem setOf_rightTranslate_fixed_eq_stab (F : Z → H → X) : {h | ∀ z, rt h (F z) = F z} = stab (fun x z => F z x) := by
  ext h
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, mem_stab, funext_iff, rightTranslate_apply₂]
  exact forall_comm
theorem open_of_le {F : Z → H → X} {J : Subgroup H} (hJ : IsOpen (J : Set H)) (h : ∀ j ∈ J, ∀ z, rt j (F z) = F z) :
    IsOpen {h | ∀ z, rt h (F z) = F z} := by
  rw [setOf_rightTranslate_fixed_eq_stab]; exact smooth_iff_exists_open_subgroup.2 ⟨J, hJ, fun j hj => funext fun x => funext fun z => by
    have := congrFun (h j hj z) x; simpa [rightTranslate_apply₂] using this⟩
theorem fs_add {f g : H → X} (hf : FSmooth f) (hg : FSmooth g) : FSmooth (f + g) :=
  smooth_iff_exists_open_subgroup.2 ⟨stab f ⊓ stab g, hf.inter hg, fun j hj => by rw [rightTranslate_add, mem_stab.1 hj.1, mem_stab.1 hj.2]⟩
theorem fs_zero : FSmooth (0 : H → X) := smooth_iff_exists_open_subgroup.2 ⟨⊤, isOpen_univ, fun _ _ => rfl⟩
end gen
variable (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) {du : Bool} {r : LocalEvenUnitary n v} {J : Subgroup (LocalEvenUnitary n v)}
theorem flatSec_fcl (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v)
    (hJo : IsOpen (J : Set (LocalEvenUnitary n v))) {G : ZZ 𝔉 → FnL n v} (hG : G ∈ flatWhittakerFamilies 𝔉 Λ du) (hs : ∀ z, IsStabilizerInvariant r J (G z)) :
    FlatSec 𝔉 Λ du (fun z => fcl r J 0 (G z)) := by
  refine ⟨fun z => isSec_fcl hI hr hJ hJo (hs z), fun k hk => ?_, open_of_le hJo fun j hj z => rt_fcl_of_mem hI hr hJ (hs z) hj⟩
  by_cases hx : k ∈ SiegelDoubleCoset r J
  · obtain ⟨a, b, j, hj, rfl⟩ := hx
    have hK : mH a * nH b ∈ EvenUnitaryIntegralPoints n v := by
      have : mH a * nH b = (mH a * nH b * r * j) * j⁻¹ * r⁻¹ := by group
      rw [this]; exact mul_mem (mul_mem hk (inv_mem (hJ hj))) (inv_mem hr)
    have ha := levi_mem_integral_of_siegelParabolic_mem hK
    have e : (fun z => fcl r J 0 (G z) (mH a * nH b * r * j)) = fun z => rt a (G z) := funext fun z => by
      rw [fcl_apply_mH_nH_mul_mem hI hr hJ (hs z) _ _ hj, absDet_eq_one_of_mem_integralGL ha]; simp
    rw [e]; exact hF.compact_stable G hG a ha
  · have e : (fun z => fcl r J 0 (G z) k) = 0 := funext fun z => fcl_eq_zero_of_notMem_PC hx
    rw [e]; exact Submodule.zero_mem _
variable {ψ 𝔉 Λ}
theorem flat_zero : FlatSec 𝔉 Λ du 0 := by
  refine ⟨fun z => ⟨fun _ => Submodule.mem_top, fun a b x => by simp, fs_zero⟩, fun k _ => ?_, ?_⟩
  · exact Submodule.zero_mem _
  · convert isOpen_univ using 1; ext h; simp
theorem flat_add {f g : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : FlatSec 𝔉 Λ du f) (hg : FlatSec 𝔉 Λ du g) :
    FlatSec 𝔉 Λ du (f + g) := by
  refine ⟨fun z => ⟨fun _ => Submodule.mem_top, fun a b x => ?_, fs_add (hf.1 z).2.2 (hg.1 z).2.2⟩,
    fun k hk => Submodule.add_mem _ (hf.2.1 k hk) (hg.2.1 k hk), ?_⟩
  · simp only [Pi.add_apply, (hf.1 z).2.1, (hg.1 z).2.1, rightTranslate_add, smul_add]
  · have h1 := hf.2.2; have h2 := hg.2.2
    rw [setOf_rightTranslate_fixed_eq_stab] at h1 h2 ⊢
    exact fs_add h1 h2
theorem flatSec_sum {ι : Type} (s : Finset ι) {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ i ∈ s, FlatSec 𝔉 Λ du (f i)) : FlatSec 𝔉 Λ du (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using flat_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact flat_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem Ht_P (hI : IwasawaProperties n v) (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (x : LocalEvenUnitary n v) : LocalSiegelHeight (mH a * nH b * x) = abA a * LocalSiegelHeight x := by
  obtain ⟨a', b', k, hk, rfl⟩ := hI.2.1 x
  rw [show mH a * nH b * (mH a' * nH b' * k) = mH a * nH b * (mH a' * nH b') * k by simp only [mul_assoc],
    s_P_mul, hI.2.2.2.1 _ _ _ hk, hI.2.2.2.1 _ _ _ hk, absDet_mul₂]
theorem Ht_K (hI : IwasawaProperties n v) (x : LocalEvenUnitary n v) {k} (hk : k ∈ EvenUnitaryIntegralPoints n v) : LocalSiegelHeight (x * k) = LocalSiegelHeight x := by
  obtain ⟨a', b', k', hk', rfl⟩ := hI.2.1 x
  rw [mul_assoc, hI.2.2.2.1 _ _ _ (mul_mem hk' hk), hI.2.2.2.1 _ _ _ hk']
theorem Ht_pos (hI : IwasawaProperties n v) (x : LocalEvenUnitary n v) : 0 < LocalSiegelHeight x := by
  obtain ⟨a', b', k', hk', rfl⟩ := hI.2.1 x
  rw [hI.2.2.2.1 _ _ _ hk']; exact absDet_pos₃ _
variable {ψ : Psi v} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem f_mem (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f} (hf : FlatSec 𝔉 Λ du f) (z) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ du z) 0 (f z) := by
  refine ⟨fun x => ?_, (hf.1 z).2.1, (hf.1 z).2.2⟩
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [(hf.1 z).2.1]
  exact Submodule.smul_mem _ _ ((hF.good z).rinv a _ (hF.mem _ (hf.2.1 k hk) z))
theorem laurent_flatSec_apply (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f} (hf : FlatSec 𝔉 Λ du f) (x a) :
    LocalFactorsTheory.Laurent (residueCardAbove v) fun z => f z x a := by
  obtain ⟨a', b', k, hk, rfl⟩ := hI.2.1 x
  have : (fun z => f z (mH a' * nH b' * k) a) = fun z => ((abA a' : ℂ) ^ (0 + (n : ℂ) / 2)) * f z k (a * a') :=
    funext fun z => by rw [(hf.1 z).2.1]; simp [rightTranslate_apply₂]
  rw [this]; exact (LocalFactorsTheory.Laurent.const _).mul (hF.lau _ (hf.2.1 k hk) _)
theorem f_line (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f} (hf : FlatSec 𝔉 Λ du f) (z) (s : ℂ) :
    IsSec (WhittakerModelOverPlaces 𝔉 ψ du z) (boolSignComplex du * s) (fun x => (LocalSiegelHeight x : ℂ) ^ (boolSignComplex du * s) • f z x) ∧ ∀ a b, ∀ k ∈ EvenUnitaryIntegralPoints n v, ∀ g,
      f (fun j => z j + s) (mH a * nH b * k) g = (abA (g * a) : ℂ) ^ (boolSignComplex du * s) * f z (mH a * nH b * k) g := by
  refine ⟨⟨fun x => Submodule.smul_mem _ _ ((f_mem hI hF hf z).1 x), fun a b x => ?_, ?_⟩, fun a b k hk g => ?_⟩
  · show (LocalSiegelHeight _ : ℂ) ^ _ • f z _ = _ • rt a ((LocalSiegelHeight x : ℂ) ^ _ • f z x)
    rw [Ht_P hI, (hf.1 z).2.1, smul_smul, rightTranslate_smul, smul_smul]
    congr 1
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ _).le (Ht_pos hI x).le,
      zero_add, Complex.cpow_add _ _ (by exact_mod_cast (absDet_pos₃ a).ne')]
    ring
  · refine smooth_iff_exists_open_subgroup.2 ⟨stab (f z) ⊓ EvenUnitaryIntegralPoints n v, ((hf.1 z).2.2).inter isOpen_evenIntegralSubgroup, fun j hj => funext fun x => ?_⟩
    rw [Subgroup.mem_inf] at hj
    simp only [rightTranslate_apply₂, Ht_K hI x hj.2]
    rw [show f z (x * j) = f z x from congrFun (mem_stab.1 hj.1) x]
  · rw [(hf.1 _).2.1, (hf.1 z).2.1]
    simp only [Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul]
    rw [hF.line _ (hf.2.1 k hk) z s (g * a)]
    ring
theorem f_sph (hI : IwasawaProperties n v) (W : FnL n v) (hW : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) : ∃! f, IsSph W f := by
  have hs : IsStabilizerInvariant 1 (EvenUnitaryIntegralPoints n v) W := fun c d j hj e => hW c (levi_mem_integral_of_siegelParabolic_mem (by rw [mul_one] at e; rw [e, one_mul]; exact hj))
  refine ⟨fcl 1 (EvenUnitaryIntegralPoints n v) 0 W, ⟨isSec_fcl hI (one_mem _) le_rfl isOpen_evenIntegralSubgroup hs, fun k hk => ?_⟩, fun f hf => ?_⟩
  · have := fcl_apply_mH_nH_mul_mem (s := 0) hI (one_mem _) le_rfl hs 1 0 hk
    rw [map_one, siegelUnipotent_zero, one_mul, one_mul, one_mul] at this
    rw [this]; simp
  · funext x
    obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
    have := fcl_apply_mH_nH_mul_mem (s := 0) hI (one_mem _) le_rfl hs a b hk
    rw [mul_one] at this
    rw [this, hf.1.2.1, hf.2 k hk]
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable {ψ : Psi v} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool} {r : LocalEvenUnitary n v} {J : Subgroup (LocalEvenUnitary n v)}
def Stab (r : LocalEvenUnitary n v) (J : Subgroup (LocalEvenUnitary n v)) : Subgroup (LocalSiegelLevi n v) :=
  Subgroup.closure {c | ∃ d, ∃ j ∈ J, mH c * nH d * r = r * j}
theorem stabilizer_le_integralGL (hr : r ∈ EvenUnitaryIntegralPoints n v) (hJ : J ≤ EvenUnitaryIntegralPoints n v) : Stab r J ≤ SemilocalIntegralGL (Fin n) v :=
  (Subgroup.closure_le _).2 fun c ⟨d, j, hj, e⟩ => levi_mem_integral_of_siegelParabolic_mem (by
    rw [show mH c * nH d = r * j * r⁻¹ by rw [← e]; group]
    exact mul_mem (mul_mem hr (hJ hj)) (inv_mem hr))
theorem stab_inv {G : FnL n v} (h : IsStabilizerInvariant r J G) : ∀ c ∈ Stab r J, rt c G = G := fun c hc => by
  induction hc using Subgroup.closure_induction with
  | mem c hc => obtain ⟨d, j, hj, e⟩ := hc; exact h c d j hj e
  | one => exact rightTranslate_one₃ G
  | mul x y _ _ hx hy => rw [rightTranslate_mul₂, hy, hx]
  | inv x _ hx => conv_lhs => rw [← hx]
                  exact translate_inv_translate x G
theorem sInv_of_stab_invariant {G : FnL n v} (h : ∀ c ∈ Stab r J, rt c G = G) : IsStabilizerInvariant r J G := fun c d j hj e =>
  h c (Subgroup.subset_closure ⟨d, j, hj, e⟩)
theorem rightTranslateFamily_const_smul {L Z Y : Type} [Group L] [AddCommGroup Y] [Module ℂ Y] (c : L) (a : ℂ) (F : Z → L → Y) :
    rtF c (a • F) = a • rtF c F := by funext z; simp [rtF, rightTranslate_smul]
theorem avg_fam (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (S : Subgroup (LocalSiegelLevi n v)) (hS : S ≤ SemilocalIntegralGL (Fin n) v) {m : ℕ}
    (F : Fin m → ZZ 𝔉 → FnL n v) (hFm : ∀ l, F l ∈ flatWhittakerFamilies 𝔉 Λ du) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (t : ι → LocalSiegelLevi n v), (∀ i, t i ∈ S) ∧ ∀ l, ∀ s ∈ S, rtF s (∑ i, rtF (t i) (F l)) = ∑ i, rtF (t i) (F l) := by
  let N : Subgroup (LocalSiegelLevi n v) := ⨅ l, stab (fun a z => F l z a)
  have hN : IsOpen (N : Set (LocalSiegelLevi n v)) := by
    refine N.isOpen_of_mem_nhds (g := 1) ?_
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun l => IsOpen.mem_nhds (by rw [← setOf_rightTranslate_fixed_eq_stab]; exact hF.lev _ (hFm l)) (one_mem _)
  have : Finite (SemilocalIntegralGL (Fin n) v ⧸ N.subgroupOf (SemilocalIntegralGL (Fin n) v)) :=
    Subgroup.quotient_finite_of_isOpen _ (hN.preimage continuous_subtype_val)
  have := fin_quot (N := N) hS
  obtain ⟨ι, i1, i2, t, ht, h⟩ := avg_ex (Z := ZZ 𝔉) (Y := ℂ) S N
  refine ⟨ι, i1, i2, t, ht, fun l => h (F l) fun c hc => ?_⟩
  have := mem_stab.1 (Subgroup.mem_iInf.1 hc l)
  funext z a
  exact congrFun (congrFun this a) z

def cosetSectionLinear (r : LocalEvenUnitary n v) (J : Subgroup (LocalEvenUnitary n v)) (s : ℂ) : FnL n v →ₗ[ℂ] (LocalEvenUnitary n v → FnL n v) where
  toFun := fcl r J s
  map_add' G G' := funext fun x => by
    show fcl r J s (G + G') x = fcl r J s G x + fcl r J s G' x
    unfold fcl; split_ifs with h
    · rw [rightTranslate_add, smul_add]
    · rw [add_zero]
  map_smul' c G := funext fun x => by
    show fcl r J s (c • G) x = c • fcl r J s G x
    unfold fcl; split_ifs with h
    · rw [rightTranslate_smul, smul_comm]
    · rw [smul_zero]
theorem cosetSectionLinear_apply (s : ℂ) (G : FnL n v) : cosetSectionLinear r J s G = fcl r J s G := rfl
theorem f_ext (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (z₀ : ZZ 𝔉) (G₀ : LocalEvenUnitary n v → FnL n v)
    (hG : IsSec (WhittakerModelOverPlaces 𝔉 ψ du z₀) 0 G₀) : ∃ f, FlatSec 𝔉 Λ du f ∧ f z₀ = G₀ := by
  set J := stab G₀ ⊓ EvenUnitaryIntegralPoints n v
  have hJo : IsOpen (J : Set (LocalEvenUnitary n v)) := hG.2.2.inter isOpen_evenIntegralSubgroup
  have hJK : J ≤ EvenUnitaryIntegralPoints n v := inf_le_right
  have hJ' : ∀ j ∈ J, rt j G₀ = G₀ := fun j hj => mem_stab.1 (Subgroup.mem_inf.1 hj).1
  obtain ⟨ι, _, r, hr, hu⟩ := classes hI hJK hJo
  have hsv : ∀ i, IsStabilizerInvariant (r i) J (G₀ (r i)) := fun i => sInv_apply_of_equivariant hI (hr i) hJK hG.2.1 hJ'
  choose L hL hL0 using fun i => hF.surj z₀ (G₀ (r i)) (hG.1 (r i))
  choose κ hfin hne t ht hinv using fun i => avg_fam hF (Stab (r i) J) (stabilizer_le_integralGL (hr i) hJK)
    (fun _ : Fin 1 => L i) (fun _ => hL i)
  let L' : ι → ZZ 𝔉 → FnL n v := fun i => ((Fintype.card (κ i) : ℂ)⁻¹) • ∑ k, rtF (t i k) (L i)
  have hL'm : ∀ i, L' i ∈ flatWhittakerFamilies 𝔉 Λ du := fun i => Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun k _ => hF.compact_stable _ (hL i) _ (stabilizer_le_integralGL (hr i) hJK (ht i k)))
  have hL'inv : ∀ i z, IsStabilizerInvariant (r i) J (L' i z) := fun i z => sInv_of_stab_invariant fun c hc => by
    have e : rtF c (L' i) = L' i := by
      simp only [L']; rw [rightTranslateFamily_const_smul, hinv i 0 c hc]
    exact congrFun e z
  refine ⟨∑ i, fun z => fcl (r i) J 0 (L' i z),
    flatSec_sum _ fun i _ => flatSec_fcl ψ 𝔉 Λ hI hF (hr i) hJK hJo (hL'm i) (hL'inv i), ?_⟩
  rw [Finset.sum_apply]
  conv_rhs => rw [sec_decomp hI hr hu hJK hG.2.1 hJ']
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : L' i z₀ = G₀ (r i) := by
    simp only [L', Pi.smul_apply, Finset.sum_apply, rtF, hL0, stab_inv (hsv i) _ (ht i _), Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  rw [e]
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable {ψ : Psi v} {𝔉 : FamilyOverPlaces n v} {Λ : FunctionalsOverPlaces 𝔉} {du : Bool}
theorem avg_self {ι : Type} [Fintype ι] [Nonempty ι] (t : ι → LocalSiegelLevi n v) {X : FnL n v} (h : ∀ i, rt (t i) X = X) :
    X = ((Fintype.card ι : ℂ)⁻¹) • ∑ i, rt (t i) X := by
  simp only [h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
theorem f_tr (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) {f} (hf : FlatSec 𝔉 Λ du f) (x : LocalEvenUnitary n v) :
    ∃ (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (f' : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v),
      (∀ l, LocalFactorsTheory.Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ du (f' l)) ∧ ∀ z, rt x (f z) = ∑ l, ρ l z • f' l z := by
  let J0 : Subgroup (LocalEvenUnitary n v) := stab (fun y z => f z y)
  have hJ0 : IsOpen (J0 : Set (LocalEvenUnitary n v)) := by rw [← setOf_rightTranslate_fixed_eq_stab]; exact hf.2.2
  let J1 : Subgroup (LocalEvenUnitary n v) := J0.comap (MulAut.conj x⁻¹).toMonoidHom
  have hJ1 : IsOpen (J1 : Set (LocalEvenUnitary n v)) := hJ0.preimage (by
    show Continuous fun j => (MulAut.conj x⁻¹) j
    simp only [MulAut.conj_apply]; fun_prop)
  let J := J1 ⊓ EvenUnitaryIntegralPoints n v
  have hJo : IsOpen (J : Set (LocalEvenUnitary n v)) := hJ1.inter isOpen_evenIntegralSubgroup
  have hJK : J ≤ EvenUnitaryIntegralPoints n v := inf_le_right
  have hΨJ : ∀ z, ∀ j ∈ J, rt j (rt x (f z)) = rt x (f z) := fun z j hj => by
    have h0 : x⁻¹ * j * x ∈ J0 := by
      have := (Subgroup.mem_inf.1 hj).1
      simpa [J1, MulAut.conj_apply] using this
    have h1 : rt (x⁻¹ * j * x) (f z) = f z := by
      have := mem_stab.1 h0; funext y; exact congrFun (congrFun this y) z
    rw [rightTranslate_rightTranslate, show j * x = x * (x⁻¹ * j * x) by group, rightTranslate_mul₂, h1]
  have hΨP : ∀ z a b y, rt x (f z) (mH a * nH b * y) = ((abA a : ℂ) ^ (0 + (n : ℂ) / 2)) • rt a (rt x (f z) y) :=
    fun z a b y => by simp only [rightTranslate_apply₂]; rw [mul_assoc _ y x, (hf.1 z).2.1]
  obtain ⟨ι, _, r, hr, hu⟩ := classes hI hJK hJo
  choose a b k hk hak using fun i => hI.2.1 (r i * x)
  choose m ρ F' hρ hsum using fun i => hF.tr (fun z => f z (k i)) (hf.2.1 _ (hk i)) (a i)
  choose κ hfin hne t ht hinv using fun i => avg_fam hF (Stab (r i) J) (stabilizer_le_integralGL (hr i) hJK) (F' i)
    (fun l => (hρ i l).2.1)
  let c : ι → ℂ := fun i => ((abA (a i) : ℂ) ^ (0 + (n : ℂ) / 2)) * (Fintype.card (κ i) : ℂ)⁻¹
  let G : (Σ i, Fin (m i)) → ZZ 𝔉 → FnL n v := fun p => c p.1 • ∑ q, rtF (t p.1 q) (F' p.1 p.2)
  have hGm : ∀ p, G p ∈ flatWhittakerFamilies 𝔉 Λ du := fun p => Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun q _ => hF.compact_stable _ (hρ p.1 p.2).2.1 _ (stabilizer_le_integralGL (hr p.1) hJK (ht p.1 q)))
  have hGinv : ∀ p z, IsStabilizerInvariant (r p.1) J (G p z) := fun p z => sInv_of_stab_invariant fun s hs => by
    have e : rtF s (G p) = G p := by simp only [G]; rw [rightTranslateFamily_const_smul, hinv p.1 p.2 s hs]
    exact congrFun e z
  let e := Fintype.equivFin (Σ i, Fin (m i))
  refine ⟨Fintype.card _, fun l => ρ (e.symm l).1 (e.symm l).2, fun l z => fcl (r (e.symm l).1) J 0 (G (e.symm l) z),
    fun l => ⟨(hρ _ _).1, flatSec_fcl ψ 𝔉 Λ hI hF (hr _) hJK hJo (hGm _) (hGinv _)⟩, fun z => ?_⟩
  rw [Fintype.sum_equiv e.symm (fun l => ρ (e.symm l).1 (e.symm l).2 z • fcl (r (e.symm l).1) J 0 (G (e.symm l) z))
    (fun p => ρ p.1 p.2 z • fcl (r p.1) J 0 (G p z)) (fun _ => rfl), Fintype.sum_sigma]
  conv_lhs => rw [sec_decomp hI hr hu hJK (hΨP z) (hΨJ z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← cosetSectionLinear_apply, ← map_smul, ← map_sum]
  congr 1
  have hΨinv := stab_inv (sInv_apply_of_equivariant hI (hr i) hJK (hΨP z) (hΨJ z))
  have val : rt x (f z) (r i) = ((abA (a i) : ℂ) ^ (0 + (n : ℂ) / 2)) • ∑ l, ρ i l z • F' i l z := by
    rw [rightTranslate_apply₂, hak, (hf.1 z).2.1, hsum]
  rw [avg_self (t i) (fun q => hΨinv _ (ht i q)), val]
  simp only [G, c, Pi.smul_apply, Finset.sum_apply, rtF, rightTranslate_smul, rightTranslate_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring

theorem continuous_siegelLevi : Continuous (mH : LocalSiegelLevi n v → LocalEvenUnitary n v) := continuous_unitaryGroupOfForm_of_matrix evenFormMatrix_mul_self (by
  show Continuous fun c : LocalSiegelLevi n v => fromBlocks c.val 0 0 (c⁻¹).valᴴ
  exact Units.continuous_val.matrix_fromBlocks continuous_const continuous_const
    Units.continuous_coe_inv.matrix_conjTranspose)
theorem f_adm (hI : IwasawaProperties n v) (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (J0 : Subgroup (LocalEvenUnitary n v)) (hJ0 : IsOpen (J0 : Set (LocalEvenUnitary n v))) :
    ∃ X : Submodule ℂ (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v), FiniteDimensional ℂ X ∧
      ∀ f, FlatSec 𝔉 Λ du f → (∀ z, ∀ j ∈ J0, rt j (f z) = f z) → f ∈ X := by
  let J := J0 ⊓ EvenUnitaryIntegralPoints n v
  have hJo : IsOpen (J : Set (LocalEvenUnitary n v)) := hJ0.inter isOpen_evenIntegralSubgroup
  have hJK : J ≤ EvenUnitaryIntegralPoints n v := inf_le_right
  obtain ⟨ι, _, r, hr, hu⟩ := classes hI hJK hJo
  let Li : ι → Subgroup (LocalSiegelLevi n v) := fun i => (J.comap (MulAut.conj (r i)⁻¹).toMonoidHom).comap mH
  have hLi : ∀ i, IsOpen (Li i : Set (LocalSiegelLevi n v)) := fun i => (hJo.preimage (by
    show Continuous fun j => (MulAut.conj (r i)⁻¹) j
    simp only [MulAut.conj_apply]; fun_prop)).preimage continuous_siegelLevi
  choose X hXf hX using fun i => hF.adm (Li i) (hLi i)
  let famL : ι → (ZZ 𝔉 → FnL n v) →ₗ[ℂ] (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) := fun i =>
    LinearMap.pi fun z => (cosetSectionLinear (r i) J 0).comp (LinearMap.proj z)
  let Φ : (∀ i, X i) →ₗ[ℂ] (ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) := ∑ i, (famL i).comp ((X i).subtype.comp (LinearMap.proj i))
  refine ⟨LinearMap.range Φ, inferInstance, fun f hf hfJ => ?_⟩
  have hJ' : ∀ z, ∀ j ∈ J, rt j (f z) = f z := fun z j hj => hfJ z j (Subgroup.mem_inf.1 hj).1
  have hmem : ∀ i, (fun z => f z (r i)) ∈ X i := fun i => hX i _ (hf.2.1 _ (hr i)) fun z c hc => by
    have hc' : (r i)⁻¹ * mH c * r i ∈ J := by simpa [Li, MulAut.conj_apply] using hc
    exact sInv_apply_of_equivariant hI (hr i) hJK (hf.1 z).2.1 (hJ' z) c 0 _ hc' (by rw [siegelUnipotent_zero, mul_one]; group)
  refine ⟨fun i => ⟨_, hmem i⟩, ?_⟩
  funext z
  rw [sec_decomp hI hr hu hJK (hf.1 z).2.1 (hJ' z)]
  simp [Φ, famL, cosetSectionLinear_apply, Finset.sum_apply]
end UnitaryLift.Sec
end
end
