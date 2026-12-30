import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.GeneralLinearEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.TorusElements
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.IwahoriSubgroup
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.DiagonalConjugation
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
section
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat mG tA LocalCocharacter contractedUnipotentRadical δG)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching UnitaryBaseChange.ContractingHeckeOperators UnitaryBaseChange.UnitaryIwahoriSubgroup UnitaryTraceComparison
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetHeckeEigenvector
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem Jeq (hv : ¬ Split v) {m : ℕ} (hm : 0 < m) : UnitaryLevelPullback (PrincipalLevelSubgroup n v m) = UnitaryLift.UnitaryMatrixIdentities.J m := by
  have key : ∀ (g : LocalOddUnitary n v) a b, ((UnitaryLift.UnitaryMatrixIdentities.cw (chosenPlaceAbove₂ v) g).val - 1) a b =
      evO (chosenPlaceAbove₂ v) ((inG g).val.m a b - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b) := fun g a b => by
    rw [Matrix.sub_apply, UnitaryLift.UnitaryMatrixIdentities.unitaryComponent_val_apply, map_sub]
    congr 1
    exact (UnitaryLift.UnitaryMatrixIdentities.semilocal_one_apply a b (chosenPlaceAbove₂ v)).symm
  ext g
  rw [Subgroup.mem_comap, Kj_eq_comap_principalCongruenceSubgroup hv hm, Subgroup.mem_comap, mem_principalCongruenceSubgroupGL_pos hm, UnitaryLift.UnitaryMatrixIdentities.mem_J]
  constructor
  · intro h w
    obtain rfl := UnitaryLift.placeOver_eq_of_not_split hv (chosenPlaceAbove₂ v) w
    refine (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => ?_
    have := h (ixE n a) (ixE n b)
    rw [toGeneralLinear_sub_one_apply_indexEquiv] at this
    rw [key]; exact this
  · intro h i k
    have := (mem_principalCongruenceSubgroupGL_pos hm).1 (h (chosenPlaceAbove₂ v)) ((ixE n).symm i) ((ixE n).symm k)
    rw [key] at this
    rw [toGeneralLinear_sub_one_apply]; exact this
theorem one_pi (x : SemilocalCompletion v) (a b : OddUnitaryIndex n) (w : Ov v) (y : SemilocalCompletion v) (h : x * y = 1) : x w * y w = 1 := congrFun h w
theorem rad_conj {s : LocalOddUnitary n v} {σ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val) {μ : LocalCocharacter n v} {x : LocalOddUnitary n v}
    (hx : x ∈ contractedUnipotentRadical μ) : s⁻¹ * x * s ∈ contractedUnipotentRadical μ := by
  rw [UnitaryLift.UnitaryMatrixIdentities.mem_contractedUnipotentRadical_iff_components] at hx ⊢
  intro w
  refine mem_unipotentRadicalGL.2 fun a b l => ?_
  have h0 := mem_unipotentRadicalGL.1 (hx w) a b l
  rw [UnitaryLift.UnitaryMatrixIdentities.unitaryComponent_val_apply] at h0 ⊢
  rw [conj_m hm]
  show ((σ a)⁻¹).val w * mat x a b w * (σ b).val w = _
  rw [h0]
  by_cases e : a = b
  · subst e
    simp only [one_apply_eq, mul_one]
    exact congrFun (σ a).inv_mul w
  · simp [one_apply_ne e]
theorem rad_conj' {s : LocalOddUnitary n v} {σ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val) {μ : LocalCocharacter n v} {x : LocalOddUnitary n v}
    (hx : x ∈ contractedUnipotentRadical μ) : s * x * s⁻¹ ∈ contractedUnipotentRadical μ := by
  simpa using rad_conj (s := s⁻¹) (mat_inv hm) hx
theorem diagonal_conj_mem_NG {s : LocalOddUnitary n v} {σ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hm : mat s = diagonal fun a => (σ a).val) {x : LocalOddUnitary n v}
    (hx : x ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) : s * x * s⁻¹ ∈ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  simpa using diagonal_conj_mem_unitaryUnipotent (s := s⁻¹) (mat_inv hm) hx
theorem component_mem_integralGL₃ {k : LocalOddUnitary n v} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) (w : Ov v) : UnitaryLift.UnitaryMatrixIdentities.cw w k ∈ IntegralGLSubgroup w.1 (OddUnitaryIndex n) :=
  Subgroup.mem_iInf.1 (Subgroup.mem_subgroupOf.1 hk) w
theorem J_K {k g : LocalOddUnitary n v} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) {m : ℕ} (hg : g ∈ UnitaryLift.UnitaryMatrixIdentities.J m) : k * g * k⁻¹ ∈ UnitaryLift.UnitaryMatrixIdentities.J m :=
  UnitaryLift.UnitaryMatrixIdentities.mem_J.2 fun w => by
    rw [map_mul, map_mul, map_inv]
    exact principalCongruenceSubgroupGL_conj (component_mem_integralGL₃ hk w) (UnitaryLift.UnitaryMatrixIdentities.mem_J.1 hg w)
theorem J_K' {k g : LocalOddUnitary n v} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) {m : ℕ} (hg : g ∈ UnitaryLift.UnitaryMatrixIdentities.J m) : k⁻¹ * g * k ∈ UnitaryLift.UnitaryMatrixIdentities.J m := by
  simpa using J_K (inv_mem hk) hg
section data
variable {m : ℕ} (hm : 0 < m) {μ : LocalCocharacter n v} (hμ : UnitaryLift.UnitaryMatrixIdentities.Dom μ) {k : LocalOddUnitary n v} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v)
  {κ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hκ : mat k = diagonal fun a => (κ a).val)
include hm hμ hk
theorem factorisation_leviTorusElement_mul : HasUnipotentConjFactorisation (UnitaryLift.UnitaryMatrixIdentities.J m) (contractedUnipotentRadical μ) (mG (tA μ) * k) := fun j hj => by
  obtain ⟨a, ha, e⟩ := (UnitaryLift.UnitaryMatrixIdentities.iwU hm hμ).fac j hj
  refine ⟨a, ha, ?_⟩
  have := J_K' hk e
  convert this using 1; group
include hκ
theorem matrix_leviTorusElement_mul_eq_diagonal : mat (mG (tA μ) * k) = diagonal fun a => (mU μ a * κ a).val := by
  rw [mat_mul, mat_mGt, hκ, diagonal_mul_diagonal]; rfl
theorem conj_leviTorusElement_mem_inf_unipotent : ∀ a ∈ UnitaryLift.UnitaryMatrixIdentities.J m ⊓ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v), (mG (tA μ) * k) * a * (mG (tA μ) * k)⁻¹ ∈ UnitaryLift.UnitaryMatrixIdentities.J m ⊓ UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) := fun a ha => by
  have := (UnitaryLift.UnitaryMatrixIdentities.iwU hm hμ).con (k * a * k⁻¹) ⟨J_K hk ha.1, diagonal_conj_mem_NG hκ ha.2⟩
  convert this using 1; group
end data
theorem δG_add (μ : LocalCocharacter n v) : δG (μ + μ) = δG μ ^ 2 := by
  simp only [δG, sq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_add₀ (residueCard_pos₃ _).ne']
  congr 1
  simp only [Pi.add_apply]; ring
theorem cntG (hU : UnitaryLift.Unr E) (hv : ¬ Split v) {m : ℕ} (hm : 0 < m) {μ : LocalCocharacter n v} (hμ : UnitaryLift.UnitaryMatrixIdentities.Dom μ) {k : LocalOddUnitary n v}
    (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v) {κ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hκ : mat k = diagonal fun a => (κ a).val) :
    ((dc (UnitaryLift.UnitaryMatrixIdentities.J m) (mG (tA μ) * k)).ncard : ℝ) * δG μ ^ 2 = 1 := by
  set t := mG (tA μ) * k with ht
  have hT : mat t = _ := matrix_leviTorusElement_mul_eq_diagonal hm hμ hk hκ
  have cl : IsClosed ((UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) := UnitaryLift.isClosed_unitaryUnipotentRadical _
  have := locallyCompactSpace_closed_subgroup cl
  obtain ⟨c, c0, hc⟩ := SymplecticTransfer.G4.exists_mod cl (t := t) fun x =>
    ⟨diagonal_conj_mem_NG hT, fun h => by simpa [mul_assoc] using diagonal_conj_mem_unitaryUnipotent hT h⟩
  have hcnt := count cl (UnitaryLift.UnitaryMatrixIdentities.J_open m) (UnitaryLift.UnitaryMatrixIdentities.J_compact m) (conj_leviTorusElement_mem_inf_unipotent hm hμ hk hκ) (fun x hx => diagonal_conj_mem_unitaryUnipotent hT hx)
    ((factorisation_leviTorusElement_mul hm hμ hk).mono (UnitaryLift.UnitaryMatrixIdentities.iwU hm hμ).le) (UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact (UnitaryLift.UnitaryMatrixIdentities.J_open m) (UnitaryLift.UnitaryMatrixIdentities.J_compact m) _) hc
  obtain ⟨ψ, hψ⟩ := exists_ok_psi_of_unramified_of_not_split hU hv
  have v1 := UnitaryLift.conjugateVolume_oddBorelRadical_torus hψ μ (1 : unitary (SemilocalCompletion v))
  rw [UnitaryLift.UnipotentQuotientIntegral₂.zG_apply_one, mul_one, UnitaryLift.doubleCosetVolume] at v1
  have hK := UnitaryLift.normalizedHaar_isHaarMeasure_and_eq_one cl UnitaryLift.isOpen_oddIntegralSubgroup UnitaryLift.isCompact_oddIntegralSubgroup
  have := hK.1
  obtain ⟨ν, hν, e⟩ := hc
  obtain ⟨a, a0, ea⟩ := haar_eq_smul (normalizedHaar (UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ UnitaryLift.OddUnitaryIntegralPoints n v}) ν
  have eK := e (UnitaryLift.OddUnitaryIntegralPoints n v) UnitaryLift.isOpen_oddIntegralSubgroup.measurableSet
  have s1 : {x : UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v) | (mG (tA μ))⁻¹ * x.1 * mG (tA μ) ∈ UnitaryLift.OddUnitaryIntegralPoints n v} = {x | t⁻¹ * x.1 * t ∈ (UnitaryLift.OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v))} := by
    ext x
    have e1 : t⁻¹ * x.1 * t = k⁻¹ * ((mG (tA μ))⁻¹ * x.1 * mG (tA μ)) * k := by rw [ht]; group
    show _ ↔ t⁻¹ * x.1 * t ∈ UnitaryLift.OddUnitaryIntegralPoints n v
    rw [e1]
    exact ⟨fun h => mul_mem (mul_mem (inv_mem hk) h) hk,
      fun h => by simpa [mul_assoc] using mul_mem (mul_mem hk h) (inv_mem hk)⟩
  have s2 : normalizedHaar (UnitaryLift.OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ UnitaryLift.OddUnitaryIntegralPoints n v} {x | t⁻¹ * x.1 * t ∈ (UnitaryLift.OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v))} = c := by
    have q := hK.2
    rw [ea] at q ⊢
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at q ⊢
    rw [eK, mul_left_comm]
    have q' : (a : ENNReal) * ν {x | x.1 ∈ (UnitaryLift.OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v))} = 1 := q
    rw [q', mul_one]
  rw [s1, s2] at v1
  have p : (c : ℝ) = δG μ ^ 2 := by
    have := congrArg ENNReal.toReal v1
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this
  rw [← p]; exact hcnt
theorem pow_mem_J {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K J : Subgroup G} (hK : IsCompact (K : Set G))
    (hJ : IsOpen (J : Set G)) {k : G} (hk : k ∈ K) : ∃ r : ℕ, 0 < r ∧ k ^ r ∈ J := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have hf : ((QuotientGroup.mk : G → G ⧸ J) '' K).Finite :=
    (hK.image QuotientGroup.continuous_mk).finite_of_discrete
  have : Finite ((QuotientGroup.mk : G → G ⧸ J) '' K) := hf
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun r : ℕ => (⟨((k ^ r : G) : G ⧸ J), k ^ r, pow_mem hk r, rfl⟩ : (QuotientGroup.mk : G → G ⧸ J) '' K))
  have e' := QuotientGroup.eq.1 (congrArg Subtype.val e)
  rcases lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, by omega, ?_⟩
    convert e' using 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add]
    congr 1; omega
  · refine ⟨a - b, by omega, ?_⟩
    have := inv_mem e'
    convert this using 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, _root_.mul_inv_rev, inv_inv, ← _root_.zpow_neg, ← _root_.zpow_add]
    congr 1; omega
theorem unipotentRadical_add_self (μ : LocalCocharacter n v) : contractedUnipotentRadical (μ + μ) = contractedUnipotentRadical μ := by
  ext g
  rw [UnitaryLift.UnitaryMatrixIdentities.mem_contractedUnipotentRadical_iff_components, UnitaryLift.UnitaryMatrixIdentities.mem_contractedUnipotentRadical_iff_components]
  refine forall_congr' fun w => ?_
  rw [mem_unipotentRadicalGL, mem_unipotentRadicalGL]
  refine forall₂_congr fun a b => imp_congr_left ?_
  have h : ∀ x, UnitaryLift.wtM (μ + μ) w x = 2 * UnitaryLift.wtM μ w x := by
    rintro ((x | x) | x) <;> simp [UnitaryLift.wtM, UnitaryLift.wG] <;> ring
  rw [h, h]; omega
theorem dom_two {μ : LocalCocharacter n v} (h : UnitaryLift.UnitaryMatrixIdentities.Dom μ) : UnitaryLift.UnitaryMatrixIdentities.Dom (μ + μ) := fun w =>
  ⟨(h w).1.add (h w).1, fun x => add_nonneg ((h w).2 x) ((h w).2 x)⟩
end UnitaryBaseChange.JacquetHeckeEigenvector
end
end
section
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat mG tA LocalCocharacter contractedUnipotentRadical δG)
open SymplecticTransfer UnitaryBaseChange.LocalDoubleCosetMatching UnitaryBaseChange.ContractingHeckeOperators UnitaryBaseChange.UnitaryIwahoriSubgroup UnitaryTraceComparison
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetHeckeEigenvector
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem two_fundamentalCoweight_eq_sub {i : ℕ} (hi : i ≤ n) (x : Fin n) : (UnitaryLift.omV (chosenPlaceAbove₂ v) n i + UnitaryLift.omV (chosenPlaceAbove₂ v) n i) (chosenPlaceAbove₂ v) x =
    μ3 n i 1 1 (ixE n (.inl (.inl x))) - μ3 n i 1 1 (ixE n (.inl (.inr x))) := by
  have h1 : ((ixE n (.inl (.inl x)) : Fin (2 * n + 1)) : ℕ) = x := rfl
  have h2 : ((ixE n (.inl (.inr x)) : Fin (2 * n + 1)) : ℕ) = 2 * n - x := rfl
  have := x.2
  simp only [Pi.add_apply, UnitaryLift.omV, Pi.single_eq_same, om, μ3, h1, h2]
  split_ifs <;> omega
theorem exists_doubleCoset_eigenvector_norm_eq (hU : UnitaryLift.Unr E) (hv : ¬ Split v) (σ : Rp (LocalOddUnitary n v)) (ha : Admis σ.π) {lam : ℂ} (ω : LocalCocharacter n v)
    (hd : UnitaryLift.UnitaryMatrixIdentities.Dom ω) {s k : LocalOddUnitary n v} {ς κ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ} (hk : k ∈ UnitaryLift.OddUnitaryIntegralPoints n v)
    (hκ : mat k = diagonal fun a => (κ a).val) (hN : mat s = diagonal fun a => (ς a).val) (e : s = mG (tA (ω + ω)) * k)
    {y0 : σ.Y} (hn : y0 ∉ SymplecticTransfer.LB.cv σ.π (contractedUnipotentRadical ω)) (he : σ.π (mG (tA ω)) y0 - lam • y0 ∈ SymplecticTransfer.LB.cv σ.π (contractedUnipotentRadical ω))
    {j : ℕ} (hj : 0 < j) (h0 : y0 ∈ SymplecticTransfer.LB.fx σ.π (UnitaryLift.UnitaryMatrixIdentities.J j)) (ft : (dc (UnitaryLift.UnitaryMatrixIdentities.J j) s).Finite) :
    ∃ (y : σ.Y) (c : ℂ), y ≠ 0 ∧ y ∈ SymplecticTransfer.LB.fx σ.π (UnitaryLift.UnitaryMatrixIdentities.J j) ∧
      DoubleCosetOperator₆ σ.π (UnitaryLift.UnitaryMatrixIdentities.J j) s ft y = c • y ∧ c ≠ 0 ∧ ‖c‖ = (‖lam‖ / δG ω ^ 2) ^ 2 := by
  have e2 : s = mG (tA ω) ^ 2 * k := by rw [e, UnitaryLift.cocharacterTorusElement_add, UnitaryLift.oddLevi_mul, sq]
  have cz : mG (tA ω) * k = k * mG (tA ω) := UnitaryLift.unitaryGroup_ext_mat (by
    rw [mat_mul, mat_mul, mat_mGt, hκ, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext a; exact mul_comm _ _)
  have fd := SymplecticTransfer.LB.fd_adm ha (UnitaryLift.UnitaryMatrixIdentities.J_open (n := n) (v := v) j)
  obtain ⟨r, hr, hz⟩ := pow_mem_J UnitaryLift.isCompact_oddIntegralSubgroup (UnitaryLift.UnitaryMatrixIdentities.J_open (n := n) (v := v) j) hk
  have ftm : HasUnipotentConjFactorisation (UnitaryLift.UnitaryMatrixIdentities.J j) (contractedUnipotentRadical ω) s := by
    have := factorisation_leviTorusElement_mul hj (dom_two hd) hk
    rwa [← e, unipotentRadical_add_self] at this
  obtain ⟨y, μ, y1, y2, y3, y4, y5⟩ := eig (m := mG (tA ω)) (z := k)
    (UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact (UnitaryLift.UnitaryMatrixIdentities.J_open j) (UnitaryLift.UnitaryMatrixIdentities.J_compact j) _) ft (UnitaryLift.UnitaryMatrixIdentities.iwU hj hd).fac ftm
    (fun u hu => rad_conj' (mat_mGt ω) hu) (fun u hu => rad_conj (mat_mGt ω) hu)
    (fun u hu => rad_conj' hN hu) e2 cz hr hz h0 hn he
  have hc := cntG hU hv hj (dom_two hd) hk hκ
  rw [← e, δG_add] at hc
  have nz : ((dc (UnitaryLift.UnitaryMatrixIdentities.J j) s).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ncard_pos ft).ne'
  refine ⟨y, _, y1, y2, y3, mul_ne_zero nz y5, ?_⟩
  rw [norm_mul, Complex.norm_natCast, y4]
  have p : 0 < δG ω := UnitaryLift.δG_pos' ω
  rw [div_pow, eq_div_iff (by positivity)]
  linear_combination (‖lam‖ ^ 2) * hc
theorem nG_t3_one_one_eq_mG_mul (hv : ¬ Split v) {i : ℕ} (hi : i ≤ n) : ∃ (k : LocalOddUnitary n v) (κ ς : OddUnitaryIndex n → (SemilocalCompletion v)ˣ), k ∈ UnitaryLift.OddUnitaryIntegralPoints n v ∧
    mat k = (diagonal fun a => (κ a).val) ∧ mat (nG (t3 n i v (1, 1))) = (diagonal fun a => (ς a).val) ∧
    nG (t3 n i v (1, 1)) = mG (tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i + UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) * k := by
  have ht : (t3 n i v (1, 1)).val.m = diagonal fun a => (τ3 n i v (1, 1) a).val := diagonalUnit_val₅ _
  obtain ⟨k, hk, -, e⟩ := exists_nG_eq_mG_mul_isDiag hv ht (e := fun a => μ3 n i 1 1 (ixE n a)) (fun a => norm_uP hv _)
    (μ := UnitaryLift.omV (chosenPlaceAbove₂ v) n i + UnitaryLift.omV (chosenPlaceAbove₂ v) n i) (fun x => two_fundamentalCoweight_eq_sub hi x)
  have hN := matrix_unitaryNorm_eq_diagonal ht
  refine ⟨k, fun a => (mU (UnitaryLift.omV (chosenPlaceAbove₂ v) n i + UnitaryLift.omV (chosenPlaceAbove₂ v) n i) a)⁻¹ * sg (τ3 n i v (1, 1)) a, sg (τ3 n i v (1, 1)), hk, ?_, hN, e⟩
  have ek : k = (mG (tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i + UnitaryLift.omV (chosenPlaceAbove₂ v) n i)))⁻¹ * nG (t3 n i v (1, 1)) := by rw [e]; group
  rw [ek, mat_mul, mat_inv (mat_mGt _), hN, diagonal_mul_diagonal]
  rfl
end UnitaryBaseChange.JacquetHeckeEigenvector
end
end
section
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂ mat mG tA LocalCocharacter contractedUnipotentRadical δG)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open UnitaryBaseChange.JacquetHeckeEigenvector UnitaryBaseChange.ContractingHeckeOperators UnitaryTraceComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
namespace JacquetHeckeEigenvector
theorem c3 (hM : InertHeckeMultiplicativity) (hU : UnitaryLift.Unr E) (hv : ¬ Split v) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ n) (σ : Rp (LocalOddUnitary n v))
    (hs : SymplecticTransfer.Smooth σ.π) (ha : SymplecticTransfer.Admis σ.π) (lam : ℂ)
    (hJ : UnitaryLift.IsJacquetModuleEigenvalue σ (contractedUnipotentRadical (UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) (mG (tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i))) lam) :
    ∃ j₀, ∀ j ≥ j₀, ∃ (y : σ.Y) (χ : LocalInvolutionMatrixUnits n v → ℂ), y ≠ 0 ∧ y ∈ fx σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) ∧
      (∀ x ∈ Subsemigroup.closure ({t3 n i v (1, 1), (star (t3 n i v (1, 1)))⁻¹} : Set (LocalInvolutionMatrixUnits n v)), χ x ≠ 0 ∧
        hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) (nG x) y = χ x • y) ∧
      ‖χ (t3 n i v (1, 1))‖ = (‖lam‖ / δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) ^ 2) ^ 2 := by
  have h6 := (hM E n v hU hv hn).2.2.2.2.2
  set s := t3 n i v (1, 1) with hsd
  obtain ⟨y0, hn0, he⟩ : ∃ y, y ∉ SymplecticTransfer.LB.cv σ.π (contractedUnipotentRadical (UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) ∧
      σ.π (mG (tA (UnitaryLift.omV (chosenPlaceAbove₂ v) n i))) y - lam • y ∈ SymplecticTransfer.LB.cv σ.π (contractedUnipotentRadical (UnitaryLift.omV (chosenPlaceAbove₂ v) n i)) := hJ
  obtain ⟨m0, m0p, hm0⟩ := UnitaryLift.UnitaryMatrixIdentities.exists_J ((hs y0).mem_nhds (show (1 : LocalOddUnitary n v) ∈ {h | σ.π h y0 = y0} by simp))
  refine ⟨m0, fun j hj => ?_⟩
  have jp : 0 < j := m0p.trans_le hj
  have hJe : UnitaryLevelPullback (PrincipalLevelSubgroup n v j) = UnitaryLift.UnitaryMatrixIdentities.J j := Jeq hv jp
  have fin : ∀ t : LocalOddUnitary n v, (dc (UnitaryLift.UnitaryMatrixIdentities.J j) t).Finite := fun t =>
    UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact (UnitaryLift.UnitaryMatrixIdentities.J_open j) (UnitaryLift.UnitaryMatrixIdentities.J_compact j) t
  obtain ⟨k, κ, ς, hkK, hκ, hN, e⟩ := nG_t3_one_one_eq_mG_mul hv hi
  obtain ⟨y, c, y1, y2, y3, c0, c1⟩ := exists_doubleCoset_eigenvector_norm_eq hU hv σ ha _ (UnitaryLift.UnitaryMatrixIdentities.dominant_fundamentalCoweight _ _) hkK hκ hN e hn0 he jp
    (fun g hg => hm0 g (UnitaryLift.UnitaryMatrixIdentities.J_anti hj hg)) (fin _)
  have hfx : y ∈ fx σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) := (Representation.mem_invariants _ _).2 fun g => y2 g.1 (hJe ▸ g.2)
  have hHL : ∀ (t : LocalOddUnitary n v) (x : σ.Y), hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) t x = DoubleCosetOperator₆ σ.π (UnitaryLift.UnitaryMatrixIdentities.J j) t (fin t) x := fun t x => by
    rw [HL_eq_finsum_cosets, hk, hJe]
  have hks : hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) (nG s) y = c • y := by rw [hHL]; exact y3
  have hlin : ∀ (t : LocalOddUnitary n v) (a : ℂ) (x : σ.Y), hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) t (a • x) = a • hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) t x := fun t a x => by
    rw [hHL, hHL, map_smul]
  have ks : Kind (PrincipalLevelSubgroup n v j) s := kind_t3 hv hi jp le_rfl le_rfl
  have P : ∀ x ∈ Subsemigroup.closure ({s, (star s)⁻¹} : Set (LocalInvolutionMatrixUnits n v)), Kind (PrincipalLevelSubgroup n v j) x ∧
      ∃ e : ℂ, e ≠ 0 ∧ hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j)) (nG x) y = e • y := fun x hx => by
    induction hx using Subsemigroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨ks, c, c0, hks⟩
      · have A := h6 _ s s ks ks
        exact ⟨A.2.1, c, c0, by rw [A.2.2.2.1]; exact hks⟩
    | mul x x' _ _ ih ih' =>
      obtain ⟨k1, e, e0, h1⟩ := ih
      obtain ⟨k2, e', e0', h2⟩ := ih'
      have A := h6 _ x x' k1 k2
      refine ⟨A.1, e' * e, mul_ne_zero e0' e0, ?_⟩
      rw [← A.2.2.2.2.2 σ y hfx, h2, hlin, h1, smul_smul]
  choose! χ hχ using fun x hx => (P x hx).2
  refine ⟨y, χ, y1, hfx, hχ, ?_⟩
  have h1 := hχ s (Subsemigroup.subset_closure (Or.inl rfl))
  have : χ s = c := smul_left_injective ℂ y1 (h1.2.symm.trans hks)
  rw [this]; exact c1
theorem c4 (hv : ¬ Split v) {i : ℕ} (hi : i ≤ n) (ρ : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v).1)) (hs : SymplecticTransfer.Smooth ρ.π)
    {j : ℕ} (hj : 1 ≤ j) {y : ρ.Y} {c : ℂ} (y0 : y ≠ 0) (c0 : c ≠ 0)
    (hy : y ∈ fx ρ ((PrincipalLevelSubgroup n v j).map (toH (chosenPlaceAbove₂ v))))
    (he : hk ρ ((PrincipalLevelSubgroup n v j).map (toH (chosenPlaceAbove₂ v))) (toH (chosenPlaceAbove₂ v) (t3 n i v (1, 1))) y = c • y) :
    UnitaryLift.IsJacquetModuleEigenvalue ρ (SymplecticTransfer.unipotentRadicalGL (μ3 n i 1 1) _) (SymplecticTransfer.tμ _ _ (μ3 n i 1 1)) (c * (SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) : ℂ) ^ 2) := by
  have hJ : (PrincipalLevelSubgroup n v j).map (toH (chosenPlaceAbove₂ v)) = SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j := by
    rw [Kj_eq_comap_principalCongruenceSubgroup hv hj]; exact Subgroup.map_comap_eq_self_of_surjective (toGeneralLinear_bijective hv).2 _
  rw [hJ] at hy he
  rw [toLocalGL_torusElement_eq_cocharElement] at he
  have fin : (dc (SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j) (SymplecticTransfer.tμ _ _ (μ3 n i 1 1))).Finite :=
    UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact (SymplecticTransfer.principalCongruenceSubgroupGL_open j) (SymplecticTransfer.principalCongruenceSubgroupGL_compact j) _
  have hy' : y ∈ SymplecticTransfer.LB.fx ρ.π (SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j) := fun g hg =>
    (Representation.mem_invariants _ _).1 hy ⟨g, hg⟩
  have hc := cnt_GL (v := (chosenPlaceAbove₂ v).1) (μ3_anti hi 1 1) hj
  have hc' : ((dc (SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j) (SymplecticTransfer.tμ _ _ (μ3 n i 1 1))).ncard : ℂ) * (SymplecticTransfer.δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hc
  have h0 : ((dc (SymplecticTransfer.PrincipalCongruenceSubgroupGL (chosenPlaceAbove₂ v).1 (Fin (2 * n + 1)) j) (SymplecticTransfer.tμ _ _ (μ3 n i 1 1))).ncard : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hc'
  rw [cocharElement_eq_torusElement] at fin hc' h0 he ⊢
  have := jacquet_eigenvalue_of_hecke_eigenvector ρ hs hj (μ3 n i 1 1) y0 c0 hy' fin (by rw [HL_eq_finsum_cosets]; exact he)
  rwa [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hc'] at this
end JacquetHeckeEigenvector
theorem jq' : InertHeckeMultiplicativity → InertDoubleCosetStatement := by
  intro hM E _ _ _ n v hU hv hn i h1 hi
  exact ⟨t3 n i v, fun p => toLocalGL_torusElement_eq_cocharElement i p, fun j hj p p1 p2 => kind_t3 hv hi hj p1 p2,
    fun σ hs ha lam hJ => c3 hM hU hv hn hi σ hs ha lam hJ,
    fun ρ hs j hj y c y0 c0 hy he => c4 hv hi ρ hs hj y0 c0 hy he, δnh_μ3 hv hi⟩
end UnitaryBaseChange
end
end
