import Gln.Functoriality.SmallRank.PadicGroups.UnitaryUniqueness.IwahoriFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticModels.CompactOpenIndices
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryUniqueness.Main
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem smallCompactOpenSubgroups_of_isClosed {G' : Subgroup (GL ι (SemilocalCompletion v))} (hc : IsClosed (G' : Set (GL ι (SemilocalCompletion v)))) : HasCompactOpenSubgroupBasis₂ G' := fun N hN => by
  rw [nhds_subtype] at hN
  obtain ⟨N', hN', hs⟩ := Filter.mem_comap.1 hN
  obtain ⟨m, h⟩ := exists_semilocalCongruenceSubgroup_subset₂ hN'
  exact ⟨(KAc ι v m).subgroupOf G', (isOpen_semilocalCongruenceSubgroup₂ _).preimage continuous_subtype_val,
    hc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_semilocalCongruenceSubgroup₂ _), fun j hj => hs (h _ hj)⟩
variable (n v) in
def EvenUnitarySiegelParabolic : Subgroup (LocalEvenUnitary n v) where
  carrier := {x | ∃ a b, x = mH a * nH b}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by rintro x y ⟨a, b, rfl⟩ ⟨a', b', rfl⟩; exact ⟨_, _, evenLevi_mul_evenUnipotent_mul a a' b b'⟩
  inv_mem' := by
    rintro x ⟨a, b, rfl⟩
    refine ⟨a⁻¹, skC ((a⁻¹)⁻¹).val (-b), ?_⟩
    rw [_root_.mul_inv_rev, ← evenUnipotent_neg, ← map_inv, evenUnipotent_mul_evenLevi]
theorem PH_val_eq_mH_mul_nH_choose (x : EvenUnitarySiegelParabolic n v) : x.1 = mH x.2.choose * nH x.2.choose_spec.choose := x.2.choose_spec.choose_spec
theorem PH_choose_eq_of_eq_mH_mul_nH (x : EvenUnitarySiegelParabolic n v) {a b} (e : x.1 = mH a * nH b) : x.2.choose = a :=
  (evenLevi_mul_evenUnipotent_inj ((PH_val_eq_mH_mul_nH_choose x).symm.trans e)).1
def al : EvenUnitarySiegelParabolic n v →* LocalSiegelLevi n v := MonoidHom.mk' (fun x => x.2.choose) fun x y =>
  PH_choose_eq_of_eq_mH_mul_nH (x * y) ((congrArg₂ (· * ·) (PH_val_eq_mH_mul_nH_choose x) (PH_val_eq_mH_mul_nH_choose y)).trans (evenLevi_mul_evenUnipotent_mul _ _ _ _))
theorem leviPart_eq_of_eq_mul (x : EvenUnitarySiegelParabolic n v) {a b} (e : x.1 = mH a * nH b) : al x = a := PH_choose_eq_of_eq_mH_mul_nH x e
theorem exists_eq_leviPart_mul (x : EvenUnitarySiegelParabolic n v) : ∃ b, x.1 = mH (al x) * nH b := ⟨_, PH_val_eq_mH_mul_nH_choose x⟩
def mP (a : LocalSiegelLevi n v) : EvenUnitarySiegelParabolic n v := ⟨mH a, a, 0, by simp⟩
def nP (b : Skew n (SemilocalCompletion v)) : EvenUnitarySiegelParabolic n v := ⟨nH b, 1, b, by simp⟩
theorem al_mP_eq_self (a : LocalSiegelLevi n v) : al (mP a) = a := leviPart_eq_of_eq_mul _ (b := 0) (by simp [mP])
theorem al_nP_eq_one (b : Skew n (SemilocalCompletion v)) : al (nP b) = 1 := leviPart_eq_of_eq_mul _ (b := b) (by simp [nP])
theorem continuous_leviPart₃ : Continuous (al : EvenUnitarySiegelParabolic n v → LocalSiegelLevi n v) := by
  have e1 : ∀ x : EvenUnitarySiegelParabolic n v, (al x).val = (mat x.1).toBlocks₁₁ := fun x => by
    obtain ⟨b, e⟩ := exists_eq_leviPart_mul x; rw [e, mat_siegelLevi_mul_siegelUnipotent]; rfl
  have e2 : ∀ x : EvenUnitarySiegelParabolic n v, ((al x)⁻¹).val = ((mat x.1).toBlocks₂₂)ᴴ := fun x => by
    obtain ⟨b, e⟩ := exists_eq_leviPart_mul x; rw [e, mat_siegelLevi_mul_siegelUnipotent]; simp
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine Continuous.congr ?_ fun x => (e1 x).symm
    exact continuous_matrix fun i j => (mat_entry_cont (S := EvenFormMatrix n (SemilocalCompletion v)) (Sum.inl i) (Sum.inl j)).comp continuous_subtype_val
  · refine Continuous.congr ?_ fun x => (e2 x).symm
    exact continuous_matrix fun i j => continuous_star.comp ((mat_entry_cont (S := EvenFormMatrix n (SemilocalCompletion v)) (Sum.inr j) (Sum.inr i)).comp continuous_subtype_val)
variable {P : Submodule ℂ (FnL n v)} (hr : IsRightInvariantSpace P)
def TwistedParabolicRep (s : ℝ) : Representation ℂ (EvenUnitarySiegelParabolic n v) P where
  toFun x := ((abA (al x) : ℂ) ^ ((s : ℂ) + n / 2)) • hr.rep (al x)
  map_one' := by simp [abA]
  map_mul' x y := by
    rw [map_mul, map_mul, absDet_mul₂, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (absDet_pos₃ _).le (absDet_pos₃ _).le, smul_mul_smul_comm]
theorem EP_apply_eq_cpow_smul_rep (s : ℝ) (x : EvenUnitarySiegelParabolic n v) (y : P) :
    TwistedParabolicRep hr s x y = ((abA (al x) : ℂ) ^ ((s : ℂ) + n / 2)) • hr.rep (al x) y := rfl
variable (P) in
theorem isSec_span {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (h : f ∈ UnitaryLift.InducedSectionSpace P s) : IsSec P s f := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨fun _ => P.zero_mem, fun a b x => by simp [rt], FSmooth.zero⟩
  | add f g _ _ a b => exact ⟨fun x => P.add_mem (a.1 x) (b.1 x), fun a' b' x => by
      simp only [Pi.add_apply, a.2.1, b.2.1]; rw [← smul_add]; rfl, a.2.2.add b.2.2⟩
  | smul c f _ a => exact ⟨fun x => P.smul_mem c (a.1 x), fun a' b' x => by
      simp only [Pi.smul_apply, a.2.1, smul_comm c]; rfl, a.2.2.smul c⟩
variable (P) in
theorem inducedSectionSpace_rightInvariant (s : ℂ) : IsRightInvariantSpace (UnitaryLift.InducedSectionSpace P s) := fun h f hf => by
  have a := isSec_span P hf
  exact Submodule.subset_span ⟨fun x => a.1 _, fun a' b' x => by
    show f (mH a' * nH b' * x * h) = _; rw [mul_assoc (mH a' * nH b'), a.2.1]; rfl, a.2.2.rt h⟩
def ιS (s : ℝ) : UnitaryLift.InducedSectionSpace P s →ₗ[ℂ] LocalEvenUnitary n v → P where
  toFun f x := ⟨f.1 x, (isSec_span P f.2).1 x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem isCompactInduction_EP₂ (hs : ∀ W ∈ P, FSmooth W) (hI : ∀ x : LocalEvenUnitary n v, ∃ a b, ∃ k ∈ EvenUnitaryIntegralPoints n v, x = mH a * nH b * k)
    (s : ℝ) : IsCompactInduction (TwistedParabolicRep hr s) (inducedSectionSpace_rightInvariant P (s : ℂ)).rep (ιS s) where
  sml := smallCompactOpenSubgroups_of_isClosed isClosed_unitaryGroupOfForm
  smE y := by
    have ho : IsOpen {a : LocalSiegelLevi n v | a ∈ SemilocalIntegralGL (Fin n) v ∧ rt a y.1 = y.1} := isOpen_semilocalIntegralGL.inter (hs y.1 y.2)
    have hV : al ⁻¹' {a : LocalSiegelLevi n v | a ∈ SemilocalIntegralGL (Fin n) v ∧ rt a y.1 = y.1} ∈ 𝓝 (1 : EvenUnitarySiegelParabolic n v) :=
      (ho.preimage continuous_leviPart₃).mem_nhds ⟨by rw [map_one]; exact one_mem _, by rw [map_one, rightTranslate_one₃]⟩
    rw [nhds_subtype] at hV
    obtain ⟨N, hN, hs'⟩ := Filter.mem_comap.1 hV
    filter_upwards [hN] with g hg h
    obtain ⟨k1, k2⟩ := hs' (a := ⟨g, h⟩) hg
    apply Subtype.ext
    rw [EP_apply_eq_cpow_smul_rep, absDet_eq_one_of_mem_integralGL k1, Complex.ofReal_one, Complex.one_cpow, one_smul]
    exact k2
  inj f g e := Subtype.ext (funext fun x => congrArg Subtype.val (congrFun e x))
  eqv g f x := rfl
  sm f := (show ∀ᶠ g in 𝓝 (1 : LocalEvenUnitary n v), rt g f.1 = f.1 from
    (isSec_span P f.2).2.2.mem_nhds (rightTranslate_one₃ f.1)).mono fun g e => Subtype.ext e
  lev f p g := Subtype.ext (by
    obtain ⟨b, e⟩ := exists_eq_leviPart_mul p
    show f.1 (p.1 * g) = _
    rw [e, (isSec_span P f.2).2.1]; rfl)
  cs f := ⟨EvenUnitaryIntegralPoints n v, isCompact_evenIntegralSubgroup, fun g _ => by
    obtain ⟨a, b, k, hk, e⟩ := hI g
    exact ⟨⟨mH a * nH b, a, b, rfl⟩, by rw [e]; simpa [mul_assoc] using hk⟩⟩
  ex J y a b := by
    obtain ⟨f, h1, h2, h3⟩ := exists_isStandardSection b
    refine ⟨⟨fun x => (f x).1, Submodule.subset_span ⟨fun x => (f x).2, fun a' b' x => ?_,
      smooth_iff_exists_open_subgroup.2 ⟨J, a.1, fun j hj => funext fun x => congrArg Subtype.val (h3 x j hj)⟩⟩⟩, h1⟩
    have := congrArg Subtype.val (h2 ⟨mH a' * nH b', a', b', rfl⟩ x)
    show (f (mH a' * nH b' * x)).1 = _
    exact this.trans (by rw [EP_apply_eq_cpow_smul_rep, leviPart_eq_of_eq_mul _ rfl]; rfl)
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem kH : IsCompactOpenSubgroup₂ (EvenUnitaryIntegralPoints n v) := ⟨isOpen_evenIntegralSubgroup, isCompact_evenIntegralSubgroup⟩
theorem parabolicModulus_unipotent (hn : 1 ≤ n) (b : Skew n (SemilocalCompletion v)) : dP (EvenUnitarySiegelParabolic n v) kH (nP b) = 1 := by
  let c : (SemilocalCompletion v)ˣ := tU (n := n) (fun _ _ => 1) ⟨0, hn⟩
  have hc : ‖c.val‖ < 1 := by
    refine lt_of_le_of_lt (semilocalCompletion_norm_le_iff.2 fun w => le_of_eq ?_) (inv_lt_one_of_one_lt₀ (one_lt_placeResidueCard v))
    rw [norm_evalAt_uniformiserPower, _root_.zpow_neg, zpow_one]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i j, ‖b.1 i j‖ ≤ B :=
    ⟨∑ i, ∑ j, ‖b.1 i j‖, fun i j => (Finset.single_le_sum (f := fun j => ‖b.1 i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖b.1 i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (|B| + 1) by positivity) hc
  let a : LocalSiegelLevi n v := dg fun _ => c ^ N
  have hK : nH (skC a.val b) ∈ EvenUnitaryIntegralPoints n v := evenUnipotent_mem_evenIntegralSubgroup_iff.2 fun i j => by
    have e : (skC a.val b).1 i j = (c ^ N).val * b.1 i j * star (c ^ N).val := by
      simp [a, diagonalGL_val, diagonal_conjTranspose, Matrix.mul_apply, diagonal_apply]
    rw [e]
    have h1 : ‖(c ^ N).val‖ ≤ ‖c.val‖ ^ N := by rw [Units.val_pow_eq_pow_val]; exact norm_pow_le _ _
    have h2 : ‖(c ^ N).val‖ ≤ 1 / (|B| + 1) := h1.trans hN.le
    have h3 : ‖(c ^ N).val‖ ≤ 1 := h2.trans (by rw [div_le_one (by positivity)]; linarith [abs_nonneg B])
    calc ‖(c ^ N).val * b.1 i j * star (c ^ N).val‖ ≤ ‖(c ^ N).val‖ * ‖b.1 i j‖ * ‖star (c ^ N).val‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖(c ^ N).val‖ * ‖b.1 i j‖ * ‖(c ^ N).val‖ := by rw [norm_star]
      _ ≤ (1 / (|B| + 1)) * |B| * 1 := by gcongr; exact (hB i j).trans (le_abs_self B)
      _ ≤ 1 := by rw [mul_one, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have conj : mP a * nP b * (mP a)⁻¹ = nP (skC a.val b) := Subtype.ext (evenLevi_conj_evenUnipotent a b)
  have := dP_K kH (nP (skC a.val b)) hK
  rw [← conj, map_mul, map_mul, map_inv, mul_comm (dP _ _ (mP a)), mul_assoc, mul_inv_cancel₀ (dP_pos kH _).ne',
    mul_one] at this
  exact this
variable {P : Submodule ℂ (FnL n v)} (hr : IsRightInvariantSpace P) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hw : IsRightInvariantSpace 𝒲)
theorem frobeniusReciprocity_bilinear_form (hn : 1 ≤ n) (hs : ∀ W ∈ P, FSmooth W) (hI : ∀ x : LocalEvenUnitary n v, ∃ a b, ∃ k ∈ EvenUnitaryIntegralPoints n v, x = mH a * nH b * k)
    (hσ : Smooth hw.rep) (s : ℝ) (T : Fin 2 → (𝒲 →ₗ[ℂ] UnitaryLift.InducedSectionSpace P s →ₗ[ℂ] ℂ))
    (hT : ∀ j (x : LocalEvenUnitary n v) W W' f f', W'.1 = rt (emb x) W.1 → f'.1 = rt x f.1 → T j W' f' = T j W f) :
    ∃ D : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] E2,
      (∀ a y W, D (hr.rep a y) (hw.rep (mG a) W) =
        (((dP (EvenUnitarySiegelParabolic n v) kH (mP a) : ℝ) : ℂ) * ((abA a : ℂ) ^ ((s : ℂ) + n / 2))⁻¹) • D y W) ∧
      (∀ b y W, D y (hw.rep (emb (nH b)) W) = D y W) ∧
      ((∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y W, l (D y W) = 0) → ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∑ j, c j • T j = 0) := by
  have C := isCompactInduction_EP₂ hr hs hI s
  obtain ⟨ev, e1, e2, -⟩ := C.frob kH
  have inv : ∀ j x W f, T j (hw.rep (emb x) W) ((inducedSectionSpace_rightInvariant P (s : ℂ)).rep x f) = T j W f := fun j x W f => hT j x W _ f _ rfl rfl
  have sm : ∀ j W, IsSmoothFunctional (inducedSectionSpace_rightInvariant P (s : ℂ)).rep (T j W) := fun j W =>
    ((emb_cont.tendsto' 1 1 (map_one _)).eventually (Jac.smooth_iff.1 hσ W)).mono fun x e f => by
      rw [← inv j x W f, e]
  obtain ⟨D, hD⟩ : ∃ D : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] E2, ∀ y W j, D y W j = ev (T j W) y :=
    ⟨LinearMap.mk₂ ℂ (fun y W j => ev (T j W) y)
      (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => by simp)
      (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => by simp), fun _ _ _ => rfl⟩
  have key : ∀ p y W, D (TwistedParabolicRep hr s p y) (hw.rep (emb p.1) W) = ((dP (EvenUnitarySiegelParabolic n v) kH p : ℝ) : ℂ) • D y W :=
    fun p y W => funext fun j => by
      rw [hD, Pi.smul_apply, hD, smul_eq_mul]
      exact e1 (T j W) _ p (sm j W) (fun f => inv j p.1 W f) y
  refine ⟨D, fun a y W => ?_, fun b y W => ?_, fun ⟨l, l0, hl⟩ => ?_⟩
  · have k := key (mP a) y W
    rw [EP_apply_eq_cpow_smul_rep, al_mP_eq_self, map_smul, LinearMap.smul_apply] at k
    have z : ((abA a : ℂ) ^ ((s : ℂ) + n / 2)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (absDet_pos₃ a).ne'))
    exact (inv_smul_smul₀ z _).symm.trans ((congrArg (fun t => ((abA a : ℂ) ^ ((s : ℂ) + n / 2))⁻¹ • t) k).trans
      (by rw [smul_smul, mul_comm]))
  · have k := key (nP b) y W
    rw [EP_apply_eq_cpow_smul_rep, al_nP_eq_one, parabolicModulus_unipotent hn] at k
    have k2 : D y (hw.rep (emb (nP b).1) W) = D y W := by simpa [abA] using k
    exact k2
  · have le : ∀ x : E2, l x = ∑ j, l (Pi.single j 1) * x j := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine ⟨fun j => l (Pi.single j 1), fun e => l0 (LinearMap.ext fun x => by
        rw [le x]; exact Finset.sum_eq_zero fun j _ => by rw [show l _ = 0 from congrFun e j, zero_mul]),
      LinearMap.ext fun W => e2 _ ?_ fun g => LinearMap.ext fun y => ?_⟩
    · filter_upwards [sm 0 W, sm 1 W] with g a b f
      have a' := a f
      have b' := b f
      simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at *
      exact congrArg₂ (· + ·) (congrArg _ a') (congrArg _ b')
    · have tr : ∀ j, T j W ∘ₗ (inducedSectionSpace_rightInvariant P (s : ℂ)).rep g = T j (hw.rep (emb g⁻¹) W) := fun j =>
        LinearMap.ext fun f => (inv j g⁻¹ W _).symm.trans (congrArg (T j (hw.rep (emb g⁻¹) W)) (by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl))
      have l2 := le (D y (hw.rep (emb g⁻¹) W))
      rw [Fin.sum_univ_two, hD, hD] at l2
      simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.add_comp, LinearMap.smul_comp,
        tr, map_add, map_smul, LinearMap.zero_apply, smul_eq_mul]
      rw [← l2]; exact hl y _
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable (n v) in
def UnipotentRadicalEmbedded : Subgroup (LocalOddUnitary n v) := (SiegelUnipotentRadical n (SemilocalCompletion v)).map emb
theorem mem_unipotentRadicalEmbedded {g : LocalOddUnitary n v} : g ∈ UnipotentRadicalEmbedded n v ↔ ∃ b, g = emb (nH b) := by
  simp only [UnipotentRadicalEmbedded, Subgroup.mem_map, mem_siegelUnipotentRadical_iff]
  exact ⟨fun ⟨x, ⟨b, e⟩, e'⟩ => ⟨b, e' ▸ e ▸ rfl⟩, fun ⟨b, e⟩ => ⟨nH b, ⟨b, rfl⟩, e.symm⟩⟩
def leviEmbeddingHom : LocalSiegelLevi n v →* LocalOddUnitary n v := emb.comp mH
theorem leviEmbeddingHom_apply (a : LocalSiegelLevi n v) : leviEmbeddingHom a = mG a := rfl
theorem mG_conj_mem_unipotentRadicalEmbedded (a : LocalSiegelLevi n v) : ∀ u ∈ UnipotentRadicalEmbedded n v, mG a * u * (mG a)⁻¹ ∈ UnipotentRadicalEmbedded n v := fun u hu => by
  obtain ⟨b, rfl⟩ := mem_unipotentRadicalEmbedded.1 hu
  exact mem_unipotentRadicalEmbedded.2 ⟨skC a.val b, by rw [mG, ← map_inv, ← map_mul, ← map_mul, evenLevi_conj_evenUnipotent]⟩
theorem uX_conj_mem_unipotentRadicalEmbedded (x : Fin n → SemilocalCompletion v) : ∀ u ∈ UnipotentRadicalEmbedded n v, uX x * u * (uX x)⁻¹ ∈ UnipotentRadicalEmbedded n v := fun u hu => by
  obtain ⟨b, rfl⟩ := mem_unipotentRadicalEmbedded.1 hu
  rw [← emb_siegelUnipotent_comm_radicalSection, mul_inv_cancel_right]; exact hu
def vw (w : Ov v) (u : Fin n → Fv E w.1) : Fin n → SemilocalCompletion v := fun i => mkA (Pi.single (M := fun w : Ov v => Fv E w.1) w (u i))
theorem eval_placeVector (w w' : Ov v) (u : Fin n → Fv E w.1) (i) :
    evO w' (vw w u i) = Pi.single (M := fun w : Ov v => Fv E w.1) w (u i) w' := rfl
theorem vw_map_add (w : Ov v) (u u' : Fin n → Fv E w.1) : vw w (u + u') = vw w u + vw w u' :=
  funext fun i => localAlgebra_ext fun w' => by simp only [eval_placeVector, Pi.add_apply, map_add, Pi.single_add]
theorem vw_map_zero (w : Ov v) : vw w (0 : Fin n → Fv E w.1) = 0 :=
  funext fun i => localAlgebra_ext fun w' => by simp [eval_placeVector]
theorem continuous_vw (w : Ov v) : Continuous (vw (n := n) w) := continuous_pi fun i => continuous_semilocalCompletion_of_eval fun w' => by
  simp only [eval_placeVector]
  by_cases e : w' = w
  · subst e; simp only [Pi.single_eq_same]; exact continuous_apply i
  · simp only [Pi.single_eq_of_ne e]; exact continuous_const
theorem iw_mulVec_vw (w : Ov v) (g : GL (Fin n) (Fv E w.1)) (u : Fin n → Fv E w.1) :
    (factorGLEmbedding w g).val *ᵥ vw w u = vw w (g.val *ᵥ u) := funext fun i => localAlgebra_ext fun w' => by
  rw [eval_placeVector, mulVec, dotProduct, map_sum]
  simp only [map_mul, eval_placeVector, ← placeComponent_val_apply]
  by_cases e : w' = w
  · subst e; simp [gw_iw_same, mulVec, dotProduct]
  · simp [Pi.single_eq_of_ne e, gw_iw_of_ne e]
def xw (w : Ov v) (u : Fin n → Fv E w.1) : LocalOddUnitary n v := uX (star (vw w u))
theorem mG_iw_mul_xw (w : Ov v) (g : GL (Fin n) (Fv E w.1)) (u : Fin n → Fv E w.1) :
    mG (factorGLEmbedding w g) * xw w u = xw w (g.val *ᵥ u) * mG (factorGLEmbedding w g) := by
  rw [xw, oddLevi_mul_vectorUnipotent, xw, ← iw_mulVec_vw, star_mulVec]
theorem continuous_placeUnipotent (w : Ov v) : Continuous (xw (n := n) w) := continuous_radicalSection.comp (continuous_star.comp (continuous_vw w))
variable {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hw : IsRightInvariantSpace 𝒲)
abbrev UnipotentCoinvariantKernel₂ := cv hw.rep (UnipotentRadicalEmbedded n v)
theorem rep_mem_NW_of_normalizes {g : LocalOddUnitary n v} (h : ∀ u ∈ UnipotentRadicalEmbedded n v, g * u * g⁻¹ ∈ UnipotentRadicalEmbedded n v) : ∀ x ∈ UnipotentCoinvariantKernel₂ hw, hw.rep g x ∈ UnipotentCoinvariantKernel₂ hw :=
  fun _ hx => action_mem_coinvariantsKer_of_conj h hx
def ρQ (w : Ov v) : Representation ℂ (GL (Fin n) (Fv E w.1)) (𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) where
  toFun g := (UnipotentCoinvariantKernel₂ hw).mapQ (UnipotentCoinvariantKernel₂ hw) (hw.rep (mG (factorGLEmbedding w g))) fun x hx => rep_mem_NW_of_normalizes hw (mG_conj_mem_unipotentRadicalEmbedded _) x hx
  map_one' := LinearMap.ext fun q => by
    obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.mapQ_apply, map_one, oddLevi_one, Module.End.one_apply]
  map_mul' a b := LinearMap.ext fun q => by
    obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.mapQ_apply, Module.End.mul_apply, map_mul, oddLevi_mul, pi_mul]
theorem ρQ_mk (w : Ov v) (g) (W : 𝒲) : ρQ hw w g (Submodule.Quotient.mk W) = Submodule.Quotient.mk (hw.rep (mG (factorGLEmbedding w g)) W) :=
  rfl
theorem ρQ_smooth (hs : Smooth hw.rep) (w : Ov v) : Smooth (ρQ (n := n) hw w) := Jac.smooth_iff.2 fun q => by
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hc : Continuous fun g : GL (Fin n) (Fv E w.1) => mG (factorGLEmbedding w g) := continuous_oddLevi.comp (continuous_placeInclusion₂ w)
  exact ((hc.tendsto' 1 1 (by simp [oddLevi_one])).eventually (Jac.smooth_iff.1 hs W)).mono fun g e => by
    rw [ρQ_mk, e]
def QuotientUnipotentAction (w : Ov v) (u : Fin n → Fv E w.1) : Module.End ℂ (𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) :=
  (UnipotentCoinvariantKernel₂ hw).mapQ (UnipotentCoinvariantKernel₂ hw) (hw.rep (xw w u)) fun x hx => rep_mem_NW_of_normalizes hw (uX_conj_mem_unipotentRadicalEmbedded _) x hx
theorem XQ_quotient_mk (w : Ov v) (u) (W : 𝒲) : QuotientUnipotentAction hw w u (Submodule.Quotient.mk W) = Submodule.Quotient.mk (hw.rep (xw w u) W) :=
  rfl
theorem mk_unipotentRadicalEmbedded {g : LocalOddUnitary n v} (hg : g ∈ UnipotentRadicalEmbedded n v) (W : 𝒲) :
    (Submodule.Quotient.mk (hw.rep g W) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) = Submodule.Quotient.mk W :=
  (Submodule.Quotient.eq _).2 (action_sub_mem_coinvariantsKer hg W)
theorem XA_XQ_of_smooth (hs : Smooth hw.rep) (w : Ov v) : IsAdditiveLocallyConstantAction (QuotientUnipotentAction (n := n) hw w) where
  lc q := by
    obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [XQ_quotient_mk]
    exact (((orb_lc hs W).comp_continuous (continuous_placeUnipotent w))).comp _
  a u u' := LinearMap.ext fun q => by
    obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, e⟩ := radicalSection_mul (star (vw w u)) (star (vw w u'))
    have e2 : xw w u * xw w u' = xw w (u + u') * emb (nH c) := by rw [xw, xw, e, xw, vw_map_add, star_add]
    rw [Module.End.mul_apply, XQ_quotient_mk, XQ_quotient_mk, XQ_quotient_mk, ← pi_mul, e2, pi_mul]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [← map_sub, ← neg_sub, map_neg]
    exact neg_mem (rep_mem_NW_of_normalizes hw (uX_conj_mem_unipotentRadicalEmbedded _) _ (action_sub_mem_coinvariantsKer (mem_unipotentRadicalEmbedded.2 ⟨c, rfl⟩) W))
  x0 := LinearMap.ext fun q => by
    obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [XQ_quotient_mk, xw, vw_map_zero, star_zero, radicalSection_zero, map_one]; rfl
theorem rhoQ_mul_XQ (w : Ov v) (g : GL (Fin n) (Fv E w.1)) (u : Fin n → Fv E w.1) :
    ρQ hw w g * QuotientUnipotentAction hw w u = QuotientUnipotentAction hw w (g.val *ᵥ u) * ρQ hw w g := LinearMap.ext fun q => by
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Module.End.mul_apply, Module.End.mul_apply, XQ_quotient_mk, ρQ_mk, ρQ_mk, XQ_quotient_mk, ← pi_mul, ← pi_mul, mG_iw_mul_xw]
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem mG_mem_radA {μ : LocalCocharacter n v} {a : LocalSiegelLevi n v} (h : a ∈ semilocalUnipotentRadical μ) : (mG a).1 ∈ semilocalUnipotentRadical (fun w => wtM μ w) :=
  mem_semilocalUnipotentRadical.2 fun u => mem_unipotentRadicalGL.2 fun p q l => by
    have ha := mem_unipotentRadicalGL.1 (mem_semilocalUnipotentRadical.1 h u)
    have hb := mem_unipotentRadicalGL.1 (mem_semilocalUnipotentRadical.1 (inv_mem h) (cO u))
    rw [placeComponent_val_apply]
    show evO u (mat (mG a) p q) = _
    rw [mat_oddLevi]
    rcases p with (i | i) | i <;> rcases q with (k | k) | k <;> simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Pi.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, map_zero, one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false] at l ⊢
    · have := ha i k l; rw [placeComponent_val_apply, one_apply] at this; exact this
    · have := hb k i (by omega)
      rw [placeComponent_val_apply, one_apply] at this
      rw [conjTranspose_apply, semilocalEval_star, this]
      split_ifs with e1 e2 e2
      · exact RingHom.map_one _
      · exact absurd e1.symm e2
      · exact absurd e2.symm e1
      · exact RingHom.map_zero _
    · simp
theorem fundamentalCoweightAt_nonneg (w u : Ov v) (j : ℕ) (i : Fin n) : 0 ≤ omV' (n := n) w j u i := by
  unfold omV'; split_ifs
  · unfold om; split_ifs <;> simp
  · simp
theorem fundamentalCoweightAt_le_one (w u : Ov v) (j : ℕ) (i : Fin n) : omV' (n := n) w j u i ≤ 1 := by
  unfold omV'; split_ifs
  · unfold om; split_ifs <;> simp
  · simp
theorem rad_dec_G {w : Ov v} {j : ℕ} {g : LocalOddUnitary n v} (h : g.1 ∈ semilocalUnipotentRadical (fun u => wtM (omV' (n := n) w j) u)) :
    ∃ (a' : GL (Fin n) (Fv E w.1)) (u : Fin n → Fv E w.1) (b : Skew n (SemilocalCompletion v)), a' ∈ unipotentRadicalGL (om n j) (Fv E w.1) ∧
      (∀ i : Fin n, j ≤ (i : ℕ) → u i = 0) ∧ g = mG (factorGLEmbedding w a') * xw w u * emb (nH b) := by
  have R : ∀ u p q, wtM (omV' (n := n) w j) u p ≤ wtM (omV' w j) u q →
      evO u (mat g p q) = evO u ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) p q) :=
    fun u p q l => by
      have := mem_unipotentRadicalGL.1 (mem_semilocalUnipotentRadical.1 h u) p q l
      rw [placeComponent_val_apply] at this; rw [this, one_apply, one_apply]; split_ifs <;> simp
  have Z : ∀ p q, p ≠ q → (∀ u, wtM (omV' (n := n) w j) u p ≤ wtM (omV' w j) u q) → mat g p q = 0 := fun p q ne l =>
    localAlgebra_ext fun u => by rw [R u p q (l u), one_apply_ne ne]
  obtain ⟨a, ε, y, b, hb, ha, he, e⟩ := exists_oddParabolic_levi_decomposition (g := g)
    (fun i k => Z _ _ (by simp) fun u => by
      simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
      linarith [fundamentalCoweightAt_nonneg w (cO u) j i, fundamentalCoweightAt_nonneg w u j k])
    (fun k => Z _ _ (by simp) fun u => by simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]; exact fundamentalCoweightAt_nonneg w u j k)
    (fun i => Z _ _ (by simp) fun u => by
      simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply]; linarith [fundamentalCoweightAt_nonneg w (cO u) j i])
  have e1 : ε = 1 := Subtype.ext (by rw [he]; exact localAlgebra_ext fun u => by rw [R u _ _ le_rfl]; simp)
  subst e1
  rw [anisotropicUnitary_one, mul_one] at e
  have har : a ∈ semilocalUnipotentRadical (omV' (n := n) w j) := mem_semilocalUnipotentRadical.2 fun u => mem_unipotentRadicalGL.2 fun i k l => by
    rw [placeComponent_val_apply, ha]
    show evO u (mat g (.inl (.inl i)) (.inl (.inl k))) = _
    rw [R u _ _ (by simpa [wtM, wG] using l), one_apply, one_apply]
    simp only [Sum.inl.injEq]
    split_ifs <;> simp
  obtain ⟨hr, ea⟩ := eq_placeInclusion_of_mem_radical har
  have hU : (uG y b hb).1 ∈ semilocalUnipotentRadical (fun u => wtM (omV' (n := n) w j) u) := by
    have : (uG y b hb).1 = ((mG a).1)⁻¹ * g.1 := by rw [e]; simp
    rw [this]; exact mul_mem (inv_mem (mG_mem_radA har)) h
  have Y : ∀ (u : Ov v) (i : Fin n), ¬ (u = w ∧ (i : ℕ) < j) → evO u (star y i) = 0 := fun u i hn => by
    have := mem_unipotentRadicalGL.1 (mem_semilocalUnipotentRadical.1 hU u) (.inl (.inl i)) (.inr ()) (by
      have h0 : omV' (n := n) w j u i = 0 := by
        unfold omV'; split_ifs with e0
        · subst e0; unfold om; rw [if_neg (fun h => hn ⟨rfl, h⟩)]
        · rfl
      simp only [wtM, wG, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, h0, le_refl])
    rw [placeComponent_val_apply] at this
    have e3 : (uG y b hb).1.val (.inl (.inl i)) (.inr ()) = -star y i := by
      show mat (uG y b hb) _ _ = _; rw [mat_oddUnipotent]; simp
    rw [e3, one_apply_ne (by simp), map_neg, neg_eq_zero] at this
    exact this
  let uv : Fin n → Fv E w.1 := fun i => evO w (star y i)
  have hy : star y = vw w uv := funext fun i => localAlgebra_ext fun u => by
    rw [eval_placeVector]
    by_cases eu : u = w
    · subst eu; simp [uv]
    · rw [Pi.single_eq_of_ne eu]; exact Y u i fun h => eu h.1
  obtain ⟨c, -, ec⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul y b hb
  refine ⟨gw w a, uv, c, hr, fun i hi => Y w i fun h => by omega, ?_⟩
  rw [e, ec, ← ea, ← mul_assoc, xw, ← hy, star_star]
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem locallyFiniteHom_at_place {P : Submodule ℂ (FnL n v)} (hr : IsRightInvariantSpace P) (hPa : Admis hr.rep) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
    (hw : IsRightInvariantSpace 𝒲) (hWa : Admis hw.rep) (w : Ov v) (j : ℕ) :
    LFh (hr.rep.comp (factorGLEmbedding w)) (ρQ hw w) (QuotientUnipotentAction hw w) j := by
  have L1 := locallyFinite_of_iwahoriFactorisationBasis (iwahoriFactorisationBasis_levi (omV' (n := n) w j)) hPa
  have L2 := locallyFinite_of_iwahoriFactorisationBasis (iwahoriFactorisationBasis_oddUnitary (omV' (n := n) w j)) hWa
  rw [tA_omV_eq] at L1 L2
  obtain ⟨S, cS, H⟩ := pairing_bilinear_eq_zero_of_LF L1 L2
  refine ⟨S, cS, fun a ha B h1 h2 h3 h4 y q => ?_⟩
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let B' : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] ℂ := B.compl₂ (UnipotentCoinvariantKernel₂ hw).mkQ
  refine H a ha B' (fun x hx y' => ?_) (fun x hx y => ?_) (fun y y' => ?_) y W
  · refine (coinvariantsKer_le₂ (S := LinearMap.ker (B'.flip y')) (fun g hg ξ => ?_) hx : x ∈ LinearMap.ker (B'.flip y'))
    obtain ⟨hr', ea⟩ := eq_placeInclusion_of_mem_radical hg
    have := h1 _ hr' ξ (Submodule.Quotient.mk y')
    rw [MonoidHom.comp_apply, ← ea] at this
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact this
  · refine (coinvariantsKer_le₂ (S := LinearMap.ker (B' y)) (fun g hg W => ?_) hx : x ∈ LinearMap.ker (B' y))
    obtain ⟨a', u, b, ha', hu, rfl⟩ := rad_dec_G (w := w) (j := j) hg
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    show B y (Submodule.Quotient.mk (hw.rep (mG (factorGLEmbedding w a') * xw w u * emb (nH b)) W)) = B y (Submodule.Quotient.mk W)
    have e1 : ρQ hw w a' (QuotientUnipotentAction hw w u (Submodule.Quotient.mk (hw.rep (emb (nH b)) W))) =
        (Submodule.Quotient.mk (hw.rep (mG (factorGLEmbedding w a') * xw w u * emb (nH b)) W) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) := by
      rw [XQ_quotient_mk, ρQ_mk, pi_mul, pi_mul]
    rw [← e1, mk_unipotentRadicalEmbedded hw (mem_unipotentRadicalEmbedded.2 ⟨b, rfl⟩) W]
    exact (h2 a' ha' y _).trans (h3 u hu y _)
  · exact h4 y (Submodule.Quotient.mk y')
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem iw_mem_KA (w : Ov v) {k : GL (Fin n) (Fv E w.1)} (hk : k ∈ IntegralGLSubgroup w.1 (Fin n)) : factorGLEmbedding w k ∈ SemilocalIntegralGL (Fin n) v :=
  mem_semilocalIntegralGL_iff.2 fun u => by
    by_cases e : u = w
    · subst e; rw [gw_iw_same]; exact hk
    · rw [gw_iw_of_ne e]; exact one_mem _
theorem absDet_placeInclusion (w : Ov v) (g : GL (Fin n) (Fv E w.1)) : abA (factorGLEmbedding w g) = ‖g.val.det‖ := by
  rw [absDet_eq_prod_norm_det, Finset.prod_eq_single w (fun u _ e => by rw [gw_iw_of_ne e]; simp) (by simp), gw_iw_same]
def leviToParabolicHom : LocalSiegelLevi n v →* EvenUnitarySiegelParabolic n v := MonoidHom.codRestrict mH (EvenUnitarySiegelParabolic n v) fun a => ⟨a, 0, by simp⟩
theorem leviToParabolicHom_apply (a : LocalSiegelLevi n v) : leviToParabolicHom a = mP a := rfl
theorem exists_parabolicModulus_eq_character_det (hn : 1 ≤ n) (w : Ov v) : ∃ θ : (Fv E w.1)ˣ →* ℝ, (∀ t, 0 < θ t) ∧ (∀ t, ‖t.val‖ = 1 → θ t = 1) ∧
    ∀ g, dP (EvenUnitarySiegelParabolic n v) kH (mP (factorGLEmbedding w g)) = θ (GeneralLinearGroup.det g) := by
  let δ : GL (Fin n) (Fv E w.1) →* ℝ := (dP (EvenUnitarySiegelParabolic n v) kH).comp (leviToParabolicHom.comp (factorGLEmbedding w))
  have h : ∀ g, ‖g.val.det‖ = 1 → δ g = 1 := fun g e => congrArg Units.val (char_K δ.toHomUnits
    (fun k hk => Units.ext (dP_K kH _ (show mH (factorGLEmbedding w k) ∈ EvenUnitaryIntegralPoints n v from evenLevi_mem_evenIntegralSubgroup_iff.2 (iw_mem_KA w hk)))) e)
  let d : (Fv E w.1)ˣ →* GL (Fin n) (Fv E w.1) :=
    MonoidHom.mk' (fun t => dg (Pi.mulSingle ⟨0, hn⟩ t)) fun a b => by rw [Pi.mulSingle_mul, diagonalGL_mul₂]
  have dd : ∀ t, (d t).val.det = t := fun t => by
    show (dg _).val.det = _
    rw [det_diagonalGL₂, Finset.prod_eq_single ⟨0, hn⟩ (fun b _ e => by simp [e]) (by simp)]; simp
  refine ⟨δ.comp d, fun t => dP_pos kH _, fun t e => h _ (by rw [dd, e]), fun a => ?_⟩
  show δ a = δ _
  conv_lhs => rw [← inv_mul_cancel_right a (d (GeneralLinearGroup.det a))]
  rw [map_mul, h (a * _), one_mul]
  rw [← map_inv, Units.val_mul, det_mul, dd]; simp [a.det_ne_zero]
def thS {w' : Ov v} (θ : (Fv E w'.1)ˣ →* ℝ) (s : ℝ) : (Fv E w'.1)ˣ →* ℂ where
  toFun t := (θ t : ℂ) * (((‖t.val‖ : ℝ) : ℂ) ^ ((s : ℂ) + n / 2))⁻¹
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_inv]; ring
variable {w : Ov v}
theorem shiftedCharacter_apply (θ : (Fv E w.1)ˣ →* ℝ) (s : ℝ) (t : (Fv E w.1)ˣ) :
    thS (n := n) θ s t = (θ t : ℂ) * (((‖t.val‖ : ℝ) : ℂ) ^ ((s : ℂ) + n / 2))⁻¹ := rfl
theorem shiftedCharacter_unramified {θ : (Fv E w.1)ˣ →* ℝ} (h1 : ∀ t, ‖t.val‖ = 1 → θ t = 1) (s : ℝ) (t : (Fv E w.1)ˣ)
    (ht : ‖t.val‖ = 1) : thS (n := n) θ s t = 1 := by
  simp [thS, h1 t ht, ht]
theorem shiftedCharacter_eval (θ : (Fv E w.1)ˣ →* ℝ) (s : ℝ) : thS (n := n) θ s (unif w.1) =
    ((θ (unif w.1) * ((qv w.1)⁻¹ ^ (s + n / 2))⁻¹ : ℝ) : ℂ) := by
  simp only [thS, MonoidHom.coe_mk, OneHom.coe_mk, norm_unif]
  rw [show ((s : ℂ) + n / 2) = ((s + n / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (inv_nonneg.2 (residueCard_pos₃ _).le)]
  push_cast; ring
theorem shiftedCharacter_injective {θ : (Fv E w.1)ˣ →* ℝ} (h0 : ∀ t, 0 < θ t) :
    Function.Injective fun s : ℝ => thS (n := n) θ s (unif w.1) := fun s s' e => by
  simp only [shiftedCharacter_eval] at e
  have e2 := inv_injective (mul_left_cancel₀ (h0 _).ne' (Complex.ofReal_injective e))
  rw [Real.rpow_right_inj (inv_pos.2 (residueCard_pos₃ _)) (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ _)).ne] at e2
  linarith
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem iw_mulVec_vw_of_ne {w w' : Ov v} (h : w' ≠ w) (g : GL (Fin n) (Fv E w'.1)) (u : Fin n → Fv E w.1) :
    (factorGLEmbedding w' g).val *ᵥ vw w u = vw w u := funext fun i => localAlgebra_ext fun t => by
  rw [mulVec, dotProduct, map_sum]
  simp only [map_mul, ← placeComponent_val_apply, eval_placeVector]
  by_cases e : t = w'
  · subst e; simp [Pi.single_eq_of_ne h]
  · rw [gw_iw_of_ne e]; simp [one_apply]
variable {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hw : IsRightInvariantSpace 𝒲)
theorem mk_rep_unipotent_add (a b : Fin n → SemilocalCompletion v) (W : 𝒲) : (Submodule.Quotient.mk (hw.rep (uX (a + b)) W) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) =
    Submodule.Quotient.mk (hw.rep (uX a) (hw.rep (uX b) W)) := by
  obtain ⟨c, e⟩ := radicalSection_mul a b
  rw [← pi_mul, e, pi_mul]
  refine (Submodule.Quotient.eq _).2 ?_
  rw [← map_sub]
  exact rep_mem_NW_of_normalizes hw (uX_conj_mem_unipotentRadicalEmbedded _) _ (by
    have := action_sub_mem_coinvariantsKer (π := hw.rep) (mem_unipotentRadicalEmbedded.2 ⟨c, rfl⟩) W
    rw [← neg_sub, neg_mem_iff]; exact this)
theorem XQ_mul_comm (w w' : Ov v) (u : Fin n → Fv E w.1) (u' : Fin n → Fv E w'.1) :
    QuotientUnipotentAction hw w u * QuotientUnipotentAction hw w' u' = QuotientUnipotentAction hw w' u' * QuotientUnipotentAction hw w u := LinearMap.ext fun q => by
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Module.End.mul_apply, Module.End.mul_apply, XQ_quotient_mk, XQ_quotient_mk, XQ_quotient_mk, XQ_quotient_mk, xw, xw, ← mk_rep_unipotent_add, ← mk_rep_unipotent_add,
    add_comm]
theorem quotientRep_comm_quotientUnipotentAction {w w' : Ov v} (h : w' ≠ w) (g : GL (Fin n) (Fv E w'.1)) (u : Fin n → Fv E w.1) :
    ρQ hw w' g * QuotientUnipotentAction hw w u = QuotientUnipotentAction hw w u * ρQ hw w' g := LinearMap.ext fun q => by
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Module.End.mul_apply, Module.End.mul_apply, XQ_quotient_mk, ρQ_mk, ρQ_mk, XQ_quotient_mk, ← pi_mul, ← pi_mul, xw, oddLevi_mul_vectorUnipotent,
    ← star_mulVec, iw_mulVec_vw_of_ne h]
theorem ρQ_comm {w w' : Ov v} (h : w' ≠ w) (g : GL (Fin n) (Fv E w'.1)) (g' : GL (Fin n) (Fv E w.1)) :
    ρQ hw w' g * ρQ hw w g' = ρQ hw w g' * ρQ hw w' g := LinearMap.ext fun q => by
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have e : mG (factorGLEmbedding w' g) * mG (factorGLEmbedding w g') = mG (factorGLEmbedding w g') * mG (factorGLEmbedding w' g) := by
    rw [← oddLevi_mul, ← oddLevi_mul, (placeInclusion_comm_of_ne h g' g).symm]
  have h1 : (ρQ hw w' g * ρQ hw w g') (Submodule.Quotient.mk W) =
      Submodule.Quotient.mk (hw.rep (mG (factorGLEmbedding w' g) * mG (factorGLEmbedding w g')) W) := by
    rw [Module.End.mul_apply, ρQ_mk, ρQ_mk, pi_mul]
  have h2 : (ρQ hw w g' * ρQ hw w' g) (Submodule.Quotient.mk W) =
      Submodule.Quotient.mk (hw.rep (mG (factorGLEmbedding w g') * mG (factorGLEmbedding w' g)) W) := by
    rw [Module.End.mul_apply, ρQ_mk, ρQ_mk, pi_mul]
  rw [h1, h2, e]
theorem factorQ {P : Submodule ℂ (FnL n v)} (D : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] E2)
    (h : ∀ b y W, D y (hw.rep (emb (nH b)) W) = D y W) :
    ∃ D' : P →ₗ[ℂ] (𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) →ₗ[ℂ] E2, ∀ y W, D' y (Submodule.Quotient.mk W) = D y W := by
  have le : UnipotentCoinvariantKernel₂ hw ≤ LinearMap.ker D.flip := coinvariantsKer_le₂ fun g hg W => by
    obtain ⟨b, rfl⟩ := mem_unipotentRadicalEmbedded.1 hg
    exact LinearMap.mem_ker.2 (LinearMap.ext fun y => by simp [h])
  exact ⟨((UnipotentCoinvariantKernel₂ hw).liftQ D.flip le).flip, fun y W => rfl⟩
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem eval_superdiagonalSum₂ (w : Ov v) (u : LocalSiegelLevi n v) : evO w (supA u.val) = supA (gw w u).val := by
  simp only [supA, map_sum, apply_ite (evO w), map_zero, placeComponent_val_apply]
theorem eval_lastBasisVector (w : Ov v) (i : Fin n) : evO w (eA n (SemilocalCompletion v) i) = eA n (Fv E w.1) i := by
  unfold eA; split_ifs <;> simp
theorem eval_lastBasisVector_dotProduct (w : Ov v) (z : Fin n → SemilocalCompletion v) :
    evO w (eA n (SemilocalCompletion v) ⬝ᵥ z) = (fun i => evO w (z i)) ⬝ᵥ eA n (Fv E w.1) := by
  simp only [dotProduct, map_sum, map_mul, eval_lastBasisVector, mul_comm]
theorem split_GL (hs : Split v) (w : Ov v) (u : LocalSiegelLevi n v) : u = factorGLEmbedding w (gw w u) * factorGLEmbedding (cO w) (gw (cO w) u) :=
  semilocalGL_ext fun t => by
    have ne : cO w ≠ w := (split_iff' w).1 hs
    rcases placeOver_eq_or_eq_conj w t with rfl | rfl
    · rw [map_mul, gw_iw_same, gw_iw_of_ne ne.symm, mul_one]
    · rw [map_mul, gw_iw_of_ne ne, gw_iw_same, one_mul]
theorem eq_placeInclusion_of_not_split (hs : ¬ Split v) (w : Ov v) (u : LocalSiegelLevi n v) : u = factorGLEmbedding w (gw w u) :=
  semilocalGL_ext fun t => by obtain rfl := placeOver_eq_of_not_split hs w t; rw [gw_iw_same]
theorem split_vec (hs : Split v) (w : Ov v) (z : Fin n → SemilocalCompletion v) :
    z = vw w (fun i => evO w (z i)) + vw (cO w) (fun i => evO (cO w) (z i)) := funext fun i => localAlgebra_ext fun t => by
  have ne : cO w ≠ w := (split_iff' w).1 hs
  rw [Pi.add_apply, map_add, eval_placeVector, eval_placeVector]
  rcases placeOver_eq_or_eq_conj w t with rfl | rfl
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne ne.symm, add_zero]
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne ne, zero_add]
theorem eq_placeVector_of_not_split (hs : ¬ Split v) (w : Ov v) (z : Fin n → SemilocalCompletion v) : z = vw w (fun i => evO w (z i)) :=
  funext fun i => localAlgebra_ext fun t => by obtain rfl := placeOver_eq_of_not_split hs w t; rw [eval_placeVector, Pi.single_eq_same]
theorem semilocalCharacter_apply (ψ : Psi v) (x : SemilocalCompletion v) : semilocalAddChar₂ ψ x = ∏ w, (ψ w (evO w x) : ℂ) := rfl
variable {ψ : Psi v} {P : Submodule ℂ (FnL n v)} (hr : IsRightInvariantSpace P) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hw : IsRightInvariantSpace 𝒲)
  (B : P →ₗ[ℂ] (𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) →ₗ[ℂ] E2)
theorem glue_i (h1 : ∀ w (u : GL (Fin n) (Fv E w.1)), UniT u → ∀ y q,
      B (hr.rep (factorGLEmbedding w u) y) q = (ψ w (supA u.val) : ℂ) • B y q)
    (u : LocalSiegelLevi n v) (hu : UniT u) (y q) : B (hr.rep u y) q = semilocalAddChar₂ ψ (supA u.val) • B y q := by
  by_cases hs : Split v
  · conv_lhs => rw [split_GL hs (chosenPlaceAbove₂ v) u, pi_mul]
    rw [h1 _ _ (unitriangular_iff_components.1 hu _), h1 _ _ (unitriangular_iff_components.1 hu _), smul_smul, semilocalCharacter_apply, prod_placesOver_of_split hs (chosenPlaceAbove₂ v),
      eval_superdiagonalSum₂, eval_superdiagonalSum₂]
  · conv_lhs => rw [eq_placeInclusion_of_not_split hs (chosenPlaceAbove₂ v) u]
    rw [h1 _ _ (unitriangular_iff_components.1 hu _), semilocalChar_of_not_split ψ hs (chosenPlaceAbove₂ v), eval_superdiagonalSum₂]
theorem circ_inv {w : Ov v} (χ : AddChar (Fv E w.1) Circle) (x) : (((χ⁻¹ x : Circle)) : ℂ) = (χ x : ℂ)⁻¹ := by
  rw [AddChar.inv_apply', Circle.coe_inv]
theorem mk_rep_levi_of_split (hs : Split v) (w : Ov v) (u : LocalSiegelLevi n v) (Z : 𝒲) : (Submodule.Quotient.mk (hw.rep (mG u) Z) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) =
    ρQ hw w (gw w u) (ρQ hw (cO w) (gw (cO w) u) (Submodule.Quotient.mk Z)) := by
  rw [ρQ_mk, ρQ_mk, ← pi_mul, ← oddLevi_mul, ← split_GL hs w u]
theorem mk_rep_levi_of_not_split (hs : ¬ Split v) (w : Ov v) (u : LocalSiegelLevi n v) (Z : 𝒲) : (Submodule.Quotient.mk (hw.rep (mG u) Z) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) =
    ρQ hw w (gw w u) (Submodule.Quotient.mk Z) := by
  rw [ρQ_mk, ← eq_placeInclusion_of_not_split hs w u]
theorem mk_rep_unipotent_of_split (hs : Split v) (w : Ov v) (z : Fin n → SemilocalCompletion v) (W : 𝒲) :
    (Submodule.Quotient.mk (hw.rep (uX z) W) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) = QuotientUnipotentAction hw w (fun i => evO w (star z i))
      (QuotientUnipotentAction hw (cO w) (fun i => evO (cO w) (star z i)) (Submodule.Quotient.mk W)) := by
  have hz : z = star (vw w fun i => evO w (star z i)) + star (vw (cO w) fun i => evO (cO w) (star z i)) := by
    rw [← star_add, ← split_vec hs w, star_star]
  rw [XQ_quotient_mk, XQ_quotient_mk, xw, xw, ← mk_rep_unipotent_add, ← hz]
theorem mk_rep_unipotent_of_not_split (hs : ¬ Split v) (w : Ov v) (z : Fin n → SemilocalCompletion v) (W : 𝒲) :
    (Submodule.Quotient.mk (hw.rep (uX z) W) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) = QuotientUnipotentAction hw w (fun i => evO w (star z i)) (Submodule.Quotient.mk W) := by
  rw [XQ_quotient_mk, xw, ← eq_placeVector_of_not_split hs w, star_star]
theorem mk_e (u : LocalSiegelLevi n v) (z : Fin n → SemilocalCompletion v) (c : Skew n (SemilocalCompletion v)) (W : 𝒲) :
    (Submodule.Quotient.mk (hw.rep (mG u) (hw.rep (uX z) (hw.rep (emb (nH c)) W))) : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) =
      Submodule.Quotient.mk (hw.rep (mG u) (hw.rep (uX z) W)) := by
  refine (Submodule.Quotient.eq _).2 ?_
  rw [← map_sub, ← map_sub]
  exact rep_mem_NW_of_normalizes hw (mG_conj_mem_unipotentRadicalEmbedded u) _ (rep_mem_NW_of_normalizes hw (uX_conj_mem_unipotentRadicalEmbedded z) _ (action_sub_mem_coinvariantsKer (mem_unipotentRadicalEmbedded.2 ⟨c, rfl⟩) W))
theorem semilocalCharacter_dotProduct (ψ : Psi v) (z : Fin n → SemilocalCompletion v) :
    semilocalAddChar₂ ψ (eA n (SemilocalCompletion v) ⬝ᵥ z) = ∏ w, (ψ w ((fun i => evO w (z i)) ⬝ᵥ eA n (Fv E w.1)) : ℂ) := by
  rw [semilocalCharacter_apply]; simp only [eval_lastBasisVector_dotProduct]
theorem bilinear_equivariant_borelRadical
    (h2 : ∀ w (u : GL (Fin n) (Fv E w.1)), UniT u → ∀ y q, B y (ρQ hw w u q) = ((ψ w)⁻¹ (supA u.val) : ℂ) • B y q)
    (h3 : ∀ w (u : Fin n → Fv E w.1) y q, B y (QuotientUnipotentAction hw w u q) = (ψ w (u ⬝ᵥ eA n _) : ℂ) • B y q)
    (x : LocalOddUnitary n v) (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (y : P) (W : 𝒲) :
    B y (Submodule.Quotient.mk (hw.rep x W)) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ • B y (Submodule.Quotient.mk W) := by
  obtain ⟨u, z, b, hb, hu, rfl⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 hx
  obtain ⟨c, -, ec⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul z b hb
  have ex : hw.rep (mG u * uG z b hb) W = hw.rep (mG u) (hw.rep (uX z) (hw.rep (emb (nH c)) W)) := by
    rw [ec, pi_mul, pi_mul]
  rw [ex, mk_e, whittakerArg_unitriangular_mul_oddUnipotent hu, sub_eq_add_neg, semilocalAddChar_add₂, semilocalAddChar_neg]
  by_cases hs : Split v
  · have w : Ov v := chosenPlaceAbove₂ v
    refine (congrArg (B y) (mk_rep_levi_of_split hw hs w u (hw.rep (uX z) W))).trans ?_
    refine (congrArg (fun q => B y (ρQ hw w (gw w u) (ρQ hw (cO w) (gw (cO w) u) q)))
      (mk_rep_unipotent_of_split hw hs w z W)).trans ?_
    refine (h2 w _ (unitriangular_iff_components.1 hu w) y _).trans ?_
    refine (congrArg (fun q => _ • q) (h2 (cO w) _ (unitriangular_iff_components.1 hu (cO w)) y _)).trans ?_
    refine (congrArg (fun q => _ • _ • q) (h3 w _ y _)).trans ?_
    refine (congrArg (fun q => _ • _ • _ • q) (h3 (cO w) _ y _)).trans ?_
    have hC : ((ψ w)⁻¹ (supA (gw w u).val) : ℂ) * ((ψ (cO w))⁻¹ (supA (gw (cO w) u).val) : ℂ) *
        (ψ w ((fun i => evO w (star z i)) ⬝ᵥ eA n _) : ℂ) * (ψ (cO w) ((fun i => evO (cO w) (star z i)) ⬝ᵥ eA n _) : ℂ) =
        (semilocalAddChar₂ ψ (supA u.val) * (semilocalAddChar₂ ψ (eA n (SemilocalCompletion v) ⬝ᵥ star z))⁻¹)⁻¹ := by
      rw [semilocalCharacter_apply ψ (supA u.val), prod_placesOver_of_split hs w, semilocalCharacter_dotProduct, prod_placesOver_of_split hs w, eval_superdiagonalSum₂, eval_superdiagonalSum₂,
        circ_inv, circ_inv]
      simp only [mul_inv, inv_inv]
      ring
    refine ((smul_smul _ _ _).trans ((smul_smul _ _ _).trans (smul_smul _ _ _))).trans
      (congrArg (· • B y (Submodule.Quotient.mk W)) hC)
  · have w : Ov v := chosenPlaceAbove₂ v
    refine (congrArg (B y) (mk_rep_levi_of_not_split hw hs w u (hw.rep (uX z) W))).trans ?_
    refine (congrArg (fun q => B y (ρQ hw w (gw w u) q)) (mk_rep_unipotent_of_not_split hw hs w z W)).trans ?_
    refine (h2 w _ (unitriangular_iff_components.1 hu w) y _).trans ?_
    refine (congrArg (fun q => _ • q) (h3 w _ y _)).trans ?_
    have hC : ((ψ w)⁻¹ (supA (gw w u).val) : ℂ) * (ψ w ((fun i => evO w (star z i)) ⬝ᵥ eA n _) : ℂ) =
        (semilocalAddChar₂ ψ (supA u.val) * (semilocalAddChar₂ ψ (eA n (SemilocalCompletion v) ⬝ᵥ star z))⁻¹)⁻¹ := by
      rw [semilocalChar_of_not_split ψ hs w (supA u.val), semilocalCharacter_dotProduct, prod_placesOver_of_not_split hs w, eval_superdiagonalSum₂, circ_inv]
      simp only [mul_inv, inv_inv]
    exact (smul_smul _ _ _).trans (congrArg (· • B y (Submodule.Quotient.mk W)) hC)
theorem bilinear_equivariant_placeGL {P : Submodule ℂ (FnL n v)} (hr : IsRightInvariantSpace P) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hw : IsRightInvariantSpace 𝒲) (s : ℝ)
    (D : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] E2) (D' : P →ₗ[ℂ] (𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) →ₗ[ℂ] E2)
    (hD' : ∀ y W, D' y (Submodule.Quotient.mk W) = D y W)
    (hDa : ∀ a y W, D (hr.rep a y) (hw.rep (mG a) W) =
      (((dP (EvenUnitarySiegelParabolic n v) kH (mP a) : ℝ) : ℂ) * ((abA a : ℂ) ^ ((s : ℂ) + n / 2))⁻¹) • D y W)
    (w : Ov v) (θ : (Fv E w.1)ˣ →* ℝ) (hθ : ∀ g, dP (EvenUnitarySiegelParabolic n v) kH (mP (factorGLEmbedding w g)) = θ (GeneralLinearGroup.det g))
    (g : GL (Fin n) (Fv E w.1)) (y : P) (q : 𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) :
    D' (hr.rep (factorGLEmbedding w g) y) (ρQ hw w g q) = thS (n := n) θ s (GeneralLinearGroup.det g) • D' y q := by
  refine Submodule.Quotient.induction_on (UnipotentCoinvariantKernel₂ hw) q fun W => ?_
  have e1 : ρQ hw w g (Submodule.Quotient.mk W) = Submodule.Quotient.mk (hw.rep (mG (factorGLEmbedding w g)) W) := ρQ_mk hw w g W
  rw [e1, hD', hD', hDa, hθ, absDet_placeInclusion, shiftedCharacter_apply, GeneralLinearGroup.val_det_apply]
theorem glue (LS : UnitaryMultiplicityOneLastStage) (hn : 1 ≤ n) (hOK : IsUnramifiedAdditiveDatum ψ) (hP : IsAdmissibleWhittakerSpace ψ P) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hW : IsUnitaryWhittakerModel ψ 𝒲)
    (B : P →ₗ[ℂ] (𝒲 ⧸ UnipotentCoinvariantKernel₂ hW.1.1) →ₗ[ℂ] E2)
    (h1 : ∀ w (u : GL (Fin n) (Fv E w.1)), UniT u → ∀ y q,
      B (hP.rinv.rep (factorGLEmbedding w u) y) q = (ψ w (supA u.val) : ℂ) • B y q)
    (h2 : ∀ w (u : GL (Fin n) (Fv E w.1)), UniT u → ∀ y q,
      B y (ρQ hW.1.1 w u q) = ((ψ w)⁻¹ (supA u.val) : ℂ) • B y q)
    (h3 : ∀ w (u : Fin n → Fv E w.1) y q, B y (QuotientUnipotentAction hW.1.1 w u q) = (ψ w (u ⬝ᵥ eA n _) : ℂ) • B y q) :
    ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y q, l (B y q) = 0 := by
  obtain ⟨l, l0, hl⟩ := LS E n v ψ hn hOK P hP 𝒲 hW (B.compl₂ (UnipotentCoinvariantKernel₂ hW.1.1).mkQ)
    (fun u hu y W => glue_i hP.rinv hW.1.1 B h1 u hu y _)
    (fun x hx y W => bilinear_equivariant_borelRadical hW.1.1 B h2 h3 x hx y W)
  refine ⟨l, l0, fun y q => ?_⟩
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact hl y W
end UnitaryLift.UnitaryFunctionalUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryFunctionalUniqueness.Z
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB LocalHarmonicAnalysis.MirabolicRankinSelberg
section adm
variable {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup X] [Module ℂ X]
theorem adm_of {𝒱 : Submodule ℂ (H → X)} (h : IsRightInvariantSpace 𝒱) (hs : ∀ f ∈ 𝒱, FSmooth f)
    (ha : ∀ J : Subgroup H, IsOpen (J : Set H) → ∃ W0 : Submodule ℂ (H → X), FiniteDimensional ℂ W0 ∧
      ∀ f ∈ 𝒱, (∀ j ∈ J, rt j f = f) → f ∈ W0) : Admis h.rep :=
  ⟨Jac.rep_smooth h hs, fun J hJ => by
    obtain ⟨W0, fd, hW0⟩ := ha J hJ
    refine ⟨W0.comap 𝒱.subtype, ?_, fun ξ e => hW0 ξ.1 ξ.2 fun j hj => congrArg Subtype.val (e j hj)⟩
    exact Module.Finite.of_injective (LinearMap.codRestrict W0 (𝒱.subtype.comp (W0.comap 𝒱.subtype).subtype)
      fun x => x.2) fun x y e => by
        have : ((x : 𝒱) : H → X) = ((y : 𝒱) : H → X) :=
          congrArg (fun z : W0 => (z : H → X)) e
        exact Subtype.ext (Subtype.ext this)⟩
end adm
section abs
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V']
def Kill (B : V →ₗ[ℂ] V' →ₗ[ℂ] E2) : Prop := ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y y', l (B y y') = 0
def GLe {v : Pl F} (ρ : Representation ℂ (GL (Fin n) (Fv F v)) V) (ρ' : Representation ℂ (GL (Fin n) (Fv F v)) V')
    (θ : (Fv F v)ˣ →* ℂ) (B : V →ₗ[ℂ] V' →ₗ[ℂ] E2) : Prop :=
  ∀ g y y', B (ρ g y) (ρ' g y') = θ (GeneralLinearGroup.det g) • B y y'
def Top {v : Pl F} (ρ : Representation ℂ (GL (Fin n) (Fv F v)) V) (ρ' : Representation ℂ (GL (Fin n) (Fv F v)) V')
    (X : (Fin n → Fv F v) → Module.End ℂ V') (ψ : AddChar (Fv F v) Circle) (θ : (Fv F v)ˣ →* ℂ) : Prop :=
  ∀ 𝓔, CommutesWithActions₂ ρ X 𝓔 → Base ρ ρ' X ψ ψ 𝓔 → ∀ B, GLe ρ ρ' θ B → Ext 𝓔 B → Kill B
variable {v u : Pl F} {ρ : Representation ℂ (GL (Fin n) (Fv F v)) V} {ρ' : Representation ℂ (GL (Fin n) (Fv F v)) V'}
  {X : (Fin n → Fv F v) → Module.End ℂ V'} {ψ : AddChar (Fv F v) Circle} {θ : (Fv F v)ˣ →* ℂ}
  {τ : Representation ℂ (GL (Fin n) (Fv F u)) V} {τ' : Representation ℂ (GL (Fin n) (Fv F u)) V'}
  {Y : (Fin n → Fv F u) → Module.End ℂ V'} {χ : AddChar (Fv F u) Circle} {η : (Fv F u)ˣ →* ℂ}
theorem one (T : Top ρ ρ' X ψ θ) (fin : ∀ B, Fin1 ρ ρ' X ψ ψ ∅ B → Kill B) {B} (h : GLe ρ ρ' θ B) : Kill B :=
  T ∅ (fun _ e => e.elim) fin B h fun _ e => e.elim
theorem two (T : Top ρ ρ' X ψ θ) (T' : Top τ τ' Y χ η) (c1 : ∀ g g', τ g' * ρ g = ρ g * τ g')
    (c2 : ∀ g x, τ' g * X x = X x * τ' g) (c3 : ∀ g x, ρ' g * Y x = Y x * ρ' g) (c4 : ∀ x y, X x * Y y = Y y * X x)
    (fin : ∀ B, Fin1 ρ ρ' X ψ ψ ∅ B → Fin1 τ τ' Y χ χ ∅ B → Kill B) {B} (h : GLe ρ ρ' θ B) (h' : GLe τ τ' η B) :
    Kill B := by
  refine T {e | ∃ g, e = (τ g, τ' g, η (GeneralLinearGroup.det g))} ?_ (fun B' b => ?_) B h ?_
  · rintro _ ⟨g, rfl⟩; exact ⟨fun g' => c1 g' g, c2 g⟩
  · refine T' ({e | ∃ g, UniT g ∧ e = (ρ g, 1, (ψ (supA g.val) : ℂ))} ∪ {e | ∃ g, UniT g ∧ e = (1, ρ' g, (ψ⁻¹ (supA g.val) : ℂ))} ∪
      {e | ∃ x, e = (1, X x, (ψ (x ⬝ᵥ eA n _) : ℂ))}) ?_ (fun B'' b' => fin B'' ⟨fun g hg => ?_, fun g hg => ?_, fun x => ?_,
        fun _ e => e.elim⟩ ⟨b'.1, b'.2.1, b'.2.2.1, fun _ e => e.elim⟩) B' (fun g => b.2.2.2 _ ⟨g, rfl⟩) ?_
    · rintro _ ((⟨g, -, rfl⟩ | ⟨g, -, rfl⟩) | ⟨x, rfl⟩)
      · exact ⟨fun g' => (c1 g g').symm, fun _ => by simp⟩
      · exact ⟨fun _ => by simp, c3 g⟩
      · exact ⟨fun _ => by simp, c4 x⟩
    · exact b'.2.2.2 _ (.inl (.inl ⟨g, hg, rfl⟩))
    · exact b'.2.2.2 _ (.inl (.inr ⟨g, hg, rfl⟩))
    · exact b'.2.2.2 _ (.inr ⟨x, rfl⟩)
    · rintro _ ((⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | ⟨x, rfl⟩)
      · exact b.1 g hg
      · exact b.2.1 g hg
      · exact b.2.2.1 x
  · rintro _ ⟨g, rfl⟩; exact h' g
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
  {P : Submodule ℂ (FnL n v)} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem top_quotient_of_unramified (hn : 1 ≤ n) (hOK : IsUnramifiedAdditiveDatum ψ) (hr : IsRightInvariantSpace P) (hPa : Admis hr.rep) (hw : IsRightInvariantSpace 𝒲) (hWa : Admis hw.rep) (w : Ov v) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ θ : (Fv E w.1)ˣ →* ℂ, θ (unif w.1) ∉ S → (∀ t : (Fv E w.1)ˣ, ‖t.val‖ = 1 → θ t = 1) →
      Top (hr.rep.comp (factorGLEmbedding w)) (ρQ hw w) (QuotientUnipotentAction hw w) (ψ w) θ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ := exists_conductor (ψ w) (hOK.cont w) (hOK.ne w)
  exact topStageOffCountableSet_of_locallyFinite hc hc (smooth_comp hPa.1 _ (continuous_placeInclusion₂ w)) (ρQ_smooth hw hWa.1 w) (XA_XQ_of_smooth hw hWa.1 w)
    (fun g u => rhoQ_mul_XQ hw w g u) fun j _ _ => locallyFiniteHom_at_place hr hPa hw hWa w j
theorem gle (hr : IsRightInvariantSpace P) (hw : IsRightInvariantSpace 𝒲) {D : P →ₗ[ℂ] 𝒲 →ₗ[ℂ] E2} {D' : P →ₗ[ℂ] (𝒲 ⧸ UnipotentCoinvariantKernel₂ hw) →ₗ[ℂ] E2}
    (hD' : ∀ y W, D' y (Submodule.Quotient.mk W) = D y W) {s : ℝ} (hDa : ∀ a y W, D (hr.rep a y) (hw.rep (mG a) W) =
      (((dP (EvenUnitarySiegelParabolic n v) kH (mP a) : ℝ) : ℂ) * ((abA a : ℂ) ^ ((s : ℂ) + n / 2))⁻¹) • D y W) (w : Ov v) {θ : (Fv E w.1)ˣ →* ℝ}
    (hθ : ∀ g, dP (EvenUnitarySiegelParabolic n v) kH (mP (factorGLEmbedding w g)) = θ (GeneralLinearGroup.det g)) :
    GLe (hr.rep.comp (factorGLEmbedding w)) (ρQ hw w) (thS (n := n) θ s) D' := fun g y q =>
  Submodule.Quotient.induction_on (UnipotentCoinvariantKernel₂ hw) q fun W => by
    refine (hD' (hr.rep (factorGLEmbedding w g) y) (hw.rep (mG (factorGLEmbedding w g)) W)).trans ((hDa _ y W).trans ?_)
    rw [hθ, absDet_placeInclusion, shiftedCharacter_apply, ← hD' y W]; rfl
theorem kill (hn : 1 ≤ n) (hOK : IsUnramifiedAdditiveDatum ψ) (hP : IsAdmissibleWhittakerSpace ψ P) (hW : IsUnitaryWhittakerModel ψ 𝒲) {θ : ∀ w : Ov v, (Fv E w.1)ˣ →* ℂ}
    (T : ∀ w, Top (hP.rinv.rep.comp (factorGLEmbedding w)) (ρQ hW.1.1 w) (QuotientUnipotentAction hW.1.1 w) (ψ w) (θ w))
    {B : P →ₗ[ℂ] (𝒲 ⧸ UnipotentCoinvariantKernel₂ hW.1.1) →ₗ[ℂ] E2} (h : ∀ w, GLe (hP.rinv.rep.comp (factorGLEmbedding w)) (ρQ hW.1.1 w) (θ w) B) : Kill B := by
  have G : ∀ B, (∀ w, Fin1 (hP.rinv.rep.comp (factorGLEmbedding w)) (ρQ hW.1.1 w) (QuotientUnipotentAction hW.1.1 w) (ψ w) (ψ w) ∅ B) → Kill B := fun B b =>
    glue unitaryMultiplicityOneLastStage_holds hn hOK hP hW B (fun w => (b w).1) (fun w => (b w).2.1) fun w => (b w).2.2.1
  by_cases hs : Split v
  · have ne : cO (chosenPlaceAbove₂ v) ≠ chosenPlaceAbove₂ v := (split_iff' _).1 hs
    refine two (T (chosenPlaceAbove₂ v)) (T (cO (chosenPlaceAbove₂ v))) (fun g g' => ?_) (fun g x => quotientRep_comm_quotientUnipotentAction hW.1.1 ne g x)
      (fun g x => quotientRep_comm_quotientUnipotentAction hW.1.1 ne.symm g x) (fun x y => XQ_mul_comm hW.1.1 _ _ x y) (fun B b b' => G B fun w => ?_)
      (h _) (h _)
    · show hP.rinv.rep _ * hP.rinv.rep _ = hP.rinv.rep _ * hP.rinv.rep _
      rw [← map_mul, ← map_mul, placeInclusion_comm_of_ne ne g g']
    · rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with e | e
      · exact e ▸ b
      · exact e ▸ b'
  · exact one (T (chosenPlaceAbove₂ v)) (fun B b => G B fun w => placeOver_eq_of_not_split hs (chosenPlaceAbove₂ v) w ▸ b) (h _)
end UnitaryLift.UnitaryFunctionalUniqueness.Z
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.Jac SymplecticTransfer.LB UnitaryLift.UnitaryFunctionalUniqueness UnitaryLift.UnitaryFunctionalUniqueness.Z
theorem tUniq' (hIwa : IwasawaPropertiesAll) : LocalUniquenessAll := by
  intro E _ _ _ n v ψ hn hOK 𝔉 𝒲 hW P hP
  have hI := (hIwa E n v ψ hn hOK).2.1
  have hWa : Admis hW.1.1.rep := adm_of hW.1.1 hW.1.2.2.1 hW.1.2.2.2.2
  have hPa : Admis hP.rinv.rep := adm_of hP.rinv hP.sm hP.adm
  choose S hSc hS using top_quotient_of_unramified hn hOK hP.rinv hPa hW.1.1 hWa
  choose θ0 hθpos hθ1 hθdet using fun w : Ov v => exists_parabolicModulus_eq_character_det (n := n) hn w
  refine ⟨⋃ w, (fun s : ℝ => thS (n := n) (θ0 w) s (unif w.1)) ⁻¹' S w,
    Set.countable_iUnion fun w => (hSc w).preimage (shiftedCharacter_injective (hθpos w)), fun s hs T hT => ?_⟩
  obtain ⟨D, hDa, hDb, hDc⟩ := frobeniusReciprocity_bilinear_form hP.rinv hW.1.1 hn hP.sm hI hWa.1 s T hT
  obtain ⟨D', hD'⟩ := factorQ hW.1.1 D hDb
  obtain ⟨l, l0, hl⟩ := kill hn hOK hP hW (fun w => hS w _ (fun h => hs (Set.mem_iUnion.2 ⟨w, h⟩)) (shiftedCharacter_unramified (hθ1 w) s))
    fun w => gle hP.rinv hW.1.1 hD' hDa w (hθdet w)
  exact hDc ⟨l, l0, fun y W => (congrArg l (hD' y W)).symm.trans (hl y _)⟩
end UnitaryLift
end
end
