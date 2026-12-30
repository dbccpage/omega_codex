import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.CoordinateDependence

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H
open B
variable {g N : ℕ} {Ω : Mat ℂ g}

def ap {R : Type} (a b : Fin g → R) : Fin (g + g) → R := Fin.append a b
@[simp] theorem fs_ap {R : Type} (a b : Fin g → R) : fs (ap a b) = a := funext fun i => by rw [fs, ap, Fin.append_left]
@[simp] theorem secondHalf_append₃ {R : Type} (a b : Fin g → R) : sn (ap a b) = b := funext fun i => by rw [sn, ap, Fin.append_right]
theorem vector_ext_of_halves {R : Type} {x y : Fin (g + g) → R} (h : ∀ i, fs x i = fs y i) (k : ∀ i, sn x i = sn y i) : x = y :=
  funext fun a => Fin.addCases h k a
theorem firstHalf_intToRealVec (l : Fin (g + g) → ℤ) : fs (zr l) = zr (fs l) := rfl
theorem secondHalf_intToRealVec (l : Fin (g + g) → ℤ) : sn (zr l) = zr (sn l) := rfl
theorem firstHalf_divVec (l : Fin (g + g) → ℤ) : fs (rr N l) = rr N (fs l) := rfl
theorem secondHalf_divVec (l : Fin (g + g) → ℤ) : sn (rr N l) = rr N (sn l) := rfl
theorem realSymplectic_single_eq_firstHalf (x : Vr g) (i) : RealAlternatingForm x (zr (ap 0 (Pi.single i 1))) = fs x i := by
  simp [symplecticForm_eq_dotProduct_sub, firstHalf_intToRealVec, secondHalf_intToRealVec, dotProduct, zr, Pi.single_apply]
theorem realSymplectic_single_eq_secondHalf (x : Vr g) (i) : RealAlternatingForm x (zr (ap (Pi.single i (-1)) 0)) = sn x i := by
  simp [symplecticForm_eq_dotProduct_sub, firstHalf_intToRealVec, secondHalf_intToRealVec, dotProduct, zr, Pi.single_apply]
theorem exp_div_fin_injective {s t : Fin N} (h : ee (((s : ℕ) : ℤ) / N) = ee (((t : ℕ) : ℤ) / N)) : s = t := by
  have p : (0 : ℝ) < N := by exact_mod_cast s.pos
  obtain ⟨k, hk⟩ := exists_int_of_exp_two_pi_I_eq_one (x := ((s : ℕ) : ℤ) / N - ((t : ℕ) : ℤ) / N) (mul_right_cancel₀ (exp_two_pi_I_ne_zero _) (by rw [← expTwoPiI_add₂, sub_add_cancel, one_mul, h]))
  rw [← sub_div, div_eq_iff p.ne'] at hk
  have e : ((s : ℕ) : ℤ) - (t : ℕ) = k * N := by exact_mod_cast hk
  have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left _ e.symm) (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

def chi (b : Vr g) : Multiplicative (Fin (g + g) → ℤ) →* ℂ where
  toFun l := ee (RealAlternatingForm b (zr l.toAdd))
  map_one' := by rw [show zr (Multiplicative.toAdd 1) = 0 from funext fun i => by simp [zr], symplecticForm_zero_right, expTwoPiI_zero]
  map_mul' l m := by
    rw [← expTwoPiI_add₂, show zr (l * m).toAdd = zr l.toAdd + zr m.toAdd from funext fun i => by simp [zr]]
    simp [RealAlternatingForm, mulVec_add]
theorem chi_apply (b : Vr g) (l) : chi b l = ee (RealAlternatingForm b (zr l.toAdd)) := rfl
def LevelThetaFunction (Ω : Mat ℂ g) (a : Fin (g + g) → Fin N) : Vr g → ℂ := tr (rr N (iz a)) (thetaConstantWithChar Ω)
theorem eig (hF : Facts g) (s : Sieg Ω) (b l) : tr (zr l) (tr b (thetaConstantWithChar Ω)) = (ee (RealAlternatingForm b (zr l)) * (-1) ^ (fs l ⬝ᵥ sn l)) • tr b (thetaConstantWithChar Ω) := by
  rw [AH.translate_translate_comm, hF.per Ω s, translate_smul₂, smul_smul]
theorem tr_ne (hF : Facts g) (s : Sieg Ω) (b) : tr b (thetaConstantWithChar Ω) ≠ 0 := fun h => theta_ne_zero_of_siegel hF s (funext fun x => by
  simpa [tr, exp_two_pi_I_ne_zero] using congrFun h (x - b))

theorem sep (hF : Facts g) (s : Sieg Ω) (φ : (Vr g → ℂ) →ₗ[ℂ] ℂ) (c : (Fin (g + g) → Fin N) → ℂ)
    (h : ∀ l, φ (tr (zr l) (∑ a, c a • LevelThetaFunction Ω a)) = 0) (a) : c a * φ (LevelThetaFunction Ω a) = 0 := by
  have i : Function.Injective fun a : Fin (g + g) → Fin N => chi (rr N (iz a)) := fun a a' e => by
    have e' : ∀ l, ee (RealAlternatingForm (rr N (iz a)) (zr l)) = ee (RealAlternatingForm (rr N (iz a')) (zr l)) := fun l => by
      simpa only [chi_apply, toAdd_ofAdd] using DFunLike.congr_fun e (Multiplicative.ofAdd l)
    refine vector_ext_of_halves (fun i => exp_div_fin_injective ?_) fun i => exp_div_fin_injective ?_
    · have := e' (ap 0 (Pi.single i 1))
      rwa [realSymplectic_single_eq_firstHalf, realSymplectic_single_eq_firstHalf] at this
    · have := e' (ap (Pi.single i (-1)) 0)
      rwa [realSymplectic_single_eq_secondHalf, realSymplectic_single_eq_secondHalf] at this
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp _ i) (fun a => c a * φ (LevelThetaFunction Ω a)) (funext fun l => ?_) a
  have := h l.toAdd
  simp only [translate_sum, translate_smul₂, LevelThetaFunction, eig hF s, map_sum, map_smul, smul_eq_mul] at this
  apply mul_left_cancel₀ (zpow_ne_zero (fs l.toAdd ⬝ᵥ sn l.toAdd) (neg_ne_zero.2 (one_ne_zero (α := ℂ))))
  rw [Pi.zero_apply, mul_zero, Finset.sum_apply, Finset.mul_sum, ← this]
  exact Finset.sum_congr rfl fun a _ => by simp [chi_apply, LevelThetaFunction]; ring

theorem linearIndependent_thetaBasis (hF : Facts g) (s : Sieg Ω) : LinearIndependent ℂ (LevelThetaFunction (N := N) Ω) := Fintype.linearIndependent_iff.2 fun c h a => by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (tr_ne hF s (rr N (iz a)))
  exact (mul_eq_zero.1 (sep hF s (LinearMap.proj x) c (fun l => by rw [h, translate_zero_function, map_zero]) a)).resolve_right hx

def LevelThetaCondition (Ω : Mat ℂ g) (N : ℕ) (F : Vr g → ℂ) : Prop := IsSec Ω F ∧ ∀ a b : Fin g → ℤ, tr (zr (ap a (N • b))) F = F
variable [NeZero N]
def LevelThetaSubmodule (Ω : Mat ℂ g) (N : ℕ) [NeZero N] : Submodule ℂ (Vr g → ℂ) := Submodule.span ℂ (Set.range fun k : Fin g → Fin N => LevelThetaFunction Ω (ap k 0))

theorem finrank_thetaLevelSpace (hF : Facts g) (s : Sieg Ω) : Module.finrank ℂ (LevelThetaSubmodule Ω N) = N ^ g := by
  refine (finrank_span_eq_card ((linearIndependent_thetaBasis hF s).comp (fun k : Fin g → Fin N => ap k 0) fun k k' h => by simpa using congrArg fs h)).trans ?_
  simp

theorem LevelThetaCondition.coef (hF : AH.Facts2 g) (s : Sieg Ω) (ev : Even N) {F} (h : LevelThetaCondition Ω N F) :
    ∃ c : (Fin (g + g) → Fin N) → ℂ, F = ∑ a, c a • LevelThetaFunction Ω a ∧ ∀ a, c a ≠ 0 → a = ap (fs a) 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : (Fin (g + g) → Fin N) → ℂ, ∑ a, c a • LevelThetaFunction Ω a = F := by
    obtain ⟨S, c, e⟩ := hF.span Ω F N s ev (NeZero.ne N) h.1 fun l => by
      rw [show N • l = ap (N • fs l) (N • sn l) from vector_ext_of_halves (fun i => by rw [fs_ap]; rfl) (fun i => by rw [secondHalf_append₃]; rfl), h.2]
    rw [← Submodule.mem_span_range_iff_exists_fun, e]
    refine sum_mem fun m _ => Submodule.smul_mem _ _ ?_
    obtain ⟨a, l, h⟩ := exists_divVec_eq_residue_add (NeZero.ne N) m
    rw [h, tr_int hF.toFacts s]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨c, rfl, fun a ha => vector_ext_of_halves (by simp) fun i => exp_div_fin_injective ?_⟩
  have := h.2 (Pi.single i (-1)) 0
  simp only [translate_sum, translate_smul₂, LevelThetaFunction, eig hF.toFacts s, smul_zero, realSymplectic_single_eq_secondHalf, secondHalf_append₃, dotProduct_zero, zpow_zero, mul_one, smul_smul] at this
  have := Fintype.linearIndependent_iffₛ.1 (linearIndependent_thetaBasis hF.toFacts s) _ _ this a
  exact ((mul_eq_left₀ ha).1 this).trans (by simp [expTwoPiI_zero])

theorem mem_thetaLevelSpace_iff (hF : AH.Facts2 g) (s : Sieg Ω) (ev : Even N) {F} : F ∈ LevelThetaSubmodule Ω N ↔ LevelThetaCondition Ω N F := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine ⟨hF.trans _ _ _ s (hF.sec _ s), fun a b => ?_⟩
      have : RealAlternatingForm (rr N (iz (ap k 0))) (zr (ap a (N • b))) = RealAlternatingForm (rr N (iz (ap k 0))) (zr (N • ap 0 b)) := by
        have : sn (rr N (iz (ap k 0))) = 0 := funext fun i => by simp [sn, rr, iz, show ap k 0 (Fin.natAdd g i) = 0 from congrFun (secondHalf_append₃ k 0) i, -Fin.natAdd_eq_addNat]
        rw [symplecticForm_eq_dotProduct_sub, symplecticForm_eq_dotProduct_sub, this, secondHalf_intToRealVec, secondHalf_intToRealVec, secondHalf_append₃, show sn (N • ap 0 b) = N • sn (ap 0 b) from rfl, secondHalf_append₃]
        simp
      simp only [LevelThetaFunction]
      rw [eig hF.toFacts s, this, symplecticForm_rationalPoint_smul (NeZero.ne N), expTwoPiI_intCast₂, fs_ap, secondHalf_append₃, dotProduct_smul, Even.neg_one_zpow, one_mul, one_smul]
      rw [nsmul_eq_mul]
      exact (ev.natCast).mul_right _
    | zero => exact ⟨isSection_zero _, fun _ _ => translate_zero_function _⟩
    | add x y _ _ hx hy => exact ⟨isSection_add₂ hx.1 hy.1, fun a b => funext fun t => by
        rw [Pi.add_apply, ← congrFun (hx.2 a b), ← congrFun (hy.2 a b)]; exact mul_add _ _ _⟩
    | smul c x _ hx => exact ⟨isSection_smul₂ c hx.1, fun a b => by rw [translate_smul₂, hx.2]⟩
  · obtain ⟨c, rfl, hc⟩ := h.coef hF s ev
    refine sum_mem fun a _ => ?_
    by_cases z : c a = 0
    · simp [z]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, congrArg _ (hc a z).symm⟩)

theorem thetaLevelSpace_irreducible (hF : AH.Facts2 g) (s : Sieg Ω) (ev : Even N) (W : Submodule ℂ (Vr g → ℂ)) {F} (h : F ∈ LevelThetaSubmodule Ω N) (hW : F ∈ W) (n : F ≠ 0)
    (h1 : ∀ l, ∀ F ∈ W, tr (zr l) F ∈ W) (h2 : ∀ k, ∀ F ∈ W, tr (rr N (ap k 0)) F ∈ W) : LevelThetaSubmodule Ω N ≤ W := by
  obtain ⟨c, rfl, hc⟩ := ((mem_thetaLevelSpace_iff hF s ev).1 h).coef hF s ev
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  have ha := left_ne_zero_of_smul ha
  have m : LevelThetaFunction Ω a ∈ W := by
    by_contra m
    obtain ⟨φ, p, q⟩ := W.exists_le_ker_of_notMem m
    exact mul_ne_zero ha p (sep hF.toFacts s φ c (fun l => q (h1 l _ hW)) a)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  have := h2 (fun i => (k i : ℕ) - (fs a i).val) _ m
  rw [LevelThetaFunction, tr_tr, W.smul_mem_iff (exp_two_pi_I_ne_zero _), hc a ha] at this
  refine (congrArg (tr · (thetaConstantWithChar Ω) ∈ W) (funext fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j)).mp this <;>
    simp [rr, iz, ap, fs, sub_div, -Fin.natAdd_eq_addNat]

end MumfordTateTateForms.LG.LevelRing.H
