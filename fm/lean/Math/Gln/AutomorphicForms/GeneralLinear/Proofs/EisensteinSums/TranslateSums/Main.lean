import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffFiniteExpansion
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.CoefficientGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.ModerateGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinTranslateSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (co_act unipotent_archEmbed superdiagonal_archEmbed)
open GeneralLinearForms.Proofs₂.LocalRayVector (act_def cont_act)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem partAway_components_eq (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (h : G k n) : glInfiniteComponent (cO S h) = 1 ∧ ∀ v, gv v (cO S h) = if v ∈ S then 1 else gv v h := by
  have ex : ∃ y : G k n, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ S then 1 else gv v h :=
    hc.ex 1 _ ((hc.ae h).mono fun v hv => by split_ifs; exacts [one_mem _, hv])
  unfold cO
  rw [dif_pos ex]; exact ex.choose_spec
theorem trivialOn_blockEmbed_partAway_mul (hc : St_cmp) (hm : St_mat) (S : Finset (Pl k)) (h : G k m) (x : G k (m + 1)) (hx : IsTrivialAtInfinityAndOn S x) : IsTrivialAtInfinityAndOn S (up m.le_succ (cO S h) * x) := by
  have e1 : glInfiniteComponent (up m.le_succ (cO S h)) = up m.le_succ (glInfiniteComponent (cO S h)) := ((hm (Ad k) (m + 1)).map _ pinf).2.1 m m.le_succ _
  have e2 : ∀ v, gv v (up m.le_succ (cO S h)) = up m.le_succ (gv v (cO S h)) := fun v => ((hm (Ad k) (m + 1)).map _ (pv v)).2.1 m m.le_succ _
  refine ⟨by rw [map_mul, e1, (partAway_components_eq (hc k m) S h).1, map_one, hx.1, one_mul], fun v hv => ?_⟩
  rw [map_mul, e2, (partAway_components_eq (hc k m) S h).2, if_pos hv, map_one, hx.2 v hv, one_mul]
theorem mirabolic_mul_mem_stableSet (hb : St_bas) (hc : St_cmp) (hm : St_mat) (S : Finset (Pl k)) (y g : G k (m + 1)) (hy : IsUnipotentFromRow m y) (hg : g ∈ MirabolicOnPlacesLocus S) : y * g ∈ MirabolicOnPlacesLocus S := by
  obtain ⟨s, x₀, os, qs, ox, rfl⟩ := hg
  have C := hc k (m + 1)
  obtain ⟨yS, s0, sv⟩ := C.ex 1 (fun v => if v ∈ S then gv v y else 1) ((C.ae y).mono fun v hv => by split_ifs; exacts [hv, one_mem _])
  obtain ⟨yO, o0, ov⟩ := C.ex (glInfiniteComponent y) (fun v => if v ∈ S then 1 else gv v y) ((C.ae y).mono fun v hv => by split_ifs; exacts [one_mem _, hv])
  have e1 : y = yS * yO := C.ext _ _ (by rw [map_mul, s0, o0, one_mul]) fun v => by rw [map_mul, sv, ov]; split_ifs <;> simp
  have e2 : yO * s = s * yO := C.ext _ _ (by rw [map_mul, map_mul, os.1, one_mul, mul_one]) fun v => by
    rw [map_mul, map_mul, ov]
    split_ifs with hv
    · simp
    · rw [os.2 v (by simpa using hv)]; simp
  have q1 : IsUnipotentFromRow m yS := by
    intro a b ha hab
    refine (hb k).ext _ _ ?_ fun v => ?_
    · have : pinf (yS.val a b) = (glInfiniteComponent yS).val a b := rfl
      rw [this, s0]; simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · have : pv v (yS.val a b) = (gv v yS).val a b := rfl
      rw [this, sv]
      split_ifs with hv h2 h2
      · have : (gv v y).val a b = pv v (y.val a b) := rfl
        rw [this, hy a b ha hab, if_pos h2]
      · have : (gv v y).val a b = pv v (y.val a b) := rfl
        rw [this, hy a b ha hab, if_neg h2]
      · simp [h2]
      · simp [Matrix.one_apply, h2]
  refine ⟨yS * s, yO * x₀, ⟨by rw [map_mul, s0, os.1, one_mul], fun v hv => by rw [map_mul, sv, if_neg (by simpa using hv), os.2 v hv, one_mul]⟩, ((hm _ _).qs m).2.1 _ _ q1 qs, fun v hv => by rw [map_mul, ov, if_pos hv, ox v hv, one_mul], ?_⟩
  calc y * (s * x₀) = yS * (yO * s) * x₀ := by rw [e1]; group
    _ = _ := by rw [e2]; group

variable [AdeleTopologyProperties k]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → MirabolicCoefficientProperties → ArchimedeanKernelConvolution → MirabolicFourierWhittakerExpansion → CutoffVectorWhittakerFunction → CutoffVectorZeroCoefficientsVanish → CutoffVectorFiniteExpansion → CutoffVectorFiniteExpansion₂ := by
  intro hb hbx hc hp ha hm h1 ht hC hcv hexp hW hZ hFb k _ _ _ m c S r ε ν _ β κ a M₀ μ M U C sh F c0 hε KD CD CF sh1 hdom
  obtain ⟨K₀, K₁, H⟩ := hcv k (m + 1) r ν κ (Nat.succ_pos m) KD.kernelData₂
  obtain ⟨cΨ, -, -, iΨ, lΨ, -, -, fΨ⟩ := H F C CF.cont CF.le
  have iΨ' := iΨ _ CF.inv
  have lΨ' := lΨ _ CF.lev
  have X := hC k (m + 1) c (cvE ν κ F) (m + 1) cΨ iΨ' 0 (Nat.zero_le _)
  have XF := hC k (m + 1) c F (m + 1) CF.cont CF.inv 0 (Nat.zero_le _)
  have MA := hm (Ad k) (m + 1)
  refine ⟨?_, fun x hx => ?_⟩
  ·
    have lev : Lev (S : Set (Pl k)) M₀ (co c 0 (cvE ν κ F)) := fun y g hy =>
      GeneralLinearForms.Proofs₂.SectionWhittakerCoefficient.co_lev h1 c 0 M₀ lΨ' y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩
    have ty : IsPartialWhittakerType c S 0 (co c 0 (cvE ν κ F)) := fun y g hy _ => X.2.2.1 y g ((MA.z0 y).2.2.1.1 hy.1)
    have o1 : IsTrivialOffPlaces S (1 : G k (m + 1)) := ⟨map_one _, fun v _ => map_one _⟩
    obtain ⟨b, η, hη, qb, nb, e⟩ := CD.dec 1 (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.near_one _ _) (MA.qs m).1
    have v := (CD.val _ 1 1 lev o1 (MA.qs m).1 (fun v _ => map_one _) ty).1 b η hη qb e
    rw [co_act hp ha c 0 μ cΨ]
    rw [mul_one, mul_one] at v
    rw [v]
    have e2 := lev b 1 nb
    rw [one_mul] at e2
    rw [e2, fΨ c 0 1]
    obtain ⟨C', hC'⟩ := ((GeneralLinearForms.Proofs₂.FourierCoefficientModerateGrowth.main hb hbx hc hp ha hm h1 ht k (m + 1) r c F 0 ⟨CF.cont, C, CF.le⟩).1).2
    have key := KD.key (fun t => co c 0 F (jE t)) (|C'| * 2 ^ r) (XF.1.comp (hc k (m + 1)).cont.2.1) (fun t => by
      have n1 := GeneralLinearForms.Proofs₂.ArchimedeanNormLowerBound.one_le_matrixNorm t
      calc _ ≤ C' * hh (jE t : G k (m + 1)) ^ r := hC' _
        _ ≤ |C'| * (2 * nm t) ^ r := by
          rw [(ht k (m + 1)).jE]
          exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) (by linarith) r) (pow_nonneg (by linarith) _) (abs_nonneg _)
        _ = _ := by rw [mul_pow]; ring) (fun u t hu => by
      rw [map_mul, XF.2.2.1 _ _ ((MA.z0 _).2.2.1.1 (unipotent_archEmbed hu)), superdiagonal_archEmbed hb hc hm]) 1
    simp only [map_one, one_mul, KD.a1] at key ⊢
    exact key
  · have hxY : x ∈ MirabolicOnPlacesLocus S := ⟨1, x, ⟨map_one _, fun v _ => map_one _⟩, (MA.qs m).1, hx.2, (one_mul x).symm⟩
    have cΦ : Continuous (act μ (cvE ν κ F)) := cont_act μ cΨ
    have iΦ : IsInvariantRationalUnipotentFromRow m (act μ (cvE ν κ F)) := fun γ g hγ => by
      rw [act_def, act_def]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, iΨ' γ _ fun a b ha' hab => absurd a.2 (by omega)]
    have tm : ∀ γ : RationalUnipotentCosets k m, co c 0 (act μ (cvE ν κ F)) (up m.le_succ (rat γ.out) * x) = (∫ t, co c 0 F (jE t) * β t ∂ν) * (eA c S a U (rat γ.out) * sh (up m.le_succ (cO S (rat γ.out)) * x)) := fun γ => by
      rw [hW k m c S r ε ν β κ a M₀ μ M U C sh F c0 KD CD CF (rat γ.out) x hx]; ring
    have fin := hFb k m c S r ε ν β κ a M₀ μ M U hε KD CD x hx
    have sm : Summable fun γ : RationalUnipotentCosets k m => ‖co c 0 (act μ (cvE ν κ F)) (up m.le_succ (rat γ.out) * x)‖ := by
      refine summable_of_finite_support (fin.subset fun γ hγ => ?_)
      have h0 : co c 0 (act μ (cvE ν κ F)) (up m.le_succ (rat γ.out) * x) ≠ 0 := fun h => hγ (by simp [h])
      rw [tm] at h0
      have h2 := right_ne_zero_of_mul h0
      exact ⟨left_ne_zero_of_mul h2, hdom _ (trivialOn_blockEmbed_partAway_mul hc hm S _ x hx) (right_ne_zero_of_mul h2)⟩
    rw [hexp k m c (MirabolicOnPlacesLocus S) _ c0 (fun y g hy hg => mirabolic_mul_mem_stableSet hb hc hm S y g hy hg) cΦ iΦ (hZ k m c S r ν κ M₀ μ M U C sh F c0 KD.kernelData₂ CD CF) x hxY sm]
    simp only [tm]
    rw [tsum_mul_left]

end GeneralLinearForms.Proofs₂.EisensteinTranslateSums
