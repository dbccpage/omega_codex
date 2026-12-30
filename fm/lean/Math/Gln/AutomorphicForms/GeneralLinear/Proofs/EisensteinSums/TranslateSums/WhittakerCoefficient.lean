import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.CoefficientGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.RightTranslateSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.HolomorphicMeanGluing (archEmbed_mul_comm off_up)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (map_up)
open GeneralLinearForms.Proofs₂.ArchimedeanKernelExistence (nm1)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem cS_spec (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (h : G k n) : glInfiniteComponent (cS S h) = 1 ∧ ∀ v, gv v (cS S h) = if v ∈ S then gv v h else 1 := by
  have ex : ∃ y : G k n, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ S then gv v h else 1 :=
    hc.ex 1 _ ((hc.ae h).mono fun v hv => by split_ifs; exacts [hv, one_mem _])
  unfold cS
  rw [dif_pos ex]
  exact ex.choose_spec

theorem components_partAway (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (h : G k n) : glInfiniteComponent (cO S h) = 1 ∧ ∀ v, gv v (cO S h) = if v ∈ S then 1 else gv v h := by
  have ex : ∃ y : G k n, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ S then 1 else gv v h :=
    hc.ex 1 _ ((hc.ae h).mono fun v hv => by split_ifs; exacts [one_mem _, hv])
  unfold cO
  rw [dif_pos ex]
  exact ex.choose_spec

theorem dec (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (h : G k n) : h = cS S h * (jE (glInfiniteComponent h) * cO S h) := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, (cS_spec hc S h).1, (components_partAway hc S h).1, (hc.jE _).1, one_mul, mul_one]
  · rw [map_mul, map_mul, (cS_spec hc S h).2, (components_partAway hc S h).2, (hc.jE _).2 v]
    split_ifs <;> simp

theorem blockEmbed_archEmbed (hc : AdelicGLComponentProperties k m) (hc' : AdelicGLComponentProperties k (m + 1)) (t : GL (Fin m) (EE k)) : up m.le_succ (jE t : G k m) = jE (up m.le_succ t) := by
  have e1 : glInfiniteComponent (up m.le_succ (jE t : G k m)) = up m.le_succ (glInfiniteComponent (jE t : G k m)) := map_up _ _ _
  have e2 : ∀ v, gv v (up m.le_succ (jE t : G k m)) = up m.le_succ (gv v (jE t : G k m)) := fun v => map_up _ _ _
  refine hc'.ext _ _ ?_ fun v => ?_
  · rw [e1, (hc.jE t).1, (hc'.jE _).1]
  · rw [e2, (hc.jE t).2 v, (hc'.jE _).2 v, map_one]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → MirabolicCoefficientProperties → ArchimedeanHaarUnimodular → ArchimedeanKernelConvolution → CutoffVectorWhittakerFunction := by
  intro hb hbx hc hp ha hm h1 ht hC _ hcv k _ _ _ m c S r ε ν _ β κ a M₀ μ M U C sh F _ KD CD CF h x hx
  obtain ⟨K₀, K₁, H⟩ := hcv k (m + 1) r ν κ (Nat.succ_pos m) KD.kernelData₂
  obtain ⟨cΨ, -, -, iΨ, lΨ, -, -, fΨ⟩ := H F C CF.cont CF.le
  have iΨ := iΨ _ CF.inv
  have lΨ := lΨ _ CF.lev
  have hc' := hc k (m + 1)
  have M1 := hm (Ad k) (m + 1)
  set Ψ := cvE ν κ F with hΨ
  have eqv : ∀ (Φ : G k (m + 1) → ℂ), Continuous Φ → IsInvariantRationalUnipotentFromRow (m + 1) Φ → ∀ y g, Uni y → co c 0 Φ (y * g) = psi (algebraMap k _ c * sup 0 y) * co c 0 Φ g :=
    fun Φ cΦ iΦ y g hy => (hC k (m + 1) c Φ (m + 1) cΦ iΦ 0 (Nat.zero_le _)).2.2.1 y g ((M1.z0 y).2.2.1.1 hy)
  have x2 : IsTrivialAtInfinityAndOn S (up m.le_succ (cO S h) * x) := off_up S h hx
  set x'' := up m.le_succ (cO S h) * x with hx''
  have cW : Continuous fun t : GL (Fin (m + 1)) (EE k) => co c 0 F (jE t) :=
    (hC k (m + 1) c F (m + 1) CF.cont CF.inv 0 (Nat.zero_le _)).1.comp hc'.cont.2.1
  obtain ⟨C', hC'⟩ := fourierCoeffChain_growth_bound hp hbx ha ht c r CF.le (m + 1 - 1 - 0)
  have bW : ∀ t : GL (Fin (m + 1)) (EE k), ‖co c 0 F (jE t)‖ ≤ |C'| * 2 ^ r * nm t ^ r := fun t => by
    refine (hC' (jE t)).trans ?_
    rw [(ht k (m + 1)).jE, mul_assoc, ← mul_pow]
    have n1 := nm1 t
    refine (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) r) (abs_nonneg C')
  have eW : ∀ u t, Uni u → co c 0 F (jE (u * t)) = psi (algebraMap k _ c * infiniteInclusion (SymmetricFunctions.sup 0 u)) * co c 0 F (jE t) := fun u t hu => by
    rw [map_mul, eqv F CF.cont CF.inv _ _ (unipotent_archEmbed hu), superdiagonal_archEmbed hb hc hm]
  have key := KD.key (fun t => co c 0 F (jE t)) _ cW bW eW (glInfiniteComponent h)
  have L1 : co c 0 Ψ (jE (up m.le_succ (glInfiniteComponent h)) * x'') = a (glInfiniteComponent h) * sh x'' * ∫ t, co c 0 F (jE t) * β t ∂ν := by
    rw [fΨ c 0, mul_right_comm, ← key, mul_comm, ← integral_const_mul]
    congr 1; funext t
    rw [mul_assoc, ← archEmbed_mul_comm hc' x2.1, ← mul_assoc, ← map_mul, CF.fac _ _ (fun u _ => (hc'.jE _).2 u) x2]
    ring
  have e0 : up m.le_succ h * x = up m.le_succ (cS S h) * (jE (up m.le_succ (glInfiniteComponent h)) * x'') := by
    conv_lhs => rw [dec (hc k m) S h]
    rw [map_mul, map_mul, blockEmbed_archEmbed (hc k m) hc', hx'']
    simp only [mul_assoc]
  have g1 : glInfiniteComponent (up m.le_succ (cS S h)) = up m.le_succ (glInfiniteComponent (cS S h)) := map_up _ _ _
  have g2 : ∀ v, gv v (up m.le_succ (cS S h)) = up m.le_succ (gv v (cS S h)) := fun v => map_up _ _ _
  have val := CD.val (co c 0 Ψ) (up m.le_succ (cS S h)) (jE (up m.le_succ (glInfiniteComponent h)) * x'')
    (fun y g hy => by
      rw [← (h1 k (m + 1) c).rt 0 Ψ y g]
      congr 1; funext u
      exact lΨ y u ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩)
    ⟨by rw [g1, (cS_spec (hc k m) S h).1, map_one], fun v hv => by
      rw [g2, (cS_spec (hc k m) S h).2, if_neg (by simpa using hv), map_one]⟩
    (((M1.up m m.le_succ _).2.1 m le_rfl).2 ((hm (Ad k) m).z0 _).2.2.2.2.1)
    (fun u hu => by rw [map_mul, (hc'.jE _).2 u, x2.2 u hu, one_mul])
    (fun y g hy _ => eqv Ψ cΨ iΨ y g ((M1.z0 y).2.1.2 hy))
  rw [co_act hp ha c 0 μ cΨ, e0, eA, aS]
  split_ifs with e
  · obtain ⟨η, hη, ub, eq⟩ := e.choose_spec
    rw [val.1 _ η hη ((M1.z0 _).1.1 ub) eq, eqv Ψ cΨ iΨ _ _ ub, L1]
    ring
  · rw [val.2 fun b η hη qb eq => e ⟨b, η, hη, (M1.z0 _).1.2 qb, eq⟩]
    ring

end GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient
