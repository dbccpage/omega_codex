import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.TestVectors.CayleyPolynomial
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.CayleyIdentity

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open GeneralLinearForms.ConverseTheoremPreliminaries (Same)
open GeneralLinearForms.Arcs.BoundAtInfinity (tw bump_tw zInf_tw)
open GeneralLinearForms.Growth.Shift (del bump_del zInf_del)
variable {n r : ℕ}

namespace Vec

theorem zInf_tw' (B : BumpFunctionData n) (s s' : ℂ) (f : Fn n) : zInf B s f = zInf (tw B (s - s')) s' f := by
  have e : ∀ B : BumpFunctionData n, archMatrixCharacterTwist B 0 = B := fun B => funext fun x => by simp [archMatrixCharacterTwist]
  have := zInf_tw B 0 s s' f
  rwa [e, e] at this

theorem supp_tw (B : BumpFunctionData n) (t : ℂ) : tsupport (tw B t) ⊆ tsupport B := tsupport_mul_subset_left

theorem supp_del {B : BumpFunctionData n} (h : Bump B) : tsupport (del B) ⊆ tsupport B := by
  have t := Growth.Shift.testFunction_of_bump h
  have i := (Proofs₂.CayleyTransposedOperator.transform_foldr_determinant_operators determinant_operator_fourier s_DeterminantOperators_St_DsT ℚ n _ t.1 t.2.1 (Finset.univ : Finset (ℚ →+* ℂ)).toList).2.1
  have e : ∀ b : (Fin (n * n) → EE ℚ) → ℂ, tsupport (b ∘ Growth.Shift.co) = Growth.Shift.co ⁻¹' tsupport b := fun b =>
    tsupport_comp_eq_preimage b (Growth.Shift.co (k := ℚ) (n := n)).toHomeomorph
  conv_rhs => rw [← Growth.Shift.eq_co B]
  rw [del, e, e]
  exact Set.preimage_mono i

theorem cayley {β : BumpFunctionData n} (h : Bump β) (u : ℂ) : ∃ β', Bump β' ∧ tsupport β' ⊆ tsupport β ∧
    ∀ (φ : Fn n) l, Continuous φ → DeterminantOperators.HasWeakInfinitesimalCharacter φ l → sm β' φ = cay (∑ σ, l σ) u • sm β φ := by
  have b1 := bump_tw h ((1 - n) / 2 - (u - 2))
  refine ⟨tw (del (tw β ((1 - n) / 2 - (u - 2)))) (u - (1 - n) / 2), bump_tw (bump_del b1) _,
    (supp_tw _ _).trans ((supp_del b1).trans (supp_tw _ _)), fun φ l c w => funext fun g => ?_⟩
  rw [sm, sm, ← zInf_tw', zInf_del b1 c w, ← zInf_tw']
  rfl

theorem inf_ex (σ : Class n) (A : CuspidalClassProperties σ) : ∃ l : (ℚ →+* ℂ) → Multiset ℂ, ∀ φ pos h, φ ≠ 0 → σ.Has φ →
    ∀ τ, ∃ g : Form ℚ, Same ⟨n, pos, φ, h⟩ g ∧ RamanujanSelberg.HasInfinitesimalCharacter τ g.φ (l τ) := by
  obtain ⟨φ₀, n0, m0⟩ := σ.ex
  obtain ⟨pos, h₀, e⟩ := A.form φ₀ n0 m0
  obtain ⟨a, l, C⟩ := (Growth.WhittakerTestVectors.s_cond ℚ (Growth.s_lie ℚ)).ex ⟨n, pos, φ₀, h₀⟩ ∅ (m0.sat.mono fun v hv => ⟨_, hv⟩)
  refine ⟨l, fun φ p h n1 m1 τ => ?_⟩
  obtain ⟨g, sg, i⟩ := C.inf τ
  obtain ⟨_, s1, -⟩ := (e φ).2 ⟨n1, m1⟩
  exact ⟨g, Growth.WhittakerTestVectors.same_trans s1 sg, i⟩

theorem ord_le (n : ℕ) (v : Pl ℚ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ pos φ₀ h₀ (φ : Fn n) (m a : ℕ) (μ : Measure (v.adicCompletion ℚ)) [μ.IsAddHaarMeasure] c,
    LocalZetaFunction.HasScalarZetaCoefficients v μ ⟨n, pos, φ₀, h₀⟩ c → LocalLevelBound.Ord c a → InCuspidalClass ⟨n, pos, φ₀, h₀⟩ φ → IsFixedByLocalSet v (princ v n m) φ → q v ^ a ≤ A ^ (m + 1) := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one ℚ
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.RankinSelbergHolomorphy.unif_ex v
  have q2 := (numberFieldPlaces_residueCard_holds ℚ).1 v
  have q0 : 0 < q v := by linarith
  refine ⟨((‖pv v D.val‖ + 1) * q v) ^ n, by positivity, fun pos φ₀ h₀ φ m a μ _ c gs o cl fx => ?_⟩
  have nt : ‖ϖ.val ^ (m + 1)‖ = (q v ^ (m + 1))⁻¹ := by rw [norm_pow, Proofs₂.TorusLaurentExpansion.nrm_unif adelic_analysis_basis_statement v hϖ, inv_pow]
  have := s_LevelFunctionalEquation_St_up ℚ v μ ⟨n, pos, φ₀, h₀⟩ c a φ (ϖ.val ^ (m + 1)) D hD gs o cl (fun κ hκ g => fx κ ⟨hκ.1, fun i j => ?_⟩ g)
    (pow_ne_zero _ ϖ.ne_zero) (nt.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) m.succ_ne_zero)))
  · refine this.trans ?_
    rw [nt, div_inv_eq_mul, pow_right_comm, mul_pow _ (q v) (m + 1)]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity)) n
    exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (norm_nonneg _)) m.succ_ne_zero)
  · have b := (hκ.2 i j).trans_eq nt
    refine (mul_le_mul b (pow_le_pow_right₀ (by linarith) m.le_succ) (by positivity) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

theorem lip {φ : AdelicBoundedContinuous ℚ (r + 1)} {A : ℝ} (s : IsSmoothVector₃ φ) (a : Growth.IsSobolevNormLe 1 1 A φ) :
    (∀ g, ‖φ g‖ ≤ A) ∧ ∀ g (x : GL (Fin (r + 1)) (EE ℚ)), ‖φ (g * jE x) - φ g‖ ≤ 4 * A * ‖x.val - 1‖ := by
  have b : ‖φ‖ ≤ A := a [] (by simp) (by simp)
  have b' : ∀ g, ‖φ g‖ ≤ A := fun g => (φ.norm_coe_le_norm g).trans b
  have A0 : 0 ≤ A := (norm_nonneg _).trans b
  refine ⟨b', fun g x => ?_⟩
  by_cases h : ‖x.val - 1‖ < 1 / 2
  · have := Growth.DerivativeNormBounds.near (Growth.s_lie ℚ) h 1 φ A s a
    rw [pow_one, pow_one] at this
    have c : ‖φ (g * jE x) - φ g‖ ≤ 2 * ‖x.val - 1‖ * A := (((RightTranslationOperator₂ (jE x) - 1 : AdelicBoundedContinuous ℚ (r + 1) →L[ℂ] AdelicBoundedContinuous ℚ (r + 1)) φ).norm_coe_le_norm g).trans this
    nlinarith [norm_nonneg (x.val - 1)]
  · nlinarith [norm_sub_le (φ (g * jE x)) (φ g), b' (g * jE x), b' g, not_lt.1 h]

end Vec

open Vec in
theorem s_vec (U : Main.Unramified ℚ) (hl : St_local) (hc : St_class) : St_vec := by
  intro r _
  have api := (hc (r + 1) (by omega)).1
  choose l hi using fun σ : Class (r + 1) => inf_ex σ (api σ)
  obtain ⟨co', th⟩ := Growth.WhittakerTestVectors.main ℚ U
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card (ℚ →+* ℂ) * (r + 1) := ⟨_, rfl⟩
  refine ⟨d + 1, fun σ i => cay (∑ τ, l σ τ) (3 * (i.val : ℂ)), fun β i hβ => ?_, fun S => ?_⟩
  · obtain ⟨β', b1, b2, b3⟩ := cayley hβ (3 * (i.val : ℂ))
    refine ⟨β', b1, b2, fun σ φ hφ => ?_⟩
    by_cases n0 : φ = 0
    · subst n0
      funext g
      simp [sm, zInf]
    obtain ⟨pos, h, e⟩ := (api σ).form φ n0 hφ
    exact b3 φ _ hφ.cont (Growth.Shift.wi (f := ⟨r + 1, pos, φ, h⟩) ((e φ).2 ⟨n0, hφ⟩) hφ.cont (hi σ φ pos h n0 hφ))
  obtain ⟨b, N, W, -, th⟩ := th r S (hl.un _)
  obtain ⟨𝒜, C, w, th⟩ := th 1 one_pos
  choose A A0 hA using ord_le (r + 1)
  obtain ⟨C', hC⟩ := exp_bound (4 * C 1) (∏ v ∈ S, A v) ((3 * d + 3 : ℝ) ^ d) (b + 1) (Finset.prod_nonneg fun v _ => A0 v) (by positivity)
  refine ⟨𝒜, C', ⟨w.cont, w.one, w.supp.imp fun K hK => ⟨hK.1, fun h a a' => ?_⟩⟩, fun σ m hσ => ?_⟩
  · obtain ⟨y, x, hx, _, u, -, e, -⟩ := hK.2 h a a'
    exact ⟨y, x, hx, u, e⟩
  obtain ⟨⟨φ₀, n0, m0, s0⟩, dep⟩ := hσ
  obtain ⟨pos, h₀, e⟩ := (api σ).form φ₀ n0 m0
  obtain ⟨⟨a, l', Cd'⟩, th⟩ := th pos φ₀ h₀ σ.sat fun v hv => σ.sph v φ₀ n0 m0 (s0 v hv)
  have Cd : Growth.Cond ⟨r + 1, pos, φ₀, h₀⟩ S a (l σ) := ⟨Cd'.fin, hi σ φ₀ pos h₀ n0 m0⟩
  obtain ⟨φ, cl, sh, ⟨M, hM, lv, sz⟩, -⟩ := th a (l σ) Cd
  obtain ⟨Q, hQ, z1, z2, z3⟩ : ∃ Q, C 1 * Growth.analyticConductor S a (l σ) 0 ^ (b + 1) = Q ∧ Real.exp (-ln M) ≤ Q ∧ Growth.IsSobolevNormLe 1 1 Q φ ∧
    1 ≤ Q * ‖whittakerFunction (n := r + 1) (⇑φ) 1‖ := ⟨_, rfl, sz 1⟩
  obtain ⟨p1, p2⟩ := lip sh.sm z2
  have c1 := Growth.one_le_analyticConductor S a (l σ) 0
  have cb : Growth.analyticConductor S a (l σ) 0 ≤ (∏ v ∈ S, A v) ^ (m + 1) * ((3 * d + 3 : ℝ) ^ d * size fun i : Fin (d + 1) => cay (∑ τ, l σ τ) (3 * (i.val : ℂ))) := by
    have cd : (∑ τ, l σ τ).card = d := by
      rw [Multiset.card_sum, Finset.sum_congr rfl fun τ _ => co'.card _ S a _ Cd τ, hd]
      simp
    have h1 := hs_le _ d cd
    simp only [Growth.analyticConductor, ofReal_zero, zero_mul, add_zero]
    refine mul_le_mul ?_ h1 (Multiset.prod_nonneg fun x hx => ?_) (pow_nonneg (Finset.prod_nonneg fun v _ => A0 v) _)
    · rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (zero_le_two.trans ((numberFieldPlaces_residueCard_holds ℚ).1 v)) _) fun v hv => ?_
      obtain ⟨μ, _, c, gs, o⟩ := Cd.fin v hv
      obtain ⟨ψ, n1, m1, fx⟩ := dep v hv
      exact hA v pos φ₀ h₀ ψ m (a v) μ c gs o ((e ψ).2 ⟨n1, m1⟩) fx
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
      positivity
  have fin := hC m _ _ (one_le_size _) (zero_le_one.trans c1) cb
  rw [mul_assoc, hQ] at fin
  have Q0 : 0 ≤ Q := (Real.exp_pos _).le.trans z1
  obtain ⟨η, -, mem⟩ := sh.mem
  refine ⟨φ, 4 * Q, ((e φ).1 cl).2, ⟨fun v hv => (mem.2.2 v hv).2.1, fun h a => ?_⟩, ⟨⟨M, hM, lv, by linarith⟩, fun g => by linarith [p1 g], p2⟩,
    z3.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), fin⟩
  have := sh.on h 1 a (map_one _) fun v _ => map_one _
  rwa [mul_one] at this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
