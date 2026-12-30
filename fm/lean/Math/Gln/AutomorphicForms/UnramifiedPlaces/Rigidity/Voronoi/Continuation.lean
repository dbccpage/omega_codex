import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.TestFormStatements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Voronoi.TwistedEulerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalTheory
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist intAt muAt FarRight FinOrder IsLocal IsStd placeNormNegPow pol eulerTw)
open Grand.Jacquet (realMat)
open VoronoiContinuation

theorem s_continued (hloc : St_local) (hhil : HilbertPeterssonConvolutionStatement) (hsob : SobolevTypeConvolutionSupBound) (hcl : St_class) (hkv : GodementJacquetKernelStatement) (hker : St_ker) (heu : St_euler) (ht : TamagawaIdentity)
    (hg : St_gauss) (hlow : St_low) (hinf : St_infty) (hfou : St_fourier) : St_continued := by
  intro r hr S c T hS hc hyp
  have H := hhil r hr
  have cl := (hcl r hr).1
  obtain ⟨C₀, c1, hden⟩ := op_den hr hloc cl hg
  refine ⟨C₀, c1, fun K Ω R hΩ => ?_⟩
  obtain ⟨β₀, hβ₀, fou⟩ := hfou r hr K.B (2 * (r + 1)) K.bump
  filter_upwards [hyp, hinf r hr β₀ hβ₀, eventually_ge_atTop (r + 3)] with A ⟨C₁, h₁⟩ ⟨C₂, N, h₂⟩ hA
  obtain ⟨C₃, h₃⟩ := hsob r hr β₀ Ω (1 / 2 - A) hβ₀ hΩ
  obtain ⟨C₄, h₄⟩ := fou |R| (1 / 2 - A) N
  choose US bS nS bS0 oS using fun v => op_S hr hloc H cl hlow (K.step v) R hA
  refine ⟨C₄ * (√|C₃| * |C₁| * |C₂| ^ (r + 1) * ∏ v ∈ S, bS v), fun y hy g hg F φ hF => ?_⟩
  have B := Arcs.ZetaIntegralContinuation.bump_archMatrixCharacter K.bump (lastCol y)
  have fin : {v | v ∉ S ∧ 1 < ‖fun i => pv v (y i)‖}.Finite :=
    (eventually_cofinite.1 (eventually_all.2 fun i => (adelic_analysis_basis_statement ℚ).ae (y i))).subset fun v hv h => hv.2.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).2 h)
  have off (v) (hv : v ∉ S ∪ fin.toFinset) : v ∉ S ∧ ‖fun i => pv v (y i)‖ ≤ 1 := by
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hv
    exact ⟨hv.1, not_lt.1 fun h => hv.2 ⟨hv.1, h⟩⟩
  let b (v : Pl ℚ) : ℝ := if v ∈ S then bS v else C₀ * ‖fun i => pv v (y i)‖ ^ ((r + 1) * A)
  have b0 (v) : 0 ≤ b v := by
    simp only [b]
    split_ifs
    exacts [bS0 v, by positivity]
  have eb : ∏ v ∈ S ∪ fin.toFinset, b v = (∏ v ∈ S, bS v) * (C₀ ^ rowOmega S y * den S y ^ ((r + 1) * A)) := by
    have m (v) (hv : v ∈ fin.toFinset) : v ∉ S ∧ 1 < ‖fun i => pv v (y i)‖ := fin.mem_toFinset.1 hv
    rw [Finset.prod_union (Finset.disjoint_right.2 fun v hv => (m v hv).1), rowOmega, Set.ncard_eq_toFinset_card _ fin, den,
      finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun v hv => ?_, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    · refine congrArg₂ _ (Finset.prod_congr rfl fun v hv => if_pos hv) (Finset.prod_congr rfl fun v hv => ?_)
      rw [if_neg (m v hv).1, max_eq_right (m v hv).2.le]
      exact if_neg (m v hv).1
    · refine fin.mem_toFinset.2 ⟨fun e => hv (if_pos e), not_le.1 fun e => hv ?_⟩
      simp only [max_eq_left e, ite_self]
  generalize hD : S ∪ fin.toFinset = D at off eb
  have SD : S ⊆ D := hD ▸ Finset.subset_union_left
  have loc (v : Pl ℚ) : ∃ U : Set (AdicGeneralLinear v r), Nice U ∧ (v ∉ D → U = KO v r) ∧ ∀ (τ : Class r) β γ, IsLocal v τ.al β γ → ∃ Y, IsContinuedLocalOperator τ U (kk S K c y v)
      (fun s => ∏ i ∈ Finset.range (r + 1), pol β (c i v * placeNormNegPow v s)) A (fun s' => if v ∈ D then b v * √(vol U) * ‖γ (placeNormNegPow v s')‖ ^ (r + 1) else 1) Y := by
    by_cases m : v ∈ S
    · have z (i) : c i v = 0 := norm_eq_zero.1 ((hc i v).trans (if_pos m))
      have e : kk S K c y v = fun x => K.κ v x * lastRowCharacter₂ (fun i => pv v (y i)) x := funext fun x => by rw [kk, if_pos m]
      refine ⟨US v, nS v, fun n => (n (SD m)).elim, fun τ β γ hl => ?_⟩
      have p : (fun s => ∏ i ∈ Finset.range (r + 1), pol β (c i v * placeNormNegPow v s)) = 1 := funext fun s => by simp [z, pol]
      simp only [e, p, b, if_pos m, if_pos (SD m)]
      exact oS v _ (fun i => (hy i).2 v m) τ β γ hl
    have u (i) : ‖c i v‖ = 1 := (hc i v).trans (if_neg m)
    have e : kk S K c y v = fun x => kv v (c · v) (r + 1) x * lastRowCharacter₂ (fun i => pv v (y i)) x := funext fun x => by rw [kk, if_neg m]
    by_cases d : v ∈ D
    · obtain ⟨U, n, h⟩ := hden v _ (fin.mem_toFinset.1 ((Finset.mem_union.1 (hD ▸ d)).resolve_left m)).2
      refine ⟨U, n, fun n => (n d).elim, fun τ β γ hl => ?_⟩
      simp only [e, b, if_neg m, if_pos d]
      exact h (c · v) A u hA τ β γ hl
    · refine ⟨_, ⟨open_K, subset_rfl, vol_K.symm ▸ one_pos⟩, fun _ => rfl, fun τ β γ hl => ?_⟩
      simp only [e, if_neg d]
      exact op_K hr H cl hkv ht (off v d).2 u A τ β γ hl
  choose U nU eU oU using loc
  have one (τ) (m : τ ∈ F) : ∃ (Λ : ℂ → ℂ) (Y : ℂ → Fn r) (σ : ℝ), FinOrder Λ ∧ Ent Y ∧ (∀ s, At' τ D U (Y s)) ∧
      (∀ s : ℂ, σ < s.re → Λ s * zInf (archMatrixCharacterTwist K.B (lastCol y)) s (Y s) g = zeta S K c (twist y g (φ τ)) (s + (r - 1) / 2)) ∧
      ∀ s : ℂ, s.re = 1 / 2 - A → Size τ D β₀ s (r + 1) N C₁ C₂ ((∏ v ∈ D, b v) * ∏ v ∈ D, √(vol (U v))) (Λ s) (Y s) (φ τ) := by
    obtain ⟨⟨ψ, pos, cu, hψ, tψ⟩, hφ⟩ := hF τ m
    obtain ⟨_, β, ei, ro, hl⟩ := Arcs.s_local Arcs.s_haar Arcs.s_class r pos τ.al ψ (((cl τ).arcs ψ).1.1 hψ) cu.ne
    choose γ hl using hl
    obtain ⟨Λ, L, fo, st, ⟨σ, hσ⟩, gr⟩ := (h₁ ⟨r, pos, ψ, cu⟩ β ei tψ ro).1
    obtain ⟨S₁, -, sp, -⟩ := (hloc.lvl r _ hφ.cont).1 hφ.lvl
    choose Y hY using fun v => oU v τ _ _ (hl v)
    obtain ⟨i1, i2, i3, i4⟩ := fold hY (fun v s => by
      have := b0 v
      split_ifs
      exacts [by positivity, zero_le_one]) hφ (D ∪ S₁).toList
    have sp' : SphOff (D ∪ S₁) (φ τ) := fun v hv => sp v fun e => hv (Finset.mem_union_right _ e)
    refine ⟨Λ, _, max σ (r + 3), fo, i2, fun s => ⟨(i1 s).1, fun v hv => ?_, fun v hv => (i1 s).2.1 v (Finset.mem_toList.2 (Finset.mem_union_left _ hv))⟩,
      fun s hs => ?_, fun s hs => ?_⟩
    · by_cases e : v ∈ D ∪ S₁
      · have := (i1 s).2.1 v (Finset.mem_toList.2 e)
        rwa [eU v hv] at this
      · exact (i1 s).2.2 v (fun n => e (Finset.mem_toList.1 n)) (sp' v e)
    · rw [max_lt_iff] at hs
      rw [hσ s hs.1, ← i3 s (by linarith)]
      exact far hr hkv heu ht hc hl hφ (SD.trans Finset.subset_union_left) (fun v hv => (off v fun e => hv (Finset.mem_union_left _ e)).2) sp' hs.2.le g
    · obtain ⟨s', a1, a2, a3⟩ := gr s hs
      refine ⟨‖L s'‖, ∏ v ∈ D, ‖γ v (placeNormNegPow v s')‖, norm_nonneg _, Finset.prod_pos fun v _ => g_pos hr hloc hlow hA (hl v) (a1.trans hs), a3, ?_, fun ξ f hf sf => ?_⟩
      · have := i4 s s' hs a1
        rwa [Finset.prod_map_toList, Finset.prod_ite_mem, Finset.union_inter_cancel_left, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow] at this
      · have := h₂ τ β γ L D f ξ s s' hl st hf (hS.mono SD) sf hs a1 a2
        rwa [norm_mul, norm_prod] at this
  choose! Λ Y σ o1 o2 o3 o4 o5 using one
  have t (τ) (m : τ ∈ F) := Arcs.ZetaIntegralContinuation.tame_zInf B (fun s => (o3 τ m s).1.cont) (o2 τ m)
  refine ⟨fun s => ∑ τ ∈ F, Λ τ s * zInf (archMatrixCharacterTwist K.B (lastCol y)) s (Y τ s) g, ⟨.fun_sum fun τ m => (o1 τ m).1.mul ((t τ m).1 g), fun x => order_sum F _ x fun τ m => ?_⟩,
    ⟨r + 1 + ∑ τ ∈ F, |σ τ|, fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨C, ρ, hC⟩ := (o1 τ m).2 x
    obtain ⟨E, hE⟩ := (t τ m).2 x
    refine ⟨C * E, ρ, fun s hs => ?_⟩
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul (hC s hs) (hE s hs g) (norm_nonneg _) ((norm_nonneg _).trans (hC s hs))
  · have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have p : 0 ≤ ∑ τ ∈ F, |σ τ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine Eq.trans (Finset.sum_congr rfl fun τ m => o4 τ m s ?_)
      (zeta_sum hr hker (fun i v hv => ((hc i v).trans (if_neg hv)).le) F (fun τ m => (hF τ m).2.toBc) g (by simp; linarith))
    linarith [le_abs_self (σ τ), Finset.single_le_sum (f := fun τ => |σ τ|) (fun _ _ => abs_nonneg _) m]
  · have fa := (nrm_sum H cl F fun τ m => has_smul (cl τ) (Λ τ s) (o3 τ m s).1).1
    have := h₄ (lastCol y) s _ g _ (norm_lastCol fun i => (hy i).1) hs fa.toBc fa.flat
      (bound H cl hβ₀ nU (Finset.prod_nonneg fun v _ => b0 v) (fun β' f a1 a2 a3 a4 a5 => h₃ β' s D U f a1 a2 hs a3 a4 a5 g hg) F fun τ m => ⟨(hF τ m).2, o3 τ m s, o5 τ m s hs⟩)
    obtain ⟨L, O⟩ := op_inf H B s
    rw [O.sum _ _ _ _ fun τ m => (o3 τ m s).1.toBc, Finset.sum_apply, eb] at this
    exact this.trans_eq (by ring)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
