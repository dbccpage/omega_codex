import Gln.Functoriality.SmallRank.PadicGroups.Steinberg.JacquetFiltration
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open Classical
section abs
variable {H V W : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {π : Representation ℂ H V} {J : Subgroup H}
def Sop (hs : Smooth π) (hc : IsCompact (J : Set H)) (g : H) : Module.End ℂ (fx π J) :=
  (ej hs hc ∘ₗ π g ∘ₗ Submodule.subtype _).codRestrict _ fun x => ej_mem_fx hs hc _
theorem Sop_val (hs : Smooth π) (hc : IsCompact (J : Set H)) (g x) : (Sop hs hc g x).1 = ej hs hc (π g x.1) := rfl
theorem hasChar {σ : Rp H} (hs : Smooth σ.π) {g c} (h : ∃ N ∈ 𝓝 (1 : H), ∀ (J : Subgroup H), IsOpen (J : Set H) →
    ∀ hc : IsCompact (J : Set H), (J : Set H) ⊆ N → FiniteDimensional ℂ (fx σ.π J) ∧ LinearMap.trace ℂ _ (Sop hs hc g) = c) :
    DefiniteUnitaryGroup.HasChar σ g c := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, fun J a b c => ?_⟩
  suffices k : ∀ Y : Submodule ℂ σ.Y, Y = fx σ.π J → FiniteDimensional ℂ Y ∧ ∃ T : Module.End ℂ Y, LinearMap.trace ℂ _ T = _ ∧
      ∀ x, (T x : σ.Y) - σ.π g x ∈ Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = σ.π k y - y} from
    k _ (Submodule.ext fun x => ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.1 j.2⟩)
  rintro _ rfl
  exact ⟨(h J a b c).1, _, (h J a b c).2, fun x => ej_sub_mem_cv hs b (σ.π g x.1)⟩
def tj (hs : Smooth π) (hc : IsCompact (J : Set H)) (g : H) (A : Submodule ℂ V) : ℂ := tau (Sop hs hc g) (A.comap (fx π J).subtype)
variable (hs : Smooth π) (hc : IsCompact (J : Set H)) (g : H) {A B : Submodule ℂ V}
theorem Sb_Sop_comap_fx (hA : Inv π A) : IsStableSubmodule₇ (Sop hs hc g) (A.comap (fx π J).subtype) := fun x hx =>
  ej_mem_of_invariant hs hc (fun j _ => hA j) (hA g _ hx)
variable [FiniteDimensional ℂ (fx π J)]
theorem tj_sup_add_tj_inf (hA : Inv π A) (hB : Inv π B) : tj hs hc g (A ⊔ B) + tj hs hc g (A ⊓ B) = tj hs hc g A + tj hs hc g B := by
  rw [tj, tj, tj, tj, ← tau_sup (Sb_Sop_comap_fx hs hc g hA) (Sb_Sop_comap_fx hs hc g hB), Submodule.comap_inf]
  congr 2
  refine le_antisymm (fun x hx => ?_) (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 hx
  exact Submodule.mem_sup.2 ⟨⟨_, ej_mem_fx hs hc a⟩, ej_mem_of_invariant hs hc (fun j _ => hA j) ha, ⟨_, ej_mem_fx hs hc b⟩,
    ej_mem_of_invariant hs hc (fun j _ => hB j) hb, Subtype.ext (by
      show ej hs hc a + ej hs hc b = _
      rw [← map_add, e]; exact ej_eq_self_of_mem_fx hs hc x.2)⟩
theorem trace_quotient_eq_tj_sub_tj_ker {σ : Representation ℂ H W} (hs' : Smooth σ) {T : V →ₗ[ℂ] W} (hT : Function.Surjective T) (e : EqOn π σ ⊤ T) :
    FiniteDimensional ℂ (fx σ J) ∧ LinearMap.trace ℂ _ (Sop hs' hc g) = tj hs hc g ⊤ - tj hs hc g (LinearMap.ker T) := by
  let TJ : fx π J →ₗ[ℂ] fx σ J := T.restrict fun x hx j hj => by rw [← e j x trivial, hx j hj]
  have sj : Function.Surjective TJ := fun y => by
    obtain ⟨x, hx⟩ := hT y.1
    exact ⟨⟨_, ej_mem_fx hs hc x⟩, Subtype.ext (by
      show T (ej hs hc x) = _
      rw [e.ej hs hc hs', hx, ej_eq_self_of_mem_fx hs' hc y.2])⟩
  have := Module.Finite.of_surjective TJ sj
  refine ⟨this, (tau_ker (S := Sop hs hc g) sj fun x => Subtype.ext ?_).trans ?_⟩
  · show T (ej hs hc (π g x.1)) = ej hs' hc (σ g (T x.1))
    rw [e.ej hs hc hs', e g _ trivial]
  · rw [tj, tj, Submodule.comap_top]
    congr 2; ext x; simp [TJ, Subtype.ext_iff]
end abs
section
variable {J : Subgroup (GG v n)} (ho : IsOpen (J : Set (GG v n))) (hc : IsCompact (J : Set (GG v n))) {g : GG v n}
include ho
theorem trace_eq_zero_of_not_conj_mem_parabolic {Q : Subgroup (GG v n)} (hB : weightParabolicGL v (m0 n) ≤ Q) (hg : ∀ j ∈ J, ∀ y, y * (g * j) * y⁻¹ ∉ Q)
    {A} (hA : Inv (XX v n) A) (hm : ∀ φ ∈ LeftInvariantFunctions₂ Q, IsStableSubmodule₇ (mulInducedTrivial φ) A) : tj smX hc g A = 0 := by
  have := fd_adm (admissible_inducedTrivialRep (v := v) (n := n)) ho
  obtain ⟨t, -, ht⟩ := chi_sum hB ho
  let e : _ → Module.End ℂ (fx (XX v n) J) := fun O => (mulInducedTrivial (chi hB ho O)).restrict fun f hf j hj =>
    Subtype.ext (funext fun x => by rw [XX_apply_val, mulInducedTrivial_apply, mulInducedTrivial_apply, ← XX_apply_val, ← XX_apply_val, hf j hj, indicator_mem_fixedVectors hB ho O j hj])
  refine tau_zero t e (Sb_Sop_comap_fx _ _ _ hA) (fun O x hx => hm _ (indicator_mem_parabolicInvariants _ _ _) _ hx)
    (fun x _ => Subtype.ext (by simpa [e] using ht x.1)) (fun O x => Subtype.ext (Subtype.ext (funext fun y => ?_)))
    fun O x => Subtype.ext (Subtype.ext (funext fun y => ?_))
  · show (chi hB ho O).1 y * ((chi hB ho O).1 y * _) = (chi hB ho O).1 y * _
    rcases indicator_eq_zero_or_one hB ho O y with h | h <;> simp [h]
  · show (if _ then 1 else 0) * (ej smX hc (XX v n g (mulInducedTrivial (chi hB ho O) x.1))).1 y = 0
    split_ifs with h
    · rw [ej_mem_of_invariant smX hc (A := FunctionsSupportedIn {y | DoubleCoset.mk Q J y ≠ O}) (fun j hj f hf y hy => hf _ (by simpa [mk_r hj] using hy))
        (fun y hy => ?_) y (by simpa), mul_zero]
      rw [XX_apply_val, mulInducedTrivial_apply, chi_val, if_neg, zero_mul]
      intro z
      obtain ⟨q, hq, j, hj, e⟩ := (CompatibilityTheory.DoubleCoset.eq _ _ _ _).1 ((not_not.1 hy).trans z.symm)
      exact hg _ (inv_mem hj) y (by rwa [← mul_assoc, e, mul_inv_cancel_right, mul_inv_cancel_right])
    · simp
omit ho
def AA (v : Pl F) (n k : ℕ) : Submodule ℂ (InducedTrivialRep v n) := ⨅ j, ⨅ _ : k ≤ j, LeftInvariantFunctions₂ (weightParabolicGL v (kj n j))
theorem mem_invariantsFiltration_iff {k f} : f ∈ AA v n k ↔ ∀ j, k ≤ j → f ∈ LeftInvariantFunctions₂ (weightParabolicGL v (kj n j)) := by simp [AA]
theorem invariantsFiltration_invariant (k) : Inv (XX v n) (AA v n k) := fun g f h => mem_invariantsFiltration_iff.2 fun j hj => Inv_XX_VP _ g f (mem_invariantsFiltration_iff.1 h j hj)
theorem AA_succ_inf_VP (k) : AA v n (k + 1) ⊓ LeftInvariantFunctions₂ (weightParabolicGL v (kj n k)) = AA v n k := Submodule.ext fun f => by
  rw [Submodule.mem_inf, mem_invariantsFiltration_iff, mem_invariantsFiltration_iff]
  exact ⟨fun h j hj => hj.eq_or_lt.elim (fun e => e ▸ h.2) (h.1 j), fun h => ⟨fun j hj => h j (by omega), h k le_rfl⟩⟩
theorem AA_pred_eq_top : AA v n (n - 1) = ⊤ := eq_top_iff.2 fun f _ => mem_invariantsFiltration_iff.2 fun j hj p hp =>
  (mem_V.1 f.2).2 p (P_le_B (by omega) hp)
def one (v : Pl F) (n : ℕ) : InducedTrivialRep v n := ⟨fun _ => 1, mem_V.2 ⟨smooth_of_eventually_rightTranslate_eq (.of_forall fun _ => rfl), fun _ _ _ => rfl⟩⟩
theorem eq_smul_one_of_mem_invariantsFiltration_zero {f} (h : f ∈ AA v n 0) : f = f.1 1 • one v n := Subtype.ext (funext fun g => by
  let H : Subgroup (GG v n) := ⟨⟨⟨{p | ∀ g, f.1 (p * g) = f.1 g}, fun a b g => by rw [mul_assoc, a, b]⟩, by simp⟩,
    fun {p} a g => by rw [← a, mul_inv_cancel_left]⟩
  simpa [one] using (gen_top (H := H) fun j p hp => mem_invariantsFiltration_iff.1 h j (Nat.zero_le _) p hp).ge (Subgroup.mem_top g) 1)
theorem Sb_mulV_VP_of_le {P Q : Subgroup (GG v n)} (h : P ≤ Q) {φ} (hφ : φ ∈ LeftInvariantFunctions₂ Q) : IsStableSubmodule₇ (mulInducedTrivial φ) (LeftInvariantFunctions₂ P) := fun f hf p hp g => by
  rw [mulInducedTrivial_apply, mulInducedTrivial_apply, hf p hp, hφ p (h hp)]
theorem tj_AA_sub_tj_AA_inf_SS {k φ} (hφ : φ ∈ LeftInvariantFunctions₂ (weightParabolicGL v (qk n k))) : ∀ i ≤ k, IsStableSubmodule₇ (mulInducedTrivial φ) (ParabolicInvariantSum v n i)
  | 0, _ => fun x h => by simp_all [ParabolicInvariantSum]
  | i + 1, h => (tj_AA_sub_tj_AA_inf_SS hφ i (by omega)).sup (Sb_mulV_VP_of_le (P_le_Q (by omega)) hφ)
include ho
theorem chain (hg : ∀ k, k + 1 < n → ∀ j ∈ J, ∀ y, y * (g * j) * y⁻¹ ∉ weightParabolicGL v (qk n k)) (k) (hk : k ≤ n - 1) :
    tj smX hc g (AA v n k) - tj smX hc g (AA v n k ⊓ ParabolicInvariantSum v n k) = (-1) ^ k := by
  have := fd_adm (admissible_inducedTrivialRep (v := v) (n := n)) ho
  induction k with
  | zero =>
    let o : fx (XX v n) J := ⟨one v n, fun _ _ => rfl⟩
    rw [ParabolicInvariantSum, inf_bot_eq, tj, tj, Submodule.comap_bot, Submodule.ker_subtype, tau_bot, sub_zero, pow_zero,
      ← tau_line (S := Sop smX hc g) (x := o) (fun e => one_ne_zero (congrArg (fun x => x.1.1 1) e))
        (Subtype.ext (ej_eq_self_of_mem_fx smX hc o.2))]
    congr 1
    exact le_antisymm (fun f hf => Submodule.mem_span_singleton.2 ⟨_, Subtype.ext (eq_smul_one_of_mem_invariantsFiltration_zero hf).symm⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem_invariantsFiltration_iff.2 fun _ _ _ _ _ => rfl))
  | succ k ih =>
    have sA : ∀ φ ∈ LeftInvariantFunctions₂ (weightParabolicGL v (qk n k)), IsStableSubmodule₇ (mulInducedTrivial φ) (AA v n (k + 1)) := fun φ hφ f hf =>
      mem_invariantsFiltration_iff.2 fun j hj => Sb_mulV_VP_of_le (P_le_Q (by omega)) hφ f (mem_invariantsFiltration_iff.1 hf j hj)
    have i : Inv (XX v n) (AA v n (k + 1) ⊓ ParabolicInvariantSum v n k) := fun g x h => ⟨invariantsFiltration_invariant _ g x h.1, parabolicInvariantSum_invariant _ g x h.2⟩
    have z := trace_eq_zero_of_not_conj_mem_parabolic ho hc (B_le_Q k) (hg k (by omega)) i fun φ hφ f hf => ⟨sA φ hφ f hf.1, tj_AA_sub_tj_AA_inf_SS hφ k le_rfl f hf.2⟩
    have := tj_sup_add_tj_inf smX hc g i (invariantsFiltration_invariant k)
    rw [z, show AA v n (k + 1) ⊓ ParabolicInvariantSum v n k ⊓ AA v n k = AA v n k ⊓ ParabolicInvariantSum v n k by
      rw [← AA_succ_inf_VP k]; ac_rfl] at this
    rw [trace_eq_zero_of_not_conj_mem_parabolic ho hc (B_le_Q k) (hg k (by omega)) (invariantsFiltration_invariant _) sA, ParabolicInvariantSum, distrib (invariantsFiltration_invariant _) (parabolicInvariantSum_invariant _) (Inv_XX_VP _), AA_succ_inf_VP,
      pow_succ, ← ih (by omega)]
    linear_combination -this
end
theorem ell {g : GG v n} (h : Irreducible g.val.charpoly) : ∀ᶠ j in 𝓝 (1 : GG v n), ∀ k, k + 1 < n →
    ∀ y, y * (g * j) * y⁻¹ ∉ weightParabolicGL v (qk n k) := by
  refine ((eventually_all_finite (Set.finite_lt_nat n) (p := fun k j => k + 1 < n → ∀ y, y * (g * j) * y⁻¹ ∉ weightParabolicGL v (qk n k))).2
    fun k _ => ?_).mono fun j a k hk => a k (by simp only [Set.mem_setOf_eq]; omega) hk
  by_cases hk : k + 1 < n
  swap
  · exact .of_forall fun _ h => absurd h hk
  refine ((integralGLSubgroup_compact (v := v) (ι := Fin n)).eventually_forall_of_forall_eventually (x₀ := (1 : GG v n))
    (P := fun j y => y * (g * j) * y⁻¹ ∉ weightParabolicGL v (qk n k)) fun y _ => ?_).mono fun j a _ y hy => ?_
  · refine (show Continuous fun z : GG v n × GG v n => z.2 * (g * z.1) * z.2⁻¹ by fun_prop).continuousAt.eventually_mem
      (isClosed_weightParabolicGL.isOpen_compl.mem_nhds fun hy => ?_)
    rw [mul_one] at hy
    have e := charpoly_units_conj y g.val
    have b : (y * g * y⁻¹).val.BlockTriangular fun a : Fin n => decide (k < a) := fun a b l => hy a b (by
      simp only [Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq] at l
      simp only [qk]; split_ifs <;> omega)
    have im : Finset.univ.image (fun a : Fin n => decide (k < a)) = {false, true} := by
      ext b; cases b <;> simp
      exacts [⟨⟨0, by omega⟩, by simp⟩, ⟨⟨k + 1, hk⟩, by simp⟩]
    rw [← e, show y.val * g.val * y.val⁻¹ = (y * g * y⁻¹).val by simp, b.charpoly, im, Finset.prod_pair (by simp)] at h
    rcases h.isUnit_or_isUnit rfl with u | u <;> have := natDegree_eq_zero_of_isUnit u <;>
      rw [charpoly_natDegree_eq_dim, Fintype.card_eq_zero_iff] at this
    exacts [this.false ⟨⟨0, by omega⟩, by simp⟩, this.false ⟨⟨k + 1, hk⟩, by simp⟩]
  · obtain ⟨p, k', h1, h2, rfl⟩ := iwasawa_parabolicGL (m0 n) y
    refine a k' h2 ?_
    have := mul_mem (mul_mem (inv_mem (B_le_Q k h1)) hy) (B_le_Q k h1)
    convert this using 1; group
theorem char_st {ρ : Rp (GG v n)} {T : InducedTrivialRep v n →ₗ[ℂ] ρ.Y} (gd : ρ.Good) (hT : Function.Surjective T) (e : EqOn (XX v n) ρ.π ⊤ T)
    {g : GG v n} (h : Irreducible g.val.charpoly) : ∃ N ∈ 𝓝 (1 : GG v n), ∀ (J : Subgroup (GG v n)), IsOpen (J : Set (GG v n)) →
    ∀ hc : IsCompact (J : Set (GG v n)), (J : Set (GG v n)) ⊆ N → FiniteDimensional ℂ (fx ρ.π J) ∧
      LinearMap.trace ℂ _ (Sop gd.1 hc g) = (-1) ^ (n - 1) := by
  refine ⟨_, ell h, fun J ho hc hN => ?_⟩
  have := fd_adm (admissible_inducedTrivialRep (v := v) (n := n)) ho
  have k := chain ho hc (fun k hk j hj => hN hj k hk) _ le_rfl
  rw [AA_pred_eq_top, top_inf_eq, ← ker_eq gd.2 hT e] at k
  exact (trace_quotient_eq_tj_sub_tj_ker smX hc g gd.1 hT e).imp_right (·.trans k)
theorem quo_V {ρ : Rp (GG v n)} (q : Quo (ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv _) fun i : Fin n => -AutomorphicRepresentationsGL.rhoB n i) ρ) :
    ∃ T : InducedTrivialRep v n →ₗ[ℂ] ρ.Y, Function.Surjective T ∧ EqOn (XX v n) ρ.π ⊤ T := by
  obtain ⟨T, a, b⟩ := q
  have act1 : ∀ l y, Lc.act (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv (GLv _ v)) (fun i : Fin n => -AutomorphicRepresentationsGL.rhoB n i) l y = y := fun l y => by
    have : ∀ i : Fin n, -AutomorphicRepresentationsGL.rhoB n i + (AutomorphicRepresentationsGL.borel n).rho i = 0 := fun i => by
      have := i.2
      simp only [rhoB, Blocks.rho, AutomorphicRepresentationsGL.borel, id, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    simp [Lc.act, this, AutomorphicRepresentationsGL.triv]
  let ε := PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ
  let I : InducedTrivialRep v n →ₗ[ℂ] (GG v n → ⨂[ℂ] _ : Fin n, ℂ) := ε.symm.toLinearMap.compLeft _ ∘ₗ Submodule.subtype _
  have hI : ∀ f, I f ∈ ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun _ => AutomorphicRepresentationsGL.triv _) fun i : Fin n => -AutomorphicRepresentationsGL.rhoB n i := fun f => Lc.mem_I.2
    ⟨smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 smX f).mono fun j e => show I (XX v n j f) = I f by rw [e]), fun l p g h => by
      rw [act1]; exact congrArg ε.symm ((mem_V.1 f.2).2 p (fun a b e => h.1 a b (by simpa [m0, AutomorphicRepresentationsGL.borel] using e)) g)⟩
  refine ⟨T ∘ₗ I, fun y => ?_, fun g f _ => b g _ (hI f)⟩
  obtain ⟨φ, hφ, rfl⟩ := a.ge (Submodule.mem_top (x := y))
  obtain ⟨h1, h2⟩ := Lc.mem_I.1 hφ
  refine ⟨⟨fun g => ε (φ g), mem_V.2 ⟨smooth_of_eventually_rightTranslate_eq (mem_of_superset (h1.mem_nhds (by simp [rt])) fun j e => funext fun g =>
    congrArg ε (congrFun e g)), fun p hp g => ?_⟩⟩, congrArg T (funext fun g => ε.symm_apply_apply _)⟩
  obtain ⟨m, u, hu, rfl⟩ := (lv (v := v) (AutomorphicRepresentationsGL.borel n)).dec hp
  rw [h2 _ _ g (mul_one m ▸ ((AutomorphicRepresentationsGL.borel n).hasLeviComponent_levi m).mul (Blocks.hasLeviComponent_one_iff.2 hu) :), act1]
end LocalCoefficients.SteinbergJacquetFiltration
