import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Recurrence.WhittakerStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.EulerFactorization.FactorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.MaximalCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.LocalSphericalUniqueness

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {t : v.adicCompletion k}

def DominantMonoidGenerator (n : ℕ) (ϖ : (v.adicCompletion k)ˣ) (j : Fin (n + 2)) : GL (Fin n) (v.adicCompletion k) := if j.val ≤ n then blockScalarDiagonal j ϖ else blockScalarDiagonal n ϖ⁻¹

theorem dominantMonoidGenerator_of_le (ϖ : (v.adicCompletion k)ˣ) {i : ℕ} (h : i ≤ n) : DominantMonoidGenerator n ϖ ⟨i, by omega⟩ = blockScalarDiagonal i ϖ := if_pos h

theorem dominant_of_mem_closure_range_Ug (hm : St_mat) {ϖ : (v.adicCompletion k)ˣ} (h : ‖ϖ.val‖ ≤ 1) : ∀ a ∈ Submonoid.closure (Set.range (DominantMonoidGenerator n ϖ)), IsDominantDiagonal₆ a := fun a ha => by
  induction ha using Submonoid.closure_induction with
  | mem _ h' =>
    obtain ⟨j, rfl⟩ := h'
    unfold DominantMonoidGenerator
    split_ifs
    · exact dominant_dia_of_norm_le_one hm _ (Or.inl h)
    · exact dominant_dia_of_norm_le_one hm _ (Or.inr le_rfl)
  | one => exact ⟨1, Units.ext (by simp [dg]), fun _ _ _ => le_rfl⟩
  | mul _ _ _ _ h1 h2 => exact h1.mul hm h2

theorem IsDominantDiagonal₆.comm (hm : St_mat) {a a' : GL (Fin n) (v.adicCompletion k)} (ha : IsDominantDiagonal₆ a) (ha' : IsDominantDiagonal₆ a') : Commute a a' := by
  obtain ⟨s, rfl, -⟩ := ha
  obtain ⟨s', rfl, -⟩ := ha'
  show _ * _ = _ * _
  rw [← (hm _ n).dg.1, ← (hm _ n).dg.1, mul_comm]

theorem partialScalar_pow₂ (hm : St_mat) (i : ℕ) (z : (v.adicCompletion k)ˣ) (j : ℕ) : (blockScalarDiagonal i z : GL (Fin n) _) ^ j = blockScalarDiagonal i (z ^ j) := by
  induction j with
  | zero => exact Units.ext (by simp [blockScalarDiagonal])
  | succ j ih =>
    rw [pow_succ, ih, (hm _ n).dg.2.2.1, (hm _ n).dg.2.2.1, (hm _ n).dg.2.2.1, ← (hm _ n).dg.1]
    congr 1; funext a; simp only [Pi.mul_apply]; split_ifs <;> simp [pow_succ]

theorem anti_mem (hm : St_mat) (ϖ : (v.adicCompletion k)ˣ) (l : Fin n → ℤ) (hl : Antitone l) : dg (fun a => ϖ ^ l a) ∈ Submonoid.closure (Set.range (DominantMonoidGenerator n ϖ)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, |l a| ≤ N := ⟨∑ a, (l a).natAbs, fun a => by
    rw [← Int.natCast_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun a => (l a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have key : ∀ (m : ℕ) (l : Fin n → ℤ), Antitone l → (∀ a, -(N : ℤ) ≤ l a ∧ l a ≤ -N + m) → dg (fun a => ϖ ^ l a) ∈ Submonoid.closure (Set.range (DominantMonoidGenerator n ϖ)) := fun m => by
    induction m with
    | zero =>
      intro l _ h
      have : dg (fun a => ϖ ^ l a) = DominantMonoidGenerator n ϖ (Fin.last _) ^ N := by
        rw [DominantMonoidGenerator, if_neg (by simp), partialScalar_pow₂ hm, (hm _ n).dg.2.2.1]
        congr 1; funext a
        rw [if_pos a.2, show l a = -N by have := h a; omega]; simp
      rw [this]; exact pow_mem (Submonoid.subset_closure (Set.mem_range_self _)) _
    | succ m ih =>
      intro l hl h
      obtain ⟨i, hi, hi'⟩ : ∃ i ≤ n, ∀ a : Fin n, a.val < i ↔ -N + m < l a := by
        by_cases hx : ∃ a, l a ≤ -N + m
        · obtain ⟨a, ha, ha'⟩ := (wellFounded_lt (α := Fin n)).has_min {a | l a ≤ -N + m} hx
          refine ⟨a, a.2.le, fun b => ⟨fun hb => not_le.1 fun h => ha' b h hb, fun hb => not_le.1 fun h => ?_⟩⟩
          have := hl (show a ≤ b from h)
          have : l a ≤ -N + m := ha
          omega
        · exact ⟨n, le_rfl, fun a => ⟨fun _ => not_le.1 fun h => hx ⟨a, h⟩, fun _ => a.2⟩⟩
      have : dg (fun a => ϖ ^ l a) = dg (fun a => ϖ ^ min (l a) (-N + m)) * DominantMonoidGenerator n ϖ ⟨i, by omega⟩ := by
        rw [dominantMonoidGenerator_of_le ϖ hi, (hm _ n).dg.2.2.1, ← (hm _ n).dg.1]
        congr 1; funext a
        have := h a
        have := hi' a
        simp only [Pi.mul_apply]
        split_ifs with h1
        · rw [← _root_.zpow_add_one]; congr 1; omega
        · rw [mul_one]; congr 1; omega
      rw [this]
      exact mul_mem (ih _ (hl.min antitone_const) fun a => by have := h a; omega) (Submonoid.subset_closure (Set.mem_range_self _))
  exact key (2 * N) l hl fun a => by have := abs_le.1 (hN a); omega

theorem ord (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (x : (v.adicCompletion k)ˣ) : ∃ j : ℤ, ‖(x / ϖ ^ j).val‖ = 1 := by
  have h0 : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  refine ⟨-(Valued.v x.val).log, ?_⟩
  have := (((hb k).nrm v x.val).2.1 (-(Valued.v x.val).log)).1 (by rw [neg_neg, WithZero.exp_log h0])
  have hq := q_gt v
  rw [Units.val_div_eq_div_val, norm_div, this, Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb v h, _root_.inv_zpow', div_self (by positivity)]

theorem cartan (hb : St_bas) (C : AdelicGLComponentProperties k n) (hm : St_mat) (hcar : LocalCartanDecomposition) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (g : GL (Fin n) (v.adicCompletion k)) :
    ∃ x ∈ KO v n, ∃ x' ∈ KO v n, ∃ a ∈ Submonoid.closure (Set.range (DominantMonoidGenerator n ϖ)), g = x * a * x' := by
  obtain ⟨x, hx, x', hx', s, rfl⟩ := hcar k v n g
  choose l hl using fun a => ord hb h (s a)
  let σ := Tuple.sort fun a => -l a
  have e : dg s = dg (fun a => s a / ϖ ^ l a) * dg fun a => ϖ ^ l a := by
    rw [← (hm _ n).dg.1]; congr 1; funext a; simp
  refine ⟨x * dg (fun a => s a / ϖ ^ l a) * (pm σ)⁻¹, mul_mem (mul_mem hx (MirabolicFactorization.diagonalUnits_mem_maximalCompact C v _ hl)) (inv_mem (permMatrix_mem_integralGL₄ C σ)), pm σ * x', mul_mem (permMatrix_mem_integralGL₄ C σ) hx',
    _, anti_mem hm ϖ (l ∘ σ) fun a b hab => neg_le_neg_iff.1 (Tuple.monotone_sort (fun a => -l a) hab), ?_⟩
  rw [show (fun j => ϖ ^ (l ∘ σ) j) = (fun j => ϖ ^ l j) ∘ σ from rfl, ← permMatrix_conj_diagonal₂, e]; group

theorem exists_monic_recurrence_partialScalar (ha : FiniteTemperedness.St_alg) (hb : St_bas) (C : AdelicGLComponentProperties k n) (hm : St_mat) (hcar : LocalCartanDecomposition) (hg : IwahoriForms.St_g1) (hF : AdicCompletionProperMeasure) {ϖ : (v.adicCompletion k)ˣ} (h : LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t) :
    ∃ (d : ℕ) (P : Pts (KlS (hb k) C v t)), ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GL (Fin n) (v.adicCompletion k) →* Module.End ℂ V), ∃ e, IsFixedVectorProjection₂ P ρ e ∧
      ∀ φ, FiniteDimensional ℂ ↥(Sp ρ φ ⊓ FixedVectorSubmodule (KlS (hb k) C v t) ρ) → (∀ ψ ∈ Sp ρ φ ⊓ FixedVectorSubmodule (KlS (hb k) C v t) ρ, ψ ≠ 0 → φ ∈ Sp ρ ψ) → ∀ i ≤ n, ∃ p : ℂ[X], p.Monic ∧ p.natDegree = d ∧
        ∀ ψ ∈ Sp ρ φ ⊓ FixedVectorSubmodule (KlS (hb k) C v t) ρ, ∑ j ∈ Finset.range (d + 1), p.coeff j • e (ρ (blockScalarDiagonal i ϖ ^ j) ψ) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := (hF k v).1
  have hK := ZonalSphericalFunction.isCompact_integralGL₈ C v
  have o := isOpen_congruenceSubgroup₄ (hb k) C v h2
  have hϖ : ‖ϖ.val‖ ≤ 1 := by rw [nrm_unif hb v h1]; exact inv_le_one_of_one_le₀ (q_gt v).le
  obtain ⟨P, hP⟩ := hecke (KlS (hb k) C v t) fun g => by
    have : CompactSpace (KlS (hb k) C v t) := isCompact_iff_compactSpace.1 (hK.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o) fun x hx => hx.1)
    let N := ((KlS (hb k) C v t).comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf (KlS (hb k) C v t)
    have o' : IsOpen (N : Set (KlS (hb k) C v t)) := o.preimage (f := fun y : KlS (hb k) C v t => g⁻¹ * y.1 * g⁻¹⁻¹) ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    have := Subgroup.quotient_finite_of_isOpen _ o'
    refine ⟨N, Subgroup.finiteIndex_of_finite_quotient, fun y hy => ?_⟩
    have : g⁻¹ * y.1 * g⁻¹⁻¹ ∈ KlS (hb k) C v t := hy
    rwa [inv_inv] at this
  have : ((KlS (hb k) C v t).subgroupOf (KO v n)).FiniteIndex := ⟨congruenceSubgroup_relIndex_ne_zero (hb k) C v h2 hK⟩
  obtain ⟨I, ⟨E⟩⟩ := Finite.exists_equiv_fin (KO v n ⧸ (KlS (hb k) C v t).subgroupOf (KO v n))
  have hU : ∀ a, IsDominantDiagonal₆ (DominantMonoidGenerator n ϖ a) := fun a => dominant_of_mem_closure_range_Ug hm hϖ _ (Submonoid.subset_closure ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ := bern (K := KlS (hb k) C v t) ha (KO v n) (fun x hx y hy => kl_normal (hb k) C hx hy) (fun a => ((E.symm a).out : KO v n)) (fun x hx => by
      obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul ((KlS (hb k) C v t).subgroupOf (KO v n)) ⟨x, hx⟩
      refine ⟨E (QuotientGroup.mk ⟨x, hx⟩), (y.1.1)⁻¹, inv_mem y.2, ?_⟩
      rw [E.symm_apply_apply, hy]; simp)
    (DominantMonoidGenerator n ϖ) (fun a b => (hU a).comm hm (hU b)) (fun a ha a' ha' => dom (hb k) C hm hg h3 (dominant_of_mem_closure_range_Ug hm hϖ a ha) (dominant_of_mem_closure_range_Ug hm hϖ a' ha')) (cartan hb C hm hcar h1)
  refine ⟨d, P, fun V _ _ ρ => ?_⟩
  obtain ⟨e, he⟩ := hP V ρ
  refine ⟨e, he, fun φ f s i hi => ?_⟩
  rw [← dominantMonoidGenerator_of_le ϖ hi]
  exact hd P V ρ e he φ f s _

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
