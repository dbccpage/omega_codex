import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightsOfNormalSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.CharacterTwist

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.U1 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Polynomial
open Classical
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F]

theorem finsum_coset_const_eq_relIndex_mul (N N' : Subgroup F) (hN : IsOpen (N : Set F)) (hN' : IsOpen (N' : Set F)) (h : N' ≤ N) (d : F) (a : ℂ_[p]) :
    ∑ᶠ _q ∈ {q : F ⧸ N' | d⁻¹ * Quotient.out q ∈ N}, a = (N'.relIndex N : ℂ_[p]) * a := by
  have : Finite (N ⧸ N'.subgroupOf N) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ N N' hN hN'
  let _ : Fintype (N ⧸ N'.subgroupOf N) := Fintype.ofFinite _
  obtain ⟨f, hfdef⟩ : ∃ f : N ⧸ N'.subgroupOf N → F ⧸ N',
      ∀ x, f x = ((d * ((Quotient.out x : N) : F) : F) : F ⧸ N') := ⟨_, fun _ => rfl⟩
  have hf : Function.Injective f := by
    intro x1 x2 hx
    rw [hfdef, hfdef] at hx
    have h1 := QuotientGroup.eq.1 hx
    rw [← QuotientGroup.out_eq' x1, ← QuotientGroup.out_eq' x2]
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using h1
  have hfout : ∀ x, (Quotient.out (f x))⁻¹ * (d * ((Quotient.out x : N) : F)) ∈ N' := fun x =>
    QuotientGroup.eq.1 ((QuotientGroup.out_eq' (f x)).trans (hfdef x))
  have hrange : Set.range f = {q : F ⧸ N' | d⁻¹ * Quotient.out q ∈ N} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      show d⁻¹ * Quotient.out (f x) ∈ N
      have : d⁻¹ * Quotient.out (f x) = ((Quotient.out x : N) : F) *
          ((Quotient.out (f x))⁻¹ * (d * ((Quotient.out x : N) : F)))⁻¹ := by group
      rw [this]
      exact N.mul_mem (Quotient.out x).2 (N.inv_mem (h (hfout x)))
    · intro hq
      refine ⟨QuotientGroup.mk (⟨d⁻¹ * Quotient.out q, hq⟩ : N), ?_⟩
      rw [hfdef]
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.2
      have hk2 := QuotientGroup.eq.1 (QuotientGroup.out_eq'
        (QuotientGroup.mk (⟨d⁻¹ * Quotient.out q, hq⟩ : N) : N ⧸ N'.subgroupOf N))
      rw [Subgroup.mem_subgroupOf] at hk2
      simpa [mul_assoc] using hk2
  rw [← hrange, finsum_mem_range hf, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

theorem eval_lagrange_basis_intCast (S : Finset ℤ) (k j : ℤ) (hj : j ∈ S) : (u1_P p S k).eval (j : ℂ_[p]) = if k = j then 1 else 0 := by
  unfold u1_P
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (Finset.mem_insert_self _ _)
  · exact Lagrange.eval_basis_of_ne (v := id) (fun e => h (Int.cast_injective e))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))

theorem isotypic_finrank_of_traces_key (V M : Subgroup F) (hVo : IsOpen (V : Set F)) (hMo : IsOpen (M : Set F)) (hMn : M.Normal)
    (ψ : V →* ℂ_[p]ˣ) (hψ : ∀ m : V, (m : F) ∈ M → ψ m = 1) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M)]
    (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (S : Finset ℤ) (hS : aeval Th (∏ j ∈ S, (X - C (j : ℂ_[p]))) = 0) (k : ℤ)
    (c' : F → Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hc' : ∀ x, CSpecC p M x (c' x)) (hcom : ∀ x, Commute Th (c' x)) (δ : ℂ_[p])
    (hoff0 : ∀ d ∉ M, LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval Th (u1_P p S k) * c' d) = δ) :
    (M.relIndex V : ℂ_[p]) ≠ 0 ∧ (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
      (M.relIndex V : ℂ_[p])⁻¹ * ((Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) +
        δ * ((if ψ = 1 then (M.relIndex V : ℂ_[p]) else 0) - 1)) := by
  have : Finite (V ⧸ M.subgroupOf V) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ V M hVo hMo
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  obtain ⟨p1, -, ptr⟩ := u1_proj p Th _ k hS
  have hE := u1_eproj p Th _ k hS p1
  have hce : ∀ x, Commute (aeval Th (u1_P p S k)) (c' x) :=
    fun x => u1_comm_aeval p Th (c' x) (hcom x) _
  have hcA : Commute (aeval Th (u1_P p S k))
      (u1_avg p M V ψ c') := by
    unfold u1_avg
    exact (Commute.sum_right _ _ _ fun x _ => (hce _).smul_right _).smul_right _
  have key : (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V ψ :
          Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
        (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p])⁻¹ * ∑ x : V ⧸ M.subgroupOf V,
          (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
            LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
              (aeval Th (u1_P p S k) *
                c' ((Quotient.out x : V) : F)) := by
    rw [← u1_trace_inf p _ _ _ _ hE (u1_avg_proj p M V hMn ψ hψ c' hc') hcA]
    unfold u1_avg
    rw [mul_smul_comm, map_smul, Finset.mul_sum, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hout : ∀ x : V ⧸ M.subgroupOf V, x ≠ 1 → ((Quotient.out x : V) : F) ∉ M := by
    intro x hx hmem
    apply hx
    rw [← QuotientGroup.out_eq' x]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hmem)
  have hoff : ∀ x : V ⧸ M.subgroupOf V, x ≠ 1 →
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
          (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) =
        δ :=
    fun x hx => hoff0 _ (hout x hx)
  have hone : (((Quotient.out (1 : V ⧸ M.subgroupOf V)) : V) : F) ∈ M := by
    have h := QuotientGroup.out_eq' (1 : V ⧸ M.subgroupOf V)
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h)
  have hon : LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
      (aeval Th (u1_P p S k) *
        c' ((Quotient.out (1 : V ⧸ M.subgroupOf V) : V) : F)) =
        (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) := by
    rw [conjPullback_eq_one_of_mem p M _ hone _ (hc' _), mul_one, ptr]
  have hψone : ψ (Quotient.out (1 : V ⧸ M.subgroupOf V)) = 1 := hψ _ hone
  have hchi : ∀ (w : V) (x : V ⧸ M.subgroupOf V),
      ψ (Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V))) =
        ψ (Quotient.out x) * ψ w := by
    intro w x
    rw [← map_mul]
    symm
    apply u1_chi_coset p M V ψ hψ
    have e1 : (QuotientGroup.mk (Quotient.out x * w) : V ⧸ M.subgroupOf V) =
        Quotient.out (x * (QuotientGroup.mk w : V ⧸ M.subgroupOf V)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    exact QuotientGroup.eq.1 e1
  have horth : ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) =
      if ψ = 1 then (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) else 0 := by
    split_ifs with hψ1
    · rw [hψ1]
      simp
    · obtain ⟨w, hw⟩ : ∃ w : V, ψ w ≠ 1 := by
        by_contra h
        push Not at h
        exact hψ1 (MonoidHom.ext fun w => by simpa using h w)
      have hre := Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk w : V ⧸ M.subgroupOf V))
        (fun x => (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
      simp only [Equiv.coe_mulRight, hchi w, mul_inv, Units.val_mul] at hre
      rw [← Finset.sum_mul] at hre
      have hne : (((ψ w)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ≠ 1 := by
        intro h
        apply hw
        rw [Units.val_eq_one, inv_eq_one] at h
        exact h
      have h3 : (∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) *
          ((((ψ w)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1) = 0 := by
        rw [mul_sub, mul_one, hre, sub_self]
      exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
  have hsplit : ∑ x : V ⧸ M.subgroupOf V, (((ψ (Quotient.out x))⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) *
        LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M)
          (aeval Th (u1_P p S k) * c' ((Quotient.out x : V) : F)) =
      (Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p])) : ℂ_[p]) +
        δ *
          ((if ψ = 1 then (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) else 0) - 1) := by
    rw [← horth, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V ⧸ M.subgroupOf V)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : V ⧸ M.subgroupOf V))]
    rw [hon, hψone, inv_one, Units.val_one, one_mul, add_sub_cancel_left, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hoff x (Finset.ne_of_mem_erase hx), mul_comm]
  rw [hsplit] at key
  have hcard : (Fintype.card (V ⧸ M.subgroupOf V) : ℂ_[p]) = (M.relIndex V : ℂ_[p]) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [← hcard]
  exact ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero, key⟩

variable [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

def traceFormulaOnNormal (ρ : H0 →* MulAut F) (O : Subgroup F) : Prop := IsOpen (O : Set F) ∧ O.Normal ∧ FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p O) ∧
  ∃ Th, ThSpec p ρ O Th ∧ ∀ d ∉ O, ∀ c, CSpecC p O d c → ∀ P : ℂ_[p][X],
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p O) (aeval Th P * c) = P.eval 0 + P.eval 1

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem senOperator_unique_commute_conj_aeval_eq_zero (hG : openSubgroupHomologyHodgeTate p H0 F ρ) (hA : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (L : Subgroup F)
    (hL : IsOpen (L : Set F)) (hn : L.Normal) [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p L)] (T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p L)) (hT : ThSpec p ρ L T) :
    (∀ T', ThSpec p ρ L T' → T' = T) ∧ (∀ d, Commute T (th_conj L hn d)) ∧
      ∃ S : Finset ℤ, aeval T (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0 := by
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := th_basis ρ hG L hL
  exact ⟨fun T' h => th_unique ρ L bs w H hH hHH0 hK hw T' T h hT,
    fun d => th_comm ρ hA hH0 L hn hL bs w H hH hHH0 hK hw d T _ hT (th_conj_spec L hn d),
    ⟨Finset.univ.image w, th_poly ρ L bs w H hH hHH0 hK hw T hT⟩⟩

omit [T2Space F] [TotallyDisconnectedSpace F] in
theorem trace_aeval_mul_conj_eq_eval_zero_add_eval_one (hG : openSubgroupHomologyHodgeTate p H0 F ρ) (hA : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (O M : Subgroup F)
    (hO : traceFormulaOnNormal ρ O) (h : O ≤ M) (hM : IsOpen (M : Set F)) (hn : M.Normal) (T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)) (hT : ThSpec p ρ M T) :
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) ∧ ∀ d ∉ M, ∀ P : ℂ_[p][X],
      LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval T P * th_conj M hn d) = P.eval 0 + P.eval 1 := by
  obtain ⟨oo, on, fd, Th, hTh, tr⟩ := hO
  have fM : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) := Module.Finite.of_injective _ (restrictContinuousHoms_injective p M O h hM oo on)
  refine ⟨fM, fun d hd P => ?_⟩
  obtain ⟨u, -, -⟩ := senOperator_unique_commute_conj_aeval_eq_zero hG hA hH0 M hM hn T hT
  obtain ⟨-, cm, -⟩ := senOperator_unique_commute_conj_aeval_eq_zero hG hA hH0 O oo on Th hTh
  have hpt : ∀ x, Th (restrictContinuousHoms p h x) = restrictContinuousHoms p h (T x) := fun x =>
    LinearMap.congr_fun (sen_operator_comp_restriction p ρ hG M O h oo T Th hT u hTh) x
  have e := u1_sum p M O hM oo on h d (fun z hz => hn.conj_mem z hz d) _ (th_conj_spec M hn d) _ (th_conj_spec O on)
    (aeval Th P) (aeval T P) (fun μ => u1_aeval_res p (restrictContinuousHoms p h) Th T hpt _ μ) (fun n => u1_comm_aeval p Th _ (cm n) _)
  rw [finsum_mem_congr rfl (g := fun _ => P.eval 0 + P.eval 1) (fun q hq => tr _ (fun hq' => hd (by
    have := M.mul_mem (h hq') (M.inv_mem hq)
    simpa using this)) _ (th_conj_spec O on _) P), finsum_coset_const_eq_relIndex_mul M O hM oo h] at e
  have : Finite (M ⧸ O.subgroupOf M) := AbsoluteGrothendieck.SecondMomentModules.T1.finite_quotient_subgroupOf_of_isOpen₂ M O hM oo
  have ne : (O.relIndex M : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Subgroup.index_ne_zero_of_finite (H := O.subgroupOf M))
  exact (mul_left_cancel₀ ne e).symm

theorem exists_uniform_of_traceFormula (hG : openSubgroupHomologyHodgeTate p H0 F ρ) (hA : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hb : ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ O ≤ V, traceFormulaOnNormal ρ O ∧ O ≠ ⊤) (ht : traceFormulaOnNormal ρ ⊤) : ∃ m, AbsoluteGrothendieck.SenWeightsSurfaceGroups.Unif p ρ m := by
  obtain ⟨oT, nT, fT, TT, hTT, -⟩ := ht
  obtain ⟨uT, -, ST, hST⟩ := senOperator_unique_commute_conj_aeval_eq_zero hG hA hH0 ⊤ oT nT TT hTT
  let δ : ℤ → ℕ := fun k => (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)
  have all : ∀ (M : Subgroup F) (hM : IsOpen (M : Set F)) (hn : M.Normal) (T : Module.End ℂ_[p] (ContinuousPadicComplexHoms p M)), ThSpec p ρ M T → ∀ k : ℤ,
      mult p M T k + M.index * δ k = M.index * mult p ⊤ TT k + δ k ∧ ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ψ : V →* ℂ_[p]ˣ,
      (∀ m : V, (m : F) ∈ M → ψ m = 1) → (M.relIndex V : ℂ_[p]) ≠ 0 ∧
      (Module.finrank ℂ_[p] (Module.End.eigenspace T (k : ℂ_[p]) ⊓ Iso p M V ψ : Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) : ℂ_[p]) =
      (M.relIndex V : ℂ_[p])⁻¹ * ((mult p M T k : ℂ_[p]) + δ k * ((if ψ = 1 then (M.relIndex V : ℂ_[p]) else 0) - 1)) := by
    intro M hM hn T hT k
    obtain ⟨O, h, hO, -⟩ := hb M hM
    obtain ⟨fM, tr⟩ := trace_aeval_mul_conj_eq_eval_zero_add_eval_one hG hA hH0 O M hO h hM hn T hT
    obtain ⟨-, cm, S0, hS0⟩ := senOperator_unique_commute_conj_aeval_eq_zero hG hA hH0 M hM hn T hT
    obtain ⟨S, s0, s1, kM, kT⟩ : ∃ S : Finset ℤ, 0 ∈ S ∧ 1 ∈ S ∧ aeval T (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0 ∧
        aeval TT (∏ k ∈ S, (X - C (k : ℂ_[p]))) = 0 := ⟨insert 0 (insert 1 (S0 ∪ ST)), by simp, by simp,
      u1_kill p T S0 _ (by intro x hx; simp [hx]) hS0, u1_kill p TT ST _ (by intro x hx; simp [hx]) hST⟩
    have off : ∀ d ∉ M, LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p M) (aeval T (u1_P p S k) * th_conj M hn d) = δ k := fun d hd => by
      have a := eval_lagrange_basis_intCast (p := p) S k 0 s0
      have b := eval_lagrange_basis_intCast (p := p) S k 1 s1
      rw [Int.cast_zero] at a
      rw [Int.cast_one] at b
      rw [tr d hd, a, b]
      simp [δ]
    refine ⟨?_, fun V hV ψ hψ => isotypic_finrank_of_traces_key V M hV hM hn ψ hψ T S kM k _ (th_conj_spec M hn) cm _ off⟩
    have e := finsum_trace_cosets_eq_index_mul_mult p hG M ⊤ hM hn oT le_top T TT hT hTT uT S kT k _ (th_conj_spec M hn) cm
    have : Finite (F ⧸ M) := M.quotient_finite_of_isOpen hM
    let _ : Fintype (F ⧸ M) := Fintype.ofFinite _
    simp only [Subgroup.mem_top, Set.ofPred_true, finsum_mem_univ, Subgroup.relIndex_top_right] at e
    have one : (Quotient.out (1 : F ⧸ M)) ∈ M := (QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' _)
    rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : F ⧸ M)),
      conjPullback_eq_one_of_mem p M _ one _ (th_conj_spec M hn _), mul_one, (u1_proj p T S k kM).2.2,
      Finset.sum_congr rfl (g := fun _ => (δ k : ℂ_[p])) (fun q hq => off _ fun hm => Finset.ne_of_mem_erase hq (by
        rw [← QuotientGroup.out_eq' q]
        exact (QuotientGroup.eq_one_iff _).2 hm)), Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at e
    apply Nat.cast_injective (R := ℂ_[p])
    unfold mult
    push_cast
    linear_combination e
  have ge : ∀ k, δ k ≤ mult p ⊤ TT k := fun k => by
    obtain ⟨O, -, ⟨oo, on, -, Th, hTh, -⟩, ne⟩ := hb ⊤ oT
    have e := (all O oo on Th hTh k).1
    have : Finite (F ⧸ O) := O.quotient_finite_of_isOpen oo
    have a : O.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have b : O.index ≠ 1 := fun h => ne (Subgroup.index_eq_one.1 h)
    have c : δ k ≤ 1 := by
      simp only [δ]
      split_ifs <;> omega
    by_contra l
    have d1 : δ k = 1 := by omega
    have d0 : mult p ⊤ TT k = 0 := by omega
    rw [d1, d0] at e
    omega
  refine ⟨fun k => mult p ⊤ TT k - δ k, fun V M hV hM hn hMV ψ hψ T hT k => ?_⟩
  obtain ⟨e, f⟩ := all M hM hn T hT k
  obtain ⟨ne, f⟩ := f V hV ψ hψ
  have e' := congrArg (Nat.cast (R := ℂ_[p])) e
  rw [← Subgroup.relIndex_mul_index hMV] at e'
  push_cast at e'
  apply Nat.cast_injective (R := ℂ_[p])
  rw [f, inv_mul_eq_iff_eq_mul₀ ne]
  show _ = _ * ((V.index * (mult p ⊤ TT k - δ k) + (if ψ = 1 then δ k else 0) : ℕ) : ℂ_[p])
  rw [Nat.cast_add (V.index * _), Nat.cast_mul, Nat.cast_sub (ge k)]
  split_ifs
  · linear_combination e'
  · rw [Nat.cast_zero]
    linear_combination e'
end ProPGrothendieck.SurfaceGroupOuterActions.C
