import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.UniformNeighbourhoods

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom mul_aeval_eq_aeval_mul_of_semiconj exists_polynomial_isFunctionalCalculus matrix_ext_of_generalizedEigenvectors generalizedEigenvector_iff_mem_maxGenEigenspace trace_eq_natCast_of_idempotent)
open scoped Classical
private theorem cnt {G A K : Type} [Fintype G] [Fintype A] [Nontrivial A] [Field K] [CharZero K] {m : ℕ} [NeZero m] {ψ : AddChar (ZMod m) K} (pr : ψ.IsPrimitive) (r : G → K) (u : G → A → ZMod m) (o : G)
    (h : ∀ a b s, ∑ g, ψ (s * (u g a - u g b)) * r g = 0) (h0 : u o = 0) (hr : ∀ g ≠ o, r g ≠ 0 → ∃ c, ∀ a b, u g a = u g b ↔ (a = c ↔ b = c)) : r o = 0 := by
  obtain ⟨a0⟩ : Nonempty A := inferInstance
  have e0 : ∑ g, r g = 0 := by simpa using h a0 a0 0
  have e1 : ∀ a b, ∑ g, (if u g a = u g b then 0 else 1) * r g = 0 := fun a b => by
    have := Finset.sum_congr (s₁ := Finset.univ) rfl fun s _ => h a b s
    rw [Finset.sum_comm] at this
    simp only [← Finset.sum_mul, AddChar.sum_mulShift _ pr, sub_eq_zero, Finset.sum_const_zero] at this
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : ((Fintype.card (ZMod m) : ℕ) : K) ≠ 0) ?_
    rw [mul_zero, ← sub_zero (0 : K)]
    conv_rhs => rw [← this]; lhs; rw [this, ← mul_zero (Fintype.card (ZMod m) : K), ← e0]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
  have e2 : ∑ g, (∑ a, ∑ b, if u g a = u g b then 0 else 1) * r g = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun a _ => by rw [Finset.sum_comm]; simp only [e1, Finset.sum_const_zero]
  have e3 : ∀ g, (∑ a, ∑ b, if u g a = u g b then 0 else 1) * r g = (2 * Fintype.card A - 2) * (r g - if g = o then r o else 0) := fun g => by
    obtain rfl | n := eq_or_ne g o
    · simp [h0]
    obtain z | z := eq_or_ne (r g) 0
    · simp [z, n]
    obtain ⟨c, e⟩ := hr g n z
    have : ∀ a b, (if u g a = u g b then 0 else 1 : K) = (if a = c then 1 else 0) + (if b = c then 1 else 0) - if b = c then if a = c then 2 else 0 else 0 := fun a b => by
      by_cases x : a = c <;> by_cases y : b = c <;> simp [e, x, y]; norm_num
    simp [this, n, Finset.sum_add_distrib, two_mul]
  simp only [e3, ← Finset.mul_sum, Finset.sum_sub_distrib, e0, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_sub, mul_eq_zero, neg_eq_zero] at e2
  refine e2.resolve_left fun e => ?_
  have : 2 * Fintype.card A = 2 := by exact_mod_cast sub_eq_zero.1 e
  have := Fintype.one_lt_card (α := A)
  omega
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
private theorem lvl (M : MarkedLineFrame X) {O : Subgroup M.B.Q} (s : IsOpenStableSubgroup₂ O) (n : O.Normal) : ∃ (k : ℕ) (N : Subgroup M.B.Q) (t : M.B.Q →* Multiplicative (Option (Fin M.k) → ZMod (p ^ k))),
    N ≤ O ∧ IsOpenStableSubgroup₂ N ∧ N ≤ t.ker ∧ (∀ x, x ^ p ^ k ∈ N) ∧ ∀ c a b, (t (M.v c (.ofAdd 1))).toAdd a - (t (M.v c (.ofAdd 1))).toAdd b = (if a = c then 1 else 0) - if b = c then 1 else 0 := by
  obtain ⟨k, e⟩ := M.B.pro O s.1 n
  have ex : ∀ x : Multiplicative (Option (Fin M.k) → ZMod (p ^ k)), x ^ p ^ k = 1 := fun x => Multiplicative.toAdd.injective (funext fun a => by
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)
  choose t ht using M.B.fr (Multiplicative (Option (Fin M.k) → ZMod (p ^ k))) fun x => ⟨k, ex x⟩
  refine ⟨k, O ⊓ ⨅ α, (t α).ker, t fun i => .ofAdd (Pi.single (some (M.e'.symm i)) 1), inf_le_left, ⟨?_, fun a q m => ⟨s.2 a q m.1, Subgroup.mem_iInf.2 fun α => ?_⟩⟩,
    inf_le_right.trans (iInf_le _ _), fun x => ⟨e ▸ O.pow_index_mem x, Subgroup.mem_iInf.2 fun α => (map_pow _ _ _).trans (ex _)⟩, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact s.1.inter (isOpen_iInter_of_finite fun α => (ht α).1.1 {1})
  · have := (ht _).2 ((t α).comp (M.B.κ a).toMonoidHom) ⟨(ht α).1.1.comp_continuous (M.B.con.2.2.comp (Continuous.prodMk_right a)), rfl⟩
    exact (DFunLike.congr_fun this q).trans (Subgroup.mem_iInf.1 m.2 _)
  have h := (ht fun i => .ofAdd (Pi.single (some (M.e'.symm i)) 1)).1.2
  generalize t _ = t at h
  have h' : ∀ c, t (M.B.z (M.e' c)) = .ofAdd (Pi.single (some c) 1) := fun c => (congrFun h _).trans (by simp)
  rintro (_ | c) a b
  · rw [eq_inv_of_mul_eq_one_left M.gen.2.1, map_inv, map_list_prod, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp, h', toAdd_inv, toAdd_prod, toAdd_ofAdd, Pi.neg_apply, Finset.sum_apply, Pi.single_apply]
    cases a <;> cases b <;> simp
  · simp [(M.gen.1 c).2.1, h', Pi.single_apply]
private theorem tr0 (op : FamilyOperatorExists) (ha : LayerCohomologyBasis) (cl : TwoRamifiedPoints) (M : MarkedLineFrame X) {Θ : Fam p M.B.E} (nt : IsNaturalTensorDerivation M.B.χ 1 Θ) (uu : TracesVanishOutsideClasses M.i M.S Θ) {O : Subgroup M.B.Q} (s : IsOpenStableSubgroup₂ O) (n : O.Normal) :
    ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), ∃ N ≤ O, TransformsBy₂ ρ φ ∧ IsHomomorphismBasis N φ ∧ ∀ f : ℂ_[p][X], f.eval 0 = 0 → f.eval (-1) = 0 → (aeval (Θ _ ρ) f).trace = 0 := by
  obtain ⟨k, N, t, le, sn, lk, pw, ht⟩ := lvl M s n
  obtain ⟨d, ρ, φ, tf, hm⟩ := ha.1 p _ N sn
  obtain ⟨-, inj, su, z⟩ := ha.2 p _ _ ρ φ N tf hm
  obtain ⟨nm, -, i1, -⟩ := z _ M.auxiliaryFullCondition.1
  obtain ⟨T, oT, -⟩ := op p _ 1 Θ nt
  refine ⟨d, ρ, φ, N, le, tf, hm, fun f f0 f1 => ?_⟩
  have : Finite (M.B.Q ⧸ N) := N.quotient_finite_of_isOpen sn.1
  have := Fintype.ofFinite (M.B.Q ⧸ N)
  have : Nonempty (Fin M.k) := ⟨M.o⟩
  have : NeZero ((p ^ k : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
  obtain ⟨ψ, pr⟩ : ∃ ψ : AddChar (ZMod (p ^ k)) ℂ_[p], ψ.IsPrimitive := ⟨_, AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  let R : M.B.Q ⧸ N →* Matrix (Fin d) (Fin d) ℂ_[p] := QuotientGroup.lift N ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp (ρ.comp (M.B.j.comp M.i))) fun q m =>
    (congrArg (algebraMap ℚ_[p] ℂ_[p]).mapMatrix (i1 q m)).trans (map_one _)
  have hR : ∀ q : M.B.Q, R q = bc (ρ (M.B.j (M.i q))) := fun _ => rfl
  let u := QuotientGroup.lift N t lk
  have hu : ∀ q : M.B.Q, u q = t q := fun _ => rfl
  clear_value R u
  simpa using cnt pr (fun g => (R g * aeval (Θ _ ρ) f).trace) (fun g => (u g).toAdd) 1 (fun a b s => by
    let θ : M.B.Q ⧸ N →* ℂ_[p] := ⟨⟨fun g => ψ (s * ((u g).toAdd a - (u g).toAdd b)), by simp⟩, fun x y => by
      rw [← AddChar.map_add_eq_mul]; simp; ring_nf⟩
    let P := ∑ g, θ g • R g
    have v : ∀ y, R y⁻¹ * P = θ y • P := fun y => by
      rw [Finset.mul_sum, Finset.smul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => by
        rw [Equiv.coe_mulLeft, mul_smul_comm, ← map_mul, inv_mul_cancel_left, map_mul, mul_smul]).symm
    have e : P * (-1) = Θ _ ρ * P := toLin'.injective (LinearMap.ext fun c => inj (by
      have := cl p X M Θ T N (θ.comp (QuotientGroup.mk' N)) _ a b nt oT sn (fun y m => (congrArg θ ((QuotientGroup.eq_one_iff y).2 m)).trans θ.map_one)
        (fun c x y => by simp [θ, hu, ht, x.symm, y.symm]) ((su _).1 ⟨P *ᵥ c, rfl⟩) fun g y => by
          have := combination_rep_mulVec_apply tf (M.B.j (M.i g⁻¹)) (P *ᵥ c) y
          rw [← hR, mulVec_mulVec, QuotientGroup.mk_inv, v, smul_mulVec, ← map_inv, ← map_inv, inv_inv, (M.auxiliaryFullCondition.1.2.2 1 g).2] at this
          exact this.symm.trans (congrFun ((ntL φ).map_smul _ _) y)
      rw [oT _ ρ φ tf] at this
      rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec _ (Θ _ ρ), this, mul_neg_one, neg_mulVec]
      exact (ntL φ).map_neg _))
    have := congrArg trace (mul_aeval_eq_aeval_mul_of_semiconj e f)
    rw [← map_one (algebraMap ℂ_[p] _), ← map_neg, aeval_algebraMap_apply_eq_algebraMap_eval, f1, map_zero, mul_zero, trace_zero, trace_mul_comm, Finset.sum_mul, trace_sum] at this
    simpa [θ] using this.symm) (by simp) fun g g1 r0 => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective g
    have : ¬ AvoidsConjugacyClasses M.S N q := fun o => r0 (by
      rw [aeval_eq_sum_range, Finset.mul_sum, trace_sum, hR]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_smul_comm, trace_smul]
      rcases j with _ | j
      · rw [coeff_zero_eq_eval_zero, f0, zero_smul]
      · rw [uu _ ρ φ N tf hm q o _ (by omega), smul_zero])
    simp only [AvoidsConjugacyClasses, MarkedLineFrame.S, not_forall, not_not, Set.mem_iUnion] at this
    obtain ⟨y, _, ⟨c, w, rfl⟩, m⟩ := this
    obtain ⟨w', e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k w.toAdd)
    generalize w.toAdd.appr k = l at e
    have pw' : ∀ x : M.B.Q, (x : M.B.Q ⧸ N) ^ p ^ k = 1 := fun x => (QuotientGroup.eq_one_iff (x ^ p ^ k)).2 (pw x)
    have m' := QuotientGroup.eq.2 m
    rw [show w = .ofAdd 1 ^ l * .ofAdd w' ^ p ^ k from Multiplicative.toAdd.injective (by simp [← e]), map_mul, map_pow, map_pow, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
      QuotientGroup.mk_pow, pw', mul_one] at m'
    have l0 : (l : ZMod (p ^ k)) ≠ 0 := fun z => g1 (by
      obtain ⟨i, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 z
      rw [pow_mul, pw', one_pow] at m'
      simpa using m'.symm)
    have e' := congrArg u m'
    rw [map_pow, hu, hu, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at e'
    refine ⟨c, fun a b => ?_⟩
    rw [hu, ← e', ← sub_eq_zero, toAdd_pow, Pi.smul_apply, Pi.smul_apply, ← smul_sub, ht]
    by_cases x : a = c <;> by_cases y : b = c <;> simp [x, y, l0]
theorem RZ_of_OP_DC_HA_AV_CL : FamilyOperatorExists → StableNormalLevels → LayerCohomologyBasis → AV → TwoRamifiedPoints → VanishingTracesOperatorProperty := fun op _ ha av cl p _ X M Θ nt uu ι _ _ ρ φ O t m z hz => by
  obtain ⟨s, -, -, n⟩ := ha.2 p _ ι ρ φ O t m
  obtain ⟨d, ρ', φ', N, le, t', m', h⟩ := tr0 op ha cl M nt uu s (n _ M.auxiliaryFullCondition.1).1
  by_contra! nz
  have : Finite (M.B.Q ⧸ N) := N.quotient_finite_of_isOpen m'.1
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (O ⧸ N.subgroupOf O)
  obtain ⟨f, r, w⟩ := exists_polynomial_isFunctionalCalculus (fun y => if y = z then (1 : ℂ_[p]) else 0) (q := (Θ ι ρ).charpoly * (Θ _ ρ').charpoly * (Polynomial.X * (Polynomial.X - C (-1))))
    (mul_ne_zero (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero) (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)))
  have id : ∀ (n : Type) [Fintype n] [DecidableEq n] (T : Matrix n n ℂ_[p]), aeval T _ = 0 → (aeval T f).trace = 0 → aeval T f = 0 := fun n _ _ T e tr => by
    obtain ⟨k, k1, k2⟩ := trace_eq_natCast_of_idempotent (A := aeval T f) (matrix_ext_of_generalizedEigenvectors _ fun y v g => by
      rw [← mulVec_mulVec, w n T e y v g, mulVec_smul, w n T e y v g]; beta_reduce; split_ifs <;> simp)
    exact k2 (by exact_mod_cast k1.symm.trans tr)
  have e1 := id _ (Θ _ ρ') (by simp only [map_mul, aeval_self_charpoly, zero_mul, mul_zero]) (h f ((r 0 (by simp)).trans (if_neg nz.1.symm)) ((r (-1) (by simp)).trans (if_neg nz.2.symm)))
  have w1 : aeval (Θ ι ρ) ((Θ ι ρ).charpoly * (Θ _ ρ').charpoly * (Polynomial.X * (Polynomial.X - C (-1)))) = 0 := by simp only [map_mul, aeval_self_charpoly, zero_mul]
  have e2 := id _ _ w1 (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf O)) : (N.relIndex O : ℂ_[p]) ≠ 0) (by
    have a := av p _ M.i M.auxiliaryFullCondition.1 _ ι ρ' φ' N ρ φ O 1 Θ t' m' t m le nt 1
    simp only [finsum_eq_sum_of_fintype, map_one, bc, Matrix.map_one _ (map_zero _) (map_one _), one_mul] at a
    rw [aeval_eq_sum_range] at e1 ⊢
    simp only [trace_sum, Finset.mul_sum, trace_smul, mul_smul_comm, a, Finset.smul_sum]
    rw [Finset.sum_comm, mul_zero]
    exact Finset.sum_eq_zero fun x _ => by simp only [← trace_smul, ← trace_sum, ← mul_smul_comm, ← Finset.mul_sum, e1, mul_zero, trace_zero]))
  obtain ⟨v, g⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := toLin' (Θ ι ρ)) (μ := z) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rwa [charpoly_toLin']))
  exact g.2 (by simpa [e2] using (w _ _ w1 z v (generalizedEigenvector_iff_mem_maxGenEigenspace.2 (Module.End.eigenspace_le_maxGenEigenspace g.1))).symm)
end ProPGrothendieck.SurfaceGroupOuterActions.K
