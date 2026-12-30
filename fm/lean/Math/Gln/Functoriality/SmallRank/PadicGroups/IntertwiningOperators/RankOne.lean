import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.GeometricLemmaOnCover
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.MajorantConvergence
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable (𝔣) in
def R1 (i j : Fin 𝔣.β.r) : Subring (𝔣.Z → ℂ) where
  carrier := {a | LocalFactorsTheory.Laurent (qv v) a ∧ ∀ z z' : 𝔣.Z, z i + z j = z' i + z' j → a z = a z'}
  mul_mem' a b := ⟨a.1.mul b.1, fun z z' h => by simp [a.2 z z' h, b.2 z z' h]⟩
  add_mem' a b := ⟨a.1.add b.1, fun z z' h => by simp [a.2 z z' h, b.2 z z' h]⟩
  one_mem' := ⟨.const 1, fun _ _ _ => rfl⟩
  zero_mem' := ⟨.const 0, fun _ _ _ => rfl⟩
  neg_mem' a := ⟨(LocalFactorsTheory.LR _ _).neg_mem a.1, fun z z' h => by simp [a.2 z z' h]⟩
variable {i j : Fin 𝔣.β.r}
def evalAtParameter (z : 𝔣.Z) : R1 𝔣 i j →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) z).comp (R1 𝔣 i j).subtype
def cst : ℂ →+* R1 𝔣 i j := (Pi.constRingHom _ ℂ).codRestrict _ fun c => ⟨.const c, fun _ _ _ => rfl⟩
theorem laurent_eval (P : Polynomial (R1 𝔣 i j)) (x : ℂ) :
    (fun z => (P.map (evalAtParameter z)).eval x) ∈ R1 𝔣 i j := by
  convert (P.eval (cst x)).2 using 1
  funext z
  exact Polynomial.eval_map_apply (evalAtParameter z) (cst x)
variable (M 𝔣) in
def TT (l' : 𝔣.Ch) (z : 𝔣.Z) : Module.End ℂ (M.G → 𝔣.Y) := ch 𝔣 (-z) (tt v (𝔣.up l')) • rtL (tM M 𝔣 l')
theorem NN_TT (hl : 𝔣.Reg l) (z) : NN M 𝔣 l l' z ≤ (NN M 𝔣 l l' z).comap (TT M 𝔣 l' z) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, a, h, b, rfl⟩
  have : rt (tM M 𝔣 l') (rt y h - h) ∈ NN M 𝔣 l l' z := Submodule.subset_span
    ⟨_, conj_mem_VV_of_mem_PP (tM_mem_PP l') a, _, gSec_rt_of_gSec hl b (tM M 𝔣 l'), by simp [rightTranslate_sub, rightTranslate_rightTranslate]⟩
  exact Submodule.smul_mem _ _ this
theorem exists_ch_tt_eq_monomial (μ) : ∃ e : Fin 𝔣.β.r → ℤ, ∑ i, e i = -∑ x, μ x ∧ ∀ z, ch 𝔣 z (tt v μ) = LA.mono v e z := by
  refine ⟨fun i => -∑ x ∈ Finset.univ.filter fun x => 𝔣.β.blk x = i, μ x, ?_, fun z => ?_⟩
  · rw [Finset.sum_neg_distrib, Finset.sum_fiberwise]
  · rw [blockCharacter_torusElement, mono_eq, ← Finset.sum_fiberwise (s := Finset.univ) 𝔣.β.blk, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a h => by rw [(Finset.mem_filter.1 h).2]
def O0 (v : Pl F) (l l' ν : Fin n → ℤ) : Set (Sp n (Fv F v)) :=
  (parabolicSp v ν : Set (Sp n (Fv F v)))ᶜ ∪ (parabolicSp v l : Set (Sp n (Fv F v))) * (parabolicSp v l' : Set (Sp n (Fv F v)))
theorem congruenceSubgroup_translate_mem_nhds (p q : Sp n (Fv F v)) : {x | p⁻¹ * x * q⁻¹ ∈ Kvc n v 1} ∈ 𝓝 (p * q) := by
  have c : Continuous fun x : Sp n (Fv F v) => p⁻¹ * x * q⁻¹ := (continuous_const_mul _).mul_const _
  have o : IsOpen {x : Sp n (Fv F v) | p⁻¹ * x * q⁻¹ ∈ Kvc n v 1} := c.isOpen_preimage _ (Kvc_open 1)
  refine o.mem_nhds ?_
  rw [Set.mem_ofPred_eq, inv_mul_cancel_left, mul_inv_cancel]; exact one_mem _
theorem isOpen_openCell_adjacent {l l' ν : Fin n → ℤ} {s s'} (A : AD l l' ν s s') : IsOpen (O0 v l l' ν) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro g (h | ⟨p, hp, q, hq, rfl⟩)
  · exact mem_of_superset ((parabolicSp_closed ν).isOpen_compl.mem_nhds h) Set.subset_union_left
  · refine mem_of_superset (congruenceSubgroup_translate_mem_nhds p q) fun x hx => ?_
    refine or_iff_not_imp_left.2 fun c => ?_
    obtain ⟨p', hp', y, hy, -, e⟩ := A.cell hx (mul_mem (mul_mem (inv_mem (A.par hp)) (not_not.1 c))
      (inv_mem (A.symm.par hq)))
    refine ⟨_, mul_mem hp hp', _, mul_mem (uSp_le _ hy.1) hq, ?_⟩
    show p * p' * (y * q) = x
    rw [mul_assoc, ← mul_assoc p', ← e]; group
theorem mul_mul_mem_openCell_adjacent {l l' ν : Fin n → ℤ} {s s'} (A : AD l l' ν s s') {p q g} (hp : p ∈ parabolicSp v l)
    (hq : q ∈ parabolicSp v l') (h : g ∈ O0 v l l' ν) : p * g * q ∈ O0 v l l' ν := by
  rcases h with h | ⟨p', hp', q', hq', rfl⟩
  · exact .inl fun c => h ((Subgroup.mul_mem_cancel_left _ (A.par hp)).1
      ((Subgroup.mul_mem_cancel_right _ (A.symm.par hq)).1 c))
  · exact .inr ⟨_, mul_mem hp hp', _, mul_mem hq' hq, by simp [mul_assoc]⟩
theorem mem_Kv_of_SP {w : Sp n (Fv F v)} {π ε} (h : IsSignedPermutationOf w π ε) : w ∈ Kv n v := mem_integralSp_iff.2 fun a b => by
  rw [h.2]; split_ifs <;> simp [h.norm]
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
theorem Tp.fil [SecondCountableTopology M.G] (T : Tp M) (I : PrimitiveLocalInputs v n) (hm : StMod n v)
    (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {ν s s'} (A : AD (𝔣.up l) (𝔣.up l') ν s s')
    (X : ∀ d : 𝔣.Z, d i + d j = 0 → ∃ χ, IsCh ν χ ∧ ∀ μ, χ (tt v μ) = ch 𝔣 d (tt v μ)) :
    ∃ P : Polynomial (R1 𝔣 i j), (∀ x ≠ 0, NonzeroOnDiagonalLines fun z => (P.map (evalAtParameter z)).eval x) ∧ ∀ z f, IsGenuineInducedSection M 𝔣 l z f →
      Polynomial.aeval (TT M 𝔣 l' z) (P.map (evalAtParameter z)) f ∈
        Submodule.span ℂ (Sec M 𝔣 l z (M.pr ⁻¹' O0 v (𝔣.up l) (𝔣.up l') ν)) ⊔ NN M 𝔣 l l' z := by
  obtain ⟨N, w, h1, h2, h3, h4⟩ := I.2.1 0 (𝔣.up l) (𝔣.up l')
  have m0 : ∀ g : Sp n (Fv F v), g ∈ leviSp v 0 := fun g => mem_leviSp.2 fun a b e =>
    absurd (by cases a <;> cases b <;> simp [wtL]) e
  let ι : M.G → leviSp v 0 := fun x => ⟨M.pr x, m0 _⟩
  have ιc : Continuous ι := T.2.subtype_mk _
  let Z : Fin N → Set M.G := fun k => (PP M (𝔣.up l) : Set M.G) * {M.lift (w k).1} * (PP M (𝔣.up l') : Set M.G)
  have hZ : ∀ k x, x ∈ Z k ↔ ι x ∈ (((parabolicSp v (𝔣.up l)).subgroupOf (leviSp v 0) : Subgroup _) : Set (leviSp v 0)) *
      {w k} * (((parabolicSp v (𝔣.up l')).subgroupOf (leviSp v 0) : Subgroup _) : Set (leviSp v 0)) := fun k x => by
    constructor
    · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
      exact ⟨_, ⟨ι p, hp, _, rfl, rfl⟩, ι q, hq, Subtype.ext (by simp [ι, M.proj_lift₂])⟩
    · rintro ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, e⟩
      have e : p.1 * (w k).1 * q.1 = M.pr x := congrArg Subtype.val e
      refine ⟨_, ⟨M.lift p.1, show M.pr _ ∈ parabolicSp v _ from (M.proj_lift₂ _).symm ▸ hp, _, rfl, rfl⟩,
        (M.lift p.1 * M.lift (w k).1)⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
      simpa [M.proj_lift₂, ← e, mul_assoc] using show q.1 ∈ parabolicSp v _ from hq
  have Zi : ∀ k, ∀ p ∈ PP M (𝔣.up l), ∀ q ∈ PP M (𝔣.up l'), ∀ g ∈ Z k, p * g * q ∈ Z k := by
    rintro k p hp q hq _ ⟨_, ⟨p', hp', _, rfl, rfl⟩, q', hq', rfl⟩
    exact ⟨_, ⟨_, mul_mem hp hp', _, rfl, rfl⟩, _, mul_mem hq' hq, by simp [mul_assoc]⟩
  set O := M.pr ⁻¹' O0 v (𝔣.up l) (𝔣.up l') ν
  have Oi : ∀ p ∈ PP M (𝔣.up l), ∀ q ∈ PP M (𝔣.up l'), ∀ g ∈ O, p * g * q ∈ O := fun p hp q hq g h => by
    simpa [O] using mul_mul_mem_openCell_adjacent A hp hq h
  let U : ℕ → Set M.G := fun m => O ∪ ⋃ k : Fin N, ⋃ _ : (k : ℕ) < m, Z k
  have Uo : ∀ m, IsOpen (U m) := fun m => ((isOpen_openCell_adjacent A).preimage T.2).union (by
    convert (h4 m).preimage ιc using 1
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, hZ])
  have Us : ∀ k : Fin N, U (k + 1) = U k ∪ Z k := fun k => by
    ext x
    simp only [U, Set.mem_union, Set.mem_iUnion, or_assoc, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨a, b | rfl, c⟩
      exacts [.inl ⟨a, b, c⟩, .inr c]
    · rintro (⟨a, b, c⟩ | c)
      exacts [⟨a, .inl b, c⟩, ⟨k, .inr rfl, c⟩]
  have key : ∀ m ≤ N, ∃ P : Polynomial (R1 𝔣 i j), (∀ x ≠ 0, NonzeroOnDiagonalLines fun z => (P.map (evalAtParameter z)).eval x) ∧
      ∀ z, ∀ f ∈ Submodule.span ℂ (Sec M 𝔣 l z (U m)) ⊔ NN M 𝔣 l l' z,
      Polynomial.aeval (TT M 𝔣 l' z) (P.map (evalAtParameter z)) f ∈ Submodule.span ℂ (Sec M 𝔣 l z O) ⊔ NN M 𝔣 l l' z := by
    intro m hm'
    induction m with
    | zero => exact ⟨1, fun x _ z => ⟨0, by simp⟩, fun z f hf => by simpa [U] using hf⟩
    | succ m ih =>
      obtain ⟨P, nz, hP⟩ := ih (by omega)
      have e := Us ⟨m, hm'⟩
      set k : Fin N := ⟨m, hm'⟩
      by_cases c : M.lift (w k).1 ∈ O
      · refine ⟨P, nz, ?_⟩
        rwa [show U (m + 1) = U m from e.trans (Set.union_eq_left.2 ?_)]
        rintro _ ⟨_, ⟨p, hp, _, rfl, rfl⟩, q, hq, rfl⟩
        exact .inl (Oi p hp q hq _ c)
      obtain ⟨π, ε, sp⟩ := SPerm.sp (h1 k)
      obtain ⟨p, c', pm, c0, hp⟩ := T.geo I.1 I.2.2.1 hm hl hl' (w := M.lift (w k).1) (by rwa [M.proj_lift₂]) (Uo m)
        (fun p hp q hq g h => h.imp (Oi p hp q hq g) (by
          simp only [Set.mem_iUnion]; rintro ⟨a, b, c⟩; exact ⟨a, b, Zi a p hp q hq g c⟩))
        (by
          rintro (h | h)
          · exact c h
          · simp only [Set.mem_iUnion, hZ] at h
            obtain ⟨a, b, h⟩ := h
            refine h2 k a (by rintro rfl; simp [k] at b) ?_
            convert h; exact Subtype.ext (M.proj_lift₂ _).symm) (e ▸ Uo (m + 1))
      simp only [O, O0, Set.mem_preimage, M.proj_lift₂, Set.mem_union, not_or, Set.mem_compl_iff, not_not] at c
      have ne := A.sum_ne sp c.1 fun h => c.2 ⟨1, one_mem _, _, h, one_mul _⟩
      obtain ⟨e', he, he'⟩ := exists_ch_tt_eq_monomial (𝔣 := 𝔣) (𝔣.up l' + -pw π (𝔣.up l'))
      have e4 : ∀ z, ch 𝔣 z (tt v (𝔣.up l' + -pw π (𝔣.up l'))) =
          ch 𝔣 z (tt v (𝔣.up l')) * ch 𝔣 (-z) (tt v (pw π (𝔣.up l'))) := fun z => by
        simp only [blockCharacter_torusElement, ← Complex.cpow_add _ _ LA.ofReal_residueCard_ne_zero]
        congr 1; simp [add_mul, Finset.sum_add_distrib]; ring
      let y : R1 𝔣 i j := ⟨fun z => c' * LA.mono v e' z, (LocalFactorsTheory.Laurent.const _).mul (LA.mono_laurent _),
        fun z z' h => by
          obtain ⟨χ, a, b⟩ := X (z - z') (by simp only [Pi.sub_apply]; linear_combination h)
          have : ch 𝔣 (z - z') (tt v (𝔣.up l' + -pw π (𝔣.up l'))) = 1 := by
            rw [← b, tt_add, a.1 _ (tt_par _) _ (tt_par _), ← a.conj c.1 (tt_par _), signedPerm_conj_torusElement sp,
              ← a.1 _ (tt_par _) _ (tt_par _), tt_neg, mul_inv_cancel, a.2 1 (one_mem _) (one_mem _)]
          beta_reduce
          rw [← he', ← he', show z = z - z' + z' by simp, blockCharacter_add hl (tt_par _), this, one_mul]⟩
      have e5 : ∀ z, ((p.map cst).comp (.C y * .X)).map (evalAtParameter z) = p.comp (.C (c' * LA.mono v e' z) * .X) :=
        fun z => by
          rw [Polynomial.map_comp, Polynomial.map_map, show (evalAtParameter z).comp cst = RingHom.id ℂ from rfl]
          simp only [Polynomial.map_id, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl
      refine ⟨P * (p.map cst).comp (.C y * .X), fun x hx => ?_, fun z f hf => ?_⟩
      · have l2 := (laurent_eval ((p.map cst).comp (.C y * .X)) x).1
        simp only [Polynomial.map_mul, Polynomial.eval_mul]
        refine LocalZetaIntegrals.nonzeroOnDiagonalLines_mul (one_lt_residueCard₇ v) (laurent_eval P x).1 l2 (nz x hx) ?_
        have := nonzeroOnDiagonalLines_eval_monomial v (e := e') (by
          rw [he]; intro h; apply ne; simp [Finset.sum_add_distrib] at h ⊢; omega) pm.ne_zero (mul_ne_zero c0 hx)
        simpa [e5, mul_right_comm] using this
      · rw [Polynomial.map_mul, map_mul, Module.End.mul_apply]
        refine hP z _ ?_
        have e6 : Polynomial.aeval (TT M 𝔣 l' z) (.C (c' * LA.mono v e' z) * .X : Polynomial ℂ) =
            (c' * ch 𝔣 (-z) (tt v (pw π (𝔣.up l')))) • rtL (tM M 𝔣 l') := by
          rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, TT, smul_smul, ← he', e4,
            blockCharacter_neg hl (tt_par (𝔣.up l')) z]
          congr 1; have := (isCh_ch_of_reg hl z).ne (tt_par (v := v) (𝔣.up l')); field_simp
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
        rw [map_add]
        refine add_mem ?_ (Submodule.mem_sup_right (Polynomial.aeval_apply_smul_mem_of_le_comap hb _ _ (NN_TT hl z)))
        rw [e5, Polynomial.aeval_comp, e6]
        exact (show Submodule.span ℂ _ ≤ Submodule.comap _ _ from Submodule.span_le.2 fun f hf =>
          Submodule.mem_comap.2 (hp z f (e ▸ hf))) ha
  obtain ⟨P, nz, hP⟩ := key N le_rfl
  refine ⟨P, nz, fun z f hf => hP z f (Submodule.mem_sup_left (Submodule.subset_span ⟨hf, fun g _ => .inr ?_⟩))⟩
  obtain ⟨k, hk⟩ := h3 (ι g)
  exact Set.mem_iUnion₂.2 ⟨k, k.2, (hZ k g).2 hk⟩
end SymplecticTransfer.G4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable (M) in
def GenuineInducedSections (hl : 𝔣.Reg l) (z : 𝔣.Z) : Submodule ℂ (M.G → 𝔣.Y) where
  carrier := {f | IsGenuineInducedSection M 𝔣 l z f}
  zero_mem' := (gluedSection_iff hl).2 ⟨by simp, by simp⟩
  add_mem' {f g} a b := by
    simp only [Set.mem_ofPred_eq, gluedSection_iff hl] at *
    refine ⟨LA.open_of_nhds M (f + g) ?_, fun p hp x => by simp [a.2 p hp, b.2 p hp]⟩
    filter_upwards [LA.ev_f M a.1, LA.ev_f M b.1] with k c d x using by simp [c, d]
  smul_mem' c f a := by
    simp only [Set.mem_ofPred_eq, gluedSection_iff hl] at *
    refine ⟨LA.open_of_nhds M (c • f) ?_, fun p hp x => by simp [a.2 p hp]⟩
    filter_upwards [LA.ev_f M a.1] with k c x using by simp [c]
theorem GS_le_comap_TT (hl : 𝔣.Reg l) (z z') : GenuineInducedSections M hl z ≤ (GenuineInducedSections M hl z).comap (TT M 𝔣 l' z') := fun _ h =>
  (GenuineInducedSections M hl z).smul_mem _ (gSec_rt_of_gSec hl h _)
theorem TT_pow (z) (k : ℕ) (f x) :
    (TT M 𝔣 l' z ^ k) f x = ch 𝔣 (-z) (tt v (𝔣.up l')) ^ k • f (x * tM M 𝔣 l' ^ k) := by
  simp [TT, smul_pow, rightTranslation_pow_apply, rt]
theorem VV_le_VV_of_uSp_le {lam' : Fin n → ℤ} (h : localUnipotentRadicalSp v lam ≤ localUnipotentRadicalSp v lam') : LiftedRadical M lam ≤ LiftedRadical M lam' := fun _ a => ⟨h a.1, a.2⟩
theorem gSec_apply_mul_of_mem_VV (hl : 𝔣.Reg l) {z f} (h : IsGenuineInducedSection M 𝔣 l z f) {u} (hu : u ∈ LiftedRadical M (𝔣.up l)) (x) : f (u * x) = f x := by
  rw [((gluedSection_iff hl).1 h).2 u (liftedRadical_le_liftedParabolic hu), E_u hl z hu]; rfl
theorem E_lev (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') (z) {m} (h : M.pr m ∈ leviSp v (𝔣.up l)) :
    E M 𝔣 l' z m = ch 𝔣 (𝔣.rhoL l' - 𝔣.rhoL l) (M.pr m) • E M 𝔣 l z m := by
  have : gam M (𝔣.up l') m = gam M (𝔣.up l) m := by
    simp only [gam, mp_lev h, mp_lev (lev_lev hl l' h)]
  rw [E, E, this, smul_smul, show z + 𝔣.rhoL l' = (𝔣.rhoL l' - 𝔣.rhoL l) + (z + 𝔣.rhoL l) by abel,
    blockCharacter_add hl (leviSp_le _ h)]
  congr 1; ring
theorem exists_compact_of_mem_parabolic_mul_compact (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {ν s s'} (A : AD (𝔣.up l) (𝔣.up l') ν s s')
    {C : Set (Sp n (Fv F v))} (hC : IsCompact C) (h1 : C ⊆ parabolicSp v ν) (h2 : C ⊆ O0 v (𝔣.up l) (𝔣.up l') ν) :
    ∃ D : Set (𝔣.S l l'), IsCompact D ∧ ∀ u : 𝔣.S l l', ∀ p ∈ parabolicSp v (𝔣.up l), ∀ k ∈ C, u.1 = p * k → u ∈ D := by
  have : ∀ k ∈ C, ∃ p ∈ parabolicSp v (𝔣.up l), ∃ y : 𝔣.S l l', k = p * y.1 := fun k hk => by
    obtain ⟨p, hp, q, hq, rfl⟩ := (h2 hk).resolve_left (not_not.2 (h1 hk))
    obtain ⟨x, hx, y, hy, e⟩ := A.dec (pj_inv_mul_mem_uSp hq)
    refine ⟨_, mul_mem (mul_mem hp (leviSp_le _ (lev_lev hl' l (leviProjection_mem_leviSp hq)))) (uSp_le _ (A.ule hx)), ⟨y, hy⟩, ?_⟩
    show p * q = _
    rw [mul_assoc, ← e]; group
  choose! p hp y e using this
  obtain ⟨t, ht, c⟩ := hC.elim_nhds_subcover (fun k => {g | (p k)⁻¹ * g * (y k).1⁻¹ ∈ Kvc n v 1}) fun k hk => by
    have := congruenceSubgroup_translate_mem_nhds (p k) (y k).1
    rwa [← e k hk] at this
  refine ⟨⋃ k ∈ t, (· * y k) '' {u | u.1 ∈ Kv n v}, t.isCompact_biUnion fun k _ =>
    (S_closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp).image (continuous_mul_const (M := 𝔣.S l l') _),
    fun u q hq k hk eu => ?_⟩
  obtain ⟨a, ha, b⟩ := Set.mem_iUnion₂.1 (c hk)
  have pa := hp a (ht a ha)
  obtain ⟨p', hp', y', hy', yK, e'⟩ := A.cell b (mul_mem (mul_mem (inv_mem (A.par pa)) (h1 hk))
    (inv_mem (leviSp_le _ (A.S_lev (y a).2))))
  refine Set.mem_iUnion₂.2 ⟨a, ha, ⟨y', hy'⟩, yK, Subtype.ext ?_⟩
  have e2 : u.1 * (y' * (y a).1)⁻¹ = q * p a * p' := by
    calc _ = q * p a * ((p a)⁻¹ * k * (y a).1⁻¹) * y'⁻¹ := by rw [eu]; group
      _ = _ := by rw [e']; group
  have := par_neg (e2 ▸ mul_mem (mul_mem hq pa) hp') (mul_mem u.2.2 (inv_mem (mul_mem hy'.2 (y a).2.2)))
  exact (mul_inv_eq_one.1 this).symm
variable (M l l') in
abbrev LR (h : M.G → 𝔣.Y) (w : 𝔣.Y) : Prop := IsEventualIntegral (μS 𝔣 l l') (fun u => h (can M u.1)) w
theorem gSec_apply_can_mul_of_mem_leviSp (hl : 𝔣.Reg l) {z h} (a : IsGenuineInducedSection M 𝔣 l z h) {m} (hm : M.pr m ∈ leviSp v (𝔣.up l))
    {u} (hu : u ∈ localUnipotentRadicalSp v lam) : h (can M u * m) = E M 𝔣 l z m (h (can M ((M.pr m)⁻¹ * u * M.pr m))) := by
  have := canonicalLift_conj hu m⁻¹
  simp only [map_inv, inv_inv] at this
  rw [this, ← ((gluedSection_iff hl).1 a).2 m (leviSp_le _ hm)]; congr 1; group
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
theorem Tp.continuous_canonicalLift_radical_inf (T : Tp M) : Continuous fun u : 𝔣.S l l' => can M u.1 :=
  (T.can_on (𝔣.up l')).comp_continuous continuous_subtype_val fun u => u.2.1
theorem Tp.isLocallyConstant_of_section (T : Tp M) {z h} (a : IsGenuineInducedSection M 𝔣 l z h) : IsLocallyConstant h :=
  (T.smooth.2 a.2.2.2).isLocallyConstant
theorem Tp.lcS (T : Tp M) {z h} {l₀} (a : IsGenuineInducedSection M 𝔣 l₀ z h) : IsLocallyConstant fun u : 𝔣.S l l' => h (can M u.1) :=
  (T.isLocallyConstant_of_section a).comp_continuous T.continuous_canonicalLift_radical_inf
theorem Tp.section_and_eventualIntegral_zero_of_mem (T : Tp M) (hl : 𝔣.Reg l) {ν s s'} (A : AD (𝔣.up l) (𝔣.up l') ν s s') {z g}
    (h : g ∈ NN M 𝔣 l l' z) : IsGenuineInducedSection M 𝔣 l z g ∧ LR M l l' g 0 := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨(GenuineInducedSections M hl z).zero_mem, ev_zero⟩
  | add a b _ _ c d => exact ⟨(GenuineInducedSections M hl z).add_mem c.1 d.1, by simpa [LR] using c.2.add (T.lcS c.1) (T.lcS d.1) d.2⟩
  | smul r a _ c => exact ⟨(GenuineInducedSections M hl z).smul_mem r c.1, by simpa [LR] using c.2.smul r⟩
  | mem g hg =>
    obtain ⟨y, hy, h, a, rfl⟩ := hg
    refine ⟨(GenuineInducedSections M hl z).sub_mem (gSec_rt_of_gSec hl a y) a, ?_⟩
    obtain ⟨x, hx, y', hy', e⟩ := A.dec hy.1
    convert ev_sub (μ := μS 𝔣 l l') (T.lcS a) ⟨y', hy'⟩ using 3 with u
    have c : can M u.1 ∈ PP M ν := by rw [Subgroup.mem_comap, pr_can_eq_of_mem_uSp u.2.1]; exact leviSp_le _ (A.S_lev u.2)
    show h (can M u.1 * y) - h (can M u.1) = h (can M (u.1 * y')) - h (can M u.1)
    rw [← can_eq M hy.2, e, can_mul M (A.symm.ule hx) hy'.1, can_mul M u.2.1 hy'.1,
      ← gSec_apply_mul_of_mem_VV hl a (VV_le_VV_of_uSp_le A.ule (conj_mem_VV_of_mem_PP c (canonicalLift_mem_liftedRadical hx))) (can M u.1 * can M y')]
    congr 2; group
theorem Tp.ev_O (T : Tp M) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {ν s s'} (A : AD (𝔣.up l) (𝔣.up l') ν s s') {z g}
    (h : g ∈ Submodule.span ℂ (Sec M 𝔣 l z (M.pr ⁻¹' O0 v (𝔣.up l) (𝔣.up l') ν)) ⊔ NN M 𝔣 l l' z) :
    ∃ w, LR M l l' g w := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  suffices H : IsGenuineInducedSection M 𝔣 l z a ∧ ∃ w, LR M l l' a w by
    obtain ⟨c, w, d⟩ := H
    have := T.section_and_eventualIntegral_zero_of_mem hl A hb
    exact ⟨_, d.add (T.lcS c) (T.lcS this.1) this.2⟩
  clear h
  induction ha using Submodule.span_induction with
  | zero => exact ⟨(GenuineInducedSections M hl z).zero_mem, 0, ev_zero⟩
  | add a b _ _ c d =>
    obtain ⟨c, w, c'⟩ := c; obtain ⟨d, w', d'⟩ := d
    exact ⟨(GenuineInducedSections M hl z).add_mem c d, _, c'.add (T.lcS c) (T.lcS d) d'⟩
  | smul r a _ c => exact ⟨(GenuineInducedSections M hl z).smul_mem r c.1, c.2.elim fun _ d => ⟨_, d.smul r⟩⟩
  | mem g hg =>
    have cl : IsClosed ({x | g x = 0}ᶜ ∩ (PP M ν : Set M.G)) :=
      ((T.isLocallyConstant_of_section hg.1).isOpen_fiber 0).isClosed_compl.inter (T.isClosed_liftedParabolic ν)
    obtain ⟨D, hD, e⟩ := exists_compact_of_mem_parabolic_mul_compact hl hl' A (((T.cpt isCompact_integralSp).inter_right cl).image T.2)
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2) (by rintro _ ⟨x, hx, rfl⟩; exact hg.2 x hx.2.1)
    refine ⟨hg.1, ev_cpt (T.lcS hg.1) hD fun u hu => ?_⟩
    obtain ⟨p, hp, k, hk, c⟩ := iwasawa_decomposition_cover (𝔣.up l) (can M u.1)
    have d : u.1 = M.pr p * M.pr k := by rw [← map_mul, ← c, pr_can_eq_of_mem_uSp u.2.1]
    refine e u _ hp _ ⟨k, ⟨hk, fun o => hu ?_, ?_⟩, rfl⟩ d
    · rw [c, ((gluedSection_iff hl).1 hg.1).2 p hp, show g k = 0 from o, map_zero]
    · exact (Subgroup.mul_mem_cancel_left _ (A.par hp)).1 (d ▸ leviSp_le _ (A.S_lev u.2))
theorem Tp.ev_lev (T : Tp M) (hm : StMod n v) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') {z h w} (a : IsGenuineInducedSection M 𝔣 l z h)
    {m} (b : M.pr m ∈ leviSp v (𝔣.up l)) (e : LR M l l' h w) : LR M l l' (rt m h) (E M 𝔣 l' z m w) := by
  obtain ⟨α, hα, c, h1, h2⟩ := mod_S hm hl hl' b
  convert (e.aut (T.lcS a) α h1).map (E M 𝔣 l z m) using 1
  · funext u; rw [hα]; exact gSec_apply_can_mul_of_mem_leviSp hl a b u.2.1
  · rw [E_lev hl hl' z b, h2]; simp
theorem Tp.integ (T : Tp M) (hg : GindikinKarpelevichConvergence v n) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') : ∃ X : ℝ, ∀ z, 𝔣.Far l l' X z →
    ∀ h, IsGenuineInducedSection M 𝔣 l z h → ∀ y, Integrable (fun u : 𝔣.S l l' => 𝔣.cof y (h (can M u.1))) (μS 𝔣 l l') := by
  obtain ⟨X, hX⟩ := conv_ht hg hl hl'
  refine ⟨X, fun z hz h a y => ?_⟩
  have : CompactSpace (M.pr ⁻¹' (Kv n v : Set (Sp n (Fv F v)))) := isCompact_iff_compactSpace.1 (T.cpt isCompact_integralSp)
  have fin := ((T.isLocallyConstant_of_section a).comp_continuous
    (continuous_subtype_val (p := (· ∈ M.pr ⁻¹' (Kv n v : Set (Sp n (Fv F v))))))).range_finite
  choose C hC using cof_bdd 𝔣 y
  obtain ⟨B, hB⟩ := (fin.image C).bddAbove
  refine ((hX z hz).norm.mul_const B).mono'
    ((T.lcS a).comp (𝔣.cof y)).continuous.aestronglyMeasurable (.of_forall fun u => ?_)
  obtain ⟨p, hp, k, hk, c⟩ := iwasawa_decomposition_cover (𝔣.up l) (can M u.1)
  have d : u.1 = M.pr p * M.pr k := by rw [← map_mul, ← c, pr_can_eq_of_mem_uSp u.2.1]
  rw [c, d, ((gluedSection_iff hl).1 a).2 p hp, ht_eq hl _ hp hk, E, LinearMap.smul_apply, map_smul, norm_smul, norm_mul,
    gam_norm M (gam_spec hl hp), one_mul]
  exact mul_le_mul_of_nonneg_left ((hC _ _).trans (hB ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩)) (norm_nonneg _)
theorem J_TT (hc : CasselmanCriterionGL v) (hm : StMod n v) (hl : 𝔣.Reg l) (hl' : 𝔣.Reg l') : ∃ x : ℂ, x ≠ 0 ∧ ∀ z h,
    IsGenuineInducedSection M 𝔣 l z h → ∀ φ : 𝔣.Y →ₗ[ℂ] ℂ, ∫ u : 𝔣.S l l', φ (TT M 𝔣 l' z h (can M u.1)) ∂μS 𝔣 l l' =
      x * ∫ u : 𝔣.S l l', φ (h (can M u.1)) ∂μS 𝔣 l l' := by
  have b : M.pr (tM M 𝔣 l') ∈ leviSp v (𝔣.up l) := M.proj_auxMap_eq _ ▸ tt_lev _
  obtain ⟨α, hα, c, h1, h2⟩ := mod_S hm hl hl' b
  obtain ⟨ω, ω0, hω⟩ := exists_tensorRep_central_scalar 𝔣 hc hm l'
  have cn := fun z => (isCh_ch_of_reg hl z).ne (tt_par (v := v) (𝔣.up l'))
  have g0 : gam M (𝔣.up l) (tM M 𝔣 l') ≠ 0 := fun e => by
    simpa [e] using gam_norm M (gam_spec hl (tM_mem_PP (M := M) l'))
  refine ⟨gam M (𝔣.up l) (tM M 𝔣 l') * ch 𝔣 (𝔣.rhoL l) (tt v (𝔣.up l')) * ω * ((c : ℝ) : ℂ),
    mul_ne_zero (mul_ne_zero (mul_ne_zero g0 (cn _)) ω0) (h2 ▸ (isCh_ch_of_reg hl _).ne (leviSp_le _ b)), fun z h a φ => ?_⟩
  have : ∀ u : 𝔣.S l l', φ (TT M 𝔣 l' z h (can M u.1)) =
      gam M (𝔣.up l) (tM M 𝔣 l') * ch 𝔣 (𝔣.rhoL l) (tt v (𝔣.up l')) * ω * φ (h (can M (α u).1)) := fun u => by
    have := TT_pow (M := M) (l' := l') z 1 h (can M u.1)
    simp only [pow_one] at this
    rw [this, gSec_apply_can_mul_of_mem_leviSp hl a b u.2.1, ← hα, E, M.proj_auxMap_eq, bl_tt_eq_tB, LinearMap.smul_apply, hω, blockCharacter_add hl (tt_par _),
      blockCharacter_neg hl (tt_par _)]
    simp only [map_smul, smul_eq_mul]; have := cn z; field_simp
  simp only [this]
  rw [integral_const_mul, mul_assoc _ ((c : ℝ) : ℂ)]
  congr 1
  refine (α.toHomeomorph.measurableEmbedding.integral_map (μ := μS 𝔣 l l')
    (fun u => φ (h (can M u.1)))).symm.trans ?_
  erw [h1]; simp [NNReal.smul_def]
end SymplecticTransfer.G4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
theorem aeval_TT {i j} (P : Polynomial (R1 𝔣 i j)) (z) (f : M.G → 𝔣.Y) (x) :
    Polynomial.aeval (TT M 𝔣 l' z) (P.map (evalAtParameter z)) f x = ∑ k ∈ Finset.range (P.natDegree + 1),
      ((P.coeff k).1 z * ch 𝔣 (-z) (tt v (𝔣.up l')) ^ k) • f (x * tM M 𝔣 l' ^ k) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le), LinearMap.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, TT_pow, smul_smul, Polynomial.coeff_map]; rfl
theorem ht_ext (hl : 𝔣.Reg l) {ν d χ} (h : parabolicSp v (𝔣.up l) ≤ parabolicSp v ν) (a : IsCh ν χ)
    (b : ∀ μ, χ (tt v μ) = ch 𝔣 d (tt v μ)) {g} (hg : g ∈ parabolicSp v ν) : ht 𝔣 l d g = χ g := by
  obtain ⟨p, hp, k, hk, rfl⟩ := iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g
  have := (Subgroup.mul_mem_cancel_left _ (h hp)).1 hg
  rw [ht_eq hl _ hp hk, a.1 _ (h hp) _ this, a.2 _ this hk, mul_one, (a.mono h).ext (isCh_ch_of_reg hl d) b hp]
theorem IsCh.pow {χ} (a : IsCh (v := v) lam χ) {g} (hg : g ∈ parabolicSp v lam) (k : ℕ) : χ (g ^ k) = χ g ^ k := by
  induction k with
  | zero => simpa using a.2 1 (one_mem _) (one_mem _)
  | succ k ih => rw [pow_succ, pow_succ, a.1 _ (pow_mem hg k) _ hg, ih]
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
theorem Tp.flat_smooth (T : Tp M) {f} (h : IsFlatGenuineSection M 𝔣 l f) (hl : 𝔣.Reg l) : FSmooth fun x z => f z x := by
  refine T.smooth.2 (LA.open_of_nhds M (fun x z => f z x) ?_)
  filter_upwards [LA.ev_f M (h.1 0).2.2.2, LA.ev_K M (isOpen_Kv.mem_nhds (one_mem _))] with k a b x
  funext z
  rw [flat_eq hl h z 0, flat_eq hl h z 0 x, a, map_mul, M.projSection, ht_K hl _ _ b]
theorem Tp.rankOne_of_primitiveLocalInputs [SecondCountableTopology M.G] (T : Tp M) (I : PrimitiveLocalInputs v n) (hm : StMod n v) : StRank1 M 𝔣 := by
  intro i j l l' adj
  have hl := adj.1
  have hl' := adj.2.1
  obtain ⟨ν, A, X⟩ := adj_AD adj
  obtain ⟨P, nz, hP⟩ := T.fil I hm hl hl' A X
  obtain ⟨x₀, x0, hx⟩ := J_TT (M := M) I.2.2.1 hm hl hl'
  let B : 𝔣.Z → Module.End ℂ (M.G → 𝔣.Y) := fun z => Polynomial.aeval (TT M 𝔣 l' z) (P.map (evalAtParameter z))
  have BG : ∀ z f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l z (B z f) := fun z f h =>
    Polynomial.aeval_apply_smul_mem_of_le_comap (q := GenuineInducedSections M hl z) h _ _ (GS_le_comap_TT hl z z)
  have hΛ : ∀ z, ∃ Λ : (M.G → 𝔣.Y) →ₗ[ℂ] 𝔣.Y, ∀ f, IsGenuineInducedSection M 𝔣 l z f → LR M l l' (B z f) (Λ f) := fun z => by
    choose w hw using fun f : GenuineInducedSections M hl z => T.ev_O hl hl' A (hP z f.1 f.2)
    let Λ₀ : GenuineInducedSections M hl z →ₗ[ℂ] 𝔣.Y :=
      { toFun := w
        map_add' := fun a b => (hw (a + b)).unique isExhausted_radical_inf_opposite (by
          simpa using (hw a).add (T.lcS (BG z _ a.2)) (T.lcS (BG z _ b.2)) (hw b))
        map_smul' := fun c a => (hw (c • a)).unique isExhausted_radical_inf_opposite (by simpa using (hw a).smul c) }
    obtain ⟨Λ, e⟩ := Λ₀.exists_extend
    exact ⟨Λ, fun f h => by have := hw ⟨f, h⟩; rwa [show w ⟨f, h⟩ = Λ f from (LinearMap.congr_fun e ⟨f, h⟩).symm] at this⟩
  choose Λ hΛ using hΛ
  let 𝒜 : 𝔣.Z → (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y) := fun z => LinearMap.pi fun x => Λ z ∘ₗ rtL x
  have e𝒜 : ∀ z f x, 𝒜 z f x = Λ z (rt x f) := fun _ _ _ => rfl
  have com : ∀ z f x, 𝒜 z (rt x f) = rt x (𝒜 z f) := fun z f x => funext fun y => by
    rw [e𝒜, rightTranslate_rightTranslate]; rfl
  have sec : ∀ z f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l' z (𝒜 z f) := fun z f h => by
    refine (gluedSection_iff hl').2 ⟨LA.open_of_nhds M _ ?_, fun p hp g => ?_⟩
    · filter_upwards [LA.ev_f M h.2.2.2] with k a x
      rw [e𝒜, e𝒜, rightTranslate_mul₂, show rt (M.s k) f = f from funext a]
    · obtain ⟨u, hu, e⟩ := mp_dec hp
      have a : M.pr (mp M (𝔣.up l') p) ∈ leviSp v (𝔣.up l') := proj_liftedLeviProjection hp ▸ leviProjection_mem_leviSp hp
      generalize mp M (𝔣.up l') p = m at *
      have c := gSec_rt_of_gSec hl h g
      have d := gSec_rt_of_gSec hl c u
      have e1 : Λ z (rt u (rt g f)) = Λ z (rt g f) := by
        rw [← sub_eq_zero, ← map_sub]
        exact (hΛ z _ ((GenuineInducedSections M hl z).sub_mem d c)).unique isExhausted_radical_inf_opposite (T.section_and_eventualIntegral_zero_of_mem hl A
          (Polynomial.aeval_apply_smul_mem_of_le_comap 
            (show _ ∈ NN M 𝔣 l l' z from Submodule.subset_span ⟨u, hu, _, c, rfl⟩) _ _ (NN_TT hl z))).2
      rw [e𝒜, e𝒜, e, rightTranslate_mul₂, rightTranslate_mul₂, E_mul hl' z (leviSp_le _ a) (liftedRadical_le_liftedParabolic hu), E_u hl' z hu, mul_one, ← e1]
      refine (hΛ z _ (gSec_rt_of_gSec hl d m)).unique isExhausted_radical_inf_opposite ?_
      convert T.ev_lev hm hl hl' (BG z _ d) (lev_lev hl' l a) (hΛ z _ d) using 1
      funext y
      have : ∀ k : ℕ, tM M 𝔣 l' ^ k * m = m * tM M 𝔣 l' ^ k := fun k =>
        (Commute.pow_left (liftedTorusElement_commute_levi hl' l' a) k).eq
      simp only [B, rt, aeval_TT, mul_assoc, this]
  have lt : LocalFactorsTheory.Laurent (qv v) fun z => ch 𝔣 (-z) (tt v (𝔣.up l')) := by
    obtain ⟨e, he⟩ := exists_blockCharacter_eq_monomial hl (tt_par (v := v) (𝔣.up l'))
    simp only [he]; exact LC.laurent_comp_neg₂ (one_lt_residueCard₇ v) (LA.mono_laurent e)
  refine ⟨fun z => (P.map (evalAtParameter z)).eval x₀, 𝒜, ⟨(laurent_eval P x₀).1, nz x₀ x0,
    fun z f h => ⟨sec z f h, com z f⟩, fun f hf => ?_, ?_⟩, fun z z' e => ⟨(laurent_eval P x₀).2 z z' e, ?_⟩⟩
  · have sm := T.flat_smooth hf hl
    have yl : ∀ x, IsVectorLaurentPolynomial (qv v) fun z => 𝒜 z (f z) x := fun x => by
      refine IsEventualIntegral.laurent (h := fun z (u : 𝔣.S l l') => B z (rt x (f z)) (can M u.1)) (one_lt_residueCard₇ v) isExhausted_radical_inf_opposite ?_ (fun u => ?_) fun z => hΛ z _ (gSec_rt_of_gSec hl (hf.1 z) x)
      · simp only [B, aeval_TT, rt, mul_assoc]
        have : ∀ k : ℕ, IsLocallyConstant fun u : 𝔣.S l l' => fun z => f z (can M u.1 * (tM M 𝔣 l' ^ k * x)) :=
          fun k => (sm.rt (tM M 𝔣 l' ^ k * x)).isLocallyConstant.comp_continuous T.continuous_canonicalLift_radical_inf
        rw [IsLocallyConstant.iff_eventually_eq]
        intro u
        filter_upwards [(eventually_all_finset (Finset.range (P.natDegree + 1))).2 fun k _ =>
          (this k).eventually_eq u] with u' h
        funext z
        exact Finset.sum_congr rfl fun k hk => by rw [congrFun (h k hk) z]
      · simp only [B, aeval_TT, rt]
        refine IsVectorLaurentPolynomial.sum _ fun k _ => IsVectorLaurentPolynomial.smul ((P.coeff k).2.1.mul (lt.pow k)) ?_
        rw [funext fun z => flat_eq hl hf z 0 (can M u.1 * tM M 𝔣 l' ^ k * x)]
        exact IsVectorLaurentPolynomial.smul (ht_laurent hl _ 0) (IsVectorLaurentPolynomial.const _)
    obtain ⟨t, h1, h2⟩ := cover_cosets (iff_stab.1 sm) (T.cpt isCompact_integralSp)
    obtain ⟨m, ρ, zs, a, b⟩ := exists_laurent_sum_smul_eq_on_finset (F := fun z => 𝒜 z (f z)) t h1 (fun x hx => by
      obtain ⟨y, c, d⟩ := h2 x hx
      refine ⟨y, c, fun z => ?_⟩
      have : rt (y⁻¹ * x) (f z) = f z := funext fun g => congrFun (congrFun (mem_stab.1 d) g) z
      rw [e𝒜, e𝒜, ← mul_inv_cancel_left y x, rightTranslate_mul₂, this]) fun x _ => yl x
    have fl := fun k => flat_tw hl' (sec _ _ (hf.1 (zs k)))
    refine ⟨m, ρ, _, fun k => ⟨a k, fl k⟩, fun z => gluedSection_ext hl' (sec _ _ (hf.1 z))
      ((GenuineInducedSections M hl' z).sum_mem fun k _ => (GenuineInducedSections M hl' z).smul_mem _ ((fl k).1 z)) fun x hx => ?_⟩
    rw [b z x hx, Finset.sum_apply]
    simp only [Pi.smul_apply, ht_one hl' _ hx, one_smul]
  · obtain ⟨Xc, hX⟩ := T.integ I.2.2.2.2.1 hl hl'
    refine ⟨Xc, fun z hz f hf x y => ⟨hX z hz _ (gSec_rt_of_gSec hl hf x) y, ?_⟩⟩
    have c := gSec_rt_of_gSec hl hf x
    rw [e𝒜, ← (hΛ z _ c).integral isExhausted_radical_inf_opposite _ (hX z hz _ (BG z _ c) y)]
    show _ * ∫ u : 𝔣.S l l', 𝔣.cof y (rt x f (can M u.1)) ∂μS 𝔣 l l' = _
    generalize rt x f = h at c
    have pg : ∀ k : ℕ, IsGenuineInducedSection M 𝔣 l z ((TT M 𝔣 l' z ^ k) h) := fun k =>
      Module.End.pow_apply_mem_of_forall_mem (p := GenuineInducedSections M hl z) k (GS_le_comap_TT hl z z) h c
    have pk : ∀ k : ℕ, ∫ u : 𝔣.S l l', 𝔣.cof y ((TT M 𝔣 l' z ^ k) h (can M u.1)) ∂μS 𝔣 l l' =
        x₀ ^ k * ∫ u : 𝔣.S l l', 𝔣.cof y (h (can M u.1)) ∂μS 𝔣 l l' := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, hx z _ (pg k), ih]; ring
    simp only [B, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
      Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun k _ => (hX z hz _ (pg k) y).const_mul _, Polynomial.eval_eq_sum_range,
      Finset.sum_mul]
    simp only [integral_const_mul, pk, mul_assoc]
  · intro f hf x hx
    refine (hΛ z _ (gSec_rt_of_gSec hl (hf.1 z) x)).unique isExhausted_radical_inf_opposite ?_
    rw [e𝒜]
    convert hΛ z' _ (gSec_rt_of_gSec hl (hf.1 z') x) using 1
    funext u
    obtain ⟨χ, a, b⟩ := X (z - z') (by simp only [Pi.sub_apply]; linear_combination e)
    simp only [B, aeval_TT, rt]
    refine Finset.sum_congr rfl fun k _ => ?_
    have uν := leviSp_le _ (A.S_lev u.2)
    rw [flat_eq hl hf z z', (P.coeff k).2.2 z z' e, map_mul, ht_K hl _ _ hx, map_mul, map_pow, pr_can_eq_of_mem_uSp u.2.1,
      M.proj_auxMap_eq, ht_ext hl A.par a b (mul_mem uν (pow_mem (tt_par _) k)), a.1 _ uν _ (pow_mem (tt_par _) k),
      a.u uν u.2.1, a.pow (tt_par _), b, smul_smul, show -z' = -z + (z - z') by abel, blockCharacter_add hl (tt_par _)]
    congr 1; ring
end SymplecticTransfer.G4
theorem SymplecticTransfer.t5Rank1 : SymplecticTransfer.T5Rank1 := by
  intro F _ _ n v ψ M _ _ _ _ I B 𝔣 _
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := B.1
  exact SymplecticTransfer.G4.Tp.rankOne_of_primitiveLocalInputs ⟨h4, h5.continuous⟩ I B.2.2.1
end
end
