import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ValuesOnModules
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ScalesMostPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Laws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open Lg JetTheory.FiniteVariables
open JetTheory (variableMap₂ pr CoordinateRestriction₂)
section
variable {b : Base} {F k τ : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {S : Sys W b k} {ι : ExponentialSizeIndexSets b}
  [∀ j, Fintype (τ j)] [∀ j, DecidableEq (τ j)] {B : BoxFamily b τ} {i D : ℕ → ℕ}
theorem kron_pow {R α β : Type} [CommRing R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (N : Matrix β β R) (n : ℕ) :
    ((1 : Matrix α α R) ⊗ₖ N) ^ n = 1 ⊗ₖ (N ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← mul_kronecker_mul, Matrix.one_mul, pow_succ]
variable (B) in
def BoxFamily.sh (m : U.IndexedModules k τ i ι) : U.IndexedModules k τ i (B.ix.mul ι) where
  w j y v := m.w j y.2 v + (y.1 v : ℕ)
  φ j := (blockMatrixSubstitutionHom (m.φ j)).comp ((diagonalRingHom _ _).comp (Pi.ringHom fun c : ExponentBox₅ (B.n j) => av fun v => (X v : MvPolynomial (τ j) ℤ) + (c v : ℕ)))
  blk := m.blk.mono fun j h => by
    have e : ∀ v y z, (blockMatrixSubstitutionHom (m.φ j)).comp ((diagonalRingHom _ _).comp (Pi.ringHom fun c : ExponentBox₅ (B.n j) => av fun v => (X v : MvPolynomial (τ j) ℤ) + (c v : ℕ))) (X v) y z =
        if y.1 = z.1 then m.φ j (X v) y.2 z.2 + if y.2 = z.2 then ((y.1 v : ℕ) : k j) else 0 else 0 := fun v y z => by
      change m.φ j (diagonal _ y.1 z.1) y.2 z.2 = _
      by_cases e : y.1 = z.1
      · rw [if_pos e, ← e, diagonal_apply_eq]
        exact (congrArg (m.φ j · y.2 z.2) (evalAt_X₂ _ v)).trans (by rw [map_add, map_natCast, Matrix.add_apply, Matrix.natCast_apply]; split_ifs <;> simp)
      · rw [if_neg e, diagonal_apply_ne _ e, map_zero, Matrix.zero_apply]
    refine ⟨fun v y z n u => ?_, fun v => Eq.trans (congrArg (· ^ i j) ?_) ((kron_pow (m.φ j (X v) - diagonal fun x => (m.w j x v : k j)) _).trans (by rw [h.2 v, kronecker_zero]))⟩
    · rw [e] at n
      split_ifs at n with a a'
      exacts [by rw [a, a'], by simp [a, h.1 v _ _ (by simpa using n) u], (n rfl).elim]
    · ext y z
      rw [Matrix.sub_apply, e, kronecker_apply, Matrix.sub_apply, one_apply, diagonal_apply, diagonal_apply]
      clear e h
      by_cases a : y.1 = z.1 <;> by_cases a' : y.2 = z.2 <;> simp only [a, a', Prod.ext_iff, if_true, if_false, and_true, and_false, false_and] <;> push_cast <;> ring
theorem BoxFamily.sh_tw (m : U.IndexedModules k τ i ι) : IntertwinesOnGoodColumns (μ := B.ix.mul ι) (fun j _ => D j) (fun j P => (J ℤ (B.n j) P).map (Int.castRingHom (k j)) ⊗ₖ (1 : Matrix (ι.ι j) (ι.ι j) (k j)))
    (fun j z => JetBoxIndexCondition (fun _ => D j) z.1) (B.sh m).φ (B.tr m.φ) := .of_forall fun j P d y z e => by
  simp only [← blockSubst_intCast_eq_kronecker (m.φ j), BoxFamily.tr, ← blockSubst_mul]
  refine (congrFun₂ (blockSubst_mul _ _ _) y z).symm.trans (congrArg (m.φ j · y.2 z.2) ?_)
  have := box_sum (e := B.n j) (aeval fun v => (X v : MvPolynomial (τ j) ℤ) + (y.1 v : ℕ)).toLinearMap (P * monomial (mon z.1) 1) fun s h =>
    .inl (lt_of_coeff (fun v => by have := d v; have := not_le.1 (not_exists.1 e v); simp only [mon_apply] at *; omega) h)
  have a : ∀ c : ExponentBox₅ (B.n j), av (fun v => (X v : MvPolynomial (τ j) ℤ) + (y.1 v : ℕ)) (monomial (mon c) 1) = BoxValueMatrix _ X y.1 c := fun c => (evalAt_monomial₂ _ _ _).trans (by simp [BoxValueMatrix])
  refine (diagonal_mul _ _ _ _).trans (Eq.trans ?_ (this.symm.trans (Finset.sum_congr rfl fun c _ => ?_)))
  · exact (congrArg (HMul.hMul _) (a _).symm).trans (map_mul (av _) _ _).symm
  · exact (Algebra.smul_def _ _).trans ((mul_comm _ _).trans (congrArg₂ (· * ·) (a c) (eq_intCast _ _)))
def md0 (p : ∀ᶠ j in (b.U : Filter ℕ), 0 < i j) (ι : ExponentialSizeIndexSets b) : U.IndexedModules k τ i ι where
  w := 0
  φ j := (scalar _).comp (av 0)
  blk := p.mono fun j p => ⟨fun _ _ _ _ _ => rfl, fun v => by simp [p.ne']⟩
theorem par_cp1 {μ : ExponentialSizeIndexSets b} {z} (t : Tight W (ι := ι) z) : S.cp (ν := μ) 1 (S.par z) = S.par (ι := ι.mul μ) fun j a => z j a.1 :=
  (S.partition_copy _ _ t).trans (congrArg _ (funext₂ fun _ _ => one_smul Ren _))
theorem value_of_eventually_isUnit_of_tendsto {ζ : ∀ j, (τ j → ℤ) → (W j).M.F} (p : ∀ᶠ j in (b.U : Filter ℕ), 0 < i j) (u : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (BoxValueMatrix (B.n j) (0 : τ j → k j)))
    (l : Tendsto (fun j => ∑ v, (D j : ℝ) / B.n j v) b.U (𝓝 0)) (t : Tight W (ι := B.ix) fun j c => ζ j fun v => (c v : ℕ))
    (H : ∀ κ (m m' : U.IndexedModules k τ i κ) θ, IsQuasiIsomorphism₂ θ → U.TwI m m' θ D → S.op θ (S.par fun j y => ζ j (m.w j y)) = S.par fun j y => ζ j (m'.w j y))
    {X₀} (h : S.op (ι := B.ix) (κ := B.ix) (fun j => BoxValueMatrix _ 0) X₀ = S.par (ι := B.ix) fun j c => ζ j fun v => (c v : ℕ)) (m : U.IndexedModules k τ i ι) :
    S.op (B.tr m.φ) (S.cp 1 X₀) = S.par fun j y => ζ j ((B.sh m).w j y) := by
  have e : ∀ j, B.tr (md0 (k := k) p ι).φ j = BoxValueMatrix _ 0 ⊗ₖ 1 := fun j => by simp [BoxFamily.tr, md0, ← blockSubst_map, shiftedGridMatrix_map, blockSubst_scalar_eq_kronecker]; rfl
  have u' : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (B.tr (md0 (k := k) p ι).φ j) := u.mono fun j u => by rw [e, ← blockSubst_scalar_eq_kronecker]; exact isUnit_blockSubst _ u
  have q := (BoxFamily.q_tr u m.φ).mul (IsQuasiIsomorphism₂.unit (u'.mono fun _ => isUnit_nonsing_inv_iff.2))
  have l' : B.ix.Lil fun j => card {a // JetBoxIndexCondition (n := B.n j) (fun _ => D j) a} :=
    squeeze_zero (fun _ => by positivity) (fun j => (div_le_iff₀ (B.ix.pos j)).2 (card_box_edge_le _ (B.pos j))) l
  rw [← H _ _ _ _ q ((B.sh_tw (md0 p ι)).twI (B.sh_tw m) u' ((l'.mul ι).1.congr fun j => by
    rw [show {z : ExponentBox₅ (B.n j) × ι.ι j | JetBoxIndexCondition (fun _ => D j) z.1} = {a | JetBoxIndexCondition (fun _ => D j) a} ×ˢ Set.univ by ext; simp, Set.ncard_prod,
      ← Nat.card_eq_fintype_card, Set.ncard_univ, Nat.card_eq_fintype_card (α := ι.ι j), Nat.cast_mul]; rfl)),
    show S.par (fun j y => ζ j ((B.sh (md0 (k := k) p ι)).w j y)) = S.op (B.tr (md0 p ι).φ) (S.cp 1 X₀) by
      rw [funext e, operator_kronecker_copies S (.unit (ι := B.ix) u), h, par_cp1 t]; simp [BoxFamily.sh, md0],
    ← S.op_mul _ _ q (.unit u')]
  exact (congrFun (op_congr S (BoxFamily.q_tr u _) (u'.mono fun j u => (nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u)).symm)) _).symm
end
section
variable {β G : ℕ} {𝓘 : Finset Name} {f : NameSampleSpace → ℤ} {r : ℝ} (two : 2 ≤ β) (fr : nm β G ∉ 𝓘) (d : DependsOn f (𝓘 : Set Name)) (bd : ∀ ω, |(f ω : ℝ)| ≤ r)
include two fr d bd
theorem auxiliaryTransform : ∃ g : Ren, (∀ {Γ : Type} {Y : NameSampleSpace → Γ}, DependsOn Y (𝓘 : Set Name) → variableMap₂ g Y = Y) ∧
    pr (fun ω => variableMap₂ g (iv (coord β G)) ω ≠ iv (coord β G) ω + f ω) ≤ r / β := by
  have : NeZero β := ⟨by omega⟩
  have c := JetTheory.Vars.dependsOn_coord β G
  obtain ⟨g, -, -, a, e⟩ := U.shift_on (I := insert (nm β G) 𝓘) (JetTheory.Vars.unif_coord_one two G)
    (JetTheory.indep_of_disjoint c (dependsOn_coordinateRestriction₃ 𝓘) (by simpa using fr)) (c.mono (by simp)) ((dependsOn_coordinateRestriction₃ 𝓘).mono (by simp)) (fun x => f (extend 𝓘 x)) fun ω => bd _
  exact ⟨g, fun h => JetTheory.FreshCopies.varMove_eq_of_funOf (JetTheory.FreshCopies.funOf_coordinateRestriction₂ h) a, by simpa only [apply_extend_coordinateRestriction d] using e⟩
theorem adm_star {t : ℝ} (l : r / β ≤ t⁻¹ ^ 5) : U.Adm t β (iv (coord β G) + f) :=
  have : NeZero β := ⟨by omega⟩
  let ⟨g, _, e⟩ := auxiliaryTransform two fr d bd
  U.adm_of_near two ((JetTheory.Vars.unif_coord_one two G).variableMap₃ g) (JetTheory.Vars.loc₂ (U.loc_iv _ _) ⟨_, d⟩ (· + ·)) (e.trans l)
variable {τ : Type} [Fintype τ]
omit two fr d bd
def em (τ : Type) : Option τ ↪ τ → ℕ := ⟨fun o v => if o = some v then 1 else 0, fun o o' h => by
  rcases o with _ | u <;> rcases o' with _ | u'
  exacts [rfl, by simpa using congrFun h u', by simpa using congrFun h u, by simpa using congrFun h u']⟩
def M1 (τ : Type) [Fintype τ] : Finset (τ → ℕ) := Finset.univ.map (em τ)
def eM (τ : Type) [Fintype τ] : Option τ ≃ M1 τ := .ofBijective (fun o => ⟨em τ o, by simp [M1]⟩)
  ⟨fun _ _ h => (em τ).2 (congrArg Subtype.val h), fun ⟨_, h⟩ => let ⟨o, _, e⟩ := Finset.mem_map.1 h; ⟨o, Subtype.ext e⟩⟩
theorem isLowerSet_degreeOneMonomials : IsLowerSet (M1 τ : Set (τ → ℕ)) ∧ ∀ x ∈ M1 τ, ∀ v, x v ≤ 1 := by
  simp only [M1, Finset.coe_map, Finset.mem_map]
  refine ⟨?_, by rintro _ ⟨o, -, rfl⟩ v; simp only [em, Function.Embedding.coeFn_mk]; split_ifs <;> simp⟩
  rintro _ y l ⟨o, -, rfl⟩
  by_cases z : ∀ v, y v = 0
  · exact ⟨none, by simp, funext fun v => by simp [em, z]⟩
  obtain ⟨u, z⟩ := not_forall.1 z
  obtain rfl : o = some u := by_contra fun n => z (by simpa [em, n] using l u)
  refine ⟨some u, by simp, funext fun v => le_antisymm ?_ (l v)⟩
  by_cases e : u = v
  exacts [by subst e; simp [em]; omega, by simp [em, e]]
theorem taylor_degreeOne_eq {R : Type} [CommRing R] (E : Option τ → R) (w : τ → ℤ) : U.tay (fun m => E ((eM τ).symm m)) w (eM τ none) = E none + ∑ v, w v * E (some v) := by
  rw [U.tay, ← (eM τ).sum_comp]
  simp only [Equiv.symm_apply_apply]
  simp [eM, em]
include two fr d bd in
theorem hat_star {μ l : τ → ℕ} (m : ℕ) [NeZero m] {M : ℕ} (h : 2 ≤ m) (h₀ : m * M ≤ β) (h₁ : ∀ v, m * M ≤ μ v ∧ nm (μ v) (l v) ∈ 𝓘) (i : l.Injective) (M0 : 0 < M) :
    ∃ E : NameSampleSpace → M1 τ → ZMod m, JetTheory.Unif E ∧ ∀ w : τ → ℤ, pr (fun ω => U.tay (E ω) w (eM τ none) ≠
      (iv (coord β G) ω + (∑ v, w v * iv (coord (μ v) (l v)) ω + f ω) : ℤ)) ≤ (card τ + 1) / M + r / β := by
  obtain ⟨g, a, e⟩ := auxiliaryTransform two fr d bd
  have t : ∀ o : Option τ, m * M ≤ o.elim β μ := fun o => by cases o; exacts [h₀, (h₁ _).1]
  have t' : ∀ o : Option τ, m ≤ o.elim β μ := fun o => (Nat.le_mul_of_pos_right _ M0).trans (t o)
  have : ∀ o : Option τ, NeZero (o.elim β μ) := fun o => ⟨by have := t' o; omega⟩
  have u := (U.unif_coords (β := fun o : Option τ => o.elim β μ) (fun o => h.trans (t' o)) (l := fun o => o.elim G l) fun o o' z => by
    rcases o with _ | u <;> rcases o' with _ | u'
    exacts [rfl, (fr (by rw [show nm β G = _ from z]; exact (h₁ _).2)).elim, (fr (by rw [show nm β G = _ from z.symm]; exact (h₁ _).2)).elim,
      congrArg _ (i (congrArg Prod.snd z))]).variableMap₃ g
  obtain ⟨E, u', -, p⟩ := U.hats m (X := fun o => variableMap₂ g (coord _ _)) u (JetTheory.Vars.indep_const u.1) t'
  refine ⟨fun ω x => E ((eM τ).symm x) ω, U.unif_inst (unif_equiv u' (Equiv.arrowCongr (eM τ) (.refl _))), fun w =>
    (JetTheory.Vars.prob_le_add₃ fun ω x y => ?_).trans (add_le_add ((U.parts_lemma120 _).trans ((Finset.sum_le_card_nsmul _ _ (M : ℝ)⁻¹ fun o _ => (p o).trans ?_).trans_eq ?_)) e)⟩
  · push_neg at x y ⊢
    rw [taylor_degreeOne_eq fun o => E o ω, x, show JetTheory.rs m (iv (variableMap₂ g (coord (none.elim β μ) (none.elim G l)))) ω = ((iv (coord β G) ω + f ω : ℤ) : ZMod m) from congrArg Int.cast y]
    simp only [x, Option.elim, fun v => a ((JetTheory.Vars.dependsOn_coord (μ v) (l v)).mono (by simpa using (h₁ v).2)), JetTheory.rs]
    push_cast; ring
  · rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos _)), inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 M0)]; exact_mod_cast t o
  · simp [div_eq_mul_inv]
end
theorem starredAtom_degreeOne_eq {A : Arith} {w : ℕ} (𝒮 : U.PrimeJetSystems A (w + 1)) {q : Nat.Primes} (h : 7 ≤ q.1) (t a T : ℝ) {τ : Type} [Fintype τ] {E : NameSampleSpace → M1 τ → ZMod (q.1 ^ (w + 1))}
    (u : JetTheory.Unif E) (s) : JetTheory.Unif (fun ω => U.tay (E ω) s (eM τ none)) ∧
      U.zs 𝒮 q t a T (fun α : M1 τ => 1 - ∑ v, α.1 v) (fun α ω => U.tay (E ω) s α) = U.zs 𝒮 q t a T (fun _ : Unit => 1) fun _ ω => U.tay (E ω) s (eM τ none) := by
  have u := ((U.depthJetSum_laws (𝒮 q h).1 (a := a) (b := T)).jet E 1 s s isLowerSet_degreeOneMonomials.1 (U.unif_inst u) (by omega)).1
  refine ⟨(JetTheory.unif_pi_iff.1 u).1 _, ?_⟩
  rw [U.zs, U.zs, dif_pos h, dif_pos h, U.jetSum_comp_embedding _ (U.unif_inst u) ⟨fun _ : Unit => eM τ none, fun _ _ _ => rfl⟩ fun α z => ?_]
  · congr 2; ext; simp [eM, em]
  obtain ⟨_ | v, rfl⟩ := (eM τ).surjective α
  exacts [⟨(), rfl⟩, (z (by simp [eM, em])).elim]

end TranscendenceDegreeOne.E
