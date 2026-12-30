import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.ModularPointsDigits
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeToDisc

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily co)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetTheory (Loc FunOf variableMap₂)
open JetTheory.FiniteVariables X HadamardCones
namespace Si
section
variable {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {𝕂 : Fld} {V σ σ' : Type} [Fintype V] [Fintype σ] [Fintype σ'] {c : Rc A 𝕂 k ℛ 𝒞} {h : HullContext c V}
  {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y} (B : h.Br act β) (T : TE.HullAuxiliaryLaws h) {N : c.PartialDegreeName V σ}
include T
theorem sym {ξ : c.BoxesWithCopies σ} {F : NameMap₂ V σ σ} {d m I y a} {D : ℝ} (o : HullContext.DepthCondition k d) (j : c.DisjointNames N.I I) (e : ξ.Off N.I) (e' : ξ.Off I) (p : y ∈ (B.kp I).Fix) (f : N.Fit (F.ap (ξ.x V m 0)))
    (l : ∀ i, dist a (act (N.add (F.ap (ξ.x V m i))) (β (h.hp false d N.G) ⊞₂ y)) ≤ D) :
    ∃ z ∈ (B.sw ξ).Fix, dist z (β (h.hp false d (N.G + F.ap (ξ.x V m 0))) ⊞₂ y) ≤ D := by
  have s := TE.act_swap_act_add B T (ξ := ξ) (n := m) (r := F) ((IsometryFamily.cone_fixedSet _).box (TE.fix_mono B (TE.hb_mem (o := false) B T o) TE.sub_l) (TE.fix_mono B p TE.sub_r)) TE.sub_l
    fun i => TE.namesDisjoint_sup_right.2 ⟨e i, e' i⟩
  refine ⟨_, (B.sw ξ).average_mem_fix a, ?_⟩
  rw [← TE.act_nameAdd_hullPoint B T o f, ← TE.act_add_eq_of_disjoint B T f.1 j p, ← (B.iso _).box]
  refine IsometryFamily.average_mem_of_closedConvex (K := {z | ∀ i, dist z (act (N.add (F.ap (ξ.x V m i))) (β (h.hp false d N.G) ⊞₂ y)) ≤ D}) (.all fun _ => cc_ball _ _) (IsometryFamily.orb_le l ?_) 0
  rintro _ ⟨u, rfl⟩ z a i
  rw [← Equiv.swap_apply_self u.1 u.2 i, ← s]
  exact ((B.iso _).dist_eq _ _).trans_le (a _)
include B in
theorem sum_fresh_and_act_eq_self {R : σ' → Nam V σ} {y} (f : ∀ x, c.Fr N.I (R x) ∧ act (N.add (R x)) y = y) (s : Finset σ') : c.Fr N.I (∑ x ∈ s, R x) ∧ act (N.add (∑ x ∈ s, R x)) y = y := by
  induction s using Finset.induction_on with
  | empty =>
    have z := (TE.fit_zero (σ' := σ) N).1
    have := TE.act_nameAdd_add B T z z y
    rw [add_zero] at this
    exact ⟨z, ((B.iso _).1.injective this).symm⟩
  | insert x s m ih => rw [Finset.sum_insert m]; exact ⟨TE.fr_add (f x).1 ih.1, by rw [TE.act_nameAdd_add B T (f x).1 ih.1, ih.2, (f x).2]⟩
omit T
theorem isLowMap_of_eventually_low {M : ℕ → ℕ} {g : NameMap₂ V σ σ'} {i : ℕ} (a : ∀ᶠ j in c.UU, (∀ x y, Low (c.κ j ^ i) (g j x y)) ∧ c.κ j ^ (i + 1) ≤ M j) : c.IsLowMap M g := fun C => by
  filter_upwards [a, c.κ_top.eventually_ge_atTop C, c.Q_top.eventually_ge_atTop 2] with j a o q _ y
  have u : c.κ j ^ i * C ≤ M j := (Nat.mul_le_mul_left _ o).trans a.2
  refine ⟨(Nat.mul_le_mul_right _ (a.1 _ _).1).trans u, fun α => (pow_le_pow_left₀ (abs_nonneg _) ((a.1 _ _).2 α) _).trans ?_⟩
  rw [← pow_mul]
  exact (pow_le_pow_right₀ one_le_two u).trans (pow_le_pow_left₀ zero_le_two (by exact_mod_cast q) _)
theorem spread_preserves_renaming_condition {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ι ν : ExponentialSizeIndexSets c.b} {β : h.X → S.X ((one c.b).mul ν)} (B : h.Br S.ren β) :
    h.Br S.ren fun y => renamedCopies S (ι := ι) 1 (β y) := have i := spread_isometry (S := S) (ν := ν) (1 : RenamingFamily ι)
  ⟨(X.lw S).rename_iso, (X.lw S).ren_mul, fun g y a => (X.lw S).rename_one₂ g a y, fun g y m => by rw [B.ren g y m, rename_spread_of_intertwine (ρ' := 1) g g fun _ => .of_forall fun _ => (mul_one _).trans (one_mul _).symm],
    fun y y' m m' => by rw [i.dist_eq, i.nrm_eq]; exact B.sh y y' m m', fun 𝒯 => ⟨fun r x m => by beta_reduce; rw [(B.eqv 𝒯).1 r x m, i.smul],
      fun x m y m' => by beta_reduce; rw [i.dist_eq, ((B.eqv 𝒯).2 x m y m').2, i.box]; exact ⟨((B.eqv 𝒯).2 x m y m').1, rfl⟩⟩⟩
theorem add_eq {R R' : Nam V σ} {j} (e : R j = R' j) : N.add R j = N.add R' j := by simp only [PartialDegreeName.add, e]
theorem pieces_twist₂ {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ι μ ν : ExponentialSizeIndexSets c.b} {y ys} (h : S.IsDirectSumOfPieces (ι := ι.mul μ) (ν := ν) y ys) (E : ∀ j, ν.ι j → Equiv.Perm (ι.ι j)) (ρ : RenamingFamily ν) :
    S.IsDirectSumOfPieces (ι := ι.mul μ) (S.op (ι := (ι.mul μ).mul ν) (κ := (ι.mul μ).mul ν) (fun j => mx _ fun a => ((E j a.2 a.1.1, a.1.2), a.2))
      (S.gr (ι := (ι.mul μ).mul ν) (fun _ a => equivFin _ a.2) (fun j a => ρ j a.2) y)) fun q =>
      S.op (ι := ι.mul μ) (κ := ι.mul μ) (fun j => mx (R j) (E j (q j)) ⊗ₖ (1 : Matrix (μ.ι j) (μ.ι j) (R j))) (S.ren (fun j => ρ j (q j)) (ys q)) := by
  let E' : IndexEquiv₂ ((ι.mul μ).mul ν) ((ι.mul μ).mul ν) := fun j => Equiv.prodCongrLeft fun q => (E j q).prodCongr (.refl _)
  have z : blockDiagonalFamily (ι := ι.mul μ) (κ := ι.mul μ) (ν := ν) (fun j q => mx (R j) (E j q) ⊗ₖ (1 : Matrix (μ.ι j) (μ.ι j) (R j))) = fun j => mx _ (E' j) := by
    funext j; ext ⟨u, q⟩ ⟨v, q'⟩
    rw [blockDiagonalFamily, blockDiagonal_apply, matrixOfMap_kronecker_one]
    by_cases w : q = q'
    · subst w; simp [mx, E']
    · simp [mx, E', w]
  have := (X.pl S).op _ _ _ ((X.pl S).gr (ι := ι.mul μ) (ν := ν) (fun _ a => equivFin _ a.2) (fun j a => ρ j a.2) _ _
    (fun j a a' z => by simp only [(equivFin _).injective (Fin.ext z)]) h) ((congrArg S.AsymptoticMatrixCondition z).mpr (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E'))
  rw [z] at this
  refine ((X.pl S).congr _ _ _ this).2 (.of_forall fun q => congrArg _ ?_)
  have g := (X.lw S).grading_rename_compat 0 1 (fun j => ρ j (q j)) 1 (ys q) (fb _)
  rw [(X.lw S).gr_zero, renaming_one_apply₂] at g
  rw [g]
  exact congrFun ((X.lw S).gr_congr _ _ _ _ (.of_forall fun j => ⟨by simp, funext fun _ => ((mul_one _).trans (mul_one _)).symm⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) _
end
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {n₁ : ℕ → ℕ} {π : c.Pt p} {Λ : π.Loc}
theorem pieces_move {y ys} (h : π.w.S.IsDirectSumOfPieces (ι := c.F₁.mul Λ.o.ix) y ys) (t x F) : π.w.S.IsDirectSumOfPieces (ι := c.F₁.mul Λ.o.ix) (Λ.mv N t x F y) fun q => o₁ π.w.S Λ.o.ix
    (fun j => mx _ (rE (fun j => t j (Λ.sh j (q j).1)) j)) (π.w.S.ren (N.add fun j ω α => x j ω • auxiliaryTransform ((q j).2 ·) (F j α)) (ys q)) := by
  have := pieces_twist₂ h (fun j q => (((c.eF j).trans (.mulRight (PeriodBoundGradedLattices.unitOrOne₂ (t j (Λ.sh j q.1))))).trans (c.eF j).symm).prodCongr (.refl _))
    fun j q => N.add (fun j' ω α => x j' ω • auxiliaryTransform (q.2 ·) (F j' α)) j
  have z : ∀ q : ∀ j, Λ.B.ι j, (N.add fun j ω α => x j ω • auxiliaryTransform ((q j).2 ·) (F j α)) = fun j => N.add (fun j' ω α => x j' ω • auxiliaryTransform ((q j).2 ·) (F j' α)) j :=
    fun q => funext fun _ => add_eq (by rfl)
  simp only [z]
  unfold Loc.mv o₁
  unfold auxiliaryTransform at this ⊢
  exact this
theorem isTranslationByMultiples_short (s : c.NodeClassWithJet) (x) (σ : ∀ j, c.Gx.ι j) : IsTranslationByMultiples n₁ fun j => s.tr (false, x, n₁) j (σ j) := .of_forall fun j => ⟨rfl, fun x s => by
  simp only [NodeClassWithJet.tr, Matrix.mul_apply, Matrix.sum_apply, single_apply]
  exact Finset.dvd_sum fun _ _ => Dvd.dvd.mul_left (Finset.dvd_sum fun _ _ => by split_ifs <;> simp) _⟩
theorem exists_with_prescribed_size (p : ∀ᶠ j in c.UU, 2 ≤ c.μ' j) : ∃ ξ : c.BoxesWithCopies c.σU, ξ.m = c.μ' ∧ ∀ i, ∀ᶠ j in c.UU, ∀ α, ξ.e j (i, α) = pl' c i j α := by
  refine ⟨⟨_, fun j => ⟨fun x => if ix c x.1 x.2 < c.J j then pl' c x.1 j x.2 else Finset.univ.sup (c.nl j) + 1 + ix c x.1 x.2, fun x x' z => ?_⟩, p⟩, rfl,
    fun i => (eventually_block_index_lt i).mono fun j a α => if_pos (a i le_rfl α)⟩
  have b := fun y => Finset.le_sup (f := c.nl j) (Finset.mem_univ y)
  refine Prod.ext_iff.2 (block_index_inj ?_)
  beta_reduce at z
  split_ifs at z with u v v
  · simpa [Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt v] using congrArg Fin.val (Sum.inr_injective ((c.nl j).injective z))
  · exact absurd (z.ge.trans (b _)) (by omega)
  · exact absurd (z.le.trans (b _)) (by omega)
  · omega
theorem op_copy_copiedPoint_eq {a : BoxSides c.b c.V} {ν : ExponentialSizeIndexSets c.b} {θ : Mat c.F.L (c.O e) ((c.O a).mul ν)} (Q : c.S.AsymptoticMatrixCondition θ) : c.S.op θ (c.S.cp 1 (pq a (tl c n₁))) = pq e (tl c n₁) :=
  (congrArg (c.S.op θ) (Ca.cp_pt (S := c.K.S) (Y' := tl c n₁) small_tailDigits (.of_forall fun _ _ => ⟨funOf_refl _, funOf_refl _⟩))).trans (Ca.op_pt (S := c.K.S) (θ := θ) small_tailDigits Q)
theorem pw {x : ℕ} (i) (u : 2 ≤ x) : x ^ i + 1 ≤ x ^ (i + 1) := Nat.pow_lt_pow_right u i.lt_succ_self
theorem near {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ν : ExponentialSizeIndexSets c.b} (M : c.Nms c.V) (o : c.DisjointNames N.I (Base (c := c))) {G I} (fr : c.Fr N.I G) (d : TE.Dep c.toRc I G)
    (d' : c.DisjointNames I (Ca.nms c)) {y x} (f : S.ren (N.add G) y = y) : dist (S.gr (ι := c.F₁.mul ν) (fun _ x => equivFin _ x.1) (fun j x => (ρF c j x.1)⁻¹) y)
      (S.ren (N.add G) (renamedCopies S 1 x)) ≤ dist y (renamedCopies S (ρF c) x) := by
  rw [rename_spread_of_intertwine (ρ' := 1) _ _ fun _ => .of_forall fun _ => (mul_one _).trans (one_mul _).symm, ← grade_spread (ρ := ρF c), ← rename_spread_of_intertwine (ρ := ρF c) (N.add G) _ fun q => ?_]
  · refine (((X.lw _).gr_lip _ _).1.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, ← ((X.lw _).rename_iso (N.add G)).dist_eq y (renamedCopies S (ρF c) x), f]
  filter_upwards [(M.comm N _ (fun j => ρF c j (q j)) fr ((π_rn.and o).mono fun j u => ⟨_, u.1 _, u.2.symm⟩)).2, TE.rename_eq_of_keeps (g := fun j => ρF c j (q j))
    (d'.mono fun j u ω x v => (c.π_eq j _ ω).2 x fun y z => Finset.disjoint_left.1 u v (by simp [Ca.nms, z])) d] with j u v
  rw [u, add_eq v]
section
variable {h : HullContext c.toRc c.V} {Y : Type} [MetricSpace Y] [Hadamard Y] [HCone Y] {act : (ℕ → Ren) → Y → Y} {β : h.X → Y} (B : h.Br act β) (T : TE.HullAuxiliaryLaws h)
include T
theorem pos_pt (P : h.Prd) : B.Pos (Ca.nms c) (β (pq h.e (tl c n₁))) := by
  have bn := copiedPoint_mem_dependentSet (e := h.e) (small_tailDigits (M := n₁)) tailDigits_depends_on_names
  refine ⟨(TE.mem_fix_keeps_iff B).2 fun g u => (B.ren g _ bn.1).symm.trans (congrArg β (IsometryFamily.fix_of.1 bn.2 ⟨g, u⟩)), fun σ _ N' d' o' j' => ?_⟩
  have g := (T.H.ex false d' _ o' (TE.gd_G T.M N')).1
  have u := B.sh _ _ bn.1 g.2.1
  have v : ip (h.hp false d' N'.G) (pq h.e (tl c n₁)) = 0 := inner_eq_zero_of_mem_dependentSet P o' j' g ((h.e_eq.and (c.sc_Q 5 (r := 0) (i := 2) (by omega) (by have := h.E3; omega)).lt).mono
    fun j u v => by rw [u.1]; simpa using u.2.le) _ bn
  have u' := pow_le_pow_left₀ dist_nonneg u.1 2
  rw [dist_sq_eq, dist_sq_eq, u.2, (B.sh _ _ g.2.1 bn.1).2, coneInner_comm _ (h.hp _ _ _), v] at u'
  linarith
include B in
theorem fix_ap (o : c.DisjointNames N.I (Base (c := c))) {ξ : c.BoxesWithCopies c.σU} (em : ξ.m = c.μ') {i} (ee : ∀ᶠ j in c.UU, ∀ α, ξ.e j (i, α) = pl' c i j α) {F : NameMap₂ c.V c.σU c.σU} {y}
    (f : ∀ β, act (N.add fun j ω α => col (c := c) (false, ix c i β, n₁) j ω • F j α β) y = y) : act (N.add (F.ap (ξ.x c.V (n₁ ·) i))) y = y :=
  (TE.act_nameAdd_congr B (ee.mono fun j u => funext₂ fun ω α => by
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]; refine Finset.sum_congr rfl fun β _ => ?_
    show F j α β * .C (n₁ j * iv (coord (ξ.m j) (ξ.e j (i, β))) ω) = (n₁ j * iv (coord (c.μ' j) (pl' c i j β)) ω) • F j α β
    rw [u, em, mul_comm]; exact MvPolynomial.C_mul') _).trans (sum_fresh_and_act_eq_self B T (fun β =>
    ⟨TE.fr_of (.of_forall fun j _ _ u => by simp only [Cx.col, cond, sho, iv, TN.co_eq (u _ (show nm (c.μ' j) (pl' c i j β) ∈ (Base (c := c) j : Set Name) by
      simp [Cx.Base]))]) (TE.namesDisjoint_symm o), f β⟩) Finset.univ).2
omit T
theorem l8 (E : 64 ≤ c.E) : ∀ᶠ j in c.UU, (c.τ j ^ 3 + 1) * (c.κ j ^ 8 + 1) * c.sc 2 j ≤ c.sc 1 j * c.τ j ^ 4 := by
  filter_upwards [(c.sc_sc 4 (r := 9) (i := 2) (i' := 1) (by omega) (by omega)).lt, c.τ_top.eventually_ge_atTop 2, c.κ_top.eventually_ge_atTop 2] with j u v v'
  exact (((Nat.mul_le_mul_right _ (Nat.mul_le_mul (pw 3 v) (pw 8 v'))).trans_eq (by ring)).trans u.le).trans (Nat.le_mul_of_pos_right _ (by positivity))
theorem small_jets_null (At : h.Ats (n := n) π.w) (dp : π.w.SmallJetsCondition) {o : BoxSides c.b (Fin n)} {ψ} (J : IsJ (c := c.toRc) o ψ) (πr : π.r = rr c.toRc) (E : 64 ≤ c.E) (q : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j)
    (U : Fin ((n + 2) * (2 * c.B + 1) + 3) ↪ c.V) {w : ℕ → c.V → _} {b} {D : NameMap₂ c.V c.σU c.σU} {R} (f : N.Fit R) (dR : ∀ᶠ j in c.UU, ∀ ω x, (R j ω x).totalDegree = 0)
    (ok : ∀ᶠ j in c.UU, (InC π.io (c.τ j ^ 3) (w j) ∧ Nr' π.io (π.r j) (o.e j) (w j) (b j)) ∧ (∀ i, o.e j i = c.Q₀ j) ∧ c.κ j ^ 9 ≤ N.K j ∧ ∀ α β, Low (c.κ j ^ 8) (D j α β) ∧
      (∀ i, (D j α β).degreeOf (U i) = 0) ∧ MumfordTateTateForms.LU.S.Tiny (w j) (2 * k) (fun _ => 4 * k * c.Q₀ j) ((p : ℝ) ^ c.Q₀ j)⁻¹ (D j α β)) :
    π.w.S.ren (N.add (D.ap R)) ((π.w.wi dp).bar h (pull b ψ) (h.hp false (fun _ => 2 * k) N.G)) = (π.w.wi dp).bar h (pull b ψ) (h.hp false (fun _ => 2 * k) N.G) := by
  obtain ⟨C, st⟩ := At.star
  obtain ⟨b', lb, eb⟩ := ex_B q
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have lD : c.IsLowMap N.K D := isLowMap_of_eventually_low (ok.mono fun j u => ⟨fun α β => (u.2.2.2 α β).1, u.2.2.1⟩)
  refine st dp _ ψ (c.τ · ^ 3) (c.κ · ^ 8) w _ _ _ b' ((Fin.castLEEmb (by rw [Fintype.card_fin]; gcongr)).trans U) N _ R J
    (by rw [πr]; exact littleO_intermediateScale_of_le ((l8 E).mono fun j u => ⟨by norm_cast, u⟩)) lD f ⟨TE.fr_ap f.1 _, TE.lo_ap (TE.big N) lD f.2⟩ ?_
  filter_upwards [ok, eb, c.κ_top.eventually_ge_atTop 2, dR, intermediateScale_much_less_initial (C + 1), (c.κτ_Q₀ 0 (r := 18) (by omega)).le (C * (n + 2)), (c.κτ_Q₀ 3 (r := 0) (by omega)).lt]
    with j ok eb k2 dR rQ kQ tQ
  rw [← πr] at rQ
  obtain ⟨cn, ae, k9, ok⟩ := ok
  refine ⟨cn.1, cn.2, le_trans ?_ eb.1, eb.2, (Nat.pow_le_pow_right (by omega) (by omega)).trans k9, fun i β => ⟨fun α => (ok α β).2.1 _,
    fun ω => Nat.le_zero.1 ((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (dR ω β))⟩, fun α β => ⟨(ok α β).1, fun u v l l' =>
      ((ok α β).2.2 u v l fun i => by simpa only [ae] using l' i).trans (inv_anti₀ (pow_pos (zero_lt_one.trans_le p1) _)
        (pow_le_pow_right₀ p1 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans rQ)))⟩⟩
  simp only [ae, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_zero, one_mul, mul_one] at kQ tQ ⊢
  have := (Nat.le_mul_of_pos_left _ C.succ_pos).trans rQ
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pw 8 k2) 2)) (show _ ≤ (n + 2) * c.Q₀ j by linarith)).trans ?_
  rw [sq (c.Q₀ j), ← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_trans (le_of_eq (by ring)) kQ)
end
end Si

end TranscendenceDegreeOne.E
