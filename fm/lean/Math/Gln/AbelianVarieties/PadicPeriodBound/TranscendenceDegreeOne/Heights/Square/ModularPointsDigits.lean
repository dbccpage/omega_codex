import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.ShapesAndCones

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
open JetTheory (Loc Indep FunOf pair variableMap₂)
open JetTheory.FiniteVariables X HadamardCones
namespace Si
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {Γ : ℕ → Type} {Y : Ca.Vr Γ} {t : ∀ j, c.AffineMapsAtLevel j} {M n₁ : ℕ → ℕ}
theorem dig {L m μ : ℕ} [NeZero L] [NeZero μ] (h : m * μ ∣ L) (z : ZMod L) (ξ : ZMod μ) (w) (e : w = (z + m * ((ξ.val : ℤ) : ZMod L)).val % (m * μ)) :
    w % m = z.val % m ∧ w / m = (ξ + (z.val / m : ℕ)).val := by
  have p : 0 < m := Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos h (NeZero.pos L))
  rw [show z + m * ((ξ.val : ℤ) : ZMod L) = (z.val + m * ξ.val : ℕ) by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Int.cast_natCast], ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ h] at e
  rw [e, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ p, ← ZMod.val_natCast (n := μ), Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  exact ⟨rfl, rfl⟩
theorem sum_single_mul_of_injective {σ I J R : Type} [Fintype σ] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R] {f : σ → I} (i : f.Injective) (s : σ → J) (r : R) (x : J → R) (α) :
    ∑ y, (∑ β, single (f β) (s β) r) (f α) y * x y = r * x (s α) := by
  simp [Matrix.sum_apply, single_apply, i.eq_iff, ite_and]
variable (c) in
def zCoordinateOnU (j : ℕ) (ω : NameSampleSpace) (α : c.σU) : c.Zn j := Ca.zv c j ω ((Uz δ).at _ α)
variable (c) in
abbrev tl (M : ℕ → ℕ) (j : ℕ) (ω : NameSampleSpace) (α : c.σU) : ℕ := letterCount₂ (c := c) M (Uz δ) j α ω
theorem at_inj (j) : Function.Injective ((Uz δ).at (g := g) (δ := δ) (c.J j)) := fun _ _ z => Subtype.ext (congrArg Prod.fst z)
theorem funOf_tailDigits (j) : FunOf (tl c M j) (Ca.zv c j) := fun _ _ z => funext fun α => congrArg (fun x : c.LevelRowIndex j → c.Zn j => (x ((Uz δ).at _ α)).val % M j) z
theorem small_tailDigits : Sm c (tl c M) := (Ca.rowForm_through_coordinateVector (N := M) (ρ := fun j => (Uz δ).at (c.J j)) (h := 1)).2.mono (.of_forall fun j _ _ z => funext fun α =>
  (Ca.transformedResidue_one _ _ _).symm.trans ((congrFun z α).trans (Ca.transformedResidue_one _ _ _)))
theorem names_subset_base : TE.Sub c.toRc (Ca.nms c) (Base (c := c)) := .of_forall fun _ => Finset.subset_union_left.trans Finset.subset_union_left
theorem tailDigits_depends_on_names : TE.Dep c.toRc (Ca.nms c) (tl c M) := .of_forall fun j => dependsOn_funOf (Ca.coordinateVector_dependsOn_names j) (funOf_tailDigits j)
theorem dep_π (d : TE.Dep c.toRc (Base (c := c)) Y) (u : ∀ j, (c.AffineMapsAtLevel j)ˣ) : TE.Dep c.toRc (Base (c := c)) (vm (fun j => c.π j (u j)) Y) := (d.and π_rn).mono fun j a => by
  simpa using TN.dependsOn_rename_union (a.2 _) a.1
theorem move_tailDigits_eq_mod (h : IsTranslationByMultiples n₁ t) : ∀ᶠ j in c.UU, ∀ ω α, vm (πi t) (tl c M) j ω α = (zCoordinateOnU c j ω α + ∑ s, (t j).b ((Uz δ).at _ α) s *
    (cond s.1 (c.ξ j ((), s.2) ω) (iv (coord (c.μ' j) (c.nl j (.inr s.2))) ω) : ℤ)).val % M j := h.mono fun j h ω α => by
  have u : IsUnit (t j) := ⟨Aff.tr (t j).b, Aff.ext h.1.symm rfl⟩
  rw [vm, variableMove_eq_comp_inv, inv_inv]
  refine congrArg (ZMod.val · % M j) ((congrFun (c.π_eq j _ ω).1 _).trans ?_)
  rw [coe_toUnit_of_isUnit u, Aff.app, h.1, one_mulVec]; rfl
theorem rename_low_of_isPowerInCellRange {ι} (d : IsPowerInCellRange (c := c) (n₁ * c.μ')) (h : IsTranslationByMultiples n₁ t) : c.S.ren (πi t) (pq ι (tl c n₁)) = pq ι (tl c n₁) := (Ca.ren_pt (S := c.K.S) small_tailDigits _).trans (Ca.pt_congr (small_tailDigits.vm _) (by
  filter_upwards [d, h, move_tailDigits_eq_mod (M := n₁) h] with j d h z
  rw [show Ca.vm (πi t) (tl c n₁) j = tl c n₁ j from funext₂ fun ω α => (z ω α).trans ((Ca.mod_iff ((dvd_mul_right _ _).trans d)).2 (by
    obtain ⟨x, e⟩ := Finset.dvd_sum fun s (_ : s ∈ Finset.univ) => (h.2 ((Uz δ).at _ α) s).mul_right
      ((cond s.1 (c.ξ j ((), s.2) ω) (iv (coord (c.μ' j) (c.nl j (.inr s.2))) ω) : ℤ) : c.Zn j)
    exact ⟨x, by rw [e]; rfl⟩)).symm]
  exact ⟨funOf_refl _, funOf_refl _⟩))
variable (c) in
def ix (a : ℕ) (α : c.σU) : ℕ := a * card c.σU + equivFin _ α
theorem block_index_inj {a a' α α'} (h : ix c a α = ix c a' α') : a = a' ∧ α = α' := by
  have u := (equivFin _ α).2; have u' := (equivFin _ α').2
  have := congrArg (· % card c.σU) h
  simp only [ix, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt u'] at this
  rw [ix, ix, this] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), (equivFin _).injective (Fin.ext this)⟩
theorem eventually_block_index_lt (a) : ∀ᶠ j in c.UU, ∀ a' ≤ a, ∀ α, ix c a' α < c.J j := (c.J_top.eventually_ge_atTop ((a + 1) * card c.σU)).mono fun j h a' o α => by
  have := (equivFin _ α).2; have := Nat.mul_le_mul_right (card c.σU) o; rw [ix]; linarith
variable (c) in
abbrev pl' (a j : ℕ) (α : c.σU) : ℕ := c.nl j (.inr (Fin.ofNat _ (ix c a α)))
theorem eventually_place_inj (a) : ∀ᶠ j in c.UU, ∀ a' ≤ a, ∀ α α', pl' c a j α = pl' c a' j α' → a = a' ∧ α = α' := (eventually_block_index_lt a).mono fun j h a' o α α' z => block_index_inj (by
  simpa [Nat.mod_eq_of_lt (h a le_rfl α), Nat.mod_eq_of_lt (h a' o α')] using congrArg Fin.val (Sum.inr_injective ((c.nl j).injective z)))
variable (c n₁) in
def ta (a j : ℕ) : c.AffineMapsAtLevel j := ⟨1, ∑ α, single ((Uz δ).at _ α) (false, Fin.ofNat _ (ix c a α)) (n₁ j)⟩
theorem isTranslationByMultiples_translation (a) : IsTranslationByMultiples n₁ (ta c n₁ a) := .of_forall fun j => ⟨rfl, fun x s => by
  simp only [ta, Matrix.sum_apply, single_apply]; exact Finset.dvd_sum fun _ _ => by split_ifs <;> simp⟩
variable (c n₁) in
def ResidueVector₄ (a j : ℕ) (ω : NameSampleSpace) : c.σU → ZMod (c.μ' j) := fun α => coord (c.μ' j) (pl' c a j α) ω + ((zCoordinateOnU c j ω α).val / n₁ j : ℕ)
variable (c) in
abbrev IndexedRange (a j : ℕ) := pair (Ca.zv c j) fun ω (b : Fin a) α => coord (c.μ' j) (pl' c b j α) ω
theorem va (p : ∀ᶠ j in c.UU, 2 ≤ c.μ' j) (a) : ∀ᶠ j in c.UU, JetTheory.H (ResidueVector₄ c n₁ a j) = card c.σU * Real.log (c.μ' j) ∧ Indep (ResidueVector₄ c n₁ a j) (IndexedRange c a j) := by
  filter_upwards [p, eventually_place_inj a] with j p i
  have : NeZero (c.μ' j) := ⟨by omega⟩
  have u := U.unif_coords (β := fun _ => c.μ' j) (fun _ => p) (l := pl' c a j) fun _ _ z => (i a le_rfl _ _ (congrArg Prod.snd z)).2
  have d₁ : DependsOn (fun ω α => coord (c.μ' j) (pl' c a j α) ω) ((Finset.univ.image fun α => nm (c.μ' j) (pl' c a j α) : Finset Name) : Set Name) :=
    fun _ _ z => funext fun α => TN.co_eq (z _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ α))))
  have d₂ : DependsOn (IndexedRange c a j) ((Ca.nms c j ∪ Finset.univ.image fun x : Fin a × c.σU => nm (c.μ' j) (pl' c x.1 j x.2) : Finset Name) : Set Name) := fun _ _ z =>
    Prod.ext (Ca.coordinateVector_dependsOn_names j fun x m => z x (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 m))))
      (funext₂ fun b α => TN.co_eq (z _ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(b, α), Finset.mem_univ _, rfl⟩)))))
  have := JetTheory.ShiftOrder.shift u (JetTheory.indep_of_disjoint d₁ d₂ (Finset.disjoint_left.2 fun x m m' => by
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 m
    rcases Finset.mem_union.1 m' with m' | m' <;> obtain ⟨y, -, z⟩ := Finset.mem_image.1 m'
    exacts [Sum.inl_ne_inr ((c.nl j).injective (congrArg Prod.snd z)), y.1.2.ne' (i _ y.1.2.le _ _ (congrArg Prod.snd z).symm).1]))
    fun r α => (((r.1 ((Uz δ).at _ α)).val / n₁ j : ℕ) : ZMod (c.μ' j))
  exact ⟨this.1.H.trans (by rw [card_pi, Finset.prod_const, ZMod.card, Nat.cast_pow, Real.log_pow, Finset.card_univ]), this.2⟩
theorem μ2 (m : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j) : ∀ᶠ j in c.UU, 2 ≤ c.μ' j := by
  filter_upwards [m, (c.sc_top (i := 4) (by omega)).eventually_ge_atTop 2, c.τ_pos] with j m a b
  exact (a.trans ((Nat.le_mul_of_pos_right _ (pow_pos b _)).trans (Nat.le_self_pow (by have := c.pos; omega) _))).trans m
theorem mean (d : IsPowerInCellRange (c := c) (n₁ * c.μ')) {C₁ : ℕ} {s : ℝ} (m : ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j ∧ c.μ' j ≤ (c.sc 4 j * c.τ j ^ C₁) ^ (2 * k))
    (z : Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 s)) : dist (pq e (tl c n₁)) (pq e (tl c (n₁ * c.μ'))) ^ 2 ≤ card c.σU * (2 * k * s) ∧
    Ca.InClosedConvexHull (fun a => c.S.ren (πi (ta c n₁ a)) (pq e (tl c (n₁ * c.μ')))) (pq e (tl c n₁)) := by
  have p := μ2 (m.mono fun _ a => a.1)
  have lt : Tendsto (fun j => Real.log (c.τ j) / c.lg j) c.UU (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp c.tendsto_logScale_atTop₃) (.of_forall fun j => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    ((c.tau_le_log_and_log_lt_tau_add_one.and c.τ_pos).mono fun j a => div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.2 a.2) a.1.1) (Real.log_natCast_nonneg _))
  have lim := ((z.add (lt.const_mul (C₁ : ℝ))).const_mul (2 * k : ℝ)).const_mul (card c.σU : ℝ)
  rw [mul_zero, add_zero] at lim
  have b : ∀ a, ∀ᶠ j in c.UU, JetTheory.H (ResidueVector₄ c n₁ a j) / c.lg j ≤ card c.σU * (2 * k * (Real.log (c.sc 4 j) / c.lg j + C₁ * (Real.log (c.τ j) / c.lg j))) := fun a => by
    filter_upwards [va (n₁ := n₁) p a, p, m, (c.sc_top (i := 4) (by omega)).eventually_gt_atTop 0, c.τ_pos] with j v p m o o'
    have := Real.log_le_log (Nat.cast_pos.2 (by omega)) (Nat.cast_le.2 m.2)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul (c.sc 4 j), Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_two] at this
    rw [v.1, ← mul_div_assoc, ← add_div, ← mul_div_assoc, mul_div_assoc (card c.σU : ℝ)]
    have := Real.log_natCast_nonneg (c.Q j)
    unfold Rc.lg; gcongr
  have sv : ∀ a, Sm c (ResidueVector₄ c n₁ a) := fun a => ⟨card c.σU * (2 * k * s) + 1, by
    filter_upwards [va (n₁ := n₁) p a, b a, lim.eventually (gt_mem_nhds (lt_add_one _)), (Ca.ut c.toRc).pos] with j v b o o'
    exact ⟨v.2.1, (div_le_iff₀ o').1 (b.trans o.le)⟩⟩
  have nv : ∀ a, nrm (pq e (ResidueVector₄ c n₁ a)) ^ 2 ≤ card c.σU * (2 * k * s) := fun a => le_of_tendsto_of_tendsto (Ca.pt_nrm (sv a)) lim (b a)
  have f : ∀ a j, FunOf (tl c n₁ j) (IndexedRange c a j) := fun a j _ _ z => funOf_tailDigits j _ _ (congrArg Prod.fst z)
  have i := fun a => Ca.pt_indep (S := c.K.S) (ι := c.O e) small_tailDigits (sv a) ((va p a).mono fun j v => (v.2.mono (funOf_refl _) (f a j)).symm)
  have q : ∀ a, c.S.ren (πi (ta c n₁ a)) (pq e (tl c (n₁ * c.μ'))) = pq e (tl c n₁) ⊞₂ pq e (ResidueVector₄ c n₁ a) := fun a =>
    ((Ca.ren_pt (S := c.K.S) small_tailDigits _).trans (Ca.pt_congr (small_tailDigits.vm _) (by
      filter_upwards [d, p, move_tailDigits_eq_mod (M := n₁ * c.μ') (isTranslationByMultiples_translation a)] with j d p z
      have : NeZero (c.μ' j) := ⟨by omega⟩
      have w := fun ω α => dig d (zCoordinateOnU c j ω α) (coord _ (pl' c a j α) ω) _ ((z ω α).trans (congrArg (fun x => (zCoordinateOnU c j ω α + x).val % _) (sum_single_mul_of_injective (at_inj j) _ _ _ α)))
      refine ⟨fun ω ω' z => funext fun α => ?_, fun ω ω' z => Prod.ext (funext fun α => ?_) (funext fun α => ZMod.val_injective _ ?_)⟩
      · refine (Nat.mod_add_div _ (n₁ j)).symm.trans (.trans ?_ (Nat.mod_add_div _ (n₁ j)))
        rw [(w ω α).1, (w ω' α).1, (w ω α).2, (w ω' α).2]
        exact congrArg₂ (fun (x : c.σU → ℕ) (y : c.σU → ZMod (c.μ' j)) => x α + n₁ j * (y α).val) (congrArg Prod.fst z) (congrArg Prod.snd z)
      · exact (w ω α).1.symm.trans ((congrArg (· α % n₁ j) z).trans (w ω' α).1)
      · exact (w ω α).2.symm.trans ((congrArg (· α / n₁ j) z).trans (w ω' α).2)))).trans (i a).2
  refine ⟨?_, ?_⟩
  · rw [← ((X.lw c.S).rename_iso (πi (ta c n₁ 0))).dist_eq, q, rename_low_of_isPowerInCellRange d (isTranslationByMultiples_translation 0), dist_sq_eq, nrm_box_sq, HadamardCones.inner_box_self₄]; linarith [nv 0]
  · simp only [q]
    exact Ca.inClosedConvexHull_of_bounds (fun a => by rw [coneInner_comm, HadamardCones.inner_box_self₄, (i a).1, add_zero]) fun J => Ca.pt_mean small_tailDigits (R := IndexedRange c) J (fun a => ⟨sv a, nv a⟩) fun a _ =>
      (va p a).mono fun j v => ⟨v.2, f a j, fun b l _ _ z => congrArg₂
        (fun (x : c.LevelRowIndex j → c.Zn j) (y : Fin a → c.σU → ZMod (c.μ' j)) α => y ⟨b, l⟩ α + ((x ((Uz δ).at _ α)).val / n₁ j : ℕ)) (congrArg Prod.fst z) (congrArg Prod.snd z)⟩
theorem lo_pos (d : IsPowerInCellRange (c := c) (n₁ * c.μ')) (h : Sm c Y) : 0 ≤ ip (pq e (tl c n₁)) (pq e Y) := by
  have f : ∀ j, FunOf (tl c n₁ j) (fun ω α => ((zCoordinateOnU c j ω α).val : ZMod (n₁ j))) ∧ FunOf (fun ω α => ((zCoordinateOnU c j ω α).val : ZMod (n₁ j))) (tl c n₁ j) := fun j =>
    ⟨fun _ _ z => funext fun α => (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun z α), fun _ _ z => funext fun α => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (congrFun z α)⟩
  rw [pq, Ca.pt_congr small_tailDigits (.of_forall f)]
  refine pt_pos ((d.and Ca.coordinateVector_eventually_uniform).mono fun j a => ?_) (small_tailDigits.mono (.of_forall fun j => (f j).2)) h
  have o := (dvd_mul_right _ _).trans a.1
  have : NeZero (n₁ j) := ⟨(Nat.pos_of_dvd_of_pos o (NeZero.pos _)).ne'⟩
  have u := Ca.unif_cast o (Ca.unif_sub (Z := Ca.zv c j) (Ca.unif_inst' a.2) (at_inj j))
  simp only [ZMod.castHom_apply, ZMod.cast_eq_val] at u
  exact ⟨this, Ca.unif_inst' u⟩
variable (e) in
def ModularPointsOnNames (I : ℕ → Finset Name) : Set (c.S.X (c.O e)) := {x | c.S.Mod e x} ∩ (IsometryFamily.of (fun r : {r // c.KeepsNames I r} => c.S.ren r.1) fun _ => (X.lw _).rename_iso _).Fix
theorem cone_dependentSet {I} : IsClosedUnderAddSmul (ModularPointsOnNames e I) := ((Lf.vw (HT c) c.S c.V).cn _ e).1.inter (IsometryFamily.cone_fixedSet _)
theorem rename_point_eq_of_depends_of_keeps {I r ι} (h : Sm c Y) (d : TE.Dep c.toRc I Y) (a : c.KeepsNames I r) : c.K.S.ren r (c.K.pt ι Y) = c.K.pt ι Y := (Ca.ren_pt (S := c.K.S) h _).trans
  (Ca.pt_congr (h.vm _) ((TE.rename_eq_of_keeps a d).mono fun _ z => by rw [show Ca.vm _ _ _ = _ from z]; exact ⟨funOf_refl _, funOf_refl _⟩))
theorem copiedPoint_mem_dependentSet {I} (h : Sm c Y) (d : TE.Dep c.toRc I Y) : pq e Y ∈ ModularPointsOnNames e I := ⟨modular_copiedPoint h, IsometryFamily.fix_of.2 fun r => rename_point_eq_of_depends_of_keeps h d r.2⟩
theorem inner_eq_zero_of_mem_dependentSet {h : HullContext c.toRc c.V} (P : h.Prd) {σ : Type} [Fintype σ] {N : c.PartialDegreeName c.V σ} {d y I} (o : HullContext.DepthCondition k d) (D : c.DisjointNames N.I I) (i : IsG (dp false d) N.G e y)
    (s : ∀ᶠ j in c.UU, ∀ u, e.e j u * c.τ j ^ 5 ≤ c.Q j) : ∀ x ∈ ModularPointsOnNames e I, ip y x = 0 := fun x m => by
  have := P.perp N false d (one c.b) e y _ (Lf.WideningByCopies c.S 1 x) o D i s (Lf.modular_copies (HT c) m.1 _) fun r a =>
    ((X.lw c.S).rename_operator_comm _ _ UltrafilterModuleSystem.quasiIso_swap₂ _).trans (congrArg _ (TX.renaming_copies_of_fixed (IsometryFamily.fix_of.1 m.2 ⟨r, a⟩)))
  rw [coneInner_comm, ← (((X.lw c.S).op_iso _ UltrafilterModuleSystem.quasiIso_swap₂).1.comp ((X.lw c.S).cp_iso (ν := one c.b) 1)).cone_inner_map_map]; exact this
theorem rename_widen_of_disjoint {r x} (D : c.DisjointNames N.I (Base (c := c))) (o : c.RenamingOnNames N.I r) (m : x ∈ ModularPointsOnNames e (Base (c := c))) : c.S.ren r (wid c.S e x) = wid c.S e x := by
  have a := (X.lw c.S).rename_copies_rename₂ (ν := c.F₁.mul c.β) (fun j x => ρF c j x.1) r 1 x
  rw [renaming_one_apply₂] at a
  rw [widen_eq_spread, spread_eq_reindex_copy, (X.lw c.S).rename_operator_comm _ _ (.equiv _), a]
  refine congrArg _ (TX.copies_eq_of_renaming_eq fun q => ?_)
  have := IsometryFamily.fix_of.1 m.2 ⟨(fun j => ρF c j (q j).1)⁻¹ * r * fun j => ρF c j (q j).1, (π_rn.and (TE.keeps_of_on_of_disjoint o D)).mono fun j a => TN.conj (a.1 _) a.2⟩
  rw [← congrArg (c.S.ren fun j => ρF c j (q j).1) this, ← (X.lw c.S).ren_mul]
  exact congrArg (c.S.ren · x) (funext fun j => by simp [mul_assoc])
theorem e5 (s : Sid e c.Q₀) (q : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) : ∀ᶠ j in c.UU, ∀ u, e.e j u * c.τ j ^ 5 ≤ c.Q j := by
  filter_upwards [(side s).2.2, q, (c.κτ_Q₀ 5 (r := 0) (by have := c.E_pos; omega)).lt] with j a q b u
  rw [pow_zero, one_mul] at b
  exact ((Nat.mul_le_mul (a u) b.le).trans (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by omega))).trans q
theorem ne_J {m m' h} (S : Spn c m m' h) : Nonempty (Fin S.J) := by
  by_contra z
  have := not_nonempty_iff.1 z
  have a := S.span.1
  rw [Set.range_eq_empty, Submodule.span_empty] at a
  exact one_ne_zero (congrFun ((Submodule.mem_bot _).1 (a.ge (Submodule.mem_top (x := 1)))) fun _ => ⟨0, by have := c.std.2.2.2.2; omega⟩)
theorem square_statement_of_fixedFamilies (F : FixedFamiliesOfMove) (R : FixedFamilyFar) (G : ScaleDataExist) (H : AllH fun h => TE.HullAuxiliaryLaws h ∧ h.Prd) : SpanningClassesAuxStatement := fun n B => by
  obtain ⟨w, R⟩ := R n B
  refine ⟨w, fun k A dg 𝒮 𝒮₁ => ?_⟩
  filter_upwards [F k A dg 𝒮 𝒮₁, R k A dg 𝒮 𝒮₁, H k A dg 𝒮 𝒮₁] with _ F R H _ _ _ _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ _ _ N e dG o s q hn hB S W y n₁ u hW i d C m μ Γ t z ez
  obtain ⟨C₁, μ⟩ := μ
  replace F := fun i x => F _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ N e dG o s q _ _ _ _ (S.r i) (false, x, n₁) _ rfl ⟨u, m.1, m.2 i x (Nat.zero_le _)⟩
  obtain ⟨h, h2, -⟩ := G _ _ _ _ _ c.toRc c.V dG (le_trans (by omega) (sixtyFour_le_exponent o))
  obtain ⟨T, P⟩ := H _ _ _ c.toRc a₁ a₂ a₃ a₄ _ h
  obtain ⟨r, Q, ey⟩ := exists_block_parameter_eq T s i
  have yk : ∀ t, c.S.ren (πi t) y = y := fun t => by
    rw [ey, hy, (X.lw c.S).rename_operator_comm _ _ Q]
    exact congrArg _ (TX.renaming_copies_of_fixed (S := c.S) ((TE.mem_fix_keeps_iff T.X.id).1 (TE.hb_mem T.X.id T fun _ => le_rfl) _ (pi_preserves o.1 _)))
  have pp := inner_eq_zero_of_mem_dependentSet P (fun _ => le_rfl) o.1 i (e5 s (q.mono fun _ a => a.2))
  have bl := fun M => copiedPoint_mem_dependentSet (e := e) (small_tailDigits (M := M)) (tailDigits_depends_on_names.mono names_subset_base)
  have fz : ∀ j, FunOf (fun ω => t j (tl c (n₁ * c.μ') j ω)) (tl c (n₁ * c.μ') j) := fun _ _ _ z => congrArg _ z
  have sz := small_tailDigits.mono (.of_forall fz)
  have dz := (tailDigits_depends_on_names.mono names_subset_base).comp (R := tl c (n₁ * c.μ')) t
  obtain ⟨md, mc⟩ := mean (e := e) d μ h2
  have eF := C.nrm.2.2
  let E := IsometryFamily.of (fun t : {t // IsTranslationByMultiples n₁ t} => rightProductMap e t.1) fun _ => isometry_rightProductMap
  have I := widen_iso (e := e)
  simp only [FZ', partitionPoint_eq_widen_copiedPoint small_tailDigits, ← I.box] at eF ⊢
  have fl : wid c.S e (pq e (tl c n₁)) ∈ E.Fix := IsometryFamily.fix_of.2 fun t => by rw [rightProductMap_widen, rename_low_of_isPowerInCellRange d t.2]
  have f₁ : wid c.S e (y ⊞₂ pq e (tl c n₁)) ∈ E.Fix := IsometryFamily.fix_of.2 fun t => by rw [rightProductMap_widen, ((X.lw _).rename_iso _).box, yk, rename_low_of_isPowerInCellRange d t.2]
  have G₀ := (side s).1
  have m₁ := fun i x => TranscendenceDegreeOne.E.P3 (E := E) (.of (F i x).1 (F i x).2.1) ((F i x).2.1.box ⟨m.1, m.2 i x (Nat.zero_le _)⟩
    ((F i x).2.2.2 _ (family_widen G₀ (bl n₁).1) (fun t a => IsometryFamily.fix_of.1 fl ⟨t, a⟩) fun R f => rename_widen_of_disjoint o.1 (TE.add_on T.M f) (bl _))) (by
      rintro _ ⟨t, rfl⟩; exact (F i x).2.2.1 _ (t.2.mono fun _ a => ⟨a.1, fun _ _ => by simp⟩))
  have m₀ : E.av (u ⊞₂ wid c.S e (pq e (tl c n₁))) ∈ S.Fix N false 0 n₁ e := ⟨(m₁ (ne_J S).some 0).1, fun i x _ => (m₁ i x).2⟩
  have far := R _ _ _ _ _ _ _ _ c a₁ a₂ a₃ a₄ a₅ N e dG o s q hn hB S W y n₁ _ _ hW i d (μ.mono fun _ a => a.1) h2 m₀
    fun t a => IsometryFamily.fix_of.1 (E.average_mem_fix _) ⟨t, a⟩
  rw [FZ', partitionPoint_eq_widen_copiedPoint small_tailDigits, ← I.box] at far
  rw [square (a₂ := wid c.S e (y ⊞₂ pq e (tl c (n₁ * c.μ')))) f₁ ?_ ?_ ?_, coneInner_comm]
  · refine le_trans ?_ (coneInner_box_superadditive _ _ _)
    have a := TranscendenceDegreeOne.E.P3 (E := E) (F := u ⊞₂ wid c.S e (pq e (tl c n₁))) (D := {x | ∀ Y : Ca.Vr Γ, Sm c Y → TE.Dep c.toRc (Base (c := c)) Y → 0 ≤ ip x (wid c.S e (pq e Y))})
      (.all fun _ => .all fun _ => .all fun _ => closedConvex_setOf_le_inner₂ _ _) (fun Y a b => by
        have := C.pos.1 Y _ (TE.fr_of b (TE.namesDisjoint_symm o.1)) (a.choose_spec.mono fun _ a => a.2)
        have e' := coneInner_box_superadditive (wid c.S e (pq e Y)) u (wid c.S e (pq e (tl c n₁)))
        rw [I.cone_inner_map_map, coneInner_comm, coneInner_comm (pq e Y), coneInner_comm (wid c.S e (pq e Y))] at e'
        rw [partitionPoint_eq_widen_copiedPoint a] at this
        linarith [lo_pos (e := e) d a]) (by
        rintro _ ⟨t, rfl⟩ x a Y b b'
        have := a _ (b.vm _) (dep_π b' fun j => PeriodBoundGradedLattices.unitOrOne₂ (t.1 j))
        rwa [← isometry_rightProductMap (t := t.1).cone_inner_map_map, rightProductMap_widen, pq, ← Ca.ren_pt (S := c.K.S) b, show ∀ g, c.K.S.ren g = c.S.ren g from fun _ => rfl, ← (X.lw c.S).ren_mul,
          (X.lw c.S).rename_one₂ _ (.of_forall fun j => by simp)] at this) _ sz dz
    rw [← partitionPoint_eq_widen_copiedPoint sz, ← ez] at a
    have b := coneInner_box_superadditive (pq e fun j ω => t j (tl c (n₁ * c.μ') j ω)) y (pq e (tl c (n₁ * c.μ')))
    rw [coneInner_comm, pp _ (copiedPoint_mem_dependentSet sz dz), coneInner_comm, Ca.parts_lemma124 small_tailDigits (.of_forall fz), ← I.nrm_eq, ← I.cone_inner_map_map, ← partitionPoint_eq_widen_copiedPoint sz, ← ez] at b
    linarith [coneInner_comm z (E.av (u ⊞₂ wid c.S e (pq e (tl c n₁))))]
  · rw [I.nrm_eq, I.cone_inner_map_map, ((perp_singleton_of_subset_cone cone_dependentSet pp (Set.pair_subset (bl _) (bl _))).mono (by simp) le_rfl).four.1, nrm_box_sq, pp _ (bl _), coneInner_self, coneInner_comm,
      Ca.parts_lemma124 small_tailDigits (.of_forall fun j _ _ z => funext fun α => by simpa [letterCount₂, Nat.mod_mul_right_mod] using congrArg (· α % n₁ j) z)]
    simp
  · refine (mc.box (perp_singleton_of_subset_cone cone_dependentSet pp ?_)).iso I _ (closedConvex_setOf_le_inner₂ _ _) fun a => Set.mem_setOf.2 (le_of_eq ?_)
    · rintro _ ⟨a, rfl⟩; exact Set.mem_of_eq_of_mem (Ca.ren_pt (S := c.K.S) small_tailDigits _) (copiedPoint_mem_dependentSet (small_tailDigits.vm _) (dep_π (tailDigits_depends_on_names.mono names_subset_base) _))
    · rw [← isometry_rightProductMap (t := ta c n₁ a).cone_inner_map_map, rightProductMap_widen, ((X.lw _).rename_iso _).box, yk, IsometryFamily.fix_of.1 (E.average_mem_fix _) ⟨_, isTranslationByMultiples_translation a⟩]
  · rw [← eF]
    exact ((pow_le_pow_left₀ dist_nonneg ((dist_box_right _ _ _).trans_eq (I.dist_eq _ _)) 2).trans md).trans far
section
variable {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞}
variable (c) in
def rr (j : ℕ) : ℕ := c.Q₀ j / c.τ j + 1
theorem intermediateScale_much_less_initial : IsSmallAgainst c.UU (rr c) c.Q₀ := fun a => by
  filter_upwards [c.τ_top.eventually_ge_atTop (2 * a), (c.κτ_Q₀ 0 (r := 0) (by have := c.E_pos; omega)).top.eventually_ge_atTop (4 * a)] with j u v
  have := (Nat.mul_le_mul_right (c.Q₀ j / c.τ j) u).trans (Nat.mul_div_le _ _)
  rw [rr]; linarith
theorem much_less_intermediateScale : IsSmallAgainst c.UU (fun j => c.sc 1 j * c.τ j ^ 4) (rr c) := (IsSmallAgainst.div ((c.sc_Q₀ 6 (r := 0) (i := 1) (by omega) (by have := c.E_pos; omega)).mono (by
  filter_upwards [c.τ_top.eventually_ge_atTop 2, (c.sc_top (i := 1) (by omega)).eventually_ge_atTop 1] with j u v
  have := mul_pos v (pow_pos (show 0 < c.τ j by omega) 4)
  rw [pow_zero, one_mul, pow_succ _ 5, pow_succ _ 4, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)) (.of_forall fun _ => le_rfl)) c.τ_pos).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => Nat.le_succ _)
theorem littleO_intermediateScale_of_le {f : ℕ → ℝ} {f' : ℕ → ℕ} (a : ∀ᶠ j in c.UU, f j = f' j ∧ f' j ≤ c.sc 1 j * c.τ j ^ 4) : Lil c.b f (rr c ·) :=
  (much_less_intermediateScale.mono (a.mono fun _ a => a.2) (.of_forall fun _ => le_rfl)).lim.congr' (a.mono fun _ a => by simp only [a.1])
theorem ex_B (q : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) : ∃ b ≤ 2 * c.B, ∀ᶠ j in c.UU, c.Q₀ j ^ 2 ≤ c.κ j ^ b ∧ c.κ j ^ b * c.Q₀ j ≤ c.Q j := by
  obtain ⟨b, a⟩ := (Ultrafilter.eventually_exists_iff (f := c.b.U) (P := fun (b : Fin (2 * c.B + 1)) j => c.Q₀ j ^ 2 ≤ c.κ j ^ b.1 ∧ c.κ j ^ b.1 * c.Q₀ j ≤ c.Q j)).1 (by
    filter_upwards [q, c.Q_le, c.κ_top.eventually_ge_atTop 2, (c.κτ_Q₀ 0 (r := 1) (by have := c.E_pos; omega)).lt] with j q u v w
    simp only [pow_one, pow_zero, mul_one] at w
    have s : 1 < c.Q₀ j ^ 2 := Nat.one_lt_pow two_ne_zero (by omega)
    have r := fun i (l : i ≤ 18) => (Nat.pow_le_pow_right (show 0 < c.Q₀ j by omega) l).trans q
    refine ⟨⟨Nat.clog (c.κ j) (c.Q₀ j ^ 2), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (((r 2 (by omega)).trans u).trans ?_))⟩, Nat.le_pow_clog v _, le_trans ?_ (r 4 (by omega))⟩
    · rw [two_mul, pow_add]; gcongr
    · have := (Nat.pow_pred_clog_lt_self v s).le
      dsimp only
      rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos v s), pow_succ, pow_succ _ 3, pow_succ _ 2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul this w.le))
  exact ⟨b, Nat.le_of_lt_succ b.2, a⟩
end
end Si

end TranscendenceDegreeOne.E
