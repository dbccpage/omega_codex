import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.FamiliesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
namespace X
variable {b : Base} {R G T : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι ι' κ κ' μ μ' ν ν' : ExponentialSizeIndexSets b}
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem lw (S : UltrafilterModuleSystem b R G) : S.Laws := moduleSystemLawsStatement_holds _ _ _ S
theorem il (S : UltrafilterModuleSystem b R G) : S.IntoLaws := mapsIntoStatement_holds _ _ _ S
theorem pl (S : UltrafilterModuleSystem b R G) : S.DirectSumLaws := piecesStatement_holds _ _ _ S
abbrev IndexEquiv₂ (ι κ : ExponentialSizeIndexSets b) := ∀ j, ι.ι j ≃ κ.ι j
abbrev IndexDegree (ι : ExponentialSizeIndexSets b) := ∀ j, ι.ι j → ℕ
abbrev om (S : UltrafilterModuleSystem b R G) (E : IndexEquiv₂ ι κ) : S.X ι → S.X κ := S.op fun j => mx _ (E j)
theorem fb (d : IndexDegree ι) : IsConstantOnFibres (G := G) d 1 := fun _ _ _ _ => rfl
theorem opc {θ θ' : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.op θ' = S.op θ := (lw S).op_nr _ _ q (.of_eq h)
theorem op_op_eq_of_mul_eq₂ {a : Mat R μ κ} {c : Mat R κ ι} {a' : Mat R μ ν} {c' : Mat R ν ι} (p : S.AsymptoticMatrixCondition a) (q : S.AsymptoticMatrixCondition c) (p' : S.AsymptoticMatrixCondition a') (q' : S.AsymptoticMatrixCondition c')
    (h : ∀ᶠ j in (b.U : Filter ℕ), a j * c j = a' j * c' j) (x) : S.op a (S.op c x) = S.op a' (S.op c' x) := by
  rw [← (lw S).op_mul _ _ p q, ← (lw S).op_mul _ _ p' q', opc (p.mul q) h]
theorem reindex_reindex_trans (E : IndexEquiv₂ ι κ) (E' : IndexEquiv₂ κ μ) (x) : om S E' (om S E x) = om S (fun j => (E j).trans (E' j)) x := by
  rw [om, om, ← (lw S).op_mul _ _ (.equiv _) (.equiv _)]; simp only [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; rfl
theorem reindex_isometry_surjective (E : IndexEquiv₂ ι κ) : Iso (om S E) ∧ Function.Surjective (om S E) := (lw S).op_iso _ (.equiv E)
theorem moduleCopies_injective {y y' : S.X ι} (h : S.cp (ν := ν) 1 y = S.cp 1 y') : y = y' := ((lw S).cp_iso 1).1.injective h
theorem grading_congr_of_le_iff {d d' : IndexDegree ι} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a a', d j a ≤ d j a' ↔ d' j a ≤ d' j a') : S.gr d 1 = S.gr d' 1 :=
  (lw S).gr_congr d d' 1 1 (h.mono fun _ a => ⟨a, rfl⟩) (fb _) (fb _)
theorem growth_bound {d : IndexDegree ι} {d' : IndexDegree κ} {θ θ₀ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ₀) (h : ∀ᶠ j in (b.U : Filter ℕ), Tri (d' j) (d j) (θ j) (θ₀ j)) (x) :
    S.gr d' 1 (S.op θ x) = S.op θ₀ (S.gr d 1 x) := (lw S).gr_op d d' 1 1 θ θ₀ (fb _) (fb _) q (h.mono fun _ a => ⟨a, fun _ _ _ => rfl⟩) x
theorem graded_op_comm {d : IndexDegree ι} {d' : IndexDegree κ} {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, θ j y x ≠ 0 → d' j y = d j x) (x) :
    S.gr d' 1 (S.op θ x) = S.op θ (S.gr d 1 x) := growth_bound q (h.mono fun j a y x => ⟨fun l => by_contra fun n => l.ne (a y x n), by
  split_ifs with u; exacts [rfl, by_contra fun n => u (a y x n)]⟩) x
theorem grading_reindex_comm (E : IndexEquiv₂ ι κ) {d : IndexDegree ι} {d' : IndexDegree κ} (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a a', d' j (E j a) ≤ d' j (E j a') ↔ d j a ≤ d j a') (x) :
    S.gr d' 1 (om S E x) = om S E (S.gr d 1 x) := by
  rw [← grading_congr_of_le_iff h]; exact graded_op_comm (.equiv E) (.of_forall fun j y x n => by rw [show y = E j x from by_contra fun u => n (if_neg u)]) x
theorem graded_copy_left (d : IndexDegree ι) (y) : S.gr (ι := ι.mul ν) (fun j a => d j a.1) 1 (S.cp 1 y) = S.cp 1 (S.gr d 1 y) :=
  (lw S).grading_copies_compat d _ 1 1 1 1 (fb _) (fb _) (fun _ _ _ _ => .rfl) (fun _ _ _ => rfl) y
theorem graded_copy_right (d : IndexDegree ν) (y : S.X ι) : S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 (S.cp 1 y) = S.cp 1 y := by
  rw [(lw S).grading_copies_compat 0 _ 1 1 1 1 (fb _) (fb _) (fun _ _ _ _ => by simp) (fun _ _ _ => rfl) y, (lw S).gr_zero]
theorem op_copies_left {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (y) : S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ _)) (S.cp 1 y) = S.cp 1 (S.op θ y) :=
  (lw S).copies_operator_compat 1 1 θ _ q .one (.of_forall fun _ _ _ _ => rfl) y
theorem law_sum_of_copies (y : S.X ι) : (S.cp (ν := ν) 1 y).law = y.law := ((lw S).law (κ := ι) 1 1 1 0 1 y).2.2.1
theorem law_op {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (y) : (S.op θ y).law = y.law := ((lw S).law (ν := ι) θ 1 1 0 1 y).1 q
theorem law_gr (d : IndexDegree ι) (y) : (S.gr d 1 y).law = y.law := ((lw S).law (κ := ι) (ν := ι) 1 1 1 d 1 y).2.2.2
theorem renaming_one_apply₂ (x : S.X ι) : S.ren 1 x = x := (lw S).rename_one₂ 1 (.of_forall fun _ => rfl) x
theorem op_copies_one_of_into {𝒱 : RenamingMatrixPairSets R G κ ι} {y y'} (h : S.Into 𝒱 y y') {θ : Mat R (κ.mul ν') (ι.mul ν)} (q : S.AsymptoticMatrixCondition θ) (m : y'.law = y.law)
    (a : ∀ᶠ j in (b.U : Filter ℕ), ∀ q' q, ∃ (r : R j) (t : _), (1, t) ∈ 𝒱 j ∧ ∀ a' a, θ j (a', q') (a, q) = r * t a' a) : S.op θ (S.cp 1 y) = S.cp 1 y' := by
  rw [← renaming_one_apply₂ (S.cp 1 y)]
  refine (il S).eq _ _ _ 1 θ ((il S).tn _ _ _ 1 1 h) (a.mono fun j a => ⟨rfl, fun q' q => ?_⟩) q (by rw [Fil.mean, Fil.mean, law_sum_of_copies, law_sum_of_copies, m])
  obtain ⟨r, t, u, w⟩ := a q' q
  change (Matrix.of fun a' a => θ j (a', q') (a, q)) ∈ Submodule.span _ _
  rw [show (Matrix.of fun a' a => θ j (a', q') (a, q)) = r • t from Matrix.ext w]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simpa using u))
theorem into1 (y : S.X ι) : S.Into (fun _ => {(1, 1)}) y y := by
  have := (il S).one 1 (fun _ => 1) y .one
  rwa [(lw S).op_one, renaming_one_apply₂] at this

abbrev IndexLabelling (T : ℕ → Type) (ι : ExponentialSizeIndexSets b) := ∀ j, ι.ι j → T j × ℕ
def DividesNumberBy (D : ℕ → ℕ) (k' : IndexLabelling T κ) (k : IndexLabelling T ι) (E : IndexEquiv₂ κ (ι.mul μ)) : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ x,
  k j (E j x).1 = ((k' j x).1, (k' j x).2 % D j) ∧ ∀ x', (E j x).2 = (E j x').2 ↔ (k' j x).2 / D j = (k' j x').2 / D j
variable {D : ℕ → ℕ} {k'' : IndexLabelling T κ'} {k' : IndexLabelling T κ} {k : IndexLabelling T ι}
theorem DividesNumberBy.uniq {E : IndexEquiv₂ κ (ι.mul μ)} {E' : IndexEquiv₂ κ (ι.mul μ')} (h : DividesNumberBy D k' k E) (h' : DividesNumberBy D k' k E') (i : ∀ j, Function.Injective (k j)) {x y}
    (a : om S E x = S.cp 1 y) : om S E' x = S.cp 1 y := by
  rw [← op_copies_one_of_into (into1 y) (.equiv (ι := ι.mul μ) (κ := ι.mul μ') fun j => (E j).symm.trans (E' j)) rfl ?_, ← a, ← om, reindex_reindex_trans]
  · congr 1; ext j x <;> simp
  filter_upwards [h, h'] with j h h' q' q
  refine ⟨if q' = (E' j ((E j).symm (Classical.arbitrary _, q))).2 then 1 else 0, 1, rfl, fun a' a => ?_⟩
  have u : (E' j ((E j).symm (a, q))).1 = a := i j (by rw [(h' _).1, ← (h _).1, Equiv.apply_symm_apply])
  have w : (E' j ((E j).symm (a, q))).2 = (E' j ((E j).symm (Classical.arbitrary _, q))).2 := ((h' _).2 _).2 (((h _).2 _).1 (by simp))
  simp only [mx, Equiv.trans_apply, Prod.ext_iff, u, w, one_apply]
  split_ifs <;> simp_all
theorem reindex_copy (E : IndexEquiv₂ κ ι) (y) : om S (ι := κ.mul ν) (κ := ι.mul ν) (fun j => (E j).prodCongr (.refl _)) (S.cp 1 y) = S.cp 1 (om S E y) := by
  refine (congrFun (opc (.equiv _) (.of_forall fun j => ?_)) _).symm.trans (op_copies_left (.equiv E) y)
  rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker]; rfl
theorem DividesNumberBy.comp {E : IndexEquiv₂ κ' (κ.mul ν)} {E' : IndexEquiv₂ κ (ι.mul μ)} (h : DividesNumberBy D k'' k' E) (h' : DividesNumberBy 1 k' k E') : ∃ E'' : IndexEquiv₂ κ' (ι.mul (μ.mul ν)), DividesNumberBy 1 k'' k E'' ∧
    ∀ x y z, om S E x = S.cp 1 y → om S E' y = S.cp 1 z → om S E'' x = S.cp 1 z := by
  refine ⟨fun j => ((E j).trans ((E' j).prodCongr (.refl _))).trans (.prodAssoc _ _ _), ?_, fun x y z a c => ?_⟩
  · filter_upwards [h, h'] with j h h' x
    refine ⟨((h' _).1).trans (by simp [(h x).1, Nat.mod_one]), fun x' => Prod.ext_iff.trans ((and_congr ((h' _).2 _) ((h x).2 x')).trans ?_)⟩
    change (k' j (E j x).1).2 / 1 = (k' j (E j x').1).2 / 1 ∧ _ ↔ _ / 1 = _ / 1
    simp only [Nat.div_one, (h x).1, (h x').1]
    exact ⟨fun u => by rw [← Nat.div_add_mod (k'' j x).2 (D j), u.1, u.2, Nat.div_add_mod], fun u => by simp [u]⟩
  refine (reindex_reindex_trans (κ := (ι.mul μ).mul ν) (μ := ι.mul (μ.mul ν)) (fun j => (E j).trans ((E' j).prodCongr (.refl _))) (fun _ => .prodAssoc _ _ _) x).symm.trans ?_
  rw [← reindex_reindex_trans (μ := (ι.mul μ).mul ν) E fun j => (E' j).prodCongr (.refl _), a, reindex_copy, c]
  exact ((lw S).cp_cp 1 1 z).trans (congrArg (S.cp · z) (funext₂ fun _ _ => mul_one _))
theorem DividesNumberBy.down {E₁ : IndexEquiv₂ κ' (κ.mul ν)} {E : IndexEquiv₂ κ' (ι.mul μ')} {E' : IndexEquiv₂ κ (ι.mul μ)} (h₁ : DividesNumberBy D k'' k' E₁) (h : DividesNumberBy 1 k'' k E) (h' : DividesNumberBy 1 k' k E')
    (i : ∀ j, Function.Injective (k j)) {x y z} (a₁ : om S E₁ x = S.cp 1 y) (a : om S E x = S.cp 1 z) : om S E' y = S.cp 1 z := by
  obtain ⟨y₀, c⟩ := (reindex_isometry_surjective E').2 (S.cp 1 z)
  obtain ⟨x₀, c₁⟩ := (reindex_isometry_surjective E₁).2 (S.cp 1 y₀)
  obtain ⟨E'', u, w⟩ := h₁.comp (S := S) h'
  rwa [moduleCopies_injective (a₁.symm.trans ((congrArg _ ((reindex_isometry_surjective E).1.1.injective (a.trans (u.uniq h i (w _ _ _ c₁ c)).symm))).trans c₁))]
theorem DividesNumberBy.gr {E : IndexEquiv₂ κ (ι.mul μ)} (h : DividesNumberBy D k' k E) {d : IndexDegree μ} (o : ∀ᶠ j in (b.U : Filter ℕ), ∀ x x', d j (E j x).2 < d j (E j x').2 → (k' j x).2 < (k' j x').2)
    {x y} (a : S.gr (ι := ι.mul μ) (fun j a => d j a.2) 1 (om S E x) = S.cp 1 y) :
    om S E (S.gr (fun j a => (k' j a).2) 1 x) = S.cp 1 (S.gr (fun j a => (k j a).2) 1 y) := by
  obtain ⟨P, e, g⟩ := (h.and o).exists_mem
  have c : ∀ {ι : ExponentialSizeIndexSets b} (d : IndexDegree ι), S.gr d 1 = S.gr (fun j a => if j ∈ P then d j a else 0) 1 := fun d => grading_congr_of_le_iff (mem_of_superset e fun j u a a' => by simp [u])
  rw [← grading_reindex_comm E (d' := fun j a => (k' j ((E j).symm a)).2) (.of_forall fun _ _ _ => by simp), c, c fun j a => (k j a).2,
    ← (lw S).gr_fine (ι := ι.mul μ) (fun j a => if j ∈ P then d j a.2 else 0), ← c (ι := ι.mul μ) fun j a => d j a.2, a]
  · refine (lw S).grading_copies_compat _ _ 1 1 1 1 (fb _) (fb _) (fun j q a a' => ?_) (fun _ _ _ => rfl) y
    split_ifs with u; swap; · rfl
    have w := fun a => ((g j u).1 ((E j).symm (a, q))).1
    have v := (((g j u).1 ((E j).symm (a, q))).2 ((E j).symm (a', q))).1 (by simp)
    simp only [Equiv.apply_symm_apply] at w
    rw [w, w, ← Nat.div_add_mod (k' j ((E j).symm (a, q))).2 (D j), ← Nat.div_add_mod (k' j ((E j).symm (a', q))).2 (D j), v]
    simp
  · intro j a a'
    split_ifs with u; swap; · exact id
    exact fun l => (g j u).2 _ _ (by simpa using l)
theorem DividesNumberBy.ex [∀ j, AddCommGroup (μ.ι j)] {E : IndexEquiv₂ κ' (κ.mul ν)} (h : DividesNumberBy D k'' k' E) (E' : IndexEquiv₂ κ (ι.mul μ)) (v : IndexDegree μ) {k : ∀ j, ι.ι j → T j}
    (h' : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective (k j) ∧ Function.Injective (v j) ∧ (∀ x, k' j x = (k j (E' j x).1, v j (E' j x).2)) ∧ ∀ m a, v j (m + a) = (v j m + v j a) % D j)
    {x y} (a : om S E x = S.cp 1 y) (g : S.gr (fun j a => (k' j a).2) 1 y = y)
    (s : ∀ m : ∀ j, μ.ι j, ∃ θ : Mat R κ' κ', S.AsymptoticMatrixCondition θ ∧ S.op θ x = x ∧ ∀ᶠ j in (b.U : Filter ℕ), ∀ y x,
      θ j y x = if k'' j y = ((k'' j x).1, (k'' j x).2 + v j (m j)) then 1 else 0) : ∃ z, om S E' y = S.cp 1 z := by
  have g' : S.gr (ι := ι.mul μ) (fun j a => v j a.2) 1 (om S E' y) = om S E' y := by
    rw [grading_reindex_comm E' (h'.mono fun j u a a' => by rw [show v j (E' j a).2 = (k' j a).2 by rw [u.2.2.1], show v j (E' j a').2 = (k' j a').2 by rw [u.2.2.1]]), g]
  have i := ((il S).split _ _).1 g'
  let F : IndexEquiv₂ κ' ((ι.mul μ).mul ν) := fun j => (E j).trans ((E' j).prodCongr (.refl _))
  have a' : om S F x = S.cp 1 (om S E' y) := by rw [← reindex_copy, ← a, reindex_reindex_trans]
  generalize om S E' y = y at g' i a'
  refine (il S).copy_of_transitive y (fun j m => equivFin _ m) (fun j => (MulAction.toPermHom (Multiplicative (μ.ι j)) (μ.ι j)).range)
    (fun j _ _ u => (equivFin _).injective (Fin.ext u)) (fun j q q' => ⟨_, ⟨.ofAdd (q' - q), rfl⟩, sub_add_cancel _ _⟩)
    (((il S).split _ _).2 ((il S).mono _ _ _ _ i (h'.mono fun j u p => ?_))) fun γ => ?_
  · rintro ⟨w, c, w'⟩
    refine Submodule.subset_span ⟨w, Function.extend (v j) (fun m => c (equivFin _ m)) 0, .trans ?_ w'⟩
    exact congrArg diagonal (funext fun a => u.2.1.extend_apply _ _ _)
  choose m hm using fun j => (γ j).2
  obtain ⟨θ, q, f, e⟩ := s fun j => (m j).toAdd
  let C : IndexEquiv₂ (ι.mul μ) (ι.mul μ) := fun j => (Equiv.refl _).prodCongr (γ j).1
  have i' := (il S).conj _ 1 1 (fun _ => 1) (fun j => mx _ (C j)) y y .one (.equiv C) (by rwa [(lw S).op_one, renaming_one_apply₂])
  rw [renaming_one_apply₂] at i'
  have q' := ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv F).mul q).mul (.equiv fun j => (F j).symm)
  refine moduleCopies_injective (ν := ν) ((op_copies_one_of_into i' q' (law_op (.equiv C) y) ?_).symm.trans ?_)
  · filter_upwards [h, h', e] with j h u e q' q
    have n : ∀ q a, k'' j ((F j).symm (a, q)) = (k j a.1, D j * ((k'' j ((F j).symm (Classical.arbitrary _, q))).2 / D j) + v j a.2) := fun q a => by
      have w := (h ((F j).symm (a, q))).1
      rw [u.2.2.1, show E' j (E j ((F j).symm (a, q))).1 = a by simp [F], Prod.ext_iff] at w
      exact Prod.ext w.1.symm (by rw [← ((h ((F j).symm (a, q))).2 _).1 (by simp [F])]; exact (Nat.div_add_mod _ _).symm.trans (congrArg _ w.2.symm))
    generalize hA : D j * ((k'' j ((F j).symm (Classical.arbitrary _, q))).2 / D j) = A
    generalize hA' : D j * ((k'' j ((F j).symm (Classical.arbitrary _, q'))).2 / D j) = A'
    refine ⟨1, _, ⟨(1, _), ⟨rfl, fun r => if A' + (r + v j (m j).toAdd) % D j = A + r + v j (m j).toAdd then 1 else 0, rfl⟩, Prod.ext (by simp) rfl⟩, fun a' a => ?_⟩
    change _ = 1 * (_ * diagonal _ * 1 : Matrix ((ι.mul μ).ι j) ((ι.mul μ).ι j) (R j)) a' a
    rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, one_mul, Matrix.mul_one, mul_diagonal]
    simp only [submatrix_apply, id, e, n q' a', n q a, hA, hA', mx, Function.comp, Prod.mk.injEq, u.1.eq_iff, ite_mul, one_mul, zero_mul, ← ite_and]
    have c : C j a = (a.1, a.2 + (m j).toAdd) := Prod.ext rfl (by change (γ j).1 a.2 = _; rw [← hm, add_comm]; rfl)
    refine if_congr ⟨fun w => ?_, fun w => ?_⟩ rfl rfl
    · have z : v j (0 : μ.ι j) % D j = 0 ∧ ∀ m, v j m % D j = v j m := by
        have z : ∀ m, v j m % D j = v j m := fun m => by rw [← add_zero m, u.2.2.2, Nat.mod_mod]
        exact ⟨Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' (v j 0) (by rw [Nat.ModEq, ← u.2.2.2, add_zero, add_zero, z]))), z⟩
      have t : v j a'.2 = (v j a.2 + v j (m j).toAdd) % D j := by
        have := congrArg (· % D j) w.2
        simpa only [← hA, ← hA', add_assoc, Nat.mul_add_mod, z.2] using this
      exact ⟨c ▸ Prod.ext w.1 (u.2.1 (t.trans (u.2.2.2 _ _).symm)), t ▸ w.2⟩
    · rw [w.1, c]; exact ⟨rfl, (u.2.2.2 _ _).symm ▸ w.2⟩
  rw [(lw S).op_mul _ _ ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv F).mul q) (.equiv _), (lw S).op_mul _ _ (.equiv F) q, ← a', ← om, ← om, reindex_reindex_trans]
  simp only [Equiv.self_trans_symm, om, Equiv.coe_refl, MumfordTateTateForms.N.functionMatrix_id, (lw S).op_one, f]
end X

end TranscendenceDegreeOne.E
