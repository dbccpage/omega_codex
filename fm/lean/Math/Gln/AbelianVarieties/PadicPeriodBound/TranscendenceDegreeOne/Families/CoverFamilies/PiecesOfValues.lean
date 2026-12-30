import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.TriangularValues

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {k V σ ν : Type} [Field k] [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {M : FiniteLengthSystem.{0} k} {e n : V → ℕ}
def rs (σ : Type) [DecidableEq σ] (n e : V → ℕ) (v : V) (r : k) : Matrix (σ × ExponentBox₅ n) (σ × ExponentBox₅ e) k := fun y x =>
  if y.1 = x.1 ∧ mon y.2 = (mon x.2).erase v then r ^ (x.2 v : ℕ) else 0
theorem erase_monomial_lt_update {v} (a : ExponentBox₅ e) (v') : (mon a).erase v v' < Function.update e v 1 v' := by
  by_cases h : v' = v
  · simp [h]
  · simp [h]
theorem van (v : V) (p : 0 < e v) (w : M.Sub (σ × ExponentBox₅ e)) : ∃ E : Finset k, ∀ r ∉ E, ∀ n, n = Function.update e v 1 →
    lg w * card (ExponentBox₅ n) ≤ lg (w.map (rs σ n e v r) : M.Sub _) * card (ExponentBox₅ e) := by
  have f : {r | e v * lg (w.map (rs σ (Function.update e v 1) e v r) : M.Sub _) < lg w}.Finite := by_contra fun i => by
    let q : Fin (e v) → k := fun a => Set.Infinite.natEmbedding _ i a
    have I : q.Injective := fun a c h => Fin.ext ((Set.Infinite.natEmbedding _ i).injective (Subtype.ext h))
    choose er h using fun a : ExponentBox₅ e => ex_mon (erase_monomial_lt_update (v := v) a)
    have l := sub_length_mono (map_le_pi (S := w) (t := oneKronecker (σ × ExponentBox₅ (Function.update e v 1)) (vandermonde q) * mx k fun x => ((x.1, er x.2), x.2 v))
      (Y := fun a => w.map (rs σ _ e v (q a))) fun a => (congrArg (Sub.map · w) (by
        ext y x; rw [of_apply, mul_functionMatrix]; simp [rs, one_apply, ← h, mon_inj, Prod.ext_iff])).le)
    rw [← Sub.map_map, length_map_of_leftInverse (s := oneKronecker _ (vandermonde q)⁻¹) (by
      rw [← mul_kronecker_mul, nonsing_inv_mul _ (det_vandermonde_ne_zero_iff.2 I).isUnit, Matrix.one_mul, one_kronecker_one]),
      length_map_of_leftInverse (transpose_indexMatrix_mul_self fun a c z => Prod.ext (congrArg (·.1.1) z) (mon_inj.1 (by
        rw [← Finsupp.erase_add_single v (mon a.2), ← Finsupp.erase_add_single v (mon c.2), ← h, ← h, show er a.2 = er c.2 from congrArg (·.1.2) z,
          mon_apply, mon_apply, show a.2 v = c.2 v from congrArg (·.2) z]))), length_pi₂] at l
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) ⟨⟨0, p⟩, Finset.mem_univ _⟩ fun (a : Fin (e v)) _ => (Set.Infinite.natEmbedding _ i a).2.out
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact (lt_of_mul_lt_mul_left this (Nat.cast_nonneg _)).not_ge l
  refine ⟨f.toFinset, fun r h n z => ?_⟩
  have c : card (ExponentBox₅ e) = e v * card (ExponentBox₅ n) := by
    simp only [card_pi, Fintype.card_fin]
    rw [z, Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  subst z
  rw [c, Nat.cast_mul, ← mul_assoc, mul_comm _ (e v : ℝ)]
  exact mul_le_mul_of_nonneg_right (not_lt.1 fun l => h (f.mem_toFinset.2 l)) (Nat.cast_nonneg _)
theorem value_map_restrict_eq {v r} {χ : PolynomialModuleStructure V k ν} (h : χ (X v) = r • 1) (z : n = Function.update e v 1) (w : M.Sub (σ × ExponentBox₅ e)) :
    Vl.Val (Vl.gen k σ n) (w.map (rs σ n e v r) : M.Sub _) χ = Vl.Val (Vl.gen k σ e) w χ := by
  rw [val_map]
  refine congrArg (Sub.map · _) (Matrix.ext fun y x => congrArg (fun t : Matrix ν ν k => t y.2 x.2) ?_)
  rw [gen_mul (p := if y.1 = x.1.1 then monomial ((mon x.1.2).erase v) (r ^ (x.1.2 v : ℕ)) else 0) (fun c => by
    by_cases u : y.1 = x.1.1 <;> simp [rs, u, coeff_monomial, eq_comm]) fun m a v' => by
      split_ifs at a
      · rw [coeff_monomial] at a; rw [← of_not_not (mt (if_neg · ) a), z]; exact erase_monomial_lt_update _ _
      · exact (a rfl).elim, Vl.gen]
  split_ifs
  · conv_rhs => rw [← Finsupp.erase_add_single v (mon x.1.2), monomial_add_single]
    rw [map_mul χ, map_pow χ, h, _root_.smul_pow, one_pow, Matrix.mul_smul,
      Matrix.mul_one, ← map_smul, smul_monomial, smul_eq_mul, mul_one, mon_apply]
  · rfl
end
variable {b : Base} {R G : ℕ → Type} [∀ j, Field (R j)] [∀ j, CharZero (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι κ β ν ν' μ : ExponentialSizeIndexSets b}
  {c : Cov R V β} {S : UltrafilterModuleSystem b R G} {e e' r : BoxSides b V} {Ψ : c.CoverModuleFamily ν} {Ψ' : c.CoverModuleFamily ν'} {a a' : S.N ((ι.mul β).mul e.ix)} {F F' : c.FamiliesOverIndex S ι} {s s' : S.N (ι.mul ν)}
  {u u' : S.X ((ι.mul β).mul e.ix)} {z z' : S.X (ι.mul ν)} {t : ℝ}
namespace Cov
theorem Gd.part {C : ℕ} (h : ∀ᶠ j in (b.U : Filter ℕ), card (ν.ι j) ≤ C * card (ν'.ι j) ∧ ∃ s s', Ψ.Hom Ψ' j s ∧ Ψ'.Hom Ψ j s' ∧ s * s' = 1) (g : c.Gd e a F) :
    val a + C * val (vc Ψ F) ≤ val (vc Ψ' F) + C * val a := by
  obtain ⟨_, f, -, l, k⟩ := g
  refine le_of_tendsto_of_tendsto (l.add ((cl_val _).const_mul _)) ((cl_val _).add (l.const_mul _)) ((k.and h).mono fun j ⟨k, n, s, s', p, p', o⟩ => ?_)
  have A := FamilyByValues.part (ψ := Ψ.at j) (ψ' := Ψ'.at j) k.2 p p' o
  have B := mul_le_mul_of_nonneg_left (show (card (ν.ι j) : ℝ) ≤ C * card (ν'.ι j) by exact_mod_cast n) (sub_nonneg.2 (k.2 _ (Ψ.at j)))
  have := ι.pos j; have := ν.pos j; have := ν'.pos j
  simp only [card_prod, Nat.cast_mul]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right A (ν.pos j).le]
theorem Val.part (N : c.Nice) {C : ℕ} (f : Val Ψ u z) (h : ∀ᶠ j in (b.U : Filter ℕ), card (ν.ι j) ≤ C * card (ν'.ι j) ∧ ∃ s s', Ψ.Hom Ψ' j s ∧ Ψ'.Hom Ψ j s' ∧ s * s' = 1) :
    (∃ y, Val Ψ' u y) ∧ ∀ u' z' y y', Val Ψ u' z' → Val Ψ' u y → Val Ψ' u' y' → dist z z' = dist u u' → dist y y' = dist u u' := by
  refine ⟨val_ex N f.1 fun q => let ⟨v, F, g, p⟩ := f.fl q; ⟨F, g, by have := g.part h; rw [p, v] at this; linarith⟩, fun u' z' y y' f' k k' d =>
    (k.lip N k').antisymm (join3 (C := C) (fun t => (f.2 t).1) (fun t => (f'.2 t).1) (fun t => (k.2 t).1) (fun t => (k'.2 t).1) (fun t t' => ?_) d)⟩
  obtain ⟨F, g, p, q⟩ := (f.fl t).both N (k.fl t)
  obtain ⟨F', g', p', q'⟩ := (f'.fl t').both N (k'.fl t')
  rw [← p, ← p', ← q, ← q', ← cl_sup, ← cl_sup]
  exact (g.two N g').part h
theorem gen_one (v : V) {I : Type} [Countable I] [Nonempty I] {a : I → S.N ((ι.mul β).mul e.ix)} {F : I → c.FamiliesOverIndex S ι} (g : ∀ i, c.Gd e (a i) (F i)) :
    ∃ E : ∀ j, Finset (R j), ∀ {ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (w : Mat R ν μ) (e' : BoxSides b V) (r : ∀ j, R j), (∀ᶠ j in (b.U : Filter ℕ), r j ∉ E j ∧
      Ψ.ψ j (c.y j (X v)) = r j • 1 ∧ e'.e j = Function.update (e.e j) v 1) → S.AsymptoticMatrixCondition (Ψ.cyc ι e' w) → ∀ i, val (a i) ≤ val (vc Ψ (F i)) := by
  classical
  choose y f p l k using g
  choose E hE using fun i j => van v (e.pos j v) (y i j)
  obtain ⟨n, hn⟩ := exists_surjective_nat I
  refine ⟨fun j => (Finset.range j).biUnion fun i => E (n i) j, fun Ψ w e' r h q i => ?_⟩
  obtain ⟨i, rfl⟩ := hn i
  have o := (Fil.ind_step_of_mem (cl ((ι.mul β).mul e'.ix) fun j => (y (n i) j).map (rs _ (e'.e j) (e.e j) v (r j))) one_pos le_rfl).symm
  have A := ValLat.val_mono (cyc_le (F := F (n i)) q o ((h.and (k (n i))).mono fun j ⟨h, k⟩ => by rw [valueSubmodule_gen, value_map_restrict_eq h.2.1 h.2.2, ← valueSubmodule_gen]; exact k.1 _ _))
  rw [val_op q, UltrafilterModuleSystem.value_step_copy, ← o] at A
  refine le_trans (p _ ▸ le_of_tendsto_of_tendsto (cl_val _) (cl_val _) ((h.and (b.le (eventually_gt_atTop i))).mono fun j ⟨h, u⟩ => ?_)) A
  have := mul_le_mul_of_nonneg_left (hE (n i) j (r j) (fun m => h.1 (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 u, m⟩)) _ h.2.2) ((ι.mul β).pos j).le
  refine (div_le_div_iff₀ (ExponentialSizeIndexSets.pos _ j) (ExponentialSizeIndexSets.pos _ j)).2 ?_
  rw [card_prod _ (ExponentBox₅ _), card_prod _ (ExponentBox₅ _), Nat.cast_mul, Nat.cast_mul]
  linarith
theorem val_gen (N : c.Nice) (v : V) (f : c.Fam S e u) (f' : c.Fam S e u') (g : c.CoverFamilyCondition e u) (g' : c.CoverFamilyCondition e u') :
    ∃ E : ∀ j, Finset (R j), ∀ {ν μ : ExponentialSizeIndexSets b} (Ψ : c.CoverModuleFamily ν) (w : Mat R ν μ) (e' : BoxSides b V) (r : ∀ j, R j), (∀ᶠ j in (b.U : Filter ℕ), r j ∉ E j ∧
      Ψ.ψ j (c.y j (X v)) = r j • 1 ∧ e'.e j = Function.update (e.e j) v 1) → S.AsymptoticMatrixCondition (Ψ.cyc ι e' w) → ∃ z z', Val Ψ u z ∧ Val Ψ u' z' ∧ dist z z' = dist u u' := by
  choose F g using g
  choose F' g' using g'
  obtain ⟨E, h⟩ := gen_one v (I := ℚ ⊕ ℚ ⊕ ℚ × ℚ) (a := Sum.elim (u.step ·) (Sum.elim (u'.step ·) fun p => u.step p.1 ⊔ u'.step p.2))
    (F := Sum.elim (F ·) (Sum.elim (F' ·) fun p j => (F p.1 j).two (F' p.2 j))) (by rintro (q | q | q); exacts [g q, g' q, (g _).two N (g' _)])
  refine ⟨E, fun Ψ w e' r l q => ?_⟩
  obtain ⟨z, k⟩ := val_ex N f fun t => ⟨_, g t, h Ψ w e' r l q (.inl t)⟩
  obtain ⟨z', k'⟩ := val_ex N f' fun t => ⟨_, g' t, h Ψ w e' r l q (.inr (.inl t))⟩
  exact ⟨z, z', k, k', (k.lip N k').antisymm (PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ (S.mass_N.trans S.mass_N.symm) (fun t => (k.2 t).1.symm) (fun t => (k'.2 t).1.symm)
    (join_rat fun t t' => (h Ψ w e' r l q (.inr (.inr (t, t')))).trans (ValLat.val_mono (cl_sup.trans_le
      (sup_le_sup ((g t).le N le_rfl (k.fl t)) ((g' t').le N le_rfl (k'.fl t')))))))⟩
theorem pieces_of_step_eq (hP : S.DirectSumLaws) {x : S.X (ι.mul μ)} {y : (∀ j, μ.ι j) → S.X ι} (P : ℚ → ∀ j, μ.ι j → (S.M j).Sub (ι.ι j))
    (p : ∀ t, cl (ι.mul μ) (fun j => Sub.pi (P t j)) = x.step t) (k : ∀ᶠ q in most μ, ∀ t, (cl ι fun j => P t j (q j)) = (y q).step t) : S.IsDirectSumOfPieces x y := by
  simp only [class_pi_eq_productClass] at p
  have g : (um (S.U _) (S.U _) (S.gV ι fun j q => equivFin _ q)).fil x = x := fil_rat fun c => by
    rw [LengthPreservingMonotoneMap.fil_step, ← p, pl, ultraproductMap_class]; simp only [blockGraded_pi]
  obtain ⟨y', z, ui, rfl, d⟩ := (hP.ex x (fun j q => equivFin _ q) fun j => Fin.val_injective.comp (equivFin _).injective).2 g
  refine ⟨z, ui, rfl, ?_⟩
  have a₁ : ∀ a : ℚ, S.pl (fun j q => (z j q).step a) ≤ S.pl fun j q => S.e.symm (P a j q) := fun a => (cls_le_lim _ ui a).trans (p a).ge
  have a₂ : ∀ a' a : ℚ, (a' : ℝ) < a → S.pl (fun j q => S.e.symm (P a j q)) ≤ S.pl fun j q => (z j q).step a' := fun a' a l => (p a).le.trans (lim_le_cls _ ui l)
  filter_upwards [d, k, most_rat fun a' a l => (productClass_le_iff.1 (a₁ a)).and (productClass_le_iff.1 (a₂ a' a l))] with q d k m
  exact ⟨d.1, le_antisymm (le_of_rat (fun _ _ => lim_le_cls _ d.1) fun a' a l => (m a' a l).1.trans ((k a).le.trans ((y q).anti l.le)))
    (le_of_rat (fun _ _ l => (y q).anti l.le) fun a' a l => (k a).ge.trans ((m a' a l).2.trans (cls_le_lim _ d.1 _)))⟩
theorem Val.pc (N : c.Nice) (hP : S.DirectSumLaws) {Ψ : c.CoverModuleFamily (ν.mul μ)} {φ : (∀ j, μ.ι j) → c.CoverModuleFamily ν} {z}
    (h : ∀ q j f a a' q', Ψ.ψ j f (a, q j) (a', q') = if q' = q j then (φ q).ψ j f a a' else 0) (f : Val Ψ u z) :
    ∃ y, S.IsDirectSumOfPieces (S.op (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) (fun _ => mx _ fun a => ((a.1, a.2.1), a.2.2)) z) y ∧ ∀ᶠ q in most μ, Val (φ q) u (y q) := by
  obtain ⟨χ, e₁, e₂⟩ : ∃ χ : ∀ j, μ.ι j → FiniteRankModule (c.o j) (ν.ι j), (∀ q j, χ j (q j) = (φ q).at j) ∧
      ∀ j q p, (mx (R j) fun a => (a, q))ᵀ * Ψ.ψ j p = (χ j q).1 p * (mx (R j) fun a => (a, q))ᵀ := by
    have H := fun j q => h (Function.update (fun _ => Classical.arbitrary _) j q) j
    simp only [Function.update_self] at H
    refine ⟨fun j q => (φ (Function.update (fun _ => Classical.arbitrary _) j q)).at j, fun q j => Subtype.ext (RingHom.ext fun p => Matrix.ext fun a a' => by
      simpa using (H j (q j) p a a' (q j)).symm.trans (h q j p a a' (q j))), fun j q p => Matrix.ext fun a ⟨a', q'⟩ => ?_⟩
    have l : ∀ (t : Matrix (ν.ι j × μ.ι j) (ν.ι j × μ.ι j) (R j)) (t' : Matrix (ν.ι j) (ν.ι j) (R j)), t (a, q) (a', q') = (if q' = q then t' a a' else 0) →
        ((mx (R j) fun a : ν.ι j => (a, q))ᵀ * t : Matrix _ _ (R j)) a (a', q') = (t' * (mx (R j) fun a : ν.ι j => (a, q))ᵀ : Matrix _ _ (R j)) a (a', q') := fun t t' i => by
      by_cases u : q' = q <;> simpa [Matrix.mul_apply, mx, u] using i
    exact l _ _ (H j q p a a' q')
  choose v F g p using fun t : ℚ => f.fl t
  choose w r a l k using id g
  have A : ∀ t : ℚ, (cl ((ι.mul ν).mul μ) fun j => Sub.pi fun q => (F t j).Φ (χ j q)) = _ := fun t => (ValLat.eq_of_le_of_val_le
    ((cl_op quasiInvertible_associator (p t)).ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun j => as_le.trans (Sub.pi_mono fun q => (F t j).hom _ _ _ (e₂ j q)))))
    ((val_cl_le (l t) ((k t).mono fun j k => by
      rw [length_pi₂]; exact (Finset.sum_le_sum fun q _ => k.2 _ _).trans_eq (by simp; ring))).trans_eq ((val_op quasiInvertible_associator).trans (v t)).symm)).symm
  have B : ∀ᶠ q in most μ, ∀ t : ℚ, val (u.step t) ≤ val (vc (φ q) (F t)) := eventually_countable_forall.2 fun t => by
    have T := (l t).sub (cl_val (ι := (ι.mul ν).mul μ) fun j => Sub.pi fun q => (F t j).Φ (χ j q))
    rw [A, val_op quasiInvertible_associator, v, sub_self] at T
    refine (most_zero (f := fun j q => |r t j - lg ((F t j).Φ (χ j q)) / card ((ι.mul ν).ι j)|) (fun _ _ => abs_nonneg _) (T.congr' ((k t).mono fun j k => ?_))).mono
      fun q z => (sub_eq_zero.1 (tendsto_nhds_unique ((l t).sub (cl_val _)) (by simpa only [e₁] using (tendsto_zero_iff_abs_tendsto_zero _).2 z))).le
    have := (μ.pos j).ne'; have := ((ι.mul ν).pos j).ne'
    beta_reduce
    rw [Finset.sum_congr rfl fun q _ => abs_of_nonneg (sub_nonneg.2 ((div_le_iff₀ (ExponentialSizeIndexSets.pos _ j)).2 ((k.2 _ (χ j q)).trans_eq (by rw [card_prod, Nat.cast_mul, mul_assoc])))),
      length_pi₂, Finset.sum_sub_distrib, ← Finset.sum_div, card_prod _ (μ.ι j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  have E : ∀ᶠ q in most μ, Val (φ q) u (@Classical.epsilon _ ⟨0⟩ (Val (φ q) u)) := B.mono fun q B => Classical.epsilon_spec (val_ex N f.1 fun t => ⟨_, g t, B t⟩)
  refine ⟨fun q => @Classical.epsilon _ ⟨0⟩ (Val (φ q) u), pieces_of_step_eq hP _ A ((B.and E).mono fun q ⟨B, E⟩ t => ?_), E⟩
  simp only [e₁]
  exact ValLat.eq_of_le_of_val_le ((g t).le N le_rfl (E.fl t)) ((E.2 t).1.trans_le (B t))
end Cov

end TranscendenceDegreeOne.E
