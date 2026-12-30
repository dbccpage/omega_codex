import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodesLiftCharts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.WittShearsModQ
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.Heights

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.AW Lg
open Rc hiding C J
open PeriodBoundJetGap (Fld)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {L N R R' : Type} [Fintype L] [DecidableEq L] [CommRing R] [CommRing R'] {p : L → Prop} {G G' : Matrix L L R} {g : Aff L N R}
def dl (g : Aff L N R) (z : Zz L N) : R := fromCols (g.a - 1) g.b z.1 z.2
theorem mkAffine_affineCoordinate : mkA (dl g) = g := Aff.ext (add_sub_cancel _ _) rfl
theorem affine_component_mk (u : Zz L N → R) : dl (mkA u) = u := funext fun ⟨_, z⟩ => by cases z <;> simp [dl, mkA]
theorem affineCoordinate_map (f : R →+* R') (z) : dl (Aff.map f g) z = f (dl g z) := by rw [← mkAffine_affineCoordinate (g := g), mkAffine_map, affine_component_mk, affine_component_mk]
theorem lin_map (f : R →+* R') : Aff.map f (.lin G : Aff L N R) = .lin (G.map f) := Aff.ext rfl (Matrix.map_zero _ f.map_zero)
variable (p G) in
def AffineBlockCondition : Prop := ∀ e e', p e ≠ p e' → G e e' = 0
theorem isBlock_iff_commute_diagonal : AffineBlockCondition p G ↔ Commute (diagonal fun e => if p e then 1 else 0) G := by
  refine Iff.trans (forall₂_congr fun e e' => ?_) Matrix.ext_iff
  by_cases a : p e <;> by_cases c : p e' <;> simp [a, c, eq_comm]
theorem AffineBlockCondition.inv {u : (Matrix L L R)ˣ} (h : AffineBlockCondition p u.1) : AffineBlockCondition p u⁻¹.1 := isBlock_iff_commute_diagonal.2 (isBlock_iff_commute_diagonal.1 h).units_inv_right
theorem AffineBlockCondition.map (h : AffineBlockCondition p G) (f : R →+* R') : AffineBlockCondition p (G.map f) := fun e e' n => by rw [map_apply, h e e' n, map_zero]
theorem AffineBlockCondition.conj (h : AffineBlockCondition p G') (u : G' * G = 1) {I : Ideal R} (m : ∀ z : Zz L N, p z.1 → dl g z ∈ I) (z : Zz L N) (a : p z.1) : dl (.lin G' * g * .lin G) z ∈ I := by
  have k : ∀ z', ∑ e, G' z.1 e * dl g (e, z') ∈ I := fun z' => sum_mem fun e _ => by
    by_cases c : p e
    · exact I.mul_mem_left _ (m _ c)
    · rw [h _ _ fun q => c (q ▸ a), zero_mul]; exact zero_mem _
  obtain ⟨e, y | y⟩ := z
  · rw [show dl (.lin G' * g * .lin G) (e, .inl y) = (G' * (g.a - 1) * G) e y by rw [mul_sub, sub_mul, mul_one, u]; rfl]
    exact sum_mem fun e' _ => I.mul_mem_right _ (k (.inl e'))
  · rw [show dl (.lin G' * g * .lin G) (e, .inr y) = (G' * g.a * (0 : Matrix L N R) + (G' * g.b + 0) : Matrix L N R) e y from rfl, Matrix.mul_zero, zero_add, add_zero]
    exact k (.inr y)
theorem nil_ker {T B : Type} [Fintype T] [Ring B] (ρ : R →+* B) {y : T → R} {t n : ℕ} (h : ∀ i, ρ (y i ^ t) = 0) {x} (m : x ∈ Ideal.span (Set.range y)) (l : card T * t < n) :
    ρ (x ^ n) = 0 := by
  have := nil_span (y := fun i => Ideal.Quotient.mk (RingHom.ker ρ) (y ((equivFin T).symm i))) (fun i => (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (h _)))
    (x := Ideal.Quotient.mk _ x) (by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
      rw [map_sum]; exact sum_mem fun i _ => by rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨equivFin T i, by simp⟩)) l
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ _ _).trans this)
end
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F}
  {j : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {ι κ μ : ExponentialSizeIndexSets c.b}
theorem ht (h : c.WindowInRange v) : ∃ C : ℝ, ∀ᶠ j in c.UU, ∀ e e', (|jet v j ℤ e e'| : ℤ) ≤ Real.exp (C * (c.wt (pw v 1) j * c.τ j)) ∧
    (|gamM v j ℤ e e'| : ℤ) ≤ Real.exp (C * (c.wt (pw v 1) j * c.τ j)) ∧ ∀ (R : Type) [CommRing R] (N : RingSeminorm R) (g : ℕ → c.LevelAffineMap j R), N 1 ≤ 1 →
      (∀ r < 2 * k, ∀ y, (∀ z, N ((g r).a y z) ≤ c.Q j ^ (4 * k)) ∧ ∀ z, N ((g r).b y z) ≤ c.Q j ^ (4 * k)) →
      N (affM v j g e e') ≤ Real.exp (C * (c.wt (pw v 1) j * c.τ j)) := by
  refine ⟨2 * (8 * k + 6 : ℕ), ?_⟩
  filter_upwards [h.eventually_windowPower_bounds₂ 1, h.eventually_windowPower_bounds₂ (2 * k), h.wt, c.eventually_logScale_le₂, (c.J_τ' 2).trans (c.τ_Q 1 |>.mono (.of_forall fun _ => (pow_one _).ge) (.of_forall fun _ => le_rfl)) (card ℛ * card 𝒞),
    c.Q_top.eventually_gt_atTop (2 * k), c.Q₀_le] with j a a' b d f g q₀ e e'
  have Q1 : 1 ≤ c.Q j := by omega
  have Q1' : (1 : ℝ) ≤ c.Q j := Nat.one_le_cast.2 Q1
  have key : ∀ K : ℕ, K ≤ c.Q j ^ (8 * k + 6) → (K : ℝ) ^ Finsupp.weight (MumfordTateTateForms.AW.wt (v j).p.1 (2 * k)) e'.mo ≤
      Real.exp (2 * (8 * k + 6 : ℕ) * (c.wt (pw v 1) j * c.τ j)) := fun K l => by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 l) _).trans ((pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ Q1))
      (e'.wt_le.trans_eq (b.2.trans b.1.symm))).trans ?_)
    rw [Nat.cast_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le Q1'), ← Real.exp_nat_mul, Nat.cast_mul]
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left d (by positivity)).trans_eq (by ring))
  have cd : card (c.LevelEntryIndex j) + 1 ≤ c.Q j ^ 1 := by
    simp only [card_prod, Fintype.card_fin, pow_one]; nlinarith
  have q2 : (v j).p.1 ≤ c.Q j ^ 2 := by simpa using a.2.2
  have N1 : normRingSeminorm ℤ 1 ≤ 1 := (norm_one (α := ℤ)).le
  have ab : ∀ i : ℤ, ((|i| : ℤ) : ℝ) = normRingSeminorm ℤ i := fun i => by rw [Int.cast_abs]; rfl
  have up : ∀ i i', i ≤ i' → c.Q j ^ i ≤ c.Q j ^ i' := fun _ _ => Nat.pow_le_pow_right Q1
  refine ⟨?_, ?_, fun R _ N g N1 u => ?_⟩
  · rw [ab]
    refine (le_n1 _ _ _).trans ((tau_norm _ _ _ (c.Q j ^ (4 * k + 4) : ℕ) N1 (fun y => by rw [← ab, ← ab, abs_mul]; simp)
      (Nat.one_le_cast.2 (Nat.one_le_pow _ _ Q1)) (fun r _ y => ?_) _).trans (by
        exact_mod_cast key _ ((Nat.mul_le_mul (Nat.mul_le_mul cd q2) le_rfl).trans (by rw [← pow_add, ← pow_add]; exact up _ _ (by have := c.pos; omega)))))
    have o : (1 : ℝ) ≤ (c.Q j ^ (4 * k + 4) : ℕ) := Nat.one_le_cast.2 (Nat.one_le_pow _ _ Q1)
    refine ⟨le_trans ?_ (le_self_pow₀ o (pow_ne_zero _ (v j).p.2.ne_zero)), fun z => le_trans ?_ (one_le_pow₀ o)⟩
    · rw [map_intCast, ← ab, Int.cast_id, Rc.node, MumfordTateTateForms.AW.node, abs_of_nonneg (by positivity)]
      norm_cast
      refine (Finset.sum_le_card_nsmul _ _ (c.Q j ^ (2 * k + 1) * c.Q j * c.Q j ^ (2 * k + 1)) fun i _ => Nat.mul_le_mul ((Nat.div_le_self _ _).trans
        ((Nat.le_of_lt_succ (e.1 _).2).trans (b.2.trans_le (Nat.mul_le_mul ((Nat.pow_le_pow_right (v j).p.2.pos (by omega)).trans a'.2.2) ((Nat.div_le_self _ _).trans q₀)))))
        ((Nat.pow_le_pow_right (v j).p.2.pos i.2.le).trans a'.2.2)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ g.le).trans_eq (by ring)
    · rw [one_apply]; split_ifs <;> simp [N1]
  · obtain ⟨_, -, -, u⟩ := (ghostStatement_holds (q := (v j).p.1) (w := 2 * k) (c.LevelEntryIndex j) ℤ).2.2.2 e'.mo
    rw [ab]
    exact (le_n1 _ _ _).trans ((u _ N1).2.trans (key _ (q2.trans (up _ _ (by omega)))))
  · refine (le_n1 _ _ _).trans ((aff_norm (q := (v j).p.1) N _ _ N1 (one_le_pow₀ Q1') (fun r l y => ⟨(u r l _).2 _, fun z => ?_⟩) _).trans (by
      exact_mod_cast key _ ((Nat.mul_le_mul cd le_rfl).trans (by rw [← pow_add]; exact up _ _ (by omega)))))
    rw [E.big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using (u r l _).1 _, by simp]
abbrev GeneralAffineVariables (c : Rc A 𝕂 k ℛ 𝒞) (j : ℕ) := Fin (2 * k) × Zz (c.LevelRowIndex j) (c.Co j)
def ga (x : GeneralAffineVariables c j → R) (r : ℕ) : c.LevelAffineMap j R := mkA fun z => if h : r < 2 * k then x (⟨r, h⟩, z) else 0
abbrev ug (v : Win c.F) (j : ℕ) := affM v j (ga (X : GeneralAffineVariables c j → MvPolynomial _ ℤ))
theorem generalAffineMatrix_map (f : R →+* R') (x : GeneralAffineVariables c j → R) : (affM v j (ga x)).map f = affM v j (ga (f ∘ x)) :=
  (affM_map v j f _).trans (affM_congr v j fun r l => by simp only [ga, mkAffine_map, dif_pos l, Function.comp])
abbrev pt (g : ℕ → c.LevelAffineMap j R) : MvPolynomial (GeneralAffineVariables c j) ℤ →+* R := eval₂Hom (Int.castRingHom R) fun z => dl (g z.1) z.2
theorem universalAffine_map_point (g : ℕ → c.LevelAffineMap j R) : (ug v j).map (pt g) = affM v j g :=
  (generalAffineMatrix_map _ _).trans (affM_congr v j fun r l => by simp only [ga, dif_pos l, Function.comp, eval₂Hom_X', mkAffine_affineCoordinate])
theorem generalElement_map_constantCoeff : (ug v j).map constantCoeff = 1 := (generalAffineMatrix_map _ _).trans ((affM_congr v j fun r l => by simp [ga, mkA_zero]).trans (affM_one v j))
theorem genericAffine_entries_induction {H : R → Prop} {x : GeneralAffineVariables c j → R} (h : ∀ y, H (x y) ∧ H (1 + x y)) {r} (l : r < 2 * k) (y) : (∀ e, H ((ga x r).a y e)) ∧ ∀ s, H ((ga x r).b y s) := by
  simp only [ga, mkA, dif_pos l, Matrix.add_apply, of_apply, one_apply]
  exact ⟨fun e => by split_ifs; exacts [(h _).2, by simpa using (h _).1], fun _ => (h _).1⟩
theorem general_affine_map_asymptotic_bound : IsSmallAgainst c.UU (fun j => card (GeneralAffineVariables c j)) c.τ := (card_wittVariables_small 0).mono (.of_forall fun j => le_of_eq (by simp; ring)) (.of_forall fun _ => le_rfl)
theorem degreeOf_mul_universalAffine_le (t : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) ℤ) (y x u) : ((t.map (Int.castRingHom _) * ug v j : Matrix _ _ (MvPolynomial _ ℤ)) y x).degreeOf u ≤ c.wt (pw v 1) j := by
  have f := isFiltration_weightedDegreeSubgroup (R := ℤ) (1 : GeneralAffineVariables c j → ℕ)
  refine (degreeOf_le_totalDegree _ _).trans ((weightedTotalDegree_one _).ge.trans (mem_weightedDegreeSubgroup.1 (sum_mem fun e _ => ?_)))
  have o : ∀ y, X y ∈ weightedDegreeSubgroup ℤ (1 : GeneralAffineVariables c j → ℕ) 1 := fun y => mem_weightedDegreeSubgroup.2 (by rw [weightedTotalDegree_one]; simp)
  refine f.1 (le_trans (by simp) (x.wt_le.trans_eq (by simp [Rc.wt]))) (f.2.2 _ _ _ (Set.mem_of_eq_of_mem (eq_intCast C _).symm (C_mem_weightedDegreeSubgroup _ _)) _ (aff_fil (q := (v j).p.1) _ _ 1 f (fun r l y => ?_) _ _))
  have := genericAffine_entries_induction (H := (· ∈ weightedDegreeSubgroup ℤ (1 : GeneralAffineVariables c j → ℕ) (1 * (v j).p.1 ^ r))) (fun y => (And.intro (o y) (add_mem (f.1 zero_le_one f.2.1) (o y))).imp
    (f.1 (by simpa using Nat.one_le_pow _ _ (v j).p.2.pos) ·) (f.1 (by simpa using Nat.one_le_pow _ _ (v j).p.2.pos) ·)) l y.1
  exact ⟨this.2 _, fun z => by rw [E.big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using this.1 _, by simp]⟩
variable {S : ℕ → Type} [∀ j, CommRing (S j)] {N : ∀ j, RingSeminorm (S j)} {H : ℕ → ℝ}
variable (N H) in
def Lw (t : Mat S κ ι) : Prop := ∃ C : ℝ, ∀ᶠ j in c.UU, ∀ y x, N j (t j y x) ≤ Real.exp (C * H j)
theorem Lw.mul (l : Bud c.b H) {s : Mat S μ κ} {t : Mat S κ ι} (h : Lw N H s) (h' : Lw N H t) : Lw (ι := ι) (κ := μ) N H fun j => s j * t j :=
  h.elim fun C a => h'.elim fun C' a' => κ.small.elim fun B b => ⟨|B| + (C + C'), by
    filter_upwards [a, a', b] with j a a' b y z
    have g := c.b.ge j
    rw [mul_apply, add_mul, Real.exp_add, add_mul, Real.exp_add]
    exact (coeffNorm_sum_le₂ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => coeffNorm_mul_le₂ _ (a _ _) (a' _ _)).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      ((Real.log_le_iff_le_exp (κ.pos j)).1 (b.trans (mul_le_mul (le_abs_self _) (le_trans (by nlinarith) (l j)) (by linarith) (abs_nonneg _)))) (by positivity))))⟩
theorem Lw.of {S' : ℕ → Type} [∀ j, CommRing (S' j)] {N' : ∀ j, RingSeminorm (S' j)} {ι' κ' : ExponentialSizeIndexSets c.b} {t : Mat S κ ι} {t' : Mat S' κ' ι'} (h : Lw N H t)
    (e : ∀ j y x, t' j y x = 0 ∨ ∃ y' x', N' j (t' j y x) ≤ N j (t j y' x')) : Lw N' H t' :=
  h.imp fun _ h => h.mono fun j h y x => (e j y x).elim (fun z => by rw [z, map_zero]; positivity) fun ⟨_, _, l⟩ => l.trans (h _ _)
abbrev IntegerSizeFamily (_ : ℕ) := normRingSeminorm ℤ
abbrev PolynomialSizeFamily (V : ℕ → Type) (j : ℕ) := coeffL1Seminorm (V j) (normRingSeminorm ℤ)
theorem low_of_abs_le_one {t : Mat (fun _ => ℤ) κ ι} (h : ∀ j y x, |t j y x| ≤ 1) : Lw IntegerSizeFamily H t := ⟨0, .of_forall fun j y x => by
  rw [zero_mul, Real.exp_zero]; exact (Int.norm_eq_abs _).trans_le (by exact_mod_cast h j y x)⟩
abbrev WindowHeight (v : Win c.F) := c.hb fun j => c.wt (pw v 1) j * c.τ j
theorem low_height_of_input (i : c.WindowInRange v) : Lw (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) IntegerSizeFamily (WindowHeight v) (fun j => jet v j ℤ * gamM v j ℤ) ∧ Lw (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (PolynomialSizeFamily (GeneralAffineVariables c)) (WindowHeight v) (ug v) := by
  obtain ⟨C, h⟩ := ht i
  have e : ∀ j, Real.exp (C * (c.wt (pw v 1) j * c.τ j)) ≤ Real.exp (|C| * WindowHeight v j) := fun j =>
    Real.exp_le_exp.2 (mul_le_mul (le_abs_self _) ((Nat.cast_mul _ _).ge.trans (le_max_right _ _)) (by positivity) (abs_nonneg _))
  have ab : ∀ i : ℤ, normRingSeminorm ℤ i = ((|i| : ℤ) : ℝ) := fun i => by rw [Int.cast_abs]; rfl
  refine ⟨Lw.mul (κ := WindowMonomialIndex v) (c.heightBound_admissible _) ⟨_, h.mono fun j h y x => (ab _).trans_le ((h y x).1.trans (e j))⟩ ⟨_, h.mono fun j h y x => (ab _).trans_le ((h y x).2.1.trans (e j))⟩,
    _, (h.and (c.Q_top.eventually_ge_atTop 2)).mono fun j h y x => ((h.1 y x).2.2 _ _ _ (by simp [coeffL1Seminorm_one, ab]) fun r l y => genericAffine_entries_induction (H := (PolynomialSizeFamily (GeneralAffineVariables c) j · ≤ _)) (fun y => ?_) l y).trans (e j)⟩
  have : (2 : ℝ) ≤ c.Q j ^ (4 * k) := by exact_mod_cast h.2.trans (Nat.le_self_pow (by have := c.pos; omega) _)
  exact ⟨by simp [coeffL1Seminorm_X, ab]; linarith, (map_add_le_add _ _ _).trans (by simp [coeffL1Seminorm_X, coeffL1Seminorm_one, ab]; linarith)⟩

end TranscendenceDegreeOne.E.De
