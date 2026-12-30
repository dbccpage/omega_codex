import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Module Finsupp
open scoped Pointwise
variable {p : ℕ} (X : S.CharPTower p) (V : Subgroup X.F)
def levelIntermediateField : IntermediateField X.k X.E := (FixedPoints.subfield V X.E).toIntermediateField fun c γ => smul_algebraMap γ.1 c
def l3S : Setoid {W : ValuationSubring X.E // IsPlaceTrivialOnConstants X.k W} := ⟨fun W W' => ∃ γ ∈ V, γ • W.1 = W'.1, fun _ => ⟨1, V.one_mem, one_smul ..⟩,
  fun ⟨γ, m, e⟩ => ⟨γ⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩, fun ⟨γ, m, e⟩ ⟨δ, n, f⟩ => ⟨δ * γ, mul_mem n m, by rw [mul_smul, e, f]⟩⟩
abbrev levelPlaces₂ := Quotient (l3S X V)
variable {X}
def l3c {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) : levelPlaces₂ X V := Quotient.mk _ ⟨W, w⟩
variable {V}
def l3L (D : levelPlaces₂ X V →₀ ℤ) : Submodule X.k X.E where
  carrier := {a | a ∈ levelIntermediateField X V ∧ ∀ W s (h : X.IsParameterAtPlace W s), a * s ^ D (l3c V h.1) ∈ W}
  zero_mem' := ⟨zero_mem _, fun W s h => by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun W s h => by rw [add_mul]; exact add_mem (a.2 W s h) (b.2 W s h)⟩
  smul_mem' c _ a := ⟨IntermediateField.smul_mem _ a.1, fun W s h => by
    rw [Algebra.smul_def, mul_assoc]; exact mul_mem (h.1.2 _ (isAlgebraic_algebraMap c)) (a.2 W s h)⟩
variable {W W' : ValuationSubring X.E} {a b s : X.E} {D D' : levelPlaces₂ X V →₀ ℤ}
theorem l3_K : a ∈ levelIntermediateField X V ↔ X.IsFixedBySubgroup₆ V a := ⟨fun o γ m => o ⟨γ, m⟩, fun o γ => o γ γ.2⟩
theorem l3_eq {w : IsPlaceTrivialOnConstants X.k W} {w' : IsPlaceTrivialOnConstants X.k W'} : l3c V w = l3c V w' ↔ ∃ γ ∈ V, γ • W = W' := Quotient.eq
theorem mem_levelIntermediateField_of_extendsImage (h : X.IsParameterAtPlace W s) : s ∈ levelIntermediateField X V := l3_K.2 fun γ _ => h.2.1 γ trivial
theorem l3_tr {w : IsPlaceTrivialOnConstants X.k W} {w' : IsPlaceTrivialOnConstants X.k W'} (e : l3c V w = l3c V w') : (∀ a ∈ levelIntermediateField X V, (a ∈ W → a ∈ W') ∧ (W.valuation a < 1 → W'.valuation a < 1)) ∧ ∀ s, X.IsParameterAtPlace W s → X.IsParameterAtPlace W' s := by
  obtain ⟨γ, m, rfl⟩ := l3_eq.1 e
  exact ⟨fun a k => ⟨fun o => l3_K.1 k γ m ▸ ValuationSubring.smul_mem_pointwise_smul γ _ _ o, fun o => l3_K.1 k γ m ▸ (valuation_smul_lt_one_iff₂ γ W a).2 o⟩, fun _ => extendsImageOnConstants_smul γ⟩
theorem l3_up (h : X.IsParameterAtPlace W s) {m n : ℤ} (le : m ≤ n) (o : a * s ^ m ∈ W) : a * s ^ n ∈ W := by
  obtain ⟨j, rfl⟩ := Int.le.dest le
  rw [zpow_add₀ (p5_s0 h), ← mul_assoc, zpow_natCast]
  exact mul_mem o (pow_mem ((W.valuation_le_one_iff _).1 h.2.2.1.le) _)
theorem l3_mono (le : D ≤ D') (m : a ∈ l3L D) : a ∈ l3L D' := ⟨m.1, fun W s h => l3_up h (le _) (m.2 W s h)⟩
theorem l3_mul (m : a ∈ l3L D) (n : b ∈ l3L D') : a * b ∈ l3L (D + D') := ⟨mul_mem m.1 n.1, fun W s h => by
  rw [Finsupp.add_apply, zpow_add₀ (p5_s0 h), mul_mul_mul_comm]; exact mul_mem (m.2 W s h) (n.2 W s h)⟩
theorem l3_one (le : 0 ≤ D) : 1 ∈ l3L D := l3_mono le ⟨one_mem _, fun W s h => by simp⟩
theorem l3_pow (m : a ∈ l3L D) (n : ℕ) : a ^ n ∈ l3L (n • D) := by
  induction n with
  | zero => simpa using l3_one le_rfl
  | succ n i => rw [pow_succ, succ_nsmul]; exact l3_mul i m
theorem l3_pol (m : a ∈ l3L D) (le : 0 ≤ D) {n : ℕ} {u : Polynomial X.k} (h : u.natDegree ≤ n) : u.aeval a ∈ l3L (n • D) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i o => Submodule.smul_mem _ _ (l3_mono (nsmul_le_nsmul_left le (by simp at o; omega)) (l3_pow m i))
theorem mem_levelSections_of_simple_poles (k : a ∈ levelIntermediateField X V) (le : 0 ≤ D) (h : ∀ W s, X.IsParameterAtPlace W s → a * s ∈ W) (o : ∀ W (w : IsPlaceTrivialOnConstants X.k W), D (l3c V w) = 0 → a ∈ W) : a ∈ l3L D := ⟨k, fun W s g => by
  rcases (le (l3c V g.1)).eq_or_lt with e | e
  · rw [← e]; simpa using o W g.1 e.symm
  · exact l3_up g (m := 1) e (by simpa using h W s g)⟩
theorem zeros_at_level_places (m : a ∈ l3L D) (T : Finset (levelPlaces₂ X V)) (h : ∀ q ∈ T, 0 ≤ D q ∧ ∃ W w, l3c V (W := W) w = q ∧ W.valuation a < 1) : a ∈ l3L (D - ∑ q ∈ T, single q 1) := ⟨m.1, fun W s g => by
  classical
  have e : (∑ q ∈ T, single q (1 : ℤ)) (l3c V g.1) = if l3c V g.1 ∈ T then 1 else 0 := by simp [Finsupp.finsetSum_apply, single_apply]
  rw [Finsupp.sub_apply, e]
  split_ifs with o
  · obtain ⟨le, W', w, e, z⟩ := h _ o
    refine l3_up g (m := -1) (by omega) ((W.valuation_le_one_iff _).1 ?_)
    rw [zpow_neg_one, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ (g.2.2.2 _ (((l3_tr e).1 a m.1).2 z)) zero_le
  · rw [sub_zero]; exact m.2 W s g⟩
theorem finrank_levelSections_eq_degree (pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s) (rr : ∀ n (S : Fin n → _) d, PlacesInDistinctOrbits X V S → 0 < ∑ i, d i → finrank X.k (DivisorSectionSpace X V S d) = ∑ i, d i) (h : 0 < D.degree) :
    finrank X.k (l3L D) = D.degree := by
  let e := D.support.equivFin.symm
  let S := fun i => (e i).1.out.1
  have c : ∀ i, l3c V (e i).1.out.2 = e i := fun i => Quotient.out_eq _
  have g : ∑ i, D (e i) = D.degree := by rw [degree_apply, ← D.support.sum_coe_sort]; exact e.sum_comp fun q => D q
  have : DivisorSectionSpace X V S (fun i => D (e i)) = l3L D := by
    rw [← (l3L D).span_eq]
    refine congrArg (Submodule.span X.k) (Set.ext fun a => ⟨fun ⟨k, x, y⟩ => ⟨l3_K.2 k, fun W s h => ?_⟩, fun ⟨k, x⟩ => ⟨l3_K.1 k, fun i s h => ?_, fun W w => ?_⟩⟩)
    · by_cases o : l3c V h.1 ∈ D.support
      · obtain ⟨i, q⟩ := e.surjective ⟨_, o⟩
        have q' : (e i).1 = l3c V h.1 := congrArg Subtype.val q
        have q := (c i).trans q'
        have : a * s ^ D (l3c V h.1) ∈ S i := q' ▸ x i s ((l3_tr q.symm).2 s h)
        exact ((l3_tr q).1 _ (mul_mem (l3_K.2 k) (zpow_mem (mem_levelIntermediateField_of_extendsImage h) _))).1 this
      · rw [Finsupp.notMem_support_iff.1 o]
        simpa using y W ⟨h.1, fun i γ m q => o (((c i).symm.trans (l3_eq.2 ⟨γ, m, q⟩)) ▸ (e i).2)⟩
    · have := x _ s h
      rwa [c] at this
    · obtain ⟨s, h⟩ := pa W w.1
      have := x W s h
      rw [(Finsupp.notMem_support_iff (f := D) (a := l3c V h.1)).1 fun o => ?_] at this
      · simpa using this
      obtain ⟨i, q⟩ := e.surjective ⟨_, o⟩
      obtain ⟨γ, m, q⟩ := l3_eq.1 ((c i).trans (congrArg Subtype.val q))
      exact w.2 i γ m q
  rw [← this, ← g]
  exact rr _ S _ (fun i => ⟨(e i).1.out.2, fun j γ m q => e.injective (Subtype.ext ((c i).symm.trans ((l3_eq.2 ⟨γ, m, q⟩).trans (c j))))⟩) (g ▸ h)
theorem l3_neg (rr : ∀ D : levelPlaces₂ X V →₀ ℤ, 0 < D.degree → finrank X.k (l3L D) = D.degree) (q : levelPlaces₂ X V) (h : D.degree < 0) (m : a ∈ l3L D) : a = 0 := by
  by_contra n
  have x := rr (single q (1 - D.degree)) (by rw [degree_single]; omega)
  have y := rr (D + single q (1 - D.degree)) (by rw [map_add, degree_single]; omega)
  rw [map_add, degree_single] at y
  rw [degree_single] at x
  have : Module.Finite X.k (l3L (D + single q (1 - D.degree))) := Module.finite_of_finrank_pos (by omega)
  have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft X.k a).restrict (p := l3L (single q (1 - D.degree))) fun _ o => l3_mul m o)
    fun _ _ e => Subtype.ext (mul_left_cancel₀ n (congrArg Subtype.val e))
  omega
theorem l3_in (w : IsPlaceTrivialOnConstants X.k W) (m : a ∈ W) {n} {S : Fin n → _} {d} (ds : PlacesInDistinctOrbits X V S) (dv : HasDivisor₂ X V S d a) : ∃ D, 0 ≤ D ∧ D (l3c V w) = 0 ∧ a ∈ l3L D := by
  classical
  let D : levelPlaces₂ X V →₀ ℤ := ∑ i, single (l3c V (ds i).1) |d i|
  have le : ∀ i, (0 : levelPlaces₂ X V →₀ ℤ) ≤ single (l3c V (ds i).1) |d i| := fun i => single_nonneg.2 (abs_nonneg _)
  have l0 : 0 ≤ D := Finset.sum_nonneg fun i _ => le i
  have k := l3_K.2 dv.1
  refine ⟨D.erase (l3c V w), fun q => by rw [erase_apply]; split_ifs; exacts [le_rfl, l0 q], erase_same, k, fun U s h => ?_⟩
  rw [erase_apply]
  split_ifs with e
  · simpa using ((l3_tr e.symm).1 a k).1 m
  by_cases o : ∃ i, l3c V (ds i).1 = l3c V h.1
  · obtain ⟨i, o⟩ := o
    have g := (l3_tr o.symm).2 s h
    refine l3_up h (m := -d i) ((neg_le_abs _).trans ?_) (((l3_tr o).1 _ (mul_mem k (zpow_mem (mem_levelIntermediateField_of_extendsImage h) _))).1 (((S i).valuation_le_one_iff _).1 ?_))
    · exact (by rw [o, single_eq_same] : _ = single (l3c V (ds i).1) |d i| (l3c V h.1)).trans_le (Finset.single_le_sum (fun i _ => le i) (Finset.mem_univ i) _)
    · rw [map_mul, dv.2.1 i s g, map_zpow₀, ← zpow_add₀ (by simpa using p5_s0 h)]; simp
  · exact l3_up h (l0 _) (by simpa using (U.valuation_le_one_iff _).1 (dv.2.2 U ⟨h.1, fun i γ m q => o ⟨i, l3_eq.2 ⟨γ, m, q⟩⟩⟩).le)
end ProPGrothendieck.CurveTowers.A.H
