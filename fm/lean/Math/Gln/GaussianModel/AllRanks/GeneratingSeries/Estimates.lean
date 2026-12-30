import Gln.GaussianModel.AllRanks.GeneratingSeries.PolynomialBounds

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset Matrix 𝔸
open Zero (HasSharp Mat value pullTest)
open scoped SchwartzMap FourierTransform

variable {n k M M' : ℕ} [HasField n] {P ι κ E : Type} [NormedAddCommGroup E] {R T : ι → ℝ} {s : Bool} {F : ℝ}

theorem Rapid.of_families [Finite κ] {f : ι → E} (b : Bounded R f) (p : κ → ι → Prop) (c : ∀ i, ∃ a, p a i) (A : ℝ)
    (h : ∀ a (J : Type) (e : J → ι), (∀ j, p a (e j)) → (∀ j, A ≤ |T (e j)|) → (Bounded (fun j => T (e j)) fun j => R (e j)) →
      Negligible (fun j => T (e j)) fun j => f (e j)) : Rapid R T f :=
  .cover p c fun a => .by_cases (fun i => A ≤ |T i.1|) (.of_forall ((b.comp _).comp _) fun C =>
    h a {i : {i : {i // p a i} // A ≤ |T i.1|} // big (R i) ≤ big (T i) ^ C} (·.1.1.1) (·.1.1.2) (·.1.2) ⟨C, fun i => (abs_le_big _).trans i.2⟩)
    (.of_weight_le ((b.comp _).comp _) (max 2 A) fun i => max_le_max le_rfl (not_le.1 i.2).le)

theorem Rapid.sum_finset {A : ι → Type} {t : ∀ i, Finset (A i)} {f : ∀ i, A i → E} (b : Bounded R fun i => ((t i).card : ℝ))
    (r : Rapid (fun x : Σ i, t i => R x.1) (fun x => T x.1) fun x => f x.1 x.2) : Rapid R T fun i => ∑ a ∈ t i, f i a := by
  obtain ⟨⟨D, b⟩, C, r⟩ := And.intro b r
  refine ⟨D + C, fun K => (r K).elim fun M l => ⟨|M|, fun i => ?_⟩⟩
  have := big_pos (T i)
  have := big_pos (R i)
  grw [norm_sum_le, mul_sum, sum_le_card_nsmul _ _ (M * big (R i) ^ C) fun a m => l ⟨i, a, m⟩, nsmul_eq_mul, pow_add, ← b i, Real.norm_natCast, mul_left_comm]
  gcongr; exact le_abs_self M

theorem small_of_sharp {b : ι → Box n} {w : ι → Jet 2 (Mat n)} [NeZero n] (zero : ∀ i, ¬HasSharp (b i) → w i = 0)
    (neg : Negligible (fun x : Σ i, {g // .mk g 0 0 ∈ b i} => R x.1) fun x => w x.1 (of.symm x.2.1)) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, ∀ x ∈ b i, ‖w i (of.symm x.g)‖ ≤ ε i := by
  refine (neg.exists_uniform Sigma.fst).imp fun ε ⟨a, p, l⟩ => ⟨a, fun i x m => ?_⟩
  by_cases h : HasSharp (b i)
  · exact l ⟨i, _, sharp_mem h m⟩
  · simpa [zero i h] using (p i).le

variable (n k) in
def flat (F : ℝ) : Submodule ℂ 𝓢(Euc (Fin n × Fin k), ℂ) where
  carrier := {Φ | ∀ η : Euc (Fin n × Fin k), ¬SpansBy F ((twistIn n ℝ).1 * of fun i c => η (i, c)) → 𝓕 Φ η = 0}
  zero_mem' _ _ := by simp
  add_mem' a b η l := by simp [a η l, b η l]
  smul_mem' _ _ a η l := by simp [a η l]

theorem fst_twist_mul (X : Matrix (Fin n) (Fin k) 𝔸) : ((twist n).1 * X).map Prod.fst = (twistIn n ℝ).1 * X.map Prod.fst :=
  (Matrix.map_mul (f := RingHom.fst ℝ 𝔸f)).trans congr($(realGL_twist n).1 * _)

variable [NeZero M] [NeZero M']

theorem flat_slices {ℓ} {Ψ : Test (Fin n × Fin k) ℂ} (a : Admissible ℓ Ψ) (l : Ψ.level ∣ M) : ∃ F, ∀ y, Ψ.slice y ∈ flat n k F :=
  a.flat.imp fun _ h y η lt => Zero.fourier_slice_eq_zero l (fun y => by_contra fun z => lt <| by
    simpa only [fst_twist_mul] using! h _ ((Test.mat_transform Ψ (of fun i c => (η (i, c), y (i, c)))).symm.trans_ne z)) y

theorem flat_cellSum {Ψ : Test (Fin n × Fin k) ℂ} (h : ∀ y, Ψ.slice y ∈ flat n k F) (d : Datum n (.sym M)) (t) : Zero.cellSum d Ψ t ∈ flat n k F :=
  sum_mem fun _ _ => h _

theorem flat_pull {Ψ : Test (Fin n × Fin k) ℂ} (h : ∀ y, Ψ.slice y ∈ flat n k F) (d : Datum n (.sym M)) (X) (z : (Test.fieldFourierTransform (pullTest d Ψ)).mat X ≠ 0) :
    SpansBy F (X.map Prod.fst) := by
  by_contra lt
  rw [← Matrix.one_mul X, ← val_twistIn_mul_self, Matrix.mul_assoc, fst_twist_mul] at lt
  refine z ((Test.mat_fieldFourierTransform ..).trans <| norm_le_zero_iff.1 <|
    (Zero.norm_transform_le_of_slice (Zero.level_pullTest d Ψ) (C := 0) fun y => ?_).trans (mul_zero _).le)
  rcases Zero.slice_pullTest_cases d Ψ y with q | ⟨t, q⟩ <;> rw [q, norm_le_zero_iff]
  exacts [zero_mem (flat n k F) _ lt, flat_cellSum h d t _ lt]

variable [Setting n P] [NeZero n]

theorem rapid_flux_chartTestFunction {L : ι → ℕ} [∀ i, NeZero (L i)] {U : ∀ i, Chart n (.sym (L i))} (h : Chart.IsBounded R U) (j : ι → ℤ) {Ψ : ι → Test (Fin n × Fin (k + 1)) ℂ}
    (u : Uniformly Ψ) (f : ∀ i y, (Ψ i).slice y ∈ flat n _ F) :
    Rapid R (fun i => (U i).box.center.q'.trace) fun i => (weightedDivisorKind k P (j i)).T (U i) 0 (chartTestFunction (U i) (Ψ i)) := by
  have st : Steady R L fun i => chartTestFunction (U i) (Ψ i) := ⟨fun _ => level_chartTestFunction _ _,
    ((((bounded_of_sym h.size).pow 2).pow n).pow (k + 1)).imp fun C b l => (u l).imp fun A a i => (seminorm_pull_le _ _ l).trans
      ((mul_le_mul ((le_abs_self _).trans (b i)) (a i) (Test.seminorm_nonneg _ _) (big_pow_pos _ _).le).trans_eq (mul_comm _ _))⟩
  have o : Real.exp (2 * |0|) ≤ 3 / 2 := by norm_num
  simp only [flux_eq_tele_stepOf_cutOf _ (level_chartTestFunction _ _), telescopingClass]
  refine .sum fun c _ => decays_blur P (S := fun i => 2 * (U i).height) (A := 2 * (3 / 2) ^ (n + 1))
    (χ := fun a i => if a = c then stepOf (U i) (j i) 0 else cutOf (U i) (cutAt (j i) c a) 0) (fun a => ?_) st (fun i => flat_pull (f i) _) (fun a i => ?_) h.height
    (fun _ => le_rfl) fun i => ⟨c, 0, fun B z => left_ne_zero_of_mul (by rwa [ite_eq_left rfl] at z)⟩
  · split_ifs
    exacts [(exceptional_stepOf (a := fun _ => 0) h j (.const _)).basic, basic_cut (a := fun _ => 0) h _ (.const _)]
  · split_ifs
    exacts [falls_chart (NeZero.ne n) o fun _ => left_ne_zero_of_mul, falls_basicCut (NeZero.ne n) two_mul_le_reach o (adapted_clamp _ _).1 (adapted_clamp _ _).2]

variable (M') in
def Kind.rest (K : Kind P k) (U : Chart n (.sym M)) (w : Jet 2 (Mat n)) : Class P := K.S U w - ∑ U' ∈ U.sheets (.sym M'), K.S U' w

theorem Kind.W_eq (K : Kind P k) (U : Chart n (.sym M)) {Ψ} (l : Ψ.level ∣ M') :
    K.W M' U Ψ = ∑ U' ∈ U.sheets (.sym M'), K.T U' 0 (chartTestFunction U' Ψ) + K.rest M' U (Θ U.box Ψ) := by
  have (U') (m : U' ∈ U.sheets (.sym M')) : K.V U' (chartTestFunction U' Ψ) = K.T U' 0 (chartTestFunction U' Ψ) - K.S U' (Θ U.box Ψ) := by
    rw [V, lab, pull_chartTestFunction (Chart.mem_sheets.1 m).clean l, (Chart.mem_sheets.1 m).box, S]
  rw [W, sum_congr rfl this, sum_sub_distrib, rest, S]; abel

def chartToAdeleGL {N : Window} (U : Chart n N) : GL (Fin n) 𝔸 := leftGL (Classical.epsilon (IsLift U))

theorem isLift_sheet {U : Chart n (.sym M)} {U'} (m : U' ∈ U.sheets (.sym M')) : IsLift U' (Classical.epsilon (IsLift U')) :=
  Classical.epsilon_spec (exists_isLift (Chart.mem_sheets.1 m).clean)

theorem Kind.W_prod (K : Kind P k) (U : Chart n (.sym M)) {φ : Fin (k + 1) → Test (Fin n) ℝ} (l : ∀ a, (φ a).level ∣ M') :
    K.W M' U (prodTest φ) = ∑ U' ∈ U.sheets (.sym M'), K.poly U' 0 (fun a => chartToAdeleGL U' • φ a) + K.rest M' U (Θ U.box (prodTest φ)) := by
  rw [K.W_eq U (level_prodTest l)]
  exact congrArg (· + _) (sum_congr rfl fun U' m => by rw [chartTestFunction_prod (isLift_sheet m) l, K.T_prod U' fun a => level_act _ (l a)]; rfl)

theorem Uniformly.act {φ : ι → Test (Fin n) ℝ} (u : Uniformly φ) (l : ι → GL (Fin n) Zhat) : Uniformly fun i => leftGL (l i) • φ i :=
  fun r => (u r).imp fun _ a i => (seminorm_act _ _ r).trans (a i)

def depth (s : Bool) (b : Box n) (M : ℕ) (m : Fin n × Fin k → ℤ) : ℝ := max 0 (least (weightOf s b) M m - (1 + b.center.q'.trace))

variable {K : ι → Kind P k} {U : ι → Chart n (.sym M)} {L : ι → ℕ} [∀ i, NeZero (L i)] (f : Fine K) (h : Chart.IsBounded R U) (hL : Bounded R fun i => (L i : ℝ))
include hL

theorem card_sheets (U : ι → Chart n (.sym M)) : Bounded R fun i => (((U i).sheets (.sym (L i))).card : ℝ) :=
  ((bounded_sym hL).pow (n * n)).of_nonneg (fun _ => Nat.cast_nonneg _) fun i => mod_cast (U i).card_sheets _

include h

theorem bounded_sheets : Chart.IsBounded (fun x : Σ i, (U i).sheets (.sym (L i)) => R x.1) (N := fun x => .sym (L x.1)) fun x => x.2.1 :=
  (h.reindex Sigma.fst .self).sheet ((bounded_sym hL).comp _) fun x => Chart.mem_sheets.1 x.2.2

theorem bounded_Θ {Ψ : ι → Test (Fin n × Fin k) ℂ} (lev : ∀ i, (Ψ i).level ∣ L i) (u : Uniformly Ψ) : Bounded R fun i => Θ (U i).box (Ψ i) :=
  let ⟨K, A, _, a⟩ := norm_Θ_le n k
  let ⟨C, c⟩ := u (K + 2)
  ((((Bounded.const A).mul (hL.pow K)).mul (h.height.pow (K + 2))).mul ((Bounded.const C).of_nonneg (fun _ => Test.seminorm_nonneg _ _) c)).of_le
    fun i => a _ (NeZero.ne _) (lev i)

include f

namespace Fine

theorem bounded_rest {w : ι → Jet 2 (Mat n)} (b : Bounded R w) : Bounded R fun i => (K i).rest (L i) (U i) (w i) :=
  (f.bounded_S h b).sub (.sum_finset (card_sheets hL U) ((f.comp Sigma.fst).bounded_S (bounded_sheets h hL) (b.comp _)))

variable {φ : ι → Fin (k + 1) → Test (Fin n) ℝ}

theorem bounded_W (lev : ∀ i a, (φ i a).level ∣ L i) (u : ∀ a, Uniformly (φ · a)) : Bounded R fun i => (K i).W (L i) (U i) (prodTest (φ i)) := by
  simp only [Kind.W_prod _ _ (lev _)]
  exact (Bounded.sum_finset (card_sheets hL U) ((f.comp Sigma.fst).bounded_poly (bounded_sheets h hL) (fun x a => level_act _ (lev x.1 a))
    fun a => ((u a).comp Sigma.fst).act _)).add (f.bounded_rest h hL (bounded_Θ h hL (fun i => level_prodTest (lev i)) (.prodTest u)))

variable (three : ∀ i, 3 ≤ (Window.sym (L i)).size)
include three

theorem negligible_W (lev : ∀ i a, (φ i a).level ∣ L i) (u : ∀ a, Uniformly (φ · a)) (hT : Bounded T R) (two : ∀ i, 2 ≤ T i) {a}
    (far : ∀ i (V : Chart n (.sym (L i))) l, IsLift V l → V.box = (U i).box → Far V (8 * T i) (leftGL l • φ i a) s) :
    Negligible R fun i => (K i).W (L i) (U i) (prodTest (φ i)) := by
  have b := bounded_Θ h hL (fun i => level_prodTest (lev i)) (.prodTest u)
  have one (i) : Far (plain (U i).box (three i)) (8 * T i) (φ i a) s := by simpa using far i _ 1 (isLift_plain _ (three i)) rfl
  obtain ⟨ε, neg, le⟩ := small_of_sharp (R := R) (w := fun i => Θ (U i).box (prodTest (φ i))) (fun _ z => Θ_blurred z _) <| by
    let e (x : Σ i, {g // .mk g 0 0 ∈ (U i).box}) := x.1
    refine ((near_latSum (hL.comp e) (h.height.comp e) (·.2.2) (fun x => level_fnOf (lev x.1 a) s) (((u a).comp e).fnOf (hL.comp e) (lev ·.1 a) s) (hT.comp e) (two ·.1)
      fun x => (one x.1).near.1).mul_bounded (Bounded.prod (s := univ.erase a) fun a _ =>
        bounded_latSum (hL.comp e) (h.height.comp e) (·.2.2) (lev ·.1 a) ((u a).comp e).bounded)).ofReal.congr fun x => ?_
    rw [Θ_eq_latSum x.2.2, ← Complex.ofReal_prod, ← mul_prod_erase univ _ (mem_univ a), show fnOf s (φ x.1 a) 0 = 0 from congr($((one x.1).near.2) 0), mul_zero, sub_zero]
    cases s
    exacts [rfl, by rw [← latSum_mirror_mirror (det_ne_zero x.2.2) (φ x.1 a)]; rfl]
  simp only [Kind.W_prod _ _ (lev _)]
  exact (Negligible.sum_finset (card_sheets hL U) ((f.comp Sigma.fst).negligible_poly (bounded_sheets h hL) (fun x a => level_act _ (lev x.1 a))
    (fun a => ((u a).comp Sigma.fst).act _) (fun x => (Chart.mem_sheets.1 x.2.2).clean) (hT.comp _) (two ·.1)
    fun x => far x.1 _ _ (isLift_sheet x.2.2) (Chart.mem_sheets.1 x.2.2).box)).add ((f.negligible_S h b ⟨ε, neg, le⟩).sub (.sum_finset (card_sheets hL U)
      ((f.comp Sigma.fst).negligible_S (bounded_sheets h hL) (b.comp _) ⟨_, neg.comp _, fun x => (Chart.mem_sheets.1 x.2.2).box ▸ le x.1⟩)))

variable (s : ι → Bool) (m : ι → Fin n × Fin (k + 1) → ℤ)

theorem rapid_prod (e : Fin (k + 1) → Bool) (u : ∀ a, Uniformly (φ · a)) : Rapid R (fun i => depth (s i) (U i).box (L i) (m i))
    fun i => (K i).W (L i) (U i) (prodTest fun c => columnRealImagPart (L i) (s i) (fun r => m i (r, c)) (e c) (φ i c)) := by
  have v (c) : Uniformly fun i => columnRealImagPart (L i) (s i) (fun r => m i (r, c)) (e c) (φ i c) := fun l => (u c l).imp fun _ a i => (seminorm_columnRealImagPart ..).trans (a i)
  refine .of_families (f.bounded_W h hL (fun _ _ => level_columnRealImagPart ..) v) (fun (a : Bool × Fin (k + 1)) i => s i = a.1 ∧ ∀ c, depth (s i) (U i).box (L i) (m i) ≤
    (k + 1 : ℕ) * quad (formOf (s i) (U i).box) ((L i : ℝ)⁻¹ • Converse.zr (fun r => m i (r, a.2)) + (L i : ℝ) • Converse.zr c))
    (fun i => (exists_column (L i) (s i) (U i).box (m i)).elim fun a l => ⟨(s i, a), rfl, fun c =>
      max_le (mul_nonneg (Nat.cast_nonneg _) (quad_nonneg (formOf_nonneg _ _) _)) (l c)⟩) (2 * (8 * (k + 1 : ℕ))) fun a J g p large b => ?_
  have t : Bounded (fun j => depth (s (g j)) (U (g j)).box (L (g j)) (m (g j)) / (8 * (k + 1 : ℕ))) _ :=
    (Bounded.self.mul (.const (8 * (k + 1 : ℕ) : ℝ))).congr fun _ => div_mul_cancel₀ _ (by positivity)
  refine (f.comp g).negligible_W (h.reindex g b) ((hL.comp g).trans b) (fun _ => three _) (fun _ _ => level_columnRealImagPart ..) (fun c => (v c).comp g) t
    (fun j => (le_div_iff₀ (by positivity)).2 ((large j).trans (abs_of_nonneg (le_max_left _ _)).le)) (a := a.2) (s := a.1) fun j V l lift box => ?_
  have pos : 0 < depth (s (g j)) (U (g j)).box (L (g j)) (m (g j)) := lt_of_lt_of_le (by positivity) ((large j).trans (abs_of_nonneg (le_max_left _ _)).le)
  rw [← (p j).1, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  exact far_smul_columnRealImagPart lift (by positivity) (fun c => (div_le_iff₀' (by positivity)).2 (box ▸ (p j).2 c)) _ _

end Fine

omit hL h f in
theorem Kind.hasSum_prodTest_columnRealImagPart (K : Kind P k) (U : Chart n (.sym M)) {Φ} (E : Expansion 1 (Test.cell Φ 0 1)) (s m) : HasSum (fun j => E.coeff j •
    ∑ e : Fin (k + 1) → Bool, (∏ c, bif e c then Complex.I else 1) • K.W M' U (prodTest fun c => columnRealImagPart M' s (fun r => m (r, c)) (e c) (E.fn j c)))
    (K.W M' U (tens Φ (probe s M' m))) :=
  ((K.lin_W U).hasSum (fun _ => level_tens_probe_dvd _ s m) (E.probe s m)).congr_fun fun j => by
    rw [tens_prodTest, ← (K.linear_W U).mk'_apply, map_sum]
    simp only [map_smul, IsLinearMap.mk'_apply]

variable (three : ∀ i, 3 ≤ (Window.sym (L i)).size) (s : ι → Bool) (m : ι → Fin n × Fin (k + 1) → ℤ) {Φ : 𝓢(Euc (Fin n × Fin (k + 1)), ℂ)}
include three

theorem Fine.rapid_depth (Φ) : Rapid R (fun i => depth (s i) (U i).box (L i) (m i)) fun i => (K i).W (L i) (U i) (tens Φ (probe (s i) (L i) (m i))) := by
  obtain ⟨E⟩ := nonempty_expansion (N := 1) (Test.level_cell_one Φ).dvd
  refine Rapid.hasSum (.sum fun e _ => ?_) E.counted E.negligible fun i => (K i).hasSum_prodTest_columnRealImagPart (U i) E (s i) (m i)
  let g (x : E.Index × ι) := x.2
  exact ((f.comp g).rapid_prod (h.reindex g .self) (hL.comp g) (fun _ => three _) (s ·.2) (m ·.2) e (φ := fun x => E.fn x.1)
    fun a => (E.uniformly a).comp _).of_le_mul (.const (‖∏ c, bif e c then Complex.I else 1‖ ^ (root P : ℝ)⁻¹)) fun x => by
      rw [norm_smul_class, mul_comm]; gcongr; exact le_abs_self _

theorem Fine.rapid_least (blur : (∃ A, ∀ i, (U i).box.center.q'.trace ≤ A) ∨ Φ ∈ flat n _ F ∧ ∃ j : ι → ℤ, K = fun i => weightedDivisorKind k P (j i)) :
    Rapid R (fun i => least (weightOf (s i) (U i).box) (L i) (m i)) fun i => (K i).W (L i) (U i) (tens Φ (probe (s i) (L i) (m i))) := by
  have r := f.rapid_depth h hL three s m Φ
  have le {A} (b : Box n) (l : b.center.q'.trace ≤ A) : big b.center.q'.trace ≤ max 2 A := max_le_max le_rfl ((abs_of_nonneg (blur_nonneg b)).trans_le l)
  refine (r.add_weight ((Rapid.of_weight_le (w := fun _ => 1) r.bounded _ fun _ => le_rfl).add_weight (w' := fun i => (U i).box.center.q'.trace) ?_)).trans .self
    (Bounded.self.of_nonneg (fun i => zero_le_one.trans ((weight_weightOf _ _).one_le_least _ _)) fun i => sub_le_iff_le_add.1 (le_max_right _ _))
  rcases blur with ⟨A, l⟩ | ⟨fl, j, e⟩
  · exact .of_weight_le r.bounded _ fun i => le _ (l i)
  have u : Uniformly fun i => tens Φ (probe (s i) (L i) (m i)) := fun l => ⟨_, fun _ => seminorm_tens_probe_le Φ _ _ l⟩
  simp only [Kind.W_eq _ _ (level_tens_probe_dvd Φ _ _)]
  refine .add (.sum_finset (card_sheets hL U) ?_) (.by_cases (fun i => HasSharp (U i).box)
    (.of_weight_le ((f.bounded_rest h hL (bounded_Θ h hL (fun _ => level_tens_probe_dvd ..) u)).comp _) _ fun i => le (A := n) _ ?_) (Rapid.zero.congr fun i => ?_))
  · subst e
    dsimp only
    refine (rapid_flux_chartTestFunction (P := P) (F := F) (bounded_sheets h hL) (j ·.1) (Ψ := fun x => tens Φ (probe (s x.1) (L x.1) (m x.1))) (fun l => (u l).imp fun _ a x => a x.1)
      fun x y => ?_).trans .self (Bounded.self.congr fun x => by rw [(Chart.mem_sheets.1 x.2.2).box])
    convert Submodule.smul_mem _ (probe (s x.1) (L x.1) (m x.1) y) fl
    ext; simp [coe_tens_probe]
  · obtain ⟨y, mem, -, z⟩ := i.2
    refine (sum_le_card_nsmul _ _ 1 fun a _ => (le_abs_self _).trans ?_).trans (by simp)
    simpa [z] using (Coord.abs_q'_le _ a a).trans (mem.2.trans ((radius_le (U i).box.one_le).trans (inv_le_one_of_one_le₀ (U i).box.one_le)))
  · simp [Θ_blurred i.2, Kind.rest, Kind.S, value, Pi.mul_def]

end Grand.Series
