import Gln.GaussianModel.Arakelov.Digits.SubbundleCounts
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {σ : Type} [Fintype σ]

def IsPoly (D N : ℕ) (f : ℕ → ℝ) : Prop := ∃ P : Polynomial ℝ, P.degree < D ∧ ∀ t ≤ N, f t = P.eval (t : ℝ)

theorem isPoly {N} {f : ℕ → ℝ} (h : ∀ t, t + card σ ≤ N → ∑ T : Finset σ, (-1) ^ #T * f (t + #T) = 0) : IsPoly (card σ) N f := by
  classical
  obtain ⟨P, deg, eq⟩ : ∃ P : Polynomial ℝ, P.degree < card σ ∧ ∀ t ∈ range (card σ), P.eval (t : ℝ) = f t :=
    ⟨Lagrange.interpolate (range (card σ)) (Nat.cast : ℕ → ℝ) f, by simpa only [card_range] using Lagrange.degree_interpolate_lt (s := range (card σ)) f Nat.cast_injective.injOn,
      fun t m => Lagrange.eval_interpolate_at_node (v := Nat.cast) (i := t) f Nat.cast_injective.injOn m⟩
  refine ⟨P, deg, fun t => Nat.strong_induction_on t fun t ih l => ?_⟩
  obtain lt | le := lt_or_ge t (card σ)
  · exact (eq t (mem_range.2 lt)).symm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' le
  have zero : ∑ T : Finset σ, (-1) ^ #T * P.eval (t + #T : ℝ) = 0 := by
    obtain rfl | ne := eq_or_ne P 0
    · simp
    have := congrArg ((-1 : ℝ) ^ card σ * ·) (congrFun (P.fwdDiff_iter_eq_zero_of_degree_lt ((P.natDegree_lt_iff_degree_lt ne).2 deg)) t)
    beta_reduce at this
    rw [fwdDiff_iter_eq_sum_shift, mul_sum, Pi.zero_apply, mul_zero] at this
    rw [← powerset_univ, sum_powerset_apply_card fun j => (-1) ^ j * P.eval (t + j : ℝ), ← this]
    exact sum_congr rfl fun j m => by rw [← pow_sub_mul_pow _ (mem_range_succ_iff.1 m)]; obtain e | e := neg_one_pow_eq_or ℝ (card σ - j) <;> simp [e] <;> ring
  have := congr($(h t l) - $zero)
  rw [← sum_sub_distrib, sum_eq_single univ (fun T _ ne => by have := (card_lt_iff_ne_univ T).2 ne; simp [ih (t + #T) (by omega) (by omega)]) (by simp)] at this
  simpa [sub_eq_zero] using this

theorem eval_eq_sum {D : ℕ} {P : Polynomial ℝ} (h : P.degree < D) (x) : P.eval x = ∑ j ∈ range D, P.eval (j : ℝ) * (Lagrange.basis (range D) (↑) j).eval x := by
  conv_lhs => rw [Lagrange.eq_interpolate (f := P) (s := range D) Nat.cast_injective.injOn (by simpa)]
  simp [Polynomial.eval_finsetSum]

theorem exists_slow (D) : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ q f M, IsPoly D (D * (q + 1) + 1) f → (∀ t ≤ D * (q + 1) + 1, |f t| ≤ M) → |f 1 - f 0| ≤ M * ε q := by
  let L (j) : Polynomial ℝ := Lagrange.basis (range D) (↑) j
  refine ⟨fun q => ∑ j ∈ range D, |(L j).eval (1 / (q + 1 : ℝ)) - (L j).eval 0|,
    by simpa using tendsto_finsetSum (range D) fun j _ => ((((L j).continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).sub_const ((L j).eval 0)).abs,
    fun q f M ⟨P, deg, eq⟩ le => ?_⟩
  have key := eval_eq_sum (D := D) (P := P.comp (.C (q + 1 : ℝ) * .X)) (by rwa [Polynomial.degree_comp, Polynomial.degree_C_mul_X (by positivity), mul_one]; rw [Polynomial.degree_C_mul_X (by positivity)]; simp)
  have := congr($(key (1 / (q + 1))) - $(key 0))
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one_div_cancel (q.cast_add_one_ne_zero (R := ℝ)), mul_zero] at this
  rw [eq 1 (by simp), eq 0 (by simp), Nat.cast_one, Nat.cast_zero, this, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j m => ?_)
  have l : (q + 1) * j ≤ D * (q + 1) + 1 := by nlinarith [mem_range.1 m]
  rw [← mul_sub, abs_mul]; gcongr; simpa [eq _ l] using le _ l

variable [LinearOrder σ]

theorem sum_signs {M : Type} [AddCommGroup M] (B : σ → σ → Finset σ → M) (symm : ∀ j l T, B j l T = B l j T) (T : Finset σ) :
    ∑ j ∈ T, Koszul.sign j T • ∑ l ∈ T.erase j, Koszul.sign l (T.erase j) • B j l ((T.erase j).erase l) = 0 := by
  simp only [smul_sum, sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun ⟨j, l⟩ m => ?_) (by simp +contextual [Sigma.forall]) (by simp +contextual [eq_comm]) (by simp)
  obtain ⟨a, ne, b⟩ : j ∈ T ∧ l ≠ j ∧ l ∈ T := by simpa using m
  simp only [Koszul.sign_erase _ a, Koszul.sign_erase _ b, symm l, erase_right_comm (a := l)]
  obtain h | h := ne.lt_or_gt <;> simp only [h, h.not_gt, ite_true, ite_false] <;> module

namespace Setup
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {n : I → ℕ+} {b : X.G}

theorem cube_cube {U V W : Type} [Fintype U] [Fintype V] {m : σ → Matrix U V X.A} {m' : σ → Matrix V W X.A} (comm : ∀ j l, m j * m' l = m l * m' j) (α v) :
    S.𝒜.lin α (cube m') (S.𝒜.lin α (cube m) v) = 0 := funext fun p => congrFun (a := p.2) <| (lin_cube m' α (S.𝒜.lin α (cube m) v) p.1).trans <| by
  simp only [lin_cube m α v, map_sum, map_zsmul, ← Atlas.lin_mul]
  exact sum_signs (fun j l T => S.𝒜.lin α (m l * m' j) (v ⟨T, ·⟩)) (fun _ _ _ => by rw [comm]) _

variable {V : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {a w : I → X.G}

theorem count_edges {K : Finset σ → ∀ i, S.𝒜.Sub (V i)} {m : σ → ∀ i, Matrix (V i) (V i) X.A} (hK : ∀ T, IsBundle n (K T)) (ha : ∀ q : ℕ, Twist n b fun i => a i + q • w i)
    (maps : ∀ j, Maps X n w (m j)) (comm : ∀ i j l, m j i * m l i = m l i * m j i) (mem : ∀ i T, ∀ j ∉ T, K T i ≤ S.𝒜.comap (m j i) (K (insert j T) i))
    (edge : ∀ α, ∃ (j : σ) (s : Finset σ → ∀ i, Module.End (S.R α) (V i → S.R α)), ∀ T, Tidy (n ·) (s T ·) ∧ (j ∉ T → ∀ i,
      (∀ v ∈ K T i α, s T i (S.𝒜.lin α (m j i) v) = v) ∧ ∀ v ∈ K (insert j T) i α, s T i v ∈ K T i α ∧ S.𝒜.lin α (m j i) (s T i v) = v)) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)], ∑ T, (-1) ^ #T * ν.at r p (K T) (fun i => a i + #T • w i) = 0 := by
  choose j s tidy inv using edge
  have mem' (i) (T : Finset σ) (j) (z : j ∈ T) : K (T.erase j) i ≤ S.𝒜.comap (m j i) (K T i) := by simpa only [insert_erase z] using mem i (T.erase j) j (by simp)
  have zero (i α) (v : _ → _) (h : ∀ T, (v ⟨T, ·⟩) ∈ K T i α) (z : S.𝒜.lin α (cube (m · i)) v = 0) (top : ∀ T, j α ∈ T → (v ⟨T, ·⟩) = 0) : v = 0 :=
    funext fun ⟨T, p⟩ => congrFun (a := p) <| show (v ⟨T, ·⟩) = 0 from (em (j α ∈ T)).elim (top T) fun out => by
      have := lin_cube (m · i) α v (insert (j α) T)
      rw [z, sum_insert out, sum_eq_zero fun l h => by rw [top _ (by simpa using (ne_of_mem_of_not_mem h out).symm)]; simp, add_zero, erase_insert out] at this
      rw [← (inv α T out i).1 _ (h T), (IsUnit.of_mul_eq_one _ (Koszul.sign_mul_self ..)).smul_eq_zero.1 this.symm, map_zero]
  refine (count_cube (V := fun _ => V) (K := fun _ => K) (m := fun _ => m) (fun _ => hK) ha (fun _ j => (maps j).cast) (fun _ => mem') (fun _ i => cube_cube (comm i))
    (fun i α v h z => zero i α v (mem_total.1 h · |>.1) z fun T m => funext ((mem_total.1 h T).2 (by simpa using ne_empty_of_mem m)))
    fun q α J φ v hv h => ?_).mono fun ν h r p path s => h r p path fun _ => s
  have h' (i) := mem_total.1 (h i).1
  obtain ⟨y, eq⟩ : ∃ y : ∀ i, _ × V (φ i) → S.R α, ∀ i T, (y i ⟨T, ·⟩) = (if j α ∈ T then 0 else Koszul.sign (j α) T) • s α T _ (v i ⟨insert (j α) T, ·⟩) :=
    ⟨fun i p => (if j α ∈ p.1 then 0 else Koszul.sign (j α) p.1) • s α p.1 _ (v i ⟨insert (j α) p.1, ·⟩) p.2, fun _ _ => rfl⟩
  have hy (i T) : (y i ⟨T, ·⟩) ∈ K T _ α := by rw [eq]; split; exacts [by simp, zsmul_mem ((inv α T ‹_› _).2 _ (h' i _).1).1 _]
  refine ⟨y, .of fun ψ p => Digits.cases (f := fun T i => y (ψ i) (T, (p i).2))
    (fun T => ((Digits.const (if j α ∈ T then 0 else Koszul.sign (j α) T)).smul ((tidy α T).entry (φ <| ψ ·) (fun i => (v (ψ i) ⟨insert (j α) T, ·⟩)) (p · |>.2)
      (.of fun _ _ => hv.seq ..))).congr fun i => (congrFun (eq (ψ i) T) (p i).2).symm) (p · |>.1),
    fun i => ⟨mem_total.2 fun T => ⟨hy i T, fun ne => congrFun (show (y i ⟨T, ·⟩) = 0 from ?_)⟩, sub_eq_zero.1 (zero _ α _ (fun T => sub_mem ?_ (h' i T).1) ?_ fun T z => ?_)⟩⟩
  · rw [eq]; split
    · simp
    · rw [show (v i ⟨insert (j α) T, ·⟩) = 0 from funext ((h' i _).2 (by simpa [*] using ne))]; simp
  · exact (congrArg (· ∈ K T _ α) (lin_cube (m · (φ i)) α (y i) T)).mpr <| sum_mem fun l z => zsmul_mem (Submodule.mem_comap.1 (mem' _ T l z α (hy ..))) _
  · rw [map_sub, cube_cube (comm _), show S.𝒜.lin α _ (v i) = 0 from (h i).2, sub_zero]
  · refine sub_eq_zero.2 ((lin_cube (m · (φ i)) α (y i) T).trans ((sum_eq_single_of_mem _ z fun l _ ne => by simp [eq, z, ne.symm]).trans ?_))
    rw [eq, map_zsmul, ((inv α _ (by simp) _).2 _ (h' i _).1).2, insert_erase z, smul_smul]
    simp [Koszul.sign_erase _ z, Koszul.sign_mul_self]

theorem count_twist {K : ∀ i, S.𝒜.Sub (V i)} (hK : IsBundle n K) (ha : Twist n b a) (hw : ShortDeg (n ·) w) (pos : ∀ i, 0 ≤ e.degree (w i)) :
    ∀ᶠ ν in S.counts b, ∀ r p, Path ν.l n p → ∀ [Small ν.l r (V <| p ·)], ∑ T : Finset S.𝒜.ι, (-1) ^ #T * ν.at r p K (fun i => a i + #T • w i) = 0 := by
  have (i : I) := Classical.decEq (V i)
  choose f hf unit deg using fun α => S.exists_unit α hw pos
  have eq (α β i) (v : V i → _) : S.𝒜.lin α (f β i • 1) v = S.π α (f β i) • v := by simp [Chart.smul, vecMul_smul]
  refine count_edges (fun _ => hK) (fun q => ⟨ha.1.add (hw.map (nsmulAddMonoidHom q)), fun i => (ha.2 i).trans ?_⟩) (fun α => .scalar (hf α) (deg α)) (fun i _ _ => by simp [smul_smul, mul_comm])
    (fun i _ β _ α v m => ?_) fun α => ?_
  · rw [map_add, map_nsmul]; exact le_add_of_nonneg_right (nsmul_nonneg (pos i) _)
  · rw [Submodule.mem_comap, eq]; exact Submodule.smul_mem _ _ m
  obtain ⟨v, hv, inv⟩ := (unit α).inv
  exact ⟨α, fun _ i => v i • .id, fun _ => ⟨Tidy.id.smul hv, fun _ i => by simp only [eq]; simp +contextual [smul_smul, mul_comm _ (v i), inv, Submodule.smul_mem]⟩⟩

end Setup
end Arakelov.Digit
