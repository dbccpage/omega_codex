import Gln.GaussianModel.FormsAsCovers.Bounds.DominatedMixtures
import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Bound.Linear
open CategoryTheory GaussianFoundations.Laurent Hall Filter Topology FormsAsCovers.Bound.Field
open RamanujanBound (len SemiLength)
open QuaternionForms (NRing)

variable {K 𝔄 𝔅 ι : Type} [OpField K] [NRing 𝔄] [NRing 𝔅] [Fintype ι] {C C' : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C']
  [SemiLength C'] {X : C} {X' : C'} {ρ : 𝔄 →+* End X} {ρ' : 𝔅 →+* End X'} {𝒰 : Ultrafilter (𝔄 × 𝔄)} {S : Set GaussianFoundations.Site} {c : ι → ℝ} {w : ι → 𝔄} {x a b : 𝔄}

theorem exists_eigen_limit {I : Type} (V : Ultrafilter I) {U : I → Ultrafilter (𝔄 × 𝔄)} (e : ∀ i, IsEigen ρ (U i)) :
    ∃ 𝒰, IsEigen ρ 𝒰 ∧ ∀ w, Tendsto (fun i => share ρ (U i) w) V (𝓝 (share ρ 𝒰 w)) := by
  have ev {P : 𝔄 × 𝔄 → Prop} : (∀ᶠ p in (V.bind U : Filter _), P p) ↔ ∀ᶠ i in V, ∀ᶠ p in U i, P p := Iff.rfl
  have lim w : Tendsto (fun i => share ρ (U i) w) V (𝓝 (share ρ (V.bind U) w)) := (closed_nhds_basis _).tendsto_right_iff.2 fun s h =>
    (ev.1 (tendsto_mean ρ (V.bind U) w h.1)).mono fun i => h.2.mem_of_tendsto (tendsto_mean ρ (U i) w)
  exact ⟨_, ⟨fun s m => ev.2 (.of_forall fun i => (e i).le m), ev.2 (.of_forall fun i => (e i).dvd), ev.2 (.of_forall fun i => (e i).pos),
    fun d => tendsto_nhds_unique ((lim _).congr fun i => (e i).mul d) ((lim _).mul (lim _))⟩, lim⟩

variable (ρ c w) in
def Positive : Prop := ∀ ⦃𝒰⦄, IsEigen ρ 𝒰 → 0 ≤ ∑ k, c k * share ρ 𝒰 (ρ (w k))

variable (mix : IsMixture ρ)
include mix

theorem positive_of_parts (s : S.Countable) (o : ∀ k, Lies S (w k)) (h : ∀ x a, Lies Sᶜ x → Lies Sᶜ a → 0 ≤ ∑ k, c k * part ρ x a (ρ (w k))) :
    Positive ρ c w := fun 𝒰 e => by
  refine ge_of_tendsto (tendsto_finsetSum _ fun k _ => (tendsto_mean ρ 𝒰 (ρ (w k))).const_mul (c k)) ?_
  filter_upwards [e.dvd, e.le (eventually_off s)]
  rintro ⟨x, y⟩ ⟨a, rfl : y = x * a⟩ l
  obtain ⟨g, fix, oa⟩ := Lies.exists_copy l s (NRing.lies a)
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_mul'] at fix
  obtain ⟨ox, -⟩ := lies_prod.1 l
  rw [← fix.2, fix.1]
  simp only [Field.mean, (mix.exactOff (o _)).rank_piece ox oa, ← mul_div_assoc, ← Finset.sum_div]
  exact div_nonneg (h _ _ ox oa) (RamanujanBound.rank_nonneg _)

theorem isMixture_comp {i : 𝔅 →+* 𝔄} (smul : ∀ (g : GaussianFoundations.Laurent.Sym) x, i (g • x) = g • i x) : IsMixture (ρ.comp i) :=
  have lies {S x} (o : Lies S x) : Lies S (i x) := o.of fun g e => by rw [← smul, e]
  have apart {x y : 𝔅} (d : x ⫫ y) : i x ⫫ i y := have ⟨_, _, p, q⟩ := d.exists_countable; (lies p).apart (lies q) disjoint_compl_left
  ⟨fun g x => (congrArg (fun x => size (ρ x)) (smul g x)).trans (mix.symm g (i x)), fun d => mix.right (apart d), fun d => mix.left (apart d)⟩

variable (W : Words K 𝔄)
include W

theorem exists_isField (e : IsEigen ρ 𝒰) : ∃ (R : Type) (_ : OpField R) (T : 𝔄 →+* R), FormsAsCovers.Bound.Field.IsField ρ 𝒰 T := by
  obtain ⟨D, _, _, _, Z, σ, _, same⟩ := FormsAsCovers.Bound.Field.exists_action (ρ := ρ) (ω := Empty.elim) e.le Set.countable_empty (·.elim)
  have sz (x) : size (σ x) = share ρ 𝒰 (ρ x) := by simpa using same 1 (.of (.inl x))
  have one : len Z = 1 := by simpa only [map_one, size_one, e.share_one] using sz 1
  obtain ⟨R, _, T, smul, norm, -⟩ := (e.isPure mix W sz).exists_field W
  exact ⟨R, _, T, e, smul, fun x => by rw [← sz, ← one_mul ‖T x‖, ← one]; exact (norm x).symm⟩

theorem Positive.total (h : Positive ρ c w) : 0 ≤ ∑ k, c k * size (ρ (w k)) := by
  obtain z | big := (RamanujanBound.len_nonneg X).eq_or_lt'
  · have (f : End X) : size f = 0 := ((RamanujanBound.rank_le_src _).trans z.le).antisymm (size_nonneg f)
    simp [this]
  obtain ⟨S, s, o⟩ := exists_lies w
  obtain ⟨𝒰, e, l⟩ := mix.exists_eigen W big s (fun k => mix.exactOff (o.apply k)) (-c ·)
  simp only [neg_mul, Finset.sum_neg_distrib] at l
  linarith [mul_nonneg big.le (h e)]

theorem Positive.mul (h : Positive ρ c w) (o : ∀ k, Lies S (w k)) (ox : Lies Sᶜ x) (oa : Lies Sᶜ a) :
    Positive ρ (Sum.elim c (-c ·)) (Sum.elim (x * w ·) (x * a * w ·)) := fun 𝒰 e => by
  obtain ⟨R, _, T, f⟩ := exists_isField mix W e
  have l : share ρ 𝒰 (ρ (x * a)) ≤ share ρ 𝒰 (ρ x) := by rw [← f.norm, ← f.norm, map_mul]; exact rank_mul_le_left ..
  refine (mul_nonneg (sub_nonneg.2 l) (h e)).trans_eq ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  rw [e.mul (ox.apart (o k) disjoint_compl_left), e.mul ((QuaternionForms.lies_mul ox oa).apart (o k) disjoint_compl_left)]; ring

theorem share_eq_of_alike {g : GaussianFoundations.Laurent.Sym} (aa : a ⫫ g • a) (bb : b ⫫ g • b) (ab : a ⫫ g • b)
    (h : size (ρ (a * g • a)) + size (ρ (b * g • b)) = 2 * size (ρ (a * g • b))) (e : IsEigen ρ 𝒰) : share ρ 𝒰 (ρ a) = share ρ 𝒰 (ρ b) := by
  obtain ⟨S, s, o⟩ := exists_lies (a, b)
  obtain ⟨oa, ob⟩ := lies_prod.1 o
  refine e.share_congr s (mix.exactOff oa) (mix.exactOff ob) fun x ox => ?_
  have key (t : ℝ) : 2 * t * (size (ρ (x * a)) - size (ρ (x * b))) ≤ size (ρ 1) := by
    have := Positive.total mix W (c := ![t ^ 2, t ^ 2, -2 * t ^ 2, -2 * t, 2 * t, 1]) (w := ![a * g • a, b * g • b, a * g • b, x * a, x * b, 1]) fun U e => by
      obtain ⟨R, _, T, f⟩ := exists_isField mix W e
      simp only [Fin.sum_univ_six, Matrix.cons_val, e.mul aa, e.mul bb, e.mul ab, e.mul (ox.apart oa disjoint_compl_left), e.mul (ox.apart ob disjoint_compl_left)]
      simp only [← f.norm, f.smul, rank_smul]
      have l : ‖T x‖ ≤ 1 := by simpa using rank_mul_le_left 1 (T x)
      rw [map_one, norm_one]
      nlinarith [sq_nonneg (t * (‖T a‖ - ‖T b‖) - ‖T x‖), mul_self_le_mul_self (norm_nonneg _) l]
    simp only [Fin.sum_univ_six, Matrix.cons_val] at this
    linarith [congr(t ^ 2 * $h)]
  rw [← map_mul, ← map_mul, ← sub_eq_zero]
  by_contra n
  have := key ((size (ρ 1) + 1) / (size (ρ (x * a)) - size (ρ (x * b))))
  rw [mul_assoc, div_mul_cancel₀ _ n] at this
  linarith [size_nonneg (ρ 1)]

variable (mix' : IsMixture ρ') (W' : Words K 𝔅) {i : 𝔅 →+* 𝔄} (smul : ∀ (g : GaussianFoundations.Laurent.Sym) x, i (g • x) = g • i x) {D : ℝ} (pos : 0 < D)
  (dom : ∀ x a, part ρ' x a 1 ≤ D * part ρ (i x) (i a) 1)
include mix' W' smul pos dom

theorem Positive.of_le {w : ι → 𝔅} (h : Positive ρ c (i ∘ w)) : Positive ρ' c w := by
  have lies {S x} (o : Lies S x) : Lies S (i x) := o.of fun g e => by rw [← smul, e]
  have sub := isMixture_comp mix smul
  have total {ι : Type} [Fintype ι] (c) (w : ι → 𝔅) (h : Positive ρ c (i ∘ w)) : 0 ≤ ∑ k, c k * size (ρ' (w k)) := by
    obtain ⟨S, s, o⟩ := exists_lies w
    refine mix'.sum_nonneg sub W' pos dom w c s o.apply fun x a ox oa => ?_
    simpa [-End.mul_def, part, mul_sub] using (h.mul mix W (fun k => lies (o.apply k)) (lies ox) (lies oa)).total mix W
  obtain ⟨S, s, o⟩ := exists_lies w
  refine positive_of_parts mix' s o.apply fun x a ox oa => ?_
  have := total (Sum.elim c (-c ·)) (Sum.elim (x * w ·) (x * a * w ·)) (by
    convert h.mul mix W (fun k => lies (o.apply k)) (lies ox) (lies oa) using 1
    ext (k | k) <;> simp)
  simpa [-End.mul_def, part, mul_sub] using this

set_option maxHeartbeats 800000 in
theorem exists_eigen_over {𝒱} (e : IsEigen ρ' 𝒱) : ∃ 𝒰, IsEigen ρ 𝒰 ∧ ∀ x, share ρ 𝒰 (ρ (i x)) = share ρ' 𝒱 (ρ' x) := by
  classical
  have copy (x : 𝔅) : ∃ g : GaussianFoundations.Laurent.Sym, x ⫫ g • x ∧ i x ⫫ i (g • x) := by
    have lies {S x} (o : Lies S x) : Lies S (i x) := o.of fun g e => by rw [← smul, e]
    obtain ⟨S, s, o⟩ := exists_lies x
    obtain ⟨g, l⟩ := exists_smul_off x s
    exact ⟨g, o.apart l disjoint_compl_right, (lies o).apart (lies l) disjoint_compl_right⟩
  choose g d d' using copy
  obtain ⟨R', _, T', f'⟩ := exists_isField mix' W' e
  have near (p : Finset 𝔅 × ℕ) : ∃ 𝒰, IsEigen ρ 𝒰 ∧ ∑ x : p.1, (share ρ 𝒰 (ρ (i x)) - ‖T' x‖) ^ 2 < 1 / (p.2 + 1 : ℝ) := by
    have η0 : 0 < 1 / (p.2 + 1 : ℝ) := by positivity
    generalize 1 / (p.2 + 1 : ℝ) = η at *
    by_contra! far
    have := Positive.of_le mix W mix' W' smul pos dom (ι := Option (p.1 × Fin 3)) (c := (·.elim (-η) fun k => ![1, -2 * ‖T' k.1‖, ‖T' k.1‖ ^ 2] k.2))
      (w := (·.elim 1 fun k => ![k.1.1 * g k.1 • k.1.1, k.1.1, 1] k.2)) (fun U u => by
        obtain ⟨R, _, T, f⟩ := exists_isField mix W u
        simp only [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, Function.comp, Option.elim, Matrix.cons_val, i.map_mul, u.mul (d' _), map_one,
          u.share_one, mul_one, le_neg_add_iff_le]
        refine (far U u).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
        simp only [← f.norm, smul, f.smul, rank_smul]; ring) e
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, Option.elim, Matrix.cons_val, e.mul (d _), map_one, e.share_one] at this
    rw [Finset.sum_eq_zero fun x _ => by simp only [← f'.norm, f'.smul, rank_smul]; ring] at this
    linarith
  choose U u near using near
  obtain ⟨𝒰, eig, lim⟩ := exists_eigen_limit (.of atTop) u
  have late (q : Finset 𝔅 × ℕ) : ∀ᶠ p in Ultrafilter.of (atTop : Filter (Finset 𝔅 × ℕ)), q ≤ p := Ultrafilter.of_le _ (eventually_ge_atTop q)
  refine ⟨𝒰, eig, fun x => ?_⟩
  rw [← f'.norm, ← sub_eq_zero, ← sq_nonpos_iff]
  have zero : Tendsto (fun p : Finset 𝔅 × ℕ => 1 / (p.2 + 1 : ℝ)) (Ultrafilter.of (atTop : Filter (Finset 𝔅 × ℕ))) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 fun n => (late (∅, n)).mono fun _ l => l.2)
  refine le_of_tendsto_of_tendsto (((lim (ρ (i x))).sub_const ‖T' x‖).pow 2) zero ((late ({x}, 0)).mono fun p l => le_trans ?_ (near p).le)
  rw [Finset.sum_coe_sort p.1 fun x => (share ρ (U p) (ρ (i x)) - ‖T' x‖) ^ 2]
  exact Finset.single_le_sum (f := fun x => (share ρ (U p) (ρ (i x)) - ‖T' x‖) ^ 2) (fun _ _ => sq_nonneg _) (l.1 (Finset.mem_singleton_self _))

end FormsAsCovers.Bound.Linear
