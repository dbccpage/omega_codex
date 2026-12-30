import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Basic
import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.ClearedDenominators
import Gln.GaussianModel.FormsAsCovers.HallTheorem.ThickModules.HallColumnSpans

namespace FormsAsCovers.Hall.SecMod

open CategoryTheory GaussianFoundations.Laurent Grand Grand.Variety Pad Matrix
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K R E V W J : Type} [OpField K] [OpField R] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {j : K →ₒ R} {S T Q : Set GaussianFoundations.Site}
  {deg : V → Val E → ℝ} {M M' : SecMod X j S deg} {δ ε η : ℝ}

section

variable {u v w : V} {s : X.Lim} {A A' : R} {𝔸 𝔹 : Set X.Lim} (d : PointEvaluationData (cst X) T δ s 𝔸 𝔹) (mα : ∀ i, d.α i ∈ X.𝒜 (deg v - deg u))
  (mβ : ∀ i, d.β i ∈ X.𝒜 (deg w - deg u))

include mα mβ

theorem Acts.bound (h : M.Acts u v w s A δ ε) (x : d.ι → R) :
    ‖A * ∑ i, M.act u v (d.α i) * x i - ∑ i, M.act u w (d.β i) * x i‖ ≤ ε + ∑ k, ‖∑ i, ev (j (d.s₀ k * d.a k i - d.b k i)) * x i‖ := by
  classical
  obtain ⟨y, l, small⟩ := d.small
  let r : Matrix d.κ d.ι K := .of fun k i => d.s₀ k * d.a k i - d.b k i
  let c : K →+* R := ev.comp j.toRingHom
  let f i := A * M.act u v (d.α i) - M.act u w (d.β i)
  obtain ⟨g, e, -⟩ := QuaternionForms.Mx.regular r
  obtain ⟨P, zero, sum⟩ : ∃ P : Matrix d.ι d.ι K, r * P = 0 ∧ P + g * r = 1 := ⟨1 - g * r, by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e], by simp⟩
  obtain ⟨z, l, dvd⟩ := h (fun m => ∑ i, d.α i * cst X (P i m)) (fun m => ∑ i, d.β i * cst X (P i m)) y (fun _ => sum_mem fun i _ => mul_cst_mem (mα i) _)
    (fun _ => sum_mem fun i _ => mul_cst_mem (mβ i) _) l fun m => by
      simpa [sub_mul, Finset.mul_sum, mul_assoc] using small (P · m) fun k => congr($zero k m)
  replace dvd m : z ∣ (f ᵥ* P.map c) m := by
    simpa [M.act_sum mα, M.act_sum mβ, vecMul, dotProduct, f, c, sub_mul, Finset.mul_sum, mul_assoc] using dvd m
  calc _ = ‖(f ᵥ* P.map c) ⬝ᵥ x + (f ᵥ* g.map c) ⬝ᵥ (r.map c *ᵥ x)‖ := by
        rw [dotProduct_mulVec, vecMul_vecMul, ← add_dotProduct, ← vecMul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add c), sum]
        simp [dotProduct, f, sub_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := norm_add_le_of_le ((norm_of_dvd (Finset.dvd_sum fun m _ => (dvd m).mul_right _)).trans l) (norm_sum_le_of_le _ fun _ _ => rank_mul_le_right ..)

theorem norm_commutator (gen : M.Generates u v δ ε) (h : M.Acts u v w s A δ ε) (h' : M'.Acts u v w s A' δ ε) {ψ χ : R} {θ : d.κ → R}
    (comm : ∀ k, Commute (θ k) (ev (j (d.s₀ k))))
    (rows : ∀ x : d.ι → R, ∃ x' : d.ι → R, ‖ψ * ∑ i, M.act u v (d.α i) * x i - ∑ i, M'.act u v (d.α i) * x' i‖ ≤ η ∧
      ‖χ * ∑ i, M.act u w (d.β i) * x i - ∑ i, M'.act u w (d.β i) * x' i‖ ≤ η ∧
      (∀ k, ‖θ k * ∑ i, ev (j (d.a k i)) * x i - ∑ i, ev (j (d.a k i)) * x' i‖ ≤ η) ∧
      ∀ k, ‖θ k * ∑ i, ev (j (d.b k i)) * x i - ∑ i, ev (j (d.b k i)) * x' i‖ ≤ η) :
    ‖(χ * A - A' * ψ) * M.one v‖ ≤ 3 * ε + (2 * Fintype.card d.κ + 2) * η := by
  obtain ⟨x, zero, large⟩ := d.large
  replace zero k : ∑ i, ev (j (d.s₀ k * d.a k i - d.b k i)) * ev (j (x i)) = 0 := by simp only [← map_mul, ← map_sum, zero, map_zero]
  obtain ⟨x', r₁, r₂, r₃, r₄⟩ := rows fun i => ev (j (x i))
  have b := h.bound d mα mβ fun i => ev (j (x i))
  simp only [zero, norm_zero, Finset.sum_const_zero, add_zero] at b
  have b' := (h'.bound d mα mβ x').trans <| add_le_add le_rfl <| Finset.sum_le_card_nsmul _ _ (η + η) fun k _ => by
    refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_le_of_le (r₄ k) ((rank_mul_le_right (ev (j (d.s₀ k))) _).trans (r₃ k)))
    specialize zero k
    simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] at zero ⊢
    rw [mul_sub, ← zero, (comm k).left_comm]; abel
  have m := sum_mem (t := .univ) fun i _ => mul_cst_mem (mα i) (x i)
  have frob := rank_frobenius (χ * A - A' * ψ) (M.one v) (M.act u v (∑ i, d.α i * cst X (x i)))
  have : ‖(χ * A - A' * ψ) * M.act u v (∑ i, d.α i * cst X (x i))‖ ≤ _ := le_of_eq_of_le (congrArg _ (by rw [M.act_sum mα]; noncomm_ring))
    (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le ((rank_mul_le_right χ _).trans b) r₂) b') ((rank_mul_le_right A' _).trans r₁))
  rw [mul_assoc, M.one_act m] at frob
  rw [nsmul_eq_mul, Finset.card_univ] at this
  linarith [gen _ m large]

end

variable [RamanujanBound.IsHard (lin R)] {C : Type*} [Category C] [Abelian C] [RamanujanBound.SemiLength C] {Y : C} {ρ : R →+* End Y} {φ : V → End Y} [Finite W] [Finite J]

theorem IsHom.exists_near_of_acts (hom : M.IsHom M' ρ φ) (p : W → V) (u : J → V) (v w : J → W) {D : J → Val E → ℝ} {t δ : J → ℝ} {s : J → X.Lim}
    {A A' : J → R} (pad : ∀ l, Padded X (D l) (t l) (δ l) (s l)) (lo : ∀ l, t l • X.H ≤ deg (p (v l)) - deg (u l))
    (hi : ∀ l, D l + t l • X.H ≤ deg (p (w l)) - deg (u l)) (gen : ∀ l, M.Generates (u l) (p (v l)) (δ l) ε)
    (acts : ∀ l, M.Acts (u l) (p (v l)) (p (w l)) (s l) (A l) (δ l) ε) (acts' : ∀ l, M'.Acts (u l) (p (v l)) (p (w l)) (s l) (A' l) (δ l) ε)
    (cQ : Q.Countable) (dQ : Disjoint S Q) (pos : 0 < ε) :
    ∃ ψ : W → R, Lies Qᶜ ψ ∧ (∀ v, M'.one (p v) * ψ v = ψ v ∧ ψ v * M.one (p v) = ψ v) ∧
      (∀ v, RamanujanBound.rank (φ (p v) * ρ (M.one (p v))).asHom ≤ RamanujanBound.len Y * (‖ψ v‖ + ε)) ∧
      ∀ l, ‖(ψ (w l) * A l - A' l * ψ (v l)) * M.one (p (v l))‖ ≤ 4 * ε := by
  choose T₀ c₀ pad using pad
  obtain ⟨T, cT, big, hQ⟩ : ∃ T : Set GaussianFoundations.Site, T.Countable ∧ (∀ l, T₀ l ⊆ T) ∧ even ⁻¹' Q ⊆ T :=
    ⟨_, (Set.countable_iUnion c₀).union (cQ.preimage even.injective), fun l => (Set.subset_iUnion T₀ l).trans Set.subset_union_left, Set.subset_union_right⟩
  have d l := (pad l T (big l) cT).some
  have mα l i := X.𝒜_mono (lo l) ((d l).α_mem i).1
  have mβ l i := X.𝒜_mono (hi l) ((d l).β_mem i).1
  have off : S ∪ even '' Tᶜ ⊆ (Q ∪ even '' T)ᶜ := by
    rintro x (m | ⟨x, m, rfl⟩) (k | k)
    exacts [dQ.notMem_of_mem_left m k, disjoint_halves.notMem_of_mem_right (M.subset m) (Set.image_subset_range _ _ k), m (hQ k), m (by simpa using k)]
  have offc {a : K} (h : Lies Tᶜ a) : Lies (S ∪ even '' Tᶜ) (ev (j a)) := (QuaternionForms.lies_move even (j.lies_iff.2 h)).mono Set.subset_union_right
  have offe (M : SecMod X j S deg) v := (M.lies_one v).mono (Set.subset_union_left.trans off)
  let Z (M : SecMod X j S deg) l (k : Bool ⊕ Bool × (d l).κ) i : R :=
    k.elim (cond · (M.act (u l) (p (v l)) ((d l).α i)) (M.act (u l) (p (w l)) ((d l).β i))) fun k => ev (j (cond k.1 ((d l).a k.2 i) ((d l).b k.2 i)))
  have offZ M : Lies (Q ∪ even '' T)ᶜ (Z M) := by
    have : Lies (S ∪ even '' Tᶜ) fun q : Σ l, (Bool ⊕ Bool × (d l).κ) × (d l).ι => Z M q.1 q.2.1 q.2.2 := lies_pi.2 <| by
      rintro ⟨l, (_ | _) | ⟨_ | _, k⟩, i⟩
      exacts [M.lies (mβ l i) ((d l).β_mem i).2, M.lies (mα l i) ((d l).α_mem i).2, offc ((d l).lies_b k i), offc ((d l).lies_a k i)]
    exact (this.mono off).of fun g e => funext₃ fun l k i => congrFun e ⟨l, k, i⟩
  obtain ⟨n, many⟩ := Finite.exists_le fun l => Fintype.card (d l).κ
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (2 * n + 2)
  obtain ⟨ψ, o, large, rows⟩ := hall_rows (W := W ⊕ Σ l, (d l).κ) ρ M.countable (cQ.union (cT.image even)) (fun x => φ (x.elim p (u ·.1))) (fun l => φ (u l))
    (fun _ => hom.wild _) (fun _ => hom.wild _) (fun l => Sum.map (cond · (v l) (w l)) fun k => ⟨l, k.2⟩) (Z M) (Z M')
    (fun x => M.one (x.elim p (u ·.1))) (fun x => M'.one (x.elim p (u ·.1)))
    (lies_prod.2 ⟨offZ M, lies_prod.2 ⟨offZ M', lies_prod.2 ⟨lies_pi.2 fun _ => offe M _, lies_pi.2 fun _ => offe M' _⟩⟩⟩)
    (by
      rintro l ((_ | _) | k) i
      exacts [hom.comm (mβ l i), hom.comm (mα l i), hom.wild _ _ ((lies_ev _).mono (disjoint_halves.mono_right M.subset).subset_compl_right)]) η0
  refine ⟨fun v => M'.one (p v) * ψ (.inl v) * M.one (p v),
    lies_pi.2 fun v => Lies.mono ((lying R _).mul_mem ((lying R _).mul_mem (offe M' _) (o.apply _)) (offe M _)) (by simp),
    fun v => ⟨by simp only [← mul_assoc, one_one], by simp only [mul_assoc, one_one]⟩, fun v => ?_, fun l => ?_⟩
  · have h := large (.inl v)
    dsimp only [Sum.elim_inl] at h
    rw [← show φ _ * ρ (M.one (p v)) = ρ (M'.one _) * _ from hom.comm (one_mem_sections _), mul_assoc, ← map_mul, one_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith [n.cast_nonneg (α := ℝ)]) (RamanujanBound.len_nonneg Y))
  have corner {v} {α : (d l).ι → X.Lim} (m : ∀ i, α i ∈ X.𝒜 (deg v - deg (u l))) (ψ : R) (x x' : _ → R) :
      ‖M'.one v * ψ * M.one v * ∑ i, M.act (u l) v (α i) * x i - ∑ i, M'.act (u l) v (α i) * x' i‖ ≤
        ‖ψ * ∑ i, M.act (u l) v (α i) * x i - ∑ i, M'.act (u l) v (α i) * x' i‖ := by
    have e (M : SecMod X j S deg) (x : _ → R) : M.one v * ∑ i, M.act (u l) v (α i) * x i = ∑ i, M.act (u l) v (α i) * x i := by
      simp only [Finset.mul_sum, ← mul_assoc, M.one_act (m _)]
    exact le_of_eq_of_le (by simp only [mul_sub, mul_assoc, e]) (rank_mul_le_right (M'.one v) _)
  refine (norm_commutator (d l) (η := η) (mα l) (mβ l) (gen l) (acts l) (acts' l) (θ := fun k => ψ (.inr ⟨l, k⟩))
    (fun k => ((o.apply _).apart (QuaternionForms.lies_move even (j.lies_iff.2 ((d l).lies_s k))) (disjoint_compl_left.mono_right Set.subset_union_right)).commute)
    fun x => ?_).trans (by grw [many l]; linarith)
  obtain ⟨x', h⟩ := rows l x
  exact ⟨x', (corner (mα l) ..).trans (h (.inl true)), (corner (mβ l) ..).trans (h (.inl false)), fun k => h (.inr (true, k)), fun k => h (.inr (false, k))⟩

theorem IsHom.exists_near (hX : X.Axioms) (hom : M.IsHom M' ρ φ) (calm : M.HasSmallImages) (calm' : M'.HasSmallImages) (p : W → V) (v w : J → W)
    (thick : ∀ l, M.ThickAt (p (v l))) {s : J → X.F} (mem : ∀ l, UltraPower.diag late (s l) ∈ X.𝒜 (deg (p (w l)) - deg (p (v l))))
    (cQ : Q.Countable) (dQ : Disjoint S Q) (pos : 0 < ε) :
    ∃ ψ : W → R, Lies Qᶜ ψ ∧ (∀ v, M'.one (p v) * ψ v = ψ v ∧ ψ v * M.one (p v) = ψ v) ∧
      (∀ v, RamanujanBound.rank (φ (p v) * ρ (M.one (p v))).asHom ≤ RamanujanBound.len Y * (‖ψ v‖ + ε)) ∧
      ∀ l, ‖ψ (w l) * M.act (p (v l)) (p (w l)) (UltraPower.diag late (s l)) - M'.act (p (v l)) (p (w l)) (UltraPower.diag late (s l)) * ψ (v l)‖ ≤ ε := by
  have pos' : 0 < ε / 4 := by positivity
  choose u t t0 lo δ δ0 gen using fun l => (thick l).generates calm pos'
  choose δ₁ pos₁ calm using fun l => calm (u l) (p (w l)) _ pos'
  choose δ₂ pos₂ calm' using fun l => calm' (u l) (p (w l)) _ pos'
  obtain ⟨ψ, o, e, large, comm⟩ := hom.exists_near_of_acts p u v w (fun l => padded_of_mem hX (mem l) (t0 l) (lt_min (δ0 l) (lt_min (pos₁ l) (pos₂ l)))) lo
    (fun l => by grw [lo l]; simp) (fun l => (gen l).mono (by simp)) (fun l => ((calm l).mono (by simp)).acts (mem l))
    (fun l => ((calm' l).mono (by simp)).acts (mem l)) cQ dQ pos'
  refine ⟨ψ, o, e, fun v => (large v).trans (mul_le_mul_of_nonneg_left (by linarith) (RamanujanBound.len_nonneg Y)), fun l => ?_⟩
  have h := comm l
  rw [sub_mul, mul_assoc, mul_assoc, M.act_one (mem l), (e _).2] at h; linarith

end FormsAsCovers.Hall.SecMod
