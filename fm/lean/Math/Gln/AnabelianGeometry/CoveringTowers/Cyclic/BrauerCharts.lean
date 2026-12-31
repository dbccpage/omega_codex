import Gln.AnabelianGeometry.CoveringTowers.Algebra.Cech
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerDefs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing Cech

theorem exists_limit {R I : Type} [CommRing R] {t : R} (ht : IsPrecomplete (Ideal.span {t}) R)
    (P : ℕ → (I → R) → Prop) (start : ∃ x, P 0 x)
    (step : ∀ j x, P j x → ∃ y, P (j + 1) y ∧ ∀ i, t ^ (j + 1) ∣ y i - x i) :
    ∃ x : I → R, ∀ j, ∃ y, P j y ∧ ∀ i, t ^ (j + 1) ∣ x i - y i := by
  obtain ⟨x₀, h₀⟩ := start
  choose! next hP hd using step
  let y : ℕ → I → R := fun j => Nat.rec x₀ next j
  have hy (j : ℕ) : P j (y j) := by
    induction j with
    | zero => exact h₀
    | succ j ih => exact hP j _ ih
  have key (j : ℕ) (a b : R) : a ≡ b [SMOD (Ideal.span {t} ^ j • ⊤ : Ideal R)] ↔ t ^ j ∣ b - a := by
    simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_sub_comm]
  have (i : I) := ht.prec (f := fun j => y j i) fun {m j} h => by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans ((key _ _ _).2 ((pow_dvd_pow t (by omega)).trans (hd j _ (hy j) i)))
  choose x hx using this
  refine ⟨x, fun j => ⟨y j, hy j, fun i => ?_⟩⟩
  rw [← sub_add_sub_cancel _ (y (j + 1) i)]
  exact ((key _ _ _).1 (hx i (j + 1))).add (hd j _ (hy j) i)

variable {S V : Type} [CommRing S] [CommRing V] [Algebra S V] {t f g : S} {a v : V}

variable (V t f) in
def chart : Subalgebra S V where
  carrier := {v | ∀ j : ℕ, ∃ (e : ℕ) (s : S),
    algebraMap S V t ^ j ∣ algebraMap S V f ^ e * v - algebraMap S V s}
  algebraMap_mem' s _ := ⟨0, s, by simp⟩
  add_mem' {v v'} h h' j := by
    obtain ⟨e, s, h⟩ := h j
    obtain ⟨e', s', h'⟩ := h' j
    refine ⟨e + e', f ^ e' * s + f ^ e * s', ?_⟩
    refine ((h.mul_left (algebraMap S V f ^ e')).add (h'.mul_left (algebraMap S V f ^ e))).trans
      (dvd_of_eq ?_)
    simp only [map_add, map_mul, map_pow]
    ring
  mul_mem' {v v'} h h' j := by
    obtain ⟨e, s, h⟩ := h j
    obtain ⟨e', s', h'⟩ := h' j
    refine ⟨e + e', s * s', (dvd_mul_sub_mul h h').trans (dvd_of_eq ?_)⟩
    rw [map_mul]
    ring

theorem chart_le_of_dvd_pow {k : ℕ} (h : f ∣ g ^ k) : chart V t f ≤ chart V t g := fun v hv j => by
  obtain ⟨c, hc⟩ := h
  obtain ⟨e, s, h⟩ := hv j
  refine ⟨k * e, c ^ e * s, (h.mul_left (algebraMap S V c ^ e)).trans (dvd_of_eq ?_)⟩
  rw [pow_mul, ← map_pow _ g, hc]
  simp only [map_mul, map_pow]
  ring

theorem chart_mono (h : f ∣ g) : chart V t f ≤ chart V t g :=
  chart_le_of_dvd_pow (k := 1) (by simpa using h)

theorem chart_mul_self_le : chart V t (f * f) ≤ chart V t f :=
  chart_le_of_dvd_pow (k := 2) (by rw [sq])

theorem mem_chart_of_approx (h : ∀ j, ∃ a ∈ chart V t f, algebraMap S V t ^ (j + 1) ∣ v - a) :
    v ∈ chart V t f := fun j => by
  obtain ⟨a, ha, h⟩ := h j
  obtain ⟨e, s, h'⟩ := ha (j + 1)
  exact ⟨e, s, (pow_dvd_pow _ j.le_succ).trans
    (((h.mul_left (algebraMap S V f ^ e)).add h').trans (dvd_of_eq (by ring)))⟩

theorem mem_chart_of_pow_mul (k : ℕ) (hg : g ∣ f) (h : algebraMap S V g ^ k * v ∈ chart V t f) :
    v ∈ chart V t f := fun j => by
  obtain ⟨c, rfl⟩ := hg
  obtain ⟨e, s, h⟩ := (chart V t _).mul_mem ((chart V t _).algebraMap_mem (c ^ k)) h j
  refine ⟨e + k, s, h.trans (dvd_of_eq ?_)⟩
  simp only [map_mul, map_pow]
  ring

theorem exists_inverse (hf : IsUnit (algebraMap S V f)) :
    ∃ u ∈ chart V t f, algebraMap S V f * u = 1 := by
  obtain ⟨u, hu⟩ := hf.exists_right_inv
  exact ⟨u, mem_chart_of_pow_mul 1 dvd_rfl (by simp [hu]), hu⟩

variable [IsLocalRing V]

@[simp]
theorem residue_algebraMap (s : S) : residue V (algebraMap S V s) = algebraMap S _ s := rfl

theorem isUnit_of_residue_eq (h : residue V v = residue V a) (ha : IsUnit a) : IsUnit v := by
  rwa [← residue_ne_zero_iff_isUnit, h, residue_ne_zero_iff_isUnit]

theorem exists_lift (hf : IsUnit (algebraMap S V f)) {x : ResidueField V}
    (hx : x ∈ away (1 : Submodule S (ResidueField V)) f) : ∃ v ∈ chart V t f, residue V v = x := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨s, hs⟩ := Submodule.mem_one.1 he
  obtain ⟨u, hu, h⟩ := exists_inverse (t := t) hf
  refine ⟨algebraMap S V s * u ^ e, mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hu _), ?_⟩
  have := congrArg (fun v => residue V v ^ e) h
  simp only [map_mul, map_pow, residue_algebraMap, hs, Algebra.smul_def, map_one] at this ⊢
  linear_combination x * this

theorem IsCover.bijective {ι : Type} {f : ι → S} (hf : IsCover V f) (α : ι) :
    Function.Bijective (f α • · : ResidueField V → ResidueField V) := by
  simp only [Algebra.smul_def]
  exact mulLeft_bijective₀ _ ((residue_ne_zero_iff_isUnit _).2 (hf.isUnit α))

theorem IsCover.mem_one {ι : Type} {f : ι → S} (hf : IsCover V f) {x : ResidueField V}
    (hx : ∀ α, x ∈ away (1 : Submodule S (ResidueField V)) (f α)) :
    x ∈ (1 : Submodule S (ResidueField V)) :=
  hartogs (hf.depth.of_le (by norm_num)) (hf.bijective hf.nonempty.some).1 hx

namespace IsCompletion

variable (hV : IsCompletion V t)
include hV

theorem dvd_iff : algebraMap S V t ∣ v ↔ residue V v = 0 := by
  rw [residue_eq_zero_iff, hV.maximalIdeal_eq, Ideal.mem_span_singleton]

theorem dvd_sub_iff : algebraMap S V t ∣ v - a ↔ residue V v = residue V a := by
  rw [hV.dvd_iff, map_sub, sub_eq_zero]

theorem residue_eq {j : ℕ} (h : algebraMap S V t ^ (j + 1) ∣ v - a) : residue V v = residue V a :=
  hV.dvd_sub_iff.1 ((dvd_pow_self _ j.succ_ne_zero).trans h)

theorem algebraMap_eq_zero : algebraMap S (ResidueField V) t = 0 := hV.dvd_iff.1 dvd_rfl

theorem isPrecomplete : IsPrecomplete (Ideal.span {algebraMap S V t}) V :=
  hV.maximalIdeal_eq ▸ hV.complete.toIsPrecomplete

theorem exists_denominator {I : Type} [Finite I] (v : I → V) (j : ℕ) :
    ∃ b : S, IsUnit (algebraMap S V b) ∧
      ∀ i, ∃ s : S, algebraMap S V t ^ j ∣ algebraMap S V b * v i - algebraMap S V s := by
  have := Fintype.ofFinite I
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    choose b hb s c hc using ih
    choose a' b' hb' d hd using fun i => hV.dense (c i)
    refine ⟨b * ∏ i, b' i, by simpa [hb, IsUnit.prod_univ_iff] using hb', fun i => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem b' (Finset.mem_univ i)
    refine ⟨k * (b' i * s i + t ^ j * a' i), algebraMap S V k * d i, ?_⟩
    simp only [hk, map_mul, map_add, map_pow]
    linear_combination algebraMap S V k * (algebraMap S V (b' i) * hc i + algebraMap S V t ^ j * hd i)

theorem residue_mem (h : v ∈ chart V t f) : residue V v ∈ away (1 : Submodule S (ResidueField V)) f := by
  obtain ⟨e, s, h⟩ := h 1
  exact ⟨e, Submodule.mem_one.2 ⟨s, by simpa [Algebra.smul_def] using (hV.residue_eq h).symm⟩⟩

theorem mem_chart_of_mul (ha : a ∈ chart V t f) (h₁ : residue V a = 1) (h : a * v ∈ chart V t f) :
    v ∈ chart V t f := by
  refine mem_chart_of_approx fun j => ⟨a * v * ∑ i ∈ .range (j + 1), (1 - a) ^ i,
    mul_mem h (sum_mem fun i _ => pow_mem (sub_mem (one_mem _) ha) _), ?_⟩
  have : algebraMap S V t ∣ 1 - a := by simp [hV.dvd_iff, h₁]
  exact ((pow_dvd_pow_of_dvd this _).mul_right v).trans
    (dvd_of_eq (by linear_combination (-v) * geom_sum_mul (1 - a) (j + 1)))

theorem exists_inverse (hf : IsUnit (algebraMap S V f)) (ha : a ∈ chart V t f)
    (h : residue V a = algebraMap S _ f) : ∃ u ∈ chart V t f, a * u = 1 := by
  obtain ⟨b, hb, hfb⟩ := Brauer.exists_inverse (t := t) hf
  obtain ⟨u, hu⟩ := (isUnit_of_residue_eq (v := a) h hf).exists_right_inv
  refine ⟨u, hV.mem_chart_of_mul (mul_mem ha hb) ?_ ?_, hu⟩
  · simpa [h] using congrArg (residue V) hfb
  · rwa [mul_right_comm, hu, one_mul]

variable [IsDomain V]

theorem mem_chart_of_parameter_mul {k : ℕ} (h : algebraMap S V t ^ k * v ∈ chart V t f) :
    v ∈ chart V t f := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih fun j => ?_
    obtain ⟨e, s, c, hc⟩ := h (j + 1)
    obtain ⟨s', hs⟩ := hV.saturated s
      ⟨algebraMap S V f ^ e * algebraMap S V t ^ k * v - algebraMap S V t ^ j * c,
        by linear_combination -hc⟩
    exact ⟨e, s', c, mul_left_cancel₀ hV.ne_zero (by linear_combination hc + hs)⟩

variable {ι : Type} {f : ι → S} (hf : IsCover V f)
include hf

theorem exists_eq_algebraMap [ht : IsPrecomplete (Ideal.span {t}) S] (h : ∀ α, v ∈ chart V t (f α)) :
    ∃ s, v = algebraMap S V s := by
  have step (j : ℕ) (s : S) (hs : algebraMap S V t ^ j ∣ v - algebraMap S V s) :
      ∃ s', algebraMap S V t ^ (j + 1) ∣ v - algebraMap S V (s + t ^ j * s') := by
    obtain ⟨c, hc⟩ := hs
    obtain ⟨s', hs'⟩ := Submodule.mem_one.1 <| hf.mem_one fun α => hV.residue_mem
      (hV.mem_chart_of_parameter_mul (hc ▸ sub_mem (h α) (Subalgebra.algebraMap_mem _ s)))
    obtain ⟨d, hd⟩ := (hV.dvd_sub_iff (v := c) (a := algebraMap S V s')).2 hs'.symm
    refine ⟨s', d, ?_⟩
    simp only [map_add, map_mul, map_pow]
    linear_combination hc + algebraMap S V t ^ j * hd
  obtain ⟨x, hx⟩ := exists_limit ht
    (fun j (s : Unit → S) => algebraMap S V t ^ (j + 1) ∣ v - algebraMap S V (s ()))
    (by obtain ⟨s, hs⟩ := step 0 0 (by simp); exact ⟨fun _ => _, hs⟩) fun j s hs => by
      obtain ⟨s', hs'⟩ := step _ _ hs
      exact ⟨fun _ => _, hs', fun _ => by simp⟩
  refine ⟨x (), sub_eq_zero.1 (hV.complete.toIsHausdorff.haus _ fun j => ?_)⟩
  obtain ⟨y, hy, hxy⟩ := hx j
  have := map_dvd (algebraMap S V) (hxy ())
  rw [map_pow, map_sub] at this
  simpa [SModEq.sub_mem, hV.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    using (pow_dvd_pow _ j.le_succ).trans (hy.sub this)

theorem exists_cochain_step {u : ι → ι → V} (hu : ∀ α β, residue V (u α β) = 1)
    (hd : ∀ α β γ, ∃ a ∈ chart V t (f α * f β * f γ), u α β * u β γ = a * u α γ) {j : ℕ} {v : ι → V}
    (hv : ∀ α, residue V (v α) = 1)
    (h : ∀ α β, ∃ a ∈ chart V t (f α * f β), algebraMap S V t ^ (j + 1) ∣ u α β * v β - a * v α) :
    ∃ d : ι → V, ∀ α β, ∃ a ∈ chart V t (f α * f β), algebraMap S V t ^ (j + 1 + 1) ∣
      u α β * (v β * (1 - algebraMap S V t ^ (j + 1) * d β)) -
        a * (v α * (1 - algebraMap S V t ^ (j + 1) * d α)) := by
  have := hf.finite
  obtain ⟨o⟩ := hf.nonempty
  choose a ha h using h
  have ha₁ (α β) : residue V (a α β) = 1 := by simpa [hu, hv] using (hV.residue_eq (h α β)).symm
  have hunit (α) : IsUnit (v α) := isUnit_of_residue_eq (a := 1) (hv α) isUnit_one
  choose c hc using fun α β => (hunit α).mul_right_dvd.2 (h α β)
  set τ := algebraMap S V t ^ (j + 1)
  have hτ : residue V τ = 0 := by simp [τ, hV.algebraMap_eq_zero]
  obtain ⟨b, hb, hcb⟩ := coboundary_two hf.depth hf.bijective
    (c := fun α β γ => residue V (c β γ - c α γ + c α β)) (fun α β γ => by
      obtain ⟨k, hk, e⟩ := hd α β γ
      have hk₁ : residue V k = 1 := by simpa [hu] using (congrArg (residue V) e).symm
      have : τ * (c β γ * a α β - k * c α γ + c α β * (a β γ + τ * c β γ)) =
          k * a α γ - a α β * a β γ := (hunit α).mul_left_cancel (by
        linear_combination v γ * e - (a β γ + τ * c β γ) * hc α β - u α β * hc β γ + k * hc α γ)
      have hm : k * a α γ - a α β * a β γ ∈ chart V t (f α * f β * f γ) :=
        sub_mem (mul_mem hk (chart_mono ⟨f β, by ring⟩ (ha α γ)))
          (mul_mem (chart_mono ⟨f γ, rfl⟩ (ha α β)) (chart_mono ⟨f α, by ring⟩ (ha β γ)))
      rw [← this] at hm
      simpa [ha₁, hk₁, hτ] using hV.residue_mem (hV.mem_chart_of_parameter_mul hm))
    (fun _ _ _ _ => by simp only [map_add, map_sub]; ring)
  choose b' hb' hbb using fun α β =>
    exists_lift (t := t) (by simpa using ⟨hf.isUnit α, hf.isUnit β⟩) (hb α β)
  refine ⟨fun α => c o α - b' o α, fun α β => ⟨a α β + τ * b' α β,
    add_mem (ha α β) (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (hb' α β)), ?_⟩⟩
  obtain ⟨r, hr⟩ : algebraMap S V t ∣ c α β - b' α β - (a α β + τ * c α β) * (c o β - b' o β) +
      (a α β + τ * b' α β) * (c o α - b' o α) := by
    have := hcb o α β
    simp only [hV.dvd_iff, map_add, map_sub, map_mul, hτ, ha₁, hbb] at this ⊢
    linear_combination this
  exact ⟨v α * r, by
    rw [pow_succ]
    linear_combination (1 - τ * (c o β - b' o β)) * hc α β + τ * v α * hr⟩

theorem exists_cochain {u : ι → ι → V} (hu : ∀ α β, residue V (u α β) = 1)
    (hd : ∀ α β γ, ∃ a ∈ chart V t (f α * f β * f γ), u α β * u β γ = a * u α γ) :
    ∃ v v' : ι → V, (∀ α, residue V (v α) = 1) ∧ (∀ α, v α * v' α = 1) ∧
      ∀ α β, v' α * u α β * v β ∈ chart V t (f α * f β) := by
  obtain ⟨v, hv⟩ := exists_limit hV.isPrecomplete (fun j (v : ι → V) => (∀ α, residue V (v α) = 1) ∧
      ∀ α β, ∃ a ∈ chart V t (f α * f β), algebraMap S V t ^ (j + 1) ∣ u α β * v β - a * v α)
    ⟨1, by simp, fun α β => ⟨1, one_mem _, by simp [hV.dvd_iff, hu]⟩⟩ fun j v h => by
      obtain ⟨d, hd⟩ := hV.exists_cochain_step hf hu hd h.1 h.2
      exact ⟨fun α => v α * (1 - algebraMap S V t ^ (j + 1) * d α),
        ⟨by simp [h.1, hV.algebraMap_eq_zero], hd⟩, fun α => ⟨-(v α * d α), by ring⟩⟩
  have h₁ (α) : residue V (v α) = 1 := by
    obtain ⟨y, hy, h⟩ := hv 0
    rw [hV.residue_eq (h α), hy.1]
  choose v' hv' using fun α => (isUnit_of_residue_eq (a := 1) (h₁ α) isUnit_one).exists_right_inv
  refine ⟨v, v', h₁, hv', fun α β => mem_chart_of_approx fun j => ?_⟩
  obtain ⟨y, hy, h⟩ := hv j
  obtain ⟨a, ha, h'⟩ := hy.2 α β
  exact ⟨a, ha, (((h'.add ((h β).mul_left (u α β))).sub ((h α).mul_left a)).mul_left (v' α)).trans
    (dvd_of_eq (by linear_combination (-a) * hv' α))⟩

end IsCompletion

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
