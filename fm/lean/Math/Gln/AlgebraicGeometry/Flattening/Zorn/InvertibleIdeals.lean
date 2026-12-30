import Gln.AlgebraicGeometry.Flattening.AlgebraDefs

open scoped nonZeroDivisors
open MvPolynomial

universe u

namespace FlatteningTheory.Zorn

variable {A E : Type u} [CommRing A] [CommRing E]

lemma dvd_cancel {a b c : E} (ha : a ∈ E⁰) (h : a * b ∣ a * c) : b ∣ c := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, (mul_cancel_left_mem_nonZeroDivisors ha).1 (by rw [hd, mul_assoc])⟩

def Adm (I J : Ideal A) : Prop := J.FG ∧ ∃ k, I ^ k ≤ J

lemma adm_one (I : Ideal A) : Adm I 1 :=
  ⟨by rw [Ideal.one_eq_top]; exact Ideal.fg_top A, 0, by simp⟩

lemma Adm.mul {I J J' : Ideal A} (h : Adm I J) (h' : Adm I J') : Adm I (J * J') := by
  obtain ⟨a, k, hk⟩ := h
  obtain ⟨b, m, hm⟩ := h'
  exact ⟨Submodule.FG.mul a b, k + m, by rw [pow_add]; exact Ideal.mul_mono hk hm⟩

def M (I : Ideal A) : Submonoid (Ideal A × A) where
  carrier := {x | Adm I x.1 ∧ x.2 ∈ x.1}
  one_mem' := ⟨adm_one I, by simp⟩
  mul_mem' := fun hx hy => ⟨hx.1.mul hy.1, Ideal.mul_mem_mul hx.2 hy.2⟩

def P (φ : A →+* E) (x : Ideal A × A) : Prop := φ x.2 ∈ E⁰ ∧ ∀ j ∈ x.1, φ x.2 ∣ φ j

lemma P.right {φ : A →+* E} {x y : Ideal A × A} (hx : x.2 ∈ x.1) (h : P φ (x * y)) : P φ y := by
  have h1 : φ x.2 * φ y.2 ∈ E⁰ := by simpa using h.1
  rw [mul_mem_nonZeroDivisors] at h1
  refine ⟨h1.2, fun j hj => dvd_cancel h1.1 ?_⟩
  simpa using h.2 _ (Ideal.mul_mem_mul hx hj)

lemma P.left {φ : A →+* E} {x y : Ideal A × A} (hy : y.2 ∈ y.1) (h : P φ (x * y)) : P φ x :=
  P.right hy (by rwa [mul_comm])

lemma P.mul {φ : A →+* E} {x y : Ideal A × A} (hx : P φ x) (hy : P φ y) : P φ (x * y) := by
  refine ⟨by simpa using mul_mem hx.1 hy.1, fun j hj => ?_⟩
  refine Submodule.mul_induction_on (C := fun j => φ (x * y).2 ∣ φ j) hj ?_ ?_
  · intro a ha b hb
    simpa using mul_dvd_mul (hx.2 a ha) (hy.2 b hb)
  · intro a b ha hb
    rw [map_add]; exact dvd_add ha hb

lemma P_one (φ : A →+* E) : P φ 1 := ⟨by simpa using one_mem _, fun j _ => by simp⟩

lemma P.pow {φ : A →+* E} {x : Ideal A × A} (hx : P φ x) (k : ℕ) : P φ (x ^ k) := by
  induction k with
  | zero => simpa using P_one φ
  | succ k ih => rw [pow_succ]; exact ih.mul hx

lemma P.of_prod {ι : Type*} {I : Ideal A} {φ : A →+* E} {T : Finset ι} {f : ι → Ideal A × A}
    (hf : ∀ b ∈ T, f b ∈ M I) (h : P φ (∏ b ∈ T, f b)) {b : ι} (hb : b ∈ T) : P φ (f b) := by
  classical
  rw [← Finset.mul_prod_erase T f hb] at h
  exact h.left (prod_mem (S := M I) fun c hc => hf c (Finset.mem_of_mem_erase hc)).2

lemma nonZeroDivisor_loc (d : E) {c : E} (hc : c ∈ E⁰) :
    algebraMap E (Localization.Away d) c ∈ (Localization.Away d)⁰ :=
  IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers d) _ hc

lemma P.loc {φ : A →+* E} {x : Ideal A × A} (hx : P φ x) (d : E) :
    P ((algebraMap E (Localization.Away d)).comp φ) x :=
  ⟨nonZeroDivisor_loc d hx.1, fun j hj => map_dvd (algebraMap E _) (hx.2 j hj)⟩

lemma inv_of_dvd {J K : Ideal E} (h : J ∣ K) (hK : Inv K) : Inv J := by
  obtain ⟨J', rfl⟩ := h
  obtain ⟨Y, c, hc, e⟩ := hK
  exact ⟨J' * Y, c, hc, by rw [← mul_assoc, e]⟩

lemma inv_loc {J : Ideal E} (h : Inv J) (d : E) :
    Inv (J.map (algebraMap E (Localization.Away d))) := by
  obtain ⟨Y, c, hc, e⟩ := h
  exact ⟨Y.map (algebraMap E _), _, nonZeroDivisor_loc d hc, by
    rw [← Ideal.map_mul, e, Ideal.map_span, Set.image_singleton]⟩

lemma map_dvd' (φ : A →+* E) {J K : Ideal A} (h : J ∣ K) : J.map φ ∣ K.map φ := by
  obtain ⟨J', rfl⟩ := h
  exact ⟨_, Ideal.map_mul φ _ _⟩

lemma local_gen (φ : A →+* E) {J : Ideal A} {T : Set A} (hT : T ⊆ J)
    (hle : J.map φ ≤ Ideal.span (φ '' T)) (h : Inv (J.map φ)) :
    Ideal.span {d : E | ∃ b ∈ T, P ((algebraMap E (Localization.Away d)).comp φ) (J, b)} = ⊤ := by
  obtain ⟨Y, c, hc, e⟩ := h
  have key : ∀ j ∈ J, ∀ y ∈ Y, ∃ d, φ j * y = c * d := fun j hj y hy =>
    Ideal.mem_span_singleton.1 (e ▸ Ideal.mul_mem_mul (Ideal.mem_map_of_mem φ hj) hy)
  set D := {d : E | ∃ b ∈ T, P ((algebraMap E (Localization.Away d)).comp φ) (J, b)}
  have h1 : Ideal.span (φ '' T) * Y ≤ Ideal.span {c} * Ideal.span D := by
    rw [← Ideal.span_eq Y, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, y, hy, rfl⟩
    obtain ⟨d, hd⟩ := key b (hT hb) y hy
    have hu : IsUnit (algebraMap E (Localization.Away d) d) :=
      IsLocalization.Away.algebraMap_isUnit d
    have hD : d ∈ D := by
      refine ⟨b, hb, ?_, fun j hj => ?_⟩
      · have : algebraMap E (Localization.Away d) (φ b) * algebraMap E _ y ∈
            (Localization.Away d)⁰ := by
          rw [← map_mul, hd, map_mul]
          exact mul_mem (nonZeroDivisor_loc d hc) hu.mem_nonZeroDivisors
        exact (mul_mem_nonZeroDivisors.1 this).1
      · obtain ⟨e', he⟩ := key j hj y hy
        have : φ j * d = φ b * e' := (mul_cancel_left_mem_nonZeroDivisors hc).1 (by
          linear_combination φ b * he - φ j * hd)
        refine hu.dvd_mul_right.1 ⟨algebraMap E _ e', ?_⟩
        simp only [RingHom.comp_apply]
        rw [← map_mul, this, map_mul]
    change φ b * y ∈ _
    rw [hd]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) (Ideal.subset_span hD)
  have h2 : c ∈ Ideal.span {c} * Ideal.span D :=
    h1 (Ideal.mul_mono_left hle (e ▸ Ideal.mem_span_singleton_self c))
  obtain ⟨z, hz, hz'⟩ := Ideal.mem_span_singleton_mul.1 h2
  have : z = 1 := (mul_cancel_left_mem_nonZeroDivisors hc).1 (by rw [hz', mul_one])
  exact (Ideal.eq_top_iff_one _).2 (this ▸ hz)

lemma eval_clear {m : ℕ} (a : A) (j : Fin m → A) (p : MvPolynomial (Fin m) A) :
    ∃ (k : ℕ) (e : A), ∀ (E : Type u) [CommRing E] (φ : A →+* E) (γ : Fin m → E),
      (∀ i, φ a * γ i = φ (j i)) → φ a ^ k * eval₂Hom φ γ p = φ e := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, c, fun E _ φ γ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨k, e, h⟩ := hp
    obtain ⟨k', e', h'⟩ := hq
    refine ⟨k + k', a ^ k' * e + a ^ k * e', fun E _ φ γ hγ => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← h E φ γ hγ, ← h' E φ γ hγ]
    ring
  | mul_X p i hp =>
    obtain ⟨k, e, h⟩ := hp
    refine ⟨k + 1, e * j i, fun E _ φ γ hγ => ?_⟩
    rw [map_mul, map_mul, ← h E φ γ hγ, ← hγ i, eval₂Hom_X']
    ring

end FlatteningTheory.Zorn
