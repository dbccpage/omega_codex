import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Expansion
namespace ArtinSoluble.Expansion
open Finset
variable {ι κ R R' B B' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [CommRing R'] [CommRing B] [CommRing B']

theorem mono_eq_prod (X Y : ι → R) (J : Finset ι) :
    mono X Y J = ∏ i, if i ∈ J then X i else Y i := by
  rw [mono, Finset.prod_ite]; congr 2 <;> ext <;> simp

theorem map_mono (g : R →+* R') (X Y : ι → R) (J : Finset ι) :
    g (mono X Y J) = mono (fun i => g (X i)) (fun i => g (Y i)) J := by simp [mono]

theorem map_form (g : R →+* R') (c : Finset ι → R) (X Y : ι → R) :
    g (form c X Y) = form (fun J => g (c J)) (fun i => g (X i)) (fun i => g (Y i)) := by
  simp [form, mono]

theorem mono_mul (X Y a b : ι → R) (J : Finset ι) :
    mono (fun i => X i * a i) (fun i => Y i * b i) J = mono X Y J * mono a b J := by
  simp only [mono, prod_mul_distrib]; ring

theorem mono_const (t : R) (J : Finset ι) : mono (fun _ => t) (fun _ => t) J = t ^ Fintype.card ι := by
  simp [mono_eq_prod]

theorem mul_form (a : R) (c : Finset ι → R) (X Y : ι → R) :
    a * form c X Y = form (fun J => a * c J) X Y := by
  simp [form, mul_sum, mul_assoc]

theorem form_mul (c : Finset ι → R) (X Y a b : ι → R) :
    form c (fun i => X i * a i) (fun i => Y i * b i) = form (fun J => c J * mono a b J) X Y := by
  simp only [form, mono_mul]; exact sum_congr rfl fun _ _ => by ring

theorem form_smul (c : Finset ι → R) (t : R) (x y : ι → R) :
    form c (fun i => t * x i) (fun i => t * y i) = t ^ Fintype.card ι * form c x y := by
  simp only [form, mono_mul (fun _ => t) (fun _ => t), mono_const, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem form_eq_single (c : Finset ι → R) {X Y : ι → R} (J : Finset ι) (hX : ∀ i ∉ J, X i = 0)
    (hY : ∀ i ∈ J, Y i = 0) : form c X Y = c J * mono X Y J := by
  refine sum_eq_single J (fun I _ hI => ?_) (by simp)
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
    by_contra h; exact hI (Finset.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  rw [mono_eq_prod, prod_eq_zero (mem_univ i), mul_zero]
  split_ifs with h
  · exact hX i (by tauto)
  · exact hY i (by tauto)

theorem form_indicator (c : Finset ι → R) (J : Finset ι) :
    form c (fun i => if i ∈ J then 1 else 0) (fun i => if i ∈ J then 0 else 1) = c J := by
  rw [form_eq_single c J (by simp +contextual) (by simp +contextual), mono_eq_prod, prod_eq_one, mul_one]
  intro i _; split_ifs <;> rfl

theorem form_injective {c c' : Finset ι → R} (h : ∀ x y, form c x y = form c' x y) : c = c' :=
  funext fun J => by rw [← form_indicator c, h, form_indicator]

theorem form_equiv (e : κ ≃ ι) (c : Finset ι → R) (X Y : ι → R) :
    form (fun J => c (J.map e.toEmbedding)) (fun k => X (e k)) (fun k => Y (e k)) = form c X Y := by
  refine Fintype.sum_equiv e.finsetCongr _ _ fun J => ?_
  simp only [Equiv.finsetCongr_apply, mono_eq_prod]
  congr 1
  exact Fintype.prod_equiv e _ _ fun k => by simp

namespace HasExpansion
variable {f : R →+* B} {θ : R} {X Y : ι → R} {D : Finset ι → B}

theorem of_eq (f : R →+* B) {c : Finset ι → R} (h : θ = form c X Y) :
    HasExpansion f θ X Y fun J => f (c J) := ⟨1, c, by simp, by simpa, by simp⟩

theorem map (h : HasExpansion f θ X Y D) (g : B →+* B') :
    HasExpansion (g.comp f) θ X Y fun J => g (D J) := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  exact ⟨s, c, hs.map g, h1, fun J => by simp [h2]⟩

theorem push (h : HasExpansion f θ X Y D) (π : R →+* R') (f' : R' →+* B) (hf : ∀ r, f' (π r) = f r) :
    HasExpansion f' (π θ) (fun i => π (X i)) (fun i => π (Y i)) D := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  exact ⟨π s, fun J => π (c J), by rwa [hf], by rw [← map_mul, h1, map_form], fun J => by simp [hf, h2]⟩

theorem mul_left (h : HasExpansion f θ X Y D) (a : R) :
    HasExpansion f (a * θ) X Y fun J => f a * D J := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  exact ⟨s, fun J => a * c J, hs, by rw [← mul_form, ← h1]; ring, fun J => by simp [h2]; ring⟩

theorem of_mul_left {a : R} (ha : IsUnit (f a)) (h : HasExpansion f (a * θ) X Y fun J => f a * D J) :
    HasExpansion f θ X Y D := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  exact ⟨s * a, c, by simpa using ⟨hs, ha⟩, by rw [← h1]; ring, fun J => by simp [h2]; ring⟩

theorem factor {a b : ι → R} (h : HasExpansion f θ (fun i => X i * a i) (fun i => Y i * b i) D) :
    HasExpansion f θ X Y fun J => D J * f (mono a b J) := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  exact ⟨s, _, hs, h1.trans (form_mul ..), fun J => by simp [h2]; ring⟩

theorem reindex (h : HasExpansion f θ X Y D) (e : κ ≃ ι) :
    HasExpansion f θ (fun k => X (e k)) (fun k => Y (e k)) fun J => D (J.map e.toEmbedding) := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  exact ⟨s, _, hs, h1.trans (form_equiv e ..).symm, fun J => h2 _⟩

theorem exists_eq (h : HasExpansion f θ X Y D) (hf : ∀ r, IsUnit (f r) → IsUnit r) :
    ∃ c, θ = form c X Y ∧ ∀ J, f (c J) = D J := by
  obtain ⟨s, c, hs, h1, h2⟩ := h
  obtain ⟨t, ht⟩ := (hf s hs).exists_left_inv
  refine ⟨fun J => t * c J, by rw [← mul_form, ← h1, ← mul_assoc, ht, one_mul], fun J => ?_⟩
  rw [map_mul, h2, ← mul_assoc, ← map_mul, ht, map_one, one_mul]

end HasExpansion

def Lead (n : ℕ) (a : PowerSeries B) (c : B) : Prop :=
  ∃ b, a = PowerSeries.X ^ n * b ∧ PowerSeries.constantCoeff b = c

namespace Lead
variable {n m : ℕ} {a a' : PowerSeries B} {c c' : B}

theorem coeff (h : Lead n a c) : PowerSeries.coeff n a = c := by
  obtain ⟨b, rfl, rfl⟩ := h
  simpa using PowerSeries.coeff_X_pow_mul b n 0

theorem unique (h : Lead n a c) (h' : Lead n a c') : c = c' := h.coeff.symm.trans h'.coeff

theorem zero (a : PowerSeries B) : Lead 0 a (PowerSeries.constantCoeff a) := ⟨a, by simp, rfl⟩

theorem one (h : PowerSeries.constantCoeff a = 0) : Lead 1 a (PowerSeries.coeff 1 a) := by
  obtain ⟨b, rfl⟩ := PowerSeries.X_dvd_iff.2 h
  exact ⟨b, by simp, by simp⟩

theorem mul (h : Lead n a c) (h' : Lead m a' c') : Lead (n + m) (a * a') (c * c') := by
  obtain ⟨b, rfl, rfl⟩ := h
  obtain ⟨b', rfl, rfl⟩ := h'
  exact ⟨b * b', by ring, by simp⟩

theorem pow (h : Lead n a c) (k : ℕ) : Lead (n * k) (a ^ k) (c ^ k) := by
  obtain ⟨b, rfl, rfl⟩ := h
  exact ⟨b ^ k, by ring, by simp⟩

theorem prod {α : Type*} (s : Finset α) {n : α → ℕ} {a : α → PowerSeries B} {c : α → B}
    (h : ∀ i ∈ s, Lead (n i) (a i) (c i)) : Lead (∑ i ∈ s, n i) (∏ i ∈ s, a i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (1 : PowerSeries B)
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem eval₂ (H : Polynomial B) {z : B} (hz : H.eval z = 0) (h : Lead 1 (a - PowerSeries.C z) c) :
    Lead 1 (H.eval₂ PowerSeries.C a) (c * H.derivative.eval z) := by
  obtain ⟨G, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hz
  have h0 : PowerSeries.constantCoeff a = z := by
    obtain ⟨b, hb, -⟩ := h
    simpa [sub_eq_zero] using congrArg PowerSeries.constantCoeff hb
  have := h.mul (zero (G.eval₂ PowerSeries.C a))
  simpa [Polynomial.hom_eval₂, h0] using this

end Lead

theorem HasExpansion.lead {f : R →+* B} {θ : R} {X Y : ι → R} {D : Finset ι → B}
    (h : HasExpansion f θ X Y D) (F : R →+* PowerSeries B) (hF : ∀ r, PowerSeries.constantCoeff (F r) = f r)
    {x y : ι → B} (hx : ∀ i, Lead 1 (F (X i)) (x i)) (hy : ∀ i, Lead 1 (F (Y i)) (y i)) :
    Lead (Fintype.card ι) (F θ) (form D x y) := by
  obtain ⟨c, h1, h2⟩ := (h.push F _ hF).exists_eq fun r => PowerSeries.isUnit_iff_constantCoeff.2
  choose a ha ha0 using hx
  choose b hb hb0 using hy
  refine ⟨form c a b, ?_, by simp only [map_form, h2, ha0, hb0]⟩
  simp only [h1, ha, hb, pow_one, form_smul]

theorem exists_form (θ : R) (X Y : ι → R) (e : ι → R →+* R)
    (he : ∀ i r, X i ∣ r - e i r) (hX : ∀ i j, j ≠ i → e i (X j) = X j)
    (hY : ∀ i j, j ≠ i → e i (Y j) = Y j) (hc : ∀ i j r, e i (e j r) = e j (e i r))
    (Θ : Finset ι → R) (h0 : Θ ∅ = θ) (hΘ : ∀ I, ∀ i ∉ I, e i (Θ I) = Y i * Θ (insert i I)) :
    ∃ c, θ = form c X Y := by
  have key : ∀ s : Finset ι, ∃ t : Finset ι → Finset ι → R, θ = ∑ J ∈ s.powerset, t J ∅ ∧
      (∀ J I, Disjoint s I → (∏ i ∈ s, if i ∈ J then X i else Y i) ∣ t J I) ∧
      ∀ J I, ∀ i ∉ I, i ∉ s → e i (t J I) = Y i * t J (insert i I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Θ, by simp [h0], by simp, fun _ I i hi _ => hΘ I i hi⟩
    | insert a s ha ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih
      refine ⟨fun J I => if a ∈ J then t (J.erase a) I - e a (t (J.erase a) I) else e a (t J I), ?_, ?_, ?_⟩
      · rw [sum_powerset_insert ha, ← sum_add_distrib]
        refine h1.trans (sum_congr rfl fun J hJ => ?_)
        have : a ∉ J := fun h => ha (mem_powerset.1 hJ h)
        simp [this]
      · intro J I hI
        rw [disjoint_insert_left] at hI
        rw [prod_insert ha]
        by_cases hJ : a ∈ J <;> simp only [hJ, if_true, if_false]
        · obtain ⟨r, hr⟩ := h2 (J.erase a) I hI.2
          have e1 : (∏ i ∈ s, if i ∈ J.erase a then X i else Y i) = ∏ i ∈ s, if i ∈ J then X i else Y i :=
            prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi ha]
          have e2 : e a (∏ i ∈ s, if i ∈ J then X i else Y i) = ∏ i ∈ s, if i ∈ J then X i else Y i := by
            rw [map_prod]
            refine prod_congr rfl fun i hi => ?_
            split_ifs
            exacts [hX _ _ (ne_of_mem_of_not_mem hi ha), hY _ _ (ne_of_mem_of_not_mem hi ha)]
          rw [hr, e1, map_mul, e2, ← mul_sub, mul_comm]
          exact mul_dvd_mul_left _ (he a r)
        · rw [h3 J I a hI.1 ha]
          exact mul_dvd_mul_left _ (h2 _ _ (disjoint_insert_right.2 ⟨ha, hI.2⟩))
      · intro J I i hi his
        rw [mem_insert, not_or] at his
        by_cases hJ : a ∈ J <;>
          simp only [hJ, if_true, if_false, map_sub, hc i a, h3 _ I i hi his.2, map_mul, hY a i his.1, mul_sub]
  obtain ⟨t, h1, h2, -⟩ := key univ
  choose c hc using fun J => h2 J ∅ (by simp)
  refine ⟨c, h1.trans ?_⟩
  rw [powerset_univ]
  exact sum_congr rfl fun J _ => by rw [hc, mono_eq_prod, mul_comm]

end ArtinSoluble.Expansion
