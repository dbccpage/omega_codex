import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.First

open PowerSeries Iwasawa

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] (ξ η : T →ₜ* Multiplicative ℤ_[p])

variable (p) in
theorem isBasis_padicInt : IsBasis p fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]) :=
  ⟨{ toFun := fun x => .ofAdd fun _ => x.toAdd
     invFun := fun x => .ofAdd (x.toAdd ())
     map_mul' := fun _ _ => rfl
     continuous_toFun := continuous_ofAdd.comp (continuous_pi fun _ => continuous_toAdd)
     continuous_invFun := continuous_ofAdd.comp ((continuous_apply ()).comp continuous_toAdd) },
    fun _ => rfl⟩

variable (p) in
def lineReduction : Iwasawa p (Multiplicative ℤ_[p]) →+* (ZMod p)⟦X⟧ := (isBasis_padicInt p).reduction

theorem lineReduction_of_one : lineReduction p (of p (.ofAdd 1)) = 1 + X :=
  (isBasis_padicInt p).reduction_of ()

theorem dvd_of_mem_augmentationIdeal {a : Iwasawa p (Multiplicative ℤ_[p])}
    (h : a ∈ augmentationIdeal p _) : of p (.ofAdd 1) - 1 ∣ a := by
  rwa [← (isBasis_padicInt p).span_of_sub_one, Set.range_const, Ideal.mem_span_singleton] at h

def point : Iwasawa p T →+* (ZMod p)⟦X⟧ := (lineReduction p).comp (Iwasawa.map p ξ).toRingHom

theorem point_of (x : T) : point ξ (of p x) = lineReduction p (of p (ξ x)) :=
  congrArg (lineReduction p) (map_of ξ x)

theorem point_map (f : T' →ₜ* T) (a : Iwasawa p T') :
    point ξ (Iwasawa.map p f a) = point (ξ.comp f) a :=
  congrArg (lineReduction p) (Iwasawa.map_map ξ f a)

theorem point_p : point ξ p = 0 := by
  rw [map_natCast, ← map_natCast C, ZMod.natCast_self, map_zero]

theorem exists_eq_natCast_add (c : ℤ_[p]) : ∃ (n : ℕ) (d : ℤ_[p]), c = n + p * d := by
  have h := PadicInt.sub_zmodRepr_mem c
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨d, hd⟩ := h
  exact ⟨c.zmodRepr, d, by rw [← hd]; ring⟩

theorem point_algebraMap (c : ℤ_[p]) : point ξ (algebraMap ℤ_[p] _ c) = C (PadicInt.toZMod c) := by
  obtain ⟨n, d, rfl⟩ := exists_eq_natCast_add c
  rw [map_add, map_add, map_mul, map_mul, map_natCast _ p, point_p]
  simp

theorem constantCoeff_point (a : Iwasawa p T) :
    constantCoeff (point ξ a) = PadicInt.toZMod (augmentation p T a) := by
  have h : X ∣ point ξ (a - algebraMap ℤ_[p] _ (augmentation p T a)) := by
    have := map_dvd (lineReduction p) (dvd_of_mem_augmentationIdeal
      ((augmentation_map ξ _).trans (sub_augmentation_mem a)))
    rwa [map_sub, lineReduction_of_one, map_one, add_sub_cancel_left] at this
  rwa [X_dvd_iff, map_sub, map_sub, point_algebraMap, constantCoeff_C, sub_eq_zero] at h

theorem exists_point_of_sub_one (x : T) :
    ∃ c, point ξ (of p x - 1) = X * c ∧ constantCoeff c = PadicInt.toZMod (ξ x).toAdd := by
  obtain ⟨c, hc⟩ : X ∣ point ξ (of p x - 1) := by simp [X_dvd_iff, constantCoeff_point, augmentation_of]
  refine ⟨c, hc, ?_⟩
  obtain ⟨n, d, h⟩ := exists_eq_natCast_add (ξ x).toAdd
  have hx : ξ x = .ofAdd 1 ^ n * .ofAdd d ^ p := Multiplicative.toAdd.injective (by simp [h])
  have hd : constantCoeff (lineReduction p (of p (.ofAdd d))) = 1 := by
    simpa [point_of, augmentation_of] using constantCoeff_point (.id _) (of p (.ofAdd d))
  have h1 := congrArg (coeff 1) hc
  rw [map_sub, point_of, hx, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h1
  rw [← h1, h]
  simp [lineReduction_of_one, coeff_one_mul, coeff_one_pow, hd]

theorem eventually_pow_dvd_point [IsFree p T] (m : ℕ) :
    ∀ᶠ a in nhds (0 : Iwasawa p T), X ^ m ∣ point ξ a := by
  have h : IsLocalRing.maximalIdeal (Iwasawa p T) ≤ (Ideal.span {X}).comap (point ξ) := fun a ha => by
    obtain ⟨d, hd⟩ := mem_maximalIdeal_iff_dvd.1 ha
    simp [Ideal.mem_span_singleton, X_dvd_iff, constantCoeff_point, hd]
  filter_upwards [(isOpen_maximalIdeal_pow p T m).mem_nhds (zero_mem _)] with a ha
  have := Ideal.le_comap_pow _ m (Ideal.pow_right_mono h m ha)
  rwa [Ideal.span_singleton_pow, Ideal.mem_comap, Ideal.mem_span_singleton] at this

theorem eq_zero_of_forall_X_pow_dvd {R : Type*} [CommRing R] {f : R⟦X⟧} (h : ∀ n, X ^ n ∣ f) : f = 0 :=
  ext fun n => X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self

theorem point_mul_eq_zero_of_plane [IsFree p T] (i j : Multiplicative ℤ_[p] →ₜ* T)
    (hij : ∀ x, i (ξ x) * j (η x) = x) (hi : ∀ z, η (i z) = 1) (hj : ∀ z, ξ (j z) = 1 ∧ η (j z) = z)
    {a : Iwasawa p T} (h : ∀ n, point (ξ * η ^ p ^ (n + 1)) a = 0) : point (ξ * η) a = 0 := by
  have : CharP (ZMod p)⟦X⟧ p := charP_of_injective_ringHom C_injective p
  set y := of p (j (.ofAdd 1)) - 1
  have hy (n : ℕ) : point (ξ * η ^ p ^ n) y = X ^ p ^ n := by
    simp [y, point_of, hj, lineReduction_of_one, add_pow_char_pow]
  have hdvd (a : Iwasawa p T) : a - Iwasawa.map p (i.comp ξ) a ∈ Ideal.span {y} := by
    refine Iwasawa.induction_on (P := fun a => a - Iwasawa.map p (i.comp ξ) a ∈ Ideal.span {y}) a
      ((isClosed_ideal _).preimage
        (continuous_id.sub (continuous_ringHom (Iwasawa.map p (i.comp ξ)).toRingHom)))
      (fun x => ?_) fun a b ha hb => ?_
    · have := (map_dvd (Iwasawa.map p j) (dvd_of_mem_augmentationIdeal
        (of_sub_one_mem (η x)))).mul_left (of p (i (ξ x)))
      simp only [map_sub, map_of, map_one, mul_sub, mul_one, ← map_mul, hij] at this
      rwa [Ideal.mem_span_singleton, map_of]
    · rw [map_add, add_sub_add_comm]
      exact add_mem ha hb
  refine eq_zero_of_forall_X_pow_dvd fun m => ?_
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.1 (hdvd a)
    have key (n : ℕ) : point (ξ * η ^ p ^ n) a - point (ξ.comp (i.comp ξ)) a =
        X ^ p ^ n * point (ξ * η ^ p ^ n) a' := by
      rw [← hy, ← map_mul, ← ha', map_sub, point_map]
      congr 3
      ext x
      simp [hi]
    have h0 : point (ξ.comp (i.comp ξ)) a = 0 := eq_zero_of_forall_X_pow_dvd fun n => by
      have := key (n + 1)
      rw [h, zero_sub] at this
      rw [← dvd_neg, this]
      exact (pow_dvd_pow _ (n.le_succ.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)).mul_right _
    simp only [h0, sub_zero] at key
    have h1 := key 0
    simp only [pow_zero, pow_one] at h1
    rw [h1, pow_succ']
    exact mul_dvd_mul_left _ (ih fun n =>
      (mul_eq_zero.1 ((key (n + 1)).symm.trans (h n))).resolve_left (pow_ne_zero _ X_ne_zero))

theorem point_mul_eq_zero {a : Iwasawa p T} (h : ∀ n, point (ξ * η ^ p ^ (n + 1)) a = 0) :
    point (ξ * η) a = 0 := by
  have : IsFree p (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) := IsFree.of_equiv_pi (ι := Fin 2)
    { (Homeomorph.finTwoArrow (X := ℤ_[p])).symm with
      map_mul' := fun _ _ => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) }
  have e (m : ℕ) : point (ContinuousMonoidHom.fst _ _ * ContinuousMonoidHom.snd _ _ ^ m)
      (Iwasawa.map p (ξ.prod η) a) = point (ξ * η ^ m) a := by
    rw [point_map]
    congr 2
    ext x
    simp
  have h1 := e 1
  simp only [pow_one] at h1
  rw [← h1]
  exact point_mul_eq_zero_of_plane _ _ (.inl _ _) (.inr _ _) (by simp) (by simp) (by simp)
    fun n => (e _).trans (h n)

end MainClauses.AnabelianReciprocity.Tower.First
