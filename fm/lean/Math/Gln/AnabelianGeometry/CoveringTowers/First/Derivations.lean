import Gln.AnabelianGeometry.CoveringTowers.First.Points
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Derivation
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Rigidity

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix Iwasawa

section Constants

variable {O H ι : Type} [CommRing O] [IsDomain O] (γ : H → O →+* O)

theorem exists_eq_natCast_mul [UniqueFactorizationMonoid O] (hinj : ∀ e, Function.Injective (γ e))
    (hγ : ∀ a, (∀ e, a ∣ γ e a) → IsUnit a ∨ a = 0) (hres : ∀ a : O, ∃ n : ℕ, ¬IsUnit (a - n))
    (a b : O) (hb : b ≠ 0) (h : ∀ e, γ e a * b = a * γ e b) : ∃ n : ℕ, a = n * b := by
  obtain ⟨b, a, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors b hb a
  obtain ⟨hc, hb⟩ := mul_ne_zero_iff.1 hb
  have h' (e) : γ e a * b = a * γ e b :=
    mul_left_cancel₀ (mul_ne_zero hc ((map_ne_zero_iff _ (hinj e)).2 hc)) (by
      have := h e
      simp only [map_mul] at this
      linear_combination this)
  have hu := (hγ b fun e => hab.dvd_of_dvd_mul_left (Dvd.intro_left _ (h' e))).resolve_right hb
  obtain ⟨a, rfl⟩ := hu.dvd (a := a)
  have ha (e) : γ e a = a := (hu.mul (hu.map (γ e))).mul_left_cancel (by
    have := h' e
    rw [map_mul] at this
    linear_combination this)
  obtain ⟨n, hn⟩ := hres a
  exact ⟨n, by linear_combination c * b * (hγ (a - n) fun e => by simp [ha]).resolve_left hn⟩

theorem exists_natCast_relation [Fintype ι]
    (hγ : ∀ a b : O, b ≠ 0 → (∀ e, γ e a * b = a * γ e b) → ∃ n : ℕ, a = n * b) {V : Set (ι → O)}
    (hV : ∀ e, ∀ v ∈ V, ∃ w ∈ V, γ e ∘ w = v) {c : ι → O} (hc : c ≠ 0) (h : ∀ v ∈ V, c ⬝ᵥ v = 0) :
    ∃ n : ι → ℕ, (∃ i, (n i : O) = 1) ∧ ∀ v ∈ V, (fun i => (n i : O)) ⬝ᵥ v = 0 := by
  obtain ⟨c, ⟨hc, h⟩, hmin⟩ := (InvImage.wf (fun c : ι → O => Function.support c)
    wellFounded_lt).has_min {c | c ≠ 0 ∧ ∀ v ∈ V, c ⬝ᵥ v = 0} ⟨c, hc, h⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have key (e) : c i • γ e ∘ c - γ e (c i) • c = 0 := by
    by_contra hne
    refine hmin _ ⟨hne, fun v hv => ?_⟩ ⟨fun j hj h0 => hj (by simp [h0]),
      fun hs => hs hi (by simp [mul_comm])⟩
    obtain ⟨w, hw, rfl⟩ := hV e v hv
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, h _ hv, ← RingHom.map_dotProduct, h w hw]
    simp
  choose n hn using fun j => hγ (c j) (c i) hi fun e => by
    simpa [sub_eq_zero, mul_comm] using congrFun (key e) j
  refine ⟨n, ⟨i, (mul_eq_right₀ hi).1 (hn i).symm⟩, fun v hv => mul_left_cancel₀ (a := c i) hi ?_⟩
  rw [mul_zero, ← h v hv, ← smul_eq_mul, ← smul_dotProduct]
  exact congrArg (· ⬝ᵥ v) (funext fun j => (mul_comm _ _).trans (hn j).symm)

end Constants

variable {p g : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T]

variable (p T) in
abbrev Reduced : Type := Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}

variable (p T) in
abbrev reduce : Iwasawa p T →+* Reduced p T := Ideal.Quotient.mk _

theorem reduce_eq_zero {a : Iwasawa p T} : reduce p T a = 0 ↔ (p : Iwasawa p T) ∣ a :=
  Ideal.Quotient.eq_zero_iff_dvd _ _

def linearForm {ι : Type} [Fintype ι] (b : T ≃ₜ* Multiplicative (ι → ℤ_[p])) (c : ι → ℤ_[p]) :
    T →ₜ* Multiplicative ℤ_[p] where
  toFun x := .ofAdd (c ⬝ᵥ (b x).toAdd)
  map_one' := by simp
  map_mul' := by simp
  continuous_toFun := continuous_ofAdd.comp
    (continuous_const.dotProduct (continuous_toAdd.comp (map_continuous b)))

@[simp]
theorem toAdd_linearForm {ι : Type} [Fintype ι] (b : T ≃ₜ* Multiplicative (ι → ℤ_[p])) (c : ι → ℤ_[p])
    (x : T) : (linearForm b c x).toAdd = c ⬝ᵥ (b x).toAdd := rfl

variable (ρ : FullRepresentation p g E) {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])}
  {α : E → T →ₜ* T} (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd)

include hα in
theorem map_inv_map (e : E) (a : Iwasawa p T) : Iwasawa.map p (α e⁻¹) (Iwasawa.map p (α e) a) = a := by
  rw [← matrixHom_eq b (hα e), ← matrixHom_eq b (hα e⁻¹), ← map_matrixHom_mul, ← map_mul,
    inv_mul_cancel, map_one, map_matrixHom_one]

include hα in
theorem map_map_inv (e : E) (a : Iwasawa p T) : Iwasawa.map p (α e) (Iwasawa.map p (α e⁻¹) a) = a := by
  simpa using map_inv_map ρ hα e⁻¹ a

include hα in
theorem comp_linearForm (c : Fin g ⊕ Fin g → ℤ_[p]) (e : E) :
    (linearForm b c).comp (α e) = linearForm b (c ᵥ* ρ.hom e) :=
  ContinuousMonoidHom.ext fun x => Multiplicative.toAdd.injective (by simp [hα, dotProduct_mulVec])

variable [IsFree p T]

theorem reduce_algebraMap (c : ℤ_[p]) :
    reduce p T (algebraMap ℤ_[p] _ c) = ZMod.castHom dvd_rfl _ (PadicInt.toZMod c) := by
  obtain ⟨n, d, rfl⟩ := exists_eq_natCast_add c
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero (Reduced p T) p, zero_mul]

variable (b) in
def gradient (a : Iwasawa p T) (i : Fin g ⊕ Fin g) : Reduced p T :=
  reduce p T (derivation (linearForm b (Pi.single i 1)) a)

theorem reduce_derivation (c : Fin g ⊕ Fin g → ℤ_[p]) (a : Iwasawa p T) :
    reduce p T (derivation (linearForm b c) a) =
      (fun i => ZMod.castHom dvd_rfl _ (PadicInt.toZMod (c i))) ⬝ᵥ gradient b a := by
  rw [derivation_eq_sum _ .univ c (fun i => linearForm b (Pi.single i 1))
    (fun x => by simp only [toAdd_linearForm, single_one_dotProduct]; rfl), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, reduce_algebraMap]; rfl

include hα in
theorem exists_derivation_of_relation {S : Set (Iwasawa p T)}
    (hS : ∀ e, ∀ a ∈ S, Iwasawa.map p (α e) a ∈ S) {c : Fin g ⊕ Fin g → Reduced p T} (hc : c ≠ 0)
    (h : ∀ a ∈ S, c ⬝ᵥ gradient b a = 0) : ∃ D : Derivation ℤ_[p] (Iwasawa p T) (Iwasawa p T),
      (∃ a, IsUnit (D a)) ∧ ∀ a ∈ S, (p : Iwasawa p T) ∣ D a := by
  have : IsLocalHom (reduce p T) := .of_surjective _ Ideal.Quotient.mk_surjective
  let r := (PadicInt.toZMod.mapMatrix.toMonoidHom.comp ρ.hom.toMonoidHom).toHomUnits
  let γ (e : r.ker) : Reduced p T →+* Reduced p T :=
    Ideal.quotientMap _ (Iwasawa.map p (α e)).toRingHom (by simp [Ideal.span_le])
  have hγ (e a) : γ e (reduce p T a) = reduce p T (Iwasawa.map p (α e) a) := rfl
  have hinj (e) : Function.Injective (γ e) := Function.LeftInverse.injective (g := γ e⁻¹) <|
    Ideal.Quotient.mk_surjective.forall.2 fun a => congrArg (reduce p T) (map_inv_map ρ hα e a)
  have hunit : ∀ a, (∀ e, a ∣ γ e a) → IsUnit a ∨ a = 0 := by
    refine Ideal.Quotient.mk_surjective.forall.2 fun a ha => ?_
    refine (IsVirtuallyStable.of_finiteIndex ρ hα r.ker fun e he _ => ?_).isUnit_or_dvd.imp
      (·.map _) reduce_eq_zero.2
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective.exists.1 (ha ⟨e, he⟩)
    obtain ⟨v, hv⟩ := reduce_eq_zero.1 (show reduce p T (Iwasawa.map p (α e) a - a * u) = 0 by
      rwa [map_sub, map_mul, sub_eq_zero])
    suffices Ideal.span {a, (p : Iwasawa p T)} ≤ .comap (Iwasawa.map p (α e)) (.span {a, ↑p}) from
      fun _ h => this h
    refine Ideal.span_le.2 (Set.pair_subset ?_ ?_)
    · exact Ideal.mem_span_pair.2 ⟨u, v, by linear_combination -hv⟩
    · exact Ideal.subset_span (by simp)
  have hres : ∀ a : Reduced p T, ∃ n : ℕ, ¬IsUnit (a - n) := by
    refine Ideal.Quotient.mk_surjective.forall.2 fun a => ?_
    obtain ⟨n, d, hd⟩ := exists_eq_natCast_add (augmentation p T a)
    exact ⟨n, fun hu => (mem_maximalIdeal_iff_dvd (a := a - (n : Iwasawa p T))).2 (by simp [hd])
      (.of_map (reduce p T) _ (by simpa using hu))⟩
  have hgrad (e : r.ker) (a) : γ e ∘ gradient b a = gradient b (Iwasawa.map p (α e) a) := by
    have he : (ρ.hom e).map PadicInt.toZMod = 1 := congrArg Units.val e.2
    funext i
    simp only [Function.comp_apply, gradient]
    rw [derivation_map, ← hγ, comp_linearForm ρ hα, reduce_derivation, reduce_derivation]
    simp only [RingHom.map_vecMul, he, vecMul_one, Function.comp_apply]
  obtain ⟨n, ⟨i, hi⟩, hn⟩ := exists_natCast_relation γ (exists_eq_natCast_mul γ hinj hunit hres)
    (V := gradient b '' S) (fun e => Set.forall_mem_image.2 fun a ha =>
      ⟨_, ⟨_, hS e.1⁻¹ a ha, rfl⟩, by rw [hgrad, map_map_inv ρ hα]⟩) hc (Set.forall_mem_image.2 h)
  refine ⟨derivation (linearForm b fun i => n i), ⟨of p (b.symm (.ofAdd (Pi.single i 1))), ?_⟩,
    fun a ha => reduce_eq_zero.1 ?_⟩
  · rw [derivation_of, Algebra.smul_def]
    exact .mul (.of_map (reduce p T) _ (by simp [hi])) (isUnit_of _)
  · simpa only [reduce_derivation, map_natCast] using hn _ ⟨a, ha, rfl⟩

variable (b) in
theorem exists_relation_of_derivation {L : Type} [Field L] [Algebra (Reduced p T) L]
    [IsFractionRing (Reduced p T) L] {D : L →+ L} (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    (h0 : D ≠ 0) : ∃ c : Fin g ⊕ Fin g → Reduced p T, c ≠ 0 ∧
      ∀ a, D (algebraMap _ L (reduce p T a)) = 0 → c ⬝ᵥ gradient b a = 0 := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p T) p
  obtain ⟨u, hu⟩ : ∃ u : Fin g ⊕ Fin g → L, ∀ a, D (algebraMap _ L (reduce p T a)) =
      ∑ i, algebraMap _ L (gradient b a i) * u i := by
    let π := (algebraMap _ L).comp (reduce p T)
    let _ := π.toAlgebra
    exact ⟨_, apply_eq_sum_derivation_smul (IsBasis.of_equiv b)
      (ξ := fun i => linearForm b (Pi.single i 1)) (fun i j => by simp [Pi.single_apply, eq_comm])
      (M := L) (by simp) (D.comp π.toAddMonoidHom) fun a c => (congrArg D (map_mul π a c)).trans (hD _ _)⟩
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Reduced p T)) u
  choose c hc using hs
  have key (a) : algebraMap _ L (c ⬝ᵥ gradient b a) =
      algebraMap _ L s.1 * D (algebraMap _ L (reduce p T a)) := by
    simp only [dotProduct, map_sum, map_mul, hc, hu, Finset.mul_sum, Algebra.smul_def]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨c, ?_, fun a ha => IsFractionRing.injective _ L (by rw [key, ha, mul_zero, map_zero])⟩
  rintro rfl
  have hz : ∀ a : Reduced p T, D (algebraMap _ L a) = 0 := Ideal.Quotient.mk_surjective.forall.2 fun a =>
    (IsLocalization.map_units L s).mul_right_eq_zero.1 (by rw [← key, zero_dotProduct, map_zero])
  refine h0 (AddMonoidHom.ext fun x => ?_)
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors (Reduced p T)) x
  have := congrArg D ht
  rw [hD, hz, hz, mul_zero, zero_add] at this
  exact (IsLocalization.map_units L t).mul_right_eq_zero.1 this

end MainClauses.AnabelianReciprocity.Tower.First
