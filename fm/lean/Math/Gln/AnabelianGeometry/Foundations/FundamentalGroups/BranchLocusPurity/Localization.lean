import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CyclotomicCharacter
noncomputable section
open Classical Polynomial IsLocalRing Topology
namespace PadicSections.G.FunctionFieldLanglands.PurityLocalization
open LocalSystemEquidistribution SpecializationOpenStabilizer
variable {A : Type} [CommRing A] [IsDomain A]
theorem mult (x : FractionFieldClosure A) : ∃ (y : A) (t : Ab A), algebraMap A (FractionFieldClosure A) y ≠ 0 ∧ algebraMap A (FractionFieldClosure A) y * x = t := by
  obtain ⟨y, h, e⟩ := (isAlgebraic_fractionField_closure.1 x).exists_integral_multiple
  exact ⟨y, ⟨_, e⟩, (map_ne_zero_iff _ inj).2 h, (Algebra.smul_def _ _).symm⟩
theorem fin {U : Set (FractionFieldGaloisGroup A)} (hU : U ∈ 𝓝 1) : ∃ T : Finset (Ab A), ∀ h : FractionFieldGaloisGroup A, (∀ t ∈ T, h t = t) → h ∈ U := by
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  let b := Module.finBasis (FractionRing A) E
  choose y t h1 h2 using fun i => mult (b i).1
  refine ⟨Finset.univ.image t, fun h hh => hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)⟩
  have : h.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i => by
    have := hh _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
    rw [← h2, map_mul, galois_apply_algebraMap] at this
    exact mul_left_cancel₀ (h1 i) this
  exact LinearMap.congr_fun this ⟨x, hx⟩
theorem act (g : FractionFieldGaloisGroup A) (x : Ab A) : ∃ y : Ab A, g x = y := ⟨⟨g x, IsIntegral.map (g.restrictScalars A).toAlgHom x.2⟩, rfl⟩
theorem sep (t : Ab A) : ∃ d : Ab A, d ≠ 0 ∧ ∀ (g : FractionFieldGaloisGroup A) (y : Ab A), g t = y → y ≠ t → y - t ∣ d := by
  have hf : (Subtype.val ⁻¹' (minpoly (FractionRing A) t.1).rootSet (FractionFieldClosure A) : Set (Ab A)).Finite := (rootSet_finite _ _).preimage Subtype.val_injective.injOn
  refine ⟨∏ y ∈ hf.toFinset.erase t, (y - t), Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (Finset.ne_of_mem_erase hy),
    fun g y e h => Finset.dvd_prod_of_mem (fun y => y - t) (Finset.mem_erase.2 ⟨h, hf.mem_toFinset.2 ?_⟩)⟩
  rw [Set.mem_preimage, mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)), ← e, aeval_algHom_apply, minpoly.aeval, map_zero]
theorem loc {κ : Type} [Field κ] (ph : Ab A →+* κ) {l : ℕ} (hl : (l : κ) ≠ 0) (g : FractionFieldGaloisGroup A) (hg : ∀ x y : Ab A, g x = y → ph y = ph x) :
    ∃ S : Subring (FractionFieldClosure A), IsLocalRing S ∧ (∀ y, y ^ l ∈ S → y ∈ S) ∧ (∀ t : Ab A, t.1 ∈ S) ∧ (∀ t : Ab A, ph t ≠ 0 → t.1⁻¹ ∈ S) ∧
      ∀ y ∈ S, y⁻¹ ∈ S → g (y ^ l) = y ^ l → g y = y := by
  have nz : ∀ t : Ab A, ph t ≠ 0 → t.1 ≠ 0 := fun t h e => h (by rw [show t = 0 from Subtype.ext e, map_zero])
  have nm : ∀ {a b}, ph a ≠ 0 → ph b ≠ 0 → ph (a * b) ≠ 0 := fun h h' => by rw [map_mul]; exact mul_ne_zero h h'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show l ≠ 0 by rintro rfl; simp at hl)
  let S : Subring (FractionFieldClosure A) :=
    { carrier := {x | ∃ a b : Ab A, ph b ≠ 0 ∧ x * b = a}
      one_mem' := ⟨1, 1, by simp, one_mul _⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      mul_mem' := fun ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩ => ⟨a * a', b * b', nm h h', by push_cast; rw [← e, ← e']; ring⟩
      add_mem' := fun ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩ => ⟨a * b' + a' * b, b * b', nm h h', by push_cast; rw [← e, ← e']; ring⟩
      neg_mem' := fun ⟨a, b, h, e⟩ => ⟨-a, b, h, by push_cast; rw [← e]; ring⟩ }
  have un : ∀ (x : S) (a b : Ab A), ph a ≠ 0 → x.1 * b = a → IsUnit x := fun x a b h e => by
    have x0 : x.1 ≠ 0 := left_ne_zero_of_mul (e ▸ nz a h)
    exact IsUnit.of_mul_eq_one ⟨x.1⁻¹, b, a, h, by rw [← e, inv_mul_cancel_left₀ x0]⟩ (Subtype.ext (mul_inv_cancel₀ x0))
  refine ⟨S, .of_isUnit_or_isUnit_one_sub_self fun x => ?_, fun y ⟨a, b, h, e⟩ => ⟨⟨y * b, IsIntegral.of_pow m.succ_pos ?_⟩, b, h, rfl⟩, fun t => ⟨t, 1, by simp, by simp⟩,
    fun t h => ⟨1, t, h, inv_mul_cancel₀ (nz t h)⟩, fun y ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩ q => ?_⟩
  · obtain ⟨a, b, h, e⟩ := x.2
    by_cases h0 : ph a = 0
    · exact Or.inr (un _ (b - a) b (by simpa [h0] using h) (by push_cast; rw [← e]; ring))
    · exact Or.inl (un _ a b h0 e)
  · rw [show (y * b) ^ m.succ = (a * b ^ m : Ab A) by push_cast; rw [← e, Nat.succ_eq_add_one]; ring]; exact Subtype.property _
  · by_cases y0 : y = 0
    · simp [y0]
    have h1 : ph a ≠ 0 := left_ne_zero_of_mul (b := ph a') (by
      rw [← map_mul, show a * a' = b * b' from Subtype.ext (by push_cast; rw [← e, ← e']; field_simp)]; exact nm h h')
    have h2 : (g y / y) ^ (m + 1) = 1 := by rw [div_pow, ← map_pow, q, div_self (pow_ne_zero _ y0)]
    let z : Ab A := ⟨g y / y, IsIntegral.of_pow m.succ_pos (h2 ▸ isIntegral_one)⟩
    obtain ⟨ga, h3⟩ := act g a
    obtain ⟨gb, h4⟩ := act g b
    have h5 : z * (a * gb) = ga * b := Subtype.ext (by
      change g y / y * (a * gb) = ga * b
      rw [← h3, ← h4, ← e, map_mul]; field_simp)
    have h6 := congrArg ph h5
    rw [map_mul, map_mul, map_mul, hg _ _ h3, hg _ _ h4, mul_eq_right₀ (mul_ne_zero h1 h)] at h6
    have := PushforwardCyclotomicCharacter.root ph hl (a := z) (b := 1) (Subtype.ext h2) (one_pow _) (by rw [h6, map_one])
    exact (div_eq_one_iff_eq y0).1 (congrArg Subtype.val this)
theorem nice {ka : Type} [Field ka] [Algebra ka A] {a : A} (h : Nice ka A a) {b : A} (hb : b ≠ 0) : Nice ka A (a * b) := by
  refine ⟨mul_ne_zero h.1 hb, h.2.1, ?_⟩
  have := h.2.2
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h.1
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hle
  have : IsIntegrallyClosed (Localization.Away (algebraMap A (Localization.Away a) b)) := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors ((map_ne_zero_iff _ (IsLocalization.injective (Localization.Away a) hle)).2 hb))
  have := IsLocalization.Away.mul' (Localization.Away a) (Localization.Away (algebraMap A (Localization.Away a) b)) a b
  exact .of_equiv (IsLocalization.algEquiv (Submonoid.powers (a * b)) (Localization.Away (algebraMap A (Localization.Away a) b)) _).toRingEquiv
end PadicSections.G.FunctionFieldLanglands.PurityLocalization
