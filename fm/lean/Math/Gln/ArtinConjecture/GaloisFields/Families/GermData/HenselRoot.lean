import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.DegreeOnePlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.DivisibleUnits
import Mathlib.FieldTheory.KummerExtension
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open IntermediateField
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence

theorem fix_root {ar : LocalCorrespondence.ArtinMapFamily} (hA : LocalCorrespondence.IsArt ar) {x : LocalCorrespondence.LF} (w : x.W) {p : ℕ} (hp : p.Prime)
    {ζ : x.K} (hζ : IsPrimitiveRoot ζ p) {z : x.Kb} {a b : x.K} (hz : z ^ p = algebraMap x.K x.Kb a)
    (hb : (ar x w : x.K) = b ^ p) : w.1.1 z = z := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : ∃ a₀ : x.K, a₀ ^ p = a
  · obtain ⟨a₀, rfl⟩ := h
    by_cases h0 : a₀ = 0
    · subst h0
      rw [zero_pow hp.ne_zero, map_zero] at hz
      rw [eq_zero_of_pow_eq_zero hz, map_zero]
    · have h1 : algebraMap x.K x.Kb a₀ ≠ 0 := by simpa using h0
      have hr : (z / algebraMap x.K x.Kb a₀) ^ p = 1 := by
        rw [div_pow, hz, map_pow, div_self (pow_ne_zero _ h1)]
      obtain ⟨k, -, hk⟩ := (hζ.map_of_injective (algebraMap x.K x.Kb).injective).eq_pow_of_pow_eq_one hr
      rw [← map_pow] at hk
      rw [show z = algebraMap x.K x.Kb (ζ ^ k * a₀) by rw [map_mul, hk, div_mul_cancel₀ _ h1], AlgEquiv.commutes]
  · have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C a) :=
      X_pow_sub_C_irreducible_of_prime hp fun c hc => h ⟨c, hc⟩
    have hev : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C a) = 0 := by simp [hz]
    have hmp := minpoly.eq_of_irreducible_of_monic hirr hev (Polynomial.monic_X_pow_sub_C a hp.ne_zero)
    have hint : IsIntegral x.K z := ⟨_, Polynomial.monic_X_pow_sub_C a hp.ne_zero, hev⟩
    let L := x.K⟮z⟯
    have : FiniteDimensional x.K L := IntermediateField.adjoin.finiteDimensional hint
    have hr : Module.finrank x.K L = p := by
      rw [IntermediateField.adjoin.finrank hint, ← hmp, Polynomial.natDegree_X_pow_sub_C]
    have hgen : (x.K⟮AdjoinSimple.gen x.K z⟯ : IntermediateField x.K L) = ⊤ := by
      apply IntermediateField.map_injective L.val
      rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
        IntermediateField.fieldRange_val]
      rfl
    have hK : (primitiveRoots (Module.finrank x.K L) x.K).Nonempty :=
      ⟨ζ, (mem_primitiveRoots (hr ▸ hp.pos)).2 (hr.symm ▸ hζ)⟩
    have h3 : ∃ α : L, α ^ Module.finrank x.K L ∈ Set.range (algebraMap x.K L) ∧ x.K⟮α⟯ = ⊤ :=
      ⟨AdjoinSimple.gen x.K z, ⟨a, Subtype.ext (by rw [hr]; exact hz.symm)⟩, hgen⟩
    obtain ⟨_, _⟩ := ((isCyclic_tfae x.K L hK).out 3 1).1 h3
    have : IsMulCommutative (L ≃ₐ[x.K] L) := IsCyclic.isMulCommutative
    have : IsAbelianGalois x.K L := {}
    exact ((hA x).2.2 L w).2 ⟨algebraMap x.K L b, by rw [hb, Algebra.norm_algebraMap, hr]⟩ z
      (IntermediateField.mem_adjoin_simple_self _ z)

theorem ne_zero_of_surj {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) {M : Type} [CommGroup M] [Finite M] [IsCyclic M]
    (f : M →* Multiplicative (ZMod (p ^ n))) (hf : Function.Surjective f) (t : M)
    (h : PadicInt.toZModPow 1 (((f t).toAdd.val : ℕ) : ℤ_[p]) = 0) : ∃ s, t = s ^ p := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := M)
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hg t)
  have hd : p ^ 1 ∣ p ^ n := pow_dvd_pow p (Nat.one_le_iff_ne_zero.2 hn)
  have key : ∀ m : ℕ, ZMod.castHom hd (ZMod (p ^ 1)) (f (g ^ m)).toAdd = (m : ZMod (p ^ 1)) * ZMod.castHom hd _ (f g).toAdd := by
    intro m
    rw [map_pow, toAdd_pow, nsmul_eq_mul, map_mul, map_natCast]
  have hk : ((k : ZMod (p ^ 1))) * ZMod.castHom hd _ (f g).toAdd = 0 := by
    rw [← key, ZMod.castHom_apply, ← ZMod.natCast_val]
    rw [map_natCast] at h
    exact h
  obtain ⟨u, hu⟩ := hf (Multiplicative.ofAdd 1)
  obtain ⟨j, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hg u)
  have h1 := key j
  rw [hu, toAdd_ofAdd, map_one] at h1
  have hk0 : ((k : ZMod (p ^ 1))) = 0 := by
    calc ((k : ZMod (p ^ 1))) = k * (j * ZMod.castHom hd _ (f g).toAdd) := by rw [← h1, mul_one]
      _ = j * (k * ZMod.castHom hd _ (f g).toAdd) := by ring
      _ = 0 := by rw [hk, mul_zero]
  rw [ZMod.natCast_eq_zero_iff, pow_one] at hk0
  obtain ⟨c, rfl⟩ := hk0
  exact ⟨g ^ c, by rw [← pow_mul, mul_comm]⟩

theorem exists_root {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {p : ℕ}
    (hp : ‖(p : (LocalCorrespondence.lf v).K)‖ = 1) {u y : (LocalCorrespondence.lf v).K} (hu : ‖u‖ = 1) (h : ‖u - y ^ p‖ < 1) :
    ∃ b, u = b ^ p := by
  have hy : ‖y ^ p‖ = 1 := by
    have := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := u) (y := -(y ^ p))
      (by rw [← sub_eq_add_neg]; exact lt_of_lt_of_le (hu.symm ▸ h) (le_max_left _ _))
    rw [norm_neg, hu] at this
    exact this.symm
  have hy0 : y ^ p ≠ 0 := norm_ne_zero_iff.1 (hy.symm ▸ one_ne_zero)
  obtain ⟨s, hs⟩ := ArtinGaloisProofs.CompletionEmbeddingUniformizer.root hp (t := u / y ^ p) (by
    rwa [div_sub_one hy0, norm_div, hy, div_one])
  exact ⟨y * s, by rw [mul_pow, hs, mul_div_cancel₀ _ hy0]⟩

end ArtinGaloisProofs.GermDataExistence
