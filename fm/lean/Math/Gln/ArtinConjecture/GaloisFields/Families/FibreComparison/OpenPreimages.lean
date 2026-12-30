import Gln.ArtinConjecture.GaloisFields.Families.ModelReduction.AugmentationIdeal
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelZeroFibreOpenness
open ArtinGalois.Fam ArtinGaloisProofs.CharacterKernelOpenness
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem ext_near' (χ : Arith D) (g : WeightIwasawaAlgebra D c →+* Ql B.p) (hg : IsIwasawaCharacterExtension χ g) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ a : WeightIwasawaAlgebra D c, ‖g a - (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) a : Ql B.p)‖ ≤ θ := by
  obtain ⟨hC, hG, hK⟩ := hg
  obtain ⟨U, hU⟩ := hK 1
  have hp1 : ((B.p : ℝ)⁻¹) ^ 1 < 1 := by
    rw [pow_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)
  have hUμ : ∀ x ∈ U, ‖(χ.μ x : Ql B.p) - 1‖ < 1 := fun x hx => by
    have h := hU (ArtinSoluble.Iwasawa.of c.O x - 1) (by
      rw [← RingHom.mem_ker, ArtinSoluble.Iwasawa.ker_proj]
      exact ArtinSoluble.Iwasawa.of_sub_one_mem_augIdeal hx)
    rw [map_sub, map_one] at h
    refine lt_of_le_of_lt ?_ hp1
    rw [← hG]; exact h
  have hnear : ∀ x : WeightGroup D, ‖(χ.μ x : Ql B.p) - 1‖ < 1 := fun x => by
    obtain ⟨j, hj⟩ := ArtinSoluble.IsFiniteZpModule.exists_pow_mem (p := B.p) U
    have := hUμ _ (hj x)
    rw [map_pow, Units.val_pow_eq_pow_val] at this
    refine root_near (j := j) ?_ this
    have h2 : ‖(χ.μ x : Ql B.p) ^ B.p ^ j‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max ((χ.μ x : Ql B.p) ^ B.p ^ j - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (by linarith) le_rfl)
    rw [norm_pow] at h2
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ B.fp.out.ne_zero)).1 h2
  have : Finite (WeightGroup D ⧸ U.toSubgroup) := inferInstance
  obtain ⟨θ, hb, h1, hθ⟩ := bound_fin (fun q : WeightGroup D ⧸ U.toSubgroup => ‖(χ.μ q.out : Ql B.p) - 1‖)
    (fun q => hnear _) _ hp1
  have h0 : 0 ≤ θ := le_trans (by positivity) hb
  refine ⟨θ, h0, h1, fun a => ?_⟩
  have := Fintype.ofFinite (WeightGroup D ⧸ U.toSubgroup)
  let a' : WeightIwasawaAlgebra D c := ∑ q, algebraMap c.O _ ((ArtinSoluble.Iwasawa.proj U a).coeff q) * ArtinSoluble.Iwasawa.of c.O q.out
  have hz : ArtinSoluble.Iwasawa.proj U (a - a') = 0 := by
    rw [map_sub, sub_eq_zero]
    ext q; simp [a']
  have haug : ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) (a - a') = 0 := by
    have hle : ArtinSoluble.Iwasawa.augIdeal c.O (U : Set (WeightGroup D)) ≤ RingHom.ker (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D)) :=
      ArtinSoluble.Iwasawa.augIdeal_le.2 (by simp)
    have hm := RingHom.mem_ker.2 hz
    rw [ArtinSoluble.Iwasawa.ker_proj] at hm
    exact RingHom.mem_ker.1 (hle hm)
  have e : g a - (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) a : Ql B.p) =
      g (a - a') + (g a' - (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) a' : Ql B.p)) := by
    rw [map_sub, sub_eq_zero] at haug
    rw [haug, map_sub]; ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hU _ hz).trans hb) ?_)
  have e2 : g a' - (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) a' : Ql B.p) =
      ∑ q, ((ArtinSoluble.Iwasawa.proj U a).coeff q : Ql B.p) * ((χ.μ q.out : Ql B.p) - 1) := by
    have hG' : ∀ x : WeightGroup D, g (ArtinSoluble.Iwasawa.of c.O x) = χ.μ x := hG
    simp [a', map_sum, hC, hG', mul_sub, Finset.sum_sub_distrib]
  rw [e2]
  exact sum_le _ _ h0 fun q _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_O _)).trans (hθ q)

theorem ker_small0 (χ : Arith D) (hδ : χ.δ = 1) (g : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) →+* Ql B.p)
    (hW : IsIwasawaCharacterExtension (c := c) χ (g.comp (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)))))
    (hd : ∀ d, g (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) d) = χ.δ (diamondRepresentativeLift d)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ RingHom.ker (ArtinGaloisProofs.GroupRingAugmentation₂.rho D c 0), ‖g x‖ ≤ θ := by
  have : NeZero (B.p ^ 0) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  obtain ⟨θ, h0, h1, hW'⟩ := ext_near' χ _ hW
  refine ⟨θ, h0, h1, fun x hx => ?_⟩
  have := Fintype.ofFinite (DiamondGroupModPow D 0)
  have hs : x = ∑ d, MonoidAlgebra.single d (x.coeff d) := by
    ext d; simp
  have hgs : ∀ d a, g (MonoidAlgebra.single d a) = g.comp (algebraMap _ _) a := fun d a => by
    have h1' : g (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) d) = 1 := by rw [hd, hδ]; rfl
    rw [← mul_one (g.comp (algebraMap _ _) a), ← h1', RingHom.comp_apply, ← map_mul]; simp
  have hrho : ∑ d, (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) (x.coeff d) : Ql B.p) = 0 := by
    have h := RingHom.mem_ker.1 hx
    rw [hs, map_sum] at h
    simp only [ArtinGaloisProofs.GroupRingAugmentation₂.rho_single] at h
    simpa using congrArg (fun o : c.O => (o : Ql B.p)) h
  have e : g x = ∑ d, (g.comp (algebraMap _ _) (x.coeff d) - (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) (x.coeff d) : Ql B.p)) := by
    conv_lhs => rw [hs, map_sum]
    simp only [hgs, Finset.sum_sub_distrib, hrho, sub_zero]
  rw [e]
  exact sum_le _ _ h0 fun d _ => hW' _

theorem openI_comap_rangeRestrict {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hδ : χ.δ = 1) (hEv : EvS χ 0 f0)
    (hle : ∀ a : f0.range, ‖(a : Ql B.p)‖ ≤ 1) (I : ℕ → Ideal f0.range)
    (hI : ∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) (m : ℕ) :
    IsOpenLevelIdeal 0 ((I m).comap f0.rangeRestrict) := by
  have hiff : ∀ (k : ℕ) (x : LevelWeightDiamondAlgebra D c 0), x ∈ (I k).comap f0.rangeRestrict ↔ ‖f0 x‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ k :=
    fun k x => hI k _
  refine (ArtinGaloisProofs.GroupRingAugmentation₂.open_iff D c 0 _).2 ⟨⟨m, (hiff m _).2 ?_⟩, ?_⟩
  · have e : ∀ g : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0) →+* Ql B.p,
        ‖g ((B.p : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) ^ m)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m := fun g => by
      rw [map_pow, norm_pow, map_natCast]
    exact e f0
  obtain ⟨θ, h0, h1, hker⟩ := ker_small0 χ hδ f0 hEv.1 hEv.2
  have hp : 0 < ‖((B.p : ℕ) : Ql B.p)‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) m
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp h1
  exact ⟨k, fun x hx => (hiff m x).2
    ((ball_pow f0 (fun y => hle ⟨_, ⟨y, rfl⟩⟩) _ h0 hker k x hx).trans hk.le)⟩

end ArtinGaloisProofs.LevelZeroFibreOpenness
