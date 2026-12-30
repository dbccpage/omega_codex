import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.OpenLevel
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.GroupRingAugmentation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharacterKernelOpenness
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem unit_norm {G : Type} [CommGroup G] (χ : G →* (Ql B.p)ˣ) (h : IsOfFinOrder χ) (g : G) :
    ‖(χ g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h1 : (χ g : Ql B.p) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, he]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 (by rw [← norm_pow, h1, norm_one])

theorem norm_p : ‖(B.p : Ql B.p)‖ < 1 := by
  have h : ‖(algebraMap ℚ_[B.p] (Ql B.p)) (B.p : ℚ_[B.p])‖ = ‖(B.p : ℚ_[B.p])‖ := norm_algebraMap' _ _
  rw [map_natCast] at h
  rw [h]; exact Padic.norm_p_lt_one

theorem mem_int {z : Ql B.p} (h : ‖z‖ ≤ 1) : z ∈ (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring.toSubring := by
  refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
  exact_mod_cast (show ((Valued.v z : NNReal) : ℝ) ≤ 1 from h)

theorem norm_int (y : (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring.toSubring) : ‖(y : Ql B.p)‖ ≤ 1 := by
  have h := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  exact (show ((Valued.v (y : Ql B.p) : NNReal) : ℝ) ≤ 1 by exact_mod_cast h)

theorem norm_O (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := norm_int ⟨_, (Subring.mem_inf.1 o.2).2⟩

theorem root_near {z : Ql B.p} (hz : ‖z‖ ≤ 1) {j : ℕ} (h : ‖z ^ B.p ^ j - 1‖ < 1) : ‖z - 1‖ < 1 := by
  have hy : z - 1 ∈ (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring.toSubring :=
    sub_mem (mem_int hz) (one_mem _)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq B.fp.out (⟨z - 1, hy⟩ :
    (Valued.v : Valuation (Ql B.p) NNReal).valuationSubring.toSubring) 1 j
  have e := congrArg Subtype.val hr
  push_cast at e
  simp only [sub_add_cancel, one_pow, mul_one] at e
  have e' : (z - 1) ^ B.p ^ j = (z ^ B.p ^ j - 1) + -((B.p : Ql B.p) * ((z - 1) * r)) := by rw [e]; ring
  have h2 : ‖(B.p : Ql B.p) * ((z - 1) * r)‖ < 1 := by
    rw [norm_mul]
    have hb : ‖(z - 1) * (r : Ql B.p)‖ ≤ 1 := norm_int ⟨_, mul_mem hy r.2⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb) norm_p
  have h3 : ‖(z - 1) ^ B.p ^ j‖ < 1 := by
    rw [e']
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))
  rw [norm_pow] at h3
  by_contra hc
  exact absurd h3 (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))

theorem bound_fin {ι : Type} [Finite ι] (a : ι → ℝ) (h : ∀ i, a i < 1) (b : ℝ) (hb : b < 1) :
    ∃ θ, b ≤ θ ∧ θ < 1 ∧ ∀ i, a i ≤ θ := by
  have := Fintype.ofFinite ι
  have hne : (Finset.univ.image a ∪ {b}).Nonempty := ⟨b, by simp⟩
  refine ⟨(Finset.univ.image a ∪ {b}).max' hne, Finset.le_max' _ _ (by simp), ?_, fun i => Finset.le_max' _ _ (by simp)⟩
  refine (Finset.max'_lt_iff _ hne).2 fun y hy => ?_
  simp at hy
  rcases hy with rfl | ⟨i, rfl⟩ <;> simp [hb, h]

theorem sum_le {ι : Type} (s : Finset ι) (a : ι → Ql B.p) {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i ∈ s, ‖a i‖ ≤ θ) :
    ‖∑ i ∈ s, a i‖ ≤ θ := by
  induction s using Finset.induction with
  | empty => simpa using hθ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem ext_near (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (g : WeightIwasawaAlgebra D c →+* Ql B.p) (hg : IsIwasawaCharacterExtension χ g) :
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
    refine root_near (j := j) (unit_norm χ.μ hμ x).le ?_
    have := hUμ _ (hj x)
    rwa [map_pow, Units.val_pow_eq_pow_val] at this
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

theorem lev_pow (χ : Arith D) (hL : χ.Lev n) (d : DiamondGroupModPow D n) : (χ.δ (diamondRepresentativeLift d) : Ql B.p) ^ B.p ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, Units.val_eq_one]
  refine Eq.trans (congrArg χ.δ ?_) (hL fun i => ((Multiplicative.toAdd d i).val : ℤ_[B.p]))
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  simp [diamondRepresentativeLift, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
theorem ker_small (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (hL : χ.Lev n)
    (g : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* Ql B.p) (hW : IsIwasawaCharacterExtension (c := c) χ (g.comp (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))))
    (hd : ∀ d, g (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d) = χ.δ (diamondRepresentativeLift d)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ RingHom.ker (ArtinGaloisProofs.GroupRingAugmentation₂.rho D c n), ‖g x‖ ≤ θ := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  obtain ⟨θ₀, h0, h1, hW'⟩ := ext_near χ hμ _ hW
  obtain ⟨θ, hb, h1', hθ⟩ := bound_fin (fun d : DiamondGroupModPow D n => ‖(χ.δ (diamondRepresentativeLift d) : Ql B.p) - 1‖)
    (fun d => root_near (j := n) (unit_norm χ.δ χ.fδ _).le (by rw [lev_pow χ hL d]; simp)) θ₀ h1
  refine ⟨θ, h0.trans hb, h1', fun x hx => ?_⟩
  have := Fintype.ofFinite (DiamondGroupModPow D n)
  have hs : x = ∑ d, MonoidAlgebra.single d (x.coeff d) := by
    ext d; simp
  have hgs : ∀ d a, g (MonoidAlgebra.single d a) = g.comp (algebraMap _ _) a * χ.δ (diamondRepresentativeLift d) := fun d a => by
    rw [← hd d, RingHom.comp_apply, ← map_mul]; simp
  have hrho : ∑ d, (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) (x.coeff d) : Ql B.p) = 0 := by
    have h := RingHom.mem_ker.1 hx
    rw [hs, map_sum] at h
    simp only [ArtinGaloisProofs.GroupRingAugmentation₂.rho_single] at h
    simpa using congrArg (fun o : c.O => (o : Ql B.p)) h
  have e : g x = ∑ d, ((g.comp (algebraMap _ _) (x.coeff d) - (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) (x.coeff d) : Ql B.p)) *
      χ.δ (diamondRepresentativeLift d) + (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D) (x.coeff d) : Ql B.p) * ((χ.δ (diamondRepresentativeLift d) : Ql B.p) - 1)) := by
    conv_lhs => rw [hs, map_sum]
    simp only [hgs, sub_mul, mul_sub, mul_one, sub_add_sub_cancel, Finset.sum_sub_distrib, hrho, sub_zero]
  rw [e]
  refine sum_le _ _ (h0.trans hb) fun d _ => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, unit_norm χ.δ χ.fδ, mul_one]
    exact (hW' _).trans hb
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_O _)).trans (hθ d)

theorem ball_pow {R : Type} [CommRing R] (g : R →+* Ql B.p) (hg : ∀ x, ‖g x‖ ≤ 1) (I : Ideal R) {θ : ℝ} (h0 : 0 ≤ θ)
    (hI : ∀ x ∈ I, ‖g x‖ ≤ θ) : ∀ k, ∀ x ∈ I ^ k, ‖g x‖ ≤ θ ^ k := by
  intro k
  induction k with
  | zero => intro x _; simpa using hg x
  | succ k ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih a ha) (hI b hb) (norm_nonneg _) (pow_nonneg h0 _)
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

end ArtinGaloisProofs.CharacterKernelOpenness

namespace ArtinGalois.Fam
open ArtinGaloisProofs.CharacterKernelOpenness

set_option maxHeartbeats 800000 in
theorem fMOpen_holds : ArtinGalois.Fam.PreimageIdealsOpen := by
  intro B D c n χ f φ hμ _ hL _ _ hEv hle I hI m
  have hiff : ∀ (k : ℕ) (x : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)),
      x ∈ (I k).comap (chS f).rangeRestrict ↔ ‖chS f x‖ ≤ ‖((B.p : ℕ) : DworkFamily.St.Ql B.p)‖ ^ k := fun k x => hI k _
  refine (ArtinGaloisProofs.GroupRingAugmentation₂.open_iff D c n _).2 ⟨⟨m, (hiff m _).2 ?_⟩, ?_⟩
  · have e : ∀ g : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) →+* DworkFamily.St.Ql B.p,
        ‖g ((B.p : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) ^ m)‖ ≤ ‖((B.p : ℕ) : DworkFamily.St.Ql B.p)‖ ^ m := fun g => by
      rw [map_pow, norm_pow, map_natCast]
    exact e (chS f)
  obtain ⟨θ, h0, h1, hker⟩ := ker_small χ hμ hL (chS f) hEv.1.1 hEv.1.2
  have hp : 0 < ‖((B.p : ℕ) : DworkFamily.St.Ql B.p)‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) m
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp h1
  exact ⟨k, fun x hx => (hiff m x).2
    ((ball_pow (chS f) (fun y => hle ⟨_, ⟨y, rfl⟩⟩) _ h0 hker k x hx).trans hk.le)⟩

end ArtinGalois.Fam
