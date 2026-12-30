import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.PowerCongruence

noncomputable section

namespace PadicSections
namespace G

namespace GeoOfGalG

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfGalS

section gen
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

theorem isUnit_yk : IsUnit (yk om q κ Fs Fb) := by
  have hE : IsUnit (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hE
  exact (isUnit_of_mul_isUnit_left hE).map (AdjoinRoot.of _)

theorem pA : algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) (Ideal.Quotient.mk _ (p : ConstructionWittRing om q)) =
    (p : LevelAdjoinRootRing om q κ Fs Fb) := by simp

theorem p_pow : (p : LevelAdjoinRootRing om q κ Fs Fb) ^ κ = 0 := by
  rw [← pA, ← map_pow, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]

end gen

theorem isUnit_of_reduction_mul_eq_one₂ {A K : Type} [CommRing A] [Field K] (p n : ℕ) (rd : A →+* K)
    (hker : ∀ a, rd a = 0 ↔ a ∈ Ideal.span {(p : A)}) (hn : (p : A) ^ n = 0) (a b : A)
    (h : rd a * rd b = 1) : IsUnit a := by
  have h1 : a * b - 1 ∈ Ideal.span {(p : A)} := (hker _).1 (by rw [map_sub, map_mul, h, map_one, sub_self])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  have hnil : IsNilpotent (c * p) := ⟨n, by rw [mul_pow, hn, mul_zero]⟩
  have h2 : IsUnit (a * b) := by
    have h3 := hnil.isUnit_one_add
    rwa [hc, add_sub_cancel] at h3
  exact isUnit_of_mul_isUnit_left h2

theorem pow_eq_of_cong {A : Type} [CommRing A] (p : ℕ) (hp : p.Prime) (n κ : ℕ) (hn1 : 1 ≤ n)
    (a b : A) (hn : (p : A) ^ (κ + 1) = 0) (hab : ∃ c, a - b = p * c) :
    a ^ ((p ^ n) ^ κ) = b ^ ((p ^ n) ^ κ) := by
  obtain ⟨c, hc⟩ := PowerCongruence.power_congruence_holds A p hp a b hab (κ + 1) (by omega)
  rw [Nat.add_sub_cancel, hn, zero_mul] at hc
  have he : (p ^ n) ^ κ = p ^ κ * (p ^ (n - 1)) ^ κ := by
    rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hn1]
  rw [he, pow_mul, pow_mul, sub_eq_zero.mp hc]

theorem glue (hRd : RdK) (hIC : IC) (hIn : PolynomialInGeneratorsOffSupport) (h1 : LiftedRingHomExt) (h2 : TruncatedWittRingHomExt) (h3 : FrobeniusLiftCongruence)
    (h4 : GeoOfGalS.ReductionOfLiftedPolynomial) (h5 : ActEx) : GeoOfGal := by
  intro p _ K _ X _ hX om ha Kt hfd yt Fs tht Fbt hb hgal hKt hres ht hht hP hPs ist b hist hf
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  have : CharP Kt p := charP_of_injective_algebraMap (algebraMap X.k Kt).injective p
  have hp0 : (p : Kt) = 0 := CharP.cast_eq_zero _ _
  choose rd hrd using fun κ => hRd p X.k Kt hKt yt Fs tht Fbt hb om ha (qq X) rfl κ
  have hcomp : ∀ κ a, rd κ (Classical.choose (hf.2 (κ + 1)) a) = rd (κ + 1) a := by
    intro κ
    have hr := Classical.choose_spec (hf.2 (κ + 1))
    have hW := h2 p X.k om (qq X) (κ + 2) rfl Kt hp0
      ((rd κ).comp ((algebraMap _ (LevelAdjoinRootRing om (qq X) (κ + 1) Fs Fbt)).comp (TruncatedWittModel.red _ _ (κ + 1))))
      ((rd (κ + 1)).comp (algebraMap _ _)) (fun a => by
        simp only [RingHom.comp_apply]
        unfold TruncatedWittModel.red
        rw [Ideal.Quotient.factor_mk, (hrd κ).2.2.1, (hrd (κ + 1)).2.2.1])
    have hE := h1 p X.k om (qq X) (κ + 2) Fs Fbt Kt ((rd κ).comp (Classical.choose (hf.2 (κ + 1))))
      (rd (κ + 1)) (fun c => by
        rw [RingHom.comp_apply, hr.1 c]
        exact RingHom.congr_fun hW c)
      (by rw [RingHom.comp_apply, hr.2.1, (hrd κ).1, (hrd (κ + 1)).1])
      (by rw [RingHom.comp_apply, hr.2.2, (hrd κ).2.1, (hrd (κ + 1)).2.1])
    exact fun a => RingHom.congr_fun hE a
  have hrange : ∀ κ, Set.range (rd κ) = {z | ∃ o ∈ integralClosure (Algebra.adjoin X.k {yt}) Kt,
      ∃ m : ℕ, z = (o : Kt) / LinearFactorProduct₃ yt Fs ^ m} := fun κ => by
    rw [(hrd κ).2.2.2.2.1]
    exact hIC p X.k Kt hKt yt Fs tht Fbt hb
  obtain ⟨act, hact⟩ := h5 p X.k Kt hKt yt Fs tht Fbt hb om ha (qq X) rfl hf rd hcomp
    (fun κ => (hrd κ).1) (fun κ => (hrd κ).2.1) (fun κ => (hrd κ).2.2.1) (fun κ => (hrd κ).2.2.2.1)
    hrange
  have hrdh : ∀ κ P, rd κ (hk om (qq X) (κ + 1) Fs Fbt P) =
      MvPolynomial.aeval ![yt, (LinearFactorProduct₃ yt Fs)⁻¹, tht] P := fun κ P =>
    h4 p X.k Kt om (qq X) (κ + 1) Fs Fbt yt tht (rd κ) (hrd κ).1 (hrd κ).2.1 (hrd κ).2.2.1 P
  have hku : ∀ κ i, IsUnit (hk om (qq X) (κ + 1) Fs Fbt (hP i)) := by
    intro κ i
    have hne := (hht i).1
    obtain ⟨P', hP'⟩ := hIn p X.k Kt hKt yt Fs tht Fbt hb (ht i)⁻¹ (inv_ne_zero hne)
      (fun v hv hvS => by rw [map_inv₀, (hht i).2 v hv hvS, inv_one])
    refine isUnit_of_reduction_mul_eq_one₂ p (κ + 1) (rd κ) (hrd κ).2.2.2.1 (p_pow om _ _ _ _) _
      (hk om (qq X) (κ + 1) Fs Fbt P') ?_
    rw [hrdh, hrdh, hPs, hP', mul_inv_cancel₀ hne]
  let hu' : ∀ κ, Idx X.J X.t → (LevelAdjoinRootRing om (qq X) (κ + 1) Fs Fbt)ˣ := fun κ i =>
    if i = ist then (isUnit_yk om (qq X) (κ + 1) Fs Fbt).unit ^ (p ^ b) else (hku κ i).unit
  let hu : ∀ κ, Idx X.J X.t → (LevelAdjoinRootRing om (qq X) κ Fs Fbt)ˣ := fun κ =>
    match κ with
    | 0 => fun _ => 1
    | κ + 1 => hu' κ
  letI := Fintype.ofFinite X.k
  obtain ⟨n, -, hcard⟩ := FiniteField.card X.k p
  have hqn : qq X = p ^ (n : ℕ) := by
    rw [qq, Nat.card_eq_fintype_card, hcard]
  refine ⟨rd, act, hu, fun κ => ?_⟩
  have hpA := pA om (qq X) (κ + 1) Fs Fbt
  refine ⟨hcomp κ, (hrd κ).1, ?_, ?_, hrange κ, ?_, isUnit_yk om _ _ _ _,
    (Classical.choose_spec (hf.1 (κ + 1))).1.2.1, ?_, hact κ, ?_, ?_⟩
  · intro w a hw
    have hwt : w = tk om (qq X) a := by
      unfold tk
      rw [dif_pos (hw ▸ w.2)]
      exact Subtype.ext hw
    rw [hwt]
    exact (hrd κ).2.2.1 a
  · intro a
    simp only [map_natCast]
    exact (hrd κ).2.2.2.1 a
  · intro i a
    simp only [map_natCast]
    exact (hrd κ).2.2.2.2.2 i a
  · intro a
    obtain ⟨c, hc⟩ := h3 p X.k om (qq X) (κ + 1) rfl Fs Fbt _ (Classical.choose_spec (hf.1 (κ + 1))).1 a
    simp only [map_natCast]
    exact Ideal.mem_span_singleton.mpr ⟨c, hc⟩
  · intro i
    show hk om (qq X) (κ + 1) Fs Fbt (hP i) ^ (qq X ^ (κ + 1 - 1)) =
        (hu' κ i : LevelAdjoinRootRing om (qq X) (κ + 1) Fs Fbt) ^ (qq X ^ κ) ∧
      rd κ (hu' κ i : LevelAdjoinRootRing om (qq X) (κ + 1) Fs Fbt) = ht i
    rw [Nat.add_sub_cancel]
    have hpow : qq X ^ κ = (p ^ (n : ℕ)) ^ κ := by rw [hqn]
    by_cases hi : i = ist
    · subst hi
      simp only [hu', if_pos rfl, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      refine ⟨?_, by rw [map_pow, (hrd κ).1, hist]⟩
      rw [hpow]
      refine pow_eq_of_cong p (Fact.out) n κ n.pos _ _ (p_pow om _ _ _ _) ?_
      have hk0 : rd κ (hk om (qq X) (κ + 1) Fs Fbt (hP i) - yk om (qq X) (κ + 1) Fs Fbt ^ (p ^ b)) = 0 := by
        rw [map_sub, hrdh, hPs, map_pow, (hrd κ).1, hist, sub_self]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (((hrd κ).2.2.2.1 _).1 hk0)
      exact ⟨c, hc⟩
    · simp only [hu', if_neg hi, IsUnit.unit_spec]
      refine ⟨?_, by rw [hrdh, hPs]⟩
      trivial
  · show ((hu' κ ist : LevelAdjoinRootRing om (qq X) (κ + 1) Fs Fbt)) = yk om (qq X) (κ + 1) Fs Fbt ^ (p ^ b)
    simp only [hu', if_pos rfl, Units.val_pow_eq_pow_val, IsUnit.unit_spec]

end GeoOfGalG
end G
end PadicSections
