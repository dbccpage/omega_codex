import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.BinomialLemmas
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

namespace WordRingCharacter

variable {p : ℕ}

noncomputable def chi (g w n : ℕ) {A : Type} [CommRing A] (hn : (p : A) ^ n = 0) (hw : 1 ≤ w)
    (z : SL g → A) : SurfaceWordRing p g w n →+* A :=
  SurfaceWordRingMaps.sqLift p g w n (fun i => (p : A) ^ w * z i)
    (fun k e he => by
      have e1 : (e.map fun i => (p : A) ^ w * z i).prod =
          (p : A) ^ (w * e.length) * (e.map z).prod := by
        rw [List.prod_map_mul, List.map_const', List.prod_replicate, ← pow_mul]
      rw [e1, ← mul_assoc, ← pow_add, SquareZeroPowers.pow_zero_of hn _ he, zero_mul])
    (by
      have hs : ∀ c : SL g, (1 + (p : A) ^ w * z c) * truncatedInvOneAdd n ((p : A) ^ w * z c) = 1 := fun c =>
        SurfaceWeightFiltration.truncatedInvOneAdd_mul n _ (by
          rw [mul_pow, ← pow_mul, SquareZeroPowers.pow_zero_of hn _ (by nlinarith), zero_mul])
      unfold SurfaceWordRingMaps.SatisfiesSurfaceRelator
      apply List.prod_eq_one
      intro u hu
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      dsimp only
      calc _ = ((1 + (p : A) ^ w * z (i, true)) * truncatedInvOneAdd n ((p : A) ^ w * z (i, true))) *
            ((1 + (p : A) ^ w * z (i, false)) * truncatedInvOneAdd n ((p : A) ^ w * z (i, false))) := by ring
        _ = 1 := by rw [hs, hs, one_mul])

theorem chi_mk (g w n : ℕ) {A : Type} [CommRing A] (hn : (p : A) ^ n = 0) (hw : 1 ≤ w)
    (z : SL g → A) (P : FreeAlgebra ℤ (SL g)) :
    chi g w n hn hw z (SurfaceWordRing.mk p g w n P) = FreeAlgebra.lift ℤ (fun i => (p : A) ^ w * z i) P :=
  SurfaceWordRingMaps.sqLift_mk _ _ _ _ _ _ _ _

theorem chi_X (g w n : ℕ) {A : Type} [CommRing A] (hn : (p : A) ^ n = 0) (hw : 1 ≤ w)
    (z : SL g → A) (i : SL g) :
    chi g w n hn hw z (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) = (p : A) ^ w * z i :=
  SurfaceWordRingMaps.sqLift_X _ _ _ _ _ _ _ _

variable [Fact p.Prime]

theorem isOpen_zero_mod (k : ℕ) :
    IsOpen {v : ℤ_[p] | PadicInt.toZModPow k v = 0} := by
  let H : AddSubgroup ℤ_[p] := (PadicInt.toZModPow (p := p) k).toAddMonoidHom.ker
  have hH : (H : Set ℤ_[p]) = {v : ℤ_[p] | PadicInt.toZModPow k v = 0} := by
    ext v; simp [H]
  rw [← hH]
  refine AddSubgroup.isOpen_of_mem_nhds H (g := 0) ?_
  refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-(k : ℤ)),
    zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _, ?_⟩
  intro v hv
  have hv' : ‖v‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [Metric.mem_ball, dist_zero_right] at hv; exact hv.le
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow] at hv'
  show v ∈ H
  simpa [H] using hv'

theorem ab_one {g : ℕ} {F : Type} [Group F] (ab : F → (SL g → ℤ_[p]))
    (hadd : ∀ a b, ab (a * b) = ab a + ab b) : ab 1 = 0 := by
  have h := hadd 1 1
  rw [one_mul] at h
  linear_combination -h

noncomputable def uu (hp3 : 3 ≤ p) {A : Type} [CommRing A] {w n : ℕ} (hn : (p : A) ^ n = 0)
    (hw : 1 ≤ w) (y : A) : Aˣ where
  val := 1 + (p : A) ^ w * y
  inv := (1 + (p : A) ^ w * y) ^ (p ^ n - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
    exact SquareZeroPowers.pow_one_eq Fact.out hp3 hw hn y
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
    exact SquareZeroPowers.pow_one_eq Fact.out hp3 hw hn y

theorem val_oneAddPowMulUnit (hp3 : 3 ≤ p) {A : Type} [CommRing A] {w n : ℕ} (hn : (p : A) ^ n = 0)
    (hw : 1 ≤ w) (y : A) : ((uu hp3 hn hw y : Aˣ) : A) = 1 + (p : A) ^ w * y := rfl

theorem oneAddPowMulUnit_pow_prime_pow (hp3 : 3 ≤ p) {A : Type} [CommRing A] {w n : ℕ} (hn : (p : A) ^ n = 0)
    (hw : 1 ≤ w) (y : A) : uu hp3 hn hw y ^ (p ^ n) = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, val_oneAddPowMulUnit, Units.val_one]; exact SquareZeroPowers.pow_one_eq Fact.out hp3 hw hn y)

noncomputable def beta (hp3 : 3 ≤ p) {g : ℕ} {A : Type} [CommRing A] {w n : ℕ}
    (hn : (p : A) ^ n = 0) (hw : 1 ≤ w) (z : SL g → A) {F : Type} [Group F]
    (ab : F → (SL g → ℤ_[p])) (hadd : ∀ a b, ab (a * b) = ab a + ab b) : F →* Aˣ where
  toFun f := ∏ i, uu hp3 hn hw (z i) ^ (PadicInt.toZModPow n (ab f i)).val
  map_one' := by simp [ab_one ab hadd]
  map_mul' a b := by
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hadd, Pi.add_apply, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (oneAddPowMulUnit_pow_prime_pow hp3 hn hw (z i)),
      pow_add]

theorem beta_val (hp3 : 3 ≤ p) {g : ℕ} {A : Type} [CommRing A] {w n : ℕ}
    (hn : (p : A) ^ n = 0) (hw : 1 ≤ w) (z : SL g → A) {F : Type} [Group F]
    (ab : F → (SL g → ℤ_[p])) (hadd : ∀ a b, ab (a * b) = ab a + ab b) (f : F) :
    ((beta hp3 hn hw z ab hadd f : Aˣ) : A) =
      ∏ i, (1 + (p : A) ^ w * z i) ^ (PadicInt.toZModPow n (ab f i)).val := by
  show ((Units.coeHom A) (∏ i, uu hp3 hn hw (z i) ^ (PadicInt.toZModPow n (ab f i)).val)) = _
  rw [map_prod]
  rfl

theorem beta_open (hp3 : 3 ≤ p) {g : ℕ} {A : Type} [CommRing A] {w n : ℕ}
    (hn : (p : A) ^ n = 0) (hw : 1 ≤ w) (z : SL g → A) {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ab : F → (SL g → ℤ_[p])) (hab : Continuous ab)
    (hadd : ∀ a b, ab (a * b) = ab a + ab b) :
    IsOpen ((beta hp3 hn hw z ab hadd).ker : Set F) := by
  let S : Set F := ⋂ i, (fun f => ab f i) ⁻¹' {v : ℤ_[p] | PadicInt.toZModPow n v = 0}
  have hS : IsOpen S := isOpen_iInter_of_finite fun i =>
    (isOpen_zero_mod n).preimage ((continuous_apply i).comp hab)
  have h1S : (1 : F) ∈ S := Set.mem_iInter.2 fun i => by simp [ab_one ab hadd]
  have hSk : S ⊆ (beta hp3 hn hw z ab hadd).ker := fun f hf => by
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have h0 : ∀ i, PadicInt.toZModPow n (ab f i) = 0 := fun i => Set.mem_iInter.1 hf i
    show ∏ i, uu hp3 hn hw (z i) ^ (PadicInt.toZModPow n (ab f i)).val = 1
    simp [h0]
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hS.mem_nhds h1S) hSk)

theorem chi_phi (hp3 : 3 ≤ p) {g w n : ℕ} {A : Type} [CommRing A] (hn : (p : A) ^ n = 0)
    (hn1 : 1 ≤ n) (hw : 1 ≤ w) (z : SL g → A) {F : Type} [Group F] [TopologicalSpace F]
    (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (ab : F → (SL g → ℤ_[p]))
    (hab : Continuous ab) (hadd : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1)
    (φ : F →* (SurfaceWordRing p g w n)ˣ) (hφ : SurfaceMagnusMaps.Good p g w x n φ) (f : F) :
    chi g w n hn hw z ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) =
      ∏ i, (1 + (p : A) ^ w * z i) ^ (PadicInt.toZModPow n (ab f i)).val := by
  have := hF.prop.grp
  let ψ : F →* Aˣ := (Units.map (chi g w n hn hw z).toMonoidHom).comp φ
  have hψ : IsOpen (ψ.ker : Set F) := Subgroup.isOpen_mono (fun f hf => by
    rw [MonoidHom.mem_ker] at hf ⊢
    show Units.map _ (φ f) = 1
    rw [hf, map_one]) hφ.1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have e := ExistUniq.eq x hF.dense ψ (beta hp3 hn hw z ab hadd) hψ
    (beta_open hp3 hn hw z ab hab hadd) (fun i => Units.ext (by
      rw [beta_val]
      show chi g w n hn hw z ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = _
      rw [hφ.2 i, map_add, map_one, chi_X, hx i]
      rw [Finset.prod_eq_single i]
      · simp [ZMod.val_one]
      · intro j _ hj; simp [Pi.single_apply, hj]
      · intro h; exact absurd (Finset.mem_univ i) h))
  have h2 := congrArg (fun h : F →* Aˣ => ((h f : Aˣ) : A)) e
  rw [← beta_val hp3 hn hw z ab hadd f]
  exact h2

end WordRingCharacter
end MagnusRankThree
end PadicSections
