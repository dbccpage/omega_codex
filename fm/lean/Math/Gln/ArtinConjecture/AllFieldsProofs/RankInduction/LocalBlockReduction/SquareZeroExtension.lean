import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalBlockTriangular.Ext
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo IsLocalRing

variable {A U D : Type} [CommRing A] [CommRing U] [CommRing D] {n : ℕ}
  (π : PS n A →+* U) (φU : U →+* D)


def J (u : D) (l : PS n A → D) (hl : Fn (φU.comp π) (RingHom.ker π) l) : Ideal (DualNumber (PS n A)) where
  carrier := {z | π z.fst = 0 ∧ φU (π z.snd) + u * l z.fst = 0}
  zero_mem' := by
    refine ⟨by simp, ?_⟩
    have := hl.mul 0 0 (by simp)
    simp only [mul_zero, map_zero, zero_mul] at this
    simp [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, this]
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
    rw [hl.add _ ha.1 _ hb.1]
    linear_combination ha.2 + hb.2
  smul_mem' c z hz := by
    refine ⟨by simp [smul_eq_mul, TrivSqZeroExt.fst_mul, hz.1], ?_⟩
    simp only [smul_eq_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, map_add, map_mul]
    rw [hl.mul _ _ hz.1]
    have k : φU (π z.fst) = 0 := by rw [hz.1, map_zero]
    simp only [RingHom.comp_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul, k, mul_zero, add_zero]
    linear_combination φU (π c.fst) * hz.2

variable {π φU} (u : D) {l : PS n A → D} (hl : Fn (φU.comp π) (RingHom.ker π) l)

abbrev SquareZeroExtensionRing := DualNumber (PS n A) ⧸ J π φU u l hl

theorem J_le : J π φU u l hl ≤ RingHom.ker (π.comp (TrivSqZeroExt.fstHom (PS n A) (PS n A) (PS n A)).toRingHom) :=
  fun z hz => hz.1

def ρ : SquareZeroExtensionRing u hl →+* U := Ideal.Quotient.lift _ _ (J_le u hl)

theorem ρ_mk (z : DualNumber (PS n A)) : ρ u hl (Ideal.Quotient.mk _ z) = π z.fst := rfl

theorem extract (sφ : Function.Surjective φU) (sπ : Function.Surjective π) (s : U →+* SquareZeroExtensionRing u hl) (hs : ∀ y, ρ u hl (s y) = y)
    (hc : ∀ a, s (π (MvPowerSeries.C a)) = Ideal.Quotient.mk _ (TrivSqZeroExt.inl (MvPowerSeries.C a))) :
    ∃ d, Der (φU.comp π) d ∧ (∀ a, d (MvPowerSeries.C a) = 0) ∧ ∀ x, π x = 0 → d x = -u * l x := by
  have ker (e : SquareZeroExtensionRing u hl) (he : ρ u hl e = 0) : ∃ z : PS n A, e = Ideal.Quotient.mk _ (TrivSqZeroExt.inr z) := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective e
    rw [ρ_mk] at he
    obtain ⟨z', hz'⟩ := (sφ.comp sπ) (φU (π w.snd) + u * l w.fst)
    refine ⟨z', Ideal.Quotient.eq.2 ⟨by simpa using he, ?_⟩⟩
    simp only [Function.comp_apply] at hz'
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, sub_zero, map_sub, hz']
    ring
  have inr_eq {z z' : PS n A} (h : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr z) = Ideal.Quotient.mk _ (TrivSqZeroExt.inr z')) :
      φU (π z) = φU (π z') := by
    have := (Ideal.Quotient.eq.1 h).2
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, sub_zero] at this
    have l0 : l 0 = 0 := by simpa using hl.mul 0 0 (by simp)
    rw [map_sub, map_sub, l0, mul_zero, add_zero] at this
    exact sub_eq_zero.1 this
  have hε (x : PS n A) : ρ u hl (s (π x) - Ideal.Quotient.mk _ (TrivSqZeroExt.inl x)) = 0 := by
    rw [map_sub, hs, ρ_mk]; simp
  choose z hz using fun x => ker _ (hε x)
  refine ⟨fun x => φU (π (z x)), ⟨fun x y => ?_, fun x y => ?_⟩, fun a => ?_, fun x hx => ?_⟩
  · have e : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr (z (x + y))) = Ideal.Quotient.mk _ (TrivSqZeroExt.inr (z x + z y)) := by
      have h1 := hz (x + y); have h2 := hz x; have h3 := hz y
      rw [map_add, map_add, TrivSqZeroExt.inl_add, map_add] at h1
      rw [← h1, TrivSqZeroExt.inr_add, RingHom.map_add (Ideal.Quotient.mk _), ← h2, ← h3]; ring
    rw [inr_eq e, map_add, map_add]
  · have e : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr (z (x * y))) =
        Ideal.Quotient.mk _ (TrivSqZeroExt.inr (x * z y + y * z x)) := by
      have hx := hz x; have hy := hz y
      rw [sub_eq_iff_eq_add] at hx hy
      rw [← hz, map_mul, map_mul, hx, hy, TrivSqZeroExt.inl_mul, map_mul]
      have k1 : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr (z x)) * Ideal.Quotient.mk _ (TrivSqZeroExt.inr (z y)) = 0 := by
        rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
      have k2 : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr (z x)) * Ideal.Quotient.mk _ (TrivSqZeroExt.inl y) =
          Ideal.Quotient.mk _ (TrivSqZeroExt.inr (y * z x)) := by
        rw [← map_mul, TrivSqZeroExt.inr_mul_inl]; rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm]
      have k3 : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inl x) * Ideal.Quotient.mk _ (TrivSqZeroExt.inr (z y)) =
          Ideal.Quotient.mk _ (TrivSqZeroExt.inr (x * z y)) := by
        rw [← map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
      rw [TrivSqZeroExt.inr_add, map_add]
      linear_combination k1 + k2 + k3
    rw [inr_eq e]; simp only [map_add, map_mul, RingHom.comp_apply]
  · have e : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr (z (MvPowerSeries.C a))) = Ideal.Quotient.mk _ (TrivSqZeroExt.inr 0) := by
      rw [← hz, hc, sub_self, TrivSqZeroExt.inr_zero, map_zero]
    dsimp only; rw [inr_eq e]; simp
  ·
    obtain ⟨z₀, h₀⟩ := (sφ.comp sπ) (u * l x)
    simp only [Function.comp_apply] at h₀
    have e1 : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inl x) = Ideal.Quotient.mk _ (TrivSqZeroExt.inr z₀) :=
      Ideal.Quotient.eq.2 ⟨by simpa using hx, by simp [h₀]⟩
    have e : Ideal.Quotient.mk (J π φU u l hl) (TrivSqZeroExt.inr (z x)) = Ideal.Quotient.mk _ (TrivSqZeroExt.inr (-z₀)) := by
      rw [← hz, hx, map_zero, e1, zero_sub, TrivSqZeroExt.inr_neg, map_neg]
    dsimp only; rw [inr_eq e, map_neg, map_neg, h₀]; ring
end ArtinAllFieldsProofs.LocalBlockTriangular.Ext

namespace ArtinAllFieldsProofs.LocalBlockTriangular.Ext
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo IsLocalRing
variable {A U D : Type} [CommRing A] [CommRing U] [CommRing D] {n : ℕ}
  {π : PS n A →+* U} {φU : U →+* D} (u : D) {l : PS n A → D} (hl : Fn (φU.comp π) (RingHom.ker π) l)

def ι : PS n A →+* SquareZeroExtensionRing u hl := (Ideal.Quotient.mk _).comp (TrivSqZeroExt.inlHom (PS n A) (PS n A))
def κ (z : PS n A) : SquareZeroExtensionRing u hl := Ideal.Quotient.mk _ (TrivSqZeroExt.inr z)

theorem ι_apply (x : PS n A) : ι u hl x = Ideal.Quotient.mk _ (TrivSqZeroExt.inl x) := rfl
theorem ρ_ι (x : PS n A) : ρ u hl (ι u hl x) = π x := by rw [ι_apply, ρ_mk, TrivSqZeroExt.fst_inl]
theorem ρ_κ (z : PS n A) : ρ u hl (κ u hl z) = 0 := by rw [κ, ρ_mk, TrivSqZeroExt.fst_inr, map_zero]
theorem κ_add (z z' : PS n A) : κ u hl (z + z') = κ u hl z + κ u hl z' := by rw [κ, κ, κ, TrivSqZeroExt.inr_add, map_add]
theorem κ_neg (z : PS n A) : κ u hl (-z) = -κ u hl z := by rw [κ, κ, TrivSqZeroExt.inr_neg, map_neg]
theorem κ_sub (z z' : PS n A) : κ u hl (z - z') = κ u hl z - κ u hl z' := by rw [κ, κ, κ, TrivSqZeroExt.inr_sub, map_sub]
theorem κ_zero : κ u hl (0 : PS n A) = 0 := by rw [κ, TrivSqZeroExt.inr_zero, map_zero]
theorem κ_mul_κ (z z' : PS n A) : κ u hl z * κ u hl z' = 0 := by
  rw [κ, κ, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
theorem ι_mul_κ (x z : PS n A) : ι u hl x * κ u hl z = κ u hl (x * z) := by
  rw [ι_apply, κ, κ, ← map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
theorem κ_mul_ι (x z : PS n A) : κ u hl z * ι u hl x = κ u hl (x * z) := by rw [mul_comm, ι_mul_κ]

theorem l_zero {l' : PS n A → D} (h : Fn (φU.comp π) (RingHom.ker π) l') : l' 0 = 0 := by simpa using h.mul 0 0 (by simp)

variable {u hl}
theorem κ_eq_iff {z z' : PS n A} : κ u hl z = κ u hl z' ↔ φU (π z) = φU (π z') := by
  have l0 := l_zero hl
  constructor
  · intro h
    have := (Ideal.Quotient.eq.1 h).2
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, sub_zero,
      map_sub, l0, mul_zero, add_zero] at this
    exact sub_eq_zero.1 this
  · intro h
    refine Ideal.Quotient.eq.2 ⟨by simp, ?_⟩
    simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, sub_zero,
      map_sub, l0, mul_zero, add_zero, h, sub_self]
theorem κ_eq_zero {z : PS n A} : κ u hl z = 0 ↔ φU (π z) = 0 := by
  rw [← κ_zero (hl := hl) u, κ_eq_iff, map_zero, map_zero]
theorem ι_of_ker {x z : PS n A} (hx : π x = 0) (hz : φU (π z) = u * l x) : ι u hl x = κ u hl z := by
  rw [ι_apply, κ]
  refine Ideal.Quotient.eq.2 ⟨by simpa using hx, ?_⟩
  simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, sub_zero, zero_sub, map_neg, hz]
  ring
theorem decomp (e : SquareZeroExtensionRing u hl) : ∃ x z, e = ι u hl x + κ u hl z := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨w.fst, w.snd, ?_⟩
  rw [ι_apply, κ, ← map_add, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
theorem ker_ρ {e : SquareZeroExtensionRing u hl} (he : ρ u hl e = 0) (sφ : Function.Surjective φU) (sπ : Function.Surjective π) :
    ∃ z, e = κ u hl z := by
  obtain ⟨x, z, rfl⟩ := decomp e
  rw [map_add, ρ_ι, ρ_κ, add_zero] at he
  obtain ⟨z', hz'⟩ := (sφ.comp sπ) (u * l x)
  exact ⟨z' + z, by rw [ι_of_ker he hz', κ_add]⟩
end ArtinAllFieldsProofs.LocalBlockTriangular.Ext

namespace ArtinAllFieldsProofs.LocalBlockTriangular.Ext
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo IsLocalRing
variable {A U D : Type} [CommRing A] [CommRing U] [CommRing D] {n : ℕ}
  {π : PS n A →+* U} {φU : U →+* D} {u : D} {l : PS n A → D} {hl : Fn (φU.comp π) (RingHom.ker π) l}
  (sφ : Function.Surjective φU) (sπ : Function.Surjective π)
include sφ sπ

theorem cancel [IsDomain D] {W : PS n A} (hW : φU (π W) ≠ 0) {e e' : SquareZeroExtensionRing u hl} (h1 : ρ u hl e = ρ u hl e')
    (h2 : ι u hl W * e = ι u hl W * e') : e = e' := by
  obtain ⟨z, hz⟩ := ker_ρ (e := e - e') (by rw [map_sub, h1, sub_self]) sφ sπ
  rw [← sub_eq_zero, hz]
  have : κ u hl (W * z) = 0 := by rw [← ι_mul_κ, ← hz, mul_sub, h2, sub_self]
  rw [κ_eq_zero, map_mul, map_mul] at this
  exact κ_eq_zero.2 ((mul_eq_zero.1 this).resolve_left hW)

theorem div {W xc zc : PS n A} {α u₁ : D} (hzc : φU (π zc) = φU (π W) * α) (hu : u = φU (π W) * u₁) {y : U}
    (hy : π W * y = π xc) : ∃ Y, ρ u hl Y = y ∧ ι u hl W * Y = ι u hl xc + κ u hl zc ∧
      ∃ x z, Y = ι u hl x + κ u hl z ∧ φU (π z) = α - u₁ * l (W * x - xc) := by
  obtain ⟨x, rfl⟩ := sπ y
  obtain ⟨z, hz⟩ := (sφ.comp sπ) (α - u₁ * l (W * x - xc))
  simp only [Function.comp_apply] at hz
  obtain ⟨z₀, h₀⟩ := (sφ.comp sπ) (u * l (W * x - xc))
  simp only [Function.comp_apply] at h₀
  have k : ι u hl (W * x - xc) = κ u hl z₀ := ι_of_ker (by rw [map_sub, map_mul, hy, sub_self]) h₀
  refine ⟨ι u hl x + κ u hl z, by rw [map_add, ρ_ι, ρ_κ, add_zero], ?_, x, z, rfl, hz⟩
  rw [mul_add, ι_mul_κ, ← map_mul, show W * x = xc + (W * x - xc) by ring, map_add, k, add_assoc, ← κ_add]
  congr 1
  rw [κ_eq_iff, map_add, map_add, map_mul, map_mul, h₀, hz, hzc, hu]
  ring
end ArtinAllFieldsProofs.LocalBlockTriangular.Ext

namespace ArtinAllFieldsProofs.LocalBlockTriangular.Ext
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Smo IsLocalRing ArtinSoluble.CA
variable {A U D : Type} [CommRing A] [CommRing U] [CommRing D] {n : ℕ}
  {π : PS n A →+* U} {φU : U →+* D} {u : D} {l : PS n A → D} {hl : Fn (φU.comp π) (RingHom.ker π) l}

theorem one_notMem [Nontrivial U] : (1 : DualNumber (PS n A)) ∉ J π φU u l hl := fun h => by
  have := h.1; simp at this

instance [Nontrivial U] : Nontrivial (SquareZeroExtensionRing u hl) := Ideal.Quotient.nontrivial_iff.2 fun e => one_notMem (e ▸ Submodule.mem_top)

theorem extension_isCompleteNoetherianLocal [IsCNL A] [Nontrivial U] : IsCNL (SquareZeroExtensionRing u hl) := by
  have : IsCNL (PS n A) := inferInstance
  have : IsCNL (DualNumber (PS n A)) := ArtinAllFields.EF.RankInduction₂.FlaggedLoci.isCNL_dualNumber
  exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable (O : Type) [CommRing O] [Algebra O A] [Algebra O U]
example : Algebra O (SquareZeroExtensionRing u hl) := inferInstance

def ρₐ (hπ : ∀ r : O, π (algebraMap O _ r) = algebraMap O U r) : SquareZeroExtensionRing u hl →ₐ[O] U :=
  ⟨ρ u hl, fun r => by
    change ρ u hl (Ideal.Quotient.mk _ (algebraMap O (DualNumber (PS n A)) r)) = _
    rw [ρ_mk]; exact hπ r⟩
end ArtinAllFieldsProofs.LocalBlockTriangular.Ext
