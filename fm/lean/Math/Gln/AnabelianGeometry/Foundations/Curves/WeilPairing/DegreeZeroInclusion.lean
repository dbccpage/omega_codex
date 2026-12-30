import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.TateModuleCoordinates

noncomputable section
open Classical

namespace PadicSections.G.WeilPairingTateCoordinates
open PadicSections.B PadicSections.G.ProLSectionsOverRationals PadicSections.G.ArtinSchreierPicard

variable {l : ℕ} [hl : Fact l.Prime] {K F : Type} [Field K] [Field F] [Algebra K F]

def io : PicardZero K F →+ Pic K F :=
  QuotientAddGroup.map _ _ (DegreeZeroDivisors K F).subtype (fun D hD => by
    rw [AddSubgroup.mem_comap]; exact (AddSubgroup.mem_addSubgroupOf).1 hD)

theorem degreeZeroInclusion_mk (D : DegreeZeroDivisors K F) : io (QuotientAddGroup.mk D : PicardZero K F) = QuotientAddGroup.mk (D : HDiv K F) := rfl

theorem io_injective₅ : Function.Injective (io (K := K) (F := F)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [degreeZeroInclusion_mk, QuotientAddGroup.eq_zero_iff] at hx
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_addSubgroupOf.2 hx

theorem io_pic0_push (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ K F) (y : PicardZero K F) :
    io (PicardZero.push hd s y) = Pic.push s (io y) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
  rfl

theorem tors (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) [IsAlgClosed K] (hF : IsFunField K F) (x : Pic K F) (n : ℕ)
    (hn : 0 < n) (hx : n • x = 0) : ∃ y, io y = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hx
  have h0 := hDeg K F hF _ hx
  have h1 : degHom K F D = 0 := by
    have h2 : degHom K F (n • D) = 0 := h0
    rw [map_nsmul, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hn.ne')
  exact ⟨QuotientAddGroup.mk ⟨D, AddMonoidHom.mem_ker.2 h1⟩, rfl⟩

theorem lne : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hl.out.ne_zero

theorem dvd_of (x : ℤ_[l]) (n : ℕ) (h : ‖(x : ℚ_[l]) / (l : ℚ_[l]) ^ n‖ ≤ 1) :
    ∃ y : ℤ_[l], x = (l : ℤ_[l]) ^ n * y :=
  ⟨⟨_, h⟩, by
    apply Subtype.ext
    change (x : ℚ_[l]) = ((l : ℤ_[l]) ^ n : ℤ_[l]) * ((x : ℚ_[l]) / (l : ℚ_[l]) ^ n)
    rw [PadicInt.coe_pow, PadicInt.coe_natCast, mul_div_cancel₀ _ (pow_ne_zero _ lne)]⟩

theorem of_dvd (x y : ℤ_[l]) (n : ℕ) (h : x = (l : ℤ_[l]) ^ n * y) :
    ‖(x : ℚ_[l]) / (l : ℚ_[l]) ^ n‖ ≤ 1 := by
  rw [h, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
    mul_div_cancel_left₀ _ (pow_ne_zero _ lne)]
  exact y.2

theorem coe_smul {m : ℕ} (n : ℕ) (v : Fin m → ℚ_[l]) (i : Fin m) : (n • v) i = (n : ℚ_[l]) * v i := by
  rw [Pi.smul_apply, nsmul_eq_mul]



def q {w : ℕ} (u : Fin w → ℤ_[l]) (n : ℕ) : Fin w → ℚ_[l] := fun i => (u i : ℚ_[l]) / (l : ℚ_[l]) ^ n

theorem q_smul {w : ℕ} (u : Fin w → ℤ_[l]) (n : ℕ) : (l ^ n) • q u n = fun i => (u i : ℚ_[l]) := by
  funext i
  rw [coe_smul, q, Nat.cast_pow, mul_div_cancel₀ _ (pow_ne_zero _ lne)]

theorem q_succ {w : ℕ} (u : Fin w → ℤ_[l]) (n : ℕ) : l • q u (n + 1) = q u n := by
  funext i
  rw [coe_smul, q, q, pow_succ]
  have key : ∀ x : ℚ_[l], (l : ℚ_[l]) * (x / ((l : ℚ_[l]) ^ n * l)) = x / (l : ℚ_[l]) ^ n := fun x => by
    have := lne (l := l); field_simp
  exact key _

theorem q_tors (T : PicardTorsionBasis l K F) (u : Fin T.w → ℤ_[l]) (n : ℕ) : (l ^ n) • T.b (q u n) = 0 := by
  rw [← map_nsmul, q_smul]
  exact (T.ker _).2 fun i => (u i).2

section T
variable (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) [IsAlgClosed K] (hF : IsFunField K F) (T : PicardTorsionBasis l K F)

def el (u : Fin T.w → ℤ_[l]) (n : ℕ) : PicardZero K F :=
  Classical.choose (tors hDeg hF (T.b (q u n)) (l ^ n) (pow_pos hl.out.pos n) (q_tors T u n))

theorem io_el_eq_b (u : Fin T.w → ℤ_[l]) (n : ℕ) : io (el hDeg hF T u n) = T.b (q u n) :=
  Classical.choose_spec (tors hDeg hF (T.b (q u n)) (l ^ n) (pow_pos hl.out.pos n) (q_tors T u n))

theorem el_mem_pic0Tors_and_smul_succ (u : Fin T.w → ℤ_[l]) (n : ℕ) :
    el hDeg hF T u n ∈ Pic0Tors K F (l ^ n) ∧ l • el hDeg hF T u (n + 1) = el hDeg hF T u n := by
  refine ⟨?_, ?_⟩
  · change (l ^ n) • el hDeg hF T u n = 0
    apply io_injective₅
    rw [map_nsmul, io_el_eq_b, q_tors, map_zero]
  · apply io_injective₅
    rw [map_nsmul, io_el_eq_b, io_el_eq_b, ← map_nsmul, q_succ]

def ps : (Fin T.w → ℤ_[l]) →+ TateMod K F l where
  toFun u := ⟨fun n => el hDeg hF T u n, el_mem_pic0Tors_and_smul_succ hDeg hF T u⟩
  map_zero' := by
    apply Subtype.ext; funext n; apply io_injective₅
    change io (el hDeg hF T 0 n) = io 0
    rw [io_el_eq_b, map_zero]
    have : q (0 : Fin T.w → ℤ_[l]) n = 0 := by funext i; simp [q]
    rw [this, map_zero]
  map_add' u v := by
    apply Subtype.ext; funext n; apply io_injective₅
    change io (el hDeg hF T (u + v) n) = io (el hDeg hF T u n + el hDeg hF T v n)
    rw [map_add, io_el_eq_b, io_el_eq_b, io_el_eq_b, ← map_add]
    congr 1
    funext i; simp [q, add_div]

theorem ps_apply (u : Fin T.w → ℤ_[l]) (n : ℕ) : io ((ps hDeg hF T u).1 n) = T.b (q u n) := io_el_eq_b hDeg hF T u n

theorem ps_zero_iff (u : Fin T.w → ℤ_[l]) (n : ℕ) :
    (ps hDeg hF T u).1 n = 0 ↔ ∀ i, ∃ y : ℤ_[l], u i = (l : ℤ_[l]) ^ n * y := by
  rw [← io_injective₅.eq_iff, map_zero, ps_apply, T.ker]
  exact ⟨fun h i => dvd_of _ n (h i), fun h i => by obtain ⟨y, hy⟩ := h i; exact of_dvd _ y n hy⟩

theorem ps_inj : Function.Injective (ps hDeg hF T) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  funext i
  apply PadicSections.V.padicInt_eq_of_forall_toZModPow_eq
  intro n
  have h := (ps_zero_iff hDeg hF T u n).1 (by rw [hu]; rfl) i
  rw [(PadicSections.V.exists_eq_pow_mul_iff_toZModPow_eq_zero _ n).1 h]
  simp

end T

end PadicSections.G.WeilPairingTateCoordinates
