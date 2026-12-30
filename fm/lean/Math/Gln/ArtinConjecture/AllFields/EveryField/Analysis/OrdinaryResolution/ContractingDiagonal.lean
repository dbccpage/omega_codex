import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.PositiveDoubleCosets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
noncomputable section
namespace ArtinAllFields.EF.An.OrdinaryResolution
open ArtinSoluble.L Function Filter Topology Matrix
variable {p N q : ℕ} [P : Fact p.Prime] {L : PField p} [FiniteDimensional ℚ_[p] L] {n : Fin N → ℕ}

def ord (n : Fin N → ℕ) (i : Fin N) : ℕ := ∑ j ∈ .Iic i, n j

theorem ord_mono : Monotone (ord n) := fun _ _ h => Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 h)
theorem ord_add (m i) : ord (n + m) i = ord n i + ord m i := Finset.sum_add_distrib
theorem ord_const (k) (i : Fin N) : ord (fun _ => k) i = k * (i + 1) := by simp [ord, mul_comm]

theorem ord_bij : Bijective fun (n : Fin N → ℤ) i => ∑ j ∈ .Iic i, n j := by
  have : IsUnit (Matrix.of fun i j : Fin N => if j ∈ Finset.Iic i then (1 : ℤ) else 0) := by
    rw [isUnit_iff_isUnit_det, det_of_lowerTriangular _ fun i j (h : i < j) => by simpa]; simp
  convert (show Bijective _ from ⟨mulVec_injective_of_isUnit this, mulVec_surjective_iff_isUnit.2 this⟩)
  simp [mulVec, dotProduct, -Finset.mem_Iic]

section
open _root_.ArtinAllFields.Loc.IwahoriGroup₂
variable {F : Type} [NormedField F] {ϖ : Fˣ} {b : GL (Fin N) F}

def diagonalGL₃ (d : Fin N → Fˣ) : GL (Fin N) F := ⟨diagonal (d ·), diagonal fun i => (d i : F)⁻¹, by simp, by simp⟩

variable (ϖ n) in
def tt : GL (Fin N) F := diagonalGL₃ fun i => ϖ ^ ord n i

theorem tt_val : (tt n ϖ).val = diagonal fun i => ϖ.val ^ ord n i := rfl
theorem tt_add (m) : tt (n + m) ϖ = tt n ϖ * tt m ϖ := Units.ext (by simp [tt_val, ord_add, pow_add])

theorem norm_of {i} (h : ‖((tt n ϖ)⁻¹ * b) i i‖ = 1) : ‖b i i‖ = ‖ϖ.val‖ ^ ord n i :=
  ((inv_mul_eq_one₀ (by simp)).1 (by simpa [tt, diagonalGL₃] using h)).symm

variable (h : ∀ x : F, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.val‖)
include h

theorem exists_zpow {x : F} (ne : x ≠ 0) : ∃ v : ℤ, ‖ϖ.val‖ ^ v = ‖x‖ := by
  have pos : 0 < ‖ϖ.val‖ := by simp
  obtain ⟨v, a, b⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 ne) ((one_lt_inv₀ pos).2 ((h _).2 le_rfl))
  rw [_root_.inv_zpow'] at a b
  have := h (x / ϖ.val ^ (-(v + 1)))
  rw [norm_div, norm_zpow, div_lt_one (zpow_pos pos _), div_le_iff₀ (zpow_pos pos _), ← zpow_one_add₀ pos.ne', show 1 + -(v + 1) = -v by ring] at this
  exact ⟨_, (b.eq_of_not_lt (mt this.1 a.not_ge)).symm⟩

theorem exists_geo (_ : IsUltrametricDist F) (_ : ProperSpace F) (tame : Loc.IsTame (Loc.units F)) (J B : Subgroup (GL (Fin N) F)) (hJ : J = Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units F))
    (hB : ∀ {b}, b ∈ B ↔ b.val.BlockTriangular id) (good : ∀ x : GL (Fin N) F, x.val.IsDiag → (Antitone fun i => ‖x i i‖) → IwAux.Good J B x)
    (nh : ∀ O ∈ 𝓝 (1 : GL (Fin N) F), ∃ ε > (0 : ℝ), ∀ x : GL (Fin N) F, (∀ i j, ‖(x.val - 1) i j‖ ≤ ε) → x ∈ O) :
    ∃ γ : Geo (GL (Fin N) F) (Fin N), γ.J = J ∧ γ.B = B ∧ ∀ n, γ.t n = tt n ϖ := by
  subst hJ
  have pos : 0 < ‖ϖ.val‖ := by simp
  have lt := (h _).2 le_rfl
  have mem {x : GL (Fin N) F} (u : x ∈ B) (a : ∀ i j, i < j → ‖x i j‖ ≤ 1) (d : ∀ i, ‖x i i‖ = 1) : x ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units F) := by
    refine (mem_iw' tame).2 ⟨⟨fun i j => ?_, fun i j l => by simp [hB.1 u l]⟩, fun i => ⟨.mk0 (x i i) fun z => by simpa [z] using d i, mem_units.2 (d i), rfl⟩⟩
    obtain l | rfl | l := lt_trichotomy i j
    exacts [a i j l, (d i).le, by simp [hB.1 u l]]
  have dB (d) : diagonalGL₃ d ∈ B := hB.2 (blockTriangular_diagonal _)
  have step (k) {i j : Fin N} (l : i < j) : ‖ϖ.val‖ ^ ord (fun _ => k) j ≤ ‖ϖ.val‖ ^ ord (fun _ => k) i * ‖ϖ.val‖ ^ k := by
    rw [← pow_add, ord_const, ord_const, ← Nat.mul_succ]; exact pow_le_pow_of_le_one pos.le lt.le (Nat.mul_le_mul_left _ (by omega))
  refine ⟨⟨_, Loc.maxCompact _ _, B, (tt · ϖ), isOpen_iw' tame, iwahori_le_maxCompact_of_isTame tame, fun k m u => ?_, fun _ => tt_add,
    fun n => good _ (isDiag_diagonal _) fun i j l => by simpa [tt_val] using pow_le_pow_of_le_one pos.le lt.le (ord_mono l), fun O o => ?_,
    ⟨_, isCompact_maxCompact', fun g => (Cx.BorelIwasawa.iwasawa_loc g).imp fun k m => ⟨m.1, m.1, hB.2 m.2⟩⟩, fun b u => ?_, fun n m j a b => ?_⟩, rfl, rfl, fun _ => rfl⟩
  · have le (i j) := (mem_maxCompact'.1 m i j).1
    exact mem u (fun i j _ => le i j) ((mem_maxCompact_iff_diag ⟨le, fun i j l => by simp [hB.1 u l]⟩).1 m)
  · obtain ⟨ε, e, sub⟩ := nh O o
    obtain ⟨k, sm⟩ := exists_pow_lt_of_lt_one e lt
    refine ⟨fun _ => k, fun j m => ?_⟩
    obtain ⟨b, hb, n, hn, low, rfl⟩ := exists_lower_mul_unip' tame m
    have d := Loc.IwahoriGroup₂.norm_diag tame hb
    have ne (i) : b i i ≠ 0 := fun z => by simpa [z] using d i
    refine ⟨tt (fun _ => k) ϖ * b * (diagonalGL₃ fun i => .mk0 _ (ne i))⁻¹ * (tt (fun _ => k) ϖ)⁻¹, sub _ fun i j => ?_, ?_⟩
    · obtain l | rfl | l := lt_trichotomy i j
      · simp [tt, diagonalGL₃, low i j l, l.ne, e.le]
      · simp [tt, diagonalGL₃, ne, e.le]
      · exact le_trans (by simpa [tt, diagonalGL₃, l.ne', d, mul_inv_le_iff₀' (pow_pos pos _)] using (mul_le_of_le_one_right (by positivity) (((mem_iw' tame).1 hb).1.1 i j)).trans (step k l)) sm.le
    · simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]; exact mul_mem (dB _) (mul_mem (dB _) (hB.2 hn.1))
  · have ne (i) : b i i ≠ 0 := fun z => b.det_ne_zero ((det_of_upperTriangular (hB.1 u)).trans (Finset.prod_eq_zero (Finset.mem_univ i) z))
    choose v hv using fun i => exists_zpow h (ne i)
    obtain ⟨w, rfl⟩ := ord_bij.2 v
    have this (i j) : ∀ᶠ k : ℕ in atTop, (w i).natAbs ≤ k ∧ ‖b i j‖ * ‖ϖ.val‖ ^ k ≤ ‖b i i‖ := (eventually_ge_atTop _).and <|
      ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).const_mul _).eventually_le_const (by simp [ne])
    obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 (this i)).exists
    choose m hm using fun i => Int.eq_ofNat_of_zero_le (a := k + w i) (by have := (hk i i).1; omega)
    have e (i) : ‖ϖ.val‖ ^ ord m i = ‖ϖ.val‖ ^ ord (fun _ => k) i * ‖b i i‖ := by
      simp only [← hv, ← _root_.zpow_natCast, ← zpow_add₀ pos.ne', ord, Nat.cast_sum, ← hm, Finset.sum_add_distrib]
    have f (i j) : ‖((tt m ϖ)⁻¹ * b * tt (fun _ => k) ϖ : GL (Fin N) F) i j‖ = ‖b i j‖ * ‖ϖ.val‖ ^ ord (fun _ => k) j / ‖ϖ.val‖ ^ ord m i := by simp [tt, diagonalGL₃]; ring
    refine ⟨fun _ => k, m, mem (mul_mem (mul_mem (inv_mem (dB _)) u) (dB _)) (fun i j l => ?_) fun i => by rw [f, mul_comm, ← e, div_self (pow_pos pos _).ne']⟩
    rw [f, div_le_one (pow_pos pos _), e]
    grw [step k l, mul_left_comm, (hk i j).2]
  · have le {n m j} (a : j ∈ Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units F)) (b : tt n ϖ * j * (tt m ϖ)⁻¹ ∈ Loc.maxCompact _ _) (i) : ord m i ≤ ord n i := by
      simpa [tt, diagonalGL₃, Loc.IwahoriGroup₂.norm_diag tame a, mul_inv_le_iff₀ (pow_pos pos _), pow_le_pow_iff_right_of_lt_one₀ pos lt] using (mem_maxCompact'.1 b i i).1
    refine Nat.cast_injective.comp_left (ord_bij.1 (funext fun i => ?_))
    simpa [ord] using congrArg (Nat.cast (R := ℤ)) ((le a b i).antisymm' (le (inv_mem a) (by simpa [mul_assoc] using inv_mem b) i))
end

theorem geo {ϖ : Lˣ} (h : IsUnif ϖ q) : ∃ γ : Geo (GL (Fin N) L) (Fin N), γ.J = iwahoriSubgroup₈ L N ∧ γ.B = IwAux.borel₂ N L ∧ ∀ n, γ.t n = tt n ϖ :=
  exists_geo (F := L) h.lt (.of_normedAlgebra ℚ_[p]) (FiniteDimensional.proper ℚ_[p] L) IwAux.tame (iwahoriSubgroup₈ L N) (IwAux.borel₂ N L) IwAux.iwahori_eq_local_iwahori .rfl (fun _ => IwAux.good) fun _ o =>
    let ⟨k, s⟩ := (basis_lev (K := L)).mem_iff.1 o; ⟨(p : ℝ)⁻¹ ^ (k + 1), by have := P.out.pos; positivity, fun _ m => s (mem_lev.2 m)⟩

end ArtinAllFields.EF.An.OrdinaryResolution
