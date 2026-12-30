import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.Annihilation.Projectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCochainsDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.HalvesExchangeDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.SimpleRoot
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open Filter Topology Function Matrix _root_.ArtinAllFields.Cx Lc
open HeckeOperators (put)
open BruhatCochains (localIdele)
attribute [-simp] coe_units_inv
variable {p N : ℕ} {A : Type} [CommRing A]

variable (N A) in
def E : Matrix (Fin N) (Fin N) A := diagonal fun i => if i.1 < N / 2 then 1 else 0

variable (N A) in
theorem E_mul_self₂ : E N A * E N A = E N A := by simp +contextual [E]

def Up (g : Matrix (Fin N) (Fin N) A) : Prop := ∀ i j : Fin N, j.1 < N / 2 → N / 2 ≤ i.1 → g i j = 0

theorem sum_halves (ev : N / 2 + N / 2 = N) (f : Fin N → A) : ∑ i, f i = ∑ i, f (half₁ i) + ∑ i, f (half₂ i) := ((finCongr ev).sum_comp f).symm.trans (Fin.sum_univ_add _)

def Small (g : GL (Fin N) A) : Prop := (g.val.submatrix half₂ half₁).det = 0

theorem Small.mul (ev : N / 2 + N / 2 = N) {g b : GL (Fin N) A} (h : Small g) (u : Up b.val) : Small (g * b) ∧ Small (b * g) := by
  have z (i j) : b.val (half₂ i) (half₁ j) = 0 := u _ _ j.2 le_self_add
  constructor
  · refine .trans (congrArg det ?_) ((det_mul _ (b.val.submatrix half₁ half₁)).trans (mul_eq_zero_of_left h _))
    ext; simp [mul_apply, sum_halves ev, z]
  · refine .trans (congrArg det ?_) ((det_mul (b.val.submatrix half₂ half₂) _).trans (mul_eq_zero_of_right _ h))
    ext; simp [mul_apply, sum_halves ev, z]

theorem Small.exists_proj {F : Type} [NormedField F] (ev : N / 2 + N / 2 = N) {g : GL (Fin N) F} (h : Small g) (l : Fin N → ℕ) :
    ∃ (I : _) (P : Matrix (Fin N) (Fin N) F) (k : IsProj l I P), NotBig I ∧ ∀ x : Fˣ, ∃ u : GL (Fin N) F,
      E N F * (u.val - 1) = u.val - 1 ∧ (u.val - 1) * E N F = 0 ∧ u * line (E_mul_self₂ N F) x * g = g * line k.idem x := by
  obtain ⟨H, one, eq, HH⟩ : ∃ H : Matrix (Fin N) (Fin (N / 2)) F, Hᵀ * H = 1 ∧ H * Hᵀ = E N F ∧ ∀ X : Matrix (Fin N) (Fin N) F, X * H = X.submatrix id half₁ := by
    refine ⟨(1 : Matrix _ _ F).submatrix id half₁, ?_, ?_, fun X => by ext; simp [mul_apply, one_apply]⟩ <;> ext i j
    · simp [mul_apply, one_apply]; simp [half₁, Fin.ext_iff]
    · rw [← one_mul (E N F), mul_apply, mul_apply, sum_halves ev]; simp [E, diagonal_apply, one_apply, half₁, half₂, eq_comm (a := j)]
  obtain ⟨I, T, k, TY, card, off⟩ := exists_isProj l (Y := g⁻¹.val * H) (Z := Hᵀ * g.val) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.val, g.mul_inv, Matrix.one_mul, one])
  obtain ⟨Q, a, b, c⟩ : ∃ Q, E N F * Q = Q ∧ Q * E N F = E N F ∧ g.val * (g⁻¹.val * H * T) = Q * g.val := by
    refine ⟨H * (T * g⁻¹.val), by rw [← eq, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ, one, Matrix.one_mul], ?_, ?_⟩
    · simpa only [← eq, Matrix.mul_assoc, Matrix.one_mul] using congrArg (H * · * Hᵀ) TY
    · simp [← Matrix.mul_assoc]
  generalize g⁻¹.val * H * T = P at k off c
  refine ⟨I, P, k, ⟨by simpa using card, ?_⟩, fun x => ?_⟩
  · by_contra! n
    obtain ⟨v, ne, z⟩ := exists_mulVec_eq_zero_iff.2 h
    have PH : P * H = 0 := by rw [HH]; ext i j; exact off _ _ fun m => (n _ m).not_gt j.2
    have : E N F *ᵥ (g.val * H) *ᵥ v = (g.val * H) *ᵥ v := funext fun i => by
      rw [E, mulVec_diagonal, HH]
      split_ifs with lt; · exact one_mul _
      obtain ⟨j, rfl⟩ : ∃ j, half₂ j = i := ⟨⟨i - N / 2, by omega⟩, Fin.ext (by simp only [half₂]; omega)⟩
      exact (zero_mul _).trans (congrFun z j).symm
    have z : (g.val * H) *ᵥ v = 0 := by rw [← this, ← b, ← mulVec_mulVec, this, mulVec_mulVec, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, PH]; simp
    exact ne (by simpa [← Matrix.mul_assoc, one] using congrArg (Hᵀ *ᵥ g⁻¹.val *ᵥ ·) z)
  have : (g * line k.idem x * g⁻¹ * (line (E_mul_self₂ N F) x)⁻¹).val - 1 = (x.1 - 1) • (Q - E N F) := by
    simp only [sub_eq_iff_eq_add, Units.val_mul, Units.mul_inv_eq_iff_eq_mul]
    simp only [val_line, mul_add, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, b, c, E_mul_self₂]; module
  exact ⟨_, by rw [this]; simp [mul_sub, a, E_mul_self₂], by rw [this]; simp [sub_mul, b, E_mul_self₂], by group⟩

variable {K : Type} [Field K] [NumberField K] {V : Set (Pl K)} {v : Pl K}

theorem map_E : (E N (Af K)).map (ev v) = E N _ := by simp [E]

variable (N V) in
def nilRadicalSubmodule : Submodule (Af K) (Mat K N N) where
  carrier := {t | E N (Af K) * t = t ∧ t * E N (Af K) = 0 ∧ idem V • t = t}
  zero_mem' := by simp
  add_mem' a b := by simp [mul_add, add_mul, a.1, a.2, b.1, b.2]
  smul_mem' r _ a := by simp [a.1, a.2, smul_comm _ r]

theorem rad_mul (s t : nilRadicalSubmodule N V) : s.1 * t.1 = 0 := by rw [← t.2.1, ← mul_assoc, s.2.2.1, zero_mul]

variable (V) in
structure IsParabolicSubgroup (Q : Subgroup (GA K N)) : Prop where
  closed : IsClosed (Q : Set (GA K N))
  borel₂ : BorelIwasawa.borel₂ N K ≤ Q
  up : ∀ g ∈ Q, ∀ v ∈ V, Up (evG v g).val

namespace IsParabolicSubgroup
variable {Q : Subgroup (GA K N)} (h : IsParabolicSubgroup V Q)

def ν : AddChar (nilRadicalSubmodule N V) Q where
  toFun t := ⟨⟨1 + t.1, 1 - t.1, by simp [mul_sub, add_mul, rad_mul], by simp [sub_mul, mul_add, rad_mul]⟩, h.borel₂ <| blockTriangular_one.add fun i j (l : j < i) => by
    have a := congrFun₂ t.2.1 i j
    have b := congrFun₂ t.2.2.1 i j
    simp only [E, diagonal_mul, mul_diagonal] at a b
    by_cases k : i.1 < N / 2
    · rwa [if_pos (by omega), mul_one] at b
    · rwa [if_neg k, zero_mul, eq_comm] at a⟩
  map_zero_eq_one' := Subtype.ext (Units.ext (add_zero _))
  map_add_eq_mul' s t := Subtype.ext (Units.ext (by simp [mul_add, add_mul, rad_mul, add_assoc]))

def α : (Af K)ˣ →* Q := (line (A := Af K) (e := idem V • E N (Af K)) (by rw [smul_mul_smul_comm, idem_sq, E_mul_self₂])).codRestrict Q fun a =>
  h.borel₂ fun i j (l : j < i) => by simp [val_line, E, l.ne']

theorem val_ν (t) : (h.ν t).1.val = 1 + t.1 := rfl
theorem val_α (a) : (h.α a).1.val = 1 + (a.1 - 1) • idem V • E N (Af K) := rfl

theorem α_ν (a t) : h.α a * h.ν t * (h.α a)⁻¹ = h.ν (a.1 • t) := mul_inv_eq_iff_eq_mul.2 <| Subtype.ext <| Units.ext <| by
  simp only [Subgroup.coe_mul, Units.val_mul, val_ν, val_α, Submodule.coe_smul, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, t.2.1, t.2.2]; module

include h in
theorem up' (g : Q) : idem V • (E N (Af K) * (g.1.val * E N (Af K))) = idem V • (g.1.val * E N (Af K)) := mat_ext fun v => by
  simp only [map_idem_smul]
  refine if_ctx_congr .rfl (fun m => ?_) fun _ => rfl
  ext i j
  have : _ → _ → ev v (g.1.val i j) = 0 := h.up g g.2 v m i j
  by_cases a : i.1 < N / 2 <;> by_cases b : j.1 < N / 2 <;> simp [E, a, b, this, ← not_lt]

include h in
theorem mul_mem (g : Q) {t} (m : t ∈ nilRadicalSubmodule N V) : g.1.val * t ∈ nilRadicalSubmodule N V ∧ t * g.1.val ∈ nilRadicalSubmodule N V :=
  ⟨⟨by simpa only [smul_mul_assoc, mul_assoc, m.1, ← mul_smul_comm, m.2.2] using congrArg (· * t) (h.up' g), by rw [mul_assoc, m.2.1, mul_zero], by rw [← mul_smul_comm, m.2.2]⟩,
    by rw [← mul_assoc, m.1], by rw [← m.2.2, mul_assoc, smul_mul_assoc, ← mul_smul_comm, ← h.up', mul_smul_comm, ← mul_assoc, m.2.1]; simp, by rw [← smul_mul_assoc, m.2.2]⟩

theorem cen (a) (g : Q) : ∃ t, h.α a * g = g * h.α a * h.ν t := by
  have m : idem V • (E N (Af K) * g.1.val - g.1.val * E N (Af K)) ∈ nilRadicalSubmodule N V := ⟨by rw [mul_smul_comm, mul_sub, smul_sub, h.up', ← mul_assoc, E_mul_self₂, smul_sub],
    by rw [smul_mul_assoc, sub_mul, smul_sub, mul_assoc, h.up', mul_assoc, E_mul_self₂, sub_self], by rw [smul_smul, idem_sq]⟩
  refine ⟨⟨_, (h.mul_mem (g * h.α a)⁻¹ ((nilRadicalSubmodule N V).smul_mem (a.1 - 1) m)).1⟩, Subtype.ext (Units.ext ?_)⟩
  rw [Subgroup.coe_mul _ (g * _), Units.val_mul, val_ν, mul_add]
  simp only [Subgroup.coe_inv, Units.mul_inv_cancel_left]
  simp only [Subgroup.coe_mul, Units.val_mul, val_α, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module

theorem isRad (p0 : p ≠ 0) : SmoothCohomology.IsRad p h.ν where
  group := ⟨fun U o => by
    rw [nhds_subtype_eq_comap] at o
    obtain ⟨q, n, l⟩ := (hasBasis_cong.comap _).mem_iff.1 o
    have := NeZero.mk n
    exact ⟨⟨(cong q K N).comap Q.subtype, isOpen_cong.preimage continuous_subtype_val⟩, l⟩⟩
  compact := ⟨(cong 1 K N).comap Q.subtype, isOpen_cong.preimage continuous_subtype_val, h.closed.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_cong⟩
  free := .of_isTorsionFree K _
  inj s t e := Subtype.ext (add_left_cancel (a := 1) (congrArg (·.1.val) e))
  normal g t := ⟨⟨_, (h.mul_mem g⁻¹ (h.mul_mem g t.2).1).2⟩, Subtype.ext (Units.ext (by simp [val_ν, mul_add, add_mul]))⟩
  deep U o := by
    have c : Continuous h.ν := continuous_induced_rng.2 (Units.continuous_iff.2 ⟨continuous_const.add continuous_subtype_val, continuous_const.sub continuous_subtype_val⟩)
    have i : IsInducing h.ν := .of_comp (g := fun g => g.1.val - 1) c (by fun_prop) (by simp only [comp_def, val_ν, add_sub_cancel_left]; exact ⟨rfl⟩)
    have := (c.comp (continuous_const_smul (algebraMap K (Af K) (p : K)⁻¹))).tendsto' 0 1 (by simp) o
    rw [i.nhds_eq_comap, h.ν.map_zero_eq_one] at this
    exact (mem_comap.1 this).imp fun U' k => ⟨k.1, fun t m => ⟨_, k.2 m, by
      rw [← Nat.cast_smul_eq_nsmul K]; simp [p0]⟩⟩

theorem alpha_localIdele_eq_put (hv : v ∈ V) (x) : (h.α (localIdele v x)).1 = put v (line (E_mul_self₂ N (v.adicCompletion K)) x) := ga_ext fun w => Units.ext <| by
  rw [val_evalGL, val_α, Matrix.map_add _ (map_add _), Matrix.map_smul' _ _ _ (map_mul _), map_idem_smul, map_E, map_sub, ← val_evalUnits]
  obtain rfl | n := eq_or_ne w v <;> simp [*, val_line]

theorem exists_nu_eq_put (hv : v ∈ V) {u : GL (Fin N) (v.adicCompletion K)} (a : E N (v.adicCompletion K) * (u.val - 1) = u.val - 1) (b : (u.val - 1) * E N (v.adicCompletion K) = 0) :
    ∃ t, (h.ν t).1 = put v u := by
  refine ⟨⟨(put v u).val - 1, ?_, ?_, ?_⟩, Units.ext (add_sub_cancel _ _)⟩ <;> refine mat_ext fun w => ?_ <;>
    simp only [Matrix.map_mul, map_idem_smul, Matrix.map_sub _ (map_sub _), map_E, ← val_evalGL] <;> obtain rfl | n := eq_or_ne w v <;> simp [*]

theorem shrink : ∃ c : ℕ → (Af K)ˣ, ∀ t, ∀ᶠ n in atTop, (h.α (c n) * h.ν t * (h.α (c n))⁻¹).1 ∈ cong 1 K N := by
  choose c e using show ∀ n : ℕ, IsUnit (n.factorial : Af K) from fun n => by simpa using ((Nat.cast_ne_zero (R := K)).2 n.factorial_ne_zero).isUnit.map (algebraMap K (Af K))
  have k : Continuous fun t => (h.ν t).1 := Units.continuous_iff.2 ⟨continuous_const.add continuous_subtype_val, continuous_const.sub continuous_subtype_val⟩
  refine ⟨c, fun t => ?_⟩
  simp only [α_ν, e]
  exact ((k.tendsto _).comp ((ArtinSoluble.Z.K.Ad.tendsto_factorial (k := K)).smul_const t)).eventually_mem ((isOpen_cong (p := 1)).mem_nhds (by simp))

end IsParabolicSubgroup
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
