import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.FiniteCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open Cv.WhittakerUnfolding
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {a b : ℕ}

variable (O b) in
def IntegralPreimageLattice (c : GL (Fin a) K) : AddSubgroup (Matrix (Fin a) (Fin b) K) where
  carrier := {w | ∀ i j, (c.val * w) i j ∈ O}
  zero_mem' := fun i j => by simp
  add_mem' := fun h h' i j => by rw [Matrix.mul_add]; exact add_mem (h i j) (h' i j)
  neg_mem' := fun h i j => by rw [Matrix.mul_neg]; exact neg_mem (h i j)

theorem mem_integralPreimageLattice {c : GL (Fin a) K} {w} : w ∈ IntegralPreimageLattice O b c ↔ ∀ i j, (c.val * w) i j ∈ O := Iff.rfl

theorem integralPreimageLattice_le_mul {h : GL (Fin a) K} (hh : Lo.Int O h) (c) : IntegralPreimageLattice O b c ≤ IntegralPreimageLattice O b (h * c) := fun w hw i j => by
  rw [Units.val_mul, Matrix.mul_assoc, Matrix.mul_apply]; exact sum_mem fun l _ => mul_mem (hh _ _) (hw _ _)

theorem integralPreimageLattice_mul_of_mem_kg {h : GL (Fin a) K} (hh : h ∈ Lo.IntegralGeneralLinearSubgroup O a) (c) : IntegralPreimageLattice O b (h * c) = IntegralPreimageLattice O b c :=
  le_antisymm (by simpa using integralPreimageLattice_le_mul (b := b) (mem_Kg_iff_integral_and_inv_integral.1 hh).2 (h * c)) (integralPreimageLattice_le_mul (mem_Kg_iff_integral_and_inv_integral.1 hh).1 c)

theorem relIndex_integralPreimageLattice_mul_right (x y g : GL (Fin a) K) : (IntegralPreimageLattice O b (x * g)).relIndex (IntegralPreimageLattice O b (y * g)) = (IntegralPreimageLattice O b x).relIndex (IntegralPreimageLattice O b y) := by
  let f : Matrix (Fin a) (Fin b) K →+ Matrix (Fin a) (Fin b) K := AddMonoidHom.mk' (g.val * ·) (Matrix.mul_add _)
  have e : ∀ x, IntegralPreimageLattice O b (x * g) = (IntegralPreimageLattice O b x).comap f := fun x => by
    ext w; simp [mem_integralPreimageLattice, f, Matrix.mul_assoc]
  have s : Function.Surjective f := fun w => ⟨g⁻¹.val * w, by
    show g.val * (g⁻¹.val * w) = w
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩
  rw [e, e, AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective s]

theorem relIndex_integralPreimageLattice_neg_single (hu : Cv.WhittakerUnfolding.IsUniformizerOfValuationSubring O π) (i : Fin a) :
    (IntegralPreimageLattice O b (Lo.pw π (-Pi.single i 1))).relIndex (IntegralPreimageLattice O b (1 : GL (Fin a) K)) = Nat.card (Lo.κ O) ^ b := by
  have m : ∀ w : IntegralPreimageLattice O b (1 : GL (Fin a) K), ∀ i j, w.1 i j ∈ O := fun w => by simpa using mem_integralPreimageLattice.1 w.2
  let r : IntegralPreimageLattice O b (1 : GL (Fin a) K) →+ (Fin b → Lo.κ O) := AddMonoidHom.mk'
    (fun w j => IsLocalRing.residue O ⟨_, m w i j⟩) fun y y' => funext fun j => by
      rw [Pi.add_apply, ← map_add]; rfl
  have s : Function.Surjective r := fun y => by
    choose z hz using fun j => IsLocalRing.residue_surjective (y j)
    exact ⟨⟨Matrix.of fun _ j => z j, fun _ j => by simp⟩, funext hz⟩
  have k : (IntegralPreimageLattice O b (Lo.pw π (-Pi.single i 1))).addSubgroupOf _ = r.ker := by
    ext w
    have : w ∈ r.ker ↔ ∀ j, O.valuation (w.1 i j) < 1 :=
      funext_iff.trans (forall_congr' fun p => (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _))
    rw [this, AddSubgroup.mem_addSubgroupOf, mem_integralPreimageLattice]
    simp only [uniformizerDiagonal_val₃, Matrix.diagonal_mul, ← hu _]
    refine ⟨fun h j => by simpa [div_eq_inv_mul] using h i j, fun h l j => ?_⟩
    by_cases e : l = i
    · subst e; simpa [div_eq_inv_mul] using h j
    · simpa [e] using m w l j
  rw [AddSubgroup.relIndex, k, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 s, AddSubgroup.card_top, Nat.card_fun]
  simp

theorem integral_torusPow_iff (hu : Cv.WhittakerUnfolding.IsUniformizerOfValuationSubring O π) {α : Fin a → ℤ} : Lo.Int O (Lo.pw π α) ↔ ∀ i, 0 ≤ α i := by
  refine ⟨fun h i => by simpa [uniformizerDiagonal_val₃, hu.zpow] using h i i, fun h i j => ?_⟩
  rw [uniformizerDiagonal_val₃, Matrix.diagonal_apply]
  split_ifs
  · exact (hu.zpow _).2 (h i)
  · exact zero_mem _

theorem relIndex_integralPreimageLattice_torusPow (hu : Cv.WhittakerUnfolding.IsUniformizerOfValuationSubring O π) (n : ℕ) : ∀ α : Fin a → ℤ, (∀ i, 0 ≤ α i) → ∑ i, α i = n →
    (IntegralPreimageLattice O b (1 : GL (Fin a) K)).relIndex (IntegralPreimageLattice O b (Lo.pw π α)) = Nat.card (Lo.κ O) ^ (b * n) := by
  induction n with
  | zero =>
    intro α h e
    have : α = 0 := funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 (by simpa using e) i (Finset.mem_univ _)
    simp [this, uniformizerDiagonal_zero₂]
  | succ n ih =>
    intro α h e
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := α) (by rw [e]; positivity)
    have h' : ∀ l, 0 ≤ (-Pi.single i 1 + α : Fin a → ℤ) l := fun l => by
      by_cases q : l = i
      · subst q; have := h l; simp; omega
      · simpa [q] using h l
    have s : ∀ l, 0 ≤ (Pi.single i 1 : Fin a → ℤ) l := fun l => by by_cases q : l = i <;> simp [q]
    have h1 := integralPreimageLattice_le_mul (b := b) ((integral_torusPow_iff hu).2 h') 1
    have h2 := integralPreimageLattice_le_mul (b := b) ((integral_torusPow_iff hu).2 s) (Lo.pw π (-Pi.single i 1 + α))
    rw [mul_one] at h1
    rw [← uniformizerDiagonal_add, add_neg_cancel_left] at h2
    have h3 := relIndex_integralPreimageLattice_mul_right (O := O) (b := b) (Lo.pw π (-Pi.single i 1)) 1 (Lo.pw π α)
    rw [one_mul, ← uniformizerDiagonal_add, relIndex_integralPreimageLattice_neg_single hu] at h3
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2, ih _ h' (by simp [Finset.sum_add_distrib, e]), h3, mul_add, pow_add, mul_one]

theorem valuation_zpow_injective (h : O.valuation π < 1) {m n : ℤ} (e : O.valuation π ^ m = O.valuation π ^ n) : m = n :=
  zpow_right_injective₀ (by simp [zero_lt_iff]) h.ne e

theorem card_cosets_integralPreimageLattice {Om : Type} [Field Om] {ψ : AddChar K Om} (iw : Lo.IwasawaCartanDecomposition) (fr : Lo.Fr O π ψ) (hu : Cv.WhittakerUnfolding.IsUniformizerOfValuationSubring O π) {c : GL (Fin a) K} {m : ℕ} (hc : Lo.Len O π c m) :
    Nat.card {w : Matrix (Fin a) (Fin b) K ⧸ IntegralPreimageLattice O b (1 : GL (Fin a) K) | w.out ∈ IntegralPreimageLattice O b c} = Nat.card (Lo.κ O) ^ (b * m) := by
  have le := integralPreimageLattice_le_mul (b := b) hc.1 1
  rw [mul_one] at le
  have e : {w : Matrix (Fin a) (Fin b) K ⧸ IntegralPreimageLattice O b (1 : GL (Fin a) K) | w.out ∈ IntegralPreimageLattice O b c} = SetLike.coe ((IntegralPreimageLattice O b c).map (QuotientAddGroup.mk' (IntegralPreimageLattice O b (1 : GL (Fin a) K)))) := by
    ext w
    refine ⟨fun h => ⟨_, h, w.out_eq⟩, fun ⟨x, hx, h⟩ => ?_⟩
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_out_eq_add (IntegralPreimageLattice O b (1 : GL (Fin a) K)) x
    subst h
    show Quotient.out (QuotientAddGroup.mk x) ∈ IntegralPreimageLattice O b c
    rw [hz]; exact add_mem hx (le z.2)
  rw [e, SetLike.coe_sort_coe, ← AddSubgroup.relIndex_ker, QuotientAddGroup.ker_mk']
  obtain ⟨α, h, hh, h', hh', -, rfl⟩ := (iw K O π Om ψ a fr c).2
  rw [len_K hh hh'] at hc
  have := integralPreimageLattice_mul_of_mem_kg (b := b) hh' 1
  rw [mul_one] at this
  rw [mul_assoc, integralPreimageLattice_mul_of_mem_kg hh, ← this]
  nth_rw 1 [← one_mul h']
  rw [relIndex_integralPreimageLattice_mul_right]
  refine relIndex_integralPreimageLattice_torusPow hu m α ((integral_torusPow_iff hu).1 hc.1) (valuation_zpow_injective fr.2.1 ?_)
  simpa [det_pw_eq_zpow_sum] using hc.2
end PadicSections.G.FunctionFieldLanglands.B2
