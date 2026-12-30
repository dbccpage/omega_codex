import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def ExistsLeastConductor : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (R : Type) [CommMonoid R]
  (f : B.HDiv ka K) (ch : Ide ka K →* Rˣ), IsHeckeCharacterModDivisor f ch → ∃ f₀, PrD f₀ ch

namespace LeastConductorExistence

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

private lemma order_ge_zero_function (v : B.HPlace ka K) (k : ℤ) : Og v (0 : K) k := fun t _ => by
  rw [map_zero]; exact zero_le

private def cut (x : Ide ka K) (P : B.HPlace ka K → Prop) : Ide ka K :=
  ⟨fun v => if P v then (x : B.HPlace ka K → Kˣ) v else 1, by
    have hx : {v : B.HPlace ka K | v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) ≠ 1}.Finite := x.2
    refine hx.subset fun v hv => ?_
    by_cases h : P v
    · simpa [h] using hv
    · simp [h] at hv⟩

private lemma cut_apply (x : Ide ka K) (P : B.HPlace ka K → Prop) (v : B.HPlace ka K) :
    ((cut x P : Ide ka K) : B.HPlace ka K → Kˣ) v = if P v then (x : B.HPlace ka K → Kˣ) v else 1 := rfl

private lemma split (f g : B.HDiv ka K) (x : Ide ka K)
    (hx : IsUnitAtAllPlaces x ∧ ∀ v, Og v (ideleComponentFamily x v - 1) ((f ⊓ g) v)) : x ∈ UnitIdelesOneModDivisor f ⊔ UnitIdelesOneModDivisor g := by
  have hxe : x = cut x (fun v => f v ≤ g v) * cut x (fun v => ¬ f v ≤ g v) := by
    refine Subtype.ext (funext fun v => ?_)
    show (x : B.HPlace ka K → Kˣ) v = ((cut x (fun v => f v ≤ g v) : Ide ka K) : B.HPlace ka K → Kˣ) v *
      ((cut x (fun v => ¬ f v ≤ g v) : Ide ka K) : B.HPlace ka K → Kˣ) v
    rw [cut_apply, cut_apply]
    by_cases h : f v ≤ g v <;> simp [h]
  rw [hxe]
  refine Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨fun v => ?_, fun v => ?_⟩)
    (Subgroup.subset_closure ⟨fun v => ?_, fun v => ?_⟩)
  · by_cases h : f v ≤ g v
    · have := hx.1 v; rw [cut_apply, if_pos h]; exact this
    · rw [cut_apply, if_neg h]; simp
  · have h2 := hx.2 v
    unfold ideleComponentFamily at h2 ⊢
    by_cases h : f v ≤ g v
    · rw [cut_apply, if_pos h]; rwa [Finsupp.inf_apply, inf_eq_left.mpr h] at h2
    · rw [cut_apply, if_neg h]; simpa using order_ge_zero_function v (f v)
  · by_cases h : ¬ f v ≤ g v
    · have := hx.1 v; rw [cut_apply, if_pos h]; exact this
    · rw [cut_apply, if_neg h]; simp
  · have h2 := hx.2 v
    unfold ideleComponentFamily at h2 ⊢
    by_cases h : ¬ f v ≤ g v
    · rw [cut_apply, if_pos h]
      rwa [Finsupp.inf_apply, inf_eq_right.mpr (le_of_lt (not_le.mp h))] at h2
    · rw [cut_apply, if_neg h]; simpa using order_ge_zero_function v (g v)

private lemma isHeckeCharacterModDivisor_inf {R : Type} [CommMonoid R] (f g : B.HDiv ka K) (ch : Ide ka K →* Rˣ)
    (hf : IsHeckeCharacterModDivisor f ch) (hg : IsHeckeCharacterModDivisor g ch) : IsHeckeCharacterModDivisor (f ⊓ g) ch := by
  refine ⟨le_inf hf.1 hg.1, hf.2.1, hf.2.2.1, fun x hx => ?_⟩
  have h2 : UnitIdelesOneModDivisor f ⊔ UnitIdelesOneModDivisor g ≤ ch.ker :=
    sup_le (fun z hz => (MonoidHom.mem_ker).2 (hf.2.2.2 z hz)) (fun z hz => (MonoidHom.mem_ker).2 (hg.2.2.2 z hz))
  have hle : UnitIdelesOneModDivisor (f ⊓ g) ≤ ch.ker := by
    unfold UnitIdelesOneModDivisor
    exact (Subgroup.closure_le _).2 fun y hy => h2 (split f g y hy)
  exact (MonoidHom.mem_ker).1 (hle hx)

private def sz (f : B.HDiv ka K) : ℤ := f.sum fun _ n => n

private lemma sz_nonneg (d : B.HDiv ka K) (h0 : 0 ≤ d) : 0 ≤ sz d := by
  unfold sz Finsupp.sum
  exact Finset.sum_nonneg fun i _ => by simpa using Finsupp.le_def.1 h0 i

private lemma sz_pos (d : B.HDiv ka K) (h0 : 0 ≤ d) (hne : d ≠ 0) : 0 < sz d := by
  unfold sz Finsupp.sum
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.mp hne
  have hv' : d v ≠ 0 := by simpa using hv
  have hv0 : 0 ≤ d v := by simpa using Finsupp.le_def.1 h0 v
  exact Finset.sum_pos' (fun i _ => by simpa using Finsupp.le_def.1 h0 i)
    ⟨v, Finsupp.mem_support_iff.2 hv', lt_of_le_of_ne hv0 (Ne.symm hv')⟩

private lemma sz_add (a b : B.HDiv ka K) : sz (a + b) = sz a + sz b := by
  unfold sz
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

end LeastConductorExistence

open LeastConductorExistence in
theorem existsLeastConductor_holds : ExistsLeastConductor := by
  intro ka K _ _ _ R _ f ch hf
  have hex : ∃ n : ℕ, ∃ f' : B.HDiv ka K, IsHeckeCharacterModDivisor f' ch ∧ sz f' = n :=
    ⟨(sz f).toNat, f, hf, (Int.toNat_of_nonneg (sz_nonneg f hf.1)).symm⟩
  obtain ⟨f₀, h0, hs⟩ := Nat.find_spec hex
  refine ⟨f₀, h0, fun f' h' => ?_⟩
  have hm := isHeckeCharacterModDivisor_inf f₀ f' ch h0 h'
  by_contra hnot
  have hne : f₀ - f₀ ⊓ f' ≠ 0 := by
    intro h
    apply hnot
    exact (sub_eq_zero.1 h).trans_le inf_le_right
  have hnn : 0 ≤ f₀ - f₀ ⊓ f' := Finsupp.le_def.2 fun i => by
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact sub_nonneg.2 inf_le_left
  have hpos := sz_pos (f₀ - f₀ ⊓ f') hnn hne
  have hadd : sz f₀ = sz (f₀ ⊓ f') + sz (f₀ - f₀ ⊓ f') := by
    rw [← sz_add]; congr 1; abel
  have hm0 := sz_nonneg _ hm.1
  have hmin := Nat.find_min' hex ⟨f₀ ⊓ f', hm, (Int.toNat_of_nonneg hm0).symm⟩
  omega

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
