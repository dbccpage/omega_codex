import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.AutomorphismDegree

noncomputable section

namespace PadicSections
namespace G
namespace ConstantAutomorphismDegree

variable {p : ℕ} [Fact p.Prime]

theorem exists_profiniteInteger_degree {L : Type} [Field L] [IsAlgClosed L] [CharP L p] [Algebra (ZMod p) L]
    (σ : L ≃+* L) : ∃ e : ProfiniteInteger, ∀ n : ℕ+, ∀ x : L, x ^ (p ^ (n : ℕ)) = x →
      σ x = x ^ (p ^ (e.1 n).val) := by
  choose k hk hkx using fun n : ℕ+ => deg_exists σ (n : ℕ) n.pos
  refine ⟨⟨fun n => (k n : ZMod n), fun m n hmn => ?_⟩, fun n x hx => ?_⟩
  · rw [map_natCast]
    rw [ZMod.natCast_eq_natCast_iff]
    apply deg_unique (L := L) (m : ℕ) m.pos
    intro x hx
    obtain ⟨r, hr⟩ := hmn
    have hxn : x ^ (p ^ (n : ℕ)) = x := by rw [hr]; exact pow_iter (m : ℕ) x hx r
    rw [← hkx n x hxn, ← hkx m x hx]
  · show σ x = x ^ (p ^ ((k n : ℕ) : ZMod n).val)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hk n)]
    exact hkx n x hx

end ConstantAutomorphismDegree

open ConstantAutomorphismDegree in
theorem exists_compatible_constant_map : CompatibleConstantMapExists := by
  intro p l _ hl hpl F K' _ _ _ _ _ hKf th a hin ha
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  haveI : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap F (HE.Cl K')).injective p
  letI : Algebra (ZMod p) (HE.Cl K') := ZMod.algebra (HE.Cl K') p
  let A₁ := algebraicClosure (ZMod p) (HE.Cl (RatFunc (ZMod p)))
  let A₂ := algebraicClosure (ZMod p) (HE.Cl K')
  let e : A₁ ≃ₐ[ZMod p] A₂ := IsAlgClosure.equiv (ZMod p) A₁ A₂
  have hA₁ : ∀ x, x ∈ HE.kSet (K := RatFunc (ZMod p)) p ↔ x ∈ A₁ := fun x =>
    (kSet_iff x).trans (mem_algebraicClosure_iff' (F := ZMod p)).symm
  have hA₂ : ∀ x, x ∈ HE.kSet (K := K') p ↔ x ∈ A₂ := fun x =>
    (kSet_iff x).trans (mem_algebraicClosure_iff' (F := ZMod p)).symm
  classical
  let j₀ : HE.Cl (RatFunc (ZMod p)) → HE.Cl K' := fun x => if h : x ∈ A₁ then (e ⟨x, h⟩ : HE.Cl K') else 0
  have hj : ∀ x (h : x ∈ A₁), j₀ x = (e ⟨x, h⟩ : HE.Cl K') := fun x h => dif_pos h
  have hjpow : ∀ x (h : x ∈ A₁) (m : ℕ), j₀ (x ^ m) = j₀ x ^ m := by
    intro x h m
    rw [hj x h, hj _ (pow_mem h m)]
    have : (⟨x ^ m, pow_mem h m⟩ : A₁) = ⟨x, h⟩ ^ m := rfl
    rw [this, map_pow]
    rfl
  refine ⟨j₀, ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩, ?_, fun x hx y hy => ?_⟩, ?_⟩
  · rw [hA₁] at hx
    rw [hj x hx, hA₂]
    exact (e ⟨x, hx⟩).2
  · rw [hA₁] at hx hy
    rw [hj x hx, hj y hy] at hxy
    have := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val this
  · rw [hA₂] at hy
    refine ⟨(e.symm ⟨y, hy⟩ : HE.Cl (RatFunc (ZMod p))), (hA₁ _).2 (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [hj _ (e.symm ⟨y, hy⟩).2]
    simp
  · rw [hj 1 (one_mem A₁)]
    have : (⟨1, one_mem A₁⟩ : A₁) = 1 := rfl
    rw [this, map_one]
    rfl
  · rw [hA₁] at hx hy
    rw [hj x hx, hj y hy, hj _ (add_mem hx hy), hj _ (mul_mem hx hy)]
    have h1 : (⟨x + y, add_mem hx hy⟩ : A₁) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    have h2 : (⟨x * y, mul_mem hx hy⟩ : A₁) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h1, h2, map_add, map_mul]
    exact ⟨rfl, rfl⟩
  · intro g x hx
    obtain ⟨n, hn, hxn⟩ := hx
    have hx₁ : x ∈ A₁ := (hA₁ x).1 ⟨n, hn, hxn⟩
    obtain ⟨ed, hed⟩ := exists_profiniteInteger_degree (p := p) ((th g : HE.GK (RatFunc (ZMod p))) : HE.Cl (RatFunc (ZMod p)) ≃+* _)
    have hdeg : ActsOnConstantsWithDegree p (th g) ed := fun m c _ hc => hed m c hc
    have hdg := hin.deg g ed hdeg
    let N : ℕ+ := ⟨n, by omega⟩
    have hjx : j₀ x ^ (p ^ (N : ℕ)) = j₀ x := by
      rw [← hjpow x hx₁]
      show j₀ (x ^ (p ^ n)) = j₀ x
      rw [hxn]
    have hjk : j₀ x ∈ HE.kSet (K := K') p := ⟨n, hn, hjx⟩
    rw [hdg N _ hjk hjx]
    have h1 : (th g) x = x ^ (p ^ (ed.1 N).val) := hed N x hxn
    rw [h1, hjpow x hx₁]
    show j₀ x ^ p ^ (ed.1 N).val = j₀ x ^ p ^ (a.1 N * ed.1 N).val
    rw [ha N, one_mul]

end G
end PadicSections
