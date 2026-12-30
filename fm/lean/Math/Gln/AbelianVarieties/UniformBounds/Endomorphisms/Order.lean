import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Ord
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem intCastMatrix_identity (R : Type) [Ring R] : zc R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mem_hom {L : Sys Γ ι} {L' : Sys Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ zc ℝ a * L.j = L'.j * zc ℝ a ∧ ∀ s ∈ Δ, zc ProfiniteIntegerRing a * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing a := Iff.rfl

theorem hom_comp {L : Sys Γ ι} {L' : Sys Γ κ} {L'' : Sys Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [mem_hom] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [intCastMatrix_mul₃, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [intCastMatrix_mul₃, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem hom_top {L : Sys Γ ι} {L' : Sys Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := mem_hom.2 ⟨(mem_hom.1 ha).1, fun s _ => (mem_hom.1 ha).2 s (Subgroup.mem_top s)⟩

def endo (L : Sys Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := hom_comp (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := mem_hom.2 ⟨by rw [intCastMatrix_identity, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [intCastMatrix_identity, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem mem_endo {L : Sys Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ endo L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem small_mono {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : Small X S) (hXY : X ≤ Y) : Small Y S := by
  unfold Small at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem order_mono {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨small_mono h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem fact_le {R n : ℕ} (hR : SiegelEffective.Big R) (hn : n ≤ R) : (n + 1).factorial ≤ SiegelEffective.E 1 R :=
  SiegelEffective.step0 hR ((SiegelEffective.Le.fact (SiegelEffective.Le.add (SiegelEffective.Le.atom (j := 0) hn) SiegelEffective.Le.num)).mono)

theorem main (h1 : IS1) (h2 : AdjointClosureOfEndomorphisms) (h3 : PolarizedLatticeReduction) (h4 : SmallIntegralGenerators) (h5 : DiscriminantBound₃) (h6 : NumericalBounds₂) : EndomorphismOrderBound := by
  intro Γ ι _ _ _ L R X χ Δ hR hn polarization_condition hfull
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ polarization_condition
  have hiso : Isog L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := hfull L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (SiegelEffective.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (fact_le hR hn)
  have hS := h4 ι (SiegelEffective.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (SiegelEffective.up0 1 hn)
    hc hc' hw hadj hP
  rw [(h6.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (endo L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, endo L₁ Δ, order_mono hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine h6.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold pw
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact hom_comp (hom_top hγ') (hom_comp (mem_endo.1 ha) (hom_top hγ))
  · have h := hom_comp (hom_top hγ) (hom_comp ha (hom_top hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact mem_endo.2 h

end AbelianUniformBounds.P.Ord

theorem AbelianUniformBounds.P.ord (h1 : AbelianUniformBounds.IS1) (h2 : AbelianUniformBounds.AdjointClosureOfEndomorphisms) (h3 : AbelianUniformBounds.PolarizedLatticeReduction) (h4 : AbelianUniformBounds.SmallIntegralGenerators) (h5 : AbelianUniformBounds.DiscriminantBound₃) (h6 : AbelianUniformBounds.NumericalBounds₂) : AbelianUniformBounds.EndomorphismOrderBound :=
  AbelianUniformBounds.P.Ord.main h1 h2 h3 h4 h5 h6
