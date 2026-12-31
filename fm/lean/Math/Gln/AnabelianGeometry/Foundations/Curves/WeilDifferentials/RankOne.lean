import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.DimensionInduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.MultiplicationByFunctions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.FieldAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RankOne

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem deg_single_eq_mul_deg₃ (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n : HDiv k F) = n * V.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem deg_le_of_weilDifferential_ne_zero {g : ℤ} (hH : WeilDifferentialHypotheses k F g) (D : HDiv k F) (ω : Module.Dual k (RepartitionSpace k F))
    (hω : ω ∈ WeilDifferentialsOfDivisor D) (hω0 : ω ≠ 0) : HDiv.deg D ≤ 2 * g - 2 := by
  have h3 := weilDifferentialDimFormula_of_hypotheses hH
  obtain ⟨-, -, hneg, hdeg1, ⟨V⟩, hg⟩ := hH
  have h4 := weilDifferential_smul_mem.{0}
  have h4a := functional_action_module.{0}
  set B : HDiv k F := D + Finsupp.single V 1 with hBdef
  have hDB : D - B = -(Finsupp.single V 1) := by rw [hBdef]; abel
  have hdegDB : HDiv.deg (D - B) = -(V.deg : ℤ) := by
    rw [hDB]
    show degHom k F (-(Finsupp.single V 1)) = _
    rw [map_neg]
    show -HDiv.deg (Finsupp.single V (1 : ℤ) : HDiv k F) = _
    rw [deg_single_eq_mul_deg₃]; ring
  have hfd := (h3 (D - B)).1
  have hdim := (h3 (D - B)).2
  let Φ : LSp B →ₗ[k] WeilDifferentialsOfDivisor (D - B) :=
    { toFun := fun f => ⟨RepartitionDualSmul (f : F) ω, h4 k F D B f ω f.2 hω⟩
      map_add' := fun f f' => by
        apply Subtype.ext
        show RepartitionDualSmul ((f + f' : LSp B) : F) ω = RepartitionDualSmul (f : F) ω + RepartitionDualSmul (f' : F) ω
        rw [Submodule.coe_add]
        exact (h4a k F f f' 0 ω ω).2.2.1
      map_smul' := fun c f => by
        apply Subtype.ext
        show RepartitionDualSmul ((c • f : LSp B) : F) ω = c • RepartitionDualSmul (f : F) ω
        rw [Submodule.coe_smul, Algebra.smul_def, (h4a k F (algebraMap k F c) f c ω ω).2.1,
          (h4a k F 1 1 c (RepartitionDualSmul (f : F) ω) ω).2.2.2.2.1] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    by_contra hne
    apply hω0
    have hf' : RepartitionDualSmul (f : F) ω = 0 := congrArg Subtype.val hf
    exact (h4a k F f 1 0 ω ω).2.2.2.2.2.2 (fun h => hne ((Submodule.coe_eq_zero).1 h)) hf'
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hL0 : Module.finrank k (LSp (D - B)) = 0 := by
    rw [hneg _ (by rw [hdegDB]; have := hdeg1 V; omega), finrank_bot]
  have hgB := (hg.1 B).2
  have hdegB : HDiv.deg B = HDiv.deg D + V.deg := divisor_deg_add_single_one D V
  rw [hL0, hdegDB] at hdim
  have hle' : (Module.finrank k (LSp B) : ℤ) ≤ (Module.finrank k (WeilDifferentialsOfDivisor (D - B)) : ℤ) :=
    Nat.cast_le.2 hle
  omega

theorem exists_weilDifferential_eq_repartitionDualSmul {g : ℤ} (hH : WeilDifferentialHypotheses k F g) (D : HDiv k F)
    (ω ω' : Module.Dual k (RepartitionSpace k F)) (hω : ω ∈ WeilDifferentialsOfDivisor D) (hω' : ω' ∈ WeilDifferentialsOfDivisor D) (hne : ω ≠ 0) :
    ∃ f : F, ω' = RepartitionDualSmul f ω := by
  have h3 := weilDifferentialDimFormula_of_hypotheses hH
  obtain ⟨-, -, -, hdeg1, ⟨V⟩, hg⟩ := hH
  have h4 := weilDifferential_smul_mem.{0}
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      (Module.finrank k (LSp D) : ℤ) - HDiv.deg D + 3 * g - 3 < n :=
    ⟨((Module.finrank k (LSp D) : ℤ) - HDiv.deg D + 3 * g - 3).toNat + 1, by omega⟩
  set Bd : HDiv k F := Finsupp.single V (n : ℤ) with hBd
  set E : HDiv k F := D - Bd with hE
  have hBdeg : HDiv.deg Bd = (n : ℤ) * V.deg := deg_single_eq_mul_deg₃ V n
  have hnN : (n : ℤ) ≤ (n : ℤ) * V.deg := by
    have : (1 : ℤ) ≤ V.deg := by exact_mod_cast hdeg1 V
    nlinarith
  let Φ : (LSp Bd × LSp Bd) →ₗ[k] WeilDifferentialsOfDivisor E :=
    { toFun := fun p => ⟨RepartitionDualSmul (p.1 : F) ω + RepartitionDualSmul (p.2 : F) ω',
        (WeilDifferentialsOfDivisor E).add_mem (h4 k F D Bd _ ω p.1.2 hω) (h4 k F D Bd _ ω' p.2.2 hω')⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, repartitionDualSmul_add_left]
        abel
      map_smul' := fun c p => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, repartitionDualSmul_smul_left,
          SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : RepartitionDualSmul (p.1 : F) ω + RepartitionDualSmul (p.2 : F) ω' = 0 := congrArg Subtype.val hp
    by_cases hf' : (p.2 : F) = 0
    · rw [hf', repartitionDualSmul_zero_left, add_zero] at h0
      by_cases hf : (p.1 : F) = 0
      · exact Prod.ext (Subtype.ext hf) (Subtype.ext hf')
      · exfalso
        apply hne
        have := congrArg (RepartitionDualSmul (p.1 : F)⁻¹) h0
        rwa [repartitionDualSmul_comp, mul_inv_cancel₀ hf, one_smul_functional, repartitionDualSmul_zero_right] at this
    · exfalso
      have := congrArg (RepartitionDualSmul (p.2 : F)⁻¹) h0
      rw [repartitionDualSmul_add_right, repartitionDualSmul_comp, repartitionDualSmul_comp, mul_inv_cancel₀ hf', one_smul_functional,
        repartitionDualSmul_zero_right] at this
      apply hno (-((p.1 : F) * (p.2 : F)⁻¹))
      rw [repartitionDualSmul_neg_left]
      exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact this)
  have : FiniteDimensional k (WeilDifferentialsOfDivisor E) := (h3 E).1
  have : FiniteDimensional k (LSp Bd) := (hg.1 Bd).1
  have : FiniteDimensional k (LSp D) := (hg.1 D).1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod] at hle
  have hle' : (2 * Module.finrank k (LSp Bd) : ℤ) ≤ Module.finrank k (WeilDifferentialsOfDivisor E) := by
    have := (Nat.cast_le (α := ℤ)).2 hle; push_cast at this; omega
  have hB1 := (hg.1 Bd).2
  have h3E := (h3 E).2
  have hdE : HDiv.deg E = HDiv.deg D - (n : ℤ) * V.deg := by
    rw [hE, ← hBdeg]; exact map_sub (degHom k F) D Bd
  have hmono := Submodule.finrank_mono (riemannRochSpace_sub_single_le D V n)
  have hmono' : (Module.finrank k (LSp E) : ℤ) ≤ Module.finrank k (LSp D) := by
    exact_mod_cast hmono
  rw [hBdeg] at hB1
  rw [hdE] at h3E
  linarith

end G
end PadicSections
