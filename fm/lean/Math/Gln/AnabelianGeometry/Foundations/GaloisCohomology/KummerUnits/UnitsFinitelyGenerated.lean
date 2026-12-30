import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerUnits.DivisorClassFiniteness

noncomputable section

namespace PadicSections
namespace G
namespace SUnitKummerRepresentation

open FunctionFieldLFunctionRoots

section
variable {ka' K : Type} [Field ka'] [Field K] [Algebra ka' K]

theorem fgDivMul {f g : K} {D E : B.HDiv ka' K} (hf : B.IsDivOf ka' K f D) (hg : B.IsDivOf ka' K g E) :
    B.IsDivOf ka' K (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem fgDivZpow {f : K} {D : B.HDiv ka' K} (hf : B.IsDivOf ka' K f D) (n : ℤ) :
    B.IsDivOf ka' K (f ^ n) (n • D) := by
  intro V t ht
  rw [map_zpow₀, hf V t ht, Finsupp.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

theorem fgDivProd {ι : Type} (s : Finset ι) (f : ι → K) (D : ι → B.HDiv ka' K)
    (h : ∀ i, B.IsDivOf ka' K (f i) (D i)) : B.IsDivOf ka' K (∏ i ∈ s, f i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro V t _; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact fgDivMul (h a) ih

end

theorem sUnitsFinitelyGenerated₂_holds : SUnitsFinitelyGenerated₂ := by
  intro p hp ka' K _ _ _ _ _ hK S' hS'
  classical
  obtain ⟨hU, -, -, hL0, hDiv, -, -, -, -⟩ := base_holds ka' K hK
  let SU : K → Prop := fun u => u ≠ 0 ∧ ∀ v : ValuationSubring K, v ≠ ⊤ → v ∉ S' → v.valuation u = 1
  let T := {V : B.HPlace ka' K // V.1 ∈ S'}
  have hTf : Finite T := by
    have : ((fun V : B.HPlace ka' K => V.1) ⁻¹' S').Finite :=
      hS'.preimage (Subtype.val_injective.injOn)
    exact this.to_subtype
  haveI : Fintype T := Fintype.ofFinite T
  let im : AddSubgroup (T → ℤ) :=
    { carrier := {φ | ∃ u D, SU u ∧ B.IsDivOf ka' K u D ∧ ∀ V : T, φ V = D V.1}
      zero_mem' := ⟨1, 0, ⟨one_ne_zero, fun v _ _ => map_one _⟩, fun V t _ => by simp, fun V => rfl⟩
      add_mem' := by
        rintro φ ψ ⟨u, D, ⟨hu0, hu⟩, hD, hφ⟩ ⟨w, E, ⟨hw0, hw⟩, hE, hψ⟩
        refine ⟨u * w, D + E, ⟨mul_ne_zero hu0 hw0, fun v h1 h2 => ?_⟩, fgDivMul hD hE, fun V => ?_⟩
        · rw [map_mul, hu v h1 h2, hw v h1 h2, one_mul]
        · simp [hφ V, hψ V]
      neg_mem' := by
        rintro φ ⟨u, D, ⟨hu0, hu⟩, hD, hφ⟩
        refine ⟨u⁻¹, -D, ⟨inv_ne_zero hu0, fun v h1 h2 => ?_⟩, fun V t ht => ?_, fun V => ?_⟩
        · rw [map_inv₀, hu v h1 h2, inv_one]
        · rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
        · simp [hφ V] }
  let N := AddSubgroup.toIntSubmodule im
  obtain ⟨G, hG⟩ : N.FG := IsNoetherian.noetherian N
  have hGim : ∀ a : G, (a : T → ℤ) ∈ im := by
    intro a
    have : (a : T → ℤ) ∈ N := hG ▸ Submodule.subset_span a.2
    exact this
  choose uu DD hSU hDD hφ using hGim
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := ka'ˣ)

  have hcu : ∀ (v : ValuationSubring K) (c : ka'), c ≠ 0 → v.valuation (algebraMap ka' K c) = 1 := by
    intro v c hc
    have h1 := clConst v c
    have h2 := clConst v c⁻¹
    have hu : IsUnit (⟨algebraMap ka' K c, h1⟩ : v) :=
      IsUnit.of_mul_eq_one ⟨algebraMap ka' K c⁻¹, h2⟩
        (Subtype.ext (by
          simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
          rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
    exact (v.valuation_eq_one_iff _).1 hu
  let h : Option G → K := fun o => o.elim (algebraMap ka' K (γ : ka')) uu
  have hh : ∀ o, SU (h o) := by
    intro o
    cases o with
    | none =>
      refine ⟨by simp [h], fun v _ _ => hcu v _ γ.ne_zero⟩
    | some a => exact hSU a
  have hgen : ∀ u : K, SU u → ∃ e : Option G → ℤ, u = ∏ o, h o ^ e o := by
    intro u hu
    obtain ⟨Du, hDu⟩ := hDiv u hu.1
    have hmem : (fun V : T => Du V.1) ∈ N := ⟨u, Du, hu, hDu, fun V => rfl⟩
    rw [← hG, Submodule.mem_span_finset'] at hmem
    obtain ⟨f, hf⟩ := hmem
    let P : K := ∏ a : G, uu a ^ f a
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hSU a).1
    let w : K := u * P⁻¹
    have hDP : B.IsDivOf ka' K P (∑ a : G, f a • DD a) :=
      fgDivProd _ _ _ fun a => fgDivZpow (hDD a) (f a)
    have hDw : B.IsDivOf ka' K w (Du + (-1 : ℤ) • ∑ a : G, f a • DD a) := by
      refine fgDivMul hDu ?_
      have := fgDivZpow hDP (-1)
      rwa [zpow_neg, zpow_one] at this
    have hz : ∀ V : B.HPlace ka' K, (Du + (-1 : ℤ) • ∑ a : G, f a • DD a) V = 0 := by
      intro V
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
        smul_eq_mul]
      by_cases hV : V.1 ∈ S'
      · have e := congrFun hf ⟨V, hV⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
        have e2 : ∀ a : G, (a : T → ℤ) ⟨V, hV⟩ = DD a V := fun a => hφ a ⟨V, hV⟩
        simp only [e2] at e
        rw [← e]; ring
      · obtain ⟨t, ht⟩ := hU V
        have htn := B.Voc_unif_ne_zero V ht
        have z0 : ∀ x : K, ∀ D : B.HDiv ka' K, SU x → B.IsDivOf ka' K x D → D V = 0 := by
          intro x D hx hD
          apply clZpowInj htn ht.1
          rw [← hD V t ht, zpow_zero]
          exact hx.2 V.1 V.2.2 hV
        rw [z0 u Du hu hDu]
        simp [z0 _ _ (hSU _) (hDD _)]
    have hw1 : w ∈ B.LSp (0 : B.HDiv ka' K) := by
      apply Submodule.subset_span
      intro V t ht
      rw [hDw V t ht, hz V]
      simp
    have h1 : (1 : K) ∈ B.LSp (0 : B.HDiv ka' K) := by
      apply Submodule.subset_span
      intro V t ht
      simp
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ka') (⟨1, h1⟩ : B.LSp (0 : B.HDiv ka' K))
      (fun e => one_ne_zero (congrArg Subtype.val e))).1 hL0 ⟨w, hw1⟩
    have hwc : w = algebraMap ka' K c := by
      have := congrArg Subtype.val hc
      simp only [SetLike.val_smul, Algebra.smul_def, mul_one] at this
      exact this.symm
    have hw0 : w ≠ 0 := mul_ne_zero hu.1 (inv_ne_zero hP0)
    have hc0 : c ≠ 0 := by rintro rfl; exact hw0 (by rw [hwc, map_zero])
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hγ (Units.mk0 c hc0))
    refine ⟨fun o => o.elim m f, ?_⟩
    rw [Fintype.prod_option]
    simp only [h, Option.elim]
    have hγm : algebraMap ka' K (γ : ka') ^ m = w := by
      rw [hwc, ← map_zpow₀, ← Units.val_zpow_eq_zpow_val, hm, Units.val_mk0]
    rw [hγm]
    show u = u * P⁻¹ * P
    rw [mul_assoc, inv_mul_cancel₀ hP0, mul_one]
  let e0 := Fintype.equivFin (Option G)
  refine ⟨Fintype.card (Option G), fun i => h (e0.symm i), fun i => (hh _).1,
    fun i v h1 h2 => (hh _).2 v h1 h2, fun u hu0 hu => ?_⟩
  obtain ⟨e, he⟩ := hgen u ⟨hu0, hu⟩
  refine ⟨fun i => e (e0.symm i), ?_⟩
  rw [he]
  exact (Equiv.prod_comp e0.symm (fun o => h o ^ e o)).symm

end SUnitKummerRepresentation
end G
end PadicSections
