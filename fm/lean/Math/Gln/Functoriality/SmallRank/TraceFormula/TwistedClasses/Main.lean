import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianElements
open scoped NumberField Matrix Classical TensorProduct
open NumberField Polynomial Matrix UniqueFactorizationMonoid
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryTorusNorm UnitaryBaseChange.Ct UnitaryTraceFormula.TwistedConjugacyHermitianForms
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
theorem twistedClassesInAdelicClass_holds : TwistedClassesInAdelicClass := by
  intro hI E _ _ _ n hB P γ' hP hH hK
  obtain ⟨-, hL, hO, hS, -, -⟩ := hI
  have hU := hB.1
  obtain ⟨γ₀, hγ⟩ := exG n.succ_pos hP
  have sep : γ₀.val.charpoly.Separable := hγ ▸ hP.2.2.1
  have hre := re0 (n := n) hγ hP
  obtain ⟨T, hT⟩ := exTorC (A0 E n) n.succ_pos hre.1 hre.2
  obtain ⟨y, hy⟩ := exists_adelic_conj_of_charpoly_eq hS n.succ_pos γ₀ sep γ'.1 (by rw [hγ]; exact hH)
  obtain ⟨d, hd⟩ := exD hS hO hL hB γ' hK
  obtain ⟨h₀, s0, f0⟩ := exH n.succ_pos γ₀ (hγ ▸ hP)
  obtain ⟨e, De, DeA⟩ := ex_e T hre.1 f0
  have rh := rh_iff T hO hU hre.1 γ' hK y hy d hd
  set Y := (e0 E _).symm y
  set D₀ := star Y * (e0 E _).symm d * Y
  have fD : star D₀ * rat γ₀ = D₀ := by
    have g : Y⁻¹ * (Y * rat γ₀ * Y⁻¹) * Y = rat γ₀ := by group
    refine g ▸ nrm_tw (b := Y) ?_
    have : (e0 E _).symm γ'.1 = Y * rat γ₀ * Y⁻¹ := by rw [hy, map_mul, map_mul, map_inv, e0_symm_gA]
    rw [← this, ← e0_symm_star, ← map_mul, twistedNorm_eq_iff.1 hd.1]
  obtain ⟨hs1, hf1⟩ := DeA.herm fD
  have cre : Commute (rat (E := E) e) (rat γ₀) := DeA.1
  have ne : ∀ u ∈ Sh γ₀ (D₀ * (rat e)⁻¹), star (u * e) * γ₀ = u * e := fun u hu => De.nrm hu.1 hu.2.1
  let f : (StandardMatrixAlgebra E (n + 1))ˣ → Quotient (twS (StandardMatrixAlgebra E (n + 1))) := fun u => ⟦u * e⟧
  have key := card_rational_hermitian_classes T hU hre.1 s0 f0 hs1 hf1 f fun u hu u' hu' => by
    simp only [f, Quotient.eq]
    constructor
    · rintro ⟨b, hb⟩
      have c := nrm_comm (ne u hu) (hb ▸ ne u' hu')
      refine ⟨b, c, mul_right_cancel (b := e) ?_⟩
      rw [hb]; simp only [mul_assoc]; rw [← (ab0 T hre.1 De.1 c).eq]
    · rintro ⟨b, c, rfl⟩
      exact ⟨b, by simp only [mul_assoc]; rw [← (ab0 T hre.1 De.1 c).eq]⟩
  intro C
  have hC : C = f '' Sh γ₀ (D₀ * (rat e)⁻¹) := by
    ext c
    constructor
    · rintro ⟨-, hRH⟩
      obtain ⟨x, hx⟩ := (rh c.out).1 hRH
      set x₁ := x * Y
      have hx₁ : star x₁ * rat c.out * x₁ = D₀ := by simp only [x₁, D₀, star_mul, ← hx]; group
      have n1 : rat (twistedNorm₂ c.out) = x₁ * rat γ₀ * x₁⁻¹ := by
        have := nrmT_twisted_conj₂ x₁ (rat c.out)
        rw [hx₁, twistedNorm_eq_iff.2 fD, ← rat_nrmT] at this
        rw [this]; group
      obtain ⟨b, hb⟩ := rat_conj sep x₁ n1
      set δ := star b * c.out * b
      have nδ : twistedNorm₂ δ = γ₀ := by rw [nrmT_twisted_conj₂, hb]; group
      set x₂ := rat b⁻¹ * x₁
      have hx₂ : star x₂ * rat δ * x₂ = D₀ := by
        rw [← hx₁]; simp only [x₂, δ, map_mul, rat_star, star_mul, map_inv, star_inv]; group
      have cx₂ : Commute x₂ (rat γ₀) := nrm_comm (twistedNorm_eq_iff.1 (by rw [← rat_nrmT, nδ])) (by rw [hx₂]; exact fD)
      have cc : x₂⁻¹ * (rat e)⁻¹ = (rat e)⁻¹ * x₂⁻¹ := (ab T hre.1 cx₂ cre).inv_inv.eq
      obtain ⟨u1, u2⟩ := De.herm (twistedNorm_eq_iff.1 nδ)
      refine ⟨δ * e⁻¹, ⟨u1, u2, x₂⁻¹, cx₂.inv_left, ?_⟩, ?_⟩
      · have : rat δ = star x₂⁻¹ * D₀ * x₂⁻¹ := by rw [← hx₂, star_inv]; group
        rw [map_mul, map_inv, this, mul_assoc (star x₂⁻¹ * D₀), cc]; group
      · show ⟦δ * e⁻¹ * e⟧ = c
        rw [inv_mul_cancel_right]
        exact (Quotient.sound ⟨b, rfl⟩ : (⟦c.out⟧ : Quotient (twS (StandardMatrixAlgebra E (n + 1)))) = ⟦δ⟧).symm.trans c.out_eq
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, (f u).out = star b * (u * e) * b := Quotient.exact (Quotient.out_eq (f u)).symm
      have nu : twistedNorm₂ (u * e) = γ₀ := twistedNorm_eq_iff.2 (ne u hu)
      refine ⟨by rw [hb, nrmT_twisted_conj₂, nu]; exact re_conj hre b, (rh _).2 ?_⟩
      obtain ⟨k, hk, hk2⟩ := hu.2.2
      have ck : (rat e)⁻¹ * k * rat (E := E) e = k := by rw [mul_assoc, (ab T hre.1 hk cre).eq]; group
      have r1 : rat (u * e) = star k * D₀ * k := by
        rw [map_mul, hk2]
        calc _ = star k * D₀ * ((rat e)⁻¹ * k * rat (E := E) e) := by group
          _ = _ := by rw [ck]
      refine ⟨(rat b)⁻¹ * k⁻¹ * Y⁻¹, ?_⟩
      rw [hb, map_mul, map_mul, rat_star, r1]
      simp only [D₀, star_mul, star_inv]; group
  rw [hC]
  refine ⟨key.1, ?_⟩
  rw [key.2]
  push_cast
  rw [count T, hT, mp_eq _ sep, hγ]
end UnitaryTraceFormula
