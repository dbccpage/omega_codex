import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaNonvanishingStatement
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.PrincipalDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem adjoin_le_adjoin_of_le_sup₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L S S' M : IntermediateField K Ω)
    (hS : S ≤ S' ⊔ M) (hM : M ≤ L) :
    IntermediateField.adjoin L (S : Set Ω) ≤ IntermediateField.adjoin L (S' : Set Ω) := by
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  have h1 : S' ⊔ M ≤ (IntermediateField.adjoin L (S' : Set Ω)).restrictScalars K := by
    refine sup_le ?_ ?_
    · intro y hy
      exact IntermediateField.subset_adjoin L _ hy
    · intro y hy
      exact (IntermediateField.adjoin L (S' : Set Ω)).algebraMap_mem (⟨y, hM hy⟩ : L)
  exact h1 (hS hx)

theorem mem_of_pow_prime_mem_of_isAlgClosed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p : ℕ) (hp : p.Prime)
    [CharP Ω p] (L : IntermediateField K Ω) (hL : IsAlgClosed L) (c : Ω) (hc : c ^ p ∈ L) : c ∈ L := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c ^ p, hc⟩ : L) hp.pos
  have hd' : (d : Ω) ^ p = c ^ p := by
    have := congrArg (fun x : L => (x : Ω)) hd
    simpa using this
  have : Fact p.Prime := ⟨hp⟩
  have : (d : Ω) = c := frobenius_inj Ω p hd'
  rw [← this]; exact d.2

theorem WD0_of (hJ6 : J6) : ExistsThetaTranslateNonzero := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hF : B.IsFunField Ω C.F := hC.1.1
  have hdeg := PadicSections.G.divisor_deg_eq_sum Ω C.F hF
  let W0 : C.Dv := C.PlaceSumDivisor₂ P - C.nInf (C.g : ℤ)
  have hsing : ∀ (V : C.CurvePlace₂) (n : ℤ), B.HDiv.deg (Finsupp.single V n) = n := by
    intro V n; rw [hdeg]; simp
  have hW0 : W0 ∈ B.DegreeZeroDivisors Ω C.F := by
    show B.degHom Ω C.F W0 = 0
    simp only [W0, map_sub, Cv.PlaceSumDivisor₂, Cv.nInf, map_sum, map_zsmul]
    change ∑ j, B.HDiv.deg (Finsupp.single (P j) 1) - (C.g : ℤ) • B.HDiv.deg (Finsupp.single C.inf 1) = 0
    simp [hsing]
  let W : T.M := i.symm ⟨W0, hW0⟩
  have hiW : (i W : C.Dv) = W0 := by simp [W]
  refine ⟨-W, ?_, ?_⟩
  · rw [map_neg]; simp [hiW, W0]
  have hfl : ∀ Y, T.fl Y = C.fl (i Y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hfla : T.fl a ≤ L := by
    intro c hc
    refine mem_of_pow_prime_mem_of_isAlgClosed p hp L hCl.1 c (hL1 ?_)
    refine (le_sup_right : IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p} ≤ _) ?_
    exact IntermediateField.subset_adjoin K _ ⟨c, hc, rfl⟩
  have hfl0 : T.fl 0 = ⊥ := hOK.o5c 0 T.Λ.zero_mem
  have hflneg : T.fl (-a) ≤ T.fl a := by
    have := hOK.o5d 0 a
    rw [zero_sub, hfl0, bot_sup_eq] at this
    exact this
  let Z : T.M := W - a
  have hZ1 : T.fl Z ≤ T.fl W ⊔ T.fl a := hOK.o5d W a
  have hZ2 : T.fl W ≤ T.fl Z ⊔ T.fl a := by
    have h := hOK.o5d Z (-a)
    have e : Z - -a = W := by simp [Z]
    rw [e] at h
    exact h.trans (sup_le_sup_left hflneg _)
  have hadj : IntermediateField.adjoin L (T.fl Z : Set Ω) = IntermediateField.adjoin L (T.fl W : Set Ω) :=
    le_antisymm (adjoin_le_adjoin_of_le_sup₂ L _ _ _ hZ1 hfla) (adjoin_le_adjoin_of_le_sup₂ L _ _ _ hZ2 hfla)
  have hGW : C.Gen L W0 := by
    refine ((hJ6 p K k Ω hp hU C hC.1 L hCl).2.1 W0 hW0).2 ⟨P, hP, ?_⟩
    simp [W0]
  have hGen : T.Gen C.g L Z := by
    unfold ThetaVarietyData.Gen
    rw [hadj, hfl W, hiW]
    exact hGW
  have hϑZ : T.ϑ Z ≠ 0 := (hOK.o6d L hCl Z hGen).1
  obtain ⟨ε, hε⟩ := hOK.o3
  have e : -W + a = -Z := by
    show -W + a = -(W - a)
    abel
  rw [e, hε]
  refine mul_ne_zero ?_ hϑZ
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

end PadicSections.G.Mv
