import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem OMoveA_deg_add (D E : HDiv k F) : (D + E).deg = D.deg + E.deg := (degHom k F).map_add D E

theorem OMoveA_deg_sub (D E : HDiv k F) : (D - E).deg = D.deg - E.deg := (degHom k F).map_sub D E

theorem OMoveA_deg_zero : (0 : HDiv k F).deg = 0 := (degHom k F).map_zero

theorem OMoveA_deg_single (hd1 : ∀ V : HPlace k F, V.deg = 1) (V : HPlace k F) :
    HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp [hd1]

theorem OMoveA_eq_zero (hd1 : ∀ V : HPlace k F, V.deg = 1) (Q : HDiv k F) (hQ : 0 ≤ Q)
    (hd : Q.deg = 0) : Q = 0 := by
  have e : Q.deg = ∑ x ∈ Q.support, Q x := by
    unfold HDiv.deg Finsupp.sum
    simp [hd1]
  rw [e] at hd
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by simpa using Finsupp.le_def.1 hQ x)).1 hd
  ext V
  by_contra hV
  exact hV (h0 V (Finsupp.mem_support_iff.2 hV))

theorem WExNe_of_principal_shift {p : ℕ} [CharP F p] (m : ℕ) (G E : HDiv k F) (hE : E ∈ Prin k F)
    (h : HasExactFormDivisorGe (k := k) (G + ((p * m : ℕ) : ℤ) • E)) : HasExactFormDivisorGe (k := k) G := by
  obtain ⟨f, hf0, hfE⟩ := hE
  obtain ⟨g, hg0, hgF⟩ := h
  set u : F := ((f⁻¹) ^ m) ^ p with hu
  have hu0 : KaehlerDifferential.D k F u = 0 := by
    rw [hu, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  have hune : u ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hf0))
  have hd : dd (k := k) (u * g) = u • dd (k := k) g := by
    rw [dd, Derivation.leibniz, hu0, smul_zero, add_zero]
  refine ⟨u * g, by rw [hd]; exact smul_ne_zero hune hg0, ?_⟩
  intro V t ht
  obtain ⟨a, ha, hv⟩ := hgF V t ht
  refine ⟨u * a, by rw [hd, ha, smul_smul], ?_⟩
  have hvt : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hv' : V.1.valuation a ≤ V.1.valuation t ^ (G V + ((p * m : ℕ) : ℤ) * E V) := by
    simpa using hv
  have hvu : V.1.valuation u = V.1.valuation t ^ (-(((p * m : ℕ) : ℤ) * E V)) := by
    rw [hu, map_pow, map_pow, map_inv₀, hfE V t ht, ← zpow_neg, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have hgoal : V.1.valuation u * V.1.valuation a ≤ V.1.valuation t ^ (G V) := by
    calc V.1.valuation u * V.1.valuation a
        ≤ V.1.valuation u * V.1.valuation t ^ (G V + ((p * m : ℕ) : ℤ) * E V) :=
          by gcongr
      _ = V.1.valuation t ^ (G V) := by
          rw [hvu, ← zpow_add₀ hvt]
          congr 1
          ring
  simpa [map_mul] using hgoal

theorem hasInjectiveFrobeniusMember_of_sub_mem_prin {p n : ℕ} [CharP k p] (B D D' : HDiv k F) (i : ℕ)
    (hD : HasInjectiveFrobeniusMember p n B i D) (hE : D' - D ∈ Prin k F) : HasInjectiveFrobeniusMember p n B i D' := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨A, hA, hpr, hne⟩ := hD
  refine ⟨A, hA, ?_, ?_⟩
  · have e : A - B + (n : ℤ) • D' = (A - B + (n : ℤ) • D) + (n : ℤ) • (D' - D) := by
      rw [smul_sub]; abel
    rw [e]
    exact add_mem hpr (zsmul_mem hE _)
  · intro h
    apply hne
    apply WExNe_of_principal_shift (p := p) i _ (D' - D) hE
    convert h using 2
    rw [smul_sub]
    abel

end G
end PadicSections
end
