import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.ResidueAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Descent
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.Part22

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem localTermCartierRelation_of_ka0_rs (hKa : KodairaSpencerStatement) (hRs : ResidueStatement) : LocalTermCartierRelation := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D δ X γ h hkL hDer hLf hδt hk hpz hX hX0 hγ hh hhk
  have : IsAlgClosed Ω := hU.2.2.1
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hCa := cartierOperatorStatement_of_derivation derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hd := hLf.1
  have hreg := liftedDerivation_mem_place_of_kills_rational hKa hp hU C hC Δ L D δ hkL hDer hLf hk
  have hmem : ∀ (n : ℕ) (x : C.F), x ∈ C.FunctionSubfieldOver L → δ^[n] x ∈ C.FunctionSubfieldOver L := by
    intro n x hx
    rw [← coe_subfieldDerivation_iterate _ δ hd n ⟨x, hx⟩]
    exact ((SubfieldDerivationOfFunction _ δ hd)^[n] ⟨x, hx⟩).2
  have hadd : ∀ (n : ℕ) (x y : C.F), x ∈ C.FunctionSubfieldOver L → y ∈ C.FunctionSubfieldOver L →
      δ^[n] (x + y) = δ^[n] x + δ^[n] y := by
    intro n x y hx hy
    have e := congrArg (fun z : C.FunctionSubfieldOver L => (z : C.F))
      (iterate_map_add (SubfieldDerivationOfFunction _ δ hd) n ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [Subfield.coe_add, coe_subfieldDerivation_iterate _ δ hd] at e
    exact e
  have hsubi : ∀ (n : ℕ) (x y : C.F), x ∈ C.FunctionSubfieldOver L → y ∈ C.FunctionSubfieldOver L →
      δ^[n] (x - y) = δ^[n] x - δ^[n] y := by
    intro n x y hx hy
    have := hadd n (x - y) y (Subfield.sub_mem _ hx hy) hy
    rw [sub_add_cancel] at this
    rw [this]; ring
  have hregi : ∀ (n : ℕ) (V : C.CurvePlace₂) (f : C.F), f ∈ C.FunctionSubfieldOver L → f ∈ V.1 → δ^[n] f ∈ V.1 := by
    intro n
    induction n with
    | zero => intro V f _ hf; exact hf
    | succ n ih =>
      intro V f hfL hfV
      rw [Function.iterate_succ_apply']
      exact hreg V _ (hmem n f hfL) (ih V f hfL hfV)
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have hne : ∀ V, γ V ≠ 0 := by
    intro V h0
    obtain ⟨t, ht⟩ := hun V
    have := (hγ V).2 t ht
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero V ht) this.symm
  have hrsadd := residue_add₂ hp hU hC Δ
  have hrs0 : ∀ V, Δ.rs V 0 = 0 := by
    intro V; have := hrsadd V 0 0; simp only [add_zero] at this; linear_combination -this
  have hrsneg : ∀ V x, Δ.rs V (-x) = -Δ.rs V x := by
    intro V x; have := hrsadd V x (-x); rw [add_neg_cancel, hrs0] at this; linear_combination -this
  have hrssub : ∀ V x y, Δ.rs V (x - y) = Δ.rs V x - Δ.rs V y := by
    intro V x y; rw [sub_eq_add_neg, hrsadd, hrsneg]; ring
  have hgL : ∀ V, δ (γ V) / γ V ∈ C.FunctionSubfieldOver L := fun V =>
    Subfield.div_mem _ (hd _ (hγ V).1 _ (hγ V).1).1 (hγ V).1
  obtain ⟨φ, hφL, hφ⟩ := exists_logDeriv_sub_regular hRs hp hU hC Δ L δ hd
    (fun V _ f hf hfV => hreg V f hf hfV) X hX γ hγ
  have hav : ∀ w : C.F, Δ.av δ 0 X γ w = ∑ V ∈ X.support, Δ.rs V (δ (γ V) / γ V * w) := by
    intro w; unfold CoordinateDerivation₂.av; simp
  have hzero : ∀ n : ℕ, δ^[n] 0 = 0 := by
    intro n
    have e := coe_subfieldDerivation_iterate _ δ hd n 0
    simp only [iterate_map_zero, ZeroMemClass.coe_zero] at e
    exact e.symm
  set S := X.support with hS
  set ψ : C.F := (if C.inf ∈ S then (δ (γ C.inf) / γ C.inf) else 0) - φ with hψ
  have hψL : ψ ∈ C.FunctionSubfieldOver L := by
    refine Subfield.sub_mem _ ?_ hφL
    split_ifs
    · exact hgL _
    · exact Subfield.zero_mem _
  have hres : ∀ i : ℕ, ∑ V ∈ insert C.inf S, Δ.rs V (δ^[i] φ * h) = 0 := by
    intro i
    rw [← (hRs p K k Ω hp hU C hC Δ).1 (δ^[i] φ * h)]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro V hV
    by_contra hVS
    have hVS' : V ∉ insert C.inf S := fun hm => hVS (Finset.mem_coe.2 hm)
    have hVinf : V ≠ C.inf := fun e => hVS' (e ▸ Finset.mem_insert_self _ _)
    have hVX : X V = 0 :=
      Finsupp.notMem_support_iff.1 (fun hm => hVS' (Finset.mem_insert_of_mem hm))
    obtain ⟨t, ht⟩ := hun V
    have hv1 : V.1.valuation (γ V) = 1 := by rw [(hγ V).2 t ht, hVX, zpow_zero]
    have hγm : γ V ∈ V.1 := (V.1.valuation_le_one_iff _).1 hv1.le
    have hγi : (γ V)⁻¹ ∈ V.1 := by rw [← V.1.valuation_le_one_iff, map_inv₀, hv1, inv_one]
    have hgV : (δ (γ V) / γ V) ∈ V.1 := by
      rw [div_eq_mul_inv]; exact V.1.mul_mem _ _ (hreg V _ (hγ V).1 hγm) hγi
    have hφV : φ ∈ V.1 := by
      have := V.1.sub_mem hgV (hφ V hVinf)
      simpa using this
    exact (Function.mem_support.1 hV)
      (PadicSections.G.Mv.RegularDifferentialsPart22.regularDifferentials_lemma2 hp hU hC Δ (hregi i V φ hφL hφV) hh)
  have hT : ∀ i : ℕ, ∑ V ∈ S, Δ.rs V (δ^[i] ((δ (γ V) / γ V)) * h) = Δ.rs C.inf (δ^[i] ψ * h) := by
    intro i
    have hloc : ∀ V ∈ S, V ≠ C.inf → Δ.rs V (δ^[i] ((δ (γ V) / γ V)) * h) = Δ.rs V (δ^[i] φ * h) := by
      intro V _ hV
      have e : δ^[i] ((δ (γ V) / γ V)) * h = δ^[i] φ * h + (δ^[i] ((δ (γ V) / γ V)) - δ^[i] φ) * h := by ring
      rw [e, hrsadd, ← hsubi i _ _ (hgL V) hφL, PadicSections.G.Mv.RegularDifferentialsPart22.regularDifferentials_lemma2 hp hU hC Δ
        (hregi i V _ (Subfield.sub_mem _ (hgL V) hφL) (hφ V hV)) hh, add_zero]
    by_cases hinf : C.inf ∈ S
    · have hins : insert C.inf S = S := Finset.insert_eq_of_mem hinf
      have h0 := hres i
      rw [hins, ← Finset.add_sum_erase S _ hinf] at h0
      rw [← Finset.add_sum_erase S _ hinf]
      rw [Finset.sum_congr rfl (fun V hV => hloc V (Finset.mem_of_mem_erase hV)
        (Finset.ne_of_mem_erase hV))]
      have hψe : ψ = (δ (γ C.inf) / γ C.inf) - φ := by simp only [ψ, if_pos hinf]
      rw [hψe, hsubi i _ _ (hgL _) hφL, sub_mul, hrssub]
      linear_combination h0
    · have h0 := hres i
      rw [Finset.sum_insert hinf] at h0
      rw [Finset.sum_congr rfl (fun V hV => hloc V hV (fun e => hinf (e ▸ hV)))]
      have hψe : ψ = 0 - φ := by simp only [ψ, if_neg hinf]
      rw [hψe, hsubi i _ _ (Subfield.zero_mem _) hφL, hzero, zero_sub, neg_mul, hrsneg]
      linear_combination h0
  have hTD : ∀ i : ℕ, Δ.rs C.inf (δ^[i] ψ * h) = D^[i] (Δ.rs C.inf (ψ * h)) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (derivation_residue_infinity_mul hKa hp hU C hC Δ L D δ hkL hDer hLf hk _ h (hmem i ψ hψL) hhk).symm
  have hT0 : Δ.av δ 0 X γ h = Δ.rs C.inf (ψ * h) := by
    have := hT 0
    simp only [Function.iterate_zero, id_eq] at this
    rw [hav]; exact this
  have hterm : ∀ V ∈ S, Δ.rs V ((δ (γ V) / γ V) * Δ.CartierOperator p h) ^ p = -Δ.rs V (δ^[p - 1] ((δ (γ V) / γ V)) * h) := by
    intro V _
    rw [← hCa.2.1.2.1 ((δ (γ V) / γ V)) h, (hCa.2.2.2.2.2.2 V _).1,
      jacobson_logDeriv_pow_eq_neg_iterate p (C.FunctionSubfieldOver L) δ hd hpz (γ V) (hγ V).1 (hne V), neg_mul, hrsneg]
  rw [hav, sum_pow_char, hT0, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
    hT (p - 1), hTD (p - 1)]

end PadicSections.G.Mv
