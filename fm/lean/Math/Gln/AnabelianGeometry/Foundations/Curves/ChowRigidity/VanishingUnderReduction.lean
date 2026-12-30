import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Uniformizers

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem constantLiftValueVanishes_of (hAR2 : DerivationReductionSpecialization) (hComm : DerivationCommutesWithReduction₂) (hGl : ReducedRiemannRochSpanned) (hRs : ResidueStatement) :
    ConstantValueAtInfinityVanishes := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
    hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ h hh hhb hak
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hF
  set E₂ := C'.ptF L₁ P ⊔ IntermediateField.adjoin K {b} with hE₂
  have hinf : Infinite (E₂ ⊓ k0 K k Ω : IntermediateField K Ω) := by
    haveI := infinite_of_isSepClosed hK
    refine Infinite.of_injective (fun c : K => (⟨algebraMap K Ω c,
      ⟨E₂.algebraMap_mem c, (k0 K k Ω).algebraMap_mem c⟩⟩ : (E₂ ⊓ k0 K k Ω : IntermediateField K Ω))) ?_
    intro c d hcd
    exact (algebraMap K Ω).injective (congrArg Subtype.val hcd)
  have hhk : h ∈ C.FunctionSubfieldOver (k0 K k Ω) := FL_mono₂ C bot_le hhb
  obtain ⟨s, hsext, hsP⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C' hC' (k0 K k Ω) P le_rfl hP).1
    (TrivialSpecialization Ω) C'.inf (trivialSpecialization_ov _)
  have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsext c hc c (trivialSpecialization_to c)
  obtain ⟨u, rd, rp, hR⟩ := jR_holds p K k Ω hp hU C hC s hs
  obtain ⟨u', rd', rp', hR'⟩ := jR_holds p K k Ω hp hU C' hC' s hs
  have hPi := hsP u' rd' rp' hR'
  have hcomm := hComm p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
    hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ s u rd rp u' rd' rp' hs hR hR' hPi
  have hku : ∀ f ∈ C.FunctionSubfieldOver E₂, f ∈ u → δ f ∈ u := fun f hf hfu => (hcomm f hf hfu).1
  obtain ⟨γ₀, hγ₀E, hγ₀u, hord, hm, hTo⟩ := hAR2 p K k Ω hp hU C hC Δ s u rd rp hs hR E₂ D δ 0
    (X + y) γ h hinf hDer hLf (Subfield.zero_mem _) hKp hku (Or.inl rfl) hXyG hγ hh hhk
  set T := (X + y).support.image rp with hT
  obtain ⟨hw1, hρ1⟩ := hTo
  obtain ⟨hw2, hρ2⟩ := hs _ hak
  have haeq : Δ.av δ 0 (X + y) γ h = ∑ y' ∈ T, Δ.rs y' (rd ⟨_, hm⟩) := by
    rw [← hρ1]; exact hρ2.symm
  rw [haeq]
  have hγ₀m : γ₀ ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hγ₀u)
  have hγ₀i : γ₀⁻¹ ∈ u := by rw [← u.valuation_le_one_iff, map_inv₀, hγ₀u, inv_one]
  obtain ⟨hδγu, hδγ, hgE⟩ := hcomm γ₀ hγ₀E hγ₀m
  obtain ⟨hhu, hrdh⟩ := hR.2.2.2.1 h hhk
  set g := rd ⟨γ₀, hγ₀m⟩ with hg
  have hgi : rd ⟨γ₀⁻¹, hγ₀i⟩ = g⁻¹ := by
    have hγ0 : γ₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hγ₀u; exact zero_ne_one hγ₀u
    have e : (⟨γ₀, hγ₀m⟩ : u) * ⟨γ₀⁻¹, hγ₀i⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hγ0)
    have := congrArg rd e
    rw [map_mul, map_one] at this
    exact (eq_inv_of_mul_eq_one_right this)
  have hg0 : g ≠ 0 := by
    intro h0
    have hγ0 : γ₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hγ₀u; exact zero_ne_one hγ₀u
    have e : (⟨γ₀, hγ₀m⟩ : u) * ⟨γ₀⁻¹, hγ₀i⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hγ0)
    have := congrArg rd e
    rw [map_mul, map_one, ← hg, h0, zero_mul] at this
    exact zero_ne_one this
  have hterm : rd ⟨_, hm⟩ = δ g / g * h := by
    have e : (⟨δ γ₀ / γ₀ * h, hm⟩ : u) = ⟨δ γ₀, hδγu⟩ * ⟨γ₀⁻¹, hγ₀i⟩ * ⟨h, hhu⟩ :=
      Subtype.ext (by simp [div_eq_mul_inv])
    rw [e, map_mul, map_mul, hδγ, hgi, hrdh, div_eq_mul_inv]
  simp only [hterm]
  have hγ0 : γ₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hγ₀u; exact zero_ne_one hγ₀u
  obtain ⟨Dγ, hDγ⟩ := hbase.2.2.1 γ₀ hγ0
  obtain ⟨Dg, hDg⟩ := hbase.2.2.1 g hg0
  have hDgm : Dg = Finsupp.mapDomain rp Dγ := hR.2.2.2.2.2.2.1 ⟨γ₀, hγ₀m⟩ Dγ Dg hg0 hDγ hDg
  have hprin : Finsupp.mapDomain rp (X + y) ∈ B.Prin Ω C.F := by
    rw [Finsupp.mapDomain_add]
    refine add_mem (hred s u rd rp u' rd' rp' hs hR hR' hPi) ?_
    obtain ⟨fy, hfy0, hfy⟩ := hy
    obtain ⟨c, hc⟩ := hR.2.2.2.2.1 fy
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero, Valuation.zero_iff] at hc; exact hfy0 hc
    set f' := fy / algebraMap Ω C.F c
    have hcu : u.valuation (algebraMap Ω C.F c) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).2 hc0
    have hf'1 : u.valuation f' = 1 := by
      rw [map_div₀, hc, div_self hcu]
    have hf'm : f' ∈ u := (u.valuation_le_one_iff _).1 (le_of_eq hf'1)
    have hf'i : f'⁻¹ ∈ u := by rw [← u.valuation_le_one_iff, map_inv₀, hf'1, inv_one]
    have hf'0 : f' ≠ 0 := div_ne_zero hfy0 ((map_ne_zero _).2 hc0)
    have hrf0 : rd ⟨f', hf'm⟩ ≠ 0 := by
      intro h0
      have e : (⟨f', hf'm⟩ : u) * ⟨f'⁻¹, hf'i⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hf'0)
      have := congrArg rd e
      rw [map_mul, map_one, h0, zero_mul] at this
      exact zero_ne_one this
    have hdf' : B.IsDivOf Ω C.F f' y := by
      intro V t ht
      rw [map_div₀, PlaceValuationUnits.const_val p K k Ω hp hU C hC V hc0, div_one]
      exact hfy V t ht
    obtain ⟨Dr, hDr⟩ := hbase.2.2.1 _ hrf0
    have := hR.2.2.2.2.2.2.1 ⟨f', hf'm⟩ y Dr hrf0 hdf' hDr
    exact ⟨_, hrf0, this ▸ hDr⟩
  obtain ⟨ψ, hψE, hψ0, hψ⟩ := exists_rational_generator_principal C hC hprin
    (hGl p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred L₁ b hL₁ hbk hbp hbL D δ y γ
      hDer hD0 hD1 hLf hKp hδ0 hy hXyG hγ s u rd rp u' rd' rp' hs hR hR' hPi)
  have hXT : ∀ x : C.CurvePlace₂, rp x ∈ T → Dγ x = (X + y) x := by
    intro x hx
    obtain ⟨τ, hτ⟩ := hbase.2.1 x
    exact valuation_unif_zpow_injective x hτ ((hDγ x τ hτ).symm.trans (hord x hx τ hτ))
  have hDgT : ∀ z ∈ T, Dg z = Finsupp.mapDomain rp (X + y) z := by
    intro z hz
    have e : Dγ = (X + y) + (Dγ - (X + y)) := by abel
    rw [hDgm, e, Finsupp.mapDomain_add, Finsupp.add_apply, add_eq_left]
    by_contra hne
    have hmem : z ∈ (Finsupp.mapDomain rp (Dγ - (X + y))).support := Finsupp.mem_support_iff.2 hne
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hx
    exact hx (hXT x (hxz ▸ hz))
  have hsuppT : ∀ V : C.CurvePlace₂, V ∉ T → Finsupp.mapDomain rp (X + y) V = 0 := by
    intro V hV
    by_contra hne
    exact hV (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne))
  set φ := g / ψ with hφ
  have hφE : φ ∈ C.FunctionSubfieldOver E₂ := div_mem hgE hψE
  have hφ0 : φ ≠ 0 := div_ne_zero hg0 hψ0
  have hφunit : ∀ z ∈ T, z.1.valuation φ = 1 := by
    intro z hz
    obtain ⟨τ, hτ⟩ := hbase.2.1 z
    have h1 := hDg z τ hτ
    have h2 := hψ z τ hτ
    rw [hDgT z hz] at h1
    have hψv : z.1.valuation ψ ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hψ0
    rw [hφ, map_div₀, h1, ← h2, div_self hψv]
  have hψunit : ∀ V : C.CurvePlace₂, V ∉ T → V.1.valuation ψ = 1 := by
    intro V hV
    obtain ⟨τ, hτ⟩ := hbase.2.1 V
    rw [hψ V τ hτ, hsuppT V hV, zpow_zero]
  have hmem1 : ∀ {V : C.CurvePlace₂} {f : C.F}, V.1.valuation f = 1 → f ∈ V.1 ∧ f⁻¹ ∈ V.1 := by
    intro V f hf
    exact ⟨(V.1.valuation_le_one_iff _).1 (le_of_eq hf),
      by rw [← V.1.valuation_le_one_iff, map_inv₀, hf, inv_one]⟩
  have hδreg : ∀ (V : C.CurvePlace₂), ∀ f ∈ C.FunctionSubfieldOver E₂, f ∈ V.1 → δ f ∈ V.1 := by
    intro V f hf hfV
    have := hKp V f hf hfV
    simpa using this
  have hgφψ : g = φ * ψ := by rw [hφ, div_mul_cancel₀ _ hψ0]
  have hlog : δ g / g = δ φ / φ + δ ψ / ψ := by
    have hL := (hLf.1 φ hφE ψ hψE).2.2
    rw [hgφψ, hL]
    field_simp
    ring
  have hsplit : ∀ z : C.CurvePlace₂, Δ.rs z (δ g / g * h) = Δ.rs z (δ φ / φ * h) + Δ.rs z (δ ψ / ψ * h) := by
    intro z
    rw [hlog, add_mul, residue_add₂ hp hU hC Δ]
  rw [Finset.sum_congr rfl (fun z _ => hsplit z), Finset.sum_add_distrib]
  have hA : ∑ z ∈ T, Δ.rs z (δ φ / φ * h) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    obtain ⟨hφz, hφiz⟩ := hmem1 (hφunit z hz)
    refine rs_mul_eq_zero_of_mem_om_zero hp hU hC Δ z ?_ hh
    rw [div_eq_mul_inv]
    exact z.1.mul_mem _ _ (hδreg z φ hφE hφz) hφiz
  have hB : ∑ z ∈ T, Δ.rs z (δ ψ / ψ * h) = 0 := by
    rw [← finsum_eq_sum_of_support_subset (fun z => Δ.rs z (δ ψ / ψ * h)) ?_]
    · exact (hRs p K k Ω hp hU C hC Δ).1 _
    · intro V hV
      by_contra hVT
      apply hV
      obtain ⟨hψV, hψiV⟩ := hmem1 (hψunit V hVT)
      refine rs_mul_eq_zero_of_mem_om_zero hp hU hC Δ V ?_ hh
      rw [div_eq_mul_inv]
      exact V.1.mul_mem _ _ (hδreg V ψ hψE hψV) hψiV
  rw [hA, hB, add_zero]

end PadicSections.G.Mv
