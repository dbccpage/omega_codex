import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FiniteExtension

set_option autoImplicit false

open NumberField ArtinGalois.Data ArtinGalois.BMid ArtinGalois.DeformationLinkStatements
open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.B3full

theorem samePl_mono {a b : DworkFamily.St.Fld} (h : a ≤ b) {P P' : Ideal DworkFamily.St.Zb} (hP : LieOverSamePlace b P P') : LieOverSamePlace a P P' := by
  unfold LieOverSamePlace at hP ⊢
  ext x
  let x' : 𝓞 b := ⟨IntermediateField.inclusion h x.1,
    map_isIntegral_int (IntermediateField.inclusion h).toRingHom x.2⟩
  have e : algebraMap (𝓞 a) DworkFamily.St.Zb x = algebraMap (𝓞 b) DworkFamily.St.Zb x' := Subtype.ext rfl
  have := SetLike.ext_iff.1 hP x'
  simp only [Ideal.mem_comap, Ideal.under] at this ⊢
  rw [e]
  exact this

theorem sub_fn {F : ℕ → DworkFamily.St.Fld} (hm : Monotone F) (he : ∀ x, ∃ n, x ∈ F n) (N : DworkFamily.St.Fld)
    (hN : FiniteDimensional ℚ N) : ∀ᶠ n in Filter.atTop, N ≤ F n := by
  obtain ⟨T, hT⟩ := (Module.Finite.iff_fg (N := Subalgebra.toSubmodule N.toSubalgebra)).1 hN
  choose n hn using he
  refine Filter.eventually_atTop.2 ⟨T.sup n, fun k hk x hx => ?_⟩
  have hsub : Submodule.span ℚ (T : Set DworkFamily.St.Qb) ≤ Subalgebra.toSubmodule (F k).toSubalgebra :=
    Submodule.span_le.2 fun y hy => hm ((Finset.le_sup hy).trans hk) (hn y)
  exact hsub (hT ▸ hx)

theorem reps {R Gen : CharactersWithLocalConditions.G → Prop} (N : CharactersWithLocalConditions.Fld) (hN : FiniteDimensional ℚ N)
    (h : ∀ O : Set CharactersWithLocalConditions.G, IsOpen O → (∃ g ∈ O, R g) → ∃ g ∈ O, R g ∧ Gen g) :
    ∃ gs : Finset CharactersWithLocalConditions.G, (∀ g ∈ gs, R g ∧ Gen g) ∧ ∀ g, R g → ∃ i ∈ gs, g⁻¹ * i ∈ CharactersWithLocalConditions.Gal N := by
  have ho := gal_open N hN
  have : Finite (CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal N) := Subgroup.quotient_finite_of_isOpen _ ho
  have hq : ∀ q : {q : CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal N // ∃ g, R g ∧ QuotientGroup.mk g = q},
      ∃ g, R g ∧ Gen g ∧ QuotientGroup.mk g = q.1 := by
    rintro ⟨q, g, hg, rfl⟩
    obtain ⟨i, hi, hRi⟩ := h _ (ho.preimage (continuous_const_mul g⁻¹)) ⟨g, by simp, hg⟩
    exact ⟨i, hRi.1, hRi.2, (QuotientGroup.eq.2 hi).symm⟩
  choose f hf hf' hfq using hq
  have := Fintype.ofFinite {q : CharactersWithLocalConditions.G ⧸ CharactersWithLocalConditions.Gal N // ∃ g, R g ∧ QuotientGroup.mk g = q}
  refine ⟨Finset.univ.image f, fun g hg => ?_, fun g hg => ⟨f ⟨_, g, hg, rfl⟩, by simp, ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨hf q, hf' q⟩
  · exact QuotientGroup.eq.1 (hfq ⟨_, g, hg, rfl⟩).symm

theorem frob_conv {F : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {f : DworkFamily.St.AbsGaloisRat} (h : CharactersWithLocalConditions.IsFrob F P f) :
    DworkFamily.St.IsFrob F P f := h

theorem full (H : ArtinGalois.AutomorphyLiftingGlobalData.Claims) : FullAll := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hd
  by_cases hF : FiniteDimensional ℚ d9.F
  swap
  · refine ⟨∅, fun g hg => absurd hg (Finset.notMem_empty g), fun d11 => absurd ?_ hF⟩
    obtain ⟨h1, h2, -⟩ := d11.fin 0
    exact FiniteDimensional.of_injective (IntermediateField.inclusion h2).toLinearMap
      (IntermediateField.inclusion_injective h2)
  obtain ⟨-, -, -, -, HA⟩ := H
  obtain ⟨-, -, -, -, -, h9⟩ := HA p d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨-, hax, h10⟩ := h9 d9
  obtain ⟨hB, c, hc⟩ := h10 d10
  have hPv : SmallV d8 d8.Pv := ⟨d8.hPv.1,
    (samePl_mono le_sup_left d8.hPv.2.1).trans d7.hfv.2, ?_⟩
  swap
  · exact fun σ P hP h => d8.hPv.2.2 σ P hP h
  obtain ⟨⟨dW, a, hW⟩, tt, htt⟩ := hax c hc _ hPv
  have hgen := (hB c hc _ hPv dW a hW tt htt).2.1.2.2
  have hFs : FiniteDimensional ℚ S.F := by rw [hd.F]; exact hF
  obtain ⟨N, hN, hN2⟩ := exists_finite_field_gal_subset (p := p) (m := S.m) hFs S.rb S.mod.ringComplete S.mod.lift S.mod.fin
  have hN' : FiniteDimensional ℚ (N ⊔ S.F : CharactersWithLocalConditions.Fld) := fin_sup hN hFs
  obtain ⟨gs₀, hgs, hcov⟩ := reps (N ⊔ S.F) hN' hgen
  refine ⟨gs₀, hgs, fun d11 hsub Q hQP hQ => ?_⟩
  refine (sub_fn d11.mono d11.exh _ hN').mono fun m hm => ?_
  have hi : ∀ i : d11.gs, (i.1)⁻¹ * (Q m).φ i ∈ CharactersWithLocalConditions.Gal (N ⊔ S.F) := by
    intro i
    have hfr := frob_conv ((hQ m).frob i)
    rw [hQP m i] at hfr
    have key := (d11.frob i.1 i.2 m).2.2 _ hfr
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have hk := key x (hm hx)
    rw [inv_inv] at hk
    rw [AlgEquiv.mul_apply, hk]
    exact i.1.symm_apply_apply x
  have hs : ∀ g, d2.ω g = -1 ↔ g S.s ≠ S.s := by
    intro g
    rw [hd.s]
    unfold I2.ω quad
    split_ifs with hq <;> simp [hq]
  have hW' : ∀ g, g ∈ CharactersWithLocalConditions.Gal (S.W ⊔ AutomorphyLiftingStatement.cyc p) ⊓ CharactersWithLocalConditions.Gal S.F ↔
      g ∈ CharactersWithLocalConditions.Gal (d9.K ⊔ d10.Ω) ⊓ CharactersWithLocalConditions.Gal d9.F := by
    intro g
    have e : (S.W ⊔ AutomorphyLiftingStatement.cyc p) ⊔ S.F = (d9.K ⊔ d10.Ω) ⊔ d9.F := by
      have ec : AutomorphyLiftingStatement.cyc p = DworkFamily.St.cyc p := rfl
      rw [hd.W, hd.F, ec, I9.K, Kf]
      ac_nf
    rw [← gal_sup, ← gal_sup, e]
  refine ⟨fun i => ⟨i.1, ?_, hN2 _ (gal_anti le_sup_left (hi i))⟩, fun g hg => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := d11.refl i.1 i.2
    obtain ⟨a, b⟩ := Subgroup.mem_inf.1 ((hW' i.1).2 ⟨h2, h1⟩)
    exact ⟨b, a, (hs _).1 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hg
    obtain ⟨a, b⟩ := Subgroup.mem_inf.1 ((hW' g).1 ⟨h2, h1⟩)
    obtain ⟨i, hi₀, hgi⟩ := hcov g ⟨b, a, (hs _).2 h3⟩
    refine ⟨⟨i, hsub hi₀⟩, hN2 _ (gal_anti (le_sup_left : N ≤ N ⊔ S.F) ?_)⟩
    simpa [mul_assoc] using mul_mem hgi (hi ⟨i, hsub hi₀⟩)

end ArtinGaloisProofs.B3full

theorem ArtinGalois.AutomorphyLiftingGlobalData.n_full_holds : ArtinGalois.AutomorphyLiftingGlobalData.N_full := fun H => ArtinGaloisProofs.B3full.full H

theorem ArtinGalois.AutomorphyLiftingGlobalData.n_link_holds : ArtinGalois.AutomorphyLiftingGlobalData.N_link := by
  intro hS hF hT p _ d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨d9, h9⟩ := hS p d1 d2 d3 d4 d5 d6 d7 d8
  refine ⟨d9, fun d10 => ?_⟩
  obtain ⟨S, x₀, x₁, r₀, r₁, hd⟩ := h9 d10
  obtain ⟨gs₀, hgs, hfull⟩ := hF p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hd
  refine ⟨S, x₀, x₁, r₀, r₁, hd, gs₀, hgs, fun d11 hsub Q hP hOk => ?_⟩
  refine hT p S x₀ x₁ r₀ r₁ _ Q hd.pts ((hfull d11 hsub Q hP hOk).mono fun m hm => ⟨?_, hm⟩)
  rw [hd.F]
  exact hOk m
