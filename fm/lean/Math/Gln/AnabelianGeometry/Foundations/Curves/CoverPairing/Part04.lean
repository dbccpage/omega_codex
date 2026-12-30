import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.PairingIdentity
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.ReductionToPairing
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part03

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem prB_of_dict_au0_ca0_ksE (hdictionary : CoverEigenDictionary) (hAu0 : CurveAutomorphismProperties) (hCa0 : CartierOperatorStatement) (hKsE : KsE) : PrB := by
  intro p k Ω _ _ _ hp hU l _ hl C C' Cm Cm' hC hC' hCm hCm' L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks'
    hFm' hKs' G G' _ _ _ _ φ hφ hG' j j' ρ ρ' hCov hCov' χ s hs ho Δm Δm' hΔm hΔm' hOd F₂ F₂' hF₂ hF₂'
    ks₂ ks₂' hks₂ hks₂' htr hinv htr' hinv' A₀ B₀ hPQ hpair ψ a ha hψφ hNV E c' ψ₁ hψ₁ D₁ D₁' hKx hKx'
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨hcG, hcG'⟩ := not_dvd_card_of_injective p l hp (Fact.out : l.Prime) hl φ hφ hG'
  have hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hcG
  have hG0' : ((Fintype.card G' : ℕ) : Ω) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hcG'
  have hj : ∀ g (x : C.F), ρ g (j x) = j x := fun g x => ((hCov.2.2.2.2 (j x)).1 ⟨x, rfl⟩) g
  have hj' : ∀ g (x : C'.F), ρ' g (j' x) = j' x := fun g x => ((hCov'.2.2.2.2 (j' x)).1 ⟨x, rfl⟩) g
  have ht : ∀ g, ρ g Δm.t₀ = Δm.t₀ := fun g => by rw [hΔm]; exact hj g _
  have ht' : ∀ g, ρ' g Δm'.t₀ = Δm'.t₀ := fun g => by rw [hΔm']; exact hj' g _
  have hsh : ∀ g h, Δm.sh (ρ g) h = ρ g h := fun g h => sh_eq_apply_of_fixes_coordinate Δm (ρ g) (ht g) h
  have hsh' : ∀ g h, Δm'.sh (ρ' g) h = ρ' g h := fun g h => sh_eq_apply_of_fixes_coordinate Δm' (ρ' g) (ht' g) h
  have au := fun g => hAu0 p k k Ω hp hU Cm hCm.1 Δm (ρ g) (hCov.2.2.2.1 g)
  have au' := fun g => hAu0 p k k Ω hp hU Cm' hCm'.1 Δm' (ρ' g) (hCov'.2.2.2.1 g)
  have hOm : ∀ g, ∀ h ∈ Δm.FormsWithBoundedPoles 0, ρ g h ∈ Δm.FormsWithBoundedPoles 0 := by
    intro g h hh; rw [← hsh]; exact (au g).1 h hh
  have hOm' : ∀ g, ∀ h ∈ Δm'.FormsWithBoundedPoles 0, ρ' g h ∈ Δm'.FormsWithBoundedPoles 0 := by
    intro g h hh; rw [← hsh']; exact (au' g).1 h hh
  have hcommSh : ∀ g (h : Cm.F), Δm.CartierOperator p (Δm.sh (ρ g) h) = Δm.sh (ρ g) (Δm.CartierOperator p h) :=
    fun g h => (au g).2.2.2.1 h
  have hcomm : ∀ g (h : Cm.F), Δm.CartierOperator p (ρ g h) = ρ g (Δm.CartierOperator p h) := by
    intro g h; rw [← hsh, ← hsh]; exact hcommSh g h
  have hcomm' : ∀ g (h : Cm'.F), Δm'.CartierOperator p (ρ' g h) = ρ' g (Δm'.CartierOperator p h) := by
    intro g h; rw [← hsh', ← hsh']; exact (au' g).2.2.2.1 h
  obtain ⟨-, ⟨hadd, hfp, -⟩, -, -, hOmCa, -, -⟩ := hCa0 p k k Ω hp hU Cm hCm.1 Δm
  obtain ⟨-, ⟨hadd', hfp', -⟩, -, -, hOmCa', -, -⟩ := hCa0 p k k Ω hp hU Cm' hCm'.1 Δm'
  obtain ⟨-, -, -, -, braidFactA, -, -⟩ := hCa0 p k k Ω hp hU C hC.1 Δ
  obtain ⟨-, -, -, -, hOmC', -, -⟩ := hCa0 p k k Ω hp hU C' hC'.1 Δ'
  obtain ⟨hCaA, hCaB, hA3, hB4, hA5, hB6⟩ := hPQ
  obtain ⟨y₁, Dy, hy0, hEy, hdy, hPy⟩ := hKx
  obtain ⟨y₁', Dy', hy0', hEy', hdy', hPy'⟩ := hKx'
  have dC := fun (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (E' : ℕ) =>
    hdictionary p k Ω hp hU C Cm hC.1 hCm.1 Δ G hcG j ρ hCov Δm hΔm (ψ₁.comp φ) y₁ Dy D₁ hy0 hEy hdy hPy σ hσ E'
  have dC' := fun (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (E' : ℕ) =>
    hdictionary p k Ω hp hU C' Cm' hC'.1 hCm'.1 Δ' G' hcG' j' ρ' hCov' Δm' hΔm' ψ₁ y₁' Dy' D₁' hy0' hEy' hdy' hPy'
      σ hσ E'
  have hl₂ := SemilinearSurjectivity.kodairaSpencer_linear hKsE hp hU hCm.1 Δm hSL hF₂ hD hks₂
  have hl₂' := SemilinearSurjectivity.kodairaSpencer_linear hKsE hp hU hCm'.1 Δm' hSL hF₂' hD hks₂'
  obtain ⟨N, hNc, hNmod⟩ := QuadraticDifferentialProducts.n_choice p (Fintype.card G * Fintype.card G') c' hp
    (fun h => (Nat.Prime.dvd_mul hp).mp h |>.elim hcG hcG')
  have hN1 : ∀ χ' : G →* Ωˣ, χ' ^ (p ^ N) = χ' := fun χ' =>
    QuadraticDifferentialProducts.character_pow_eq_self_of_modEq_one χ' _ (Nat.ModEq.of_mul_right _ hNmod)
  have hN2 : ∀ χ' : G' →* Ωˣ, χ' ^ (p ^ N) = χ' := fun χ' =>
    QuadraticDifferentialProducts.character_pow_eq_self_of_modEq_one χ' _ (Nat.ModEq.of_mul_left _ hNmod)
  have hcompPow : ∀ (z : ℤ), (ψ₁.comp φ) ^ z = (ψ₁ ^ z).comp φ := by
    intro z; refine MonoidHom.ext fun g => ?_; simp
  have hψz : ψ₁ ^ ((1 : ℤ) * (p : ℤ) ^ E) = ψ := by rw [LinearPullback.zpow_one_mul_natCast_pow, hψ₁]
  have hψzN : ψ₁ ^ ((1 : ℤ) * (p : ℤ) ^ (E + N)) = ψ := by
    rw [LinearPullback.zpow_one_mul_natCast_pow, pow_add, pow_mul, hψ₁, hN2]
  have hψzn : ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) = ψ⁻¹ := by rw [LinearPullback.zpow_neg_one_mul_pow, hψ₁]
  have hψznN : ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E + N)) = ψ⁻¹ := by
    rw [LinearPullback.zpow_neg_one_mul_pow, pow_add, pow_mul, hψ₁, hN2]
  have hEφ : (ψ₁.comp φ) ^ ((1 : ℤ) * (p : ℤ) ^ E) = ψ.comp φ := by rw [hcompPow, hψz]
  have memH : ∀ h : Δ.FormsWithBoundedPoles (p ^ E • D₁), y₁ ^ ((1 : ℤ) * (p : ℤ) ^ E) * j h ∈ Δm.FormsWithBoundedPoles 0 := fun h =>
    (((dC 1 (Or.inl rfl) E).1 _).mpr ⟨h, by rw [LinearPullback.one_mul_pow_zsmul]; exact h.2, rfl⟩).1
  let Hsub : Δ.FormsWithBoundedPoles (p ^ E • D₁) →ₗ[Ω] Δm.FormsWithBoundedPoles 0 :=
    { toFun := fun h => ⟨y₁ ^ ((1 : ℤ) * (p : ℤ) ^ E) * j h, memH h⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add])
      map_smul' := fun c a => Subtype.ext (by simp [mul_smul_comm]) }
  let ΦA : Δ.FormsWithBoundedPoles (p ^ E • D₁) →ₗ[Ω] Cm'.F :=
    (CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ).comp ((Δm'.FormsWithBoundedPoles 0).subtype.comp (A₀.comp Hsub))
  have hΦA : ∀ v, ∃ h' ∈ Δ'.FormsWithBoundedPoles (((1 : ℤ) * (p : ℤ) ^ E) • D₁'),
      ΦA v = y₁' ^ ((1 : ℤ) * (p : ℤ) ^ E) * j' h' := by
    intro v
    refine ((dC' 1 (Or.inl rfl) E).1 _).mp ⟨?_, ?_⟩
    · exact CharacterProjectorCartier.isotypicProjector_mem ρ' ψ _ hOm' _ (A₀ (Hsub v)).2
    · rw [hψz]; exact CharacterProjectorCartier.isCharacterEigenvector_isotypicProjector ρ' ψ _
  obtain ⟨A, hA⟩ := LinearPullback.down_lin j' y₁' hy0' _ _ ΦA hΦA
  have memY : ∀ η : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')), y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j' η ∈ Δm'.FormsWithBoundedPoles 0 := fun η =>
    (((dC' (-1) (Or.inr rfl) E).1 _).mpr ⟨η, by rw [LinearPullback.neg_one_mul_pow_zsmul]; exact η.2, rfl⟩).1
  let Ysub : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) →ₗ[Ω] Δm'.FormsWithBoundedPoles 0 :=
    { toFun := fun η => ⟨y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j' η, memY η⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add])
      map_smul' := fun c a => Subtype.ext (by simp [mul_smul_comm]) }
  set κ : Ω := -((Fintype.card G : Ω) * ((Fintype.card G' : Ω))⁻¹) with hκ
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact neg_ne_zero.mpr (mul_ne_zero hG0 (inv_ne_zero hG0'))
  let ΦB : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) →ₗ[Ω] Cm.F := κ • ((Δm.FormsWithBoundedPoles 0).subtype.comp (B₀.comp Ysub))
  have hBeq : ∀ (g : G) (η : Δm'.FormsWithBoundedPoles 0),
      ((B₀ ⟨ρ' (φ g) η, hOm' (φ g) η η.2⟩ : Δm.FormsWithBoundedPoles 0) : Cm.F) = ρ g (B₀ η) := by
    intro g η
    rw [hB4 g η ⟨ρ' (φ g) η, hOm' (φ g) η η.2⟩ (hsh' (φ g) η).symm]
    exact hsh g _
  have hEB : ∀ η, IsCharacterEigenvector ρ ((ψ₁.comp φ) ^ ((-1 : ℤ) * (p : ℤ) ^ E)) ((B₀ (Ysub η) : Δm.FormsWithBoundedPoles 0) : Cm.F) := by
    intro η g
    have hY := QuadraticDifferentialProducts.isCharacterEigenvector_zpow_mul j' ρ' hj' ψ₁ y₁' hEy' ((-1 : ℤ) * (p : ℤ) ^ E) η
    rw [← hBeq g (Ysub η)]
    have hsub : (⟨ρ' (φ g) (Ysub η), hOm' (φ g) _ (Ysub η).2⟩ : Δm'.FormsWithBoundedPoles 0) =
        ((((ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E)) (φ g)) : Ωˣ) : Ω) • Ysub η :=
      Subtype.ext (by rw [Submodule.coe_smul]; exact hY (φ g))
    rw [hsub, map_smul, Submodule.coe_smul, hcompPow]
    rfl
  have hΦB : ∀ v, ∃ h'' ∈ Δ.FormsWithBoundedPoles (((-1 : ℤ) * (p : ℤ) ^ E) • D₁),
      ΦB v = y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j h'' := by
    intro v
    refine ((dC (-1) (Or.inr rfl) E).1 _).mp ⟨?_, ?_⟩
    · exact (Δm.FormsWithBoundedPoles 0).smul_mem κ (B₀ (Ysub v)).2
    · intro g
      show ρ g (κ • ((B₀ (Ysub v) : Δm.FormsWithBoundedPoles 0) : Cm.F)) = _ • (κ • ((B₀ (Ysub v) : Δm.FormsWithBoundedPoles 0) : Cm.F))
      rw [map_smul, hEB v g, smul_comm]
  obtain ⟨B', hB'⟩ := LinearPullback.down_lin j y₁ hy0 _ _ ΦB hΦB
  refine ⟨A, B', ?c1, ?c2, ?c3, ?c4⟩
  case c2 =>
    intro η
    have := (hB' η).1
    rwa [LinearPullback.neg_one_mul_pow_zsmul] at this
  case c4 =>
    intro e he h η _
    have hBη : κ • ((B₀ (Ysub η) : Δm.FormsWithBoundedPoles 0) : Cm.F) = y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j (B' η) := (hB' η).2
    have hAh : CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) (A₀ (Hsub h)) = y₁' ^ ((1 : ℤ) * (p : ℤ) ^ E) * j' (A h) := by
      rw [hψ₁]; exact (hA h).2
    have hAm : A h ∈ Δ'.FormsWithBoundedPoles (p ^ E • D₁') := by
      have := (hA h).1; rwa [LinearPullback.one_mul_pow_zsmul] at this
    have hBm : B' η ∈ Δ.FormsWithBoundedPoles (-(p ^ E • D₁)) := by
      have := (hB' η).1; rwa [LinearPullback.neg_one_mul_pow_zsmul] at this
    exact PairingIdentity.pair_core p hp Δ Δ' Δm Δm' j j' ρ' hG0 hG0' A₀ B₀ hCaA hCaB ks ks' ks₂ ks₂' hl₂ hl₂'
      htr htr' hinv' hpair hadd hfp hOmCa hadd' hfp' hOmCa' braidFactA hOmC' hcomm' hOm' hj' ψ₁ y₁ y₁' hy0 hy0'
      hEy' D₁ D₁' E (dC 1 (Or.inl rfl) E).2 (dC (-1) (Or.inr rfl) E).2 (dC' 1 (Or.inl rfl) E).2
      (dC' (-1) (Or.inr rfl) E).2 e he h h.2 η η.2 (Hsub h) rfl (Ysub η) rfl (A h) (B' η) hAm hBm hAh hBη
  case c1 =>
    intro hv
    have hEH : IsCharacterEigenvector ρ (ψ.comp φ) ((Hsub hv : Δm.FormsWithBoundedPoles 0) : Cm.F) := by
      rw [← hEφ]; exact QuadraticDifferentialProducts.isCharacterEigenvector_zpow_mul j ρ hj (ψ₁.comp φ) y₁ hEy _ _
    have hzero : ∀ x : C'.F, ΦA hv = y₁' ^ ((1 : ℤ) * (p : ℤ) ^ E) * j' x → ΦA hv = 0 → x = 0 := by
      intro x hx h0
      rw [h0] at hx
      have := (mul_eq_zero.mp hx.symm).resolve_left (zpow_ne_zero _ hy0')
      exact (map_eq_zero_iff j' (j' : C'.F →+* Cm'.F).injective).mp this
    by_cases hσ : ∑ g : G, (rm l s χ g : Ω) * (((ψ.comp φ) g : Ωˣ) : Ω) = (Fintype.card G : Ω)
    ·
      let S : Submodule Ω Cm.F :=
        { carrier := {x | x ∈ Δm.FormsWithBoundedPoles 0 ∧ IsCharacterEigenvector ρ (ψ.comp φ) x}
          add_mem' := fun {x y} hx hy => ⟨(Δm.FormsWithBoundedPoles 0).add_mem hx.1 hy.1, fun g => by
            rw [map_add, hx.2 g, hy.2 g, smul_add]⟩
          zero_mem' := ⟨(Δm.FormsWithBoundedPoles 0).zero_mem, fun g => by simp⟩
          smul_mem' := fun c {x} hx => ⟨(Δm.FormsWithBoundedPoles 0).smul_mem c hx.1, fun g => by
            show ρ g (c • x) = _
            rw [map_smul, hx.2 g, smul_comm]⟩ }
      haveI : FiniteDimensional Ω (Δm.FormsWithBoundedPoles 0) := ((hCm.1.2.1).1 _).1
      have hSle : S ≤ Δm.FormsWithBoundedPoles 0 := fun x hx => hx.1
      haveI : FiniteDimensional Ω S := Submodule.finiteDimensional_of_le hSle
      have hehS : ∀ x ∈ S, Δm.eh ρ (rm l s χ) x = Fintype.card G • x := by
        intro x hx
        rw [CharacterProjectionEigenfunction.eh_eq_sum_smul_of_eg Δm ρ hsh (rm l s χ) (ψ.comp φ) x hx.2, hσ, Nat.cast_smul_eq_nsmul]
      obtain ⟨H₃, hH₃, hTH₃⟩ := SemilinearSurjectivity.semi_onto S (p ^ N) (pow_pos hp.pos N)
        (CartierIterateAdditive.cartierIterateAddHom Δm p hadd N) (fun c x => CartierIterateAdditive.cartier_iterate_pow_smul Δm p hfp N c x)
        (fun x hx => ⟨CartierIterateAdditive.cartier_iterate_mem_regular Δm p hOmCa N x hx.1,
          CartierIterateAdditive.eg_iterate_cartier_of_eg_pow Δm p ρ hfp hcomm N (ψ.comp φ) x (by rw [hN1]; exact hx.2)⟩)
        (fun x hx h0 => CartierIterateAdditive.eps_inj Δm p ρ (rm l s χ) hadd hcommSh hOmCa hOd.2.2.2 hG0 N x hx.1
          (hehS x hx) h0)
        _ ⟨(Hsub hv).2, hEH⟩
      let H₃s : Δm.FormsWithBoundedPoles 0 := ⟨H₃, hH₃.1⟩
      have hX₃m : CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ (A₀ H₃s) ∈ Δm'.FormsWithBoundedPoles 0 :=
        CharacterProjectorCartier.isotypicProjector_mem ρ' ψ _ hOm' _ (A₀ H₃s).2
      have hX₃e : IsCharacterEigenvector ρ' (ψ₁ ^ ((1 : ℤ) * (p : ℤ) ^ (E + N))) (CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ (A₀ H₃s)) := by
        rw [hψzN]; exact CharacterProjectorCartier.isCharacterEigenvector_isotypicProjector ρ' ψ _
      obtain ⟨h₃, hh₃, hX₃⟩ := ((dC' 1 (Or.inl rfl) (E + N)).1 _).mp ⟨hX₃m, hX₃e⟩
      have hCaX₃ := (dC' 1 (Or.inl rfl) (E + N)).2 N (Nat.le_add_left N E) h₃
      rw [Nat.add_sub_cancel] at hCaX₃
      obtain ⟨He, hHe1, hHe2⟩ := QuadraticDifferentialProducts.cartier_iterate_intertwine p Δm Δm' A₀ hCaA
        (fun h hh => hOmCa 0 h (by rw [smul_zero]; exact hh)) N H₃s
      have hHeq : He = Hsub hv := Subtype.ext (by rw [hHe1]; exact hTH₃)
      have key : (Δm'.CartierOperator p)^[N] (CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ (A₀ H₃s)) = ΦA hv := by
        rw [CharacterProjectorCartier.iterate_cartier_pj_comm Δm' p hp ρ' ψ hadd' hfp' hcomm' N (hN2 ψ), ← hHe2, hHeq]
        rfl
      rw [hX₃, hCaX₃, (hA hv).2] at key
      have hAv : A hv = (Δ'.CartierOperator p)^[N] h₃ := by
        have := mul_left_cancel₀ (zpow_ne_zero _ hy0') key
        exact ((j' : C'.F →+* Cm'.F).injective this).symm
      rw [hAv]
      refine ⟨(Δ'.CartierOperator p)^[N - c'] h₃, ?_, ?_⟩
      · have hm : h₃ ∈ Δ'.FormsWithBoundedPoles (p ^ (E + N) • D₁') := by rwa [LinearPullback.one_mul_pow_zsmul] at hh₃
        have := cartier_iterate_mem_differentials Δ' p hOmC' (E + N) (N - c') (by omega) D₁' h₃ hm
        rwa [show E + N - (N - c') = c' + E by omega, pow_add, mul_smul] at this
      · rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hNc]
    ·
      have heh := CharacterProjectionEigenfunction.eh_eq_sum_smul_of_eg Δm ρ hsh (rm l s χ) (ψ.comp φ) _ hEH
      set σ := ∑ g : G, (rm l s χ g : Ω) * (((ψ.comp φ) g : Ωˣ) : Ω) with hσdef
      have h5 := hA5 (Hsub hv) (σ • Hsub hv) (by rw [Submodule.coe_smul, heh])
      rw [map_smul] at h5
      have h6 : (σ - (Fintype.card G : Ω)) • (A₀ (Hsub hv)) = 0 := by
        rw [sub_smul, h5, Nat.cast_smul_eq_nsmul, sub_self]
      have hA0 : A₀ (Hsub hv) = 0 := (smul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hσ)
      have hΦ0 : ΦA hv = 0 := by
        show CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ ((A₀ (Hsub hv) : Δm'.FormsWithBoundedPoles 0) : Cm'.F) = 0
        rw [hA0]; simp
      rw [hzero (A hv) (hA hv).2 hΦ0]
      refine ⟨0, (Δ'.FormsWithBoundedPoles _).zero_mem, ?_⟩
      rw [← CartierIterateAdditive.cartierIterateAddHom_apply Δ' p _ c', map_zero]
      exact (hCa0 p k k Ω hp hU C' hC'.1 Δ').2.1.1
  case c3 =>
    rcases hNV with ⟨h₀, hE₀, hs₀⟩ | ⟨η₀, hEη₀, hB0⟩
    · left
      intro hA0
      obtain ⟨h, hhm, hh₀⟩ := ((dC 1 (Or.inl rfl) E).1 _).mp ⟨h₀.2, by rw [hEφ]; exact hE₀⟩
      let hv : Δ.FormsWithBoundedPoles (p ^ E • D₁) := ⟨h, by rwa [LinearPullback.one_mul_pow_zsmul] at hhm⟩
      have hHs : Hsub hv = h₀ := Subtype.ext hh₀.symm
      have hΦ : ΦA hv = CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ ((A₀ h₀ : Δm'.FormsWithBoundedPoles 0) : Cm'.F) := by
        show CharacterProjectorCartier.CharacterIsotypicProjector ρ' ψ ((A₀ (Hsub hv) : Δm'.FormsWithBoundedPoles 0) : Cm'.F) = _
        rw [hHs]
      have hne : ΦA hv ≠ 0 := by
        rw [hΦ, CharacterProjectorCartier.isotypicProjector_apply]
        simp only [hsh'] at hs₀
        exact smul_ne_zero (inv_ne_zero hG0') hs₀
      apply hne
      rw [(hA hv).2, hA0, LinearMap.zero_apply, map_zero, mul_zero]
    · right
      obtain ⟨h₃, hh₃, hη₃⟩ := ((dC' (-1) (Or.inr rfl) (E + N)).1 _).mp ⟨η₀.2, by rw [hψznN]; exact hEη₀⟩
      have hm : h₃ ∈ Δ'.FormsWithBoundedPoles (p ^ (E + N) • (-D₁')) := by
        rw [smul_neg]; rwa [LinearPullback.neg_one_mul_pow_zsmul] at hh₃
      have hmem : (Δ'.CartierOperator p)^[N] h₃ ∈ Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) := by
        have := cartier_iterate_mem_differentials Δ' p hOmC' (E + N) N (Nat.le_add_left N E) (-D₁') h₃ hm
        rwa [Nat.add_sub_cancel, smul_neg] at this
      let ηs : Δ'.FormsWithBoundedPoles (-(p ^ E • D₁')) := ⟨(Δ'.CartierOperator p)^[N] h₃, hmem⟩
      refine ⟨ηs, ⟨(Δ'.CartierOperator p)^[N - c'] h₃, ?_, ?_⟩, ?_⟩
      · have := cartier_iterate_mem_differentials Δ' p hOmC' (E + N) (N - c') (by omega) (-D₁') h₃ hm
        rw [show p ^ c' • -(p ^ E • D₁') = p ^ c' • p ^ E • -D₁' by simp only [smul_neg]]
        rwa [show E + N - (N - c') = c' + E by omega, pow_add, mul_smul] at this
      · show (Δ'.CartierOperator p)^[c'] ((Δ'.CartierOperator p)^[N - c'] h₃) = (Δ'.CartierOperator p)^[N] h₃
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hNc]
      · intro hB'0
        have hCa := (dC' (-1) (Or.inr rfl) (E + N)).2 N (Nat.le_add_left N E) h₃
        rw [Nat.add_sub_cancel] at hCa
        obtain ⟨Ye, hYe1, hYe2⟩ := QuadraticDifferentialProducts.cartier_iterate_intertwine p Δm' Δm B₀ hCaB
          (fun h hh => hOmCa' 0 h (by rw [smul_zero]; exact hh)) N η₀
        have hYeq : Ye = Ysub ηs := Subtype.ext (by rw [hYe1, hη₃, hCa]; rfl)
        have hB0' : ((B₀ η₀ : Δm.FormsWithBoundedPoles 0) : Cm.F) ≠ 0 := fun h => hB0 (Subtype.ext h)
        have hcartierIterEq : (Δm.CartierOperator p)^[N] ((B₀ η₀ : Δm.FormsWithBoundedPoles 0) : Cm.F) ≠ 0 := fun h =>
          hB0' (CartierIterateAdditive.eps_inj Δm p ρ (rm l s χ) hadd hcommSh hOmCa hOd.2.2.2 hG0 N _ (B₀ η₀).2
            (hB6 η₀) h)
        have hΦ : ΦB ηs = κ • ((B₀ (Ysub ηs) : Δm.FormsWithBoundedPoles 0) : Cm.F) := rfl
        rw [← hYeq, hYe2] at hΦ
        have hne : ΦB ηs ≠ 0 := by rw [hΦ]; exact smul_ne_zero hκ0 hcartierIterEq
        apply hne
        rw [(hB' ηs).2, hB'0, map_zero, mul_zero]

end PadicSections.G.Mv
