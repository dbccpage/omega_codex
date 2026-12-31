import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.OrdinaryParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs ArtinGaloisProofs.f42
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
open DworkFamily.St (Ql)

theorem ArtinGalois.ParahoricJacquetModule.f42_holds : ArtinGalois.ParahoricJacquetModule.OrdinaryLineOfNonvanishing := by
  intro hL4 hnz h41 p _ ι a ε r hL x N c σ hgen hN hc ϖ χ hχ Φ hΦ s
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  intro vq S hq hs hcc hint
  intro Sel Ordy
  obtain ⟨hI, hS, hF⟩ := h41 x (m + 1) m c σ hgen (by omega) hc ϖ χ hχ
  have C : Ctx σ c ϖ χ ι s := ⟨hχ, hc, by omega, hI, hS, hF, hq, hs, hcc, hint⟩
  set t := PartialSum₂ s (m + 1) - PartialSum₂ s m with ht
  have hiff : Ordy ↔ Shape a r σ χ ι Φ t := Iff.rfl
  have hSel : Sel ≤ InvertiblePartSubmodule C.hχ σ := Submodule.span_le.2 fun v hv => hv.1
  have hgood : ∀ A B, IsPair (n := m + 1) χ m A B → JacquetGenEigenspace σ ϖ χ m A B ≠ ⊥ →
      ArtinGalois.ParahoricJacquetModule.val ι ((Finset.univ.val.map fun k => A k ϖ).esymm m) = PartialSum₂ s m → Good a r σ ϖ χ ι t A B := by
    intro A B hP hne hv
    obtain ⟨h1, h2⟩ := good C hne
    obtain ⟨l1, l2⟩ := hL4 a ε r hL x (m + 1) m c σ hgen (by omega) hc ϖ χ hχ A B hP
    have hs' : SuppAB a r σ m A B ∧ (r x (m + 1) σ).N = 0 := by
      by_contra hn
      exact hne ((l2 (h2 hv).2).2 hn)
    exact ⟨hP, hs'.1, hs'.2, by rw [ht]; linarith⟩
  have hmap : ∀ X : Submodule ℂ (Jac σ m), (∀ A B, Good a r σ ϖ χ ι t A B → JacquetGenEigenspace σ ϖ χ m A B ≤ X) →
      Sel.map (jacquetQuotientMap σ) ≤ X := by
    intro X hX
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro v ⟨hv, cz, hcz, hg⟩
    refine selected_mem_of_eigenspaces_le C hv ?_ hg X fun A B hP hne hv => hX A B (hgood A B hP hne hv)
    rw [hcz]
    simp [vq, S, PartialSum₂]
  have hinj : ∀ v ∈ Sel, jacquetQuotientMap σ v = 0 → v = 0 := fun v hv h =>
    hI (hSel hv) (InvertiblePartSubmodule C.hχ σ).zero_mem (by show jacquetQuotientMap σ v = jacquetQuotientMap σ 0; rw [h, map_zero])
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · obtain ⟨A, B, hG⟩ := shape_good hL.1 hχ hΦ (hiff.1 ho)
    have hne := hnz a ε r hL x (m + 1) m c σ hgen (by omega) hc ϖ χ hχ A B hG.1 hG.2.1 hG.2.2.1
    have hap := (hF_int C hne hG.2.2.2).2
    have hdim := ((hL4 a ε r hL x (m + 1) m c σ hgen (by omega) hc ϖ χ hχ A B hG.1).2 hap).1 ⟨hG.2.1, hG.2.2.1⟩
    have heq : Sel.map (jacquetQuotientMap σ) = JacquetGenEigenspace σ ϖ χ m A B := by
      refine le_antisymm (hmap _ fun A' B' h' => (jacquetGenEigenspace_unique C hΦ hG h' hne).ge) (Submodule.span_le.2 ?_)
      rintro y ⟨hy, hA, -⟩
      rw [← SetLike.mem_coe, ← C.hS] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      have h1 := hA m C.hm le_rfl
      rw [funext (heckeOnJacquet_eq_heckeJacquetOperator (σ := σ) C.hχ le_rfl)] at h1
      refine Submodule.mem_map_of_mem (Submodule.subset_span ⟨hv, _, ?_, (genEigenvector_centralBlockOperator_iff C.hχ C.hc C.hI C.hF _ (v := v) hv).2 h1⟩)
      have h0 := (good C hne).1
      have hB := hG.2.2.2
      have hem : (Finset.univ.val.map fun k => A k ϖ).esymm m ≠ 0 := by
        rw [esymm_card]; exact Finset.prod_ne_zero_iff.2 fun k _ => A_ne C k
      have hq0 : ((x.q : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 q_pos.ne'
      have hs0 : sq x ^ m ≠ 0 := pow_ne_zero _ sq_ne
      rw [chP_eq, Nat.sub_self, mul_zero, pow_zero, val_mul ι (pow_ne_zero _ hq0) (mul_ne_zero (one_div_ne_zero hs0) hem),
        val_mul ι (one_div_ne_zero hs0) hem, one_div, val_inv, val_pow, val_pow,
        show ArtinGalois.ParahoricJacquetModule.val ι (sq x) = ArtinGalois.ParahoricJacquetModule.val ι (x.q : ℂ) / 2 from val_sqrt ι x.q]
      simp only [vq, S, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [ht] at hB
      simp only [PartialSum₂] at h0 hB ⊢
      linarith
    have hi : Function.Injective ((jacquetQuotientMap σ).domRestrict Sel) := by
      rw [injective_iff_map_eq_zero]
      exact fun v h => Subtype.ext (hinj v.1 v.2 h)
    rw [← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict, heq]
    exact hdim
  · refine eq_bot_iff.2 fun v hv => ?_
    refine hinj v hv ?_
    have := hmap ⊥ (fun A B h => absurd (hiff.2 (good_shape hL.1 hΦ h)) ho) (Submodule.mem_map_of_mem hv)
    exact (Submodule.mem_bot ℂ).1 this
