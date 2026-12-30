import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.InvolutionRestriction

set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data NumberField ArtinGaloisProofs.b1_omega

noncomputable section
namespace ArtinGaloisProofs.FixedInfinitePlace

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

lemma omega_ex : ∃ z : Qb, z ∈ cubeRootTwoSplittingField ∧ z ^ 2 + z + 1 = 0 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qb) (show 0 < 3 by norm_num)
  have hs : ArtinGalois.Data.sq (-3) ^ 2 = -3 := by rw [sq_spec]; simp
  set s := ArtinGalois.Data.sq (-3)
  have hω : ((-1 + s) / 2) ^ 2 + (-1 + s) / 2 + 1 = 0 := by linear_combination (1 / 4 : Qb) * hs
  set ω := (-1 + s) / 2
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have h3 : (r * ω) ^ 3 = 2 := by linear_combination ω ^ 3 * hr + 2 * (ω - 1) * hω
  have he : ω = (r * ω) / r := by field_simp
  refine ⟨ω, ?_, hω⟩
  rw [he]
  exact div_mem (ArtinGaloisProofs.TotallyComplexNonCM.mem_cubeRootField h3) (ArtinGaloisProofs.TotallyComplexNonCM.mem_cubeRootField hr)

theorem four (d9 : I9 d8) [NumberField d9.K] {c : AbsGaloisRat} (hc : d9.IsAdaptedConjugation c) {c' : AbsGaloisRat} (hc' : RegularReciprocity.St.IsComplexConjugationElement c') :
    ∃ (h1 : ∀ x ∈ d9.K, c x ∈ d9.K) (h2 : ∀ x ∈ d9.K, c (c x) = x),
      ArtinGalois.AutomorphyLiftingGlobalData.Four (resE d9.K c h1 h2) (resE d9.K c' (fun x hx => K_stab d9 c' (cc_gal d9 hc') x hx)
        (fun x _ => cc_inv hc' x)) := by
  obtain ⟨hcF, hcfix, ⟨c'', hc'', hcA⟩, -⟩ := hc
  have hA : ∀ x ∈ d2.k ⊔ cyc p, c x = c' x := fun x hx => (hcA x hx).trans (cc_agree hc'' hc' x hx)
  have hAs : Stab d9.F (d2.k ⊔ cyc p) := Stab_sup (Stab_k _) (Stab_cyc _ p)
  have hc'F := cc_gal d9 hc'
  have hcL : ∀ x ∈ d1.L, c x = x := fun x hx => hcfix x ((le_sup_left.trans le_sup_left : d1.L ≤ _) hx)
  have hc'Q : c' ∈ Gal d1.Q' := mem_Gal.2 (d1.real c' hc')
  have hc'L : ∀ x ∈ d1.L, c' x ∈ d1.L := fun x hx => d1.gal c' hc'Q x hx
  have hKA : d2.k ⊔ cyc p ≤ d9.K := sup_le (k_le_K d9) (by unfold I9.K Kf; exact le_sup_right)
  have h1 : ∀ x ∈ d9.K, c x ∈ d9.K := fun x hx => K_stab d9 c hcF x hx
  have h2 : ∀ x ∈ d9.K, c (c x) = x := by
    intro x hx
    refine mem_equalizerField_iff.1 ((K_le d9 (P := eqF (c * c) 1) ?_ ?_ ?_ ?_) hx) <;> intro y hy <;>
      rw [mem_equalizerField_iff, AlgEquiv.mul_apply, AlgEquiv.one_apply]
    · rw [hcL y hy, hcL y hy]
    · have hyA : y ∈ d2.k ⊔ cyc p := (le_sup_left : d2.k ≤ _) hy
      rw [hA y hyA, hA _ (hAs c' hc'F y hyA), cc_inv hc']
    · rw [mem_Gal.1 hcF y hy, mem_Gal.1 hcF y hy]
    · have hyA : y ∈ d2.k ⊔ cyc p := (le_sup_right : cyc p ≤ _) hy
      rw [hA y hyA, hA _ (hAs c' hc'F y hyA), cc_inv hc']
  have hcm : ∀ x ∈ d9.K, c (c' x) = c' (c x) := by
    intro x hx
    refine mem_equalizerField_iff.1 ((K_le d9 (P := eqF (c * c') (c' * c)) ?_ ?_ ?_ ?_) hx) <;> intro y hy <;>
      rw [mem_equalizerField_iff, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    · rw [hcL y hy, hcL _ (hc'L y hy)]
    · have hyA : y ∈ d2.k ⊔ cyc p := (le_sup_left : d2.k ≤ _) hy
      rw [hA y hyA, hA _ (hAs c' hc'F y hyA)]
    · rw [mem_Gal.1 hcF y hy, mem_Gal.1 hc'F y hy, mem_Gal.1 hcF y hy]
    · have hyA : y ∈ d2.k ⊔ cyc p := (le_sup_right : cyc p ≤ _) hy
      rw [hA y hyA, hA _ (hAs c' hc'F y hyA)]
  obtain ⟨ω, hωc, hω⟩ := omega_ex
  have hωK : ω ∈ d9.K := L_le_K d9 (d1.cube hωc)
  have hs1 : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d9.K := k_le_K d9 s1_mem
  have hs1A : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.k ⊔ cyc p := (le_sup_left : d2.k ≤ _) s1_mem
  have hcs1 : c (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = - ArtinGalois.Data.sq (-(d2.q1 : ℚ)) := by
    rw [hA _ hs1A, cc_neg hc' q1_neg]
  have hs10 : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ≠ 0 := by
    intro h0
    have := sq_spec (-(d2.q1 : ℚ))
    rw [h0] at this
    have h3 : ((-(d2.q1 : ℚ)) : Qb) = 0 := by rw [← map_ratCast (algebraMap ℚ Qb)]; simpa using this.symm
    have : (d2.q1 : ℚ) ≠ 0 := by exact_mod_cast d2.prime.1.ne_zero
    simp_all
  obtain ⟨x0, hx0L, hx0⟩ := ArtinGaloisProofs.TotallyComplexNonCM.totCx d1.cube c' hc'
  refine ⟨h1, h2, ?_⟩
  set σ := resE d9.K c h1 h2
  set τ := resE d9.K c' (fun x hx => K_stab d9 c' hc'F x hx) (fun x _ => cc_inv hc' x)
  refine ⟨⟨fun v => ?_⟩, fun x => Subtype.ext (h2 x x.2), fun x => Subtype.ext (cc_inv hc' x),
    fun x => Subtype.ext (hcm x x.2), fun w => ?_, fun w => ?_, ?_⟩
  · rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    intro h
    have := RingHom.congr_fun h ⟨ω, hωK⟩
    rw [ComplexEmbedding.conjugate_coe_eq] at this
    exact nrK v.embedding hωK hω this
  · by_contra hw
    push Not at hw
    rcases eq_id_or_conj_of_norm_embedding_eq σ w.embedding (fun x => by
      rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq, hw]) with h | h
    · have := congrArg Subtype.val (h ⟨_, hs1⟩)
      change c _ = _ at this
      rw [hcs1] at this
      exact hs10 (by linear_combination (-1 / 2 : Qb) * this)
    · have := h ⟨ω, hωK⟩
      have hσω : σ ⟨ω, hωK⟩ = ⟨ω, hωK⟩ := Subtype.ext (hcL ω (d1.cube hωc))
      rw [hσω] at this
      exact nrK w.embedding hωK hω this
  · by_contra hw
    push Not at hw
    rcases eq_id_or_conj_of_norm_embedding_eq (τ.trans σ) w.embedding (fun x => by
      rw [InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq, RingEquiv.trans_apply, hw]) with h | h
    · have := congrArg Subtype.val (h ⟨x0, L_le_K d9 hx0L⟩)
      change c (c' x0) = x0 at this
      rw [hcL _ (hc'L x0 hx0L)] at this
      exact hx0 this
    · have := h ⟨_, hs1⟩
      have hst : (τ.trans σ) ⟨_, hs1⟩ = ⟨_, hs1⟩ := Subtype.ext (by
        change c (c' _) = _
        rw [cc_neg hc' q1_neg, map_neg, hcs1, neg_neg])
      rw [hst] at this
      exact star_embedding_sqrt_ne_of_neg w.embedding q1_neg hs1 this
  · by_contra H
    push Not at H
    have hcube : cubeRootTwoSplittingField ≤ d9.K := d1.cube.trans (L_le_K d9)
    have agree : ∀ g, RegularReciprocity.St.IsComplexConjugationElement g → ∀ x ∈ d9.K, g x = c' x := by
      intro g hg
      obtain ⟨φ, hφ⟩ := hg
      let ψ : d9.K →+* ℂ := φ.comp (algebraMap d9.K Qb)
      rcases eq_id_or_conj_of_norm_embedding_eq τ ψ (fun x => by
        have := H (InfinitePlace.mk ψ) x
        rwa [InfinitePlace.apply, InfinitePlace.apply] at this) with h | h
      · exfalso
        have := congrArg Subtype.val (h ⟨x0, L_le_K d9 hx0L⟩)
        exact hx0 this
      · intro x hx
        have h' : star (φ (c' x)) = φ x := h ⟨x, hx⟩
        apply φ.injective
        rw [hφ, ← h', star_star]
    exact ArtinGaloisProofs.TotallyComplexNonCM.not_cm hcube ⟨ArtinGaloisProofs.TotallyComplexNonCM.totCx hcube, fun g hg x hx => K_stab d9 g (cc_gal d9 hg) x hx,
      fun g h hg hh x hx => (agree g hg x hx).trans (agree h hh x hx).symm⟩

end ArtinGaloisProofs.FixedInfinitePlace
