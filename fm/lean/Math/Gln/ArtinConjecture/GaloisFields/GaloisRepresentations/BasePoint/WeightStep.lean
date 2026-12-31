import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedHodgeTate
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise Matrix
open DworkFamily.St RegularReciprocity.PadicHodgeComparison
open ArtinGalois.Data (LieOverSamePlace Over Cosets IndRep stepWeights HasStepHodgeTateWeights sqrtF TotReal I1 I2 I3 I4 I5 I6 I7 I8)
noncomputable section
namespace ArtinGaloisProofs.InducedHodgeTateWeightStep
variable {p : ℕ} [Fact p.Prime]

theorem one_ext {R : Type} [Semiring R] {x y : Matrix (Fin 1) (Fin 1) R} (h : x 0 0 = y 0 0) : x = y := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  exact h

theorem ht_ind {N : ℕ} {s : Fin N → AbsGaloisRat} {kf Mf : Fld} {ψ : Rep p 1} (fk : FiniteDimensional ℚ kf)
    (fd : FiniteDimensional ℚ Mf) (hψ : IsRep Mf ψ) (cos : Cosets kf Mf s) {P : Ideal Zb} {j : Qb →+* Ql p}
    (hj : Ind j P) {f : Γ p → Fin N → ℤ}
    (h : ∀ a, IsDeRhamWithHodgeTateWeights (localGaloisSubgroup (j.comp (s a : Qb →+* Qb)) Mf ((s a)⁻¹ • P)) (pullbackToLocalGalois (j.comp (s a : Qb →+* Qb)) ψ)
      fun γ => {f γ a}) :
    IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j kf P) (pullbackToLocalGalois j (IndRep s Mf ψ)) fun γ => Finset.univ.val.map (f γ) := by
  have C := ctx p
  have := fk
  have : ∀ a, FiniteDimensional ℚ (Mf.map (s a : Qb →ₐ[ℚ] Qb)) := fun a => fin_map Mf (s a) fd
  let L : Fld := kf ⊔ ⨆ a, Mf.map (s a : Qb →ₐ[ℚ] Qb)
  have fL : FiniteDimensional ℚ L := inferInstance
  have oL := open_loc C L hj fL
  have le : localGaloisSubgroup j L P ≤ localGaloisSubgroup j kf P := fun g hg =>
    mem_locR.2 ⟨(mem_locR.1 hg).1, gal_anti le_sup_left (mem_locR.1 hg).2⟩
  refine IsDeRhamWithHodgeTateWeights.desc ?_ oL le (isRepL_of C fk hj (isRep_indRep fd hψ cos))
  have hd : ∀ g ∈ Gal L, ∀ a, (s a)⁻¹ * g * s a ∈ Gal Mf := fun g hg a =>
    gal_map Mf (s a) (gal_anti (le_sup_of_le_right (le_iSup (fun a => Mf.map (s a : Qb →ₐ[ℚ] Qb)) a)) hg)
  let χ : Fin N → Γ p → (PadicAlgClosure p)ˣ := fun a g => Units.map
    (Matrix.detMonoidHom : Matrix (Fin 1) (Fin 1) (Ql p) →* Ql p) (pullbackToLocalGalois (j.comp (s a : Qb →+* Qb)) ψ g)
  have hχ : ∀ a g, ((χ a g : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) = (pullbackToLocalGalois (j.comp (s a : Qb →+* Qb)) ψ g).val 0 0 := fun a g => by
    simp [χ]
  refine (IsDeRhamWithHodgeTateWeights.diag (χ := χ) (a := f) oL fun a => (h a).move oL (fun g hg => ?_) fun g hg => ?_).move oL le_rfl
    fun g hg => ?_
  · refine mem_locR.2 ?_
    rw [res_comp']
    exact ⟨dec_conj (s a) (mem_locR.1 hg).1, hd _ (mem_locR.1 hg).2 a⟩
  · refine Units.ext (one_ext ?_)
    simpa [PadicHodge.dgL] using hχ a g
  · refine Units.ext ?_
    change (IndRep s Mf ψ (res j g)).val = _
    rw [val_indRep_diag hψ cos (gal_anti le_sup_left (mem_locR.1 hg).2) (hd _ (mem_locR.1 hg).2)]
    simp [PadicHodge.dgL, hχ, pullbackToLocalGalois, res_comp']

variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6}

theorem fd_M (d6 : I6 d5) : FiniteDimensional ℚ d6.M := by
  obtain ⟨F1, f1, h1⟩ := d6.cont
  have := f1
  have c1 : d6.c 1 = 0 := by
    have h := d6.cocyc 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, I2.ω, ArtinGalois.Data.quad, if_pos (AlgEquiv.one_apply _), Int.cast_one, one_mul] at h
    exact left_eq_add.1 h
  have le : d6.M ≤ d2.kp ⊔ F1 := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (d2.kp ⊔ F1)]
    intro x hx g
    obtain ⟨g, hg⟩ := g
    obtain ⟨a, b⟩ := gal_sup.1 (hg : g ∈ Gal (d2.kp ⊔ F1))
    refine gal_iff.1 ((d6.hM g).2 ⟨a, ?_⟩) x hx
    have := h1 1 (one_mem _) g b
    rwa [one_mul, c1] at this
  exact FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion_injective le)

theorem finiteDimensional_extensionField (d7 : I7 d6) : FiniteDimensional ℚ d7.kk := by
  have := d7.st2.1.2.1
  have := d7.st3.1.2.1
  unfold I7.kk I7.frakKPlus
  infer_instance

theorem finiteDimensional_compositum (d7 : I7 d6) : FiniteDimensional ℚ d7.frakKCompositumM := by
  have := finiteDimensional_extensionField d7
  have := fd_M d6
  unfold I7.frakKCompositumM
  infer_instance

theorem prime_pos {q : ℕ} (h : q.Prime) : (0 : ℚ) < q := by exact_mod_cast h.pos

theorem complexConjugation_mem_gal_plusField {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal d2.kp := by
  obtain ⟨a, b, l, l'⟩ := d2.prime
  exact gal_sup.2 ⟨mem_gal_sqrtField_iff₃.2 (cc_pos hc (mul_pos (prime_pos a) (prime_pos b))),
    mem_gal_sqrtField_iff₃.2 (cc_pos hc (mul_pos (prime_pos l) (prime_pos l')))⟩

theorem cc_M (d6 : I6 d5) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal d6.M := by
  refine (d6.hM c).2 ⟨complexConjugation_mem_gal_plusField hc, ?_⟩
  have w : d2.ω c = 1 := if_pos (cc_pos hc (prime_pos d2.prime.2.2.1))
  have w1 : d2.ω 1 = 1 := if_pos rfl
  have h1 := d6.cocyc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, w1, Int.cast_one, one_mul] at h1
  have h := d6.cocyc c (complexConjugation_mem_gal_plusField hc) c (complexConjugation_mem_gal_plusField hc)
  rw [show c * c = 1 by conv_lhs => arg 1; rw [← cc_inv hc]
                        exact inv_mul_cancel c, w, Int.cast_one, one_mul, left_eq_add.1 h1, ← two_mul] at h
  have h2 : (2 : ZMod p) ≠ 0 := fun e => by
    have e' : ((2 : ℕ) : ZMod p) = 0 := e
    rw [ZMod.natCast_eq_zero_iff] at e'
    have := Nat.le_of_dvd two_pos e'
    have := d3.ge7
    omega
  exact (mul_eq_zero.1 h.symm).resolve_left h2

theorem mem_Gal_kkp_of_isCC (d7 : I7 d6) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal d7.frakKPlus :=
  gal_sup.2 ⟨gal_iff.2 (d7.st2.1.2.2.2.1 c hc), gal_iff.2 (d7.st3.1.2.2.2.1 c hc)⟩

theorem conj_k {c g : AbsGaloisRat} (hg : g ∈ Gal d2.k) : c⁻¹ * g * c ∈ Gal d2.k := by
  obtain ⟨a, z⟩ := gal_sup.1 hg
  obtain ⟨x, y⟩ := gal_sup.1 a
  exact gal_sup.2 ⟨gal_sup.2 ⟨conj_mem_gal_sqrtField c x, conj_mem_gal_sqrtField c y⟩, conj_mem_gal_sqrtField c z⟩

theorem complexConjugation_conj_mem_gal_extensionField (d7 : I7 d6) {c g : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hg : g ∈ Gal d7.kk) : c⁻¹ * g * c ∈ Gal d7.kk := by
  obtain ⟨a, b⟩ := gal_sup.1 hg
  have h := mem_Gal_kkp_of_isCC d7 hc
  exact gal_sup.2 ⟨conj_k a, mul_mem (mul_mem (inv_mem h) b) h⟩

theorem complexConjugation_conj_mem_gal_compositum (d7 : I7 d6) {c g : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hg : g ∈ Gal d7.frakKCompositumM) : c⁻¹ * g * c ∈ Gal d7.frakKCompositumM := by
  obtain ⟨a, b⟩ := gal_sup.1 hg
  have h := cc_M d6 hc
  exact gal_sup.2 ⟨complexConjugation_conj_mem_gal_extensionField d7 hc a, mul_mem (mul_mem (inv_mem h) b) h⟩

theorem ht_pos (d8 : I8 d7) {Q : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j Q) (e : ∀ x ∈ d2.E, j x = d3.j x) :
    IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j d7.frakKCompositumM Q) (pullbackToLocalGalois j d8.ψ) fun γ => {-(d8.w ((γ : Ql p →+* Ql p).comp j))} := by
  have C := ctx p
  obtain ⟨F', le, fd, -, cr, ht⟩ := d8.hψ.2.2.2.2 Q (ind_max C hj) j hj e
  refine ⟨(C.law.desc _ _ _ _ (fun g hg => ?_) (isRepL_of C (finiteDimensional_compositum d7) hj d8.hψ.1)).1 (C.law.cris_dR _ _ _ cr), ht⟩
  exact mem_locR.2 ⟨(mem_locR.1 hg).1, gal_anti le (mem_locR.1 hg).2⟩

theorem ht_neg (d8 : I8 d7) {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {Q : Ideal Zb} {j : Qb →+* Ql p} (hj : Ind j Q)
    (e : ∀ x ∈ d2.E, j (c x) = d3.j x) :
    IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j d7.frakKCompositumM Q) (pullbackToLocalGalois j d8.ψ)
      fun γ => {d8.w ((γ : Ql p →+* Ql p).comp (j.comp (c : Qb →+* Qb)))} := by
  have C := ctx p
  have h := (ht_pos d8 (ind_comp hj c) e).move (H' := localGaloisSubgroup j d7.frakKCompositumM Q)
    (ρ' := pullbackToLocalGalois (j.comp (c : Qb →+* Qb)) d8.ψ) (open_loc C d7.frakKCompositumM hj (finiteDimensional_compositum d7))
    (fun g hg => mem_locR.2 (by
      rw [res_comp']
      exact ⟨dec_conj c (mem_locR.1 hg).1, complexConjugation_conj_mem_gal_compositum d7 hc (mem_locR.1 hg).2⟩)) (fun g _ => rfl)
  have h2 := h.dual (τ := pullbackToLocalGalois j d8.ψ) fun g hg => one_ext (by
    have hi : c⁻¹ * res j g * c = c * res j g * c := by rw [cc_inv hc]
    have h1 : pullbackToLocalGalois (j.comp (c : Qb →+* Qb)) d8.ψ g = (d8.ψ (res j g))⁻¹ := by
      show d8.ψ _ = _
      rw [res_comp', hi]
      exact d8.hψ.2.2.2.1 c hc _ (mem_locR.1 hg).2
    rw [h1, inv_inv]
    rfl)
  simpa only [Multiset.map_singleton, neg_neg] using h2

theorem map_neg_stepWeights (b κ : ℕ) : (stepWeights b κ).map (fun a => -a) = stepWeights b κ := by
  have e : (Finset.Icc (-(b : ℤ)) b).map (Equiv.neg ℤ).toEmbedding = Finset.Icc (-(b : ℤ)) b := by
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_Icc, Equiv.neg_symm, Equiv.neg_apply]
    omega
  unfold stepWeights
  conv_rhs => rw [← e]
  simp [Finset.map_val, Multiset.map_map, Function.comp_def]

theorem seed_step (d8 : I8 d7) : HasStepHodgeTateWeights d7.kk d3.b d4.κ d8.r0 := by
  intro P hP j hj
  have C := ctx p
  obtain ⟨c, hc⟩ := exists_cc
  have mdec : ∀ γ, res j γ ∈ DecompositionGroupAt P := fun γ => (C.tr.range P j hj).le ⟨γ, rfl⟩
  have hγ : ∀ γ : Γ p, (γ : Ql p →+* Ql p).comp j = j.comp (res j γ : Qb →+* Qb) := fun γ =>
    RingHom.ext fun x => (res_spec' j γ x).symm
  have indγ : ∀ γ : Γ p, Ind ((γ : Ql p →+* Ql p).comp j) P := fun γ => by
    have h := ind_comp hj (res j γ)
    rwa [show (res j γ)⁻¹ • P = P from (DecompositionGroupAt P).inv_mem (mdec γ), ← hγ] at h
  have fixE : ∀ γ, ∀ x ∈ d2.E, res j γ x = x := fun γ x hx => by
    simpa using d3.split P hP.1 hP.2 _ (mdec γ) 1 x (le_sup_left (α := Fld) hx)
  have sE : ∀ a, ∀ x ∈ d2.E, d8.s a x = x := fun a =>
    gal_iff.1 (gal_sup.1 (gal_sup.1 (gal_sup.1 (d8.cos.1 a)).1).1).1
  have place : ∀ (Q : Ideal Zb) (σ : Qb →+* Ql p), Ind σ Q → (∀ x ∈ d2.E, σ x = d3.j x) →
      (Finset.univ.val.map fun a => d8.w (σ.comp (d8.s a : Qb →+* Qb))) = stepWeights d3.b d4.κ := by
    intro Q σ hσ e
    refine d8.dist Q (ind_max C hσ) (places d3 (ind_max C hσ) (Ideal.ext fun x => ?_)) σ hσ
    have e1 : σ (algebraMap (NumberField.RingOfIntegers d2.E) Zb x : Qb) =
        d3.j (algebraMap (NumberField.RingOfIntegers d2.E) Zb x : Qb) := e _ (x : d2.E).2
    exact (hσ _).trans (Iff.trans (by rw [e1]) (d3.hP _).symm)
  suffices h : IsDeRhamWithHodgeTateWeights (localGaloisSubgroup j d7.kk P) (pullbackToLocalGalois j d8.r0) fun _ => stepWeights d3.b d4.κ from h
  by_cases e : ∀ x ∈ d2.E, j x = d3.j x
  · have h := ht_ind (finiteDimensional_extensionField d7) (finiteDimensional_compositum d7) d8.hψ.1 d8.cos hj
      (f := fun γ a => -(d8.w ((γ : Ql p →+* Ql p).comp (j.comp (d8.s a : Qb →+* Qb)))))
      fun a => ht_pos d8 (ind_comp hj (d8.s a)) fun x hx => by
        show j (d8.s a x) = _
        rw [sE a x hx, e x hx]
    convert h using 2 with γ
    · rfl
    have k := place P _ (indγ γ) fun x hx => by
      rw [hγ]; show j (res j γ x) = _
      rw [fixE γ x hx, e x hx]
    rw [← map_neg_stepWeights, ← k, Multiset.map_map]
    rfl
  · have e' : ∀ x ∈ d2.E, j (c x) = d3.j x := by
      have hs : j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) ≠ d3.j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) := fun hs => e fun x hx => by
        induction hx using IntermediateField.adjoin_induction with
        | mem x hx => rw [Set.mem_singleton_iff.1 hx, hs]
        | algebraMap r => rw [eq_ratCast, map_ratCast, map_ratCast]
        | add x y _ _ a b => rw [map_add, map_add, a, b]
        | inv x _ a => rw [map_inv₀, map_inv₀, a]
        | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
      have hn : j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = -d3.j (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) := by
        refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left hs
        rw [← map_pow, ← map_pow, sq_sq, eq_ratCast, map_ratCast, map_ratCast]
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.1 hx, cc_neg hc (neg_lt_zero.2 (prime_pos d2.prime.1)), map_neg, hn, neg_neg]
      | algebraMap r => rw [AlgEquiv.commutes, eq_ratCast, map_ratCast, map_ratCast]
      | add x y _ _ a b => rw [map_add, map_add, map_add, a, b]
      | inv x _ a => rw [map_inv₀, map_inv₀, map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, map_mul, map_mul, a, b]
    have h := ht_ind (finiteDimensional_extensionField d7) (finiteDimensional_compositum d7) d8.hψ.1 d8.cos hj
      (f := fun γ a => d8.w ((γ : Ql p →+* Ql p).comp ((j.comp (d8.s a : Qb →+* Qb)).comp (c : Qb →+* Qb))))
      fun a => ht_neg d8 hc (ind_comp hj (d8.s a)) fun x hx => by
        show j (d8.s a (c x)) = _
        have hcx : c x ∈ d2.E := by
          induction hx using IntermediateField.adjoin_induction with
          | mem x hx =>
            rw [Set.mem_singleton_iff.1 hx, cc_neg hc (neg_lt_zero.2 (prime_pos d2.prime.1))]
            exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ _)
          | algebraMap r => rw [AlgEquiv.commutes]; exact d2.E.algebraMap_mem r
          | add x y _ _ a b => rw [map_add]; exact add_mem a b
          | inv x _ a => rw [map_inv₀]; exact inv_mem a
          | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
        rw [sE a _ hcx, e' x hx]
    convert h using 2 with γ
    · rfl
    have hex : ∀ a, ∃ b, (d8.s b)⁻¹ * (c⁻¹ * d8.s a * c) ∈ Gal d7.frakKCompositumM := fun a =>
      d8.cos.2.2 _ (complexConjugation_conj_mem_gal_extensionField d7 hc (d8.cos.1 a))
    choose π hπ using hex
    have inj : Function.Injective π := fun a b h => by
      have h1 := mul_mem (inv_mem (hπ a)) (h ▸ hπ b)
      refine d8.cos.2.1 a b ?_
      have h2 := complexConjugation_conj_mem_gal_compositum d7 hc h1
      have i := cc_inv hc
      have e : c⁻¹ * (((d8.s (π a))⁻¹ * (c⁻¹ * d8.s a * c))⁻¹ * ((d8.s (π a))⁻¹ * (c⁻¹ * d8.s b * c))) * c =
          (c⁻¹ * c⁻¹) * ((d8.s a)⁻¹ * d8.s b) * (c * c) := by group
      have cc1 : c * c = 1 := by conv_lhs => arg 1; rw [← i]
                                 exact inv_mul_cancel c
      rwa [e, ← mul_inv_rev, cc1, inv_one, one_mul, mul_one] at h2
    have k := place (c⁻¹ • P) (((γ : Ql p →+* Ql p).comp j).comp (c : Qb →+* Qb)) (ind_comp (indγ γ) c)
      fun x hx => by
        rw [hγ]; show j (res j γ (c x)) = _
        have : res j γ (c x) = c x := by
          simpa using d3.split P hP.1 hP.2 _ (mdec γ) c x (le_sup_left (α := Fld) hx)
        rw [this, e' x hx]
    rw [← k]
    conv_lhs => rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective π ⟨inj, Finite.surjective_of_injective inj⟩),
      Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => d8.weightEqOfRestrictEq _ _ fun x hx => ?_
    show γ (j (c (d8.s (π a) x))) = γ (j (d8.s a (c x)))
    refine congrArg (fun z => γ (j z)) ?_
    have h := gal_iff.1 (hπ a) x hx
    simp only [AlgEquiv.mul_apply] at h
    have h' := congrArg (d8.s (π a)) h
    rw [show d8.s (π a) ((d8.s (π a))⁻¹ _) = _ from (d8.s (π a)).apply_symm_apply _] at h'
    rw [← h']
    exact c.apply_symm_apply _

end ArtinGaloisProofs.InducedHodgeTateWeightStep

theorem ArtinGalois.BNodes.seedStep_holds : ArtinGalois.BNodes.SeedStep :=
  fun p _ d1 d2 d3 d4 d5 d6 d7 d8 => ArtinGaloisProofs.InducedHodgeTateWeightStep.seed_step d8
