import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.MonomialMatrices
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeConvolutionFinitelyManyPlaces
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.BlockPermutationLemmas ArtinGalois.Fam ArtinGaloisProofs.f44

theorem prod_conv (P : Type) [Finite P] (b : ℕ) (x : P → LocalCorrespondence.LF) (ϖ : ∀ w, (x w).Kˣ)
    (hϖ : ∀ w, RamanujanSelberg.Unif (x w).v (ϖ w)) (R : Type) [CommRing R] (hq : ∀ w, ((x w).q : R) = 1)
    (m : MWt P b → ∀ w, GL (Fin (2 * b + 1)) (x w).K) (hm : ∀ y w, IsMonomialMatrix₄ (ϖ w) (y w) (m y w))
    (T : Finset (P → Equiv.Perm (Fin (2 * b + 1))))
    (hcov : ∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1))
    (hdis : ∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) → τ = τ')
    (F Ψ : (∀ w, GL (Fin (2 * b + 1)) (x w).K) → R)
    (hF : ∀ g j j', (∀ w, j w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1) ∧ j' w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1)) →
      F (j' * g * j) = F g)
    (hΨ : ∀ g j j', (∀ w, j w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1) ∧ j' w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1)) →
      Ψ (j' * g * j) = Ψ g)
    (hfin : Set.Finite {h : (∀ w, GL (Fin (2 * b + 1)) (x w).K) ⧸
      Subgroup.pi Set.univ (fun w => J1g (x := x w) (n := 2 * b + 1) (b + 1)) | F (Quotient.out h) ≠ 0})
    (y : MWt P b) :
    ∑ᶠ h : (∀ w, GL (Fin (2 * b + 1)) (x w).K) ⧸
        Subgroup.pi Set.univ (fun w => J1g (x := x w) (n := 2 * b + 1) (b + 1)),
      F (Quotient.out h) * Ψ ((Quotient.out h)⁻¹ * m y) = affineWeylConvolution T (F ∘ m) (Ψ ∘ m) y := by
  have := Fintype.ofFinite P
  let J : ∀ w, Subgroup (G (x w) (2 * b + 1)) := fun w => J1g (x := x w) (n := 2 * b + 1) (b + 1)
  let U := ∀ w, G (x w) (2 * b + 1) ⧸ J w
  let Gp := ∀ w, G (x w) (2 * b + 1)
  let mk' : Gp → U := fun g w => QuotientGroup.mk (g w)
  let Φ : U → R := fun u => F (fun w => Quotient.out (u w)) * Ψ ((fun w => Quotient.out (u w))⁻¹ * m y)
  have Φ_mk : ∀ g : Gp, Φ (mk' g) = F g * Ψ (g⁻¹ * m y) := fun g => by
    have h1 : ∀ w, ∃ j : J w, Quotient.out (mk' g w) = g w * j := fun w => QuotientGroup.mk_out_eq_mul (J w) (g w)
    choose j hj using h1
    have e : (fun w => Quotient.out (mk' g w)) = g * fun w => (j w : G (x w) (2 * b + 1)) := funext hj
    show F _ * Ψ (_⁻¹ * m y) = _
    rw [e]
    congr 1
    · simpa using hF g (fun w => (j w).1) 1 (fun w => ⟨(j w).2, one_mem _⟩)
    · simpa [mul_assoc] using hΨ (g⁻¹ * m y) 1 (fun w => (j w).1)⁻¹ (fun w => ⟨one_mem _, inv_mem (j w).2⟩)
  let E : (Gp ⧸ Subgroup.pi Set.univ J) ≃ U :=
    { toFun := fun h => mk' (Quotient.out h)
      invFun := fun u => QuotientGroup.mk (fun w => Quotient.out (u w))
      left_inv := fun h => by
        conv_rhs => rw [← QuotientGroup.out_eq' h]
        refine QuotientGroup.eq.2 (Subgroup.mem_pi _ |>.2 fun w _ => ?_)
        exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (Quotient.out h w) : G (x w) (2 * b + 1) ⧸ J w))
      right_inv := fun u => funext fun w => by
        obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.pi Set.univ J) (fun w => Quotient.out (u w))
        refine (congrArg QuotientGroup.mk (congrFun hj w)).trans ?_
        rw [Pi.mul_apply, QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_pi _).1 j.2 w trivial)]
        exact QuotientGroup.out_eq' (u w) }
  have hΦE : ∀ h, Φ (E h) = F (Quotient.out h) * Ψ ((Quotient.out h)⁻¹ * m y) := fun h => Φ_mk _
  have hsum : ∑ᶠ u, Φ u = affineWeylConvolution T (F ∘ m) (Ψ ∘ m) y := by
    have hsupp : (Function.support Φ).Finite := by
      refine (hfin.image E).subset fun u hu => ⟨E.symm u, fun h0 => hu ?_, E.apply_symm_apply u⟩
      rw [← E.apply_symm_apply u, hΦE, h0, zero_mul]
    let κ : (P → Fin (2 * b + 1) → ℤ) × T → U := fun p => mk' (m (affineWeylElementOf p.1 p.2.1))
    have hmul : ∀ a c w, m (affineWeylMul a c) w = m a w * m c w := fun a c w =>
      (hm (affineWeylMul a c) w).eq ((hm a w).mul (hm c w))
    have hcanc : ∀ a c, m (affineWeylMul (affineWeylInv a) c) = (m a)⁻¹ * m c := fun a c => by
      rw [eq_inv_mul_iff_mul_eq]
      funext w
      rw [Pi.mul_apply, ← hmul]
      congr 1
      congr 1
      funext v
      refine Prod.ext (funext fun k => ?_) ?_
      · simp [affineWeylMul, affineWeylInv]
      · simp [affineWeylMul, affineWeylInv]
    have hκ : Function.Injective κ := fun p p' e => by
      have h1 : ∀ w, _ := fun w =>
        (isMonomialMatrix_mem_J1g (hϖ w) (i := b + 1) (hm (affineWeylMul (affineWeylInv (affineWeylElementOf p.1 p.2.1)) (affineWeylElementOf p'.1 p'.2.1)) w)).1
          (by rw [hcanc, Pi.mul_apply, Pi.inv_apply]; exact QuotientGroup.eq.1 (congrFun e w))
      have hτ : p.2 = p'.2 := Subtype.ext (hdis _ p.2.2 _ p'.2.2 fun w => (h1 w).2)
      refine Prod.ext (funext fun w => funext fun k => ?_) hτ
      have h2 := congrFun (h1 w).1 ((p.2.1 w)⁻¹ k)
      simp [affineWeylMul, affineWeylInv, affineWeylElementOf] at h2
      linarith
    have hr : affineWeylConvolution T (F ∘ m) (Ψ ∘ m) y = ∑ᶠ u ∈ Set.range κ, Φ u := by
      have hfs : (Function.support fun p => Φ (κ p)).Finite := hsupp.preimage hκ.injOn
      rw [finsum_mem_range hκ, finsum_curry _ hfs]
      unfold affineWeylConvolution
      refine finsum_congr fun e => ?_
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [κ, Φ_mk, Function.comp, hcanc]
    let bad : U → Finset P := fun u => Finset.univ.filter fun w => ∀ g, Mono (ϖ w) g → u w ≠ QuotientGroup.mk g
    have hD : ∀ w (t : Fin (2 * b + 1) → (O (x w))ˣ) g, Mono (ϖ w) g →
        D t • (QuotientGroup.mk g : G (x w) (2 * b + 1) ⧸ J w) = QuotientGroup.mk g := fun w t g hg => by
      obtain ⟨t', ht'⟩ := D_conj hg t
      show (QuotientGroup.mk (D t * g) : G (x w) (2 * b + 1) ⧸ J w) = _
      rw [ht', QuotientGroup.mk_mul_of_mem _ (D_mem t' _)]
    have hrange : ∀ u, u ∈ Set.range κ ↔ bad u = ∅ := fun u => by
      have e0 : bad u = ∅ ↔ ∀ w, ∃ g, Mono (ϖ w) g ∧ u w = QuotientGroup.mk g := by
        simp [bad, Finset.filter_eq_empty_iff]
      rw [e0]
      refine ⟨fun ⟨p, hp⟩ w => ⟨_, (hm _ w).mono, (congrFun hp w).symm⟩, fun h => ?_⟩
      choose g hg hgu using h
      choose q hq' using fun w => exists_isMonomialMatrix (hg w)
      obtain ⟨τ, hτ, hW⟩ := hcov fun w => (q w).2
      refine ⟨(fun w => (q w).1, ⟨τ, hτ⟩), funext fun w => ?_⟩
      have e : g w = m q w := (hq' w).eq (hm q w)
      rw [hgu w, e]
      refine QuotientGroup.eq.2 ?_
      rw [← Pi.inv_apply, ← Pi.mul_apply, ← hcanc]
      exact (isMonomialMatrix_mem_J1g (hϖ w) (hm _ w)).2 ⟨funext fun k => by simp [affineWeylMul, affineWeylInv, affineWeylElementOf], hW w⟩
    have hinv : ∀ w0 (t : Fin (2 * b + 1) → (O (x w0))ˣ) (u : U), Φ (Function.update u w0 (D t • u w0)) = Φ u := by
      intro w0 t u
      obtain ⟨t', ht'⟩ := D_conj (hm y w0).mono t⁻¹
      let g : Gp := fun w => Quotient.out (u w)
      let d : Gp := Pi.mulSingle w0 (D t)
      let d' : Gp := Pi.mulSingle w0 (D t')
      have hd : ∀ t₀ : Fin (2 * b + 1) → (O (x w0))ˣ, ∀ w, (Pi.mulSingle w0 (D t₀) : Gp) w ∈ J w := fun t₀ w => by
        rcases eq_or_ne w w0 with rfl | hw
        · rw [Pi.mulSingle_eq_same]; exact D_mem t₀ _
        · rw [Pi.mulSingle_eq_of_ne hw]; exact one_mem _
      have eu : mk' g = u := funext fun w => QuotientGroup.out_eq' (u w)
      have e : Function.update u w0 (D t • u w0) = mk' (d * g) := funext fun w => by
        rcases eq_or_ne w w0 with rfl | hw
        · rw [Function.update_self, ← eu]
          show _ = QuotientGroup.mk (d w * g w)
          rw [show d w = D t from Pi.mulSingle_eq_same _ _]
          rfl
        · rw [Function.update_of_ne hw]
          show _ = QuotientGroup.mk (d w * g w)
          rw [show d w = 1 from Pi.mulSingle_eq_of_ne hw _, one_mul]
          exact (congrFun eu w).symm
      rw [e, Φ_mk, show Φ u = Φ (mk' g) by rw [eu], Φ_mk]
      congr 1
      · simpa using hF g 1 d (fun w => ⟨one_mem _, hd t w⟩)
      · have : (d * g)⁻¹ * m y = 1 * (g⁻¹ * m y) * d' := by
          rw [_root_.mul_inv_rev, one_mul, mul_assoc, mul_assoc]
          congr 1
          funext w
          show (d w)⁻¹ * m y w = m y w * d' w
          rcases eq_or_ne w w0 with rfl | hw
          · rw [show d w = D t from Pi.mulSingle_eq_same _ _, show d' w = D t' from Pi.mulSingle_eq_same _ _, ← map_inv]
            exact ht'
          · rw [show d w = 1 from Pi.mulSingle_eq_of_ne hw _, show d' w = 1 from Pi.mulSingle_eq_of_ne hw _, inv_one,
              one_mul, mul_one]
        rw [this]
        exact hΨ _ d' 1 (fun w => ⟨hd t' w, one_mem _⟩)
    have hstab : ∀ w0 (t : Fin (2 * b + 1) → (O (x w0))ˣ) (u : U), w0 ∈ bad u →
        bad (Function.update u w0 (D t • u w0)) = bad u := by
      intro w0 t u hw0
      ext w
      rcases eq_or_ne w w0 with rfl | hw
      · refine ⟨fun _ => hw0, fun _ => ?_⟩
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self] at hw0 ⊢
        intro g hg e
        exact hw0 g hg (smul_left_cancel (D t) (e.trans (hD w t g hg).symm))
      · simp [bad, Function.update_of_ne hw]
    rw [hr, finsum_mem_eq_sum_filter _ _ hsupp, finsum_eq_sum _ hsupp,
      ← Finset.sum_filter_add_sum_filter_not hsupp.toFinset (fun u => u ∈ Set.range κ) Φ]
    refine add_eq_left.2 ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := (hsupp.toFinset.filter fun u => u ∉ Set.range κ).image bad)
      (fun u hu => Finset.mem_image_of_mem _ hu)]
    refine Finset.sum_eq_zero fun S hS => ?_
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => (Finset.mem_filter.1 hu0).2 ((hrange u0).2 h))
    refine zero_at w0 (hϖ w0) (hq w0) Φ (hinv w0) _ (fun u hu t => ?_) (fun u hu => ?_)
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support, hrange] at hu ⊢
      rw [hinv, hstab w0 t u (hu.2 ▸ hw0)]
      exact hu
    · have h := (Finset.mem_filter.1 hu).2 ▸ hw0
      exact (Finset.mem_filter.1 h).2
  rw [← hsum, ← finsum_comp_equiv E]
  exact finsum_congr fun h => (hΦE h).symm

end ArtinGaloisProofs.HeckeConvolutionFinitelyManyPlaces

theorem ArtinGalois.Fam.heckeProductOfLocalBijection_holds : ArtinGalois.Fam.HeckeProductOfLocalBijection := by
  unfold ArtinGalois.Fam.HeckeProductOfLocalBijection ArtinGalois.Fam.HeckeProductConvolution
  intro _ P _ b x ϖ hϖ R _ hq m hm T hcov hdis F Ψ hF hΨ hfin _ y
  exact ArtinGaloisProofs.HeckeConvolutionFinitelyManyPlaces.prod_conv P b x ϖ hϖ R hq m hm T hcov hdis F Ψ hF hΨ hfin y
