import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.OneClosedField

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem sc_bij {K Ω Ω' : Type} [Field K] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] [IsAlgClosed Ω'] (d : Algebra.trdeg K Ω = 1) (d' : Algebra.trdeg K Ω' = 1) (θ : Ω' →ₐ[K] Ω) :
    Function.Bijective θ := by
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower K Ω' Ω := .of_algebraMap_eq fun c => (θ.commutes c).symm
  have e := trdeg_add_eq K Ω' (A := Ω)
  rw [d, d', add_comm] at e
  have := trdeg_eq_zero_iff.1 ((Cardinal.add_right_inj_of_lt_aleph0 Cardinal.one_lt_aleph0).1 (e.trans (zero_add _).symm))
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω') (K := Ω)
theorem sc_of0 (n : ℕ) (s0c : S0c) : TowerCompleteTargetOnePrime n := by
  classical
  rintro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j h2 - gt hA ⟨T, hT⟩ tr - jc js jk ⟨x, y, na⟩ fc fo un ov rfl rfl tL iu
  have ix := index_sup_centralizer_eq_zero_of_hasInfiniteOuterImage jc js jk iu
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L' ∅ Fact.out] at jk na
  have jn : ∀ s : ProPGrothendieck.Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' ∅ p := fun s => by
    rw [← MonoidHom.mem_ker, jk]
    exact Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L').subtype_injective
  have d := (trdeg_eq_of_isAlgebraic_intermediateField L).trans tL
  have d' := (trdeg_eq_of_isAlgebraic_intermediateField L').trans tr
  have := isGalois_of_isAlgClosed_of_charZero L'
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  obtain ⟨w, -, hw, -⟩ := exists_transcendental_over_algebraicClosure L tL
  obtain ⟨z, zm, hz, _⟩ := exists_transcendental_over_algebraicClosure L' tr
  obtain ⟨ω, hω⟩ : ∃ ω : Ω' ≃ₐ[K] Ω, ∀ c : algebraicClosure K Ω', ω c = e c := by
    obtain ⟨J, hJ, -⟩ := FinitelyGeneratedFields.exists_ringHom_extension_transcendental_eq z hz ((algebraMap _ Ω).comp (e : _ →+* algebraicClosure K Ω)) w fun c o => hw (o ▸ isAlgebraic_algebraMap (e c))
    exact ⟨.ofBijective ⟨J, fun c => (hJ (algebraMap K _ c)).trans (congrArg Subtype.val (e.commutes c))⟩ (sc_bij d d' _), hJ⟩
  have al : ∀ x, IsAlgebraic K x ↔ IsAlgebraic K (ω x) := fun x => (isAlgebraic_algHom_iff ω.toAlgHom ω.injective).symm
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (L'.map ω.toAlgHom) ⟨z, zm, rfl⟩ fun o => hz (((al z).2 o).tower_top _)).2
  obtain ⟨β, βc, hβ⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := L') (L' := L'.map ω.toAlgHom) (ω : Ω' →+* Ω) fun c => ⟨⟨_, c, c.2, rfl⟩, rfl⟩
  replace hβ : ∀ s x, ω (β s x) = s (ω x) := hβ
  have βs : Function.Surjective β := fun t => ⟨.ofRingEquiv (f := (ω.symm.toRingEquiv.trans t.toRingEquiv).trans ω.toRingEquiv) (by
    rintro ⟨_, c, m, rfl⟩
    exact congrArg ω ((congrArg t (ω.symm_apply_apply c)).trans (t.commutes ⟨c, m⟩))), AlgEquiv.ext fun x => ω.injective ((hβ _ x).trans (congrArg (fun y => ω (t y)) (ω.symm_apply_apply x)))⟩
  obtain ⟨ψ, -, -, hψ, nu⟩ := sc_ge (L := L'.map ω.toAlgHom) (L' := L') (C := ∅) (C' := ∅) p ω.toRingEquiv al (fun u c m => u.1.commutes ⟨_, c, m, rfl⟩)
    (fun v c ⟨a, m, o⟩ => ω.injective o ▸ v.1.commutes ⟨a, m⟩) fun _ _ => Iff.rfl
  have bψ : ∀ u, β u.1 = (ψ u).1 := fun u => AlgEquiv.ext fun x => ω.injective ((hβ _ x).trans (hψ u x).symm)
  have q : (ProPGrothendieck.Ge (L'.map ω.toAlgHom)).map (j.comp β) = (ProPGrothendieck.Ge L').map j := Subgroup.ext fun a => ⟨fun ⟨u, m, o⟩ => ⟨_, (ψ ⟨u, m⟩).2, bψ ⟨u, m⟩ ▸ o⟩,
    fun ⟨u, m, o⟩ => ⟨_, (ψ.symm ⟨u, m⟩).2, (congrArg j ((bψ _).trans (by rw [ψ.apply_symm_apply]))).trans o⟩⟩
  have ec : ∀ x : Ω, IsAlgebraic K x → ∃ c : algebraicClosure K Ω', ω c = x := fun x m => ⟨e.symm ⟨x, mem_algebraicClosure_iff.2 m⟩, by rw [hω, e.apply_symm_apply]⟩
  obtain ⟨f, ⟨θ, a1, a2, a3⟩, uq⟩ := sc_same (j := j.comp β) s0c h2 gt d A (T.image ω) hA (by rw [← hT, adjoin_map, Finset.coe_image]; rfl) (jc.comp βc) (js.comp βs)
    (fun u => by rw [MonoidHom.comp_apply, bψ, jn, nu]) (q ▸ ⟨hmH j x, hmH j y, fun o => na ((jn _).1 (by
      have : j x.1 * j y.1 = j y.1 * j x.1 := congrArg Subtype.val o
      simp [this]))⟩) fc fo un (fun s t o x m => by
      obtain ⟨c, rfl⟩ := ec x m
      rw [← hβ t, hω, ← ov s _ o c ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ (β t) (mem_algebraicClosure_iff.1 c.2))⟩ rfl, ← hω]) (q ▸ ix)
  let i := intermediateFieldMap ω L'
  refine ⟨f.comp i, ⟨θ.toAlgHom.comp ω, fun c => (a1 _ ((al _).1 (mem_algebraicClosure_iff.1 c.2))).trans (hω c), fun c => a2 (i c), fun s t o => ?_⟩, ?_⟩
  · obtain ⟨t, rfl⟩ := βs t
    exact a3 s t (ω.surjective.forall.2 fun x => (congrArg θ (hβ t x).symm).trans (o x))
  · rintro g ⟨η, b1, b2, b3⟩
    let τ := ω.symm.trans (AlgEquiv.ofBijective η (sc_bij d d' η))
    have hτ : ∀ x, τ (ω x) = η x := fun x => congrArg η (ω.symm_apply_apply x)
    rw [← uq (g.comp i.symm) ⟨τ, fun x m => ?_, i.surjective.forall.2 fun c => (hτ c).trans ((b2 c).trans (by simp)), fun s t o => b3 s _ fun x => by rw [← hτ, ← hτ, hβ, o]⟩]
    · exact AlgHom.ext fun c => by simp
    · obtain ⟨c, rfl⟩ := ec x m
      rw [hτ, b1, hω]
theorem sc_of (gtp : ProPGrothendieck.HyperbolicCurves.GT') (hsm : ∀ n, ProPGrothendieck.HyperbolicCurves.TowerCoveringProperty n) (n : ℕ) (s0c : ProPGrothendieck.HyperbolicCurves.S0c) : ProPGrothendieck.HyperbolicCurves.TowerCompleteTargetOnePrime n := (fun _ _ => sc_of0 n s0c) gtp hsm
end ProPGrothendieck.HyperbolicCurves
