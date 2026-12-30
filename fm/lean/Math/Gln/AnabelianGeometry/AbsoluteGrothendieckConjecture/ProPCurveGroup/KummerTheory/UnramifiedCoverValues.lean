import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CuspValues

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.SecondMomentDistributions Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {π : (Ω ≃ₐ[M] Ω) →* F}
  {S : Finset (Place k M)} {ε : ℕ → k} {n : ℕ} {b : Fin n → Place k M} {x : Fin n → F}

theorem unramified_cover_values_of_isCuspGeneratorFamily (h : DivisibilityStatement p) (hπ : Grp p S π) (hε : Eps p ε) (hx : IsCuspGeneratorFamily p ε S π b x) : CuspValuesSumZeroOnKernel p x := by
  classical
  intro κ U hκ hκ0 hU hκx a ha
  have hp : p.Prime := Fact.out
  choose O γ h1 h2 using cusp_eq_image_canonical_generator p hπ hx
  obtain ⟨t0, ht0, htκ⟩ := exists_monoidHom_of_isLocallyConstantCharacter hκ
  let φ := t0.comp π
  have hφ : IsLocallyConstant φ := ht0.comp_continuous hπ.1
  have hφκ : ∀ g, φ g = Multiplicative.ofAdd (κ (π g)) := fun g => htκ _
  have hφγ : ∀ c, φ (γ c) = 1 := fun c => by rw [hφκ, h2, hκx]; rfl
  have hsec : ∀ j : ZMod p, ∃ g, φ g = Multiplicative.ofAdd j := fun j => by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hκ0
    obtain ⟨g, rfl⟩ := hπ.2.1 y
    refine ⟨g ^ (j / κ (π g)).val, ?_⟩
    rw [map_pow, hφκ, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hy]
  choose σ hσ using hsec
  have hHo : IsOpen (φ.ker : Set (Ω ≃ₐ[M] Ω)) := hφ.isOpen_fiber 1
  let L := IntermediateField.fixedField φ.ker
  have hL : L.fixingSubgroup = φ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨φ.ker, φ.ker.isClosed_of_isOpen hHo⟩
  have : FiniteDimensional M L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hL]; exact hHo)
  have : IsGalois M L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hL]; infer_instance)
  let _ : Algebra (RatFunc k) L := ((algebraMap M L).comp (algebraMap (RatFunc k) M)).toAlgebra
  have : IsScalarTower (RatFunc k) M L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional (RatFunc k) L := Module.Finite.trans M L
  have : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) M L, ← IsScalarTower.algebraMap_apply k (RatFunc k) M,
      ← IsScalarTower.algebraMap_apply k M L])
  have : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ρ : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[M] Ω) := AlgEquiv.restrictScalarsHom M
  have hfix : ∀ g, φ g = 1 → ∀ z ∈ L, g z = z := fun g hg z hz => hz ⟨g, hg⟩
  have hρ1 : ∀ g, φ g = 1 → ∃ δ, ρ δ = g := fun g hg =>
    ⟨IntermediateField.fixingSubgroupEquiv L ⟨g, by rw [hL]; exact hg⟩, AlgEquiv.ext fun _ => rfl⟩
  have hρ2 : ∀ δ, φ (ρ δ) = 1 := fun δ => by
    rw [← MonoidHom.mem_ker, ← hL, IntermediateField.mem_fixingSubgroup_iff]
    exact fun z hz => δ.commutes ⟨z, hz⟩
  choose P hP using fun (c : Fin n) (g : Ω ≃ₐ[M] Ω) => exists_place_intermediateField_comap_eq L (canonicalGenerator_conj_valuationSubringImage p (h1 c) g).1.1
  have hcj : ∀ c g, φ (g * γ c * g⁻¹) = 1 := fun c g => by
    rw [map_mul, map_mul, hφγ, map_inv, mul_one, mul_inv_cancel]
  have hdown : ∀ {O' : ValuationSubring Ω} {Q : Place k L}, O'.comap (algebraMap L Ω) = Q.1 →
      O'.comap (algebraMap M Ω) = Q.1.comap (algebraMap M L) := fun hQ => by
    rw [← hQ, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hPb : ∀ c g, (P c g).1.comap (algebraMap M L) = (b c).1 := fun c g =>
    (hdown (hP c g)).symm.trans (canonicalGenerator_conj_valuationSubringImage p (h1 c) g).1.1
  have hsame : ∀ c g g', φ g = φ g' → P c g = P c g' := fun c g g' hg => by
    apply Subtype.ext
    rw [← hP, ← hP]
    ext z
    have h3 : g (g'.symm z) = z := hfix (g * g'⁻¹) (by rw [map_mul, map_inv, hg, mul_inv_cancel]) z z.2
    show g.symm z ∈ O c ↔ g'.symm z ∈ O c
    rw [show g.symm (z : Ω) = g'.symm z from g.symm_apply_eq.2 h3.symm]
  have hdiff : ∀ c g g', P c g = P c g' → φ g = φ g' := fun c g g' hg => by
    obtain ⟨η, hη⟩ := valuationSubring_conj_of_isGalois (L := L) (valuationSubringImage₃ g (O c)) (valuationSubringImage₃ g' (O c)) fun z => by
      rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, hP, hP, hg]
    have h3 := map_stabiliser_eq_one_of_canonicalGenerator p hε (h1 c) (δ := g'⁻¹ * ρ η * g) (fun z => by
      have h4 := hη (g z)
      rw [mem_valuationSubringImage, AlgEquiv.symm_apply_apply] at h4
      exact h4) φ hφ (hφγ c)
    rw [map_mul, map_mul, hρ2, mul_one, map_inv, inv_mul_eq_one] at h3
    exact h3.symm
  have hnu : ∀ c g δ, ρ δ = g * γ c * g⁻¹ → NuO p ε (P c g) (valuationSubringImage₃ g (O c)) δ := fun c g δ hδ => by
    have h3 := canonicalGenerator_conj_valuationSubringImage p (h1 c) g
    obtain ⟨t, ht⟩ := exists_isUnif_thm (b c)
    have h4 := isUnif_algebraMap_of_stabiliser_trivial L h3.1.1 ht (fun s hs => hfix s (map_stabiliser_eq_one_of_canonicalGenerator p hε h3 hs φ hφ (hcj c g))) (hP c g)
    rw [← hδ] at h3
    refine canonicalGenerator_of_uniformiser p ⟨hP c g, h3.1.2⟩ h4 fun e r hr => ?_
    rw [IsScalarTower.algebraMap_apply k M Ω]
    exact h3.2 t e r ht hr
  have hW : Function.Injective fun i : Fin n × ZMod p => P i.1 (σ i.2) := by
    rintro ⟨c, j⟩ ⟨c', j'⟩ hij
    have hij' : P c (σ j) = P c' (σ j') := hij
    obtain rfl : c = c' := hx.1 (Subtype.ext (by rw [← hPb c (σ j), ← hPb c' (σ j'), hij']))
    have h3 := hdiff c _ _ hij'
    rw [hσ, hσ] at h3
    rw [Multiplicative.ofAdd.injective h3]
  obtain ⟨χ, r, -, c1, c2, c3⟩ := exists_character_prescribed_values (Ω := Ω) p h hε (pow_one p).symm _ hW (fun i => a i.1 i.2)
    (by rw [Fintype.sum_prod_type]; exact ha)
  have hK : IsOpen (χ.ker.map ρ : Set (Ω ≃ₐ[M] Ω)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((hHo.inter (open_eval (F := M) r fun w => w = r)).mem_nhds ⟨φ.ker.one_mem, rfl⟩) ?_)
    rintro g ⟨g1, g2⟩
    obtain ⟨δ, rfl⟩ := hρ1 g g1
    exact ⟨δ, c1 δ g2, rfl⟩
  have hpw : ∀ y : Multiplicative (ZMod p), y ^ p = 1 := fun y => by
    simpa using pow_card_eq_one' (x := y)
  have hk : π.ker ≤ χ.ker.map ρ := fun g hg => by
    refine mem_of_inertia_mem_of_fixesMaxProP p _ hK (e := 2) (fun g => ?_) (fun V O' δ hV hδ => ?_) ((hπ.2.2 g).1 hg)
    · obtain ⟨δ, hδ⟩ := hρ1 (g ^ p) (by rw [map_pow, hpw])
      exact ⟨δ ^ p, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, hpw],
        by rw [map_pow, hδ, ← pow_mul, pow_two]⟩
    · obtain ⟨δ', rfl⟩ := hρ1 δ (by
        show t0 (π δ) = 1
        rw [(hπ.2.2 δ).2 (inG_of_inertia_of_not_mem p hV hδ), map_one])
      obtain ⟨Q, hQ⟩ := exists_place_intermediateField_comap_eq L hδ.1
      refine ⟨δ', c3 Q O' δ' (fun i hi => hV ((hx.2.1 V).2 ⟨i.1, Subtype.ext ?_⟩)) ⟨hQ, hδ.2⟩, rfl⟩
      rw [← hPb i.1 (σ i.2), ← hδ.1, hdown hQ, ← hi]
  obtain ⟨l, hl, hl2⟩ := exists_character_descend_image ρ (AlgEquiv.restrictScalarsHom_injective M) π
    (hπ.1.isClosedMap.isQuotientMap hπ.1 hπ.2.1) χ hK hk U fun u hu => by
      obtain ⟨g, rfl⟩ := hπ.2.1 u
      obtain ⟨δ, rfl⟩ := hρ1 g (by rw [hφκ, (hU _).1 hu]; rfl)
      exact ⟨δ, rfl⟩
  refine ⟨l, hl, fun c t => ?_⟩
  obtain ⟨g, rfl⟩ := hπ.2.1 t
  obtain ⟨δ, hδ⟩ := hρ1 _ (hcj c g)
  have h3 := hnu c g δ hδ
  rw [hsame c g (σ (κ (π g))) (by rw [hσ, hφκ])] at h3
  rw [← h2, ← map_inv, ← map_mul, ← map_mul, ← hδ, hl2, c2 (c, κ (π g)) _ _ h3, toAdd_ofAdd]

theorem cuspCharacterValues_of_linearDivision (h : DivisibilityStatement p) : CuspCharacterValues p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π S ε n b x hπ hε hx
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  let _ : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  have : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨cusp_values_of_isCuspGeneratorFamily p h hπ hε hx, unramified_cover_values_of_isCuspGeneratorFamily p h hπ hε hx⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
