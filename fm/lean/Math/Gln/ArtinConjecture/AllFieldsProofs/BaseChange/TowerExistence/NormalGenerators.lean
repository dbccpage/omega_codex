import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.DeepPrimeGenerators
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem exists_gen (S : F.Lev) {ψ ξ : F.G → ℤ_[p]} (hψ : ψ ∈ S.homs ℤ_[p]) (hξ : ξ ∈ S.homs ℤ_[p]) :
    ∃ s : Finset F.G, (∀ x ∈ s, F.ε x = 1 ∧ ψ x = 0 ∧ ξ x = 0) ∧ ∀ (P : Type) [Group P] (f : F.G →* P), IsPGroup p P →
      IsOpen (f.ker : Set F.G) → (∀ g ∈ inertiaOff F.G S.set, f g = 1) → (∀ x ∈ s, f x = 1) →
        ∀ g, F.ε g = 1 → ψ g = 0 → ξ g = 0 → f g = 1 := by
  classical
  obtain ⟨s₀, hs₀, gen⟩ := exists_generators (K := F.K) S.isLevel.toIsPrimeSet
  let s₁ : Finset F.G := s₀.subtype (· ∈ F.G)
  let K : Set F.G := {x | F.ε x = 1 ∧ ψ x = 0 ∧ ξ x = 0}
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset ((fun x : F.G => of ℤ_[p] (S.toCl x) - 1) '' K)).1
    ((inferInstance : IsNoetherianRing S.Λ).noetherian _)
  obtain ⟨t', ht', rfl⟩ := Finset.subset_set_image_iff.1 ht
  refine ⟨(s₁ ×ˢ s₁).image (fun z => z.1 * z.2 * z.1⁻¹ * z.2⁻¹) ∪ t', fun x hx => ?_, fun P _ f hP ho hI hs g h1 h2 h3 => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨?_, ?_, ?_⟩
      · simp only [map_mul, map_inv]; rw [mul_comm (F.ε a), mul_inv_cancel_right, mul_inv_cancel]
      · rw [hψ.1, hψ.1, hψ.1, hom_inv hψ.1, hom_inv hψ.1]; ring
      · rw [hξ.1, hξ.1, hξ.1, hom_inv hξ.1, hom_inv hξ.1]; ring
    · exact ht' hx
  have : CompactSpace F.G := isCompact_iff_compactSpace.1 F.K.isClosed.isCompact
  have : f.ker.FiniteIndex := by
    have := f.ker.quotient_finite_of_isOpen ho
    exact Subgroup.finiteIndex_of_finite_quotient
  have : Finite f.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  obtain ⟨n, hn⟩ := (hP.to_subgroup f.range).exists_card_eq
  let L : LimitField p := ⟨f.ker.map F.G.subtype, by
    exact F.K.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ho⟩
  have hL : IsGalPExt p F.K.toSubgroup L.toSubgroup := by
    refine ⟨L.isOpen, Subgroup.map_subtype_le _, ?_, n, ?_⟩
    · rintro a ha _ ⟨y, hy, rfl⟩
      exact ⟨⟨a, ha⟩ * y * ⟨a, ha⟩⁻¹, by simp [MonoidHom.mem_ker.1 hy], rfl⟩
    · intro a ha
      refine ⟨⟨a, ha⟩ ^ p ^ n, MonoidHom.mem_ker.2 ?_, rfl⟩
      have := congrArg Subtype.val (pow_card_eq_one' (x := f.rangeRestrict ⟨a, ha⟩))
      rw [hn] at this
      simpa [← map_pow] using this
  have top : Subgroup.closure (s₁ : Set F.G) ⊔ f.ker = ⊤ := by
    apply Subgroup.map_injective F.G.subtype_injective
    rw [Subgroup.map_sup, MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    convert gen L hL (fun w hw z hz => ⟨⟨z, hz.2⟩, MonoidHom.mem_ker.2 (hI _ ⟨w, hw, hz.1⟩), rfl⟩) using 3
    ext z
    simp [s₁]
    exact fun h => hs₀ z h
  have commute_of {a : F.G} (h : ∀ b ∈ s₁, f b * f a = f a * f b) (x : F.G) : f x * f a = f a * f x := by
    have le : Subgroup.closure (s₁ : Set F.G) ⊔ f.ker ≤ (Subgroup.centralizer {f a}).comap f := by
      refine sup_le ((Subgroup.closure_le _).2 fun b hb => ?_) fun b hb => ?_
      · exact Subgroup.mem_centralizer_singleton_iff.2 (h b hb)
      · simp [MonoidHom.mem_ker.1 hb]
    exact Subgroup.mem_centralizer_singleton_iff.1 ((top ▸ le) (Subgroup.mem_top x))
  have comm_s : ∀ a ∈ s₁, ∀ x, f x * f a = f a * f x := fun a ha => commute_of fun b hb => by
    have := hs (b * a * b⁻¹ * a⁻¹) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, a), Finset.mem_product.2 ⟨hb, ha⟩, rfl⟩))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this
  have comm : ∀ a x, f x * f a = f a * f x := fun a => commute_of fun b hb => (comm_s b hb a).symm
  let _ : CommGroup f.range := { f.range.toGroup with mul_comm := by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact Subtype.ext (comm b a) }
  let _ : TopologicalSpace f.range := ⊥
  have : DiscreteTopology f.range := ⟨rfl⟩
  have : IsTopologicalGroup f.range := {}
  let f' : F.G →ₜ* f.range := ⟨f.rangeRestrict, IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    refine Filter.mem_of_superset ((ho.preimage (continuous_const_mul x⁻¹)).mem_nhds (x := x) (by simp)) fun y hy => Subtype.ext ?_
    have := MonoidHom.mem_ker.1 hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm)⟩
  have hcl : ∀ x, x ∈ clKer F.G S.set → f x = 1 := fun x hx => by
    have := clKer_le_comap_open f' ⟨⊥, isOpen_discrete _⟩ ⟨n, fun b => by
      change b ^ p ^ n = 1; rw [← hn]; exact pow_card_eq_one'⟩
      (fun w hw z hz => Subtype.ext (hI z ⟨w, hw, hz⟩)) hx
    exact congrArg Subtype.val (show f' x = 1 from this)
  let U : OpenSubgroup S.LevelClassGroup := ⟨f.ker.map S.toCl.toMonoidHom, by
    exact QuotientGroup.isOpenMap_coe _ ho⟩
  have hU : ∀ x : F.G, S.toCl x ∈ U → f x = 1 := fun x ⟨y, hy, e⟩ => by
    have := hcl _ (QuotientGroup.eq.1 e)
    rwa [map_mul, map_inv, MonoidHom.mem_ker.1 hy, inv_one, one_mul] at this
  have mem : of ℤ_[p] (S.toCl g) - 1 ∈ augIdeal ℤ_[p] (S.toCl '' (t' : Set F.G)) := by
    have : of ℤ_[p] (S.toCl g) - 1 ∈ Submodule.span S.Λ ((fun x : F.G => of ℤ_[p] (S.toCl x) - 1) '' K) :=
      Submodule.subset_span ⟨g, ⟨h1, h2, h3⟩, rfl⟩
    rw [e, Finset.coe_image] at this
    refine (show Submodule.span S.Λ _ ≤ augIdeal ℤ_[p] _ from Submodule.span_le.2 ?_) this
    rintro _ ⟨x, hx, rfl⟩
    exact of_sub_one_mem_augIdeal (Set.mem_image_of_mem _ hx)
  have := mem_augIdeal_iff.1 mem U (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, MonoidHom.mem_ker.2 (hs x (Finset.mem_union_right _ hx)), rfl⟩)
  rw [map_sub, map_one, sub_eq_zero, proj_of, MonoidAlgebra.one_def, MonoidAlgebra.single_left_inj one_ne_zero] at this
  exact hU g ((QuotientGroup.eq_one_iff _).1 this)

end ArtinAllFieldsProofs.TowerMarkedPrimes
