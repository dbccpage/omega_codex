import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.ClosureConjugation

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {n : ℕ} {x : Fin n → F} {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)} {π : GaM M →* F}
  {ε : ℕ → Qb p} {M' : Type} [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
  [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] {F' : Type} [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F']
  {n' : ℕ} {x' : Fin n' → F'} {b' : Fin n' → Place (Qb p) M'} {S' : Finset (Place (Qb p) M')} {π' : GaM M' →* F'}
  {ε' : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {φ : F ≃* F'}

theorem exists_mem_cyc_iff_map_mem_cyc_conj (h : ProPCurveIsomorphisms.In p) (hπ : Grp p S π) (hε : Eps p ε) (hC : IsCuspGeneratorFamily p ε S π b x) (hπ' : Grp p S' π')
    (hε' : Eps p ε') (hC' : IsCuspGeneratorFamily p ε' S' π' b' x') (hI : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) {c : Fin n} {c' : Fin n'}
    (hb : ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1) :
    ∃ t : F', ∀ y : F, y ∈ Cyc (x c) ↔ φ y ∈ Cyc (t * x' c' * t⁻¹) := by
  obtain ⟨O, hO⟩ := (h.pow (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  have hO' := comap_comap_symm_eq_place hI.1 hb hO
  obtain ⟨t, ht⟩ := exists_mem_cyc_conj_iff_exists_inertia h.pow hπ.1 ((h.grp (Qb p) M (AlgebraicClosure M) S).2.2 F π hπ).1 hε (hC.2.2 c) hO
  obtain ⟨t', ht'⟩ := exists_mem_cyc_conj_iff_exists_inertia h.pow hπ'.1 ((h.grp (Qb p) M' (AlgebraicClosure M') S').2.2 F' π' hπ').1 hε'
    (hC'.2.2 c') hO'
  have key : ∀ y : F, y ∈ Cyc (t * x c * t⁻¹) ↔ φ y ∈ Cyc (t' * x' c' * t'⁻¹) := fun y => by
    rw [ht, ht']
    constructor
    · rintro ⟨δ, h1, rfl⟩
      obtain ⟨δ', h2⟩ := exists_galois_conj_closureEquiv ψ Ψ hI.1 δ
      exact ⟨δ', ⟨hO', (stabilises_iff_stabilises_comap_symm O h2).1 h1.2⟩, hI.2 δ δ' h2⟩
    · rintro ⟨δ', h1, h3⟩
      obtain ⟨δ, h4⟩ := exists_galois_conj_closureEquiv ψ.symm Ψ.symm (symm_algebraMap_of_extends hI.1) δ'
      have h2 : ∀ z, δ' (Ψ z) = Ψ (δ z) := fun z => by
        have := h4 (Ψ z)
        rw [Ψ.symm_apply_apply] at this
        rw [this, Ψ.apply_symm_apply]
      exact ⟨δ, ⟨hO, (stabilises_iff_stabilises_comap_symm O h2).2 h1.2⟩, φ.injective ((hI.2 δ δ' h2).symm.trans h3)⟩
  refine ⟨(φ t)⁻¹ * t', fun y => ?_⟩
  have h1 := key (t * y * t⁻¹)
  rw [mem_cyc_conj_iff₄, mem_cyc_conj_iff₄] at h1
  rw [mem_cyc_conj_iff₄]
  simpa [mul_assoc] using h1

theorem exists_point_mem_iff_map_mem (hC : IsCuspGeneratorFamily p ε S π b x) (hπ' : Grp p S' π') (hC' : IsCuspGeneratorFamily p ε' S' π' b' x') (hs : Semi p σ ψ)
    (hI : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) (c : Fin n) (hx : x c ≠ 1) :
    ∃ c' : Fin n', ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1 := by
  obtain ⟨W, hW⟩ := exists_place_mem_iff_of_semilinear hs (b c)
  obtain ⟨γ, ⟨O, hO⟩, h1⟩ := hC.2.2 c
  obtain ⟨γ', h2⟩ := exists_galois_conj_closureEquiv ψ Ψ hI.1 γ
  have hS : W ∈ S' := by
    by_contra hS
    have h3 : π' γ' = 1 := (hπ'.2.2 γ').2 fun N _ _ _ hN =>
      hN W _ γ' hS ⟨comap_comap_symm_eq_place hI.1 hW hO.1.1, (stabilises_iff_stabilises_comap_symm O h2).1 hO.1.2⟩
    rw [hI.2 γ γ' h2, map_eq_one_iff φ φ.injective] at h3
    rw [h3, isConj_one_right] at h1
    exact hx h1
  obtain ⟨c', rfl⟩ := (hC'.2.1 W).1 hS
  exact ⟨c', hW⟩
end

theorem field_iso_induces_group_iso (h : ProPCurveIsomorphisms.In p) : Fun_Cut p := by
  intro M _ _ _ _ _ F _ _ _ _ _ _ n x b S π ε M' _ _ _ _ _ F' _ _ _ _ _ _ n' x' b' S' π' ε' σ ψ hπ hε hC hπ' hε' hC' hs
  refine ⟨fun h1 h2 => ?_, fun Ψ φ hI hx hx' => ⟨fun c => exists_point_mem_iff_map_mem hC hπ' hC' hs hI c (hx c), fun c' => ?_⟩⟩
  · let Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M' := IsAlgClosure.equivOfEquiv _ _ ψ
    have hΨ : ∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z) :=
      fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ ψ z
    obtain ⟨q, hq, e⟩ := exists_continuous_hom_of_closureEquiv hs hΨ hπ hπ' fun W hW => by
      obtain ⟨c', rfl⟩ := (hC'.2.1 W).1 hW
      obtain ⟨c, hc⟩ := h2 c'
      exact ⟨b c, (hC.2.1 _).2 ⟨c, rfl⟩, hc⟩
    obtain ⟨q', -, e'⟩ := exists_continuous_hom_of_closureEquiv (semilinear_symm hs) (symm_algebraMap_of_extends hΨ) hπ' hπ fun V hV => by
      obtain ⟨c, rfl⟩ := (hC.2.1 V).1 hV
      obtain ⟨c', hc⟩ := h1 c
      exact ⟨b' c', (hC'.2.1 _).2 ⟨c', rfl⟩, fun z => by rw [hc, ψ.apply_symm_apply]⟩
    let φ : F ≃* F' := MonoidHom.toMulEquiv q q' (MonoidHom.ext fun y => by
      obtain ⟨γ, rfl⟩ := hπ.2.1 y
      obtain ⟨γ', h3⟩ := exists_galois_conj_closureEquiv ψ Ψ hΨ γ
      rw [MonoidHom.comp_apply, ← e γ γ' h3, ← e' γ' γ fun z => by
        rw [RingEquiv.eq_symm_apply, ← h3, Ψ.apply_symm_apply]]
      rfl) (MonoidHom.ext fun y => by
      obtain ⟨γ', rfl⟩ := hπ'.2.1 y
      obtain ⟨γ, h3⟩ := exists_galois_conj_closureEquiv ψ.symm Ψ.symm (symm_algebraMap_of_extends hΨ) γ'
      rw [MonoidHom.comp_apply, ← e' γ' γ h3, ← e γ γ' fun z => by
        rw [← RingEquiv.symm_apply_eq, ← h3, Ψ.symm_apply_apply]]
      rfl)
    have hI : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ := ⟨hΨ, e⟩
    refine ⟨Ψ, φ, hq, ⟨fun c => ?_, fun c' => ?_⟩, hI⟩
    · obtain ⟨c', hc⟩ := h1 c
      exact ⟨c', exists_mem_cyc_iff_map_mem_cyc_conj h hπ hε hC hπ' hε' hC' hI hc⟩
    · obtain ⟨c, hc⟩ := h2 c'
      exact ⟨c, exists_mem_cyc_iff_map_mem_cyc_conj h hπ hε hC hπ' hε' hC' hI hc⟩
  · obtain ⟨c, hc⟩ := exists_point_mem_iff_map_mem hC' hπ hC (semilinear_symm hs) (ind_symm hI) c' (hx' c')
    exact ⟨c, fun z => by rw [hc, ψ.symm_apply_apply]⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
