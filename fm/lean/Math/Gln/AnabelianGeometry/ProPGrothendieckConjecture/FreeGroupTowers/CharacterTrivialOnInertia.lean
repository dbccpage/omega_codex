import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LargestTowerExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.CyclicCover
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part08

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FinitelyGeneratedFields
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_quotient_by_ker_map_subtype {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [T2Space Q] (H : Subgroup G)
    (hc : IsClosed (H : Set G)) (h : H →* Q) (h1 : Continuous h) (h2 : Function.Surjective h) (hN : (h.ker.map H.subtype).Normal) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (j : Q →* E) (π : G →* E),
      Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = h.ker.map H.subtype ∧
      ∀ x, j (h x) = π x.1 := by
  let N := h.ker.map H.subtype
  have : CompactSpace H := isCompact_iff_compactSpace.1 hc.isCompact
  have : IsClosed (N : Set G) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage h1)
  let π := QuotientGroup.mk' N
  have hπ : ∀ x, π x = 1 ↔ x ∈ N := fun x => QuotientGroup.eq_one_iff x
  have πc : Continuous π := QuotientGroup.continuous_mk
  let j : Q →* G ⧸ N := h.liftOfSurjective h2 ⟨π.comp H.subtype, fun x hx => (hπ _).2 ⟨x, hx, rfl⟩⟩
  have hj : ∀ x, j (h x) = π x.1 := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨G ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, j, π,
    (h1.isClosedMap.isQuotientMap h1 h2).continuous_iff.2 ?_, (injective_iff_map_eq_one _).2 fun q hq => ?_, πc,
    QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N, hj⟩
  · rw [show j ∘ h = π ∘ Subtype.val from funext hj]
    exact πc.comp continuous_subtype_val
  · obtain ⟨x, rfl⟩ := h2 q
    obtain ⟨y, hy, e⟩ := (hπ _).1 ((hj x).symm.trans hq)
    obtain rfl : y = x := Subtype.ext e
    exact hy

theorem isOpen_ker_of_trivial_on_padicInertia {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {L : IntermediateField K Ω} {C} (hc : Cv L C) (ι : algebraicClosure K Ω →+* PadicAlgCl p)
    (z : ∀ (A : Type) [Field A] [Algebra K A] [IsAlgClosure K A] (ψ : (A ≃ₐ[K] A) →* ℤ_[p]ˣ) (ι : algebraicClosure K A →+* PadicAlgCl p),
      Continuous ψ → (∀ᶠ s : A ≃ₐ[K] A in nhds 1, IsInducedByPadicInertia K ι s → ψ s = 1) → ∀ s, ψ s ^ (p - 1) = 1)
    (η : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ) (hη : Continuous η) (hk : Ge L ≤ η.ker) (hT : ∀ᶠ s : Ω ≃ₐ[L] Ω in nhds 1, IsInducedByPadicInertia₂ p ι s → η s = 1) :
    IsOpen (η.ker : Set (Ω ≃ₐ[L] Ω)) := by
  have := hc.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let A := algebraicClosure K Ω
  have : IsGalois K A := inferInstance
  let r := restrictRestrictAlgEquivMapHom K A L Ω
  have ra : ∀ s (x : A), (r s x : Ω) = s x := restrictRestrictAlgEquivMapHom_apply A L
  have rc : Continuous r := gh_cont A L
  have rs : Function.Surjective r := gh_surj A L hc.2.2.1
  have rq := rc.isClosedMap.isQuotientMap rc rs
  have ro := (MonoidHom.isOpenQuotientMap_of_isQuotientMap rq).isOpenMap
  have rk : r.ker ≤ η.ker := fun s hs => hk ((mem_Ge_iff_fixes_algebraic L s).2 fun x hx => by
    have := ra s ⟨x, mem_algebraicClosure_iff.2 hx⟩
    rw [show r s = 1 from hs] at this
    exact this.symm)
  let η' : (A ≃ₐ[K] A) →* ℤ_[p]ˣ := r.liftOfRightInverse _ (Function.rightInverse_surjInv rs) ⟨_, rk⟩
  have e : ∀ s, η' (r s) = η s := fun x => r.liftOfRightInverse_comp_apply _ _ _ x
  have m : ∀ x : A, x ∈ algebraicClosure K A := fun x => mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x)
  have key := z A η' (ι.comp (algebraMap (algebraicClosure K A) A)) (rq.continuous_iff.2 (hη.congr fun s => (e s).symm)) (by
    have := ro.image_mem_nhds hT
    rw [map_one] at this
    refine Filter.mem_of_superset this ?_
    rintro _ ⟨s, H, rfl⟩ ⟨σ, h1, h2⟩
    rw [e]
    exact H ⟨σ, h1, fun x y hy => h2 ⟨x, m x⟩ ⟨y, m y⟩ (Subtype.ext (hy.trans (ra s x).symm))⟩)
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  have le : η.range ≤ rootsOfUnity (p - 1) ℤ_[p] := by
    rintro _ ⟨s, rfl⟩
    rw [mem_rootsOfUnity, ← e]
    exact key _
  have : Finite η.range := .of_injective _ (Subgroup.inclusion_injective le)
  exact η.ker.isOpen_of_isClosed_of_finiteIndex (isClosed_singleton.preimage hη)

example : (∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 2 ≤ r → p ≠ 2 →
    ∃ (K Ω Q E : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω)
      (C : Set (ValuationSubring L)) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
      (_ : TotallyDisconnectedSpace Q) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E)
      (a : Fin r → Q) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E) (ι : algebraicClosure K Ω →+* PadicAlgCl p),
      (IsFinitelyGeneratedField K ∧ IsSubPadic p K ∧ Lc p ι ∧ Cv L C) ∧ (IsFreeProPOn₃ p a ∧ ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧
      (Continuous j ∧ Function.Injective j ∧ j.range.Normal) ∧
      (Continuous φ ∧ IsOpen (Set.range φ) ∧ j.range ⊔ φ.range = ⊤ ∧ j.range.comap φ = Ge L ∧ MaxProPUnramifiedKernel L C p ≤ (φ.comp (Ge L).subtype).ker) ∧
      (HasTopPowerWeightAboveRank p r j φ (fun _ => True) ∧ HasTopPowerWeightAboveRank p r j φ (IsInducedByPadicInertia₂ p ι) ∧ Ce p j φ) ∧
      ∀ D : Set (ValuationSubring L), D.Finite → φ.ker ≠ (MaxProPUnramifiedKernel L D p).map (Ge L).subtype) ↔ FreeProPExtensionExample := by
  constructor
  · intro H q r hq h2 hr A
    have := Fact.mk hq
    obtain ⟨K, Ω, Q, E, _, _, _, _, _, L, C, _, _, _, _, _, _, _, _, _, a, j, φ, ι, ⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩,
      ⟨d1, d2, d3, d4, d5⟩, ⟨e1, e2, e3⟩, f⟩ := H q r hr h2
    obtain ⟨D, g1, g2⟩ := A q K Ω Q E L C r a j φ h2 a4 b1 b2 c1 c2 c3 d1 d3 d4 d2 d5 rfl rfl a2 a1 ι a3 e3 e2 e1
    exact f D g1 g2
  · intro H q hq r hr h2
    by_contra n
    refine H q r hq.out h2 hr ?_
    intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ _ a4 b1 b2 c1 c2 c3 d1 d3 d4 d2 d5 u v a2 a1 ι a3 e3 e2 e1
    subst u v
    by_contra f
    exact n ⟨K, Ω, Q, E, _, ‹_›, _, _, ‹_›, L, C, _, _, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, a, j, φ, ι, ⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2, c3⟩,
      ⟨d1, d2, d3, d4, d5⟩, ⟨e1, e2, e3⟩, fun D g1 g2 => f ⟨D, g1, g2⟩⟩

theorem memQ_of_towerRestriction (res : allTowerRestriction) (gk : aGK) (brq : ExtensionTowerCorrespondence) (et : CharacterOnTopExteriorPower) (core : FreeExtensionSubPadicProperty) (fl : PadicSubfieldFreeCriterion) (z1 : Z1) : FreeProPExtensionExample := by
  intro p r hp h2 hr A
  have := Fact.mk hp
  obtain ⟨K, _, _, hf, hK, z⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K), IsFinitelyGeneratedField K ∧ IsSubPadic p K ∧ ∀ (A : Type) [Field A] [Algebra K A]
      [IsAlgClosure K A] (ψ : (A ≃ₐ[K] A) →* ℤ_[p]ˣ) (ι : algebraicClosure K A →+* PadicAlgCl p), Continuous ψ →
      (∀ᶠ s : A ≃ₐ[K] A in nhds 1, IsInducedByPadicInertia K ι s → ψ s = 1) → ∀ s, ψ s ^ (p - 1) = 1 := by
    obtain ⟨K, -, hf, z⟩ := z1 ℚ ⟨∅, Subsingleton.elim _ _⟩
    exact ⟨K, _, inferInstance, hf, ⟨ℚ_[p], _, _, intermediateField_fg_of_finiteDimensional ⊤, ⟨(algebraMap ℚ ℚ_[p]).comp K.subtype⟩⟩, fun A _ _ _ ψ ι => z p A ψ ι h2⟩
  obtain ⟨Ω, Q, _, _, _, L, M, C, D, _, _, _, _, a, h, i, lt, hc, hC, hF, hq, hQ, ik, hi⟩ := exists_cyclic_cover_free_quotient p r K hK
  have := hc.2.2.2.1
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt L hq
  have hP := exists_index_openSubgroup_eq_pow_of_proP hp hP
  have hF : IsFreeProPOn₃ p a := ⟨hr, hF⟩
  obtain ⟨E, _, _, _, _, j, π, j1, j2, p1, p2, p3, p4⟩ := exists_quotient_by_ker_map_subtype (Ge M) (isClosed_Ge M) i hQ.1 hQ.2.1 hQ.2.2.2
  obtain ⟨ρ, rc, hρ⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := L) lt.le
  have hρ' : ∀ s x, ρ s x = s x := fun s x => DFunLike.congr_fun (hρ s) x
  obtain rfl : ρ = galoisInclusionHom₂ lt.le := MonoidHom.ext fun s => AlgEquiv.ext (hρ' s)
  obtain ⟨-, -, hN, l4, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω L C hc
  have ge : ∀ s, galoisInclusionHom₂ lt.le s ∈ Ge M ↔ s ∈ Ge L := fun s => (mem_geometricGroup_iff_fixes_isAlgebraic _).trans (mem_geometricGroup_iff_fixes_isAlgebraic _).symm
  have jr : j.range = (Ge M).map π := le_antisymm
    (by rintro _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := hQ.2.1 q; exact ⟨x.1, x.2, (p4 x).symm⟩) (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, p4 ⟨x, hx⟩⟩)
  have jc : j.range.comap π = Ge M := by
    rw [jr, Subgroup.comap_map_eq, p3, sup_eq_left]
    exact Subgroup.map_subtype_le _
  have j3 : j.range.Normal := jr ▸ (Ge_normal₃ M).map π p2
  let φ := π.comp (galoisInclusionHom₂ lt.le)
  have hh : ∀ s, j (h s) = φ s.1 := fun s => (congrArg j (hi s ⟨_, (ge _).2 s.2⟩ fun _ => rfl)).symm.trans (p4 _)
  have fs : Function.Surjective φ := p2.forall.2 fun u => by
    obtain ⟨s, hs⟩ := exists_mul_inv_inclusion_mem_geometricGroup lt.le l4 u
    obtain ⟨t, ht⟩ := hq.2.1 (i ⟨_, hs⟩)
    refine ⟨t.1 * s, ?_⟩
    rw [map_mul, ← hh, ht, p4]
    exact (map_mul π _ _).symm.trans (congrArg π (inv_mul_cancel_right _ _))
  have ft := MonoidHom.range_eq_top.2 fs
  have f1 : Continuous φ := p1.comp rc
  have e1 : j.range ⊔ φ.range = ⊤ := by rw [ft, sup_top_eq]
  have e2 : j.range.comap φ = Ge L := by
    rw [← Subgroup.comap_comap, jc]
    exact Subgroup.ext ge
  have f2 : IsOpen (φ.range : Set E) := ft ▸ isOpen_univ
  have f3 : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1 := fun s hs => by rw [← hh, show h s = 1 from hq.2.2.1 hs, map_one]
  have hι := (emb p (algebraicClosure K Ω) K hK).1
  obtain ⟨hS, hD, -⟩ := brq p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  have ce : Ce p j φ := by
    obtain ⟨h', hh', hq'⟩ := exists_geometric_part_qt j1 j2 f1 e2 hN f3
    have : CompactSpace (φ.range.comap j) := isCompact_iff_compactSpace.1 ((φ.range.comap j).isClosed_of_isOpen hD).isCompact
    obtain ⟨⟨T, e, hR⟩, -⟩ := rep_holds_curveGroupHom p K Ω L C hc _ h' hq'
    obtain ⟨T0, ε, t1, t2, -⟩ := exists_largest_tower_of_curve gk hc hS hι h hq.1 lt.le hC i hQ.2.1 ik (normal_map_Nu M D p) hi
    obtain ⟨K1, k, -⟩ := exists_solution_of_largestTower res hS hι hD hq'.2.1 hR T0 ε t1 fun s x => by rw [j2 ((hh' s).trans (hh s).symm), t2]
    exact (core p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 hK h' T e hh' hR).2 ⟨K1, k⟩
  obtain ⟨ι⟩ := hι
  have lc := gh_lc p hf ι
  have hd := (fl p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ι lc).1 ce
  obtain ⟨D', d1, d2⟩ := A p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 rfl rfl hK hf ι lc ce hd fun N => by
    obtain ⟨O, w, U, o1, o2, o3, o4, o5⟩ := hd N
    obtain ⟨η, n1, n2, n3⟩ := et p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 O o2 o3
    obtain ⟨κ, k1, -⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
    let χ := (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω)
    have u : ∀ s, (χ ^ w / η) s = 1 ↔ ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) ^ w = η s := fun s => by
      rw [MonoidHom.div_apply, div_eq_one, ← Units.val_pow_eq_pow_val, Units.val_inj]
      rfl
    have := isOpen_ker_of_trivial_on_padicInertia hc ι z (χ ^ w / η) (((cyclotomicCharacter.continuous p L Ω).pow w).div' n1)
      (fun s hs => (u s).2 (by
        rw [CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) 1 s.toRingEquiv fun c =>
          ((mem_Ge_iff_fixes_algebraic L s).1 hs _ (mem_algebraicClosure_iff.1 c.2)).symm, show η s = 1 from n2 hs, map_one, Units.val_one, one_pow]))
      (Filter.mem_of_superset U.mem_nhds_one fun s hs v => (u s).2 ((n3 s _ _ (k1 s)).1 (o5 s hs v _ (k1 s))))
    exact ⟨O, w, ⟨_, this⟩, o1, o2, o3, o4, fun s hs _ c hc => (n3 s c _ hc).2 ((u s).1 hs)⟩
  exact lt.ne (ce.unique ⟨lt.le, hC.2.1, D, π, hC.2.2.2.2, p2, jc, ik ▸ p3, fun s t e => congrArg π (AlgEquiv.ext e)⟩
    ⟨le_rfl, hc.2.1, D', φ, d1, fs, e2, d2, fun s t e => congrArg φ (AlgEquiv.ext e)⟩)
end ProPGrothendieck.FreeGroupTowers
