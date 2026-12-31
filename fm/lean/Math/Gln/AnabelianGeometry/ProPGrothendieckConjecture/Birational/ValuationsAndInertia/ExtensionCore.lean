import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.ProPSylow

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup
theorem exists_ringEquiv_extend_of_isAlgClosed {k K : Type} [Field k] [Field K] [IsAlgClosed K] [Algebra k K] (α : k ≃+* k) : ∃ τ : K ≃+* K, ∀ c, τ (algebraMap k K c) = algebraMap k K (α c) := by
  obtain ⟨I, v, hv⟩ := exists_isTranscendenceBasis' k K
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e := hv.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K K ((e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv I α)).trans e.toRingEquiv), fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k (Set.range v)) K, IsAlgClosure.equivOfEquiv_algebraMap, IsScalarTower.algebraMap_apply k (Algebra.adjoin k (Set.range v)) K, ← e.commutes (α c)]
  exact congrArg _ (congrArg e ((congrArg (MvPolynomial.mapEquiv I α) (e.symm.commutes c)).trans (MvPolynomial.map_C _ c)))
theorem exists_closed_proL_subgroup_sylow_lift {l : ℕ} [Fact l.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] [Group Γ] [TopologicalSpace Γ] [MeasureValuedCocycles.Pf Γ] (ρ : G →* Γ) (c : Continuous ρ) {N : Subgroup G} (cN : IsClosed (N : Set G))
    {C : Subgroup Γ} (V : OpenNormalSubgroup Γ) (le : C ≤ N.map ρ) (cC : IsClosed (C : Set Γ)) (h : ∀ g ∈ C, ∃ n, g ^ l ^ n ∈ V) : ∃ S ≤ N, IsClosed (S : Set G) ∧ (∀ g ∈ S, IsProLElement₂ l g) ∧
      ∀ g ∈ C, ∃ s ∈ S, QuotientGroup.mk' V.toSubgroup (ρ s) = QuotientGroup.mk' V.toSubgroup g := by
  let M := N ⊓ C.comap ρ
  have := isCompact_iff_compactSpace.1 (show IsClosed (M : Set G) from cN.inter (cC.preimage c)).isCompact
  have : MeasureValuedCocycles.Pf M := {}
  let q := (QuotientGroup.mk' V.toSubgroup).comp (ρ.comp M.subtype)
  obtain ⟨P, -, -, a, b⟩ := RestrictedRamification.sylow_exists_proP_subgroup_le_with_same_image (p := l) (z := 1) (by
      rintro ⟨_, g, rfl⟩
      obtain ⟨n, e⟩ := h _ g.2.2
      exact ⟨n, Subtype.ext ((QuotientGroup.eq_one_iff (ρ g ^ l ^ n)).2 e)⟩) q.rangeRestrict (by
      rw [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
      exact V.isOpen.preimage (c.comp continuous_subtype_val)) ⊤ isClosed_univ trivial fun g m W => ⟨0, by
      rw [zpowers_one_eq_bot, mem_bot] at m
      rw [m, one_pow]; exact one_mem _⟩
  refine ⟨(P.map M.subtype).topologicalClosure, topologicalClosure_minimal _ ((map_subtype_le _).trans inf_le_left) cN, isClosed_topologicalClosure _, fun g m W => ?_, fun g m => ?_⟩
  · obtain ⟨_, u, s, v, rfl⟩ := mem_closure_iff.1 m _ (W.isOpen.preimage (continuous_const_mul g⁻¹)) (show g⁻¹ * g ∈ W.toSubgroup by simp)
    obtain ⟨n, e⟩ := a s v ⟨W.toOpenSubgroup.comap M.subtype continuous_subtype_val, W.isNormal'.comap _⟩
    refine ⟨n, (QuotientGroup.eq_one_iff (N := W.toSubgroup) _).1 ?_⟩
    rw [QuotientGroup.mk_pow, QuotientGroup.eq.2 u, ← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 e
  · obtain ⟨s, u, rfl⟩ := le m
    obtain ⟨t, v, e⟩ := b ⟨s, u, m⟩ trivial
    exact ⟨t, le_topologicalClosure _ ⟨t, v, rfl⟩, congrArg Subtype.val e⟩
theorem valuationExtension_core (ts : TowerGivesGroupChain) (kg : FinitelyGeneratedSubnormalStatement) (k2 : K2) {l n : ℕ} [Fact l.Prime] (X : Fd) (D N : Subgroup X.G) (k : Type) [Field k] [CharZero k] (ba : Ba l k) (tw : IsGaloisOrFiniteTower k n X.L) (nc : ¬ IsAlgClosed X.L)
    (cD : IsClosed (D : Set X.G)) (op : X.HasOpenImageInClosureGroup ∅ D) : ¬ D ≤ Ge X.F ∧ (N ≤ D → IsClosed (N : Set X.G) → (N.subgroupOf D).Normal → ¬ N ≤ Ge X.F →
  (∃ S ≤ N, IsClosed (S : Set X.G) ∧ (∀ g ∈ S, IsProLElement₂ l g) ∧ ∃ g ∈ S, ∃ h ∈ S, g * h * g⁻¹ * h⁻¹ ∉ Ge X.F) ∧
  ∀ T : Finset X.G, (T : Set X.G) ⊆ N → N ≤ (Ge X.F ⊔ Subgroup.closure T).topologicalClosure → IsEmpty (k ≃+* ℚ) ∧ IsGaloisOrFiniteTower k 0 X.L) := by
  classical
  let A := algebraicClosure X.L X.Ω
  obtain ⟨_, _, _, al, sn⟩ := ts k X.L A n tw
  have : IsAlgClosure k A := ⟨IsAlgClosure.isAlgClosed X.L, .trans k X.L A⟩
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero X.F := charZero_of_injective_algebraMap (algebraMap X.L X.F).injective
  have : MeasureValuedCocycles.Pf X.G := {}
  have : MeasureValuedCocycles.Pf (A ≃ₐ[k] A) := {}
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X.G →* (A ≃ₐ[k] A), ∀ g z, (ρ g z).1 = g z := by
    have e : ∀ (g : X.G) (z : A), ((((g.restrictScalars X.L).restrictNormal A).restrictScalars k) z).1 = g z := fun g z => (g.restrictScalars X.L).restrictNormal_commutes A z
    exact ⟨.mk' (fun g => ((g.restrictScalars X.L).restrictNormal A).restrictScalars k) fun g h => AlgEquiv.ext fun z => Subtype.ext (by rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, e]), e⟩
  have c : Continuous ρ := RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ _ fun g z => (RestrictedRamification.eventually_algEquiv_apply_eq₃ g z.1).mono fun s e => Subtype.ext ((hρ _ _).trans (e.trans (hρ _ _).symm))
  have ke : Ge X.F = ρ.ker := Subgroup.ext fun g => (mem_fixingSubgroup_iff _).trans ⟨fun h => AlgEquiv.ext fun z => Subtype.ext ((hρ _ _).trans (h _ (mem_algebraicClosure_iff.1 z.2))),
    fun h y m => (hρ g ⟨y, mem_algebraicClosure_iff.2 m⟩).symm.trans (by rw [show ρ g = 1 from h]; rfl)⟩
  have cl : ∀ B : Subgroup X.G, IsClosed (B : Set X.G) → IsClosed (B.map ρ : Set (A ≃ₐ[k] A)) := fun B h => (h.isCompact.image c).isClosed
  generalize hE : (IsScalarTower.toAlgHom k X.L A).fieldRange = E at sn
  have mE : ∀ g, g ∈ E.fixingSubgroup ↔ ∀ y, g (algebraMap X.L A y) = algebraMap X.L A y := fun g => (IntermediateField.mem_fixingSubgroup_iff _ _).trans
    (hE ▸ ⟨fun h y => h _ ⟨y, rfl⟩, by rintro h _ ⟨y, rfl⟩; exact h y⟩)
  have le : ∀ B : Subgroup X.G, B.map ρ ≤ E.fixingSubgroup := by
    rintro B _ ⟨g, -, rfl⟩
    exact (mE _).2 fun y => Subtype.ext ((hρ _ _).trans (g.commutes (algebraMap X.L X.F y)))
  have ix : (D.map ρ).relIndex E.fixingSubgroup ≠ 0 := by
    obtain ⟨S, a, b⟩ := op
    have := IntermediateField.isAlgebraic_adjoin (K := X.L) (S := ((∅ : Finset X.Ω) : Set X.Ω)) (by simp)
    let U := ⨅ z : S, MulAction.stabilizer (A ≃ₐ[k] A) (⟨z, mem_algebraicClosure_iff'.2 (isIntegral_trans _ (a z z.2).isIntegral)⟩ : A)
    have := U.quotient_finite_of_isOpen (by rw [coe_iInf]; exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _)
    refine fun o => U.index_ne_zero_of_finite (index_eq_zero_of_relIndex_eq_zero ((inf_relIndex_right U _).symm.trans (relIndex_eq_zero_of_le_left ?_ o)))
    rintro g ⟨u, v⟩
    obtain ⟨τ, e⟩ := exists_ringEquiv_extend_of_isAlgClosed (K := X.Ω) g.toRingEquiv
    obtain ⟨s, m, f⟩ := b (.ofRingEquiv (f := τ) fun y => (e (algebraMap X.L A y)).trans (congrArg Subtype.val ((mE g).1 v y))) (by simp) fun x i =>
      (e ⟨x, _⟩).trans (congrArg Subtype.val (mem_iInf.1 u ⟨x, i⟩))
    exact ⟨s, m, AlgEquiv.ext fun z => Subtype.ext ((hρ _ _).trans ((f _ ((mem_algebraicClosure_iff.1 z.2).tower_top _)).trans (e z)))⟩
  have ie := (k2 l k A ba _ _ sn fun o => nc (by
    have t : E = ⊤ := by rw [← InfiniteGalois.fixedField_fixingSubgroup E, o, IntermediateField.fixedField_bot]
    have := IsAlgClosure.isAlgClosed (K := A) X.L
    exact .of_ringEquiv A _ (RingEquiv.ofBijective (algebraMap X.L A) ⟨RingHom.injective _, fun z => (hE.trans t).ge IntermediateField.mem_top⟩).symm)).1
  rw [ke]
  refine ⟨fun o => ix (by rw [(Subgroup.map_eq_bot_iff (f := ρ) D).2 o, relIndex_bot_left, Nat.card_eq_zero_of_infinite]), fun nd cN nr ng => ?_⟩
  have s3 : IsSubnormalUpToFiniteIndex (n + 3) (N.map ρ) := ⟨cl N cN, _, map_mono nd, .inr ((normal_subgroupOf_iff (map_mono nd)).2 (by
    rintro _ _ ⟨g, u, rfl⟩ ⟨h, v, rfl⟩
    exact ⟨_, (normal_subgroupOf_iff nd).1 nr g h u v, by simp⟩)), cl D cD, _, le D, .inl ix, sn⟩
  have nb := mt (Subgroup.map_eq_bot_iff (f := ρ) N).1 ng
  refine ⟨?_, fun T t1 t2 => ?_⟩
  · obtain ⟨-, C, V, a, b, d, g, u, h, v, w⟩ := k2 l k A ba _ _ s3 nb
    obtain ⟨S, s1, s2, s4, s5⟩ := exists_closed_proL_subgroup_sylow_lift ρ c cN V a b d
    obtain ⟨g', u', e⟩ := s5 g u
    obtain ⟨h', v', e'⟩ := s5 h v
    refine ⟨S, s1, s2, s4, g', u', h', v', fun o => w ((QuotientGroup.eq_one_iff (N := V.toSubgroup) _).1 ?_)⟩
    have := congrArg (QuotientGroup.mk' V.toSubgroup) (show ρ _ = 1 from o)
    simp only [map_mul, map_inv, map_one, e, e'] at this
    exact this
  · obtain ⟨a, b⟩ := (kg l k A ba _ (T.image ρ) _ (by
      rw [Finset.coe_image, ← MonoidHom.map_closure]
      exact le_antisymm (map_le_iff_le_comap.2 (t2.trans (topologicalClosure_minimal _ (sup_le (ker_le_comap _ _) (map_le_iff_le_comap.1 (le_topologicalClosure _))) ((isClosed_topologicalClosure _).preimage c))))
        (topologicalClosure_minimal _ (map_mono ((closure_le _).2 t1)) (cl N cN))) s3).resolve_left nb
    have : FiniteDimensional k E := .of_finrank_pos (Nat.pos_of_ne_zero (E.finrank_eq_fixingSubgroup_index ▸ ne_zero_of_dvd_ne_zero a (index_dvd_of_le (le N))))
    subst hE
    exact ⟨b, _, (IsScalarTower.toAlgHom k X.L A).equivFieldRange.symm.toLinearEquiv.finiteDimensional⟩
theorem auxiliary_assertion_of (ts : TowerGivesGroupChain) (kg : FinitelyGeneratedSubnormalStatement) (k2 : K2) : NormalSubgroupsOfOpenImage := by
  intro l n _ X D N ⟨nc, tb⟩ cD op
  have q := fun t => valuationExtension_core (l := l) (n := n) ts kg k2 X D N ℚ (.inl ⟨.refl _⟩) t nc cD op
  have r := fun t => valuationExtension_core (l := l) (n := n) ts kg k2 X D N ℚ_[l] (.inr ⟨.refl _⟩) t nc cD op
  refine ⟨tb.elim (q · |>.1) (r · |>.1), fun a b c d => ⟨tb.elim (fun t => ((q t).2 a b c d).1) fun t => ((r t).2 a b c d).1, fun T u v => ?_⟩⟩
  have o := fun t => (((q t).2 a b c d).2 T u v).1.1 (.refl _)
  exact ⟨o, (((r (tb.resolve_left o)).2 a b c d).2 T u v).2⟩
end ProPGrothendieck.Birational₂
