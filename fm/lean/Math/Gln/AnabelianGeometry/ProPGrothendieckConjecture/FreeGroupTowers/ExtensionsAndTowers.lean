import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

theorem freeSys_of_isFreeProPOn {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} {a : Fin r → Q} (h : IsFreeProPOn₃ p a) :
    FreeSys p ⊤ r (tp a) := fun P _ _ hP α => by
  obtain ⟨t, ⟨t1, t2⟩, ht⟩ := h.2 P hP α
  refine ⟨t.comp (⊤ : Subgroup Q).subtype, ⟨t1.comp_continuous continuous_subtype_val, congrFun t2⟩, fun u ⟨u1, u2⟩ => ?_⟩
  rw [← ht (u.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial))
    ⟨u1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext u2⟩]
  rfl

theorem exists_finset_fixing_mem_of_isOpen {F E I : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (f : I → E) {W : Set (E ≃ₐ[F] E)}
    (hW : IsOpen W) (h : ∀ s : E ≃ₐ[F] E, (∀ i, s (f i) = f i) → s ∈ W) :
    ∃ B : Finset I, ∀ s : E ≃ₐ[F] E, (∀ i ∈ B, s (f i) = f i) → s ∈ W := by
  have hcl : ∀ i, IsOpen {s : E ≃ₐ[F] E | s (f i) = f i}ᶜ := fun i =>
    (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := F) (f i))).isOpen_compl
  obtain ⟨B, hB⟩ := hW.isClosed_compl.isCompact.elim_finite_subcover _ hcl fun s hs => by
    by_contra hn
    exact hs (h s fun i => by_contra fun hi => hn (Set.mem_iUnion.2 ⟨i, hi⟩))
  refine ⟨B, fun s hs => by_contra fun hn => ?_⟩
  obtain ⟨i, hi, h'⟩ := Set.mem_iUnion₂.1 (hB hn)
  exact h' (hs i hi)

theorem exists_open_normal_in_extension_le {Q E G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [Group G] [TopologicalSpace G] [CompactSpace G] {j : Q →* E} {φ : G →* E} (j1 : Continuous j)
    (j2 : Function.Injective j) (j3 : j.range.Normal) (f1 : Continuous φ) (e1 : j.range ⊔ φ.range = ⊤) (N : Subgroup Q)
    (hN : IsOpen (N : Set Q)) : ∃ O ≤ N, IsOpen (O : Set Q) ∧ (O.map j).Normal := by
  have : CompactSpace E := Function.Surjective.compactSpace (f := fun z : Q × G => j z.1 * φ z.2) (by fun_prop) fun g => by
    obtain ⟨_, ⟨q, rfl⟩, _, ⟨s, rfl⟩, h⟩ := Subgroup.mem_sup_of_normal_left.1 (e1.ge (Subgroup.mem_top g))
    exact ⟨(q, s), h⟩
  obtain ⟨W, hW, hw⟩ := (j1.isClosedEmbedding j2).isInducing.isOpen_iff.1 hN
  refine ⟨(N.map j).normalCore.comap j, fun x hx => (Subgroup.mem_map_iff_mem j2).1 (Subgroup.normalCore_le _ hx), ?_, ?_⟩
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Q)) (P := fun (x : Q) (g : E) => g * j x * g⁻¹ ∈ W)
      fun g _ => (hW.preimage (f := fun z : Q × E => z.2 * j z.1 * z.2⁻¹) (by fun_prop)).mem_nhds (by
        have : (1 : Q) ∈ j ⁻¹' W := hw ▸ N.one_mem
        simpa using this)
    filter_upwards [h] with x hx g
    obtain ⟨y, hy⟩ := j3.conj_mem _ ⟨x, rfl⟩ g
    refine ⟨y, ?_, hy⟩
    rw [← hw]
    exact Set.mem_preimage.2 (hy ▸ hx g trivial)
  · rw [Subgroup.map_comap_eq_self ((Subgroup.normalCore_le _).trans (Subgroup.map_le_range _ _))]
    infer_instance

theorem dt_subgroupOf_iff (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {D O : Subgroup Q} (h : O ≤ D) (n : ℕ) (κ : D → D)
    (c : Q → Q) (u : ℤ_[p]) (hc : ∀ x : D, (κ x : Q) = c x) : ActsOnExteriorPowerBy p (O.subgroupOf D) n κ u ↔ ActsOnExteriorPowerBy p O n c u := by
  let e := Subgroup.subgroupOfEquivOfLe h
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => hc ⟨x, h hx⟩ ▸ h1 ⟨x, h hx⟩ hx, fun l x hl => ?_⟩
    have := h2 (fun i => (l i).comp e.toMonoidHom) (fun k => e.symm (x k)) fun i =>
      (hl i).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    refine Eq.trans (congrArg _ (Matrix.ext fun i k => ?_)) this
    exact congrArg (fun z => (l i z).toAdd) (Subtype.ext (hc ⟨x k, h (x k).2⟩).symm)
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => Subgroup.mem_subgroupOf.2 (hc x ▸ h1 x hx), fun l x hl => ?_⟩
    have := h2 (fun i => (l i).comp e.symm.toMonoidHom) (fun k => e (x k)) fun i =>
      (hl i).comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    refine Eq.trans (congrArg _ (Matrix.ext fun i k => ?_)) this
    exact congrArg (fun z => (l i z).toAdd) (Subtype.ext (Subtype.ext (hc (x k))))

theorem exists_ringEquiv_extending_subfield_aut {K Ω A : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field A] (L : IntermediateField K Ω)
    [Algebra.IsAlgebraic L Ω] (e : A →+* Ω) (hL : ∀ x ∈ L, x ∈ Set.range e) (τ : A ≃+* A) :
    ∃ s : Ω ≃+* Ω, ∀ z, s (e z) = e (τ z) := by
  let : Algebra A Ω := e.toAlgebra
  let f : L →+* A := (e.rangeRestrictFieldEquiv.symm : e.fieldRange →+* A).comp
    ((algebraMap L Ω).codRestrict e.fieldRange fun x => hL x x.2)
  let : Algebra L A := f.toAlgebra
  have : IsScalarTower L A Ω := IsScalarTower.of_algebraMap_eq fun x =>
    (congrArg Subtype.val (e.rangeRestrictFieldEquiv.apply_symm_apply ⟨x, hL x x.2⟩)).symm
  have : Algebra.IsAlgebraic A Ω := Algebra.IsAlgebraic.tower_top (K := L) A
  have : IsAlgClosure A Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨IsAlgClosure.equivOfEquiv Ω Ω τ, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω τ⟩

theorem padicCyclotomicChar_eq_cyclotomicCharacter₂ {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω}
    (ι : algebraicClosure K Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[L] Ω) (σ : MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p)
    (h : ∀ x y : algebraicClosure K Ω, (y : Ω) = s x → ι y = σ (ι x)) :
    MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar σ = cyclotomicCharacter Ω p s.toRingEquiv := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) (restrictToConstants L s).toRingEquiv s.toRingEquiv fun _ => rfl]
  exact CurvesBelowTowersStatements.chi_eq p ι (restrictToConstants L s).toRingEquiv σ.toRingEquiv fun c => h c _ rfl

example : (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) (C : Set (ValuationSubring L)), Cv L C → p ≠ 2 →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E), Continuous φ →
    IsOpen (Set.range φ) → (∀ s : Ge L, s ∈ MaxProPUnramifiedKernel L C p → s.1 ∈ φ.ker) →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (a : Fin r → Q),
    IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → ∀ j : Q →* E, Function.Injective j → Continuous j →
    j.range.Normal → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → ∀ D : Subgroup Q, D = φ.range.comap j →
    (p ≠ 2 ∧ ProP p Q ∧ 2 ≤ r ∧ ∃ e, FreeSys p (⊤ : Subgroup Q) r e) ∧ IsOpen (D : Set Q) ∧
    (∀ N : Subgroup Q, IsOpen (N : Set Q) → ∃ O, O ≤ N ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal) ∧
    (∀ A O : Subgroup Q, O ≤ A → O.relIndex A * (A.index * (r - 1) + 1 - 1) + 1 = O.index * (r - 1) + 1 ∧
      ∀ n (κ : A → A) (c : Q → Q) u, (∀ x : A, (κ x).1 = c x.1) → (ActsOnExteriorPowerBy p (O.comap A.subtype) n κ u ↔ ActsOnExteriorPowerBy p O n c u)) ∧
    ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
      (∃ (h : Ge L →* D) (T : BranchedGaloisCover _ D) (e : T.KK →ₐ[_] Ω), (∀ s, j (h s).1 = φ s.1) ∧ Rep L h T e) ∧
      ∀ (h : Ge L →* D) (T : BranchedGaloisCover _ D) e, (∀ s, j (h s).1 = φ s.1) → Rep L h T e →
        (∀ R, (∀ (s : Ω ≃ₐ[L] Ω) (κ : MulAut D), (∀ x : D, j (κ x).1 = φ s * j x.1 * (φ s)⁻¹) →
          R (cyclotomicCharacter Ω p s.toRingEquiv) κ) → T.SmallAutomorphismsLiftToTowers p T K R) ∧
        ∀ ι, Lc p ι → ∀ (O : Subgroup Q) (w : ℕ), O ≤ D → IsOpen (O : Set Q) → (O.map j).Normal →
          ((∃ B, ∀ σ ∈ MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p, ∀ σ0 τ κ, (∀ c, ι (σ0 c) = σ (ι c)) → T.LiesOverWithActionFixing σ0 τ κ B →
            ActsOnExteriorPowerBy p (O.comap D.subtype) (O.index * (r - 1) + 1) κ ((MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar σ : ℤ_[p]ˣ) ^ w)) ↔
          ∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, IsInducedByPadicInertia₂ p ι s → ∀ c : Q → Q, (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) →
            ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) ^ w))) ↔ ExtensionTowerCorrespondence :=
  ⟨fun H p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 =>
    H p r K Ω L C hc h2 E φ f1 f2 f3 Q a hF hP j j2 j1 j3 e1 e2 _ rfl,
   fun H p _ r K Ω _ _ _ _ _ L C hc h2 E _ _ _ _ φ f1 f2 f3 Q _ _ _ _ _ a hF hP j j2 j1 j3 e1 e2 _ hD =>
    hD ▸ H p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3⟩

theorem extensionTowerCorrespondence_holds : ExtensionTowerCorrespondence := by
  classical
  intro p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨l1, -, hN, -⟩ := by
    have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
    have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
    exact restrictionToConstantsOpenSurjective_holds K Ω L C hc
  refine ⟨⟨h2, fun N hN _ => hP ⟨N, hN⟩, hF.1, _, freeSys_of_isFreeProPOn hF⟩, f2.preimage j1, exists_open_normal_in_extension_le j1 j2 j3 f1 e1,
    fun D O h => ⟨?_, fun n κ c u => dt_subgroupOf_iff p h n κ c u⟩, ?_⟩
  · simp only [rk, Nat.add_sub_cancel]
    rw [← mul_assoc, ← Subgroup.relIndex_mul_index h]
    rfl
  intro _ _
  obtain ⟨h0, hh0, hq⟩ := exists_geometric_part_qt j1 j2 f1 e2 hN f3
  refine ⟨?_, fun h T e hh hR => ?_⟩
  · obtain ⟨T, e, hR⟩ := (rep_holds_curveGroupHom p K Ω L C hc _ h0 hq).1
    exact ⟨h0, T, e, hh0, hR⟩
  obtain rfl : h = h0 := MonoidHom.ext fun s => Subtype.ext (j2 ((hh s).trans (hh0 s).symm))
  have cj : ∀ (s : Ω ≃ₐ[L] Ω) (x : Ge L), j (h ⟨_, hN.conj_mem _ x.2 s⟩) = φ s * j (h x) * (φ s)⁻¹ := fun s x => by
    rw [hh, hh, map_mul, map_mul, map_inv]
  have hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧
      ∀ x : φ.range.comap j, j (κ x) = φ s * j x * (φ s)⁻¹ := fun s => by
    obtain ⟨σ, τ, κ, o1, o2, -, o4⟩ := galoisActsOnTower_holds K Ω L C hc _ h T e hq.2.1 hq.2.2.2 hR s
    refine ⟨σ, τ, κ, o1, o2, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := hq.2.1 v
    rw [← o4 x ⟨_, hN.conj_mem _ x.2 s⟩ rfl, cj]
  refine ⟨fun R hR' => tower_stable_of_cyclotomicCharacter_relation p restrictionToConstantsOpenSurjective_holds hc hb ⊤ fun s _ κ => hR' s κ, fun ι hι O w hO _ _ => ⟨?_, ?_⟩⟩
  · rintro ⟨B, hB⟩
    obtain ⟨U, hU⟩ := small_lift_of_small_galois_element hc hb B
    refine ⟨U, fun s hs ⟨σ, s1, s2⟩ c hc' => ?_⟩
    obtain ⟨σ0, τ, κ, o1, o2, o3⟩ := hU s hs
    rw [← padicCyclotomicChar_eq_cyclotomicCharacter₂ ι s σ s2, ← dt_subgroupOf_iff p hO _ κ c _ fun x => j2 ((o3 x).trans (hc' x).symm)]
    exact hB σ (((ine_holds₂ p).1 σ).2 s1) σ0 τ κ (fun x => s2 x _ (o2 x).symm) o1
  rintro ⟨U, hU⟩
  have := hc.2.2.2.1
  have hL : ∀ x ∈ L, x ∈ Set.range e := fun x hx => (hR.1 x).2 fun s _ => s.1.commutes ⟨x, hx⟩
  obtain ⟨S, hS⟩ := hc.1
  choose! g hg using hL
  obtain ⟨B, hB⟩ := exists_finset_fixing_mem_of_isOpen (F := L) e (W := (U.toSubgroup ⊔ φ.ker : Subgroup _))
    (Subgroup.isOpen_mono le_sup_left U.isOpen) fun s hs => Subgroup.mem_sup_right (by
      have h1 : s ∈ Ge L := (mem_geometricGroup_iff_fixes_isAlgebraic _).2 fun x hx => by
        have := hs (algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 hx⟩)
        rwa [e.commutes] at this
      have h3 : h ⟨s, h1⟩ = 1 := T.inj (RingEquiv.ext fun z => e.toRingHom.injective (by
        rw [map_one]; exact (hR.2 _ z).trans (hs z)))
      exact (hh ⟨s, h1⟩).symm.trans (by rw [h3]; exact map_one j))
  have : FiniteDimensional ℚ_[p] _ := hι
  obtain ⟨c, hc'⟩ := exists_finset_fixing_mem_of_isOpen (F := ℚ_[p]) (fun x : K => ι (algebraMap K _ x))
    (adjoin ℚ_[p] (Set.range fun x : K => ι (algebraMap K _ x))).fixingSubgroup_isOpen fun σ hσ =>
      (mem_fixingSubgroup_iff _ _).2 (ringEquiv_fixes_adjoin_of_fixes_generators σ.toRingEquiv _ σ.commutes (Set.forall_mem_range.2 hσ))
  obtain ⟨κ0, k1, -⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
  refine ⟨B ∪ (S.image g ∪ c.image fun x => algebraMap (algebraicClosure K Ω) _ (algebraMap K _ x)),
    fun σ hσ σ0 τ κ h0 ⟨o1, o2, o3⟩ => ?_⟩
  simp only [Finset.forall_mem_union, Finset.forall_mem_image] at o3
  obtain ⟨s0, hs⟩ := exists_ringEquiv_extending_subfield_aut L e.toRingHom (fun x hx => ⟨_, hg x hx⟩) τ
  replace hs : ∀ z, s0 (e z) = e (τ z) := hs
  have c0 : ∀ x : algebraicClosure K Ω, s0 x = σ0 x := fun x => by
    have := hs (algebraMap _ _ x)
    rwa [o1, e.commutes, e.commutes] at this
  have c1 := (mem_fixingSubgroup_iff _ _).1 (hc' σ fun x hx => by
    exact (h0 _).symm.trans (congrArg ι ((algebraMap (algebraicClosure K Ω) T.KK).injective ((o1 _).symm.trans (o3.2.2 hx)))))
  have c2 := ringEquiv_fixes_adjoin_of_fixes_generators (F := K) s0 S (fun x => (c0 (algebraMap K _ x)).trans
    (congrArg Subtype.val (ι.injective ((h0 _).trans (c1 _ (subset_adjoin _ _ ⟨x, rfl⟩)))))) fun x hx => by
      rw [← hg x (hS ▸ subset_adjoin _ _ hx), hs, o3.2.1 hx]
  let s : Ω ≃ₐ[L] Ω := { s0 with commutes' := fun x => c2 x (hS ▸ x.2) }
  replace hs : ∀ z, s (e z) = e (τ z) := hs
  obtain ⟨u, hu, n, hn, eq⟩ := Subgroup.mem_sup_of_normal_right.1 (hB s fun z hz => by rw [hs, o3.1 z hz])
  have d1 : φ u = φ s := by rw [← eq, map_mul, MonoidHom.mem_ker.1 hn, mul_one]
  have d2 : ∀ x y : algebraicClosure K Ω, (y : Ω) = u x → ι y = σ (ι x) := fun x y hy => by
    rw [← h0]
    refine congrArg ι (Subtype.ext (hy.trans (Eq.trans ?_ (c0 x))))
    change _ = s x
    rw [← eq, AlgEquiv.mul_apply, (mem_geometricGroup_iff_fixes_isAlgebraic n).1 (e2.le ⟨1, (map_one j).trans hn.symm⟩) _ (mem_algebraicClosure_iff.1 x.2)]
  rw [padicCyclotomicChar_eq_cyclotomicCharacter₂ ι u σ d2, dt_subgroupOf_iff p hO _ κ (κ0 u) _ fun v => j2 ?_]
  · exact hU u hu ⟨σ, ((ine_holds₂ p).1 σ).1 hσ, d2⟩ _ (k1 u)
  obtain ⟨x, rfl⟩ := hq.2.1 v
  rw [k1, d1, ← cj]
  refine congrArg (fun d : φ.range.comap j => j d) (T.inj (RingEquiv.ext fun z => e.toRingHom.injective ?_))
  obtain ⟨z, rfl⟩ := τ.surjective z
  change e _ = e _
  rw [← o2, ← hs, hR.2, hR.2, ← hs]
  change _ = s (x.1 (s.symm (s _)))
  rw [s.symm_apply_apply]
end ProPGrothendieck.FreeGroupTowers
