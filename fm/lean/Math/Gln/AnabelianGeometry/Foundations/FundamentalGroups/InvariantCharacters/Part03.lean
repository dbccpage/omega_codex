import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.GeometricIndexFinite
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.TopologicalGeneration
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GeometricSubgroupClosed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InvariantCharactersPart03
open HE B LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed
section
variable {l : ℕ} {Γ D P : Type} [Group Γ] [TopologicalSpace Γ] [Group D] [TopologicalSpace D] [Group P]
theorem desc [CompactSpace Γ] [T2Space D] (q : Γ →* D) (qc : Continuous q) (hq : Function.Surjective q) (f : Γ →* P) (ho : IsOpen (f.ker : Set Γ))
    (hk : q.ker ≤ f.ker) : ∃ f' : D →* P, IsOpen (f'.ker : Set D) ∧ f'.comp q = f := by
  have e := q.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hq) ⟨f, hk⟩
  generalize q.liftOfRightInverse _ _ ⟨f, hk⟩ = f' at e
  simp only at e
  subst e
  exact ⟨f', (qc.isClosedMap.isQuotientMap qc hq).isOpen_preimage.1 ho, rfl⟩
theorem kr {N : Subgroup Γ} {I : Γ → Prop} (h : ∀ U : OpenNormalSubgroup Γ, IsPGroup l (Γ ⧸ U.toSubgroup) → (∀ g, I g → g ∈ U) → N ≤ U.toSubgroup)
    (hP : IsPGroup l P) (f : Γ →* P) (ho : IsOpen (f.ker : Set Γ)) (hI : ∀ g, I g → f g = 1) : N ≤ f.ker :=
  h ⟨⟨f.ker, ho⟩, inferInstance⟩ (hP.of_injective _ (QuotientGroup.kerLift_injective f)) hI
theorem zp [IsTopologicalGroup D] (f : D →* P) (ho : IsOpen (f.ker : Set D)) {c g : D} (h : g ∈ (Subgroup.zpowers c).topologicalClosure) :
    f g ∈ Subgroup.zpowers (f c) :=
  Subgroup.topologicalClosure_minimal _ (t := (Subgroup.zpowers (f c)).comap f) (Subgroup.zpowers_le.2 (Subgroup.mem_zpowers _))
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (Subgroup.ker_le_comap _ _) ho)) h
theorem den [IsTopologicalGroup D] (N H : Subgroup D) [N.Normal] (hH : IsOpen (H : Set D)) (g : D)
    (h : (Subgroup.closure (insert g (N : Set D))).topologicalClosure = ⊤) : ∃ F : H, Dense ((N.subgroupOf H ⊔ Subgroup.zpowers F : Subgroup H) : Set H) := by
  let q := QuotientGroup.mk' N
  obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff (q g) (H.map q ⊓ Subgroup.zpowers (q g))).1 inf_le_right
  obtain ⟨⟨F, hF, e⟩, -⟩ := hn.ge (Subgroup.mem_zpowers _)
  have d : Dense (Subgroup.closure (insert g (N : Set D)) : Set D) := fun x => h.ge (Subgroup.mem_top x)
  refine ⟨⟨F, hF⟩, (d.preimage hH.isOpenMap_subtype_val).mono fun x hx => ?_⟩
  have : Subgroup.closure (insert g (N : Set D)) ≤ (Subgroup.zpowers (q g)).comap q := (Subgroup.closure_le _).2
    (Set.insert_subset (Subgroup.mem_zpowers _) fun a ha => Subgroup.ker_le_comap _ _ ((QuotientGroup.eq_one_iff a).2 ha))
  obtain ⟨m, hm⟩ := hn.le ⟨⟨_, x.2, rfl⟩, this hx⟩
  have := mul_mem (Subgroup.mem_sup_right (S := N.subgroupOf H) (Subgroup.zpow_mem_zpowers (⟨F, hF⟩ : H) m))
    (Subgroup.mem_sup_left (x := (⟨F, hF⟩ ^ m)⁻¹ * x) ((QuotientGroup.eq (s := N) (a := F ^ m) (b := x.1)).1 (by simp only [← e, ← map_zpow] at hm; exact hm)))
  simpa using this
end
variable {K : Type} [Field K] {H : Subgroup (GK K)}
theorem gal (hH : IsClosed (H : Set (GK K))) {g : GK K} (h : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y → g y = y) : g ∈ H := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  let r : GK K →* _ := AlgEquiv.restrictNormalHom (separableClosure K (Cl K))
  have h1 := InfiniteGalois.fixingSubgroup_fixedField (⟨H.map r, (hH.isCompact.image (InfiniteGalois.restrictNormalHom_continuous _)).isClosed⟩ : ClosedSubgroup _)
  have e : ∀ a y, (r a y : Cl K) = a y := fun a y => AlgEquiv.restrictNormalHom_apply _ a y
  obtain ⟨a, ha, ea⟩ : r g ∈ H.map r := h1.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun v hv => Subtype.ext ((e _ _).trans
    (h _ ⟨v.2, fun a ha => (e _ _).symm.trans (congrArg Subtype.val (hv ⟨_, a, ha, rfl⟩))⟩)))
  have : a = g := AlgEquiv.ext fun x => DFunLike.congr_fun (IsPurelyInseparable.injective_comp_algebraMap (separableClosure K (Cl K)) (Cl K) (Cl K)
    (a₁ := (a : Cl K →+* Cl K)) (a₂ := g) (RingHom.ext fun y => (e a y).symm.trans (ea ▸ e g y))) x
  exact this ▸ ha
theorem lift (hH : IsClosed (H : Set (GK K))) {L : Type} [Field L] [Algebra L (Cl K)] (T : IntermediateField L (Cl K))
    (hL : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ y ∈ (algebraMap L (Cl K)).range) (res : H →* T ≃ₐ[L] T) (hs : Function.Surjective res) (hr : ∀ g y, (res g y : Cl K) = g.1 y)
    (s : ClosureValuationSubring K) (c : T ≃ₐ[L] T) (hc : ∀ a, (c a : Cl K) ∈ s ↔ (a : Cl K) ∈ s) : ∃ τ : H, res τ = c ∧ act τ.1 s = s := by
  have hT : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y → y ∈ T := fun y hy => by obtain ⟨a, rfl⟩ := (hL y).1 hy; exact T.algebraMap_mem a
  obtain ⟨g, rfl⟩ := hs c
  obtain ⟨h, h1, h2⟩ := valuationSubringsConjugate_holds K (T.toSubfield.toIntermediateField fun a => hT _ ⟨isSeparable_algebraMap a, fun g _ => g.commutes a⟩) s (act g.1⁻¹ s) (by
    ext a
    have := hc ⟨a.1, a.2⟩
    rw [hr] at this
    exact this.symm)
  refine ⟨g * ⟨h, gal hH fun y hy => h1 y (hT y hy)⟩, AlgEquiv.ext fun y => Subtype.ext ?_, ?_⟩
  · rw [hr, hr]; exact congrArg g.1 (h1 y y.2)
  · rw [Subgroup.coe_mul, act_mul, h2, ← act_mul, mul_inv_cancel, act_one]
theorem on {s : ClosureValuationSubring K} (hs : s ≠ ⊤) : (mk H s).out ≠ ⊤ := by
  obtain ⟨g, -, e⟩ := (mk_eq (mk H s)).1 rfl
  exact e ▸ act_ne g hs
theorem ob (s : ClosureValuationSubring K) : below (mk H s).out = below s := by
  obtain ⟨g, -, e⟩ := (mk_eq (mk H s)).1 rfl
  rw [← e, below_act]
theorem pt {X : Type} (b : X ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}) {V : ValuationSubring K} (h : V ≠ ⊤) : ∃ x, below (b x).1.out = V := by
  obtain ⟨s, rfl⟩ := RankOneTwistsMain.up1 V
  exact ⟨b.symm ⟨mk H s, on fun e => h (by rw [e]; rfl)⟩, by rw [b.apply_symm_apply, ob]⟩
variable {l p : ℕ} [Fact l.Prime] {ka : Type} [Field ka] [Algebra ka K]
theorem isClosed_geometric_subgroup (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) : IsClosed (GeometricGaloisSubgroup₇ p H : Set (GK K)) := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  convert (H.isClosed_of_isOpen hH).inter (geometricSubgroupProfinite_holds p hp ka K hK).1
  ext g; exact mem_ge
theorem dn (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) : ∃ F : H, Dense (((GeometricGaloisSubgroup₇ p H).subgroupOf H ⊔ Subgroup.zpowers F : Subgroup H) : Set H) := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  obtain ⟨g, hg⟩ := (galoisDensityAndGeneration_holds p hp ka K hK).2
  have := Subgroup.Normal.of_commutator_le _ (geometricSubgroupProfinite_holds p hp ka K hK).2.1
  convert den _ H hH g hg using 5
  ext g; exact mem_ge.trans (and_iff_right g.2)
theorem big (hB : IsFunctionFieldCharPrimeToEll l p ka K) {Z : ValuationSubringSet K} (hZ : Z.Finite) : ∃ Z' : ValuationSubringSet K, Z'.Finite ∧ Z ⊆ Z' ∧ ∀ (k L : Type) [Field k] [Field L] [Algebra k L] [Algebra L (Cl K)] (S : Set (HPlace k L))
    (b : HPlace k L ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}), IsAlgClosed k → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → Algebra.IsAlgebraic L (Cl K) → (∀ x, x ∈ S ↔ below (b x).1.out ∈ Z') → S.Finite →
      S.Nonempty ∧ twTowHyp k L (Cl K) l S ∧ ∀ x, twTowHyp k L (Cl K) l (S \ {x}) := by
  obtain ⟨Y, h1, h2, h3⟩ := (productFormula_invariants_holds l p ka K hB).exists_subset_ncard_eq 4
  refine ⟨Z ∪ Y, hZ.union h2, Set.subset_union_left, fun k L _ _ _ _ S b t1 t2 t3 t4 hS hf => ?_⟩
  have c : 4 ≤ S.ncard := h3 ▸ (Set.ncard_le_ncard (fun V hV => by
    obtain ⟨x, rfl⟩ := pt b (h1 hV).1
    exact ⟨x, (hS x).2 (Or.inr hV), rfl⟩) (hf.image fun x => below (b x).1.out)).trans (Set.ncard_image_le hf)
  have hl : (l : k) ≠ 0 := fun h => by
    have := chp hB
    have h := congrArg (fun c => algebraMap L (Cl K) (algebraMap k L c)) h
    simp only [map_natCast, map_zero] at h
    exact hB.2.1 ((Nat.prime_dvd_prime_iff_eq hB.1 Fact.out).1 ((CharP.cast_eq_zero_iff _ p l).1 h)).symm
  have key : ∀ S' : Set (HPlace k L), S'.Finite → 3 ≤ S'.ncard → twTowHyp k L (Cl K) l S' := fun S' a c =>
    ⟨t1, t2, t3, inferInstance, t4, Fact.out, hl, a, fun g hg => by have := genus_nonneg_of_isAlgClosed t3 hg; omega⟩
  refine ⟨Set.nonempty_of_ncard_ne_zero (by omega), key _ hf (by omega), fun x => key _ hf.sdiff ?_⟩
  have := Set.pred_ncard_le_ncard_sdiff_singleton S x
  omega
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InvariantCharactersPart03
