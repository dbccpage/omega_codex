import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RankOneValuationStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.EmbeddingOpenMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.Nonemptiness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricGroup.OpenSubgroupCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.ValuationsAndInertia.TowerStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part07

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem exists_algEquiv_extending_of_compositum {M W M' Ω : Type} [Field M] [Field W] [Algebra M W] [IsGalois M W] [Field M'] [Field Ω] [Algebra M' Ω] [IsGalois M' Ω] (J : W →+* Ω)
    (h : ∀ z, J z ∈ Set.range (algebraMap M' Ω) ↔ z ∈ Set.range (algebraMap M W)) (σ : W ≃ₐ[M] W) : ∃ s : Ω ≃ₐ[M'] Ω, ∀ z, s (J z) = J (σ z) := by
  obtain ⟨b, c, e⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := M) (L' := M') J fun c => (h _).2 ⟨c, rfl⟩
  obtain ⟨s, rfl⟩ : σ ∈ b.range := (InfiniteGalois.fixingSubgroup_fixedField ⟨b.range, (isCompact_range c).isClosed⟩).le ((mem_fixingSubgroup_iff _ _).2 fun z m => by
    obtain ⟨y, rfl⟩ := (h z).1 ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun s => by rw [← e, (mem_fixedField_iff _ _).1 m _ ⟨s, rfl⟩])
    exact σ.commutes y)
  exact ⟨s, fun z => (e s z).symm⟩
theorem exists_ringEquiv_extend_of_isAlgebraic {U Ω : Type} [Field U] [Field Ω] [Algebra U Ω] [IsAlgClosed Ω] (a : Algebra.IsAlgebraic U Ω) (A : U ≃+* U) : ∃ s : Ω ≃+* Ω, ∀ x, s (algebraMap U Ω x) = algebraMap U Ω (A x) :=
  have : IsAlgClosure U Ω := ⟨‹_›, a⟩
  ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω A⟩
theorem exists_algEquiv_of_ringEquiv_fixes {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) (s : Ω ≃+* Ω) (h : ∀ x ∈ F, s x = x) : ∃ r : Ω ≃ₐ[F] Ω, ∀ x, r x = s x :=
  ⟨.ofRingEquiv (f := s) fun x => h x x.2, fun _ => rfl⟩
set_option linter.unusedSectionVars false
variable {K0 K W Ω : Type} [Field K0] [CharZero K0] [Field K] [CharZero K] [Field W] [IsAlgClosed W] [Field Ω] [IsAlgClosed Ω] [Algebra K0 W] [Algebra K Ω]
theorem mem_intermediateField_of_forall_fixes_via_galois (E : IntermediateField K Ω) [Algebra.IsAlgebraic E Ω] {z : Ω} (h : ∀ s : Ω ≃ₐ[K] Ω, (∀ x ∈ E, s x = x) → s z = z) : z ∈ E := by
  have := hs_gal E
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) z).2 fun s => h (s.restrictScalars K) fun x m => s.commutes ⟨x, m⟩
  exact y.2
variable (K) in
def dsK (J : W →+* Ω) (x : Ω) : Prop := ∀ s : Ω ≃ₐ[K] Ω, (∀ y, IsAlgebraic K y → s y = y) → (∀ z, s (J z) = J z) → s x = x
structure dsH (φ : K0 →+* K) (J : W →+* Ω) (t : W) : Prop where
  c : ∀ c, J (algebraMap K0 W c) = algebraMap K Ω (φ c)
  n : Transcendental K (J t)
  a : Algebra.IsAlgebraic K0⟮t⟯ W
  b : Algebra.IsAlgebraic K⟮J t⟯ Ω
  h : ∀ z c, IsAlgebraic K0 z → J z = algebraMap K Ω c → z ∈ Set.range (algebraMap K0 W)
  s : ∀ s : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic K0 z → s (J z) = J z) → ∀ y, IsAlgebraic K y → s y = y
variable {φ : K0 →+* K} {J : W →+* Ω} {t : W} (H : dsH φ J t)
include H
theorem dsH.aj {z : W} (h : IsAlgebraic K0 z) : IsAlgebraic K (J z) := h.ringHom_of_comp_eq φ J φ.injective (RingHom.ext fun c => (H.c c).symm)
theorem dsH.cx : ∃ (ι : algebraicClosure K0 W →+* algebraicClosure K Ω) (U : IntermediateField (algebraicClosure K Ω) Ω) (J' : W →+* U), (∀ c, (ι c).1 = J c) ∧ Cx ι J' ∧ (∀ z, (J' z).1 = J z) ∧
    Algebra.IsAlgebraic U Ω ∧ AllPlacesRational (algebraicClosure K0 W) W := by
  have := (algebraicClosure.isAlgClosure K0 W).isAlgClosed
  have := H.a
  have := H.b
  let ι : algebraicClosure K0 W →+* algebraicClosure K Ω := (J.comp (algebraMap _ W)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (H.aj (mem_algebraicClosure_iff.1 c.2))
  have a : Algebra.IsAlgebraic (algebraicClosure K0 W)⟮t⟯ W := hs_alg (L := K0⟮t⟯) (M := (algebraicClosure K0 W)⟮t⟯.restrictScalars K0) (adjoin_simple_le_iff.2 (mem_adjoin_simple_self (algebraicClosure K0 W) t))
  obtain ⟨J', c, e⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental ι J (fun _ => rfl) _ rfl t a H.n.algebraicClosure
  exact ⟨ι, _, J', fun _ => rfl, c, e, hs_alg (L := K⟮J t⟯) (M := (adjoin (algebraicClosure K Ω) (Set.range J)).restrictScalars K) (adjoin_simple_le_iff.2 (subset_adjoin (algebraicClosure K Ω) _ ⟨t, rfl⟩)),
    rational_residue_of_isAlgebraic _ W t a⟩
theorem dsH.kb {z : W} : IsAlgebraic K (J z) ↔ IsAlgebraic K0 z := ⟨fun h => by_contra fun n => by
  obtain ⟨ι, U, J', -, c, e, -⟩ := H.cx
  have := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  exact AbsoluteGenusZero.transcendental_map_constantExtension c (Transcendental.algebraicClosure n) (isAlgebraic_iff.2 (e z ▸ h.tower_top _)), H.aj⟩
theorem dsH.ext (σ : W ≃ₐ[K0] W) : ∃ s : Ω ≃ₐ[K] Ω, ∀ z, s (J z) = J (σ z) := by
  obtain ⟨ι, U, J', i, c, e, a, -⟩ := H.cx
  have : IsGalois K0 (algebraicClosure K0 W) := IsAlgClosure.isGalois _ _
  have : IsGalois K (algebraicClosure K Ω) := IsAlgClosure.isGalois _ _
  obtain ⟨τ, ht⟩ : ∃ τ : algebraicClosure K0 W ≃ₐ[K0] algebraicClosure K0 W, ∀ c, σ (algebraMap _ W c) = algebraMap _ W (τ c) := ⟨σ.restrictNormal _, fun c => (σ.restrictNormal_commutes _ c).symm⟩
  obtain ⟨g, hg⟩ := exists_algEquiv_extending_of_compositum (M := K0) (M' := K) ι (fun z => ⟨fun ⟨y, o⟩ => (H.h z y (mem_algebraicClosure_iff.1 z.2) ((i z).symm.trans (congrArg Subtype.val o).symm)).imp fun _ o => Subtype.ext o,
    by rintro ⟨y, rfl⟩; exact ⟨φ y, Subtype.ext ((i _).trans (H.c y)).symm⟩⟩) τ
  obtain ⟨A, a1, a2⟩ := AbsoluteGenusZero.exists_ringAut_extending c σ.toRingEquiv τ g.toRingEquiv τ.surjective ht fun c => (hg c).symm
  obtain ⟨s, q⟩ := exists_ringEquiv_extend_of_isAlgebraic a A
  have w : ∀ y, s (algebraMap K Ω y) = algebraMap K Ω y := fun y => by
    have := q (algebraMap _ U (algebraMap K (algebraicClosure K Ω) y))
    rw [a2, show g.toRingEquiv _ = _ from g.commutes y] at this
    exact this
  refine ⟨.ofRingEquiv (f := s) w, fun z => ?_⟩
  rw [← e, ← e]
  exact (q _).trans (congrArg Subtype.val (a1 z))
theorem dsH.dn {V : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (n : V.comap J ≠ ⊤) : IsPlaceTrivialOnConstants K0 (V.comap J) := ⟨n, fun _ o => v.2 _ (H.aj o)⟩
theorem dsH.pl : (∀ O, IsPlaceTrivialOnConstants K0 O → ∃ V, IsPlaceTrivialOnConstants K V ∧ V.comap J = O) ∧ ∀ V V', IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K V' → V.comap J ≠ ⊤ → V'.comap J = V.comap J → ∀ x, dsK K J x → (x ∈ V ↔ x ∈ V') := by
  obtain ⟨ι, U, J', i, c, e, a, r⟩ := H.cx
  have k := fun O (o : IsPlaceTrivialOnConstants K0 O) => constantExtension_existsUnique_place _ _ ι W U J' c r ⟨O, fun c => o.2 _ (mem_algebraicClosure_iff.1 c.2), o.1⟩
  have m : ∀ V : ValuationSubring Ω, (V.comap (algebraMap U Ω)).comap J' = V.comap J := fun V => SetLike.ext fun z => iff_of_eq (congrArg (· ∈ V) (e z))
  refine ⟨fun O o => ?_, fun V V' v v' n q x h => ?_⟩
  · obtain ⟨⟨P, p, p'⟩, q, -⟩ := k O o
    obtain ⟨V, rfl⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := Ω) P
    exact ⟨V, ⟨fun z => p' (by rw [z]; rfl), fun x y => p ⟨x, mem_algebraicClosure_iff.2 y⟩⟩, (m V).symm.trans q⟩
  · have u : x ∈ U.restrictScalars K := @mem_intermediateField_of_forall_fixes_via_galois K Ω _ _ _ _ _ (U.restrictScalars K) a _ fun s o => h s (fun y b => o _ (U.algebraMap_mem ⟨y, mem_algebraicClosure_iff.2 b⟩)) fun z => o _ (e z ▸ (J' z).2)
    have := (k _ (H.dn v n)).unique (y₁ := ⟨V.comap (algebraMap U Ω), fun c => v.2 _ (mem_algebraicClosure_iff.1 c.2), fun z => n (by rw [← m, z]; rfl)⟩)
      (y₂ := ⟨V'.comap (algebraMap U Ω), fun c => v'.2 _ (mem_algebraicClosure_iff.1 c.2), fun z => n (by rw [← q, ← m, z]; rfl)⟩) (m V) ((m V').trans q)
    exact SetLike.ext_iff.1 (congrArg Subtype.val this) ⟨x, u⟩
variable {F : IntermediateField K Ω} {E : IntermediateField K0 W} (m : ∀ z, z ∈ E ↔ J z ∈ F) (u : J t ∈ F)
include m u
theorem dsH.al : Algebra.IsAlgebraic E W ∧ Algebra.IsAlgebraic F Ω := have := H.a; have := H.b; ⟨hs_alg (adjoin_simple_le_iff.2 ((m t).2 u)), hs_alg (adjoin_simple_le_iff.2 u)⟩
theorem dsH.up (σ : W ≃ₐ[E] W) : ∃ s : Ω ≃ₐ[F] Ω, ∀ z, s (J z) = J (σ z) := by
  obtain ⟨_, _⟩ := H.al m u
  have := hs_gal E
  have := hs_gal F
  exact exists_algEquiv_extending_of_compositum J (fun z => ⟨fun ⟨y, o⟩ => ⟨⟨z, (m z).2 (o ▸ y.2)⟩, rfl⟩, fun ⟨y, o⟩ => ⟨⟨_, (m z).1 (o ▸ y.2)⟩, rfl⟩⟩) σ
theorem dsH.rs (s : Ω ≃ₐ[K] Ω) (o : ∀ z ∈ E, s (J z) = J z) : ∃ σ : W ≃ₐ[E] W, ∀ z, s (J z) = J (σ z) := by
  obtain ⟨_, _⟩ := H.al m u
  have := H.b
  have := hs_gal E
  have := hs_alg (M := adjoin K (J '' E)) (adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨t, (m t).2 u, rfl⟩))
  obtain ⟨b, -, e⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := E) (L' := adjoin K (J '' E)) J fun c => ⟨⟨_, subset_adjoin _ _ ⟨c, c.2, rfl⟩⟩, rfl⟩
  obtain ⟨r, q⟩ := exists_algEquiv_of_ringEquiv_fixes _ s.toRingEquiv (w0_fix (A := J '' E) s (by rintro _ ⟨y, a, rfl⟩; exact o y a))
  exact ⟨b r, fun z => ((e r z).trans (q _)).symm⟩
theorem dsH.fg (f : F.FG) : E.FG := by
  have := H.a
  have := H.b
  have := hs_gal K0⟮t⟯
  have := hs_gal K⟮J t⟯
  obtain ⟨b, c, e⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := K0⟮t⟯) (L' := K⟮J t⟯) J fun c => ⟨⟨_, by
    rw [← Set.image_singleton, ← AbsoluteGenusZero.adjoin_image_adjoin φ J H.c]
    exact subset_adjoin _ _ ⟨c, c.2, rfl⟩⟩, rfl⟩
  have s : Function.Surjective b := fun σ => by
    obtain ⟨s, o⟩ := H.ext (σ.restrictScalars K0)
    exact ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => w0_fix s (by rintro _ rfl; exact (o t).trans (congrArg J (σ.commutes (AdjoinSimple.gen K0 t)))) x x.2,
      AlgEquiv.ext fun z => J.injective ((e _ z).trans (o z))⟩
  obtain ⟨G, o, w⟩ := klO (L := K⟮J t⟯) f
  have l : K0⟮t⟯ ≤ E := adjoin_simple_le_iff.2 ((m t).2 u)
  have : FiniteDimensional K0⟮t⟯ (extendScalars l) := (InfiniteGalois.isOpen_iff_finite _).1 (Subgroup.isOpen_mono (H₁ := G.map b) (by
    rintro _ ⟨g, a, rfl⟩
    exact (mem_fixingSubgroup_iff _ _).2 fun x y => J.injective ((e g x).trans (w g a _ ((m x).1 y)))) (isOpenMap_of_surjective_continuous_compact b s c _ o))
  have : Algebra.EssFiniteType K0 K0⟮t⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton t))
  exact essFiniteType_iff.1 (Algebra.EssFiniteType.comp K0 K0⟮t⟯ (extendScalars l))
variable (k : ∀ x ∈ F, dsK K J x)
include k
theorem dsH.fx (s : Ω ≃ₐ[K] Ω) (a : ∀ y, IsAlgebraic K y → s y = y) (o : ∀ z ∈ E, s (J z) = J z) : ∀ x ∈ F, s x = x := fun x y => by
  obtain ⟨σ, e⟩ := H.rs m u s o
  obtain ⟨r, e'⟩ := H.up m u σ
  have b := H.s (r.restrictScalars K) fun z b => (e' z).trans ((e z).symm.trans (a _ (H.aj b)))
  exact (r.symm_apply_eq.1 (k x y ((r.restrictScalars K)⁻¹ * s) (fun z c => r.symm_apply_eq.2 ((a z c).trans (b z c).symm)) fun z => r.symm_apply_eq.2 ((e z).trans (e' z).symm))).trans (r.commutes ⟨x, y⟩)
theorem dsH.eq : F ⊔ algebraicClosure K Ω = adjoin K (J '' E) ⊔ algebraicClosure K Ω := by
  have := H.b
  have l : ∀ z ∈ E, J z ∈ adjoin K (J '' E) ⊔ algebraicClosure K Ω := fun z o => le_sup_left (α := IntermediateField K Ω) (subset_adjoin _ _ ⟨z, o, rfl⟩)
  have := hs_alg (adjoin_simple_le_iff.2 (l t ((m t).2 u)))
  exact le_antisymm (sup_le (fun x y => mem_intermediateField_of_forall_fixes_via_galois _ fun s o => H.fx m u k s (fun z a => o _ (le_sup_right (α := IntermediateField K Ω) (mem_algebraicClosure_iff.2 a))) (fun z a => o _ (l z a)) x y) le_sup_right)
    (sup_le_sup_right (adjoin_le_iff.2 (by rintro _ ⟨z, o, rfl⟩; exact (m z).1 o)) _)
theorem dsH.cu {V V' : ValuationSubring Ω} (v : IsPlaceTrivialOnConstants K V) (v' : IsPlaceTrivialOnConstants K V') (n : V.comap J ≠ ⊤) (e : (V.comap J).comap (algebraMap E W) = (V'.comap J).comap (algebraMap E W)) :
    V.comap (algebraMap F Ω) = V'.comap (algebraMap F Ω) := by
  obtain ⟨_, _⟩ := H.al m u
  have := hs_gal E
  obtain ⟨σ, o⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ _ _ e
  obtain ⟨s, a⟩ := H.up m u σ
  rw [← comap_algEquiv_comap_algebraMap_eq F V' s]
  exact ValuationSubring.ext _ _ fun x => H.pl.2 V _ v (pl_comap_algEquiv F v' s) n (SetLike.ext fun z => (iff_of_eq (congrArg (· ∈ V') (a z))).trans (o z)) x (k x x.2)
end ProPGrothendieck.Birational₂
