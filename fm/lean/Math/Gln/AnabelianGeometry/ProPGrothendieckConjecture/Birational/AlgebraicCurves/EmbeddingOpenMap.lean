import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Filter Topology
section
variable {K E : Type} [Field K] [Field E] [Algebra K E]
theorem w0_fix {A : Set E} (σ : E ≃ₐ[K] E) (h : ∀ a ∈ A, σ a = a) : ∀ x ∈ adjoin K A, σ x = x := fun x m => by
  induction m using adjoin_induction with
  | mem x m => exact h x m
  | algebraMap c => exact σ.commutes c
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem mem_nhds_one_iff_exists_finite_fixing [Algebra.IsAlgebraic K E] {V : Set (E ≃ₐ[K] E)} : V ∈ 𝓝 1 ↔ ∃ S : Set E, S.Finite ∧ ∀ g : E ≃ₐ[K] E, (∀ x ∈ S, g x = x) → g ∈ V := by
  refine ⟨fun h => ?_, fun ⟨S, f, h⟩ => mem_of_superset ((eventually_all_finite f).2 fun x _ => (stabilizer_isOpen_of_isIntegral x).mem_nhds (one_mem _)) h⟩
  obtain ⟨M, _, h⟩ := (krullTopology_mem_nhds_one_iff K E V).1 h
  obtain ⟨S, e⟩ := M.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 ‹_›))
  exact ⟨S, S.finite_toSet, fun g o => h ((mem_fixingSubgroup_iff M g).2 (e ▸ w0_fix g o))⟩
theorem w0_ext [IsAlgClosed E] (T : Type) [Field T] [Algebra K T] [Algebra T E] [IsScalarTower K T E] [Algebra.IsAlgebraic T E] (d : Algebra.trdeg K E = 1) (ν : T →ₐ[K] E) :
    ∃ φ : E ≃+* E, ∀ z, φ (algebraMap T E z) = ν z := by
  have a := trdeg_add_eq K ν.fieldRange (A := E)
  have b := trdeg_add_eq K T (A := E)
  rw [trdeg_eq_zero_iff.2 ‹Algebra.IsAlgebraic T E›, add_zero] at b
  rw [← show Algebra.trdeg K T = Algebra.trdeg K ν.fieldRange from (AlgEquiv.ofInjectiveField ν).trdeg_eq, b, d, add_comm] at a
  have : Algebra.IsAlgebraic ν.fieldRange E := trdeg_eq_zero_iff.1 (Cardinal.add_one_inj.1 (a.trans (zero_add _).symm))
  have : IsAlgClosure ν.fieldRange E := ⟨‹_›, ‹_›⟩
  have : IsAlgClosure T E := ⟨‹_›, ‹_›⟩
  exact ⟨_, IsAlgClosure.equivOfEquiv_algebraMap (R := ν.fieldRange) E E (AlgEquiv.ofInjectiveField ν).toRingEquiv⟩
theorem isOpenMap_of_surjective_continuous_compact {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (π : G →* H) (s : Function.Surjective π) (c : Continuous π) : IsOpenMap π := π.isOpenMap_of_sigmaCompact s c
theorem w0_op (F : IntermediateField K E) [IsGalois F E] (T : IntermediateField F E) [IsGalois F T] (fg : F.FG) (μ : T →+* T) (φ : E ≃ₐ[K] E) (h : ∀ z : T, φ z = μ z) :
    ∃ (U : OpenSubgroup (T ≃ₐ[F] T)) (r : U →* (T ≃ₐ[F] T)), Continuous r ∧ IsOpenMap r ∧ ∀ g z, μ (r g z) = g.1 (μ z) := by
  obtain ⟨A, hA⟩ := fg
  have lf : ∀ σ : E ≃ₐ[K] E, (∀ a ∈ A, σ a = a) → ∃ s : E ≃ₐ[F] E, ∀ x, s x = σ x := fun σ o =>
    ⟨{ σ.toRingEquiv with commutes' := fun x => w0_fix σ o x (hA ▸ x.2) }, fun _ => rfl⟩
  have mA : ∀ a ∈ A, a ∈ F := fun a m => hA ▸ subset_adjoin K _ m
  let π : (E ≃ₐ[F] E) →* (T ≃ₐ[F] T) := AlgEquiv.restrictNormalHom T
  have hπ : ∀ s (z : T), (π s z : E) = s z := AlgEquiv.restrictNormalHom_apply T
  have su : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective E
  let B := Set.range fun a : A => μ (algebraMap F T ⟨a, mA a a.2⟩)
  have mf : ∀ g : T ≃ₐ[F] T, g ∈ fixingSubgroup (T ≃ₐ[F] T) B ↔ ∀ x ∈ B, g x = x := fun g => _root_.mem_fixingSubgroup_iff (T ≃ₐ[F] T)
  let U : OpenSubgroup (T ≃ₐ[F] T) := ⟨fixingSubgroup _ B, Subgroup.isOpen_of_mem_nhds _ (mem_nhds_one_iff_exists_finite_fixing.2 ⟨B, Set.finite_range _, fun g => (mf _).2⟩)⟩
  have : ∀ g : U, ∃ t : T ≃ₐ[F] T, ∀ z, μ (t z) = g.1 (μ z) := fun ⟨g, m⟩ => by
    obtain ⟨s, rfl⟩ := su g
    obtain ⟨t, e⟩ := lf (φ⁻¹ * s.restrictScalars K * φ) fun a o => φ.symm_apply_eq.2 (by
      have i := h (algebraMap F T ⟨a, mA a o⟩)
      exact (congrArg s i).trans ((hπ s _).symm.trans ((congrArg Subtype.val ((mf _).1 m _ ⟨⟨a, o⟩, rfl⟩)).trans i.symm)))
    exact ⟨π t, fun z => Subtype.ext (by rw [← h, hπ, hπ, e, ← h]; exact φ.apply_symm_apply _)⟩
  choose r hr using this
  let R : U →* (T ≃ₐ[F] T) := MonoidHom.mk' r fun a b => AlgEquiv.ext fun z => μ.injective (by rw [hr, AlgEquiv.mul_apply, hr, hr]; rfl)
  have : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  refine ⟨U, R, continuous_of_continuousAt_one R fun V o => ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 fun V o => ?_, hr⟩
  · obtain ⟨S, f, e⟩ := mem_nhds_one_iff_exists_finite_fixing.1 (map_one R ▸ o)
    have k : {g : U | ∀ x ∈ μ '' S, g.1 x = x} ∈ 𝓝 1 := continuous_subtype_val.continuousAt (x := (1 : U)) (mem_nhds_one_iff_exists_finite_fixing.2 ⟨μ '' S, f.image _, fun g o => o⟩)
    exact Filter.mem_map.2 (mem_of_superset k fun g o => e _ fun x m => μ.injective ((hr g x).trans (o _ ⟨x, m, rfl⟩)))
  · obtain ⟨V', o, i⟩ := (mem_nhds_subtype _ _ _).1 o
    obtain ⟨S, f, e⟩ := mem_nhds_one_iff_exists_finite_fixing.1 o
    have op := isOpenMap_of_surjective_continuous_compact π su (InfiniteGalois.restrictNormalHom_continuous T)
    refine mem_of_superset (map_one π ▸ op.image_mem_nhds (mem_nhds_one_iff_exists_finite_fixing.2 ⟨φ.symm '' (A ∪ Subtype.val '' S), (A.finite_toSet.union (f.image _)).image _, fun g o => o⟩)) ?_
    rintro _ ⟨s, o, rfl⟩
    have q : ∀ a ∈ (A : Set E) ∪ Subtype.val '' S, φ (s (φ.symm a)) = a := fun a m => by rw [o _ ⟨a, m, rfl⟩, φ.apply_symm_apply]
    obtain ⟨t, u⟩ := lf (φ * s.restrictScalars K * φ⁻¹) fun a m => q a (.inl m)
    have v : ∀ z, μ (π s z) = π t (μ z) := fun z => Subtype.ext (by rw [← h, hπ, hπ, u, ← h]; exact congrArg (φ ∘ s) (φ.symm_apply_apply _).symm)
    have m : π t ∈ U := (mf _).2 (by rintro _ ⟨a, rfl⟩; exact (v _).symm.trans (congrArg μ ((π s).commutes _)))
    have : R ⟨_, m⟩ = π s := AlgEquiv.ext fun z => μ.injective ((hr _ z).trans (v z).symm)
    exact this ▸ i (a := ⟨_, m⟩) (e _ fun x k => Subtype.ext ((hπ t x).trans ((u x).trans (q _ (.inr ⟨x, k, rfl⟩)))))
end
theorem w0_holds : W0 := by
  intro X
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have : IsAlgClosure X.F X.Ω := ⟨X.k, X.g⟩
  have : IsGalois X.F X.Ω := IsAlgClosure.isGalois X.F X.Ω
  have := ProSigmaFreeGroups.normal_map_unramifiedKernel X.F X.C Set.univ
  have : IsGalois X.F X.T := IsGalois.of_fixedField_normal_subgroup _
  have := X.alg
  have : Algebra.IsAlgebraic ℤ X.L := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 this
  have al : ∀ z : X.Ω, IsAlgebraic ℤ z ↔ IsAlgebraic X.L z := fun z => ⟨fun a => a.extendScalars (algebraMap ℤ X.L).injective_int, fun a => a.restrictScalars ℤ⟩
  have mT : ∀ z : X.Ω, IsAlgebraic ℤ z → z ∈ X.T := fun z a => (mem_fixedField_iff _ _).2 (by rintro _ ⟨s, -, rfl⟩; exact s.2 ⟨z, (al z).1 a⟩)
  refine ⟨‹_›, fun z => ⟨(al z).trans mem_algebraicClosure_iff.symm, mT z⟩, ?_, fun μ => ?_⟩
  · obtain ⟨A, hA⟩ := X.fg
    refine Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max X.F X.Ω).trans (max_le ?_ le_rfl))
    rw [← hA]
    exact (cardinalMk_adjoin_le X.L _).trans (sup_le (sup_le ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ X.L).trans (max_le Cardinal.mk_le_aleph0 le_rfl)) Cardinal.mk_le_aleph0) le_rfl)
  have fx : ∀ z : X.T, IsAlgebraic ℤ z.1 → μ.1 z = z := fun z a => μ.2 z ((isAlgebraic_algebraMap_iff (algebraMap X.T X.Ω).injective).1 a)
  have d := trdeg_add_eq X.L X.F (A := X.Ω)
  rw [trdeg_eq_zero_iff.2 X.g, add_zero, X.one] at d
  have : IsScalarTower X.L X.T X.Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨φ, h⟩ := w0_ext X.T d.symm { (algebraMap X.T X.Ω).comp μ.1 with commutes' := fun c => congrArg Subtype.val (fx _ ((al _).2 (isAlgebraic_algebraMap c))) }
  have a := fun c : X.kb => (al _).2 (mem_algebraicClosure_iff.1 c.2)
  let ψ : X.A := { φ with commutes' := fun c => (h ⟨c, mT c (a c)⟩).trans (congrArg Subtype.val (fx _ (a c))) }
  exact ⟨⟨ψ, h⟩, w0_op X.F X.T X.fg μ.1 (ψ.restrictScalars X.L) h⟩
end ProPGrothendieck.Birational₂
