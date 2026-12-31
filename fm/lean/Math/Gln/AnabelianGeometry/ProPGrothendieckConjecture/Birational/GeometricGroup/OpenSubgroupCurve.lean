import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricGroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.OpenSubgroupRigidity.Tower

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
theorem isAlgebraic_int_ringHom_apply_iff {A B : Type} [Field A] [Field B] (e : A →+* B) (x : A) : IsAlgebraic ℤ (e x) ↔ IsAlgebraic ℤ x := isAlgebraic_algHom_iff e.toIntAlgHom e.injective
theorem mem_geometricGroup_iff_fixes_constants₂ (X : Bd) (g : X.P) : g ∈ X.D ↔ FixesAlgebraicNumbers g := _root_.mem_fixingSubgroup_iff _
theorem mem_towerField_iff_forall_fixed (X : Bd) (x : X.Ω) : x ∈ X.T ↔ ∀ s ∈ NuS X.F X.C Set.univ, s.1 x = x :=
  (mem_fixedField_iff _ x).trans ⟨fun h s m => h _ ⟨s, m, rfl⟩, fun h _ ⟨s, m, e⟩ => e ▸ h s m⟩
theorem exists_geometricGroup_restrict_eq (w0 : W0) (X : Bd) (s : Ge X.F) : ∃ u : X.D, ∀ x : X.T, (u.1 x : X.Ω) = s.1 x := by
  obtain ⟨g, a, -⟩ := w0 X
  have r : ∀ x : X.T, (s.1.restrictNormal X.T x : X.Ω) = s.1 x := s.1.restrictNormal_commutes X.T
  exact ⟨⟨s.1.restrictNormal X.T, (mem_geometricGroup_iff_fixes_constants₂ _ _).2 fun z h => Subtype.ext ((r z).trans ((mem_Ge_iff_fixes_algebraic _ _).1 s.2 _
    (mem_algebraicClosure_iff.1 ((a _).1.1 ((isAlgebraic_int_ringHom_apply_iff (algebraMap X.T X.Ω) z).2 h)))))⟩, r⟩
theorem continuous_of_ringEquiv_equivariant {F T F' T' : Type} [Field F] [Field T] [Algebra F T] [Algebra.IsAlgebraic F T] [Field F'] [Field T'] [Algebra F' T'] [Algebra.IsAlgebraic F' T']
    (e : T' ≃+* T) (ι : (T' ≃ₐ[F'] T') →* (T ≃ₐ[F] T)) (h : ∀ g x, ι g (e x) = e (g x)) : Continuous ι := by
  classical
  refine continuous_of_continuousAt_one ι ?_
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 hU
  refine (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image e.symm, fun g o => hS _ fun x m => ?_⟩
  rw [← e.apply_symm_apply x, h, o _ (Finset.mem_image_of_mem _ m)]
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_curve_of_openSubgroup (w0 : W0) (X : Bd) (U : Subgroup X.P) (o : IsOpen (U : Set X.P)) (d : X.D ≤ U) : ∃ (Z : Bd) (e : Z.T ≃+* X.T) (ι : Z.P →* X.P),
    (X.HasOddPrimeBaseCondition → Z.HasOddPrimeBaseCondition) ∧ Continuous ι ∧ ι.range = U ∧ ∀ g x, ι g (e x) = e (g x) := by
  have := (w0 X).1
  have fx : (fixedField U).fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩
  obtain ⟨M, h, f, m⟩ : ∃ M : IntermediateField X.L X.Ω, X.F ≤ M ∧ M.FG ∧ ∀ x, x ∈ M ↔ ∃ y ∈ fixedField U, y.1 = x := by
    have : FiniteDimensional X.F (fixedField U) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fx]; exact o)
    have : FiniteDimensional X.F (lift (fixedField U)) := Module.Finite.equiv (liftAlgEquiv _).toLinearEquiv
    have : Algebra.EssFiniteType X.L X.F := essFiniteType_iff.2 X.fg
    exact ⟨(lift (fixedField U)).restrictScalars X.L, fun x m => (lift (fixedField U)).algebraMap_mem ⟨x, m⟩,
      essFiniteType_iff.1 (Algebra.EssFiniteType.comp X.L X.F (lift (fixedField U))), fun _ => .rfl⟩
  have := hs_alg h
  have := compactSpace_Ge X.F
  have := compactSpace_Ge M
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := X.C) (fun _ => .rfl) (inclusion h : X.F →+* M) fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s fun x u => by
    obtain ⟨y, v, rfl⟩ := (m x).1 u
    obtain ⟨w, e⟩ := exists_geometricGroup_restrict_eq w0 X s
    rw [← e, (mem_fixedField_iff _ _).1 v _ (d w.2)]
  have n : ∀ P t, t ∈ NuS M {W | W.comap (inclusion h : X.F →+* M) ∈ X.C} P ↔ ρ t ∈ NuS X.F X.C P := fun P t => by
    rw [klE, klE]
    exact ⟨klA ρ r1 r3.ge, klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl⟩
  have d1 : Algebra.trdeg X.L M = 1 := by rw [hs_tr, ← hs_tr X.F, X.one]
  have us : ∀ u, HyperbolicCurves.IsNonconstantCoveringUnit Set.univ X.F X.C u → HyperbolicCurves.IsNonconstantCoveringUnit Set.univ M {W | W.comap (inclusion h : X.F →+* M) ∈ X.C} u := fun u a =>
    ⟨a.1, fun s b => (r0 s u).symm.trans (a.2.1 _ ((n _ _).1 b)), a.2.2⟩
  let Z : Bd := { L := X.L, Ω := X.Ω, F := M, fg := f, tr := by rw [d1]; exact one_ne_zero
                  C := {W | W.comap (inclusion h : X.F →+* M) ∈ X.C}, fin := klF h f X.fin, one := d1, alg := X.alg, ncl := X.ncl
                  hyp := fun p hp => by
                    obtain ⟨x, y, u⟩ := X.hyp p hp
                    obtain ⟨x, rfl⟩ := r5 x
                    obtain ⟨y, rfl⟩ := r5 y
                    exact ⟨x, y, fun v => u (by simpa only [map_mul, map_inv] using (n _ _).1 v)⟩
                  tri := X.tri.imp fun u a => ⟨us _ a.1, us _ a.2⟩ }
  have t : ∀ x : X.Ω, x ∈ Z.T ↔ x ∈ X.T := fun x => (mem_towerField_iff_forall_fixed Z x).trans ((mem_towerField_iff_forall_fixed X x).trans ⟨fun a s b => (r0 s x).symm.trans (a _ ((n _ _).1 b)),
    fun (a : ∀ s ∈ NuS M _ _, s.1 x = x) => r5.forall.2 fun s b => (r0 s x).trans (a s ((n _ _).2 b))⟩).symm
  let e : Z.T ≃+* X.T := ⟨⟨fun x => ⟨x.1, (t _).1 x.2⟩, fun x => ⟨x.1, (t _).2 x.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  let ι : Z.P →* X.P := .mk' (fun g => .ofRingEquiv (f := (e.symm.trans g.toRingEquiv).trans e) fun x => congrArg e (g.commutes (inclusion h x))) fun _ _ => rfl
  have := (w0 Z).1
  refine ⟨Z, e, ι, id, continuous_of_ringEquiv_equivariant e ι fun _ _ => rfl, le_antisymm ?_ fun g a => ?_, fun _ _ => rfl⟩
  · rintro _ ⟨g, rfl⟩
    exact fx.le ((mem_fixingSubgroup_iff _ _).2 fun x a => congrArg e (g.commutes ⟨x.1, (m _).2 ⟨x, a, rfl⟩⟩))
  · refine ⟨.ofRingEquiv (f := (e.trans g.toRingEquiv).trans e.symm) fun ⟨x, u⟩ => ?_, rfl⟩
    obtain ⟨y, v, rfl⟩ := (m x).1 u
    exact congrArg e.symm ((mem_fixedField_iff _ _).1 v _ a)
theorem exists_continuousMulEquiv_of_closed_graph {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    (R : Subgroup (G × H)) (c : IsClosed (R : Set (G × H))) (a : ∀ g, ∃ h, (g, h) ∈ R) (b : ∀ h, ∃ g, (g, h) ∈ R) (k : ∀ x ∈ R, x.1 = 1 ↔ x.2 = 1) :
    ∃ α : G ≃ₜ* H, ∀ g, (g, α g) ∈ R := by
  have : CompactSpace R := isCompact_iff_compactSpace.1 c.isCompact
  let p := MulEquiv.ofBijective ((MonoidHom.fst G H).comp R.subtype) ⟨(injective_iff_map_eq_one _).2 fun x o => Subtype.ext (Prod.ext o ((k _ x.2).1 o)),
    fun g => (a g).elim fun h m => ⟨⟨_, m⟩, rfl⟩⟩
  let q := MulEquiv.ofBijective ((MonoidHom.snd G H).comp R.subtype) ⟨(injective_iff_map_eq_one _).2 fun x o => Subtype.ext (Prod.ext ((k _ x.2).2 o) o),
    fun g => (b g).elim fun h m => ⟨⟨_, m⟩, rfl⟩⟩
  have pc : Continuous p.toEquiv := continuous_fst.comp continuous_subtype_val
  have qc : Continuous q.toEquiv := continuous_snd.comp continuous_subtype_val
  refine ⟨⟨p.symm.trans q, qc.comp pc.homeoOfEquivCompactToT2.symm.continuous, pc.comp qc.homeoOfEquivCompactToT2.symm.continuous⟩, fun g => ?_⟩
  obtain ⟨x, rfl⟩ := p.surjective g
  change (p x, q (p.symm (p x))) ∈ R
  rw [p.symm_apply_apply]
  exact x.2
theorem bd_d_normal (X : Bd) : X.D.Normal := ⟨fun u m g => (mem_geometricGroup_iff_fixes_constants₂ _ _).2 fun z a => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (mem_geometricGroup_iff_fixes_constants₂ _ _).1 m (g⁻¹ z) ((isAlgebraic_int_ringHom_apply_iff (g⁻¹ : X.P).toRingEquiv.toRingHom z).2 a)]
  exact g.apply_symm_apply z⟩
theorem eq_one_of_centralizes_geometricGroup (z2 : Z2) (X : Bd) (t : X.HasOddPrimeBaseCondition) (c : X.P) (h : ∀ u : X.D, u.1 = c * u * c⁻¹) : c = 1 :=
  AlgEquiv.ext (z2 X c.toRingEquiv t ⟨∅, fun g _ f x => (DFunLike.congr_fun (eq_mul_inv_iff_mul_eq.1 (h ⟨g, (mem_geometricGroup_iff_fixes_constants₂ _ _).2 f⟩)) x).symm⟩)
theorem exists_ringEquiv_equivariant_geometricGroup (w0 : W0) (z2 : Z2) (wb : GrothendieckOverSubPadicTowers) (X Y : Bd) (z : X.D ≃ₜ* Y.D) (U : OpenSubgroup X.P) (V : OpenSubgroup Y.P) (a : X.HasOddPrimeBaseCondition) (b : Y.HasOddPrimeBaseCondition)
    (hU : ∀ g ∈ U, ∃ h, IntertwinesConjugation z g h) (hV : ∀ h ∈ V, ∃ g, IntertwinesConjugation z g h) : ∃ θ : X.T ≃+* Y.T, ∀ (u : X.D) x, θ (u.1 x) = (z u).1 (θ x) := by
  have n := bd_d_normal X
  have := (w0 Y).1
  let R : Subgroup (X.P × Y.P) :=
    { carrier := {x | IntertwinesConjugation z x.1 x.2}
      one_mem' := fun u v e => by
        obtain rfl : v = u := Subtype.ext (by simpa using e)
        simp
      mul_mem' := fun {x y} p q u v e => by
        rw [p ⟨_, n.1 _ u.2 y.1⟩ v (by rw [e, Prod.fst_mul]; group), q u ⟨_, n.1 _ u.2 y.1⟩ rfl, Prod.snd_mul]; group
      inv_mem' := fun {x} p u v e => by
        rw [p v u (by rw [e, Prod.fst_inv]; group), Prod.snd_inv]; group }
  have c : IsClosed (R : Set (X.P × Y.P)) := by
    have : (R : Set (X.P × Y.P)) = ⋂ u : X.D, {x | (z ⟨_, n.1 _ u.2 x.1⟩).1 = x.2 * z u * x.2⁻¹} :=
      Set.ext fun x => ⟨fun p => Set.mem_iInter.2 fun u => p u _ rfl, fun p u v e => (congrArg (fun w => (z w).1) (Subtype.ext e)).trans (Set.mem_iInter.1 p u)⟩
    rw [this]
    exact isClosed_iInter fun u => isClosed_eq (continuous_subtype_val.comp (z.continuous.comp (Continuous.subtype_mk (by fun_prop) _))) (by fun_prop)
  have k : ∀ x ∈ R, x.1 = 1 ↔ x.2 = 1 := fun x p => ⟨fun o => eq_one_of_centralizes_geometricGroup z2 Y b _ (z.surjective.forall.2 fun u => p u u (by simp [o])),
    fun o => eq_one_of_centralizes_geometricGroup z2 X a _ fun u => congrArg Subtype.val (z.injective (a₂ := ⟨_, n.1 _ u.2 x.1⟩) (Subtype.ext (by rw [p u ⟨_, n.1 _ u.2 x.1⟩ rfl, o]; simp)))⟩
  have gr : ∀ u : X.D, (u.1, (z u).1) ∈ R := fun w u v e => by
    obtain rfl : v = w * u * w⁻¹ := Subtype.ext e
    simp
  obtain ⟨X1, e, ι, i0, i1, i2, i3⟩ := exists_curve_of_openSubgroup w0 X (R.map (.fst _ _)) (Subgroup.isOpen_mono (fun g m => (hU g m).elim fun h p => ⟨(g, h), p, rfl⟩) U.isOpen)
    fun u m => ⟨_, gr ⟨u, m⟩, rfl⟩
  obtain ⟨Y1, e', κ, j0, j1, j2, j3⟩ := exists_curve_of_openSubgroup w0 Y (R.map (.snd _ _)) (Subgroup.isOpen_mono (fun h m => (hV h m).elim fun g p => ⟨(g, h), p, rfl⟩) V.isOpen)
    fun u m => ⟨_, gr (z.symm ⟨u, m⟩), by simp⟩
  have inj : ∀ (X Z : Bd) (e : Z.T ≃+* X.T) (ι : Z.P →* X.P), (∀ g x, ι g (e x) = e (g x)) → ∀ g, (ι g = 1 ↔ g = 1) ∧ (ι g ∈ X.D ↔ FixesAlgebraicNumbers g) := fun X Z e ι i g =>
    ⟨⟨fun o => AlgEquiv.ext fun x => e.injective (by rw [← i, o]; rfl), fun o => o ▸ map_one ι⟩, (mem_geometricGroup_iff_fixes_constants₂ _ _).trans (e.surjective.forall.trans (forall_congr' fun x =>
      imp_congr (isAlgebraic_int_ringHom_apply_iff e.toRingHom x) (by rw [i, e.injective.eq_iff])))⟩
  have := (w0 X1).1
  have := (w0 Y1).1
  obtain ⟨α, hα⟩ := exists_continuousMulEquiv_of_closed_graph (R.comap (ι.prodMap κ)) (c.preimage (i1.prodMap j1)) (fun g => by
      obtain ⟨x, p, q⟩ := i2.le ⟨g, rfl⟩
      obtain ⟨h, r⟩ := j2.ge ⟨x, p, rfl⟩
      exact ⟨h, show (ι g, κ h) ∈ R by rw [← q, r]; exact p⟩) (fun h => by
      obtain ⟨x, p, q⟩ := j2.le ⟨h, rfl⟩
      obtain ⟨g, r⟩ := i2.ge ⟨x, p, rfl⟩
      exact ⟨g, show (ι g, κ h) ∈ R by rw [← q, r]; exact p⟩)
    fun x p => (inj _ _ e ι i3 _).1.symm.trans ((k _ p).trans (inj _ _ e' κ j3 _).1)
  have s : ∀ g (u : X.D), ι g = u ↔ κ (α g) = z u := fun g u => mul_inv_eq_one.symm.trans ((k _ (R.mul_mem (hα g) (R.inv_mem (gr u)))).trans mul_inv_eq_one)
  obtain ⟨θ, hθ, -⟩ := wb X1 Y1 α (i0 a) (j0 b) fun g => by
    rw [← (inj _ _ e ι i3 _).2, ← (inj _ _ e' κ j3 _).2]
    exact ⟨fun m => (s g (z.symm ⟨_, m⟩)).2 (by simp) ▸ Subtype.property _, fun m => (s g ⟨_, m⟩).1 rfl ▸ Subtype.property _⟩
  refine ⟨(e.symm.trans θ).trans e', fun u => e.surjective.forall.2 fun x => ?_⟩
  obtain ⟨g, r⟩ := i2.ge ⟨_, gr u, rfl⟩
  replace r : ι g = u := r
  simp only [RingEquiv.trans_apply, ← (s g u).1 r, ← r, i3, j3, e.symm_apply_apply, hθ]
end ProPGrothendieck.Birational₂
