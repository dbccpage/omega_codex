import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CuspidalActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.ClosedCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω) (C : Set (ValuationSubring M))
def K6N (t : RingAut Ω) : Prop := (∀ x ∈ M, t x ∈ M) ∧ (∀ x, IsAlgebraic K x → IsAlgebraic K (t x)) ∧
  ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (t : Ω →+* Ω)).comap (algebraMap M Ω) ∈ C → V.comap (algebraMap M Ω) ∈ C
variable {M C}
theorem place_comap_ringAut {t : RingAut Ω} (a : ∀ x, IsAlgebraic K x → IsAlgebraic K (t x)) {V} (v : IsPlaceTrivialOnConstants K V) : IsPlaceTrivialOnConstants K (V.comap (t : Ω →+* Ω)) :=
  ⟨fun o => v.1 (eq_top_iff.2 fun z _ => by simpa using o.ge (ValuationSubring.mem_top (t.symm z))), fun z o => v.2 _ (a z o)⟩
theorem k6_gal (u : Ω ≃ₐ[M] Ω) : K6N M C u.toRingEquiv := ⟨fun x m => (u.commutes ⟨x, m⟩).symm ▸ m, fun _ => isAlgebraic_algEquiv_apply M u, fun V _ h => by
  convert h using 1
  ext a
  exact iff_of_eq (congrArg (· ∈ V) (u.commutes a).symm)⟩
theorem exists_conjugate_algEquiv [Algebra.IsAlgebraic M Ω] {t} (n : K6N M C t) (P) : (∀ u : Ω ≃ₐ[M] Ω, ∃ v : Ω ≃ₐ[M] Ω, ∀ x, t (v x) = u (t x)) ∧
    ∀ u : Ge M, ∃ v : Ge M, (∀ x, t (v.1 x) = u.1 (t x)) ∧ (u ∈ NuS M C P → v ∈ NuS M C P) := by
  classical
  let γ : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[M] Ω) := .mk' (fun u => .ofRingEquiv (f := (t.trans u.toRingEquiv).trans t.symm) fun x => t.symm_apply_eq.2 (u.commutes ⟨_, n.1 x x.2⟩))
    fun a b => AlgEquiv.ext fun x => congrArg (fun y => t.symm (a y)) (t.apply_symm_apply _).symm
  have e : ∀ u x, t (γ u x) = u (t x) := fun u x => t.apply_symm_apply _
  have c : Continuous γ := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image t, fun u h => hS _ fun x m => t.injective ((e u x).trans (h _ (Finset.mem_image_of_mem _ m)))⟩
  let ρ : Ge M →* Ge M := (γ.comp (Ge M).subtype).codRestrict _ fun u => (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => t.injective ((e u x).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (n.2.1 x a)))
  refine ⟨fun u => ⟨γ u, e u⟩, fun u => ⟨ρ u, e u, ?_⟩⟩
  rw [klE]
  refine klA ρ ((c.comp continuous_subtype_val).subtype_mk _) ?_
  rintro w ⟨V, a, b, d⟩
  refine ⟨_, place_comap_ringAut n.2.1 a, fun h => b (n.2.2 V a h), fun x m => ?_⟩
  have := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (d _ m)
  have r : t ((ρ w).1 x - x) = w.1 (t x) - t x := by rw [map_sub]; exact congrArg (· - _) (e w x)
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_eq_zero_iff _ t.injective, r]
  refine this.imp_right fun h o => h ?_
  change t _ ∈ V at o
  rwa [map_inv₀, r] at o
variable [CharZero K] [IsAlgClosed Ω]
theorem exists_finset_detecting_cusps (v : Cv M C) : ∃ D : Finset Ω, ∀ V V', IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K V' → (∀ z ∈ D, z ∈ V → z ∈ V') → V'.comap (algebraMap M Ω) ∈ C → V.comap (algebraMap M Ω) ∈ C := by
  classical
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨⟨n, _, _, _, -⟩, -, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison 2 K Ω M C v
  have := v.2.2.2.1
  choose f _ _ hf using fun V : Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) => SurfaceActionLimitTower.C.exists_single_pole_of_order V _ (Nat.lt_succ_self _)
  refine ⟨S.image fun P => (f P).1, fun V V' a b d h => ?_⟩
  obtain ⟨O, o⟩ := rep_dn (L := M) (CurvesBelowTowersStatements.GeometricFunctionField M).val (fun a => ⟨CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a, rfl⟩) a
  obtain ⟨O', o'⟩ := rep_dn (L := M) (CurvesBelowTowersStatements.GeometricFunctionField M).val (fun a => ⟨CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a, rfl⟩) b
  have m : O' ∈ S := (hS O').2 (by
    convert h using 1
    ext a
    exact (o' (CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a)).symm)
  obtain rfl := (hf O' O).1 fun w => (hf O' O').2 rfl ((o' _).1 (d _ (Finset.mem_image_of_mem _ m) ((o _).2 w)))
  convert h using 1
  ext a
  exact (o (CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a)).trans (o' (CurvesBelowTowersStatements.geometricFunctionFieldInclusion M a)).symm
theorem exists_ringAut_extending_constants {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k] (θ : k →ₐ[K] Ω) (v : Cv M C) : ∃ S : Finset k, ∀ s : k ≃+* k, (∀ z ∈ S, s z = z) →
    (∀ z, s z ∈ Set.range (algebraMap K k) ↔ z ∈ Set.range (algebraMap K k)) → ∃ t : RingAut Ω, (∀ z, t (θ z) = θ (s z)) ∧ K6N M C t ∧ K6N M C t.symm := by
  classical
  obtain ⟨D, hD⟩ := exists_finset_detecting_cusps v
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨⟨G, rfl⟩, -, -, _, -⟩ := v
  let _ := θ.toRingHom.toAlgebra
  have al : Algebra.IsAlgebraic (adjoin k (G : Set Ω)) Ω := isAlgebraic_of_mem_algebraicClosure (adjoin K (G : Set Ω)) fun x => (algebraicClosure (adjoin k (G : Set Ω)) Ω).algebraMap_mem ⟨x, 
    (adjoin_le_iff (F := K) (T := (adjoin k (G : Set Ω)).toSubfield.toIntermediateField fun c : K => θ.commutes c ▸ (adjoin k (G : Set Ω)).algebraMap_mem (algebraMap K k c))).2 (subset_adjoin k _) x.2⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (G : Set Ω)) Ω := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨b, ts, tb⟩ := exists_isTranscendenceBasis_subset (R := k) (G : Set Ω)
  have := (G.finite_toSet.subset ts).fintype
  have tb' := tb.comp_equiv (Fintype.equivFin b).symm
  have := tb'.isAlgebraic_field
  obtain ⟨S, h⟩ := OpenSubgroupCriterionThirdCase.exists_extension_of_constants_fixing_finset tb'.1 (G ∪ D)
  refine ⟨S, fun s a r => ?_⟩
  obtain ⟨t, t1, t2⟩ := h s a
  replace t1 : ∀ z, t (θ z) = θ (s z) := t1
  replace t2 : ∀ z ∈ G ∪ D, t z = z := fun z m => t2 z (.inr m)
  have kp : ∀ (t : RingAut Ω) (s : k → k), (∀ z, t (θ z) = θ (s z)) → (∀ z ∈ G ∪ D, t z = z) → (∀ c, s (algebraMap K k c) ∈ Set.range (algebraMap K k)) → K6N _ C t := fun t s a b r =>
    have w : ∀ x, IsAlgebraic K x → IsAlgebraic K (t x) := fun x o => by
      have := a (ι.symm ⟨x, mem_algebraicClosure_iff.2 o⟩)
      rw [← hι, ι.apply_symm_apply] at this
      exact this ▸ (Algebra.IsAlgebraic.isAlgebraic _).algHom θ
    ⟨(adjoin_le_iff (T := ((adjoin K (G : Set Ω)).toSubfield.comap (t : Ω →+* Ω)).toIntermediateField fun c => by
      obtain ⟨d, e⟩ := r c
      show t _ ∈ adjoin K (G : Set Ω)
      rw [← θ.commutes, a, ← e, θ.commutes]
      exact IntermediateField.algebraMap_mem _ _)).2 fun y m => show t y ∈ adjoin K (G : Set Ω) from (b y (Finset.mem_union_left _ m)).symm ▸ subset_adjoin _ _ m, w,
      fun V o => hD V _ o (place_comap_ringAut w o) fun z m y => show t z ∈ V from (b z (Finset.mem_union_right _ m)).symm ▸ y⟩
  exact ⟨t, t1, kp t s t1 t2 fun c => (r _).2 ⟨c, rfl⟩, kp t.symm s.symm (fun z => t.symm_apply_eq.2 (by simp [t1])) (fun z m => t.symm_apply_eq.2 (t2 z m).symm)
    fun c => (r _).1 ⟨c, (s.apply_symm_apply _).symm⟩⟩
end
variable {p : ℕ} [Fact p.Prime] {Q k : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Field k] [CharZero k] [IsAlgClosed k]
theorem continuous_and_preserves_marks {T : BranchedGaloisCover k Q} {s : k ≃+* k} {τ c} (o : T.LiesOverWithActionFixing s τ c ∅) : Continuous c ∧ ∀ x, c x ∈ ⋃₀ PlaceStabilizers k T.af ↔ x ∈ ⋃₀ PlaceStabilizers k T.af := by
  refine ⟨continuous_of_isLocallyConstant_action T.inj T.lin.2 c fun z => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := τ.surjective z
    simp only [← o.2.1]
    exact (isLocallyConstant_orbit_map₂ T.lin.2 z).comp τ
  conv_rhs => rw [← sb_transport_eq s τ o.1 (af' := T.af.comp c.toMonoidHom) o.2.1]
  exact ⟨fun ⟨_, ⟨O, e⟩, m⟩ => ⟨_, ⟨O, rfl⟩, e.le m⟩, fun ⟨_, ⟨O, e⟩, m⟩ => ⟨_, ⟨O, rfl⟩, e.le m⟩⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem exists_action_on_tower_of_preserved_level {T : BranchedGaloisCover k Q} {s τ c J} (o : T.LiesOverWithActionFixing s τ c ∅) (l : ProPLevel p J) {T1 i} (q : Quo T l.O.toSubgroup l.q T1 i) (ko : ∀ x, c x ∈ l.O ↔ x ∈ l.O) {c1 : MulAut l.Y.Q} (n : l.In c c1) :
    ∃ τ1, T1.LiesOverWithActionFixing s τ1 c1 ∅ := by
  obtain ⟨τ1, e⟩ := th_res τ i.toRingHom fun z => (q.2 _).trans (.trans ⟨fun h v m => τ.injective (by
      rw [o.2.1]
      exact h ⟨_, (ko _).2 v.2⟩ ((n v _ rfl).trans (by rw [show l.q v = 1 from m, map_one]))), fun h v m => by
      obtain ⟨y, w⟩ := c.surjective v
      rw [← w, ← o.2.1]
      exact congrArg τ (h ⟨y, (ko _).1 (w ▸ v.2)⟩ (c1.injective ((n _ v w.symm).symm.trans (m.trans (map_one _).symm))))⟩ (q.2 _).symm)
  replace e : ∀ z, i (τ1 z) = τ (i z) := e
  refine ⟨τ1, fun a => i.injective ?_, l.sur.forall.2 fun u z => i.injective ?_, by simp⟩
  · show i _ = i _
    rw [e, i.commutes, i.commutes, o.1]
  · show i _ = i _
    rw [← n u ⟨_, (ko _).2 u.2⟩ rfl, e, q.1, q.1, e, o.2.1]
theorem exists_tower_of_curve {F E : Type} [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} {κ : E →* MulAut Q} {P 𝓘}
    (hp : p ≠ 2) (hP : p ∈ P) (η : Nonempty (k →+* Qb p)) (ij : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (gm : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π) :
    ∃ T : BranchedGaloisCover k Q, TowerLevels₃.TowerHasGroupType p P T ∧ 𝓘 = PlaceStabilizers k T.af ∧ (∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) ∧ ∃ S : Finset k, ∀ s : k ≃+* k, (∀ z ∈ S, s z = z) →
      (∀ z, s z ∈ Set.range (algebraMap F k) ↔ z ∈ Set.range (algebraMap F k)) → ∃ τ c, T.LiesOverWithActionFixing s τ c ∅ ∧ ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ ∀ y, c (κ e y) = κ e' (c y) := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, i, m, -, i2, i3, i4⟩ := gm
  have : CharZero F := (algebraMap F k).charZero
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosure.isAlgClosed F
  have := m.1.2.2.2.1
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨-, ⟨T0, e, r⟩, -⟩ := ProSigmaSurfaceGroups.res_main F Ω M C m.1 P Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, sb⟩ := (curveTower_F0 p P F Ω Q M C h hp hP ⟨η.some.comp ι.symm.toRingEquiv.toRingHom⟩ m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T0 e r).1 𝓘 m
  obtain ⟨T, J, hc, he⟩ := exists_branchedGaloisCover_transport_constants ι.symm.toRingEquiv T0
  obtain ⟨ε, hε⟩ : ∃ ε : T.KK →+* Ω, ∀ z, ε (J z) = e z := ⟨e.toRingHom.comp J.symm.toRingHom, fun z => congrArg e (J.symm_apply_apply z)⟩
  have t1 : ∀ x, x ∈ Set.range ε ↔ ∀ u ∈ NuS M C P, u.1 x = x := fun x => by
    rw [← m.2.2.2.1, ← r.1]
    simp only [Set.mem_range, J.surjective.exists, hε]
  have t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => by
    rw [← hι, ← ι.symm_apply_apply c, ι.apply_symm_apply]
    exact (congrArg ε (hc _).symm).trans ((hε _).trans (e.commutes _))
  have t3 : ∀ u z, ε (T.af (h u) z) = u.1 (ε z) := fun u => J.surjective.forall.2 fun z => by rw [← he, hε, hε, r.2]
  have fw : ∀ t, K6N M C t → ∀ x, ((∀ u ∈ NuS M C P, u.1 x = x) → ∀ u ∈ NuS M C P, u.1 (t x) = t x) ∧ ((∀ u : Ge M, u.1 x = x) → ∀ u : Ge M, u.1 (t x) = t x) := fun t n x =>
    ⟨fun a u b => let ⟨v, c, d⟩ := (exists_conjugate_algEquiv n P).2 u; by rw [← c, a v (d b)], fun a u => let ⟨v, c, _⟩ := (exists_conjugate_algEquiv n P).2 u; by rw [← c, a v]⟩
  have ov : ∀ (t : RingAut Ω) (s : k → k), (∀ z, t (θ z) = θ (s z)) → K6N M C t → K6N M C t.symm →
      ∃ τ c, T.LiesOverWithActionFixing s τ c ∅ ∧ ∀ u v : Ge M, (∀ x, t (v.1 x) = u.1 (t x)) → c (h v) = h u := fun t s a n n' => by
    obtain ⟨τ, hτ⟩ := th_res t ε fun z => by
      rw [t1, t1]
      exact ⟨fun o => by simpa using (fw _ n' _).1 o, (fw _ n _).1⟩
    obtain ⟨c, o⟩ := exists_mulAut_of_preserves_fixedField T.inj T.lin.2 τ fun z => by
      simp only [m.2.2.1.forall, ← ε.injective.eq_iff, t3, hτ]
      exact ⟨fun o => by simpa using (fw _ n' _).2 o, (fw _ n _).2⟩
    refine ⟨τ, c, ⟨fun z => ε.injective (by rw [hτ, t2, t2, a]), o, by simp⟩, fun u v b => T.inj (RingEquiv.ext (τ.surjective.forall.2 fun z => ε.injective ?_))⟩
    rw [← o, hτ, t3, t3, hτ, b]
  have hn := Ge_normal₃ M
  have kh : ∀ u v, κ (i u) (h v) = h ⟨u * v.1 * u⁻¹, hn.conj_mem _ v.2 u⟩ := fun u v => ij (by simp [hκ, i3])
  obtain ⟨S, hS⟩ := exists_ringAut_extending_constants θ m.1
  refine ⟨T, (ty_transport_iff _ J hc he).2 ty, sb.trans (sb_transport_eq _ J hc he).symm, i2.forall.2 fun u => ?_, S, fun s a b => ?_⟩
  · obtain ⟨τ, c, o, w⟩ := ov u.toRingEquiv _ (fun z => (i4 u z).symm) (k6_gal u) (k6_gal u.symm)
    obtain rfl : c = κ (i u) := MulEquiv.ext (m.2.2.1.forall.2 fun v => by rw [kh]; exact w _ _ fun x => by simp)
    exact ⟨τ, o⟩
  obtain ⟨t, w, n, n'⟩ := hS s a b
  obtain ⟨τ, c, o, q⟩ := ov t s w n n'
  refine ⟨τ, c, o, i2.forall.2 fun u => ?_⟩
  obtain ⟨u', z⟩ := (exists_conjugate_algEquiv n' P).1 u
  replace z : ∀ x, u' (t x) = t (u x) := fun x => t.symm_apply_eq.1 (by simp [z])
  refine ⟨i u', fun x => θ.injective ((i4 ..).trans (by rw [← w, z, ← i4, w]; rfl)), m.2.2.1.forall.2 fun v => ?_⟩
  obtain ⟨v', y, -⟩ := (exists_conjugate_algEquiv n' P).2 v
  replace y : ∀ x, t (v.1 x) = v'.1 (t x) := fun x => (t.symm_apply_eq.1 (by simp [y])).symm
  rw [q v' v y, kh, kh]
  refine q _ _ (u.surjective.forall.2 fun x => ?_)
  simp [← z, y]
end ProPGrothendieck.IR
