import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.ReferenceCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem Gm_of_fixed_field {k F E : Type} [Field k] [CharZero k] [IsAlgClosed k] (hp : p ≠ 2) (hι : Nonempty (k →+* Qb p)) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* (k ≃ₐ[F] k)) (hjc : Continuous j) (hj : Function.Injective j) (hk : π.ker = j.range) (hπ : Function.Surjective π)
    (P : Set ℕ) (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK) (hT : TowerLevels₃.TowerHasGroupType p P T) (hΦ : ∀ e c, Φ e (algebraMap k _ c) = algebraMap k _ (π e c)) (hO : ∀ z, IsOpen {e | Φ e z = z})
    (hΦj : Φ.comp j = T.af) : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P (PlaceStabilizers k T.af) j π := by
  replace hΦj : ∀ q, Φ (j q) = T.af q := fun q => DFunLike.congr_fun hΦj q
  have hi : Function.Injective Φ := (injective_iff_map_eq_one Φ).2 fun e he => by
    have h1 : e ∈ π.ker := AlgEquiv.ext fun c => (algebraMap k T.KK).injective (by rw [← hΦ e, he]; rfl)
    obtain ⟨q, rfl⟩ := hk ▸ h1
    rw [hΦj, ← map_one T.af] at he
    rw [T.inj he, map_one]
  obtain ⟨Ω, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω), IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω :=
    ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k T.KK).injective
  have : CharZero F := (algebraMap F k).charZero
  obtain ⟨_, θ, hθ⟩ : ∃ (_ : Algebra F Ω) (θ : k →ₐ[F] Ω), ∀ c, θ c = algebraMap T.KK Ω (algebraMap k _ c) := by
    let _ : Algebra F Ω := (((algebraMap T.KK Ω).comp (algebraMap k _)).comp (algebraMap F k)).toAlgebra
    exact ⟨inferInstance, ⟨(algebraMap T.KK Ω).comp (algebraMap k _), fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F Ω, ∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z :=
    ⟨{ carrier := {y | ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z}
       mul_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x * y, by rw [map_mul, hx, hy], fun e => by rw [map_mul, hx', hy']⟩
       add_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, by rw [map_add, hx, hy], fun e => by rw [map_add, hx', hy']⟩
       algebraMap_mem' := fun c => ⟨_, (hθ _).symm.trans (θ.commutes c), fun e => by rw [hΦ e, AlgEquiv.commutes]⟩
       inv_mem' := fun _ ⟨x, hx, hx'⟩ => ⟨x⁻¹, by rw [map_inv₀, hx], fun e => by rw [map_inv₀, hx']⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨c1, c2, c3⟩ := fixedField_fg_trdeg_one hπ T Φ hΦ hΦj hO (algebraMap T.KK Ω) M (fun c => (hθ _).symm.trans (θ.commutes c)) hM
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) (algebraMap T.KK Ω) fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  let _ := u.toAlgebra
  have : IsScalarTower M T.KK Ω := IsScalarTower.of_algebraMap_eq fun m => (hu m).symm
  obtain ⟨c4, i, hic, his, hie, hif⟩ := fin_gal (M := M) (Ω := Ω) Φ hi hO
    (fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, (algebraMap T.KK Ω).injective (hu _)⟩) fun e m => by
      obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
      have : algebraMap M T.KK m = z := (algebraMap T.KK Ω).injective ((hu m).trans hz.symm)
      rw [this, hz']
  have hC : Cv M ∅ := ⟨c1, c2, c3, c4, Set.finite_empty⟩
  have hπi : ∀ s y, θ (π (i s) y) = s (θ y) := fun s y => by rw [hθ, hθ, ← hie, hΦ]
  obtain ⟨σ, hσ⟩ := fin_cl θ
  have hG : ∀ s, s ∈ Ge M ↔ i s ∈ j.range := fun s => by
    rw [← hk, mem_Ge_iff_fixes_algebraic]
    refine ⟨fun H => AlgEquiv.ext fun c => θ.injective ?_, fun H x hx => ?_⟩
    · exact (hπi s c).trans (H _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ))
    · obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
      obtain rfl : θ c = x := (hσ c).symm.trans (congrArg Subtype.val hc)
      rw [← hπi, MonoidHom.mem_ker.1 H]
      rfl
  obtain ⟨h, hh⟩ := fin_grp (i.comp (Ge M).subtype) j hj fun s => (hG s.1).1 s.2
  replace hh : ∀ s : Ge M, j (h s) = i s.1 := hh
  have hc : Continuous h := by
    rw [(hjc.isClosedEmbedding hj).isInducing.continuous_iff]
    exact (hic.comp continuous_subtype_val).congr fun s => (hh s).symm
  have hs : Function.Surjective h := fun q => by
    obtain ⟨s, e⟩ := his (j q)
    exact ⟨⟨s, (hG s).2 ⟨q, e.symm⟩⟩, hj ((hh _).trans e)⟩
  have hker : i.ker = h.ker.map (Ge M).subtype := by
    ext s
    refine ⟨fun H => ⟨⟨s, (hG s).2 ⟨1, (map_one j).trans H.symm⟩⟩, hj ((hh _).trans (H.trans (map_one j).symm)), rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact (hh t).symm.trans ((congrArg j ht).trans (map_one j))
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosed.of_ringEquiv k _ σ
  obtain ⟨T', J, hT', hSb, hJ, hJa⟩ := exists_tower_over_equiv_constants p P T hT σ
  let e : T'.KK →ₐ[algebraicClosure F Ω] Ω := ⟨(algebraMap T.KK Ω).comp J.toRingHom, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg (algebraMap T.KK Ω) (hJ c)).trans ((hθ c).symm.trans (hσ c).symm)⟩
  have he : ∀ z, e z = algebraMap T.KK Ω (J z) := fun _ => rfl
  have h2 : ∀ s z, e (T'.af (h s) z) = s.1 (e z) := fun s z => by rw [he, he, hJa, ← hΦj, hh, hie]
  have hR : Rep M h T' e := by
    refine ⟨fun x => ⟨?_, fun H => ?_⟩, h2⟩
    · rintro ⟨z, rfl⟩ s hs
      rw [← h2, MonoidHom.mem_ker.1 hs, map_one]
      rfl
    · obtain ⟨z, rfl⟩ := hif x fun s hs => by
        obtain ⟨t, ht, rfl⟩ := hker.le hs
        exact H t ht
      exact ⟨J.symm z, by rw [he, J.apply_symm_apply]⟩
  obtain ⟨C, hC', hN⟩ := exists_cv_nuS_le_ker p hC (mem_and_prime_dvd_index_mem_of_ty hT).2 hc hs hR
  obtain ⟨D, hD⟩ := (curveTower_F0 p P F Ω Q M C h hp (mem_and_prime_dvd_index_mem_of_ty hT).1 (hι.map (·.comp σ.symm.toRingHom)) hC' hc hs hN T' e hR).2 (hker ▸ i.normal_ker) hT'
  exact ⟨Ω, _, _, inferInstance, M, D, θ, h, i, hSb ▸ hD, hic, his, hh, hπi⟩
theorem Rf_of_Mc_reference_curve (hp : p ≠ 2) {P : Set ℕ} (hm : p ∈ P) {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (sp : IsSubPadic p F) {M : IntermediateField F Ω} {C} {h : Ge M →* Q} {𝓘}
    (m : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p P 𝓘 M C h) : IsHyperbolicCurveGroup p P 𝓘 := by
  have : CharZero F := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := sp
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  let k := algebraicClosure F Ω
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  obtain ⟨ι⟩ := (curvesBelowTowers_first_conjunction.2.2.1 p k F sp).1
  obtain ⟨-, ⟨T, t, R⟩, -⟩ := ProSigmaSurfaceGroups.res_main _ Ω M C m.1 P Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, rfl⟩ := (curveTower_F0 p P _ Ω Q M C h hp hm ⟨ι⟩ m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T t R).1 𝓘 m
  obtain ⟨U, J, ex⟩ := bcx_holds k (Qb p) Q ι T
  obtain ⟨ty', sb⟩ := AbsoluteGenusZero.type_and_stabilizers_constant_extension hp ⟨.id _⟩ T U ty ι J ex.cst ex.eqv (ex.gen ▸ le_top)
  obtain ⟨Ω₀, _, _, _, M₀, D, -, h₀, -, mc, -⟩ := Gm_of_fixed_field (F := Qb p) hp ⟨.id _⟩ (.id Q) 1 continuous_id Function.injective_id (Subgroup.ext fun q => iff_of_true rfl ⟨q, rfl⟩)
    (fun σ => ⟨1, AlgEquiv.ext fun c => (σ.commutes c).symm⟩) P U U.af ty' U.lin.1 U.lin.2 rfl
  exact ⟨Ω₀, _, _, ‹_›, M₀, D, h₀, sb ▸ mc⟩
end ProPGrothendieck.IR
