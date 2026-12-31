import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.MarkedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.BranchPoints

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [T2Space Q] [IsTopologicalGroup Q]
theorem exists_Pre_and_Ins_of_lists {M : Type} [Field M] [Algebra k M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M] {S : Finset (Place k M)} {π : GaM M →* Q}
    (ι : k →+* Qb p) (hπ : Grp p S π) {n : ℕ} {V : Fin n → Place k M} (hL : CurveGroupType.Lists V S) :
    ∃ (a b : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → Q) (x : _), Pre p a b x ∧ CurveGroupType.GeneratesInertiaImages V π x := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  obtain ⟨α, β, x, -, hE, hI, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E _ V S ρ (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective) hL ⟨hc, hs, hk⟩
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπ.1 fun γ h => (hπ.2.2 γ).2 fun N h1 h2 _ h4 => (hk γ).1 h N h1 h2 h4
  refine ⟨q ∘ α, q ∘ β, q ∘ x, ⟨?_, fun P _ _ hP a b ξ hr => ?_⟩, fun c => (hI c).imp fun O h => ⟨h.1, inertia_image_iff_mem_cyc_map hq hqπ h.2⟩⟩
  · exact (as_rel_map q α β x).symm.trans (by rw [hE.1, map_one])
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := hE.2 P a b ξ hr
  obtain ⟨s, k1, k2, k3⟩ := finite_pGroup_hom_descends_of_kills_inertia hπ hc hs hqπ hP t h1 fun V O δ hV hδ => by rw [(hk δ).2 fun N _ _ h4 => h4 V O δ hV hδ, map_one]
  exact ⟨s, ⟨k1, fun i => (k2 _).trans (h2 i), fun i => (k2 _).trans (h3 i), fun i => (k2 _).trans (h4 i)⟩,
    fun s' ⟨l1, l2, l3, l4⟩ => k3 _ (hu _ ⟨l1.comp_continuous hq, l2, l3, l4⟩)⟩
theorem exists_conj_places_of_common_inertia [CompactSpace Q] [TotallyDisconnectedSpace Q] (hι : Nonempty (k →+* Qb p)) (pp : ProP p Q) (T : BranchedGaloisCover k Q) (ty : TowerLevels₃.TowerHasGroupType p {p} T) {O O' : Place k T.KK} {d : Q} (d1 : d ≠ 1)
    (h : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) (h' : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O' O') : ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O O' := by
  obtain ⟨_, _, _, -, u⟩ | ⟨r, ⟨hp, -, ⟨a, r2, fe⟩, -⟩, mx⟩ := ty
  · exact (d1 (u.2 O d h)).elim
  have fs : FreeSys p (⊤ : Subgroup Q) r fun i => ⟨a i, trivial⟩ := fun G _ _ o v => by
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := fe G (fun q a b => by
      obtain ⟨n, e⟩ := IsPGroup.iff_card.1 o
      exact (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (e ▸ b))) v
    refine ⟨t.comp (Subgroup.subtype _), ⟨t1.comp_continuous continuous_subtype_val, congrFun t2⟩, fun s ⟨s1, s2⟩ => ?_⟩
    rw [← t3 (s.comp ((MonoidHom.id Q).codRestrict ⊤ Subgroup.mem_top)) ⟨s1.comp_continuous (continuous_id.subtype_mk _), funext s2⟩]
    rfl
  obtain ⟨R⟩ := rep_ex T
  obtain ⟨S, -, G⟩ := FreeGroupTowers.exists_places_genus_bound_of_largestTower ⟨hp, pp, r2, _, fs⟩ hι mx R
  have le := ProSigmaFreeGroups.free_quotient_rank_le inferInstance hι ⟨_, R.iD, R.iS, rfl⟩ fs S R.π R.cont R.surj fun γ => (G.2.2 γ).2
  have hL : CurveGroupType.Lists (fun c => (S.equivFin.symm c).1) S := ⟨Subtype.val_injective.comp S.equivFin.symm.injective,
    fun V => ⟨fun o => ⟨S.equivFin ⟨V, o⟩, by simp⟩, fun ⟨c, o⟩ => o ▸ (S.equivFin.symm c).2⟩⟩
  obtain ⟨α, β, x, pre, hI⟩ := exists_Pre_and_Ins_of_lists hι.some G hL
  obtain ⟨T', ι, -, f1, f2, -, f4⟩ := exists_tower_isRamifiedOnlyAtMarks G
  choose A hA using hI
  obtain ⟨P, ⟨p1, p2⟩, -⟩ := f4 _ _ A x hL.2 hA
  have ij : Function.Injective R.ι := R.ι.injective
  choose i0 hi using fun z => (R.img (ι z)).2 ((f2 _).1 ⟨z, rfl⟩)
  let i : T'.KK →+* T.KK := ⟨⟨⟨i0, ij (by simp [hi])⟩, fun a b => ij (by simp [hi])⟩, ij (by simp [hi]), fun a b => ij (by simp [hi])⟩
  have is : Function.Surjective i := fun z => ((f2 _).2 ((R.img _).1 ⟨z, rfl⟩)).imp fun y e => ij ((hi y).trans e)
  have ie : ∀ f z, i (T'.af f z) = T.af f (i z) := R.surj.forall.2 fun γ z => ij ((hi _).trans ((f1 γ z).trans ((congrArg γ (hi z).symm).trans (R.eqv γ _).symm)))
  let c : Place k T.KK → Place k T'.KK := fun B => ⟨B.1.comap i, fun a => by
    have : i (algebraMap k _ a) = algebraMap k _ a := ij ((hi _).trans (by rw [ι.commutes, ← R.j.commutes, R.ovr, ← IsScalarTower.algebraMap_apply]))
    show i _ ∈ B.1
    rw [this]; exact B.2.1 a, fun e => B.2.2 (eq_top_iff.2 (is.forall.2 fun z _ => e.ge (ValuationSubring.mem_top z)))⟩
  have mv : ∀ f B B', ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f B B' ↔ ProfiniteSurfaceGroupLocal.MapsPlaceTo T'.af f (c B) (c B') := fun f B B' => is.forall.trans (forall_congr' fun z => by rw [← ie]; rfl)
  rw [mv] at h h'
  obtain ⟨a, f, e⟩ := p2 _ d d1 h
  obtain ⟨a', f', e'⟩ := p2 _ d d1 h'
  have := a.pos
  obtain rfl := ((CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p hp Q _ _ α β x pp ⟨this, by omega, pre⟩).2.2 a a' (f'⁻¹ * f) _ (fun o => d1 (by simpa [mul_eq_one_iff_eq_inv] using o))
    ((p1 a _).1 (ram_mul (ram_mul e h) (ram_inv e))) (by convert (p1 a' _).1 (ram_mul (ram_mul e' h') (ram_inv e')) using 1; group)).1
  exact ⟨_, (mv _ _ _).2 (ram_mul (ram_inv e) e')⟩
end ProPGrothendieck.MarkedSurfaceGroups
