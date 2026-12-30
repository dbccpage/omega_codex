import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ConstantsAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaPreservation.UnionOfInertiaGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem whole_group_level_continuous_character {g : ℕ} {a b : Fin g → Q} {u : Multiplicative ℤ_[p] →* Q} (p2 : p ≠ 2) (hP : ProP p Q) (f : SurfaceActionLimitTower.F1 p a b) (cu : Continuous u) (e : u (.ofAdd 1) = rel a b) {J : Set Q}
    (hJ : J = ⋃₀ insert {1} {H | ∃ q, H = Set.range fun t => q * u t * q⁻¹}) : rel a b ≠ 1 ∧ rel a b ∈ J ∧ ∃ (l : ProPLevel p J) (o : ∀ u, u ∈ l.O.toSubgroup)
    (m : l.Y.Q →* Multiplicative ℤ_[p]) (m' : Q →* Multiplicative ℤ_[p]), Continuous m' ∧ (∀ u, m' u = m (l.q ⟨u, o u⟩)) ∧ ∀ i, (m' (a i)).toAdd = 1 := by
  obtain ⟨ms, ur, -, -, R, _, _, _, _, _, _, q, cq, sq, kq, pr, sf, -⟩ := SurfaceGroupOuterActions.K.onePunctureCurves_CP_holds p Q g a b u p2 hP f cu e
  have xJ : rel a b ∈ J := hJ ▸ ⟨_, .inr ⟨1, rfl⟩, .ofAdd 1, by simp [e]⟩
  have qx : ∀ z ∈ J, q z = 1 := by
    rw [hJ]
    rintro z ⟨_, rfl | ⟨s, rfl⟩, o⟩
    · rw [show z = 1 from o, map_one]
    obtain ⟨t, rfl⟩ := o
    have q1 : q (rel a b) = 1 := kq.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl))
    have o : u t ∈ (Subgroup.zpowers (rel a b)).topologicalClosure := ur.le ⟨t, rfl⟩
    have : q (u t) = 1 := Subgroup.topologicalClosure_minimal (t := q.ker) _ (Subgroup.zpowers_le.2 q1) (isClosed_singleton.preimage cq) o
    simp [this]
  have cq' : Continuous (q.comp (⊤ : Subgroup Q).subtype) := cq.comp continuous_subtype_val
  have sq' : Function.Surjective (q.comp (⊤ : Subgroup Q).subtype) := fun y => let ⟨z, h⟩ := sq y; ⟨⟨z, trivial⟩, h⟩
  have k : (q.comp (⊤ : Subgroup Q).subtype).ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' J) := by
    refine le_antisymm (fun t h => Subgroup.mem_sInf.2 ?_) fun t h => by_contra fun n => ?_
    · rintro (N : Subgroup (⊤ : Subgroup Q)) ⟨_, n2, -, n4⟩
      exact Subgroup.topologicalClosure_minimal (t := N.comap ((MonoidHom.id Q).codRestrict (⊤ : Subgroup Q) Subgroup.mem_top)) _ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (n4 xJ)))
        ((N.isClosed_of_isOpen n2).preimage (continuous_id.subtype_mk Subgroup.mem_top)) (kq.le (show q t = 1 from h))
    obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q t)) (Ne.symm n)
    obtain ⟨e, he⟩ := pr V.toOpenSubgroup
    refine v (Subgroup.mem_sInf.1 h (V.toSubgroup.comap (q.comp (⊤ : Subgroup Q).subtype)) ⟨inferInstance, V.isOpen.preimage cq', fun r o d => ?_, fun z o => ?_⟩) rfl
    · rw [Subgroup.index_comap_of_surjective _ sq', he] at d
      exact (Nat.prime_dvd_prime_iff_eq o Fact.out).1 (o.dvd_of_dvd_pow d)
    · exact show q z.1 ∈ V.toSubgroup from qx _ o ▸ one_mem _
  obtain ⟨l, hl, e⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_surf p (surfaceSystem_top_of_isProPSurfaceGroup sf)) fun _ => 1
  let m : R →* Multiplicative ℤ_[p] := .mk' (fun z => .ofAdd (l z)) fun y z => congrArg _ (hl.2 y trivial z trivial)
  exact ⟨inv_ne_one.1 (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p p2 hP ms 0).1, xJ, ⟨⟨⊤, Subgroup.normal_top⟩, { Q := R, g := g, a := q ∘ a, b := q ∘ b, odd := p2, pro := pr, sf := sf }, _, cq', sq', k⟩,
    fun _ => trivial, m, m.comp q, (continuous_ofAdd.comp (continuousOn_univ.1 hl.1)).comp cq, fun _ => rfl, fun i => e (.inl i)⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem Rf_of_Cm_genus_two {κ : Type} [Field κ] [Algebra ℚ_[p] κ] [IsAlgClosure ℚ_[p] κ] (k : IntermediateField ℚ_[p] κ) {P} {𝓘 : Set (Set Q)} {R : (κ ≃ₐ[k] κ) → _} (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R) : IsHyperbolicCurveGroup p P 𝓘 := by
  have : IsAlgClosure k κ := ⟨IsAlgClosure.isAlgClosed ℚ_[p], .tower_top (K := ℚ_[p]) k⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let ι := (IsAlgClosure.equiv ℚ_[p] κ (PadicAlgCl p)).toRingEquiv
  obtain ⟨Ω₀, _, _, _, M, C, -, h, mc, -⟩ := NodalFibres.nodalFibres_cb_holds p P Q k κ (PadicAlgCl p) (PadicAlgCl p) _ (ι.toRingHom.comp (algebraMap k _)) ι _ (fun _ _ => False) (fun _ => rfl) (fun _ _ _ _ => False.elim) cm
  exact ⟨Ω₀, _, _, ‹_›, M, C, h, mc⟩
theorem punctured_genus_two_not_Op (ik : IK) (hp : p ≠ 2) {d : ℕ} (H : ForallHyperbolicCurveSetting p {p} ℚ_[p] fun t u s _ _ => t = d → u → ¬ s) : MarkedSurfaceGroups.ForallProfiniteExtension ℚ_[p] fun _ Q _ _ _ F _ _ _ _ _ _ j π =>
    ∀ (a b : Fin 2 → Q) (u : Multiplicative ℤ_[p] →* Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → SurfaceActionLimitTower.F1 p a b → Continuous u → u (.ofAdd 1) = rel a b →
      SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (insert {1} {H | ∃ q, H = Set.range fun t => q * u t * q⁻¹}) j π → Algebra.trdeg ℚ_[p] F = d → ¬ SurfaceActionLimitTower.HasOpenSymplecticImage p j π a b := by
  classical
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 c1 c2 c3 c4 c5 c6 a b v u s cv v1 G t ⟨N, ob⟩
  have : T2Space Q := .of_injective_continuous c2 c1
  have hP : ProP p Q := fun U o _ => u ⟨U, o⟩
  obtain ⟨m, mm⟩ := Ideal.exists_maximal (integralClosure R Ω)
  obtain ⟨k, -, cm⟩ := closedFibresAreCurves_holds p {p} ℚ_[p] hp rfl (Sp_padic₂ p) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ G m mm
  have rf := Rf_of_Cm_genus_two k cm
  obtain ⟨x1, x2, l, w, m, m', hm, e, e1⟩ := whole_group_level_continuous_character hp hP s cv v1 rfl
  refine H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ rf (no_keep G) t (fun i => x1 ?_)
    ((ik p {p} ℚ_[p] hp rfl (Sp_padic₂ p) Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 _ rf (no_keep G)).2 ⟨G, ?_⟩)
  · rwa [i, Set.sUnion_singleton] at x2
  refine ⟨l, ⟨l.O.isOpen, fun _ _ _ _ => w _⟩, fun S => by_contra fun n => ?_⟩
  push Not at n
  refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ => (m' (b 0)).toAdd + (p ^ N * r : ℕ)) (s := S.image fun c => (m (c (l.q ⟨b 0, w _⟩))).toAdd) (fun r r' h => ?_) (fun r => ?_) (Finset.finite_toSet _)
  · exact mul_left_cancel₀ (pow_ne_zero N (Fact.out : p.Prime).ne_zero) (Nat.cast_injective (add_left_cancel h))
  obtain ⟨z, k, z1, z2, h⟩ := ob a (fun i => a i ^ (p ^ N * r) * b i) (fun _ _ _ _ => Finset.sum_congr rfl fun i _ => by simp only [map_mul, map_pow, toAdd_mul, toAdd_pow]; ring)
    fun _ _ i => ⟨by simp, by simp [mul_assoc]⟩
  obtain ⟨c, cS, y, f⟩ := n z z1
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, cS, ?_⟩)
  have := (h m' hm 0).2
  rw [e, f ⟨b 0, w _⟩ ⟨k (b 0), w _⟩ (z2 _), map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
  simp [this, e1, add_comm]
end ProPGrothendieck.IR
