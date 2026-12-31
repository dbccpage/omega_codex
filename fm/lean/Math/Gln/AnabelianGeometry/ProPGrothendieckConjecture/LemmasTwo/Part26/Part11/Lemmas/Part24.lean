import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.PadicCurveExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.FundamentalGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ProfiniteLimits

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {g n : ℕ} {a b : Fin g → G} {x : Fin n → G} {a' b' : Fin g → G'} {x' : Fin n → G'}
theorem exists_continuous_hom_map_generators [IsTopologicalGroup G] [Pf G'] (h : PreAll a b x) (h' : PreAll a' b' x') : ∃ F : G →* G', Continuous F ∧ (∀ i, F (a i) = a' i) ∧ (∀ i, F (b i) = b' i) ∧ ∀ c, F (x c) = x' c := by
  have fin : ∀ N : OpenNormalSubgroup G', Finite (G' ⧸ N.toSubgroup) := fun N => N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have ex : ∀ N : OpenNormalSubgroup G', ∃ t : G →* G' ⧸ N.toSubgroup, IsLocallyConstant t ∧ (∀ i, t (a i) = QuotientGroup.mk' N.toSubgroup (a' i)) ∧ (∀ i, t (b i) = QuotientGroup.mk' N.toSubgroup (b' i)) ∧
      ∀ c, t (x c) = QuotientGroup.mk' N.toSubgroup (x' c) := fun N => by
    have := fin N
    exact (h.2 _ _ _ _ ((CurveSurfaceGroup.as_rel_map (QuotientGroup.mk' N.toSubgroup) a' b' x').symm.trans (by rw [h'.1, map_one]))).exists
  choose t t0 ta tb tx using ex
  obtain ⟨F, cF, hF⟩ := MarkedLine.exists_continuous_lift_of_compatible_quotients (fun N => t N) t0 fun N N' le s y e => by
    have := fin N'
    have q : (QuotientGroup.map N.toSubgroup N'.toSubgroup (MonoidHom.id G') le).comp (t N) = t N' :=
      k_ext h ((t0 N).comp _) (t0 N') (funext fun i => by
        show QuotientGroup.map _ _ _ le (t N (a i)) = t N' (a i)
        rw [ta, ta]
        rfl) (funext fun i => by
        show QuotientGroup.map _ _ _ le (t N (b i)) = t N' (b i)
        rw [tb, tb]
        rfl) (funext fun i => by
        show QuotientGroup.map _ _ _ le (t N (x i)) = t N' (x i)
        rw [tx, tx]
        rfl)
    rw [← q, MonoidHom.comp_apply, ← e]
    rfl
  have ml : ∀ s s', F (s * s') = F s * F s' := fun s s' => MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => by rw [hF, QuotientGroup.mk_mul, hF, hF, map_mul]
  exact ⟨MonoidHom.mk' F ml, cF, fun i => MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => (hF N _).trans (ta N i), fun i => MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => (hF N _).trans (tb N i), fun i => MarkedLine.eq_of_forall_openNormalSubgroup_mk_eq fun N => (hF N _).trans (tx N i)⟩
theorem exists_continuous_mulEquiv_of_presentation [Pf G] [Pf G'] (h : PreAll a b x) (h' : PreAll a' b' x') : ∃ φ : G ≃* G', Continuous φ ∧ ∀ c, φ (x c) = x' c := by
  obtain ⟨F, cF, Fa, Fb, Fx⟩ := exists_continuous_hom_map_generators h h'
  obtain ⟨F', cF', Fa', Fb', Fx'⟩ := exists_continuous_hom_map_generators h' h
  have l : ∀ y, F' (F y) = y := k_gen h ((F'.comp F).eqLocus (MonoidHom.id G)) (isClosed_eq (cF'.comp cF) continuous_id) (fun i => by
    show F' (F (a i)) = a i
    rw [Fa, Fa']) (fun i => by
    show F' (F (b i)) = b i
    rw [Fb, Fb']) fun i => by
    show F' (F (x i)) = x i
    rw [Fx, Fx']
  have r : ∀ y, F (F' y) = y := k_gen h' ((F.comp F').eqLocus (MonoidHom.id G')) (isClosed_eq (cF.comp cF') continuous_id) (fun i => by
    show F (F' (a' i)) = a' i
    rw [Fa', Fa]) (fun i => by
    show F (F' (b' i)) = b' i
    rw [Fb', Fb]) fun i => by
    show F (F' (x' i)) = x' i
    rw [Fx', Fx]
  exact ⟨{ F with invFun := F', left_inv := l, right_inv := r }, cF, Fx⟩
end
theorem surface_group_is_curve_group : SecondHyperbolicReductionStatement := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π l2 xt ke g n a b x h3 h
  obtain ⟨k, E', _, _, _, _, _, _, π', α, β, x', fd, cπ, sπ, h', -, -, cm⟩ := MarkedSurfaceGroups.exists_padic_curve_of_type l l2 h3
  have : CompactSpace π'.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage cπ))
  have : Pf π'.ker := {}
  obtain ⟨φ, cφ, hx⟩ := exists_continuous_mulEquiv_of_presentation h' h
  have tc := SurfaceGroupOuterActions.K.puncturedFundamentalGroup_TC_holds l Set.univ π'.ker P k (Qb l) k (Qb l) φ (RingEquiv.refl _) (RingEquiv.refl _) (MarkedSurfaceGroups.MarkInertiaGroups x') _ (fun _ _ => False) cφ (fun _ => rfl) (fun _ _ _ _ f => f.elim) cm
  have cy : ∀ y, φ '' (Cyc y : Set π'.ker) = Cyc (φ y) := fun y =>
    congrArg (fun H : Subgroup P => (H : Set P)) (map_procyclic_closure (t := φ.toMonoidHom) cφ y)
  have e : (φ '' ·) '' MarkedSurfaceGroups.MarkInertiaGroups x' = MarkedSurfaceGroups.MarkInertiaGroups x := by
    ext S
    constructor
    · rintro ⟨T, rfl | ⟨c, q, rfl⟩, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨c, φ q, by
          show φ '' _ = _
          rw [cy, map_mul, map_mul, map_inv, hx]⟩
    · rintro (rfl | ⟨c, q, rfl⟩)
      · exact ⟨{1}, Or.inl rfl, by simp⟩
      · exact ⟨_, Or.inr ⟨c, φ.symm q, rfl⟩, by
          show φ '' _ = _
          rw [cy, map_mul, map_mul, map_inv, hx, φ.apply_symm_apply]⟩
  rw [e] at tc
  exact ⟨k, Qb l, inferInstance, inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩, ⟨RingHom.id _⟩, tc⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
