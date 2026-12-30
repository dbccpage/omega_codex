import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CommutingAutomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.LevelCompatibility.LevelKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω}
section
variable {Y : ClosedProPSurfaceGroup p} (k : ProPGrothendieck.Ge M →* Y.Q)
def CommutesModSubgroup (N : Subgroup Y.Q) (θ : X.Ω ≃ₐ[Qb p] X.Ω) : Prop := ∀ u : ProPGrothendieck.Ge M, ∃ w : ProPGrothendieck.Ge M, k w ∈ N ∧ ∀ x, u.1 (θ x) = θ (u.1 (w.1 x))
variable {k} [CharZero (algebraicClosure (Qb p) X.Ω)] [IsAlgClosed (algebraicClosure (Qb p) X.Ω)]
theorem exists_map_preserving_level (hs : Function.Surjective k) {T e} (R : Rep M k T e) {N : Subgroup Y.Q} {η : X.Ω ≃ₐ[Qb p] X.Ω} (H : CommutesModSubgroup k N η) :
    ∃ ψ : fx (algebraicClosure (Qb p) X.Ω) T.af N →ₐ[algebraicClosure (Qb p) X.Ω] fx (algebraicClosure (Qb p) X.Ω) T.af N,
      (∀ y, e (ψ y) = η (e y)) ∧ ∀ q (y z : fx (algebraicClosure (Qb p) X.Ω) T.af N), z.1 = T.af q y → (ψ z).1 = T.af q (ψ y) := by
  have hf := (inF.ga _ Y.Q T).1 N
  have ie : Function.Injective e := e.toRingHom.injective
  have a : ∀ (v : ProPGrothendieck.Ge M) (y : fx (algebraicClosure (Qb p) X.Ω) T.af N), v.1 (η (e y)) = η (e (T.af (k v) y)) := fun v y => by
    obtain ⟨w, w1, w2⟩ := H v
    rw [w2, ← R.2, (hf _).1 y.2 _ w1, R.2]
  obtain ⟨η', hη⟩ : ∃ η' : X.Ω →ₐ[algebraicClosure (Qb p) X.Ω] X.Ω, ∀ x, η' x = η x := ⟨⟨η.toRingEquiv.toRingHom, fun c => by
    obtain ⟨b, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (mem_algebraicClosure_iff.1 c.2)
    change η c.1 = c.1
    rw [← e]; exact η.commutes b⟩, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_forall_mem_range (e.comp (val _)) (η'.comp (e.comp (val (fx _ T.af N)))) fun y => by
    obtain ⟨z, hz⟩ := (R.1 (η (e y))).2 fun v m => by
      rw [a, MonoidHom.mem_ker.1 m, map_one]
      rfl
    refine ⟨⟨z, (hf _).2 fun d m => ie ?_⟩, hz.trans (hη _).symm⟩
    obtain ⟨v, rfl⟩ := hs d
    rw [R.2, hz, a, (hf _).1 y.2 _ m]
  replace hψ : ∀ y, e (ψ y) = η (e y) := fun y => (hψ y).trans (hη _)
  refine ⟨ψ, hψ, fun d y z h => ie ?_⟩
  obtain ⟨v, rfl⟩ := hs d
  rw [R.2, hψ, hψ, a, h]
end
theorem commutingAut_fixes_curve_of_deep_level {Y : ClosedProPSurfaceGroup p} {k : ProPGrothendieck.Ge M →* Y.Q} (G : IsCompleteCurveProPGroup p k) : ∃ N : OpenSubgroup Y.Q, ∀ θ θ', CommutesModSubgroup k N.toSubgroup θ → CommutesModSubgroup k N.toSubgroup θ' →
    (∀ u : ProPGrothendieck.Ge M, ∃ w : ProPGrothendieck.Ge M, (∀ x, u.1 (θ (θ' x)) = θ (θ' (w.1 x))) ∧ k w = k u) → ∀ z ∈ M, θ z = z := by
  have := G.1.2.2.2.1
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  have hι : Nonempty (algebraicClosure (Qb p) X.Ω →+* Qb p) := ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩
  have q1 := qt_of_gh (C := ∅) G
  obtain ⟨T, e, R⟩ := (rep_holds_curveGroupHom p _ _ M ∅ G.1 _ k q1).1
  have f := (genusOverAlgebraicClosure_holds p _ _ Y.Q M ∅ Y.g _ _ k Y.odd G.1 Y.sf q1 hι T e R).2 G.2.2.2
  obtain ⟨N', hN⟩ := C.allTowerLevelOne_holds p _ Y.Q (tp Y.a) (tp Y.b) ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩ hι T f ⊤
  obtain ⟨N, n, o, -, l⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M q1 N' N'.isOpen N'.one_mem
  refine ⟨⟨N, o⟩, fun θ θ' a b c z hz => ?_⟩
  obtain ⟨ψ, a1, a2⟩ := exists_map_preserving_level G.2.2.1 R a
  obtain ⟨ψ', b1, -⟩ := exists_map_preserving_level G.2.2.1 R b
  have ie : Function.Injective e := e.toRingHom.injective
  have sj : Function.Surjective ψ := fun y => ⟨ψ' y, Subtype.ext (ie (by
    rw [a1, b1]
    exact commuting_automorphism_fixes_tower G (θ'.trans θ) ⊤ isOpen_univ (fun u _ => c u) _ ((R.1 _).1 ⟨_, rfl⟩)))⟩
  obtain ⟨y, rfl⟩ := (R.1 z).2 fun u _ => u.1.commutes ⟨z, hz⟩
  have m : ∀ V, y ∈ fx (algebraicClosure (Qb p) X.Ω) T.af V := fun V => ((inF.ga _ Y.Q T).1 V y).2 fun d _ => ie (by
    obtain ⟨v, rfl⟩ := G.2.2.1 d
    rw [R.2]
    exact v.1.commutes ⟨_, hz⟩)
  have := hN ⟨⟨N, o⟩, n⟩ l (RingEquiv.ofBijective ψ ⟨ψ.toRingHom.injective, sj⟩) ⟨ψ.commutes, a2⟩ ⟨y, m _⟩ (m _)
  exact (a1 ⟨y, m _⟩).symm.trans (congrArg (fun x => e x.1) this)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
theorem mem_range_conj_of_near_one {C : Set (ValuationSubring M)} {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p C k) (l : LevelKernelData k) : ∃ O : OpenSubgroup Q, ∀ (n : MulAut Q) (θ θ' : X.Ω ≃ₐ[Qb p] X.Ω),
    (∀ u, u⁻¹ * n u ∈ O) → CarriesHomTo θ (n ∘ k) k → CarriesHomTo θ' (⇑n⁻¹ ∘ k) k → n ∈ MulAut.conj.range := by
  have := G.1.2.2.2.1
  obtain ⟨N, hN⟩ := commutingAut_fixes_curve_of_deep_level l.lv.2.1
  obtain ⟨O, -, o, -, hO⟩ := exists_open_normal_prime_pow_index_subset_of_quotient M (qt_of_gh G) _ (l.lv.2.2.1.isOpen_inter_preimage l.V.isOpen N.isOpen) ⟨l.V.one_mem, by
    rw [Set.mem_preimage, ← map_one k, ← (l.lv.2.2.2 1).2 1 fun _ => rfl, map_one]
    exact N.one_mem⟩
  have P : ∀ (n : MulAut Q) (θ : X.Ω ≃ₐ[Qb p] X.Ω), (∀ u, u⁻¹ * n u ∈ O) → CarriesHomTo θ (n ∘ k) k → CommutesModSubgroup l.k' N.toSubgroup θ := fun n θ h c u' => by
    obtain ⟨u, u1, -⟩ := levelKernelData_exists_restrict l u'
    obtain ⟨v, v1, v2⟩ := c u
    have m : k (u⁻¹ * v) ∈ O := by
      rw [map_mul, map_inv, v2]
      exact h _
    obtain ⟨w, w1, w2⟩ := levelKernelData_exists_lift l (hO m).1
    exact ⟨w, w2 ▸ (hO m).2, fun x => by rw [← u1, ← u1, w1, geometric_group_mul_apply, geometric_group_apply_inv_apply, v1]⟩
  refine ⟨⟨O, o⟩, fun n θ θ' h a b => ?_⟩
  obtain ⟨d, hd⟩ := exists_geometric_element_eq_ringEquiv (M := M) θ.toRingEquiv fun z m => hN θ θ' (P n θ h a) (P n⁻¹ θ' (fun u => by
    simpa using O.inv_mem (h (n⁻¹ u))) b) (fun u' => by
      obtain ⟨u, u1, u2, u3⟩ := levelKernelData_exists_restrict l u'
      obtain ⟨v, v1, v2⟩ := a u
      obtain ⟨w, w1, w2⟩ := b v
      have e : k w = k u := by simp [w2, v2]
      obtain ⟨w', e1, e2⟩ := levelKernelData_exists_lift l (e ▸ u2)
      exact ⟨w', fun x => by rw [← u1, v1, w1, e1], by rw [e2, u3, e]⟩) z (l.lv.1 m)
  replace hd : ∀ x, d.1 x = θ x := hd
  refine ⟨(k d)⁻¹, MulEquiv.ext (G.2.2.1.forall.2 fun u => ?_)⟩
  obtain ⟨v, v1, v2⟩ := a u
  have e : u * d = d * v := geometric_group_ext fun x => by rw [geometric_group_mul_apply, geometric_group_mul_apply, hd, hd, v1]
  rw [MulAut.conj_apply, inv_inv, mul_assoc, ← map_mul, e, map_mul, inv_mul_cancel_left, v2]
  rfl
theorem commuting_modulo_normal_of_lemmas (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (lf : LF) : AU' := by
  intro p _ X hp Q _ _ _ _ _ _ A tg ⟨_, _, _, _, na⟩ _ N hN
  have ga := (hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p X hp Q A tg).2.2.1
  obtain ⟨M, C, k, G, hJ, I⟩ := tg
  obtain ⟨_, _, -, h⟩ := lf p X hp M C Q k G ⟨_, _, na⟩
  obtain ⟨V, L, Y, k', q, -, lv, -⟩ := h ⊤
  obtain ⟨O', hO⟩ := mem_range_conj_of_near_one G ⟨V, L, Y, k', q, lv⟩
  obtain ⟨O, le, ch⟩ := (ga O').2.1
  have g : ∀ n ∈ N, ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ (n ∘ k) k := fun n m => by
    obtain ⟨θ, h⟩ := (hN n m).2 ⟨A.t, A.B, A.J, n ∘ A.π, A.mp.rc, A.mp.ft, A.mp.ne, fun s a s' b => (congrArg n (A.mp.mul s a s' b)).trans (map_mul n _ _),
      fun U => A.mp.con (U.comap n.toMonoidHom (hN n m).1), fun W v s a e => (congrArg n (A.mp.ur W v s a e)).trans (map_one n)⟩ ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨θ, fun u => ?_⟩
    have a : (algEquivMulEquivFixing X M u.1).1 ∈ A.J := hJ.ge (algEquivMulEquivFixing X M u.1).2
    obtain ⟨s, b, s1, s2⟩ := h _ a
    obtain ⟨u0, u1, u2⟩ := I _ a
    obtain ⟨v, v1, v2⟩ := I s b
    obtain rfl : u = u0 := geometric_group_ext u1
    exact ⟨v, fun z => (s1 z).trans (congrArg θ (v1 z)), v2.trans (s2.trans (congrArg n u2.symm))⟩
  have : Finite (Q ⧸ O.toSubgroup) := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have : Finite (N ⧸ MulAut.conj.range.subgroupOf N) := Finite.of_injective (fun c (b : Q ⧸ O.toSubgroup) => ((c.out.1 b.out : Q) : Q ⧸ O.toSubgroup)) fun c c' e => by
    rw [← c.out_eq', ← c'.out_eq']
    refine QuotientGroup.eq.2 ?_
    have m := (c.out⁻¹ * c'.out).2
    obtain ⟨θ, a⟩ := g _ m
    obtain ⟨θ', b⟩ := g _ (N.inv_mem m)
    refine hO _ θ θ' (fun u => le ?_) a b
    obtain ⟨o, ho⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup u
    have h1 := (ch _ (hN _ (c.out⁻¹).2).1 _).2 (QuotientGroup.eq.1 (congrFun e u))
    have h2 := (ch _ (hN _ m).1 _).2 o.2
    rw [ho] at h1
    have := O.toSubgroup.mul_mem (O.toSubgroup.mul_mem o.2 h1) (O.toSubgroup.inv_mem h2)
    simpa [mul_assoc] using this
  exact Subgroup.index_ne_zero_of_finite
end ProPGrothendieck.HyperbolicCurves
