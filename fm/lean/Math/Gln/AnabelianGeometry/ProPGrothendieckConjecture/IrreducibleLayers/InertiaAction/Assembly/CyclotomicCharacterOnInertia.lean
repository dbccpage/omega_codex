import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayerExamples
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.IR.J2
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase ProPGrothendieck.OpenSubgroupCriterionFirstCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem cyclotomicCharacter_not_isOfFinOrder_on_inertia (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hp : p ≠ 2) : MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q _ _ _ _ _ _ _ _ _ R _ π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
    ∀ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (m : Ideal (integralClosure R Ω)), m.IsMaximal → FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) →
      ∃ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧ (∀ y z : algebraicClosure K Ω, (z : Ω) = π e y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) ∧ ¬ IsOfFinOrder (cyclotomicCharacter Ω p (π e).toRingEquiv) := by
  rintro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu g a b hs hpro ι m hm fd
  classical
  have : CharZero K := (ι.comp (algebraMap K _)).charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := ι.charZero
  have : T2Space Q := T2Space.of_injective_continuous ij hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj ij hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨d, t, x, n1, n2, n3, n4, n5⟩ := MarkedSurfaceGroups.xi_no K (algebraicClosure K Ω) Ω A m hm
  let Φ : E →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => (π e).restrictScalars K) fun u v => by rw [map_mul]; rfl
  have hA : adjoin K (Set.range t ∪ A) = adjoin K (A : Set Ω) :=
    le_antisymm (adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 n2) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)
  let W : Ba Y E j κ :=
    { K := K, k := algebraicClosure K Ω, N := Ω, Φ := Φ, d := d, t := t, S := A, x := x, tb := n1
      fix := fun z => by
        rw [hA]
        refine ⟨fun h => ?_, fun h e => (π e).commutes ⟨z, h⟩⟩
        obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin K (A : Set Ω)) z).2 fun s => by
          obtain ⟨e, rfl⟩ := ho s
          exact h e)
        exact w.2
      opn := fun z => (isOpen_stabilizer_algEquiv _ z).preimage hπ
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => by
        show π (j q) z = z
        rw [MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]
        rfl
      un := fun n hn e h => by
        obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top n3 (π e) n hn h
        obtain ⟨e', h3, h4⟩ := hu n' h1 (π e) h2
        obtain ⟨q, hq⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by simp [h3])
        obtain rfl : e = j q * e' := by rw [hq, inv_mul_cancel_right]
        refine ⟨q, MulEquiv.ext fun u => ij ?_⟩
        rw [hκ, mul_assoc (j q), h4]
        simp [mul_assoc] }
  obtain ⟨Z, V, i, y, bc⟩ := BC_of_B0 pointLifting_B0 p Y E j κ W hj ij hκ ι fd
  have := charZero_ambient_field V
  obtain ⟨b1, b2, b3, b4⟩ := bc
  have iA : ∀ z : CoordinateIntegralClosure K t, i z ∈ CoordinateIntegralClosure (Qb p) V.t := fun z => map_mem_integralElements_of_mem_range i (fun a => ⟨_, b1 a⟩) (fun n => b2.ge ⟨_, ⟨n, rfl⟩, rfl⟩) z.2
  have ic : ∀ c : algebraicClosure K Ω, i c.1 = algebraMap _ _ (ι c) := fun c => by
    obtain ⟨q, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ ((mem_algebraicClosure_iff.1 c.2).ringHom_of_comp_eq (ι.comp (algebraMap K _)) i (RingHom.injective _) (RingHom.ext fun c => (b1 c).symm))
    obtain ⟨z, z1, z2⟩ := n5 c
    exact e.symm.trans (congrArg _ ((y.commutes q).symm.trans ((b3 z (algebraMap _ _ q) (e.trans (congrArg i z1.symm))).trans (congrArg ι z2))))
  obtain ⟨_, ⟨e, he, rfl⟩, ine, inf⟩ := exists_inertia_not_isOfFinOrder_cyclotomicChar hp ((decompositionGroupConj_holds p Y Z V y).1.2.2.1.mem_nhds (one_mem _))
  obtain ⟨c, a1, -⟩ := b4 e
  replace a1 : ∀ z : Ω, V.π e (i z) = i (π c z) := a1
  have c1 := CurvesBelowTowersStatements.chi_eq p i (π c).toRingEquiv (V.π e).toRingEquiv fun c => (a1 c).symm
  have c2 : cyclotomicCharacter V.Ω p (V.π e).toRingEquiv = padicCyclotomicChar (Z.pr e) :=
    CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) V.Ω) (Z.pr e).toRingEquiv _ fun c => (V.pr e c).symm
  refine ⟨c, fun u v h => ?_, fun u v h l => ?_, by rwa [← c1, c2]⟩
  · have k := (V.de y e).1 he ⟨_, iA ⟨u, (n3 _).2 u.2⟩⟩ ⟨_, iA ⟨v, (n3 _).2 v.2⟩⟩ ((congrArg i h).trans (a1 _).symm)
    replace k : ι (x ⟨v, (n3 _).2 v.2⟩) = Z.pr e (ι (x ⟨u, (n3 _).2 u.2⟩)) := (b3 _ _ rfl).symm.trans (k.trans (congrArg _ (b3 _ _ rfl)))
    rw [n4 u ⟨u, (n3 _).2 u.2⟩ rfl, n4 v ⟨v, (n3 _).2 v.2⟩ rfl, ← map_eq_zero_iff ι ι.injective, k, map_eq_zero_iff _ (Z.pr e).injective, map_eq_zero_iff ι ι.injective]
  · rw [show ι v = Z.pr e (ι u) from (algebraMap (Qb p) V.Ω).injective (by rw [← V.pr, ← ic, ← ic, a1, h])]
    exact (ProPGrothendieck.mem_padicInertiaSubgroup_iff _).1 ine _ l
theorem infiniteInertiaExample_holds : ProPGrothendieck.IR.J2.InfiniteInertiaExample := by
  intro q r d hq h2 hr hd H
  have : Fact q.Prime := ⟨hq⟩
  refine irreducibleFrattiniLayerExample_holds q r d h2 hr hd ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ hs hk hu a b hS hP hh ht
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[q] Ω).injective
  have : IsAlgClosed (algebraicClosure ℚ_[q] Ω) := IsAlgClosure.isAlgClosed ℚ_[q]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure R Ω)
  let ι : algebraicClosure ℚ_[q] Ω →ₐ[ℚ_[q]] PadicAlgCl q := IsAlgClosed.lift
  have fd : FiniteDimensional ℚ_[q] (adjoin ℚ_[q] (Set.range fun c : ℚ_[q] => ι.toRingHom (algebraMap _ _ c))) := by
    rw [adjoin_eq_bot_iff.2 (by rintro _ ⟨c, rfl⟩; exact ⟨c, (ι.commutes c).symm⟩)]
    infer_instance
  obtain ⟨e, e1, e2, e3⟩ := cyclotomicCharacter_not_isOfFinOrder_on_inertia q ℚ_[q] h2 Ω Q E F A R j π hF hR hj hi hπ hs hk hu r a b hS hP ι.toRingHom m hm fd
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  refine H q ℚ_[q] h2 Ω Q E F A R j π hF hR hj hi hπ hs hk hu r a b hS hP rfl rfl ht ⟨fun e u o ⟨c, c1, c2⟩ => ?_, ι.toRingHom, m, e, _, hm, fd, e1, e2, ⟨κ e, hκ e, hh e _ (hκ e)⟩, e3⟩
  obtain ⟨l, l', x, y, z⟩ := FinitelyGeneratedFields.et_ex_one hS
  have t := (c2 l l' x y).symm.trans (hh e c c1 l l' x y)
  rw [z, mul_one, mul_one, CurvesBelowTowersStatements.chi_eq q (algebraMap (algebraicClosure ℚ_[q] Ω) Ω) 1 (π e).toRingEquiv fun c => (o ⟨c.1, mem_algebraicClosure_iff.1 c.2⟩).symm, map_one] at t
  rw [show u = 1 from Units.ext t]
  exact .one
theorem infiniteInertiaExample_aux : ProPGrothendieck.IR.J2.InfiniteInertiaExample := infiniteInertiaExample_holds
end ProPGrothendieck.IR.J2
