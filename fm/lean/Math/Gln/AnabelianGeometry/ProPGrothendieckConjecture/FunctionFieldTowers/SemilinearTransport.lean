import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TwistSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

theorem not_genus_of_isAlgClosed (M : Type) [Field M] [Algebra k M] [IsAlgClosed M] (m : ℕ) : ¬ IsFunctionFieldOfGenus k M m := by
  rintro ⟨i, j, l, -⟩
  have hd : 0 < Module.finrank (RatFunc k) M := Module.finrank_pos
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc k) M RatFunc.X)
    (n := Module.finrank (RatFunc k) M + 1) (Nat.succ_pos _)
  have h := congrArg (Algebra.norm (RatFunc k)) hy
  rw [map_pow, Algebra.norm_algebraMap] at h
  have hp : ∀ (u : RatFunc k), u ≠ 0 → ∀ n : ℕ, (u ^ n).intDegree = n * u.intDegree := fun u hu n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hu) hu, ih]; push_cast; ring
  have h0 : Algebra.norm (RatFunc k) y ≠ 0 := fun h0 => by
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at h
    exact pow_ne_zero _ RatFunc.X_ne_zero h.symm
  have h1 := congrArg RatFunc.intDegree h
  rw [hp _ h0, hp _ RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one] at h1
  have h2 := Int.le_of_dvd (by exact_mod_cast hd) ⟨_, h1.symm⟩
  push_cast at h2
  omega

theorem exists_const_eq_map_of_isAlgClosed (hGN : GenusBasicProperties k) (M A : Type) [Field M] [Algebra k M] [Field A] [Algebra k A] [IsAlgClosed A] {n : ℕ}
    (h : IsFunctionFieldOfGenus k M n) (j : A →+* M) (hj : ∀ c, j (algebraMap k A c) = algebraMap k M c) (a : A) :
    ∃ c, algebraMap k M c = j a := by
  let j' : A →ₐ[k] M := ⟨j, hj⟩
  by_cases hb : j'.fieldRange = ⊥
  · have : j a ∈ (⊥ : IntermediateField k M) := hb ▸ ⟨a, rfl⟩
    exact mem_bot.1 this
  · obtain ⟨m, -, hm, -⟩ := (hGN M A n h).2 j' hb
    exact (not_genus_of_isAlgClosed k A m hm).elim

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
variable {k Q} in
theorem exists_ringEquiv_coe_eq_of_tower_lift (hGN : GenusBasicProperties k) (T : BranchedGaloisCover k Q) {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) : ∃ σ' : k ≃+* k, ⇑σ' = σ := by
  have inj := (algebraMap k T.KK).injective
  let s : k →+* k :=
    { toFun := σ
      map_one' := inj (by rw [← h.1]; simp)
      map_mul' := fun x y => inj (by rw [map_mul, ← h.1, ← h.1, ← h.1, map_mul, map_mul])
      map_zero' := inj (by rw [← h.1]; simp)
      map_add' := fun x y => inj (by rw [map_add, ← h.1, ← h.1, ← h.1, map_add, map_add]) }
  obtain ⟨n, hn⟩ := T.curveCondition
  have hm : ∀ c, (τ.symm.toRingHom.comp (algebraMap k T.KK)) c ∈ fx k T.af ⊤ := fun c => by
    refine (mem_fixedField_iff_of_linear_action k Q _ _ T.lin _ _).2 fun d _ => τ.injective ?_
    show τ (T.af d (τ.symm _)) = τ (τ.symm _)
    rw [h.2.1, τ.apply_symm_apply, T.lin.1]
  let j : k →+* fx k T.af ⊤ := (τ.symm.toRingHom.comp (algebraMap k T.KK)).codRestrict (fx k T.af ⊤) hm
  refine ⟨RingEquiv.ofBijective s ⟨s.injective, fun a => ?_⟩, rfl⟩
  obtain ⟨c, hc⟩ := @exists_const_eq_map_of_isAlgClosed k _ _ _ hGN (fx k T.af ⊤) k _ _ _ s.toAlgebra _ n hn j (fun c => Subtype.ext (by
    show τ.symm (algebraMap k T.KK (σ c)) = algebraMap k T.KK c
    rw [← h.1, τ.symm_apply_apply])) a
  refine ⟨c, inj ?_⟩
  have hc' : algebraMap k T.KK c = τ.symm (algebraMap k T.KK a) := congrArg Subtype.val hc
  show algebraMap k T.KK (σ c) = _
  rw [← h.1, hc', τ.apply_symm_apply]

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
variable {k Q} in
theorem exists_fullTower_transport_semilinear (hGN : GenusBasicProperties k) (T : BranchedGaloisCover k Q) {n : ℕ} (hT : T.IsFreeOnPlacesWithGenus n) (K : Type) [Field K] [Algebra k K] (bf : Q →* RingAut K)
    (σ : k ≃+* k) (κ : MulAut Q) (hκ : Continuous κ.symm) (e : T.KK ≃+* K)
    (he : ∀ c, e (algebraMap k _ c) = algebraMap k K (σ c)) (hb : ∀ d z, e (T.af d z) = bf (κ d) (e z)) :
    ProfiniteSurfaceGroupLocal.Lin k bf ∧ Function.Injective bf ∧ IsFunctionFieldOfGenus k (fx k bf ⊤) n ∧
      ∀ (O : Place k K) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo bf d O O → d = 1 := by
  have hb' : ∀ d z, bf d (e z) = e (T.af (κ.symm d) z) := fun d z => by rw [hb, κ.apply_symm_apply]
  have hL : ProfiniteSurfaceGroupLocal.Lin k bf := by
    refine ⟨fun d c => ?_, fun z => ?_⟩
    · obtain ⟨c, rfl⟩ := σ.surjective c
      rw [← he, hb', T.lin.1]
    · obtain ⟨z, rfl⟩ := e.surjective z
      have := (T.lin.2 z).preimage hκ
      convert this using 1
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hb', e.injective.eq_iff]
  have hm : ∀ z, e z ∈ fx k bf ⊤ ↔ z ∈ fx k T.af ⊤ := fun z => by
    rw [mem_fixedField_iff_of_linear_action k Q _ _ hL, mem_fixedField_iff_of_linear_action k Q _ _ T.lin]
    refine ⟨fun h d _ => e.injective ?_, fun h d _ => ?_⟩
    · rw [hb, h _ trivial]
    · rw [hb', h _ trivial]
  refine ⟨hL, fun d d' h => κ.symm.injective (T.inj (RingEquiv.ext fun z => e.injective ?_)), ?_, fun O d h => ?_⟩
  · rw [← hb', ← hb', h]
  · let f : fx k T.af ⊤ →+* fx k bf ⊤ :=
      (e.toRingHom.comp (fx k T.af ⊤).subtype).codRestrict (fx k bf ⊤) fun z => (hm z.1).2 z.2
    have hf : Function.Bijective f := ⟨f.injective, fun z =>
      ⟨⟨e.symm z.1, (hm _).1 (by rw [e.apply_symm_apply]; exact z.2)⟩, Subtype.ext (e.apply_symm_apply z.1)⟩⟩
    exact ((hGN _ _ n hT.1).1 σ (RingEquiv.ofBijective f hf) (fun c => Subtype.ext (he c)) n).2 rfl
  · let O' : Place k T.KK := ⟨O.1.comap e.toRingHom, fun c => by
      show e _ ∈ O.1
      rw [he]; exact O.2.1 _, fun ht => O.2.2 (eq_top_iff.2 fun z _ => by
        have : e.symm z ∈ O.1.comap e.toRingHom := ht ▸ ValuationSubring.mem_top _
        have h2 : e (e.symm z) ∈ O.1 := this
        rwa [e.apply_symm_apply] at h2)⟩
    have : κ.symm d = 1 := hT.2 O' _ fun z => by
      show e z ∈ O.1 ↔ e _ ∈ O.1
      rw [← hb']; exact h _
    exact κ.symm.injective (this.trans (map_one _).symm)

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem solutionsMoveAlongTwist_of_genusBasicProperties (hGN : GenusBasicProperties k) (hGA : TowerGaloisCorrespondence k Q) : SolutionsMoveAlongTwist k Q := by
  intro T σ τ κ B h
  obtain ⟨s, rfl⟩ := exists_ringEquiv_coe_eq_of_tower_lift hGN T h
  refine ⟨⟨s, rfl⟩, ?_⟩
  rintro n K1 ⟨T1, θ, hF, hM, rfl⟩
  have hκ : Continuous κ.symm := (hGA T).2.2.1 s.symm τ.symm κ.symm ∅ ⟨fun c => τ.injective (by
    rw [τ.apply_symm_apply, h.1, s.apply_symm_apply]), fun d z => τ.injective (by
    rw [τ.apply_symm_apply, h.2.1, τ.apply_symm_apply, κ.apply_symm_apply]), by simp⟩
  let iA : Algebra k T1.KK := ((algebraMap k T1.KK).comp s.symm.toRingHom).toAlgebra
  obtain ⟨h1, h2, h3, h4⟩ := @exists_fullTower_transport_semilinear k Q _ _ _ _ _ hGN T1 n hF T1.KK _ iA (T1.af.comp κ.symm.toMonoidHom) s κ hκ
    (RingEquiv.refl _) (fun c => congrArg (@algebraMap k T1.KK _ _ T1.iA) (s.symm_apply_apply c).symm)
    (fun d z => congrArg (fun x => T1.af x z) (κ.symm_apply_apply d).symm)
  let T2 : BranchedGaloisCover k Q := @BranchedGaloisCover.mk k Q _ _ _ _ _ T1.KK _ iA (T1.af.comp κ.symm.toMonoidHom) h1 h2 ⟨n, h3⟩
    ⟨∅, fun O d hd hO => (hd (h4 O d hO)).elim⟩
  let θ0 : T1.KK →+* T.KK := @AlgHom.toRingHom k T1.KK T.KK _ _ _ T1.iA _ θ
  let θ2 : T2.KK →ₐ[k] T.KK := ⟨τ.toRingHom.comp θ0, fun c => by
    show τ (θ (@algebraMap k T1.KK _ _ T1.iA (s.symm c))) = _
    rw [@AlgHom.commutes k T1.KK T.KK _ _ _ T1.iA _ θ, h.1, s.apply_symm_apply]⟩
  refine ⟨θ2.fieldRange, ⟨T2, θ2, ⟨h3, h4⟩, fun d z => ?_, rfl⟩, fun z => ⟨?_, ?_⟩⟩
  · show τ (θ (T1.af (κ.symm d) z)) = T.af d (τ (θ z))
    rw [hM, h.2.1, κ.apply_symm_apply]
  · rintro ⟨w, hw⟩
    exact ⟨w, τ.injective hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩

theorem exists_branchedGaloisCover_unit_example (n : ℕ) : ∃ T : BranchedGaloisCover k Unit, T.LiesOverWithActionFixing id 1 1 ∅ ∧ T.Sol n ⊤ ∧ T.Ext (RingHom.id k) T (RingHom.id _) := by
  obtain ⟨M, _, _, h, -⟩ := exists_function_field_of_genus (k := k) n
  have hL : ProfiniteSurfaceGroupLocal.Lin k (1 : Unit →* RingAut M) := ⟨fun _ _ => rfl, fun _ => isOpen_discrete _⟩
  have hm : ∀ z, RingHom.id M z ∈ fx k (1 : Unit →* RingAut M) ⊤ := fun z => (mem_fixedField_iff_of_linear_action k Unit _ _ hL _ _).2 fun _ _ => rfl
  let f := (RingHom.id M).codRestrict (fx k (1 : Unit →* RingAut M) ⊤) hm
  have hg : IsFunctionFieldOfGenus k (fx k (1 : Unit →* RingAut M) ⊤) n := ((genusBasicProperties_holds (k := k) _ _ n h).1 (RingEquiv.refl k)
    (RingEquiv.ofBijective f ⟨f.injective, fun z => ⟨z.1, rfl⟩⟩) (fun _ => rfl) n).2 rfl
  let T : BranchedGaloisCover k Unit := ⟨M, 1, hL, fun _ _ _ => rfl, ⟨n, hg⟩, ∅, fun _ _ hd _ => (hd rfl).elim⟩
  refine ⟨T, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ⟨T, AlgHom.id _ _, ⟨hg, fun _ _ _ => rfl⟩, fun _ _ => rfl,
    eq_top_iff.2 fun z _ => ⟨z, rfl⟩⟩, fun _ => rfl, fun _ _ => rfl, eq_top_iff.2 fun z _ => subset_adjoin _ _ ⟨z, rfl⟩⟩

end ProPGrothendieck
