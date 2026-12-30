import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem curveTower_LM : UnionOfFieldChain := by
  intro k E _ _ L _ _ Φ θ h
  let f : ∀ i j, i ≤ j → L i →ₐ[k] L j := fun i j hij => Nat.leRecOn hij (fun g => (θ _).comp g) (AlgHom.id k _)
  have f0 : ∀ i, f i i le_rfl = AlgHom.id k _ := fun i => Nat.leRecOn_self _
  have f1 : ∀ i j (a : i ≤ j), f i (j + 1) (a.trans j.le_succ) = (θ j).comp (f i j a) := fun i j a => Nat.leRecOn_succ a _
  have : DirectedSystem L fun i j a => f i j a := ⟨fun i x => by rw [f0]; rfl, fun l j i a b x => by
    induction l, b using Nat.le_induction with
    | base => rw [f0]; rfl
    | succ l b ih => rw [f1 j l b, f1 i l (a.trans b)]; exact congrArg (θ l) ih⟩
  have fe : ∀ e i j (a : i ≤ j) z, f i j a (Φ i e z) = Φ j e (f i j a z) := fun e i j a z => by
    induction j, a using Nat.le_induction with
    | base => rw [f0]; rfl
    | succ j a ih => rw [f1 i j a]; exact (congrArg (θ j) ih).trans (h j e _)
  let N := DirectLimit L f
  let o : ∀ n, L n →+* N := fun n => DirectLimit.Ring.of L f n
  have of : ∀ i j a x, o j (f i j a x) = o i x := fun i j a x => DirectLimit.Ring.of_f a x
  have sj : ∀ y : N, ∃ n z, o n z = y := fun y => let ⟨n, z, e⟩ := DirectLimit.exists_eq_mk f y; ⟨n, z, e.symm⟩
  let g : E → N →+* N := fun e => DirectLimit.Ring.lift L f N (fun n => (o n).comp (Φ n e : L n →+* L n)) fun i j a x => (congrArg (o j) (fe e i j a x).symm).trans (of i j a _)
  have go : ∀ e n z, g e (o n z) = o n (Φ n e z) := fun e n z => rfl
  have gm : ∀ e e' y, g (e * e') y = g e (g e' y) := fun e e' y => by obtain ⟨n, z, rfl⟩ := sj y; rw [go, go, go, map_mul]; rfl
  have g1 : ∀ y, g 1 y = y := fun y => by obtain ⟨n, z, rfl⟩ := sj y; rw [go, map_one]; rfl
  let al : Algebra k N := ((o 0).comp (algebraMap k (L 0))).toAlgebra
  refine ⟨N, inferInstance, al, MonoidHom.mk' (fun e => { g e with invFun := g e⁻¹, left_inv := fun y => (gm _ _ y).symm.trans (by rw [inv_mul_cancel, g1]), right_inv := fun y => (gm _ _ y).symm.trans (by rw [mul_inv_cancel, g1]) })
    fun e e' => RingEquiv.ext (gm e e'), fun n => @AlgHom.mk k _ N _ _ _ _ al (o n) fun c => ((congrArg (o n) ((f 0 n n.zero_le).commutes c)).symm.trans (of 0 n _ _)), fun n z => ⟨?_, fun e => rfl⟩, sj⟩
  have := of n (n + 1) n.le_succ z
  rwa [f1 n n le_rfl, f0] at this
theorem xt_of_hm : MapsBetweenLevels → StableLevelSequenceStatement := by
  intro hm p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex J l T kj h
  have H := hm p k Q hp hk F E j π κ sp ex J
  choose φ h1 h2 using fun n e => H (l n) (l n) (T n) (T n) e kj (h n).1 (h n).1 le_rfl (h n).2.2 (h n).2.2
  choose θ t1 t2 using fun n e => H (l n) (l (n + 1)) (T n) (T (n + 1)) e kj (h n).1 (h (n + 1)).1 (h n).2.1 (h n).2.2 (h (n + 1)).2.2
  have m : ∀ n e e', (φ n e).comp (φ n e') = φ n (e * e') := fun n e e' => h2 n _ _ ⟨fun c => by rw [RingHom.comp_apply, (h1 n e').1, (h1 n e).1, map_mul]; rfl, fun u v hv z => by
    rw [RingHom.comp_apply, (h1 n e').2 u ⟨_, (h n).1 e' _ u.2⟩ rfl, (h1 n e).2 _ v (by rw [hv, map_mul]; rfl)]; rfl⟩
  have pj : ∀ q, π (j q) = 1 := fun q => show j q ∈ π.ker from ex.2.2.2.2.1 ▸ ⟨q, rfl⟩
  have a : ∀ n (u : (l n).O.toSubgroup), ((T n).af ((l n).q u) : _ →+* _) = φ n (j u) := fun n u => h2 n _ _ ⟨fun c => by rw [pj]; exact (T n).lin.1 _ c, fun w v hv z => by
    have : v = u * w * u⁻¹ := Subtype.ext (ex.2.1 (by rw [hv, ex.2.2.2.2.2]; simp))
    show ((T n).af _ * (T n).af _) z = ((T n).af _ * (T n).af _) z
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, this, inv_mul_cancel_right]⟩
  have o : ∀ n z, φ n 1 z = z := fun n z => by have := a n 1; rw [map_one, map_one, OneMemClass.coe_one, map_one] at this; rw [← this]; rfl
  have m' : ∀ n e e' z, φ n e (φ n e' z) = φ n (e * e') z := fun n e e' z => RingHom.congr_fun (m n e e') z
  let Φ : ∀ n, E →* RingAut (T n).KK := fun n => MonoidHom.mk' (fun e => { φ n e with
      invFun := φ n e⁻¹
      left_inv := fun y => (m' n _ _ y).trans (by rw [inv_mul_cancel, o])
      right_inv := fun y => (m' n _ _ y).trans (by rw [mul_inv_cancel, o]) }) fun e e' => RingEquiv.ext fun z => (m' n e e' z).symm
  refine ⟨Φ, fun n => ⟨θ n 1, fun c => by simpa using (t1 n 1).1 c⟩, fun n => ⟨⟨fun e => (h1 n e).1, fun z => ?_⟩, ⟨(h n).2.2.1, fun d c => ((h1 n _).1 c).trans (by rw [pj]; rfl),
    fun u => RingEquiv.ext fun z => (RingHom.congr_fun (a n u) z).symm⟩, fun e z => ?_⟩⟩
  · obtain ⟨U, hU⟩ := (h n).2.2.2 {z}
    refine Subgroup.isOpen_mono (H₁ := U.toSubgroup) (H₂ := (MulAction.stabilizer (RingAut (T n).KK) z).comap (Φ n)) (fun e he => ?_) U.isOpen
    obtain ⟨τ, c, b, i⟩ := hU e he
    exact (RingHom.congr_fun (h2 n e (τ : _ →+* _) ⟨b.1, fun u v hv y => (b.2.1 _ y).trans (by rw [i u v hv]; rfl)⟩) z).symm.trans (b.2.2 z (Finset.mem_singleton_self z))
  · have e1 := t2 n e ((θ n 1).comp (φ n e)) ⟨fun c => by rw [RingHom.comp_apply, (h1 n e).1, (t1 n 1).1, map_one]; rfl, fun u v hv y => by
      rw [RingHom.comp_apply, (h1 n e).2 u ⟨v, (h n).2.1 v.2⟩ hv, (t1 n 1).2 _ v (by simp)]; rfl⟩
    have e2 := t2 n e ((φ (n + 1) e).comp (θ n 1)) ⟨fun c => by rw [RingHom.comp_apply, (t1 n 1).1, (h1 _ e).1, map_one]; rfl, fun u v hv y => by
      have mu : u.1 ∈ (l (n + 1)).O := by have := (h (n + 1)).1 e⁻¹ _ v.2; rw [hv] at this; simpa using this
      rw [RingHom.comp_apply, (t1 n 1).2 u ⟨u, mu⟩ (by simp), (h1 _ e).2 _ v hv]; rfl⟩
    exact RingHom.congr_fun (e1.trans e2.symm) z
theorem gs_holds₂ : CyclicStabilizersFixedPointCount := by
  intro G X X' _ _ s s' c c' f f' h
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Subgroup G)
  have z : ∀ {X : Type} (s : X → Subgroup G) {d e : G}, Subgroup.zpowers d = Subgroup.zpowers e → {x | d ∈ s x} = {x | e ∈ s x} := fun s d e a => by
    simp only [← Subgroup.zpowers_le, a]
  have A : ∀ (U : Subgroup G) u, Subgroup.zpowers u = U → u ≠ 1 → {x | u ∈ s x}.ncard = {x | u ∈ s' x}.ncard := fun U => by
    induction U using WellFoundedLT.induction with
    | ind U ih =>
      rintro u rfl n
      have e := h (Subgroup.zpowers u)
      rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.erase 1) (by simp), finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.erase 1) (by simp)] at e
      have k : ∀ d ∈ (Finset.univ : Finset (Subgroup.zpowers u)).erase 1, {x | d.1 ∈ s x}.ncard = {x | d.1 ∈ s' x}.ncard ∨ Subgroup.zpowers d.1 = Subgroup.zpowers u := fun d hd =>
        (Subgroup.zpowers_le.2 d.2).lt_or_eq.imp_left fun l => ih _ l _ rfl fun o => (Finset.mem_erase.1 hd).1 (Subtype.ext o)
      have m : (⟨u, Subgroup.mem_zpowers u⟩ : Subgroup.zpowers u) ∈ Finset.univ.erase 1 := Finset.mem_erase.2 ⟨fun o => n (congrArg Subtype.val o), Finset.mem_univ _⟩
      rcases le_total {x | u ∈ s x}.ncard {x | u ∈ s' x}.ncard with l | l
      · exact (Finset.sum_eq_sum_iff_of_le fun d hd => (k d hd).elim le_of_eq fun o => by rw [z s o, z s' o]; exact l).1 e _ m
      · exact ((Finset.sum_eq_sum_iff_of_le fun d hd => (k d hd).elim ge_of_eq fun o => by rw [z s o, z s' o]; exact l).1 e.symm _ m).symm
  have B : ∀ {X : Type} (s : X → Subgroup G), {x | s x ≠ ⊥}.Finite → ∀ u ≠ 1, {x | u ∈ s x}.ncard =
      {x | s x = Subgroup.zpowers u}.ncard + ∑ C ∈ (Finset.univ.filter (Subgroup.zpowers u ≤ ·)).erase (Subgroup.zpowers u), {x | s x = C}.ncard := fun s f u n => by
    have g : {x | u ∈ s x}.Finite := f.subset fun x hx o => n (by have : u ∈ s x := hx; rwa [o, Subgroup.mem_bot] at this)
    rw [Finset.add_sum_erase _ (fun C => {x | s x = C}.ncard) (by simp), Set.ncard_eq_toFinset_card _ g,
      Finset.card_eq_sum_card_fiberwise (f := s) (t := Finset.univ.filter (Subgroup.zpowers u ≤ ·)) fun x hx => by simpa using hx]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [← Set.ncard_coe_finset]; congr 1; ext x
    simpa using fun o : s x = C => o ▸ (by simpa using hC : u ∈ C)
  intro C
  induction C using WellFoundedGT.induction with
  | ind C ih =>
    intro n
    by_cases y : IsCyclic C
    · obtain ⟨u, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top C).1 y
      have u1 : u ≠ 1 := fun o => n (by simp [o])
      have := A _ u rfl u1
      rw [B s f u u1, B s' f' u u1, Finset.sum_congr rfl fun D hD => have l : Subgroup.zpowers u < D := (Finset.mem_filter.1 (Finset.mem_erase.1 hD).2).2.lt_of_ne' (Finset.mem_erase.1 hD).1
        ih D l l.ne_bot] at this
      exact add_right_cancel this
    · rw [Set.eq_empty_of_forall_notMem (s := {x | s x = C}) fun x o => y ((o : s x = C) ▸ c x), Set.eq_empty_of_forall_notMem (s := {x | s' x = C}) fun x o => y ((o : s' x = C) ▸ c' x), Set.ncard_empty, Set.ncard_empty]
end ProPGrothendieck.TowerLevels₃
