import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.SubFrame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FramedElementsOpen

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData trivialModPSubgroup)
theorem wg_of_two_frames (go : MarkedLargeOrbits) (ww : WW) : ForAllMarkings fun p _ X M => ∀ (Γ E E₁ : Type) [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁]
    [CompactSpace E₁] r (B : Subgroup Γ) In (ι : E₁ →* E) (π : E →* Γ) (s₁ : E₁ →* X.E) (s₂ : E →* M.B.E) r₁ r₂, IsLowerFrame r B In s₁ (π.comp ι) r₁ → IsLowerFrame r B In s₂ π r₂ →
    M.φ.comp s₁ = s₂.comp ι → HasWeightsZeroOneAlong p (fun e => M.B.κ (s₂ e)) (r ∘ π) (π ⁻¹' B) := by
  intro p _ X M Γ E E₁ _ _ _ _ _ _ _ _ _ _ r B In ι π s₁ s₂ r₁ r₂ D₁ D₂ e₂
  obtain ⟨⟨H, s, o, c, hs⟩, a⟩ := genusZero_PT_holds p X Γ E₁ r B In s₁ _ r₁ D₁
  obtain ⟨Θ, a1, a2, -⟩ := a H s o c hs
  have k : ∀ {G : Type} [Group G] (f : X.E →* G) (s' : E →* G) (r' : G →* _), f.comp s₁ = s'.comp ι → (∀ e, r' (s' e) = r (π e)) → ∀ t, r' (f.comp s t) = t ∧ ∃ e, s' e = f.comp s t ∧ π e ∈ B :=
    fun f s' r' u v t => by
      obtain ⟨x, e, y, z⟩ := hs t
      have w : s' (ι e) = f.comp s t := (DFunLike.congr_fun u e).symm.trans (congrArg f y)
      exact ⟨by rw [← w, v, ← x, ← y]; exact (D₁.2.2.2.2.2.2.1 e).symm, _, w, z⟩
  obtain ⟨Θ', b1, b2, b3⟩ := (genusZero_PT_holds p _ Γ E r B In s₂ _ r₂ D₂).2 H _ o (M.con.2.2.comp c) (k _ _ _ e₂ D₂.2.2.2.2.2.2.1)
  obtain ⟨w1, w2⟩ := ww p X M H s Θ Θ' a1 a2 b1 (unipotent_uu_holds p _ H _ Θ' b1 _ _ M.auxiliaryFullCondition.1 b2 (go p X M))
  refine ZW1_of_DC_HA unipotent_dc_holds unipotent_ha_holds p _ _ M.auxiliaryFullCondition.1 E s₂ _ _ Θ' D₂.2.1 (fun n _ _ ρ φ O tf hm => ?_) b3
  obtain ⟨-, i, g, -⟩ := unipotent_ha_holds.2 p _ n ρ φ O tf hm
  have cf := M.con.2.1
  refine senOperator_mul_self_eq_neg o c w1 w2 (ρ := ρ.comp M.φ) (φ := fun i => φ i ∘ M.f) (O := O.comap M.f.toMonoidHom) ⟨tf.1.comp M.con.2.2, fun i => ⟨(tf.2 i).1.comp cf, fun e y => by
    simpa only [Function.comp, MonoidHom.comp_apply, M.auxiliaryFullCondition.2.1, map_inv M.φ] using (tf.2 i).2 (M.φ e) _⟩⟩ (hm.1.preimage cf)
    (fun x y h => i (M.f.surjective.right_cancellable.1 h)) (fun f => ?_) (b1.2.2.2.2 n ρ tf.1)
  obtain ⟨f, rfl⟩ : ∃ f' : M.B.F, f' ∘ M.f = f := ⟨f ∘ M.f.symm, by ext; simp⟩
  refine (exists_congr fun x => M.f.surjective.right_cancellable).trans ((g f).trans (and_congr (cf.isClosedMap.isQuotientMap cf M.f.surjective).continuous_iff (and_congr M.f.surjective.forall ?_)))
  simp only [M.f.surjective.forall, Function.comp, map_mul]; rfl
section
variable {p : ℕ} {Q E Γ : Type} [Group Q] [TopologicalSpace Q] {a b : Fin 1 → Q}
theorem fz_sum_elim_of_f2 (f : SurfaceActionLimitTower.F2 p a b) : IsFreeProPOn₄ p (Sum.elim a b) := fun G _ _ h α => by simpa [funext_iff] using f G h (α ∘ .inl) (α ∘ .inr)
variable [Fact p.Prime] [Group E] [TopologicalSpace E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup E] [IsTopologicalGroup Γ] [T2Space Γ] {π : E →* Γ} {r : Γ →* padicAbsGaloisGroup p} {B : Subgroup Γ} {In : Γ → Prop}
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {u : Multiplicative ℤ_[p] →* Q} {j : Q →* E} {κ : E →* MulAut Q}
theorem wg_of_trivialModP_of_oq (go : MarkedLargeOrbits) (ww : WW) (hp : p ≠ 2) (hP : ProP p Q) (fr : IsFreeProPOn₄ p (Sum.elim a b)) (cu : Continuous u) (u1 : u (.ofAdd 1) = rel a b)
    (nm : ∀ d, d * rel a b * d⁻¹ ∈ u.range → d ∈ u.range) (P : isBasePointData r B In) (cj : Continuous j) (ck : Continuous fun x : E × Q => κ x.1 x.2)
    (c : Continuous π) (o : IsOpen (π.range : Set Γ)) (i1 : ∀ e q, j (κ e q) = e * j q * e⁻¹) (i2 : ∀ q, κ (j q) = MulAut.conj q) (i3 : ∀ q, π (j q) = 1) (ine : ∀ e, In (π e) → ∃ q, κ e = MulAut.conj q)
    (tw : ∀ e, ∃ d, ∀ s, κ e (u (.ofAdd s)) = d * u (.ofAdd (padicCyclotomicChar (r (π e)) * s)) * d⁻¹) (sm : ∀ e, e ∈ trivialModPSubgroup p κ) (hN : HasOpenImageGenusOne p a b (κ '' {e | r (π e) = 1})) :
    HasWeightsZeroOneAlong p (fun e => κ e) (r ∘ π) (π ⁻¹' B) := by
  let A : Subgroup E :=
    { carrier := {e | ∀ s, κ e (u (.ofAdd s)) = u (.ofAdd (padicCyclotomicChar (r (π e)) * s))}
      mul_mem' := fun x y s => by simp [x _, y _, mul_assoc]
      one_mem' := fun s => by simp
      inv_mem' := fun {e} x s => (κ e).injective (by rw [x]; simp) }
  have : CompactSpace A := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    simp only [A, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (ck.comp (Continuous.prodMk_left _)) (cu.comp (continuous_ofAdd.comp ((padicCyclotomicChar_cont.comp (P.cr.comp c)).mul continuous_const)))))
  have dc : ∀ e, ∃ (x : A) (d : Q), e = j d * x := fun e => (tw e).elim fun d h => ⟨⟨(j d)⁻¹ * e, fun s => by simp [h, i2, i3, mul_assoc]⟩, d, by simp⟩
  have cι : Continuous A.subtype := continuous_subtype_val
  have oA : IsOpen ((π.comp A.subtype).range : Set Γ) := by
    convert o using 2
    refine le_antisymm (fun _ ⟨x, h⟩ => ⟨x, h⟩) ?_
    rintro _ ⟨e, rfl⟩; obtain ⟨x, d, rfl⟩ := dc e; exact ⟨x, by simp [i3]⟩
  let ju : Multiplicative ℤ_[p] →* A := (j.comp u).codRestrict _ fun t s => by simp [i2, i3, ← map_mul, ← map_inv]
  have cj' : ∀ (x : A) t, x * ju (.ofAdd t) * x⁻¹ = ju (.ofAdd (padicCyclotomicChar (r (π x)) * t)) := fun x t => Subtype.ext ((i1 _ _).symm.trans (congrArg j (x.2 t)))
  obtain ⟨E1, _, _, _, _, _, _, s1, k1, r1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := lift_kernel_normal_closed_cyclotomic (κ := κ.comp A.subtype) hp P (ck.comp (cι.prodMap continuous_id)) (c.comp cι) oA
  obtain ⟨E2, _, _, _, _, _, _, s2, k2', r2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := lift_kernel_normal_closed_cyclotomic hp P ck c o
  have a4 : ∀ e : A, k1 (s1 e) = κ e := a4
  have a5 : ∀ e : A, r1 (s1 e) = r (π e) := a5
  obtain ⟨φ, φ1, φ2⟩ := exists_continuous_lift_of_surjective (f := s2.comp A.subtype) a1 a2 (b1.comp cι) fun e h => b6 _ ((b4 _).trans (by simpa [h] using (a4 e).symm)) ((b5 _).trans (by simpa [h] using (a5 e).symm))
  have φ2 : ∀ e : A, φ (s1 e) = s2 e := φ2
  have : Nontrivial (Fin 1 ⊕ Fin 1) := ⟨.inl 0, .inr 0, by simp⟩
  let X : Fr p :=
    { Q := Q, E := E1, J := Multiplicative ℤ_[p], I := Fin 1 ⊕ Fin 1, z := Sum.elim a b, j := s1.comp ju, κ := k1, G := r1.ker, χ := padicCyclotomicChar.comp r1, odd := hp, pro := hP, fr := fr
      con := ⟨a1.comp ((cj.comp cu).subtype_mk _), a7⟩
      inn := ⟨⟨by rintro _ ⟨t, rfl⟩ x; obtain ⟨x, rfl⟩ := a2 x; exact ⟨_, by simpa using congrArg s1 (cj' x t.toAdd).symm⟩⟩, by rintro _ ⟨t, rfl⟩; exact (a5 _).trans (by simp [ju, i3])⟩
      geo := a8
      sm := a2.forall.2 fun e => a4 e ▸ sm e }
  let Y : Fr p :=
    { Q := Q, E := E2, J := Q, I := Fin 1 ⊕ Fin 1, z := Sum.elim a b, j := s2.comp j, κ := k2', G := r2.ker, χ := padicCyclotomicChar.comp r2, odd := hp, pro := hP, fr := fr
      con := ⟨b1.comp cj, b7⟩
      inn := ⟨⟨by rintro _ ⟨t, rfl⟩ x; obtain ⟨x, rfl⟩ := b2 x; exact ⟨κ x t, by simp [i1]⟩⟩, by rintro _ ⟨t, rfl⟩; exact (b5 _).trans (by simp [i3])⟩
      geo := b8
      sm := b2.forall.2 fun e => b4 e ▸ sm e }
  let M : OnePunctureMarking X :=
    { B := Y, e := .refl _, u := u, i := .id Q, f := .refl Q, φ := φ
      con := ⟨cu, continuous_id, φ1⟩
      lop := ⟨u1, a2.forall.2 fun e s => by simpa [X, a4, a5] using e.2 s⟩
      cen := fun t : Multiplicative ℤ_[p] => a2.forall.2 fun e m => (show Commute e (ju t) from mul_inv_eq_iff_eq_mul.1 (by simpa [(a5 e).symm.trans m] using cj' e t.toAdd)).symm.map s1
      op := hN.imp fun N h v w x y => by
        obtain ⟨_, ⟨e, m, rfl⟩, k⟩ := h v w x y
        obtain ⟨e, d, rfl⟩ := dc e
        exact ⟨_, ⟨s1 e, (a5 e).trans (by simpa [i3] using m), rfl⟩, fun l t i => by simpa [X, a4, i2] using k l t i⟩
      auxiliaryFullCondition := ⟨⟨continuous_id, Function.surjective_id, b2.forall.2 fun e y => by simp [Y, b4, i1, i2]⟩, a2.forall.2 fun e y => by simp [X, Y, a4, φ2, b4], MonoidHom.ext (a2.forall.2 fun e => by simp [X, Y, a5, φ2, b5]), by
        rintro _ ⟨e, m, rfl⟩; obtain ⟨e, rfl⟩ := a2 e; exact ((congrArg r2 (φ2 e)).trans ((b5 e).trans (a5 e).symm)).trans m,
        top_unique (b2.forall.2 fun e _ => by obtain ⟨x, d, rfl⟩ := dc e; exact map_mul s2 _ _ ▸ mul_mem (Subgroup.mem_sup_right ⟨d, rfl⟩) (Subgroup.mem_sup_left ⟨_, φ2 x⟩))⟩ }
  have := wg_of_two_frames go ww p X M Γ E A r B In A.subtype π s1 s2 r1 r2
    ⟨P, a1, c.comp cι, a3, a2, isOpenMap_of_isOpen_range₂ (c.comp cι) oA, a5, fun _ => rfl, le_rfl, a6, fun t => ⟨ju t, rfl, i3 _⟩, fun e m => by
      obtain ⟨d, h⟩ := ine e m
      obtain ⟨t, rfl⟩ := nm d ⟨_, by simpa [h, u1] using (e.2 1).symm⟩
      exact ⟨t, (a4 e).trans (h.trans ((a4 (ju t)).trans (i2 _)).symm)⟩⟩
    ⟨P, b1, c, b3, b2, isOpenMap_of_isOpen_range₂ c o, b5, fun _ => rfl, le_rfl, b6, fun t => ⟨j t, rfl, i3 _⟩, fun e m => (ine e m).imp fun d h => (b4 e).trans (h.trans ((b4 _).trans (i2 _)).symm)⟩ (MonoidHom.ext φ2)
  simpa only [M, Y, b4] using this
end
theorem weightsAtPoint_of_markedWeightsZeroOne : CuspLoopProperties → MarkedLargeOrbits → WW → WeightsAtPoint := by
  intro cp go ww p _ Q _ _ _ _ _ _ a b u hp hP f cu u1 Γ E _ _ _ _ _ _ _ _ _ r B In j π κ P cj ij cπ sπ kπ i1 ine tw ⟨N, hN⟩
  obtain ⟨-, -, nm, ac⟩ := cp p Q a b u hp hP f cu u1
  have ck : Continuous fun x : E × Q => κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have i2 : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by simp [i1])
  have o := isOpen_trivialModPSubgroup₂ hP (fz_sum_elim_of_f2 f) ck
  have : CompactSpace (trivialModPSubgroup p κ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have pd : (p : ℤ_[p]) ∣ p ^ (N + 1) := dvd_pow_self _ N.succ_ne_zero
  have A := wg_of_trivialModP_of_oq (E := trivialModPSubgroup p κ) (j := j.codRestrict _ fun y l _ z => by simp [i2]) (κ := κ.comp (Subgroup.subtype _)) (π := π.comp (Subgroup.subtype _)) go ww hp hP (fz_sum_elim_of_f2 f) cu u1 nm P
    (cj.subtype_mk _) (ck.comp (continuous_subtype_val.prodMap continuous_id)) (cπ.comp continuous_subtype_val) ((isOpenMap_of_isOpen_range₂ cπ (by simp [sπ.range_eq])).comp o.isOpenMap_subtype_val).isOpen_range
    (fun e q => Subtype.ext (i1 e q)) i2 (fun q => kπ.ge ⟨q, rfl⟩) (fun e => ine e) (fun e => (tw e).imp fun d h => (ac (κ e).toMonoidHom d _ (ck.comp (Continuous.prodMk_right e.1)) h).1) (fun e => e.2)
    ⟨N + 1, fun v w x y => by
      obtain ⟨_, ⟨e, e1, rfl⟩, e3⟩ := hN v w x fun l k i => (y l k i).imp (pow_dvd_pow _ N.le_succ).trans (pow_dvd_pow _ N.le_succ).trans
      refine ⟨_, ⟨⟨e, mem_trivialModPSubgroup_of_prime_dvd hP (fz_sum_elim_of_f2 f) ck fun l k i => ?_⟩, e1, rfl⟩, e3⟩
      rcases i with i | i
      · simpa [(e3 l k i).1] using pd.trans (y l k i).1
      · simpa [(e3 l k i).2] using pd.trans (y l k i).2⟩
  refine fun O f cf => Submodule.span_mono ?_ (A O f cf)
  rintro ψ ⟨x, y, m, w, z⟩
  refine ⟨x, y, m, w, ?_⟩
  filter_upwards [o.isOpenMap_subtype_val.image_mem_nhds z]
  rintro _ ⟨e, t, rfl⟩; exact t
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
