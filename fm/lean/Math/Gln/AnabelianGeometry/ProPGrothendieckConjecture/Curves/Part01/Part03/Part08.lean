import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Q} {C} (G : IsProPCurveGroup p C h)
abbrev inQ (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] (s : RingAut Ω) : Prop := ∀ c : ℚ_[p], s (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)
include G
omit [IsTopologicalGroup Q] in
theorem in_gam (T : Finset X.Ω) (le : M ≤ adjoin (Qb p) (T : Set X.Ω)) (ka : ∀ γ : RingAut X.Ω, (∀ z ∈ T, γ z = z) → ∀ g : RingAut (Qb p), (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Q, ActsByRelation h γ (α · = ·)) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (_ : IsTopologicalGroup Γ) (_ : CompactSpace Γ) (f : Γ →* RingAut X.Ω) (ρ : Γ →* MulAut Q), (Continuous fun z : Γ × Q => ρ z.1 z.2) ∧
      Tendsto f (𝓝 1) (fixingFiniteSetFilter X.Ω) ∧ (∀ γ, γ ∈ Set.range f ↔ (∀ z ∈ T, γ z = z) ∧ inQ p γ) ∧ ∀ a, ActsByRelation h (f a) (ρ a · = ·) := by
  have al := G.1.2.2.2.1
  have := compactSpace_Ge M
  let F := adjoin ℚ_[p] (T : Set X.Ω)
  let N := (algebraicClosure F X.Ω).toSubfield.toIntermediateField (K := Qb p) fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algHom (IsScalarTower.toAlgHom ℚ_[p] (Qb p) X.Ω)).tower_top F)
  have l : M ≤ N := le.trans (adjoin_le_iff.2 fun z o => (algebraicClosure F X.Ω).algebraMap_mem ⟨z, subset_adjoin _ _ o⟩)
  have : Algebra.IsAlgebraic (algebraicClosure F X.Ω) X.Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := M.toSubalgebra) (B := N.toSubalgebra) l⟩
  have : Algebra.IsAlgebraic F X.Ω := .trans _ (algebraicClosure F X.Ω) _
  have := isGalois_of_isAlgClosed_of_charZero F
  let f : (X.Ω ≃ₐ[F] X.Ω) →* RingAut X.Ω := MulSemiringAction.toRingAut _ _
  have fx : ∀ a, ∀ z ∈ T, f a z = z := fun a z o => a.commutes ⟨z, subset_adjoin _ _ o⟩
  choose α hα using fun a => ka (f a) (fx a) ((a.restrictScalars ℚ_[p]).restrictNormal (Qb p)).toRingEquiv fun c => ((a.restrictScalars ℚ_[p]).restrictNormal_commutes (Qb p) c).symm
  choose r r1 r2 using hα
  have e : ∀ a u z, (r a u).1 z = a (u.1 (a⁻¹ z)) := fun a u z => (congrArg _ (a.apply_symm_apply z).symm).trans (r1 a u _)
  have rc : Continuous fun z : _ × ProPGrothendieck.Ge M => r z.1 z.2 := by
    refine continuous_induced_rng.2 (e1_cont _ fun t z => ?_)
    filter_upwards [((e1_gal z).comp_continuous continuous_fst.inv).eventually_eq t,
      ((e1_gal (t.1⁻¹ z)).comp_continuous (continuous_subtype_val.comp continuous_snd)).eventually_eq t,
      ((e1_gal (t.2.1 (t.1⁻¹ z))).comp_continuous continuous_fst).eventually_eq t] with s a b c
    simp only [Function.comp, e, Pi.inv_apply] at a b c ⊢
    rw [a, b, c]
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, f, .mk' α fun a b => MulEquiv.ext (G.2.2.1.forall.2 fun u => ?_), ?_, fun A ⟨S, o⟩ =>
    ((eventually_all_finset S).2 fun z _ => (e1_gal z).eventually_eq 1).mono fun a => o (f a), fun γ => ⟨?_, fun ⟨o1, o2⟩ => ⟨{ γ with commutes' := fun z => ?_ }, RingEquiv.ext fun _ => rfl⟩⟩, fun a u => ⟨_, r1 a u, r2 a u⟩⟩
  · rw [MulAut.mul_apply, r2, r2, r2]
    exact congrArg h (geometric_group_ext fun z => by rw [e, e, e]; rfl)
  · have q := MonoidHom.isOpenQuotientMap_of_isQuotientMap (G.2.1.isClosedMap.isQuotientMap G.2.1 G.2.2.1)
    rw [← ((IsOpenQuotientMap.id (X := X.Ω ≃ₐ[F] X.Ω)).prodMap q).continuous_comp_iff]
    exact (G.2.1.comp rc).congr fun z => (r2 _ _).symm
  · rintro ⟨a, rfl⟩
    exact ⟨fx a, fun c => by rw [← IsScalarTower.algebraMap_apply]; exact (a.restrictScalars ℚ_[p]).commutes c⟩
  · exact (adjoin_le_iff (T := (RingHom.eqLocusField (γ : X.Ω →+* X.Ω) (RingHom.id X.Ω)).toIntermediateField fun c => by rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qb p)]; exact o2 c)).2 o1 z.2
theorem in_core (fo : GroupTupleLemma) (sm : BallToAllCharacters) (ri : HomologyModPRigidity) (uc : LayerGivesCurveMap) [CompactSpace Q] [TotallyDisconnectedSpace Q] {r} {x : Fin (r + 2) → Q} (hp : p ≠ 2) (fe : IsFreeProPOn₂ p x) {J : Set Q}
    (fl : ∀ S : OpenNormalSubgroup Q, ∃ (l : TowerLevels₃.ProPLevel p J) (L : _) (k : ProPGrothendieck.Ge L →* l.Y.Q), l.O = S ∧ inF h l k ∧ (¬ IsCyclic (Q ⧸ S.toSubgroup) → 6 ≤ l.Y.g ∧ IntermediateFieldCondition p L))
    (ka : ∀ᶠ γ in fixingFiniteSetFilter X.Ω, ∀ g : RingAut (Qb p), (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Q, ActsByRelation h γ (α · = ·)) (cJ : ∀ q, ∀ y ∈ J, q * y * q⁻¹ ∈ J)
    {α β : MulAut Q} (ca : Continuous α) (cb : Continuous β) (ja : ∀ y, α y ∈ J ↔ y ∈ J) (jb : ∀ y, β y ∈ J ↔ y ∈ J) (P : ∀ (r : HomSpace p Q) y, (p : ℤ_[p]) ∣ (r (α y)).toAdd - (r (β y)).toAdd)
    (S : OpenNormalSubgroup Q) (O : OpenSubgroup Q) (nc : ¬ IsCyclic (Q ⧸ S.toSubgroup)) (le : O ≤ S.toOpenSubgroup)
    (hA : ContainsCharacterBall p fun ψ : O.toSubgroup →* ℂ_[p] => ∀ᶠ s in fixingFiniteSetFilter X.Ω, inQ p s → ∀ σ : Q → Q, ActsByRelation h s (σ · = ·) → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y z z' : O.toSubgroup, α z = σ (α y) → β z' = σ (β y) → ψ y = 1 → c z = c z')
    (hH : ∀ᶠ s in fixingFiniteSetFilter X.Ω, inQ p s → ∀ σ : Q → Q, ActsByRelation h s (σ · = ·) → ∀ l : HomSpace p S.toSubgroup, (∀ y, y.1 ∈ J → l y = 1) → ∀ y z z' : S.toSubgroup, α z = σ (α y) → β z' = σ (β y) → l z = l z') :
    ∃ q, ∀ y, (α.symm (β y))⁻¹ * (q * y * q⁻¹) ∈ S := by
  have sy : ∀ {φ : MulAut Q}, Continuous φ → Continuous φ.symm := fun {φ} c => c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have mv : ∀ a : MulAut Q, Continuous a → (∀ y, a y ∈ J ↔ y ∈ J) → ∃ (l : TowerLevels₃.ProPLevel p J) (L : _) (k : ProPGrothendieck.Ge L →* l.Y.Q) (q : S.toSubgroup →ₜ* l.Y.Q), inF h l k ∧ (∀ y, a y ∈ l.O ↔ y ∈ S) ∧ Function.Surjective q ∧
      (∀ (w : S.toSubgroup) (z : l.O.toSubgroup), z = a w → q w = l.q z) ∧ (∀ w, w.1 ∈ J → q w = 1) ∧ 6 ≤ l.Y.g ∧ IntermediateFieldCondition p L := fun a c j => by
    obtain ⟨l, L, k, e, F, g⟩ := fl ⟨S.toOpenSubgroup.comap a.symm.toMonoidHom (sy c), S.isNormal'.comap _⟩
    have m : ∀ y, a y ∈ l.O ↔ y ∈ S := fun y => by rw [e]; exact iff_of_eq (congrArg (· ∈ S) (a.symm_apply_apply y))
    refine ⟨l, L, k, ⟨l.q.comp ((a.toMonoidHom.comp S.toSubgroup.subtype).codRestrict _ fun w => (m w).2 w.2), l.con.comp ((c.comp continuous_subtype_val).subtype_mk _)⟩, F, m,
      l.sur.forall.2 fun z => ⟨⟨a.symm z, (m _).1 (by rw [a.apply_symm_apply]; exact z.2)⟩, congrArg l.q (Subtype.ext (a.apply_symm_apply _))⟩, fun w z e => congrArg l.q (Subtype.ext e.symm),
      fun w o => l.ker.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 ((j _).2 o)), g fun o => nc (have : IsCyclic (Q ⧸ S.toSubgroup.comap a.symm.toMonoidHom) := o; isCyclic_of_surjective (QuotientGroup.map _ S.toSubgroup a.symm.toMonoidHom le_rfl) fun y => ?_)⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨a y, congrArg _ (a.symm_apply_apply y)⟩
  obtain ⟨la, La, k₁, qa, Fa, ma, sa, ea, za, g6, nh⟩ := mv α ca ja
  obtain ⟨lb, Lb, k₂, qb, Fb, mb, sb, eb, -⟩ := mv β cb jb
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((O.isOpen.preimage (sy ca)).inter (O.isOpen.preimage (sy cb))) ⟨by simp, by simp⟩
  obtain ⟨l₀, L₀, k₀, rfl, F₀, -⟩ := fl N
  obtain ⟨D, cv, tr⟩ := F₀.tr G
  have mφ : ∀ y ∈ lb.O, (α * β⁻¹).toMonoidHom y ∈ la.O := fun y o => (ma _).2 ((mb _).1 (by simpa using o))
  obtain ⟨f₁, h₁⟩ := in_dn lb la (α * β⁻¹).toMonoidHom (ca.comp (sy cb)) (fun y o => (ja _).2 ((jb _).1 (by simpa using o))) mφ
  obtain ⟨f₂, h₂⟩ := in_dn la lb (β * α⁻¹).toMonoidHom (cb.comp (sy ca)) (fun y o => (jb _).2 ((ja _).1 (by simpa using o))) fun y o => (mb _).2 ((ma _).1 (by simpa using o))
  have e₁ : ∀ w, f₁ (qb w) = qa w := fun w => by rw [eb w ⟨_, (mb _).2 w.2⟩ rfl, ea w ⟨_, (ma _).2 w.2⟩ rfl]; exact h₁ _ _ (by simp)
  have e₂ : ∀ w, f₂ (qa w) = qb w := fun w => by rw [eb w ⟨_, (mb _).2 w.2⟩ rfl, ea w ⟨_, (ma _).2 w.2⟩ rfl]; exact h₂ _ _ (by simp)
  let φ : lb.Y.Q ≃ₜ* la.Y.Q := ⟨⟨⟨f₁, f₂, sb.forall.2 fun w => by rw [e₁, e₂], sa.forall.2 fun w => by rw [e₂, e₁]⟩, map_mul f₁⟩, f₁.continuous, f₂.continuous⟩
  obtain ⟨B, hB⟩ := G.1.1
  obtain ⟨T, hT⟩ := (hH.and (eventually_inv_mul_mem_openSubgroup G l₀.O.toOpenSubgroup)).and ka
  replace hT := fun (γ : RingAut X.Ω) (o : ∀ z ∈ T ∪ B, γ z = z) => hT γ fun z m => o z (Finset.mem_union_left _ m)
  obtain ⟨Γ, _, _, _, _, f, ρ, rc, tf, gr, xr⟩ := in_gam G (T ∪ B) (hB.ge.trans (adjoin.mono _ _ _ (by simp))) fun γ o => (hT γ o).2
  have gs := fun s => (gr _).1 ⟨s, rfl⟩
  have nb := fun s => (hT _ (gs s).1).1.2 _ (xr s)
  have cj : ∀ a : MulAut Q, Continuous a → (∀ y ∈ l₀.O, a.symm y ∈ O) → ∃ ρ' : Γ →* MulAut Q, (Continuous fun z : Γ × Q => ρ' z.1 z.2) ∧ (∀ s y, a (ρ' s y) = ρ s (a y)) ∧
      (∀ s y, y⁻¹ * ρ' s y ∈ O) ∧ ∀ s, Tr p l₀.O.toSubgroup (ρ s) → Tr p O.toSubgroup (ρ' s) := fun a c m => by
    have k : ∀ s y, y⁻¹ * a.symm (ρ s (a y)) ∈ O := fun s y => by simpa using m _ (nb s (a y))
    refine ⟨(MulAut.conj a⁻¹).toMonoidHom.comp ρ, (sy c).comp (rc.comp (continuous_id.prodMap c)), fun s y => a.apply_symm_apply _, k, fun s t y =>
      ⟨⟨_, (mul_mem_cancel_left (inv_mem y.2)).1 (k s y)⟩, rfl, fun l => ?_⟩⟩
    have := l₀.O.toSubgroup.quotient_finite_of_isOpen l₀.O.isOpen
    obtain ⟨z, e, o⟩ := t ⟨_, l₀.O.toSubgroup.pow_index_mem (a y)⟩
    refine multiplicative_padicInt_eq_of_pow_eq (Subgroup.index_ne_zero_of_finite (H := l₀.O.toSubgroup)) ?_
    rw [← map_pow, ← map_pow]
    refine .trans (congrArg l (Subtype.ext ?_)) ((o (l.comp ⟨(a.symm.toMonoidHom.comp l₀.O.toSubgroup.subtype).codRestrict _ fun w => m _ w.2, ((sy c).comp continuous_subtype_val).subtype_mk _⟩)).trans (congrArg l (Subtype.ext ?_)))
    · show _ = a.symm z
      simp [e]
    · show a.symm _ = _
      simp
  obtain ⟨ρa, a1, a2, a3, a4⟩ := cj α ca fun y o => (hN o).1
  obtain ⟨ρb, b1, b2, b3, b4⟩ := cj β cb fun y o => (hN o).2
  obtain ⟨m, m0, H⟩ := cocycles_agree_on_commutator_of_ball fo sm hp fe ρa ρb a1 b1 S.toOpenSubgroup O le a3 b3 (by
    obtain ⟨l, n, c, bl⟩ := hA
    refine ⟨l, n, c, fun l hl d => (bl l hl d).mono fun m ⟨θ, ψ, t1, t2, al⟩ => ⟨θ, ψ, t1, t2, ?_⟩⟩
    filter_upwards [e1_ker a1 O (isOpen_ker_of_eq_primitiveRoot_pow_appr hl t1 t2), tf.eventually al] with s u v c hc y z z' e1 e2 e3
    exact v (gs s).2 _ (xr s) c hc y z z' (e1 ▸ a2 s y) (e2 ▸ b2 s y) (u y z e1 e3))
  have ky : ∀ s (t : la.Y.Q → la.Y.Q) (t' : lb.Y.Q → lb.Y.Q), ActsByRelation k₁ (f s) (t · = ·) → ActsByRelation k₂ (f s) (t' · = ·) → ∀ w : S.toSubgroup, ∃ z z' : S.toSubgroup,
      z = ρa s w ∧ z' = ρb s w ∧ t (φ (qb w)) = qa z ∧ φ (t' (qb w)) = qa z' := fun s t t' u v w => by
    have m1 := (mul_mem_cancel_left (inv_mem w.2)).1 (le (a3 s w))
    have m2 := (mul_mem_cancel_left (inv_mem w.2)).1 (le (b3 s w))
    refine ⟨⟨_, m1⟩, ⟨_, m2⟩, rfl, rfl, (congrArg t (e₁ w)).trans ?_, .trans (congrArg f₁ ?_) (e₁ _)⟩
    · rw [ea w ⟨_, (ma _).2 w.2⟩ rfl, ea _ ⟨_, (ma _).2 m1⟩ rfl]
      exact Fa.xr G (xr s) u _ _ (a2 s w)
    · rw [eb w ⟨_, (mb _).2 w.2⟩ rfl, eb _ ⟨_, (mb _).2 m2⟩ rfl]
      exact Fb.xr G (xr s) v _ _ (b2 s w)
  obtain ⟨θ, t1, t2⟩ := uc p X.Ω la.Y La k₁ Fa.2.1 lb.Y Lb k₂ φ (fun _ => L₀) (fun _ => D) (T ∪ B) (Set.range f) m g6 nh Fb.2.1 (fun _ => cv)
    (fun z o => (F₀.1 z).2 fun u n => (Fb.1 z).1 o u (β.apply_symm_apply (h u) ▸ (mb _).2 (le (hN n).2))) (fun z o => (F₀.1 z).2 fun u n => (Fa.1 z).1 o u (α.apply_symm_apply (h u) ▸ (ma _).2 (le (hN n).1))) gr m0 fun γ ⟨s, e⟩ t t' u v => ⟨fun l => sb.forall.2 fun w => by
      subst e
      obtain ⟨z, z', c1, c2, c3, c4⟩ := ky s t t' u v w
      rw [c3, c4]
      exact ((hT _ (gs s).1).1.1 (gs s).2 _ (xr s) (l.comp qa) (fun y o => (congrArg l (za y o)).trans (map_one l)) w z z' (c1 ▸ a2 s w) (c2 ▸ b2 s w)).symm, fun o ψ c d n y i => by
      obtain ⟨s, o', rfl⟩ := powerCommutatorSubgroup_le_map f m (U := {a | Tr p O.toSubgroup (ρa a) ∧ Tr p O.toSubgroup (ρb a)}) (by
        rintro _ ⟨⟨s, rfl⟩, o⟩
        exact ⟨s, ⟨a4 s (tr _ _ (xr s) (o 0)), b4 s (tr _ _ (xr s) (o 0))⟩, rfl⟩) o
      rw [commutator, ← qb.toMonoidHom.range_eq_top.2 sb, ← map_commutator_eq] at i
      obtain ⟨w, i, rfl⟩ := i
      obtain ⟨z, z', c1, c2, c3, c4⟩ := ky s t t' u v w
      exact (congrArg d c4).trans ((H s o' (ψ.comp qa.toMonoidHom) (c.comp qa.continuous) _ (cocycle_comp_monoidHom_mem qa.toMonoidHom qa.continuous (fun _ => rfl) n) w i z z' c1 c2).symm.trans (congrArg d c3).symm)⟩
  obtain ⟨l', L', k', e', F', -⟩ := fl ⟨⊤, inferInstanceAs (⊤ : Subgroup _).Normal⟩
  obtain ⟨d, hd⟩ := in_end G Fa ri F' (fun y => e' ▸ trivial) lb.O (α * β⁻¹).toMonoidHom cJ θ mφ (fun u v o c l ⟨y, n⟩ y' e1 e2 => by
      obtain rfl : y = h v := e1
      obtain ⟨u', c1, c2⟩ := Fb.up u o
      obtain ⟨v', c3, c4⟩ := Fa.up v n
      rw [c4, t2 u' v' (fun z => by rw [c1, c3, c]), ← c2]
      exact congrArg l (h₁ _ _ e2))
    (fun u o => (Fa.on G ((θ.symm.toRingEquiv.trans u.1.toRingEquiv).trans θ.toRingEquiv) (by
      rw [← t1]
      rintro _ ⟨z, n, rfl⟩
      simpa using (Fb.1 z).1 n u o)).imp fun v c => ⟨c.1, fun z => by simp [c.2]⟩)
    (fun v o => (Fb.on G ((θ.toRingEquiv.trans v.1.toRingEquiv).trans θ.symm.toRingEquiv) fun z n => θ.symm_apply_eq.2 ((Fa.1 _).1 (t1.le ⟨z, n, rfl⟩) v o)).imp fun u c => ⟨c.1, fun z => by simp [c.2]⟩)
    fun l => β.surjective.forall.2 fun y => by simpa using P l y
  refine ⟨α.symm d⁻¹, fun y => (ma _).1 ?_⟩
  exact (congrArg (· ∈ la.O.toSubgroup) (by simp [mul_assoc])).mp (la.O.isNormal'.conj_mem' _ (inv_mem (hd (β y))) d)
end
theorem in_of (fo : GroupTupleLemma) (sm : BallToAllCharacters) (fl : CuspFillingLemma) (ri : HomologyModPRigidity) (uc : LayerGivesCurveMap) (h1 : H1) : OneGroupForAllLayers := by
  intro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc πs ker cu lo gn
  replace h1 := h1 p Ω Q M C r x h 𝓘 hp fe mc K κ E ι j π jc ji πc πs ker cu lo gn
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨T₀, -, ka⟩ := fieldMapsAct_holds p Ω Q M C r x h 𝓘 hp fe mc
  have : T2Space Q := .of_injective_continuous ji jc
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  have := IsAlgClosure.isAlgebraic (R := K) (K := κ)
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  have : j.range.Normal := ker ▸ inferInstance
  obtain ⟨k, kc, hk⟩ := e1_kap jc ji
  have sy : ∀ {φ : MulAut Q}, Continuous φ → Continuous φ.symm := fun {φ} c => c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have cl : ∀ x, IsClosed {e | π e x = x} := fun x => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) x)).preimage πc
  have pa : ∀ x, ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ e, ExtendsImageOnConstants ι π γ e → π e x = x := fun x => ⟨{algebraMap _ Ω (ι x)}, fun γ m e ⟨g, c, d⟩ =>
    ι.injective ((d x).trans ((algebraMap _ Ω).injective ((c _).symm.trans (m _ (by simp)))))⟩
  have rg : ∀ e, (∀ x, π e x = x) → ∃ q, j q = e := fun e m => ker.le (AlgEquiv.ext m)
  have pj : ∀ {γ : RingAut Ω} {e} q, ExtendsImageOnConstants ι π γ e → ExtendsImageOnConstants ι π γ (j q * e) := fun q ⟨g, c, d⟩ => ⟨g, c, fun y => by rw [map_mul, show π (j q) = 1 from ker.ge ⟨q, rfl⟩, one_mul, d]⟩
  have op : ∀ (U : Set E) (R : Q → Prop), IsOpen U → IsOpen {e | ∃ q, R q ∧ j q * e ∈ U} := fun U R o => by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun q => isOpen_const.inter (o.preimage (continuous_const_mul _))
  have lu : ∀ U : Set E, IsOpen U → 1 ∈ U → ∀ᶠ s in fixingFiniteSetFilter Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) →
      ∃ e ∈ U, ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·) := fun U o m => by
    have := eventually_mem_open_of_iInter_closed_subset (F := fixingFiniteSetFilter Ω) (t := fun i : OpenSubgroup Q × Q × κ => {e | i.2.1⁻¹ * k e i.2.1 ∈ i.1} ∩ {e | π e i.2.2 = i.2.2}) (P := fun s e => ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·))
      (fun i => (i.1.isClosed.preimage (f := fun e => i.2.1⁻¹ * k e i.2.1) (by fun_prop)).inter (cl _)) (op U (· ∈ Subgroup.center Q) o) (fun e m => by
        obtain ⟨q, rfl⟩ := rg e fun x => (m (⊤, 1, x)).2
        refine ⟨q⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun y => by_contra fun n => ?_), by simpa⟩
        obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * k (j q) y)) fun e => n (ji (by
          have := hk (j q) y
          rw [← inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm] at this
          rw [map_mul, map_mul, ← eq_mul_inv_iff_mul_eq, ← this]))
        exact hN (m (N.toOpenSubgroup, y, 0)).1 rfl) fun i => ((eventually_inv_mul_mem_openSubgroup (X := X) G i.1).and (pa i.2.2)).mono fun s c e d => ⟨c.1 _ d.2 _, c.2 e d.1⟩
    refine (this.and lo).mono fun s c f => ?_
    obtain ⟨e, d, x⟩ := c.2 f
    obtain ⟨q, z, m⟩ := c.1 e ⟨d, fun u => (x u).imp fun v w => ⟨w.1, ji ((hk ..).trans w.2.symm)⟩⟩
    refine ⟨_, m, pj q d, fun u => (x u).imp fun v w => ⟨w.1, ji ?_⟩⟩
    rw [hk, mul_inv_rev, ← mul_assoc, mul_assoc (j q), mul_assoc (j q), ← w.2, ← map_mul, ← Subgroup.mem_center_iff.1 z, map_mul, mul_inv_cancel_right]
  have kj : ∀ q y, k (j q) y = q * y * q⁻¹ := fun q y => ji (by simp [hk])
  have kJ : ∀ e, ∀ y ∈ ⋃₀ 𝓘, k e y ∈ ⋃₀ 𝓘 := fun e y o => (cu e y o).elim fun z w => ji (w.2.trans (hk e y).symm) ▸ w.1
  obtain ⟨N, n1, n2⟩ : ∃ N : OpenSubgroup Q, (∀ (r : HomSpace p Q), ∀ y ∈ N, (p : ℤ_[p]) ∣ (r y).toAdd) ∧ ∀ q y, y⁻¹ * (q * y * q⁻¹) ∈ N := by
    have : Finite {f : Q →* Multiplicative (ZMod (p ^ 1)) // IsLocallyConstant f} := .of_injective (fun f => f.1 ∘ x) fun f f' e =>
      Subtype.ext ((fe.2 _ (.of_card (n := 1) (by simp)) _).unique ⟨f.2, e⟩ ⟨f'.2, rfl⟩)
    refine ⟨⟨⨅ f : {f : Q →* Multiplicative (ZMod (p ^ 1)) // IsLocallyConstant f}, f.1.ker,
      (congrArg IsOpen Subgroup.coe_iInf).mpr (isOpen_iInter_of_finite fun f => f.2.isOpen_fiber 1)⟩, fun r y s => ?_, fun q y => Subgroup.mem_iInf.2 fun f => by simp⟩
    rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
    exact Subgroup.mem_iInf.1 s ⟨(PadicInt.toZModPow 1).toAddMonoidHom.toMultiplicative.comp r.toMonoidHom, (MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 1).comp_continuous r.continuous⟩
  have ka' : ∀ᶠ γ in fixingFiniteSetFilter Ω, _ := ⟨T₀, fun γ o g => ka γ g o⟩
  refine (((eventually_mem_open_of_iInter_closed_subset (W := {e | ∀ y, y⁻¹ * k e y ∈ N}) cl (isOpen_iff_mem_nhds.2 fun e m => (isCompact_univ.eventually_forall_of_forall_eventually (P := fun e y => y⁻¹ * k e y ∈ N) fun y _ =>
    (N.isOpen.preimage (continuous_snd.inv.mul kc)).mem_nhds (m y)).mono fun e m y => m y trivial) (fun e m y => by
      obtain ⟨q, rfl⟩ := rg e m
      exact kj q y ▸ n2 q y) pa).and ka').and (eventually_inv_mul_mem_openSubgroup (X := X) G N)).mono fun γ ⟨⟨c1, c2⟩, c3⟩ f P => ?_
  have m := c1 f P
  obtain ⟨g, g1, g2⟩ := P
  obtain ⟨α, ca, xa, aJ⟩ := c2 g g1
  have cb : Continuous (k f) := kc.comp (Continuous.prodMk_right f)
  have H : ∀ R : E → Q → Q → Prop, (∃ (S : Finset Ω) (V : OpenSubgroup E), ∀ γ : RingAut Ω, ∀ e ∈ V, (∀ z ∈ S, γ z = z) → ExtendsImageOnConstants ι π γ e → ActsByRelation h γ (R e)) →
      ∀ᶠ s in fixingFiniteSetFilter Ω, inQ p s → ∀ σ : Q → Q, ActsByRelation h s (σ · = ·) → ∃ d, ∀ y z z', α z = σ (α y) → k f z' = σ (k f y) → R d y z ∧ j z' = d * j y * d⁻¹ := fun R ⟨S, V, A⟩ => by
    refine ((lu {x | f⁻¹ * x * f ∈ V} (V.isOpen.preimage (f := fun x => f⁻¹ * x * f) (by fun_prop)) (by simp)).and
      (show ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ z ∈ S, s (γ z) = γ z from ⟨S.image γ, fun s w z m => w _ (Finset.mem_image_of_mem _ m)⟩)).mono fun s w r σ xs => ?_
    obtain ⟨d, m, ⟨t, t1, t2⟩, x⟩ := w.1 r
    obtain rfl : σ = k d := funext (G.2.2.1.forall.2 fun u => (x u).elim fun v w => (q2_u (X := X) xs w.1).trans w.2.symm)
    refine ⟨f⁻¹ * d * f, G.2.2.1.forall.2 fun u z z' e1 e2 => ⟨?_, ?_⟩⟩
    · obtain ⟨v, v1, v2⟩ := A ((γ.trans s).trans γ.symm) _ m (fun z m => γ.symm_apply_eq.2 (w.2 z m)) ⟨(g.trans t).trans g.symm,
        fun c => γ.symm_apply_eq.2 (by simp [g1, t1]), fun y => g.eq_symm_apply.2 (by simp [← g2, ← t2])⟩ u
      obtain ⟨u', a1, a2⟩ := xa u
      obtain ⟨v', b1, b2⟩ := xa v
      refine (α.injective ?_ : h v = z) ▸ v2
      rw [e1, a2, b2]
      refine (q2_u (X := X) x (γ.surjective.forall.2 fun z => ?_)).symm
      have := congrArg γ (v1 z)
      rw [← b1] at this
      simpa [a1] using this
    · have := congrArg j e2
      rw [hk, hk, hk] at this
      rw [eq_inv_mul_iff_mul_eq.2 (mul_inv_eq_iff_eq_mul.1 this)]
      group
  refine ⟨⟨(k f).trans α.symm, (sy ca).comp cb, (sy cb).comp ca⟩, ⟨α, ca, sy ca⟩, xa, fun y => (congrArg j (α.apply_symm_apply _)).trans (hk f y), fun S O nc le bl =>
    in_core (X := X) G fo sm ri uc hp fe (fun S => ?_) (ka'.mono fun γ o g c => (o g c).imp fun _ w => w.2.1) (fun q y o => kj q y ▸ kJ _ y o) ca cb aJ
      (fun y => ⟨fun o => by simpa using kJ f⁻¹ _ o, kJ f y⟩) (fun r y => ?_) S O nc le ?_ ((H _ (h1 S O nc le bl)).mono fun s o a σ b l c y z z' u v =>
        (o a σ b).elim fun d w => (w y z z' u v).1 l c y z z' rfl rfl (w y z z' u v).2)⟩
  · obtain ⟨l, L, k, rfl, a, b, c, d⟩ := fl p Ω Q M C r x h 𝓘 hp fe mc gn S
    exact ⟨l, L, k, rfl, ⟨a, b, c⟩, d⟩
  · convert n1 r _ (mul_mem (inv_mem (m y)) (c3 α xa y)) using 1
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
    ring
  · obtain ⟨l, n, c, bl⟩ := bl
    exact ⟨l, n, c, fun l hl d => (bl l hl d).mono fun m ⟨θ, ψ, t1, t2, al⟩ => ⟨θ, ψ, t1, t2, (H _ al).mono fun s o a σ b l c y z z' u v =>
      (o a σ b).elim fun d w => (w y z z' u v).1 l c y z z' rfl rfl (w y z z' u v).2⟩⟩
end ProPGrothendieck.CurveTowers.A
