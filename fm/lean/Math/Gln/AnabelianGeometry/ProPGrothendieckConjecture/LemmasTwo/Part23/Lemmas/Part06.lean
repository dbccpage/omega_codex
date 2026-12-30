import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
theorem not_eventually_cy_eq_one {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) g n P E)
    (ch : ∃ σ, ¬ IsOfFinOrder (cy p K Ω σ)) : ¬ ∀ᶠ e in 𝓝 (1 : E), cy p K Ω (X.π e) = 1 := fun h => by
  obtain ⟨σ, hσ⟩ := ch
  obtain ⟨s, hs, so, s1⟩ := mem_nhds_iff.1 h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) so s1
  obtain ⟨e, rfl⟩ := X.surj σ
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  refine hσ (isOfFinOrder_iff_pow_eq_one.2 ⟨U.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, ?_⟩)
  rw [← map_pow, ← map_pow]
  exact hs (hU (Subgroup.pow_index_mem _ e))
theorem lv_of_ab (ab : deepLevelsNoFiniteOrbit) : closedLevelWithoutFiniteOrbit := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X hp hg ch nx ι z hz ke
  have tP : T2Space P := inferInstance
  have hP : ProP p P := fun U o _ => X.S.pro ⟨U, o⟩
  have hM : MarkSys p X.S.a X.S.b fun c => X.S.c c (ofAdd 1) := ⟨Nat.succ_pos _, by omega, X.S.one, X.S.univ⟩
  obtain ⟨Y, i, i', r, t, o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p P g n X.S.a X.S.b _ hp hP hM
  let M : MarkedSurfaceGroups.MarkedGroupWithDouble p := ⟨P, g, n, X.S.a, X.S.b, fun c => X.S.c c (ofAdd 1), fun c => (X.S.c c).toMonoidHom, Y, i, i', r, t, o, hP, hM, fun c => ⟨(X.S.c c).continuous, rfl⟩, db, one⟩
  have eI := sUnion_cuspGroups_eq_sUnion_inertia X.S
  obtain ⟨N', hN'⟩ := SO.M.to_of p M z fun h => hz (eI ▸ (mem_sUnion_in_iff_eq_one_or_mem_cusp _ z).2 (.inr h))
  have em : IsEmbedding (X.j : P → E) := (X.j.continuous.isClosedEmbedding X.inj).isEmbedding
  obtain ⟨κ, hκ⟩ := exists_mulAut_hom_of_conj_stable X.j.toMonoidHom X.inj (MonoidHom.id E) fun e q => (X.ex (e * X.j q * e⁻¹)).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  replace hκ : ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹ := hκ
  have cκ : Continuous fun z : E × P => κ z.1 z.2 := em.isInducing.continuous_iff.2 (((continuous_fst.mul (X.j.continuous.comp continuous_snd)).mul continuous_fst.inv).congr fun z => (hκ _ _).symm)
  have cκe : ∀ e, Continuous (κ e) := fun e => cκ.comp (Continuous.prodMk_right e)
  have kj : ∀ q, κ (X.j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => X.inj (by rw [hκ]; simp)
  obtain ⟨s, hs, so, s0⟩ := mem_nhds_iff.1 (MotivicMarkedExtensions.W.eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (κ ·) hκ)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) so s0
  have nj : X.j.toMonoidHom.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨κ e q, hκ e q⟩⟩
  let R : Subgroup E := X.j.toMonoidHom.range ⊔ U.toSubgroup
  have oR : IsOpen (R : Set E) := Subgroup.isOpen_mono le_sup_right U.isOpen
  have : CompactSpace R := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oR).isCompact
  have : Pf R := {}
  let κ₁ : R →* MulAut P := κ.comp R.subtype
  let χ : R → ℤ_[p]ˣ := fun e => cy p K Ω (X.π e.1)
  have cκ₁ : Continuous fun z : R × P => κ₁ z.1 z.2 := cκ.comp (continuous_subtype_val.prodMap continuous_id)
  have kc : ∀ e, Continuous (κ₁ e) := fun e => cκe e.1
  have bY : ∀ e : R, ∃ τ, M.RaisesMarksToPower (κ₁ e) (χ e) τ := fun e => by
    obtain ⟨_, ⟨d, rfl⟩, u, hu, w⟩ := Subgroup.mem_sup_of_normal_left.1 e.2
    replace w : X.j d * u = e.1 := w
    choose τ hτ using fun c => isConj_iff.1 (hs (hU hu) c)
    have eπ : X.π e.1 = X.π u := by rw [← w, map_mul, (X.ex _).2 ⟨d, rfl⟩, one_mul]
    have ek : κ e.1 = MulAut.conj d * κ u := by rw [← w, map_mul, kj]
    refine ⟨fun c => d * τ c, kc e, fun c => ?_⟩
    show κ e.1 (X.S.c c (ofAdd 1)) = d * τ c * X.S.c c (ofAdd ((cy p K Ω (X.π e.1) : ℤ_[p]ˣ) : ℤ_[p])) * (d * τ c)⁻¹
    rw [ek, MulAut.mul_apply, ← hτ c, eπ, MulAut.conj_apply]
    simp only [mul_inv_rev, mul_assoc]
    rfl
  have kq : TowerLevels₃.IsStableUnderAction κ₁ (⋃₀ MarkedSurfaceGroups.In M.x) := fun e => let ⟨_, h⟩ := bY e; MarkedSurfaceGroups.map_mem_sUnion_In_of_By M h
  have inn : MulAut.conj.range ≤ κ₁.range := by rintro _ ⟨q, rfl⟩; exact ⟨⟨X.j q, Subgroup.mem_sup_left ⟨q, rfl⟩⟩, kj q⟩
  have nt : ¬ ∀ᶠ e : R in 𝓝 1, χ e = 1 := fun h => not_eventually_cy_eq_one X ch (by
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    have h' : ∀ᶠ b in 𝓝 (1 : E), ∀ a : R, a.1 = b → χ a = 1 := h
    filter_upwards [h', oR.mem_nhds R.one_mem] with e a b using a ⟨e, b⟩ rfl)
  obtain ⟨l, le, cr, good⟩ := ab p M R κ₁ χ cκ₁ inn kq bY nt (fun y my ny ob => by
    rw [nhds_subtype_eq_comap, eventually_comap] at ob
    have h' : ∀ᶠ b in 𝓝 (1 : E), ∀ a : R, a.1 = b → ∃ q, κ₁ a y ∈ Cyc (q * y * q⁻¹) := ob
    have mem := nx y (by
      filter_upwards [h', oR.mem_nhds R.one_mem] with e a b
      obtain ⟨q, w⟩ := a ⟨e, b⟩ rfl
      exact ⟨q, _, w, hκ e y⟩)
    rw [eI] at mem
    rcases (mem_sUnion_in_iff_eq_one_or_mem_cusp _ y).1 mem with h | h
    · exact my.1 h
    · exact ny h) N'
  have kO : ∀ e k, κ e k ∈ l.O.toSubgroup ↔ k ∈ l.O.toSubgroup := fun e k => ⟨fun m => by simpa using cr.2 _ (cκe e⁻¹) _ m, cr.2 _ (cκe e) k⟩
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : Pf l.O.toSubgroup := {}
  obtain ⟨e0, he0⟩ := X.S.pro l.O.toOpenSubgroup
  have m0 : l.O.toSubgroup.index ≠ 0 := by
    rw [he0]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have kl : ∀ u : l.O.toSubgroup, u.1 ∈ ⋃₀ MarkedSurfaceGroups.In M.x → l.q u = 1 := fun u hu => l.ker.ge (Subgroup.mem_sInf.2 fun U h => h.2.2.2 hu)
  refine ⟨l.Y, MotivicMarkedExtensions.W.closedSurfaceGroupNoCusps l.Y, l.O.toSubgroup, l.q, ⟨z ^ l.O.toSubgroup.index, Subgroup.pow_index_mem _ z⟩, rfl, rfl, l.O.isOpen, l.con, l.sur, ?_, ⟨?_, ?_⟩, ke_pow X ι _ ke, hN' l le _ _ m0 rfl, ?_⟩
  · filter_upwards [MotivicMarkedExtensions.W.eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (κ ·) hκ] with e w
    choose τ hτ using fun c => isConj_iff.1 (w c)
    have by' : M.RaisesMarksToPower (κ e) (cy p K Ω (X.π e)) τ := ⟨cκe e, fun c => (hτ c).symm⟩
    let σ : l.O.toSubgroup →* l.O.toSubgroup := ((κ e).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun v => (kO e v.1).2 v.2
    have cσ : Continuous σ := ((cκe e).comp continuous_subtype_val).subtype_mk _
    obtain ⟨d, -, hd⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q (l.q.comp σ) l.con l.sur (l.con.comp cσ) fun v o => l.ker.ge (klA σ cσ (J := Subtype.val ⁻¹' ⋃₀ MarkedSurfaceGroups.In M.x) (fun a ha => MarkedSurfaceGroups.map_mem_sUnion_In_of_By M by' a.1 ha) (l.ker.le o))
    have hm := SO.M.levelQuotients_step_holds p M l (κ e) _ τ d by' (kO e) fun u v h => by
      rw [hd u]
      exact congrArg l.q (Subtype.ext h)
    exact ⟨d, ⟨fun i => i.elim0, fun a b _ _ => hm a.toMonoidHom b.toMonoidHom a.continuous b.continuous⟩, fun u => ⟨σ u, hκ e u.1, (hd u).symm⟩⟩
  · rw [eI]
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact (G.mem_sUnion_cuspGroups_iff _).2 (.inl (kl u hu))
    · rcases (G.mem_sUnion_cuspGroups_iff _).1 hw with rfl | ⟨i, -⟩
      · exact ⟨1, (mem_sUnion_in_iff_eq_one_or_mem_cusp _ _).2 (.inl rfl), map_one _⟩
      · exact i.elim0
  · rw [eI]
    exact ker_subset_closure_of_marks (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP l.O.isOpen) l.q (J := Subtype.val ⁻¹' ⋃₀ MarkedSurfaceGroups.In M.x) (fun w hw v => conj_mem_sUnion_inertia₂ X.S hw v.1) l.ker
  · intro x hx
    refine good x ?_
    have hx' : ∀ᶠ e in 𝓝 ((1 : R) : E), ∀ u v : l.O.toSubgroup, X.j v = e * X.j u * e⁻¹ → l.q u = x → ∃ q, l.q v ∈ Cyc (q * x * q⁻¹) := hx
    exact ((continuous_subtype_val.tendsto (1 : R)).eventually hx').mono fun e w u v a b => w u v (by rw [a]; exact hκ e.1 u.1) b
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
