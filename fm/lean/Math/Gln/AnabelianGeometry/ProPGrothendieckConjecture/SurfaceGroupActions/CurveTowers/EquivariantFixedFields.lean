import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceAndFreeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_antitone_characteristic_openNormal_basis (h : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) : ∃ C : ℕ → OpenNormalSubgroup Q, Antitone C ∧ (∀ n (c : MulAut Q), Continuous c → ∀ x ∈ C n, c x ∈ C n) ∧ ∀ U : OpenSubgroup Q, ∃ n, (C n).toSubgroup ≤ U := by
  obtain ⟨s, hs⟩ := h
  let H := fun m => {t : Q →* Equiv.Perm (Fin m) // IsLocallyConstant t}
  have fin : ∀ m, Finite (H m) := fun m => Finite.of_injective (fun t (x : s) => t.1 x) fun t t' e => Subtype.ext (MonoidHom.ext fun x =>
    (hs.le.trans (Subgroup.topologicalClosure_minimal _ (t := t.1.eqLocus t'.1) ((Subgroup.closure_le _).2 fun y hy => congrFun e ⟨y, hy⟩)
      ⟨t.2.prodMk t'.2 {z | z.1 ≠ z.2}⟩)) trivial)
  have ex : ∀ n : ℕ, ∃ C : OpenNormalSubgroup Q, ∀ x, x ∈ C ↔ ∀ m ≤ n, ∀ t : H m, x ∈ t.1.ker := fun n => by
    have o : IsOpen ((⨅ q : Σ m : Fin (n + 1), H m, q.2.1.ker : Subgroup Q) : Set Q) := by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2.2 {1}
    exact ⟨⟨⟨_, o⟩, Subgroup.normal_iInf_normal fun _ => inferInstance⟩, fun x => Subgroup.mem_iInf.trans ⟨fun h m a t => h ⟨⟨m, by omega⟩, t⟩, fun h q => h q.1 q.1.is_le q.2⟩⟩
  choose C hC using ex
  refine ⟨C, fun a b l x hx => (hC a x).2 fun m e => (hC b x).1 hx m (e.trans l), fun n c hc x hx => (hC n _).2 fun m e t => (hC n x).1 hx m e ⟨t.1.comp c.toMonoidHom, t.2.comp_continuous hc⟩, fun U => ?_⟩
  · have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
    let t := (Finite.equivFin (Q ⧸ U.toSubgroup)).permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q (Q ⧸ U.toSubgroup))
    have k : t.ker = U.toSubgroup.normalCore := by rw [Subgroup.normalCore_eq_ker]; ext x; simp [t]
    have o : IsOpen (t.ker : Set Q) := k ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
    refine ⟨_, fun x hx => Subgroup.normalCore_le _ (k.le ((hC _ x).1 hx _ le_rfl ⟨t, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_⟩))⟩
    filter_upwards [(o.preimage (continuous_const_mul y⁻¹)).mem_nhds (show y⁻¹ * y ∈ t.ker by simp)] with z hz
    have : t (y⁻¹ * z) = 1 := hz
    rwa [map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem tg_top_and_center_trivial_of_ty {P : Set ℕ} {T : BranchedGaloisCover k Q} (h : TowerHasGroupType p P T) : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ ∀ d : Q, (∀ v, d * v = v * d) → d = 1 := by
  have := h.elim (fun ⟨g, a, b, s, _⟩ => OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p P Q ⟨s.1, s.2.1, s.2.2.2⟩ (.inl ⟨g, a, b, s.2.2.1⟩)) fun ⟨r, s, _⟩ => OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p P Q ⟨s.1, s.2.1, s.2.2.2⟩ (.inr ⟨r, s.2.2.1⟩)
  exact ⟨this.1, fun d hd => this.2.2.1 ⊤ d fun v _ => hd v⟩
omit [IsTopologicalGroup Q] [T2Space Q] [TotallyDisconnectedSpace Q] [CharZero k] [IsAlgClosed k] in
theorem continuous_action_of_isGaloisExtensionBy {F E : Type} [Field F] [Algebra F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} {κ} (h : IsGaloisExtensionBy j π κ) (e : E) : Continuous (κ e) :=
  (h.1.isClosedEmbedding h.2.1).isInducing.continuous_iff.2 (((continuous_const.mul h.1).mul continuous_const).congr fun q => (h.2.2.2.2.2 e q).symm)
end
section
variable {k L L' Q : Type} [Field k] [Field L] [Algebra k L] [Field L'] [Algebra k L'] [Group Q] {af : Q →* RingAut L} {af' : Q →* RingAut L'}
theorem mem_fx_iff (h : ∀ d c, af d (algebraMap k L c) = algebraMap k L c) {V : Subgroup Q} {z : L} : z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z :=
  ⟨fun m d hd => (adjoin_le_iff.2 fun _ hy => hy d hd : fx k af V ≤ (RingHom.eqLocusField (af d : L →+* L) (.id L)).toIntermediateField (h d)) m, fun m => subset_adjoin _ _ m⟩
def fixedFieldRestriction₂ (h : ∀ d c, af d (algebraMap k L c) = algebraMap k L c) (θ : L →ₐ[k] L') (e : ∀ d z, θ (af d z) = af' d (θ z)) (V : Subgroup Q) : fx k af V →ₐ[k] fx k af' V :=
  (θ.comp (fx k af V).val).codRestrict (fx k af' V).toSubalgebra fun z => subset_adjoin _ _ fun d hd => (e d z).symm.trans (congrArg θ ((mem_fx_iff h).1 z.2 d hd))
variable [CharZero k] [IsAlgClosed k]
theorem gn_iff_of_surjective {n : ℕ} (θ : L →ₐ[k] L') (s : Function.Surjective θ) : IsFunctionFieldOfGenus k L n ↔ IsFunctionFieldOfGenus k L' n :=
  have e := AlgEquiv.ofBijective θ ⟨θ.injective, s⟩
  ⟨fun h => ((genusBasicProperties_holds k L L' n h).1 (.refl k) e e.commutes n).2 rfl, fun h => ((genusBasicProperties_holds k L' L n h).1 (.refl k) e.symm e.symm.commutes n).2 rfl⟩
theorem surjective_of_gn_of_two_le {n : ℕ} (θ : L →ₐ[k] L') (h : IsFunctionFieldOfGenus k L n) (h' : IsFunctionFieldOfGenus k L' n) (l : 2 ≤ n) : Function.Surjective θ := by
  obtain ⟨m, -, a, b⟩ := (genusBasicProperties_holds k L' L n h').2 θ fun e => by
    obtain ⟨_, _, _, -⟩ := h
    obtain ⟨c, hc⟩ := mem_bot.1 (e.le ⟨algebraMap (RatFunc k) L RatFunc.X, rfl⟩)
    have : algebraMap k (RatFunc k) c = RatFunc.X := (algebraMap (RatFunc k) L).injective (θ.injective (by rw [← IsScalarTower.algebraMap_apply]; exact (θ.commutes c).trans hc))
    exact RatFunc.transcendental_X (this ▸ isAlgebraic_algebraMap c)
  obtain rfl := ((genusBasicProperties_holds k L L n h).1 (.refl k) (.refl L) (fun _ => rfl) m).1 a
  exact b l rfl
end
theorem induces_conj_id_of_acts_trivially {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {J : Set Q} {l : ProPLevel p J} {T : BranchedGaloisCover k l.Y.Q} {af} (h : l.ActsOnLevelTower T af) {d : Q} (e : af d = 1) :
    l.In (MulAut.conj d) id := fun u v hv => T.inj (by rw [id, ← h.2.2, ← h.2.2, hv, MulAut.conj_apply, map_mul, map_mul, map_inv, e]; simp)
theorem levelsBind_of_towerHasLevels : EqualGenusEqualRamification → TowerConstantsTransfer → TowerHasLevels → StableLevelSequenceStatement → UnionOfFieldChain → LevelsBind := by
  intro cm gu lv xt lm p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex P k₀ _ _ _ T₀ h0 ty kp on
  have le := lv p k₀ Q hp h0 P T₀ ty
  have G := gu p k Q hp hk k₀ T₀ h0 le
  obtain ⟨C, c1, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis (tg_top_and_center_trivial_of_ty ty).1
  obtain ⟨N, hN⟩ := le.1
  obtain ⟨n0, hn⟩ := c3 N.toOpenSubgroup
  choose l hl using fun n => hN (C (n + n0)) fun x hx => hn (c1 (Nat.le_add_left _ _) hx)
  have ko : ∀ n, IsStableUnderAction κ (l n).O := fun n e => hl n ▸ c2 _ _ (continuous_action_of_isGaloisExtensionBy ex e)
  have an : ∀ m n, m ≤ n → (l n).O ≤ (l m).O := fun m n a => by rw [hl, hl]; exact c1 (by omega)
  have cf : ∀ U : OpenSubgroup Q, ∃ n, (l n).O.toSubgroup ≤ U := fun U => (c3 U).imp fun n a x hx => a (c1 (Nat.le_add_right n n0) (hl n ▸ hx))
  choose T hT using fun n => on (l n) (ko n)
  obtain ⟨Φ, θ, h⟩ := xt p k Q hp hk F E j π κ sp ex _ l T kp fun n => ⟨ko n, an _ _ n.le_succ, hT n⟩
  obtain ⟨L, _, _, Ψ, i, i1, i2⟩ := lm k E _ Φ θ fun n => (h n).2.2
  have fi : ∀ n z e, Ψ e (i n z) = i n z ↔ Φ n e z = z := fun n z e => by rw [← (i1 n z).2]; exact (i n).injective.eq_iff
  have sl : IsSmoothSemilinearAction₂ π Ψ := ⟨fun e c => by rw [← (i 0).commutes, ← (i1 0 _).2, (h 0).1.1, (i 0).commutes], fun y => by obtain ⟨n, z, rfl⟩ := i2 y; simp only [fi]; exact (h n).1.2 z⟩
  have li : ProfiniteSurfaceGroupLocal.Lin k (Ψ.comp j) := ⟨fun d c => by rw [← (i 0).commutes]; exact (fi 0 _ _).2 ((h 0).2.1.2.1 d c), fun z => (sl.2 z).preimage ex.1⟩
  have ij : Function.Injective (Ψ.comp j) := (injective_iff_map_eq_one _).2 fun d hd => by
    by_contra n
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := d)) (Ne.symm n)
    obtain ⟨m, hm⟩ := cf U.toOpenSubgroup
    obtain ⟨u, rfl, -⟩ := (G (l m)).1 d (induces_conj_id_of_acts_trivially (h m).2.1 (RingEquiv.ext fun z => (fi m z _).1 (RingEquiv.congr_fun hd _)))
    exact hU (hm u.2) rfl
  have dn : ∀ n m z, (∀ d ∈ (l n).O, Φ m (j d) z = z) → ∃ w, i n w = i m z := fun n m => by
    rcases le_total m n with a | a
    · rintro z -
      induction n, a using Nat.le_induction with
      | base => exact ⟨z, rfl⟩
      | succ n a ih => exact ih.elim fun w hw => ⟨θ n w, (i1 n w).1.trans hw⟩
    · induction m, a using Nat.le_induction with
      | base => exact fun z _ => ⟨z, rfl⟩
      | succ m a ih =>
        intro z hz
        obtain ⟨w, hw⟩ := surjective_of_gn_of_two_le (fixedFieldRestriction₂ (h m).2.1.2.1 (θ m) (fun d => (h m).2.2 (j d)) (l m).O.toSubgroup) ((G _).2.2 _ _ _ _ (h m).2.1 le_rfl (G _).2.1)
          ((G _).2.2 _ _ _ _ (h (m + 1)).2.1 (an _ _ m.le_succ) (G _).2.1) (l m).Y.sf.1 ⟨z, subset_adjoin _ _ fun d hd => hz d (an _ _ a hd)⟩
        obtain rfl : θ m w = z := congrArg Subtype.val hw
        rw [(i1 m _).1]
        exact ih w fun d hd => (θ m).injective (((h m).2.2 _ _).trans (hz d hd))
  have gn : ∀ (U : OpenSubgroup Q) n, IsFunctionFieldOfGenus k₀ (fx k₀ T₀.af U) n → IsFunctionFieldOfGenus k (fx k (Ψ.comp j) U) n := fun U g a => by
    obtain ⟨n, b⟩ := cf U
    refine (gn_iff_of_surjective (fixedFieldRestriction₂ (h n).2.1.2.1 (i n) (fun d z => (i1 n z).2 (j d)) U) fun y => ?_).1 ((G _).2.2 _ _ _ _ (h n).2.1 b a)
    obtain ⟨m, z, e⟩ := i2 y
    have f := (mem_fx_iff li.1).1 y.2
    obtain ⟨w, hw⟩ := dn n m z fun d hd => (fi m z _).1 (e ▸ f d (b hd))
    exact ⟨⟨w, subset_adjoin _ _ fun d hd => (fi n w _).1 (by rw [hw, e]; exact f d hd)⟩, Subtype.ext (hw.trans e)⟩
  obtain ⟨r1, r2⟩ := cm p k Q hp hk k₀ L T₀ _ li ij gn
  refine ⟨⟨L, _, li, ij, T₀.curveCondition.imp (gn ⊤), T₀.ram.elim fun S a => (r1 S a).imp fun _ b => b.2⟩, Ψ, ?_, r2, sl, rfl⟩
  rcases ty with ⟨g, a, b, s, f⟩ | ⟨r, s, n, S, a, b, c, d⟩
  · obtain ⟨S, c, d⟩ := r1 ∅ fun O x n m => absurd (f.2 O x m) n
    obtain rfl := Finset.card_eq_zero.1 c
    exact .inl ⟨g, a, b, s, gn ⊤ g f.1, fun O x m => by_contra fun n => by simpa using d O x n m⟩
  · obtain ⟨S', e, f⟩ := r1 S d
    exact .inr ⟨r, s, n, S', gn ⊤ n a, Finset.card_pos.1 (e ▸ b.card_pos), e ▸ c, f⟩
end ProPGrothendieck.TowerLevels₃
