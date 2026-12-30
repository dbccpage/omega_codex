import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MovingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.CentreFreeSymmetry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.Main

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem profiniteModuleActionStatement_holds : ProfiniteModuleActionStatement := by
  intro G N _ _ _ _ _ _ a K D Z ψ h ha hK hD hKD hZ he sd x
  by_contra hx
  obtain ⟨V₀, hV₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := N) (isOpen_compl_singleton (x := h x)) (Ne.symm hx)
  let V : Subgroup N := ⨅ z, V₀.toSubgroup.comap (a z).toMonoidHom
  have mV : ∀ y, y ∈ V ↔ ∀ z, a z y ∈ V₀ := fun y => Subgroup.mem_iInf
  have oV : IsOpen (V : Set N) := by
    have : (V : Set N)ᶜ = Prod.snd '' ((fun z : G × N => a z.1 z.2) ⁻¹' (V₀ : Set N)ᶜ) := by
      ext y; simpa using (mV y).not
    exact isClosed_compl_iff.1 (this ▸ ((V₀.isOpen.isClosed_compl.preimage ha).isCompact.image continuous_snd).isClosed)
  have sV : ∀ z y, y ∈ V → a z y ∈ V := fun z y m => (mV _).2 fun w => by simpa using (mV y).1 m (w * z)
  have ca : ∀ z, Continuous (a z) := fun z => ha.comp (Continuous.prodMk_right z)
  let ev : K → (N →* N) →* N := fun y => MonoidHom.eval (h y)
  have zK : ∀ z : Z, z.1.1 ∈ K := fun z => hZ.ge (subset_closure (Subgroup.subset_normalClosure z.2))
  have key : ∀ e ∈ equivariantEndSubgroup a D, (∀ z : Z, e (h ⟨_, zK z⟩) ∈ V) → ∀ y, e (h y) ∈ V := fun e m k y => by
    let i : K →* D := Subgroup.inclusion hKD
    let T := (V.comap (e.comp h.toMonoidHom)).map i
    have : T.Normal := ⟨by
      rintro _ ⟨u, b, rfl⟩ d
      refine ⟨⟨_, hK.conj_mem _ u.2 d⟩, ?_, rfl⟩
      change e (h _) ∈ V
      rw [he d u _ rfl, m.2 _ d.2]; exact sV _ _ b⟩
    have ce : Topology.IsClosedEmbedding i := ⟨Topology.IsEmbedding.inclusion hKD, by
      have : Set.range i = K.subgroupOf D := congrArg SetLike.coe (Subgroup.inclusion_range hKD)
      rw [this, hZ]; exact isClosed_closure⟩
    obtain ⟨u, b, c⟩ : i y ∈ T := closure_minimal (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal (N := T) fun z hz => ⟨_, k ⟨z, hz⟩, rfl⟩))
      (ce.isClosedMap _ ((V.isClosed_of_isOpen oV).preimage (m.1.comp h.continuous))) (hZ.le y.2)
    exact Subgroup.inclusion_injective hKD c ▸ b
  have : Finite (N ⧸ V) := V.quotient_finite_of_isOpen oV
  have r := sd ⟨V, oV⟩ ((⨅ z : Z, V.comap (ev ⟨_, zK z⟩)) ⊓ equivariantEndSubgroup a D) (equivariantEndSubgroup a D) rfl inf_le_right
    (fun e m b => ⟨Subgroup.mem_iInf.2 fun z => b ⟨_, rfl⟩, m⟩) (by
      rw [Subgroup.inf_relIndex_right]
      have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have : (⨅ z : Z, V.comap (ev ⟨_, zK z⟩)).FiniteIndex := Subgroup.finiteIndex_iInf fun z => ⟨by
        rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
      exact Subgroup.FiniteIndex.index_ne_zero) fun e ⟨m1, m2⟩ => ⟨Subgroup.mem_iInf.2 fun z => by
        change a ψ (e (a ψ⁻¹ (h _))) ∈ V
        rw [← he ψ⁻¹ _ ⟨_, hK.conj_mem _ (zK z) ψ⁻¹⟩ rfl]
        exact sV _ _ (key e m2 (Subgroup.mem_iInf.1 m1) _), (ca _).comp (m2.1.comp (ca _)), fun d b y => by
        have := m2.2 _ (hD.conj_mem _ b ψ⁻¹) (a ψ⁻¹ y)
        change a ψ (e (a ψ⁻¹ (a d y))) = a d (a ψ (e (a ψ⁻¹ y)))
        simp only [map_mul, map_inv, inv_inv, MulAut.mul_apply, MulAut.apply_inv_self] at this ⊢
        rw [this, MulAut.apply_inv_self]⟩
  exact hV₀ (by simpa using (mV _).1 (key _ r.2 (Subgroup.mem_iInf.1 r.1) x) 1) rfl
theorem Pp_of_surjective {p : ℕ} {D Q : Type} [Group D] [TopologicalSpace D] [Group Q] [TopologicalSpace Q] (π : D →ₜ* Q) (h : Function.Surjective π) (hD : IsProPGroup₃ p D) : IsProPGroup₃ p Q := fun U =>
  (hD (U.comap π.toMonoidHom π.continuous)).imp fun _ e => (Subgroup.index_comap_of_surjective _ h).symm.trans e
theorem map_cuspidalExtension_rel {D Q : Type} [Group D] [Group Q] {g n : ℕ} (π : D →* Q) (a b : Fin g → D) (c : Fin n → D) : π (CuspidalExtension.rel a b c) = CuspidalExtension.rel (π ∘ a) (π ∘ b) (π ∘ c) := by
  simp [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def]
theorem finitelyManyRelations_holds : FinitelyManyRelations := by
  intro p _ g n F _ _ _ S D _ _ _ t hp ⟨Y, hY⟩ ht
  classical
  choose s hs using ht
  let r := CuspidalExtension.rel (s ∘ S.a) (s ∘ S.b) (s ∘ fun i => S.c i (ofAdd 1))
  have hr : t r = 1 := (map_cuspidalExtension_rel t.toMonoidHom _ _ _).trans (by simpa [Function.comp_def, hs] using S.one)
  have ck : IsClosed (t.toMonoidHom.ker : Set D) := isClosed_singleton.preimage t.continuous
  obtain ⟨Q, _, _, _, π, h1, h2⟩ := exists_profinite_quotient_ker_eq (Subgroup.normalClosure {r}).topologicalClosure (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
  obtain ⟨u, ⟨u1, u2, u3⟩, -⟩ := surfaceGroupBasicProperties_holds.2.1 p g n F S Q (Pp_of_surjective π h1 hp) _ _ _ ((map_cuspidalExtension_rel π.toMonoidHom _ _ _).symm.trans
    (h2.ge (subset_closure (Subgroup.subset_normalClosure rfl))))
  obtain ⟨t', c', e'⟩ := exists_continuous_monoidHom_lift_of_surjective π.toMonoidHom π.continuous h1 t.toMonoidHom t.continuous fun x hx =>
    closure_minimal (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact hr))) ck (h2.le hx)
  have e' : ∀ x, t' (π x) = t x := e'
  have tu : ∀ x, t' (u x) = x := DFunLike.congr_fun (continuous_hom_ext_of_topological_generators (surfaceGroupBasicProperties_holds.1 p g n F S) (t'.comp u.toMonoidHom) (.id _) (c'.comp u.continuous) continuous_id (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [(congrArg t' (u1 i)).trans ((e' _).trans (hs _)), (congrArg t' (u2 i)).trans ((e' _).trans (hs _)), (congrArg t' (u3 i)).trans ((e' _).trans (hs _))]))
  choose w hw using fun y => h1 (u (t y))
  let Z : Finset D := insert r (Y.image fun y => y * (w y)⁻¹)
  refine ⟨Z, Set.Subset.antisymm (fun x hx => ?_) (closure_minimal (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_le_normal fun z hz => ?_)) ck)⟩
  · obtain ⟨Q', _, _, _, π', k1, k2⟩ := exists_profinite_quotient_ker_eq (Subgroup.normalClosure (Z : Set D)).topologicalClosure (Subgroup.is_normal_topologicalClosure _) (Subgroup.isClosed_topologicalClosure _)
    obtain ⟨v, cv, ev⟩ := exists_continuous_monoidHom_lift_of_surjective π.toMonoidHom π.continuous h1 π'.toMonoidHom π'.continuous fun x hx =>
      k2.ge (closure_mono (SetLike.coe_subset_coe.2 (Subgroup.normalClosure_mono (by simp [Z]))) (h2.le hx))
    have dn : Dense (Subgroup.closure (Y : Set D) : Set D) := fun x => hY.le (Subgroup.mem_top x)
    have := DFunLike.congr_fun (continuous_hom_ext_of_topological_generators dn π'.toMonoidHom (v.comp (u.comp t).toMonoidHom) π'.continuous (cv.comp (u.comp t).continuous) fun y hy => by
      have : π' (y * (w y)⁻¹) = 1 := k2.ge (subset_closure (Subgroup.subset_normalClosure (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))))
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this.trans ((ev _).symm.trans (congrArg v (hw y)))) x
    refine k2.le (this.trans ?_)
    change v (u (t x)) = 1
    rw [show t x = 1 from hx, map_one, map_one]
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hr
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
      change t _ = 1
      rw [map_mul, map_inv, ← e' (w y), hw, tu, mul_inv_cancel]
theorem r1_of (fm : NoFinitelyGeneratedStableModule) (en : MapsOverIdentityAreInner) : R1 := by
  intro p _ g n X U A _ _ _ α β hi hs ⟨Y, hY⟩ h
  classical
  obtain ⟨Λ⟩ := degreeFiltration_FI_holds p g n U.P X.F (FilledGroupOfAddedCusp U.A X.hy)
  let L := β.toMonoidHom.ker
  have : CompactSpace L := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage β.continuous).isCompact
  have : Pf L := {}
  have hb : ∀ x : L, β x = 1 := fun x => x.2
  choose u hu using fun x : L => (U.A.N.ex (α x)).1 (by rw [(h x).1, hb, map_one])
  have um : ∀ x y, u (x * y) = u x * u y := fun x y => U.A.N.inj (by simp [hu])
  have uc : Continuous u := (U.A.N.j.continuous.isClosedEmbedding U.A.N.inj).isInducing.continuous_iff.2
    ((α.continuous.comp continuous_subtype_val).congr fun x => (hu x).symm)
  have tg : IsTopologicallyFinitelyGenerated₂ (⊤ : Subgroup L) := ⟨Y.subtype (· ∈ L), (Set.eq_univ_of_forall fun x => by
    rw [closure_subtype]
    erw [← Subgroup.coe_map (f := L.subtype), MonoidHom.map_closure]
    refine closure_mono (SetLike.coe_subset_coe.2 (Subgroup.closure_mono fun y hy => ?_)) (hY.le x.2)
    exact ⟨⟨y, hY.ge (subset_closure (Subgroup.subset_closure hy))⟩, by simpa using hy, rfl⟩).symm⟩
  obtain ⟨d, hd⟩ : ∃ d : X.F, d ≠ 1 := by
    by_contra! c
    have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
    rcases n with _ | n
    · obtain ⟨l, ⟨l1, -⟩, -⟩ := surfaceGroupBasicProperties_holds.2.1 p g 0 X.F X.M.S _ (surfaceGroupBasicProperties_holds.2.2.1 p).2.1 (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel])
      have := l1 ⟨0, by have := X.hy; omega⟩
      rw [c (X.M.S.a _), map_one] at this
      exact zero_ne_one (congrArg toAdd this)
    · simpa using ((unitriangular_CU_holds p g _ X.F X.M.S X.hy).2.2 0).1 ((c (X.M.S.c 0 (ofAdd 1))).trans (c (X.M.S.c 0 1)).symm)
  obtain ⟨c, ci, -⟩ := finiteOrderExponent_CZ_holds p g n X.F X.M.S d X.hy hd
  obtain ⟨q, hq⟩ := U.A.onto (c (ofAdd 1))
  obtain ⟨a, ha⟩ := hs (U.A.N.j q)
  obtain ⟨q', hq'⟩ := (U.A.N.ex (α a)).1 (by rw [(h a).1, ha, Mx_proj_comp_j])
  have e : U.A.φ q' = c (ofAdd 1) := X.M.inj (by rw [← U.A.fj, hq', (h a).2, ha, U.A.fj, hq])
  have k : ∀ j x, u x ∈ Λ.H (j + 1) := fun j => by
    induction j with
    | zero => exact fun x => Λ.one.ge (X.M.inj ((U.A.fj _).symm.trans (by rw [hu, (h x).2, hb, map_one, map_one])))
    | succ j ih =>
      refine fun x => (Λ.ker _ _ (ih x)).2 fun k φ => congrFun (congrFun (fm p X.F L c j (fun x => Λ.pr _ (u x)) ci tg (fun x => Λ.ms _ _ (ih x))
        (fun x y => funext fun k => funext fun φ => by rw [um]; exact Λ.mul _ _ _ _ (ih x) _ (ih y)) (fun k φ => (Λ.lc _ k φ).comp_continuous uc) (fun x => ?_) x) k) φ
      refine ⟨⟨_, (MonoidHom.normal_ker _).conj_mem _ x.2 a⟩, fun k φ ψ hT => ?_⟩
      rw [show u ⟨_, (MonoidHom.normal_ker _).conj_mem _ x.2 a⟩ = (MulAut.conj q').toMonoidHom (u x) from U.A.N.inj (by simp [hu, hq'])]
      refine (Λ.en (MulAut.conj q').toMonoidHom 1 (c (ofAdd 1) * ·) ⟨(lb_in q').continuous, fun z => ⟨q' * z, ?_, by simp [mul_assoc]⟩⟩ _ _ (ih x)).2 k φ ψ (by rw [one_pow]; exact hT)
      exact (map_mul U.A.φ _ _).trans (by rw [e]; rfl)
  obtain ⟨τ, tc, ht⟩ := exists_continuous_monoidHom_lift_of_surjective β.toMonoidHom β.continuous hs α.toMonoidHom α.continuous fun x hx =>
    (hu ⟨x, hx⟩).symm.trans (by rw [Λ.sep _ fun j => Λ.anti j (k j _), map_one])
  have ht : ∀ x, τ (β x) = α x := ht
  obtain ⟨y, -, hy⟩ := en p g n X U ⟨τ, tc⟩ (hs.forall.2 fun x => (congrArg _ (ht x)).trans (h x).1) (hs.forall.2 fun x => (congrArg _ (ht x)).trans (h x).2) hi
  exact ⟨y, fun x => (ht x).symm.trans (hy _)⟩
end ProPGrothendieck.MarkedExtensions₂
