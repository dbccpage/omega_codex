import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MovingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.CentreFreeSymmetry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FibreCuspStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.OpenComplement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.LocalisationAtPlaces

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open NumberField
theorem l3_holds : L3 := by
  intro p _ g n X X' b e h ⟨U⟩
  obtain ⟨W, -⟩ := l2_ad U h
  obtain ⟨E, _, _, _, ⟨A⟩⟩ := movingCusp_DS_holds p g n _ _ _ _ _ _ _ X'.M _ W X.hy e.continuous_toFun e.surjective (l2_z e W)
  exact ⟨⟨U.P, E, A⟩⟩
theorem cusp_statement_holds : NumberFieldTowersExtend := by
  intro p _ g n X K Ω _ _ _ _ _ ρ h1 h2 h3 h4
  have hi : X.HasInfiniteOrderExponent := by
    obtain ⟨v, hv, hp⟩ := gal_place K p
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
    obtain ⟨x, -, hx⟩ := (places_lemma_one_holds p K Ω).2.1 ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩
    obtain ⟨x, rfl⟩ := h2 x
    exact ⟨x, h3 ▸ hx⟩
  have up : ∀ {m} (Y : HyperbolicMarkedExtension p g m) (ρ : Y.B →* Ω ≃ₐ[K] Ω), Continuous ρ → Function.Surjective ρ → Y.χ = (cy p K Ω).comp ρ → CuspidalExtension.Lc Y.M ρ →
      ∃ U : Up Y, CuspidalExtension.Lc U.A.N (ρ.comp Y.M.π.toMonoidHom) := fun Y ρ a b c d => by
    obtain ⟨P, E, _, _, _, _, _, _, A, h⟩ := curve_next_floor_holds p g _ _ _ _ _ Y.M K Ω ρ Y.hy a b c d
    exact ⟨⟨P, E, A⟩, h⟩
  have k : ∀ r Y (t : MovingCuspTower X r Y), ∃ (Z : HyperbolicMarkedExtension p g (n + r)) (ρ : Z.B →* Ω ≃ₐ[K] Ω), (Continuous ρ ∧ Function.Surjective ρ ∧ Z.χ = (cy p K Ω).comp ρ ∧ CuspidalExtension.Lc Z.M ρ) ∧
      Z.HasInfiniteOrderExponent ∧ ∃ b e, IsMarkedExtensionIso₂ Z Y b e := by
    intro r Y t
    induction t with
    | base => exact ⟨X, ρ, ⟨h1, h2, h3, h4⟩, hi, _, _, Is_refl₂⟩
    | up t U ih =>
      obtain ⟨Z, ρ, ⟨a, b, c, d⟩, i, u, e, h⟩ := ih
      obtain ⟨V, l⟩ := up Z ρ a b c d
      obtain ⟨Θ, s, -⟩ := l2_holds p g _ Z _ V U u e i h
      exact ⟨V.fo, ρ.comp Z.M.π.toMonoidHom, ⟨a.comp Z.M.π.continuous, b.comp Z.M.surj, MonoidHom.ext fun x => DFunLike.congr_fun c (Z.M.π x), l⟩, towerProjection_up i V, _, _, s⟩
  refine ⟨hi, fun r Y t => ?_⟩
  obtain ⟨Z, ρ, ⟨a, b, c, d⟩, -, u, e, h⟩ := k r Y t
  exact l3_holds p g _ Z Y u e h ⟨(up Z ρ a b c d).choose⟩
theorem l1_of (uf : MovingCuspBasicProperties) (en : MapsOverIdentityAreInner) (lb : ForgetMiddlePoint) : L1 := by
  intro p _ g n X U V hi
  obtain ⟨σ, W, w1, w2, ⟨w3, w4⟩, w5, w6, w7⟩ := lb p g n X U V hi
  obtain ⟨y, hy⟩ : ∃ y, ∀ t, V.A.φ (W.N.S.c (Fin.last _) (ofAdd t)) = y * U.A.N.S.c (Fin.last n) (ofAdd t) * y⁻¹ := by
    obtain ⟨y, hy⟩ := isConj_iff.1 ((V.A.old (Fin.last n)).trans (V.A.φ.toMonoidHom.map_isConj (w5 _).symm))
    exact ⟨y, fun t => by simpa using map_apply_ofAdd_eq_conj_of_one _ _ V.A.φ.toMonoidHom V.A.φ.continuous 1 y hy.symm t⟩
  have k : ∀ x, U.A.f (σ x) = X.M.j (U.A.φ y) * U.A.N.π x * (X.M.j (U.A.φ y))⁻¹ := fun x => by
    obtain ⟨e, e1, e2, e3⟩ := W.pt x
    rw [w1] at e3; rw [w2] at e1
    have e4 := congrArg V.A.f e3
    simp only [map_mul, map_inv, V.A.fj, hy] at e4
    have b : U.A.N.π (V.A.f e) = U.A.N.π x := (V.A.base e).trans (congrArg _ e1)
    have := (uf p g n X U).2.2.2.1 ((U.A.N.j y)⁻¹ * V.A.f e * U.A.N.j y) (ofAdd 1) _ (by simp) (U.A.N.inj (by
      rw [j_kernelConj]
      refine Eq.trans ?_ ((congrArg (fun z => (U.A.N.j y)⁻¹ * z * U.A.N.j y) e4).trans (by simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]; rfl))
      simp only [mul_assoc, mul_inv_rev, inv_inv]))
    simp only [map_mul, map_inv, Mx_proj_comp_j, U.A.fj, b, inv_one, one_mul, mul_one] at this
    rw [show σ x = W.f e from e2.symm, w7, ← this]; group
  let s := (lb_in (U.A.N.j y)⁻¹).comp σ
  have hs : ∀ x, s x = (U.A.N.j y)⁻¹ * σ x * (U.A.N.j y)⁻¹⁻¹ := fun _ => rfl
  have s1 : ∀ x, U.A.N.π (s x) = U.A.f x := fun x => by simp [hs, Mx_proj_comp_j, w6]
  have s2 : ∀ x, U.A.f (s x) = U.A.N.π x := fun x => by simp only [hs, map_mul, map_inv, U.A.fj, k]; group
  obtain ⟨q, -, hq⟩ := en p g n X U (s.comp s) (fun e => (s1 _).trans (s2 e)) (fun e => (s2 _).trans (s1 e)) hi
  have b2 : Function.Bijective (s ∘ s) := by rw [show s ∘ s = MulAut.conj (U.A.N.j q) from funext hq]; exact MulEquiv.bijective _
  have b : Function.Bijective σ := (Function.Bijective.of_comp_iff' (MulAut.conj (U.A.N.j y)⁻¹).bijective σ).1 ⟨b2.1.of_comp, b2.2.of_comp⟩
  have hχ : ∀ x, X.M.π (U.A.N.π (σ x)) = X.M.π (U.A.N.π x) := fun x => by rw [w6]; exact U.A.base x
  obtain ⟨α, a⟩ := pullbackReduction_XV_holds p g _ _ _ _ _ U.A.N _ _ _ _ _ _ W V.A U.fo.hy U.fo.ct σ.continuous (fun q => b.2 _) (by
    obtain ⟨x, hx⟩ := towerProjection_up (towerProjection_up hi U) V
    obtain ⟨x, rfl⟩ := b.2 x
    exact ⟨x, hx⟩) fun x h => by
      obtain rfl : x = 1 := b.1 (h.trans (map_one σ).symm)
      exact ⟨h, 1, map_one _, map_one _, fun _ => Commute.one_left _⟩
  obtain ⟨⟨m1, m2⟩, Θ, t1, t2, t3⟩ := mapToMovingCusp_holds p g _ U.fo V _ _ _ σ W α a
  obtain ⟨Ξ, x⟩ := exists_continuousMulEquiv_of_bijective_compact Θ.toMonoidHom Θ.continuous (t3 b)
  obtain ⟨u, hu⟩ := exists_continuousMulEquiv_of_bijective_compact σ.toMonoidHom σ.continuous b
  have x : ∀ y, Ξ y = Θ y := x
  have hu : ∀ y, u y = σ y := hu
  refine ⟨u, Ξ, fun z => by rw [hu, w6], ⟨_, fun z => (congrArg _ (hu z)).trans (k z)⟩, ⟨fun z => congrArg X.χ ((congrArg _ (congrArg _ (hu z))).trans (hχ z)),
    fun z => by rw [x, hu]; exact (t1 z).1.trans (by rw [w2]), α, fun z => by rw [x]; exact (t2 z).symm.trans (by rw [w1]), fun i => ?_, fun l m hl hm => ?_⟩,
    fun z => by rw [x, (t1 z).2, w7]⟩
  · obtain ⟨k, c⟩ := w3 i
    exact (m1 k).imp fun _ d => d.trans (α.toMulEquiv.toMonoidHom.map_isConj c)
  · have k : ∀ i, ∃ i' t, IsConj (V.A.N.S.c i' t) ((α : V.P →ₜ* V.P) (W.N.S.c i (ofAdd 1))) := fun i => (m1 i).imp fun _ a => ⟨_, a⟩
    exact (w4 _ _ (l2_kill _ k l hl) (l2_kill _ k m hm)).trans (m2 l m hl hm)
theorem a1_holds : A1 := by
  intro p _ g n X
  obtain ⟨P, _, _, _, ⟨T⟩⟩ := everyTypeOccurs_holds p g (n + 1)
  obtain ⟨F, _, _, _, φ, h1, h2⟩ := exists_profinite_quotient_ker_eq (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)}).topologicalClosure (Subgroup.is_normal_topologicalClosure _)
    (Subgroup.isClosed_topologicalClosure _)
  obtain ⟨S, s1, s2, s3⟩ := quotientRelation_QS_holds p g n P F ⟨T, φ, X.hy, h1, by rw [h2]; rfl⟩
  have un := surfaceGroupBasicProperties_holds.2.1
  obtain ⟨u, ⟨u1, u2, u3⟩, -⟩ := un p g n F S X.F X.M.S.pro _ _ _ X.M.S.one
  obtain ⟨v, ⟨v1, v2, v3⟩, -⟩ := un p g n X.F X.M.S F S.pro _ _ _ S.one
  have e1 : v.comp u = .id _ := (un p g n F S F S.pro _ _ _ S.one).unique (by simp [u1, u2, u3, v1, v2, v3]) (by simp)
  have e2 : u.comp v = .id _ := (un p g n X.F X.M.S X.F X.M.S.pro _ _ _ X.M.S.one).unique (by simp [u1, u2, u3, v1, v2, v3]) (by simp)
  have ui : Function.Injective u := Function.LeftInverse.injective (g := v) fun x => DFunLike.congr_fun e1 x
  refine ⟨P, _, _, ‹_›, ⟨⟨⟨T, .id _, 1, fun _ _ h => h, fun _ => ⟨1, rfl⟩, fun e => ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩, fun e σ h => ?_⟩, X.M.j.comp (u.comp φ), u.comp φ,
    fun _ => rfl, fun e => (Mx_proj_comp_j _ _).trans (map_one _).symm, Function.Surjective.comp (g := u) (fun x => ⟨v x, DFunLike.congr_fun e2 x⟩) h1, ?_, fun i => ?_, fun l m _ _ => ?_,
    fun _ => ⟨1, rfl, map_one _, by simp⟩⟩⟩⟩
  · obtain rfl : σ = fun q => e * q * e⁻¹ := funext h
    exact ⟨fun i => ⟨i, isConj_iff.2 ⟨e, by simp⟩⟩, fun l m _ _ => by simp [ProPSurfaceGroup.om]⟩
  · ext q; exact (map_eq_one_iff u ui).trans (SetLike.ext_iff.1 h2 q)
  · rw [← u3, s3]; rfl
  · simp only [ProPSurfaceGroup.om, ← u1, ← u2, s1, s2]; rfl
theorem movingCuspExists_of_hypothesis (xs : ClopenClassStep) : MovingCuspExists := by
  intro p _ g n X D hF
  obtain ⟨P, _, _, _, ⟨A⟩⟩ := a1_holds p g n X
  obtain ⟨C, Γ, _, _, hC, hI, c1, c2, c3, c4, c5, c6⟩ := gradedQuotients_GX_holds p g n P X.F (FilledGroupOfAddedCusp A X.hy)
  have ac : ∀ f, Continuous fun b : C => b.1.2.1 f := fun f => by
    obtain ⟨q, rfl⟩ := A.onto f
    exact (A.φ.continuous.comp (c1.comp (Continuous.prodMk_left q))).congr fun b => ((hC _).1 b.2).2.1 q
  choose! nx n1 n2 using fun j G => xs p g n X D C _ _ Γ j G hF ⟨c2, ac, c3, c5, c6⟩
  let G₀ : Subgroup (X.E × C) := (((MonoidHom.snd _ _).comp C.subtype).comp (MonoidHom.snd _ _)).eqLocus (((KernelConj X.M).prod (X.χ.comp X.M.π.toMonoidHom)).comp (MonoidHom.fst _ _))
  have m0 : ∀ x, x ∈ G₀ ↔ x.2.1.2.1 = KernelConj X.M x.1 ∧ x.2.1.2.2 = X.χ (X.M.π x.1) := fun x => Prod.ext_iff
  let H : ℕ → Subgroup (X.E × C) := fun j => Nat.rec G₀ nx j
  have hH : ∀ j, IsLiftModuloLevel X Γ (j + 1) (H j) := fun j => by
    induction j with
    | succ j ih => exact n2 j _ ih
    | zero =>
      refine ⟨?_, fun x h => ((m0 x).1 h).symm, fun e => ?_, fun b => (m0 _).trans (Iff.trans (by simp [and_comm]) mem_filtration_one_iff.symm)⟩
      · have : (G₀ : Set (X.E × C)) = (⋂ f, {x | x.2.1.2.1 f = KernelConj X.M x.1 f}) ∩ {x | x.2.1.2.2 = X.χ (X.M.π x.1)} := by
          ext x; simpa [MulEquiv.ext_iff] using m0 x
        exact this ▸ (isClosed_iInter fun f => isClosed_eq ((ac f).comp continuous_snd) (continuous_kernelConj_apply X.M continuous_fst continuous_const)).inter
          (isClosed_eq (c2.comp continuous_snd) (X.ct.comp (X.M.π.continuous.comp continuous_fst)))
      · obtain ⟨β, hβ⟩ := markedAutomorphismsLift_holds p g n P X.F (FilledGroupOfAddedCusp A X.hy) X.M.S (KernelConj X.M e) (X.χ (X.M.π e)) (continuous_kernelConj_apply X.M continuous_const continuous_id) (X.M.mark e _ (j_kernelConj X.M e)) A.old
        exact ⟨⟨_, (hC _).2 hβ⟩, rfl⟩
  let G := ⨅ j, H j
  have : CompactSpace G := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun j => (hH j).1))
  have : Pf G := {}
  let ρ : G →* X.E := (MonoidHom.fst _ _).comp G.subtype
  have hρ : Continuous ρ := continuous_fst.comp continuous_subtype_val
  obtain ⟨Z, _, _, _, A', hZ⟩ := exists_extension_mem_Z_of_conj_cusp A X.hy ρ hρ ((MonoidHom.fst _ _).comp (C.subtype.comp ((MonoidHom.snd _ _).comp G.subtype)))
    (c1.comp ((continuous_snd.comp continuous_subtype_val).prodMap continuous_id)) fun x => by
      have h1 := (hC _).1 x.1.2.2
      have h2 : x.1.2.1.2 = (KernelConj X.M x.1.1, X.χ (X.M.π x.1.1)) := Subgroup.mem_iInf.1 x.2 0
      change (FilledGroupOfAddedCusp A X.hy).IsLastCuspAutomorphism (x.1.2.1.1, KernelConj X.M x.1.1, X.χ (X.M.π x.1.1))
      rw [← h2]; exact h1
  obtain ⟨E', _, _, _, ⟨h⟩⟩ := movingCusp_DS_holds p g n _ _ _ G P Z _ X.M ρ A' X.hy hρ (fun e => by
    have hc : ∀ j, IsClosed {b | (e, b) ∈ H j} := fun j => (hH j).1.preimage (Continuous.prodMk_right e)
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => {b | (e, b) ∈ H j})
      (fun j b hb => n1 j _ (hH j) hb) (fun j => (hH j).2.2.1 e) (hc 0).isCompact hc
    exact ⟨⟨(e, b), Subgroup.mem_iInf.2 fun j => Set.mem_iInter.1 hb j⟩, rfl⟩) (by
    rintro ⟨⟨e, b⟩, hx⟩ (rfl : e = 1)
    obtain ⟨t, ht⟩ := (hI b).1 fun j => Γ.anti j (((hH j).2.2.2 b).1 (Subgroup.mem_iInf.1 hx j))
    exact hZ _ t rfl (congrArg Prod.fst ht))
  exact ⟨⟨P, E', h⟩⟩
end ProPGrothendieck.MarkedExtensions₂
