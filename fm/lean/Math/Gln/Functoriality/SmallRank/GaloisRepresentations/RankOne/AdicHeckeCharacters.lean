import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime]
section
variable {k : Type} [Field k] [NumberField k]
def Pos (x : ({w : InfinitePlace k // w.IsReal} → ℝˣ) × ({w : InfinitePlace k // w.IsComplex} → ℂˣ)) : Prop :=
  ∀ w, 0 < (x.1 w : ℝ)
theorem cptU : IsCompact {c : (FiniteAdeleRing (𝓞 k) k)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
theorem cov : ∃ C : Set (IdeleGroup₄ k), IsCompact C ∧
    ∀ a, ∃ c ∈ C, ∃ u x, Pos x ∧ a = c * (principalIdele₄ k u * (x, 1)) := by
  obtain ⟨X, hX⟩ := ClassFieldsTheory.B.idele_fin' (E := k)
  have f : (Set.univ.pi fun _ : {w : InfinitePlace k // w.IsReal} => ({1, -1} : Set ℝˣ)).Finite :=
    Set.Finite.pi fun _ => Set.toFinite _
  refine ⟨_, ((cptU.prod X.finite_toSet.isCompact).prod f.isCompact).image
    (f := fun p => (((p.2, 1), p.1.1 * p.1.2) : IdeleGroup₄ k)) (by fun_prop), fun a => ?_⟩
  obtain ⟨z, hz, u, e⟩ := hX a.2
  let y := (principalIdele₄ k u).1⁻¹ * a.1
  let s : {w : InfinitePlace k // w.IsReal} → ℝˣ := fun w => if 0 < (y.1 w : ℝ) then 1 else -1
  refine ⟨_, ⟨((_, z), s), ⟨⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, fun w _ => ?_⟩, rfl⟩, u, (s, 1)⁻¹ * y,
    fun w => ?_, Prod.ext (by
      show a.1 = (s, 1) * ((principalIdele₄ k u).1 * ((s, 1)⁻¹ * ((principalIdele₄ k u).1⁻¹ * a.1)))
      rw [mul_left_comm (principalIdele₄ k u).1, mul_inv_cancel_left, mul_inv_cancel_left]) ?_⟩
  · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
  · simp only [s]; split_ifs <;> simp
  · change 0 < (((s w)⁻¹ * y.1 w : ℝˣ) : ℝ)
    simp only [s]; split_ifs with h
    · simpa using h
    · simpa using (not_lt.1 h).lt_of_ne (y.1 w).ne_zero
  · change a.2 = _ * z * (FiniteAdeleRing.unitEmbedding (𝓞 k) k u * 1)
    simp [mul_comm, mul_left_comm]
theorem open_ker {ν : IdeleGroup₄ k →* ℂˣ} (h : Continuous ν) (e : ∀ x, Pos x → ν (x, 1) = 1) : ∀ᶠ x in 𝓝 1, ν x = 1 := by
  let U : Subgroup (FiniteAdeleRing (𝓞 k) k)ˣ := (IdelesUnitOutside₂ ∅).comap (MonoidHom.inr _ _)
  have ci : Continuous (MonoidHom.inr _ _ : (FiniteAdeleRing (𝓞 k) k)ˣ →* IdeleGroup₄ k) := continuous_const.prodMk continuous_id
  have o : IsOpen (U : Set (FiniteAdeleRing (𝓞 k) k)ˣ) := (isOpen_idelesUnitOutside ∅).preimage ci
  have : T2Space (FiniteAdeleRing (𝓞 k) k) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (cptU.of_isClosed_subset (U.isClosed_of_isOpen o)
    fun c hc => ⟨fun v => (mem_idelesUnitOutside₂.1 hc v id).le, fun v => (mem_idelesUnitOutside₂.1 (U.inv_mem hc) v id).le⟩)
  have : TotallyDisconnectedSpace U := ⟨isTotallyDisconnected_of_image
    (f := fun (c : U) (v : HeightOneSpectrum (𝓞 k)) => c.1.val v)
    (continuous_pi fun v => (RestrictedProduct.continuous_eval v).comp
      (Units.continuous_val.comp continuous_subtype_val)).continuousOn
    (fun a b e => Subtype.ext (Units.ext (FiniteAdeleRing.ext _ (congrFun e))))
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨W, w1, w2, w3⟩ := compact_exists_isClopen_in_isOpen (x := (1 : U))
    (U := {c | ‖(ν (1, c.1) : ℂ) - 1‖ < 1 / 2}) (isOpen_lt (by fun_prop) continuous_const) (by
      simp [show ((1, 1) : IdeleGroup₄ k) = 1 from rfl])
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one w1 w2
  have h1 : ∀ᶠ y : (FiniteAdeleRing (𝓞 k) k)ˣ in 𝓝 1, ν (1, y) = 1 := by
    refine mem_of_superset ((o.isOpenMap_subtype_val _ N.isOpen).mem_nhds ⟨1, N.toSubgroup.one_mem, rfl⟩) ?_
    rintro _ ⟨c, hc, rfl⟩
    refine Units.ext (no_small fun m => ?_)
    have := w3 (hN (N.toSubgroup.pow_mem hc m))
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    simpa using this
  have h2 : ∀ᶠ x : IdeleGroup₄ k in 𝓝 1, Pos x.1 := eventually_all.2 fun w =>
    (isOpen_lt continuous_const (f := fun _ => (0 : ℝ)) (g := fun x : IdeleGroup₄ k => (x.1.1 w : ℝ)) (by fun_prop)).mem_nhds
      (by simp)
  filter_upwards [continuous_snd.continuousAt.eventually h1, h2] with x a b
  rw [show x = (x.1, 1) * (1, x.2) by simp, map_mul, a, e _ b, mul_one]
end
variable {k : Fld} [NumberField k]
theorem phi_inf (hc : CFT) {x} (h : Pos x) : globalArtinMap₂ k (x, 1) = 1 := by
  obtain ⟨-, -, h1, h2⟩ := globalArtinMap_spec₂ hc.gr k
  obtain ⟨x, z⟩ := x
  let i : ({w : InfinitePlace k // w.IsReal} → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  rw [show (((x, z), 1) : IdeleGroup₄ k) = i x * ((1, z), 1) by simp [i], map_mul, h2, mul_one,
    ← Finset.univ_prod_mulSingle x, map_prod, map_prod]
  exact Finset.prod_eq_one fun v _ => (h1 v _).1 (h v)
theorem phi_surj (hc : CFT) (g : Gal k) : ∃ a, globalArtinMap₂ k a = toAb g := by
  obtain ⟨C, c1, c2⟩ := cov (k := k)
  obtain ⟨a, -, e⟩ := dense_phi hc (c1.image (globalArtinMap_spec₂ hc.gr k).1).isClosed (fun a => by
    obtain ⟨c, hc', u, x, p, rfl⟩ := c2 a
    exact ⟨c, hc', by rw [map_mul, map_mul, phi_inf hc p, (hc.gr k).2.1, mul_one, mul_one]⟩) g
  exact ⟨a, e⟩
theorem gal_of (hc : CFT) (μ : IdeleGroup₄ k →* (Ql l)ˣ) (h : Continuous μ)
    (h1 : ∀ u, μ (principalIdele₄ k u) = 1) (h2 : ∀ x, Pos x → μ (x, 1) = 1) :
    ∃ θ : Gal k →* (Ql l)ˣ, Continuous θ ∧ hecke k θ = μ := by
  obtain ⟨C, c1, c2⟩ := cov (k := k)
  have key : ∀ s ∈ 𝓝 (1 : (Ql l)ˣ), ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ a (g : Gal k), globalArtinMap₂ k a = toAb g → (g : G) ∈ Gal N → (μ a)⁻¹ ∈ s := fun s hs => by
    obtain ⟨B, b1, b2⟩ := small_sub hs
    let W := B.comap μ
    have o : IsOpen (W : Set (IdeleGroup₄ k)) := b1.preimage h
    have := QuotientGroup.discreteTopology o
    have : Finite (IdeleGroup₄ k ⧸ W) := Set.finite_univ_iff.1
      ((c1.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q _ => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨c, hc', u, x, p, rfl⟩ := c2 a
        exact ⟨c, hc', QuotientGroup.eq.2 (by simp [W, h1, h2 _ p])⟩)
    obtain ⟨χ, N, hN, e1, -, e2, -⟩ := exists_gal (k := k) (A := IdeleGroup₄ k ⧸ W) (hecke' hc weil) (QuotientGroup.mk' W)
      ((QuotientGroup.ker_mk' W).symm ▸ o)
      fun u => (QuotientGroup.eq_one_iff (N := W) (principalIdele₄ k u)).2 (by simp [W, h1])
    refine ⟨N, hN, fun a g e hg => b2 (inv_mem ?_)⟩
    have := e2 a g e
    rw [e1 g hg, inv_one] at this
    exact (QuotientGroup.eq_one_iff (N := W) a).1 this
  have k1 : ∀ a b, globalArtinMap₂ k a = globalArtinMap₂ k b → μ a = μ b := fun a b e => by
    by_contra hn
    obtain ⟨N, -, hN⟩ := key {(μ a)⁻¹ * μ b}ᶜ (isOpen_compl_singleton.mem_nhds
      fun e => hn (inv_mul_eq_one.1 (Eq.symm e)))
    exact hN (b⁻¹ * a) 1 (by simp [e, toAb_one]) (one_mem _) (by simp)
  choose a ha using phi_surj (k := k) hc
  refine ⟨MonoidHom.mk' (fun g => (μ (a g))⁻¹) fun s t => ?_, continuous_of_continuousAt_one _ fun s hs => ?_,
    hecke_eq fun b g eb => ?_⟩
  · rw [← mul_inv, ← map_mul, k1 _ (a s * a t) (by rw [map_mul, ha, ha, ha]; rfl)]
  · rw [map_one] at hs
    obtain ⟨N, _, hN⟩ := key s hs
    exact Filter.mem_map.2 (mem_of_superset (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds
      (one_mem (Gal N))) fun g hg => hN _ g (ha g) hg)
  · exact (k1 _ _ (eb.trans (ha g).symm)).trans (inv_inv _).symm
theorem lAt_cont (σ : k →+* Ql l) : Continuous (lAt σ) :=
  (Continuous.units_map _ (exists_ellAdicCharacterLocal σ).choose_spec.choose_spec.1).comp (continuous_ideleComponent₄ _)
theorem ideleEmbedding_eq (v) (b) : AutomorphicRepresentationsGL.localIdeleEmbedding₂ (K := k) v b = atF v b :=
  R.eq_of_isLocalIdeleAtFinitePlace ⟨rfl, AutomorphicRepresentationsGL.ev_update_self _ 1 _, fun w hw => AutomorphicRepresentationsGL.ev_update_ne hw 1 _⟩ (localIdele_spec v b)
theorem iAt_re (v : AutomorphicRepresentationsGL.RP k) (τ : k →+* ℂ) : (archimedeanComponentAt τ (((Pi.mulSingle v (-1), 1), 1) : IdeleGroup₄ k) : ℂ) =
    if τ = v.1.embedding then -1 else 1 := by
  unfold archimedeanComponentAt
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [dif_pos h]
    change (((Pi.mulSingle v (-1) : AutomorphicRepresentationsGL.RP k → ℝˣ) ⟨_, h⟩ : ℝ) : ℂ) = _
    by_cases e : τ = v.1.embedding
    · rw [if_pos e, show (⟨_, h⟩ : AutomorphicRepresentationsGL.RP k) = v from Subtype.ext (by simp [e])]; simp
    · rw [if_neg e, Pi.mulSingle_eq_of_ne]; simp
      rintro rfl
      exact e (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h)).symm
  · rw [dif_neg h, if_neg (show ¬ τ = v.1.embedding by rintro rfl; exact h (by simpa using v.2))]
    simp
open AutomorphicRepresentationsGL in
theorem rChar (χ : Hecke k) (a) (h : Alg χ a) (ι : Ql l ≃+* ℂ) : ∃ ν, IsRChar ι χ a ν := by
  let ν0 : IdeleGroup₄ k →* ℂˣ := χ.χ * ∏ τ, archimedeanComponentAt τ ^ a τ
  have e0 : ∀ x, ν0 x = χ.χ x * ∏ τ, archimedeanComponentAt τ x ^ a τ := fun x => by simp [ν0]
  have c0 : Continuous ν0 := by
    rw [show ⇑ν0 = _ from funext e0]
    exact χ.cont.mul (continuous_finsetProd _ fun τ _ => (iAt_cont τ).zpow _)
  have p0 : ∀ x, Pos x → ν0 (x, 1) = 1 := fun x p => by
    rw [e0, h (x, 1) rfl p, ← Finset.prod_mul_distrib]; simp
  let ν1 : IdeleGroup₄ k →* (Ql l)ˣ := (Units.map ι.symm.toRingHom.toMonoidHom).comp ν0
  let μ : IdeleGroup₄ k →* (Ql l)ˣ := ν1 * ∏ τ : k →+* ℂ, lAt (ι.symm.toRingHom.comp τ) ^ (-a τ)
  have e1 : ∀ x, μ x = ν1 x * ∏ τ : k →+* ℂ, lAt (ι.symm.toRingHom.comp τ) x ^ (-a τ) := fun x => by simp [μ]
  have e2 : ∀ x, (μ x : Ql l) = ι.symm (χ.χ x * ∏ τ, (archimedeanComponentAt τ x : ℂ) ^ a τ) *
      ∏ τ : k →+* ℂ, (lAt (ι.symm.toRingHom.comp τ) x : Ql l) ^ (-a τ) := fun x => by simp [e1, ν1, e0]
  obtain ⟨θ, t1, t2⟩ := gal_of ClassFieldsTheory.classFieldTheory_of_reciprocity μ (by
    rw [show ⇑μ = _ from funext e1]
    exact (cont_of_ker ν1 (open_ker c0 p0) fun x hx => by
      simp [ν1, show ν0 x = 1 from hx]).mul (continuous_finsetProd _ fun τ _ => (lAt_cont _).zpow _))
    (fun u => Units.ext (by
      rw [e2, show χ.χ (principalIdele₄ k u) = 1 from χ.triv u]
      simp only [archimedeanComponentAt_principal, lAt_principal, Units.val_one, one_mul, map_prod, map_zpow₀, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun τ _ => by
        rw [zpow_neg]; exact mul_inv_cancel₀ (zpow_ne_zero _ (by simp))))
    fun x p => by simp [e1, ν1, p0 x p, lAt_inf]
  obtain ⟨ν, n1, n2⟩ := ofH t1
  have lc : ∀ P hP (w : (ptk k P hP).W), ((ν w : Ol l) : Ql l) = ι.symm (χ.loc _ (weilReciprocityMap (ptk k P hP) w)) *
      ∏ τ : k →+* ℂ, (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) w)) : Ql l) ^ (-a τ) :=
    fun P hP w => by
      have m := ((weil.le (ptk k P hP)).2 w.2).2
      have := loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity t1 (ptk k P hP).v P hP (ptk k P hP).ov w
      rw [t2, ext1_mem _ m, ← n2] at this
      refine (congrArg Units.val this).symm.trans ((e2 _).trans ?_)
      simp only [iAt_fin _ (localIdele_fst₃ _ _), Hecke.loc_apply, ideleEmbedding_eq]
      simp; rfl
  refine ⟨ν, n1, ⟨⟨fun s hs t ht => by simp [n1.1 s hs t ht], ?_, ?_⟩, fun P hP hl w => ?_⟩, lc, fun v c hc => ?_⟩
  · exact congrArg Units.val ((n2 1).trans (map_one θ))
  · exact continuousOn_iff_continuous_restrict.2 ((Units.continuous_val.comp t1).congr
      fun g => (congrArg Units.val (n2 g)).symm)
  · beta_reduce
    rw [lc, Finset.prod_eq_one fun τ _ => by
      rw [ideleEmbedding_eq, embeddingCharacter_localIdele_eq_one_of_not_mem (k := k) _ (mt (mem_over (ptk k P hP).ov).2 hl), Units.val_one, one_zpow]]
    simp
  · have m : c ∈ Gal k := by
      obtain ⟨φ, f1, f2⟩ := hc
      exact mem_Gal.2 fun x hx => φ.injective ((f2 x).trans
        (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1 (f1 ▸ v.2)) ⟨x, hx⟩))
    have := ((hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k t1).1 v (-1)).2 (by simp) ⟨c, m⟩ hc
    rw [t2, ← n2] at this
    rw [← coe_integralUnit_inclusion, ← this, e2]
    simp only [lAt_inf, iAt_re]
    rw [Finset.prod_eq_single v.1.embedding (fun τ _ e => by simp [e]) (by simp)]
    simp; exact .inl rfl
end LocalCoefficients.Gal
