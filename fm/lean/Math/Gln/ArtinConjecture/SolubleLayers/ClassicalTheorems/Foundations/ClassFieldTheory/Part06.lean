import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part05
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 IsDedekindDomain NumberField WithZero WeilGroupLocal.F
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace A
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
lemma val_eq {f : AdicCompletionAt v →+* AdicCompletionAt w} (hf : IsCompletionExtension c f) (h : WeilGroupLocal.F.Ov c v w) (hs : Function.Surjective f) (a) :
    Valued.v (f a) = Valued.v a := by
  obtain ⟨e, -, he⟩ := hf.val h
  obtain ⟨π, hπ⟩ := ex_pi w
  obtain ⟨b, hb⟩ := hs π
  have b0 : b ≠ 0 := by rintro rfl; exact π.ne_zero (hb.symm.trans (map_zero _))
  have := he b
  rw [hb, localOrd_eq_iff.1 hπ, show Valued.v b = _ from valued_eq_exp_neg_ord (Units.mk0 b b0), ← exp_nsmul, exp_inj] at this
  have : (e : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) (b := od (Units.mk0 b b0)) (by
    simpa using this.symm)
  rw [he, show e = 1 by exact_mod_cast this, pow_one]
end
structure CompletionTransport (x x' : Pt) (s : G) (σ : x.k ≃+* x'.k) (F : x.K ≃+* x'.K) : Prop where
  res : ∀ a, (σ a : Qb) = s a
  pl : x'.P = s • x.P
  ex : IsCompletionExtension σ.toRingHom F.toRingHom
variable {x x' : Pt} {s : G} {σ : x.k ≃+* x'.k} {F : x.K ≃+* x'.K}
lemma CompletionTransport.ov (h : CompletionTransport x x' s σ F) : WeilGroupLocal.F.Ov σ.toRingHom x.v x'.v := liesOver_of_smul_prime _ s h.res h.pl
lemma exists_completion_transport (h1 : ∀ a, (σ a : Qb) = s a) (h2 : x'.P = s • x.P) : ∃ F, CompletionTransport x x' s σ F :=
  (Ov.equiv (liesOver_of_smul_prime σ.toRingHom s h1 h2)).imp fun _ h => ⟨h1, h2, h⟩
lemma CompletionTransport.val (h : CompletionTransport x x' s σ F) (a) : Valued.v (F a) = Valued.v a := val_eq h.ex h.ov F.surjective a
lemma CompletionTransport.gal (h : CompletionTransport x x' s σ F) {g : G} : g ∈ Gal x'.k ↔ s⁻¹ * g * s ∈ Gal x.k := by
  simp only [mem_Gal]
  refine ⟨fun H a ha => ?_, fun H b hb => ?_⟩
  · have := H _ (σ ⟨a, ha⟩).2
    rw [h.res] at this
    simp [this]
  · obtain ⟨a, e⟩ := σ.surjective ⟨b, hb⟩
    have e : b = s a := (congrArg Subtype.val e).symm.trans (h.res a)
    have := congrArg s (H a a.2)
    simpa [e] using this
lemma CompletionTransport.D (h : CompletionTransport x x' s σ F) {g : G} : g ∈ x'.D ↔ s⁻¹ * g * s ∈ x.D :=
  and_congr (by rw [h.pl]; exact mem_Dec_smul) h.gal
lemma CompletionTransport.q (h : CompletionTransport x x' s σ F) : Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) = Nat.card (𝓞 x'.k ⧸ x'.P.under (𝓞 x'.k)) := by
  rw [x.ov, x'.ov, ← h.ov]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv σ)
    (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv σ).surjective _).symm).toEquiv
lemma CompletionTransport.frob (h : CompletionTransport x x' s σ F) {g : G} (H : IsFrob x.k x.P (s⁻¹ * g * s)) : IsFrob x'.k x'.P g := by
  refine ⟨h.gal.2 H.1, fun y => ?_⟩
  rw [← h.q, h.pl, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simpa [smul_sub, mul_smul, smul_pow'] using H.2 (s⁻¹ • y)
lemma CompletionTransport.nm (h : CompletionTransport x x' s σ F) {y y' : Pt} {τ E} (h' : CompletionTransport y y' s τ E) (l : x.FieldWithPlaceLe y) (l' : x'.FieldWithPlaceLe y') (b) :
    x'.nm y' (E b) = F (x.nm y b) := by
  obtain ⟨f, hf⟩ := (liesOver_of_le l).ex
  obtain ⟨f', hf'⟩ := (liesOver_of_le l').ex
  have e1 := hf'.comp h.ex
  rw [show (inc l'.1).comp σ.toRingHom = τ.toRingHom.comp (inc l.1) from RingHom.ext fun a => Subtype.ext
    ((h.res a).trans (h'.res (inc l.1 a)).symm)] at e1
  rw [localNorm_eq_of_isCompletionExtension l'.1 hf', localNorm_eq_of_isCompletionExtension l.1 hf]
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  rw [Algebra.norm_eq_of_equiv_equiv F E (e1.uniq (h'.ex.comp hf)), F.apply_symm_apply]
lemma CompletionTransport.pull (h : CompletionTransport x x' s σ F) {y' : Pt} (l' : x'.FieldWithPlaceLe y') : ∃ y τ E, x.FieldWithPlaceLe y ∧ CompletionTransport y y' s τ E := by
  let τ := y'.k.equivMap (s⁻¹ : G).toAlgHom
  let y := ptP (y'.k.map (s⁻¹ : G).toAlgHom) τ.toLinearEquiv.finiteDimensional x.P x.max
  obtain ⟨E, hE⟩ := exists_completion_transport (x := y) (x' := y') (s := s) (σ := τ.symm.toRingEquiv) (fun a => by
    obtain ⟨b, rfl⟩ := τ.surjective a
    exact (congrArg Subtype.val (τ.symm_apply_apply b)).trans (s.apply_symm_apply b).symm) (l'.2.symm.trans h.pl)
  exact ⟨y, _, E, ⟨fun a ha => ⟨_, l'.1 (σ ⟨a, ha⟩).2, by rw [h.res]; exact s.symm_apply_apply a⟩, rfl⟩, hE⟩
abbrev un {A B : Type} [Field A] [Field B] (f : A →+* B) : Aˣ →* Bˣ := Units.map f.toMonoidHom
lemma CompletionTransport.isPhi (h : CompletionTransport x x' s σ F) {φ : x.Kˣ →* Ab x.D} (hp : IsPhiL x φ) {φ' : x'.Kˣ →* Ab x'.D}
    (key : ∀ a (g : x.D) (g' : x'.D), (g : G) = s⁻¹ * g' * s →
      (φ' (un F.toRingHom a) = toAb g' ↔ φ a = toAb g)) : IsPhiL x' φ' := by
  have m1 : ∀ g ∈ x.D, s * g * s⁻¹ ∈ x'.D := fun g hg => h.D.2 (by simpa [mul_assoc])
  have su : ∀ a', ∃ a, un F.toRingHom a = a' := fun a' => ⟨un F.symm.toRingHom a', Units.ext (by simp)⟩
  refine ⟨fun π g' hπ e => ?_, fun y' hy' => ?_⟩
  · obtain ⟨π, rfl⟩ := su π
    exact h.frob (hp.1 π ⟨_, h.D.1 g'.2⟩ ((h.val π).symm.trans hπ) ((key π _ g' rfl).1 e))
  obtain ⟨y, τ, E, hy, t⟩ := h.pull hy'.1
  have hy2 : x.IsAbelianLocalExtension y := ⟨hy, fun a ha b hb => by
    have := t.D.1 (hy'.2 _ (m1 a ha) _ (m1 b hb))
    rwa [show s⁻¹ * (s * a * s⁻¹ * (s * b * s⁻¹) * (s * a * s⁻¹)⁻¹ * (s * b * s⁻¹)⁻¹) * s =
      a * b * a⁻¹ * b⁻¹ by group] at this⟩
  refine ⟨fun a g' e => ?_, fun g' => ?_⟩
  · obtain ⟨a, rfl⟩ := su a
    rw [t.D, (hp.2 y hy2).1 a ⟨_, h.D.1 g'.2⟩ ((key a _ g' rfl).1 e)]
    refine ⟨fun ⟨b, e⟩ => ⟨un E.toRingHom b, (congrArg F e).trans (h.nm t hy hy'.1 b).symm⟩,
      fun ⟨b, e⟩ => ⟨un E.symm.toRingHom b, F.injective (e.trans ?_)⟩⟩
    rw [← h.nm t hy hy'.1]; simp
  obtain ⟨a, g, e, hg⟩ := (hp.2 y hy2).2 ⟨_, h.D.1 g'.2⟩
  refine ⟨_, ⟨_, m1 g g.2⟩, (key a g _ (by group)).2 e, t.D.2 ?_⟩
  change s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s ∈ y.D
  rw [show s⁻¹ * ((s * g * s⁻¹)⁻¹ * g') * s = (g : G)⁻¹ * (s⁻¹ * g' * s) by group]; exact hg
lemma CompletionTransport.phi (t : CompletionTransport x x' s σ F) (h : LocRec) (a : x.Kˣ) (g : x.D) (g' : x'.D)
    (e : (g' : G) = s * g * s⁻¹) (ha : localArtinMap x a = toAb g) : localArtinMap x' (un F.toRingHom a) = toAb g' := by
  obtain ⟨C, -, hF⟩ := exists_topAbelianization_conj_hom (H := x.D) (H' := x'.D) s fun g hg => t.D.2 (by simpa [mul_assoc])
  obtain ⟨C', -, hF'⟩ := exists_topAbelianization_conj_hom (H := x'.D) (H' := x.D) s⁻¹ fun g hg => by simpa using t.D.1 hg
  have u : ∀ a, un F.symm.toRingHom (un F.toRingHom a) = a := fun a => Units.ext (by simp)
  have := t.isPhi (φ' := (C.comp (localArtinMap x)).comp (un F.symm.toRingHom)) (phi_spec h x) fun a g g' e => by
    rw [MonoidHom.comp_apply, u]
    exact ⟨fun e' => by
      obtain ⟨g₁, eg⟩ := toAb_surj (localArtinMap x a)
      let g₂ : x'.D := ⟨s * g₁ * s⁻¹, t.D.2 (by simp [mul_assoc])⟩
      rw [MonoidHom.comp_apply, eg, hF g₁ g₂ rfl] at e'
      rw [← hF' g' g (by rw [e, inv_inv]), ← e', eg, hF' g₂ g₁ (by simp [g₂, mul_assoc])],
    fun e' => (congrArg C e').trans (hF _ _ (by rw [e]; group))⟩
  rw [(h _).unique (phi_spec h _) this, MonoidHom.comp_apply, u]
  exact (congrArg C ha).trans (hF _ _ e)
theorem CompletionTransport.rc (t : CompletionTransport x x' s σ F) (h : ClassFieldTheoryStatements) (w : x.W) : ∃ w' : x'.W, (w' : G) = s * w * s⁻¹ ∧
    localWeilReciprocity x' w' = un F.toRingHom (localWeilReciprocity x w) := by
  have := t.phi h.lr _ (weilToDecomposition x w)⁻¹ ⟨s * (w : G)⁻¹ * s⁻¹, t.D.2 (by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      (inv_mem (localWeilGroup_le_decomposition w.2) : (w : G)⁻¹ ∈ x.D))⟩ rfl (localArtinMap_reciprocity_eq_toAb_inv h x w)
  have m := inv_mem (mem_localWeilGroup_iff.2 ⟨_, phi_deg (phi_spec h.lr x') this⟩)
  refine ⟨⟨_, m⟩, by group, phi_inj h.le (phi_spec h.lr _) ((localArtinMap_reciprocity_eq_toAb_inv h x' _).trans (Eq.trans ?_ this.symm))⟩
  exact congrArg toAb (Subtype.ext (inv_inv _))
end A
end WeilGroupLocal
end
end
section
open scoped NumberField Classical
open TB9 NumberField IsDedekindDomain Finset Filter Topology WeilGroupLocal.F
noncomputable section
namespace WeilGroupLocal
namespace R
variable {k : Type} [Field k] [NumberField k]
lemma idele_ext_component {a b : IdeleGroup₂ k} (h1 : a.1 = b.1) (h2 : ∀ v, evI v a = evI v b) : a = b :=
  Prod.ext h1 (Units.ext (FiniteAdeleRing.ext _ fun v => congrArg Units.val (h2 v)))
lemma eq_of_isLocalIdeleAt {v : HeightOneSpectrum (𝓞 k)} {b a a'} (h : IsLocalIdeleAt v b a) (h' : IsLocalIdeleAt v b a') : a = a' :=
  idele_ext_component (h.1.trans h'.1.symm) fun w => by
    by_cases e : w = v
    · subst e; rw [h.self, h'.self]
    · rw [h.ne e, h'.ne e]
def atF (v : HeightOneSpectrum (𝓞 k)) : (AdicCompletionAt v)ˣ →* IdeleGroup₂ k :=
  MonoidHom.mk' (fun b => (exists_isLocalIdeleAt v b).choose) fun b c => by
    have hb := (exists_isLocalIdeleAt v b).choose_spec
    have hc := (exists_isLocalIdeleAt v c).choose_spec
    refine eq_of_isLocalIdeleAt (exists_isLocalIdeleAt v (b * c)).choose_spec ⟨by rw [Prod.fst_mul, hb.1, hc.1, one_mul], ?_, fun w h => ?_⟩
    · rw [← coe_ideleComponent₂, map_mul, hb.self, hc.self]
    · rw [← coe_ideleComponent₂, map_mul, hb.ne h, hc.ne h, one_mul, Units.val_one]
lemma isLocalIdeleAt_finiteLocalIdele (v : HeightOneSpectrum (𝓞 k)) (b) : IsLocalIdeleAt v b (atF v b) := (exists_isLocalIdeleAt v b).choose_spec
lemma finiteLocalIdele_fst (v : HeightOneSpectrum (𝓞 k)) (b) : (atF v b).1 = 1 := (isLocalIdeleAt_finiteLocalIdele v b).1
def part (T : Finset (HeightOneSpectrum (𝓞 k))) : IdeleGroup₂ k →* IdeleGroup₂ k := ∏ v ∈ T, (atF v).comp (evI v)
lemma part_eq (T : Finset (HeightOneSpectrum (𝓞 k))) (a) : part T a = ∏ v ∈ T, atF v (evI v a) := by
  simp [part]
lemma part_fst (T : Finset (HeightOneSpectrum (𝓞 k))) (a) : (part T a).1 = 1 := by
  rw [part_eq, Prod.fst_prod]; exact prod_eq_one fun v _ => finiteLocalIdele_fst _ _
lemma ideleComponent_part (T : Finset (HeightOneSpectrum (𝓞 k))) (a w) :
    evI w (part T a) = if w ∈ T then evI w a else 1 := by
  rw [part_eq, map_prod]
  split_ifs with h
  · rw [prod_eq_single_of_mem w h fun v _ e => (isLocalIdeleAt_finiteLocalIdele _ _).ne e.symm, (isLocalIdeleAt_finiteLocalIdele _ _).self]
  · exact prod_eq_one fun v hv => (isLocalIdeleAt_finiteLocalIdele _ _).ne fun e => h (e ▸ hv)
lemma tend_int {I : Type} {F : Filter I} {y : I → FiniteAdeleRing (𝓞 k) k} {x : FiniteAdeleRing (𝓞 k) k}
    (h1 : ∀ i v, Valued.v (y i v) ≤ 1) (h2 : ∀ v, Valued.v (x v) ≤ 1) (h3 : ∀ v, ∀ᶠ i in F, y i v = x v) :
    Tendsto y F (𝓝 x) := by
  have c := (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
    (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := cofinite)).continuous
  let Y : I → ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun i v => ⟨y i v, h1 i v⟩
  have : Tendsto Y F (𝓝 fun v => ⟨x v, h2 v⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_const_nhds.congr' ((h3 v).mono fun i e => Subtype.ext e.symm)
  exact (c.tendsto _).comp this
lemma tend_part {b : IdeleGroup₂ k} (h1 : b.1 = 1) (h2 : ∀ v, evI v b ∈ LocalUnitGroup v) :
    Tendsto (fun T => part T b) atTop (𝓝 b) := by
  have key : ∀ b : IdeleGroup₂ k, (∀ v, evI v b ∈ LocalUnitGroup v) → Tendsto (fun T => (part T b).2.val) atTop (𝓝 b.2.val) :=
    fun b h => tend_int (fun T v => by
        rw [← coe_ideleComponent₂, ideleComponent_part]; split_ifs
        · exact (mem_localUnitGroup_iff_valued.1 (h v)).le
        · simp)
      (fun v => (mem_localUnitGroup_iff_valued.1 (h v)).le) fun v => (eventually_ge_atTop {v}).mono fun T hT => by
        rw [← coe_ideleComponent₂, ideleComponent_part, if_pos (hT (mem_singleton_self v)), coe_ideleComponent₂]
  refine (Prod.tendsto_iff _ _).2 ⟨by simp only [part_fst, h1]; exact tendsto_const_nhds, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (key b h2) ((MulOpposite.continuous_op.tendsto _).comp ?_)
  simpa using key b⁻¹ fun v => by rw [map_inv]; exact inv_mem (h2 v)
lemma exists_finset_ideleComponent_mem_units (a : IdeleGroup₂ k) : ∃ S : Finset (HeightOneSpectrum (𝓞 k)), ∀ v ∉ S, evI v a ∈ LocalUnitGroup v := by
  have := (FiniteAdeleRing.isUnit_iff.1 a.2.isUnit).2
  exact ⟨this.toFinset, fun v hv => mem_localUnitGroup_iff_valued.2 (by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h))⟩
lemma ideleComponent_mul_part_inv (T : Finset (HeightOneSpectrum (𝓞 k))) (a w) :
    evI w (a * (part T a)⁻¹) = if w ∈ T then 1 else evI w a := by
  rw [map_mul, map_inv, ideleComponent_part]; split_ifs <;> simp
lemma mem_of_loc {Z : Subgroup (IdeleGroup₂ k)} (hZ : IsClosed (Z : Set (IdeleGroup₂ k))) {a : IdeleGroup₂ k} (h1 : (a.1, 1) ∈ Z)
    (h2 : ∀ v, atF v (evI v a) ∈ Z) : a ∈ Z := by
  obtain ⟨S, hS⟩ := exists_finset_ideleComponent_mem_units a
  have hp : ∀ T, part T a ∈ Z := fun T => by rw [part_eq]; exact prod_mem fun v _ => h2 v
  let b := a * (part S a)⁻¹ * (a.1, 1)⁻¹
  have e : ∀ v, evI v b = if v ∈ S then 1 else evI v a := fun v => by
    rw [map_mul, map_inv, ideleComponent_infinite_eq_one, ideleComponent_mul_part_inv]; simp
  have : b ∈ Z := hZ.mem_of_tendsto (tend_part (b := b) (by simp [b, part_fst]) fun v => by
      rw [e]; split_ifs with h
      exacts [one_mem _, hS v h]) (Eventually.of_forall fun T => by
    rw [part_eq]
    refine prod_mem fun v _ => ?_
    rw [e]; split_ifs
    exacts [by simp, h2 v])
  have := mul_mem (mul_mem this h1) (hp S)
  rwa [inv_mul_cancel_right, inv_mul_cancel_right] at this
lemma exists_localUnit_pow_mem_of_isOpen {v : HeightOneSpectrum (𝓞 k)} {U : Subgroup (AdicCompletionAt v)ˣ} (h : IsOpen (U : Set (AdicCompletionAt v)ˣ)) :
    ∃ m, 0 < m ∧ ∀ a ∈ LocalUnitGroup v, a ^ m ∈ U := by
  have : CompactSpace (LocalUnitGroup v) := isCompact_iff_compactSpace.1 (isCompact_localUnitGroup v)
  have : Finite (LocalUnitGroup v ⧸ U.subgroupOf (LocalUnitGroup v)) :=
    Subgroup.quotient_finite_of_isOpen _ (h.preimage continuous_subtype_val)
  exact ⟨_, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun a ha =>
    (U.subgroupOf (LocalUnitGroup v)).pow_index_mem ⟨a, ha⟩⟩
lemma hecke_sq (h : GlobRec) (k : Fld) [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A]
    [T2Space A] {χ : Gal k →* A} (hχ : Continuous χ) (x) : hecke k χ (x, 1) ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := hecke_inf h k hχ
  obtain ⟨x, z⟩ := x
  let i : ({w : InfinitePlace k // w.IsReal} → ℝˣ) →* IdeleGroup₂ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
  have e : (((x, z), 1) : IdeleGroup₂ k) = i x * ((1, z), 1) := by simp [i]
  rw [e, map_mul, h2, mul_one, ← map_pow, ← map_pow, ← univ_prod_mulSingle (x ^ 2), map_prod, map_prod]
  exact prod_eq_one fun v _ => (h1 v _).1 (by simpa using sq_pos_of_ne_zero (x v).ne_zero)
end R
end WeilGroupLocal
end
end
section
open scoped NumberField Classical
open TB9 TC9 IsDedekindDomain NumberField Filter WeilGroupLocal.F WeilGroupLocal.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace A
lemma norm_one {A B : Type} [Field A] [Field B] [Algebra A B] (h : Module.finrank A B = 1) (b : B) :
    algebraMap A B (Algebra.norm A b) = b := by
  obtain ⟨a, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h).2 b
  rw [Algebra.norm_algebraMap, h, pow_one]
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (c : K →+* L)
lemma exists_place_under₃ (w : HeightOneSpectrum (𝓞 L)) : ∃ v, WeilGroupLocal.F.Ov c v w := by
  let _ := c.toAlgebra
  exact ⟨w.under (𝓞 K), rfl⟩
def und (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) := (exists_place_under₃ c w).choose
lemma liesOver_placeUnder (w) : WeilGroupLocal.F.Ov c (und c w) w := (exists_place_under₃ c w).choose_spec
variable {c} {v : HeightOneSpectrum (𝓞 K)} {w w' : HeightOneSpectrum (𝓞 L)}
lemma placeUnder_eq_of_liesOver (h : WeilGroupLocal.F.Ov c v w) : und c w = v := HeightOneSpectrum.ext ((liesOver_placeUnder c w).symm.trans h)
lemma exists_ideleInclusion₂ (a : IdeleGroup₂ K) : ∃ b : IdeleGroup₂ L, b.1 = 1 ∧ ∀ w, evI w b = un (liesOver_placeUnder c w).ex.choose (evI _ a) := by
  obtain ⟨S, hS⟩ := exists_finset_ideleComponent_mem_units a
  obtain ⟨y, hy⟩ := exists_unit (E := L) (fun w => un (liesOver_placeUnder c w).ex.choose (evI _ a)) (fun w => Units.ne_zero _)
    ((S.biUnion (PlacesAboveAlong c)).finite_toSet.subset fun w hw => by
      by_contra hn
      obtain ⟨e, -, he⟩ := (liesOver_placeUnder c w).ex.choose_spec.val (liesOver_placeUnder c w)
      exact hw ((he _).trans (by
        rw [mem_localUnitGroup_iff_valued.1 (hS _ fun h => hn (Finset.mem_biUnion.2 ⟨_, h, mem_placesAboveAlong_iff.2 (liesOver_placeUnder c w)⟩)), one_pow])))
  exact ⟨(1, y), rfl, fun w => Units.ext (hy w)⟩
def io (c : K →+* L) : IdeleGroup₂ K →* IdeleGroup₂ L := MonoidHom.mk' (fun a => (exists_ideleInclusion₂ (c := c) a).choose) fun a b =>
  WeilGroupLocal.F.idele_ext₂ (by rw [Prod.fst_mul, (exists_ideleInclusion₂ _).choose_spec.1, (exists_ideleInclusion₂ a).choose_spec.1, (exists_ideleInclusion₂ b).choose_spec.1, mul_one])
    fun w => by
      rw [map_mul, (exists_ideleInclusion₂ _).choose_spec.2, (exists_ideleInclusion₂ a).choose_spec.2, (exists_ideleInclusion₂ b).choose_spec.2, map_mul, map_mul]
lemma ideleInclusion_fst (a : IdeleGroup₂ K) : (io c a).1 = 1 := (exists_ideleInclusion₂ a).choose_spec.1
lemma ideleComponent_ideleInclusion (h : WeilGroupLocal.F.Ov c v w) {f} (hf : IsCompletionExtension c f) (a : IdeleGroup₂ K) : evI w (io c a) = un f (evI v a) := by
  obtain rfl := placeUnder_eq_of_liesOver h
  rw [hf.uniq (liesOver_placeUnder c w).ex.choose_spec]; exact (exists_ideleInclusion₂ a).choose_spec.2 w
lemma ideleInclusion_principalIdele (y : Kˣ) (w) : evI w (io c (principalIdele₃ K y)) = evI w (principalIdele₃ L (un c y)) := by
  obtain ⟨f, hf⟩ := (liesOver_placeUnder c w).ex
  rw [ideleComponent_ideleInclusion (liesOver_placeUnder c w) hf]
  exact Units.ext (hf.2 y)
end A
end WeilGroupLocal
end
end
section
open scoped NumberField Classical
open TB9 NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem Finset
noncomputable section
namespace WeilGroupLocal
namespace R
lemma ext_emb {T E : Type} [Field T] [Field E] [IsAlgClosed E] [CharZero E] (i : T →+* Qb) (τ : T →+* E) :
    ∃ j : Qb →+* E, ∀ a, j (i a) = τ a := by
  let _ := i.toAlgebra
  let _ := τ.toAlgebra
  have : CharZero T := τ.charZero
  have : Algebra.IsAlgebraic T Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) T
  let φ : Qb →ₐ[T] E := IsAlgClosed.lift
  exact ⟨φ, φ.commutes⟩
def IsComplexConjugation₅ (c : G) : Prop := ∃ φ : Qb →+* ℂ, ∀ x, φ (c x) = starRingEnd ℂ (φ x)
end R
end WeilGroupLocal
end
end
section
open scoped TensorProduct
open TB9 TC9 AuxiliaryResultsThird IsLocalRing
namespace InducedEmbeddings
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
abbrev PadicCoefficientField₂ (l : ℕ) [Fact l.Prime] : Type := IntermediateField ℚ_[l] (LadicAlgebraicClosure l)
def Induces (j : Qb →+* LadicAlgebraicClosure l) (P : Ideal AlgebraicIntegers₂) : Prop := ∀ x : AlgebraicIntegers₂, x ∈ P ↔ ‖j (x : Qb)‖ < 1
def Large (E : PadicCoefficientField₂ l) (k : Fld) (P : Ideal AlgebraicIntegers₂) : Prop :=
  ∀ j : Qb →+* LadicAlgebraicClosure l, Induces j P → ∀ a ∈ k, j a ∈ E
end InducedEmbeddings
end
section
open scoped TensorProduct
open TB9 TC9 AuxiliaryResultsThird IsLocalRing
namespace InducedEmbeddings
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def IsFiniteLevelOn (H : Subgroup G) {Q : Type} [One Q] (f : G → Q) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → f g = 1
namespace T
def LargeEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal AlgebraicIntegers₂), FiniteDimensional ℚ k →
  ∃ E : PadicCoefficientField₂ l, FiniteDimensional ℚ_[l] E ∧ Large E k P
end T
end InducedEmbeddings
end
section
open scoped NumberField Classical
open TB9 TC9 NumberField IsDedekindDomain Finset Filter Topology WeilGroupLocal.F
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace R
variable {l : ℕ} [Fact l.Prime] {k : Fld}
variable {χ : Gal k →* (LadicAlgebraicClosure l)ˣ}
variable [NumberField k]
lemma mem_over {v : HeightOneSpectrum (𝓞 k)} {P : Ideal AlgebraicIntegers₂} (ho : P.under (𝓞 k) = v.asIdeal) :
    (l : AlgebraicIntegers₂) ∈ P ↔ (l : 𝓞 k) ∈ v.asIdeal := by
  rw [← ho, Ideal.under_def, Ideal.mem_comap, map_natCast]
end R
end WeilGroupLocal
end
end
section
open scoped Matrix Classical Pointwise NumberField
open TB9 TC9 TotallyRealFieldSetting TotallyRealFieldSetting.Loc TotallyRealFieldSetting.AmbientData₂
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilGroupLocal
lemma max_smul (u : G) {Q : Ideal AlgebraicIntegers₂} (hQ : Q.IsMaximal) : (u • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
end WeilGroupLocal
end
end
section
open scoped NumberField Classical
open TB9 TC9 NumberField IsDedekindDomain Filter Topology WeilGroupLocal.F WeilGroupLocal.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace A
variable {l : ℕ} [Fact l.Prime]
section
variable {k : Type} [Field k] [NumberField k]
theorem cpt_int : IsCompact {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} := by
  have c := (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
    (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := cofinite)).continuous
  have : ∀ v : HeightOneSpectrum (𝓞 k), CompactSpace (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun v => isCompact_iff_compactSpace.1 (compact_O v)
  have e : {x : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (x v) ≤ 1} = Set.range (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
      (fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) cofinite) :=
    Set.ext fun x => ⟨fun h => ⟨fun v => ⟨x v, h v⟩, rfl⟩, fun ⟨y, e⟩ v => e ▸ (y v).2⟩
  exact e ▸ isCompact_range c
end
variable {k : Fld} [NumberField k]
theorem dense_phi (hc : ClassFieldTheoryStatements) {Z : Set (Ab (Gal k))} (hZ : IsClosed Z) (h : ∀ a, globalArtinMap k a ∈ Z) (g : Gal k) :
    toAb g ∈ Z := by
  by_contra hn
  have h2 : (toAb ⁻¹' Zᶜ : Set (Gal k)) ∈ 𝓝 g := (hZ.isOpen_compl.preimage (cont_toAb _)).mem_nhds hn
  rw [nhds_subtype_eq_comap, mem_comap] at h2
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨N, hN, h3⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1
    ((continuous_const_mul (g : G)).tendsto' 1 g (mul_one _) ht)
  let C := (commutator (Gal k)).topologicalClosure
  let V := (C ⊔ (Gal N).subgroupOf (Gal k)).map (Gal k).subtype
  obtain ⟨L, hL, l1, l2, l3⟩ := exists_fld' (V := V) (N := N) le_rfl (Subgroup.map_subtype_le _)
    fun a ha => ⟨⟨a, ha.1⟩, Subgroup.mem_sup_right ha.2, rfl⟩
  obtain ⟨a, g', e, m⟩ := ((hc.gr k).2.2 L ⟨l1, hL, fun a ha b hb => l2
    ⟨_, Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff _).1 (toAb_comm ⟨a, ha⟩ ⟨b, hb⟩)), rfl⟩⟩).2 g
  obtain ⟨y, hy, e'⟩ := l3 ⊤ le_top inf_le_right ⟨trivial, m⟩
  obtain ⟨c, hc', n, hn', rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hy
  have e2 : g * n⁻¹ = g' * c := by
    have : c * n = g'⁻¹ * g := Subtype.ext e'
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, this, mul_inv_cancel_left]
  refine h2 (a := g * n⁻¹) (h3 (inv_mem hn' : (n : G)⁻¹ ∈ Gal N)) ?_
  rw [e2, toAb_mul, show toAb c = 1 from (QuotientGroup.eq_one_iff _).2 hc', mul_one, ← e]
  exact h a
end A
end WeilGroupLocal
end
end
section
open scoped NumberField Classical
open TB9 TC9 IsDedekindDomain NumberField Filter Topology WithZero WeilGroupLocal.F WeilGroupLocal.R
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilGroupLocal
namespace A
variable {l : ℕ} [Fact l.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
lemma exists_place_over₄ (c : K →+* L) (v : HeightOneSpectrum (𝓞 K)) : ∃ w, F.Ov c v w := by
  have s := finrank_sum (c := c) v
  by_contra! h
  have : IsEmpty (PlacesAboveAlong c v) := ⟨fun w => h _ (mem_placesAboveAlong_iff.1 w.2)⟩
  let _ := c.toAlgebra
  have : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [Finset.univ_eq_empty, Finset.sum_empty] at s
  exact Module.finrank_pos.ne s
lemma infinite_heightOneSpectrum_ringOfIntegers : Infinite (HeightOneSpectrum (𝓞 K)) := by
  let c := algebraMap ℚ K
  have : Infinite (HeightOneSpectrum (𝓞 ℚ)) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).infinite_iff.2 inferInstance
  exact Infinite.of_surjective (und c) fun v => (exists_place_over₄ c v).imp fun _ => placeUnder_eq_of_liesOver
end A
end WeilGroupLocal
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace B
variable {K : Type} [Field K] [NumberField K]
theorem val_span {E : Type} [Field E] [NumberField E] (v : Pl E) {x : 𝓞 E} (hx : x ≠ 0) :
    v.valuation E (algebraMap _ E x) = exp (-(FractionalIdeal.count E v ((Ideal.span {x} : Ideal (𝓞 E)) :
      FractionalIdeal (nonZeroDivisors (𝓞 E)) E))) := by
  rw [FractionalIdeal.count_coe E v (by simpa using hx), ← v.intValuation_if_neg hx]
  exact v.valuation_of_algebraMap x
theorem val_span' {E : Type} [Field E] [NumberField E] (v : Pl E) {a : E} (ha : a ≠ 0) : v.valuation E a =
    exp (-(FractionalIdeal.count E v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) a))) := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a
  have hy0 := nonZeroDivisors.ne_zero hy
  have hx : x ≠ 0 := by rintro rfl; simp at ha
  rw [map_div₀, val_span v hx, val_span v hy0, ← FractionalIdeal.spanSingleton_div_spanSingleton,
    ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton,
    div_eq_mul_inv (_ : FractionalIdeal _ E), FractionalIdeal.count_mul E v
      (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hx))
      (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hy0))),
    FractionalIdeal.count_inv, ← exp_sub]
  congr 1; ring
theorem idele_fin' {E : Type} [Field E] [NumberField E] : ∃ X : Finset (FiniteAdeleRing (𝓞 E) E)ˣ, ∀ y, ∃ z ∈ X, ∃ a : Eˣ,
    ∀ v, vl v (y * (FiniteAdeleRing.unitEmbedding (𝓞 E) E a * z)⁻¹) = 1 := by
  classical
  have hT : ∀ y : (FiniteAdeleRing (𝓞 E) E)ˣ, ∃ I : (FractionalIdeal (nonZeroDivisors (𝓞 E)) E)ˣ,
      ∀ v, vl v y = exp (-(FractionalIdeal.count E v I.val)) := fun y =>
    ⟨Units.mk0 (∏ᶠ v : Pl E, (v.asIdeal : FractionalIdeal _ E) ^ (-log (vl v y))) (finprod_induction (· ≠ 0)
      one_ne_zero (fun _ _ => mul_ne_zero) fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)),
      fun v => by
        rw [Units.val_mk0, FractionalIdeal.count_finprod E v _ ((FiniteAdeleRing.isUnit_iff.1 y.isUnit).2.mono
          fun w hw => by rw [show vl w y = 1 from hw]; simp), neg_neg, exp_log (ideleValuation_ne_zero v y)]⟩
  choose I hI using hT
  let Q := (FractionalIdeal (nonZeroDivisors (𝓞 E)) E)ˣ ⧸ (toPrincipalIdeal (𝓞 E) E).range
  have : Finite Q := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 E) E).toEquiv
  have := Fintype.ofFinite Q
  let q : (FiniteAdeleRing (𝓞 E) E)ˣ → Q := fun y => QuotientGroup.mk (I y)
  refine ⟨Finset.univ.image (Function.invFun q), fun y => ⟨Function.invFun q (q y), by simp, ?_⟩⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (Function.invFun_eq (f := q) ⟨y, rfl⟩)
  refine ⟨a, fun v => ?_⟩
  rw [eq_inv_mul_iff_mul_eq] at ha
  rw [map_mul, map_inv, map_mul, ideleValuation_unitEmbedding, val_span' v a.ne_zero, hI, hI, ← ha, Units.val_mul,
    coe_toPrincipalIdeal, FractionalIdeal.count_mul E v (Units.ne_zero _)
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 a.ne_zero), neg_add, exp_add, mul_comm (exp _),
    mul_inv_cancel₀ (mul_ne_zero exp_ne_zero exp_ne_zero)]
lemma tends_ad' {I : Type} {l : Filter I} {f : I → FiniteAdeleRing (𝓞 K) K}
    (h1 : ∀ᶠ i in l, ∀ v, Valued.v (f i v) ≤ 1) (h2 : ∀ v, Tendsto (fun i => f i v) l (𝓝 1)) : Tendsto f l (𝓝 1) := by
  let g : I → ∀ v : Pl K, (v.adicCompletionIntegers K : Set (AdicCompletionAt v)) := fun i v =>
    if h : Valued.v (f i v) ≤ 1 then ⟨f i v, h⟩ else ⟨1, one_mem (v.adicCompletionIntegers K)⟩
  have hg : Tendsto g l (𝓝 fun v => ⟨1, one_mem (v.adicCompletionIntegers K)⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_subtype_rng.2 ((h2 v).congr' (h1.mono fun i hi => by simp [g, hi v]))
  refine (((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)).continuous.tendsto _).comp hg).congr'
    (h1.mono fun i hi => DFunLike.ext _ _ fun v => ?_)
  change (g i v : AdicCompletionAt v) = _
  simp [g, hi v]
lemma tends_unit {I : Type} {l : Filter I} {f : I → IdeleGroup₂ K} (h0 : Tendsto (fun i => (f i).1) l (𝓝 1))
    (h1 : ∀ᶠ i in l, ∀ v, evI v (f i) ∈ LocalUnitGroup v) (h2 : ∀ v, Tendsto (fun i => evI v (f i)) l (𝓝 1)) :
    Tendsto f l (𝓝 1) := by
  refine (Prod.tendsto_iff _ _).2 ⟨h0, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (tends_ad' (h1.mono fun i hi v => (mem_localUnitGroup_iff_valued.1 (hi v)).le) fun v =>
    (Units.continuous_val.tendsto _).comp (h2 v)) ((MulOpposite.continuous_op.tendsto _).comp
    (tends_ad' (f := fun i => ((f i)⁻¹).2.val) (h1.mono fun i hi v => ?_) fun v => ?_))
  · rw [← coe_ideleComponent₂, map_inv]; exact (mem_localUnitGroup_iff_valued.1 (inv_mem (hi v))).le
  · simp only [← coe_ideleComponent₂, map_inv]
    simpa [Function.comp_def] using (Units.continuous_val.tendsto _).comp (h2 v).inv
lemma ideleComponent_localIdele (v : Pl K) (b) : evI v (atI v b) = b := (isLocalIdeleAt_localIdele v b).self
lemma ideleComponent_localIdele_of_ne {v w : Pl K} (h : w ≠ v) (b) : evI w (atI v b) = 1 := (isLocalIdeleAt_localIdele v b).ne h
lemma localIdele_fst (v : Pl K) (b) : (atI v b).1 = 1 := (isLocalIdeleAt_localIdele v b).1
lemma continuous_localIdele₃ (v : Pl K) : Continuous (atI v) := continuous_of_continuousAt_one _ (by
  rw [ContinuousAt, map_one]
  refine tends_unit (by simp only [localIdele_fst]; exact tendsto_const_nhds)
    (Eventually.mono (p := (· ∈ LocalUnitGroup v)) ((isOpen_localUnitGroup v).mem_nhds (one_mem _)) fun b hb w => ?_) fun w => ?_
  · by_cases e : w = v
    · subst e; rwa [ideleComponent_localIdele]
    · rw [ideleComponent_localIdele_of_ne e]; exact one_mem _
  · by_cases e : w = v
    · subst e; simp only [ideleComponent_localIdele]; exact tendsto_id
    · simp only [ideleComponent_localIdele_of_ne e]; exact tendsto_const_nhds)
lemma realIdele_mem_identityComponent (v) {b : ℝˣ} (hb : 0 < (b : ℝ)) : atR v b ∈ C0 K := ⟨rfl, fun w => by
  change 0 < ((Pi.mulSingle (M := fun _ => ℝˣ) v b w : ℝˣ) : ℝ)
  by_cases e : w = v
  · subst e; simpa
  · simp [Pi.mulSingle_eq_of_ne e]⟩
variable {Z : Subgroup (IdeleGroup₂ K)}
lemma C0_le (h : IsOpen (Z : Set (IdeleGroup₂ K))) : C0 K ≤ Z := fun a ha => by
  let E : ({w : InfinitePlace K // w.IsReal} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℂ) → IdeleGroup₂ K := fun x =>
    ((fun v => Units.mk0 (Real.exp (x.1 v)) (Real.exp_ne_zero _),
      fun v => Units.mk0 (Complex.exp (x.2 v)) (Complex.exp_ne_zero _)), 1)
  have c : Continuous E := by
    refine .prodMk (.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)) continuous_const <;>
    exact Units.isEmbedding_val₀.continuous_iff.2 (by simp only [Function.comp_def, Units.val_mk0]; fun_prop)
  have u := (IsClopen.preimage ⟨Z.isClosed_of_isOpen h, h⟩ c).eq_univ ⟨0, by
    have : E 0 = 1 := by simp only [E]; ext <;> simp
    simp [this]⟩
  have : E (fun v => Real.log (a.1.1 v), fun v => Complex.log (a.1.2 v)) = a :=
    Prod.ext (Prod.ext (funext fun v => Units.ext (Real.exp_log (ha.2 v)))
      (funext fun v => Units.ext (Complex.exp_log (Units.ne_zero _)))) ha.1.symm
  rw [← this]; exact Set.eq_univ_iff_forall.1 u _
lemma mem_loc (h : IsOpen (Z : Set (IdeleGroup₂ K))) (a : IdeleGroup₂ K) (h1 : ∀ v, atI v (evI v a) ∈ Z)
    (h2 : ∀ v, atR v (a.1.1 v) ∈ Z) : a ∈ Z := by
  rw [idele_eq_real_mul_complex_mul_finite a]
  exact mul_mem (mul_mem (prod_mem fun v _ => h2 v) (C0_le h ⟨rfl, fun _ => by simp⟩))
    ((Z.isClosed_of_isOpen h).mem_of_tendsto (tends_prod a) (.of_forall fun S => prod_mem fun v _ => h1 v))
lemma ex_S (h : IsOpen (Z : Set (IdeleGroup₂ K))) :
    ∃ S : Finset (Pl K), ∀ a : IdeleGroup₂ K, a.1 = 1 → (∀ v, evI v a ∈ LocalUnitGroup v) → (∀ v ∈ S, evI v a = 1) → a ∈ Z := by
  by_contra! H
  choose a h0 h1 h2 h3 using H
  obtain ⟨S, hS⟩ := ((tendsto_idele_one (l := atTop) h0 (.of_forall fun S v => mem_localUnitGroup_iff_valued.1 (h1 S v)) fun v =>
    (eventually_ge_atTop {v}).mono fun S hS => h2 S v (hS (by simp))).eventually (h.mem_nhds Z.one_mem)).exists
  exact h3 S hS
lemma fin_idx (h : IsOpen (Z : Set (IdeleGroup₂ K))) (hp : (principalIdele₃ K).range ≤ Z) : Z.FiniteIndex := by
  obtain ⟨X, hX⟩ := idele_fin' (E := K)
  have : T2Space (FiniteAdeleRing (𝓞 K) K) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  have c : IsCompact {c : (FiniteAdeleRing (𝓞 K) K)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧
      ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (WeilGroupLocal.A.cpt_int.prod WeilGroupLocal.A.cpt_int)
  have d : DiscreteTopology (IdeleGroup₂ K ⧸ Z) := QuotientGroup.discreteTopology h
  let s : ({w : InfinitePlace K // w.IsReal} → Bool) → {w : InfinitePlace K // w.IsReal} → ℝˣ :=
    fun b v => if b v then 1 else -1
  have f := (((c.prod X.finite_toSet.isCompact).prod (Set.finite_range s).isCompact).image
    (f := fun p => ((((p.2, 1), p.1.1 * p.1.2) : IdeleGroup₂ K) : IdeleGroup₂ K ⧸ Z))
    (QuotientGroup.continuous_mk.comp (by fun_prop))).finite_of_discrete
  have : Finite (IdeleGroup₂ K ⧸ Z) := Set.finite_univ_iff.1 (f.subset fun q _ => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, hz, u, e⟩ := hX a.2
    let b := a * (principalIdele₃ K u)⁻¹
    refine ⟨((_, z), s fun v => 0 < (b.1.1 v : ℝ)), ⟨⟨⟨fun v => (e v).le, fun v => ?_⟩, hz⟩, _, rfl⟩, ?_⟩
    · exact ((map_inv (vl v) _).trans (by rw [e v, inv_one])).le
    · rw [QuotientGroup.eq, show a = b * principalIdele₃ K u by simp [b], ← mul_assoc]
      refine mul_mem (C0_le h ⟨?_, fun v => ?_⟩) (hp ⟨u, rfl⟩)
      · simp [b, principalIdele₃, mul_comm, mul_left_comm]
      · generalize b = b
        by_cases p : 0 < (b.1.1 v : ℝ)
        · simp [s, p]
        · simpa [s, p] using (not_lt.1 p).lt_of_ne (Units.ne_zero _))
  exact Subgroup.finiteIndex_of_finite_quotient
lemma approx (a : IdeleGroup₂ K) (S : Finset (Pl K)) (U : ∀ v : Pl K, Set (AdicCompletionAt v)ˣ) (hU : ∀ v, U v ∈ 𝓝 1) :
    ∃ u : Kˣ, (∀ v ∈ S, evI v (a * (principalIdele₃ K u)⁻¹) ∈ U v) ∧ ∀ v, 0 < ((a * (principalIdele₃ K u)⁻¹).1.1 v : ℝ) := by
  obtain ⟨v₀⟩ := (WeilGroupLocal.A.infinite_heightOneSpectrum_ringOfIntegers (K := K)).nonempty
  let W : ∀ v : Pl K, Set (AdicCompletionAt v) := fun v => interior (Units.val '' {b | evI v a * b⁻¹ ∈ U v})
  have hW : ∀ v, W v ∈ 𝓝 (evI v a : AdicCompletionAt v) := fun v => interior_mem_nhds.2 (Units.isOpenMap_val.image_mem_nhds
    (((continuous_const.mul continuous_inv).tendsto' _ 1 (by simp)) (hU v)))
  obtain ⟨ε, h1, h2⟩ := (((eventually_all_finset (insert v₀ S)).2 fun v _ =>
    (eventually_closedBall_subset (hW v)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))).exists
  obtain ⟨q, h3, -⟩ := TA.StrongApproximation₂.strong_approx (fun v => if v ∈ insert v₀ S then (evI v a : AdicCompletionAt v) else 0)
    ((insert v₀ S).eventually_cofinite_notMem.mono fun v hv => by rw [if_neg hv]; simp) (insert v₀ S) h2
  have dn : DenseRange (mixedEmbedding K) := by
    let b := mixedEmbedding.latticeBasis K
    have := b.equivFun.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
      b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
    refine this.mono ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨∑ i, (q i : K) * integralBasis K i, ?_⟩
    simp only [Function.comp, Module.Basis.equivFun_symm_apply, map_sum, map_mul, b,
      mixedEmbedding.latticeBasis_apply, Pi.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext <;> simp
  obtain ⟨t, ht⟩ := dn.exists_mem_open (s := {x | ∀ v, 0 < (a.1.1 v : ℝ) * x.1 v}) (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (by fun_prop))
    ⟨(fun v => a.1.1 v, 0), fun v => mul_self_pos.2 (Units.ne_zero _)⟩
  let M : ℕ := 2 * ∏ v ∈ insert v₀ S, Ideal.absNorm v.asIdeal
  have M1 : (1 : ℝ) < M := by
    have : 0 < ∏ v ∈ insert v₀ S, Ideal.absNorm v.asIdeal := Finset.prod_pos fun v _ =>
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
    exact_mod_cast (by omega : 1 < M)
  have e1 : ∀ v ∈ insert v₀ S, ∀ᶠ n in atTop, algebraMap K (AdicCompletionAt v) (q + M ^ n * t) ∈ W v := fun v hv => by
    have m : ‖(M : AdicCompletionAt v)‖ < 1 := by
      rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap K _), val_alg,
        ← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_lt_one_iff_mem]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Pl K => Ideal.absNorm v.asIdeal) hv
      simp only [M, hc]; push_cast
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one m).mul_const (algebraMap K (AdicCompletionAt v) t)).const_add
      (algebraMap K (AdicCompletionAt v) q)
    rw [zero_mul, add_zero] at this
    simp only [map_add, map_mul, map_pow, map_natCast]
    refine this.eventually (isOpen_interior.mem_nhds (h1 v hv (?_ : _ ∈ _)))
    have := h3 v hv
    rw [if_pos hv] at this
    rwa [mem_closedBall_iff_norm']
  have e2 : ∀ v : {w : InfinitePlace K // w.IsReal}, ∀ᶠ n in atTop,
      0 < (a.1.1 v : ℝ) * InfinitePlace.embedding_of_isReal v.2 (q + M ^ n * t) := fun v => by
    have := (tendsto_atTop_add_const_left _ ((a.1.1 v : ℝ) * InfinitePlace.embedding_of_isReal v.2 q)
      ((tendsto_pow_atTop_atTop_of_one_lt M1).atTop_mul_const (ht v))).eventually_gt_atTop 0
    refine this.mono fun n hn => hn.trans_eq ?_
    simp only [map_add, map_mul, map_pow, map_natCast]
    change _ + _ * (_ * InfinitePlace.embedding_of_isReal v.2 t) = _
    ring
  obtain ⟨n, n1, n2⟩ := (((eventually_all_finset _).2 e1).and (eventually_all.2 e2)).exists
  have n0 : q + M ^ n * t ≠ 0 := fun e => by
    obtain ⟨b, -, hb⟩ := interior_subset (n1 v₀ (by simp))
    exact b.ne_zero (by rw [hb, e, map_zero])
  refine ⟨Units.mk0 _ n0, fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨b, h4, hb⟩ := interior_subset (n1 v (by simp [hv]))
    rwa [map_mul, map_inv, show evI v (principalIdele₃ K (Units.mk0 _ n0)) = b from Units.ext hb.symm]
  · have := n2 v
    rw [mul_pos_iff, ← div_pos_iff, div_eq_mul_inv] at this
    simpa [principalIdele₃] using this
end B
end IdelicClassFields
namespace IdelicClassFields
theorem openSub : T.OpenSub := fun _ _ _ _ h => ⟨B.C0_le h, B.ex_S h, B.fin_idx h, B.mem_loc h⟩
theorem wa : T.WeakApproximation₂ := fun K _ _ Z S h hp hS => eq_top_iff.2 fun a _ => by
  obtain ⟨u, h1, h2⟩ := B.approx a S (fun v => atI v ⁻¹' Z) fun v =>
    (h.preimage (B.continuous_localIdele₃ v)).mem_nhds (by simp)
  have := B.mem_loc h _ (fun v => if e : v ∈ S then h1 v e else hS v e _) fun v => B.C0_le h (B.realIdele_mem_identityComponent v (h2 v))
  simpa using mul_mem this (hp ⟨u, rfl⟩)
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace Loc
variable {x y z : Pt}
def IsCompletionGaloisByDecomposition (x y : Pt) (f : x.K →+* y.K) : Prop :=
  letI := f.toAlgebra; IsGalois x.K y.K ∧ ∃ r : x.D →* (y.K ≃ₐ[x.K] y.K), Function.Surjective r ∧
    (∀ g, r g = 1 ↔ (g : G) ∈ y.D) ∧ (∀ g b, Valued.v (r g b) = Valued.v b) ∧
    ∀ (g : x.D) (a b : y.k), (b : Qb) = (g : G) a → r g (algebraMap y.k y.K a) = algebraMap y.k y.K b
lemma rel_ne (h : x.FieldWithPlaceLe y) : y.D.relIndex x.D ≠ 0 := by
  obtain ⟨f, hf⟩ := (ext x y h).exists
  rw [← locDeg h hf]
  let _ := f.toAlgebra
  have := fin_ext h.1 hf
  exact Module.finrank_pos.ne'
lemma alg_inj (x : Pt) : Function.Injective (algebraMap x.k x.K) := (algebraMap x.k x.K).injective
lemma gal_top (h : x.FieldWithPlaceLe z) [Normal ℚ z.k] {f} (hf : x.IsExt z f) : IsCompletionGaloisByDecomposition x z f := by
  let _ := f.toAlgebra
  have := fin_ext h.1 hf
  have hσ : ∀ (g : G) (a : z.k), ((g.restrictNormal z.k).toRingEquiv a : Qb) = g a := fun g a =>
    g.restrictNormal_commutes z.k a
  choose F hF using fun g : x.D => A.exists_completion_transport (x := z) (x' := z) (hσ g)
    (by rw [← h.2]; exact (MulAction.mem_stabilizer_iff.1 g.2.1).symm)
  have p : ∀ (g : x.D) (a b : z.k), (b : Qb) = (g : G) a → F g (algebraMap z.k z.K a) = algebraMap z.k z.K b :=
    fun g a b e => ((hF g).ex.2 a).trans (congrArg _ (Subtype.ext ((hσ g a).trans e.symm)))
  have c : ∀ g, Continuous (F g) := fun g => (hF g).ex.1
  have cm : ∀ g a, F g (f a) = f a := fun g => dense_ext ((c g).comp hf.1) hf.1 fun a => by
    rw [hf.2 a (inc h.1 a) rfl]; exact p g _ _ (mem_Gal.1 g.2.2 _ a.2).symm
  let r : x.D →* (z.K ≃ₐ[x.K] z.K) := MonoidHom.mk' (fun g => AlgEquiv.ofRingEquiv (f := F g) (cm g))
    fun a b => AlgEquiv.ext (dense_ext (c _) ((c a).comp (c b)) fun u => by
      change F (a * b) _ = F a (F b _)
      rw [p b u _ (hσ b u), p a _ _ (hσ a _)]
      exact p _ _ _ ((hσ a _).trans (congrArg _ (hσ b u))))
  have k : ∀ g, r g = 1 ↔ (g : G) ∈ z.D := fun g => ⟨fun e => ⟨h.2 ▸ g.2.1, mem_Gal.2 fun a ha => by
      have := (p g ⟨a, ha⟩ _ (hσ g _)).symm.trans (DFunLike.congr_fun e _)
      exact (hσ g ⟨a, ha⟩).symm.trans (congrArg Subtype.val (alg_inj z this))⟩,
    fun e => AlgEquiv.ext (dense_ext (c g) continuous_id fun a => p g a a (mem_Gal.1 e.2 _ a.2).symm)⟩
  have e : r.ker = z.D.subgroupOf x.D := Subgroup.ext k
  have n : Nat.card r.range = Module.finrank x.K z.K := by
    rw [locDeg h hf, Subgroup.relIndex, ← e, Subgroup.index_ker]
  have l : Nat.card (z.K ≃ₐ[x.K] z.K) ≤ Module.finrank x.K z.K := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have l' := Subgroup.card_le_card_group r.range
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ (by omega), r,
    MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ (by omega)), k, fun g => (hF g).val, p⟩
lemma ex_top (y : Pt) : ∃ z : Pt, y.FieldWithPlaceLe z ∧ Normal ℚ z.k :=
  ⟨ptP (IntermediateField.normalClosure ℚ y.k Qb) inferInstance y.P y.max,
    ⟨IntermediateField.le_normalClosure _, rfl⟩, normalClosure.normal ℚ y.k Qb⟩
lemma le_tr (h : x.FieldWithPlaceLe y) (h' : y.FieldWithPlaceLe z) : x.FieldWithPlaceLe z := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
lemma ext_comp (h : x.k ≤ y.k) (h' : y.k ≤ z.k) {f g} (hf : x.IsExt y f) (hg : y.IsExt z g) :
    x.IsExt z (g.comp f) :=
  (isExt_iff (h.trans h')).2 (((isExt_iff h').1 hg).comp ((isExt_iff h).1 hf))
lemma ex_sup {y' : Pt} (e : y.P = y'.P) : ∃ t : Pt, y.FieldWithPlaceLe t ∧ y'.FieldWithPlaceLe t ∧ t.D = y.D ⊓ y'.D :=
  ⟨ptP (y.k ⊔ y'.k) inferInstance y.P y.max, ⟨le_sup_left, rfl⟩, ⟨le_sup_right, e.symm⟩, Subgroup.ext fun g => by
    change g ∈ Dec y.P ∧ g ∈ Gal (y.k ⊔ y'.k) ↔ (g ∈ Dec y.P ∧ _) ∧ g ∈ Dec y'.P ∧ _
    rw [mem_Gal_sup, ← e]; tauto⟩
lemma range_eq_localNormGroup {n : y.Kˣ →* x.Kˣ} (hn : ∀ b, (n b : x.K) = x.nm y b) :
    (n.range : Set x.Kˣ) = x.LocalNormSet y := Set.ext fun _ =>
  ⟨fun ⟨b, e⟩ => ⟨b, e ▸ hn b⟩, fun ⟨b, e⟩ => ⟨b, Units.ext ((hn b).trans e.symm)⟩⟩
lemma localNormSubgroup_eq_range (h : x.FieldWithPlaceLe y) {n : y.Kˣ →* x.Kˣ} (hn : ∀ b, (n b : x.K) = x.nm y b) : NmS x y = n.range := by
  rw [NmS, ← range_eq_localNormGroup hn, Subgroup.closure_eq]
lemma coe_localNormSubgroup (h : x.FieldWithPlaceLe y) : (NmS x y : Set x.Kˣ) = x.LocalNormSet y := by
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom h
  rw [localNormSubgroup_eq_range h hn, range_eq_localNormGroup hn]
lemma pow_relIndex_mem_localNormGroup (h : x.FieldWithPlaceLe y) (a : x.Kˣ) : a ^ y.D.relIndex x.D ∈ x.LocalNormSet y := by
  obtain ⟨f, hf⟩ := (ext x y h).exists
  refine ⟨A.un f a, ?_⟩
  rw [localNorm_eq_of_isCompletionExtension h.1 ((isExt_iff h.1).1 hf), ← locDeg h hf]
  let _ := f.toAlgebra
  exact (Algebra.norm_algebraMap (a : x.K)).symm
lemma localNormGroup_eq_univ (h : x.FieldWithPlaceLe y) (e : y.D = x.D) : x.LocalNormSet y = Set.univ := Set.eq_univ_of_forall fun a => by
  simpa [e] using pow_relIndex_mem_localNormGroup h a
lemma localNormGroup_subset_of_le (h : x.FieldWithPlaceLe y) (h' : y.FieldWithPlaceLe z) : x.LocalNormSet z ⊆ x.LocalNormSet y := fun _ ⟨b, e⟩ => by
  obtain ⟨n, hn⟩ := exists_localNorm_monoidHom h'
  exact ⟨n b, by rw [e, hn, L.localNorm_trans h h']⟩
lemma localNormGroup_mono {y' : Pt} (h : x.FieldWithPlaceLe y) (h' : x.FieldWithPlaceLe y') (l : y'.D ≤ y.D) : x.LocalNormSet y' ⊆ x.LocalNormSet y := fun _ ⟨b, e⟩ => by
  obtain ⟨t, t1, t2, t3⟩ := ex_sup (h.2.symm.trans h'.2)
  obtain ⟨c, hc⟩ : b ∈ y'.LocalNormSet t := by rw [localNormGroup_eq_univ t2 (t3.trans (inf_eq_right.2 l))]; trivial
  exact localNormGroup_subset_of_le h t1 ⟨c, by rw [e, hc, L.localNorm_trans h' t2]⟩
lemma isOpen_localNormGroup (h : x.FieldWithPlaceLe y) : IsOpen (x.LocalNormSet y) := by
  rw [← coe_localNormSubgroup h]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ((pow_nhds x.v (rel_ne h)).mono ?_)
  rintro _ ⟨a, rfl⟩
  exact Subgroup.subset_closure (pow_relIndex_mem_localNormGroup h a)
end Loc
end IdelicClassFields
namespace IdelicClassFields
open Loc
theorem locNm : T.LocalNormSubgroupOpen := fun _ _ h => ⟨coe_localNormSubgroup h, isOpen_localNormGroup h, localNormGroup_eq_univ h, fun _ h' => localNormGroup_mono h h'⟩
theorem locGal : T.LocGal := fun x y h nm f hf => by
  obtain ⟨z, h', hz⟩ := ex_top y
  obtain ⟨j, hj⟩ := (ext y z h').exists
  obtain ⟨g1, r, rs, rk, rv, rp⟩ := gal_top (le_tr h h') (ext_comp h.1 h'.1 hf hj)
  obtain ⟨g2, s, ss, -, -, sp⟩ := gal_top h' hj
  let _ := f.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp f).toAlgebra
  have : IsScalarTower x.K y.K z.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := fin_ext h'.1 hj
  have := fin_ext (h.1.trans h'.1) (ext_comp h.1 h'.1 hf hj)
  have c : ∀ g, Continuous (r g) := fun g => by
    have : ∀ a b, dist (r g a) (r g b) = dist a b := fun a b => by
      simp only [dist_eq_norm, ← map_sub]
      exact le_antisymm (Valued.toNormedField.norm_le_iff.2 (rv g _).le)
        (Valued.toNormedField.norm_le_iff.2 (rv g _).ge)
    exact (Isometry.of_dist_eq this).continuous
  have fx : ∀ g : x.D, (g : G) ∈ y.D → ∀ b, r g (j b) = j b := fun g hg =>
    dense_ext ((c g).comp hj.1) hj.1 fun a => by
      rw [hj.2 a (inc h'.1 a) rfl]; exact rp g _ _ (mem_Gal.1 hg.2 _ a.2).symm
  have rs' : ∀ (g : y.D) (g' : x.D), (g' : G) = g → ∀ b, s g b = r g' b := fun g g' e => by
    have cs : Continuous (s g) := by
      have := ((isExt_iff h'.1).1 hj).smul
      let _ : NontriviallyNormedField y.K := Valued.toNontriviallyNormedField _ _
      exact (s g).toLinearMap.continuous_of_finiteDimensional
    refine dense_ext cs (c g') fun a => ?_
    have := ((g : G).restrictNormal_commutes z.k a)
    rw [sp g a _ this, rp g' a _ (this.trans (by rw [e]; rfl))]
  have key : ∀ (g : x.D) b, ∃ b', j b' = r g (j b) := fun g b =>
    (IsGalois.mem_range_algebraMap_iff_fixed (F := y.K) _).2 fun τ => by
      obtain ⟨t, rfl⟩ := ss τ
      rw [rs' t ⟨t, L.D_le h t.2⟩ rfl]
      have := fx (g⁻¹ * ⟨t, L.D_le h t.2⟩ * g) (by simpa using nm _ (inv_mem g.2) _ t.2) b
      rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
      exact (AlgEquiv.symm_apply_eq _).1 this
  have : Normal x.K (IsScalarTower.toAlgHom x.K y.K z.K).fieldRange :=
    IntermediateField.normal_iff_forall_map_le'.2 fun σ => by
      obtain ⟨g, rfl⟩ := rs σ
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      exact key g b
  have : Normal x.K y.K := Normal.of_algEquiv (h := this)
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom x.K y.K z.K)).symm
  have : Algebra.IsSeparable x.K y.K := Algebra.isSeparable_tower_bot_of_isSeparable x.K y.K z.K
  have cm : ∀ g b, j (AlgEquiv.restrictNormalHom y.K (r g) b) = r g (j b) := fun g b =>
    (r g).restrictNormal_commutes y.K b
  have p : ∀ (g : x.D) (a b : y.k), (b : Qb) = (g : G) a →
      AlgEquiv.restrictNormalHom y.K (r g) (algebraMap y.k y.K a) = algebraMap y.k y.K b := fun g a b e =>
    j.injective (by rw [cm, hj.2 a (inc h'.1 a) rfl, hj.2 b (inc h'.1 b) rfl]; exact rp g _ _ e)
  refine ⟨{}, (AlgEquiv.restrictNormalHom y.K).comp r,
    (AlgEquiv.restrictNormalHom_surjective z.K).comp rs, fun g => ⟨fun e => ⟨h.2 ▸ g.2.1, mem_Gal.2 fun a ha => ?_⟩,
    fun e => AlgEquiv.ext fun b => j.injective ((cm g b).trans (fx g e b))⟩, fun g b => ?_, p⟩
  · have h1 := (cm g (algebraMap y.k y.K ⟨a, ha⟩)).symm.trans (congrArg j (DFunLike.congr_fun e _))
    have h2 := (g : G).restrictNormal_commutes z.k (inc h'.1 ⟨a, ha⟩)
    rw [AlgEquiv.one_apply, hj.2 _ (inc h'.1 ⟨a, ha⟩) rfl, rp g _ _ h2] at h1
    exact h2.symm.trans (congrArg Subtype.val (alg_inj z h1))
  · obtain ⟨e, e0, he⟩ := ((isExt_iff h'.1).1 hj).val (liesOver_of_le h')
    have := rv g (j b)
    rw [← cm, he, he] at this
    exact (pow_left_inj₀ zero_le zero_le e0).1 this
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter NumberField.InfinitePlace
noncomputable section
namespace IdelicClassFields
namespace B
lemma sign_norm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : {w : InfinitePlace K // w.IsReal}) {u : L} (hu : u ≠ 0) :
    0 < embedding_of_isReal v.2 (Algebra.norm K u) *
      ∏ w : {w : InfinitePlace L // w.IsReal} with w.1.comap (algebraMap K L) = v.1, embedding_of_isReal w.2 u := by
  let _ : Algebra K ℂ := v.1.embedding.toAlgebra
  have hv : ∀ a, starRingEnd ℂ (algebraMap K ℂ a) = algebraMap K ℂ a := fun a =>
    RingHom.congr_fun (isReal_iff.1 v.2) a
  let g : (L →ₐ[K] ℂ) → (L →ₐ[K] ℂ) := fun σ => ⟨(starRingEnd ℂ).comp σ, fun a => by simp [hv]⟩
  have n0 : ∀ σ : L →ₐ[K] ℂ, σ u ≠ 0 := fun σ => (map_ne_zero σ).2 hu
  have e := Algebra.norm_eq_prod_embeddings K ℂ u
  rw [← Finset.prod_filter_mul_prod_filter_not _ fun σ => g σ = σ] at e
  have e1 : ∏ σ with g σ = σ, σ u = ∏ w : {w : InfinitePlace L // w.IsReal} with w.1.comap (algebraMap K L) = v.1,
      (embedding_of_isReal w.2 u : ℂ) := by
    have r : ∀ σ, g σ = σ → ComplexEmbedding.IsReal (σ : L →+* ℂ) := fun σ h =>
      ComplexEmbedding.isReal_iff.2 (congrArg (fun x : L →ₐ[K] ℂ => (x : L →+* ℂ)) h)
    refine Finset.prod_bij (fun σ h => ⟨mk σ, σ, r σ (Finset.mem_filter.1 h).2, rfl⟩) (fun σ h => ?_)
      (fun σ h τ h' e => ?_) (fun w hw => ?_) fun σ h => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, comap_mk, AlgHom.comp_algebraMap]
      exact mk_embedding _
    · rcases mk_eq_iff.1 (congrArg Subtype.val e) with e | e
      · exact AlgHom.coe_ringHom_injective e
      · exact (Finset.mem_filter.1 h).2.symm.trans (AlgHom.coe_ringHom_injective e)
    · have h1 : w.1.embedding.comp (algebraMap K L) = algebraMap K ℂ := by
        have := (Finset.mem_filter.1 hw).2
        rw [← mk_embedding w.1, comap_mk] at this
        rw [← embedding_mk_eq_of_isReal (φ := w.1.embedding.comp _) ((isReal_iff.1 w.2).comp _), this]; rfl
      exact ⟨⟨w.1.embedding, RingHom.congr_fun h1⟩, by
        simpa using AlgHom.coe_ringHom_injective (ComplexEmbedding.isReal_iff.1 (isReal_iff.1 w.2)),
        Subtype.ext (mk_embedding _)⟩
    · rw [embedding_of_isReal_apply, embedding_mk_eq_of_isReal (r σ (Finset.mem_filter.1 h).2)]; rfl
  have e2 : ∏ σ with ¬ g σ = σ, σ u / (‖σ u‖ : ℂ) = 1 :=
    Finset.prod_involution (fun σ _ => g σ) (fun σ _ => by
        have : (‖σ u‖ : ℂ) ≠ 0 := by simpa using n0 σ
        change _ * (starRingEnd ℂ (σ u) / (‖starRingEnd ℂ (σ u)‖ : ℝ)) = 1
        rw [RCLike.norm_conj, div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        field_simp; push_cast; ring)
      (fun σ h _ => (Finset.mem_filter.1 h).2)
      (fun σ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => (Finset.mem_filter.1 h).2 (by
        rw [← e]; ext x; simp [g])⟩) fun σ _ => by ext x; simp [g]
  rw [Finset.prod_div_distrib, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun σ _ => by simpa using n0 σ)] at e2
  rw [e1, e2, RingHom.algebraMap_toAlgebra, ← embedding_of_isReal_apply v.2] at e
  norm_cast at e
  rw [e, mul_right_comm]
  exact mul_pos (mul_self_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => (map_ne_zero _).2 hu))
    (Finset.prod_pos fun σ _ => norm_pos_iff.2 (n0 σ))
variable {k L : Fld} [NumberField k] [NumberField L] (h : k ≤ L)
def localNormHom₃ (v : Pl k) (w : Pl L) : (AdicCompletionAt w)ˣ →* (AdicCompletionAt v)ˣ := if hw : w ∈ placesOver₂ h v then
  (letI := (exT ⟨w, hw⟩).toAlgebra; Units.map (Algebra.norm (AdicCompletionAt v))) else 1
variable {h} {v : Pl k} {w : Pl L}
lemma coe_placeNorm (hw : w ∈ placesOver₂ h v) (b) : (localNormHom₃ h v w b : AdicCompletionAt v) = (ptV k v).nm (ptV L w) b.val := by
  rw [localNormHom₃, dif_pos hw]; exact (localNorm_eq_of_isCompletionExtension (x := ptV k v) (y := ptV L w) h (isCompletionExtension_placesAboveAlong ⟨w, hw⟩) _).symm
lemma continuous_placeNorm : Continuous (localNormHom₃ h v w) := by
  unfold localNormHom₃; split_ifs with hw
  exacts [Continuous.units_map _ (isCompletionExtension_placesAboveAlong ⟨w, hw⟩).continuous_norm_of_isCompletionExtension, continuous_const]
lemma placeNorm_mem_units {b} (hb : b ∈ LocalUnitGroup w) : localNormHom₃ h v w b ∈ LocalUnitGroup v := by
  unfold localNormHom₃; split_ifs with hw
  exacts [mem_localUnitGroup_iff_valued.2 ((isCompletionExtension_placesAboveAlong ⟨w, hw⟩).norm_unit_of_isCompletionExtension (mem_localUnitGroup_iff_valued.1 hb)), one_mem _]
lemma over_of (hw : w ∈ placesOver₂ h v) : (ptV L w).P.under (𝓞 k) = v.asIdeal := by
  rw [← (mem_plOver h v).1 hw, ← show (ptV L w).P.under (𝓞 L) = w.asIdeal from (ptV L w).ov]; rfl
lemma place_under_unique {v'} (h1 : w ∈ placesOver₂ h v) (h2 : w ∈ placesOver₂ h v') : v = v' :=
  HeightOneSpectrum.ext (((mem_plOver h v).1 h1).symm.trans ((mem_plOver h v').1 h2))
lemma mem_units_of_placeNorm_mem_units (hw : w ∈ placesOver₂ h v) {b} (hb : localNormHom₃ h v w b ∈ LocalUnitGroup v) : b ∈ LocalUnitGroup w := by
  let x := mvP (ptV k v) _ (ptV L w).max (over_of hw)
  have l : x.FieldWithPlaceLe (ptV L w) := ⟨h, rfl⟩
  obtain ⟨-, f, f0, hf, -⟩ := weil.sub _ _ l
  have := WeilGroupLocal.L.ord_localNorm_eq_inertiaDeg_mul l f0 (hf.trans rfl) (coe_placeNorm hw b)
  exact (mul_eq_zero.1 (this.symm.trans (mem_localUnitGroup_iff_ord.1 hb))).resolve_left (by omega)
lemma ex_n (h : k ≤ L) (b : IdeleGroup₂ L) : ∃ a : IdeleGroup₂ k, a.1 = (fun v => ∏ w with reBelow h w = v, b.1.1 w, 1) ∧
    ∀ v, evI v a = ∏ w ∈ placesOver₂ h v, localNormHom₃ h v w (evI w b) := by
  obtain ⟨T, hT⟩ := R.exists_finset_ideleComponent_mem_units b
  obtain ⟨S, hS⟩ := ((tends_bi (h := h)).eventually_ge_atTop T).exists
  obtain ⟨y, hy⟩ := exists_unit (E := k) (fun v => (∏ w ∈ placesOver₂ h v, localNormHom₃ h v w (evI w b) : (AdicCompletionAt v)ˣ))
    (fun v => Units.ne_zero _) (S.eventually_cofinite_notMem.mono fun v hv => mem_localUnitGroup_iff_valued.1 (prod_mem fun w hw =>
      placeNorm_mem_units (hT w fun n => by
        obtain ⟨v', h1, h2⟩ := Finset.mem_biUnion.1 (hS n)
        exact hv (place_under_unique h2 hw ▸ h1))))
  exact ⟨(_, y), rfl, fun v => Units.ext (hy v)⟩
def nI (h : k ≤ L) : IdeleGroup₂ L →* IdeleGroup₂ k := MonoidHom.mk' (fun b => (ex_n h b).choose) fun a b =>
  idele_ext₂ (by
    rw [(ex_n h _).choose_spec.1, Prod.fst_mul (ex_n h a).choose, (ex_n h a).choose_spec.1, (ex_n h b).choose_spec.1]
    ext <;> simp [Finset.prod_mul_distrib]) fun v => by
    rw [map_mul, (ex_n h _).choose_spec.2, (ex_n h a).choose_spec.2, (ex_n h b).choose_spec.2]
    simp [Finset.prod_mul_distrib]
lemma ideleNorm_fst₂ (b) : (nI h b).1 = (fun v => ∏ w with reBelow h w = v, b.1.1 w, 1) := (ex_n h b).choose_spec.1
lemma ideleComponent_ideleNorm (v b) : evI v (nI h b) = ∏ w ∈ placesOver₂ h v, localNormHom₃ h v w (evI w b) := (ex_n h b).choose_spec.2 v
lemma continuous_ideleNorm₂ : Continuous (nI h) := continuous_of_continuousAt_one _ (by
  rw [ContinuousAt, map_one]
  refine tends_unit ?_ (Eventually.mono (p := (· ∈ UnitIdelesOutside ∅)) ((isOpen_unitIdelesOutside ∅).mem_nhds (one_mem _)) fun b hb v => ?_)
    fun v => ?_
  · simp only [ideleNorm_fst₂]
    exact Continuous.tendsto' (by fun_prop) _ _ (by ext <;> simp)
  · rw [ideleComponent_ideleNorm]; exact prod_mem fun w _ => placeNorm_mem_units (mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 hb w (by simp)))
  · simp only [ideleComponent_ideleNorm]
    exact (continuous_finsetProd _ fun w _ => continuous_placeNorm.comp (continuous_ideleComponent₂ w)).tendsto' _ _ (by simp))
lemma ideleNorm_localIdele (hw : w ∈ placesOver₂ h v) (b) : nI h (atI w b) = atI v (localNormHom₃ h v w b) :=
  idele_ext₂ (by rw [ideleNorm_fst₂, localIdele_fst, localIdele_fst]; ext <;> simp) fun v' => by
    rw [ideleComponent_ideleNorm]
    by_cases e : v' = v
    · subst e
      rw [ideleComponent_localIdele, Finset.prod_eq_single_of_mem w hw fun w' _ e => by rw [ideleComponent_localIdele_of_ne e, map_one], ideleComponent_localIdele]
    · rw [ideleComponent_localIdele_of_ne e]
      exact Finset.prod_eq_one fun w' h' => by
        rw [ideleComponent_localIdele_of_ne (by rintro rfl; exact e (place_under_unique h' hw)), map_one]
lemma ideleNorm_realIdele₂ (w b) : nI h (atR w b) = atR (reBelow h w) b :=
  idele_ext₂ (by
    rw [ideleNorm_fst₂]
    refine Prod.ext (funext fun v => ?_) rfl
    change ∏ w' with reBelow h w' = v, Pi.mulSingle (M := fun _ => ℝˣ) w b w' =
      Pi.mulSingle (M := fun _ => ℝˣ) (reBelow h w) b v
    simp [Pi.mulSingle_apply, eq_comm]) fun v => by
    rw [ideleComponent_ideleNorm]; exact Finset.prod_eq_one fun w' _ => map_one _
lemma ideleNorm_complex_eq_one (z) : nI h ((1, z), 1) = 1 :=
  idele_ext₂ (by rw [ideleNorm_fst₂]; ext <;> simp) fun v => by rw [ideleComponent_ideleNorm]; exact Finset.prod_eq_one fun w' _ => map_one _
lemma ideleNorm_principalIdele (u : Lˣ) (a : kˣ)
    (e : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; (a : k) = Algebra.norm k (u : L)) :
    nI h (principalIdele₃ L u) * (principalIdele₃ k a)⁻¹ ∈ C0 k := by
  refine ⟨congrArg Prod.snd (idele_ext₂ (a := (1, (nI h (principalIdele₃ L u) * (principalIdele₃ k a)⁻¹).2)) (b := 1) rfl fun v => ?_), fun v => ?_⟩
  · change evI v (nI h (principalIdele₃ L u) * (principalIdele₃ k a)⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one, ideleComponent_ideleNorm]
    refine Units.ext ?_
    change _ = algebraMap k _ a
    rw [e, norm_eq_prod_localNorm h v, Units.coe_prod]
    exact Finset.prod_congr rfl fun w hw => coe_placeNorm hw _
  · let _ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    have := sign_norm v u.ne_zero
    rw [← e, mul_comm, mul_pos_iff, ← div_pos_iff, div_eq_mul_inv] at this
    simp only [ideleNorm_fst₂, principalIdele₃, reBelow, Subtype.ext_iff, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_prod]
    exact this
end B
end IdelicClassFields
end
end
section
open Subgroup
namespace IdelicClassFields
namespace B
variable {M' M M'' : Type} [CommGroup M'] [CommGroup M] [CommGroup M''] {i : M' →* M} {p : M →* M''}
  {f' g' : M' →* M'} {f g : M →* M} {f'' g'' : M'' →* M''}
lemma h_mid (N : Subgroup M) (h : f.comp g = 1) :
    g.range.relIndex f.ker = g.range.relIndex (f.ker ⊓ N) * (g.range ⊔ N).relIndex f.ker := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  rw [← relIndex_sup_left (f.ker ⊓ N), ← inf_relIndex_right (g.range ⊔ N), inf_comm (g.range ⊔ N),
    show f.ker ⊓ (g.range ⊔ N) = g.range ⊔ f.ker ⊓ N by
      rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm],
    relIndex_mul_relIndex _ _ _ le_sup_left (sup_le l inf_le_left)]
lemma h_sub (hi : Function.Injective i) (h : f.comp g = 1) (e1 : i.comp f' = f.comp i) (e2 : i.comp g' = g.comp i) :
    g'.range.relIndex f'.ker = (i.range.map g).relIndex (i.range ⊓ g.range) * g.range.relIndex (f.ker ⊓ i.range) := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  have a : g'.range.map i = i.range.map g := by rw [MonoidHom.map_range, MonoidHom.map_range, e2]
  have b : f'.ker.map i = f.ker ⊓ i.range := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(DFunLike.congr_fun e1 y).symm.trans (by simpa using congrArg i hy), y, rfl⟩
    · rintro ⟨hy, y, rfl⟩
      exact ⟨y, hi ((DFunLike.congr_fun e1 y).trans (by simpa using hy)), rfl⟩
  rw [← relIndex_map_map_of_injective _ _ hi, a, b, ← inf_relIndex_right g.range,
    show g.range ⊓ (f.ker ⊓ i.range) = i.range ⊓ g.range by rw [← inf_assoc, inf_eq_left.2 l, inf_comm],
    relIndex_mul_relIndex _ _ _ (le_inf (a ▸ map_le_range _ _) (map_le_range _ _))
      (le_inf (inf_le_right.trans l) inf_le_left)]
lemma h_quo (hp : Function.Surjective p) (h : f.comp g = 1) (e1 : p.comp f = f''.comp p) (e2 : p.comp g = g''.comp p) :
    g''.range.relIndex f''.ker = (g.range ⊔ p.ker).relIndex f.ker * (p.ker.map f).relIndex (p.ker ⊓ f.range) := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  have a : g''.range = g.range.map p := by
    rw [MonoidHom.map_range, e2, ← MonoidHom.map_range, p.range_eq_top_of_surjective hp, MonoidHom.range_eq_map]
  have b : f''.ker = (p.ker.comap f).map p := by
    rw [MonoidHom.comap_ker, e1, ← MonoidHom.comap_ker, map_comap_eq_self_of_surjective hp]
  have c : p.ker ≤ p.ker.comap f := fun x hx => by
    simpa [show p x = 1 from hx] using DFunLike.congr_fun e1 x
  have d : f.ker ≤ p.ker.comap f := fun x hx => by simp [show f x = 1 from hx]
  rw [a, b, relIndex_map_map, sup_eq_left.2 c, inf_comm p.ker, ← map_comap_eq, relIndex_map_map, sup_eq_left.2 d,
    ← relIndex_mul_relIndex _ (p.ker ⊔ f.ker) _ (by rw [sup_comm]; exact sup_le_sup_left l _) (sup_le c d),
    ← relIndex_sup_right f.ker, sup_comm g.range, sup_comm f.ker, sup_right_comm, sup_assoc, sup_eq_left.2 l]
lemma h_fin [Finite M] (h : f.comp g = 1) : g.range.relIndex f.ker * (Nat.card g.range * Nat.card f.range) = Nat.card M := by
  have l : g.range ≤ f.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
  rw [← f.ker.card_mul_index, index_ker, ← mul_assoc, ← relIndex_bot_left, ← relIndex_bot_left f.ker,
    ← relIndex_mul_relIndex _ _ _ bot_le l, mul_comm (relIndex ⊥ _)]
end B
end IdelicClassFields
namespace IdelicClassFields
theorem herbrand_holds : T.HerbrandMultiplicativity := fun M' M M'' _ _ _ i p f' g' f g f'' g'' hi hp e fg gf a b c d => by
  dsimp only
  have fin : Finite M → g.range.relIndex f.ker = f.range.relIndex g.ker ∧ g.range.relIndex f.ker ≠ 0 := fun _ => by
    have x := B.h_fin fg
    have y := B.h_fin gf
    have z : Nat.card M ≠ 0 := Nat.card_pos.ne'
    rw [mul_comm (Nat.card f.range)] at y
    exact ⟨mul_right_cancel₀ (right_ne_zero_of_mul (x ▸ z)) (x.trans y.symm), left_ne_zero_of_mul (x ▸ z)⟩
  refine ⟨?_, ?_, ?_, ?_, fin⟩ <;>
  rw [B.h_sub hi fg a b, B.h_sub hi gf b a, B.h_quo hp fg c d, B.h_quo hp gf d c, e,
    B.h_mid p.ker fg, B.h_mid p.ker gf]
  · simp only [mul_ne_zero_iff]; tauto
  · simp only [mul_ne_zero_iff]; tauto
  · simp only [mul_ne_zero_iff]; tauto
  · intro _ _; ring
end IdelicClassFields
end
section
open scoped NumberField Pointwise Classical Topology Valued
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter NumberField.InfinitePlace
noncomputable section
namespace IdelicClassFields
namespace B
variable {k L : Fld} [NumberField k] [NumberField L] {h : k ≤ L} {v : Pl k} {w w' : Pl L}
lemma range_placeNorm (hw : w ∈ placesOver₂ h v) : ((localNormHom₃ h v w).range : Set (AdicCompletionAt v)ˣ) = (ptV k v).LocalNormSet (ptV L w) :=
  Set.ext fun _ => ⟨fun ⟨b, e⟩ => ⟨b, e ▸ coe_placeNorm hw b⟩, fun ⟨b, e⟩ => ⟨b, Units.ext ((coe_placeNorm hw b).trans e.symm)⟩⟩
lemma range_eq (hG : GalOver k L) (hw : w ∈ placesOver₂ h v) (hw' : w' ∈ placesOver₂ h v) :
    (localNormHom₃ h v w).range ≤ (localNormHom₃ h v w').range := by
  have := (ptV L w).max.isPrime
  have := (ptV L w').max.isPrime
  obtain ⟨s, hs, e⟩ := trans_primes k _ _ ((over_of hw').trans (over_of hw).symm)
  let x := mvP (ptV k v) _ (ptV L w').max (over_of hw')
  obtain ⟨y, l, e1, e2⟩ := pull_pt (x := x) (hP' := e ▸ (ptV L w).max) (ho' := e ▸ over_of hw) hs
    (y' := ptV L w) ⟨h, e.symm⟩
  have : x.LocalNormSet y ⊆ x.LocalNormSet (ptV L w') := Loc.localNormGroup_mono ⟨h, rfl⟩ l fun g hg => by
    have h1 := (e1 (s * g * s⁻¹)).2 (by simpa [mul_assoc] using hg)
    exact ⟨l.2 ▸ hg.1, show g ∈ Gal L by simpa [mul_assoc] using hG.2 s⁻¹ (inv_mem hs) _ h1.2⟩
  intro a ha
  rw [← SetLike.mem_coe, range_placeNorm hw] at ha
  rw [← SetLike.mem_coe, range_placeNorm hw']
  exact this (e2 ▸ ha)
lemma ex_w (h : k ≤ L) (v : Pl k) : ∃ w, w ∈ placesOver₂ h v :=
  (A.exists_place_over₄ (IntermediateField.inclusion h).toRingHom v).imp fun _ => (mem_plOver h v).2
lemma re_iff (hG : GalOver k L) (v : {w : InfinitePlace k // w.IsReal}) :
    (∃ w, reBelow h w = v) ↔ ∀ c, IsConjAt k v.1 c → c ∈ Gal L := by
  constructor
  · rintro ⟨w, rfl⟩ c ⟨φ, h1, h2⟩
    obtain ⟨φ₀, h0⟩ := exists_ext L w.1.embedding
    let _ : Algebra Qb ℂ := φ₀.toAlgebra
    have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
    let s : G := φ.toRatAlgHom.restrictNormal' Qb
    have hs : ∀ x, φ₀ (s x) = φ x := φ.toRatAlgHom.restrictNormal_commutes Qb
    have r := isReal_iff.1 w.2
    have e : φ.comp (algebraMap k Qb) = w.1.embedding.comp (IntermediateField.inclusion h).toRingHom := by
      have h1 : InfinitePlace.mk _ = w.1.comap (IntermediateField.inclusion h).toRingHom := h1
      rw [← mk_embedding w.1, comap_mk] at h1
      rw [← embedding_mk_eq_of_isReal (r.comp _), ← h1,
        embedding_mk_eq_of_isReal (isReal_mk_iff.1 (h1 ▸ isReal_mk_iff.2 (r.comp _)))]
    have sk : s ∈ Gal k := mem_Gal.2 fun z hz => φ₀.injective ((hs z).trans
      ((RingHom.congr_fun e ⟨z, hz⟩).trans (h0 ⟨z, h hz⟩).symm))
    refine mem_Gal.2 fun z hz => φ.injective ((h2 z).trans ?_)
    have m : s z ∈ L := mem_of_fixed fun g hg => by
      simpa using congrArg s (mem_Gal.1 (hG.2 s⁻¹ (inv_mem sk) g hg) z hz)
    rw [← hs, h0 ⟨_, m⟩]; exact RingHom.congr_fun r _
  · intro H
    obtain ⟨φ, h0⟩ := exists_ext k v.1.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have e : mk (φ.comp (algebraMap k Qb)) = v.1 := by
      rw [show φ.comp (algebraMap k Qb) = v.1.embedding from RingHom.ext h0, mk_embedding]
    have := H c ⟨φ, e, hc⟩
    exact ⟨⟨mk (φ.comp (algebraMap L Qb)), _, RingHom.ext fun z =>
      (hc z).symm.trans (congrArg φ (mem_Gal.1 this z z.2)), rfl⟩, Subtype.ext e⟩
lemma mem_normIdeles_iff (hG : GalOver k L) (a : IdeleGroup₂ k) : a ∈ NmI k L ↔
    (∀ v, ∀ w ∈ placesOver₂ h v, evI v a ∈ (localNormHom₃ h v w).range) ∧ ∀ v, (∀ w, reBelow h w ≠ v) → 0 < (a.1.1 v : ℝ) := by
  refine and_congr ⟨fun H v w hw => ?_, fun H v P hP ho y l e => ?_⟩ (forall_congr' fun v => ?_)
  · rw [← SetLike.mem_coe, range_placeNorm hw]
    exact H v _ (ptV L w).max (over_of hw) (ptV L w) ⟨h, rfl⟩ rfl
  · subst e
    have hw : y.v ∈ placesOver₂ h v := mem_placesAboveAlong_iff.2 (liesOver_of_le l)
    have := H v _ hw
    rw [← SetLike.mem_coe, range_placeNorm hw] at this
    exact this
  · have := (re_iff (h := h) hG v).not
    push Not at this
    exact ⟨fun H n => let ⟨c, a, b⟩ := this.1 n; H c a b, fun H c a b => H (this.2 ⟨c, a, b⟩)⟩
lemma mem_normIdeles_iff_range_sup (hG : GalOver k L) (a : IdeleGroup₂ k) : a ∈ NmI k L ↔ a ∈ (nI h).range ⊔ C0 k := by
  rw [mem_normIdeles_iff (h := h) hG]
  constructor
  · rintro ⟨h1, h2⟩
    choose W hW using ex_w h
    choose b hb using fun v => h1 v _ (hW v)
    let u : Pl L → Pl k := A.und (IntermediateField.inclusion h).toRingHom
    have hu : ∀ w, w ∈ placesOver₂ h (u w) := fun w => mem_placesAboveAlong_iff.2 (A.liesOver_placeUnder _ w)
    let B : ∀ w, (AdicCompletionAt w)ˣ := fun w => if e : W (u w) = w then e ▸ b (u w) else 1
    have hB : ∀ v, B (W v) = b v := fun v => by
      have e := place_under_unique (hu (W v)) (hW v)
      have : ∀ v', v' = v → ∀ e : W v' = W v, e ▸ b v' = b v := by rintro _ rfl _; rfl
      simp only [B, dif_pos (congrArg W e)]
      exact this _ e _
    have hB' : ∀ v, ∀ w ∈ placesOver₂ h v, w ≠ W v → B w = 1 := fun v w hw n =>
      dif_neg fun e => n (by rw [← e, place_under_unique (hu w) hw])
    obtain ⟨T, hT⟩ := R.exists_finset_ideleComponent_mem_units a
    obtain ⟨y, hy⟩ := exists_unit (E := L) (fun w => B w) (fun w => Units.ne_zero _)
      ((T.image W).eventually_cofinite_notMem.mono fun w hw => mem_localUnitGroup_iff_valued.1 (by
        by_cases e : w = W (u w)
        · rw [e, hB]
          exact mem_units_of_placeNorm_mem_units (hW _) (hb _ ▸ hT _ fun n => hw (e ▸ Finset.mem_image_of_mem W n))
        · rw [hB' _ _ (hu w) e]; exact one_mem _))
    rw [idele_eq_real_mul_complex_mul_finite a]
    refine mul_mem (mul_mem (prod_mem fun v _ => ?_) (Subgroup.mem_sup_right ⟨rfl, fun _ => by simp⟩))
      (Subgroup.mem_sup_left ⟨(1, y), idele_ext₂ (by rw [ideleNorm_fst₂]; ext <;> simp) fun v => ?_⟩)
    · by_cases e : ∃ w, reBelow h w = v
      · obtain ⟨w, rfl⟩ := e
        exact Subgroup.mem_sup_left ⟨_, ideleNorm_realIdele₂ w _⟩
      · exact Subgroup.mem_sup_right (realIdele_mem_identityComponent v (h2 v (not_exists.1 e)))
    · have : ∀ w, evI w ((1, y) : IdeleGroup₂ L) = B w := fun w => Units.ext (hy w)
      rw [ideleComponent_ideleNorm, Finset.prod_eq_single_of_mem _ (hW v) fun w hw n => by rw [this, hB' v w hw n, map_one],
        this, hB, hb]; rfl
  · intro H
    obtain ⟨_, ⟨b, rfl⟩, c, hc, rfl⟩ := Subgroup.mem_sup.1 H
    refine ⟨fun v w hw => ?_, fun v n => ?_⟩
    · rw [map_mul, show evI v c = 1 from Units.ext (by rw [coe_ideleComponent₂, hc.1]; rfl), mul_one, ideleComponent_ideleNorm]
      exact prod_mem fun w' h' => range_eq hG h' hw ⟨_, rfl⟩
    · simpa [ideleNorm_fst₂, Finset.filter_false_of_mem fun w _ => n w] using hc.2 v
lemma isN (h : k ≤ L) : T.IsIdelicNorm h (nI h) := ⟨continuous_ideleNorm₂, ideleNorm_principalIdele, fun _ _ hw b _ e =>
  (ideleNorm_localIdele hw b).trans (congrArg _ (Units.ext ((coe_placeNorm hw b).trans e.symm))), ideleNorm_realIdele₂, ideleNorm_complex_eq_one, mem_normIdeles_iff_range_sup⟩
lemma closure_idelicNorms_eq (hG : GalOver k L) : Subgroup.closure (NmI k L) = (nI hG.1).range ⊔ C0 k := by
  rw [show NmI k L = ((nI hG.1).range ⊔ C0 k : Subgroup _) from Set.ext (mem_normIdeles_iff_range_sup hG), Subgroup.closure_eq]
lemma isOpen_normIdeles (hU : T.LocUnr) (hG : GalOver k L) : IsOpen (NmI k L) := by
  have h := hG.1
  obtain ⟨n, n0, hn⟩ := ram_finite L
  have f : ∀ᶠ v : Pl k in cofinite, v.valuation k (n : k) = 1 := val_one_ae (by exact_mod_cast n0)
  let S := (eventually_cofinite.1 f).toFinset
  rw [show NmI k L = ((nI hG.1).range ⊔ C0 k : Subgroup _) from Set.ext (mem_normIdeles_iff_range_sup hG)]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  choose W hW using ex_w h
  have e1 : ∀ᶠ a : IdeleGroup₂ k in 𝓝 1, ∀ v ∈ S, evI v a ∈ (localNormHom₃ h v (W v)).range := (eventually_all_finset S).2 fun v _ =>
    ((continuous_ideleComponent₂ v).tendsto' 1 1 (map_one _)).eventually (IsOpen.mem_nhds (show IsOpen ((localNormHom₃ h v (W v)).range : Set (AdicCompletionAt v)ˣ) by
      rw [range_placeNorm (hW v)]
      exact Loc.isOpen_localNormGroup (x := mvP (ptV k v) _ (ptV L (W v)).max (over_of (hW v))) ⟨h, rfl⟩) (one_mem (localNormHom₃ h v (W v)).range))
  have e2 : ∀ᶠ a : IdeleGroup₂ k in 𝓝 1, ∀ v, 0 < (a.1.1 v : ℝ) := eventually_all.2 fun v =>
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
  filter_upwards [e1, e2, (isOpen_unitIdelesOutside ∅).mem_nhds (one_mem _)] with a a1 a2 a3
  refine (mem_normIdeles_iff_range_sup hG a).1 ((mem_normIdeles_iff (h := h) hG a).2 ⟨fun v w hw => ?_, fun v _ => a2 v⟩)
  by_cases hv : v ∈ S
  · exact range_eq hG (hW v) hw (a1 v hv)
  · rw [← SetLike.mem_coe, range_placeNorm hw]
    refine hU (mvP (ptV k v) _ (ptV L w).max (over_of hw)) (ptV L w) ⟨h, rfl⟩ (fun g hg => ⟨Ideal.inertia_le_stabilizer _ hg.1,
      hn _ (fun m => hv ((Set.Finite.mem_toFinset _).2 (ne_of_lt ?_))) hg.1⟩) _ (mem_localUnitGroup_iff_valued.2 (mem_unitIdelesOutside_iff.1 a3 v (by simp)))
    rw [← map_natCast (algebraMap (𝓞 k) k), HeightOneSpectrum.valuation_lt_one_iff_mem, ← over_of hw]
    simpa [Ideal.under, Ideal.mem_comap] using m
end B
end IdelicClassFields
namespace IdelicClassFields
theorem idelicNormExistence_holds : T.IdelicNormExistence := fun _ _ _ _ h => ⟨_, B.isN h⟩
theorem normGroup_properties (hU : T.LocUnr) : T.NormGroupProperties := fun k L _ hL hG => by
  have : NumberField L := { to_finiteDimensional := hL }
  have e : (Subgroup.closure (NmI k L) : Set (IdeleGroup₂ k)) = NmI k L := by
    rw [B.closure_idelicNorms_eq hG]; exact Set.ext fun a => (B.mem_normIdeles_iff_range_sup hG a).symm
  refine ⟨Subgroup.isOpen_mono le_sup_left (by rw [e]; exact B.isOpen_normIdeles hU hG), fun a => ⟨fun H => ?_, fun ⟨u, b, hb, e⟩ =>
    e ▸ mul_mem (Subgroup.mem_sup_right ⟨u, rfl⟩) (Subgroup.mem_sup_left (Subgroup.subset_closure hb))⟩⟩
  obtain ⟨b, hb, _, ⟨u, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 H
  exact ⟨u, b, e.subset hb, mul_comm _ _⟩
end IdelicClassFields
end
end
section
open scoped NumberField Pointwise Classical Topology
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace IdelicClassFields
namespace Loc
section
open NormedSpace
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
lemma ex_prime : ∃ p : ℕ, p.Prime ∧ ∀ m : ℕ, p.Coprime m → ‖(m : F)‖ = 1 := by
  by_cases h : ∀ p : ℕ, p.Prime → ‖(p : F)‖ = 1
  · refine ⟨2, Nat.prime_two, fun m hm => ?_⟩
    have : m ≠ 0 := by rintro rfl; simp at hm
    clear hm
    induction m using Nat.recOnMul with
    | zero => simp at this
    | one => simp
    | prime p hp => exact h p hp
    | mul a b ha hb => rw [Nat.cast_mul, norm_mul, ha (by aesop), hb (by aesop), one_mul]
  push Not at h
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, fun m hm => by_contra fun hn => ?_⟩
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 hm
  have e' : (a : F) * p + b * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 := (IsUltrametricDist.norm_natCast_le_one F p).lt_of_ne h
  have h2 := (IsUltrametricDist.norm_natCast_le_one F m).lt_of_ne hn
  have := IsUltrametricDist.norm_add_le_max ((a : F) * p) (b * m)
  rw [e', norm_one, norm_mul, norm_mul] at this
  exact absurd this (not_le.2 (max_lt
    (mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one F a) (norm_nonneg _) h1)
    (mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one F b) (norm_nonneg _) h2)))
lemma rad_pos : 0 < (expSeries F F).radius := by
  obtain ⟨p, hp, h⟩ := ex_prime (F := F)
  have := Fact.mk hp
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine lt_of_lt_of_le (by simpa using hp.ne_zero.bot_lt.ne')
    ((expSeries F F).le_radius_of_bound 1 (r := ‖(p : F)‖₊) fun n => ?_)
  have e : ‖(n.factorial : F)‖ = ‖(p : F)‖ ^ padicValNat p n.factorial := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n.factorial p]
    rw [Nat.cast_mul, norm_mul, h _ (Nat.coprime_ordCompl hp n.factorial_ne_zero), mul_one, Nat.cast_pow,
      norm_pow, Nat.factorization_def _ hp]
  rw [expSeries, norm_smul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one, norm_inv, e, coe_nnnorm,
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F p)
    (padicValNat_factorial_le p n)
lemma exp_loc [CompleteSpace F] : ∃ E : F → F, map E (𝓝 0) = 𝓝 1 ∧ ∃ s ∈ 𝓝 (0 : F), s.InjOn E ∧
    (∀ a ∈ s, ∀ b ∈ s, E (a + b) = E a * E b) ∧
    ∀ σ : F →+* F, Continuous σ → ∀ a ∈ s, σ (E a) = E (σ a) := by
  have h := hasStrictDerivAt_exp_zero_of_radius_pos (rad_pos (F := F))
  have h' := h.hasStrictFDerivAt_equiv one_ne_zero
  refine ⟨NormedSpace.exp, by simpa using h.map_nhds_eq one_ne_zero,
    (h'.toOpenPartialHomeomorph _).source ∩ Metric.eball 0 (expSeries F F).radius,
    inter_mem ((h'.toOpenPartialHomeomorph _).open_source.mem_nhds h'.mem_toOpenPartialHomeomorph_source)
      (Metric.eball_mem_nhds _ rad_pos), (h'.toOpenPartialHomeomorph _).injOn.mono Set.inter_subset_left,
    fun a ha b hb => exp_add_of_mem_ball ha.2 hb.2, fun σ c a ha => map_exp_of_mem_ball (𝕂 := F) σ c a ha.2⟩
end
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
lemma exp_lat : ∃ (N : ℤ) (E : AdicCompletionAt v → AdicCompletionAt v), (∀ σ : AdicCompletionAt v →+* AdicCompletionAt v, Continuous σ → ∀ a, Valued.v a ≤ exp N →
    σ (E a) = E (σ a)) ∧ ∀ (A : Type) [CommGroup A] (j : A → AdicCompletionAt v), (∀ a b, j (a * b) = j a + j b) →
    Function.Injective j → (∀ a, Valued.v (j a) ≤ exp N) → Set.range j ∈ 𝓝 0 →
    ∃ i : A →* LocalUnitGroup v, Function.Injective i ∧ i.range.FiniteIndex ∧ ∀ a, ((i a : (AdicCompletionAt v)ˣ) : AdicCompletionAt v) = E (j a) := by
  let _ : NontriviallyNormedField (AdicCompletionAt v) := Valued.toNontriviallyNormedField _ _
  have : CharZero (AdicCompletionAt v) := algebraRat.charZero _
  obtain ⟨E, h1, s, hs, inj, add, eq⟩ := exp_loc (F := AdicCompletionAt v)
  have h2 : {x : AdicCompletionAt v | Valued.v (x - 1) ≤ exp (-1)} ∈ 𝓝 1 :=
    ((open_le v (-1)).preimage (continuous_sub_right 1)).mem_nhds (by simp)
  rw [← h1] at h2
  obtain ⟨N, hN⟩ := small v (inter_mem hs h2)
  refine ⟨N, E, fun σ c a ha => eq σ c a (hN a ha).1, fun A _ j ja ji jv jn => ?_⟩
  have u : ∀ a, Valued.v (E (j a)) = 1 := fun a => by
    rw [← add_sub_cancel 1 (E (j a))]
    exact Valuation.map_one_add_of_lt _ (lt_of_le_of_lt (hN _ (jv a)).2 (by rw [← exp_zero, exp_lt_exp]; omega))
  let i : A →* LocalUnitGroup v := MonoidHom.mk' (fun a => ⟨Units.mk0 (E (j a)) (fun e => by simpa [e] using u a), mem_localUnitGroup_iff_valued.2 (u a)⟩)
    fun a b => Subtype.ext (Units.ext (by simpa [ja] using add _ (hN _ (jv a)).1 _ (hN _ (jv b)).1))
  refine ⟨i, fun a b e => ji (inj (hN _ (jv a)).1 (hN _ (jv b)).1
    (congrArg (fun t : LocalUnitGroup v => ((t : (AdicCompletionAt v)ˣ) : AdicCompletionAt v)) e)), ?_, fun _ => rfl⟩
  have : CompactSpace (LocalUnitGroup v) := isCompact_iff_compactSpace.1 (isCompact_localUnitGroup v)
  have h3 : E '' Set.range j ∈ 𝓝 1 := h1 ▸ image_mem_map jn
  have : IsOpen (i.range : Set (LocalUnitGroup v)) := Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
    ((Units.continuous_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds (x := 1) h3)
    (by rintro t ⟨_, ⟨a, rfl⟩, e⟩; exact ⟨a, Subtype.ext (Units.ext e)⟩))
  have := Subgroup.quotient_finite_of_isOpen _ this
  exact Subgroup.finiteIndex_of_finite_quotient
end Loc
end IdelicClassFields
end
end
end ComplementsTheory
