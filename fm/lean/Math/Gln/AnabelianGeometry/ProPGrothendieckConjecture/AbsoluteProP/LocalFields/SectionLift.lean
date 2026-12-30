import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.Averaging

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative

theorem isLocallyConstant_of_continuous_injective_comp {X A E : Type} [TopologicalSpace X] [TopologicalSpace E] [T2Space E] [Finite A] {i : A → E} (hi : Function.Injective i)
    {w : X → A} (h : Continuous fun x => i (w x)) : IsLocallyConstant w := by
  intro t
  have : w ⁻¹' t = (fun x => i (w x)) ⁻¹' (i '' tᶜ)ᶜ := by
    ext x
    simp [hi.eq_iff]
  rw [this]
  exact (Set.toFinite _).isClosed.isOpen_compl.preimage h

section
variable {E G : Type} [Group E] [TopologicalSpace E] [Group G] [TopologicalSpace G]

theorem exists_section_of_closed_complement [CompactSpace E] [T2Space G] (π : E →* G) (hπ : Continuous π) (I : Subgroup G) (S : Subgroup E) (hS : IsClosed (S : Set E))
    (h0 : ∀ x ∈ S, π x = 1 → x = 1) (h1 : ∀ x ∈ S, π x ∈ I) (h2 : ∀ g ∈ I, ∃ x ∈ S, π x = g) :
    ∃ s : G → E, (Continuous fun x : I => s x) ∧ ∀ x ∈ I, π (s x) = x ∧ ∀ y ∈ I, s (x * y) = s x * s y := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  let r : S →* I := (π.comp S.subtype).codRestrict I fun x => h1 x x.2
  have hr : Function.Bijective r := by
    refine ⟨(injective_iff_map_eq_one r).2 fun x hx => Subtype.ext (h0 x x.2 (congrArg Subtype.val hx)), fun g => ?_⟩
    obtain ⟨x, hx, e⟩ := h2 g g.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let e := MulEquiv.ofBijective r hr
  have hc : Continuous e.toEquiv := (hπ.comp continuous_subtype_val).subtype_mk _
  have hc' := hc.continuous_symm_of_equiv_compact_to_t2
  refine ⟨fun g => if h : g ∈ I then e.symm ⟨g, h⟩ else 1, ?_, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · refine (continuous_subtype_val.comp hc').congr fun x => ?_
    simp
  · simp only [hx, dif_pos]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  · simp only [hx, hy, mul_mem hx hy, dif_pos]
    rw [← coe_mul, ← map_mul]
    rfl

variable {A : Type} [CommGroup A] [MulDistribMulAction G A] (π : E →* G) (i : A →* E) (I : Subgroup G) [I.Normal]

omit [TopologicalSpace G] in
theorem inv_mul_mul_mem (φ x : G) (hx : x ∈ I) : φ⁻¹ * x * φ ∈ I := by
  simpa using (inferInstance : I.Normal).conj_mem x hx φ⁻¹

theorem exists_cocycle_section_defect [IsTopologicalGroup E] [IsTopologicalGroup G] [T2Space E] [Finite A] (hi : Function.Injective i) (hk : ∀ x, π x = 1 → ∃ a, i a = x)
    (ha : ∀ x a, i (π x • a) = x * i a * x⁻¹) (e : E) (s : G → E) (hs : Continuous fun x : I => s x)
    (hs' : ∀ x ∈ I, π (s x) = x ∧ ∀ y ∈ I, s (x * y) = s x * s y) :
    ∃ w : G → A, IsCocycleOn I w ∧ ∀ x ∈ I, i (w x) = e * s ((π e)⁻¹ * x * π e) * e⁻¹ * (s x)⁻¹ := by
  have : ∀ x, ∃ a, x ∈ I → i a = e * s ((π e)⁻¹ * x * π e) * e⁻¹ * (s x)⁻¹ := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨a, h⟩ := hk (e * s ((π e)⁻¹ * x * π e) * e⁻¹ * (s x)⁻¹) (by
        simp only [map_mul, map_inv, (hs' x hx).1, (hs' _ (inv_mul_mul_mem I (π e) x hx)).1]; group)
      exact ⟨a, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose w hw using this
  refine ⟨w, ⟨isLocallyConstant_of_continuous_injective_comp hi ?_, fun x hx y hy => hi ?_⟩, hw⟩
  · have h1 : Continuous fun x : I => s ((π e)⁻¹ * x * π e) :=
      hs.comp (f := fun x : I => (⟨_, inv_mul_mul_mem I (π e) x x.2⟩ : I)) (Continuous.subtype_mk (by fun_prop) _)
    simp only [fun x : I => hw x x.2]
    exact ((continuous_const.mul h1).mul continuous_const).mul hs.inv
  · have h1 : (π e)⁻¹ * (x * y) * π e = ((π e)⁻¹ * x * π e) * ((π e)⁻¹ * y * π e) := by group
    have h2 := ha (s x) (w y)
    rw [(hs' x hx).1] at h2
    rw [map_mul, h2, hw _ hx, hw _ hy, hw _ (mul_mem hx hy), h1, (hs' _ (inv_mul_mul_mem I _ x hx)).2 _ (inv_mul_mul_mem I _ y hy), (hs' x hx).2 y hy]
    group

theorem exists_section_normalized_by_lift [IsTopologicalGroup E] (hk : ∀ a, π (i a) = 1)
    (ha : ∀ x a, i (π x • a) = x * i a * x⁻¹) (e : E) (s : G → E) (hs : Continuous fun x : I => s x)
    (hs' : ∀ x ∈ I, π (s x) = x ∧ ∀ y ∈ I, s (x * y) = s x * s y) (w : G → A)
    (hw : ∀ x ∈ I, i (w x) = e * s ((π e)⁻¹ * x * π e) * e⁻¹ * (s x)⁻¹) (hb : Bd I (π e) w) :
    ∃ (t : I →* E) (e' : E), Continuous t ∧ (∀ x, π (t x) = x) ∧ π e' = π e ∧ e' ∈ normalizer (t.range : Set E) := by
  obtain ⟨v, a, ⟨hv, hv'⟩, h⟩ := hb
  have ha' : ∀ x ∈ I, ∀ a, i (x • a) = s x * i a * (s x)⁻¹ := fun x hx a => by rw [← ha, (hs' x hx).1]
  let t : I →* E := MonoidHom.mk' (fun x => (i (v x))⁻¹ * s x) fun x y => by
    rw [coe_mul, hv' _ x.2 _ y.2, (hs' _ x.2).2 _ y.2, mul_comm (v x), map_mul, ha' _ x.2]
    group
  have key : ∀ x : I, i a * e * t ⟨_, inv_mul_mul_mem I (π e) x x.2⟩ * (i a * e)⁻¹ = t x := by
    intro x
    have h1 : (v x)⁻¹ = a * (tw (π e) v x)⁻¹ * w x * (x.1 • a)⁻¹ := by
      rw [h _ x.2]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_div]
      abel
    change i a * e * ((i (v ((π e)⁻¹ * x * π e)))⁻¹ * s ((π e)⁻¹ * x * π e)) * (i a * e)⁻¹ = (i (v x))⁻¹ * s x
    rw [← map_inv i (v x), h1]
    simp only [map_mul, map_inv, tw, ha, ha' _ x.2, hw _ x.2]
    group
  refine ⟨t, i a * e, ((hv.comp i).continuous.inv).mul hs, fun x => ?_, by rw [map_mul, hk, one_mul], mem_normalizer_iff.2 fun h => ⟨?_, ?_⟩⟩
  · change π (_ * _) = _
    rw [map_mul, map_inv, hk, (hs' _ x.2).1, inv_one, one_mul]
  · rintro ⟨y, rfl⟩
    refine ⟨⟨_, inv_mul_mul_mem I (π e)⁻¹ y y.2⟩, ?_⟩
    rw [← key]
    congr 3
    apply Subtype.ext
    simp only
    group
  · rintro ⟨y, hy⟩
    rw [← key] at hy
    exact ⟨_, mul_left_cancel (mul_right_cancel hy)⟩
end

theorem exists_unramified_character_frobenius_eq_one (h3 : L3) {p : ℕ} [Fact p.Prime] {G : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) (φ : G) (hφ : IsFrobeniusGenerator G φ) (n : ℕ) (hn : n ≠ 0) :
    ∃ θ : G →* Multiplicative (ZMod n), IsLocallyConstant θ ∧ θ φ = ofAdd 1 ∧ (PadicInertiaSubgroup₂ p).subgroupOf G ≤ θ.ker := by
  obtain ⟨ψ, -, h⟩ := h3 p G hG
  obtain ⟨θ, h1, h2, h4⟩ := h n hn
  let K := ((zpowers (θ φ)).comap θ).map G.subtype
  have hK : IsOpen (K : Set (G0 p)) := hG.isOpenMap_subtype_val _ (h1 (zpowers (θ φ)))
  have h5 : G ≤ K := by
    refine hφ.2.2.le.trans (topologicalClosure_minimal _ (sup_le ?_ ?_) (K.isClosed_of_isOpen hK))
    · intro g hg
      refine ⟨⟨g, hg.1⟩, ?_, rfl⟩
      have : θ ⟨g, hg.1⟩ = 1 := h4 (show _ ∈ (PadicInertiaSubgroup₂ p).subgroupOf G from hg.2)
      change θ _ ∈ zpowers (θ φ)
      rw [this]; exact one_mem _
    · rw [zpowers_le]
      exact ⟨φ, mem_zpowers (θ φ), rfl⟩
  obtain ⟨g, ⟨k, hk⟩, hg⟩ := h5 ψ.2
  obtain rfl : g = ψ := Subtype.ext hg
  refine ⟨(zpowGroupHom k).comp θ, h1.comp (zpowGroupHom k), hk.trans h2, fun x hx => ?_⟩
  have : θ x = 1 := h4 hx
  simp [MonoidHom.mem_ker, this]

section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] (q : E →* G0 p)

theorem exists_section_on_inertia (h1 : L1) (h4 : ComplementOverOpenSubgroup) (hq : Continuous q) (hF : IsFiniteAbelianNormalPGroup p q.ker) (hG : IsOpen (q.range : Set (G0 p))) :
    ∃ s : q.range → E, (Continuous fun x : (PadicInertiaSubgroup₂ p).subgroupOf q.range => s x) ∧
      ∀ x ∈ (PadicInertiaSubgroup₂ p).subgroupOf q.range, q.rangeRestrict (s x) = x ∧ ∀ y ∈ (PadicInertiaSubgroup₂ p).subgroupOf q.range, s (x * y) = s x * s y := by
  let J := (PadicInertiaSubgroup₂ p).comap q
  have hJ : IsClosed (J : Set E) := ((h1 p).2.2.2.2 _ (Or.inl (Or.inl rfl))).2.preimage hq
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.isCompact
  have : Pf J := {}
  let j : (q.comp J.subtype).ker →* q.ker := (J.subtype.comp (q.comp J.subtype).ker.subtype).codRestrict _ fun x => x.2
  have hj : Function.Injective j := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => z.1) h))
  have := hF.1
  obtain ⟨S, c, s0, s1⟩ := h4 p J (q.comp J.subtype) q.range (hq.comp continuous_subtype_val)
    ⟨Finite.of_injective j hj, hF.2.1.of_injective j hj, inferInstance, fun a ha b hb => Subtype.ext (hF.2.2.2 a ha b hb)⟩ hG
    (by rw [MonoidHom.range_comp, range_subtype, map_comap_eq])
  refine exists_section_of_closed_complement _ (hq.subtype_mk _) _ (S.map J.subtype) (hJ.isClosedMap_subtype_val _ c) ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ h
    have : x ∈ S ⊓ (q.comp J.subtype).ker := ⟨hx, congrArg Subtype.val h⟩
    rw [s0, mem_bot] at this
    rw [this, map_one]
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro ⟨_, x, rfl⟩ hx
    have : (⟨x, hx⟩ : J) ∈ ((S ⊔ (q.comp J.subtype).ker : Subgroup J) : Set J) := by rw [s1]; trivial
    rw [mul_normal] at this
    obtain ⟨y, hy, z, hz, e⟩ := this
    refine ⟨y, ⟨y, hy, rfl⟩, Subtype.ext ?_⟩
    have e' : y.1 * z.1 = x := congrArg Subtype.val e
    have hz' : q z.1 = 1 := hz
    change q y = q x
    rw [← e', map_mul, hz', mul_one]

theorem hasClosedComplement_ker_of_normalized_section (h1 : L1) (h3 : L3) (h6 : ComplementNormalizerExtension) (hq : Continuous q) (hF : IsFiniteAbelianNormalPGroup p q.ker) (hG : IsOpen (q.range : Set (G0 p))) (e : E)
    (hφ : IsFrobeniusGenerator q.range (q e)) (t : (PadicInertiaSubgroup₂ p).subgroupOf q.range →* E) (ht : Continuous t) (ht' : ∀ x, q.rangeRestrict (t x) = x)
    (he : e ∈ normalizer (t.range : Set E)) : HasClosedComplement q.ker ⊤ := by
  have : CompactSpace q.range := isCompact_iff_compactSpace.1 (isCompact_range hq)
  have hI : IsClosed ((PadicInertiaSubgroup₂ p).subgroupOf q.range : Set q.range) := ((h1 p).2.2.2.2 _ (Or.inl (Or.inl rfl))).2.preimage continuous_subtype_val
  have : CompactSpace ((PadicInertiaSubgroup₂ p).subgroupOf q.range) := isCompact_iff_compactSpace.1 hI.isCompact
  have hP : p.Prime := Fact.out
  refine ⟨_, isClosed_topologicalClosure _, h6 p E q.ker t.range e hF (isCompact_range ht).isClosed ?_ he fun a => ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, h⟩
    have : x = 1 := Subtype.ext ((ht' x).symm.trans (Subtype.ext h))
    rw [this, map_one]; exact one_mem _
  · obtain ⟨θ, c, e1, k⟩ := exists_unramified_character_frobenius_eq_one h3 hG (q.rangeRestrict e) hφ (p ^ a) (pow_ne_zero _ hP.ne_zero)
    refine ⟨θ.comp q.rangeRestrict, c.comp_continuous (hq.subtype_mk _), e1, sup_le ?_ fun x hx => ?_⟩
    · rintro _ ⟨x, rfl⟩
      change θ (q.rangeRestrict (t x)) = 1
      rw [ht']; exact k x.2
    · have : q.rangeRestrict x = 1 := Subtype.ext hx
      change θ (q.rangeRestrict x) = 1
      rw [this, map_one]
  · rw [← comap_map_eq, eq_top_iff]
    intro x _
    have hc : IsClosed (((t.range ⊔ zpowers e).topologicalClosure.map q : Subgroup _) : Set (G0 p)) :=
      hq.isClosedMap _ (isClosed_topologicalClosure _)
    refine hφ.2.2.le.trans (topologicalClosure_minimal _ (sup_le ?_ ?_) hc) ⟨x, rfl⟩
    · intro g hg
      exact ⟨t ⟨⟨g, hg.1⟩, hg.2⟩, le_topologicalClosure _ (mem_sup_left ⟨_, rfl⟩), congrArg Subtype.val (ht' _)⟩
    · rw [zpowers_le]
      exact ⟨e, le_topologicalClosure _ (mem_sup_right (mem_zpowers e)), rfl⟩
end

theorem localDualityComplement_of_coboundaries (h1 : L1) (h3 : L3) (h2 : CrossedMapsAreCoboundaries) (h4 : ComplementOverOpenSubgroup) (h5 : D1) (h6 : ComplementNormalizerExtension) : LocalDualityComplement := by
  intro p _ E _ _ _ q e J hq hF hG hφ hJ H
  subst hJ
  have hP : p.Prime := Fact.out
  have := hF.1
  have hI := (h1 p).2.2.2.2 (PadicInertiaSubgroup₂ p) (Or.inl (Or.inl rfl))
  have : (PadicInertiaSubgroup₂ p).Normal := hI.1
  let π := q.rangeRestrict
  have hπ : Continuous π := hq.subtype_mk _
  have hs : Function.Surjective π := q.rangeRestrict_surjective
  let : CommGroup q.ker := { (inferInstance : Group q.ker) with mul_comm := fun a b => Subtype.ext (hF.2.2.2 a a.2 b b.2) }
  obtain ⟨c, hc⟩ : ∃ c : q.range →* MulAut q.ker, ∀ x, c (π x) = MulAut.conjNormal x :=
    ⟨π.liftOfSurjective hs ⟨MulAut.conjNormal, fun x hx => MulEquiv.ext fun a => Subtype.ext (by
      change x * a * x⁻¹ = a
      rw [hF.2.2.2 x (congrArg Subtype.val hx) a a.2, mul_inv_cancel_right])⟩, fun x => π.liftOfRightInverse_comp_apply _ _ _ x⟩
  let : MulDistribMulAction q.range q.ker := MulDistribMulAction.compHom _ c
  have ha : ∀ x (a : q.ker), q.ker.subtype (π x • a) = x * q.ker.subtype a * x⁻¹ := fun x a => by
    change (c (π x) a).1 = _
    rw [hc]; rfl
  obtain ⟨s, s1, s2⟩ := exists_section_on_inertia q h1 h4 hq hF hG
  obtain ⟨w, w1, w2⟩ := exists_cocycle_section_defect π q.ker.subtype _ Subtype.val_injective (fun x hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩) ha e s s1 s2
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hF.2.1
  have hM : (RootsOfUnityFixer p (p ^ n)).Normal := ((h1 p).2.2.2.2 _ (Or.inr ⟨_, rfl⟩)).1
  have hK : IsOpen (c.ker : Set q.range) := by
    refine c.ker.isOpen_of_isClosed_of_finiteIndex ?_
    rw [← (hπ.isClosedMap.isQuotientMap hπ hs).isClosed_preimage]
    have : π ⁻¹' c.ker = ⋂ a : q.ker, {x : E | x * a * x⁻¹ = a} := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, hc, Set.mem_iInter, MulEquiv.ext_iff, Subtype.ext_iff]
      rfl
    rw [this]
    exact isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const
  have hb := h5 p q.range hG q.ker n ((RootsOfUnityFixer p (p ^ n)).subgroupOf q.range ⊓ c.ker) (fun a => by rw [← hn]; exact pow_card_eq_one')
    inferInstance (((isOpen_rootsOfUnityFixer _ (pow_ne_zero _ hP.ne_zero)).preimage continuous_subtype_val).inter hK)
    (fun g hg => ⟨hg.1, fun a => by
      have : c g = 1 := hg.2
      change c g a = a
      rw [this]; rfl⟩) (π e) w hφ w1 ?_
  · obtain ⟨t, e', t1, t2, t3, t4⟩ := exists_section_normalized_by_lift π q.ker.subtype _ (fun a => Subtype.ext a.2) ha e s s1 s2 w w2 hb
    have : q e' = q e := congrArg Subtype.val t3
    exact hasClosedComplement_ker_of_normalized_section q h1 h3 h6 hq hF hG e' (this ▸ hφ) t t1 t2 t4
  intro f hf
  obtain ⟨b, γ, ⟨b1, b2⟩, b3, b4, b5⟩ := H f fun x t u h => by
    have : u = π x • t := Subtype.ext (h.trans (ha x t).symm)
    rw [this, hf]; rfl
  have sq : ∀ x ∈ (PadicInertiaSubgroup₂ p).subgroupOf q.range, q (s x) = x := fun x hx => congrArg Subtype.val (s2 x hx).1
  have sJ : ∀ x ∈ (PadicInertiaSubgroup₂ p).subgroupOf q.range, s x ∈ (PadicInertiaSubgroup₂ p).comap q := fun x hx => by
    rw [mem_comap, sq x hx]; exact hx
  have b2' : ∀ x ∈ (PadicInertiaSubgroup₂ p).comap q, ∀ y ∈ (PadicInertiaSubgroup₂ p).comap q, b (x * y) = b x * q x • b y := fun x hx y hy => b2 ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨y, hy⟩ := h2 p (q.range ⊓ PadicInertiaSubgroup₂ p) ((q.range.isClosed_of_isOpen hG).inter hI.2) (fun g => b (s ⟨g, g.2.1⟩)) ⟨by
    have k1 : Continuous fun g : ↥(q.range ⊓ PadicInertiaSubgroup₂ p) => s ⟨g, g.2.1⟩ :=
      s1.comp (f := fun g : ↥(q.range ⊓ PadicInertiaSubgroup₂ p) => (⟨⟨g, g.2.1⟩, g.2.2⟩ : (PadicInertiaSubgroup₂ p).subgroupOf q.range)) ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    exact b1.comp_continuous (f := fun g : ↥(q.range ⊓ PadicInertiaSubgroup₂ p) => (⟨s ⟨g, g.2.1⟩, sJ _ g.2.2⟩ : (PadicInertiaSubgroup₂ p).comap q)) (k1.subtype_mk _), fun x y => by
    have := b2' _ (sJ ⟨x, x.2.1⟩ x.2.2) _ (sJ ⟨y, y.2.1⟩ y.2.2)
    rw [← (s2 ⟨x, x.2.1⟩ x.2.2).2 ⟨y, y.2.1⟩ y.2.2, sq ⟨x, x.2.1⟩ x.2.2] at this
    exact this⟩
  have hy' : ∀ x ∈ (PadicInertiaSubgroup₂ p).subgroupOf q.range, b (s x) = x.1 • y / y := fun x hx => hy ⟨x, x.2, hx⟩
  refine ⟨q e • y / (y * γ), ?_, fun x hx => ?_⟩
  · have : ‖(q e • y).1‖ = ‖y.1‖ := (spectralNorm_eq_of_equiv (q e) y.1).symm
    rw [Units.val_div_eq_div_val, Units.val_mul, norm_div, norm_mul, this, b4, mul_one, div_self (norm_ne_zero_iff.2 y.ne_zero)]
  · have wJ : (w x).1 ∈ (PadicInertiaSubgroup₂ p).comap q := by
      rw [mem_comap, show q (w x).1 = 1 from (w x).2]; exact one_mem _
    have k1 := b5 _ (mul_mem wJ (sJ x hx))
    have k2 : e⁻¹ * ((w x).1 * s x) * e = s ((π e)⁻¹ * x * π e) := by
      rw [show (w x).1 = _ from w2 x hx]; group
    rw [k2, hy' _ (inv_mul_mul_mem _ _ x hx), b2' _ wJ _ (sJ x hx), b3, map_mul, show q (w x).1 = 1 from (w x).2, one_smul, one_mul, sq x hx, hy' x hx,
      smul_div', ← mul_smul, show q e * ((π e)⁻¹ * x * π e).1 = x.1 * q e by
        change q e * ((q e)⁻¹ * x.1 * q e) = _
        group, mul_smul, div_eq_iff_eq_mul, ← div_eq_iff_eq_mul', ← div_eq_iff_eq_mul] at k1
    change f (w x) = x.1 • _ / _
    rw [← k1, smul_div', smul_mul']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
