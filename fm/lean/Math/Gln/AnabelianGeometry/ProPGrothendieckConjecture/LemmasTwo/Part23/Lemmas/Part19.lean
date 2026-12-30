import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.CuspidalExtension Module Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [Fact p.Prime]
theorem mot_of_linearEquiv {Ω : Type} [Field Ω] {Γ Γ' H H' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ']
    [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H'] {π : Γ → Ω → Ω} {η : Γ →* End ℂ_[p] H} {π' : Γ' → Ω → Ω} {η' : Γ' →* End ℂ_[p] H'} {Z : Subfield ℂ_[p]}
    (φ : Γ' →* Γ) (hφ : Continuous φ) (Φ : H' ≃ₗ[ℂ_[p]] H) (hπ : ∀ e, π' e = π (φ e)) (hη : ∀ e l, Φ (η' e l) = η (φ e) (Φ l)) (h : AbsoluteGenusZero.IsCutOutOfCurves π η Z) : AbsoluteGenusZero.IsCutOutOfCurves π' η' Z := by
  obtain ⟨Ω', _, _, _, t, C, ε, B, σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨Ω', _, _, inferInstance, t, C, ε, (· ∘ₗ Φ.toLinearMap) '' B, σ.comp φ, fun e => a (φ e), fun e => ρ (φ e),
    fun i => ⟨(h1 i).1, fun z m => ⟨((h1 i).2 z m).1.preimage hφ, fun e e' => by have := ((h1 i).2 z m).2 (φ e) (φ e'); rwa [← map_mul] at this⟩⟩,
    fun e => ⟨hπ e ▸ (h2 _).1, (h2 _).2.1, ?_⟩, h3, h4, h5, h6.trans ?_⟩
  · rintro _ ⟨T, m, rfl⟩
    refine LinearMap.ext fun l => ?_
    have := LinearMap.congr_fun ((h2 (φ e)).2.2 T m) (Φ l)
    simpa [hη] using this
  · rw [iSup_image]
    exact biSup_congr fun T _ => (LinearEquiv.range_comp Φ T).symm
variable {g n g' n' : ℕ} {K Ω P E D E' : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
theorem exists_character_data (X : Mx (cy p K Ω) g n P E) (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) : ∃ (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H),
    (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, G.ActionSendsTo X e x y ∧ ψ y = ψ x) ∧ (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) ∧
    ∀ (e : Γ) (l : H) (x y : ψ.ker), G.ActionSendsTo X e x.1 y.1 → (η e l).1 y = l.1 x := by
  let Γ : Subgroup E :=
    { carrier := {e | ∀ x : O, ∃ h : KernelConj X e x ∈ O, ψ ⟨_, h⟩ = ψ x}
      mul_mem' := fun {a b} u v x => by
        obtain ⟨h, k⟩ := v x
        obtain ⟨h', k'⟩ := u ⟨_, h⟩
        simp only [map_mul]
        exact ⟨h', k'.trans k⟩
      one_mem' := fun x => ⟨by simp, by simp⟩
      inv_mem' := fun {a} u x => by
        have h := lq_im X O a (fun y m => (u ⟨y, m⟩).1) x x.2
        exact ⟨h, (u ⟨_, h⟩).2.symm.trans (congrArg ψ (Subtype.ext (by simp)))⟩ }
  let b : Γ → O → O := fun e x => ⟨KernelConj X e.1 x.1, (e.2 x).1⟩
  let c : Γ → ψ.ker → ψ.ker := fun e x => ⟨b e x, (e.2 x).2.trans x.2⟩
  let H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]) := additiveMapsSubmodule p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} ⊓
    { carrier := {l | ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x}
      add_mem' := fun u v d x => by simp only [Pi.add_apply, u d, v d, mul_add]
      zero_mem' := fun d x => by simp
      smul_mem' := fun t l u d x => by simp only [Pi.smul_apply, u d, smul_eq_mul, mul_left_comm] }
  have hc : ∀ e, ∀ l ∈ H, LinearMap.funLeft ℂ_[p] ℂ_[p] (c e) l ∈ H := fun e l ⟨m, w⟩ =>
    ⟨⟨m.1.comp (Continuous.subtype_mk (Continuous.subtype_mk (continuous_kernelConj_apply X continuous_const (continuous_subtype_val.comp continuous_subtype_val)) _) _), fun x y => by
      show l (c e (x * y)) = l (c e x) + l (c e y)
      rw [← m.2.1]; exact congrArg l (Subtype.ext (Subtype.ext (map_mul _ _ _))), fun x k => m.2.2 _ (by
      obtain ⟨z, a, b⟩ := cusp_union_conj_stable X rfl e.1 x.1.1 k
      rw [← j_kernelConj] at b
      show KernelConj X e.1 x.1.1 ∈ ⋃₀ CuspGroups₄ X.S
      exact X.inj b ▸ a)⟩, fun d x => by
      show l (c e (MulAut.conjNormal d x)) = ψ d * l (c e x)
      rw [← (e.2 d).2, ← w]
      exact congrArg l (Subtype.ext (Subtype.ext (by simp [c, b])))⟩
  let η : Γ →* End ℂ_[p] H :=
    { toFun := fun e => (LinearMap.funLeft _ _ (c e⁻¹)).restrict (hc e⁻¹)
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (Subtype.ext (by simp [c, b]))))
      map_mul' := fun a b' => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (Subtype.ext (by simp [c, b, map_mul])))) }
  refine ⟨Γ, H, η, fun e => ⟨fun h x => ⟨⟨_, (h x).1⟩, j_kernelConj X e x, (h x).2⟩, fun h x => ?_⟩, fun _ => Iff.rfl, fun e l x y k => ?_⟩
  · obtain ⟨⟨y, m⟩, k, w⟩ := h x
    obtain rfl : y = KernelConj X e x := X.inj (k.trans (j_kernelConj X e x).symm)
    exact ⟨m, w⟩
  · show l.1 (c e⁻¹ y) = l.1 x
    refine congrArg l.1 (Subtype.ext (Subtype.ext (X.inj ?_)))
    show X.j (KernelConj X (e.1)⁻¹ y.1.1) = _
    rw [j_kernelConj, show X.j y.1.1 = _ from k]
    group
theorem motivicOverCompactGroup_transfer [Group D] [TopologicalSpace D] [Pf D] [Group E'] [TopologicalSpace E'] [Pf E'] (X : Mx (cy p K Ω) g n P E) {k : IntermediateField K Ω} (X' : Mx (cy p k Ω) g' n' D E') {O : Subgroup P} (r : O →* D)
    (sq : IsQuotientOfOpenPart X X' r) (cp : FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ X'.S)) (mw : Mw X) : Mw X' := by
  obtain ⟨hO, rc, rs, R, m, mc, ms, hR, hm, hπ⟩ := sq
  intro O' ψ' Γ' H' η' lc hΓ' hH' hη' h0 top
  let Q : OpenSubgroup P := ⟨(O'.toSubgroup.comap r).map O.subtype, hO.isOpenEmbedding_subtypeVal.isOpenMap _ (O'.isOpen.preimage rc)⟩
  have hQ : ∀ x : Q, ∃ u : O, u.1 = x.1 ∧ r u ∈ O' := fun x => by obtain ⟨u, a, b⟩ := x.2; exact ⟨u, b, a⟩
  have Qm : ∀ u : O, r u ∈ O' → u.1 ∈ Q := fun u a => ⟨u, a, rfl⟩
  have QO : ∀ x : Q, x.1 ∈ O := fun x => by obtain ⟨u, a, -⟩ := hQ x; exact a ▸ u.2
  let i : Q →* O := { toFun := fun x => ⟨x.1, QO x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ic : Continuous i := Continuous.subtype_mk continuous_subtype_val _
  have ri : ∀ x : Q, r (i x) ∈ O' := fun x => by obtain ⟨u, a, b⟩ := hQ x; rwa [show i x = u from Subtype.ext a.symm]
  let f : Q →* O' := { toFun := fun x => ⟨r (i x), ri x⟩, map_one' := Subtype.ext ((congrArg r (map_one i)).trans (map_one r)), map_mul' := fun x y => Subtype.ext ((congrArg r (map_mul i x y)).trans (map_mul r _ _)) }
  have fc : Continuous f := Continuous.subtype_mk (rc.comp ic) _
  have fs : Surjective f := fun y => by obtain ⟨u, a⟩ := rs y.1; exact ⟨⟨u.1, Qm u (a ▸ y.2)⟩, Subtype.ext a⟩
  have : CompactSpace Q := isCompact_iff_compactSpace.1 Q.isClosed.isCompact
  let ψ := ψ'.comp f
  have lψ : IsLocallyConstant ψ := lc.comp_continuous fc
  have : CompactSpace ψ.ker := isCompact_iff_compactSpace.1 (lψ.isClosed_fiber 1).isCompact
  let f₀ : ψ.ker →* ψ'.ker := { toFun := fun x => ⟨f x, x.2⟩, map_one' := Subtype.ext (map_one f), map_mul' := fun x y => Subtype.ext (map_mul f x.1 y.1) }
  have fc₀ : Continuous f₀ := Continuous.subtype_mk (fc.comp continuous_subtype_val) _
  have fs₀ : Surjective f₀ := fun y => by obtain ⟨u, a⟩ := fs y.1; exact ⟨⟨u, show ψ' (f u) = 1 from a ▸ y.2⟩, Subtype.ext a⟩
  have fd : ∀ d x, f₀ (MulAut.conjNormal d x) = MulAut.conjNormal (f d) (f₀ x) := fun d x => Subtype.ext (show f (d * x * d⁻¹) = f d * f x * (f d)⁻¹ by rw [map_mul, map_mul, map_inv])
  obtain ⟨Γ, H, η, hΓ, hH, hη⟩ := exists_character_data X Q ψ
  have hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S}, ∀ x, f₀ x = 1 → l x = 0 := fun l a x e => by
    let L : Subgroup ψ.ker :=
      { carrier := {x | l x = 0}
        mul_mem' := fun {u v} (hu : l u = 0) (hv : l v = 0) => show l (u * v) = 0 by rw [a.2.1, hu, hv, add_zero]
        one_mem' := lq_one a
        inv_mem' := fun {u} (hu : l u = 0) => show l u⁻¹ = 0 by rw [lq_inv a, hu, neg_zero] }
    have cl : IsClosed ((L.map (i.comp ψ.ker.subtype) : Subgroup O) : Set O) := by
      rw [Subgroup.coe_map]
      exact ((isClosed_singleton.preimage a.1).isCompact.image (ic.comp continuous_subtype_val)).isClosed
    have le : Subgroup.closure {u : O | u.1 ∈ ⋃₀ CuspGroups₄ X.S ∧ r u = 1} ≤ L.map (i.comp ψ.ker.subtype) := (Subgroup.closure_le _).2 fun u ⟨b, c⟩ =>
      ⟨⟨⟨u.1, Qm u (c ▸ one_mem _)⟩, (congrArg ψ' (Subtype.ext c)).trans (map_one ψ')⟩, a.2.2 _ b, rfl⟩
    obtain ⟨y, b, c⟩ := closure_minimal (SetLike.coe_subset_coe.2 le) cl (cp.2 (show r (i x) = 1 from congrArg (·.1.1) e))
    rwa [← show y = x from Subtype.ext (Subtype.ext (congrArg (·.1) c))]
  obtain ⟨Φ₀, hΦ₀⟩ := lq_bij (S' := {x : ψ'.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X'.S}) (H := additiveMapsSubmodule p _) (H' := additiveMapsSubmodule p _) f₀ fc₀ fs₀ (fun x a => cp.1.le ⟨i x, a, rfl⟩) (fun y b => by
    obtain ⟨u, a, c⟩ := cp.1.ge b
    exact ⟨⟨⟨u.1, Qm u (c ▸ y.1.2)⟩, (congrArg ψ' (Subtype.ext c)).trans y.2⟩, a, Subtype.ext (Subtype.ext c)⟩) hk rfl rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : H' ≃ₗ[ℂ_[p]] H, ∀ l x, (Φ l).1 x = l.1 (f₀ x) := by
    have a : ∀ l ∈ H', LinearMap.funLeft ℂ_[p] ℂ_[p] f₀ l ∈ H := fun l u => by
      obtain ⟨u, v⟩ := (hH' l).1 u
      refine (hH _).2 ⟨?_, fun d x => (congrArg l (fd d x)).trans (v _ _)⟩
      have := (Φ₀ ⟨l, u⟩).2
      rwa [funext (hΦ₀ ⟨l, u⟩)] at this
    refine ⟨.ofBijective ((LinearMap.funLeft _ _ f₀).restrict a) ⟨fun l l' e => Subtype.ext (fs₀.injective_comp_right (congrArg (·.1) e)), fun l => ?_⟩, fun l x => rfl⟩
    obtain ⟨u, v⟩ := (hH _).1 l.2
    obtain ⟨l', e⟩ := Φ₀.surjective ⟨l.1, u⟩
    have w : ∀ x, l'.1 (f₀ x) = l.1 x := fun x => by rw [← hΦ₀, e]
    refine ⟨⟨l'.1, (hH' _).2 ⟨l'.2, fun d x => ?_⟩⟩, Subtype.ext (funext w)⟩
    obtain ⟨d, rfl⟩ := fs d
    obtain ⟨x, rfl⟩ := fs₀ x
    rw [← fd, w, w, v]; rfl
  have jR : ∀ u : O, X.j u ∈ R := fun u => (hR _).2 u.2
  have mj : ∀ u : O, m ⟨X.j u, jR u⟩ = X'.j (r u) := fun u => hm u _ rfl
  have K0 : ∀ (e : R) (x y : Q), G.ActionSendsTo X e x y → G.ActionSendsTo X' (m e) (f x) (f y) := fun e x y b => by
    have c : (⟨X.j (i y), jR (i y)⟩ : R) = e * ⟨X.j (i x), jR (i x)⟩ * e⁻¹ := Subtype.ext b
    have := congrArg m c
    rwa [map_mul, map_mul, map_inv, mj, mj] at this
  have K2 : ∀ e : R, (∃ x : O', X'.j x = m e) → ∃ x : Q, X.j x = e.1 := fun e ⟨x, a⟩ => by
    have b : X.π e.1 = 1 := AlgEquiv.ext fun y => by rw [← hπ, ← a, Mx_proj_comp_j]; rfl
    obtain ⟨q, c⟩ := (X.ex _).1 b
    have d : q ∈ O := (hR q).1 (c ▸ e.2)
    exact ⟨⟨q, Qm ⟨q, d⟩ (X'.inj (a.trans (hm ⟨q, d⟩ e c.symm)) ▸ x.2)⟩, c⟩
  have K1 : ∀ e : R, m e ∈ Γ' → e.1 ∈ Γ := fun e a => (hΓ _).2 fun x => by
    obtain ⟨y, b, c⟩ := (hΓ' _).1 a (f x)
    obtain ⟨z, d⟩ := K2 (e * ⟨X.j (i x), jR (i x)⟩ * e⁻¹) ⟨y, by rw [map_mul, map_mul, map_inv, mj]; exact b⟩
    exact ⟨z, d, (congrArg ψ' (Subtype.ext (X'.inj ((K0 e x z d).trans b.symm)))).trans c⟩
  have K3 : ∀ e : R, e.1 ∈ Γ → m e ∈ Γ' := fun e a => (hΓ' _).2 fun x => by
    obtain ⟨x, rfl⟩ := fs x
    obtain ⟨y, b, c⟩ := (hΓ _).1 a x
    exact ⟨f y, K0 e x y b, c⟩
  have he : ∀ (e : R) a b l, Φ (η' ⟨m e, a⟩ l) = η ⟨e, b⟩ (Φ l) := fun e a b l => Subtype.ext (funext fun y => by
    obtain ⟨x, c, d⟩ := (hΓ _).1 (inv_mem b) y
    have c' : G.ActionSendsTo X e x y := by rw [G.ActionSendsTo, show X.j x = _ from c]; group
    rw [hΦ, hη ⟨_, b⟩ (Φ l) ⟨x, d.trans y.2⟩ y c', hΦ]
    exact hη' _ l _ _ (K0 e x y c'))
  have hn : H ≠ ⊥ := by
    have := Submodule.nontrivial_iff_ne_bot.2 h0
    exact Submodule.nontrivial_iff_ne_bot.1 Φ.injective.nontrivial
  have ht : Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ := by
    have := congrArg (Subalgebra.map (Φ.conjAlgEquiv ℂ_[p]).toAlgHom) top
    rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).2 (Φ.conjAlgEquiv ℂ_[p]).surjective] at this
    refine eq_top_iff.2 (this.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨_, ⟨⟨e, a⟩, rfl⟩, rfl⟩
    obtain ⟨e, rfl⟩ := ms e
    refine ⟨⟨e, K1 e a⟩, LinearMap.ext fun l => ?_⟩
    obtain ⟨l, rfl⟩ := Φ.surjective l
    rw [← he e a]
    show _ = Φ (η' _ (Φ.symm (Φ l)))
    rw [Φ.symm_apply_apply]
  obtain ⟨Δ, _, _, _, _, s, sc, ss, mo⟩ := mw Q ψ Γ H η lψ hΓ hH hη hn ht
  let Δ' : Subgroup Δ := R.toSubgroup.comap (Γ.subtype.comp s)
  have cc : Continuous fun δ : Δ => (s δ).1 := continuous_subtype_val.comp sc
  let t : Δ' →* R := ((Γ.subtype.comp s).comp Δ'.subtype).codRestrict R fun δ => δ.2
  refine ⟨Δ', inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 (R.isClosed.preimage cc).isCompact, (m.comp t).codRestrict Γ' fun δ => K3 _ (s δ).2,
    Continuous.subtype_mk (mc.comp (Continuous.subtype_mk (cc.comp continuous_subtype_val) _)) _, fun ⟨e, a⟩ => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := ms e
    obtain ⟨δ, b⟩ := ss ⟨e, K1 e a⟩
    have c : (s δ).1 = e := congrArg Subtype.val b
    exact ⟨⟨δ, show (s δ).1 ∈ R from c ▸ e.2⟩, Subtype.ext (congrArg m (Subtype.ext c))⟩
  · rw [← fs.range_comp ψ']
    refine mot_of_linearEquiv Δ'.subtype continuous_subtype_val Φ (fun δ => ?_) (fun δ l => ?_) mo
    exacts [funext (hπ (t δ)), he (t δ) (K3 _ (s δ).2) (s δ).2 l]
theorem auxiliary_assertion_holds : IrreducibleMotivesCurve.MotivesPassToFilledLevels := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ _ _ _ _ _ _ _ _ _ _ _ _ _ X' r _ sq cp mw => motivicOverCompactGroup_transfer X X' r sq cp mw
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
