import Gln.Functoriality.Statements.LocalFields.Transport.Defs
open Matrix MeasureTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalFieldTransport.IrreducibleTransport
variable {k : LocalLanglandsLocalField.LF} {x : LocalCorrespondence.LF} {n : ℕ} (T : Tr k x)
theorem gm_apply (g : k.G n) (a b) : (T.gm n g).val a b = T.c (g.val a b) := rfl
theorem gm_surj (g : x.G n) : ∃ h, T.gm n h = g := ⟨T.mg n g, T.glMap_glInverse g⟩
def irrInverse (σ : LocalLanglandsLocalField.Irr k n) : LocalCorrespondence.Irr x n where
  V := σ.V
  π := σ.π.comp (T.mg n)
  smooth a := (σ.smooth a).preimage T.continuous_mg
  irr := by
    have h := σ.irr
    let e : Subrepresentation (σ.π.comp (T.mg n)) ≃o Subrepresentation σ.π :=
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => T.mg_gm_eq_self g ▸ S.apply_mem_toSubmodule (T.gm n g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (T.mg n g) hv⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact e.isSimpleOrder
theorem irrInverse_irr (σ : LocalCorrespondence.Irr x n) : irrInverse T (T.irr σ) = σ := by
  obtain ⟨V, π, s, i⟩ := σ
  have e : (π.comp (T.gm n)).comp (T.mg n) = π := MonoidHom.ext fun g => congrArg π (T.glMap_glInverse g)
  simp only [irrInverse, Tr.irr, e]
theorem irr_irrInverse (σ : LocalLanglandsLocalField.Irr k n) : T.irr (irrInverse T σ) = σ := by
  obtain ⟨V, π, s, i⟩ := σ
  have e : (π.comp (T.mg n)).comp (T.gm n) = π := MonoidHom.ext fun g => congrArg π (T.mg_gm_eq_self g)
  simp only [irrInverse, Tr.irr, e]
theorem irr_bij : Function.Bijective (T.irr : LocalCorrespondence.Irr x n → _) :=
  Function.bijective_iff_has_inverse.2 ⟨irrInverse T, irrInverse_irr T, irr_irrInverse T⟩
def sp (ψ : AddChar k.K Circle) : AddChar x.K Circle := ψ.compAddMonoidHom T.c.symm.toAddMonoidHom
theorem ps_apply (ψ : AddChar x.K Circle) (a) : T.ps ψ a = ψ (T.c a) := rfl
theorem ps_bij : Function.Bijective T.ps :=
  Function.bijective_iff_has_inverse.2 ⟨sp T, fun ψ => DFunLike.ext _ _ fun a => congrArg ψ (T.c.apply_symm_apply a),
    fun ψ => DFunLike.ext _ _ fun a => congrArg ψ (T.c.symm_apply_apply a)⟩
theorem ps_cont (ψ : AddChar x.K Circle) : Continuous (T.ps ψ) ↔ Continuous ψ := by
  refine ⟨fun h => ?_, fun h => h.comp T.c1⟩
  have e : (ψ : x.K → Circle) = (T.ps ψ) ∘ T.c.symm := funext fun a => (congrArg ψ (T.c.apply_symm_apply a)).symm
  rw [e]
  exact h.comp T.c2
theorem ps_one : T.ps (1 : AddChar x.K Circle) = 1 := DFunLike.ext _ _ fun _ => rfl
theorem ps_eq_one (ψ : AddChar x.K Circle) : T.ps ψ = 1 ↔ ψ = 1 :=
  ⟨fun h => (ps_bij T).1 (h.trans (ps_one T).symm), fun h => h ▸ ps_one T⟩
def nu : x.Kˣ →* k.Kˣ := Units.map T.c.symm.toMonoidHom
theorem unitsMap_unitsInverse_apply (z : x.Kˣ) : T.un (nu T z) = z := Units.ext (T.c.apply_symm_apply _)
theorem unitsInverse_unitsMap_apply (z : k.Kˣ) : nu T (T.un z) = z := Units.ext (T.c.symm_apply_apply _)
theorem bijective_un : Function.Bijective T.un := Function.bijective_iff_has_inverse.2 ⟨nu T, unitsInverse_unitsMap_apply T, unitsMap_unitsInverse_apply T⟩
theorem nu_cont : Continuous (nu T) := Continuous.units_map _ T.c2
theorem continuous_unitsMap : Continuous T.un := Continuous.units_map _ T.c1
theorem bijective_comp_unitsMap : Function.Bijective fun χ : x.Kˣ →* ℂˣ => χ.comp T.un :=
  Function.bijective_iff_has_inverse.2 ⟨fun χ => χ.comp (nu T), fun χ => MonoidHom.ext fun z => congrArg χ (unitsMap_unitsInverse_apply T z),
    fun χ => MonoidHom.ext fun z => congrArg χ (unitsInverse_unitsMap_apply T z)⟩
theorem continuous_comp_unitsMap_iff (χ : x.Kˣ →* ℂˣ) : Continuous (χ.comp T.un) ↔ Continuous χ := by
  refine ⟨fun h => ?_, fun h => h.comp (continuous_unitsMap T)⟩
  have e : (χ : x.Kˣ → ℂˣ) = (χ.comp T.un) ∘ nu T := funext fun z => (congrArg χ (unitsMap_unitsInverse_apply T z)).symm
  rw [e]
  exact h.comp (nu_cont T)
theorem det_gm (g : k.G n) : (T.gm n g).val.det = T.c g.val.det :=
  (RingHom.map_det T.c.toRingHom g.val).symm
theorem unitsMap_det (g : k.G n) : T.un (GeneralLinearGroup.det g) = GeneralLinearGroup.det (T.gm n g) :=
  Units.ext (det_gm T g).symm
theorem tw (σ τ : LocalCorrespondence.Irr x n) (χ) : (T.irr σ).IsTwistByCharacter (χ.comp T.un) (T.irr τ) ↔ σ.IsDetCharacterTwist χ τ := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun g a => ?_⟩
    obtain ⟨g, rfl⟩ := gm_surj T g
    have := he g a
    rwa [MonoidHom.comp_apply, unitsMap_det] at this
  · rintro ⟨e, he⟩
    refine ⟨e, fun g a => ?_⟩
    rw [MonoidHom.comp_apply, unitsMap_det]
    exact he _ a
theorem iso (σ τ : LocalCorrespondence.Irr x n) : (T.irr σ).Iso (T.irr τ) ↔ σ.Iso τ := by
  have := tw T σ τ 1
  rwa [MonoidHom.one_comp] at this
theorem dual (σ τ : LocalCorrespondence.Irr x n) : (T.irr σ).IsDual (T.irr τ) ↔ σ.IsDual τ := by
  constructor
  · rintro ⟨B, h0, hB⟩
    refine ⟨B, h0, fun g a b => ?_⟩
    obtain ⟨g, rfl⟩ := gm_surj T g
    exact hB g a b
  · rintro ⟨B, h0, hB⟩
    exact ⟨B, h0, fun g a b => hB _ a b⟩
theorem gm_scalar (z : k.Kˣ) : T.gm n (GeneralLinearGroup.scalar (Fin n) z) = RamanujanSelberg.blockScalarDiagonal n (T.un z) :=
  Units.ext (Matrix.ext fun a b => by
    by_cases h : a = b
    · subst h
      simp [gm_apply, RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.scalar, Tr.un]
    · simp [gm_apply, RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.scalar, h])
theorem cc (σ : LocalCorrespondence.Irr x n) (ω) : (T.irr σ).IsCentralCharacter₂ (ω.comp T.un) ↔ σ.IsCentralCharacter ω := by
  constructor
  · intro h z a
    obtain ⟨z, rfl⟩ := (bijective_un T).2 z
    have := h z a
    rw [← gm_scalar]
    exact this
  · intro h z a
    have := h (T.un z) a
    rw [← gm_scalar] at this
    exact this
theorem uni_iff (i : ℕ) (g : x.G n) : (∀ a b, (g.val - 1) a b ≠ 0 → a.val < i ∧ i ≤ b.val) ↔
    ∃ u : RamanujanSelberg.Blk n i → x.K, g = RamanujanSelberg.uni u := by
  constructor
  · intro h
    refine ⟨fun p => (g.val - 1) p.1.1 p.1.2, Units.ext (Matrix.ext fun a b => ?_)⟩
    by_cases c : a.val < i ∧ i ≤ b.val
    · simp [RamanujanSelberg.uni, RamanujanSelberg.blk, c]
    · have : (g.val - 1) a b = 0 := by
        by_contra e
        exact c (h a b e)
      simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply, dif_neg c, add_zero]
      exact sub_eq_zero.1 (by simpa using this)
  · rintro ⟨u, rfl⟩ a b e
    by_contra c
    exact e (by simp [RamanujanSelberg.uni, RamanujanSelberg.blk, c])
theorem sub_iff (u : k.G n) (a b) : ((T.gm n u).val - 1) a b ≠ 0 ↔ (u.val - 1) a b ≠ 0 := by
  have : ((T.gm n u).val - 1) a b = T.c ((u.val - 1) a b) := by
    by_cases h : a = b
    · subst h
      simp [gm_apply]
    · simp [gm_apply, h]
  rw [this]
  exact not_congr (map_eq_zero_iff T.c T.c.injective)
theorem sc (σ : LocalCorrespondence.Irr x n) : (T.irr σ).IsSupercuspidalRep₂ ↔ σ.SC := by
  have e : ∀ i, {c | ∃ (u : k.G n) (a : σ.V), (∀ p q, (u.val - 1) p q ≠ 0 → p.val < i ∧ i ≤ q.val) ∧
      c = σ.π (T.gm n u) a - a} = {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a} := fun i => by
    ext c
    constructor
    · rintro ⟨u, a, h, rfl⟩
      obtain ⟨v, hv⟩ := (uni_iff i (T.gm n u)).1 fun p q m => h p q ((sub_iff T u p q).1 m)
      exact ⟨v, a, by rw [hv]⟩
    · rintro ⟨v, a, rfl⟩
      obtain ⟨u, hu⟩ := gm_surj T (RamanujanSelberg.uni v)
      refine ⟨u, a, fun p q m => ?_, by rw [hu]⟩
      exact (uni_iff i (T.gm n u)).2 ⟨v, hu⟩ p q ((sub_iff T u p q).2 m)
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact Eq.congr_left (congrArg (Submodule.span ℂ) (e i))
theorem up_iff {α : Type} [LT α] (b : Fin n → α) (u : k.G n) :
    (T.gm n u).val.BlockTriangular b ↔ u.val.BlockTriangular b :=
  ⟨fun h _ _ l => T.c.injective ((h l).trans (map_zero T.c).symm), fun h _ _ l => (congrArg T.c (h l)).trans (map_zero T.c)⟩
theorem one_iff (u : k.G n) : (∀ i, (T.gm n u).val i i = 1) ↔ ∀ i, u.val i i = 1 :=
  forall_congr' fun _ => map_eq_one_iff T.c T.c.injective
theorem sum_c (u : k.G n) : T.c (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) =
    ∑ i, ∑ j, if i.val + 1 = j.val then (T.gm n u).val i j else 0 := by
  simp only [map_sum, apply_ite T.c, map_zero, gm_apply]
theorem whittakerFunctional_transport_iff (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ) :
    (∀ u : k.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b, Λ (σ.π (T.gm n u) b) =
      (T.ps ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) ↔
    ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b, Λ (σ.π u b) =
      (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b := by
  constructor
  · intro h u hu h1 b
    obtain ⟨u, rfl⟩ := gm_surj T u
    have := h u ((up_iff T id u).1 hu) ((one_iff T u).1 h1) b
    rwa [ps_apply, sum_c] at this
  · intro h u hu h1 b
    rw [ps_apply, sum_c]
    exact h _ ((up_iff T id u).2 hu) ((one_iff T u).2 h1) b
theorem wh (σ : LocalCorrespondence.Irr x n) (ψ) : (T.irr σ).LocalWhittakerModel (T.ps ψ) = (fun W => W ∘ T.gm n) '' σ.Wh ψ := by
  ext W
  constructor
  · rintro ⟨Λ, a, h, rfl⟩
    exact ⟨fun g => Λ (σ.π g a), ⟨Λ, a, (whittakerFunctional_transport_iff T σ ψ Λ).1 h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨Λ, a, h, rfl⟩, rfl⟩
    exact ⟨Λ, a, (whittakerFunctional_transport_iff T σ ψ Λ).2 h, rfl⟩
theorem gen (σ : LocalCorrespondence.Irr x n) : (T.irr σ).Generic ↔ σ.Generic := by
  constructor
  · intro h ψ c n1
    obtain ⟨W, hW, h0⟩ := h (T.ps ψ) ((ps_cont T ψ).2 c) (fun e => n1 ((ps_eq_one T ψ).1 e))
    rw [wh] at hW
    obtain ⟨W, hW, rfl⟩ := hW
    exact ⟨W, hW, fun e => h0 (by rw [e]; rfl)⟩
  · intro h ψ' c n1
    obtain ⟨ψ, rfl⟩ := (ps_bij T).2 ψ'
    obtain ⟨W, hW, h0⟩ := h ψ ((ps_cont T ψ).1 c) (fun e => n1 ((ps_eq_one T ψ).2 e))
    refine ⟨W ∘ T.gm n, by rw [wh]; exact ⟨W, hW, rfl⟩, fun e => h0 (funext fun g => ?_)⟩
    obtain ⟨g, rfl⟩ := gm_surj T g
    exact congrFun e g
theorem open_iff {M : Type*} (f : x.G n → M) : IsOpen {κ | ∀ g, (f ∘ T.gm n) (g * κ) = (f ∘ T.gm n) g} ↔
    IsOpen {κ | ∀ g, f (g * κ) = f g} := by
  have e1 : {κ | ∀ g, (f ∘ T.gm n) (g * κ) = (f ∘ T.gm n) g} = T.gm n ⁻¹' {κ | ∀ g, f (g * κ) = f g} := by
    ext κ
    constructor
    · intro h g
      obtain ⟨g, rfl⟩ := gm_surj T g
      have := h g
      simpa only [Function.comp, map_mul] using this
    · intro h g
      simp only [Function.comp, map_mul]
      exact h _
  have e2 : {κ | ∀ g, f (g * κ) = f g} = T.mg n ⁻¹' (T.gm n ⁻¹' {κ | ∀ g, f (g * κ) = f g}) := by
    ext κ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T.glMap_glInverse]
  rw [e1]
  refine ⟨fun h => ?_, fun h => h.preimage T.gm_cont⟩
  rw [e2]
  exact h.preimage T.continuous_mg
theorem ab_det {m : ℕ} (g : k.G m) : ‖(T.gm m g).val.det‖ = k.ab g.val.det := by
  rw [det_gm]
  exact T.ab _
section induction
variable {r : ℕ} {d : Fin r → ℕ}
theorem ind_iff (e : (Σ i, Fin (d i)) ≃ Fin n) (σ : ∀ i, LocalCorrespondence.Irr x (d i)) (z : Fin r → ℂ)
    (f : x.G n → ⨂[ℂ] i, (σ i).V) :
    (f ∘ T.gm n) ∈ LocalLanglandsLocalField.Ind e (fun i => T.irr (σ i)) z ↔ f ∈ LocalCorrespondence.Ind e σ z := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(open_iff T f).1 h1, fun p l g hp hl => ?_⟩
    obtain ⟨p, rfl⟩ := gm_surj T p
    obtain ⟨g, rfl⟩ := gm_surj T g
    choose l' hl' using fun i => gm_surj T (l i)
    obtain rfl : l = fun i => T.gm _ (l' i) := funext fun i => (hl' i).symm
    have := h2 p l' g ((up_iff T _ p).1 hp) (fun i a b => T.c.injective (hl i a b))
    simp only [Function.comp, map_mul] at this
    simp only [ab_det]
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨(open_iff T f).2 h1, fun p l g hp hl => ?_⟩
    have := h2 (T.gm n p) (fun i => T.gm _ (l i)) (T.gm n g) ((up_iff T _ p).2 hp) (fun i a b => congrArg T.c (hl i a b))
    simp only [ab_det] at this
    simp only [Function.comp, map_mul]
    exact this
theorem quo (σ : ∀ i, LocalCorrespondence.Irr x (d i)) (z : Fin r → ℂ) (τ : LocalCorrespondence.Irr x n) :
    LocalLanglandsLocalField.IsQuotientOfInduced₂ (fun i => T.irr (σ i)) z (T.irr τ) ↔ LocalCorrespondence.IsQuotientOfInduced σ z τ := by
  constructor
  · rintro ⟨e, S, hm, hs, he⟩
    refine ⟨e, S ∘ₗ LinearMap.funLeft ℂ _ (T.gm n), hm, Set.eq_univ_iff_forall.2 fun y => ?_, fun f hf h => ?_⟩
    · obtain ⟨f', hf', rfl⟩ := hs.ge (Set.mem_univ y)
      have c : (f' ∘ T.mg n) ∘ T.gm n = f' := funext fun g => congrArg f' (T.mg_gm_eq_self g)
      exact ⟨f' ∘ T.mg n, (ind_iff T e σ z _).1 (c.symm ▸ hf'), congrArg S c⟩
    · obtain ⟨h, rfl⟩ := gm_surj T h
      refine Eq.trans (congrArg S (funext fun g => ?_)) (he _ ((ind_iff T e σ z f).2 hf) h)
      exact congrArg f (map_mul (T.gm n) g h).symm
  · rintro ⟨e, S, hm, hs, he⟩
    refine ⟨e, S ∘ₗ LinearMap.funLeft ℂ _ (T.mg n), hm, Set.eq_univ_iff_forall.2 fun y => ?_, fun f' hf' h => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := hs.ge (Set.mem_univ y)
      exact ⟨f ∘ T.gm n, (ind_iff T e σ z f).2 hf, congrArg S (funext fun g => congrArg f (T.glMap_glInverse g))⟩
    · have c : (f' ∘ T.mg n) ∘ T.gm n = f' := funext fun g => congrArg f' (T.mg_gm_eq_self g)
      have hf : f' ∘ T.mg n ∈ LocalCorrespondence.Ind e σ z := (ind_iff T e σ z _).1 (c.symm ▸ hf')
      refine Eq.trans (congrArg S (funext fun g => ?_)) (he _ hf (T.gm n h))
      show f' (T.mg n g * h) = f' (T.mg n (g * T.gm n h))
      rw [map_mul, T.mg_gm_eq_self]
end induction
end LocalFieldTransport.IrreducibleTransport
namespace LocalFieldTransport
open IrreducibleTransport
theorem ti : IrreducibleTransport₂ where
  bij _ _ T _ := irr_bij T
  ps _ _ T := ⟨ps_bij T, fun ψ => ⟨ps_cont T ψ, ps_eq_one T ψ⟩⟩
  un _ _ T := ⟨bijective_un T, bijective_comp_unitsMap T, continuous_comp_unitsMap_iff T⟩
  tw _ _ T _ σ τ χ := tw T σ τ χ
  iso _ _ T _ σ τ := iso T σ τ
  dual _ _ T _ σ τ := dual T σ τ
  cc _ _ T _ σ ω := cc T σ ω
  sc _ _ T _ σ := sc T σ
  wh _ _ T _ σ ψ := wh T σ ψ
  gen _ _ T _ σ := gen T σ
theorem tq : QuotientTransport := fun _ _ T _ _ _ σ z τ => quo T σ z τ
end LocalFieldTransport
end
