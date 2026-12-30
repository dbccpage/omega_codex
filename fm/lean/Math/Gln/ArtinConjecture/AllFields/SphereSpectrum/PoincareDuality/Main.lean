import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.BarChainMap
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p N : ℕ} [Fact p.Prime] [NeZero N] [StableData p] [Stable p] {K Q H V Y 𝒜 : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Group Q] [Group H] [TopologicalSpace Y] {ρ : GeneralLinearOver K N → (Y → ZMod p) → Y → ZMod p} {D : SystemDiagram p fun _ : SingleObj Q => (tits K N).sys ρ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y)}
  {w : D.Tot ⥤ SingleObj H} {r : H →* OrientedSphereDiagram.semi K N} {α : GeneralLinearOver K N →* Equiv.Perm 𝒜} {L : Pic p H}

section
omit [StableData p] [Stable p]

theorem eq_of_fun {B : Type} {x y : B} (h : ∀ a : B → ZMod p, a x = a y) : x = y := by simpa using h fun z => if z = y then 1 else 0

theorem exists_action {ρ : H → (Y → ZMod p) → Y → ZMod p} (one : ∀ a, ρ 1 a = a) (mul : ∀ g h a, ρ (g * h) a = ρ g (ρ h a)) (m : H → Y → Y)
    (e : ∀ g a y, ρ g a y = a (m g y)) : ∃ _ : MulAction H Y, ∀ g y, m g y = g⁻¹ • y :=
  ⟨{ smul g := m g⁻¹
     one_smul y := eq_of_fun fun a => (e _ a y).symm.trans (by rw [inv_one, one])
     mul_smul g h y := eq_of_fun fun a => (e _ a y).symm.trans (by rw [mul_inv_rev, mul, e, e]; rfl) }, fun g y => congrArg (m · y) (inv_inv g).symm⟩

theorem IsSpace.over {ℓ : Y → 𝒜} (h : IsSpace D w r α ℓ) : ∃ (_ : MulAction (GeneralLinearOver K N) Y) (B : Type) (_ : MulAction (GeneralLinearOver K N) B) (k : Y → B),
    (∀ γ a y, ρ γ a y = a (γ⁻¹ • y)) ∧ PoincareDuality₃.Over (tits K N) k ∧ (∀ y, IsCompact (k ⁻¹' {k y})) ∧ ∀ b : B, ∃ y, MulAction.stabilizer _ b = stab α [ℓ y] := by
  choose m c e l using h.fibre
  have v := D.valid (SingleObj.star Q)
  obtain ⟨i, hm⟩ := exists_action v.ρ_one v.ρ_mul m e
  obtain rfl := funext₂ hm
  let _ : MulAction (GeneralLinearOver K N) 𝒜 := .compHom 𝒜 α
  have l' (γ : GeneralLinearOver K N) (y) : ℓ (γ • y) = α γ (ℓ y) := by simpa using (l γ (γ • y)).symm
  let B : SubMulAction (GeneralLinearOver K N) 𝒜 := ⟨.range ℓ, fun γ _ ⟨y, e⟩ => e ▸ ⟨_, l' γ y⟩⟩
  obtain ⟨A, hA⟩ := h.cocpt
  refine ⟨i, B, inferInstance, fun y => ⟨_, y, rfl⟩, e, ⟨Cut.valid_tits, fun _ => trivial, ⟨_, A.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩,
    .desc _ Subtype.val h.lc Subtype.val_injective, fun γ y => Subtype.ext (l' γ y), fun γ => by simpa using c γ⁻¹⟩, fun y => by simpa [Set.preimage] using h.compact y, ?_⟩ <;>
    rintro ⟨_, y, rfl⟩
  · obtain ⟨γ, m⟩ := hA y
    exact ⟨γ • ⟨_, y, rfl⟩, m, γ⁻¹, inv_smul_smul ..⟩
  · exact ⟨y, Subgroup.ext fun γ => Subtype.ext_iff.trans (Fn.mem_stab₁ (α := α)).symm⟩

end

theorem IsSpace.sph {ℓ : Y → 𝒜} (h : IsSpace D w r α ℓ) (hL : IsSphere (OrientedSphereDiagram.hfRep r) L) {T : Cx p (SingleObj Q)} {t : Lift T} {ε f}
    (se : Sph (𝟭 _) t (MeanDiagram.const p _ (ZMod p)).lift 0 ε) (qe : ∀ i, IsQuasiIsomorphism (ε i)) (m : IsMap (𝟭 _) T D.cx (dimX K N - 1 : ℕ) f) :
    Sph (𝟭 _) t (D.lift (OrientedSphereDiagram.comap w L⁻¹)) (dimX K N - 1 : ℕ) f := by
  obtain ⟨_, B, _, k, hρ, ov, cp, st⟩ := h.over
  obtain ⟨P, _, ι, q, u, ex, u1, um, uι⟩ : ∃ (P : Type) (_ : Group P) (ι : GeneralLinearOver K N →* P) (q : P →* Q) (u : P → GeneralLinearOver K N), IsGrpExt ι q ∧ u 1 = 1 ∧
      (∀ g h, u (g * h) = u g * D.q (arr (q g)) (u h)) ∧ ∀ γ, u (ι γ) = γ :=
    let _ : MulDistribMulAction Q (GeneralLinearOver K N) :=
      { smul g := D.q (arr g), one_smul := D.q_id _, mul_smul g h := D.q_comp (arr h) (arr g), smul_one g := (D.q (arr g)).map_one, smul_mul g := (D.q (arr g)).map_mul }
    open SemidirectProduct in
    ⟨GeneralLinearOver K N ⋊[MulDistribMulAction.toMulAut Q _] Q, inferInstance, inl, rightHom, (·.left), ⟨inl_injective, range_inl_eq_ker_rightHom, rightHom_surjective⟩, rfl,
      fun _ _ => rfl, fun _ => rfl⟩
  let c : SingleObj P ⥤ D.Tot :=
    { obj _ := ⟨SingleObj.star Q⟩, map (g : P) := (u g, arr (q g)), map_id _ := Prod.ext u1 q.map_one, map_comp (g h : P) := Prod.ext (um h g) (q.map_mul h g) }
  have qι (γ) : arr (q (ι γ)) = 𝟙 _ := (ker_iff ex _).2 ⟨γ, rfl⟩
  let F := D.cover.comap c
  have this (g : P) : ∃ m : Y → Y, Continuous m ∧ ∀ a y, ρ (u g) (D.map (arr (q g)) a) y = a (m y) :=
    let ⟨m, c, e⟩ := h.base (arr (q g)); ⟨_, c.comp (ov.cont (u g)⁻¹), fun a y => by rw [hρ, e]; rfl⟩
  choose n cn en using this
  obtain ⟨_, hn⟩ := exists_action (ρ := fun g : P => F.map (arr g)) (F.map_id _) (fun g h => F.map_comp (arr h) (arr g)) n en
  obtain rfl := funext₂ hn
  have : ContinuousConstSMul P Y := ⟨fun g => by simpa using cn g⁻¹⟩
  have cv : IsCover F (tits K N) ι (OrientedSphereDiagram.schwartzFunctions₃ _ Y) :=
    ⟨fun γ => funext fun v => show u (ι γ) • D.act (arr (q (ι γ))) v = γ • v by rw [uι, qι, D.act_id], en, by simp [F, ov.ok],
      fun i s a => by by_cases z : (tits K N).bd s <;> simp [F, z]⟩
  obtain ⟨b, ib, gb⟩ := exists_ideal K N
  have pr := (D.sphCo (OrientedSphereDiagram.comap w L⁻¹)).pull (D.cover.hom_comap c)
  rw [← OrientedSphereDiagram.comap_comp, map_inv (G := Pic p H) (H := Pic p P)] at pr
  simp only [List.map_id] at pr
  refine cv.tits_sph ex (fun γ y => eq_of_fun (p := p) fun a => ?_) ov cp (fun b => (st b).elim fun y e => e ▸ h.neat y) hL ?_ ((SingleObj.mapHom P H).symm (c ⋙ w))
    ib.cone (fun g v => Ch.PD.HermitianFamily.ev_ext _ _ fun x => ?_) (fun g => OrientedSphereDiagram.hfRep_pos r g Ch.PD.HermitianFamily.one_mem_pos) (ρ := ρ)
    (fun γ a y => .trans (by rw [uι, qι, D.map_id]) (en (ι γ) a y)) (X := D.cx) (.refl _) pr se qe m
  · have := en (ι γ⁻¹) a y
    rw [uι, qι, D.map_id, hρ] at this
    simpa using this.symm
  · exact Ch.PD.HermitianFamily.finrank_eq.trans (Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (NeZero.pos N)) (NeZero.pos N))).symm
  · obtain ⟨σ, a, e⟩ : ∃ σ : K ≃+* K, D.act (arr (q g)) = _ ∧ ∀ x, (r ((SingleObj.mapHom P H).symm (c ⋙ w) g)).1 x = (u g).val.mulVec (σ ∘ x) := h.gal (c.map (arr g))
    generalize (SingleObj.mapHom P H).symm (c ⋙ w) g = z at e
    obtain ⟨x, rfl⟩ : ∃ y, (r z).1 y = x := ⟨_, by simpa using OrientedSphereDiagram.semi_inv r z⁻¹ x⟩
    rw [OrientedSphereDiagram.ev_hfRep', e, ← gb σ v x, ← a]; exact ib.smul (u g) _ _

theorem IsSpace.sphCo {ℓ : V → Y → 𝒜} {v} (h : IsSpace D w r α (ℓ v)) (hL : IsSphere (OrientedSphereDiagram.hfRep r) L) (T : Act (SingleObj Q) V) {good f}
    (hf : (tits K N).IsFam (dimX K N - 1) α good f) (lc : ∀ v, IsLocallyConstant (ℓ v)) (mem : ∀ v y, ℓ v y ∈ good)
    (fibre : ∀ γ v (u : 𝒜 → ZMod p), ρ γ (fun y => u (α γ (ℓ v y))) = fun y => u (ℓ v y))
    (base : ∀ {i j : SingleObj Q} (φ : i ⟶ j) (s : List V) t,
      D.map φ (fun y => (f (s.map (ℓ · y)) t : ZMod p)) = fun y => (f ((s.map (T.act φ)).map (ℓ · y)) (t.map (D.act φ)) : ZMod p)) :
    (Fam.bar T (.const p _ (ZMod p))).SphCo 1 (𝟭 _) (D.lift (OrientedSphereDiagram.comap w L⁻¹)) (dimX K N - 1 : ℕ) fun _ s a =>
      (tits K N).sum fun t => ((tits K N).sys ρ (OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y)).of t fun y => f (s.map (ℓ · y)) t • a := by
  obtain ⟨_, B, _, k, hρ, ov, cp, st⟩ := h.over
  have m := mapCo_bar_fundamental_family ov cp hf (fun b => (st b).elim fun y e => ⟨_, mem v y, e⟩) lc mem
    (fun γ v y => eq_of_fun fun u => by simpa [hρ] using (congrFun (fibre γ v u) (γ • y)).symm) hρ D T base
  have : Nonempty V := ⟨v⟩
  have s := h.sph hL (Fam.bar_sph T _) (Fam.bar_quasiIso T _) m.isMap
  exact ⟨fun j => (m.co j).nil, by rw [one_smul]; exact ⟨_, s, fun j _ _ _ => (m.co j).desc_of⟩⟩

omit [StableData p] [Stable p] in
theorem IsSpace.finite {ℓ : V → Y → 𝒜} {v} (h : IsSpace D w r α (ℓ v)) {good f} (hf : (tits K N).IsFam (dimX K N - 1) α good f)
    (lc : ∀ v, IsLocallyConstant (ℓ v)) (mem : ∀ v y, ℓ v y ∈ good) (fibre : ∀ γ v (u : 𝒜 → ZMod p), ρ γ (fun y => u (α γ (ℓ v y))) = fun y => u (ℓ v y))
    {s : List V} (ne : s ≠ []) : (∀ t, (fun y => (f (s.map (ℓ · y)) t : ZMod p)) ∈ OrientedSphereDiagram.schwartzFunctions₃ (ZMod p) Y) ∧
    {o : Quot fun t u : List (SubspaceFlagVertex K N) => ∃ γ, t.map ((tits K N).act γ) = u | ∃ y, f (s.map (ℓ · y)) o.out ≠ 0}.Finite := by
  obtain ⟨_, B, _, k, hρ, ov, cp, st⟩ := h.over
  have c (R : Type) [Field R] := isCh_map_labels_smul ov cp hf (fun b => (st b).elim fun y e => ⟨_, mem v y, e⟩) lc mem
    (fun γ v y => eq_of_fun fun u => by simpa [hρ] using (congrFun (fibre γ v u) (γ • y)).symm)
    (ρ := ⟨⟨fun γ => .funLeft R R (γ⁻¹ • ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩) (fun _ _ _ => rfl) s 1
  obtain ⟨T, hT⟩ := (c ℚ).sup.fin
  refine ⟨by simpa using (c (ZMod p)).mem, (T.finite_toSet.image (Quot.mk _)).subset fun o ⟨y, n⟩ => ?_⟩
  obtain ⟨γ, -, m⟩ := hT o.out (ne_iff.2 ⟨y, by simpa⟩)
  exact ⟨_, m, (Quot.sound ⟨γ, rfl⟩).symm.trans o.out_eq⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
