import Gln.AnabelianGeometry.CoveringTowers.Forms.Eigenform
import Gln.AnabelianGeometry.CoveringTowers.Forms.Transport
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Main
import Gln.AnabelianGeometry.CoveringTowers.Surface.Example

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime] {ι : PadicAlgCl p ≃+* ℂ}
  {ρ : FullRepresentation p g (galoisGroup K)} {Φ Φ' : GaloisAction K p g}

theorem exists_limit (T : FormTower ι ρ) : ∃ (Φ : GaloisAction K p g) (c : T.chain.Cone Φ),
    Φ.LiesOver ρ ∧ ∀ k, (T.form k).MatchesUpToTwist ι ρ ((c.toLevel k).family p) := by
  obtain ⟨Φ, c, -⟩ := (limitTheorem p g _).2 T.chain
  refine ⟨Φ, c, (c.toLevel 0).liesOver T.liesOver, fun k => ?_⟩
  obtain ⟨⟨V, hV, hm, ht⟩, h⟩ := T.produces k
  exact ⟨⟨V, hV, hm, isGenericTwist_congr ht (fun _ _ _ => rfl) (agree_cone c k)⟩,
    fun hk => matches_congr (h hk) (agree_cone c k)⟩

theorem isExtendedBy_of_matches {j k : ℕ} {X : Level p g k (galoisGroup K)}
    {Y : Level p g j (galoisGroup K)} {a : Φ.Surjection Y} {b : Φ.Surjection X} {f : Y.Surjection X}
    (h : ∀ y, f.hom (a.hom y) = b.hom y) {π : Form X} {π' : Form Y} (hb : π.Matches ι (b.family p))
    (ha : π'.Matches ι (a.family p)) : π.IsExtendedBy ι π' f := by
  refine fun N _ hN => ((ha _ (f.isOpenIn_comap hN)).and ((hb N hN).comap f)).mono fun _ _ e he => ?_
  obtain ⟨y, rfl⟩ := a.surjective e
  rw [he.1, he.2, h, family_apply, family_apply]
  congr 1
  ext
  simp [h]

theorem isomorphic_iff {T T' : FormTower ι ρ} (hT : T.IsNormalised) (hT' : T'.IsNormalised)
    (c : T.chain.Cone Φ) (c' : T'.chain.Cone Φ') : T.Isomorphic T' ↔ Φ.Isomorphic Φ' := by
  constructor
  · rintro ⟨f, hf⟩
    let d : T.chain.Cone Φ' := ⟨fun k => (f k).comp (c'.toLevel k), fun k y => by
      simp only [Extension.Surjection.comp_apply, (hf k).2.1, c'.compatible]⟩
    obtain ⟨a, ha⟩ := c.exists_equiv
    obtain ⟨b, hb⟩ := d.exists_equiv
    refine ⟨⟨b.symm.trans a, (b.symm.trans a).surjective, fun y => ?_⟩, (b.symm.trans a).injective⟩
    change Φ.proj (a (b.symm y)) = _
    rw [← (c.toLevel 0).proj_hom, ha, ← hb, b.apply_symm_apply, (d.toLevel 0).proj_hom]
  · rintro ⟨u, -⟩
    let d : T.chain.Cone Φ' := ⟨fun k => (c.toLevel k).comp u, fun k y => c.compatible k _⟩
    have hker (k : ℕ) := (c'.toLevel k).ker_eq_derived_of_surface.trans
      (d.toLevel k).ker_eq_derived_of_surface.symm
    choose f hf using fun k => (c'.toLevel k).exists_factor (d.toLevel k) (hker k).le
    refine ⟨f, fun k => ⟨?_, (c'.toLevel (k + 1)).surjective.forall.2 fun y => ?_,
      isExtendedBy_of_matches (hf k) (matches_congr (hT k) (agree_cone d k))
        (matches_congr (hT' k) (agree_cone c' k))⟩⟩
    · exact (injective_iff_map_eq_one _).2 <| (c'.toLevel k).surjective.forall.2 fun y hy =>
        (hker k).ge ((hf k y).symm.trans hy)
    · rw [hf, d.compatible, c'.compatible, hf]

theorem hasWeilLayers_iff (hW : WeilLayerStep K p g) {C : Chain p g (galoisGroup K)} (c : C.Cone Φ) :
    Φ.HasWeilLayers ↔ ∀ k, IsWeilFamily ((C.down k).family p) := by
  have key (k : ℕ) (N : Subgroup (C.level k).group) [N.Normal] (hN : IsOpenIn N (C.level k).kernel) :
      HasWeilGerm _ ((C.down k).family p N) ↔
        HasWeilGerm Φ (homologyTrace p (N.comap (c.toLevel k).hom.toMonoidHom)) := by
    rw [agree_cone c k N hN, ← hasWeilGerm_comp_iff (c.toLevel k)]
    simp only [family_apply]
  refine (hW Φ).trans ⟨fun h k N _ hN => (key k N hN).2 (h _ ((c.toLevel k).isOpenIn_comap hN)),
    fun h N _ hN => ?_⟩
  obtain ⟨k, M, _, hM, rfl⟩ := exists_eq_comap c hN
  exact (key k M hM).1 (h k M hM)

namespace Inputs

variable (I : Inputs ρ)
include I

theorem standing (hΦ : Φ.LiesOver ρ) {C : Chain p g (galoisGroup K)} (c : C.Cone Φ) (k : ℕ) :
    Standing ρ (C.level k) :=
  ⟨I.genus, I.prime, k.succ_pos, hΦ.truncation (c.toLevel k) k.succ_pos⟩

theorem exists_next_isomorphism (T T' : FormTower ι ρ) (k : ℕ)
    (f : (T'.chain.level k).Surjection (T.chain.level k)) (hf : Function.Injective f.hom)
    (he : (T.form k).IsExtendedBy ι (T'.form k) f) :
    ∃ f' : (T'.chain.level (k + 1)).Surjection (T.chain.level (k + 1)), Function.Injective f'.hom ∧
      ∀ y, (T.chain.down k).hom (f'.hom y) = f.hom ((T'.chain.down k).hom y) := by
  have h (T : FormTower ι ρ) : Standing ρ (T.chain.level k) := by
    obtain ⟨Φ, c, hΦ, -⟩ := exists_limit T
    exact I.standing hΦ c k
  let L : Lift (T.chain.level k) := ⟨_, f.comp (T'.chain.down k)⟩
  have hL : IsPullback f ρ L.family ((T'.chain.down k).family p) :=
    ⟨I.isIntegralFamily (h T) L, I.isIntegralFamily (h T') ⟨_, T'.chain.down k⟩, fun N _ _ =>
      funext <| (T'.chain.down k).surjective.forall.2 fun y =>
        (family_apply _ _ y).trans (family_apply L.down N y).symm⟩
  obtain ⟨V, hV, hm, -⟩ := (T.produces k).1
  have pullback {V'} (hV' : IsIntegralFamily ρ _ V') (hm' : (T'.form k).Matches ι V') :
      IsPullback f ρ V V' :=
    ⟨hV, hV', fun N _ hN => (hm' _ (f.isOpenIn_comap hN)).eq I.reciprocity
      (((he N hN).and ((hm N hN).comap f)).mono fun _ _ _ h => h.1.trans h.2)
      (continuous_of_character (hV'.character _ (f.isOpenIn_comap hN)))
      ((continuous_of_character (hV.character N hN)).comp f.hom.continuous)⟩
  obtain ⟨⟨V', hV', hm', ht⟩, hone⟩ := T'.produces k
  obtain ⟨L₀, -, hu⟩ := I.exists_lift (h T) (T.isEigenform k)
  obtain ⟨u, hu⟩ := (hu L ⟨⟨V, hV, hm, (pullback hV' hm').isGenericTwist hL k.succ_pos hf ht⟩,
    fun hk => matches_congr hm fun N _ hN => f.surjective.injective_comp_right
      (((pullback hL.above (hone hk)).eq N hN).symm.trans (hL.eq N hN))⟩).symm.trans
      (hu ⟨_, T.chain.down k⟩ (T.produces k))
  exact ⟨⟨u, u.surjective, fun y => ((T.chain.down k).proj_hom _).symm.trans
    ((congrArg _ (hu y)).trans (L.down.proj_hom y))⟩, u.injective, hu⟩

theorem exists_tower_iff (hW : WeilLayerStep K p g) (Φ : GaloisAction K p g) :
    (∃ T : FormTower ι ρ, T.IsNormalised ∧ Φ.IsLimit T) ↔
      Φ.LiesOver ρ ∧ Φ.HasUnimodularFamily ρ ∧ Φ.HasWeilLayers := by
  constructor
  · rintro ⟨T, hT, ⟨c⟩⟩
    have hΦ := (c.toLevel 0).liesOver T.liesOver
    have h := I.standing hΦ c
    have hV (k : ℕ) : IsIntegralFamily ρ _ ((T.chain.down k).family p) :=
      I.isIntegralFamily (h k) ⟨_, T.chain.down k⟩
    exact ⟨hΦ, ⟨_, c.toLevel 0, isUnimodular_congr
      (I.isUnimodular (h 0) (T.isEigenform 0) (hV 0) (hT 0)) (agree_cone c 0)⟩,
      (hasWeilLayers_iff hW c).2 fun k => I.isWeilFamily (h k) (T.isEigenform k) (hV k) (hT k)⟩
  · rintro ⟨hΦ, hu, hw⟩
    obtain ⟨C, c, hu⟩ := exists_chain_from hu
    have h := I.standing hΦ c
    have hV (k : ℕ) : IsIntegralFamily ρ _ ((C.down k).family p) :=
      I.isIntegralFamily (h k) ⟨_, C.down k⟩
    rw [hasWeilLayers_iff hW c] at hw
    have : ∀ k, ∃ π : Form (C.level k), π.IsEigenform ι ρ ∧ π.Matches ι ((C.down k).family p)
      | 0 => I.exists_eigenform_one (h 0) (hV 0) (hw 0)
        (isUnimodular_congr hu (agree_symm (agree_cone c 0)))
      | k + 1 => I.exists_eigenform_of_ne_one (h _) (hV _) (hw _) (by omega)
    choose π hπ hm using this
    exact ⟨⟨C, (h 0).liesOver, π, hπ, fun k => ⟨⟨_, hV k, hm k, isGenericTwist_refl _⟩, fun _ => hm k⟩,
      fun k => isExtendedBy_of_matches (c.compatible k) (matches_congr (hm k) (agree_cone c k))
        (matches_congr (hm _) (agree_cone c _))⟩, hm, ⟨c⟩⟩

end Inputs

end MainClauses.AnabelianReciprocity.Tower.Forms
