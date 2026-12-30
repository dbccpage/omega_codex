import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.BaseOfModel

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower

open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Two.Dyadic

variable {K₀ K : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g}

structure Localises (X : Tow Φ K N) (Y : Tow (invertTwo Φ) K N) where
  le : X.S ≤ Y.S
  le_saturation : Y.S ≤ saturation X.S
  equiv : X.G ≃* Y.G
  equiv_apply : ∀ σ f, (equiv σ).1 (Subring.inclusion le f) = Subring.inclusion le (σ.1 f)

theorem exists_restriction {A : Type} [CommRing A] {R S : Subring A} (le : R ≤ S)
    (sat : S ≤ saturation R) (two : IsUnit (2 : S)) (G : Subgroup (S ≃+* S))
    (stable : ∀ (σ : G) f, (σ.1 (Subring.inclusion le f)).1 ∈ R) :
    ∃ (H : Subgroup (R ≃+* R)) (e : H ≃* G),
      ∀ σ f, (e σ).1 (Subring.inclusion le f) = Subring.inclusion le (σ.1 f) := by
  let r (σ : G) : R →+* R :=
    (S.subtype.comp (σ.1.toRingHom.comp (Subring.inclusion le))).codRestrict R (stable σ)
  have inv (σ : G) : Function.LeftInverse (r σ⁻¹) (r σ) := fun f =>
    Subring.inclusion_injective le (σ.1.symm_apply_apply (Subring.inclusion le f))
  let ρ : G →* R ≃+* R :=
    .mk' (fun σ => { r σ with invFun := r σ⁻¹, left_inv := inv σ, right_inv := inv σ⁻¹ }) fun _ _ => rfl
  have inj : Function.Injective ρ := fun σ τ e => Subtype.ext (RingEquiv.ext fun f =>
    eq_of_mem_saturation two σ.1.toRingHom τ.1.toRingHom
      (fun f m => congrArg (fun s : R ≃+* R => Subring.inclusion le (s ⟨f.1, m⟩)) e) (sat f.2))
  refine ⟨ρ.range, (MonoidHom.ofInjective inj).symm, fun σ f => ?_⟩
  rw [← MonoidHom.apply_ofInjective_symm inj σ]
  rfl

theorem exists_cover (d : IsDyadicFamily Φ l) (h : Standing K l Φ) (ν : ℕ) :
    ∃ (X : Tow Φ K (l ^ ν)) (Y : Tow (invertTwo Φ) K (l ^ ν)),
      Y.S = LevelRing (invertTwo Φ) K (l ^ ν) ∧ Nonempty (Localises X Y) := by
  obtain ⟨Y, hY⟩ := tow_gen h.theta ν
  have jets := d.jets K h.le h.fin ν
  have coeffs := d.hasse_mem K h.le h.fin ν
  have le : cover Φ K (l ^ ν) ≤ Y.S := fun _ m => hY.ge m.1
  have base : RegK Φ K ≤ cover Φ K (l ^ ν) := fun f m =>
    ⟨regularRing_le_levelRing _ _ _ (h.regularFunctions_le_invertTwo_of_model m), isIntegral_algebraMap (x := (⟨f, m⟩ : RegK Φ K))⟩
  have root : ze Φ (l ^ ν) ∈ cover Φ K (l ^ ν) := ⟨rootOfUnity_mem_levelRing (invertTwo Φ) K _,
    IsIntegral.of_pow (Nat.pos_of_ne_zero (level_pow_ne_zero h.theta ν)) (by
      rw [show ze Φ (l ^ ν) ^ l ^ ν = 1 from congrArg Subtype.val (isPrimitiveRoot_levelRootOfUnity h.theta ν).1]
      exact isIntegral_one)⟩
  have sat : Y.S ≤ saturation (cover Φ K (l ^ ν)) := hY.trans_le (Subring.closure_le.2 (by
    rintro f (m | rfl | ⟨m, i, rfl⟩)
    exacts [two_saturation_mono base (h.regularFunctions_invertTwo_le_saturation m), le_saturation root,
      le_saturation (jets m i 0)]))
  have two := h.isUnit_two Y.le
  have inj := Subring.inclusion_injective le
  obtain ⟨G, e, he⟩ := exists_restriction le sat two Y.G fun σ f => ⟨hY.le (Subtype.prop _), by
    let := (Subring.inclusion (base.trans le)).toAlgebra
    have i : IsIntegral (RegK Φ K) (Subring.inclusion le f) :=
      RingHom.IsIntegralElem.of_map (g := Y.S.subtype) Subtype.val_injective f.2.2
    exact i.map_of_comp_eq (U := BaseFunction Φ) (.id (RegK Φ K))
      (Y.S.subtype.comp σ.1.toRingHom) (RingHom.ext fun r =>
      (congrArg Subtype.val ((Y.fixed ⟨r, le (base r.2)⟩).2 (h.regularFunctions_le_invertTwo_of_model r.2) _ σ.2)).symm)⟩
  have one (σ : G) (k : (e σ).1 = 1) : σ.1 = 1 :=
    congrArg Subtype.val (e.map_eq_one_iff.1 (Subtype.ext k))
  have derivative β f (m : f ∈ cover Φ K (l ^ ν)) : dy Φ β f ∈ cover Φ K (l ^ ν) :=
    mul_mem (natCast_mem _ (∏ i, (β i).factorial)) (coeffs β f m)
  refine ⟨{ S := cover Φ K (l ^ ν)
            an := fun f m => Y.an f (le m)
            le := base
            int := fun _ m => m.2
            baseDerivative_mem := derivative
            fibreDerivative_mem := jets
            rootOfUnity_mem₃ := root
            G := G
            fin := @Fintype.ofEquiv _ _ Y.fin e.symm.toEquiv
            fixed := fun f => ⟨fun k => ?_, fun m σ hσ => ?_⟩
            r := Y.r.comp e.toMonoidHom
            χ := Y.χ.comp e.toMonoidHom
            r_E := fun σ => Y.r_E (e σ)
            character_rootOfUnity := fun σ => inj ((he _ _).symm.trans (Y.character_rootOfUnity (e σ)))
            law := fun σ m m' k => (Y.law (e σ) m m' k).imp fun _ k i α =>
              inj ((he _ _).symm.trans (k i α))
            comm := fun σ β f => (congrArg Subtype.val (he σ _)).symm.trans
              ((Y.comm (e σ) β (Subring.inclusion le f)).trans (by rw [he]; rfl))
            coeff_mem := fun _ => coeffs
            free := fun _ F _ φ zero sheet σ hσ k => one ⟨σ, hσ⟩ ?_
            sep := fun F _ away φ => ?_ }, Y, hY, ⟨le, sat, e, he⟩⟩
  · refine h.mem_regularFunctions_of_isIntegral ((Y.fixed (Subring.inclusion le f)).1 fun σ hσ => ?_) f.2.2
    simpa only [e.apply_symm_apply, k _ (e.symm ⟨σ, hσ⟩).2] using he (e.symm ⟨σ, hσ⟩) f
  · exact inj ((he ⟨σ, hσ⟩ f).symm.trans ((Y.fixed _).2 (h.regularFunctions_le_invertTwo_of_model m) _ (e _).2))
  · have key : ∀ S (hS : S = LevelRing (invertTwo Φ) K (l ^ ν)) (s : S ≃+* S), MumfordTateTateForms.LG.Over (invertTwo Φ) K s →
        (∀ f : cover Φ K (l ^ ν), (s ⟨f.1, hS.ge f.2.1⟩).1 = (σ f).1) → s = 1 := by
      rintro _ rfl s fix same
      exact d.actsFreely K h.le h.fin ν s fix F φ zero sheet fun f f' q =>
        (congrArg φ (Subtype.ext (q.trans (same f)))).trans (k f)
    exact key _ hY _ (fun f m => (Y.fixed f).2 m _ (e _).2) fun f => congrArg Subtype.val (he _ f)
  have ne : (2 : F) ≠ 0 := away.out.resolve_left h.model.odd.not_two_dvd_nat
  have : (invertTwo Φ).AwayFromTwo F := ⟨.inr ne⟩
  obtain ⟨ψ, rfl⟩ := exists_extension le sat two ne φ
  obtain ⟨free, transitive, apart⟩ := Y.sep F ψ
  refine ⟨fun σ hσ k => one ⟨σ, hσ⟩ (free _ (e _).2 fun f => ?_), fun φ' k => ?_, apart⟩
  · exact eq_of_mem_saturation ne.isUnit (ψ.comp (e ⟨σ, hσ⟩).1.toRingHom) ψ
      (fun f m => (congrArg ψ (he _ ⟨f, m⟩)).trans (k _)) (sat f.2)
  obtain ⟨ψ', rfl⟩ := exists_extension le sat two ne φ'
  obtain ⟨σ, hσ, q⟩ := transitive ψ' fun f m =>
    eq_of_mem_saturation ne.isUnit ψ' ψ (fun f m => k ⟨f, base m⟩ m) (h.regularFunctions_invertTwo_le_saturation m)
  exact ⟨_, (e.symm ⟨σ, hσ⟩).2, fun f => (q _).trans (congrArg ψ (by rw [← he, e.apply_symm_apply]))⟩

end MainClauses.AnabelianReciprocity.ProP.Two.NormalisedTower
