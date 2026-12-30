import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.CharacterPoint
set_option autoImplicit false
open Filter ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
variable {B : Base} {c : Coef B} {W Δ Υ : Type} [CommGroup W] [TopologicalSpace W] [CommGroup Δ] [TopologicalSpace Δ]
  [CommGroup Υ] [ArtinSoluble.IsFiniteZpModule B.p W] [ArtinSoluble.IsFiniteZpModule B.p Δ] (φ : Δ →* Υ) (sec : Υ → Δ) (hsec : ∀ d, φ (sec d) = d)

include hsec in
theorem exists_secHom {R : Type} [MulOneClass R] (θ : Δ →* R) (hk : ∀ g, φ g = 1 → θ g = 1) :
    ∃ ψ : Υ →* R, (∀ d, ψ d = θ (sec d)) ∧ ∀ g, ψ (φ g) = θ g := by
  have key : ∀ g, θ (sec (φ g)) = θ g := fun g => by
    have := hk ((sec (φ g))⁻¹ * g) (by rw [map_mul, map_inv, hsec, inv_mul_cancel])
    calc θ (sec (φ g)) = θ (sec (φ g)) * θ ((sec (φ g))⁻¹ * g) := by rw [this, mul_one]
      _ = θ g := by rw [← map_mul, mul_inv_cancel_left]
  refine ⟨{ toFun := fun d => θ (sec d), map_one' := ?_, map_mul' := fun d d' => ?_ }, fun _ => rfl, key⟩
  · rw [← map_one φ, key, map_one]
  · conv_lhs => rw [← hsec d, ← hsec d', ← map_mul, key, map_mul]

include φ hsec in
theorem point_level (hok : ∀ c : Coef B, CoefficientRingFacts c) {μ : W →* (Ql B.p)ˣ} {δ : Δ →* (Ql B.p)ˣ}
    (hμ : Continuous fun w => (μ w : Ql B.p)) (hδ : ∀ g, φ g = 1 → δ g = 1) :
    (∃! g : MonoidAlgebra (ArtinSoluble.Iwasawa c.O W) Υ →+* Ql B.p, EvC c μ (g.comp (algebraMap _ _)) ∧
      ∀ d, g (MonoidAlgebra.of (ArtinSoluble.Iwasawa c.O W) Υ d) = δ (sec d)) ∧
    ∀ (θ : W × Δ →* (Ql B.p)ˣ), (∀ g, θ g = μ g.1 * δ g.2) →
      ∀ (f : ArtinSoluble.Iwasawa c.O (W × Δ) →+* Ql B.p) (g : MonoidAlgebra (ArtinSoluble.Iwasawa c.O W) Υ →+* Ql B.p),
        EvC c θ f → EvC c μ (g.comp (algebraMap _ _)) → (∀ d, g (MonoidAlgebra.of (ArtinSoluble.Iwasawa c.O W) Υ d) = δ (sec d)) →
          ∀ s, g s = f (iwasawaSectionLift c.O W sec s) := by
  obtain ⟨fW, hfW, hfu⟩ := existsUnique_characterEvaluation hok c hμ
  have hsplit : ∀ (g : MonoidAlgebra (ArtinSoluble.Iwasawa c.O W) Υ →+* Ql B.p), EvC c μ (g.comp (algebraMap _ _)) →
      (∀ d, g (MonoidAlgebra.of (ArtinSoluble.Iwasawa c.O W) Υ d) = δ (sec d)) → ∀ d a, g (MonoidAlgebra.single d a) = fW a * δ (sec d) := by
    intro g hg hd d a
    rw [← hd d, ← hfu _ hg, RingHom.comp_apply, ← map_mul]
    congr 1
    simp
  refine ⟨?_, fun θ hθ f g hf hg hd s => ?_⟩
  · obtain ⟨ψ, hψ, -⟩ := exists_secHom φ sec hsec ((Units.coeHom (Ql B.p)).comp δ) fun g hg => by simp [hδ g hg]
    let g := MonoidAlgebra.liftNCRingHom fW ψ fun _ _ => Commute.all _ _
    have h1 : ∀ d a, g (MonoidAlgebra.single d a) = fW a * ψ d := fun d a => MonoidAlgebra.liftNC_single _ _ _ _
    refine ⟨g, ⟨?_, fun d => ?_⟩, fun g' hg' => ?_⟩
    · convert hfW
      refine RingHom.ext fun a => (h1 1 a).trans (by rw [map_one, mul_one])
    · refine (h1 d 1).trans ?_
      rw [map_one, one_mul, hψ]; rfl
    · refine RingHom.ext fun s => ?_
      induction s using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single d a => rw [hsplit g' hg'.1 hg'.2, h1, hψ]; rfl
  · have hfW' : f.comp (inl' c.O W Δ) = fW := by
      refine hfu _ ⟨fun o => ?_, fun w => ?_, fun k => ?_⟩
      · rw [RingHom.comp_apply, inl'_algebraMap, hf.1]
      · rw [RingHom.comp_apply, inl'_of, hf.2.1, hθ]; simp
      · obtain ⟨U, hU⟩ := hf.2.2 k
        let ι : W →ₜ* W × Δ := ⟨MonoidHom.inl W Δ, Continuous.prodMk_left 1⟩
        refine ⟨U.comap ι.toMonoidHom ι.continuous, fun x hx => hU _ ?_⟩
        show ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.push c.O ι (ArtinSoluble.Iwasawa.mapCoeff W (RingHom.id c.O) x)) = 0
        rw [ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.proj_push ι _ U (ArtinSoluble.Iwasawa.mem_of_mem_comap ι U), hx, map_zero]
    induction s using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single d a =>
      rw [hsplit g hg hd, iwasawaSectionLift_single, map_mul, hf.2.1, hθ, ← hfW']
      simp

theorem iwasawaProductReduction_inl [ArtinSoluble.PComplete B.p c.O] (hop : IsOpen (φ.ker : Set Δ)) (x : ArtinSoluble.Iwasawa c.O W) :
    iwasawaProductReduction c.O W φ hop (inl' c.O W Δ x) = MonoidAlgebra.single 1 x := by
  show ArtinSoluble.Iwasawa.toGroupRing _ _ _ (ArtinSoluble.Iwasawa.prodEquiv c.O W Δ
    (ArtinSoluble.Iwasawa.push c.O (ContinuousMonoidHom.inl W Δ) (ArtinSoluble.Iwasawa.mapCoeff W (RingHom.id c.O) x))) = _
  rw [ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.prodEquiv_push_inl, AlgHom.commutes]
  rfl

include sec hsec in
theorem base_change {c' : Coef B} (hok : CoefficientRingFacts c) (hok' : CoefficientRingFacts c') (hop : IsOpen (φ.ker : Set Δ)) (i : c.O →+* c'.O)
    (δ : Δ →* c'.Oˣ) (hδ : ∀ g, φ g = 1 → δ g = 1) (hsm : ∀ e, ‖((δ e : c'.O) : Ql B.p) - 1‖ < 1) :
    ∃! f : ArtinSoluble.Iwasawa c.O (W × Δ) →+* ArtinSoluble.Iwasawa c'.O W, f.comp (inl' c.O W Δ) = ArtinSoluble.Iwasawa.mapCoeff _ i ∧
      ∀ e : Δ, f (ArtinSoluble.Iwasawa.of c.O (1, e)) = algebraMap c'.O _ (δ e : c'.O) := by
  have := hok.fin.1
  obtain ⟨-, J, hJ, hpJ, hJs, -⟩ := hok'
  obtain ⟨ψ, -, hψ⟩ := exists_secHom φ sec hsec
    ((algebraMap c'.O (ArtinSoluble.Iwasawa c'.O W)).toMonoidHom.comp ((Units.coeHom c'.O).comp δ)) fun g hg => by simp [hδ g hg]
  let K := MonoidAlgebra.liftNCRingHom (ArtinSoluble.Iwasawa.mapCoeff W i) ψ fun _ _ => Commute.all _ _
  have h1 : ∀ d a, K (MonoidAlgebra.single d a) = ArtinSoluble.Iwasawa.mapCoeff W i a * ψ d :=
    fun d a => MonoidAlgebra.liftNC_single _ _ _ _
  refine ⟨K.comp (iwasawaProductReduction c.O W φ hop), ⟨?_, fun e => ?_⟩, fun f hf => ?_⟩
  · refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, iwasawaProductReduction_inl, h1, map_one, mul_one]
  · rw [RingHom.comp_apply, iwasawaProductReduction_of, h1, hψ, map_one, map_one, one_mul]; rfl
  · have := ArtinSoluble.Iwasawa.isAdicComplete W J hpJ
    have hfg : ∀ g : W × Δ, f (ArtinSoluble.Iwasawa.of c.O g) = ArtinSoluble.Iwasawa.of c'.O g.1 * algebraMap c'.O _ (δ g.2 : c'.O) := by
      intro g
      rw [← hf.2, ← ArtinSoluble.Iwasawa.mapCoeff_of i g.1, ← hf.1, RingHom.comp_apply, inl'_of, ← map_mul, ← map_mul]
      simp [Prod.mk_mul_mk]
    refine ArtinSoluble.Iwasawa.ringHom_ext' (ArtinSoluble.Iwasawa.adicIdeal W J) (ArtinSoluble.Iwasawa.natCast_mem_adicIdeal W hpJ) (fun g => ?_)
      (fun a => ?_) (fun g => ?_)
    · rw [hfg, show ArtinSoluble.Iwasawa.of c'.O g.1 * algebraMap c'.O _ (δ g.2 : c'.O) - 1 =
        (ArtinSoluble.Iwasawa.of c'.O g.1 - 1) * algebraMap c'.O _ (δ g.2 : c'.O) + algebraMap c'.O _ ((δ g.2 : c'.O) - 1) by
          rw [map_sub, map_one]; ring]
      refine add_mem (Ideal.mul_mem_right _ _ (ArtinSoluble.Iwasawa.of_sub_one_mem_adicIdeal _ _)) (Ideal.mem_sup_left
        (Ideal.mem_map_of_mem _ (hJs _ ?_)))
      simpa using hsm g.2
    · rw [← inl'_algebraMap (W := W) (Δ := Δ) a, ← RingHom.comp_apply, hf.1, RingHom.comp_apply, iwasawaProductReduction_inl, h1,
        map_one, mul_one]
    · rw [hfg, RingHom.comp_apply, iwasawaProductReduction_of, h1, hψ, ArtinSoluble.Iwasawa.mapCoeff_of]; rfl

end ArtinGaloisProofs.F8R_S
