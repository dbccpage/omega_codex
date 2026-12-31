import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part21

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem complexPoints_res_apply {A : Type} [CommRing A] [Algebra ℂ A] (φ : NonPolarizableAndCovers.Pts A) (a : A) :
    (NonPolarizableAndCovers.Pts.res (A := A) (B := A) φ).hom a = φ.hom a := rfl

theorem algebraPointsImplication0_holds : galoisTopologyStatement1 := by
  intro hRE
  unfold R0 A1 R0'
  intro X _ O hO
  have : Algebra.Smooth ℂ O := hO.sm
  obtain ⟨-, -, hInv⟩ := hRE
  obtain ⟨-, hiff⟩ := hInv O O inferInstance inferInstance
  let ev : X → NonPolarizableAndCovers.Pts O := fun x =>
    ({ toFun := fun f => f.1 x, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
       map_add' := fun _ _ => rfl, commutes' := fun _ => rfl } : O →ₐ[ℂ] ℂ)
  have hev : ∀ x (f : O), (ev x).hom f = f.1 x := fun _ _ => rfl
  have hinj : Function.Injective ev := by
    intro x y h
    apply hO.emb.injective
    funext f
    exact congrArg (fun φ : NonPolarizableAndCovers.Pts O => φ.hom ⟨f.1, f.2⟩) h
  have hsurj : Function.Surjective ev := by
    intro φ
    obtain ⟨x, hx⟩ := hO.pts φ
    exact ⟨x, AlgHom.ext fun f => (hx f).symm⟩
  have hgc : Continuous (fun (φ : NonPolarizableAndCovers.Pts O) (a : O) => φ.hom a) :=
    continuous_induced_dom
  have hemb : Topology.IsEmbedding ev :=
    Topology.IsEmbedding.of_comp (continuous_induced_rng.2 hO.emb.continuous) hgc hO.emb
  let e : X ≃ₜ NonPolarizableAndCovers.Pts O :=
    (Equiv.ofBijective ev ⟨hinj, hsurj⟩).toHomeomorphOfIsInducing hemb.isInducing
  have he : ∀ x, e x = ev x := fun _ => rfl
  refine ⟨?_, ?_⟩
  · ext f
    constructor
    · rintro ⟨n, c, hc, hf⟩
      let F : C(NonPolarizableAndCovers.Pts O, ℂ) := ⟨fun φ => f (e.symm φ), f.continuous.comp e.symm.continuous⟩
      have hF : F ∈ NonPolarizableAndCovers.IntFun (⟨(NonPolarizableAndCovers.Pts.res : NonPolarizableAndCovers.Pts O → NonPolarizableAndCovers.Pts O), NonPolarizableAndCovers.Pts.continuous_res⟩ :
          C(NonPolarizableAndCovers.Pts O, NonPolarizableAndCovers.Pts O)) := by
        refine ⟨Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (⟨c i, hc i⟩ : O) *
          Polynomial.X ^ (i : ℕ), Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
        ext φ
        obtain ⟨x, rfl⟩ := e.surjective φ
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, ContinuousMap.add_apply,
          ContinuousMap.pow_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.mul_apply, complexPoints_pull_apply, ContinuousMap.zero_apply]
        have h1 : F (e x) = f x := by simp [F]
        rw [h1]
        simp only [ContinuousMap.coe_mk, complexPoints_res_apply, he, hev]
        simpa using hf x
      obtain ⟨b, hb⟩ := (hiff F).1 hF
      have hfb : f = b.1 := by
        ext x
        have := congrArg (fun h : C(NonPolarizableAndCovers.Pts O, ℂ) => h (e x)) hb
        simp only [complexPoints_pull_apply] at this
        have h1 : F (e x) = f x := by simp [F]
        rw [h1] at this
        rw [← this]
        rfl
      rw [hfb]; exact b.2
    · intro hf
      refine ⟨1, fun _ => -f, fun _ => O.neg_mem hf, fun y => ?_⟩
      simp
  · intro f hf g hfg
    by_cases hu : IsUnit (⟨f, hf⟩ : O)
    · obtain ⟨u, hu⟩ := hu
      have h1 : f * (↑u⁻¹ : O).1 = 1 := by
        have := congrArg Subtype.val u.mul_inv
        rw [hu] at this
        exact this
      have h2 : g * f = 1 := by rw [mul_comm]; exact hfg
      rw [left_inv_eq_right_inv h2 h1]
      exact (↑u⁻¹ : O).2
    · obtain ⟨φ, hφ⟩ := exists_algHom_eq_zero_of_not_isUnit O _ hu
      obtain ⟨x, hx⟩ := hO.pts φ
      have h0 : f x = 0 := by rw [← hφ, hx]
      have := congrArg (fun h : C(X, ℂ) => h x) hfg
      simp [h0] at this

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
