import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.LieAlgebraDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CartanDecompositionInjectivity
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem alt_zero {Mo N I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup N] [Module ℂ N]
    [Fintype I] [LinearOrder I] {k : ℕ} (ω : Mo [⋀^Fin k]→ₗ[ℂ] N) (v : I → Mo) (p : Mo → Prop)
    (hk : ∀ X : Fin k → Mo, (∃ m, p (X m)) → ω X = 0)
    (hd : ∀ Z, ∃ (a : Mo) (c : I → ℂ), p a ∧ Z = a + ∑ i, c i • v i)
    (h : ∀ (P : Finset I) (hP : P.card = k), ω (fun m => v (P.orderEmbOfFin hP m)) = 0) : ω = 0 := by
  have inj0 : ∀ r : Fin k → I, ω (fun m => v (r m)) = 0 := by
    intro r
    by_cases hr : Function.Injective r
    · have hP : (Finset.univ.image r).card = k := by simp [Finset.card_image_of_injective _ hr]
      let P := Finset.univ.image r
      have hmem : ∀ m, r m ∈ P := fun m => by simp [P]
      let σ : Fin k → Fin k := fun m => (P.orderIsoOfFin hP).symm ⟨r m, hmem m⟩
      have hσr : ∀ m, P.orderEmbOfFin hP (σ m) = r m := fun m => by
        simp [σ, ← Finset.coe_orderIsoOfFin_apply]
      have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 fun m m' e => hr (by
        rw [← hσr m, ← hσr m', e])
      have := ω.map_perm (fun m => v (P.orderEmbOfFin hP m)) (Equiv.ofBijective σ hσ)
      rw [h P hP, smul_zero] at this
      convert this using 2
      funext m
      simp [hσr]
    · simp only [Function.Injective, not_forall] at hr
      obtain ⟨m, m', e, hne⟩ := hr
      exact ω.map_eq_zero_of_eq _ (congrArg v e) hne
  refine AlternatingMap.ext fun X => ?_
  choose a c ha he using fun m => hd (X m)
  let g : Fin k → Option I → Mo := fun m o => o.elim (a m) (fun i => c m i • v i)
  have hX : X = fun m => ∑ o, g m o := by
    funext m; rw [Fintype.sum_option]; exact he m
  show ω.toMultilinearMap X = 0
  rw [hX, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hn : ∃ m, r m = none
  · obtain ⟨m, hm⟩ := hn
    refine hk _ ⟨m, ?_⟩
    show p (g m (r m))
    rw [hm]; exact ha m
  · simp only [not_exists, ← ne_eq, Option.ne_none_iff_exists'] at hn
    choose r' hr' using hn
    have e : (fun m => g m (r m)) = fun m => c m (r' m) • v (r' m) := by funext m; simp [g, hr' m]
    rw [e, MultilinearMap.map_smul_univ]
    show _ • ω _ = 0
    rw [inj0, smul_zero]

end ArtinGaloisProofs.CartanDecompositionInjectivity

open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem ArtinGalois.HarmonicFormComparison.formTransportInjective_holds : ArtinGalois.HarmonicFormComparison.FormTransportInjective := by
  unfold ArtinGalois.HarmonicFormComparison.FormTransportInjective
  intro B D j wt V _ _ σ ρi U Uw S f A _ _ M _ ι ev Yf tw hι hev hYf htw k ω h0
  apply Subtype.ext
  refine ArtinGaloisProofs.CartanDecompositionInjectivity.alt_zero (ω : ArtinGalois.HarmonicFormComparison.Alt D V k) Yf (fun Z => ∀ κ, Z (ArtinGalois.HarmonicFormComparison.cj D κ) = Z κ)
    (fun X hX => ω.2.1 X hX) (fun Z => ArtinGaloisProofs.CartanDecompositionInjectivity.decomp hYf hι Z) fun P hP => ?_
  funext y
  obtain ⟨x, rfl⟩ := ι.surjective y
  obtain ⟨s, hs⟩ := htw
  apply hev.1.1
  rw [Pi.zero_apply, map_zero]
  funext b
  have h1 := congrFun (congrFun h0 x) (P, b)
  simp only [ArtinGalois.HarmonicFormComparison.TfQ, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hP, Pi.zero_apply] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  rw [hs x]
  exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) s).ne'
