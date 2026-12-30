import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Naturality

open NumberField Filter RamanujanSelberg Matrix
open ModelCorollaries.Statement (Rep Corresponds)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem satoTateComponentsRichField_of_place (p : St_place) : SatoTateAuxiliaryProperty := by
  intro tr K _ _
  obtain ⟨M, -, L, _, _, Θ, N, hE, hA, -, lab⟩ := LFunctionPoles₂.labelled tr
  obtain ⟨Λ, c, ec, hc⟩ := lab K
  let gal : Λ.group →ₜ* GalQ := M.gal.comp ⟨Λ.group.subtype, continuous_subtype_val⟩
  refine ⟨L, _, ‹_›, Θ, M.Z, N, Λ, gal, M.ε K, hE, hA, fun F _ _ _ _ => ?_, fun E _ _ _ => ?_, p K M L Θ N Λ c gal ec hc fun _ => rfl⟩
  · let := (M.ε K).toAlgebra
    let j : F →+* Qbar := (IsAlgClosed.lift : F →ₐ[K] Qbar)
    have ej (a : K) : j (algebraMap K F a) = M.ε K a := (IsAlgClosed.lift : F →ₐ[K] Qbar).commutes a
    obtain ⟨γ, eγ⟩ := ModelCorollaries.Statement.Galois.exists_restriction (E := K) j gal fun w a => by
      rw [ej]; exact (M.mem K w.1).1 (ec w ▸ (c w).2) a
    let b := Module.finBasis ℚ F
    refine ⟨j, γ, RingHom.ext ej, (M.frob K (Finset.univ.image fun i => j (b i))).mono fun v h w f => ?_, eγ⟩
    obtain ⟨σ, P, e, pr, ov, fr⟩ := h _ ((hc v w).1 f)
    have e' (m : F) : j (γ w m) = σ (j m) := by
      rw [eγ, ← b.sum_repr m]
      simp only [map_sum, map_rat_smul, ← e _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ec]
      rfl
    refine ⟨P.comap (RingOfIntegers.mapRingHom j), inferInstance, ⟨?_⟩, fun x => ?_⟩
    · rw [← ov, Ideal.under, Ideal.comap_comap]
      exact congrArg (P.comap ·) (RingHom.ext fun a => Subtype.ext (ej a).symm)
    · rw [Ideal.mem_comap, map_sub, map_pow]
      convert fr _ using 2
      exact Subtype.ext (e' x)
  · obtain ⟨Λ', c', ec', hc'⟩ := lab E
    obtain ⟨y, hy⟩ := Rules.ex M K ⟨2, Nat.prime_two⟩ (((M.e _).comp (M.ε E)).comp (algebraMap K E))
    have hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a) := fun a => (M.e _).injective (hy a)
    have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
      simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
      simp [← hy]
    have g (z) (h : z ∈ M.H K) : (c.symm ⟨z, h⟩).1 = z := by rw [← ec, c.apply_symm_apply]
    have u (w : Λ'.group) : w.1 ∈ M.H E := ec' w ▸ (c' w).2
    let r : Λ'.group →ₜ* Λ.group := ⟨((MulAut.conj y).symm.toMonoidHom.comp Λ'.group.subtype).codRestrict _ fun w => (congrArg (· ∈ Λ.group) (g _ (m _ (u w)))).mp (Subtype.prop _),
      Continuous.subtype_mk (show Continuous fun w : Λ'.group => y⁻¹ * w * y by fun_prop) _⟩
    have er (w) : gal (r w) = (M.gal y)⁻¹ * M.gal w * M.gal y := by rw [← map_inv, ← map_mul, ← map_mul]; rfl
    refine ⟨Λ', r, y, (M.gal y).symm.toRingEquiv.toRingHom.comp (M.ε E), fun _ => rfl, RingHom.ext fun a => by simp [← hy], fun s => ⟨?_, fun h => ?_⟩, fun d ρ a k => ?_⟩
    · rintro ⟨w, rfl⟩ x
      simp [er, (M.mem E _).1 (u w)]
    · obtain ⟨z, hz⟩ := M.onto (M.gal y * s * (M.gal y)⁻¹)
      refine ⟨c'.symm ⟨z, (M.mem E z).2 fun x => ?_⟩, ?_⟩
      · rw [hz]; exact (congrArg (M.gal y) (h x)).trans ((M.gal y).apply_symm_apply _)
      · rw [er, ← ec', c'.apply_symm_apply, hz]; group
    · have ch := (ModelCorollaries.Statement.isChar_mat ρ).comp c.symm.toMulEquiv.toMonoidHom c.symm.continuous
      obtain ⟨ψ, t, e⟩ := Twisted.ArchimedeanNaturality.base (E := E) (φ := ⟨_, ch.continuous⟩) (γ := a) (Twisted.liftingCondition M) ⟨⟨d, ch⟩, (LFunctionPoles₂.corresponds_iff.1 k).mono fun v h w f j => by
        rw [← h (c.symm w) ((hc _ _).2 (by simpa using f)), ← map_pow]; rfl⟩ y hy
      refine LFunctionPoles₂.corresponds_iff.2 (t.2.mono fun v h w f j => ?_)
      have := e _ (u (w ^ j))
      simp only [Automorphic.Curve.extend, u, m _ (u _), dite_true] at this
      rw [← h _ ((hc' v w).1 f), ← map_pow, show c' (w ^ j) = ⟨_, u (w ^ j)⟩ from Subtype.ext (ec' _), this]
      exact congrArg (fun w => (ρ w).1.trace) (Subtype.ext (g _ _).symm)

end GeneralLinearForms.Link.SatoTateComponents
