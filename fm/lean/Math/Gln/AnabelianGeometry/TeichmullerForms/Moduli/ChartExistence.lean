import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.LocalStructure
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Scheme

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Hurwitz TensorProduct

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g : ℕ} {G : Type} [Group G] [Fintype G] {n : ℕ}

theorem exists_chart {R K : Type} [CommRing R] [Algebra k R] [Field K] (η : R →+* K)
    (hη : Function.Injective η) {W : Cover G n R} {Δ : R[X]} (h : W.IsStable g Δ)
    (hΔ : (Δ.map η).Separable) (t : R →ₐ[k] k) :
    ∃ U : Chart k g G n, U.fibre U.centre = W.map (t : R →+* k) := by
  obtain ⟨H, _, _, V, _, hV, h1⟩ := exists_isUniversal (W.map (t : R →+* k))
  have := RingHom.ker_isPrime t
  let M := (RingHom.ker t).primeCompl
  let t' : Localization M →ₐ[k] k := IsLocalization.liftAlgHom (M := M) (f := t) fun a => Ne.isUnit a.2
  let η' : Localization M →+* K := IsLocalization.lift (M := M) (g := η) fun a =>
    ((map_ne_zero_iff η hη).2 fun h => a.2 (by simp [h])).isUnit
  have hη' : Function.Injective η' :=
    (IsLocalization.injective_iff_map_algebraMap_eq M η').2 fun a b => ⟨congrArg _, fun h =>
      congrArg _ (hη (by simpa [η'] using h))⟩
  have ht : (W.map (algebraMap R (Localization M))).map (t' : Localization M →+* k) = W.map (t : R →+* k) := by
    rw [Cover.map_map]; congr 1; ext; simp [t']
  obtain ⟨ψ, hψ⟩ := h1 _ t' _ ht
  rw [← hψ, Cover.map_map] at ht
  let _ := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  let _ := ((algebraMap k H).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨a, Δ', ha, h2⟩ := Cover.exists_isStable_away _ (ht.symm ▸ h.map (t : R →+* k))
  let N := EtaleNhd.away (t := t'.comp ψ) ha
  have := IsLocalHom.of_surjective (t' : Localization M →+* k) fun c => ⟨_, t'.commutes c⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Localization.Away a →+* Localization M, θ.comp (algebraMap H _) = ψ :=
    ⟨_, IsLocalization.Away.lift_comp a (.of_map (t' : Localization M →+* k) _ ha.isUnit)⟩
  have h3 : (N.point : N.B →+* k) = (t' : Localization M →+* k).comp θ :=
    IsLocalization.ringHom_ext (.powers a) (by rw [RingHom.comp_assoc, hθ]; exact N.point_comp)
  have h4 := h2.toIsAdmissible.map θ
  rw [Cover.map_map, hθ, hψ] at h4
  obtain ⟨U, χ, -, h5, h6⟩ := HasChart.of_etale N (IsStableLimit.hasChart ⟨hV.etale N.etale, h2,
    isLimit_of_separable (η'.comp θ)
      (fun b hb => (DFunLike.congr_fun h3 b).trans (by simp [(map_eq_zero_iff η' hη').1 hb])) h2.monic (by
        rwa [← Polynomial.map_map, h4.unique (h.toIsAdmissible.map _), Polynomial.map_map, IsLocalization.lift_comp])⟩)
  exact ⟨U, by rw [Chart.fibre, h6, Cover.map_map, ← AlgHom.comp_toRingHom, h5]; exact ht⟩

namespace Hurwitz
variable (U : Chart k g G n)

omit [IsAlgClosed k] [CharZero k] in
theorem chart_factors : Factors U.branchPolynomial U.branchPoint U.nodePoint fun e => U.parameter e ^ U.index e :=
  ⟨by rw [Fintype.prod_sum_type]; rfl, U.isCoprime⟩

omit [IsAlgClosed k] [CharZero k] in
theorem chart_isCoordinates : IsCoordinates k U.coordinate := U.etale

omit [IsAlgClosed k] [CharZero k] in
theorem chart_parameter_ne_zero (e) : U.parameter e ≠ 0 := fun h => by
  have := (chart_isCoordinates U).field_apply (.inr (.inr e)) (.inr (.inr e))
  rw [show U.coordinate (.inr (.inr e)) = 0 from h] at this
  simp at this

omit [IsAlgClosed k] in
theorem chart_isStableLimit (t : U.A →ₐ[k] k) : IsStableLimit g U.cover U.branchPolynomial t := by
  have := charZero_of_injective_algebraMap (algebraMap k (FractionRing U.A)).injective
  exact ⟨U.isUniversal, U.isStable, isLimit_of_separable (algebraMap _ (FractionRing U.A)) (by simp) U.isStable.monic
    (((chart_factors U).map _).separable_iff.2 (by simp [chart_parameter_ne_zero]))⟩

end Hurwitz

namespace Chart
variable (U : Chart k g G n)

omit [IsAlgClosed k] in
theorem exists_etale_lift {R : Type} [CommRing R] [Algebra k R] (W : Cover G n R) (t : R →ₐ[k] k)
    (u : U.A →ₐ[k] k) (h : U.fibre u = W.map (t : R →+* k)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S) (φ : R →ₐ[k] S) (ψ : U.A →ₐ[k] S) (s : S →ₐ[k] k),
      (φ : R →+* S).Etale ∧ s.comp φ = t ∧ s.comp ψ = u ∧ U.fibre ψ = W.map (φ : R →+* S) := by
  let _ := ((algebraMap k (R ⊗[k] U.A)).comp (algebraMap ℚ k)).toAlgebra
  let ι : U.A →ₐ[k] R ⊗[k] U.A := Algebra.TensorProduct.includeRight
  obtain ⟨I, hI, h1⟩ := (U.fibre ι).exists_ideal_map_eq (W.map (algebraMap R _))
  simp only [Cover.map_map] at h1
  let ψ := (Ideal.Quotient.mkₐ k I).comp ι
  have h2 : U.fibre ψ = W.map (algebraMap R _) := (h1 _ (Ideal.Quotient.mk I)).2 Ideal.mk_ker.ge
  have key (B : Type) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] :
      Set.BijOn (fun f : (R ⊗[k] U.A) ⧸ I →ₐ[R] B => (f.restrictScalars k).comp ψ) .univ
        {χ | U.fibre χ = W.map (algebraMap R B)} := by
    refine ⟨fun f _ => ?_, fun f _ f' _ e => Ideal.Quotient.algHom_ext R (Algebra.TensorProduct.ext_ring e), fun χ hχ => ?_⟩
    · rw [← f.comp_algebraMap, ← Cover.map_map, ← h2, Cover.map_map]; rfl
    let f : R ⊗[k] U.A →ₐ[R] B := Algebra.TensorProduct.lift (Algebra.ofId R B) χ fun _ _ => .all _ _
    have hf : (f.restrictScalars k).comp ι = χ := Algebra.TensorProduct.lift_comp_includeRight ..
    refine ⟨Ideal.Quotient.liftₐ I f ((h1 B f).1 ?_), trivial, hf⟩
    rw [f.comp_algebraMap, ← hχ.out, ← hf]; rfl
  have : Algebra.Etale R ((R ⊗[k] U.A) ⧸ I) := by
    refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ J hJ => (Function.bijective_iff_existsUnique _).2 fun f => ?_,
      .quotient hI⟩
    algebraize [(algebraMap R B).comp (algebraMap k R)]
    obtain ⟨χ, ⟨h3, h4⟩, h5⟩ := U.isUniversal B J hJ (W.map (algebraMap R B)) _
      (((key _).mapsTo (Set.mem_univ f)).out.trans (by rw [Cover.map_map]; rfl))
    obtain ⟨f', -, rfl⟩ := (key B).surjOn h4
    exact ⟨f', (key _).injOn trivial trivial h3, fun f'' e => (key _).injOn trivial trivial
      (h5 _ ⟨e ▸ rfl, (key _).mapsTo trivial⟩)⟩
  algebraize [t.toRingHom]
  obtain ⟨s, -, hs⟩ := (key k).surjOn h
  exact ⟨_, _, _, IsScalarTower.toAlgHom k R _, ψ, s.restrictScalars k, RingHom.etale_algebraMap.2 this,
    AlgHom.ext s.commutes, hs, h2⟩

omit [IsAlgClosed k] in
theorem exists_trait_lift (T : Trait k) (W : Cover G n T.O) (u : U.A →ₐ[k] k)
    (h : U.fibre u = W.map (T.special : T.O →+* k)) :
    ∃ ψ : U.A →ₐ[k] T.O, T.special.comp ψ = u ∧ U.fibre ψ = W := by
  obtain ⟨S, _, _, φ, ψ, s, h1, h2, h3, h4⟩ := U.exists_etale_lift W T.special u h
  obtain ⟨σ, h5, h6⟩ : ∃ σ : S →ₐ[k] T.O, σ.comp φ = .id k _ ∧ T.special.comp σ = s :=
    exists_section T.K (t := T.special) ⟨S, φ, s, h1, DFunLike.congr_fun h2⟩
  refine ⟨σ.comp ψ, by rw [← AlgHom.comp_assoc, h6, h3], ?_⟩
  rw [fibre, AlgHom.comp_toRingHom, ← Cover.map_map, ← fibre, h4, Cover.map_map, ← AlgHom.comp_toRingHom, h5]
  exact W.map_id

theorem exists_refinement {R : Type} [CommRing R] [Algebra k R] (φ : U.A →ₐ[k] R)
    (hφ : (φ : U.A →+* R).Etale) (t : R →ₐ[k] k) :
    ∃ (V : Chart k g G n) (ψ : R →ₐ[k] V.A), (ψ : R →+* V.A).Etale ∧ V.centre.comp ψ = t ∧
      V.cover = U.fibre (ψ.comp φ) := by
  obtain ⟨V, ψ, h1, h2, h3⟩ := (fun N => ((chart_isStableLimit U (t.comp φ)).etale N).hasChart) ⟨R, φ, t, hφ, fun _ => rfl⟩
  exact ⟨V, ψ, h1, h2, h3.trans (Cover.map_map ..)⟩

omit [IsAlgClosed k] in
theorem exists_flow (p : U.A[X]) : ∃ δ : Derivation k U.A U.A,
    U.cover.Lifts (.id _) δ.toLinearMap.toAddMonoidHom (poly p) := by
  obtain ⟨δ, -, h⟩ := U.isUniversal.exists_derivation U.isStable.toIsAdmissible 0 0 p
  exact ⟨δ, fun w hw => by simpa using h w hw⟩

end Chart

end MainClauses.AnabelianReciprocity.Forms.Moduli
