import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ElementaryDivisors.JetDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ElementaryDivisors.OrdersOfMinors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem elem {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {c : Half u × Unit → _} {β} (ex : IsExact t (baseCoefficientHom j) M δ k c β) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι)
    {m : Emb p u.K → ℤ} (hi : High t m ![k]) (γ : Path 𝒯 t C m) {V : MatRep u.K.fixingSubgroup Unit C} (o : IsOrd V (fun _ => k))
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g))) {Fr : Blk.Frame u.K} {e} (he : IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e)
    {fs} (hf : IsCoord u (.ofChar χ) (ev pt.point γ.χ) fs) :
    ∃ (P : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) C⟦X⟧) (Q : Matrix (Half u) (Half u) C⟦X⟧) (e₀ : ℕ), e₀ ≤ collisionCount t m ![k] ∧
      IsUnit P.det ∧ IsUnit Q.det ∧ (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt.point χ')).val (e χ' (rig u t a, ()))) = smithProd P (PowerSeries.X ^ e₀) Q := by
  classical
  have hp' : High t m (fun _ : Unit => k) := fun σ hσ _ => hi σ hσ 0
  have hN : collisionCount t m (fun _ : Unit => k) = collisionCount t m ![k] := by simp [collisionCount]
  obtain ⟨g, hg⟩ := he.order o hp' γ
  rw [hN] at hg
  obtain ⟨α, β', D, Z, hD, hJ, hE⟩ := ArtinAllFieldsProofs.MinorOrders.dec pt.point hi γ o hV he hf
  have hN1 : collisionCount t m ![k] ≤ 1 := collisionCount_le_one fun a b _ => Subsingleton.elim a b
  set M' : Matrix (Option (cmType u.K t)) (Option (cmType u.K t)) C⟦X⟧ := Matrix.of fun a b =>
    b.elim (γ.jet fun χ' => (χ' (𝒯.π (g a)) : C) * V (g a) () () - 1) fun σ => γ.jet fun χ' => e χ' (σ, ()) (g a) () with hM'
  have hdet : (γ.jet fun χ' => (Matrix.of fun a (b : Option (cmType u.K t)) =>
      b.elim ((χ' (𝒯.π (g a)) : C) * V (g a) () () - 1) fun σ => e χ' (σ, ()) (g a) ()).det) = M'.det := by
    letI : NormedAlgebra ℚ_[p] C.C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
    let H := 𝒯.hol t C m C.C
    let evH : Chars 𝒯.G C.C → H →+* C.C := fun χ' => (Pi.evalRingHom (fun _ => C.C) χ').comp H.val.toRingHom
    let jH : H →+* C.C⟦X⟧ := (γ.jetHom C.C).toRingHom
    let Φh : u.K.fixingSubgroup → H := fun g' =>
      ⟨fun χ' => ev pt.point χ' (atU (RingHom.id _) ((locTw 𝒯.π (cpt (MatRep.ofChar χ) u)) g' () ())), Torus.holOn_ev pt.point _⟩
    have Φh_apply : ∀ g' χ', (Φh g').1 χ' = (χ' (𝒯.π g') : C.C) * V g' () () := fun g' χ' => ArtinAllFieldsProofs.MinorOrders.tw_ev pt.point hV χ' g'
    let Mh : Matrix (Option (cmType u.K t)) (Option (cmType u.K t)) H := Matrix.of fun a b =>
      b.elim (Φh (g a) - 1) fun σ => ⟨fun χ' => e χ' (σ, ()) (g a) (), he.hol _ _ _⟩
    have e1 : (fun χ' => (Matrix.of fun a (b : Option (cmType u.K t)) =>
        b.elim ((χ' (𝒯.π (g a)) : C) * V (g a) () () - 1) fun σ => e χ' (σ, ()) (g a) ()).det) = (Mh.det).1 := by
      funext χ'
      show _ = evH χ' Mh.det
      rw [RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      cases b with
      | none =>
        show _ = (Φh (g a)).1 χ' - 1
        rw [Φh_apply]; rfl
      | some σ => rfl
    rw [e1]
    show jH Mh.det = _
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun a b => ?_
    cases b with
    | none =>
      show γ.jet (Φh (g a) - 1).1 = γ.jet (fun χ' => (χ' (𝒯.π (g a)) : C.C) * V (g a) () () - 1)
      refine congrArg (γ.jet (A := C.C)) (funext fun χ' => ?_)
      show (Φh (g a)).1 χ' - 1 = _
      rw [Φh_apply]
    | some σ => rfl
  rw [hdet] at hg
  set J := (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt.point χ')).val (e χ' (rig u t a, ()))) with hJdef
  let wOf : (Half u → C⟦X⟧) → Option (cmType u.K t) → C⟦X⟧ := fun c b => b.elim (-∑ a, α a * c a) fun σ => c ((rig u t).symm σ)
  have hMw : ∀ c, M' *ᵥ wOf c = fun r => ∑ l, Z l (g r) * (β' *ᵥ c) l := by
    intro c
    funext r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, hM', Matrix.of_apply, Option.elim, wOf]
    rw [← (rig u t).sum_comp]
    simp only [Equiv.symm_apply_apply, hE]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_neg, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x y => Z y (g r) * β' y x * c x)]
    have h1 : ∀ x, γ.jet (fun χ' => (χ' (𝒯.π (g r)) : C) * V (g r) () () - 1) * (α x * c x) =
      γ.jet (fun χ' => (χ' (𝒯.π (g r)) : C) * V (g r) () () - 1) * α x * c x := fun x => by ring
    simp only [h1, neg_add_cancel_left]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring
  have D0 : IsUnit (D.map PowerSeries.constantCoeff).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hD.map _
  have i1 : Module.finrank C (LinearMap.ker (J.map PowerSeries.constantCoeff).mulVecLin) ≤ collisionCount t m ![k] := by
    by_contra hlt
    have hlt' : collisionCount t m ![k] + 1 ≤ Module.finrank C (LinearMap.ker (J.map PowerSeries.constantCoeff).mulVecLin) := by omega
    set W := LinearMap.ker (J.map PowerSeries.constantCoeff).mulVecLin
    let bW := Module.finBasis C W
    let v : Fin (collisionCount t m ![k] + 1) → Half u → C := fun l => (bW (Fin.castLE hlt' l) : Half u → C)
    have hv : LinearIndependent C v :=
      (bW.linearIndependent.comp _ (Fin.castLE_injective hlt')).map' W.subtype (Submodule.ker_subtype W)
    have hJv : ∀ l, (J.map PowerSeries.constantCoeff) *ᵥ v l = 0 := fun l => by
      have := (bW (Fin.castLE hlt' l)).2
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    have hβv : ∀ l, (β'.map PowerSeries.constantCoeff) *ᵥ v l = 0 := fun l => by
      have h1 : (D.map PowerSeries.constantCoeff) *ᵥ ((β'.map PowerSeries.constantCoeff) *ᵥ v l) = 0 := by
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← hJ]; exact hJv l
      have h2 := congrArg ((D.map PowerSeries.constantCoeff)⁻¹ *ᵥ ·) h1
      simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ D0, Matrix.one_mul, Matrix.mulVec_zero] using h2
    let w0 : Fin (collisionCount t m ![k] + 1) → Option (cmType u.K t) → C :=
      fun l b => PowerSeries.constantCoeff (wOf (fun a => PowerSeries.C (v l a)) b)
    have hw0 : ∀ l, (M'.map PowerSeries.constantCoeff) *ᵥ w0 l = 0 := by
      intro l; funext r
      have h3 := congrArg PowerSeries.constantCoeff (congrFun (hMw (fun a => PowerSeries.C (v l a))) r)
      rw [RingHom.map_mulVec] at h3
      rw [show w0 l = PowerSeries.constantCoeff ∘ wOf (fun a => PowerSeries.C (v l a)) from rfl, h3, map_sum, Pi.zero_apply]
      refine Finset.sum_eq_zero fun l' _ => ?_
      rw [map_mul, RingHom.map_mulVec]
      have : (PowerSeries.constantCoeff ∘ fun a => PowerSeries.C (v l a)) = v l := by funext a; simp
      rw [this, hβv l, Pi.zero_apply, mul_zero]
    have hwZeroLinIndep : LinearIndependent C w0 := by
      rw [Fintype.linearIndependent_iff] at hv ⊢
      intro c' hc' l
      refine hv c' (funext fun a => ?_) l
      have := congrFun hc' (some (rig u t a))
      simpa [w0, wOf] using this
    exact hg (ArtinAllFieldsProofs.MinorOrders.pow_dvd_det_of_ker' M' w0 hwZeroLinIndep hw0)
  have i2 : ∀ c : Half u → C⟦X⟧, (∀ i, PowerSeries.X ^ 2 ∣ (J *ᵥ c) i) → ∀ a, PowerSeries.X ∣ c a := by
    intro c hc a
    by_contra ha
    have hβc : ∀ l, PowerSeries.X ^ 2 ∣ (β' *ᵥ c) l := by
      intro l
      have e1 : D.det • (β' *ᵥ c) = D.adjugate *ᵥ (J *ᵥ c) := by
        rw [hJ, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (β' *ᵥ c) D.adjugate D, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h1 : PowerSeries.X ^ 2 ∣ D.det * (β' *ᵥ c) l := by
        have := congrFun e1 l
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hc i) _
      exact (hD.dvd_mul_left).1 h1
    have hdv : ∀ r, PowerSeries.X ^ 2 ∣ (M' *ᵥ wOf c) r := by
      intro r; rw [hMw]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hβc l) _
    have h4 := ArtinAllFieldsProofs.MinorOrders.pow_dvd_det_of_vec' M' (wOf c) (some (rig u t a)) (by simpa [wOf] using ha) hdv
    exact hg ((pow_dvd_pow _ (by omega)).trans h4)
  obtain ⟨P, Q, e₀, he₀, hP, hQ, hPQ⟩ := ArtinAllFieldsProofs.MinorOrders.smith hN1 J i1 i2
  exact ⟨P, Q, e₀, he₀, hP, hQ, hPQ⟩
end ArtinAllFieldsProofs.RankOneLaplace
