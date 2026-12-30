import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.OrderOfProduct
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X T : F.Lev}
variable [Algebra (Z2 p) R] [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] {M : Loc.Model 𝔈 u.K} {N' : ℕ} [NeZero N'] {w : Fin N → ℤ} {w' : Fin N' → ℤ}


omit [Algebra (Z2 p) R] [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] in
theorem kap_map_hom {k₀ : Type} [Field k₀] [NumberField k₀] (Q : L.Op.Quad p k₀ 𝔈) (root : ∃ ζ : u.K, IsPrimitiveRoot ζ p)
    {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Algebra (L.Op.Witt p) Λ] [ArtinAllFields.EF.Op.Agree p Λ]
    (anti : StrictAnti (Fin.append w w')) :
    Edge.map 𝒯.hom (RingHom.id Λ) (An.kap M t Λ 𝒯.S₀ w w') = An.kap M t Λ 𝒯.S w w' := by
  have tm := An.ContinuationRules.term_ref_append (p := p) (K := u.K) Λ M anti
  unfold An.kap
  rw [ArtinAllFields.EF.Op.map_adic (ArtinAllFields.EF.Op.isKappa M t N N' 𝒯.S₀ Λ Q root).dist ((tm.fst.cont₂ tm.snd).map _ An.ContinuationRules.le_comap) _
    (J := Edge.𝕀 Λ 𝒯.E) (fun _ h => (Edge.extends_map (RingHom.id Λ) 𝒯.hom).mem h)]
  congr 1
  · funext U
    exact ArtinAllFields.EF.Op.kappa_map M t N N' 𝒯.S₀ Λ Q root 𝒯.S 𝒯.hom (RingHom.id Λ) (fun z _ => by simp [𝒯.π₀]) (fun _ => rfl) U
  · funext z
    rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ 𝒯.G), Edge.map_algebraMap, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ 𝒯.G) (Edge.𝔸 Λ 𝒯.E)]
    simp

omit [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] [NeZero N'] in
theorem Retr.edge_of_ext (r : Retr 𝒯 X T) {Θ : MC.𝔸 R T.LevelClassGroup} (anti : StrictAnti w) (x : 𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ)) :
    r.edge t M w Θ = Edge.map 𝒯.hom (RingHom.id _) (x.m.edge x.θ) := by
  obtain ⟨α, uα⟩ := ArtinAllFields.EF.Op.mu_unit M t 𝒯.an.S R (An.ContinuationRules.cen_ref_of_strictAnti R M anti).cont An.ContinuationRules.support_reference_subset (g := 1) ((An.ContinuationRules.cen_ref_of_strictAnti R M anti).one ▸ isUnit_one)
  rw [Retr.edge, dif_pos ⟨x⟩, An.ContinuationRules.edge_eq (⟨x⟩ : Nonempty _).some x uα 1 (one_smul _ _).symm, one_smul]

theorem Retr.orderLE_mul_retraction {k₀ : Type} [Field k₀] [NumberField k₀] (Q : L.Op.Quad p k₀ 𝔈) (root : ∃ ζ : u.K, IsPrimitiveRoot ζ p) (r : Retr 𝒯 X T)
    (anti : StrictAnti (Fin.append w w')) (hi : High t m w') {ι : 𝕆 R →+* C} (pt : IsPt p ι) (hW : ∀ y : L.Op.Witt p, restrictToBase ι (algebraMap _ R y) = algebraMap ℂ_[p] C (y : ℂ_[p]))
    {Θ Θ' κ : MC.𝔸 R T.LevelClassGroup} {e : (𝕆 R)ˣ} (hκ : ∀ μ, Iwasawa.push _ r.φ κ = e.1 • 𝒯.an.atInf μ (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
      (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det)
    (x : Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ))) (x' : Nonempty (𝒯.an.Ext M t (An.ref R w') (Iwasawa.push _ r.φ Θ')))
    {ω ω' : 𝕆 R} {γ : Path 𝒯 t C m} {k k' : ℕ} (o : HasOrderLEAlong M w ω (r.edge t M w Θ) ι γ k) (o' : HasOrderLEAlong M w' ω' (r.edge t M w' Θ') ι γ k') :
    Nonempty (𝒯.an.Ext M t (An.ref R (Fin.append w w')) (Iwasawa.push _ r.φ (κ * Θ * Θ'))) ∧
      HasOrderLEAlong M (Fin.append w w') (ω * ω') (r.edge t M (Fin.append w w') (κ * Θ * Θ')) ι γ (k + k') := by
  classical
  obtain ⟨_, _, hw⟩ := An.ContinuationRules.exists_witt (p := p) (R := R) (Λ := 𝕆 R) (j := algebraMap R (𝕆 R)) (fun z => An.ContinuationRules.z2_𝕆 (p := p) (R := R) z)
  have tm := An.ContinuationRules.term_ref_append (p := p) (K := u.K) R M anti
  obtain ⟨y⟩ := An.ContinuationRules.ext_zero 𝒯.an t tm.all An.ContinuationRules.support_reference_subset
  obtain ⟨α, uα⟩ := ArtinAllFields.EF.Op.mu_unit M t 𝒯.an.S R tm.fst.cont An.ContinuationRules.support_reference_subset (g := 1) (tm.fst.one ▸ isUnit_one)
  obtain ⟨β, uβ⟩ := ArtinAllFields.EF.Op.mu_unit M t 𝒯.an.S R tm.snd.cont An.ContinuationRules.support_reference_subset (g := 1) (tm.snd.one ▸ isUnit_one)
  obtain ⟨δ, uδ⟩ := ArtinAllFields.EF.Op.mu_unit M t 𝒯.an.S R tm.all.cont An.ContinuationRules.support_reference_subset (g := 1) (tm.all.one ▸ isUnit_one)
  obtain ⟨x₀⟩ := id x
  obtain ⟨x₁⟩ := id x'
  have U := An.ContinuationRules.u_mul Q root tm (fun Λ _ _ _ _ j hj => by simp only [An.ContinuationRules.comp_reference hj]; exact An.ContinuationRules.term_ref_append Λ M anti) x₀ x₁ y y.m uα uβ uδ
  have E₀ := x₀.eq
  have E₁ := x₁.eq
  rw [An.ContinuationRules.maps_eq x₀.m y.m] at E₀
  rw [An.ContinuationRules.maps_eq x₁.m y.m] at E₁
  have eqP : Iwasawa.push _ r.φ (κ * Θ * Θ') = y.u * y.m.mc (y.m.away e.1 * (y.m.here (An.ContinuationRules.kp M t 𝒯.an.S (An.ref R w) (An.ref R w')) * (x₀.θ * x₁.θ))) := by
    generalize hA : 𝒯.an.atInf y.m (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
          (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) (fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det) = Aκ at U
    calc Iwasawa.push _ r.φ (κ * Θ * Θ') = (e.1 • 𝒯.an.atInf y.m (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
          (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det) *
          (x₀.u * y.m.mc x₀.θ) * (x₁.u * y.m.mc x₁.θ) := by rw [map_mul, map_mul, hκ y.m, ← E₀, ← E₁]
      _ = (e.1 • Aκ) * (x₀.u * y.m.mc x₀.θ) * (x₁.u * y.m.mc x₁.θ) := by rw [← hA]
      _ = _ := by
        rw [map_mul, map_mul, map_mul, y.m.mc_away 𝒯.an.d_eq, Algebra.smul_def]
        generalize y.m.mc x₀.θ = a₀; generalize y.m.mc x₁.θ = a₁; generalize algebraMap (𝕆 R) (MC.𝔸 R 𝒯.an.G) e.1 = c at *
        generalize y.m.mc (y.m.here (An.ContinuationRules.kp M t 𝒯.an.S (An.ref R w) (An.ref R w'))) = q at U ⊢
        linear_combination (c * a₀ * a₁) * U
  let P : 𝒯.an.Ext M t (An.ref R (Fin.append w w')) (Iwasawa.push _ r.φ (κ * Θ * Θ')) := ⟨y.m, _, y.u, y.unit, y.supp, y.vec, eqP⟩
  refine ⟨⟨P⟩, ?_⟩
  have ex₀ := Retr.edge_of_ext r (fun _ _ l => by simpa using anti (Fin.strictMono_castAdd N' l)) x₀
  have ex₁ := Retr.edge_of_ext r (fun _ _ l => by simpa using anti (Fin.strictMono_natAdd N l)) x₁
  rw [An.ContinuationRules.maps_eq x₀.m y.m] at ex₀
  rw [An.ContinuationRules.maps_eq x₁.m y.m] at ex₁
  have sp : 𝒯.an.E.spec (algebraMap R (𝕆 R)) (An.ContinuationRules.kp M t 𝒯.an.S (An.ref R w) (An.ref R w')) = An.kap M t (𝕆 R) 𝒯.an.S w w' := by
    rw [An.ContinuationRules.specialization_product_comm Q root hw tm.fst tm.snd, An.ContinuationRules.comp_reference An.ContinuationRules.z2_𝕆, An.ContinuationRules.comp_reference An.ContinuationRules.z2_𝕆]; rfl
  have eP : r.edge t M (Fin.append w w') (κ * Θ * Θ') = algebraMap (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E.𝔸 (𝕆 R)) (algebraMap (𝕆 R) _ e.1) *
      (An.kap M t (𝕆 R) 𝒯.S w w' * r.edge t M w Θ * r.edge t M w' Θ') := by
    rw [Retr.edge_of_ext r anti P, ex₀, ex₁]
    show Edge.map 𝒯.hom (RingHom.id _) (y.m.edge (y.m.away e.1 * (y.m.here _ * (x₀.θ * x₁.θ)))) = _
    rw [map_mul, map_mul, map_mul, y.m.edge_away 𝒯.an.d_eq, y.m.edge_here 𝒯.an.d_eq, sp, map_mul, map_mul, map_mul]
    rw [kap_map_hom Q root anti, IsScalarTower.algebraMap_apply (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E₀), Edge.map_algebraMap]
    simp only [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes, RingHom.id_apply]
    ring
  rw [eP]
  have : NeZero (N + N') := ⟨by have := NeZero.ne N; omega⟩
  have hi' : High t m (Fin.append w w') := by
    intro σ hσ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h0 := hi σ hσ 0
      have := anti (show Fin.castAdd N' j < Fin.natAdd N (0 : Fin N') from by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
      simp only [Fin.append_left, Fin.append_right] at this ⊢
      omega
    · simpa only [Fin.append_right] using hi σ hσ j
  have hW' : ∀ y : ArtinAllFields.EF.Op.Witt p, ι (algebraMap _ (𝕆 R) y) = algebraMap ℂ_[p] C (y : ℂ_[p]) := fun y => by
    rw [← hw]; exact hW y
  obtain ⟨g, f, ext, hg, hj⟩ := ArtinAllFieldsProofs.MildCentre.orderLE_append_mul (M := M) Q root pt hW' anti hi' o o'
  have ext2 := Companions₂.Ext.smul (A := ⟨C.C⟩) ext pt (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) e.1)
  refine ⟨g, _, ext2, hg, ?_⟩
  have hv : (fun χ => ev ι (algebraMap (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) e.1) χ * f χ) = (fun _ => ι e.1) * f := by
    letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
    funext χ; exact congrArg (· * f χ) (ev_algebraMap (p := p) ι e.1 χ)
  rw [hv, Path.jet_mul γ (Torus.holOn_const _) ext.2.1, Path.jet_const]
  intro hd
  exact hj ((((e.isUnit.map ι).map (PowerSeries.C (R := C.C)))).dvd_mul_left.mp hd)
end ArtinAllFieldsProofs.MildCentre
