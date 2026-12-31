import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.Retraction
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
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


omit [Algebra (Z2 p) R] [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] [NeZero N] [NeZero N'] in
theorem collisionCount_append (w : Fin N → ℤ) (w' : Fin N' → ℤ) : collisionCount t m (Fin.append w w') = collisionCount t m w + collisionCount t m w' := by
  unfold collisionCount
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem Retr.ext_mul {k₀ : Type} [Field k₀] [NumberField k₀] (Q : L.Op.Quad p k₀ 𝔈) (root : ∃ ζ : u.K, IsPrimitiveRoot ζ p) (r : Retr 𝒯 X T)
    (anti : StrictAnti (Fin.append w w')) {Θ Θ' κ : MC.𝔸 R T.LevelClassGroup} {e : (𝕆 R)ˣ}
    (hκ : ∀ μ, Iwasawa.push _ r.φ κ = e.1 • 𝒯.an.atInf μ (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
      (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det)
    (x : Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ))) (x' : Nonempty (𝒯.an.Ext M t (An.ref R w') (Iwasawa.push _ r.φ Θ'))) :
    Nonempty (𝒯.an.Ext M t (An.ref R (Fin.append w w')) (Iwasawa.push _ r.φ (κ * Θ * Θ'))) := by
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
  exact ⟨P⟩

theorem mild_mul {k₀ : Type} [Field k₀] [NumberField k₀] (Q : L.Op.Quad p k₀ 𝔈) (root : ∃ ζ : u.K, IsPrimitiveRoot ζ p) {S : F.Lev}
    (anti : StrictAnti (Fin.append w w')) {ι : 𝕆 R →+* C} (pt : IsPt p ι) (hW : ∀ y : L.Op.Witt p, restrictToBase ι (algebraMap _ R y) = algebraMap ℂ_[p] C (y : ℂ_[p]))
    {Θ Θ' κ : ∀ T : F.Lev, MC.𝔸 R T.LevelClassGroup}
    (hκ : ∀ T, S.DeepLE T → ∀ r : Retr 𝒯 X T, ∃ e : (𝕆 R)ˣ, ∀ μ, Iwasawa.push _ r.φ (κ T) = e.1 • 𝒯.an.atInf μ (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
      (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det)
    (x : ∀ T, S.DeepLE T → ∀ r : Retr 𝒯 X T, Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ (Θ T))))
    (x' : ∀ T, S.DeepLE T → ∀ r : Retr 𝒯 X T, Nonempty (𝒯.an.Ext M t (An.ref R w') (Iwasawa.push _ r.φ (Θ' T))))
    {ω ω' : 𝕆 R} (h : Mild t S M w ω (fun T (r : Retr 𝒯 X T) => r.edge t M w (Θ T)) ι) (h' : Mild t S M w' ω' (fun T (r : Retr 𝒯 X T) => r.edge t M w' (Θ' T)) ι) :
    Mild t S M (Fin.append w w') (ω * ω') (fun T (r : Retr 𝒯 X T) => r.edge t M (Fin.append w w') (κ T * Θ T * Θ' T)) ι := by
  intro m hi np γ
  have hi₁ : High t m w := fun σ hσ i => by simpa only [Fin.append_left] using hi σ hσ (Fin.castAdd N' i)
  have hi₂ : High t m w' := fun σ hσ i => by simpa only [Fin.append_right] using hi σ hσ (Fin.natAdd N i)
  filter_upwards [eventually_deepLE_mods (X := X) (S := S) (Q := S), h m hi₁ np γ, h' m hi₂ np γ] with T dp o o'
  filter_upwards [o, o'] with r a b
  obtain ⟨e, he⟩ := hκ T dp r.1
  rw [collisionCount_append]
  exact (Retr.orderLE_mul_retraction Q root r.1 anti hi₂ pt hW he (x T dp r.1) (x' T dp r.1) a b).2

omit [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] in
theorem orderLE_unit_mul {ι : 𝕆 R →+* C} (pt : IsPt p ι) {θ : 𝒯.E.𝔸 (𝕆 R)} {e : Iwasawa (𝕆 R) 𝒯.G} (he : IsUnit e) {ω : 𝕆 R}
    {γ : Path 𝒯 t C m} {k : ℕ} (o : HasOrderLEAlong M w ω θ ι γ k) : HasOrderLEAlong M w ω (algebraMap _ (𝒯.E.𝔸 (𝕆 R)) e * θ) ι γ k := by
  obtain ⟨g, f, ext, hg, hj⟩ := o
  refine ⟨g, _, Companions₂.Ext.smul (A := ⟨C.C⟩) ext pt e, hg, ?_⟩
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  have hm : (fun χ => ev ι e χ * f χ) = ev ι e * f := rfl
  rw [hm, Path.jet_mul γ (Torus.holOn_ev pt.point e) ext.2.1]
  intro hd
  apply hj
  have hu : IsUnit (γ.jet (ev ι e)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Path.jet_zero γ (Torus.holOn_ev pt.point e)]
    exact he.map (pt.point.evHom γ.χ)
  exact hu.dvd_mul_left.mp hd

omit [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] in
theorem mild_of_unit {S : F.Lev} {ι : 𝕆 R →+* C} (pt : IsPt p ι) {ω : 𝕆 R} {θ θ' : ∀ T, Retr 𝒯 X T → 𝒯.E.𝔸 (𝕆 R)} (h : Mild t S M w ω θ ι)
    (e : ∀ T, S.DeepLE T → ∀ r, ∃ a : Iwasawa (𝕆 R) 𝒯.G, IsUnit a ∧ θ' T r = algebraMap _ _ a * θ T r) : Mild t S M w ω θ' ι := by
  intro m hi np γ
  filter_upwards [eventually_deepLE_mods (X := X) (S := S) (Q := S), h m hi np γ] with T dp o
  filter_upwards [o] with r a
  obtain ⟨b, hb, eq⟩ := e T dp r.1
  rw [eq]
  exact orderLE_unit_mul pt hb a

omit [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R] [NeZero N'] in
theorem Retr.edge_smul (r : Retr 𝒯 X T) (anti : StrictAnti w) {Θ : MC.𝔸 R T.LevelClassGroup} (c : 𝕆 R)
    (x : Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ))) :
    Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ (c • Θ))) ∧
      r.edge t M w (c • Θ) = algebraMap (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E.𝔸 (𝕆 R)) (algebraMap (𝕆 R) _ c) * r.edge t M w Θ := by
  obtain ⟨⟨m₀, θ₀, u₀, un₀, su₀, ve₀, eq₀⟩⟩ := x
  let x₀ : 𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ) := ⟨m₀, θ₀, u₀, un₀, su₀, ve₀, eq₀⟩
  let P : 𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ (c • Θ)) := ⟨m₀, m₀.away c * θ₀, u₀, un₀, su₀, ve₀, by
    rw [map_smul, eq₀, map_mul, m₀.mc_away 𝒯.an.d_eq, Algebra.smul_def]; ring⟩
  refine ⟨⟨P⟩, ?_⟩
  rw [Retr.edge_of_ext r anti P, Retr.edge_of_ext r anti x₀]
  show Edge.map 𝒯.hom (RingHom.id _) (m₀.edge (m₀.away c * θ₀)) = _
  rw [map_mul, map_mul, m₀.edge_away 𝒯.an.d_eq, IsScalarTower.algebraMap_apply (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (Edge.𝔸 (𝕆 R) 𝒯.E₀),
    Edge.map_algebraMap]
  simp only [Iwasawa.mapCoeff_algebraMap, AlgHom.commutes, RingHom.id_apply]
  rfl

omit [ArtinAllFields.EF.Op.Agree p R] [B.Over F.G] in
theorem hκ_of_exists (r : Retr 𝒯 X T) {κ : MC.𝔸 R T.LevelClassGroup}
    (h : ∃ (μ₀ : An.Two.Maps 𝒯.an.E R 𝒯.an.d) (e : (𝕆 R)ˣ), Iwasawa.push _ r.φ κ = e.1 • 𝒯.an.atInf μ₀ (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
      (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det) :
    ∃ e : (𝕆 R)ˣ, ∀ μ, Iwasawa.push _ r.φ κ = e.1 • 𝒯.an.atInf μ (ArtinAllFields.EF.Op.kappa M t N N' 𝒯.S₀ R)
      (fun z => An.ref R w (Vec.cen N M z.1) * An.ref R w' (Vec.cen N' M z.2)) fun z => (Vec.cen N M z.1).det * (Vec.cen N' M z.2).det := by
  obtain ⟨μ₀, e, he⟩ := h
  exact ⟨e, fun μ => by rw [he, An.ContinuationRules.maps_eq μ₀ μ]⟩

end ArtinAllFieldsProofs.MildCentre
