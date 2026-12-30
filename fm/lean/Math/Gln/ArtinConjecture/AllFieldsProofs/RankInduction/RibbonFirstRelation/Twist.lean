import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonJetWeight
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble IsLocalRing Polynomial

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ}

def unshiftedHeckeCoord {R : Type} [CommRing R] (P : Dat F n R) : TCo F n → R
  | .par .w => P.w
  | .par (.δ v g i) => P.δ v g i
  | .η v i => P.η v i
  | .a v i => P.a v i

theorem map_heckeCoord {R R' : Type} [CommRing R] [CommRing R'] (P : Dat F n R) (f : R → R') (x : TCo F n) :
    f (unshiftedHeckeCoord P x) = unshiftedHeckeCoord (P.map f) x := by
  rcases x with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩ <;> rfl

theorem heckeCoord_twist_sum {R ι : Type} [CommRing R] (P : Dat F n R) (s : Finset ι) (c : ι → R) (ψ : ι → F.G → R) (x : TCo F n) :
    unshiftedHeckeCoord (P.tw (∑ i ∈ s, c i • ψ i)) x = ∑ i ∈ s, c i * unshiftedHeckeCoord (P.tw (ψ i)) x := by
  rcases x with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · simp [unshiftedHeckeCoord, Dat.tw, Par.tw]
  · simp [unshiftedHeckeCoord, Dat.tw, Par.tw, Finset.sum_apply, Finset.sum_mul, mul_assoc]
  · simp [unshiftedHeckeCoord, Dat.tw, twChart, Finset.sum_apply, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_add,
      Finset.sum_add_distrib, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_smul]
  · simp [unshiftedHeckeCoord, Dat.tw, Finset.sum_apply, Finset.sum_mul, mul_assoc]

theorem map_twist_heckeData {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (ψ : F.G → R) (P : Dat F n R) :
    (P.tw ψ).map f = (P.map f).tw (f ∘ ψ) := by
  apply Dat.ext
  · simp [Dat.tw, Par.tw, Dat.map, Par.map]
  · funext v g i; simp [Dat.tw, Par.tw, Dat.map, Par.map]
  · funext v i
    simp only [Dat.map_η, Dat.tw, twChart, Function.comp_apply]
    rw [← Polynomial.coeff_map]
    simp [Polynomial.map_sub, Polynomial.map_smul, ← Polynomial.derivative_map, Summands₂.map_poly]
    rfl
  · funext v i
    simp only [Dat.map_a, Dat.tw, Function.comp_apply, map_mul]
    rw [← Polynomial.coeff_map, Summands₂.Q_map]
    simp [Polynomial.map_sub, Polynomial.derivative_map]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ}

theorem tan_one {R B : Type} [CommRing R] [Algebra O R] [CommRing B] [Algebra O B] {f : R →ₐ[O] B} {s : Set R}
    {d : R →ₗ[O] B} (hd : d ∈ Tan f s) : d 1 = 0 := by
  have e := hd.1 1 1
  rw [mul_one, _root_.map_one f, one_mul] at e
  simpa using e

omit [IsScal p O] in
theorem der_X {B : Type} [CommRing B] [Algebra O B] {f : 𝕋 O F n →ₐ[O] B} {s : Set (𝕋 O F n)} {d : 𝕋 O F n →ₗ[O] B}
    (hd : d ∈ Tan f s) (x : TCo F n) : d (Ser.X O x) = unshiftedHeckeCoord ((uT O F n).map d) x := by
  rcases x with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · rfl
  · show d (Ser.X O _) = d (1 + Ser.X O _)
    rw [map_add, tan_one hd, zero_add]
  · rfl
  · rfl

theorem exists_tangent_map_eq_twist (ψ : F.G → 𝕋 O F n) :
    ∃ d ∈ Tan (AlgHom.id O (𝕋 O F n)) ∅, (uT O F n).map d = (uT O F n).tw ψ := by
  obtain ⟨d, hd, e⟩ := Ser.exists_tan (AlgHom.id O (𝕋 O F n)) (unshiftedHeckeCoord ((uT O F n).tw ψ))
  refine ⟨d, hd, ?_⟩
  have hX : ∀ x, unshiftedHeckeCoord ((uT O F n).map d) x = unshiftedHeckeCoord ((uT O F n).tw ψ) x := fun x => (der_X hd x).symm.trans (e x)
  apply Dat.ext
  · exact hX (.par .w)
  · funext v g i; exact hX (.par (.δ v g i))
  · funext v i; exact hX (.η v i)
  · funext v i; exact hX (.a v i)
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem comb {k : ℕ} {B : Type} [CommRing B] [IsLocalRing B] [Algebra O B] [AnalyticLocalRing O B] (f : 𝒰 O D.K k →ₐ[O] B)
    [IsLocalHom (f.comp (data O D.K k))] {s : Set (𝒰 O D.K k)} {δ : 𝒰 O D.K k →ₗ[O] B} (hδ : δ ∈ Tan f s)
    {ψ : D.K.G → B} (hψ : (uS O D.K k).map δ = ((uS O D.K k).map f).tw ψ) {ι : Type} (t : Finset ι) (c : ι → B)
    (ξ : ι → D.K.G → O) (T : ι → 𝕋 O D.K k →ₗ[O] 𝕋 O D.K k) (hT : ∀ i, T i ∈ Tan (AlgHom.id O (𝕋 O D.K k)) ∅)
    (eT : ∀ i, (uT O D.K k).map (T i) = (uT O D.K k).tw (algebraMap O _ ∘ ξ i))
    (hsum : ψ = ∑ i ∈ t, c i • (algebraMap O B ∘ ξ i)) (x : 𝕋 O D.K k) :
    δ (data O D.K k x) = ∑ i ∈ t, c i * f (data O D.K k (T i x)) := by
  let g : 𝕋 O D.K k →ₐ[O] B := f.comp (data O D.K k)
  let L1 : 𝕋 O D.K k →ₗ[O] B := δ ∘ₗ (data O D.K k).toLinearMap
  let L2 : 𝕋 O D.K k →ₗ[O] B := ∑ i ∈ t, c i • (g.toLinearMap ∘ₗ T i)
  have h1 : L1 ∈ Tan g ∅ := ⟨fun a b => by simp [L1, g, hδ.1], fun a h => h.elim⟩
  have hTi : ∀ i, g.toLinearMap ∘ₗ T i ∈ Tan g ∅ := fun i =>
    ⟨fun a b => by simp [g, (hT i).1 a b], fun a h => h.elim⟩
  have h2 : L2 ∈ Tan g ∅ := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hTi i)
  have e1 : (uT O D.K k).map L1 = ((uS O D.K k).dat.map f).tw ψ := by
    rw [← dat_tw hδ hψ, ← map_data]; rfl
  have hi : ∀ i y, g (T i (Ser.X O y)) = unshiftedHeckeCoord (((uS O D.K k).dat.map f).tw (algebraMap O B ∘ ξ i)) y := by
    intro i y
    have := map_twist_heckeData g.toRingHom (algebraMap O _ ∘ ξ i) (uT O D.K k)
    have hg : (g.toRingHom : 𝕋 O D.K k → B) ∘ (algebraMap O _ ∘ ξ i) = algebraMap O B ∘ ξ i := by
      funext z; simp [g]
    rw [hg] at this
    have hm : (uT O D.K k).map g.toRingHom = (uS O D.K k).dat.map f := by rw [← map_data]; rfl
    rw [hm] at this
    calc g (T i (Ser.X O y)) = unshiftedHeckeCoord (((uT O D.K k).tw (algebraMap O _ ∘ ξ i)).map g) y := by
          rw [der_X (hT i) y, eT i]; exact map_heckeCoord _ _ _
      _ = unshiftedHeckeCoord (((uS O D.K k).dat.map f).tw (algebraMap O B ∘ ξ i)) y := congrArg (unshiftedHeckeCoord · y) this
  have key : L1 = L2 := by
    refine Ser.tan_ext g h1 h2 fun y => ?_
    rw [der_X h1, e1, hsum, heckeCoord_twist_sum]
    simp only [L2, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
      AlgHom.toLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact (hi i y).symm
  have := LinearMap.congr_fun key x
  simpa [L1, L2, g, LinearMap.sum_apply] using this
end

end ArtinAllFieldsProofs.RibbonJetWeight
