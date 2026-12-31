import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.CayleyHamiltonRankFour
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.UnipotentFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.SphericalInertiaTraces
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
structure Hyp : Prop where
  ext : Ext
  sep : Sep
  spl : Spl
  srj : SurjectiveOfResidualTraceNe
  gf : GaloisFamilyExists
  adm : AdmEx
  classFieldTheory₆ : RayClassGaloisCharacters
  conj : ConjugationActionOnPlaces
  galoisProperty : GalP
  eps : CyclotomicCharacterLocallyConstant
  frob : CharacterValuesAtFrobenius₂
  inert : InertV
  ram : RamEx
  traceInertiaInvariant₂ : TraceInertiaInvariant
  traceOneEqFour₂ : TraceOneEqFour
  exs : ExS

variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

def aI (c : Pc D E') (i : GeometricFrobeniusDensity.Index F) : c.T.R :=
  if i.2.2.2 then c.ev (D.t i.1) ^ 2 - 2 * (qw i.1 : c.T.R) else c.ev (D.t i.1)
def bI (c : Pc D E') (i : GeometricFrobeniusDensity.Index F) : c.T.R :=
  if i.2.2.2 then c.ev (D.t (cP (E := F) i.1)) ^ 2 - 2 * (qw i.1 : c.T.R) else c.ev (D.t (cP (E := F) i.1))

theorem isHom_conjugateTwist (hC : ConjugationActionOnPlaces) {A : Type} [CommRing A] {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F)
    {Θ e : G → Aˣ} (hΘ : IsHom (Gal F) Θ) (he : IsHom (Gal F) e) : IsHom (Gal F) (cjT s Θ e) := by
  intro a ha b hb
  have h1 := (hC F s hs hs').1
  simp only [cjT]
  have : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
  rw [this, hΘ _ (h1 a ha) _ (h1 b hb), he a ha b hb, mul_inv, mul_mul_mul_comm]

theorem lc_conj (hC : ConjugationActionOnPlaces) {A : Type} {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {f : G → A}
    (hf : LcOn (Gal F) f) : LcOn (Gal F) fun g => f (s * g * s⁻¹) := by
  obtain ⟨N, fN, nr, hN⟩ := LocalGlobalTorsion.LocallyConstantGluing₂.lcNorm hf
  refine ⟨N, fN, fun g hg u hu hu' => ?_⟩
  have h1 := (hC F s hs hs').1
  have : s * (g * u) * s⁻¹ = (s * g * s⁻¹) * (s * u * s⁻¹) := by group
  simp only
  rw [this]
  exact hN _ (h1 g hg) _ (h1 u hu) (nr s u hu')

theorem lc_e (hε : CyclotomicCharacterLocallyConstant) {T : CompleteNoetherianLocalAlgebra E'} (fin : Finite T.R) {e : G → T.Rˣ} (hm : IsInvSqCyclotomic E' e) : LcOn (Gal F) e := by
  obtain ⟨N, fN, hN⟩ := (hε l E' T (Gal F) fin).2.2
  refine ⟨N, fN, fun g hg u hu hu' => ?_⟩
  have h := hN g hg u hu hu'
  simp only at h
  have a1 := hm (g * u)
  have a2 := hm g
  rw [h] at a1
  apply Units.ext
  linear_combination (↑(e g) : T.R) * a1 - (↑(e (g * u)) : T.R) * a2

theorem locallyConstantOn_conjugateTwist (H : Hyp) {T : CompleteNoetherianLocalAlgebra E'} (fin : Finite T.R) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F)
    {Θ e : G → T.Rˣ} (hΘ : LcOn (Gal F) Θ) (hm : IsInvSqCyclotomic E' e) : LcOn (Gal F) (cjT s Θ e) :=
  LocalGlobalTorsion.LocallyConstantGluing₂.lcMap (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair (lc_e H.eps fin hm) (lc_conj H.conj hs hs' hΘ)) fun p => p.1 * p.2⁻¹

theorem quad_coeff {A : Type} [CommRing A] (a b c d : A) :
    ((Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C d)).coeff 3 = -(a + c) ∧
    ((Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C d)).coeff 2 = b + d + a * c := by
  have e : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C d) =
      Polynomial.X ^ 4 + Polynomial.C (-(a + c)) * Polynomial.X ^ 3 +
      Polynomial.C (b + d + a * c) * Polynomial.X ^ 2 + Polynomial.C (-(a * d + b * c)) * Polynomial.X +
      Polynomial.C (b * d) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [e]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  constructor <;> norm_num

theorem runOf (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {θ : RC F (OE E')} {R : Finset (Pl F)} (hA : Adm c X θ R)
    {Θ : G → c.T.Rˣ} {J : Type} {r : J → Rep 4 (Ol l)} {σ : J → D.S →+* Ol l} {t : G → c.T.R}
    (hG : GaloisFamily ι c w₀ X θ R Θ r σ t) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {e : G → c.T.Rˣ}
    (he : IsHom (Gal F) e) (hm : IsInvSqCyclotomic E' e) :
    Run (Gal F) GeometricFrobeniusDensity.indexFrobenius (aI c) (bI c) (GeometricFrobeniusDensity.good D (X ∪ R)) Θ (cjT s Θ e) t := by
  refine ⟨hG.art.2.1, locallyConstantOn_conjugateTwist H hP.pc.fin hs hs' hG.art.2.1 hm, hG.fam.lc, ?_⟩
  rintro ⟨w, P, φ, b⟩ ⟨hw, hc, hO, hφ⟩
  simp only at hw hc hO hφ
  have hw' : w ∉ D.B ∪ X ∪ R := by rwa [Finset.union_assoc]
  have hwR : w ∉ R := fun h => hw' (Finset.mem_union_right _ h)
  have hwB : w ∉ D.B ∪ X := fun h => hw' (Finset.mem_union_left _ h)
  have hcR : cP (E := F) w ∉ R := fun h => hwR (by simpa [cpp] using (hA.cj _ h).1)
  obtain ⟨f1, f2⟩ := hG.frob w hw' hc P φ hO hφ
  obtain ⟨-, q2, q3⟩ := H.frob l ι E E' F D ρb c w₀ X θ Θ s e w P φ hP hG.art hs hs' he hm hwB hc
    (hA.unr w hwR) (hA.unr _ hcR) hO hφ
  have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hT := isHom_conjugateTwist H.conj hs hs' hG.art.1 he
  simp only [Pc.P4, LocalGlobalTorsion.P4] at f1 f2
  rw [(quad_coeff _ _ _ _).1] at f1 f2
  rw [(quad_coeff _ _ _ _).2] at f2
  cases b
  · simp only [GeometricFrobeniusDensity.indexFrobenius, aI, bI, if_false, Bool.false_eq_true]
    rw [q2, q3, f1]
    ring
  · simp only [GeometricFrobeniusDensity.indexFrobenius, aI, bI, if_true]
    rw [hG.art.1 _ hφ' _ hφ', hT _ hφ' _ hφ', Units.val_mul, Units.val_mul, q2, q3, f2]
    simp only [Units.val_pow_eq_pow_val]
    ring

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem run_mono {A I : Type} [CommRing A] {fr : I → G} {a b : I → A} {s s' : Set I} {θ θ' : G → Aˣ} {t : G → A}
    (h : Run (Gal F) fr a b s θ θ' t) (hs : s' ⊆ s) : Run (Gal F) fr a b s' θ θ' t :=
  ⟨h.lθ, h.lθ', h.lt, fun i hi => h.eq i (hs hi)⟩

theorem dense_family_mono {I : Type} {fr : I → G} {s s' : Set I} (h : Dns (Gal F) fr s) (hs : s ⊆ s')
    (h' : ∀ i ∈ s', fr i ∈ Gal F) : Dns (Gal F) fr s' :=
  ⟨h', h.2.trans (closure_mono (Set.image_mono hs))⟩

theorem good_mem {Z : Finset (Pl F)} {i : GeometricFrobeniusDensity.Index F} (h : i ∈ GeometricFrobeniusDensity.good D Z) : GeometricFrobeniusDensity.indexFrobenius i ∈ Gal F :=
  GeometricFrobeniusDensity.indexFrobenius_mem_gal h

theorem good_mono {Z Z' : Finset (Pl F)} (h : Z ⊆ Z') : GeometricFrobeniusDensity.good D Z' ⊆ GeometricFrobeniusDensity.good D Z :=
  fun _ hi => ⟨fun hm => hi.1 (Finset.union_subset_union (le_refl _) h hm), hi.2⟩

theorem exE (H : Hyp) {T : CompleteNoetherianLocalAlgebra E'} (fin : Finite T.R) : ∃ e : G → T.Rˣ, IsHom (Gal F) e ∧ IsInvSqCyclotomic E' e := by
  obtain ⟨hu, hmul, -⟩ := H.eps l E' T (Gal F) fin
  let u : G → T.Rˣ := fun g => Units.map (algebraMap (OE E') T.R).toMonoidHom (hu g).unit
  have uv : ∀ g, (u g : T.R) = algebraMap (OE E') T.R (PolarisedDeformation.integralCyclotomicChar E' g) := fun g => rfl
  refine ⟨fun g => (u g)⁻¹ ^ 2, fun a _ b _ => ?_, fun g => ?_⟩
  · have : u (a * b) = u a * u b := Units.ext (by simp only [Units.val_mul, uv, hmul, map_mul])
    show (u (a * b))⁻¹ ^ 2 = (u a)⁻¹ ^ 2 * (u b)⁻¹ ^ 2
    rw [this, mul_inv, mul_pow]
  · simp only [Units.val_pow_eq_pow_val, ← uv]
    rw [← mul_pow, Units.inv_mul, one_pow]

theorem runInv (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {θ : RC F (OE E')} {R : Finset (Pl F)} (hA : Adm c X θ R)
    {Θ : G → c.T.Rˣ} {J : Type} {r : J → Rep 4 (Ol l)} {σ : J → D.S →+* Ol l} {t : G → c.T.R}
    (hG : GaloisFamily ι c w₀ X θ R Θ r σ t) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {e : G → c.T.Rˣ}
    (he : IsHom (Gal F) e) (hm : IsInvSqCyclotomic E' e) (S : Set (Pl F))
    (hS : ∀ v ∈ S, v ∉ D.Y ∪ X ∪ R ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v) :
    IsRightInvariantOn (Gal F) (Nin F S) Θ ∧ IsRightInvariantOn (Gal F) (Nin F S) (cjT s Θ e) ∧ IsRightInvariantOn (Gal F) (Nin F S) t := by
  have key : ∀ v ∈ S, ∀ P, TameTaylorWilesSystems.Ov v P → ∀ n ∈ Ine P ⊓ Gal F, Θ n = 1 ∧ cjT s Θ e n = 1 := by
    intro v hv P hO n hn
    obtain ⟨h1, h2, h3, h4⟩ := hS v hv
    have hvR : v ∉ R := fun h => h1 (Finset.mem_union_right _ h)
    have hvX : v ∉ X := fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hcR : cP (E := F) v ∉ R := fun h => hvR (by simpa [cpp] using (hA.cj _ h).1)
    obtain ⟨k1, k2, -, k4⟩ := H.inert l ι E E' F D ρb c w₀ X θ Θ s e v P n hP hG.art hs hs' he hm hvX h2 h3 h4 hO hn
    refine ⟨Units.ext ?_, k4 (hA.unr _ hcR)⟩
    rw [k2, hA.unr v hvR _ k1]
    simp
  refine ⟨invariant_of_hom_trivial_on_inertia S Θ hG.art.1 fun v hv P hO n hn => (key v hv P hO n hn).1,
    invariant_of_hom_trivial_on_inertia S _ (isHom_conjugateTwist H.conj hs hs' hG.art.1 he) fun v hv P hO n hn => (key v hv P hO n hn).2,
    invariant_of_inertia_generators S t fun v hv P hO n hn g hg => ?_⟩
  exact H.traceInertiaInvariant₂ l ι E E' F D ρb c w₀ X θ R Θ J r σ t v P n g hP hG (hS v hv).1 (hS v hv).2.1 (hS v hv).2.2.1 hO hn hg

theorem unitDet (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {θ : RC F (OE E')} {R : Finset (Pl F)} (hA : Adm c X θ R)
    {q : Pl F} (hq : q ∈ R) (hr : ¬ θ.Unr q) (hr' : θ.Unr (cP (E := F) q))
    {Θ₀ Θ₁ : G → c.T.Rˣ} (h0 : IsArtinGaloisCharacter F Θ₀ (c.eta θ)) (h1 : IsArtinGaloisCharacter F Θ₁ (c.eta θ.sq)) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F))
    (hs' : s ∉ Gal F) {e : G → c.T.Rˣ} (he : IsHom (Gal F) e) (hm : IsInvSqCyclotomic E' e) :
    ∀ g ∈ Gal F, ∃ n ∈ Nin F R, IsUnit (((Θ₀ (g * n) * cjT s Θ₁ e (g * n) : c.T.Rˣ) : c.T.R) -
      ((Θ₁ (g * n) * cjT s Θ₀ e (g * n) : c.T.Rˣ) : c.T.R)) := by
  obtain ⟨hcR, hc, hl, hqX⟩ := hA.cj q hq
  have hcl : cP (E := F) q ∉ UnitaryTraceFormula.ovP F l := (hA.cj _ hcR).2.2.1
  obtain ⟨P, τ, N, ζ, hO, hτ, hN1, hN2, hpr, hval⟩ := H.ram l E' F θ q hA.ord hr hl
  obtain ⟨k1, v0, -, c0⟩ := H.inert l ι E E' F D ρb c w₀ X θ Θ₀ s e q P τ hP h0 hs hs' he hm hqX hl hcl hc hO hτ
  obtain ⟨-, v1, -, c1⟩ := H.inert l ι E E' F D ρb c w₀ X θ.sq Θ₁ s e q P τ hP h1 hs hs' he hm hqX hl hcl hc hO hτ
  rw [sq_loc] at v1
  have c0 := c0 hr'
  have c1 := c1 (sq_unr hr')
  have hT0 := isHom_conjugateTwist H.conj hs hs' h0.1 he
  have hT1 := isHom_conjugateTwist H.conj hs hs' h1.1 he
  set z : c.T.R := algebraMap (OE E') c.T.R ζ with hz
  have zv0 : (Θ₀ τ : c.T.R) = z := by rw [v0, hval]
  have zv1 : (Θ₁ τ : c.T.R) = z ^ 2 := by rw [v1]; simp [Units.val_pow_eq_pow_val, hval, hz]
  have zu : IsUnit (z - 1) := by
    have := (RankFourTraceIdentities.unit_root (E := E') hpr hN1 hN2).map (algebraMap (OE E') c.T.R)
    simpa [hz] using this
  have zz : IsUnit z := (hpr.isUnit (by omega)).map _
  intro g hg
  set A : c.T.R := (Θ₀ g : c.T.R) * (cjT s Θ₁ e g : c.T.R)
  set B : c.T.R := (Θ₁ g : c.T.R) * (cjT s Θ₀ e g : c.T.R)
  have hB : IsUnit B := (Units.isUnit _).mul (Units.isUnit _)
  by_cases hu : IsUnit (A - B)
  · exact ⟨1, one_mem _, by simpa [A, B] using hu⟩
  · refine ⟨τ, gen_mem hq hO hτ, ?_⟩
    have e1 : (((Θ₀ (g * τ) * cjT s Θ₁ e (g * τ) : c.T.Rˣ) : c.T.R) -
        ((Θ₁ (g * τ) * cjT s Θ₀ e (g * τ) : c.T.Rˣ) : c.T.R)) = z * (A - z * B) := by
      rw [h0.1 g hg τ hτ.2, h1.1 g hg τ hτ.2, hT0 g hg τ hτ.2, hT1 g hg τ hτ.2, c0, c1]
      simp only [Units.val_mul, Units.val_one, zv0, zv1, A, B]
      ring
    rw [e1]
    refine zz.mul ?_
    by_contra hv
    have m1 : A - B ∈ maximalIdeal c.T.R := hu
    have m2 : A - z * B ∈ maximalIdeal c.T.R := hv
    have m3 : (z - 1) * B ∈ maximalIdeal c.T.R := by
      have := (maximalIdeal c.T.R).sub_mem m1 m2
      rwa [show A - B - (A - z * B) = (z - 1) * B by ring] at this
    exact m3 (zu.mul hB)

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

structure SepOut (ι : Ql l ≃+* ℂ) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (a₀ b₀ : G → c.T.R)
    (Z : Finset (Pl F)) : Prop where
  la : LcOn (Gal F) a₀
  lb : LcOn (Gal F) b₀
  inv : ∀ v, v ∉ D.Y ∪ X ∪ Z → v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ≠ v →
    IsRightInvariantOn (Gal F) (Nin F {v, cP (E := F) v}) a₀ ∧ IsRightInvariantOn (Gal F) (Nin F {v, cP (E := F) v}) b₀
  run : ∀ (θ : RC F (OE E')) (R : Finset (Pl F)) (Θ : G → c.T.Rˣ) (J : Type) (r : J → Rep 4 (Ol l))
    (σ : J → D.S →+* Ol l) (t : G → c.T.R) (s : G) (e : G → c.T.Rˣ), Adm c X θ R → Disjoint R Z →
    GaloisFamily ι c w₀ X θ R Θ r σ t → s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e →
    ∀ g ∈ Gal F, t g = Θ g * a₀ g + cjT s Θ e g * b₀ g

theorem pair_hypotheses_of_piece (hP : PieceHypotheses ι ρb c w₀ X) {Z R : Finset (Pl F)} (hZ : ∀ w ∈ Z, cP (E := F) w ∈ Z) (hR : R ⊆ Z)
    {v : Pl F} (hv : v ∉ D.Y ∪ X ∪ Z) (hl1 : v ∉ UnitaryTraceFormula.ovP F l) (hl2 : cP (E := F) v ∉ UnitaryTraceFormula.ovP F l)
    (hc : cP (E := F) v ≠ v) : ∀ u ∈ ({v, cP (E := F) v} : Set (Pl F)),
      u ∉ D.Y ∪ X ∪ R ∧ u ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) u ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) u ≠ u := by
  have h1 : ∀ u, u ∉ D.Y ∪ X ∪ Z → u ∉ D.Y ∪ X ∪ R := fun u hu hm => hu (by
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hR h))
  have h2 : cP (E := F) v ∉ D.Y ∪ X ∪ Z := fun hm => hv (by
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (by simpa [cpp] using (hP.ok.cj.2 _ h).1))
    · exact Or.inl (Or.inr (by simpa [cpp] using hP.xc _ h))
    · exact Or.inr (by simpa [cpp] using hZ _ h))
  rintro u (rfl | rfl)
  · exact ⟨h1 _ hv, hl1, hl2, hc⟩
  · refine ⟨h1 _ h2, hl2, by rwa [cpp], ?_⟩
    rw [cpp]; exact hc.symm

theorem base (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) (Av : Finset (Pl F)) :
    ∃ (a₀ b₀ : G → c.T.R) (Z : Finset (Pl F)), SepOut ι c w₀ X a₀ b₀ Z ∧ Disjoint Z Av ∧
      (∀ w ∈ Z, w ∉ D.B ∪ X) ∧ (∀ w ∈ Z, cP (E := F) w ∈ Z) := by
  have hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F := hP.res.bs.2.2
  obtain ⟨s, hs, hs'⟩ := H.exs F
  obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
  obtain ⟨θ₁, R₁, q₁, -, hR₁, hq₁, hq₁', hr₁, hr₁', hA₁, hA₁'⟩ := H.adm l ι E E' F D ρb c w₀ X ∅ (Av ∪ D.B ∪ X)
    (fun _ _ => 1) hP (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
  have o₁ : ∀ w ∈ R₁, w ∉ Av ∪ D.B ∪ X := fun w hw hm => by simpa using hR₁ w hw hm
  obtain ⟨θ₂, R₂, q₂, -, hR₂, hq₂, hq₂', hr₂, hr₂', hA₂, hA₂'⟩ := H.adm l ι E E' F D ρb c w₀ X ∅
    (Av ∪ D.B ∪ X ∪ R₁) (fun _ _ => 1) hP (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
  have o₂ : ∀ w ∈ R₂, w ∉ Av ∪ D.B ∪ X ∪ R₁ := fun w hw hm => by simpa using hR₂ w hw hm
  obtain ⟨Θa, Ja, ra, σa, ta, ga⟩ := H.gf l ι E E' F D ρb c w₀ X θ₁ R₁ hP (hP.lft θ₁ R₁ hA₁)
  obtain ⟨Θb, Jb, rb, σb, tb, gb⟩ := H.gf l ι E E' F D ρb c w₀ X θ₁.sq R₁ hP (hP.lft _ R₁ hA₁')
  obtain ⟨Θc, Jc, rc, σc, tc, gc⟩ := H.gf l ι E E' F D ρb c w₀ X θ₂ R₂ hP (hP.lft θ₂ R₂ hA₂)
  obtain ⟨Θd, Jd, rd, σd, td, gd⟩ := H.gf l ι E E' F D ρb c w₀ X θ₂.sq R₂ hP (hP.lft _ R₂ hA₂')
  set Z := R₁ ∪ R₂ with hZ
  have s1 : R₁ ⊆ Z := Finset.subset_union_left
  have s2 : R₂ ⊆ Z := Finset.subset_union_right
  have hBX : ∀ w ∈ Z, w ∉ D.B ∪ X := by
    intro w hw hm
    rcases Finset.mem_union.1 hw with h | h
    · exact o₁ w h (by simp only [Finset.mem_union] at hm ⊢; tauto)
    · exact o₂ w h (by simp only [Finset.mem_union] at hm ⊢; tauto)
  have hZc : ∀ w ∈ Z, cP (E := F) w ∈ Z := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact s1 (hA₁.cj w h).1
    · exact s2 (hA₂.cj w h).1
  have hdis : Disjoint Z Av := by
    rw [Finset.disjoint_left]
    intro w hw hm
    rcases Finset.mem_union.1 hw with h | h
    · exact o₁ w h (by simp [hm])
    · exact o₂ w h (by simp [hm])
  have hYB : D.Y ⊆ D.B := hP.ok.sub.2.1
  have p12 : ∀ v ∈ R₂, v ∉ D.Y ∪ X ∪ R₁ ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v :=
    fun v hv => by
    refine ⟨fun hm => ?_, (hA₂.cj v hv).2.2.1, (hA₂.cj _ (hA₂.cj v hv).1).2.2.1, (hA₂.cj v hv).2.1⟩
    simp only [Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · exact o₂ v hv (by simp [hYB h])
    · exact o₂ v hv (by simp [h])
    · exact o₂ v hv (by simp [h])
  have p21 : ∀ v ∈ R₁, v ∉ D.Y ∪ X ∪ R₂ ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v :=
    fun v hv => by
    refine ⟨fun hm => ?_, (hA₁.cj v hv).2.2.1, (hA₁.cj _ (hA₁.cj v hv).1).2.2.1, (hA₁.cj v hv).2.1⟩
    simp only [Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · exact o₁ v hv (by simp [hYB h])
    · exact o₁ v hv (by simp [h])
    · exact o₂ v h (by simp [hv])
  have iA := runInv H hP hA₁ ga hs hs' he hm R₂ p12
  have iB := runInv H hP hA₁' gb hs hs' he hm R₂ p12
  have iC := runInv H hP hA₂ gc hs hs' he hm R₁ p21
  have iD := runInv H hP hA₂' gd hs hs' he hm R₁ p21
  have rA := run_mono (runOf H hP hA₁ ga hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s1))
  have rB := run_mono (runOf H hP hA₁' gb hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s1))
  have rC := run_mono (runOf H hP hA₂ gc hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s2))
  have rD := run_mono (runOf H hP hA₂' gd hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s2))
  have d1 := unitDet H hP hA₁ hq₁ hr₁ hr₁' ga.art gb.art hs hs' he hm
  have d2 := unitDet H hP hA₂ hq₂ hr₂ hr₂' gc.art gd.art hs hs' he hm
  obtain ⟨a₀, b₀, la, lb, hN, hl⟩ := H.sep F c.T.R (GeometricFrobeniusDensity.Index F) GeometricFrobeniusDensity.indexFrobenius (aI c) (bI c)
    (fun _ => GeometricFrobeniusDensity.good D (X ∪ Z)) ![Θa, Θb, Θc, Θd] ![cjT s Θa e, cjT s Θb e, cjT s Θc e, cjT s Θd e]
    ![ta, tb, tc, td] (Nin F R₁) (Nin F R₂) inferInstance (Nin_le_Gal _) (Nin_le_Gal _) (conj_mem_Nin H.galoisProperty _)
    (conj_mem_Nin H.galoisProperty _) (fun i => by fin_cases i; exacts [rA, rB, rC, rD])
    (dense_family_mono (GeometricFrobeniusDensity.dense_frobenius_good (D := D) hcm (X ∪ Z)) (fun i hi => Set.mem_iInter.2 fun _ => hi)
      fun i hi => good_mem (Set.mem_iInter.1 hi 0))
    (fun i hi => by fin_cases i; exacts [iA, iB, absurd hi (by decide), absurd hi (by decide)])
    (fun i hi => by fin_cases i; exacts [absurd hi (by decide), absurd hi (by decide), iC, iD]) d1 d2
  refine ⟨a₀, b₀, Z, ⟨la, lb, fun v hv hl1 hl2 hc => ?_, ?_⟩, hdis, hBX, hZc⟩
  · have pA := pair_hypotheses_of_piece hP hZc s1 hv hl1 hl2 hc
    have pB := pair_hypotheses_of_piece hP hZc s2 hv hl1 hl2 hc
    refine hN _ (Nin_le_Gal _) (conj_mem_Nin H.galoisProperty _) fun i => ?_
    fin_cases i
    · exact runInv H hP hA₁ ga hs hs' he hm _ pA
    · exact runInv H hP hA₁' gb hs hs' he hm _ pA
    · exact runInv H hP hA₂ gc hs hs' he hm _ pB
    · exact runInv H hP hA₂' gd hs hs' he hm _ pB
  · intro θ R Θ J r σ t s₅ e₅ hA hRZ hG h5 h5' he5 hm5 g hg
    have pR : ∀ v ∈ R₁, v ∉ D.Y ∪ X ∪ R ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v :=
      fun v hv => by
      refine ⟨fun hm => ?_, (hA₁.cj v hv).2.2.1, (hA₁.cj _ (hA₁.cj v hv).1).2.2.1, (hA₁.cj v hv).2.1⟩
      simp only [Finset.mem_union] at hm
      rcases hm with (h | h) | h
      · exact o₁ v hv (by simp [hYB h])
      · exact o₁ v hv (by simp [h])
      · exact Finset.disjoint_left.1 hRZ h (s1 hv)
    obtain ⟨j1, j2, j3⟩ := runInv H hP hA hG h5 h5' he5 hm5 R₁ pR
    refine hl (GeometricFrobeniusDensity.good D (X ∪ R)) Θ (cjT s₅ Θ e₅) t (runOf H hP hA hG h5 h5' he5 hm5) ?_ j1 j2 j3 g hg
    refine dense_family_mono (GeometricFrobeniusDensity.dense_frobenius_good (D := D) hcm (X ∪ (R ∪ Z))) ?_ fun i hi => good_mem hi.1
    intro i hi
    refine ⟨good_mono (Finset.union_subset_union (le_refl X) Finset.subset_union_left) hi, ?_⟩
    simp only [Set.mem_iInter]
    exact fun _ => good_mono (Finset.union_subset_union (le_refl X) Finset.subset_union_right) hi

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem eta_sq (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (y : Fv w) :
    c.eta θ.sq w y = c.eta θ w y * Units.map (algebraMap (OE E') c.T.R).toMonoidHom (θ.loc w y) := by
  simp only [Pc.eta, sq_loc, pow_two, map_mul, mul_assoc]

theorem conj_place_of_not_mem_bad (hP : PieceHypotheses ι ρb c w₀ X) {w : Pl F} (hw : w ∉ D.B ∪ X) : cP (E := F) w ∉ D.B ∪ X := fun hm => hw (by
  simp only [Finset.mem_union] at hm ⊢
  rcases hm with h | h
  · exact Or.inl (by simpa [cpp] using hP.ok.cj.1 _ h)
  · exact Or.inr (by simpa [cpp] using hP.xc _ h))

theorem prescribedChar_pow_53_mul_tame {M : Type} [CommGroup M] {w : Pl F} {u : M} (hu : u ^ 53 = 1) (v : Pl F) :
    (∀ y, chi w u v y ^ 53 = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → chi w u v (y * z) = chi w u v y * chi w u v z) ∧
    ∀ y, Valued.v (y - 1) < 1 → chi w u v y = 1 := by
  refine ⟨fun y => ?_, fun y z hy hz => ?_, fun y hy => ?_⟩
  · unfold chi; split_ifs
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
    · exact one_pow _
  · unfold chi; split_ifs
    · rw [valuationExponent_mul hy hz, zpow_add]
    · exact (mul_one 1).symm
  · unfold chi; split_ifs
    · rw [valExp_eq_zero_of_valued_eq_one (v_one_of hy), zpow_zero]
    · rfl

theorem frobVal (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) {w : Pl F} (hw : w ∉ D.B ∪ X) (hc : cP (E := F) w ≠ w) {P : Ideal Zb} {φ : G}
    (hO : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) :
    a₀ φ⁻¹ = c.ev (D.t w) ∧ a₀ (φ⁻¹ * φ⁻¹) = c.ev (D.t w) ^ 2 - 2 * (qw w : c.T.R) ∧
      b₀ φ⁻¹ = c.ev (D.t (cP (E := F) w)) := by
  obtain ⟨ζ, hζ⟩ := hP.ζ
  have hl : 60 < l := hP.big
  have hζu : IsUnit ζ := hζ.isUnit (by norm_num)
  have hl53 : ¬ l ∣ 53 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  set u : (OE E')ˣ := hζu.unit with hu
  have u53 : u ^ 53 = 1 := Units.ext (by simp [hu, hζ.pow_eq_one])
  have hcw := conj_place_of_not_mem_bad hP hw
  have hlw : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v ∉ D.B ∪ X := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exacts [hw, hcw]
  obtain ⟨s, hs, hs'⟩ := H.exs F
  obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
  obtain ⟨θ, R, -, hloc, hR, -, -, -, -, hA, hA'⟩ := H.adm l ι E E' F D ρb c w₀ X {w, cP (E := F) w}
    (D.B ∪ X ∪ Z ∪ {w, cP (E := F) w}) (chi w u) hP
    (Finset.disjoint_left.2 fun v hv hX => hlw v hv (Finset.mem_union_right _ hX))
    (fun v hv hl' => hlw v hv (Finset.mem_union_left _ (hP.ok.sub.2.2 hl')))
    (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hc
      · rw [cpp]; exact hc.symm)
    (fun v _ => ⟨53, by norm_num, by norm_num, by omega, prescribedChar_pow_53_mul_tame u53 v⟩)
  have lw : ∀ y, y ≠ 0 → θ.loc w y = u ^ vex w y := fun y hy => by
    rw [hloc w (by simp) y hy]; simp [chi]
  have lc : ∀ y, y ≠ 0 → θ.loc (cP (E := F) w) y = 1 := fun y hy => by
    rw [hloc _ (by simp) y hy]; simp [chi, hc]
  have uw : θ.Unr w := fun y hy => by
    have hy0 : y ≠ 0 := fun e => by simp [e] at hy
    rw [lw y hy0, valExp_eq_zero_of_valued_eq_one hy, zpow_zero]
  have uc : θ.Unr (cP (E := F) w) := fun y hy => lc y (fun e => by simp [e] at hy)
  set R' := (R.erase w).erase (cP (E := F) w) with hR'
  have hA1 := adm_erase hA uw uc
  have hA2 := adm_erase hA' (sq_unr uw) (sq_unr uc)
  have hRZ : Disjoint R' Z := by
    rw [Finset.disjoint_left]
    intro v hv hvZ
    simp only [hR', Finset.mem_erase] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    rcases hR v h3 (by simp [hvZ]) with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
    · tauto
    · rcases h with h | h
      · exact h1 (by rw [← h, cpp])
      · exact h2 (by rw [← cpp v, h, cpp])
  have hwR : w ∉ R' := by simp [hR']
  obtain ⟨Θ₀, J₀, r₀, σ₀, t₀, g₀⟩ := H.gf l ι E E' F D ρb c w₀ X θ R' hP (hP.lft θ R' hA1)
  obtain ⟨Θ₁, J₁, r₁, σ₁, t₁, g₁⟩ := H.gf l ι E E' F D ρb c w₀ X θ.sq R' hP (hP.lft _ R' hA2)
  have hmem : ∀ b : Bool, ((w, P, φ, b) : GeometricFrobeniusDensity.Index F) ∈ GeometricFrobeniusDensity.good D (X ∪ R') := fun b =>
    ⟨fun hm => by
      simp only [Finset.mem_union] at hm
      rcases hm with h | h | h
      · exact hw (Finset.mem_union_left _ h)
      · exact hw (Finset.mem_union_right _ h)
      · exact hwR h, hc, hO, hφ⟩
  have E0 := fun b => (runOf H hP hA1 g₀ hs hs' he hm).eq _ (hmem b)
  have E1 := fun b => (runOf H hP hA2 g₁ hs hs' he hm).eq _ (hmem b)
  have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have S0 := hS.run θ R' Θ₀ J₀ r₀ σ₀ t₀ s e hA1 hRZ g₀ hs hs' he hm
  have S1 := hS.run θ.sq R' Θ₁ J₁ r₁ σ₁ t₁ s e hA2 hRZ g₁ hs hs' he hm
  obtain ⟨-, f0a, f0b⟩ := H.frob l ι E E' F D ρb c w₀ X θ Θ₀ s e w P φ hP g₀.art hs hs' he hm hw hc uw uc hO hφ
  obtain ⟨-, f1a, f1b⟩ := H.frob l ι E E' F D ρb c w₀ X θ.sq Θ₁ s e w P φ hP g₁.art hs hs' he hm hw hc
    (sq_unr uw) (sq_unr uc) hO hφ
  set z : c.T.R := algebraMap (OE E') c.T.R ζ with hz
  have hvw : θ.loc w (D.ϖ w) = u := by rw [lw _ (D.ϖ w).ne_zero, valuationExponent_uniformizer (hP.ok.unif w), zpow_one]
  have hvc : θ.loc (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1 := lc _ (D.ϖ _).ne_zero
  have k1 : (Θ₁ φ⁻¹ : c.T.R) = Θ₀ φ⁻¹ * z := by
    rw [f1a, f0a, eta_sq, hvw, Units.val_mul]; rfl
  have k2 : (cjT s Θ₁ e φ⁻¹ : c.T.R) = cjT s Θ₀ e φ⁻¹ := by
    rw [f1b, f0b, eta_sq, hvc, map_one, mul_one]
  have zu : IsUnit (1 - z) := by
    have := (RankFourTraceIdentities.unit_root (E := E') hζ (by norm_num) hl53).map (algebraMap (OE E') c.T.R)
    rw [map_sub, map_one] at this
    simpa [hz] using this.neg
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) 53 := hζ.pow_of_coprime 2 (by norm_num)
  have zu2 : IsUnit (1 - z ^ 2) := by
    have := (RankFourTraceIdentities.unit_root (E := E') hζ2 (by norm_num) hl53).map (algebraMap (OE E') c.T.R)
    rw [map_sub, map_one, map_pow] at this
    simpa [hz] using this.neg
  have hT0 := isHom_conjugateTwist H.conj hs hs' g₀.art.1 he
  have hT1 := isHom_conjugateTwist H.conj hs hs' g₁.art.1 he
  have e0 := E0 false
  have e1 := E1 false
  simp only [GeometricFrobeniusDensity.indexFrobenius, aI, bI, if_false, Bool.false_eq_true] at e0 e1
  have s0 := S0 φ⁻¹ hφ'
  have s1 := S1 φ⁻¹ hφ'
  have det1 : IsUnit ((Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₁ e φ⁻¹ - Θ₁ φ⁻¹ * cjT s Θ₀ e φ⁻¹) := by
    rw [k1, k2, show (Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₀ e φ⁻¹ - Θ₀ φ⁻¹ * z * cjT s Θ₀ e φ⁻¹ =
      (Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₀ e φ⁻¹ * (1 - z) by ring]
    exact ((Units.isUnit _).mul (Units.isUnit _)).mul zu
  obtain ⟨x1, y1⟩ := solve2 (x := a₀ φ⁻¹ - c.ev (D.t w)) (y := b₀ φ⁻¹ - c.ev (D.t (cP (E := F) w))) det1
    (by linear_combination s0.symm.trans e0) (by linear_combination s1.symm.trans e1)
  have e0' := E0 true
  have e1' := E1 true
  simp only [GeometricFrobeniusDensity.indexFrobenius, aI, bI, if_true] at e0' e1'
  have s0' := S0 _ (mul_mem hφ' hφ')
  have s1' := S1 _ (mul_mem hφ' hφ')
  have det2 : IsUnit ((Θ₀ (φ⁻¹ * φ⁻¹) : c.T.R) * cjT s Θ₁ e (φ⁻¹ * φ⁻¹) -
      Θ₁ (φ⁻¹ * φ⁻¹) * cjT s Θ₀ e (φ⁻¹ * φ⁻¹)) := by
    rw [g₀.art.1 _ hφ' _ hφ', g₁.art.1 _ hφ' _ hφ', hT0 _ hφ' _ hφ', hT1 _ hφ' _ hφ']
    simp only [Units.val_mul]
    rw [k1, k2, show (Θ₀ φ⁻¹ : c.T.R) * Θ₀ φ⁻¹ * (cjT s Θ₀ e φ⁻¹ * cjT s Θ₀ e φ⁻¹) -
      Θ₀ φ⁻¹ * z * (Θ₀ φ⁻¹ * z) * (cjT s Θ₀ e φ⁻¹ * cjT s Θ₀ e φ⁻¹) =
      ((Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₀ e φ⁻¹) ^ 2 * (1 - z ^ 2) by ring]
    exact (((Units.isUnit _).mul (Units.isUnit _)).pow 2).mul zu2
  obtain ⟨x2, -⟩ := solve2 (x := a₀ (φ⁻¹ * φ⁻¹) - (c.ev (D.t w) ^ 2 - 2 * (qw w : c.T.R)))
    (y := b₀ (φ⁻¹ * φ⁻¹) - (c.ev (D.t (cP (E := F) w)) ^ 2 - 2 * (qw w : c.T.R))) det2
    (by linear_combination s0'.symm.trans e0') (by linear_combination s1'.symm.trans e1')
  exact ⟨sub_eq_zero.1 x1, sub_eq_zero.1 x2, sub_eq_zero.1 y1⟩

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem hom_conj {M : Type} [CommGroup M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) {h x : G} (hh : h ∈ H)
    (hx : x ∈ H) : f (h * x * h⁻¹) = f x := by
  have e : f h * f h⁻¹ = 1 := by rw [← hf _ hh _ (inv_mem hh), mul_inv_cancel, one_of_hom hf]
  rw [hf _ (mul_mem hh hx) _ (inv_mem hh), hf _ hh _ hx, mul_right_comm, e, one_mul]

theorem family_empty_of_family {k : Fld} {T : CompleteNoetherianLocalAlgebra E'} {Y : Type} {x : Y → T.R} {t : G → T.R} {J : Type} {r : J → Rep 4 (Ol l)}
    {val : J → Y → Ol l} (h : Fam (Gal k) T 4 x t r val) :
    Fam (Gal k) T 4 (Empty.elim : Empty → T.R) t r (fun _ => Empty.elim) := by
  refine ⟨h.fin, h.rep, ?_, fun _ a => a.elim, h.mt, h.lc⟩
  refine GeometricFrobeniusDensity.satisfiesPointRelations_subst (Sum.elim Empty.elim fun g => MvPolynomial.X (Sum.inr g)) h.clo (fun j b => ?_)
    (fun R _ u v _ b => ?_)
  · rcases b with b | b
    · exact b.elim
    · simp
  · rcases b with b | b
    · exact b.elim
    · simp

theorem locallyConstantOn_of_smooth {A : Type} [Monoid A] {H : Subgroup G} {f : G → A} (hh : IsHom H f) (hs : Sm H f) : LcOn H f := by
  obtain ⟨N, fN, hN⟩ := hs
  exact ⟨N, fN, fun g hg u hu hu' => by rw [hh g hg u hu, hN u hu hu', mul_one]⟩

theorem second_eq_first_conj (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) :
    ∀ g ∈ Gal F, b₀ g = a₀ (s * g * s⁻¹) :=
  dens_eq hP.res.bs.2.2 (D.B ∪ X) hS.lb (lc_conj H.conj hs hs' hS.la) fun w hw hc P φ hO hφ => by
    obtain ⟨-, -, h3⟩ := H.conj F s hs hs'
    obtain ⟨o1, o2, -⟩ := h3 w P hO
    have hcw := conj_place_of_not_mem_bad hP hw
    have hcc : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by rw [cpp]; exact hc.symm
    have e : s * φ⁻¹ * s⁻¹ = (s * φ * s⁻¹)⁻¹ := by group
    show b₀ φ⁻¹ = a₀ (s * φ⁻¹ * s⁻¹)
    rw [(frobVal H hP hS hw hc hO hφ).2.2, e, (frobVal H hP hS hcw hcc o1 (o2 φ hφ)).1]

theorem res_a (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) : ∀ g ∈ Gal F, LocalLiftingRing.A.rr c.T (a₀ g) = (ρb g).val.trace := by
  have lb : LcOn (Gal F) ρb := locallyConstantOn_of_smooth hP.res.ovr.1 hP.res.ovr.2.1
  refine dens_all hP.res.bs.2.2 (D.B ∪ X) (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair hS.la lb)
    (fun p => LocalLiftingRing.A.rr c.T p.1 = p.2.val.trace) fun w hw hc P φ hO hφ => ?_
  simp only
  rw [(frobVal H hP hS hw hc hO hφ).1]
  exact isResidue_iff_residueMap_eq.1 (hP.pc.res w (fun h => hw (Finset.mem_union_left _ h)) hc P φ hO hφ)

theorem two_unit (hP : PieceHypotheses ι ρb c w₀ X) : IsUnit (2 : c.T.R) := by
  have hl : 60 < l := hP.big
  have h2 : ¬ l ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have := (RankFourTraceIdentities.unit_nat (E := E') h2).map (algebraMap (OE E') c.T.R)
  have e : algebraMap (OE E') c.T.R ((2 : ℕ) : OE E') = 2 := by rw [map_natCast]; norm_num
  rwa [e] at this

theorem splStep (H : Hyp) (hP : PieceHypotheses ι ρb c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) (hZ : ∀ w ∈ Z, w ∉ D.B ∪ X) :
    ∃ ρ : Rep 2 c.T.R, IsLift E' (Gal F) ρb (maximalIdeal c.T.R) ρ ∧ (∀ g ∈ Gal F, (ρ g).val.trace = a₀ g) ∧
      LcOn (Gal F) ρ ∧ a₀ 1 = 2 := by
  have hl : 60 < l := hP.big
  obtain ⟨s, hs, hs'⟩ := H.exs F
  obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
  obtain ⟨θ, R, q, -, hR, hq, hq', hr, hr', hA, -⟩ := H.adm l ι E E' F D ρb c w₀ X ∅ (D.B ∪ X ∪ Z)
    (fun _ _ => 1) hP (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
  have oR : ∀ w ∈ R, w ∉ D.B ∪ X ∪ Z := fun w hw hm => by simpa using hR w hw hm
  have hdis : Disjoint R Z := Finset.disjoint_left.2 fun w hw hz => oR w hw (Finset.mem_union_right _ hz)
  obtain ⟨Θ, J, r, σ, t, hG⟩ := H.gf l ι E E' F D ρb c w₀ X θ R hP (hP.lft θ R hA)
  have sep := hS.run θ R Θ J r σ t s e hA hdis hG hs hs' he hm
  have hT := isHom_conjugateTwist H.conj hs hs' hG.art.1 he
  have bc := second_eq_first_conj H hP hS hs hs'
  have ha1 : a₀ 1 = 2 := by
    have h4 := H.traceOneEqFour₂ l ι E E' F D c w₀ X θ R Θ J r σ t hP.fd hP.pc.fin hG
    have h1 := sep 1 (one_mem _)
    rw [one_of_hom hG.art.1, one_of_hom hT, bc 1 (one_mem _), mul_one, mul_inv_cancel, h4] at h1
    simp only [Units.val_one, one_mul] at h1
    have : (2 : c.T.R) * (a₀ 1 - 2) = 0 := by linear_combination -h1
    exact sub_eq_zero.1 ((two_unit hP).mul_right_eq_zero.1 this)
  obtain ⟨hcR, hc, hlq, hqX⟩ := hA.cj q hq
  have hcl : cP (E := F) q ∉ UnitaryTraceFormula.ovP F l := (hA.cj _ hcR).2.2.1
  obtain ⟨P, τ, N, ζ, hO, hτ, hN1, hN2, hpr, hval⟩ := H.ram l E' F θ q hA.ord hr hlq
  obtain ⟨-, v0, -, c0⟩ := H.inert l ι E E' F D ρb c w₀ X θ Θ s e q P τ hP hG.art hs hs' he hm hqX hlq hcl hc hO hτ
  have c0 := c0 hr'
  have hqZ : q ∉ D.Y ∪ X ∪ Z := fun hm => oR q hq (by
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (hP.ok.sub.2.1 h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
  obtain ⟨ia, ib⟩ := hS.inv q hqZ hlq hcl hc
  let f : G → c.T.R := fun g => (Θ g : c.T.R) * a₀ g
  let f' : G → c.T.R := fun g => (cjT s Θ e g : c.T.R) * b₀ g
  have hconj : ∀ g ∈ Gal F, ∀ h ∈ Gal F, f (g * (h * τ * h⁻¹)) = algebraMap _ c.T.R ζ * f g ∧
      f' (g * (h * τ * h⁻¹)) = f' g := by
    intro g hg h hh
    obtain ⟨p1, p2⟩ := H.galoisProperty F h q P hh hO
    have hx : h * τ * h⁻¹ ∈ Gal F := (p2 τ hτ).2
    have hn : h * τ * h⁻¹ ∈ Nin F {q, cP (E := F) q} := gen_mem (by simp) p1 (p2 τ hτ)
    refine ⟨?_, ?_⟩
    · simp only [f]
      rw [hG.art.1 g hg _ hx, hom_conj hG.art.1 hh hτ.2, ia g hg _ hn, Units.val_mul, v0, hval]
      ring
    · simp only [f']
      rw [hT g hg _ hx, hom_conj hT hh hτ.2, c0, ib g hg _ hn, mul_one]
  have lf : LcOn (Gal F) f := LocalGlobalTorsion.LocallyConstantGluing₂.lcMap (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair hG.art.2.1 hS.la) fun p => (p.1 : c.T.R) * p.2
  have hf1 : f 1 = 2 := by simp only [f]; rw [one_of_hom hG.art.1, ha1, Units.val_one, one_mul]
  have ra := res_a H hP hS
  obtain ⟨ρs, -, cs, ls, ts⟩ := H.spl l E' F c.T t f f' J r τ ζ N (Gal F) (residualTwist c.T Θ ρb)
    ⟨inferInstance, hP.fd, hP.pc.fin, by omega⟩ (family_empty_of_family hG.fam) (fun g hg => sep g hg) hτ.2 hpr hN1 hN2 lf hf1
    hconj le_rfl (over_residualTwist hP.le hP.res.ovr c.T hG.art.1 hG.art.2.1) (irr_twist₂ hP.res.irr _)
    (fun g hg => isResidue_iff_residueMap_eq.2 (by
      simp only [f, residualTwist, trace_twist_eq_mul, map_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [ra g hg]))
  have hinv : IsHom (Gal F) fun g => (Θ g)⁻¹ := fun a ha b hb => by
    show (Θ (a * b))⁻¹ = (Θ a)⁻¹ * (Θ b)⁻¹
    rw [hG.art.1 a ha b hb, mul_inv]
  have linv : LcOn (Gal F) fun g => (Θ g)⁻¹ := LocalGlobalTorsion.LocallyConstantGluing₂.lcMap hG.art.2.1 fun u => u⁻¹
  refine ⟨twistAux₂ (fun g => (Θ g)⁻¹) ρs, ?_, fun g hg => ?_, ?_, ha1⟩
  · have L := isLift_twist₂ ls hinv linv
    have e : residualTwist c.T (fun g => (Θ g)⁻¹) (residualTwist c.T Θ ρb) = ρb := by
      funext g
      refine Units.ext ?_
      simp only [residualTwist, val_twist_eq_smul, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        one_smul]
    rwa [e] at L
  · rw [trace_twist_eq_mul, ts g hg]
    simp only [f, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · obtain ⟨N', fN', hN'⟩ := MonoidAlgebraMatrixRelations.triv_open hP.pc.fin cs
    have lρ : LcOn (Gal F) ρs := ⟨N', fN', fun g hg u hu hu' => by
      rw [ls.hom g hg u hu, hN' u hu hu', mul_one]⟩
    exact LocalGlobalTorsion.LocallyConstantGluing₂.lcMap (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair linv lρ) fun p => p.1 • p.2

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

def trivRC (F : Fld) [NumberField F] (A : Type) [CommRing A] : RC F A where
  η := 1
  op := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
  triv _ := rfl

theorem trivialRayClassChar_unramified {A : Type} [CommRing A] (w : Pl F) : (trivRC F A).Unr w := fun y _ => by
  by_cases h : y = 0 <;> simp [RC.loc, trivRC, h]

theorem residueMap_trace_of_isLift_two {T : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep 2 (kl l)} {ρ : Rep 2 T.R}
    (L : IsLift E H ρb (maximalIdeal T.R) ρ) {g : G} (hg : g ∈ H) :
    LocalLiftingRing.A.rr T (ρ g).val.trace = (ρb g).val.trace := by
  have e : ∀ i j, LocalLiftingRing.A.rr T ((ρ g).val i j) = (ρb g).val i j := fun i j => by
    obtain ⟨o, h1, h2⟩ := L.red g hg i j
    rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add, e, e]

theorem isUnit_of_residueMap_ne_zero₂ {T : CompleteNoetherianLocalAlgebra E} {x : T.R} (h : LocalLiftingRing.A.rr T x ≠ 0) : IsUnit x := by
  by_contra hx
  have : x ∈ maximalIdeal T.R := hx
  rw [← LocalLiftingRing.A.ker_residueMap, RingHom.mem_ker] at this
  exact h this

theorem core_hyp (H : Hyp) : Core := by
  intro l _ ι E E' F _ _ D ρb c w₀ X Av hP
  obtain ⟨a₀, b₀, Z, hS, hdis, hZ, -⟩ := base H hP Av
  obtain ⟨ρ, lift, trρ, lρ, ha1⟩ := splStep H hP hS hZ
  have hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F := hP.res.bs.2.2
  have hl : 60 < l := hP.big
  refine ⟨ρ, Z, ⟨lift, ?_, ?_, ?_⟩, hdis⟩
  · obtain ⟨s, hs, hs'⟩ := H.exs F
    obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
    obtain ⟨Θ₀, hΘ₀⟩ := H.classFieldTheory₆ F c.T.R (GeometricFrobeniusDensity.productRayClassCharacter c (trivRC F (OE E'))) hP.pc.fin
    rw [GeometricFrobeniusDensity.productRayClassCharacter_loc] at hΘ₀
    have lε := (H.eps l E' c.T (Gal F) hP.pc.fin).2.2
    refine dens_all hcm (D.B ∪ X) (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair lε lρ) (fun p => p.1 * p.2.val.det = 1)
      fun w hw hc P φ hO hφ => ?_
    simp only
    have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
    obtain ⟨f1, f2, -⟩ := frobVal H hP hS hw hc hO hφ
    obtain ⟨q1, -, -⟩ := H.frob l ι E E' F D ρb c w₀ X (trivRC F (OE E')) Θ₀ s e w P φ hP hΘ₀ hs hs' he hm hw hc
      (trivialRayClassChar_unramified _) (trivialRayClassChar_unramified _) hO hφ
    have t1 := trρ _ hφ'
    have t2 := trρ _ (mul_mem hφ' hφ')
    rw [lift.hom _ hφ' _ hφ', Units.val_mul, tr_sq2, t1, f1, f2] at t2
    have hd : (ρ φ⁻¹).val.det = (qw w : c.T.R) := by
      have : (2 : c.T.R) * ((ρ φ⁻¹).val.det - qw w) = 0 := by linear_combination -t2
      exact sub_eq_zero.1 ((two_unit hP).mul_right_eq_zero.1 this)
    rw [hd]; exact q1
  · intro w hw hc P φ hO hφ
    rw [trρ _ (inv_mem hφ.1)]
    exact (frobVal H hP hS hw hc hO hφ).1
  · intro θ R hA hRZ hq Θ J r σ t hG s e hs hs' he hm
    obtain ⟨q, hqR, hr, hr', hqy⟩ := hq
    obtain ⟨h1, h2, h3⟩ := H.conj F s hs hs'
    have hin : ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun g hg => by
      have : s⁻¹ * g * s = (s * s)⁻¹ * (s * g * s⁻¹) * (s * s) := by group
      rw [this]; exact mul_mem (mul_mem (inv_mem h2) (h1 g hg)) h2
    have hT := isHom_conjugateTwist H.conj hs hs' hG.art.1 he
    have Lc := lift_conj lift h1
    have L1 := isLift_twist₂ lift hG.art.1 hG.art.2.1
    have L2 := isLift_twist₂ Lc hT (locallyConstantOn_conjugateTwist H hP.pc.fin hs hs' hG.art.2.1 hm)
    have bc := second_eq_first_conj H hP hS hs hs'
    have sep := hS.run θ R Θ J r σ t s e hA hRZ hG hs hs' he hm
    have e2 : ∀ g, (conjugateTwistBlock s Θ e ρ g).val.trace = (cjT s Θ e g : c.T.R) * (ρ (s * g * s⁻¹)).val.trace :=
      fun g => trace_twist_eq_mul (cjT s Θ e) (fun g => ρ (s * g * s⁻¹)) g
    refine ⟨L1.hom, L2.hom, fun g hg => ?_, ?_⟩
    · rw [sep g hg, trace_twist_eq_mul, trρ g hg, e2, trρ _ (h1 g hg), bc g hg]
    · refine H.srj l E' c.T 2 (Gal F) (Gal F) (twistAux₂ Θ ρ) (conjugateTwistBlock s Θ e ρ) (residualTwist c.T Θ ρb)
        (residualTwist c.T (cjT s Θ e) fun g => ρb (s * g * s⁻¹)) hP.fd le_rfl L1.hom L2.hom L1 L2
        (irr_twist₂ hP.res.irr _) (irr_twist₂ (irr_conj hP.res.irr hin) _) ?_
      obtain ⟨hcR, hc, hlq, hqX⟩ := hA.cj q hqR
      have hcl : cP (E := F) q ∉ UnitaryTraceFormula.ovP F l := (hA.cj _ hcR).2.2.1
      obtain ⟨P, τ, N, ζ, hO, hτ, hN1, hN2, hpr, hval⟩ := H.ram l E' F θ q hA.ord hr hlq
      obtain ⟨-, v0, -, c0⟩ := H.inert l ι E E' F D ρb c w₀ X θ Θ s e q P τ hP hG.art hs hs' he hm hqX hlq hcl hc
        hO hτ
      have c0 := c0 hr'
      obtain ⟨o1, -, o3⟩ := h3 q P hO
      have hsτ := o3 τ hτ
      have zu := RankFourTraceIdentities.unit_root (E := E') hpr hN1 (by omega)
      refine ⟨τ, hτ.2, ?_⟩
      rw [trace_twist_eq_mul, e2, c0, v0, hval, Units.val_one, one_mul]
      rcases hqy with hqy | hqy
      · have hqZ : q ∉ D.Y ∪ X ∪ Z := fun hm => by
          simp only [Finset.mem_union] at hm
          rcases hm with (h | h) | h
          · exact hqy h
          · exact hqX h
          · exact Finset.disjoint_left.1 hRZ hqR h
        obtain ⟨ia, -⟩ := hS.inv q hqZ hlq hcl hc
        have a1 := ia 1 (one_mem _) τ (gen_mem (by simp) hO hτ)
        have a2 := ia 1 (one_mem _) _ (gen_mem (by simp) o1 hsτ)
        rw [one_mul] at a1 a2
        rw [trρ _ hτ.2, trρ _ hsτ.2, a1, a2, ha1,
          show algebraMap (OE E') c.T.R ζ * 2 - 2 = 2 * algebraMap (OE E') c.T.R (ζ - 1) by
            rw [map_sub, map_one]; ring]
        exact (two_unit hP).mul (zu.map _)
      · refine isUnit_of_residueMap_ne_zero₂ ?_
        rw [map_sub, map_mul, LocalLiftingRing.A.residueMap_algebraMap₃, residueMap_trace_of_isLift_two lift hτ.2, residueMap_trace_of_isLift_two lift hsτ.2, hqy P (Or.inl hO) τ hτ,
          hqy _ (Or.inr o1) _ hsτ]
        have h2 : (2 : kl l) ≠ 0 := by
          have := ((two_unit hP).map (LocalLiftingRing.A.rr c.T)).ne_zero
          have e : LocalLiftingRing.A.rr c.T (2 : c.T.R) = 2 := by
            rw [show (2 : c.T.R) = ((2 : ℕ) : c.T.R) by norm_num, map_natCast]; norm_num
          rwa [e] at this
        have hz : rs E' ζ - 1 ≠ 0 := by
          have := (zu.map (rs E')).ne_zero
          simpa using this
        simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
        rw [show rs E' ζ * 2 - 2 = 2 * (rs E' ζ - 1) by ring]
        exact mul_ne_zero h2 hz

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

namespace LocalGlobalTorsion.T
theorem core_of (hext : Ext) (hsep : Sep) (hspl : Spl) (hsrj : SurjectiveOfResidualTraceNe) (hgf : GaloisFamilyExists) (hadm : AdmEx) (hcft : RayClassGaloisCharacters) : Core :=
  TwistedTraceFamily.core_hyp ⟨hext, hsep, hspl, hsrj, hgf, hadm, hcft, TwistedTraceFamily.conjF_holds₂, TwistedTraceFamily.galP_holds, TwistedTraceFamily.epsF_holds₂,
    TwistedTraceFamily.frobeniusCharacterValues_holds TwistedTraceFamily.conjF_holds₂, TwistedTraceFamily.inertiaCharacterValues_holds TwistedTraceFamily.conjF_holds₂, TwistedTraceFamily.ramEx_holds, TwistedTraceFamily.traceInertiaInvariance_holds, TwistedTraceFamily.tOne_holds,
    TwistedTraceFamily.exS_holds⟩
end LocalGlobalTorsion.T
end
