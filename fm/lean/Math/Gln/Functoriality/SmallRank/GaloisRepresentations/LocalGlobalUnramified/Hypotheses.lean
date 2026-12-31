import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.ThirdPlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
structure Hyp : Prop where
  ext : Ext
  sep : Sep
  spl : Spl
  srj : SurjectiveOfResidualTraceNe
  gf : GaloisFamilyExistsUnramified
  adm : AdmExU
  rayClassCharacters₂ : RayClassGaloisCharacters
  conj : ConjugationActionOnPlaces
  galoisProperty : GalP
  eps : CyclotomicCharacterLocallyConstant
  frob : FrobeniusCharacterValues
  inert : InertV
  ram : RamEx
  traceInertiaInvariance₃ : TraceInertiaInvariance₂
  traceOneEqFour₃ : TraceOneEqFour
  exs : ExS

variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

def aI (c : Pc D E') (i : GeometricFrobeniusDensity.Index F) : c.T.R :=
  if i.2.2.2 then c.ev (D.t i.1) ^ 2 - 2 * (qw i.1 : c.T.R) else c.ev (D.t i.1)
def bI (c : Pc D E') (i : GeometricFrobeniusDensity.Index F) : c.T.R :=
  if i.2.2.2 then c.ev (D.t (cP (E := F) i.1)) ^ 2 - 2 * (qw i.1 : c.T.R) else c.ev (D.t (cP (E := F) i.1))

theorem isHom_conjugateTwist_gal (hC : ConjugationActionOnPlaces) {A : Type} [CommRing A] {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F)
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

theorem locallyConstantOn_conjugateTwist_gal (H : Hyp) {T : CompleteNoetherianLocalAlgebra E'} (fin : Finite T.R) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F)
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

theorem runOf (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {θ : RC F (OE E')} {R : Finset (Pl F)} (hA : Adm c X θ R)
    {Θ : G → c.T.Rˣ} {J : Type} {r : J → Rep 4 (Ol l)} {σ : J → D.S →+* Ol l} {t : G → c.T.R}
    (hG : GaloisFamily ι c w₀ X θ R Θ r σ t) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {e : G → c.T.Rˣ}
    (he : IsHom (Gal F) e) (hm : IsInvSqCyclotomic E' e) :
    Run (Gal F) GeometricFrobeniusDensity.indexFrobenius (aI c) (bI c) (GeometricFrobeniusDensity.good D (X ∪ R)) Θ (cjT s Θ e) t := by
  refine ⟨hG.art.2.1, locallyConstantOn_conjugateTwist_gal H hP.pc.fin hs hs' hG.art.2.1 hm, hG.fam.lc, ?_⟩
  rintro ⟨w, P, φ, b⟩ ⟨hw, hc, hO, hφ⟩
  simp only at hw hc hO hφ
  have hw' : w ∉ D.B ∪ X ∪ R := by rwa [Finset.union_assoc]
  have hwR : w ∉ R := fun h => hw' (Finset.mem_union_right _ h)
  have hwB : w ∉ D.B ∪ X := fun h => hw' (Finset.mem_union_left _ h)
  have hcR : cP (E := F) w ∉ R := fun h => hwR (by simpa [cpp] using (hA.cj _ h).1)
  obtain ⟨f1, f2⟩ := hG.frob w hw' hc P φ hO hφ
  obtain ⟨-, q2, q3⟩ := H.frob l ι E E' F D ρb ab c w₀ X θ Θ s e w P φ hP hG.art hs hs' he hm hwB hc
    (hA.unr w hwR) (hA.unr _ hcR) hO hφ
  have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hT := isHom_conjugateTwist_gal H.conj hs hs' hG.art.1 he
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

end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T
open GeometricFrobeniusDensity
theorem galoisFamilyExistsUnramified_of_ext_of_cft_of_galW (hext : Ext) (hcft : RayClassGaloisCharacters) (hgw : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : GaloisFamilyExistsUnramified := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X θ R hP ⟨J, fJ, Pi, σ, b, hPi, hclo⟩
  have hk := hP.ok
  have hrep : ∀ j, ∃ r : Rep 4 (Ol l), IsRep (Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F r ∧
      ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → ((Pi j).loc w).Sph →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat ((Pi j).loc w))) := fun j =>
    hgw F l ι 4 (Pi j) (by norm_num) ⟨⟨_, (hPi j).1.2.2⟩, (hPi j).1.2.1⟩
  choose r h1 h2 h3 h4 using hrep
  obtain ⟨Θ, hΘ⟩ := hcft F c.T.R (productRayClassCharacter c θ) hP.pc.fin
  rw [productRayClassCharacter_loc] at hΘ
  have hw₀ : w₀ ∈ D.B := hk.sub.2.2 hP.w0
  have hf : ∀ j (i : good D (X ∪ R)) (k : ℕ), (r j i.1.2.2.1⁻¹).val.charpoly.coeff k = b j (goodPlaceOf i, k) := by
    rintro j ⟨⟨w, P, φ, e⟩, hw, hc, ho, hφ⟩ k
    have nB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
    have nZ : w ∉ X ∪ R := fun h => hw (Finset.mem_union_right _ h)
    have hs := (hPi j).2.2.1 w (by
        simp only [Finset.mem_union, not_or] at hw ⊢
        exact ⟨⟨fun h => hw.1 (hk.sub.2.1 h), hw.2.1⟩, hw.2.2⟩)
      (fun h => nB (h ▸ hw₀)) (fun h => nB (h ▸ hk.cj.1 _ hw₀))
    have := (h4 j w ⟨P, ho.1, ho.2.symm⟩ (fun h => nB (hk.sub.2.2 h)) hs).2 φ hφ
    exact coeff_of ι this ((hPi j).2.2.2.2.1 (goodPlaceOf ⟨(w, P, φ, e), hw, hc, ho, hφ⟩, k))
  obtain ⟨t, J', e, hF⟩ := hext l E' F c.T 4 D.S (Index F) J (fun z => c.ev (D.s z)) indexFrobenius (good D (X ∪ R)) (indexTraceCoeff c θ) r
    (fun j => σ j) ⟨inferInstance, hP.fd, hP.pc.fin, by have := hP.big; omega⟩ (GeometricFrobeniusDensity.dense_frobenius_good hP.res.bs.2.2 _) h1
    (closure_relation_traces_goodFrobenii hclo h1 hf)
  refine ⟨Θ, J', fun j => r j, fun j => σ j, t, hF, hΘ, fun w hw hc P φ ho hφ => ?_, fun ⟨j, _⟩ => ?_⟩
  · have hg : ∀ e : Bool, ((w, P, φ, e) : Index F) ∈ good D (X ∪ R) := fun e =>
      ⟨by rwa [← Finset.union_assoc], hc, ho, hφ⟩
    have a := e _ (hg false)
    have a' := e _ (hg true)
    simp only [indexFrobenius, indexTraceCoeff] at a a'
    simp at a a'
    exact ⟨a, a'.trans (by ring)⟩
  · exact ⟨Pi j, (hPi j).1, (hPi j).2.1, (hPi j).2.2.1, (hPi j).2.2.2.1, (hPi j).2.2.2.2.2, h2 j, h3 j, h4 j⟩
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedGluing
open LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

section
variable {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {w₀ : Pl F} {X : Finset (Pl F)} {I : Type} [Finite I]
  [Nonempty I] (c : I → Pc D E') (hP : ∀ i, UnramifiedPieceHypotheses ι ρb ab (c i) w₀ X)
include hP

theorem exists_forall_eval_sub_mem_maximalIdeal (x : D.T₀) : ∃ o : OE E, ∀ i, (c i).ev (x - algebraMap _ _ o) ∈ maximalIdeal (c i).T.R := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hk := (hP i₀).ok
  let S : Subalgebra (OE E) D.T₀ :=
    { carrier := {x | ∃ o : OE E, ∀ i, (c i).ev (x - algebraMap _ _ o) ∈ maximalIdeal (c i).T.R}
      mul_mem' := fun {a b} ⟨o, ho⟩ ⟨o', ho'⟩ => ⟨o * o', fun i => by
        have e : a * b - algebraMap (OE E) D.T₀ (o * o') =
            a * (b - algebraMap _ _ o') + algebraMap _ _ o' * (a - algebraMap _ _ o) := by rw [map_mul]; ring
        rw [e, map_add, map_mul, map_mul]
        exact add_mem (Ideal.mul_mem_left _ _ (ho' i)) (Ideal.mul_mem_left _ _ (ho i))⟩
      add_mem' := fun {a b} ⟨o, ho⟩ ⟨o', ho'⟩ => ⟨o + o', fun i => by
        have e : a + b - algebraMap (OE E) D.T₀ (o + o') = (a - algebraMap _ _ o) + (b - algebraMap _ _ o') := by
          rw [map_add]; ring
        rw [e, map_add]; exact add_mem (ho i) (ho' i)⟩
      algebraMap_mem' := fun o => ⟨o, fun i => by simp⟩ }
  have hgen : Algebra.adjoin (OE E) (Set.range D.s ∪ D.t '' {w | w ∉ D.B ∧ cP (E := F) w ≠ w}) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨z, rfl⟩ | ⟨w, ⟨hw, hc⟩, rfl⟩)
    · refine ⟨D.e z, fun i => ?_⟩
      have := sub_algebraMap_mem_maximalIdeal_of_isResidue (hP i).le _ ((hP i).pc.dia z)
      rwa [map_sub, (hP i).pc.alg (D.e z) (inO (hP i).le (D.e z)) rfl]
    · obtain ⟨P, hPm, hPw⟩ := WeilDeligneTheory.exists_over F w
      have := hPm
      obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
      have hO := (hP i₀).res.ovr
      have hmem : (ρb φ⁻¹).val.trace ∈ (rs E).range := by
        have h1 := hO.2.2 φ⁻¹ (inv_mem hφ.1)
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        exact add_mem (h1 0 0) (h1 1 1)
      obtain ⟨o, ho⟩ := hmem
      refine ⟨o, fun i => ?_⟩
      have h2 := (hP i).pc.res w hw hc
      rw [(hP i).abr w hw hc P φ ⟨hPm, hPw⟩ hφ, ← ho] at h2
      have := sub_algebraMap_mem_maximalIdeal_of_isResidue (hP i).le _ h2
      rwa [map_sub, (hP i).pc.alg o (inO (hP i).le o) rfl]
  rw [hk.gen] at hgen
  exact hgen (Algebra.mem_top (x := x))

theorem eval_mem_maximalIdeal_of_norm_lt_one (o : OE E) (ho : ‖(o : Ql l)‖ < 1) (i : I) :
    (c i).ev (algebraMap _ _ o) ∈ maximalIdeal (c i).T.R := by
  rw [(hP i).pc.alg o (inO (hP i).le o) rfl]
  exact (c i).T.lam _ ho

theorem tr_run (ρ : ∀ i, Rep 2 (c i).T.R) (hT : ∀ i, PieceType₂ D ρb w₀ X (c i).T (c i).ev (ρ i)) {g : G}
    (hg : g ∈ Gal F) : ∃ x : D.T₀, ∀ i, (ρ i g).val.trace = (c i).ev x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hcm := (hP i₀).res.bs.2.2
  have : ∀ i, Finite (c i).T.R := fun i => (hP i).pc.fin
  obtain ⟨s, ⟨w, P, φ, hw, hc, hO, hφ, rfl⟩, hs⟩ := near (A := fun i => (c i).T) (ρ := ρ) _
    (GeometricFrobeniusDensity.dens hcm (D.B ∪ X)) (by rintro _ ⟨w, P, φ, -, -, -, hφ, rfl⟩; exact inv_mem hφ.1)
    (fun i => (hT i).lift.cont) (fun i => (hT i).lift.hom) hg
  exact ⟨D.t w, fun i => by rw [← hs i]; exact (hT i).tr w hw hc P φ hO hφ⟩
end

section
variable {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {w₀ : Pl F} {X : Finset (Pl F)} {I : Type} [Finite I]
  [Nonempty I] (c : I → Pc D E') (hP : ∀ i, UnramifiedPieceHypotheses ι ρb ab (c i) w₀ X)
  (ρ : ∀ i, Rep 2 (c i).T.R) (hT : ∀ i, PieceType₂ D ρb w₀ X (c i).T (c i).ev (ρ i))
include hP hT

theorem run : ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (R : Rep 2 A.R) (p : ∀ i, A.R →+* (c i).T.R)
    (Y : ∀ i, GL (Fin 2) (c i).T.R), GluedHeckeRep D ρb w₀ X c ρ A ev R p Y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have : ∀ i, Finite (c i).T.R := fun i => (hP i).pc.fin
  have hres := exists_forall_eval_sub_mem_maximalIdeal c hP
  have hlam := fun o ho i => eval_mem_maximalIdeal_of_norm_lt_one c hP o ho i
  have hEE := (hP i₀).le
  have halg : ∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → (c i).ev (algebraMap _ _ o) = algebraMap _ _ o' :=
    fun i => (hP i).pc.alg
  have htr := fun g (hg : g ∈ Gal F) => tr_run c hP ρ hT hg
  choose t' ht' using htr
  let t : G → D.T₀ := fun g => if hg : g ∈ Gal F then t' g hg else 0
  have ht : ∀ g ∈ Gal F, ∀ i, (ρ i g).val.trace = (c i).ev (t g) := fun g hg i => by
    simp only [t, hg, dite_true]; exact ht' g hg i
  obtain ⟨R, hRh, hRr, -, hRc⟩ := ex_R (fun i => (c i).T) (fun i => (c i).ev) hres hlam hEE halg
    (hP i₀).res.ovr (hP i₀).res.irr ρ (fun i => (hT i).lift) t ht
  choose Y hY using hRc
  let A := GluedCoefficientRing (fun i => (c i).T) (fun i => (c i).ev) hres hlam
  let p := prA (fun i => (c i).T) (fun i => (c i).ev) hres hlam
  have inj := eq_zero_of_forall_prA_eq_zero (fun i => (c i).T) (fun i => (c i).ev) hres hlam
  have hm := fun x => mem_maximalIdeal_iff_forall_prA (fun i => (c i).T) (fun i => (c i).ev) hres hlam (x := x)
  have pal : ∀ i (o : OE E), p i (algebraMap _ _ o) = algebraMap _ _ (inO hEE o) := fun i o =>
    (projection_algebraMap_eq_eval_algebraMap _ _ hres hlam i o).trans (halg i o _ rfl)
  have : Finite A.R := finite_pieceQuotient (fun i => (c i).T) (fun i => (c i).ev)
  refine ⟨A, evA _ _ hres hlam, R, p, Y, ⟨this, evA_surjective _ _ hres hlam, ker_evA_eq_iInf _ _ hres hlam, ?_, inj, hm,
    fun i o o' h => (projection_algebraMap_eq_eval_algebraMap _ _ hres hlam i o).trans (halg i o o' h), fun i x => rfl, hY⟩⟩
  refine ⟨⟨hRh, fun N => ?_, fun g hg a b => ?_⟩, fun g hg => ?_, fun w hw hwl P hO g hg => ?_,
    fun w hw hc P φ hO hφ => ?_, fun w h1 h2 P φ α β hO hφ hα hαβ => ?_, fun w hw hρb hn P hO g hg => ?_⟩
  · have hU := fun i => loc_const (c i).T (hT i).lift.cont
    choose U hU1 hU2 using hU
    refine ⟨⋂ i, U i, Filter.iInter_mem.2 hU1, fun g hg hgF a b => ?_⟩
    rw [eq_one_of_forall_rep_eq_one p inj hY hgF fun i => hU2 i g (Set.mem_iInter.1 hg i) hgF]
    simp
  · obtain ⟨o, ho⟩ := A.res ((R g).val a b)
    refine ⟨o, ho, ?_⟩
    rw [← (residueMap_eq_iff_sub_mem_maximalIdeal A).2 ho]
    have := congrArg (fun u : GL (Fin 2) (kl l) => u.val a b) (hRr g hg)
    simpa [map_val] using this
  · refine eqI p inj fun i => ?_
    rw [map_mul, map_one, projection_det_eq_det p hY i hg, pal]
    exact (hT i).det g hg
  · exact eq_one_of_forall_rep_eq_one p inj hY hg.2 fun i => (hT i).unr w hw hwl P hO g hg
  · exact eqI p inj fun i => (trI p hY i (inv_mem hφ.1)).trans ((hT i).tr w hw hc P φ hO hφ)
  · have := hO.1
    have hφd : φ⁻¹ ∈ loc F P := (loc F P).inv_mem ⟨EtaleCohomologyTheory.Frob.frob_mem_dec hφ, hφ.1⟩
    have hne : rs E α ≠ rs E β := by
      intro e
      have hαu : α = D.u w := Subtype.ext hα
      apply h1.2.1
      rw [← hαu, sq]
      nth_rewrite 2 [e]
      rw [← map_mul, hαβ, map_one]
    have hu : IsUnit (α - β) := unit_iff.2 fun h => hne (sub_eq_zero.1 (by rw [← map_sub]; exact residue_eq_zero_iff_norm_lt_one₃.2 h))
    have hu' : IsUnit (algebraMap (OE E) A.R α - algebraMap (OE E) A.R β) := by
      rw [← map_sub]; exact hu.map _
    have hαβ' : inO hEE α * inO hEE β = 1 := Subtype.ext (by
      have := congrArg (fun x : OE E => (x : Ql l)) hαβ
      simpa [inO] using this)
    refine tw_desc A p inj hm hY hφd inf_le_right inf_le_right _ _ hu' _ _ fun i => ?_
    obtain ⟨e, e1, e2, e3, e4, e5⟩ := (hT i).tw w h1 h2 P φ (inO hEE α) (inO hEE β) hO hφ hα hαβ'
    refine ⟨e, e1, e2, e3, e4, ?_⟩
    rw [pal, pal]
    exact e5
  · refine polynomial_ext_of_map_projections p inj fun i => ?_
    rw [cpI p hY i hg.2, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C]
    exact (hT i).ih w hw hρb hn P hO g hg
end
end LocalGlobalTorsion.T.UnramifiedGluing
end
end
