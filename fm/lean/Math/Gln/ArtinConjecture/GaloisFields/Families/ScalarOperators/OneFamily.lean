import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.CharpolyRoots
set_option autoImplicit false
open Filter Topology Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_one
open ArtinGalois.Fam ArtinSoluble
open DworkFamily.St (Ql)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

local instance : Fact B.p.Prime := B.fp

theorem map_coeff_charpoly {R S : Type} [CommRing R] [CommRing S] {r : ℕ} (f : R →+* S) (M : Matrix (Fin r) (Fin r) R) (i : ℕ) :
    (M.map f).charpoly.coeff i = f (M.charpoly.coeff i) := by
  rw [Matrix.charpoly_map, Polynomial.coeff_map]

theorem coeff_charpoly_map_toCompletedUnramified (hO : CoefficientRingProperties) (hS : WeightRingProperties) {χ : Arith D} (hχ : IsOfFinOrder χ.μ) {n r : ℕ} (hL : χ.Lev n)
    {e : Sbr D c n →+* ℂ_[B.p]} (he : IsEvalByCharacter χ n e) {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f)
    (u0 : Matrix (Fin r) (Fin r) (LevelWeightDiamondAlgebra D c n)) (i : ℕ) :
    ((u0.map (toBreveLevelRing D c n)).map e).charpoly.coeff i = algebraMap (Ql B.p) ℂ_[B.p] (f (liftLevelToIwasawa D c (u0.charpoly.coeff i))) := by
  obtain ⟨-, hev⟩ := (hS B D c).2.2.1 χ
  obtain ⟨⟨g, hg, -⟩, hfg⟩ := hev n hL
  have h : (u0.map (toBreveLevelRing D c n)).map e = u0.map ((algebraMap (Ql B.p) ℂ_[B.p]).comp g) := by
    ext a b
    simp only [Matrix.map_apply, RingHom.comp_apply]
    rw [eval_toCompletedUnramified_eq_levelLift hO hS hχ he hf, hfg f g hf hg]
  rw [h, map_coeff_charpoly, RingHom.comp_apply, hfg f g hf hg]

def overCoeff {k : ℕ → ℕ} (U : ∀ n, Matrix (Fin (k n)) (Fin (k n)) (Sbr D c n)) (i : ℕ) : bS D c := fun n =>
  if h : ∃ u0 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n), U n = u0.map (toBreveLevelRing D c n) then h.choose.charpoly.coeff i
  else (0 : LevelWeightDiamondAlgebra D c n)

theorem hasLim_coeff_charpoly_overCoeff (hO : CoefficientRingProperties) (hS : WeightRingProperties) {χ : Arith D} (hχ : IsOfFinOrder χ.μ) (hL : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, χ.Lev n)
    {f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hf : EvSr χ f) {l : bS D c →+* WeightDiamondIwasawaAlgebra D c} (hl : ∀ s x, IsLimS D c s x ↔ l s = x)
    {k : ℕ → ℕ} (U : ∀ n, Matrix (Fin (k n)) (Fin (k n)) (Sbr D c n))
    (hOv : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∃ u0 : Matrix (Fin (k n)) (Fin (k n)) (LevelWeightDiamondAlgebra D c n), U n = u0.map (toBreveLevelRing D c n))
    (e : ∀ n, Sbr D c n →+* ℂ_[B.p]) (he : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, IsEvalByCharacter χ n (e n)) (i : ℕ) :
    Ultra.HasLim (fun n => ((U n).map (e n)).charpoly.coeff i) (cstQ B.p (f (l (overCoeff U i)))) := by
  refine (hasLim_levelLift hO hS hχ hf ((hl (overCoeff U i) _).2 rfl)).congr ?_
  filter_upwards [he, hOv, hL] with n hn ho hLn
  have hc := coeff_charpoly_map_toCompletedUnramified hO hS hχ hLn hn hf ho.choose i
  have hs : overCoeff U i n = ho.choose.charpoly.coeff i := dif_pos ho
  rw [ho.choose_spec, hc, hs]

variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

def AtPt (m : ℕ) (U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)) (u v : 𝓕.HeckeRingScalarExtension) : Prop :=
  ∀ χ x Fs X, 𝓕.Appr χ x Fs → 𝓕.Ext x X → ∃ s t : 𝓕.HeckeRingScalarExtension, X s ≠ 0 ∧ s * u = t * v ∧
    ∀ z, (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ActsBy 𝔊 m n (U n) χ (Fs n) (z n)) → Ultra.HasLim z (X t / X s)

variable {m r : ℕ} {U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)} {u v : 𝓕.HeckeRingScalarExtension}

theorem extendedPoint_groupElement_eq_character {χ : Arith D} {y : 𝓕.TT →+* Ql B.p} {X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p} (hx : 𝓕.Cl χ y) (hX : 𝓕.Ext y X)
    (g : WeightGroup D × Dg D) : X (𝓕.sW (Iwasawa.of c.WW g)) = cstQ B.p (chi χ g : Ql B.p) :=
  extendedPoint_iwasawa_of 𝓕 hx hX g

theorem limit_at {x : ∀ n, Sbr D c n} {A : SrW D c}
    (h : ∀ (ψ : WeightGroup D × Dg D →* (Ql B.p)ˣ) (U : OpenSubgroup (WeightGroup D × Dg D)), (∀ g ∈ U, ψ g = 1) →
      ∀ f : SrW D c →+* PadicComplexUltrapower B.p, (∀ w : c.WW, f (algebraMap c.WW _ w) = w.1) →
      (∀ g, f (Iwasawa.of c.WW g) = cstQ B.p (ψ g : Ql B.p)) →
      ∀ e : ∀ n, Sbr D c n →+* ℂ_[B.p],
        (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, (∀ o : c.Br, e n (algebraMap c.Br _ o) = o) ∧
          ∀ g, e n (Iwasawa.of c.Br (QuotientGroup.mk g)) = algebraMap (Ql B.p) ℂ_[B.p] (ψ g : Ql B.p)) →
        Ultra.HasLim (fun n => e n (x n)) (f A))
    {χ : Arith D} {y : 𝓕.TT →+* Ql B.p} {X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p} (hx : 𝓕.Cl χ y) (hX : 𝓕.Ext y X)
    (e : ∀ n, Sbr D c n →+* ℂ_[B.p]) (he : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, IsEvalByCharacter χ n (e n)) :
    Ultra.HasLim (fun n => e n (x n)) (X (𝓕.sW A)) :=
  (chi_level χ hx.2.1).elim fun V hV =>
    h (chi χ) V hV (X.comp 𝓕.sW) hX.2 (fun g => (RingHom.comp_apply X 𝓕.sW _).trans (extendedPoint_groupElement_eq_character 𝓕 hx hX g)) e
      (he.mono fun _ h => ⟨h.1, h.2⟩)

theorem exists_rel (hO : CoefficientRingProperties) (hS : WeightRingProperties) (happr : ∀ χ x, 𝓕.Cl χ x → ∃ Fs, 𝓕.Appr χ x Fs)
    (hdense : ∀ f : 𝓕.HeckeRingScalarExtension, (∀ X, 𝓕.ClW X → X f = 0) → f = 0) (hU : Scalar 𝔊 m U)
    (hr : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, 𝔊.rk n (m + 1) = r) (hp : AtPt 𝓕 m U u v) :
    ∃ A : ℕ → 𝓕.HeckeRingScalarExtension, rel r A u v = 0 := by
  choose Al hAl using fun i => exists_limit hO hS (fun n => (U n).charpoly.coeff i)
  refine ⟨fun i => 𝓕.sW (Al i), hdense _ ?_⟩
  rintro X ⟨χ, x, hx, hX⟩
  obtain ⟨Fs, hA⟩ := happr χ x hx
  refine (hp χ x Fs X hA hX).elim fun s h2 => h2.elim fun t h3 => ?_
  refine And.elim (fun hs h4 => And.elim (fun hst hz => ?_) h4) h3
  have q := @rel_zero _ B D c 𝔊 φ0 𝓕 hS m r U hU hr χ x Fs X hA (fun i => 𝓕.sW (Al i))
  refine q ?_ (u := u) (v := v) (s := s) (t := t) hs hst hz
  intro i _ e he
  exact (limit_at 𝓕 (hAl i) hx hX e he).congr (Eventually.of_forall fun n => (map_coeff_charpoly (e n) (U n) i).symm)

theorem evSr_pt {χ : Arith D} {y : 𝓕.TT →+* Ql B.p} (hx : 𝓕.Cl χ y) :
    EvSr χ (y.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)) :=
  hx.2.2

theorem lev_pt {χ : Arith D} {y : 𝓕.TT →+* Ql B.p} {Fs : ∀ n : ℕ, RamanujanSelberg.G D.K D.N → ℂ} (hA : 𝓕.Appr χ y Fs) :
    ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, χ.Lev n :=
  hA.2.1.elim fun _ hf => hf.1.mono fun _ h => h.1.2.1

theorem lim_pt {y : 𝓕.TT →+* Ql B.p} {X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p} (hX : 𝓕.Ext y X) {w : ℕ → ℂ_[B.p]}
    (a : WeightDiamondIwasawaAlgebra D c) (h : Ultra.HasLim w (cstQ B.p ((y.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT)) a))) :
    Ultra.HasLim w (X (𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT a))) :=
  @Eq.subst (PadicComplexUltrapower B.p) (fun t => Ultra.HasLim w t) _ _
    ((congrArg (cstQ B.p) (RingHom.comp_apply y _ a)).trans (hX.1 (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT a)).symm) h

theorem exists_relation_over_coefficientRing (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hpt : ∀ χ x, 𝓕.Cl χ x → ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X)
    (hdense : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0) (hU : Scalar 𝔊 m U)
    (hr : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, 𝔊.rk n (m + 1) = r) {u' v' : 𝓕.TT} (hp : AtPt 𝓕 m U (𝓕.toW u') (𝓕.toW v'))
    (hOv : IsDefinedOverCoefficientRing 𝔊 m U) : ∃ A : ℕ → 𝓕.TT, rel r A u' v' = 0 := by
  obtain ⟨-, ⟨l, -, hl⟩, -⟩ := hS B D c
  refine ⟨fun i => algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (l (overCoeff U i)), ?_⟩
  by_contra hne
  obtain ⟨χ, x, Fs, hA, hne'⟩ := hdense _ hne
  apply hne'
  refine (hpt χ x hA.1).exists.elim fun X hX => ?_
  refine (hp χ x Fs X hA hX).elim fun s h2 => h2.elim fun t h3 => ?_
  refine And.elim (fun hs h4 => And.elim (fun hst hz => ?_) h4) h3
  have h0' : X (rel r (fun i => 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (l (overCoeff U i)))) (𝓕.toW u') (𝓕.toW v')) = 0 := by
    have q := @rel_zero _ B D c 𝔊 φ0 𝓕 hS m r U hU hr χ x Fs X hA (fun i => 𝓕.toW (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (l (overCoeff U i))))
    refine q ?_ (u := 𝓕.toW u') (v := 𝓕.toW v') (s := s) (t := t) hs hst hz
    intro i _ e he
    exact lim_pt 𝓕 hX _ (hasLim_coeff_charpoly_overCoeff hO hS hA.1.2.1 (lev_pt 𝓕 hA) (evSr_pt 𝓕 hA.1) hl U hOv e he i)
  have e1 := ArtinGaloisProofs.F8_one.map_rel 𝓕.toW r (fun i => algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (l (overCoeff U i))) u' v'
  rw [← e1, hX.1] at h0'
  exact (map_eq_zero _).1 h0'

end ArtinGaloisProofs.F8_one
