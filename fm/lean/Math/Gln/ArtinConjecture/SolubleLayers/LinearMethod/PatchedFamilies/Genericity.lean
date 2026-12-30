import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.RootRatios
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerSpherical
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerOrdinary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerAxis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SmallCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.Rationality
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.ToralPlaces
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants
namespace ArtinSoluble.L.PatchedFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

open Filter Topology Main.LayerFamilies
open ArtinGalois.Fam (WeightDiamondIwasawaAlgebra WeightGroup Dg Slice)
namespace Gen
section
open Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O V Λ W D A : Type} [CommRing O] [CommRing V] [CommRing Λ] [CommGroup W] [CommGroup D] [CommGroup A]
  [TopologicalSpace W] [TopologicalSpace D] [TopologicalSpace A]

noncomputable def kill : Iwasawa O (W × D) →+* Iwasawa O (W × D) := (push O ((ContinuousMonoidHom.inr W D).comp (.snd W D))).toRingHom

variable (p) [IsFiniteZpModule p W] [IsFiniteZpModule p D] [IsFiniteZpModule p A] [PComplete p O] [PComplete p V]
include p

theorem comp_kill [IsLocalRing V] [IsNoetherianRing V] (j : Iwasawa O (W × D) →+* Iwasawa V A) (f : O → V) (a : W →* A) (δ : D → V)
    (hp : ¬ IsUnit (p : Iwasawa V A)) (u : ∀ g, ¬ IsUnit (j (of O g) - 1)) (hO : ∀ o, j (algebraMap O _ o) = algebraMap V _ (f o))
    (hG : ∀ g, j (of O g) = of V (a g.1) * algebraMap V _ (δ g.2)) : j.comp kill = ((algebraMap V _).comp (aug V A).toRingHom).comp j :=
  ringHom_ext' (p := p) (maximalIdeal _) hp (by simp [kill, u]) (by simp [kill, hO]) (by simp [kill, hG])

theorem exists_weight [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V] [IsLocalRing Λ] [IsNoetherianRing Λ]
    (σ : Iwasawa O (W × D) →+* Λ) (ι : Iwasawa V A →+* Λ) (f : O →+* V) (a : W →* A) (δ : D →* V) (hp : ¬ IsUnit (p : Λ))
    (u : ∀ g, ¬ IsUnit (σ (of O g - 1))) (hO : ∀ o, σ (algebraMap O _ o) = ι (algebraMap V _ (f o)))
    (hG : ∀ w d, σ (of O (w, d)) = ι (of V (a w) * algebraMap V _ (δ d))) :
    ∃ (j : _ →+* _) (r : _ →+* _), σ = ι.comp j ∧ (∀ a, r (r a) = r a) ∧ r.comp j = j.comp kill := by
  simp only [map_sub, map_one] at u
  let χ := (((univChar V A).comp a).coprod ((algebraMap V (Iwasawa V A)).toMonoidHom.comp δ).toHomUnits)
  have hp' : ¬ IsUnit (p : Iwasawa V A) := fun h => hp (by simpa using h.map ι)
  have u' (g) : ¬ IsUnit ((χ g).1 - 1) := fun h => u g (by rw [hG, ← ι.map_one, ← map_sub]; exact h.map ι)
  exact ⟨eval ((algebraMap V _).comp f) (maximalIdeal _) χ (.of_sub_one_mem (p := p) hp' u'), (algebraMap V _).comp (aug V A).toRingHom,
    ringHom_ext' (p := p) (maximalIdeal _) hp u (by simp [hO]) fun g => by rw [hG, RingHom.comp_apply, eval_of]; rfl, by simp,
    (comp_kill p _ f a δ hp' (by simpa using u') (by simp) fun g => eval_of ..).symm⟩

theorem iwasawaAlgebraMap_kill [IsLocalRing O] [IsNoetherianRing O] (hp : ¬ IsUnit (p : O)) (a : W →* A) (h) (s : Iwasawa O (W × D)) :
    ArtinGalois.Fam.iwasawaAlgebraMap (.id O) (a.comp (.fst W D)) h (kill s) = algebraMap O _ (aug O _ s) := by
  refine (RingHom.congr_fun (comp_kill p (ArtinGalois.Fam.iwasawaAlgebraMap (.id O) _ h) id a 1 (fun h => hp (by simpa using h.map (aug O A).toRingHom)) ?_ ?_ ?_) s).trans ?_ <;>
    simp [ArtinGalois.Fam.iwasawaAlgebraMap, Iwasawa.isUnit_iff (p := p), -isUnit_map_iff]
  all_goals exact fun _ _ => rfl
end

noncomputable def wt {b} (Sl : Slice G.axis b) : WeightDiamondIwasawaAlgebra G.D c →+* Sl.Λ := (Sl.s.comp G.fam.toW).comp (algebraMap _ _)

theorem wt_eq {b} (Sl : Slice G.axis b) (s) : wt Sl s = Sl.s (G.fam.toW (algebraMap _ _ s)) := 
  (RingHom.comp_apply (Sl.s.comp G.fam.toW) (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _) s).trans (RingHom.comp_apply Sl.s G.fam.toW _)

theorem wt_of {b} (Sl : Slice G.axis b) {s : WeightDiamondIwasawaAlgebra G.D c} {t} (h : Iwasawa.mapCoeff _ (ArtinGalois.Fam.oW c) s = t) : wt Sl s = Sl.s (G.fam.sW t) :=
  (wt_eq Sl s).trans (congrArg Sl.s ((CompletedScalarExtension.toW_algebraMap s).trans (congrArg G.fam.sW h)))

theorem coefToWitt_inclusion {c' : ArtinGalois.Fam.Coef J} (le : c.Ep ≤ c'.Ep) (o) : (ArtinGalois.Fam.oW c o).1 = (ArtinGalois.Fam.oW c' (ArtinGalois.Fam.Coef.inc le o)).1 := by
  rw [← Subring.subtype_apply, ← Subring.subtype_apply, CompletedScalarExtension.subtype_oW_eq_cstQ, CompletedScalarExtension.subtype_oW_eq_cstQ]; exact congrArg _ rfl

theorem wt_O {b} (Sl : Slice G.axis b) (o) :
    wt Sl (algebraMap c.O _ o) = algebraMap (G.A.IW b.c') _ (algebraMap b.c'.WW _ ((ArtinGalois.Fam.oW b.c').comp (ArtinGalois.Fam.Coef.inc b.le) o)) := 
  (wt_of Sl (Iwasawa.mapCoeff_algebraMap ..)).trans ((Sl.sO _ _ (coefToWitt_inclusion b.le o)).trans
    (congrArg (algebraMap (G.A.IW b.c') Sl.Λ) (congrArg (algebraMap b.c'.WW (G.A.IW b.c')) (RingHom.comp_apply (ArtinGalois.Fam.oW b.c') (ArtinGalois.Fam.Coef.inc b.le) o).symm)))

theorem wt_G {b} (Sl : Slice G.axis b) : ∃ δ : Dg G.D →* b.c'.WW, ∀ w d,
    wt Sl (Iwasawa.of c.O (w, d)) = algebraMap (G.A.IW b.c') _ (Iwasawa.of _ (G.axis.j w) * algebraMap b.c'.WW _ (δ d)) := by
  have (R : Type) [CommRing R] (f : b.c'.O →+* R) : ∃ δ : Dg G.D →* R, ∀ g, δ g = f (b.δ g) := ⟨f.toMonoidHom.comp ((Units.coeHom _).comp b.δ), fun _ => rfl⟩
  refine (this _ (ArtinGalois.Fam.oW b.c')).imp fun δ h w d => ?_
  exact (wt_of Sl (Iwasawa.mapCoeff_of ..)).trans ((Sl.sG w d).trans
    (congrArg (fun t => algebraMap (G.A.IW b.c') Sl.Λ (Iwasawa.of _ (G.axis.j w) * algebraMap b.c'.WW _ t)) (h d).symm))

theorem not_unit (g) : ¬ IsUnit (G.fam.toW (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (Iwasawa.of c.O g - 1))) := fun u => by
  have k (R : Type) [CommRing R] [Nontrivial R] (f : c.O →+* R) (φ : _ →* G.A.Wax) h :
      ¬ IsUnit (Iwasawa.mapCoeff _ f (ArtinGalois.Fam.iwasawaAlgebraMap (.id _) φ h (Iwasawa.of c.O g - 1))) := fun u => by
    simpa [ArtinGalois.Fam.iwasawaAlgebraMap] using u.map (Iwasawa.aug R _).toRingHom
  have := u.map G.axis.αW
  rw [G.axis.αWT, G.axis.αS] at this
  exact k _ _ _ _ this

open Polynomial in
def IsGenericAtPlace (B : Base J.p) (π : ℕ → Z.Form) (v : QPlace) (d f : ℕ) : Prop := ∃ α : Fin d → ℂ_[J.p]ˣ, (∀ᶠ m in NatHyperfilter, ((π m).H B.ι v).natDegree = d) ∧
  (∀ i, Tendsto (fun m => ((π m).H B.ι v).coeff i) NatHyperfilter (𝓝 ((∏ j, (1 - C (α j).1 * X)).coeff i))) ∧
  Pairwise fun i j => ∀ k : ℤ, (α i).1 ^ f ≠ (α j).1 ^ f * (J.p : ℂ_[J.p]) ^ k

open Polynomial in
theorem coeff_scale {R : Type} [CommRing R] {d} (α : Fin d → R) (q : R) (i) :
    (∏ j, (1 - C (α j * q) * X)).coeff i = (∏ j, (1 - C (α j) * X)).coeff i * q ^ i := by
  rw [← comp_C_mul_X_coeff, Polynomial.prod_comp]; simp [mul_assoc]

theorem exists_reps (K : DworkFamily.St.Fld) [NumberField K] : ∃ (I : Type) (_ : Fintype I) (r : I → QPlace), (∀ i, (r i).char = J.p) ∧
    ∀ v : QPlace, v.char = J.p → ∃ i, pl K v = pl K (r i) := by
  have fin : (pl K '' {v | v.char = J.p}).Finite := (Ideal.finite_factors (I := .span {(J.p : NumberField.RingOfIntegers K)}) (by simp [NeZero.ne])).subset (by
    rintro _ ⟨v, h, rfl⟩
    exact Ideal.dvd_span_singleton.2 (Ideal.mem_comap.2 (by rw [map_natCast, ← h.out]; exact v.char_mem)))
  choose r h e using fun i : pl K '' {v | v.char = J.p} => i.2
  exact ⟨_, fin.fintype, r, h, fun v h => ⟨_, (e ⟨_, v, h, rfl⟩).symm⟩⟩

end Gen

end ArtinSoluble.L.PatchedFamilies
