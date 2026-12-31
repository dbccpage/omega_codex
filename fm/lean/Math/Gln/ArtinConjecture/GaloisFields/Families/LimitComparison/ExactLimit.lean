import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.HomotopyInverse
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.CommutingIdempotents
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam
variable {A : Type} [CommRing A] {I : ℕ → Ideal A} {a b : ℕ → ℕ} {τ : Type}

def Good {R : Type} [CommRing R] (φ : A →+* R) (dY : DifferentialFamily A a) (dZ : DifferentialFamily A b) (E : EndomorphismFamily A b) (tY : τ → EndomorphismFamily A a) (tZ : τ → EndomorphismFamily A b)
    (F : MatrixFamily R a b) (G : MatrixFamily R b a) : Prop :=
  IsCM (dp φ dY) (dp φ dZ) F ∧ IsCM (dp φ dZ) (dp φ dY) G ∧ MatrixFamiliesHomotopic (dp φ dY) (dp φ dY) (cmp G F) (fun _ => 1) ∧
    MatrixFamiliesHomotopic (dp φ dZ) (dp φ dZ) (cmp F G) (mp φ E) ∧
    ∀ t, MatrixFamiliesHomotopic (dp φ dY) (dp φ dZ) (cmp F (mp φ (tY t))) (cmp (mp φ (tZ t)) F)

theorem good_map {R S : Type} [CommRing R] [CommRing S] (φ : A →+* R) (ψ : R →+* S) {dY : DifferentialFamily A a} {dZ : DifferentialFamily A b} {E : EndomorphismFamily A b}
    {tY : τ → EndomorphismFamily A a} {tZ : τ → EndomorphismFamily A b} {F : MatrixFamily R a b} {G : MatrixFamily R b a} (h : Good φ dY dZ E tY tZ F G) :
    Good (ψ.comp φ) dY dZ E tY tZ (mp ψ F) (mp ψ G) := by
  obtain ⟨hF, hG, h1, h2, h3⟩ := h
  refine ⟨hF.map ψ, hG.map ψ, ?_, ?_, fun t => ?_⟩
  · have := h_mp ψ h1
    rw [mp_cmp, mp_one] at this
    exact this
  · have := h_mp ψ h2
    rw [mp_cmp] at this
    exact this
  · have := h_mp ψ (h3 t)
    rw [mp_cmp, mp_cmp] at this
    exact this

theorem cm_lim (hc : Cplt I) {c c' : ℕ → ℕ} {d : DifferentialFamily A c} {d' : DifferentialFamily A c'} {F : MatrixFamily A c c'}
    (h : ∀ j, IsCM (dp (Ideal.Quotient.mk (I j)) d) (dp (Ideal.Quotient.mk (I j)) d') (red I j F)) : IsCM d d' F := by
  intro i
  ext r s
  refine sub_eq_zero.1 (hc.sep _ fun j => Ideal.Quotient.eq.1 ?_)
  have h1 := congrFun (congrFun (h j i) r) s
  simp only [mp, dp, ← Matrix.map_mul] at h1
  exact h1

theorem limit (hc : Cplt I) {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0 ∧ b i = 0) {dY : DifferentialFamily A a} {dZ : DifferentialFamily A b} {E : EndomorphismFamily A b}
    {tY : τ → EndomorphismFamily A a} {tZ : τ → EndomorphismFamily A b}
    (h : ∀ j, ∃ F G, Good (Ideal.Quotient.mk (I j)) dY dZ E tY tZ F G) :
    ∃ F G, Good (RingHom.id A) dY dZ E tY tZ F G := by
  have ha : ∀ i, m0 < i → a i = 0 := fun i hi => (hb i hi).1
  have hb' : ∀ i, m0 < i → b i = 0 := fun i hi => (hb i hi).2
  obtain ⟨⟨F, G⟩, hFG⟩ := ((reductionFamilySystem hc a b m0 hb').prod (reductionFamilySystem hc b a m0 ha)).konig
    (fun j => {p | Good (Ideal.Quotient.mk (I j)) dY dZ E tY tZ (red I j p.1) (red I j p.2)})
    (fun j => by
      obtain ⟨F, G, hg⟩ := h j
      obtain ⟨F', rfl⟩ := red_surj (I := I) j F
      obtain ⟨G', rfl⟩ := red_surj (I := I) j G
      exact ⟨(F', G'), hg⟩)
    (fun j l hjl p hp => by
      induction hjl with
      | refl => exact hp
      | step _ ih => exact ih (good_map _ (tr hc _) hp))
    (fun j x y hxy hx => by
      show Good _ _ _ _ _ _ (red I j y.1) (red I j y.2)
      rw [← reductionFamilySystem_eq hc hb' (congrArg Prod.fst hxy), ← reductionFamilySystem_eq hc ha (congrArg Prod.snd hxy)]
      exact hx)
  refine ⟨F, G, cm_lim hc fun j => (hFG j).1, cm_lim hc fun j => (hFG j).2.1, matrixFamiliesHomotopic_of_forall_quotient hc ha fun j => ?_,
    matrixFamiliesHomotopic_of_forall_quotient hc hb' fun j => ?_, fun t => matrixFamiliesHomotopic_of_forall_quotient hc hb' fun j => ?_⟩
  · simp only [red, mp_cmp, mp_one]; exact (hFG j).2.2.1
  · simp only [red, mp_cmp]; exact (hFG j).2.2.2.1
  · simp only [red, mp_cmp]; exact (hFG j).2.2.2.2 t

theorem good_level {R : Type} [CommRing R] (φ : A →+* R) {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0 ∧ b i = 0) {dY : DifferentialFamily A a}
    {dZ : DifferentialFamily A b} (dda : ∀ i, dY (i + 1) * dY i = 0) (ddb : ∀ i, dZ (i + 1) * dZ i = 0) {E : EndomorphismFamily A b} (hE : IsCM dZ dZ E)
    (hEE : E * E = E) {tY : τ → EndomorphismFamily A a} {tZ : τ → EndomorphismFamily A b} (_htY : ∀ t, IsCM dY dY (tY t))
    (hEt : ∀ t, MatrixFamiliesHomotopic dZ dZ (E * tZ t) (tZ t * E)) {F : MatrixFamily R a b} (hF : IsCM (dp φ dY) (dp φ dZ) F)
    (hinj : ∀ i, Function.Injective (cohomologyMapOfChainMap hF i))
    (hran : ∀ i, LinearMap.range (cohomologyMapOfChainMap hF i) = LinearMap.range (hh φ hE i))
    (hFt : ∀ t, MatrixFamiliesHomotopic (dp φ dY) (dp φ dZ) (cmp F (mp φ (tY t))) (cmp (mp φ (tZ t)) F)) :
    ∃ F G, Good φ dY dZ E tY tZ F G := by
  have hEE' : mp φ E * mp φ E = mp φ E := (mp_mul φ E E).symm.trans (congrArg (mp φ) hEE)
  have hP : ∀ i z, hh φ hE i (hh φ hE i z) = hh φ hE i z := fun i z => LinearMap.congr_fun
    (show hh φ hE i * hh φ hE i = hh φ hE i by rw [← baseChangedCohomologyMap_mul]; exact cohomologyMap_congr₄ (congrArg (mp φ) hEE) _ _ i) z
  have hF' : IsCM (dp φ dY) (dp φ dZ) (cmp (mp φ E) F) := cm_cmp (hE.map φ) hF
  have hsame : ∀ i, cohomologyMapOfChainMap hF' i = cohomologyMapOfChainMap hF i := fun i => LinearMap.ext fun z => by
    refine (LinearMap.congr_fun (cohomologyMap_comp (hE.map φ) hF hF' i) z).trans ?_
    obtain ⟨w, hw⟩ := (hran i).le (LinearMap.mem_range_self _ z)
    refine (congrArg (cohomologyMapOfChainMap (hE.map φ) i) hw.symm).trans ?_
    exact (hP i w).trans hw
  obtain ⟨G, hG, g1, g2⟩ := hinv hb (da := dp φ dY) (db := dp φ dZ)
    (fun i => by simp only [dp]; rw [← Matrix.map_mul, dda i, Matrix.map_zero _ (map_zero φ)])
    (fun i => by simp only [dp]; rw [← Matrix.map_mul, ddb i, Matrix.map_zero _ (map_zero φ)])
    hF' (hE.map φ) hEE' (by rw [← cmp_assoc]; exact congrArg (fun M => cmp M F) hEE')
    (fun i y hy hFy => by
      have h1 : cohomologyMapOfChainMap hF' i (Submodule.Quotient.mk ⟨y, hy⟩) = cohomologyMapOfChainMap hF' i 0 := by
        rw [map_zero, cohomologyMap_mk₇, Submodule.Quotient.mk_eq_zero]; exact hFy
      rw [hsame] at h1
      exact (Submodule.Quotient.mk_eq_zero ((Bd (dp φ dY) i).comap (Cy (dp φ dY) i).subtype)).1 (hinj i h1))
    (fun i z hz hEz => by
      have h1 : hh φ hE i (Submodule.Quotient.mk ⟨z, hz⟩) = Submodule.Quotient.mk ⟨z, hz⟩ := by
        exact (cohomologyMap_mk₇ (hE.map φ) i ⟨z, hz⟩).trans (congrArg Submodule.Quotient.mk (Subtype.ext hEz))
      obtain ⟨w, hw⟩ := (hran i).ge ⟨_, h1⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hsame, cohomologyMap_mk₇] at hw
      exact ⟨y.1, y.2, (Submodule.Quotient.eq ((Bd (dp φ dZ) i).comap (Cy (dp φ dZ) i).subtype)).1 hw.symm⟩)
  refine ⟨_, G, hF', hG, g1, g2, fun t => ?_⟩
  have h1 := h_left (hE.map φ) (hFt t)
  have h2 := h_right hF (h_mp φ (hEt t))
  rw [← cmp_assoc, ← cmp_assoc] at h1
  rw [mp_mul, mp_mul] at h2
  exact h_trans h1 (by rw [← cmp_assoc]; exact h2)
end ArtinGaloisProofs.LimitComplexComparison
