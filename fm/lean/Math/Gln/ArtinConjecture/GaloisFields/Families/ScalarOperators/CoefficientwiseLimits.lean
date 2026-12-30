import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Families.AuxiliaryOperators
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_one
open ArtinSoluble
variable {p : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
variable {A R : Type} [CommRing A] [CommRing R]

theorem finite_quot {p : ℕ} [IsFiniteZpModule p G] (U : OpenSubgroup G) : Finite (G ⧸ U.toSubgroup) := by
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  exact finite_of_compact_of_discrete

theorem eq_evalLevel [PComplete p A] (h : Iwasawa A G →+* R) (χ : G →* Rˣ) (U : OpenSubgroup G)
    (hU : ∀ g ∈ U, χ g = 1) (hg : ∀ g, h (Iwasawa.of A g) = χ g) (x : Iwasawa A G) :
    h x = Iwasawa.evalLevel (h.comp (algebraMap A _)) χ U hU (Iwasawa.proj U x) := by
  have hk : ∀ z : Iwasawa A G, Iwasawa.proj U z = 0 → h z = 0 := by
    intro z hz
    have hz' : z ∈ RingHom.ker (Iwasawa.proj (A := A) U) := hz
    rw [Iwasawa.ker_proj, Iwasawa.augIdeal] at hz'
    have : Ideal.span ((fun g => Iwasawa.of A g - 1) '' (U : Set G)) ≤ RingHom.ker h := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hgU, rfl⟩
      simp [hg, hU g hgU]
    exact this hz'
  suffices H : ∀ (q : Iwasawa.Level A U) (x : Iwasawa A G), Iwasawa.proj U x = q →
      h x = Iwasawa.evalLevel (h.comp (algebraMap A _)) χ U hU q from H _ x rfl
  intro q
  induction q using Iwasawa.Level.induction with
  | single g a =>
    intro x hx
    have := hk (x - algebraMap A _ a * Iwasawa.of A g) (by
      rw [map_sub, map_mul, hx, Iwasawa.proj_algebraMap, Iwasawa.proj_of]
      simp [MonoidAlgebra.single_mul_single])
    rw [map_sub, sub_eq_zero, map_mul, hg] at this
    rw [this, Iwasawa.evalLevel_single]
    rfl
  | add a b ha hb =>
    intro x hx
    obtain ⟨y, hy⟩ := Iwasawa.proj_surjective U a
    have := hb (x - y) (by rw [map_sub, hx, hy, add_sub_cancel_left])
    rw [map_add, ← ha y hy, ← this, map_sub, add_sub_cancel]

theorem transition_coeff {A : Type} [CommRing A] {U V : OpenSubgroup G} (h : U ≤ V) [Fintype (G ⧸ U.toSubgroup)]
    (y : Iwasawa.Level A U) (q : G ⧸ V.toSubgroup) :
    (Iwasawa.transition A h y).coeff q = ∑ r : G ⧸ U.toSubgroup,
      if QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h r = q then y.coeff r else 0 := by
  induction y using Iwasawa.Level.induction with
  | single g a =>
    rw [Iwasawa.transition_single, Finset.sum_eq_single (g : G ⧸ U.toSubgroup)]
    · simp [Finsupp.single_apply]
      rfl
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  | add a b ha hb =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split <;> simp

theorem evalLevel_sum {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (χ : G →* Rˣ) (U : OpenSubgroup G)
    (hU : ∀ g ∈ U, χ g = 1) [Fintype (G ⧸ U.toSubgroup)] (y : Iwasawa.Level A U) :
    Iwasawa.evalLevel f χ U hU y =
      ∑ q : G ⧸ U.toSubgroup, f (y.coeff q) * (QuotientGroup.lift U.toSubgroup χ hU q : Rˣ) := by
  induction y using Iwasawa.Level.induction with
  | single g a =>
    rw [Iwasawa.evalLevel_single, Finset.sum_eq_single (g : G ⧸ U.toSubgroup)]
    · simp
      rfl
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib, add_mul]

theorem evalLevel_congr {A R : Type} [CommRing A] [CommRing R] {f f' : A →+* R} {χ χ' : G →* Rˣ} (U : OpenSubgroup G)
    {hU : ∀ g ∈ U, χ g = 1} {hU' : ∀ g ∈ U, χ' g = 1} (hf : f = f') (hχ : χ = χ') (y : Iwasawa.Level A U) :
    Iwasawa.evalLevel f χ U hU y = Iwasawa.evalLevel f' χ' U hU' y := by
  subst hf hχ
  rfl

theorem exists_coeff_limit {p : ℕ} [IsFiniteZpModule p G] {F A W : Type} [NormedField F] [CommRing A] [CommRing W]
    (i : A →+* F) (j : W →+* Ultra F) (hj : Function.Injective j)
    (hlim : ∀ a : ℕ → A, ∃ w, Ultra.HasLim (fun n => i (a n)) (j w)) (y : ℕ → Iwasawa A G) :
    ∃ z : Iwasawa W G, ∀ (U : OpenSubgroup G) (ψ : G →* Fˣ) (hψ : ∀ g ∈ U, ψ g = 1),
      Ultra.HasLim (fun n => Iwasawa.evalLevel i ψ U hψ (Iwasawa.proj U (y n)))
        (Iwasawa.evalLevel j ((Units.map (algebraMap F (Ultra F)).toMonoidHom).comp ψ) U
          (fun g hg => by simp [hψ g hg]) (Iwasawa.proj U z)) := by
  choose L' hL' using hlim
  have : ∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup) := fun U => finite_quot (p := p) U
  let _ : ∀ U : OpenSubgroup G, Fintype (G ⧸ U.toSubgroup) := fun U => Fintype.ofFinite _
  let L : ∀ U : OpenSubgroup G, Iwasawa.Level W U := fun U =>
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun q => L' fun n => (Iwasawa.proj U (y n)).coeff q)
  have hL : ∀ U q, Ultra.HasLim (fun n => i ((Iwasawa.proj U (y n)).coeff q)) (j ((L U).coeff q)) :=
    fun U q => hL' (fun n => (Iwasawa.proj U (y n)).coeff q)
  have hc : ∀ (U V : OpenSubgroup G) (h : U ≤ V), Iwasawa.transition W h (L U) = L V := by
    intro U V h
    ext q
    apply hj
    refine Ultra.HasLim.unique ?_ (hL V q)
    have e1 : ∀ n, i ((Iwasawa.proj V (y n)).coeff q) = ∑ r : G ⧸ U.toSubgroup,
        if QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h r = q then
          i ((Iwasawa.proj U (y n)).coeff r) else 0 := by
      intro n
      rw [← Iwasawa.transition_proj h (y n), transition_coeff, map_sum]
      exact Finset.sum_congr rfl fun r _ => by split <;> simp
    simp only [e1]
    rw [transition_coeff, map_sum]
    refine Ultra.HasLim.sum _ fun r _ => ?_
    split
    · exact hL U r
    · simpa using Ultra.HasLim.zero
  refine ⟨Iwasawa.mk L hc, fun U ψ hψ => ?_⟩
  rw [Iwasawa.proj_mk, evalLevel_sum]
  simp only [evalLevel_sum]
  refine Ultra.HasLim.sum _ fun q _ => (hL U q).mul ?_
  induction q using QuotientGroup.induction_on with
  | _ g => exact Ultra.HasLim.const _

end ArtinGaloisProofs.F8_one
