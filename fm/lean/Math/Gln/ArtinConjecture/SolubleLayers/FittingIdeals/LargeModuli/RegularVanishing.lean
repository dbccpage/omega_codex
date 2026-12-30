import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Regularity
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.EulerPolynomials
namespace ArtinSoluble.R.Setting
open Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} {w : Place p} {k G : Type} [Field k] [CommGroup G]
  [TopologicalSpace G] [IsFiniteZpModule p G]

theorem IsLarge.regular_twistBy {A ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [PComplete p A] [Fintype ι] [DecidableEq ι] (h : D.IsLarge S) (hc : D.CStable S)
    (ρ : MatRep D.GK ι A) (π : D.GK →ₜ* G) (t : G →ₜ* D.T S) (ht : ∀ g, t (π g) = D.toT S g) (x : Iwasawa A G →+* k)
    (hx : (RingHom.ker x).height ≤ 1) (A' : Type) [CommRing A'] [Algebra A' k] (hw : w ∈ S) :
    localInv ((ρ.twistBy π).map x).lin w = ⊥ ∧ localInv (((ρ.twistBy π).map x).tate A').lin w = ⊥ :=
  h.regular hc π t ht x hx _ (fun g => ⟨ρ g, by ext i j; simp [MatRep.twistBy_apply]⟩) A' hw

variable (k) in
theorem IsLarge.exists_galVec_ne_zero {X : Slice D} {y : D.Pt X.toSliceRing} {x : D.W} {𝓕 : Filter D.Probe}
    {P : D.Probe → Prop} [Algebra (Iwasawa X.Λbar G) k] (h : D.IsLarge S) (hc : D.CStable S) (π : D.GK →ₜ* G)
    (hπ : ∀ g, toCl _ S g = 1 → π g = 1) (e : G →ₜ* D.T S) (he : ∀ g, e (π g) = D.toT S g) (φ : G →ₜ* D.Γ)
    (hφ : ∀ g, φ (π g) = D.toΓ g) (hk : (RingHom.ker (algebraMap (Iwasawa X.Λbar G) k)).height ≤ 1)
    (hky : ∀ a, algebraMap _ k a = 0 → push X.Λbar φ a ∈ y.asIdeal) (hy : D.MemOpenSet y) (h𝓕 : D.Generic X.toSliceRing x 𝓕)
    (hsim : ∀ᶠ q in 𝓕, D.Simple y q) (hP : ∀ᶠ q in 𝓕, P q) (t b : Bool) :
    ∃ J : Finset D.Probe, (⊤ : D.Layer).Splits J ∧ (∀ q ∈ J, P q) ∧
      (((X.V.twist (D.branch _ b)).twistBy π).base k).Lined (Iwasawa X.Λbar G) (D.side t) S (S \ (D.side t).P)
        (fun q : J => q.1.toMarked) (fun _ => Pi.single 0 1) ∧
      (((X.V.twist (D.branch _ b)).twistBy π).base k).galVec (Iwasawa X.Λbar G) S (S \ (D.side t).P)
        (fun q : J => q.1.toMarked) (fun _ => Pi.single 0 1) (Charts.sel Finset.univ) ≠ 0 := by
  have : CA.IsCNL X.Λbar := CA.isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  have : CA.IsCNL (Iwasawa X.Λbar G) := {}
  have hr := fun w => h.regular_twistBy (w := w) hc (X.V.twist (D.branch _ b)) π e he _ hk (Iwasawa X.Λbar G)
  refine h𝓕.exists_galVec_ne_zero hy hsim hP ?_ (MatRep.IsRep.base ?_ k) (.xi (by simpa using D.K_le_E) h.toIsLevel)
    (fun v hv => (hr v hv.1).1) fun v hv => (hr v hv.1).2
  · have := (near_map h.toIsPrimeSet π hπ φ hφ (algebraMap _ k) hky).twist_ω (χ := D.branch k b) fun _ => D.branch_Kω b
    rwa [X.twistBy_eq_Vtw, show ((D.Vtw X.toSliceRing π).twist (D.branch _ b)).base k =
      ((D.Vtw X.toSliceRing π).base k).twist (D.branch k b) by ext g i j; simp]
  · rw [X.twistBy_eq_Vtw]
    refine (Vtw_isRep π h.pPlaces_subset fun g ⟨w, hw, hg⟩ => hπ g (by rw [← cl_coe, cl_eq_one_of_mem_I hw hg])).twist
      (isCont_char_iff.2 fun n => ?_) fun g ⟨w, _, hg⟩ => D.branch_Kω b (D.inertia_mem_Kω hg)
    filter_upwards [(continuous_subtype_val.tendsto (1 : D.GK)).eventually_mem D.Kω.mem_nhds_one] with g hg
    simp [D.branch_Kω b hg]

end ArtinSoluble.R.Setting
