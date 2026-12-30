import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.UnramifiedPlaces.SatakeParameters
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.UnramifiedPlaces.Inert
noncomputable section
namespace ArtinSoluble.X.D10.UnramifiedCharacters₂
open Filter ArtinSoluble.Z ArtinSoluble.Z.Form ArtinSoluble.Z.Form.FC Matrix
open LocalCorrespondence (WD LF lf)
open LocalCorrespondence.LF (deg nrm)
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {π π' : Form} {v : QPlace} {χ ω : GQ → ℂ_[p]}
open ArtinGalois.ZZ (ForallPadicBases IsDual)
open ArtinGalois.Z (IsCC)

def _root_.ArtinSoluble.X.D10.LocEx : Prop := ForallPadicBases fun p _ B => ∀ (π : Form) (v : QPlace), π.G ≤ B.E → v.char ≠ p →
  (∀ χ π', π.IsTwist B.ι χ π' → (∀ (n : Type) (γ : n → GQ → ℂ_[p]), π.IsSumAt B.ι v γ → π'.IsSumAt B.ι v fun i => γ i * χ) ∧
    ((∀ i ∈ π.G, i ∈ v.I → χ i = 1) → π.Unr v → π'.Unr v)) ∧
  (π.Unr v → ∃ a : Multiset ℂ, a.card = π.N ∧ 0 ∉ a ∧ π.euler (π.pl v) = ofRoots a ∧
    (∀ π', IsDual π π' → π'.Unr v ∧ π'.euler (π'.pl v) = ofRoots (a.map (·⁻¹))) ∧
    (∀ ω, IsCC B.ι π ω → (∀ i ∈ π.G, i ∈ v.I → ω i = 1) ∧ ∀ φ, IsFrob π.G v φ → ω φ = B.ι a.prod) ∧
    (∀ c, π.Polarised c → c ∉ π.G → π.pl (c • v) = π.pl v → a.map (·⁻¹) = a ∧ ((∀ i ∈ v.I, c⁻¹ * i ∉ π.G) → a.prod = 1)) ∧
    ((∀ z ∈ a, ‖B.ι z‖ = 1) → ∃ γ : Fin π.N → GQ → ℂ_[p], π.IsSumAt B.ι v γ ∧ ∀ j, ∀ i ∈ π.G, i ∈ v.I → γ j i = 1))

theorem _root_.ArtinSoluble.X.D10.locEx_of (W : ArtinGalois.ZZ.LocWell) : LocEx := fun p _ B iso π v le ne => by
  refine ⟨fun χ π' t => twist_loc t ne, fun u => ?_⟩
  have tc : ArtinGalois.ZZ.IsOverTotallyComplexField π := fun g m => B.imaginary <| by
    simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (le m) g⁻¹
  obtain ⟨d, h⟩ := exists_sat u
  obtain ⟨ω, ch, hω⟩ := exists_cc_sat B.ι π
  have ae : ∀ᶠ v in almostAll, (∀ i ∈ π.G, i ∈ v.I → ω i = 1) ∧ ∀ φ, IsFrob π.G v φ → ω φ = -(π.H B.ι v).coeff π.N := by
    filter_upwards [(W.2.2.1 π tc).and ((eventually_ne_atTop p).comap QPlace.char)] with v ⟨u, ne⟩
    obtain ⟨d, h⟩ := exists_sat u
    rw [Form.H, Polynomial.coeff_map, top_sat h, B.ι.map_neg, neg_neg]; exact hω v d ne h
  obtain ⟨un, val⟩ := hω v d ne h
  refine ⟨sat (lf (π.pl v)) d π.x, card_sat, zero_sat, euler_sat h, fun π' k => ?_, fun ω' k => ?_, fun c pol _ fix => ?_,
    exists_sum (fun z => (iso _).1 ⟨z, rfl⟩) h⟩
  · simpa only [one_smul] using dual_sat (π' := π') W tc 1 (by simp [k.1]) (by simpa only [one_smul] using k.2) h
  · have e := PadicHeckeCharacter.eq_of_frob (K := π.K) k.1.cont ch.cont (by filter_upwards [k.2, ae] with v a b φ f using (a φ f).trans (b.2 φ f).symm)
    exact ⟨fun i a b => (e i a).trans (un i a b), fun φ f => (e φ f.1).trans (val φ f)⟩
  have e := (dual_sat W tc c pol.field pol.dual h).2
  rw [fix, euler_sat h] at e
  have z : 0 ∉ sat (lf (π.pl v)) d π.x := zero_sat
  generalize sat (lf (π.pl v)) d π.x = a at e z val ⊢
  have inv : a.map (·⁻¹) = a := by rw [← TwistParameter.roots_eq z, e, TwistParameter.roots_eq (by simpa)]; simp
  obtain ⟨φ, fr⟩ := PartialLFunctionIdentity.exists_frob π v
  refine ⟨inv, fun inert => (map_eq_one_iff B.ι B.ι.injective).1 ((val φ fr).symm.trans (inert_one pol ch ?_ fix inert un fr ?_))⟩
  · filter_upwards [ae, pol.central] with v a b fix
    rwa [Form.H, Polynomial.coeff_map, b fix, B.ι.map_neg, neg_neg, B.ι.map_one] at a
  · rw [val φ fr, ← map_pow, sq, (mul_eq_one_iff_inv_eq₀ (Multiset.prod_ne_zero z)).2 (a.prod_map_inv'.symm.trans (congrArg _ inv)), B.ι.map_one]

end ArtinSoluble.X.D10.UnramifiedCharacters₂
