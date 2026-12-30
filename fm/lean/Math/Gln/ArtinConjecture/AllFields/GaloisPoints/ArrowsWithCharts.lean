import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowMatrices.MatrixModel
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowMatrices.UniversalPointRatios
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowCount.ArrowsAtPoint
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

section
variable {A : Type} [CommRing A] [IsCNL A] [ResFin p A] {I : Ideal A} {ℓ : F.G → A} (hp : (p : A) ∈ I)
  (h1 : ℓ 1 - 1 ∈ I) (hm : ∀ g h, ℓ (g * h) - ℓ g * ℓ h ∈ I) (hc : IsCont A ℓ) (hu : ∀ g ∈ inertiaOff F.G S.set, ℓ g - 1 ∈ I)
  (sl : F.Prime → A) (side : Bool) (u : F.Prime → F.G → A)

variable (S ℓ) in
abbrev arrowsOf {M : Type} [CommRing M] [Algebra A M] (f : A → M) := arrows S A (f ∘ ℓ) (f ∘ sl) side fun v => f ∘ u v

include hp h1 hm hc hu
theorem finite_arrowsOf {z : Point A} (h : I ≤ z.ker) : FiniteDimensional z.k (arrowsOf S ℓ sl side u z.f) := by
  obtain ⟨c, k, _, _, Q, U, V, H⟩ := ArtinAllFieldsProofs.YArrows1.exists_model (p := p) (sl := sl) (side := side) (u := u) h1 hm hc hu
  exact H.finite (K := z.k) fun a ha => h ha
theorem openOn_arrowsOf (r : ℕ) : OpenOn I fun z => finrank z.k (arrowsOf S ℓ sl side u z.f) ≤ r := by
  obtain ⟨c, k, _, _, Q, U, V, H⟩ := ArtinAllFieldsProofs.YArrows1.exists_model (p := p) (sl := sl) (side := side) (u := u) h1 hm hc hu
  exact H.openOn r
open TrivSqZeroExt in
theorem arrowsOf_deform {y z : Point A} (hy : I ≤ y.ker) (le : y.ker ≤ z.ker)
    (e : finrank y.k (arrowsOf S ℓ sl side u y.f) = finrank z.k (arrowsOf S ℓ sl side u z.f))
    {d} (hd : d ∈ Der z.f y.ker) {h} (hh : h ∈ arrowsOf S ℓ sl side u z.f) :
    ∃ h' ∈ arrowsOf S ℓ sl side u fun a => (inl (z.f a) + inr (d a) : DualNumber z.k), fst ∘ h'.1 = h.1 ∧ fst ∘ h'.2 = h.2 := by
  obtain ⟨c, k, _, _, Q, U, V, H⟩ := ArtinAllFieldsProofs.YArrows1.exists_model (p := p) (sl := sl) (side := side) (u := u) h1 hm hc hu
  exact H.deform hp hy le e hd hh _ fun _ => rfl
end

variable {i l : Fin (n + 1)}
theorem openOn_corank (i l) (r : ℕ) : OpenOn (I0 n b S) fun z => z.corank i l ≤ r := by
  have h := (isLocPt_universalPoint n b S).toIsPt.toIsFlagged
  obtain ⟨J, hJ⟩ := openOn_arrowsOf (S := S) (ℓ := (upt n b S).ratio i l) p_mem_I0
    (by simp [ArtinAllFieldsProofs.YArrows1.ratio_one h]) (ArtinAllFieldsProofs.YArrows1.ratio_mul_sub i l) (ArtinAllFieldsProofs.YArrows1.ratio_cont h i l)
    (fun g hg => by simp [ArtinAllFieldsProofs.YArrows1.ratio_unr h i l hg]) ((upt n b S).slope b i l) (decide (l < i))
    (fun _ g => (upt n b S).ratio i l g - 1) (r + 1)
  refine ⟨J, fun z hz => Iff.trans ?_ (hJ z hz)⟩
  have e : z.arrows i l = arrowsOf S ((upt n b S).ratio i l) ((upt n b S).slope b i l) (decide (l < i))
      (fun _ g => (upt n b S).ratio i l g - 1) z.f := by
    simp only [Point.arrows, Point.arrowsWith, arrowsOf, Point.pt, ArtinAllFieldsProofs.YArrows1.map_ratio, ArtinAllFieldsProofs.YArrows1.map_slope,
      Function.comp_def, map_sub, map_one]
  show finrank z.k (z.arrows i l) - 1 ≤ r ↔ _
  rw [e]
  exact ⟨fun a => by omega, fun a => by omega⟩
theorem openOn_coranks (r : ℕ) : OpenOn (I0 n b S) fun z => z.coranks ≤ r := by
  obtain ⟨J, hJ⟩ := ArtinAllFieldsProofs.YArrows1.openOn_sum_le (I := I0 n b S) ((Finset.univ : Finset (Fin (n + 1))).sigma fun l => Finset.Iio l)
    (fun z a => z.corank a.2 a.1) (fun a _ => openOn_corank a.2 a.1) r
  refine ⟨J, fun z hz => Iff.trans ?_ (hJ z hz)⟩
  simp only [Point.coranks, Finset.sum_sigma]

variable (h0 : I0 n b S ≤ z.ker)
include h0
theorem exists_ratioRep (i l) : ∃ ρ : MatRep F.G Unit z.k, ρ.IsRep (Y n b S) S.set ∧ ∀ g, ρ g () () = z.pt.ratio i l g :=
  ArtinAllFieldsProofs.YArrows1.exists_rep z h0 i l
theorem arrowsWith_at (h : S ≤ T) (hT : T.IsDeep) (i l u) : (z.at h).arrowsWith i l u = z.arrowsWith i l u :=
  ArtinAllFieldsProofs.YArrows1.arrowsWith_lower z h0 h hT i l u
theorem corank_at (h : S ≤ T) (hT : T.IsDeep) (i l) : (z.at h).corank i l = z.corank i l := by
  have e : (z.at h).arrows i l = z.arrows i l := by
    refine (arrowsWith_at h0 h hT i l _).trans ?_
    show arrows _ _ _ _ _ _ = arrows _ _ _ _ _ _
    simp only [Point.pt_at]; rfl
  exact congrArg (fun N : Submodule z.k ((F.G → z.k) × (F.Prime → z.k)) => finrank z.k N - 1) e
theorem cobd_mem_arrows (i l) :
    (fun g => z.pt.ratio i l g - 1, fun v => if Wild v ∧ up v = decide (l < i) then 1 else 0) ∈ z.arrows i l := ArtinAllFieldsProofs.YArrows2.cobd_mem h0 i l
theorem entry_mem_arrows (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : (z.pt.entry i l, fun v => -z.pt.k v i l) ∈ z.arrows i l := ArtinAllFieldsProofs.YArrows2.entry_mem h0 h
theorem corank_pos (ok : Ok n b S) (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : 0 < z.corank i l := by
  obtain ⟨ρ, hρ, he⟩ := exists_ratioRep h0 i l
  have := ArtinAllFieldsProofs.YArrows2.pos h0 hρ he ok h
  unfold Point.corank
  omega
theorem corank_symm (hS : S.IsDeep) (i l) : z.corank i l = z.corank l i := by
  rcases eq_or_ne i l with rfl | hil
  · rfl
  obtain ⟨ρ, hρ, he⟩ := exists_ratioRep h0 i l
  unfold Point.corank
  rw [ArtinAllFieldsProofs.YArrows2.symm h0 hρ he hS hil]
theorem collides_of_frob (hv : Deep v) (h : z.pt.χ i (frob v) = z.pt.χ l (frob v)) : ∀ g ∈ Dec v, z.pt.χ i g = z.pt.χ l g := ArtinAllFieldsProofs.YArrows2.collides h0 hv h
theorem corank_eq_selmerCorank (hS : S.IsDeep) (h : i < l) (hd : ∀ w ∈ S.primes, Deep w → z.pt.χ i (frob w) ≠ z.pt.χ l (frob w))
    (ρ : MatRep F.G Unit z.k) (hρ : ∀ g, ρ g () () = z.pt.ratio i l g) : z.corank i l = selmerCorank (Y n b S) S ρ := by
  obtain ⟨ρ', hρ', he⟩ := exists_ratioRep h0 i l
  obtain rfl : ρ = ρ' := DFunLike.ext _ _ fun g => Matrix.ext fun a c => (hρ g).trans (he g).symm
  unfold Point.corank
  rw [ArtinAllFieldsProofs.YArrows2.eq_selmerCorank h0 hρ' he hS h hd, add_tsub_cancel_left]

end ArtinAllFields.Gal
