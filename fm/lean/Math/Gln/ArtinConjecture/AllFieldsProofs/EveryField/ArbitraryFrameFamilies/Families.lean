import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ArbitraryFrameFamilies
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)}

theorem pKer_le_clKer {x : F.G} (hx : ↑x ∈ EisensteinLadder.pKer S) : x ∈ clKer F.G S.set := by
  refine Subgroup.mem_sInf.2 fun U hU => ?_
  obtain ⟨o, com, ⟨N, hN⟩, unr⟩ := hU
  refine (Subgroup.mem_map_iff_mem F.G.subtype_injective).1 (Subgroup.mem_sInf.1 hx (U.map F.G.subtype)
    ⟨⟨F.K.isOpen.isOpenMap_subtype_val _ o, Subgroup.map_subtype_le _, ?_, N, fun g hg => ⟨⟨g, hg⟩ ^ p ^ N, hN _, rfl⟩⟩,
      fun w hw g m => ⟨⟨g, m.2⟩, unr w hw m.1, rfl⟩⟩)
  rintro g hg _ ⟨u, hu, rfl⟩
  refine ⟨⟨g, hg⟩ * u * ⟨g, hg⟩⁻¹, ?_, rfl⟩
  have := U.mul_mem (com (Subgroup.commutator_mem_commutator (Subgroup.mem_top (⟨g, hg⟩ : F.G)) (Subgroup.mem_top u))) hu
  rwa [commutatorElement_def, inv_mul_cancel_right] at this

theorem restrict (h0 : I0 n b S ≤ z.ker) (l : S ≤ T) (hT : T.Full) {I : T.primes → Finset (Fin (n + 1))}
    (hI : (z.at l).Contributes I) :
    z.Contributes (fun v : S.primes => I ⟨v.1, primes_subset.2 l v.2⟩) ∧ ∃ ω : F.G →* z.k,
      (IsCont (Y n b S) fun g => ω g) ∧ clKer F.G S.set ≤ ω.eqLocus 1 ∧
      ∀ (v : T.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g := by
  obtain ⟨fam, ω0, has, cont, loc⟩ := (⟨hI.1, ArtinAllFieldsProofs.TripleLevelChange.exists_global ((I0_le_at l).2 h0) (BaseChange₃.hypU_of_full hT) hI⟩ : _ ∧ ∃ ω : F.G →* (z.at l).k, T.Has (ω.toHomUnits) ∧ IsCont (Y n b T) ω ∧ ∀ (v : T.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, (z.at l).pt.χ i g)
  let ω : F.G →* z.k := ω0
  have c : IsCont (Y n b S) fun g => ω g := CharacterFamilies.isCont_lower l cont
  have cl := CharacterFamilies.isClosed_eqLocus c CharacterFamilies.isCont_one
  have loc' : ∀ (v : T.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g := fun v g hg =>
    (loc v g hg).trans (Finset.prod_congr rfl fun i _ => CharacterFamilies.at_χ l i g)
  have kT : clKer F.G T.set ≤ ω.eqLocus 1 := fun g hg => by
    show ω g = 1
    exact congrArg Units.val (has g hg)
  have kS : clKer F.G S.set ≤ ω.eqLocus 1 := CharacterFamilies.clKer_le cl kT fun v hv hv' x hx => by
    show ω x = 1
    rw [loc' ⟨v, hv⟩ x (Place.I_le_D _ hx)]
    exact CharacterFamilies.prod_χ_unr _ ⟨v.place, mt S.mem_primes.2 hv', hx⟩
  refine ⟨ArtinAllFieldsProofs.TripleLevelChange.contributes_of h0 (ω := ω) (fun g hg => Units.ext (kS hg)) ?_ fun v => loc' ⟨v.1, primes_subset.2 l v.2⟩,
    ω, c, kS, loc'⟩
  obtain ⟨r, r0, rN, hr⟩ := fam
  exact ⟨r, r0, rN, fun v => hr _⟩

theorem exists_eq_smul_of_vanish_on_deep_primes (hL : S.L1) :
    ∀ η ∈ S.homs (ZMod p), (∀ w ∈ {w | w ∈ S.primes ∧ Deep w}, ∀ x ∈ Dec w, η x = 0) → ∃ c : ZMod p, η = c • F.σ := by
  intro η hη h
  refine hL η hη fun w hw d g hg => ?_
  have st : (F.prime w).place ∈ S := by
    rw [← F.mover_smul]; exact (S.isLevel.stable.smul_mem_iff (F.mover_mem w)).2 hw
  let m : F.G := ⟨_, F.mover_mem w⟩
  have := h (F.prime w) ⟨S.mem_primes.2 st, CharacterFamilies.deep_prime d⟩ (m * g * m⁻¹) (CharacterFamilies.conj_mem_Dec hg)
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (η x)) hη.1
  have e : f (m * g * m⁻¹) = 1 := congrArg Multiplicative.ofAdd this
  rw [map_mul, map_mul, map_inv, mul_comm (f m), mul_inv_cancel_right] at e
  exact congrArg Multiplicative.toAdd e

theorem eq_on_ker (hL : S.L1) {f f' : F.G →* z.k} (a : IsCont (Y n b S) fun g => f g)
    (a' : IsCont (Y n b S) fun g => f' g) (k : clKer F.G S.set ≤ f.eqLocus 1) (k' : clKer F.G S.set ≤ f'.eqLocus 1)
    (h : ∀ v ∈ S.primes, Deep v → ∀ g ∈ Dec v, f g = f' g) {g : F.G} (hg : F.ε g = 1) : f g = f' g := by
  refine CharacterFamilies.mem_of_l1 (V := {w | w ∈ S.primes ∧ Deep w}) (exists_eq_smul_of_vanish_on_deep_primes hL) (CharacterFamilies.isClosed_eqLocus a a')
    (CharacterFamilies.clKer_le_eqLocus k k') (fun w hw => hw.2) (fun w hw x hx => ?_) hg
  exact h w hw.1 hw.2 x hx

end ArtinAllFieldsProofs.ArbitraryFrameFamilies
