import Gln.ArtinConjecture.AllFields.GaloisPoints.SpecialLemmas
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DeepLevelPoints.Independence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DeepLevelPoints.Corank
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DeepLevelPoints.TripleCondition
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EntryCoboundaryIndependence
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.GenericPointOpenness ArtinAllFields.BaseChange₃ ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {y z : Point (Y n b S)}

theorem corank_spots' {i l : Fin (n + 1)} [(z.characterRatioPrimes i l).IsPrime] (dp : S.IsDeep) (h0 : I0 n b S ≤ z.ker) (h : i < l)
    (hc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w) : BaseChange₃.corank S (z.characterRatioPrimes i l) = z.corank i l :=
  (zeta_spots h0 dp h hc).2

theorem corank_spots_dec {i l : Fin (n + 1)} [(z.characterRatioPrimes i l).IsPrime] (dp : S.IsDeep) (h0 : I0 n b S ≤ z.ker) (h : i < l)
    (hd : ∀ w ∈ S.primes, ∃ g ∈ Dec w, z.pt.χ i g ≠ z.pt.χ l g) : BaseChange₃.corank S (z.characterRatioPrimes i l) = z.corank i l :=
  corank_spots' dp h0 h fun w hw C => by
    obtain ⟨g, hg, ne⟩ := hd (F.prime w) (by simpa using hw)
    exact ne ((collides_spots h0 w).1 C g hg)

theorem zeta'_spots (h0 : I0 n b S ≤ z.ker) (dp : S.IsDeep) (hS : S.Full) (hF : F.F1) (hs : z.pt.Spans) (j : Fin n)
    (free : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes j.castSucc j.succ) w) (hk : z.corank j.castSucc j.succ = 1) :
    S.zeta' ∈ z.characterRatioPrimes j.castSucc j.succ := by
  obtain ⟨s, hsU, ho, -, hkum, -, -⟩ := BaseChange₃.exists_root hS
  obtain ⟨u, hu, e⟩ := tripleAt_dzeta h0 dp hS.l1 hF hs j (spots_prime h0 _ _).1 free hk
  have fin : IsOfFinOrder s := orderOf_pos_iff.1 (ho ▸ pow_pos (Fact.out : p.Prime).pos _)
  have t0 : z.pt.tripleAt S j s = 0 := by
    refine ArtinAllFieldsProofs.TripleLevelChange.tripleAt_tors h0 j fin dp (fun v hv dv hc => free v.place (S.mem_primes.1 hv) ?_) fun v dv => ?_
    · exact (collides_spots h0 _).2 (by rw [Fld.prime_place]; exact collides_of_frob h0 dv hc)
    · refine (van_kummerClass_iff_of_hypU (hypU_of_full hS) hsU v).1 fun g hg => ?_
      rw [hkum, F.σ_eq_zero_iff]
      have he : eps p (g : _) = 1 := dv.2 ⟨hg, g.2⟩
      simp [he]
  have e0 := (e s hsU).symm.trans t0
  rw [hkum] at e0
  have hm : S.zetaDifferential F.σ ∈ z.characterRatioPrimes j.castSucc j.succ :=
    (ArtinAllFieldsProofs.TripleLevelChange.mem_spots h0).2 ((mul_eq_zero.1 e0).resolve_left hu)
  exact (dzeta_σ_mem (spots_prime h0 _ _).2).1 hm

theorem pos_of_le (dp : S.IsDeep) (hS : S.Full) (hF : F.F1) (hs : y.pt.Spans) (h0 : I0 n b S ≤ y.ker)
    (l : y.ker ≤ z.ker) {a c : Fin (n + 1)} (h : Pos z a c) : Pos y a c := by
  have m := spots_mono l a c
  refine ⟨fun e => ?_, fun e x => h.2 e (m x)⟩
  have L := h.1 e
  obtain ⟨hpr, hp⟩ := spots_prime h0 a c
  have free : ∀ w ∈ S, ¬ S.Collides (y.characterRatioPrimes a c) w := fun w x C => L.free w x fun g k => m (C g k)
  have := (spots_prime (h0.trans l) a c).1
  have kz : z.corank a c ≤ 1 := (zeta_spots (h0.trans l) dp (by omega) L.free).2 ▸ (isSimple_of_isLink L).corank_le
  have ky : y.corank a c = 1 := le_antisymm ((openOn_corank a c 1).of_le h0 l kz) (corank_pos h0 hs (.inl e))
  have hz : S.zeta ∈ y.characterRatioPrimes a c := (zeta_spots h0 dp (by omega) free).1.2 (by rw [ky]; exact Nat.one_pos)
  obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin n, j.castSucc = a ∧ j.succ = c := ⟨⟨a, by omega⟩, rfl, Fin.ext e⟩
  exact L.of_le m hp hz (zeta'_spots h0 dp hS hF hs j free ky)

theorem isSeed_of_le (dp : S.IsDeep) (hS : S.Full) (hF : F.F1) (hs : y.pt.Spans) (h0 : I0 n b S ≤ y.ker)
    (le : y.ker ≤ z.ker) (h : z.IsSeed) : y.IsSeed := by
  have P := seed_iff.1 ⟨h.seed, h.chain⟩
  obtain ⟨s, ch⟩ := seed_iff.2 fun a c => pos_of_le dp hS hF hs h0 le (P a c)
  exact ⟨h0, s, ch, fun v hv => apart_of_le le (h.apart v hv), fun I hI => h.regular I (contributes_mono le hI)⟩

end ArtinAllFieldsProofs.EntryCoboundaryIndependence
