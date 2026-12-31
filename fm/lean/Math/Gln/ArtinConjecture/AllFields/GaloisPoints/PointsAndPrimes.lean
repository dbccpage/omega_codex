import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotPrimes.Basic
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.LevelChange
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.Corank
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.TorsionVanishing
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.Proportionality
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
open BaseChange₃

theorem isFrobeniusDense_of_mem_fresh {𝒬} (h : 𝒬 ∈ fresh F) : IsFrobeniusDense {w : F.Prime | w.place.prime F.G ⊆ 𝒬} := ArtinAllFieldsProofs.SpotPrimesBasic.rich_of_fresh h
theorem later_of_eventually (hS : S.IsDeep) {Φ : F.Lev → Prop} (h : ∀ᶠ T in big F, Φ T) :
    HoldsAtLargerLevel S fun T _ => T.IsDeep ∧ ∀ V, T ≤ V → V.IsDeep → Φ V := ArtinAllFieldsProofs.SpotPrimesBasic.later_of_eventually hS h
theorem Ok.full (h : Ok n b S) : S.Full := ArtinAllFieldsProofs.SpotPrimesBasic.full h

variable {i l : Fin (n + 1)} (h0 : I0 n b S ≤ z.ker)
include h0

theorem δ_eq_χ (v i g) : z.pt.δ v i g = z.pt.χ i g := ArtinAllFieldsProofs.SpotPrimesBasic.δ_eq_χ h0 v i g
theorem apart_of_indep (h : z.pt.Indep v) : z.pt.Apart v := ArtinAllFieldsProofs.SpotPrimesBasic.apart_of_indep h0 h
theorem exists_spared (h : z.pt.Apart v) : ∃ 𝒬 ∈ fresh F, ∀ T : F.Lev, (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → z.IsApartAtNewDeepPrimes T := ArtinAllFieldsProofs.SpotPrimesBasic.exists_spared h0 h
theorem spots_prime (i l) : (z.characterRatioPrimes i l).IsPrime ∧ (p : S.Λ) ∈ z.characterRatioPrimes i l := ArtinAllFieldsProofs.SpotPrimesBasic.spots_prime h0 i l
theorem spots_at (h : S ≤ T) (i l) : (z.at h).characterRatioPrimes i l = (z.characterRatioPrimes i l).comap (down h) := ArtinAllFieldsProofs.TripleLevelChange.spots_at' h0 h i l
theorem collides_spots (w) : S.Collides (z.characterRatioPrimes i l) w ↔ ∀ g ∈ Dec (F.prime w), z.pt.χ i g = z.pt.χ l g :=
  ArtinAllFieldsProofs.TripleLevelChange.collides_spots' h0 i l w
theorem Point.IsApartAtNewDeepPrimes.spares (h : z.IsApartAtNewDeepPrimes T) (ne : i ≠ l) : Spares S T (z.characterRatioPrimes i l) :=
  ArtinAllFieldsProofs.TripleLevelChange.spares' h0 (δ_eq_χ h0) h ne
theorem contributes_iff (ok : Ok n b S) {I} : z.Contributes I ↔ S.IsFamily I ∧
    ∃ ω : F.G →* z.k, S.Has (ω.toHomUnits) ∧ IsCont (Y n b S) ω ∧ ∀ (v : S.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g :=
  ⟨fun hc => ⟨hc.1, ArtinAllFieldsProofs.TripleLevelChange.exists_global h0 (hypU_of_full ok.full) hc⟩,
    fun ⟨hI, _, hH, _, e⟩ => ArtinAllFieldsProofs.TripleLevelChange.contributes_of h0 hH hI e⟩

variable (ok : Ok n b S)
include ok
theorem zeta_mem_spots (h : i < l) (hc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w) :
    (S.zeta ∈ z.characterRatioPrimes i l ↔ 0 < z.corank i l) ∧ (IsSimple S (z.characterRatioPrimes i l) ↔ z.corank i l = 1) := by
  have := (spots_prime h0 i l).1
  obtain ⟨hz, he⟩ := ArtinAllFieldsProofs.TripleLevelChange.zeta_spots h0 ok h hc
  refine ⟨hz, fun s => le_antisymm (he ▸ s.corank_le) (hz.1 s.zeta_mem), fun e => ?_⟩
  exact { prime := this, p_mem := (spots_prime h0 i l).2, free := hc, zeta_mem := hz.2 (e ▸ Nat.one_pos),
          corank_le := (he.trans e).le }

theorem tripleAt_eq_dzeta (j : Fin n) (h : IsSimple S (z.characterRatioPrimes j.castSucc j.succ)) : ∃ u : z.k, u ≠ 0 ∧ ∀ a ∈ S.U,
    z.pt.tripleAt S j a = u * Ideal.Quotient.lift _ z.f h0 (S.ev (Y0.chars n b S j.castSucc / Y0.chars n b S j.succ) (S.zetaDifferential (S.kummerClass a))) :=
  ArtinAllFieldsProofs.TripleLevelChange.tripleAt_dzeta h0 ok j (spots_prime h0 _ _).1 h.free
    ((zeta_mem_spots h0 ok Fin.castSucc_lt_succ h.free).2.1 h)
theorem zeta'_mem_spots (j : Fin n) (h : IsSimple S (z.characterRatioPrimes j.castSucc j.succ)) : S.zeta' ∈ z.characterRatioPrimes j.castSucc j.succ := by
  obtain ⟨s, hs, ho, -, hk, -, -⟩ := BaseChange₃.exists_root ok.full
  obtain ⟨u, hu, e⟩ := tripleAt_eq_dzeta h0 ok j h
  have fin : IsOfFinOrder s := orderOf_pos_iff.1 (ho ▸ pow_pos (Fact.out : p.Prime).pos _)
  have t0 : z.pt.tripleAt S j s = 0 := by
    refine ArtinAllFieldsProofs.TripleLevelChange.tripleAt_tors h0 j fin ok.deep (fun v hv dv hc => h.free v.place (S.mem_primes.1 hv) ?_) fun v dv => ?_
    · exact (collides_spots h0 _).2 (by rw [Fld.prime_place]; exact collides_of_frob h0 dv hc)
    · refine (van_kummerClass_iff_of_hypU (hypU_of_full ok.full) hs v).1 fun g hg => ?_
      rw [hk, F.σ_eq_zero_iff]
      have he : eps p (g : _) = 1 := dv.2 ⟨hg, g.2⟩
      simp [he]
  have e0 := (e s hs).symm.trans t0
  rw [hk] at e0
  have hm : S.zetaDifferential F.σ ∈ z.characterRatioPrimes j.castSucc j.succ :=
    (ArtinAllFieldsProofs.TripleLevelChange.mem_spots h0).2 ((mul_eq_zero.1 e0).resolve_left hu)
  exact (dzeta_σ_mem (spots_prime h0 _ _).2).1 hm

end ArtinAllFields.Gal
