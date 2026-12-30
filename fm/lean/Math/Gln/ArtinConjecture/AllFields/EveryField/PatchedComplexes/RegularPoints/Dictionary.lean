import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.RegularPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiagonalPoints.CompleteLocalPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SpanningPoints.ArbitraryFrame
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ClosedFibreWildCharacters.ClosedFibre
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ClosedFibreWildCharacters.WildCharacters
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B k : Type} [CommRing O] [IsScal p O] [CommRing B] [IsCNL B] [Field k]

variable (D) in
abbrev seedCond (b : ℕ) : Cond D.K := .diag { RankInduction₂.blk D b with zero := .univ, modp := True }

theorem apart_wild {𝔶 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) {b} {v : D.K.Prime} (w : Wild v) {I J : Finset (Fin (n + 1))}
    (h : ∀ g ∈ Dec v, D.K.ε g = 1 → ∏ i ∈ I, ((uS O D.K n).x g).y i i - ∏ i ∈ J, ((uS O D.K n).x g).y i i ∈ sat ((seedCond D b).all O n S) 𝔶) : I = J :=
  ArtinAllFieldsProofs.CharacteristicPDerivations.apart_wild U w h

theorem regAt_fibre {σ τ : Type} {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 I 𝔭} (h : SmoothAt f 𝔠 I 𝔭) (hp : (p : Ser O τ) ∈ 𝔭) :
    RegAt (I ⊔ (𝔭.comap f).map f) 𝔭 :=
  ArtinAllFieldsProofs.CharacteristicPDerivations.regAt_fibre h hp

variable {b : Gal.Frame D.K} (φ φ' : Y n b S →+* B) [IsLocalHom φ] [IsLocalHom φ'] {z z' : Point (Y n b S)}

theorem spots_congr (hz : z.ker = RingHom.ker φ) (hz' : z'.ker = RingHom.ker φ') (h0 : I0 n b S ≤ z.ker) (h0' : I0 n b S ≤ z'.ker)
    (e : ∀ i g, φ ((upt n b S).χ i g) = φ' ((upt n b S).χ i g)) : z.characterRatioPrimes = z'.characterRatioPrimes :=
  ArtinAllFieldsProofs.DiagonalRingLocalPoints.spots_congr φ φ' hz hz' h0 h0' e

theorem exists_torus (hz : z.ker = RingHom.ker φ) (hS : S.Large) (h0 : I0 n b S ≤ z.ker) :
    ∃ x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) B, (∀ g i, x.chr (S.glob i (S.toCl g)) = φ ((upt n b S).χ i g)) ∧
      S.eis ℤ_[p] _ ≤ RingHom.ker x ∧ S.ratios (RingHom.ker x) = z.characterRatioPrimes ∧ RingHom.ker x = z.specialFibrePrime.comap (Y0.torus n b S) :=
  ArtinAllFieldsProofs.DiagonalRingLocalPoints.exists_torus φ hz hS h0

theorem high_pos (lev : D.IsLevel A.set S) (hS : S.Large) (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {i l : Fin (n + 1)} (lt : i < l)
    (free : ∀ v, Wild v ∨ v.place ∈ A.set → ∃ g ∈ Dec v, z.pt.χ i g ≠ z.pt.χ l g) (acc : z.corank i l ≤ if i.1 + 1 = l.1 then 1 else 0) :
    ∀ᶠ T in high A, ∀ h : S ≤ T, (i.1 + 1 = l.1 → T.IsLink ((z.at h).characterRatioPrimes i l)) ∧ (i.1 + 1 < l.1 → T.zeta ∉ (z.at h).characterRatioPrimes i l) := by
  classical
  have dp : S.IsDeep := Setting.Cls.Level.isDeep (A := A) ⟨S, lev⟩
  have apart : ∀ {V : D.K.Lev}, D.IsLevel A.set V → ∀ w ∈ V, ∃ g ∈ Dec (D.K.prime w), z.pt.χ i g ≠ z.pt.χ l g :=
    fun k w hw => free _ (k.2 _ ((Fld.Lev.mem_primes _).1 ((Fld.Lev.prime_mem_primes _).2 hw)))
  have nc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w := fun w hw h => by
    obtain ⟨g, hg, ne⟩ := apart lev w hw
    exact ne ((collides_spots h0 w).1 h g hg)
  by_cases adj : i.1 + 1 = l.1
  · have free' : ∀ w ∈ A.set, ¬ S.Collides (z.characterRatioPrimes i l) w := fun w hw h => by
      have hp : (D.K.prime w).place ∈ A.set := by
        rw [← D.K.mover_smul]; exact A.stable _ (D.K_le_F (D.K.mover_mem w)) w hw
      obtain ⟨g, hg, ne⟩ := free _ (.inr hp)
      exact ne ((collides_spots h0 w).1 h g hg)
    have k : z.corank i l = 1 := le_antisymm (acc.trans_eq (if_pos adj)) (corank_pos h0 hs adj)
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin n, j.castSucc = i ∧ j.succ = l :=
      ⟨⟨i.1, by omega⟩, Fin.ext rfl, Fin.ext (by simpa using adj)⟩
    have s := (ArtinAllFieldsProofs.SpanningFrameSpots.isSimple_spots h0 dp lt nc).2 k
    filter_upwards [far_link lev hS s (ArtinAllFieldsProofs.SpanningFrameSpots.zeta'_spots h0 dp D.f1 hS.toFull hs j s k) free'] with T link h
    refine ⟨fun _ => ?_, fun e => absurd adj (by omega)⟩
    rw [spots_at h0 h]
    exact link h
  · filter_upwards [far_isLevel.filter_mono high_le] with T hlev h
    obtain ⟨levT, dT⟩ := hlev
    refine ⟨fun e => absurd e adj, fun _ hz => ?_⟩
    have h0' := (I0_le_at h).2 h0
    have ncT : ∀ w ∈ T, ¬ T.Collides ((z.at h).characterRatioPrimes i l) w := fun w hw c => by
      obtain ⟨g, hg, ne⟩ := apart levT w hw
      have := (collides_spots h0' w).1 c g hg
      simp only [CharacterFamilies.at_χ] at this
      exact ne this
    have pos := (ArtinAllFieldsProofs.SpanningFrameSpots.isSimple_spots h0' dT lt ncT).1.1 hz
    rw [corank_at h0 h dT] at pos
    rw [if_neg adj] at acc
    omega

end ArtinAllFields.EF.Sh.RegularPoints
