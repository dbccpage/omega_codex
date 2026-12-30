import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Link
import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArbitraryFrameFamilies.SpanningPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArbitraryFrameFamilies.Families
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DeepLevelPoints.BasePoint
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {b : Gal.Frame D.K} {y z : Point (Y n b S)} {i l : Fin (n + 1)}

theorem corank_pos (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) (h : i.1 + 1 = l.1) : 0 < z.corank i l := ArtinAllFieldsProofs.EntryCoboundaryIndependence.corank_pos h0 hs (.inl h)

theorem corank_spots [(z.characterRatioPrimes i l).IsPrime] (dp : S.IsDeep) (hS : S.Large) (h0 : I0 n b S ≤ z.ker) (h : i < l)
    (hd : ∀ w ∈ S.primes, ∃ g ∈ Dec w, z.pt.χ i g ≠ z.pt.χ l g) : BaseChange₃.corank S (z.characterRatioPrimes i l) = z.corank i l := ArtinAllFieldsProofs.EntryCoboundaryIndependence.corank_spots_dec dp h0 h hd

theorem high_rigid (lev : D.IsLevel A.set S) (hS : S.Large) (h0 : I0 n b S ≤ z.ker) : ∀ᶠ T in high A, ∀ l : S ≤ T, (z.at l).Rigid := by
  classical
  have dp : S.IsDeep := Setting.Cls.Level.isDeep (A := A) ⟨S, lev⟩
  let Good : (S.primes → Finset (Fin (n + 1))) → (D.K.G →* z.k) → Prop := fun I ω =>
    (IsCont (Y n b S) fun g => ω g) ∧ clKer D.K.G S.set ≤ ω.eqLocus 1 ∧
      ∀ (v : S.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g
  let Js : (S.primes → Finset (Fin (n + 1))) → Finset (Finset (Fin (n + 1))) := fun I =>
    Finset.univ.filter fun J => ∀ v, (I v).card = J.card
  have key : ∀ I : S.primes → Finset (Fin (n + 1)), ∀ᶠ T in high A, ∀ ω, Good I ω →
      (∃ J ∈ Js I, ∀ g, D.K.ε g = 1 → ω g = CharacterFamilies.diagCharProd h0 J g) ∨
      ∃ w ∈ T.primes, Deep w ∧ ∀ J ∈ Js I, ω (frob w) ≠ CharacterFamilies.diagCharProd h0 J (frob w) := by
    intro I
    by_cases ex : ∃ ω0, Good I ω0 ∧ ¬ ∃ J ∈ Js I, ∀ g, D.K.ε g = 1 → ω0 g = CharacterFamilies.diagCharProd h0 J g
    swap
    · exact .of_forall fun T ω hω => .inl (by_contra fun c => ex ⟨ω, hω, c⟩)
    obtain ⟨ω0, ⟨c0, k0, l0⟩, none⟩ := ex
    simp only [not_exists, not_and, not_forall] at none
    have ne := CharacterFamilies.exists_ne (Js I) h0 c0 (fun J _ => CharacterFamilies.isCont_diagCharProd h0 J) k0 (fun J _ => CharacterFamilies.clKer_le_eqLocus_diagCharProd h0 dp J)
      fun J hJ => (none J hJ).imp fun g ⟨a, c⟩ => ⟨a, c⟩
    have test := CharacterFamilies.isTest_ne (Js I) c0 (fun J _ => CharacterFamilies.isCont_diagCharProd h0 J) k0 (fun J _ => CharacterFamilies.clKer_le_eqLocus_diagCharProd h0 dp J) ne
    obtain ⟨v, va, -, vU, ev⟩ := far_frob (A := A) S test.isOpen test.conj (fun g hg x hx J hJ => by
      have u := ArtinAllFieldsProofs.ArbitraryFrameFamilies.pKer_le_clKer hx
      rw [map_mul, map_mul, show ω0 x = 1 from k0 u, show CharacterFamilies.diagCharProd h0 J x = 1 from CharacterFamilies.clKer_le_eqLocus_diagCharProd h0 dp J u, mul_one, mul_one]
      exact hg J hJ) test.meets
    filter_upwards [ev.filter_mono high_le] with T hv ω ⟨c, k, lw⟩
    refine .inr ⟨v, hv, deep_of_mem va, fun J hJ => ?_⟩
    rw [ArtinAllFieldsProofs.ArbitraryFrameFamilies.eq_on_ker hS.l1 c c0 k k0 (fun w hw _ g hg => (lw ⟨w, hw⟩ g hg).trans (l0 ⟨w, hw⟩ g hg).symm)
      (CharacterFamilies.ε_eq_one (deep_of_mem va) (frob_mem v))]
    exact vU J hJ
  filter_upwards [eventually_all.2 key, mem_inf_of_right (mem_principal_self {T : D.K.Lev | T.Large})] with T hk hT l I hI
  obtain ⟨-, ω, cω, kω, loc⟩ := ArtinAllFieldsProofs.ArbitraryFrameFamilies.restrict h0 l (show T.Large from hT).toFull hI
  obtain ⟨r, -, -, hr⟩ := hI.1
  have e : ∀ (v : D.K.Prime) (K : Finset (Fin (n + 1))) (g : D.K.G),
      (∏ i ∈ K, ((z.at l).pt.δ v i g : z.k)) = ∏ i ∈ K, z.pt.χ i g := fun v K g =>
    Finset.prod_congr rfl fun i _ => (CharacterFamilies.at_δ l v i g).trans (δ_eq_χ h0 v i g)
  rcases hk _ ω ⟨cω, kω, fun v => loc ⟨v.1, primes_subset.2 l v.2⟩⟩ with ⟨J, hJ, ag⟩ | ⟨w, hw, d, hne⟩
  · obtain ⟨u, hu⟩ := CharacterFamilies.exists_wild D.K
    have cJ := (Finset.mem_filter.1 hJ).2 ⟨u, hu.mem S⟩
    refine ⟨J, fun v => ⟨?_, fun g hg hε => ?_⟩⟩
    · rw [hr v, ← cJ, hr]
    · exact (e _ _ g).trans ((loc v g hg).symm.trans ((ag g hε).trans (e _ J g).symm))
  · exact absurd (loc ⟨w, hw⟩ _ (frob_mem w)) (hne (I ⟨w, hw⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v => by rw [hr, hr]⟩))

theorem isSeed_of_le (dp : S.IsDeep) (hS : S.Large) (h0 : I0 n b S ≤ y.ker) (le : y.ker ≤ z.ker) (hs : y.pt.Spans) (h : z.IsSeed) : y.IsSeed := ArtinAllFieldsProofs.EntryCoboundaryIndependence.isSeed_of_le dp hS.toFull D.f1 hs h0 le h

theorem high_seed (lev : D.IsLevel A.set S) (hS : S.Large) (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) (apart : ∀ v, Wild v ∨ v.place ∈ A.set → z.pt.Apart v)
    (acc : ∀ i l, i < l → z.corank i l ≤ if i.1 + 1 = l.1 then 1 else 0) : ∀ᶠ T in high A, ∀ l : S ≤ T, (z.at l).IsSeed := by
  classical
  have dp : S.IsDeep := Setting.Cls.Level.isDeep (A := A) ⟨S, lev⟩
  have single : ∀ (v : D.K.Prime) (a c : Fin (n + 1)), z.pt.Apart v → a ≠ c → ¬ ∀ g ∈ Dec v, z.pt.χ a g = z.pt.χ c g :=
    fun v a c h ne e => ne (Finset.singleton_inj.1 (h {a} {c} (by simp) fun g hg _ => by simpa [δ_eq_χ h0] using e g hg))
  have place : ∀ w ∈ A.set, (D.K.prime w).place ∈ A.set := fun w hw => by
    rw [← D.K.mover_smul]; exact A.stable _ (D.K_le_F (D.K.mover_mem w)) w hw
  have apart' : ∀ {V : D.K.Lev}, D.IsLevel A.set V → ∀ v ∈ V.primes, z.pt.Apart v := fun k v hv => apart v (k.2 _ ((Fld.Lev.mem_primes _).1 hv))
  have free : ∀ a c, a ≠ c → ∀ w ∈ A.set, ¬ S.Collides (z.characterRatioPrimes a c) w := fun a c ne w hw h =>
    single _ a c (apart _ (.inr (place w hw))) ne ((collides_spots h0 w).1 h)
  have nc : ∀ a c, a ≠ c → ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes a c) w := fun a c ne w hw h =>
    single _ a c (apart' lev _ ((Fld.Lev.prime_mem_primes _).2 hw)) ne ((collides_spots h0 w).1 h)
  have adj : ∀ a c : Fin (n + 1), a.1 + 1 = c.1 → z.corank a c = 1 := fun a c e =>
    le_antisymm ((acc a c (Fin.mk_lt_mk.2 (show a.1 < c.1 by omega))).trans_eq (if_pos e)) (corank_pos h0 hs e)
  have far' : ∀ j : Fin n, ∀ᶠ T in high A, ∀ l : S ≤ T, T.IsLink ((z.characterRatioPrimes j.castSucc j.succ).comap (BaseChange₃.down l)) := fun j => by
    have ne := (Fin.castSucc_lt_succ (i := j)).ne
    have k := adj j.castSucc j.succ (by simp)
    have s := (ArtinAllFieldsProofs.ArbitraryFrameFamilies.isSimple_spots h0 dp Fin.castSucc_lt_succ (nc _ _ ne)).2 k
    exact far_link lev hS s (ArtinAllFieldsProofs.ArbitraryFrameFamilies.zeta'_spots h0 dp D.f1 hS.toFull hs j s k) (free _ _ ne)
  filter_upwards [high_rigid lev hS h0, eventually_all.2 far', far_isLevel.filter_mono high_le]
    with T rig link hlev l
  obtain ⟨levT, dT⟩ := hlev
  have h0' := (I0_le_at l).2 h0
  have ap : ∀ v ∈ T.primes, (z.at l).pt.Apart v := fun v hv I I' card h =>
    apart' levT v hv I I' card fun g hg hε => by
      have := h g hg hε; simp only [CharacterFamilies.at_δ] at this; exact this
  have linkT : ∀ a c : Fin (n + 1), a.1 + 1 = c.1 → T.IsLink ((z.at l).characterRatioPrimes a c) := fun a c e => by
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin n, j.castSucc = a ∧ j.succ = c :=
      ⟨⟨a.1, by omega⟩, Fin.ext rfl, Fin.ext (by simpa using e)⟩
    rw [spots_at h0 l]; exact link j l
  have ncT : ∀ a c, a ≠ c → ∀ w ∈ T, ¬ T.Collides ((z.at l).characterRatioPrimes a c) w := fun a c ne w hw h => by
    refine single _ a c (apart' levT _ ((Fld.Lev.prime_mem_primes _).2 hw)) ne fun g hg => ?_
    have := (collides_spots h0' w).1 h g hg
    simp only [CharacterFamilies.at_χ] at this
    exact this
  refine { le := h0', seed := fun c hc => ?_, chain := fun a c e => (linkT a c e).zeta_mem, apart := ap, regular := fun I hI u v => ?_ }
  · refine ⟨⟨c.1 - 1, by omega⟩, Fin.lt_def.2 (show c.1 - 1 < c.1 by omega), linkT _ _ (show c.1 - 1 + 1 = c.1 by omega), fun k hk hz => ?_⟩
    have pos := (ArtinAllFieldsProofs.ArbitraryFrameFamilies.isSimple_spots h0' dT hk (ncT _ _ hk.ne)).1.1 hz
    rw [corank_at h0 l dT] at pos
    by_contra ne
    have := acc k c hk
    rw [if_neg fun e => ne (Fin.ext (show k.1 = c.1 - 1 by omega))] at this
    omega
  · obtain ⟨J, hJ⟩ := rig l I hI
    exact (ap u.1 u.2 _ J (hJ u).1 (hJ u).2).trans (ap v.1 v.2 _ J (hJ v).1 (hJ v).2).symm

end ArtinAllFields.EF.Sh.RegularPoints
