import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFields.GaloisPoints.CollisionUnit
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
open BaseChange₃
variable {y : Point (Y n b S)} {a c : Fin (n + 1)} {U : F.Lev} {Φ : F.Lev → Prop}

namespace GenericPointOpenness
theorem at_at (z : Point (Y n b S)) (l : S ≤ T) (l' : T ≤ U) : (z.at l).at l' = z.at (l.trans l') :=
  congrArg z.comap (lower_comp n b l l')
theorem apart_at (l : S ≤ T) (h : z.pt.Apart v) : (z.at l).pt.Apart v := by rw [Point.pt_at]; exact h
theorem apart_of_le (l : y.ker ≤ z.ker) (h : z.pt.Apart v) : y.pt.Apart v := fun I I' e H => h I I' e fun g a c => by
  have := H g a c
  simp only [Point.pt, GPt.δ_map, ← map_prod] at this ⊢
  exact (RingHom.sub_mem_ker_iff _).1 (l ((RingHom.sub_mem_ker_iff _).2 this))
theorem spots_mono (l : y.ker ≤ z.ker) (a c) : y.characterRatioPrimes a c ≤ z.characterRatioPrimes a c := Ideal.comap_mono (Ideal.map_mono l)
theorem contributes_mono (l : y.ker ≤ z.ker) {I} (h : y.Contributes I) : z.Contributes I :=
  ⟨h.1, h.2.trans (Ideal.comap_mono (Ideal.map_mono l))⟩
theorem root_le_at {α} (l : S ≤ T) (h : (upt n b S).rootIdeal α ⊔ I0 n b S ≤ z.ker) :
    (upt n b T).rootIdeal α ⊔ I0 n b T ≤ (z.at l).ker := by
  refine sup_le ((Ideal.map_le_iff_le_comap (f := lower n b l) (K := z.ker)).1 (le_trans (le_of_eq ?_) (le_sup_left.trans h))) ((I0_le_at l).2 (le_sup_right.trans h))
  rw [← universalPoint_map_lower n b l]
  simp only [GPt.rootIdeal, Ideal.map_span, Set.image_union, Set.image_image, map_sub, GPt.δ_map, GPt.loc_map]
  rfl
theorem exists_point {R : Type} [CommRing R] {P : Ideal R} (_ : P.IsPrime) : ∃ z : Point R, z.ker = P := ⟨_, Point.ker_ofPrime P⟩
end GenericPointOpenness
open GenericPointOpenness

theorem Point.IsApartAtNewDeepPrimes.isDeep (s : z.IsApartAtNewDeepPrimes T) (hS : S.IsDeep) : T.IsDeep := fun w h => by
  by_cases a : w ∈ S
  · exact hS w a
  have : (F.prime w).place.IsDeep F.G := (s (F.prime w) (by simp [h, a])).1
  rw [← F.mover_smul] at this
  exact .inr (by simpa using this.smul (inv_mem (F.mover_mem w)))
theorem Point.IsApartAtNewDeepPrimes.at (s : z.IsApartAtNewDeepPrimes U) (l : S ≤ T) : (z.at l).IsApartAtNewDeepPrimes U := fun w h =>
  (s w (Finset.sdiff_subset_sdiff le_rfl (primes_subset.2 l) h)).imp_right (apart_at l)
theorem Point.IsApartAtNewDeepPrimes.apart (s : z.IsApartAtNewDeepPrimes T) (l : S ≤ T) (hv : v ∈ T.primes) (h : v ∈ S.primes → z.pt.Apart v) : (z.at l).pt.Apart v :=
  apart_at l ((em _).elim h fun a => (s v (by simp [hv, a])).2)

def Point.play (z : Point (Y n b S)) : Filter F.Lev where
  sets := {s | HoldsAtLargerLevel S fun T _ => ∀ U, T ≤ U → z.IsApartAtNewDeepPrimes U → U ∈ s}
  univ_sets := HoldsAtLargerLevel.of_self fun _ _ _ => trivial
  sets_of_superset a h 𝒬 q := let ⟨T, l, x, H⟩ := a 𝒬 q; ⟨T, l, x, fun U l s => h (H U l s)⟩
  inter_sets a c 𝒬 q := let ⟨T, l, x, H⟩ := a 𝒬 q; let ⟨T', _, x', H'⟩ := c 𝒬 q
    ⟨T ⊔ T', l.trans le_sup_left, fun w h => h.elim (x w) (x' w), fun U l s => ⟨H U (le_sup_left.trans l) s, H' U (le_sup_right.trans l) s⟩⟩

theorem Point.play_le (z : Point (Y n b S)) (hS : S.IsDeep) : z.play ≤ big F := fun _ h =>
  (later_of_eventually hS h).mono Filter.univ_mem fun _ _ _ H U l s => H.2 U l (s.isDeep hS)
theorem backports_of_eventually_apart (h0 : I0 n b S ≤ z.ker) (hv : z.pt.Apart v) {P} (h : ∀ᶠ T in z.play, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T → P T l) : HoldsAtLargerLevel S P :=
  let ⟨_, q, s⟩ := exists_spared h0 hv; HoldsAtLargerLevel.mono h q fun T l x H => H T le_rfl (s T x) l (s T x)

namespace GenericPointOpenness
def Pos (z : Point (Y n b S)) (a c : Fin (n + 1)) : Prop :=
  (a.1 + 1 = c.1 → S.IsLink (z.characterRatioPrimes a c)) ∧ (a.1 + 1 < c.1 → S.zeta ∉ z.characterRatioPrimes a c)

theorem Pos.at (h : Pos z a c) (h0 : I0 n b S ≤ z.ker) (l : S ≤ T) (s : z.IsApartAtNewDeepPrimes T) : Pos (z.at l) a c := by
  have := (spots_prime h0 a c).1
  rw [Pos, spots_at h0]
  exact ⟨fun e => isLink_up (h.1 e) l (s.spares h0 (by omega)), fun e => (zeta_mem_down l (s.spares h0 (by omega))).not.2 (h.2 e)⟩

theorem Pos.of_le (h : Pos z a c) (ok : Ok n b S) (h0 : I0 n b S ≤ y.ker) (l : y.ker ≤ z.ker) : Pos y a c := by
  have m := spots_mono l a c
  refine ⟨fun e => ?_, fun e x => h.2 e (m x)⟩
  have L := h.1 e
  obtain ⟨_, hp⟩ := spots_prime h0 a c
  have s := (zeta_mem_spots h0 ok (by omega) fun w x C => L.free w x fun g k => m (C g k)).2.2 <| le_antisymm
    ((openOn_corank a c 1).of_le h0 l ((zeta_mem_spots (h0.trans l) ok (by omega) L.free).2.1 (isSimple_of_isLink L)).le)
    (corank_pos h0 ok (.inl e))
  obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin n, j.castSucc = a ∧ j.succ = c := ⟨⟨a, by omega⟩, rfl, Fin.ext e⟩
  exact L.of_le m hp s.zeta_mem (zeta'_mem_spots h0 ok j s)

theorem play_pos (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hc : a < c → z.corank a c = if a.1 + 1 = c.1 then 1 else 0)
    (hd : a < c → ∀ v ∈ S.primes, ¬ ∀ g ∈ Dec v, F.ε g = 1 → ∏ i ∈ {a}, z.pt.δ v i g = ∏ i ∈ {c}, z.pt.δ v i g) :
    ∀ᶠ T in z.play, ∀ l : S ≤ T, Pos (z.at l) a c := by
  have Z (lt : a < c) := zeta_mem_spots h0 ok lt fun w x C => hd lt (F.prime w) (by simpa) fun g k _ => by
    simpa [δ_eq_χ h0] using (collides_spots h0 w).1 C g k
  suffices HoldsAtLargerLevel S fun T l => Pos (z.at l) a c from
    this.mono Filter.univ_mem fun T l _ H U l' s _ => at_at z l l' ▸ H.at ((I0_le_at l).2 h0) l' (s.at l)
  simp only [Pos, spots_at h0]
  by_cases e : a.1 + 1 = c.1
  · have s := (Z (by omega)).2.2 (by rw [hc (by omega), if_pos e])
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin n, j.castSucc = a ∧ j.succ = c := ⟨⟨a, by omega⟩, rfl, Fin.ext e⟩
    exact (exists_level_isLink ok.full s (zeta'_mem_spots h0 ok j s)).mono Filter.univ_mem fun _ _ _ H => ⟨fun _ => H, by simp⟩
  · exact .of_self ⟨(e · |>.elim), fun _ => by rw [down_self, Ideal.comap_id, (Z (by omega)).1, hc (by omega), if_neg e]; simp⟩

theorem seed_iff : S.IsSeed z.characterRatioPrimes ∧ S.IsChain z.characterRatioPrimes ↔ ∀ a c, Pos z a c := by
  refine ⟨fun ⟨s, ch⟩ a c => ⟨fun e => ?_, fun e x => ?_⟩, fun H => ⟨fun c h => ⟨⟨c - 1, by omega⟩, Nat.sub_one_lt h.ne',
    (H _ _).1 (Nat.sub_add_cancel h), fun k l x => Fin.ext ?_⟩, fun a c e => ((H a c).1 e).zeta_mem⟩⟩
  · obtain ⟨i, _, L, u⟩ := s c (by omega)
    rwa [u a (by omega) (ch a c e)]
  · obtain ⟨i, _, L, u⟩ := s c (by omega)
    have h1 := u a (by omega) x
    have h2 : c.1 - 1 = i := congrArg Fin.val (u ⟨c - 1, by omega⟩ (Nat.sub_one_lt (by omega)) (ch _ c (Nat.sub_add_cancel (by omega))))
    omega
  · have : ¬ _ := fun e => (H k c).2 e x
    dsimp only; omega

theorem sum_le (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (s : Finset (Fin (n + 1) × Fin (n + 1))) (hs : ∀ x ∈ s, x.1 < x.2) :
    n + ∑ x ∈ s, (z.corank x.1 x.2 - if x.1.1 + 1 = x.2.1 then 1 else 0) ≤ z.coranks := by
  have e : ∑ l : Fin (n + 1), ∑ i ∈ .Iio l, (if i.1 + 1 = l.1 then 1 else 0) = n := by
    rw [Fin.sum_univ_succ, Finset.sum_congr (g := fun _ : Fin n => 1) rfl fun j _ => ?_]; · simp
    rw [Finset.sum_eq_single_of_mem j.castSucc (by simp) fun i _ h => if_neg (by simpa [Fin.ext_iff] using h)]; simp
  refine (add_le_add e.ge (Finset.sum_le_sum_of_subset (t := {x | x.1 < x.2}) fun x h => by simpa using hs x h)).trans ?_
  rw [Finset.sum_finset_product_right _ .univ Finset.Iio (by simp)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · have := corank_pos h0 ok (.inl h); omega
  · omega

theorem adj_le (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (a c : Fin (n + 1)) : (if a.1 + 1 = c.1 then 1 else 0) ≤ z.corank a c := by
  split_ifs with h
  exacts [corank_pos h0 ok (.inl h), Nat.zero_le _]

theorem corank_eq (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (h : z.coranks ≤ n) (lt : a < c) : z.corank a c = if a.1 + 1 = c.1 then 1 else 0 := by
  have := sum_le ok h0 {(a, c)} (by simpa)
  simp only [Finset.sum_singleton] at this
  have := adj_le ok h0 a c
  omega

theorem exists_accident (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hn : 0 < n) (h : z.coranks ≤ n + 1) : ∃ i k, i < k ∧
    (∀ a c, a < c → (a, c) ≠ (i, k) → z.corank a c = if a.1 + 1 = c.1 then 1 else 0) ∧ z.corank i k ≤ if i.1 + 1 = k.1 then 2 else 1 := by
  obtain ⟨⟨i, k⟩, lt, H⟩ := Set.exists_max_image {x : Fin (n + 1) × Fin (n + 1) | x.1 < x.2}
    (fun x => z.corank x.1 x.2 - if x.1.1 + 1 = x.2.1 then 1 else 0) (Set.toFinite _) ⟨(0, .last n), hn⟩
  replace lt : i < k := lt
  refine ⟨i, k, lt, fun a c l ne => ?_, ?_⟩
  · have := sum_le ok h0 {(a, c), (i, k)} (by simp [l, lt])
    specialize H (a, c) l
    simp only [Finset.sum_pair ne] at this H
    have := adj_le ok h0 a c
    omega
  · have := sum_le ok h0 {(i, k)} (by simpa)
    simp only [Finset.sum_singleton] at this
    split_ifs at this ⊢ <;> omega

theorem exists_wild (h : J.card ≤ 1) : ∃ v, Wild v ∧ v ∉ J := by
  have (s : Bool) : ∃ v : F.Prime, Wild v ∧ up v = s := by
    have : F.G.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    obtain ⟨v, h⟩ := Finset.nonempty_of_sum_ne_zero ((sum_locDeg F s).trans_ne (by have := index_eq F; omega))
    exact ⟨v, by simpa [mem_wildLev] using h⟩
  choose v w e using this
  by_contra! c
  simpa [e] using congrArg up (Finset.card_le_one.1 h _ (c _ (w true)) _ (c _ (w false)))
end GenericPointOpenness

end ArtinAllFields.Gal
