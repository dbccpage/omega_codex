import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.Basic
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.UnitTriples.Main
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

def Point.HasUnit (z : Point (Y n b S)) (V : Finset F.Prime) (j : Fin n) : Prop :=
  ∃ a ∈ S.U₀, (∀ v : S.primes, v.1 ∈ V → S.proj v a = 1) ∧ z.pt.tripleAt S j a ≠ 0

variable {j : Fin n} (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hJ : J ⊆ S.primes) (ha : ∀ v ∈ S.primes, v ∉ J → z.pt.Apart v)
include ok h0 hJ ha

theorem Point.HasUnit.at (h : z.HasUnit J j) (l : S ≤ T) (s : z.IsApartAtNewDeepPrimes T) : (z.at l).HasUnit J j := by
  obtain ⟨a, ⟨haU, ha0⟩, h1, hne⟩ := h
  have deep : ∀ v ∈ T.primes, v ∉ S.primes → Deep v := fun v m m' => (s v (Finset.mem_sdiff.2 ⟨m, m'⟩)).1
  have dle : S.DeepLE T := ⟨l, fun w a b => by
    have : (F.prime w).place.IsDeep F.G := deep _ (T.prime_mem_primes.2 a) (mt S.prime_mem_primes.1 b)
    rw [← F.mover_smul] at this
    simpa using this.smul (inv_mem (F.mover_mem w))⟩
  obtain ⟨c, hc, hca, hkum, hnew⟩ :=
    BaseChange₃.exists_unit_level (BaseChange₃.hypU_of_full ok.full) (BaseChange₃.hypU_of_full (BaseChange₃.full_mono ok.full dle)) l haU
  have sub : S.primes ⊆ T.primes := fun v hv => T.mem_primes.2 (l (S.mem_primes.1 hv))
  have old (v : S.primes) : T.proj ⟨v.1, sub v.2⟩ c = S.proj v a := by
    conv_rhs => rw [← hca]
    obtain ⟨x, hx, e⟩ := T.exists_prod_loc c
    rw [e, map_prod, map_prod, map_prod]
    rw [Fintype.prod_eq_single (⟨v.1, sub v.2⟩ : T.primes), Fintype.prod_eq_single (⟨v.1, sub v.2⟩ : T.primes)]
    · rw [T.levelNormHom_loc S le_rfl (T.mem_primes.1 (sub v.2)) (hx ⟨v.1, sub v.2⟩).2, T.loc_place, S.loc_place,
        T.proj_incl ⟨v.1, sub v.2⟩, S.proj_incl v]
    · intro u ne
      rw [T.levelNormHom_loc S le_rfl (T.mem_primes.1 u.2) (hx u).2, S.loc_place, S.proj_incl_of_ne fun e => ne (Subtype.ext e.symm)]
    · intro u ne
      rw [T.loc_place, T.proj_incl_of_ne fun e => ne (Subtype.ext e.symm)]
  refine ⟨c, ⟨hc, fun g hg => ?_⟩, fun v hv => (old ⟨v.1, hJ hv⟩).trans (h1 ⟨v.1, hJ hv⟩ hv), ?_⟩
  · rw [hkum]
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
    refine ha0 g (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩)
    rw [← map_pow] at e ⊢
    exact (QuotientGroup.eq_one_iff _).2 (S.clKer_anti l ((QuotientGroup.eq_one_iff _).1 e))
  suffices H : z.pt.tripleAt T j c ≠ 0 by rw [Point.pt_at]; exact H
  rw [ArtinAllFieldsProofs.YUnit.tripleAt_eq]
  rw [ArtinAllFieldsProofs.YUnit.tripleAt_eq] at hne
  refine fun e => hne (Eq.trans ?_ e)
  refine Fintype.sum_of_injective (fun v : S.primes => (⟨v.1, sub v.2⟩ : T.primes))
    (fun u w e => Subtype.ext (congrArg (·.1) e :)) _ _ (fun v hv => ?_) fun v => ?_
  · have hS : v.1 ∉ S.primes := fun h => hv ⟨⟨v.1, h⟩, rfl⟩
    have hd := deep v.1 v.2 hS
    have hp : v.1.place ∉ S := mt S.mem_primes.2 hS
    obtain ⟨τ, hτ, e⟩ := hnew v hp
    replace e := congrArg (T.proj v) e
    rw [T.proj_part, if_pos (Set.mem_singleton v), T.loc_place, T.proj_incl] at e
    obtain ⟨g, eg, hg⟩ := ArtinAllFieldsProofs.YUnit.locRep_spec c v
    rw [eg]
    refine ArtinAllFieldsProofs.YUnit.localTerm_eq_zero hd.not_wild ?_
    by_cases hm : τ ∈ v.1.D
    · rw [cl_of_mem hm] at e
      rw [ArtinAllFieldsProofs.YUnit.pt_x_eq_of_cl hd (hg.trans e)]
      exact (Point.isPt z).unr _ ⟨v.1.place, hp, hτ⟩
    · rw [cl, dif_neg hm] at e
      exact ArtinAllFieldsProofs.YUnit.pt_x_eq_one hd ((QuotientGroup.eq_one_iff g).1 (hg.trans e))
  · simp only [locRep, old v]
theorem Point.HasUnit.of_le (h : z.HasUnit J j) {y : Point (Y n b S)} (hy : I0 n b S ≤ y.ker) (l : y.ker ≤ z.ker) : y.HasUnit J j := by
  classical
  obtain ⟨a, haU, h1, hne⟩ := h
  refine ⟨a, haU, h1, ?_⟩
  let N (v : S.primes) : Y n b S := if v.1 ∈ J ∧ ¬ Wild v.1 then 0 else ArtinAllFieldsProofs.YUnit.num (upt n b S) j v (locRep S a v)
  let D (v : S.primes) : Y n b S := if v.1 ∈ J ∧ ¬ Wild v.1 then 1 else ArtinAllFieldsProofs.YUnit.den (upt n b S) j v (locRep S a v)
  have deep (v : S.primes) (hw : ¬ Wild v.1) : Deep v.1 := (ok.deep _ (S.mem_primes.1 v.2)).resolve_left hw
  have key (x : Point (Y n b S)) (hx : I0 n b S ≤ x.ker) (hD : ∀ v, x.f (D v) ≠ 0) :
      x.pt.tripleAt S j a = ∑ v, x.f (N v) / x.f (D v) := by
    rw [ArtinAllFieldsProofs.YUnit.tripleAt_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv := hD v
    simp only [N, D] at hv ⊢
    split_ifs at hv ⊢ with hc
    · obtain ⟨g, eg, hg⟩ := ArtinAllFieldsProofs.YUnit.locRep_spec a v
      rw [map_zero, zero_div, eg, ArtinAllFieldsProofs.YUnit.localTerm_eq_zero hc.2 (ArtinAllFieldsProofs.YUnit.pt_x_eq_one (deep v hc.2)
        ((QuotientGroup.eq_one_iff g).1 (hg.trans (h1 v hc.1))))]
    · rw [← ArtinAllFieldsProofs.YUnit.map_den] at hv
      rw [← ArtinAllFieldsProofs.YUnit.map_den, ← ArtinAllFieldsProofs.YUnit.map_num]
      exact ArtinAllFieldsProofs.YUnit.localTerm_eq_div hx hv
  have hzD (v : S.primes) : z.f (D v) ≠ 0 := by
    simp only [D]
    split_ifs with hc
    · simp
    · rw [← ArtinAllFieldsProofs.YUnit.map_den]
      exact ArtinAllFieldsProofs.YUnit.den_ne h0 _ fun hw => ArtinAllFieldsProofs.YUnit.ratio_ne_one h0 (deep v hw)
        (ha _ v.2 fun m => hc ⟨m, hw⟩) j
  rw [key z h0 hzD] at hne
  rw [key y hy fun v e => hzD v (l e)]
  exact ArtinAllFieldsProofs.YUnit.sum_div_ne l Finset.univ N D (fun v _ => hzD v) hne
theorem eventually_hasUnit (hs : z.pt.Spans) (j : Fin n) : ∀ᶠ T in big F, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T → (z.at l).HasUnit J j := by
  refine (ArtinAllFieldsProofs.YUnit.eventually_sees h0 j hs).mono fun T det l s => ?_
  have sp : ∀ v ∈ T.primes, v ∉ S.primes → Deep v ∧ z.pt.Apart v := fun v m m' => s v (Finset.mem_sdiff.2 ⟨m, m'⟩)
  have dle : S.DeepLE T := ⟨l, fun w a b => by
    have : (F.prime w).place.IsDeep F.G := (sp _ (T.prime_mem_primes.2 a) (mt S.prime_mem_primes.1 b)).1
    rw [← F.mover_smul] at this
    simpa using this.smul (inv_mem (F.mover_mem w))⟩
  obtain ⟨a, haU, h1, hne⟩ := ArtinAllFieldsProofs.YUnit.exists_unit h0 j (BaseChange₃.full_mono ok.full dle) l ok sp det
  refine ⟨a, haU, fun v hv => h1 v (hJ hv), ?_⟩
  suffices H : z.pt.tripleAt T j a ≠ 0 by rw [Point.pt_at]; exact H
  exact hne

end ArtinAllFields.Gal
