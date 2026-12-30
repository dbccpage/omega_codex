import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.FlaggedVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.TraceRigidity
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.SmoothImage
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔶 𝔭 : Ideal (𝒰 O D.K n)}

structure Inner (Y 𝔭 𝔶 : Ideal (𝒰 O D.K n)) : Prop extends Nice Y 𝔭 𝔶 where
  char : (p : 𝒰 O D.K n) ∉ 𝔭
  t : ∀ j, (uS O D.K n).t j ∉ 𝔭
  rigid : ∀ v i k, i < k → (∀ g, (uS O D.K n).δ v g i - (uS O D.K n).δ v g k ∈ 𝔭) →
    i.1 + 1 = k ∧ ∃ g, ((uS O D.K n).c v g).y i k + ((uS O D.K n).c v g).y k i ∉ 𝔭

section
variable (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) {wt : WildPrime D.K → ℕ → Option ℤ} (ok : Cond.At { wt } 𝔶)
  {Y : Ideal (𝒰 O D.K n)} (hY : Y = Cond.locus { wt } 𝔶 S) (h : Inner Y 𝔭 𝔶)
include y hS U ok hY h
theorem Inner.exists_tan {d} (hd : d ∈ Tan ((mkₐ O 𝔭).comp (data O _ n)) (hecke Y)) :
    ∃ u ≠ 0, ∃ d' ∈ Tan (mkₐ O 𝔭) Y, ∀ r, d' (data O _ n r) = u * d r := by
  have q := h.prime
  have e : sat (Cond.all O n { wt } S) 𝔭 = Y := by subst hY; exact U.sat_eq ok h.toNice
  have l := (le_sat q).trans e.le
  have := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) (le_sup_left.trans (l.trans h.ge)) le_rfl q
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have l₀ : Cond.all O n {} S ≤ Cond.all O n { wt } S := sup_le_sup_left (Ideal.span_mono fun r e => by
    cases e with
    | w => exact .w
    | tri v g i j o => exact .tri v g i j o
    | chr v g i => exact .chr v g i
    | tors v g j m => exact .tors v g j m
    | wt _ _ _ _ h => cases h
    | cut _ _ _ _ h => exact h.choose_spec.1.elim
    | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => exact False.elim h) _
  obtain ⟨u, hu, d₁, t, -, e₁⟩ := y.exists_galois hS ⟨q, l₀.trans (l.trans h.ge), h.le, h.avoids⟩ h.char h.t (d := d)
    ⟨hd.1, fun r m => hd.2 r (l (blockTriangularIdeal_le_all (b := 0) _ (rels_le m)))⟩
  obtain ⟨s, hs, sp⟩ := InnerPoints.exists_span y.prime y.spans
  obtain ⟨u', hu', d', t, e'⟩ := InnerPoints.exists_flagged_tangent_vector l (mkₐ O 𝔭) (h.ge.trans Ideal.mk_ker.ge) (fun j => mt eq_zero_iff_mem.1 (h.t j))
    (u := s) (fun z => hs (h.le (eq_zero_iff_mem.1 z))) sp (by simpa only [mkₐ_eq_mk, Ne, eq_zero_iff_mem] using h.rigid) t fun r m => by rw [e₁, hd.2 r m, mul_zero]
  refine ⟨_, mul_ne_zero hu' hu, d', ⟨t.1, fun r m => ?_⟩, fun r => by rw [e', e₁, mul_assoc]⟩
  obtain ⟨a, ha, k⟩ := (mem_sat q).1 (e.ge m)
  replace ha : Ideal.Quotient.mk 𝔭 a ≠ 0 := mt eq_zero_iff_mem.1 ha
  refine (mul_eq_zero_iff_left ha).1 ?_
  simpa only [t.1, mkₐ_eq_mk, eq_zero_iff_mem.2 (h.ge m), zero_mul, add_zero] using t.2 _ k

theorem Inner.smooth_hecke [IsNoetherianRing (𝕋 O D.K n ⧸ hecke Y)] :
    SmoothAt (Algebra.ofId O _) ⊥ (hecke Y) (hecke 𝔭) ∧ SmoothAt (data O D.K n) (hecke Y) Y 𝔭 := by
  refine InnerPoints.smooth_image _ ?_ fun _ => h.exists_tan y hS U ok hY
  subst hY
  have s := U.smoothAt ok (U.nice_all ok h.toNice)
  rw [FlaggedLoci.coef_neg (𝔠 := { wt }) not_false] at s
  have := U.isCompleteNoetherianLocal_locus ok
  exact s.congr ((U.nice ok).ge.trans (le_sat h.prime)) (U.sat_eq ok h.toNice).ge bot_le

theorem Inner.smooth [IsNoetherianRing (𝕋 O D.K n ⧸ hecke Y)] : RegAt (hecke Y) (hecke 𝔭) ∧ SmoothAt (data O D.K n) (hecke Y) Y 𝔭 :=
  (h.smooth_hecke y hS U ok hY).imp_left (·.regAt (.of_ringEquiv (RingEquiv.quotientBot O).symm))
end

theorem InnerPoints.trace_coeff {R : Type} [CommRing R] (m : Mat n R) : m.trace = (n + 1) • 1 - (m - 1).charpoly.coeff n := by
  have := Matrix.trace_eq_neg_charpoly_coeff (m - 1)
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.add_sub_cancel] at this
  rw [nsmul_one]; linear_combination this

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
theorem IsBase.unram (y : IsBase A 𝔶) : ∀ᶠ S in high A, ∀ 𝔭, Inner (Cond.all O n {} S) 𝔭 𝔶 →
    ∀ d ∈ Tan (mkₐ O (hecke 𝔭)) (rels O D n S), (∀ c : TCo D.K n, (∀ v i, c = .a v i → v.1 ∈ S.primes) → d (Ser.X O c) = 0) → d = 0 := by
  filter_upwards [high_le (InnerPoints.far_trace y), high_le far_isLevel] with S H lv 𝔭 h d hd z
  have q := h.prime
  have l : sols O n S ≤ 𝔭 := le_sup_left.trans h.ge
  have : CharZero (_ ⧸ 𝔭) := charZero_of_injective_algebraMap (R := O) <| (RingHom.injective_iff_ker_eq_bot _).2 <| by_contra fun ne =>
    h.char (eq_zero_iff_mem.1 (by simpa only [RingHom.mem_ker, map_natCast] using (eq_maximalIdeal ((RingHom.ker_isPrime _).isMaximal ne)).ge IsScal.p_mem))
  obtain ⟨ι, inj, hι⟩ : ∃ ι : _ ⧸ hecke 𝔭 →ₐ[O] _ ⧸ 𝔭, Function.Injective ι ∧ ∀ r, ι (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (data O _ n r) :=
    ⟨Ideal.quotientMapₐ 𝔭 (data O _ n) le_rfl, Ideal.quotientMap_injective (f := (data O D.K n).toRingHom), fun _ => rfl⟩
  obtain ⟨u, hu, d', t, -, e⟩ := y.exists_galois lv.1 h.toNice h.char h.t (d := ι.toLinearMap ∘ₗ d) ⟨fun a b => by simp [hd.1, hι], fun r m => by simp [hd.2 r m]⟩
  replace e r : d r = 0 ↔ d' (data O _ n r) = 0 := by rw [e, mul_eq_zero_iff_left hu]; exact (map_eq_zero_iff ι inj).symm
  simp only [e, InnerPoints.data_X] at z
  obtain ⟨s, hs, sp⟩ := InnerPoints.exists_span y.prime y.spans
  have key := InnerPoints.charpoly_const (f := mkₐ O 𝔭) (l.trans Ideal.mk_ker.ge) (fun j => mt eq_zero_iff_mem.1 (h.t j)) (u := s) (fun z => hs (h.le (eq_zero_iff_mem.1 z))) sp t
    (H 𝔭 q l h.le d' t (fun v i => z (.η v i) (by simp)) fun v m => by
      have : d' (((uS O _ n).mat (frob v.1) - 1).charpoly.coeff n) = 0 := z (.a v (.last n)) (by rintro _ _ ⟨⟩; exact m)
      rw [InnerPoints.trace_coeff, map_sub, map_nsmul, FlaggedLoci.tan_one t, this, nsmul_zero, sub_zero]) fun v hv g => by
      obtain ⟨c, hc, m⟩ := f_mem (O := O) (n := n) (S := S) hv g
      have δ i : d' ((uS O _ n).δ v g i) = 0 := by simpa only [Dat.co, Par.co, Sol.dat, map_sub, FlaggedLoci.tan_one t, sub_zero] using z (.par (.δ v g i)) (by simp)
      have := (e _).1 (hd.2 _ m)
      rw [← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, mul_eq_zero_iff_left (Nat.cast_ne_zero.2 hc)] at this
      rw [← sub_eq_zero.1 ((map_sub d' _ _).symm.trans (t.2 _ (data_T S g.1)))]
      simpa only [Dat.f, map_sub, map_sum, InnerPoints.data_δ, δ, Finset.sum_const_zero, sub_zero] using this
  have := Smo.isCompleteNoetherianLocal_quotient_of_le l le_rfl q
  have := FlaggedLoci.local_mk (O := O) 𝔭
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom (mkₐ O 𝔭)
  have := Rep.local_comp (mkₐ O 𝔭) (data O _ n)
  refine LinearMap.ext fun r => (e r).2 (Ser.tan_mem _ (SerAux.tan_comp t (data O _ n)) (I := ⊥) (fun c => (congrArg d' (InnerPoints.data_X c)).trans ?_) r)
  cases c with
  | a v i => exact key _ _
  | _ => exact z _ (by simp)

end ArtinAllFields.EF.RankInduction₂
