import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.Frame
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.InvariantIdeals
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
namespace ArtinAllFields.EF.RankInduction₂.HeckeTwists
open Gal IsLocalRing
variable {p n b : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] (s : ℤ_[p] →+* O) {D : Setting p} {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)}
  {d : 𝕋 O D.K n →ₗ[O] 𝕋 O D.K n}

theorem exists_flow {ξ} (h : ξ ∈ S.homs ℤ_[p]) (hd : d ∈ Tan (.id O _) ∅) (e : ∀ a, d (Ser.X O a) = raw ((uT O D.K n).tw (algebraMap O _ ∘ s ∘ ξ)) a) :
    ∃ f, Adm f ∧ (∀ g, ξ g = 0 → f (S.toCl g) = 1) ∧ Flow p (aut n (f ∘ S.toCl) s).toRingHom d := by
  obtain ⟨κ, sm, lin⟩ := exists_exp (p := p)
  obtain ⟨l, hl⟩ := S.mem_homs_iff.1 h
  have z (g) (z : ξ g = 0) : κ (l (S.toCl g)) = 1 := by rw [toAdd_eq_zero.1 ((hl g).symm.trans z), map_one]
  have a : Adm (κ.comp l) := ⟨fun _ => (dvd_pow_self _ two_ne_zero).trans (sm _), fun v g t => z g (Summands₂.homs_tors h t)⟩
  have a' (g) : (p : ℤ_[p]) ∣ (κ.comp l ∘ S.toCl) g - 1 := a.small _
  refine ⟨_, a, z, p_mem, fun r => Ideal.mem_span_singleton.1 (Ser.sub_mem (aut n _ s) (.id O _) (fun c => ?_) r), fun k => ?_⟩
  · have {R : Type} [CommRing R] (s : ℤ_[p] →+* R) (P : Dat D.K n R) : (twist s (κ.comp l ∘ S.toCl) P).co c - P.co c ∈ Ideal.span {(p : R) ^ 2} := by
      rw [← Ideal.Quotient.eq, twist_lin (ε := 0) _ _ _ _ 0 (zero_mul 0) fun g => ?_, zero_mul, add_zero]
      rw [zero_mul, add_zero, Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.mem_span_singleton]
      simpa using map_dvd s (sm _)
    rw [aut_X s a', AlgHom.id_apply, ← uT_co_eq_X]; exact this _ _
  obtain ⟨t, ne, v, q⟩ := lin k
  refine ⟨t, ne, v, fun I _ m r => ?_⟩
  have := aut_lin (χ := (κ.comp l ∘ S.toCl) ^ p ^ k) (ψ := ξ) s (fun g => (a' g).trans (sub_one_dvd_pow_sub_one _ _)) (fun g => by rw [hl]; exact q _) hd e I m r
  rwa [aut_pow s a'] at this

theorem hecke_der (U : IsUnobstructed₃ 𝔶 S) {ψ} (h : ψ ∈ S.homs O) (h0 : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ψ g = 0) (hd : d ∈ Tan (.id O _) ∅)
    (e : ∀ a, d (Ser.X O a) = raw ((uT O D.K n).tw (algebraMap O _ ∘ ψ)) a) (r) (m : r ∈ hecke ((blk D b).locus 𝔶 S)) : d r ∈ hecke ((blk D b).locus 𝔶 S) := by
  obtain ⟨d', hd', e', -, -, k⟩ := exists_twist (n := n) h
  have map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Dat D.K n R) (ψ a) : f (raw (P.tw ψ) a) = raw ((P.map f).tw (f ∘ ψ)) a := by
    have η (v) : poly ((P.map f).η v) = (poly (P.η v)).map f := (poly_map f _).symm
    rcases a with (_ | _) | _ | _ <;> simp only [raw, Dat.tw, Par.tw, twChart, map_mul, ← Polynomial.coeff_map, Q_map, η, nsmul_eq_mul] <;>
      simp [-Polynomial.coeff_map, Polynomial.map_smul]
  have co (P : Dat D.K n (𝒰 O D.K n)) (a) : d' (P.co a) = raw (P.map d') a := by
    have : d' 1 = 0 := by simpa using SerAux.tan_const hd' 1
    rcases a with (_ | _) | _ | _ <;> simp [raw, Dat.co, Par.co, this]
  have := Ser.tan_ext (data O D.K n) (s := ∅) (d := (data O D.K n).toLinearMap ∘ₗ d) ⟨by simp [hd.1], nofun⟩ (SerAux.tan_comp hd' (data O D.K n)) fun a => by
    change (data O D.K n).toRingHom (d _) = d' ((data O D.K n).toRingHom _)
    rw [e, map, ← uT_co_eq_X, ← Rep.dat_co_map, co, show (uT O D.K n).map (data O D.K n).toRingHom = _ from map_data, dat_tw hd' e']
    exact congrArg (fun ψ => raw ((uS O D.K n).dat.tw ψ) a) (funext fun _ => (data O D.K n).commutes _)
  rw [Ideal.mem_comap, show data O D.K n (d r) = _ from LinearMap.congr_fun this r]
  exact (k (blk D b) fun v i _ ne g m _ => h0 v ((Option.ne_none_iff_exists'.1 ne).elim fun _ w => (FlaggedLoci.blk_wt.1 w).1.1) g m).2 𝔶 U
    (U.at_of_std ⟨fun _ _ _ => rfl, nofun⟩) _ m

theorem nat_not_mem (U : IsUnobstructed₃ 𝔶 S) {t : ℕ} (ne : t ≠ 0) : (t : 𝕋 O D.K n) ∉ hecke ((blk D b).locus 𝔶 S) := by
  have a : (blk D b).At 𝔶 := U.at_of_std ⟨fun _ _ _ => rfl, nofun⟩
  rw [Ideal.mem_comap, map_natCast, ← map_natCast ((algebraMap O (𝒰 O D.K n)).comp (padicIntHom p O)), PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne : (t : ℤ_[p]) ≠ 0), map_mul,
    Ideal.unit_mul_mem_iff_mem _ ((Units.isUnit _).map _), map_pow, map_natCast]
  exact fun m => (U.p_mem a).1 ((U.nice a).prime.mem_of_pow_mem _ m)

theorem der_mem (U : IsUnobstructed₃ 𝔶 S) {ψ} (h : ψ ∈ S.homs O) (h0 : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ψ g = 0) (hd : d ∈ Tan (.id O _) ∅)
    (e : (uT O D.K n).map d = (uT O D.K n).tw (algebraMap O _ ∘ ψ)) {I I' : Ideal (𝕋 O D.K n)} (le : I ≤ I') (no : IsNoetherianRing (_ ⧸ I'))
    (sat : ∀ t : ℕ, t ≠ 0 → ∀ r : 𝕋 O D.K n, t * r ∈ I' → r ∈ I')
    (tw : ∀ f, Adm f → (∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, f (S.toCl g) = 1) →
      (hecke ((blk D b).locus 𝔶 S)).comap (aut n (f ∘ S.toCl) s).toRingHom = hecke ((blk D b).locus 𝔶 S) → ∀ r ∈ I, aut n (f ∘ S.toCl) s r ∈ I)
    (le' : I' ≤ hecke ((blk D b).locus 𝔶 S)) {r} (m : r ∈ I) : d r ∈ I' := by
  obtain ⟨k, c, ξ, hξ, z, sum⟩ := exists_sum s h
  choose δ hδ x using fun i => Ser.exists_tan (.id O (𝕋 O D.K n)) fun a => twLin (uT O D.K n) a (algebraMap O _ ∘ s ∘ ξ i)
  rw [Ser.tan_ext _ (d' := ∑ i, algebraMap O (𝕋 O D.K n) (c i) • δ i) hd (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hδ i)) fun a => ?_, LinearMap.sum_apply]
  · refine I'.sum_mem fun i _ => I'.mul_mem_left _ ?_
    obtain ⟨f, a, o, fl⟩ := exists_flow s (hξ i) (hδ i) (x i)
    have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective le')
    have pr := (U.nice (𝔠 := blk D b) (U.at_of_std ⟨fun _ _ _ => rfl, nofun⟩)).prime.comap (data O D.K n)
    refine fl.der_mem I' sat fun j => le (Set.MapsTo.iterate (f := aut n (f ∘ S.toCl) s) (s := (I : Set (𝕋 O D.K n))) (tw f a (fun v m g k => o g (z i g (h0 v m g k))) ?_) j m)
    exact fl.comap_eq _ (fun t ne r m => (pr.mem_or_mem m).resolve_left (nat_not_mem U ne))
      (hecke_der (ψ := s ∘ ξ i) U ⟨fun a b => by simp [(hξ i).1], fun g m => by simp [(hξ i).2 g m]⟩ (fun v m g k => by simp [z i g (h0 v m g k)]) (hδ i) (x i))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, x]
  simp only [← (twLin _ a).map_smul]
  rw [← map_sum, ← raw_uT_map_of_mem_tan hd, e]
  exact congrArg (twLin (uT O D.K n) a) (funext fun g => by simp only [Function.comp_apply, sum, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm])

end ArtinAllFields.EF.RankInduction₂.HeckeTwists
