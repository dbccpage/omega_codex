import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.LevelSubgroup
import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Places
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RestrictToPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices
variable {J : ArtinGalois.Fam.Base}

theorem tower_eq (D : Datum J) (x : 𝓞 D.F) :
    algebraMap (𝓞 D.K) DworkFamily.St.Zb (algebraMap (𝓞 D.F) (𝓞 D.K) x) = algebraMap (𝓞 D.F) DworkFamily.St.Zb x := rfl

theorem absNorm_ne_one_mod {F : DworkFamily.St.Fld} [NumberField F] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (q : RamanujanSelberg.Pl F)
    (hpq : (p : 𝓞 F) ∈ q.asIdeal) : (Ideal.absNorm q.asIdeal : ZMod (p ^ n)) ≠ 1 := by
  have hle : Ideal.span {(p : 𝓞 F)} ≤ q.asIdeal := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hpq
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  have hsp : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℤ (𝓞 F) := by
    rw [Ideal.absNorm_span_singleton]
    have : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap]
    simp
  rw [hsp] at hdvd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact q.isPrime.ne_top hk
  rw [hk]
  intro h
  have hdv : p ∣ p ^ n := dvd_pow_self p hn
  have := congrArg (ZMod.castHom hdv (ZMod p)) h
  rw [map_natCast, map_one, Nat.cast_pow, ZMod.natCast_self, zero_pow hk0] at this
  have hz := this
  have : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one hz

theorem val_one (D : Datum J) {w : RamanujanSelberg.Pl D.K} {u : RamanujanSelberg.Pl D.F} (hov : PlaceLiesAbove w u) {x : 𝓞 D.F} (hxu : x ∉ u.asIdeal) :
    Valued.v (baseToCompletion (D := D) w (x : D.F)) = 1 := by
  obtain ⟨P', -, hw, hu⟩ := hov
  set y := algebraMap (𝓞 D.F) (𝓞 D.K) x
  have hy : y ∉ w.asIdeal := by
    rw [← hw, Ideal.under, Ideal.mem_comap, tower_eq]
    rw [← hu, Ideal.under, Ideal.mem_comap] at hxu
    exact hxu
  have e : baseToCompletion (D := D) w (x : D.F) = algebraMap D.K (w.adicCompletion D.K) (algebraMap (𝓞 D.K) D.K y) := rfl
  have h1 : Valued.v (algebraMap D.K (w.adicCompletion D.K) (algebraMap (𝓞 D.K) D.K y)) =
      w.valuation D.K (algebraMap (𝓞 D.K) D.K y) := w.valuedAdicCompletion_eq_valuation' _
  rw [e, h1, HeightOneSpectrum.valuation_of_algebraMap]
  exact le_antisymm (w.intValuation_le_one y) (not_lt.1 fun h => hy ((w.intValuation_lt_one_iff_mem y).1 h))

theorem mixedPlaceCoprimeLevel_holds : MixedPlaceCoprimeLevel := by
  intro J D n Mx S hMx hpl w hin hw
  obtain ⟨P0, hP0m, hP0⟩ := exists_over w
  let v : QPlace := ⟨P0, hP0m⟩
  have hU : Under D.K v w := hP0.symm
  have hvS : v ∈ S := by
    by_contra h; exact hpl v h w hU hin
  have hvMx : v ∈ Mx := by
    by_contra h; exact hw ⟨v, ⟨hvS, h⟩, hU⟩
  obtain ⟨hchar, hu⟩ := hMx v hvMx
  have hmax : (P0.under (𝓞 D.F)).IsMaximal := Ideal.IsMaximal.under (𝓞 D.F) P0
  have hne : P0.under (𝓞 D.F) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField D.F)
  let u0 : RamanujanSelberg.Pl D.F := ⟨P0.under (𝓞 D.F), hmax.isPrime, hne⟩
  have hov0 : PlaceLiesAbove w u0 := ⟨P0, hP0m, hP0, rfl⟩
  have huu : ∀ u, PlaceLiesAbove w u → u = u0 := fun u h => ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D h hov0
  obtain ⟨hu0P, hu0n⟩ := hu u0 rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hu1, hov⟩
    rw [huu u hov] at hu1
    exact hu0P hu1
  · rintro ⟨u, hu1, hov⟩
    rw [huu u hov] at hu1
    unfold Datum.AuxiliaryPlaceSet₂ at hu1
    split_ifs at hu1 with hn
    · exact hu1
    · obtain ⟨i, hi⟩ := hu1
      have hi' : D.q i n = u0 := hi
      have hp0 : ((J.p : ℕ) : DworkFamily.St.Zb) ∈ P0 := by
        have h0 : ((v.char : ℕ) : DworkFamily.St.Zb ⧸ P0) = 0 := ringChar.Nat.cast_ringChar
        rw [hchar, ← map_natCast (Ideal.Quotient.mk P0), Ideal.Quotient.eq_zero_iff_mem] at h0
        exact h0
      have hpq : (J.p : 𝓞 D.F) ∈ (D.q i n).asIdeal := by
        rw [hi']
        show _ ∈ P0.under (𝓞 D.F)
        rw [Ideal.under, Ideal.mem_comap, map_natCast]
        exact hp0
      exact absNorm_ne_one_mod J.fp.out hn (D.q i n) hpq (D.qnorm i n)
  · intro k hk
    obtain ⟨x, hxn, hxu⟩ := Set.not_subset.1 hu0n
    refine ⟨hk.1, hk.2, fun a b => ⟨x, hxn, ?_⟩⟩
    rw [val_one D hov0 hxu]
    refine (Valuation.map_sub _ _ _).trans (max_le (hk.1 a b) ?_)
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]

end ArtinGaloisProofs.LevelComplexHeckeMatrices
