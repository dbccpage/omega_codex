import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.PowerSums
import Gln.Reciprocity.RegularWeight.NumberFields.Places.QuadraticExtensions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers

set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentsExistUnique
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob DecompositionGroupAt Ine qN)
open ArtinGalois.Fam
open RegularReciprocity (AEv resDeg)

variable {K K' : Fld} [NumberField K] [NumberField K']

def plU (K : Fld) [NumberField K] (P : Ideal Zb) [P.IsMaximal] : RamanujanSelberg.Pl K :=
  ⟨P.under (𝓞 K), (CharactersWithLocalConditions.under_max K P).isPrime, CharactersWithLocalConditions.under_ne_bot K P⟩

theorem lies_place_under (P : Ideal Zb) [hP : P.IsMaximal] : Lies P (plU K P) := ⟨hP, rfl⟩

theorem lies_unique {P : Ideal Zb} {w w' : RamanujanSelberg.Pl K} (h : Lies P w) (h' : Lies P w') : w = w' :=
  HeightOneSpectrum.ext (h.2.symm.trans h'.2)

theorem norm_lies {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : Lies P w) : Ideal.absNorm w.asIdeal = qN K P := by
  rw [← h.2, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

theorem one_lt_residueCard_of_lies {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : Lies P w) : 1 < qN K P := by
  obtain ⟨q1, e, r0, -⟩ := (RegularReciprocity.fFrob K inferInstance).1 P h.1
  rw [e]; exact Nat.one_lt_pow r0.ne' q1

theorem ex_frob {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : Lies P w) : ∃ f, IsFrob K P f :=
  ((RegularReciprocity.fFrob K inferInstance).1 P h.1).2.2.2.1

theorem exists_lies (w : RamanujanSelberg.Pl K) : ∃ P, Lies P w :=
  ⟨(WeilDeligneTheory.ptV K w).P, (WeilDeligneTheory.ptV K w).max, congrArg (·.asIdeal) (LocalLanglandsCorrespondence.pg.place_point_of_placePoint (k := K) (v := w))⟩

theorem ev_lies {q : Ideal Zb → Prop} (h : AEv q) : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ P, Lies P w → q P := by
  obtain ⟨S, hS⟩ := (RegularReciprocity.fFrob K inferInstance).2.2 q h |>.2
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := S) fun P hP o P' h' => ?_
  have := h'.1.isPrime
  have := hP.isPrime
  obtain ⟨s, -, rfl⟩ := CharactersWithLocalConditions.trans_primes K P P' h'.2.symm
  exact hS P hP o s

theorem ev_up {Q : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ w' : RamanujanSelberg.Pl K' in cofinite, ∀ P w, Lies P w' → Lies P w → Q w := by
  obtain ⟨S, hS⟩ := LocalLanglandsCorrespondence.pg.off_of_ev h
  have : AEv fun P => ∀ w, Lies P w → Q w := ⟨S, fun P hP o w hw => by
    refine (congrArg Q (HeightOneSpectrum.ext (hw.2.symm : w.asIdeal = _))).mpr (hS P hP o)⟩
  filter_upwards [ev_lies (K := K') this] with w' e P w h1 h2 using e P h1 w h2

theorem exists_place_of_eventually_cofinite {Q : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, Q w) : ∃ w, Q w := by
  obtain ⟨S, hS⟩ := LocalLanglandsCorrespondence.pg.off_of_ev h
  have : AEv fun P => ∀ w, Lies P w → Q w := ⟨S, fun P hP o w hw => by
    refine (congrArg Q (HeightOneSpectrum.ext (hw.2.symm : w.asIdeal = _))).mpr (hS P hP o)⟩
  obtain ⟨P, hP, e⟩ := ((RegularReciprocity.fFrob K inferInstance).2.2 _ this).1
  exact ⟨plU K P, e _ (lies_place_under P)⟩

theorem step (le : K ≤ K') :
    ∀ᶠ w' : RamanujanSelberg.Pl K' in cofinite, ∀ P, Lies P w' → ∀ f, IsFrob K P f → ∀ e : ℕ,
      (e = 1 ∧ f ∈ Gal K' ∨ e = 2 ∧ f ∉ Gal K' ∧ f ^ 2 ∈ Gal K') → qN K' P = qN K P ^ e ∧ IsFrob K' P (f ^ e) := by
  obtain ⟨S, hS⟩ := (RegularReciprocity.fFrob K' inferInstance).2.1
  have hA : AEv fun P => Ine P ≤ Gal K' := ⟨S, fun P hP o => (hS P hP o).1⟩
  filter_upwards [ev_lies (K := K') hA] with w' hw P hP f hf e he
  have hI := hw P hP
  obtain ⟨q1, ek, k0, -, htow, -⟩ := (RegularReciprocity.fFrob K inferInstance).1 P hP.1
  obtain ⟨-, ek', -, ⟨f', hf'⟩, -⟩ := (RegularReciprocity.fFrob K' inferInstance).1 P hP.1
  obtain ⟨⟨d, hd⟩, htow'⟩ := htow K' inferInstance le
  have fe : f ^ e ∈ Gal K' := by rcases he with ⟨rfl, h⟩ | ⟨rfl, -, h⟩ <;> simpa using h
  have dvd : resDeg K' P ∣ resDeg K P * e := by
    have := hP.1
    have := CharactersWithLocalConditions.under_max K' P
    refine (ArtinSatoTate.EmbeddingsAndPrimes.pow_mem_iff (P.under (𝓞 K')) (CharactersWithLocalConditions.under_ne_bot K' P) q1 ?_ _).1 fun a => ?_
    · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact ek'
    · have fix : f ^ e • (algebraMap (𝓞 K') Zb a) = algebraMap (𝓞 K') Zb a :=
        RingOfIntegers.ext (CharactersWithLocalConditions.mem_Gal.1 fe _ (a : K').2)
      show algebraMap (𝓞 K') Zb (a ^ qN ⊥ P ^ (resDeg K P * e) - a) ∈ P
      rw [map_sub, map_pow, ← Ideal.Quotient.eq, map_pow, pow_mul, ← ek, ← RegularReciprocity.PowerSumMultiset.frob_mk hf e, fix]
  rw [hd, Nat.mul_dvd_mul_iff_left k0] at dvd
  have de : d = e := by
    rcases he with ⟨rfl, -⟩ | ⟨rfl, hn, -⟩
    · exact Nat.dvd_one.1 dvd
    · rcases (Nat.dvd_prime Nat.prime_two).1 dvd with rfl | h
      · refine absurd ?_ hn
        have h1 := htow' f f' hf hf'
        rw [hd, mul_one, Nat.div_self k0, pow_one] at h1
        simpa using mul_mem hf'.1 (hI h1)
      · exact h
  subst de
  have q : qN K' P = qN K P ^ d := by rw [ek', ek, hd, pow_mul]
  refine ⟨q, fe, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, RegularReciprocity.PowerSumMultiset.frob_mk hf, map_pow, q]

theorem ovDeg_lies {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {d : ℕ} (h : LiesOverWithResidueDegree w' w d) {P : Ideal Zb} (hP : Lies P w) {e : ℕ}
    (hP' : Lies P w') (q : qN K' P = qN K P ^ e) : d = e := by
  have h2 := h.2
  rw [norm_lies hP', norm_lies hP, q] at h2
  exact (Nat.pow_right_injective (one_lt_residueCard_of_lies hP) h2).symm

theorem ev_off (p : ℕ) (hp : p ≠ 0) : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, (p : 𝓞 K) ∉ w.asIdeal := by
  have h : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simp [hp]
  refine eventually_cofinite.2 ((Ideal.finite_factors h).subset fun w hw => ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hw
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

end ArtinGaloisProofs.DescentsExistUnique
