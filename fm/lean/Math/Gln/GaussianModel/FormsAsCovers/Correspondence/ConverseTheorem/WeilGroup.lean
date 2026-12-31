import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.ConverseHypotheses
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.LanglandsGroup.Models.Main

namespace FormsAsCovers.Close.Converse

open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm)
open Automorphic (IsChar Weil Hecke)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {L : Lin} [World L] [large : Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  {α : Place E → Multiset ℂ}

theorem exists_sameGroup_hasMotives (h : Equipped L) (Θ : Integers.Theta L) : ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (Θ' : Integers.Theta L'),
    SameGroup Θ Θ' ∧ ∃ (_ : Sheaves L') (_ : Places L'), RayClassTheory.HasNumberFields Θ' ∧ SteinbergRankThree.Full.HasMotives Θ' := by
  obtain ⟨O, copy⟩ := h.exists_origin large.swaps
  obtain ⟨L', _, _, _, φ, _, keeps, motives⟩ := SteinbergRankThree.Full.exists_hasMotives O.codes.hasNumberFields
  exact ((copy.trans (hasCopy_ext φ)).inherits.reaches (reaches_self
    (P := fun L _ Θ => ∃ (_ : Sheaves L) (_ : Places L), RayClassTheory.HasNumberFields Θ ∧ SteinbergRankThree.Full.HasMotives Θ)
    ⟨_, _, SteinbergRankThree.Full.hasNumberFields_map keeps O.codes.hasNumberFields, motives⟩)).sameGroup h.hard Θ

theorem carries_iff {Λ : Labels N E} {W : Weil E Λ.group} (frob : ∀ᶠ v in cofinite, Λ.IsFrob v (W.Fr v)) : Carries W α ↔ Λ.Represents α := by
  refine ⟨fun ⟨d, f, ⟨σ, c, u, e⟩, h⟩ => Labels.represents_of_exists ⟨σ.codRestrict _ u, c.subtype_mk _⟩ ((frob.and h).mono fun v h =>
    ⟨_, h.1, RankThree.roots_of_traces (A := σ (W.Fr v)) fun j => by rw [← map_pow, e, h.2]⟩), fun h => ?_⟩
  obtain ⟨_, ⟨d, f, c, sums⟩, h⟩ := Forms.represents_iff.1 h
  exact ⟨d, f, c, (frob.and h).mono fun v h => h.2 _ h.1 ▸ sums _⟩

variable [Sheaves L] [Places L] {𝒢 : SlidingFunctions.Consequences.Lift Z} (c : SteinbergRankThree.Full.Carries N 𝒢)
include c

theorem eventually_frobenius {d} {f : Z → ℂ} (h : IsChar d f) : ∀ᶠ p : Nat.Primes in cofinite, ∃ θ, IsFrobenius N p θ ∧ ∀ j : ℕ, f (𝒢.frob p ^ j) = f (θ ^ j) := by
  obtain ⟨σ, k, u, e⟩ := id h
  let ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨σ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨_, _, q, τ, lie, -, factor⟩ := LanglandsGroupTheory.exists_factor N ρ Motives.Local.noSmall_unitary
  filter_upwards [Integers.exists_of_likely ((likely_isFrobenius N).and (c.isConj q lie))] with p ⟨v, ⟨⟨z, per, pos⟩, frob⟩, conj⟩
  have : IsConj (ρ (𝒢.frob p)) (ρ z) := factor z ▸ factor _ ▸ τ.toMonoidHom.map_isConj (conj z per pos)
  refine ⟨z, frob z per pos, fun j => ?_⟩
  have trace := Automorphic.isChar_trace (Matrix.unitaryGroup (Fin d) ℂ).subtype continuous_subtype_val fun g => g.2
  have := trace.eq_of_isConj (this.pow j)
  rw [← map_pow ρ, ← map_pow ρ] at this
  exact (e _).symm.trans (this.trans (e _))

variable (a : IsAbsolute N)
include a

theorem exists_weil (fields : RayClassTheory.HasNumberFields Θ) (Λ : Labels N E) (hecke : ∀ ψ : Hecke E, Represents Θ fun v : Place E => {ψ.χ v.asIdeal}) :
    ∃ W : Weil E Λ.group, ∀ α, Carries W α ↔ Represents Θ α := by
  obtain ⟨M, true⟩ := fields
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨W, pos, terms⟩ := Λ.index ▸ SteinbergRankThree.Full.Carries.exists_terms true (a.le M) R Λ.isOpen
  have (v : Place E) : ∃ u : Λ.group, Z.pos u = Real.log (pnorm v) ∧ ((∃ u, Λ.IsFrob v u) → Λ.IsFrob v u) := by
    by_cases h : ∃ u, Λ.IsFrob v u
    exacts [h.imp fun _ h => ⟨h.pos, fun _ => h⟩, ⟨⟨_, RayClassTheory.real_mem Λ.isOpen (Real.log (pnorm v))⟩, by simp, (absurd · h)⟩]
  choose Fr place frob using this
  replace frob := Λ.eventually_exists.mono frob
  refine ⟨⟨W, Fr, fun v => (pos _).trans (place v), fun {d f} h => ?_, fun ψ => ?_⟩, fun α =>
    (carries_iff (by exact frob)).trans ⟨fun h => ⟨_, _, Λ, h⟩, fun h => (h.absolute a).2 Λ⟩⟩
  · have i := SteinbergRankThree.Full.isChar_induced Λ.isOpen h
    have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
    obtain ⟨σ, k, u, e⟩ := id h
    filter_upwards [Integers.eventually_prime ((c.ae_slice R i).and ((eventually_frobenius c i).and (Λ.cycles.and (eventually_primesAbove.2
      (frob.and (Λ.eventually_conj ⟨σ.codRestrict _ u, k.subtype_mk _⟩ Motives.Local.noSmall_unitary))))))] with p all hp j l
    obtain ⟨ae, ⟨θ, fr, same⟩, cycles, conj⟩ := all hp
    obtain ⟨g, bij, u⟩ := cycles θ fr
    choose u val cls using u
    have pow v : ((g v)⁻¹ * θ * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := θ)
    have eq v (n : ℕ) : f (u v ^ n) = f (Fr v ^ n) := by
      obtain ⟨x, s⟩ := (conj v v.2).2 _ _ (conj v v.2).1 ⟨cls v, _, _, v.2, by simpa using fr.conj (g v)⁻¹, (pow v).symm⟩
      rw [← h.map_conj (Fr v ^ n) x, ← conj_pow, ← e, ← e, map_pow, map_pow, show σ (u v) = _ from congrArg Subtype.val s]; rfl
    refine .trans (congrArg _ (((terms hp l).2 h (ae j l)).trans ?_)) (Automorphic.Tower.localSum_eq (p := ⟨p, hp⟩) _ l).symm
    rw [same, Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => primeDegree_pos _) pow
      (by rintro w _ rfl; exact ⟨w.2, rfl⟩) h.map_conj (j := j) (u := θ ^ j) (.refl _)]
    refine .trans ?_ (Finset.sum_coe_sort ..)
    exact Finset.sum_congr rfl fun v _ => if_congr .rfl (congrArg _ (eq v _)) rfl
  · obtain ⟨_, ⟨d, f, char, sums⟩, h⟩ := Forms.represents_iff.1 (((hecke ψ).absolute a).2 Λ)
    replace h := (frob.and h).mono fun v h => h.2 _ h.1 ▸ sums (Fr v)
    refine ⟨f, char.of_eq ?_ fun _ => rfl, h.mono fun v e => by simpa [Forms.powerSum] using e 1⟩
    obtain ⟨v, e⟩ := h.exists
    obtain ⟨ρ, -, -, t⟩ := char
    simpa [← t, Forms.powerSum] using e 0

theorem carries_rational {α : Place ℚ → Multiset ℂ} (W : SteinbergRankThree.Full.Motivic Z) (same : W.frob = 𝒢.frob) (r : Represents Θ α) : Carries W.toWeil α := by
  obtain ⟨_, ⟨d, f, char, sums⟩, h⟩ := Forms.represents_iff.1 ((r.absolute a).2 (Forms.rationalLabels N))
  have i : IsChar d fun z => f ⟨z, trivial⟩ := char.comp Subgroup.topEquiv.symm.toMonoidHom (continuous_id.subtype_mk _)
  refine ⟨d, _, i, eventually_primesAbove.1 ?_⟩
  filter_upwards [eventually_primesAbove.2 h, eventually_frobenius c i] with p h ⟨θ, fr, e⟩ v m j
  rw [W.Fr_eq, same, Forms.pnorm_of_mem m, e,
    ← h v m ⟨θ, trivial⟩ ⟨.trans (by rw [← fr.pos]; rfl) (Forms.real_eq_primeClass m), p, θ, m, fr, by simp [Forms.primeDegree_rat]⟩]
  exact sums ⟨θ, trivial⟩ j

end FormsAsCovers.Close.Converse
