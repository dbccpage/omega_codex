import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Uniformisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField

open NumberField IsDedekindDomain Filter Topology RamanujanSelberg RamanujanBound.Statement

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.IdempotentsAndPlaces
open GeneralLinearForms.RankinSelbergDefinitions FinitePlaceLocalData IsLocalRing GeneralLinearForms.Proofs₂.CompletedIntegersResidueField

variable {E : Type} [Field E] [NumberField E] (B : AdelicAnalysis.AdeleComponentProperties E) (v : Pl E)

theorem card_eq : Nat.card (ResidueField (v.adicCompletionIntegers E)) = v.asIdeal.absNorm := by
  have := card_res v
  unfold RamanujanSelberg.q at this
  exact_mod_cast this

theorem eps_mul (x : Ad E) : pinf (eps E * x) = pinf x ∧ ∀ w, pv w (eps E * x) = 0 :=
  ⟨congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace E) (one_mul x.1), fun w => (map_mul _ _ _).trans (zero_mul _)⟩

include B

theorem key (x y : v.adicCompletionIntegers E) : InFactorPrimeIdeal (adeleAt v 1) (adeleAt v x.1 + -adeleAt v y.1) ↔ residue _ y = residue _ x := by
  have e : adeleAt v x.1 + -adeleAt v y.1 = adeleAt v (x - y).1 := by rw [← sub_eq_add_neg, ← map_sub]; rfl
  rw [e, inFactorPrimeIdeal_adeleAt_iff B, ← res_zero, map_sub, sub_eq_zero, eq_comm]

theorem card (q : ℕ) : (∃ ρ : Fin q → Ad E, (∀ i, In (adeleAt v 1) (ρ i)) ∧ ∀ x, In (adeleAt v 1) x →
    ∃ i, InFactorPrimeIdeal (adeleAt v 1) (x + -ρ i) ∧ ∀ j, InFactorPrimeIdeal (adeleAt v 1) (x + -ρ j) → j = i) ↔ q = v.asIdeal.absNorm := by
  rw [← card_eq]
  constructor
  · rintro ⟨ρ, h, k⟩
    choose r hr e using fun i => (FinitePlaceLocalData.int B v _).1 (h i)
    obtain rfl := funext e
    have : Function.Bijective fun i => residue (v.adicCompletionIntegers E) ⟨r i, hr i⟩ := by
      refine (Function.bijective_iff_existsUnique _).2 fun ξ => ?_
      obtain ⟨x, rfl⟩ := residue_surjective ξ
      obtain ⟨i, a, b⟩ := k _ ((FinitePlaceLocalData.int B v _).2 ⟨x.1, x.2, rfl⟩)
      exact ⟨i, (key B v x ⟨_, hr i⟩).1 a, fun j c => b j ((key B v x ⟨_, hr j⟩).2 c)⟩
    rw [← Nat.card_eq_of_bijective _ this, Nat.card_fin]
  · intro h
    let g := Finite.equivFinOfCardEq h.symm
    refine ⟨fun i => adeleAt v (rep v (g.symm i)).1, fun i => (FinitePlaceLocalData.int B v _).2 ⟨_, (rep v _).2, rfl⟩, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (FinitePlaceLocalData.int B v _).1 hx
    refine ⟨g (residue _ ⟨y, hy⟩), (key B v ⟨y, hy⟩ _).2 (by rw [res_rep, g.symm_apply_apply]), fun j c => ?_⟩
    have := (key B v ⟨y, hy⟩ _).1 c
    rw [res_rep] at this
    rw [← this, g.apply_symm_apply]

theorem place (e : Ad E) (q : ℕ) : IsPlace e (eps E) q ↔ ∃ v : Pl E, e = adeleAt v 1 ∧ q = v.asIdeal.absNorm := by
  have idem (v : Pl E) : adeleAt v 1 * adeleAt v 1 = adeleAt v 1 := by rw [← map_mul, one_mul]
  constructor
  · intro h
    have i : pinf e = 0 := (eps_mul e).1.symm.trans ((congrArg pinf h.fin).trans (map_zero _))
    obtain ⟨v, hv⟩ : ∃ v, pv v e ≠ 0 := by
      by_contra! k
      exact h.ne (B.ext e 0 (i.trans (map_zero _).symm) fun v => (k v).trans (map_zero _).symm)
    have o : pv v e = 1 := mul_left_cancel₀ hv (((map_mul _ _ _).symm.trans (congrArg (pv v) h.idem)).trans (mul_one _).symm)
    have c := cut B v e
    rw [o] at c
    rcases h.min _ (idem v) with k | k
    · have := congrArg (pv v) (c.symm.trans k)
      rw [pv_adeleAt B] at this
      exact absurd (this.trans (map_zero _)) one_ne_zero
    · obtain rfl : e = adeleAt v 1 := k.symm.trans c
      exact ⟨v, rfl, (card B v q).1 h.card⟩
  · rintro ⟨v, rfl, h⟩
    refine ⟨idem v, fun k => ?_, B.ext _ 0 ?_ fun w => ((eps_mul _).2 w).trans (map_zero _).symm, fun f k => ?_, (card B v q).2 h⟩
    · exact one_ne_zero ((pv_adeleAt B v 1).symm.trans ((congrArg (pv v) k).trans (map_zero _)))
    · exact ((eps_mul _).1.trans (B.ev v 1).1).trans (map_zero _).symm
    · have c := (mul_comm f _).trans (cut B v f)
      have : pv v f * pv v f = pv v f := (map_mul _ _ _).symm.trans (congrArg (pv v) k)
      rcases eq_or_ne (pv v f) 0 with z | z
      · exact .inl (c.trans (by rw [z]; exact map_zero _))
      · exact .inr (c.trans (by rw [mul_left_cancel₀ z (this.trans (mul_one _).symm)]))

omit B in
theorem main : AdelicAnalysis.St_bas → RamanujanBridge.PlaceIdempotentCharacterisation := fun b E _ _ e q => place (b E) e q
