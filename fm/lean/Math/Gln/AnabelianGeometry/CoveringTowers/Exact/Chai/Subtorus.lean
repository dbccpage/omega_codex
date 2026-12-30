import Gln.AnabelianGeometry.CoveringTowers.Exact.Chai.Logarithm
import Gln.AnabelianGeometry.CoveringTowers.Exact.Chai.Multipliers
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Rigidity

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1

open Iwasawa Iwasawa.Rigidity Function

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T']

variable (p) in
theorem exists_eq_iterate (e : T →ₜ* T) (j : ℕ) : ∃ f : T →ₜ* T, f = e^[j] ∧ map p f = (map p e)^[j] := by
  induction j with
  | zero => exact ⟨.id T, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨f, h, h'⟩ := ih
    exact ⟨f.comp e, congrArg (· ∘ e) h, by rw [map_comp, AlgHom.coe_comp, h', iterate_succ]⟩

variable [IsFree p T]

variable (p) in
theorem surjective_map {f : T →ₜ* T'} (hf : Surjective f) : Surjective (map p f) := fun a => by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  exact (mem_range_map_iff f a).2 fun _ y _ => QuotientGroup.mk_surjective.comp hf y

theorem eq_one_of_dvd_of_sub_one {u : T} (h : (p : Iwasawa p T) ∣ of p u - 1) : u = 1 := by
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨a, ha⟩ := h
  refine of_injective (p := p) (Iwasawa.ext fun N => ?_)
  suffices h : 1 = (u : T ⧸ N.toSubgroup) by rw [proj_of, proj_of, ← h]; rfl
  by_contra h
  refine PadicInt.prime_p.not_dvd_one ⟨(proj p N a).coeff u, ?_⟩
  rw [← nsmul_eq_mul] at ha ⊢
  simpa [MonoidAlgebra.one_def, h, -nsmul_eq_mul] using congrArg (fun a => (proj p N a).coeff u) ha

theorem mem_ker_character_of_powerMap {P : Ideal (Iwasawa p T)} [P.IsPrime] (hp : (p : Iwasawa p T) ∈ P)
    {c : ℤ_[p]} (hc : c ≠ 0) {t : T} (h : IsFree.powerMap c t ∈ (character P).ker) :
    t ∈ (character P).ker := by
  have := charP_quotient_of_mem hp
  replace h := powerMap_mem_ker_character (PadicInt.unitCoeff hc)⁻¹.val h
  rw [← IsFree.powerMap_mul, (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec hc), ← Nat.cast_pow,
    IsFree.powerMap_natCast] at h
  exact iterateFrobenius_inj _ p c.valuation (by simpa [iterateFrobenius_def] using h)

variable {e : T →ₜ* T} (he : Surjective e) (hper : ∀ j > 0, ∀ x, e^[j] x = x → x = 1)
  {I : Ideal (Iwasawa p T)} (hp : (p : Iwasawa p T) ∈ I) (h : ∀ a ∈ I, map p e a ∈ I)
include he hper hp h

theorem le_of_forall_of_sub_one_mem [I.IsPrime] {J : Ideal (Iwasawa p T)} (hpJ : (p : Iwasawa p T) ∈ J)
    (hJ : ∀ x, of p x - 1 ∈ I → of p x - 1 ∈ J) : I ≤ J := by
  have := IsFree.isTopologicalGroup p T
  obtain ⟨X, hX, c, hc, hK⟩ := exists_logarithm p he hper
  refine le_of_separates Ideal.IsPrime.ne_top' hpJ fun x y hxy =>
    exists_multiplier hp (X := X) (fun l => (hX l).mono fun k ⟨j, hj⟩ => ?_) fun he => hxy (hJ _ ?_)
  · obtain ⟨f, hf, hf'⟩ := exists_eq_iterate p e j
    exact ⟨f, hf' ▸ Set.MapsTo.iterate (s := (I : Set (Iwasawa p T))) h j, hf ▸ hj⟩
  refine mem_ker_character.1 (mem_ker_character_of_powerMap hp hc (hK _ ?_
    (fun t ht => mem_ker_character.2 (by simpa using h _ (mem_ker_character.1 ht))) _ ?_))
  · rw [show ((character I).ker : Set T) = (of p · - 1) ⁻¹' I from Set.ext fun _ => mem_ker_character]
    exact (isClosed_ideal I).preimage (by fun_prop)
  · rwa [map_div, div_eq_inv_mul, ← MonoidHom.eq_iff]

theorem exists_of_sub_one_mem (hI : ¬I ≤ .span {(p : Iwasawa p T)}) {P : Ideal (Iwasawa p T)} [P.IsPrime]
    (hP : I ≤ P) : ∃ u ≠ 1, of p u - 1 ∈ P := by
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le hP
  have := hq.isPrime
  obtain ⟨m, hm, h⟩ := exists_iterate_mem (σ := (map p e).toRingHom) (surjective_map p he) h hq
  obtain ⟨f, hf, hf'⟩ := exists_eq_iterate p e m
  contrapose! hI
  refine hq.le.trans (le_of_forall_of_sub_one_mem (e := f) (hf ▸ he.iterate m) (fun j hj => ?_) (hq.le hp)
    (hf' ▸ h) (Ideal.mem_span_singleton_self _) fun x hx => by simp [not_imp_not.1 (hI x) (hqP hx)])
  rw [hf, ← iterate_mul]
  exact hper _ (mul_pos hm hj)

theorem exists_prod_mem (hI : ¬I ≤ .span {(p : Iwasawa p T)}) :
    ∃ s : Multiset T, 1 ∉ s ∧ (s.map (of p · - 1)).prod ∈ I := by
  by_contra! hn
  let S : Submonoid (Iwasawa p T) :=
    { carrier := {a | ∃ s : Multiset T, 1 ∉ s ∧ (s.map (of p · - 1)).prod = a}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨s + t, by simp [hs, ht]⟩ }
  obtain ⟨P, _, hP, hS⟩ := I.exists_le_prime_disjoint S
    (Set.disjoint_right.2 fun _ ⟨s, hs, ha⟩ => ha ▸ hn s hs)
  obtain ⟨u, hu, huP⟩ := exists_of_sub_one_mem he hper hp h hI hP
  exact Set.disjoint_left.1 hS huP ⟨{u}, by simp [hu.symm]⟩

theorem exists_groupRing_mem (hI : ¬I ≤ .span {(p : Iwasawa p T)}) :
    ∃ φ : T →₀ ZMod p, φ ≠ 0 ∧ (φ.sum fun x c => c.val • of p x) ∈ I := by
  obtain ⟨s, hs, hsI⟩ := exists_prod_mem he hper hp h hI
  let P := Ideal.span {(p : Iwasawa p T)}
  let F := MonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl p) _) (character P) fun _ _ => .all _ _
  obtain ⟨φ, hφ⟩ : ∃ φ, F φ = Ideal.Quotient.mk P (s.map (of p · - 1)).prod :=
    ⟨(s.map (.single · 1 - 1)).prod, by simp [map_multiset_prod, F, character]⟩
  have hd : (s.map (of p · - 1)).prod - (φ.coeff.sum fun x c => c.val • of p x) ∈ P := by
    rw [← Ideal.Quotient.eq, ← hφ, map_finsuppSum]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_val]
    rfl
  refine ⟨φ.coeff, fun h0 => ?_, (I.sub_mem_iff_right hsI).1 (I.span_singleton_le_iff_mem.2 hp hd)⟩
  rw [h0, Finsupp.sum_zero_index, sub_zero] at hd
  obtain ⟨u, hu, hd⟩ := (prime_p p T).exists_mem_multiset_map_dvd (Ideal.mem_span_singleton.1 hd)
  exact hs (eq_one_of_dvd_of_sub_one hd ▸ hu)

end MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1
