import Gln.ArtinConjecture.AllFields.BaseChange.Units.FullLevel
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearFormDefs
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev)

def L : Prop := ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → η g = 0) →
  (∀ w ∈ pPlaces p, ∃ c : ZMod p, ∀ g : F.G, ↑g ∈ w.D → η g = c * F.σ g) → ∃ c : ZMod p, η = c • F.σ

structure Ample : Prop where
  witness : ∃ w ∈ E.P, F.IsWitness w
  witnessBar : ∃ w ∈ E.ConjugatePlaces, F.IsWitness w
  hypU : S.HasSplitArtinAndInjectiveUnits
  l : S.L
  cases : F.F1 ∨ S.L1

def ZetaDivisorCondition : Prop := ∀ {O : Type} [CommRing O] [IsCoef p O] {ζ : Iwasawa O S.LevelClassGroup}, ζ ∣ mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta → Iwasawa.IsPrimitive ζ ∧
  (mapCoeff S.LevelClassGroup (padicIntHom p O) S.zeta ∣ ζ → (∀ g h, (of O g - 1) * (of O h - 1) * ζ ∈ S.J O ⊔ Ideal.span {(p : Iwasawa O S.LevelClassGroup)}) →
    ∀ (c : ℤ_[p]) {η}, η ∈ S.homs (ZMod p) →
      ∃ l, CyclicPatchedModules.IsLetter l ∧ (∀ j ∈ S.J O, (p : O) ∣ CyclicPatchedModules.integ j l) ∧ CyclicPatchedModules.conv ζ l = fun g => padicIntHom p O (c + (η (S.out g)).val))

structure Polar : Prop extends S.Ample where
  hypP : S.ZetaDivisorCondition

variable {S} in
theorem Full.ample (h : S.Full) : S.Ample := ⟨h.1, h.2, BaseChange₃.UnitsAndCharacters.hypU h, fun η m z _ => h.l1 η m z, .inr h.l1⟩

instance : CoeOut S.Full S.Ample := ⟨Full.ample⟩

namespace Ample
open Function Module Subgroup BaseChange₃ BaseChange₃.UnitsAndCharacters
variable {S} {a : S.H} (hS : S.Ample)
include hS

theorem exists_witness : ∃ v : S.primes, F.IsWitness v.1.place :=
  let ⟨_, a, b⟩ := hS.witness; ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset a))⟩, witness_place b⟩

theorem surj : Surjective S.art := surjective_art_of_hypU hS.hypU

theorem orderOf_root : orderOf (root S) = F.q := by
  obtain ⟨v, hv⟩ := hS.exists_witness
  exact (orderOf_dvd_of_pow_eq_one (S.ext_proj fun v => rt_pow_q_eq_one v.1)).antisymm
    ((orderOf_rootOfUnity (not_deep hv)).symm.dvd.trans (orderOf_map_dvd (S.proj v).toMonoidHom (root S)))

theorem fin_root : IsOfFinOrder (root S) := orderOf_pos_iff.1 (by rw [hS.orderOf_root]; exact (one_lt_q F).le)

theorem fin_root' : IsOfFinOrder (⟨_, root_mem⟩ : S.U) := (S.U.subtype_injective.isOfFinOrder_iff (x := ⟨_, root_mem⟩)).1 (hS.fin_root)

theorem torsion_U (ha : a ∈ S.U) (o : IsOfFinOrder a) : a ∈ zpowers (root S) := by
  obtain ⟨g, hg⟩ := hS.hypU.cyclic.exists_generator
  have fin : IsOfFinOrder g.1.1 := S.U.subtype.isOfFinOrder g.2
  have gen {b : S.H} (hb : b ∈ S.U) (o : IsOfFinOrder b) : b ∈ zpowers g.1.1 :=
    have o' : IsOfFinOrder (⟨b, hb⟩ : S.U) := orderOf_pos_iff.1 (by rw [Subgroup.orderOf_mk]; exact o.orderOf_pos)
    (hg ⟨⟨b, hb⟩, o'⟩).imp fun _ e => congrArg (·.1.1) e
  obtain ⟨k, e : g.1.1 ^ k = _⟩ := fin.mem_powers_iff_mem_zpowers.2 (gen root_mem hS.fin_root)
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) fin
  have nd : ¬ p ∣ k := by
    rintro ⟨j, rfl⟩
    obtain ⟨_, x, -, ne⟩ := hS.exists_witness
    have := (kummerClass_eq_zero_iff hS.surj root_mem).2 ⟨_, pow_mem g.1.2 j, by rw [← e, pow_mul']⟩
    exact ne (congrFun ((rel_root.kum_eq_of_rel hS.surj root_mem).symm.trans this) x)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime ((hp.out.coprime_pow_of_not_dvd (m := n) nd).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hn))
  exact zpowers_le.2 (by rw [← hm, e]; exact npow_mem_zpowers _ _) (gen ha o)

theorem exists_root : ∃ s ∈ S.U, orderOf s = F.q ∧ (∀ a ∈ S.U, IsOfFinOrder a → a ∈ zpowers s) ∧ S.kummerClass s = F.σ ∧
    (∀ v : S.primes, ¬ v.1.place.IsDeep F.G → orderOf (S.proj v s) = F.q) ∧
    ∀ v : S.primes, F.IsWitness v.1.place → CommGroup.torsion v.1.H = zpowers (S.proj v s) :=
  ⟨_, root_mem, hS.orderOf_root, fun _ => hS.torsion_U, rel_root.kum_eq_of_rel (hS.surj) root_mem, fun _ => orderOf_rootOfUnity,
    fun _ => torsion_witness⟩

theorem rank_U : rk S.U ℤ_[p] + 1 = F.d + S.primes.card := by
  rw [← finrank_classes (hS.hypU), ← rk_U (hS.surj), rk_of_cyclic (hS.hypU).cyclic (hS.fin_root')]
  exact fun e => (one_lt_q F).ne (by rw [← hS.orderOf_root, show root S = 1 from congrArg Subtype.val e, orderOf_one])

open Classical in
theorem finrank_homs : finrank ℤ_[p] (S.homs ℤ_[p]) = F.d + {v ∈ S.primes | v.place.IsDeep F.G}.card + 1 := by
  have := rk_split (hS.hypU) ℤ_[p]
  have u := hS.rank_U
  simp only [rk_local_padic, Finset.sum_add_distrib, sum_pDeg, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at this
  rw [Finset.card_filter, ← Finset.sum_coe_sort]
  omega

theorem exists_lift {ψ : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p))
    (h : ∀ w ∈ S, ¬ w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g) → ψ g = 0) :
    ∃ η ∈ S.homs ℤ_[p], bar η = ψ := by
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl hψ
  have loc (v : S.primes) (x : v.1.H) (o : IsOfFinOrder x) : ξ (S.art (S.incl v x)) = 0 := by
    by_cases d : v.1.place.IsDeep F.G
    · simp [free_deep d x o, additiveCharacter_one c]
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
    rw [← lc_ov_eq_toCl, ← Ov.loc_eq, S.artin_loc (chosenPlaceAbove₃ v.1).mem_lev _ g.2.1]
    exact h _ (S.mem_primes.1 v.2) d _ g.2.1 (by rwa [← cl_coe] at o)
  have tor (x) (o : IsOfFinOrder x) : ξ x = 0 := by
    obtain ⟨s, hs⟩ := (hS.hypU).split
    rw [← hs x, additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) (s x)]
    exact Finset.sum_eq_zero fun v _ => loc v _ (((S.proj v).comp s).toMonoidHom.isOfFinOrder o)
  obtain ⟨n, q, s, e, k⟩ := IsFiniteZpModule.exists_torus (p := p) S.LevelClassGroup
  choose l hl using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (ξ (s (.ofAdd (Pi.single i 1))))
  let L (x : Multiplicative (Fin n → ℤ_[p])) := x.toAdd ⬝ᵥ l
  have m : L ∈ Ch _ ℤ_[p] := fun x y => add_dotProduct x.toAdd y.toAdd l
  have m' : (fun x => PadicInt.toZMod (L x)) ∈ Ch _ (ZMod p) := fun x y => by simp [additiveCharacter_mul m]
  have key (x) : PadicInt.toZMod (L x) = ξ (s x) := DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨additiveCharacterHom m', IsFiniteZpModule.continuous _⟩)
    (f' := ⟨additiveCharacterHom (comp_mem_additiveCharacters c s), IsFiniteZpModule.continuous _⟩) fun i => (congrArg PadicInt.toZMod (single_one_dotProduct i l)).trans (hl i)) x
  refine ⟨_, comp_mem_homs (comp_mem_additiveCharacters m q), funext fun g => (key _).trans (sub_eq_zero.1 ((additiveCharacter_div c _ _).symm.trans (tor _ ?_)))⟩
  simp [k, e]

end ArtinAllFields.Fld.Lev.Ample
