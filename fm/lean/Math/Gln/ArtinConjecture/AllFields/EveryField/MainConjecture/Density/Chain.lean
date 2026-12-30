import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Flag
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {R κ : Type} [CommRing R] [IsCNL R] [Finite (ResidueField R)]

namespace CatenaryChain

def dm (I : Ideal R) : ℕ := ((ringKrullDim (R ⧸ I)).unbotD 0).toNat

theorem ringKrullDim_quotient_eq_coe_dim (I : Ideal R) [I.IsPrime] : ringKrullDim (R ⧸ I) = dm I := by
  obtain ⟨n, -, e, -⟩ := exists_system_of_parameters (le_maximalIdeal_of_isPrime I)
  rw [dm, e]; rfl

theorem height_add [IsDomain R] (hp : ¬ IsUnit (p : R)) (P : Ideal R) [P.IsPrime] : P.height + ringKrullDim (R ⧸ P) = ringKrullDim R := by
  have := Flag.charP hp
  obtain ⟨V, _, _, n, f, fin, inj, m, -⟩ := cohen p R
  have : IsPrincipalIdealRing V := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain V).out 1 5).2 (⟨_, m⟩ : (maximalIdeal V).IsPrincipal)
  have : IsCM V := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ ..
  rw [← height_comap_of_isIntegral f fin.to_isIntegral inj, ringKrullDim_eq_of_isIntegral f fin.to_isIntegral inj,
    ringKrullDim_eq_of_isIntegral (Ideal.quotientMap P f le_rfl) (fin.to_isIntegral.quotient _) Ideal.quotientMap_injective]
  exact IsCM.height_add_dim Ideal.IsPrime.ne_top'

theorem cut (hp : ¬ IsUnit (p : R)) {𝔮 𝔵 : Ideal R} [𝔮.IsPrime] [𝔵.IsPrime] (le : 𝔮 ≤ 𝔵) (s : Finset R) (hs : ∀ a ∈ s, a ∈ 𝔵) :
    ∃ 𝔷 : Ideal R, 𝔷.IsPrime ∧ 𝔮 ≤ 𝔷 ∧ 𝔷 ≤ 𝔵 ∧ (∀ a ∈ s, a ∈ 𝔷) ∧ dm 𝔮 ≤ s.card + dm 𝔷 := by
  classical
  let f := Ideal.Quotient.mk 𝔮
  obtain ⟨_, _, _⟩ := Flag.of_finite (RingHom.Finite.of_surjective f Ideal.Quotient.mk_surjective)
  have : (𝔵.map f).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime le
  obtain ⟨P, m, l⟩ := Ideal.exists_minimalPrimes_le (J := 𝔵.map f) (I := .span ((s.image f : Finset (R ⧸ 𝔮)) : Set (R ⧸ 𝔮))) (Ideal.span_le.2 (Finset.forall_mem_image.2 fun a h => Ideal.mem_map_of_mem f (hs a h)))
  have := m.1.1
  refine ⟨P.comap f, inferInstance, Ideal.mk_ker.ge.trans (Ideal.ker_le_comap f), (Ideal.comap_mono l).trans (Ideal.comap_map_mk le).le,
    fun a h => m.1.2 (Ideal.subset_span (Finset.mem_image_of_mem f h)), ?_⟩
  have a : (P.height : WithBot ℕ∞) ≤ s.card := WithBot.coe_le_coe.2 ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset m).trans (Nat.cast_le.2 Finset.card_image_le))
  have e := (height_add (p := p) (by rwa [← map_natCast f, isUnit_map_iff]) P).ge.trans
    (add_le_add a (ringKrullDim_le_of_surjective (Ideal.quotientMap P f le_rfl) (Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective)))
  rw [ringKrullDim_quotient_eq_coe_dim, ringKrullDim_quotient_eq_coe_dim] at e; exact_mod_cast e

variable (p) in
def IsChainStep (X : κ → R) (𝔮 : Ideal R) (l : ℕ) : Prop := ∃ (c : Fin (l + 1) → Ideal R) (e : Fin l → κ), (∀ i, (c i).IsPrime ∧ c i ≤ 𝔮 ∧ (p : R) ∈ c i) ∧ Function.Injective e ∧
  ∀ i, (X (e i) ∈ c i.succ ∧ X (e i) ∉ c i.castSucc) ∧ c i.castSucc ≤ c i.succ

variable {X : κ → R} {𝔮 𝔯 𝔵 : Ideal R} {l : ℕ}

theorem IsChainStep.snoc (h : IsChainStep p X 𝔮 l) [pr : 𝔵.IsPrime] (le : 𝔮 ≤ 𝔵) {k} (m : X k ∈ 𝔵) (n : X k ∉ 𝔮) : IsChainStep p X 𝔵 (l + 1) := by
  obtain ⟨c, e, a, inj, b⟩ := h
  refine ⟨Fin.snoc c 𝔵, Fin.snoc e k, Fin.lastCases ?_ fun i => ?_, Fin.snoc_injective_of_injective inj fun ⟨i, h⟩ => n (h ▸ (a _).2.1 (b i).1.1), Fin.lastCases ?_ fun i => ?_⟩ <;>
    simp only [Fin.succ_last, Fin.succ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  exacts [⟨pr, le_rfl, le ((a 0).2.1 (a 0).2.2)⟩, ⟨(a i).1, (a i).2.1.trans le, (a i).2.2⟩, ⟨⟨m, fun h => n ((a _).2.1 h)⟩, (a _).2.1.trans le⟩, b i]

theorem IsChainStep.greedy (hp : ¬ IsUnit (p : R)) (h : IsChainStep p X 𝔮 l) (pr : 𝔮.IsPrime) [𝔵.IsPrime] (le : 𝔮 ≤ 𝔵) :
    ∃ 𝔷 m, IsChainStep p X 𝔷 m ∧ 𝔷.IsPrime ∧ 𝔮 ≤ 𝔷 ∧ 𝔷 ≤ 𝔵 ∧ (∀ k, X k ∈ 𝔵 → X k ∈ 𝔷) ∧ l + dm 𝔮 ≤ m + dm 𝔷 := by
  induction 𝔮 using WellFoundedGT.induction generalizing l with | _ 𝔮 ih
  by_cases! all : ∀ k, X k ∈ 𝔵 → X k ∈ 𝔮
  · exact ⟨𝔮, l, h, pr, le_rfl, le, all, le_rfl⟩
  obtain ⟨k, m, n⟩ := all
  obtain ⟨𝔯, pr, a, b, m, d⟩ := cut hp le {X k} (by simpa)
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton] at m d
  obtain ⟨𝔷, m, h, pr, a', b, c, d⟩ := ih 𝔯 (a.lt_of_not_ge fun l => n (l m)) (h.snoc a m n) pr b
  exact ⟨𝔷, m, h, pr, a.trans a', b, c, by omega⟩

theorem exists_chain [IsDomain R] [Fintype κ] [𝔯.IsPrime] [𝔵.IsPrime] (mp : (p : R) ∈ 𝔯) (le : 𝔯 ≤ 𝔵) (k₀ : κ) (m : X k₀ ∈ maximalIdeal R) (n : X k₀ ∉ 𝔵)
    (s : Finset R) (hs : ∀ a ∈ s, a ∈ 𝔵) {N} (card : s.card ≤ N)
    (H : ∀ 𝔮 𝔷 𝔫 : Ideal R, 𝔮.IsPrime → 𝔷.IsPrime → 𝔫.IsPrime → 𝔮 ≤ 𝔯 → 𝔮 ≤ 𝔷 → 𝔷 ≤ 𝔵 → 𝔷 ≤ 𝔫 → (p : R) ∈ 𝔷 → (∀ k, X k ∈ 𝔯 → X k ∈ 𝔮) →
      (∀ k, X k ∈ 𝔵 → X k ∈ 𝔷) → (∀ a ∈ s, a ∈ 𝔷) → X k₀ ∈ 𝔫 → 𝔫.IsMaximal) {d : ℕ} (hd : ↑(d + 1) ≤ ringKrullDim R) (big : Fintype.card κ + N ≤ d) :
    d = Fintype.card κ + N ∧ IsChainStep p X (maximalIdeal R) (Fintype.card κ) := by
  have hp := Flag.not_unit mp
  obtain ⟨𝔬, po, -, lo, mo, d₀⟩ := cut hp (bot_le (a := 𝔯)) {(p : R)} (by simpa)
  replace mo := mo p (by simp)
  have f : IsChainStep p X 𝔬 0 := ⟨fun _ => 𝔬, Fin.elim0, fun _ => ⟨po, le_rfl, mo⟩, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨𝔮, l, f, pq, oq, qr, xq, d₁⟩ := f.greedy hp po lo
  obtain ⟨𝔶, l, f, py, qy, yx, xy, d₂⟩ := f.greedy hp pq (qr.trans le)
  obtain ⟨𝔷, pz, yz, zx, sz, d₃⟩ := cut hp yx s hs
  obtain ⟨𝔫, pn, zn, -, mn, d₄⟩ := cut hp (le_maximalIdeal_of_isPrime 𝔷) {X k₀} (by simpa using m)
  have := H 𝔮 𝔷 𝔫 pq pz pn qr (qy.trans yz) zx zn (yz (qy (oq mo))) xq (fun k h => yz (xy k h)) sz (mn _ (by simp))
  have d₅ : dm 𝔫 = 0 := by let _ := Ideal.Quotient.field 𝔫; rw [dm, ringKrullDim_eq_zero_of_field]; rfl
  replace f := f.snoc (le_maximalIdeal_of_isPrime 𝔶) m fun h => n (yx h)
  have d₆ : l + 1 ≤ Fintype.card κ := let ⟨_, e, _, inj, _⟩ := f; by simpa using Fintype.card_le_of_injective e inj
  rw [← (RingEquiv.quotientBot R).ringKrullDim, ringKrullDim_quotient_eq_coe_dim] at hd
  have d₇ : d + 1 ≤ dm (⊥ : Ideal R) := by exact_mod_cast hd
  rw [Finset.card_singleton] at d₀ d₄
  exact ⟨by omega, (by omega : l + 1 = Fintype.card κ) ▸ f⟩

open Polynomial in
theorem exists_roots {R : Type} [CommRing R] [IsDomain R] [Fintype κ] {N : ℕ} (P : κ → R[X]) (m : ∀ k, (P k).Monic) (deg : ∀ k, (P k).natDegree = N) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (f : R →+* R'), f.Finite ∧ Function.Injective f ∧ ∀ k, ∃ α : Fin N → R', (P k).map f = ∏ i, (.X - .C (α i)) := by
  have mon := monic_prod_of_monic .univ P fun k _ => m k
  obtain ⟨S, _, _, _, _, _, sp⟩ := mon.exists_splits_map
  obtain ⟨Q, -, pr, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R) (⊥ : Ideal S) (Ideal.comap_bot_le_of_injective _ (FaithfulSMul.algebraMap_injective R S))
  refine ⟨S ⧸ Q, _, inferInstance, algebraMap R _, RingHom.finite_algebraMap.2 inferInstance, (injective_iff_map_eq_zero _).2 fun a h => e.le ((Ideal.Quotient.eq_zero_iff_mem (I := Q)).1 h), fun k => ?_⟩
  replace sp := sp.map (Ideal.Quotient.mk Q)
  rw [Polynomial.map_map] at sp
  have s : ((P k).map (algebraMap R (S ⧸ Q))).Splits := sp.of_dvd (mon.map _).ne_zero (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem P (Finset.mem_univ k)))
  have a := s.eq_prod_roots_of_monic ((m k).map _)
  have b := s.natDegree_eq_card_roots
  rw [(m k).natDegree_map, deg] at b
  generalize ((P k).map (algebraMap R (S ⧸ Q))).roots = r at a b
  obtain ⟨r⟩ := r
  obtain rfl : N = r.length := b
  exact ⟨fun i => r[i.1], a.trans (Fin.prod_univ_fun_getElem r fun a => Polynomial.X - Polynomial.C a).symm⟩

end CatenaryChain

end ArtinAllFields.EF.MC.ParallelDensity
