import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Gln.Functoriality.SmallRank.Statements.Ramanujan.ExactLifts
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def tn (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
def prC {C : Type} (S T : Multiset C) : ℕ := (S.map fun A => T.count A).sum
structure Sys (F : Type) [Field F] [NumberField F] where
  C : Type
  rk : C → ℕ
  sa : C → Pl F → Multiset ℂ
  inf : C → (F →+* ℂ) → Multiset ℂ
  one : C
  dual : C → C
  det : C → C
  ten : C → C → Multiset C
  pos : ∀ A, 0 < rk A
  card : ∀ A, ∀ᶠ v in cofinite, (sa A v).card = rk A ∧ ∀ z ∈ sa A v, ‖z‖ = 1
  cardInfEqRank : ∀ A τ, (inf A τ).card = rk A
  one_sa : ∀ᶠ v in cofinite, sa one v = {1}
  dual_sa : ∀ A, ∀ᶠ v in cofinite, sa (dual A) v = (sa A v).map (·⁻¹)
  det_sa : ∀ A, ∀ᶠ v in cofinite, sa (det A) v = {(sa A v).prod}
  tensor_satake : ∀ A B, ∀ᶠ v in cofinite, (ten A B).bind (sa · v) = tn (sa A v) (sa B v)
  tensorProductInf : ∀ A B τ, (ten A B).bind (inf · τ) = (inf A τ).bind fun z => (inf B τ).map (z + ·)
  pair : ∀ S T S' T' : Multiset C, (∀ᶠ v in cofinite, tn (S.bind (sa · v)) ((T.bind (sa · v)).map (·⁻¹)) =
    tn (S'.bind (sa · v)) ((T'.bind (sa · v)).map (·⁻¹))) → prC S T = prC S' T'
  nice : ∀ A, 2 ≤ rk A ∨ (A ≠ one ∧ ∃ r : ℕ, 0 < r ∧ ∀ᶠ v in cofinite, ∀ z ∈ sa A v, z ^ r = 1) → Nice (PlaceNorm₃ F) (sa A) 0
  up : ∀ A, ∃ f : Form F, f.n = rk A ∧ (∀ᶠ v in cofinite, Sat v f.φ (sa A v)) ∧ ∀ τ, HasInfinitesimalCharacter τ f.φ (inf A τ)
  dn : ∀ f : Form F, f.IsTemperedAtAlmostAllPlaces → ∃ A, rk A = f.n ∧ (∀ v a, Sat v f.φ a → sa A v = a) ∧ ∀ τ l, HasInfinitesimalCharacter τ f.φ l → inf A τ = l
  tmp : ∀ f : Form F, f.n ≤ 5 → Unr f → f.IsTemperedAtAlmostAllPlaces
def SysEx : Prop := ForallTotallyRealOrCM fun F _ _ => Nonempty (Sys F)
def ForallTemperedSystem (P : ∀ (F : Type) [Field F] [NumberField F], Sys F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (𝒮 : Sys F), P F 𝒮
def Basic : Prop := ForallTemperedSystem fun F _ _ 𝒮 =>
  (∀ S T : Multiset 𝒮.C, (∀ᶠ v in cofinite, S.bind (𝒮.sa · v) = T.bind (𝒮.sa · v)) → S = T) ∧
  (∀ A χ, 𝒮.rk χ = 1 → ∃ B, 𝒮.ten A χ = {B}) ∧ (∀ A B, ((𝒮.ten A B).map 𝒮.rk).sum = 𝒮.rk A * 𝒮.rk B) ∧
  𝒮.rk 𝒮.one = 1 ∧ (∀ A, 𝒮.rk (𝒮.dual A) = 𝒮.rk A ∧ 𝒮.rk (𝒮.det A) = 1 ∧ 𝒮.ten 𝒮.one A = {A}) ∧
  (∀ A B D, (𝒮.ten A B).count D = (𝒮.ten D (𝒮.dual B)).count A) ∧
  ∀ S : Multiset 𝒮.C, ∃ S' : RealIsobaricSum F, S'.Unitary ∧ ∀ᶠ v in cofinite, S'.HasIsobaricSatakeParameters v (S.bind (𝒮.sa · v))
def sym (α β : ℂ) (k : ℕ) : Multiset ℂ := (Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j
def Tri (F : Type) [Field F] [NumberField F] (𝒮 : Sys F) : Prop := ∀ π, 𝒮.rk π = 2 →
  (∃ η, 𝒮.rk η = 1 ∧ η ≠ 𝒮.one ∧ 𝒮.ten π η = {π}) ∨
  ((∃ N : ℕ, 0 < N ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → α ^ N = β ^ N) ∧ ∀ τ s t, 𝒮.inf π τ = {s, t} → s = t) ∨
  ∀ (k : ℕ) (j : ℤ), ∃ σ, 𝒮.rk σ = k + 1 ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
    𝒮.sa σ v = (sym α β k).map ((α * β) ^ j * ·)
def SystemTrichotomyOfFusionGraph : Prop := FusionGraphTrichotomy → Basic → ForallTemperedSystem Tri
def PlaceCountRealVersusNatural : Prop := PlN → ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Pl F → Prop) (d : ℝ), Tendsto (fun X => (((PlacesOfNormLe F X).filter P).card : ℝ) / (PlacesOfNormLe F X).card) atTop (𝓝 d) → HasNaturalDensityOfPlaces P d) ∧
  (∀ (u : Pl F → ℂ) (c : ℂ), Mean (PlacesOfNormLe F) u c →
    Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v | q v ≤ X}, u v) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 c)) ∧
  (TraceMeanPrimeNumberTheorem → Tendsto (fun X : ℝ => ({v : Pl F | q v ≤ X}.ncard : ℝ) / (X / Real.log X)) atTop (𝓝 1))
def SatoTateOfSymmetricPowers : Prop := TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural → WeylCriterionDensity → WeylCriterionEven → Basic → ForallTemperedSystem fun F _ _ 𝒮 => ∀ (f : Form F) π, 𝒮.rk π = 2 →
  (∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v)) → (∀ v a, Sat v f.φ a → 𝒮.sa π v = a) →
  (∀ (k : ℕ) (j : ℤ), ∃ σ, 𝒮.rk σ = k + 1 ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
    𝒮.sa σ v = (sym α β k).map ((α * β) ^ j * ·)) → SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f
def SatoTateTrichotomyGL2Reduction : Prop := SysEx → Basic → ForallTemperedSystem Tri → (ForallTemperedSystem fun F _ _ 𝒮 => ∀ (f : Form F) π, 𝒮.rk π = 2 →
  (∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v)) → (∀ v a, Sat v f.φ a → 𝒮.sa π v = a) →
  (∀ (k : ℕ) (j : ℤ), ∃ σ, 𝒮.rk σ = k + 1 ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
    𝒮.sa σ v = (sym α β k).map ((α * β) ^ j * ·)) → SymCusp f ∧ SatoTateAbsoluteTraceLaw f ∧ SatoTateAllComponents f) → Trichotomy ∧ SatoTateGL2
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace TemperedSystemBasics
open RamanujanSelberg
theorem tensor_multiset_comm (s t : Multiset ℂ) : tn s t = tn t s := by
  have e : ∀ s t : Multiset ℂ, tn s t = s.bind fun a => t.bind fun b => {a * b} := by
    intro s t; simp only [tn, Multiset.bind_singleton]
  rw [e s t, e t s, Multiset.bind_bind]
  congr 1; funext b; congr 1; funext a; rw [mul_comm]
theorem tn_assoc (s t u : Multiset ℂ) : tn (tn s t) u = tn s (tn t u) := by
  simp only [tn, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map,
    Function.comp_def, mul_assoc]
theorem tensor_singleton_one (s : Multiset ℂ) : tn s {1} = s := by
  simpa [tn] using Multiset.bind_singleton s (fun a => a)
theorem map_inv_tensor_multiset (s t : Multiset ℂ) : (tn s t).map (·⁻¹) = tn (s.map (·⁻¹)) (t.map (·⁻¹)) := by
  simp only [tn, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_inv]
theorem inv_inv' (s : Multiset ℂ) : (s.map (·⁻¹)).map (·⁻¹) = s := by
  simp [Multiset.map_map]
theorem card_tensor_eq_mul (s t : Multiset ℂ) : Multiset.card (tn s t) = Multiset.card s * Multiset.card t := by
  simp [tn, Multiset.card_bind]
theorem tw (a : Multiset ℂ) {c : ℂ} (hc : c ≠ 0) :
    tn (tn a {c}) ((tn a {c}).map (·⁻¹)) = tn a (a.map (·⁻¹)) := by
  have e : tn {c} {c⁻¹} = {1} := by simp [tn, hc]
  rw [map_inv_tensor_multiset, Multiset.map_singleton, tn_assoc, ← tn_assoc {c}, tensor_multiset_comm {c}, tn_assoc _ {c}, e, tensor_singleton_one]
theorem adj (a b d : Multiset ℂ) :
    tn (tn a b) (d.map (·⁻¹)) = tn a ((tn d (b.map (·⁻¹))).map (·⁻¹)) := by
  rw [map_inv_tensor_multiset, inv_inv', tn_assoc, tensor_multiset_comm b]
variable {C : Type}
theorem countPairing_singleton_right (S : Multiset C) (D : C) : prC S {D} = S.count D := by
  induction S using Multiset.induction_on with
  | empty => simp [prC]
  | cons a s ih =>
    simp only [prC, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, Multiset.count_singleton, Multiset.count_cons, add_comm]
    by_cases h : a = D
    · simp [h]
    · simp [h, Ne.symm h]
theorem countPairing_singleton_left (A : C) (T : Multiset C) : prC {A} T = T.count A := by simp [prC]
theorem card_le (S : Multiset C) : Multiset.card S ≤ prC S S := by
  have : (S.map fun _ => 1).sum ≤ (S.map fun A => S.count A).sum :=
    Multiset.sum_map_le_sum_map _ _ fun A hA => Multiset.one_le_count_iff_mem.2 hA
  simpa [prC] using this
theorem countPairing_eq_sum (S T : Multiset C) (U : Finset C) (hU : S.toFinset ⊆ U) :
    prC S T = ∑ A ∈ U, S.count A * T.count A := by
  rw [prC, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  exact Finset.sum_subset hU fun x _ hx => by
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hx), zero_mul]
theorem multiset_eq_of_prC_eq (S T : Multiset C) (h1 : prC S S = prC S T) (h2 : prC S T = prC T T) : S = T := by
  ext A
  have e1 := countPairing_eq_sum S S (S.toFinset ∪ T.toFinset) Finset.subset_union_left
  have e2 := countPairing_eq_sum S T (S.toFinset ∪ T.toFinset) Finset.subset_union_left
  have e3 := countPairing_eq_sum T T (S.toFinset ∪ T.toFinset) Finset.subset_union_right
  have hs : ∑ A ∈ S.toFinset ∪ T.toFinset, ((S.count A : ℤ) - T.count A) ^ 2
      = (prC S S : ℤ) - 2 * prC S T + prC T T := by
    rw [e1, e2, e3]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hz : ∑ A ∈ S.toFinset ∪ T.toFinset, ((S.count A : ℤ) - T.count A) ^ 2 = 0 := by
    rw [hs, ← h2, ← h1]; ring
  by_cases hA : A ∈ S.toFinset ∪ T.toFinset
  · have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hz A hA
    have h' : (S.count A : ℤ) - T.count A = 0 := by simpa using h
    omega
  · simp only [Finset.mem_union, Multiset.mem_toFinset, not_or] at hA
    rw [Multiset.count_eq_zero_of_notMem hA.1, Multiset.count_eq_zero_of_notMem hA.2]
theorem singleton_of_countPairing_self_eq_one (S : Multiset C) (h : prC S S = 1) : ∃ B, S = {B} := by
  have h1 := card_le S
  have h0 : Multiset.card S ≠ 0 := by
    intro e; rw [Multiset.card_eq_zero] at e; subst e; simp [prC] at h
  exact Multiset.card_eq_one.1 (by omega)
theorem eventually_forall_mem_multiset {α : Type} {l : Filter α} (S : Multiset C) {p : C → α → Prop} (h : ∀ A, ∀ᶠ v in l, p A v) :
    ∀ᶠ v in l, ∀ A ∈ S, p A v := by
  filter_upwards [(Filter.eventually_all_finset S.toFinset).2 fun A _ => h A] with v hv A hA
  exact hv A (by simpa using hA)
theorem bind_eq (l : List C) (g : C → Multiset ℂ) :
    (l : Multiset C).bind g = ∑ i : Fin l.length, g (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, ih]
    simp [Fin.sum_univ_succ]
end TemperedSystemBasics
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace TemperedSystemBasics
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]
theorem infinite_finitePlaces₂ : Infinite (Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)
variable (𝒮 : Sys F)
theorem strong_multiplicity_one (S T : Multiset 𝒮.C) (h : ∀ᶠ v in cofinite, S.bind (𝒮.sa · v) = T.bind (𝒮.sa · v)) : S = T :=
  multiset_eq_of_prC_eq S T (𝒮.pair S S S T (h.mono fun v hv => by rw [hv]))
    (𝒮.pair S T T T (h.mono fun v hv => by rw [hv]))
theorem rk_one : 𝒮.rk 𝒮.one = 1 := by
  have : Infinite (Pl F) := infinite_finitePlaces₂
  obtain ⟨v, h1, h2⟩ := ((𝒮.card 𝒮.one).and 𝒮.one_sa).exists
  have := h1.1; rw [h2] at this; simpa using this.symm
theorem rk_dual (A : 𝒮.C) : 𝒮.rk (𝒮.dual A) = 𝒮.rk A := by
  have : Infinite (Pl F) := infinite_finitePlaces₂
  obtain ⟨v, h1, h2, h3⟩ := ((𝒮.card (𝒮.dual A)).and ((𝒮.card A).and (𝒮.dual_sa A))).exists
  have := h1.1; rw [h3, Multiset.card_map, h2.1] at this; exact this.symm
theorem rk_det (A : 𝒮.C) : 𝒮.rk (𝒮.det A) = 1 := by
  have : Infinite (Pl F) := infinite_finitePlaces₂
  obtain ⟨v, h1, h2⟩ := ((𝒮.card (𝒮.det A)).and (𝒮.det_sa A)).exists
  have := h1.1; rw [h2] at this; simpa using this.symm
theorem temperedSystem_one_tensor (A : 𝒮.C) : 𝒮.ten 𝒮.one A = {A} := by
  refine strong_multiplicity_one 𝒮 _ _ ?_
  filter_upwards [𝒮.tensor_satake 𝒮.one A, 𝒮.one_sa] with v h1 h2
  rw [h1, h2, tensor_multiset_comm, tensor_singleton_one]; simp
theorem rank (A B : 𝒮.C) : ((𝒮.ten A B).map 𝒮.rk).sum = 𝒮.rk A * 𝒮.rk B := by
  have : Infinite (Pl F) := infinite_finitePlaces₂
  obtain ⟨v, h1, h2, h3, h4⟩ := ((eventually_forall_mem_multiset (𝒮.ten A B) 𝒮.card).and
    ((𝒮.tensor_satake A B).and ((𝒮.card A).and (𝒮.card B)))).exists
  have e := congrArg Multiset.card h2
  rw [Multiset.card_bind, card_tensor_eq_mul, h3.1, h4.1] at e
  rw [← e]; congr 1
  exact Multiset.map_congr rfl fun D hD => (h1 D hD).1.symm
theorem twist (A χ : 𝒮.C) (h : 𝒮.rk χ = 1) : ∃ B, 𝒮.ten A χ = {B} := by
  refine singleton_of_countPairing_self_eq_one _ ?_
  have e : prC (𝒮.ten A χ) (𝒮.ten A χ) = prC {A} {A} := by
    refine 𝒮.pair _ _ _ _ ?_
    filter_upwards [𝒮.tensor_satake A χ, 𝒮.card χ] with v h1 h2
    obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 (h2.1.trans h)
    have c0 : c ≠ 0 := by
      have := h2.2 c (by simp [hc]); intro e; simp [e] at this
    rw [h1, hc, tw _ c0]; simp
  rw [e, countPairing_singleton_left]; simp
theorem adjoint (A B D : 𝒮.C) : (𝒮.ten A B).count D = (𝒮.ten D (𝒮.dual B)).count A := by
  rw [← countPairing_singleton_right, ← countPairing_singleton_left]
  refine 𝒮.pair _ _ _ _ ?_
  filter_upwards [𝒮.tensor_satake A B, 𝒮.tensor_satake D (𝒮.dual B), 𝒮.dual_sa B] with v h1 h2 h3
  rw [h1, h2, h3]; simp only [Multiset.singleton_bind]; exact adj _ _ _
theorem exists_unitary_isobaric_sum (S : Multiset 𝒮.C) : ∃ S' : RealIsobaricSum F, S'.Unitary ∧ ∀ᶠ v in cofinite, S'.HasIsobaricSatakeParameters v (S.bind (𝒮.sa · v)) := by
  choose f hn hs hi using 𝒮.up
  refine ⟨⟨S.toList.length, fun i => f (S.toList.get i), fun _ => 0⟩, fun _ => rfl, ?_⟩
  filter_upwards [eventually_forall_mem_multiset S hs] with v hv
  refine ⟨fun i => 𝒮.sa (S.toList.get i) v, fun i => hv _ ?_, ?_⟩
  · rw [← Multiset.mem_toList]; exact List.get_mem _ _
  · conv_lhs => rw [← Multiset.coe_toList S]
    rw [bind_eq]; simp
end TemperedSystemBasics
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace TemperedSystemBasics
open RamanujanSelberg
variable (F : Type) [Field F] [NumberField F]
theorem set_eq (h : PlN) (X : ℝ) (hX : 0 ≤ X) : {v : Pl F | q v ≤ X} = ↑(PlacesOfNormLe F ⌊X⌋₊) := by
  ext v
  have e := (h F).2.1 ⌊X⌋₊ v
  rw [Finset.mem_coe, e, Nat.le_floor_iff hX]; rfl
theorem dens (h : PlN) (P : Pl F → Prop) (d : ℝ)
    (t : Tendsto (fun X => (((PlacesOfNormLe F X).filter P).card : ℝ) / (PlacesOfNormLe F X).card) atTop (𝓝 d)) : HasNaturalDensityOfPlaces P d := by
  unfold HasNaturalDensityOfPlaces
  refine (t.comp (tendsto_nat_floor_atTop (α := ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  have e : {v | q v ≤ X ∧ P v} = ↑((PlacesOfNormLe F ⌊X⌋₊).filter P) := by
    rw [show {v | q v ≤ X ∧ P v} = {v | q v ≤ X} ∩ {v | P v} from rfl, set_eq F h X hX]
    ext v; simp
  simp only [Function.comp]
  rw [e, set_eq F h X hX, Set.ncard_coe_finset, Set.ncard_coe_finset]
theorem mean (h : PlN) (u : Pl F → ℂ) (c : ℂ) (t : Mean (PlacesOfNormLe F) u c) :
    Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v | q v ≤ X}, u v) / {v : Pl F | q v ≤ X}.ncard) atTop (𝓝 c) := by
  unfold Mean at t
  refine (t.comp (tendsto_nat_floor_atTop (α := ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with X hX
  have e0 : (∑ᶠ v ∈ {v : Pl F | q v ≤ X}, u v) = ∑ v ∈ PlacesOfNormLe F ⌊X⌋₊, u v := by
    rw [← finsum_mem_coe_finset, set_eq F h X hX]
  have e : (∑ᶠ (v : Pl F) (_ : q v ≤ X), u v) = ∑ v ∈ PlacesOfNormLe F ⌊X⌋₊, u v := e0
  show (∑ v ∈ PlacesOfNormLe F ⌊X⌋₊, u v) / ((PlacesOfNormLe F ⌊X⌋₊).card : ℂ) = _
  rw [e, set_eq F h X hX, Set.ncard_coe_finset]
theorem log_ratio : Tendsto (fun X : ℝ => Real.log X / Real.log (⌊X⌋₊ : ℝ)) atTop (𝓝 1) := by
  have a1 : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ) / X) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have a2 : Tendsto (fun X : ℝ => Real.log (((⌊X⌋₊ : ℝ) / X)⁻¹)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp (by simpa using a1.inv₀ one_ne_zero : Tendsto (fun X : ℝ => ((⌊X⌋₊ : ℝ) / X)⁻¹) atTop (𝓝 1))
    simpa [Function.comp_def] using this
  have a3 : Tendsto (fun X : ℝ => Real.log (⌊X⌋₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))
  have a4 := (a2.div_atTop a3).const_add 1
  rw [add_zero] at a4
  refine a4.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have n2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have n2' : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast n2
  have l0 : Real.log (⌊X⌋₊ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_inv, Real.log_div (by linarith) (by linarith)]
  field_simp; ring
theorem auxiliary_fact₅ (h : PlN) (p : TraceMeanPrimeNumberTheorem) :
    Tendsto (fun X : ℝ => ({v : Pl F | q v ≤ X}.ncard : ℝ) / (X / Real.log X)) atTop (𝓝 1) := by
  have t := (((p F).1).comp (tendsto_nat_floor_atTop (α := ℝ))).mul
    ((tendsto_nat_floor_div_atTop (R := ℝ)).mul log_ratio)
  rw [show (1 : ℝ) * (1 * 1) = 1 by norm_num] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have n2 : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have n2' : (2 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast n2
  have l0 : Real.log (⌊X⌋₊ : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have lX : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
  have X0 : X ≠ 0 := by linarith
  have n0 : (⌊X⌋₊ : ℝ) ≠ 0 := by linarith
  simp only [Function.comp]
  rw [set_eq F h X (by linarith), Set.ncard_coe_finset]
  field_simp
end TemperedSystemBasics
end CyclicBaseChange
end
end
section
open scoped Classical
namespace CyclicBaseChange
theorem basic : Basic := fun _ _ _ 𝒮 => ⟨TemperedSystemBasics.strong_multiplicity_one 𝒮, TemperedSystemBasics.twist 𝒮, TemperedSystemBasics.rank 𝒮, TemperedSystemBasics.rk_one 𝒮,
  fun A => ⟨TemperedSystemBasics.rk_dual 𝒮 A, TemperedSystemBasics.rk_det 𝒮 A, TemperedSystemBasics.temperedSystem_one_tensor 𝒮 A⟩, TemperedSystemBasics.adjoint 𝒮, TemperedSystemBasics.exists_unitary_isobaric_sum 𝒮⟩
theorem placeCountRealVersusNatural_holds : PlaceCountRealVersusNatural := fun h F _ _ => ⟨fun P d t => TemperedSystemBasics.dens F h P d t, fun u c t => TemperedSystemBasics.mean F h u c t,
  fun p => TemperedSystemBasics.auxiliary_fact₅ F h p⟩
end CyclicBaseChange
end
section
open Filter Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GLTwoTrichotomy

theorem tensor_comm_complex_multiset (s t : Multiset ℂ) : tn s t = tn t s := by
  unfold tn
  rw [Multiset.bind_map_comm]
  refine Multiset.bind_congr ?_
  intro b _
  exact Multiset.map_congr rfl (fun a _ => mul_comm a b)

theorem tn_pair_eq_map_add_map (s : Multiset ℂ) (a b : ℂ) : tn s {a, b} = s.map (· * a) + s.map (· * b) := by
  have h : ∀ x : ℂ, (({a, b} : Multiset ℂ)).map (x * ·) = {x * a} + {x * b} := fun x => by
    simp [Multiset.insert_eq_cons, Multiset.singleton_add]
  simp only [tn, h, Multiset.bind_add, Multiset.bind_singleton]

theorem tn_singleton_eq_map_mul (s : Multiset ℂ) (g : ℂ) : tn s {g} = s.map (· * g) := by
  simp [tn, Multiset.bind_singleton]

theorem tensor_map_const_mul (s t : Multiset ℂ) (e c : ℂ) :
    tn (s.map (e * ·)) (t.map (c * ·)) = (tn s t).map (e * c * ·) := by
  simp only [tn, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr ?_
  intro a _
  exact Multiset.map_congr rfl (fun b _ => by ring)

theorem mul_mem_tensor_multiset {s t : Multiset ℂ} {a b : ℂ} (ha : a ∈ s) (hb : b ∈ t) : a * b ∈ tn s t :=
  Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨b, hb, rfl⟩⟩

theorem sym_succ (α β : ℂ) (k : ℕ) :
    sym α β (k + 1) = (sym α β k).map (α * ·) + {β ^ (k + 1)} := by
  unfold sym
  rw [Multiset.range_succ (k + 1), Multiset.map_cons, Multiset.map_map,
    add_comm _ ({_} : Multiset ℂ), Multiset.singleton_add]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro j hj
  have hj' : j ≤ k := by
    have := Multiset.mem_range.1 hj
    omega
  have : k + 1 - j = (k - j) + 1 := by omega
  simp only [Function.comp, this, pow_succ]
  ring

theorem cg (α β : ℂ) (k : ℕ) :
    tn (sym α β (k + 1)) {α, β} = sym α β (k + 2) + (sym α β k).map (α * β * ·) := by
  rw [tn_pair_eq_map_add_map, sym_succ α β (k + 1)]
  have h1 : (sym α β (k + 1)).map (· * α) = (sym α β (k + 1)).map (α * ·) :=
    Multiset.map_congr rfl (fun a _ => mul_comm a α)
  have h2 : (sym α β (k + 1)).map (· * β) = (sym α β k).map (α * β * ·) + {β ^ (k + 1 + 1)} := by
    rw [sym_succ α β k, Multiset.map_add, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun a _ => by simp only [Function.comp]; ring)
  rw [h1, h2]
  abel

theorem cg_step {α β e c f : ℂ} {k : ℕ} {x : Multiset ℂ}
    (h : x + (sym α β k).map (f * ·) = tn ((sym α β (k + 1)).map (e * ·)) (({α, β} : Multiset ℂ).map (c * ·)))
    (hf : f = e * c * (α * β)) : x = (sym α β (k + 2)).map (e * c * ·) := by
  rw [tensor_map_const_mul, cg, Multiset.map_add, Multiset.map_map (e * c * ·) (α * β * ·)] at h
  have h2 : (sym α β k).map (f * ·) = (sym α β k).map ((e * c * ·) ∘ (α * β * ·)) :=
    Multiset.map_congr rfl (fun a _ => by simp only [Function.comp, hf]; ring)
  rw [h2] at h
  exact add_right_cancel h

theorem map_pair {X : Type} (b : Bool) (M : Multiset X) (p q : X × Bool)
    (h : M.map (·, b) = {p, q}) : p.2 = b ∧ q.2 = b ∧ M = {p.1, q.1} := by
  have hp : p ∈ M.map (·, b) := by rw [h]; simp
  have hq : q ∈ M.map (·, b) := by rw [h]; simp
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hq
  refine ⟨rfl, rfl, ?_⟩
  have := congrArg (Multiset.map Prod.fst) h
  simpa [Multiset.map_map, Function.comp_def, Multiset.insert_eq_cons] using this

end GLTwoTrichotomy
end CyclicBaseChange
end
end
section
open Filter Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GLTwoTrichotomy
variable {F : Type} [Field F] [NumberField F] (𝒮 : Sys F)

def bipartiteTensor (π : 𝒮.C) : 𝒮.C × Bool → Multiset (𝒮.C × Bool)
  | (A, false) => (𝒮.ten A π).map (·, true)
  | (A, true) => (𝒮.ten A (𝒮.dual π)).map (·, false)

theorem ten2_false_eq_map_ten (π A : 𝒮.C) : bipartiteTensor 𝒮 π (A, false) = (𝒮.ten A π).map (·, true) := rfl
theorem ten2_true_eq_map_ten_dual (π A : 𝒮.C) : bipartiteTensor 𝒮 π (A, true) = (𝒮.ten A (𝒮.dual π)).map (·, false) := rfl

def Tw (π A : 𝒮.C) (k : ℕ) (m : ℤ) : Prop :=
  ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → 𝒮.sa A v = (sym α β k).map ((α * β) ^ m * ·)

theorem nz (π : 𝒮.C) : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → α * β ≠ 0 := by
  filter_upwards [𝒮.card π] with v hv α β h
  have ha : ‖α‖ = 1 := hv.2 α (by rw [h]; simp)
  have hb : ‖β‖ = 1 := hv.2 β (by rw [h]; simp)
  refine mul_ne_zero ?_ ?_ <;> intro h0
  · simp [h0] at ha
  · simp [h0] at hb

theorem dual_tw (π : 𝒮.C) : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
    𝒮.sa (𝒮.dual π) v = ({α, β} : Multiset ℂ).map ((α * β) ^ (-1 : ℤ) * ·) := by
  filter_upwards [𝒮.dual_sa π, nz 𝒮 π] with v h1 h2 α β h
  have h3 := h2 α β h
  have hα : α ≠ 0 := left_ne_zero_of_mul h3
  have hβ : β ≠ 0 := right_ne_zero_of_mul h3
  have e1 : (α * β) ^ (-1 : ℤ) * α = β⁻¹ := by rw [zpow_neg_one]; field_simp
  have e2 : (α * β) ^ (-1 : ℤ) * β = α⁻¹ := by rw [zpow_neg_one]; field_simp
  rw [h1, h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, e1, e2]
  exact Multiset.pair_comm _ _

theorem tw_step (π A X D E : 𝒮.C) (k : ℕ) (e c : ℤ) (hten : 𝒮.ten A X = {D, E})
    (hX : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
      𝒮.sa X v = ({α, β} : Multiset ℂ).map ((α * β) ^ c * ·))
    (hA : Tw 𝒮 π A (k + 1) e) (hE : Tw 𝒮 π E k (e + c + 1)) : Tw 𝒮 π D (k + 2) (e + c) := by
  filter_upwards [𝒮.tensor_satake A X, hX, hA, hE, nz 𝒮 π] with v h1 h2 h3 h4 h5 α β hv
  have hg := h5 α β hv
  have h6 := h1
  rw [hten, h3 α β hv, h2 α β hv] at h6
  have h7 : ({D, E} : Multiset 𝒮.C).bind (𝒮.sa · v) = 𝒮.sa D v + 𝒮.sa E v := by
    simp [Multiset.insert_eq_cons]
  rw [h7, h4 α β hv] at h6
  rw [zpow_add₀ hg]
  exact cg_step h6 (by rw [zpow_add₀ hg, zpow_add₀ hg, zpow_one])

theorem chain {π : 𝒮.C} (σ : ℕ → 𝒮.C × Bool) (h0 : σ 0 = (𝒮.one, false)) (h1 : σ 1 = (π, true))
    (hs : ∀ k, bipartiteTensor 𝒮 π (σ (k + 1)) = {σ (k + 2), σ k}) (k : ℕ) :
    ((σ k).2 = decide (k % 2 = 1) ∧ Tw 𝒮 π (σ k).1 k (-((k / 2 : ℕ) : ℤ))) ∧
    ((σ (k + 1)).2 = decide ((k + 1) % 2 = 1) ∧
      Tw 𝒮 π (σ (k + 1)).1 (k + 1) (-(((k + 1) / 2 : ℕ) : ℤ))) := by
  induction k with
  | zero =>
    refine ⟨⟨by simp [h0], ?_⟩, ⟨by simp [h1], ?_⟩⟩
    · rw [h0]
      filter_upwards [𝒮.one_sa] with v h α β _
      simp [h, sym]
    · rw [h1]
      filter_upwards with v α β hv
      simp [sym, hv, Multiset.range_succ, Multiset.insert_eq_cons]
      exact Multiset.pair_comm _ _
  | succ k ih =>
    obtain ⟨⟨p0, t0⟩, p1, t1⟩ := ih
    refine ⟨⟨p1, t1⟩, ?_⟩
    show (σ (k + 2)).2 = decide ((k + 2) % 2 = 1) ∧
      Tw 𝒮 π (σ (k + 2)).1 (k + 2) (-(((k + 2) / 2 : ℕ) : ℤ))
    have hk := hs k
    rcases hA : σ (k + 1) with ⟨A, b⟩
    rw [hA] at hk p1 t1
    dsimp only at p1 t1
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · have hb : b = true := by rw [p1]; exact decide_eq_true (by omega)
      subst hb
      rw [ten2_true_eq_map_ten_dual] at hk
      obtain ⟨a, _, c⟩ := map_pair _ _ _ _ hk
      refine ⟨by rw [a]; exact (decide_eq_false (by omega)).symm, ?_⟩
      have e1 : -(((k + 2) / 2 : ℕ) : ℤ) = -(((k + 1) / 2 : ℕ) : ℤ) + (-1) := by omega
      have e2 : -((k / 2 : ℕ) : ℤ) = -(((k + 1) / 2 : ℕ) : ℤ) + (-1) + 1 := by omega
      rw [e1]
      rw [e2] at t0
      exact tw_step 𝒮 π A _ _ _ k _ _ c (dual_tw 𝒮 π) t1 t0
    · have hb : b = false := by rw [p1]; exact decide_eq_false (by omega)
      subst hb
      rw [ten2_false_eq_map_ten] at hk
      obtain ⟨a, _, c⟩ := map_pair _ _ _ _ hk
      refine ⟨by rw [a]; exact (decide_eq_true (by omega)).symm, ?_⟩
      have e1 : -(((k + 2) / 2 : ℕ) : ℤ) = -(((k + 1) / 2 : ℕ) : ℤ) + 0 := by omega
      have e2 : -((k / 2 : ℕ) : ℤ) = -(((k + 1) / 2 : ℕ) : ℤ) + 0 + 1 := by omega
      rw [e1]
      rw [e2] at t0
      refine tw_step 𝒮 π A _ _ _ k _ _ c ?_ t1 t0
      filter_upwards with v α β h
      rw [h]
      simp

theorem twist (hB : Basic) {π χ A : 𝒮.C} {k : ℕ} {m e : ℤ} (hχ : 𝒮.rk χ = 1)
    (hs : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → 𝒮.sa χ v = {(α * β) ^ e})
    (hr : 𝒮.rk A = k + 1) (hA : Tw 𝒮 π A k m) : ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k (m + e) := by
  obtain ⟨_, tw, rks, _⟩ := hB F 𝒮
  obtain ⟨B, hB'⟩ := tw A χ hχ
  refine ⟨B, ?_, ?_⟩
  · have := rks A χ
    rw [hB', hχ, hr] at this
    simpa using this
  · filter_upwards [𝒮.tensor_satake A χ, hs, hA, nz 𝒮 π] with v h1 h2 h3 h4 α β hv
    rw [hB', h2 α β hv, h3 α β hv, tn_singleton_eq_map_mul] at h1
    have h5 : 𝒮.sa B v = ((sym α β k).map ((α * β) ^ m * ·)).map (· * (α * β) ^ e) := by
      simpa using h1
    rw [h5, Multiset.map_map]
    refine Multiset.map_congr rfl (fun a _ => ?_)
    simp only [Function.comp, zpow_add₀ (h4 α β hv)]
    ring

theorem all_j (hB : Basic) {π A : 𝒮.C} {k : ℕ} {m : ℤ} (hr : 𝒮.rk A = k + 1)
    (hA : Tw 𝒮 π A k m) (j : ℤ) : ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k j := by
  obtain ⟨_, _, _, _, hd, _⟩ := hB F 𝒮
  have s1 : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → 𝒮.sa (𝒮.det π) v = {(α * β) ^ (1 : ℤ)} := by
    filter_upwards [𝒮.det_sa π] with v h α β hv
    rw [h, hv]
    simp [Multiset.insert_eq_cons]
  have s2 : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
      𝒮.sa (𝒮.dual (𝒮.det π)) v = {(α * β) ^ (-1 : ℤ)} := by
    filter_upwards [𝒮.dual_sa (𝒮.det π), s1] with v h1 h2 α β hv
    rw [h1, h2 α β hv]
    simp
  have r1 := (hd π).2.1
  have r2 : 𝒮.rk (𝒮.dual (𝒮.det π)) = 1 := by rw [(hd _).1, r1]
  have up : ∀ n : ℕ, ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k (m + n) := by
    intro n
    induction n with
    | zero => exact ⟨A, hr, by simpa using hA⟩
    | succ n ih =>
      obtain ⟨B, b1, b2⟩ := ih
      obtain ⟨D, d1, d2⟩ := twist 𝒮 hB r1 s1 b1 b2
      exact ⟨D, d1, by convert d2 using 1; push_cast; ring⟩
  have dn : ∀ n : ℕ, ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k (m - n) := by
    intro n
    induction n with
    | zero => exact ⟨A, hr, by simpa using hA⟩
    | succ n ih =>
      obtain ⟨B, b1, b2⟩ := ih
      obtain ⟨D, d1, d2⟩ := twist 𝒮 hB r2 s2 b1 b2
      exact ⟨D, d1, by convert d2 using 1; push_cast; ring⟩
  obtain ⟨n, hn | hn⟩ := (j - m).eq_nat_or_neg
  · have : j = m + n := by omega
    rw [this]
    exact up n
  · have : j = m - n := by omega
    rw [this]
    exact dn n

end GLTwoTrichotomy
end CyclicBaseChange
end
end
section
open Filter Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GLTwoTrichotomy

theorem orbit (W : Finset ℂ) (R : ℕ) (u : ℂ) (hu : u ≠ 0) (h1 : (1 : ℂ) ∈ W)
    (hs : ∀ z ∈ W, z * u ∈ W) (hc : W.card ≤ R) : ∃ n, 0 < n ∧ n ≤ R ∧ u ^ n = 1 := by
  have hp : ∀ n : ℕ, u ^ n ∈ W := fun n => by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hs _ ih
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (R + 1)) (t := W) (by simp; omega) (f := fun n => u ^ n) (fun n _ => hp n)
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have key : ∀ a b : ℕ, a < b → b < R + 1 → u ^ a = u ^ b → ∃ n, 0 < n ∧ n ≤ R ∧ u ^ n = 1 := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    have h2 : u ^ b = u ^ a * u ^ (b - a) := by rw [← pow_add]; congr 1; omega
    exact mul_left_cancel₀ (pow_ne_zero a hu) (by rw [← h2, mul_one]; exact h.symm)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj' he
  · exact key j i h hi' he.symm

theorem add_stable (W : Finset ℂ) (hn : W.Nonempty) (d : ℂ) (hs : ∀ z ∈ W, z + d ∈ W) : d = 0 := by
  by_contra hd
  obtain ⟨z, hz⟩ := hn
  have hp : ∀ n : ℕ, z + n * d ∈ W := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      have := hs _ ih
      convert this using 1
      push_cast
      ring
  have hinj : Function.Injective (fun n : ℕ => z + n * d) := fun a b h => by
    have h2 : (a : ℂ) * d = b * d := add_left_cancel h
    exact_mod_cast mul_right_cancel₀ hd h2
  exact (Set.infinite_of_injective_forall_mem (s := (W : Set ℂ)) hinj
    (fun n => Finset.mem_coe.2 (hp n))) W.finite_toSet

variable {F : Type} [Field F] [NumberField F] (𝒮 : Sys F)

theorem fin_sa (π : 𝒮.C) (T : Finset (𝒮.C × Bool)) (ho : (𝒮.one, false) ∈ T)
    (hT : ∀ A ∈ T, ∀ B ∈ bipartiteTensor 𝒮 π A, B ∈ T) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → α ^ N = β ^ N := by
  refine ⟨(∑ A ∈ T, 𝒮.rk A.1).factorial, Nat.factorial_pos _, ?_⟩
  have E1 : ∀ᶠ v in cofinite, ∀ A ∈ T, (𝒮.sa A.1 v).card = 𝒮.rk A.1 :=
    (eventually_all_finset T).2 fun A _ => (𝒮.card A.1).mono fun v h => h.1
  have E2 : ∀ᶠ v in cofinite, ∀ A ∈ T,
      (𝒮.ten A.1 π).bind (𝒮.sa · v) = tn (𝒮.sa A.1 v) (𝒮.sa π v) :=
    (eventually_all_finset T).2 fun A _ => 𝒮.tensor_satake A.1 π
  have E3 : ∀ᶠ v in cofinite, ∀ A ∈ T,
      (𝒮.ten A.1 (𝒮.dual π)).bind (𝒮.sa · v) = tn (𝒮.sa A.1 v) (𝒮.sa (𝒮.dual π) v) :=
    (eventually_all_finset T).2 fun A _ => 𝒮.tensor_satake A.1 _
  filter_upwards [E1, E2, E3, 𝒮.one_sa, 𝒮.dual_sa π, nz 𝒮 π] with v e1 e2 e3 e4 e5 e6 α β hv
  have hg := e6 α β hv
  have hα : α ≠ 0 := left_ne_zero_of_mul hg
  have hβ : β ≠ 0 := right_ne_zero_of_mul hg
  obtain ⟨W, hW⟩ : ∃ W : Finset ℂ, W = (T.filter fun A => A.2 = false).biUnion
    fun A => (𝒮.sa A.1 v).toFinset := ⟨_, rfl⟩
  have memW : ∀ z, z ∈ W ↔ ∃ A, (A, false) ∈ T ∧ z ∈ 𝒮.sa A v := by
    intro z
    simp only [hW, Finset.mem_biUnion, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨⟨A, b⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2
      subst h2
      exact ⟨A, h1, h3⟩
    · rintro ⟨A, h1, h2⟩
      exact ⟨(A, false), ⟨h1, rfl⟩, h2⟩
  have h1 : (1 : ℂ) ∈ W := (memW 1).2 ⟨_, ho, by rw [e4]; simp⟩
  have hs : ∀ z ∈ W, z * (α * β⁻¹) ∈ W := by
    intro z hz
    obtain ⟨A, hA, hzA⟩ := (memW z).1 hz
    have m1 : z * α ∈ (𝒮.ten A π).bind (𝒮.sa · v) := by
      have := e2 (A, false) hA
      dsimp only at this
      rw [this]
      exact mul_mem_tensor_multiset hzA (by rw [hv]; simp)
    obtain ⟨B, hB, hzB⟩ := Multiset.mem_bind.1 m1
    have hBT : (B, true) ∈ T := hT _ hA _ (by rw [ten2_false_eq_map_ten]; exact Multiset.mem_map.2 ⟨B, hB, rfl⟩)
    have m2 : z * α * β⁻¹ ∈ (𝒮.ten B (𝒮.dual π)).bind (𝒮.sa · v) := by
      have := e3 (B, true) hBT
      dsimp only at this
      rw [this]
      exact mul_mem_tensor_multiset hzB (by rw [e5, hv]; simp)
    obtain ⟨D, hD, hzD⟩ := Multiset.mem_bind.1 m2
    have hDT : (D, false) ∈ T := hT _ hBT _ (by rw [ten2_true_eq_map_ten_dual]; exact Multiset.mem_map.2 ⟨D, hD, rfl⟩)
    exact (memW _).2 ⟨D, hDT, by rw [← mul_assoc]; exact hzD⟩
  have hc : W.card ≤ ∑ A ∈ T, 𝒮.rk A.1 := by
    rw [hW]
    calc _ ≤ ∑ A ∈ T.filter (fun A => A.2 = false), (𝒮.sa A.1 v).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ A ∈ T.filter (fun A => A.2 = false), 𝒮.rk A.1 := Finset.sum_le_sum fun A hA =>
          (Multiset.toFinset_card_le _).trans (e1 A (Finset.mem_of_mem_filter A hA)).le
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  obtain ⟨n, n0, nR, hn⟩ := orbit W _ (α * β⁻¹) (mul_ne_zero hα (inv_ne_zero hβ)) h1 hs hc
  obtain ⟨m, hm⟩ := Nat.dvd_factorial n0 nR
  have h2 : (α * β⁻¹) ^ (∑ A ∈ T, 𝒮.rk A.1).factorial = 1 := by rw [hm, pow_mul, hn, one_pow]
  rw [mul_pow, inv_pow] at h2
  exact (mul_inv_eq_one₀ (pow_ne_zero _ hβ)).1 h2

theorem fin_inf (hB : Basic) (π : 𝒮.C) (h2 : 𝒮.rk π = 2) (T : Finset (𝒮.C × Bool))
    (ho : (𝒮.one, false) ∈ T) (hT : ∀ A ∈ T, ∀ B ∈ bipartiteTensor 𝒮 π A, B ∈ T) (τ : F →+* ℂ) (s t : ℂ)
    (h : 𝒮.inf π τ = {s, t}) : s = t := by
  obtain ⟨_, _, _, r1, hd, _⟩ := hB F 𝒮
  obtain ⟨W, hW⟩ : ∃ W : Finset ℂ, W = (T.filter fun A => A.2 = false).biUnion
    fun A => (𝒮.inf A.1 τ).toFinset := ⟨_, rfl⟩
  have memW : ∀ z, z ∈ W ↔ ∃ A, (A, false) ∈ T ∧ z ∈ 𝒮.inf A τ := by
    intro z
    simp only [hW, Finset.mem_biUnion, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨⟨A, b⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2
      subst h2
      exact ⟨A, h1, h3⟩
    · rintro ⟨A, h1, h2⟩
      exact ⟨(A, false), ⟨h1, rfl⟩, h2⟩
  have hne : W.Nonempty := by
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1
      (show 0 < Multiset.card (𝒮.inf 𝒮.one τ) by rw [𝒮.cardInfEqRank, r1]; omega)
    exact ⟨z, (memW z).2 ⟨_, ho, hz⟩⟩
  obtain ⟨s', hs'⟩ := Multiset.card_pos_iff_exists_mem.1
    (show 0 < Multiset.card (𝒮.inf (𝒮.dual π) τ) by rw [𝒮.cardInfEqRank, (hd π).1, h2]; omega)
  have stab : ∀ x ∈ 𝒮.inf π τ, x + s' = 0 := fun x hx => add_stable W hne _ fun z hz => by
    obtain ⟨A, hA, hzA⟩ := (memW z).1 hz
    have m1 : z + x ∈ (𝒮.ten A π).bind (𝒮.inf · τ) := by
      rw [𝒮.tensorProductInf]
      exact Multiset.mem_bind.2 ⟨z, hzA, Multiset.mem_map.2 ⟨x, hx, rfl⟩⟩
    obtain ⟨B, hB', hzB⟩ := Multiset.mem_bind.1 m1
    have hBT : (B, true) ∈ T := hT _ hA _ (by rw [ten2_false_eq_map_ten]; exact Multiset.mem_map.2 ⟨B, hB', rfl⟩)
    have m2 : z + x + s' ∈ (𝒮.ten B (𝒮.dual π)).bind (𝒮.inf · τ) := by
      rw [𝒮.tensorProductInf]
      exact Multiset.mem_bind.2 ⟨_, hzB, Multiset.mem_map.2 ⟨s', hs', rfl⟩⟩
    obtain ⟨D, hD, hzD⟩ := Multiset.mem_bind.1 m2
    have hDT : (D, false) ∈ T := hT _ hBT _ (by rw [ten2_true_eq_map_ten_dual]; exact Multiset.mem_map.2 ⟨D, hD, rfl⟩)
    exact (memW _).2 ⟨D, hDT, by rw [← add_assoc]; exact hzD⟩
  have a := stab s (by rw [h]; simp)
  have b := stab t (by rw [h]; simp)
  exact add_right_cancel (a.trans b.symm)

end GLTwoTrichotomy
end CyclicBaseChange
end
end
section
open Filter Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GLTwoTrichotomy
variable {F : Type} [Field F] [NumberField F] (𝒮 : Sys F)

theorem count_ten2_comm (adj : ∀ A B D, (𝒮.ten A B).count D = (𝒮.ten D (𝒮.dual B)).count A) (π : 𝒮.C)
    (A B : 𝒮.C × Bool) : (bipartiteTensor 𝒮 π A).count B = (bipartiteTensor 𝒮 π B).count A := by
  have inj : ∀ b : Bool, Function.Injective (fun x : 𝒮.C => (x, b)) :=
    fun b x y h => (Prod.mk.inj h).1
  have c1 : ∀ (b : Bool) (M : Multiset 𝒮.C) (x : 𝒮.C), (M.map (·, b)).count (x, b) = M.count x :=
    fun b M x => Multiset.count_map_eq_count' _ _ (inj b) x
  have c2 : ∀ (b : Bool) (M : Multiset 𝒮.C) (x : 𝒮.C), (M.map (·, b)).count (x, !b) = 0 :=
    fun b M x => Multiset.count_eq_zero_of_notMem (by simp)
  obtain ⟨A, a⟩ := A
  obtain ⟨B, b⟩ := B
  cases a <;> cases b
  · exact (c2 true _ _).trans (c2 true _ _).symm
  · exact (c1 true _ _).trans ((adj A π B).trans (c1 false _ _).symm)
  · exact (c1 false _ _).trans ((adj B π A).symm.trans (c1 true _ _).symm)
  · exact (c2 false _ _).trans (c2 false _ _).symm

theorem sum_rank_ten2_eq_two_mul (rks : ∀ A B, ((𝒮.ten A B).map 𝒮.rk).sum = 𝒮.rk A * 𝒮.rk B) {π : 𝒮.C}
    (h2 : 𝒮.rk π = 2) (hd : 𝒮.rk (𝒮.dual π) = 𝒮.rk π) (A : 𝒮.C × Bool) :
    ((bipartiteTensor 𝒮 π A).map fun A => 𝒮.rk A.1).sum = 2 * 𝒮.rk A.1 := by
  obtain ⟨A, a⟩ := A
  cases a
  · have := rks A π
    rw [h2] at this
    simp only [ten2_false_eq_map_ten, Multiset.map_map, Function.comp_def]
    rw [mul_comm]
    exact this
  · have := rks A (𝒮.dual π)
    rw [hd, h2] at this
    simp only [ten2_true_eq_map_ten_dual, Multiset.map_map, Function.comp_def]
    rw [mul_comm]
    exact this

end GLTwoTrichotomy
open GLTwoTrichotomy

theorem systemTrichotomyOfFusionGraph_holds : SystemTrichotomyOfFusionGraph := by
  intro hF hB F _ _ 𝒮 π h2
  obtain ⟨smo, tw, rks, r1, hd, adj, _⟩ := hB F 𝒮
  have hone : bipartiteTensor 𝒮 π (𝒮.one, false) = {(π, true)} := by
    rw [ten2_false_eq_map_ten, (hd π).2.2]
    simp
  rcases hF (𝒮.C × Bool) (bipartiteTensor 𝒮 π) (fun A => 𝒮.rk A.1) (𝒮.one, false) (π, true)
    (fun A => 𝒮.pos _) (fun A B => by convert count_ten2_comm 𝒮 adj π A B) (sum_rank_ten2_eq_two_mul 𝒮 rks h2 (hd π).1) r1 hone with
    ⟨σ, h0, h1, hs, hr⟩ | ⟨⟨η, b⟩, hne, hη, hr⟩ | ⟨T, ho, hT⟩
  · right; right
    intro k j
    have c := chain 𝒮 σ h0 h1 hs k
    exact all_j 𝒮 hB (hr k) c.1.2 j
  · left
    cases b
    · have inj : Function.Injective (fun x : 𝒮.C => (x, true)) := fun x y h => (Prod.mk.inj h).1
      have hη' : 𝒮.ten η π = {π} := by
        apply Multiset.map_injective inj
        rw [Multiset.map_singleton]
        exact hη
      refine ⟨η, hr, fun h => hne (by rw [h]), ?_⟩
      have hc : 𝒮.ten π η = 𝒮.ten η π := smo _ _ (by
        filter_upwards [𝒮.tensor_satake π η, 𝒮.tensor_satake η π] with v a b
        rw [a, b, tensor_comm_complex_multiset])
      rw [hc, hη']
    · exfalso
      have hm : (π, true) ∈ bipartiteTensor 𝒮 π (η, true) := by rw [hη]; simp
      rw [ten2_true_eq_map_ten_dual] at hm
      obtain ⟨x, _, hx⟩ := Multiset.mem_map.1 hm
      simp at hx
  · right; left
    exact ⟨fin_sa 𝒮 π T ho hT, fun τ s t h => fin_inf 𝒮 hB π h2 T ho hT τ s t h⟩

end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SatoTateFromSymPowers
open Polynomial.Chebyshev

variable {ι : Type}

theorem mean_congr {T : ℕ → Finset ι} (hT : Tendsto (fun X => (T X).card) atTop atTop) {u u' : ι → ℂ} {c : ℂ}
    (h : ∀ᶠ v in cofinite, u v = u' v) (hm : Mean T u c) : Mean T u' c := by
  have hfin : {v | ¬ u v = u' v}.Finite := eventually_cofinite.1 h
  set B : Finset ι := hfin.toFinset with hB
  set K : ℝ := ∑ v ∈ B, ‖u' v - u v‖ with hK
  have hbd : ∀ X, ‖∑ v ∈ T X, (u' v - u v)‖ ≤ K := by
    intro X
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ T X, ‖u' v - u v‖ ≤ ∑ v ∈ T X ∪ B, ‖u' v - u v‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => norm_nonneg _)
      _ = K := by
          refine (Finset.sum_subset Finset.subset_union_right ?_).symm
          intro v _ hv
          have : u v = u' v := by
            by_contra hne
            exact hv (by simpa [hB] using hne)
          simp [this]
  have hc : Tendsto (fun X => ((T X).card : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hT
  have h0 : Tendsto (fun X => (∑ v ∈ T X, (u' v - u v)) / ((T X).card : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun X => K / ((T X).card : ℝ)) (fun X => ?_)
      (tendsto_const_nhds.div_atTop hc)
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hbd X) (Nat.cast_nonneg _)
  have := (Tendsto.add hm h0)
  rw [add_zero] at this
  refine this.congr fun X => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  simp

theorem mean_one {T : ℕ → Finset ι} (hT : Tendsto (fun X => (T X).card) atTop atTop) :
    Mean T (fun _ => (1 : ℂ)) 1 := by
  have : ∀ᶠ X in atTop, 1 ≤ (T X).card := hT.eventually_ge_atTop 1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with X hX
  have : ((T X).card : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : (T X).card ≠ 0)
  simp [this]

theorem mean_lin {T : ℕ → Finset ι} {κ : Type} (s : Finset κ) (a : ℂ) (b : κ → ℂ) (g : κ → ι → ℂ) (c : κ → ℂ)
    (h : ∀ j ∈ s, Mean T (g j) (c j)) :
    Mean T (fun v => a * ∑ j ∈ s, b j * g j v) (a * ∑ j ∈ s, b j * c j) := by
  have h1 := (tendsto_finsetSum s fun j hj => (h j hj).const_mul (b j)).const_mul a
  refine h1.congr fun X => ?_
  have e : ∑ v ∈ T X, ∑ j ∈ s, b j * g j v = ∑ j ∈ s, b j * ∑ v ∈ T X, g j v := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [← Finset.mul_sum, e, mul_div_assoc, Finset.sum_div]
  simp_rw [mul_div_assoc]

theorem ratio_mean {T : ℕ → Finset ι} (P : ι → Prop) [DecidablePred P] (X : ℕ) :
    (∑ v ∈ T X, if P v then (1 : ℂ) else 0) / ((T X).card : ℂ) =
      (((((T X).filter P).card : ℝ) / ((T X).card : ℝ) : ℝ) : ℂ) := by
  simp [Finset.sum_boole]

theorem ratio_congr {T : ℕ → Finset ι} (hT : Tendsto (fun X => (T X).card) atTop atTop) {P P' : ι → Prop}
    [DecidablePred P] [DecidablePred P'] {d : ℝ} (h : ∀ᶠ v in cofinite, P v ↔ P' v)
    (hP : Tendsto (fun X => (((T X).filter P).card : ℝ) / (T X).card) atTop (𝓝 d)) :
    Tendsto (fun X => (((T X).filter P').card : ℝ) / (T X).card) atTop (𝓝 d) := by
  have h1 : Mean T (fun v => if P v then (1 : ℂ) else 0) (d : ℂ) := by
    have := (Complex.continuous_ofReal.tendsto d).comp hP
    refine this.congr fun X => ?_
    exact (ratio_mean P X).symm
  have h2 : Mean T (fun v => if P' v then (1 : ℂ) else 0) (d : ℂ) := by
    refine mean_congr hT ?_ h1
    filter_upwards [h] with v hv
    simp [hv]
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  simp only [Complex.ofReal_re] at h3
  refine h3.congr fun X => ?_
  simp only [Function.comp]
  have := ratio_mean (T := T) P' X
  rw [this, Complex.ofReal_re]

theorem sym_sum (α β : ℂ) (k : ℕ) : (sym α β k).sum = ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * β ^ j := rfl

theorem sym_zero (α β : ℂ) : sym α β 0 = {1} := by
  simp [sym, Multiset.range_succ]

theorem h_left (α β : ℂ) (k : ℕ) : (sym α β (k + 1)).sum = α * (sym α β k).sum + β ^ (k + 1) := by
  rw [sym_sum, sym_sum, Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have : k + 1 - j = (k - j) + 1 := by
    have := Finset.mem_range.1 hj
    omega
  rw [this, pow_succ']
  ring

theorem h_right (α β : ℂ) (k : ℕ) : (sym α β (k + 1)).sum = β * (sym α β k).sum + α ^ (k + 1) := by
  rw [sym_sum, sym_sum, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_add_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

theorem h_rec (α β : ℂ) (k : ℕ) : (sym α β (k + 2)).sum =
    (α + β) * (sym α β (k + 1)).sum - α * β * (sym α β k).sum := by
  have h1 := h_left α β (k + 1)
  have h2 := h_left α β k
  have h3 := h_right α β k
  have : β ^ (k + 1 + 1) = β * β ^ (k + 1) := pow_succ' _ _
  rw [h1, this]
  linear_combination (-β) * h2

theorem sym_eq_S {α β e : ℂ} {t : ℝ} (h1 : α + β = e * t) (h2 : α * β = e ^ 2) (k : ℕ) :
    (sym α β k).sum = e ^ k * (((S ℝ (k : ℤ)).eval t : ℝ) : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sym_sum]
  | one => simp [sym_sum, Finset.sum_range_succ, h1]
  | more n ih1 ih2 =>
    have e1 : (S ℝ ((n + 2 : ℕ) : ℤ)).eval t = t * (S ℝ ((n + 1 : ℕ) : ℤ)).eval t - (S ℝ (n : ℤ)).eval t := by
      have := S_add_two ℝ (n : ℤ)
      push_cast
      rw [this]
      simp
    rw [h_rec, ih1, ih2, e1, h1, h2]
    push_cast
    ring

theorem S_even (n : ℕ) (x : ℝ) : (S ℝ (n : ℤ)).eval (-x) = (-1) ^ n * (S ℝ (n : ℤ)).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih1 ih2 =>
    have e1 : ∀ y : ℝ, (S ℝ ((n + 2 : ℕ) : ℤ)).eval y = y * (S ℝ ((n + 1 : ℕ) : ℤ)).eval y - (S ℝ (n : ℤ)).eval y := by
      intro y
      have := S_add_two ℝ (n : ℤ)
      push_cast
      rw [this]
      simp
    rw [e1, e1, ih1, ih2]
    ring

theorem unit_key {α β e : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (he : α * β = e ^ 2) :
    ‖e‖ = 1 ∧ ∃ t : ℝ, t ∈ Icc (-2 : ℝ) 2 ∧ α + β = e * t := by
  have hn : ‖e‖ = 1 := by
    have : ‖e‖ ^ 2 = 1 := by
      rw [← norm_pow, ← he, norm_mul, hα, hβ]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 this
  have ne : e ≠ 0 := by
    intro h
    simp [h] at hn
  have na : α ≠ 0 := by
    intro h
    simp [h] at hα
  have nb : β ≠ 0 := by
    intro h
    simp [h] at hβ
  refine ⟨hn, ?_⟩
  have hc : (starRingEnd ℂ) ((α + β) / e) = (α + β) / e := by
    rw [map_div₀, map_add, ← Complex.inv_eq_conj hα, ← Complex.inv_eq_conj hβ, ← Complex.inv_eq_conj hn]
    field_simp
    linear_combination (-(α + β)) * he
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 hc
  have h1 : α + β = e * t := by
    rw [← ht]
    field_simp
  refine ⟨t, ?_, h1⟩
  have h2 : |t| ≤ 2 := by
    have : ‖α + β‖ = |t| := by
      rw [h1, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← this]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 := by rw [hα, hβ]; norm_num
  exact abs_le.1 h2

theorem abs_key {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (k : ℕ) :
    (((S ℝ ((2 * k : ℕ) : ℤ)).eval ‖α + β‖ : ℝ) : ℂ) =
      ((sym α β (2 * k)).map (((α * β) ^ (-(k : ℤ))) * ·)).sum := by
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (α * β) two_pos
  obtain ⟨hn, t, _, ht⟩ := unit_key hα hβ he.symm
  have ne : e ≠ 0 := by
    intro h
    simp [h] at hn
  have h1 : ‖α + β‖ = |t| := by
    rw [ht, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (S ℝ ((2 * k : ℕ) : ℤ)).eval |t| = (S ℝ ((2 * k : ℕ) : ℤ)).eval t := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, S_even]
      simp
  rw [h1, h2, Multiset.sum_map_mul_left, Multiset.map_id', sym_eq_S ht he.symm, ← he, zpow_neg, zpow_natCast, pow_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ ne))]

theorem full_key {α β e : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) {r : ℕ} (hr : 0 < r) (hw : (α * β) ^ r = 1)
    (he : (e ^ 2) ^ r = 1) (k : ℕ) :
    (r : ℂ)⁻¹ * ∑ j ∈ Finset.range r, e ^ (-(k : ℤ) - 2 * (j : ℤ)) *
        ((sym α β k).map (((α * β) ^ (j : ℤ)) * ·)).sum =
      if α * β = e ^ 2 then (((S ℝ (k : ℤ)).eval (((α + β) / e).re) : ℝ) : ℂ) else 0 := by
  have ne : e ≠ 0 := by
    intro h
    rw [h] at he
    simp [hr.ne'] at he
  have ne2 : e ^ 2 ≠ 0 := pow_ne_zero _ ne
  have term : ∀ j : ℕ, e ^ (-(k : ℤ) - 2 * (j : ℤ)) * ((sym α β k).map (((α * β) ^ (j : ℤ)) * ·)).sum =
      (e ^ (-(k : ℤ)) * (sym α β k).sum) * (α * β / e ^ 2) ^ j := by
    intro j
    have e1 : e ^ (-(k : ℤ) - 2 * (j : ℤ)) = e ^ (-(k : ℤ)) * ((e ^ 2) ^ j)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ ne, zpow_neg e (2 * (j : ℤ)), zpow_mul, zpow_ofNat, zpow_natCast]
    rw [Multiset.sum_map_mul_left, Multiset.map_id', e1, zpow_natCast, div_pow]
    field_simp
  simp_rw [term]
  rw [← Finset.mul_sum]
  split_ifs with hP
  · rw [hP, div_self ne2]
    obtain ⟨_, t, _, ht⟩ := unit_key hα hβ hP
    have hx : ((α + β) / e).re = t := by
      rw [ht, mul_div_cancel_left₀ _ ne, Complex.ofReal_re]
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [sym_eq_S ht hP, hx, zpow_neg, zpow_natCast]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have hz : α * β / e ^ 2 ≠ 1 := by
      intro h
      exact hP ((div_eq_one_iff_eq ne2).1 h)
    have hz1 : (α * β / e ^ 2) ^ r = 1 := by
      rw [div_pow, hw, he, div_one]
    rw [geom_sum_eq hz, hz1]
    simp

end SatoTateFromSymPowers
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SatoTateFromSymPowers
open RamanujanSelberg Polynomial.Chebyshev

variable {F : Type} [Field F] [NumberField F]

theorem pair_ae (𝒮 : Sys F) {π : 𝒮.C} (h2 : 𝒮.rk π = 2) :
    ∀ᶠ v in cofinite, ∃ α β, 𝒮.sa π v = {α, β} ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 := by
  filter_upwards [𝒮.card π] with v hv
  obtain ⟨α, β, h⟩ := Multiset.card_eq_two.1 (hv.1.trans h2)
  refine ⟨α, β, h, hv.2 _ ?_, hv.2 _ ?_⟩ <;> simp [h]

theorem bdc (𝒮 : Sys F) (A : 𝒮.C) : BdC (𝒮.sa A) := by
  refine ⟨𝒮.rk A, ?_⟩
  filter_upwards [𝒮.card A] with v hv
  exact ⟨hv.1.le, fun a ha => (hv.2 a ha).le⟩

theorem mean_zero (hP : TraceMeanPrimeNumberTheorem) (𝒮 : Sys F) (A : 𝒮.C)
    (hn : 2 ≤ 𝒮.rk A ∨ (A ≠ 𝒮.one ∧ ∃ r : ℕ, 0 < r ∧ ∀ᶠ v in cofinite, ∀ z ∈ 𝒮.sa A v, z ^ r = 1)) :
    Mean (PlacesOfNormLe F) (fun v => (𝒮.sa A v).sum) 0 := by
  have := (hP F).2.2 (𝒮.sa A) 0 (bdc 𝒮 A) (𝒮.nice A hn)
  simpa using this

theorem symCusp (𝒮 : Sys F) (f : Form F) {π : 𝒮.C} (h2 : 𝒮.rk π = 2)
    (hsat : ∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v))
    (hsym : ∀ (k : ℕ) (j : ℤ), ∃ σ, 𝒮.rk σ = k + 1 ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
      𝒮.sa σ v = (sym α β k).map ((α * β) ^ j * ·)) : SymCusp f := by
  intro k
  obtain ⟨σ, hr, hσ⟩ := hsym k 0
  obtain ⟨g, hg, hgs, _⟩ := 𝒮.up σ
  refine ⟨g, hg.trans hr, ?_⟩
  filter_upwards [pair_ae 𝒮 h2, hsat, hgs, hσ] with v ⟨α, β, hv, _, _⟩ h1 h3 h4
  refine ⟨α, β, hv ▸ h1, ?_⟩
  rw [h4 α β hv] at h3
  simpa [sym] using h3

theorem satoTate_abs_of_symmetricPowers (hP : TraceMeanPrimeNumberTheorem) (hPl : PlN) (hD : PlaceCountRealVersusNatural) (hWT : WeylCriterionDensity) (hWE : WeylCriterionEven) (𝒮 : Sys F) (f : Form F) {π : 𝒮.C}
    (h2 : 𝒮.rk π = 2) (hsat : ∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v))
    (hdet : ∀ v a, Sat v f.φ a → 𝒮.sa π v = a)
    (hsym : ∀ (k : ℕ) (j : ℤ), ∃ σ, 𝒮.rk σ = k + 1 ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
      𝒮.sa σ v = (sym α β k).map ((α * β) ^ j * ·)) : SatoTateAbsoluteTraceLaw f := by
  intro x y h0 hxy hy
  have hT := (hP F).2.1
  have hm : ∀ k : ℕ, 1 ≤ k → Mean (PlacesOfNormLe F) (fun v =>
      (((S ℝ ((2 * k : ℕ) : ℤ)).eval ‖(𝒮.sa π v).sum‖ : ℝ) : ℂ)) 0 := by
    intro k hk
    obtain ⟨σ, hr, hσ⟩ := hsym (2 * k) (-(k : ℤ))
    refine mean_congr hT ?_ (mean_zero hP 𝒮 σ (Or.inl (by omega)))
    filter_upwards [pair_ae 𝒮 h2, hσ] with v ⟨α, β, hv, hα, hβ⟩ h3
    rw [h3 α β hv, hv]
    have : ({α, β} : Multiset ℂ).sum = α + β := by simp
    rw [this]
    exact (abs_key hα hβ k).symm
  have hx : ∀ᶠ v in cofinite, ‖(𝒮.sa π v).sum‖ ∈ Icc (0 : ℝ) 2 := by
    filter_upwards [pair_ae 𝒮 h2] with v ⟨α, β, hv, hα, hβ⟩
    refine ⟨norm_nonneg _, ?_⟩
    have : ({α, β} : Multiset ℂ).sum = α + β := by simp
    rw [hv, this]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 := by rw [hα, hβ]; norm_num
  have hW := hWE hWT (Pl F) (PlacesOfNormLe F) (fun v => ‖(𝒮.sa π v).sum‖) hT hx hm x y h0 hxy hy
  refine (hD hPl F).1 _ _ (ratio_congr hT ?_ hW)
  filter_upwards [pair_ae 𝒮 h2, hsat] with v ⟨α, β, hv, hα, hβ⟩ h1
  constructor
  · intro h
    refine ⟨α, β, hv ▸ h1, ?_⟩
    rw [hv] at h
    simpa using h
  · rintro ⟨a, b, h3, h4⟩
    rw [hdet v _ h3]
    simpa using h4

theorem satoTate_full_of_symmetric_powers (hP : TraceMeanPrimeNumberTheorem) (hPl : PlN) (hD : PlaceCountRealVersusNatural) (hWT : WeylCriterionDensity) (𝒮 : Sys F) (f : Form F) {π : 𝒮.C}
    (h2 : 𝒮.rk π = 2) (hsat : ∀ᶠ v in cofinite, Sat v f.φ (𝒮.sa π v))
    (hdet : ∀ v a, Sat v f.φ a → 𝒮.sa π v = a)
    (hsym : ∀ (k : ℕ) (j : ℤ), ∃ σ, 𝒮.rk σ = k + 1 ∧ ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} →
      𝒮.sa σ v = (sym α β k).map ((α * β) ^ j * ·)) : SatoTateAllComponents f := by
  intro r hr e he x y hx hxy hy
  have hT := (hP F).2.1
  have hrp : 0 < r := hr.1
  have ne : e ≠ 0 := by
    intro h
    rw [h] at he
    simp [hrp.ne'] at he
  have hw : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → (α * β) ^ r = 1 := by
    filter_upwards [(hr.2 r).2 dvd_rfl] with v ⟨a, b, hs, hab⟩ α β hv
    have h3 := hdet v _ hs
    rw [hv] at h3
    have : α * β = a * b := by simpa using congrArg Multiset.prod h3
    rw [this, hab]
  choose σ hσr hσ using hsym
  have hterm : ∀ k j : ℕ, j < r → Mean (PlacesOfNormLe F) (fun v => (𝒮.sa (σ k j) v).sum) (if k = 0 ∧ j = 0 then 1 else 0) := by
    intro k j hj
    split_ifs with h0
    · obtain ⟨rfl, rfl⟩ := h0
      refine mean_congr hT ?_ (mean_one hT)
      filter_upwards [pair_ae 𝒮 h2, hσ 0 ((0 : ℕ) : ℤ)] with v ⟨α, β, hv, _, _⟩ h3
      rw [h3 α β hv, sym_zero]
      simp
    · refine mean_zero hP 𝒮 _ ?_
      by_cases hk : k = 0
      · subst hk
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with h | h
          · exact absurd ⟨rfl, h⟩ h0
          · exact h
        have hs : ∀ᶠ v in cofinite, ∀ α β, 𝒮.sa π v = {α, β} → 𝒮.sa (σ 0 j) v = {(α * β) ^ j} := by
          filter_upwards [hσ 0 (j : ℤ)] with v h3 α β hv
          rw [h3 α β hv, sym_zero]
          simp
        refine Or.inr ⟨?_, r, hrp, ?_⟩
        · intro hone
          have : ∀ᶠ v in cofinite, ∃ α β, Sat v f.φ {α, β} ∧ (α * β) ^ j = 1 := by
            filter_upwards [pair_ae 𝒮 h2, hsat, hs, 𝒮.one_sa] with v ⟨α, β, hv, _, _⟩ h3 h4 h5
            refine ⟨α, β, hv ▸ h3, ?_⟩
            have := h4 α β hv
            rw [hone, h5] at this
            simpa using this.symm
          exact absurd (Nat.le_of_dvd hj0 ((hr.2 j).1 this)) (by omega)
        · filter_upwards [pair_ae 𝒮 h2, hs, hw] with v ⟨α, β, hv, _, _⟩ h4 h5 z hz
          rw [h4 α β hv] at hz
          rw [Multiset.mem_singleton.1 hz, pow_right_comm, h5 α β hv, one_pow]
      · left
        rw [hσr]
        omega
  have hm : ∀ k : ℕ, Mean (PlacesOfNormLe F) (fun v => if (𝒮.sa π v).prod = e ^ 2 then
      (((S ℝ (k : ℤ)).eval (((𝒮.sa π v).sum / e).re) : ℝ) : ℂ) else 0)
      (if k = 0 then (((r : ℝ)⁻¹ : ℝ) : ℂ) else 0) := by
    intro k
    have h1 := mean_lin (T := PlacesOfNormLe F) (Finset.range r) (r : ℂ)⁻¹ (fun j : ℕ => e ^ (-(k : ℤ) - 2 * (j : ℤ)))
      (fun j v => (𝒮.sa (σ k j) v).sum) (fun j => if k = 0 ∧ j = 0 then 1 else 0)
      (fun j hj => hterm k j (Finset.mem_range.1 hj))
    have hc : (r : ℂ)⁻¹ * ∑ j ∈ Finset.range r, e ^ (-(k : ℤ) - 2 * (j : ℤ)) * (if k = 0 ∧ j = 0 then (1 : ℂ) else 0) =
        if k = 0 then (((r : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      by_cases hk : k = 0
      · subst hk
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj
          simp [hj]
        · intro h
          exact absurd (Finset.mem_range.2 hrp) h
      · simp [hk]
    rw [hc] at h1
    refine mean_congr hT ?_ h1
    have hall : ∀ᶠ v in cofinite, ∀ j ∈ Finset.range r, ∀ α β, 𝒮.sa π v = {α, β} →
        𝒮.sa (σ k j) v = (sym α β k).map ((α * β) ^ (j : ℤ) * ·) :=
      (Filter.eventually_all_finset _).2 fun j _ => hσ k j
    filter_upwards [pair_ae 𝒮 h2, hw, hall] with v ⟨α, β, hv, hα, hβ⟩ h3 h4
    have e1 := full_key hα hβ hrp (h3 α β hv) he k
    have e2 : ∑ j ∈ Finset.range r, e ^ (-(k : ℤ) - 2 * (j : ℤ)) * (𝒮.sa (σ k j) v).sum =
        ∑ j ∈ Finset.range r, e ^ (-(k : ℤ) - 2 * (j : ℤ)) *
          ((sym α β k).map (((α * β) ^ (j : ℤ)) * ·)).sum :=
      Finset.sum_congr rfl fun j hj => by rw [h4 j hj α β hv]
    rw [e2, e1, hv]
    have p1 : ({α, β} : Multiset ℂ).prod = α * β := by simp
    have p2 : ({α, β} : Multiset ℂ).sum = α + β := by simp
    rw [p1, p2]
  have hxP : ∀ᶠ v in cofinite, (𝒮.sa π v).prod = e ^ 2 → ((𝒮.sa π v).sum / e).re ∈ Icc (-2 : ℝ) 2 := by
    filter_upwards [pair_ae 𝒮 h2] with v ⟨α, β, hv, hα, hβ⟩ hp
    have p1 : ({α, β} : Multiset ℂ).prod = α * β := by simp
    have p2 : ({α, β} : Multiset ℂ).sum = α + β := by simp
    rw [hv, p1] at hp
    obtain ⟨_, t, ht, h4⟩ := unit_key hα hβ hp
    rw [hv, p2, h4, mul_div_cancel_left₀ _ ne, Complex.ofReal_re]
    exact ht
  have hW := hWT (Pl F) (PlacesOfNormLe F) (fun v => (𝒮.sa π v).prod = e ^ 2) (r : ℝ)⁻¹ (fun v => ((𝒮.sa π v).sum / e).re)
    hT hxP hm x y hx hxy hy
  refine (hD hPl F).1 _ _ (ratio_congr hT ?_ hW)
  filter_upwards [pair_ae 𝒮 h2, hsat] with v ⟨α, β, hv, hα, hβ⟩ h1
  have p1 : ({α, β} : Multiset ℂ).prod = α * β := by simp
  have p2 : ({α, β} : Multiset ℂ).sum = α + β := by simp
  constructor
  · rintro ⟨hp, hi⟩
    rw [hv, p1] at hp
    rw [hv, p2] at hi
    obtain ⟨_, t, _, h4⟩ := unit_key hα hβ hp
    refine ⟨α, β, hv ▸ h1, hp, t, ?_, h4⟩
    rwa [h4, mul_div_cancel_left₀ _ ne, Complex.ofReal_re] at hi
  · rintro ⟨a, b, h3, hab, t, ht, h4⟩
    rw [hdet v _ h3]
    have q1 : ({a, b} : Multiset ℂ).prod = a * b := by simp
    have q2 : ({a, b} : Multiset ℂ).sum = a + b := by simp
    rw [q1, q2, h4, mul_div_cancel_left₀ _ ne, Complex.ofReal_re]
    exact ⟨hab, ht⟩

end SatoTateFromSymPowers
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SymPowerExclusions
open RamanujanSelberg GLTwoTrichotomy

theorem sym_succ' (α β : ℂ) (k : ℕ) :
    sym α β (k + 1) = (sym α β k).map (β * ·) + {α ^ (k + 1)} := by
  induction k with
  | zero =>
    rw [sym_succ, SatoTateFromSymPowers.sym_zero]
    simp only [Multiset.map_singleton, mul_one, zero_add, pow_one]
    exact add_comm _ _
  | succ k ih =>
    have e1 : (sym α β (k + 1)).map (α * ·) =
        (sym α β k).map (α * β * ·) + {α ^ (k + 1 + 1)} := by
      rw [ih, Multiset.map_add, Multiset.map_map, Multiset.map_singleton, pow_succ' α (k + 1)]
      congr 1
      exact Multiset.map_congr rfl (fun a _ => by simp only [Function.comp]; ring)
    have e2 : (sym α β (k + 1)).map (β * ·) =
        (sym α β k).map (α * β * ·) + {β ^ (k + 1 + 1)} := by
      rw [sym_succ α β k, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
        pow_succ' β (k + 1)]
      congr 1
      exact Multiset.map_congr rfl (fun a _ => by simp only [Function.comp]; ring)
    rw [sym_succ α β (k + 1), e1, e2]
    abel

theorem sym_two (α β : ℂ) (k : ℕ) :
    sym α β (k + 2) = (sym α β k).map (α * β * ·) + ({α ^ (k + 2)} + {β ^ (k + 2)}) := by
  have e1 : (sym α β (k + 1)).map (α * ·) =
      (sym α β k).map (α * β * ·) + {α ^ (k + 2)} := by
    rw [sym_succ' α β k, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
      pow_succ' α (k + 1)]
    congr 1
    exact Multiset.map_congr rfl (fun a _ => by simp only [Function.comp]; ring)
  rw [sym_succ α β (k + 1), e1, add_assoc]

theorem sym_swap (α β : ℂ) (k : ℕ) : sym α β k = sym β α k := by
  induction k with
  | zero => rw [SatoTateFromSymPowers.sym_zero, SatoTateFromSymPowers.sym_zero]
  | succ k ih => rw [sym_succ' α β k, ih, sym_succ β α k]

theorem sym_pair {α β a b : ℂ} (h : ({α, β} : Multiset ℂ) = {a, b}) (k : ℕ) :
    sym α β k = sym a b k := by
  have hα : α ∈ ({a, b} : Multiset ℂ) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hα
  rcases hα with rfl | rfl
  · have : ({β} : Multiset ℂ) = {b} := by
      simpa [Multiset.insert_eq_cons] using h
    rw [Multiset.singleton_inj.1 this]
  · rw [Multiset.pair_comm a α] at h
    have : ({β} : Multiset ℂ) = {a} := by
      simpa [Multiset.insert_eq_cons] using h
    rw [Multiset.singleton_inj.1 this, sym_swap]

theorem bounded_key {α β : ℂ} (M : ℕ) (hg : α * β ≠ 0) (hp : α ^ (M + 1) = β ^ (M + 1)) :
    (sym α β (2 * M + 2)).map ((α * β) ^ (-((M : ℤ) + 1)) * ·) =
      (sym α β (2 * M)).map ((α * β) ^ (-(M : ℤ)) * ·) + ({1} + {1}) := by
  have e : (α * β) ^ (-((M : ℤ) + 1)) = ((α * β) ^ (M + 1))⁻¹ := by
    rw [zpow_neg]
    congr 1
  have e' : (α * β) ^ (-(M : ℤ)) = ((α * β) ^ M)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have a1 : α ^ (2 * M + 2) = (α * β) ^ (M + 1) := by
    rw [mul_pow, ← hp, ← pow_add]
    congr 1
    ring
  have a2 : β ^ (2 * M + 2) = (α * β) ^ (M + 1) := by
    rw [mul_pow, hp, ← pow_add]
    congr 1
    ring
  have hu : (α * β) ^ (M + 1) ≠ 0 := pow_ne_zero _ hg
  have hw : (α * β) ^ M ≠ 0 := pow_ne_zero _ hg
  rw [sym_two, Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
    Multiset.map_singleton, a1, a2, e, e', inv_mul_cancel₀ hu]
  congr 1
  refine Multiset.map_congr rfl (fun a _ => ?_)
  simp only [Function.comp]
  have hα : α ≠ 0 := left_ne_zero_of_mul hg
  have hβ : β ≠ 0 := right_ne_zero_of_mul hg
  rw [pow_succ]
  field_simp

theorem adj_key {α β : ℂ} (hg : α * β ≠ 0) :
    tn {α, β} (({α, β} : Multiset ℂ).map (·⁻¹)) =
      {1} + (sym α β 2).map ((α * β) ^ (-1 : ℤ) * ·) := by
  have hα : α ≠ 0 := left_ne_zero_of_mul hg
  have hβ : β ≠ 0 := right_ne_zero_of_mul hg
  have s : ({α, β} : Multiset ℂ).map (·⁻¹) = {α⁻¹, β⁻¹} := by simp [Multiset.insert_eq_cons]
  have t := sym_two α β 0
  rw [SatoTateFromSymPowers.sym_zero] at t
  simp only [zero_add] at t
  have e1 : α * α⁻¹ = 1 := by field_simp
  have e2 : β * β⁻¹ = 1 := by field_simp
  have e3 : (α * β) ^ (-1 : ℤ) * (α * β * 1) = 1 := by rw [zpow_neg_one]; field_simp
  have e4 : (α * β) ^ (-1 : ℤ) * α ^ 2 = α * β⁻¹ := by rw [zpow_neg_one]; field_simp
  have e5 : (α * β) ^ (-1 : ℤ) * β ^ 2 = β * α⁻¹ := by rw [zpow_neg_one]; field_simp
  rw [s, tn_pair_eq_map_add_map, t]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.map_add,
    Multiset.map_singleton, e1, e2, e3, e4, e5]
  abel

variable {F : Type} [Field F] [NumberField F] (𝒮 : Sys F)

theorem tw_all (hB : Basic) {f : Form F} (hf : f.n = 2) (hs : SymCusp f) :
    ∃ π, 𝒮.rk π = 2 ∧ (∀ v a, Sat v f.φ a → 𝒮.sa π v = a) ∧
      ∀ (k : ℕ) (j : ℤ), ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k j := by
  have hU : Unr f := by
    obtain ⟨g, _, hg⟩ := hs 0
    filter_upwards [hg] with v ⟨α, β, h, _⟩
    exact ⟨_, h⟩
  have hTe := 𝒮.tmp f (by omega) hU
  obtain ⟨π, hr, hd, _⟩ := 𝒮.dn f hTe
  have h2 : 𝒮.rk π = 2 := hr.trans hf
  refine ⟨π, h2, hd, fun k j => ?_⟩
  obtain ⟨g, hg, hgs⟩ := hs k
  have hgT : g.IsTemperedAtAlmostAllPlaces := by
    filter_upwards [hgs, 𝒮.card π] with v ⟨α, β, h1, h3⟩ hc
    refine ⟨_, h3, ?_⟩
    have e := hd v _ h1
    have ha : ‖α‖ = 1 := hc.2 α (by rw [e]; simp)
    have hb : ‖β‖ = 1 := hc.2 β (by rw [e]; simp)
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hz
    simp [ha, hb]
  obtain ⟨σ, hσr, hσd, _⟩ := 𝒮.dn g hgT
  have hTw : Tw 𝒮 π σ k 0 := by
    filter_upwards [hgs] with v ⟨α₀, β₀, h1, h3⟩ α β hv
    have e := hd v _ h1
    rw [hσd v _ h3]
    have e2 := sym_pair (hv.symm.trans e) k
    simp only [zpow_zero, one_mul, Multiset.map_id']
    exact e2.symm
  exact all_j 𝒮 hB (hσr.trans hg) hTw j

theorem not_bounded (hB : Basic) {f : Form F} {π : 𝒮.C}
    (hd : ∀ v a, Sat v f.φ a → 𝒮.sa π v = a)
    (hall : ∀ (k : ℕ) (j : ℤ), ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k j) (hb : Bounded f) : False := by
  obtain ⟨N, hN, hb⟩ := hb
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨smo, _⟩ := hB F 𝒮
  obtain ⟨A, _, hA⟩ := hall (2 * M + 2) (-((M : ℤ) + 1))
  obtain ⟨D, _, hD⟩ := hall (2 * M) (-(M : ℤ))
  have key : ({A} : Multiset 𝒮.C) = {D, 𝒮.one, 𝒮.one} := smo _ _ (by
    filter_upwards [hb, hA, hD, 𝒮.one_sa, nz 𝒮 π] with v ⟨α, β, hs, hp⟩ a d o n
    have hv := hd v _ hs
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [a α β hv, d α β hv, o]
    exact bounded_key M (n α β hv) hp)
  have := congrArg Multiset.card key
  simp [Multiset.insert_eq_cons] at this

theorem not_dihedral (hB : Basic) {f : Form F} {π : 𝒮.C} (h2 : 𝒮.rk π = 2)
    (hd : ∀ v a, Sat v f.φ a → 𝒮.sa π v = a)
    (hall : ∀ (k : ℕ) (j : ℤ), ∃ B, 𝒮.rk B = k + 1 ∧ Tw 𝒮 π B k j) (hdi : Dihedral f) : False := by
  obtain ⟨η, h1, hne, hae⟩ := hdi
  obtain ⟨smo, _, _, _, _, adj, _⟩ := hB F 𝒮
  have hTη : η.IsTemperedAtAlmostAllPlaces := by
    filter_upwards [hae, SatoTateFromSymPowers.pair_ae 𝒮 h2] with v ⟨a, c, hs, hc, hm⟩ ⟨α, β, hv, ha, hb⟩
    refine ⟨{c}, hc, ?_⟩
    intro z hz
    rw [Multiset.mem_singleton] at hz
    subst hz
    have e := hd v _ hs
    rw [← e, hv] at hm
    have hp := congrArg Multiset.prod hm
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton] at hp
    have hh : ‖z‖ * ‖z‖ = 1 := by
      have := congrArg norm hp
      simpa [ha, hb] using this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (by rw [sq]; exact hh)
  obtain ⟨E, hEr, hEd, _⟩ := 𝒮.dn η hTη
  have hE1 : 𝒮.rk E = 1 := hEr.trans h1
  have hten : 𝒮.ten E π = {π} := smo _ _ (by
    filter_upwards [𝒮.tensor_satake E π, hae] with v t ⟨a, c, hs, hc, hm⟩
    have e := hd v _ hs
    have e2 := hEd v _ hc
    simp only [Multiset.singleton_bind]
    rw [t, e2, e, tensor_comm_complex_multiset, tn_singleton_eq_map_mul]
    exact (Multiset.map_congr rfl (fun x _ => mul_comm x c)).trans hm)
  have hmem : E ∈ 𝒮.ten π (𝒮.dual π) := by
    have := adj E π π
    rw [hten, Multiset.count_singleton_self] at this
    exact Multiset.count_pos.1 (by omega)
  obtain ⟨V, hVr, hV⟩ := hall 2 (-1)
  have hsplit : 𝒮.ten π (𝒮.dual π) = {𝒮.one, V} := smo _ _ (by
    filter_upwards [𝒮.tensor_satake π (𝒮.dual π), 𝒮.dual_sa π, hV, 𝒮.one_sa, SatoTateFromSymPowers.pair_ae 𝒮 h2, nz 𝒮 π]
      with v t d h o ⟨α, β, hv, _, _⟩ n
    simp only [Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [t, d, hv, h α β hv, o]
    exact adj_key (n α β hv))
  rw [hsplit] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · apply hne
    filter_upwards [hae, 𝒮.one_sa] with v ⟨a, c, _, hc, _⟩ o
    have e := hEd v _ hc
    rw [o] at e
    rw [e]
    exact hc
  · omega

end SymPowerExclusions
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange

theorem exclusive (h : SysEx) (b : Basic) : Exclusive := by
  intro F _ _ hF f hn hs
  obtain ⟨𝒮⟩ := h F hF
  obtain ⟨π, h2, hd, hall⟩ := SymPowerExclusions.tw_all 𝒮 b hn hs
  exact ⟨fun hdi => SymPowerExclusions.not_dihedral 𝒮 b h2 hd hall hdi, fun hbd => SymPowerExclusions.not_bounded 𝒮 b hd hall hbd⟩

end CyclicBaseChange
end
