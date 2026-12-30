import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.FamilyMembers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FromGeneratorBound
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FromOrderBound
import Gln.AnabelianGeometry.Foundations.Assembly.PuncturedLine.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.GeneratorBound

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR

theorem eventually_mulEquiv_of_card_bounded {G : ℕ → Type} [∀ i, Group (G i)] (N : ℕ) (hfin : ∀ i, Finite (G i))
    (hN : ∀ i, Nat.card (G i) ≤ N) (U : Ultrafilter ℕ) :
    ∃ i₀, ∀ᶠ i in (U : Filter ℕ), Nonempty (G i ≃* G i₀) := by
  classical
  have emb : ∀ i, ∃ e : G i → Fin (N + 1), Function.Injective e := fun i => by
    haveI := hfin i
    let e := Finite.equivFin (G i)
    refine ⟨fun x => Fin.castLE (by have := hN i; omega) (e x), ?_⟩
    intro x y h
    exact e.injective (Fin.castLE_injective _ h)
  choose e he using emb
  let code : ℕ → Set (Fin (N + 1)) × Set (Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) := fun i =>
    (Set.range (e i), {t | ∃ x y, t = (e i x, e i y, e i (x * y))})
  obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ i in (U : Filter ℕ), code i = c := by
    obtain ⟨c, hc⟩ := Ultrafilter.eq_pure_of_finite (U.map code)
    refine ⟨c, ?_⟩
    have h : code ⁻¹' {c} ∈ U := by
      rw [← Ultrafilter.mem_map, hc]
      exact Ultrafilter.mem_pure.2 rfl
    exact h
  obtain ⟨i₀, hi₀⟩ := hc.exists
  refine ⟨i₀, hc.mono fun i hi => ?_⟩
  have hcc := hi.trans hi₀.symm
  have hr : Set.range (e i) = Set.range (e i₀) := congrArg Prod.fst hcc
  have hm : {t | ∃ x y, t = (e i x, e i y, e i (x * y))} =
      {t | ∃ x y, t = (e i₀ x, e i₀ y, e i₀ (x * y))} := congrArg Prod.snd hcc
  have hx : ∀ x, ∃ y, e i₀ y = e i x := fun x => by
    have h : e i x ∈ Set.range (e i) := Set.mem_range_self x
    rw [hr] at h
    exact h
  choose f hf using hx
  have hinj : Function.Injective f := fun x y h => he i (by rw [← hf x, ← hf y, h])
  have hsurj : Function.Surjective f := fun y => by
    have h : e i₀ y ∈ Set.range (e i₀) := Set.mem_range_self y
    rw [← hr] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, he i₀ (by rw [hf, hx])⟩
  have hmul : ∀ x y, f (x * y) = f x * f y := fun x y => by
    have h : (e i x, e i y, e i (x * y)) ∈ {t | ∃ x y, t = (e i x, e i y, e i (x * y))} := ⟨x, y, rfl⟩
    rw [hm] at h
    obtain ⟨x', y', h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hx' : f x = x' := he i₀ (by rw [hf, h1])
    have hy' : f y = y' := he i₀ (by rw [hf, h2])
    rw [hx', hy']
    exact he i₀ (by rw [hf, h3])
  exact ⟨MulEquiv.mk' (Equiv.ofBijective f ⟨hinj, hsurj⟩) hmul⟩

theorem e6Q_holds : E6Q := by
  intro p l g n hp hl hpl k _ _ hk X hX U j
  obtain ⟨N, hN⟩ := FrattiniQuotientOrderProof.frattiniQuotientOrderBound_of_open_of_generators PuncturedLineFrobeniusOrbits.frattiniSeriesIsOpen_holds GeneratorCountBoundProof.genBd_of p g l (n + 1) j
  have hlk : (l : k) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff k p l).1 h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd)
  have hB : ∀ i, FrattiniQuotientBounds.BdHyp k (X i).L (X i).A p g l (n + 1) (Set.range (X i).S) := fun i => by
    obtain ⟨hkc, -, hL, hg, -, -, hA, hAL⟩ := hX i
    exact ⟨hkc, inferInstance, hp, hk, hl, hlk, hL, hg, hA, hAL, Set.finite_range _,
      LevelZeroFinitenessProof.ncard_rng_le _⟩
  refine eventually_mulEquiv_of_card_bounded N (fun i => ?_) (fun i => hN _ _ _ _ (hB i)) U
  obtain ⟨hkc, hc, hp', -, hl', hlk', hL, -, hA, hAL, hT, -⟩ := hB i
  exact LevelZeroFinitenessProof.finQuot PuncturedLineFrobeniusOrbits.frattiniSeriesIsOpen_holds _ _ _ p l _ hkc hc hp' hl' hlk' hL hA hAL hT j

end LabelledCurveModuli
end G
end PadicSections
