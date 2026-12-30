import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.PrimePowerOrder
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.PrescribedLocalBehaviour

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeTwistingCharacter
open GeneralLinearForms.Proofs₂.PrimePowerOrderCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.NormCharacterAtPlace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix

theorem twist (hb : AdelicAnalysis.St_bas) (ch0 : KernelsHeckeCharacters.St_ch0) (chS : KernelsHeckeCharacters.HeckeCharacterLocalComponentFiniteOrder) (hc : AdelicAnalysis.St_cmp) (hq1 : NumberFieldPlaces.St_q1) (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] (v : Pl k) (S : Finset (Pl k)) (m h : ℕ)
    (hv : v ∈ S) (hh : ∀ (χ : (Ad k)ˣ →* ℂ) (e : Pl k → ℂ), IsChar χ → (∀ u, IsUnramifiedWithValueAt χ u (e u)) → (∀ z : (Ad k)ˣ, (∀ u, pv u z.val = 1) → χ z = 1) → ∀ u, e u ^ h = 1) (h0 : 0 < h)
    (N₀ : ℕ) (hp : N₀.Prime) (hm : m < N₀) (hN : h < N₀) (h2 : 2 < N₀) : ∃ ζ : ℂ, orderOf ζ = N₀ ∧ ∃ χ T e, IsTwistingIdeleClassCharacter v S T m χ e ζ := by
  have Bs := hb k
  have hq := (hq1 k).1
  have hζ₀ := Complex.isPrimitiveRoot_exp N₀ hp.ne_zero
  obtain ⟨ζ₀, hζd⟩ : ∃ ζ₀ : ℂ, ζ₀ = exp (2 * Real.pi * I / N₀) := ⟨_, rfl⟩
  rw [← hζd] at hζ₀
  obtain ⟨T', χ₀, κ, hdj, hc0, hinf0, hun, hκv, hκS⟩ := ch0 k v S N₀ ζ₀ hp hζ₀.pow_eq_one hv
  have hκ : ∀ u ∈ S, κ u = if u = v then ζ₀ else 1 := fun u hu => by
    by_cases huv : u = v
    · rw [if_pos huv, huv, hκv]
    · rw [if_neg huv, hκS u (Finset.mem_erase.2 ⟨huv, hu⟩)]
  have hinf2 : ∀ z : (Ad k)ˣ, (∀ u, pv u z.val = 1) → χ₀ z ^ 2 = 1 := fun z hz => by
    rw [hinf0 z hz]; simp [ConverseTheoremPreliminaries.om]
  have hloc := chS k χ₀ hc0
  choose d hd0 hd using fun l => (hloc l).2
  have hdd : 2 * ∏ l ∈ T', d l ≠ 0 := mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => (hd0 l).ne')
  obtain ⟨r, a, ha, hra⟩ := Nat.exists_eq_pow_mul_and_not_dvd hdd N₀ hp.ne_one
  have hcop : Nat.Coprime a N₀ := ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  have h2a : 2 ∣ a := by
    have c2 : Nat.Coprime 2 (N₀ ^ r) := Nat.Coprime.pow_right r ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))
    exact c2.dvd_of_dvd_mul_left (hra ▸ dvd_mul_right 2 _)
  have hζ : IsPrimitiveRoot (ζ₀ ^ a) N₀ := hζ₀.pow_of_coprime a hcop
  have hinf : ∀ z : (Ad k)ˣ, (∀ u, pv u z.val = 1) → (χ₀ ^ a) z = 1 := fun z hz => by
    obtain ⟨c, rfl⟩ := h2a
    rw [MonoidHom.pow_apply, pow_mul, hinf2 z hz, one_pow]
  have hunit : ∀ l ∈ T', ∀ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 → cu (χ₀ ^ a) l x ^ (N₀ ^ r) = 1 := fun l hl x hx => by
    obtain ⟨c, hc'⟩ : d l ∣ N₀ ^ r * a := hra ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem d hl) 2
    rw [localCharacter_character_pow, ← pow_mul, mul_comm a, hc', pow_mul, hd l x hx, one_pow]
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl k), T = T'.filter fun l => ∃ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 ∧ cu (χ₀ ^ a) l x ≠ 1 := ⟨_, rfl⟩
  have hTs : ∀ l ∈ T, l ∈ T' ∧ ∃ x : (l.adicCompletion k)ˣ, ‖x.val‖ = 1 ∧ cu (χ₀ ^ a) l x ≠ 1 := fun l hl => by
    rw [hT] at hl; exact Finset.mem_filter.1 hl
  have hex : ∀ u ∉ T, ∃ e, IsUnramifiedWithValueAt (χ₀ ^ a) u e := fun u hu => by
    by_cases h' : u ∈ T'
    · refine exists_ChAt_of_unramified Bs hq _ u fun x hx => ?_
      by_contra hne
      exact hu (by rw [hT]; exact Finset.mem_filter.2 ⟨h', x, hx, hne⟩)
    · exact ⟨_, ChAt_pow₂ (hun u h') a⟩
  have hST' : ∀ u ∈ S, u ∉ T' := fun u hu hu' => Finset.disjoint_left.1 hdj hu' hu
  have hatv : IsUnramifiedWithValueAt (χ₀ ^ a) v (ζ₀ ^ a) := by
    have := ChAt_pow₂ (hun v (hST' v hv)) a
    rwa [hκ v hv, if_pos rfl] at this
  have hch := isChar_pow₂ hc0 a
  have hne : T.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    choose E hE using fun u => hex u (by rw [hem]; exact Finset.notMem_empty u)
    have h3 := hh _ E hch hE hinf v
    obtain ⟨ϖ, hϖ⟩ := GodementJacquetConvergence.unif_ex v
    have h4 : E v = ζ₀ ^ a := by
      have a1 := hE v ϖ 1 hϖ
      have a2 := hatv ϖ 1 hϖ
      rw [zpow_one] at a1 a2
      rw [← a1, a2]
    rw [h4] at h3
    exact absurd (Nat.le_of_dvd h0 (hζ.dvd_of_pow_eq_one h h3)) (by omega)
  refine ⟨ζ₀ ^ a, hζ.eq_orderOf.symm, χ₀ ^ a, T, fun u => if h' : u ∉ T then (hex u h').choose else 0,
    ⟨hch, Finset.disjoint_left.2 fun u hu hu' => hST' u hu (hTs u hu').1, hne, hatv, ?_, fun u hu => ?_, fun l hl i hi him => ?_, fun l _ => ?_⟩⟩
  · refine tr0 (hc k 1) _ hinf _ fun u hu t => ?_
    have hu1 := Finset.mem_of_mem_erase hu
    have := hun u (hST' u hu1)
    rw [hκ u hu1, if_neg (Finset.ne_of_mem_erase hu)] at this
    rw [localCharacter_character_pow, cu_eq_one_of_ChAt_one this, one_pow]
  · have h' : u ∉ T := fun e => hu (Finset.mem_union_right _ e)
    simp only [dif_pos h']
    exact (hex u h').choose_spec
  · obtain ⟨hl', x, hx, hne'⟩ := hTs l hl
    exact ⟨x, hx, ord_lem N₀ r i hp _ (hunit l hl' x hx) hne' hi (by omega)⟩
  · obtain ⟨t, ht0, ht⟩ := (hloc l).1
    exact ⟨t, ht0, fun x hx => by rw [localCharacter_character_pow, ht x hx, one_pow]⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → LocalZetaFunction.St_ch2 → KernelsHeckeCharacters.St_ch0 → KernelsHeckeCharacters.HeckeCharacterLocalComponentFiniteOrder → GammaMultiplicativity.ExistsInfinitelyManyUnitaryTwists := by
  intro hb hc hq1 ch2 ch0 chS k _ _ _ v S m hv
  obtain ⟨h, h0, hh⟩ := ch2 k
  refine ⟨{ζ | ‖ζ‖ = 1 ∧ ∃ χ T e, IsTwistingIdeleClassCharacter v S T m χ e ζ}, ?_, fun ζ hζ => hζ⟩
  refine Set.Infinite.of_image orderOf (Set.infinite_of_not_bddAbove ?_)
  rintro ⟨B, hB⟩
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (B + m + h + 3)
  obtain ⟨ζ, ho, χ, T, e, tw⟩ := twist hb ch0 chS hc hq1 k v S m h hv hh h0 p hp (by omega) (by omega) (by omega)
  have := hB ⟨ζ, ⟨GodementJacquetConvergence.chn tw.ch tw.atv, χ, T, e, tw⟩, ho⟩
  omega

end GeneralLinearForms.Proofs₂.HeckeTwistingCharacter
