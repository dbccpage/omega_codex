import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.RegularSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InverseRoots

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace CoherentFamilyUniqueness
open GeneralLinearForms.Pairs GeneralLinearForms.Pairs.Injective GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.UnitaryCharacterTheory RegularInnerProduct

theorem eq_of_characterInner_add_eq {Γ : Type} [Group Γ] [TopologicalSpace Γ] {φ ψ : Γ → ℂ} (a : Eff φ) (b : Eff ψ) (h : ip φ φ + ip ψ ψ = ip φ ψ + ip ψ φ) : φ = ψ := by
  obtain ⟨s, hs, rfl⟩ := split a
  induction s using Multiset.strongInductionOn generalizing ψ with
  | _ s ih =>
  by_cases c : ∃ δ ∈ s, 1 ≤ ip δ ψ
  · obtain ⟨δ, m, le⟩ := c
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem m
    have d := hs δ m
    have hs' := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have a' := eff_sum fun x hx => (hs' x hx).1
    have b' := (le_innerProduct_iff_effective_sub d b 1).1 le
    obtain ⟨ψ, rfl⟩ : ∃ χ, ψ = δ + χ := ⟨ψ - δ, by simp⟩
    rw [one_nsmul, add_sub_cancel_left] at b'
    rw [Multiset.sum_cons] at h a ⊢
    simp only [innerProduct_add_right, innerProduct_add_left₂, a, b, a', b', d.1] at h
    rw [ih s (Multiset.lt_cons_self s δ) b' hs' a' (by omega)]
  · have z : ip s.sum ψ = 0 := (Multiset.sum_induction (fun x => Eff x ∧ ip x ψ = 0) s (fun x y p r => ⟨p.1.add r.1, by rw [innerProduct_add_left₂ p.1 r.1 b, p.2, r.2]⟩)
      ⟨eff_zero, by rw [innerProduct_comm₃ eff_zero b, innerProduct_zero_right]⟩ fun x hx => ⟨(hs x hx).1, Nat.eq_zero_of_not_pos fun p => c ⟨x, hx, p⟩⟩).2
    rw [innerProduct_comm₃ b a, z] at h
    rw [eq_zero_of_innerProduct_self a (by omega), eq_zero_of_innerProduct_self b (by omega)]

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n m : ℕ} {β β' : Multiset ℂ} {c c' c'' : ℂ} {a a' a'' : ℕ}
theorem exists_ne {le : m ≤ n} {A : Space L n} {B : Space L m} (H : A.Equation B le β c a) (s : ℂ) : ∃ F, (∃ d ∈ A.pairData B, IsRatio L.μ L.ϖ n β (d.left le) F) ∧ F s ≠ 0 := by
  by_contra! h
  exact one_ne_zero (α := ℂ) (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) s)) |>.2 h (H.2.2.left.ge Locality.one_mem) :)
theorem ratio_eq {A : GLv v m → ℂ} {F F'} (h : IsRatio L.μ L.ϖ n β A F) (h' : IsRatio L.μ L.ϖ n β A F') : F = F' :=
  (s_laurent K v).same 0 _ h.1 _ h'.1 fun s hs => (h.2.2 s hs).trans (h'.2.2 s hs).symm
theorem unique {le : m ≤ n} {A : Space L n} {B : Space L m} (H : A.Equation B le β c a) (H' : A.Equation B le β' c' a') : (β, c, a) = (β', c', a') := by
  obtain rfl : β = β' := le_antisymm (Locality.roots_le H.2.2 H'.2.2 fun z => (H.2.1.small _ z).1 rfl) (Locality.roots_le H'.2.2 H.2.2 fun z => (H'.2.1.small _ z).1 rfl)
  have e (s : ℂ) : c * ((q v ^ a : ℝ) : ℂ) ^ (1 / 2 - s) = c' * ((q v ^ a' : ℝ) : ℂ) ^ (1 / 2 - s) := by
    obtain ⟨F, ⟨d, hd, r⟩, F0⟩ := exists_ne H s
    obtain ⟨_, _, r1, r2, e⟩ := H.2.2.equation d hd
    obtain ⟨_, _, r1', r2', e'⟩ := H'.2.2.equation d hd
    rw [ratio_eq r1 r, ratio_eq r2 r2'] at e
    rw [ratio_eq r1' r] at e'
    exact mul_right_cancel₀ F0 ((e s).symm.trans (e' s))
  obtain rfl : c = c' := by simpa using e (1 / 2)
  have := mul_left_cancel₀ (norm_ne_zero_iff.1 (H.1 ▸ one_ne_zero)) (e (1 / 2 - 1))
  rw [sub_sub_cancel, cpow_one, cpow_one, ofReal_inj] at this
  rw [pow_right_injective₀ (one_pos.trans one_lt_q) one_lt_q.ne' this]
theorem space_eq {A B : Space L n} (H : A.Equation B le_rfl β c a) (H1 : A.Equation A le_rfl β c' a') (H2 : B.Equation B le_rfl β c'' a'') : A.W = B.W := by
  obtain ⟨π, Λ, h⟩ := (s_regular L n A ⟨_, _, _, H1⟩).1
  obtain ⟨σ, Λ', h'⟩ := (s_regular L n B ⟨_, _, _, H2⟩).1
  obtain ⟨F, ⟨⟨w, w', Φ⟩, ⟨hw, hw', T⟩, r⟩, F0⟩ := exists_ne H 0
  rw [← star_star w', left_eq'] at r
  obtain ⟨x₀, -, rfl : _ = w⟩ := h.surjOn hw
  obtain ⟨y₀, -, e : _ = star w'⟩ := h'.surjOn hw'
  rw [← e] at r
  have ex x y := lim_left H (RegularSpaceTempered.mem h x) (RegularSpaceTempered.mem h' y)
  have T1 : Test (ballTruncatedRowCharacter L.ψ 1 (0 : Fin n → kv v) 0) := isLocallyConstant_hasCompactSupport_wave L ..
  choose b hb using fun x y => ex x y _ T1
  have val x y Φ (T : Test Φ) a (l : Lim L β (prod (π.coef Λ x) (σ.coef Λ' y) Φ) a) : a = Φ 0 * b x y := by
    obtain ⟨d, hd⟩ := ex x y _ (T1.add T (-Φ 0))
    have := (hb x y).add l hd (-Φ 0) fun g => by simp only [prod]; ring
    rw [vanish (s_invariant K) (norm_centre (RegularSpaceTempered.mem h x)) (norm_centre (RegularSpaceTempered.mem h' y)) (lim_left H1 (RegularSpaceTempered.mem h x) (RegularSpaceTempered.mem h x)) (lim_left H2 (RegularSpaceTempered.mem h' y) (RegularSpaceTempered.mem h' y)) (T1.add T _) (by simp [ballTruncatedRowCharacter]) hd] at this
    linear_combination -this
  have lin (a : ℂ) x x' y : b (a • x + x') y = a * b x y + b x' y := (hb x y).add (hb x' y) (hb _ y) a fun g => by simp [prod, Adm.coef]; ring
  have b0 y : b 0 y = 0 := by simpa using lin 1 0 0 y
  obtain ⟨b₀, h₀, -⟩ := RegularSpaceTempered.unitary h ⟨_, _, _, H1⟩
  obtain ⟨E, hE⟩ := RegularSpaceTempered.pairing (σ := σ.toAdm) b₀ h₀ (fun y => ⟨⟨(b · y), fun x x' => by simpa using lin 1 x x' y⟩, fun a x => by simpa [b0] using lin a x 0 y⟩)
    (fun a y y' x => (hb x y).add (hb x y') (hb x _) _ fun g => by simp [prod, Adm.coef]; ring) fun g y x => by
      obtain ⟨d, hd⟩ := ex (π.ρ g x) (σ.ρ g y) _ (T1.move g)
      exact Eq.trans (by simpa [ballTruncatedRowCharacter] using (val _ _ _ (T1.move g) d hd).symm) ((hb x y).move (s_invariant K) hd g fun g => by simp [prod, Adm.coef, lastRow_mul₂])
  have := π.irr
  have := σ.irr
  refine (Irr.Fits.comp ⟨Λ, h⟩ E ((Representation.IsIrreducible.bijective_or_eq_zero E).resolve_right fun z => F0 ?_)).unique ⟨Λ', h'⟩ ⟨_, _, _, H1⟩
  rw [val x₀ y₀ Φ T _ (of_ratio (smN (RegularSpaceTempered.mem h _) (RegularSpaceTempered.mem h' _) T) r), show b x₀ y₀ = _ from hE y₀ x₀, z]
  exact mul_eq_zero_of_right _ (by simpa using b₀.smul_left 0 x₀ 0)
end CoherentFamilyUniqueness

theorem s_same {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (L : Pairs.Place v) (hp : PlaceOf t v) : St_same t L := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => CoherentFamilyUniqueness.unique, fun S n C M m M' m' => ?_⟩
  obtain ⟨β₁, _, _, r₁, H₁⟩ := C n n le_rfl M m M m
  obtain ⟨β₂, _, _, r₂, H₂⟩ := C n n le_rfl M' m' M' m'
  obtain ⟨β₃, _, _, r₃, H₃⟩ := C n n le_rfl M m M' m'
  obtain ⟨β₄, _, _, r₄, H₄⟩ := C n n le_rfl M' m' M m
  obtain ⟨A, φ, c⟩ := M
  obtain ⟨B, φ', c'⟩ := M'
  refine ⟨?_, fun e => ?_⟩
  · rintro (rfl : φ = φ')
    have u {β β'} : Roots v (φ * star φ) β → Roots v (φ * star φ) β' → β = β' := Pairs.s_rootsUnique K (Pairs.s_degrees K) p t v _ _ _ _ hp fun _ _ => rfl
    exact CoherentFamilyUniqueness.space_eq H₃ (u r₁ r₃ ▸ H₁) (u r₂ r₃ ▸ H₂)
  obtain rfl : A = B := by cases A; cases B; congr
  have k {φ φ' : CompletionLanglandsSubgroup t → ℂ} {β w a} (c : Automorphic.IsChar n φ) (c' : Automorphic.IsChar n φ') (r : Roots v (φ * star φ') β) (H : A.Equation A le_rfl β w a) : ip φ φ' = β₁.count 1 := by
    rw [show β₁ = β from congrArg Prod.fst (CoherentFamilyUniqueness.unique H₁ H), ((s_roots hp).roots _ _ _ (c.mul c'.star) r).2.2.1]
    exact Cuspidal.UnitaryCharacterTheory.innerProduct_congr₂ (by simp)
  exact CoherentFamilyUniqueness.eq_of_characterInner_add_eq ⟨n, c⟩ ⟨n, c'⟩ (by rw [k c c r₁ H₁, k c' c' r₂ H₂, k c c' r₃ H₃, k c' c r₄ H₄])

end GeneralLinearForms.LocalBijection
