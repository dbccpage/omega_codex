import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Main

open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.Fields
theorem group : ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z)
    (ι : QuaternionForms.WeilReal →ₜ* Z.carrier), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ FiniteCoverTheory.IsInfinite N ι := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  exact ⟨L, _, ‹_›, Θ, Z, N, ι, hE, hA, hι⟩

namespace SingleFieldReciprocity
section
open GeneralLinearForms.Reciprocity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
open FiniteCoverTheory.Statement (IsWeil IsCompatible IsAdic polynomial)
theorem weakAt {K : Type} [Field K] [NumberField K] (t : GlobalAt K) : Weak K := by
  obtain ⟨L, _, _, Θ, Z, N, ι, hE, hA, hI⟩ := group
  obtain ⟨-, -, hw, hc⟩ := t.covers
  obtain ⟨⟨Λ⟩, -⟩ := hc.group L Θ Z N hE hA
  have W := (hw hE hA hI Λ).2
  have c : ∀ α d a, Algebraic α d a ↔ IsWeil α a ∧ IsCompatible α d a := fun α d a =>
    (W α d a).symm.trans (FiniteCoverTheory.Main.reciprocity hE hA hI K Λ d a α)
  refine ⟨c, fun α d a ℓ _ => ⟨fun h => ?_, fun h => (W α d a).1 (FiniteCoverTheory.Main.one_prime hE hA hI K Λ d a ℓ α h.1 h.2)⟩, fun α d a σ h => ?_, fun α d a ℓ _ h h' => ?_⟩
  · obtain ⟨w, E, P, hE, hP, hr⟩ := (c α d a).1 h
    exact ⟨w, E, P, hE, hP, hr ℓ⟩
  · obtain ⟨ρ, h1, h2⟩ := (W α d a).2 h
    obtain ⟨ρ', α', h3, h4, h5⟩ := FiniteCoverTheory.Main.conjugates hE hA hI K Λ d a ρ α σ h1 h2
    exact ⟨α', (W α' d a).1 ⟨ρ', h3, h4⟩, h5⟩
  · obtain ⟨Y, u, -, s, i⟩ := (W α d a).1 (FiniteCoverTheory.Main.one_prime hE hA hI K Λ d a ℓ α h h')
    choose l i w using i
    obtain ⟨wa, e⟩ := t.systems.sat Y α ⟨u, s⟩
    obtain ⟨T, hT⟩ := t.riemann.2.1 α l wa ⟨Y, s, i⟩
    exact ⟨t.systems.ex α wa, s.mono fun v => e v _, l, T, ⟨Y, s, i⟩, w, hT⟩

end

section
open GeneralLinearForms.Reciprocity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link
open GeneralLinearForms.LanglandsGroupStatements (OfWeight)
variable {K : Type} [Field K] [NumberField K]
theorem weightAt (t : GlobalAt K) (f : Form K) (x : ℝ) (h : ∀ τ : K →+* ℂ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, ∃ a : ℤ, z + x = a) :
    ∃ (a : ℕ) (m : ℤ), (∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l ∧ OfWeight a l) ∧ -x = m + a / 2 := by
  choose l i h using h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * x = n := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    obtain ⟨z, m⟩ := Multiset.card_pos_iff_exists_mem.1 ((Proofs₂.InfinitesimalCharacterCardinality.card_inf τ _ _ (i τ)).symm ▸ f.pos)
    obtain ⟨a, ha⟩ := h τ z m
    obtain ⟨b, hb⟩ := (t.ramanujan.1.1 f).2.2.2.2.2 τ _ (i τ) z m
    have := congrArg Complex.re ha
    simp at this
    exact ⟨2 * a - b, by push_cast; linarith⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ τ, ∀ z ∈ l τ, |z.re| + |x| ≤ B := by
    obtain ⟨B, hB⟩ := ((∑ τ, l τ).toFinset.finite_toSet.image fun z : ℂ => |z.re| + |x|).bddAbove
    exact ⟨⌈B⌉₊, fun τ z m => (hB ⟨z, by simpa [Multiset.mem_sum] using ⟨τ, m⟩, rfl⟩).trans (Nat.le_ceil B)⟩
  obtain ⟨C, hC⟩ := exists_nat_ge |x|
  have x1 := le_abs_self x
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (a := 2 * (B + C) - n) (by
    have : (0 : ℝ) ≤ 2 * (B + C) - n := by have := Nat.cast_nonneg (α := ℝ) B; linarith
    exact_mod_cast this)
  have ha' : (a : ℝ) = 2 * (B + C) - 2 * x := by rw [hn]; exact_mod_cast ha.symm
  refine ⟨a, -(B + C), fun τ => ⟨_, i τ, fun z m => ?_⟩, by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := h τ z m
  have re : z.re + x = k := by simpa using congrArg Complex.re hk
  have b := hB τ z m
  have z1 := le_abs_self z.re
  have z2 := neg_abs_le z.re
  have c0 := Nat.cast_nonneg (α := ℝ) C
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (a := k + (B + C) - n) (by
    have : (0 : ℝ) ≤ k + (B + C) - n := by linarith
    exact_mod_cast this)
  have hc' : (c : ℝ) = k + (B + C) - 2 * x := by rw [hn]; exact_mod_cast hc.symm
  refine ⟨c, ?_, ?_⟩
  · have : (c : ℝ) ≤ a := by linarith
    exact_mod_cast this
  · have e : (c : ℝ) - a / 2 = k - x := by linarith
    have e' := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at e'
    rw [e', ← hk]; ring

theorem splitAt (t : GlobalAt K) : St_split K := by
  rintro Y β ⟨s, i⟩
  obtain ⟨b, hb⟩ := s.choice
  have (n : Fin Y.r) := weightAt t (Y.f n) (Y.x n) fun τ => by
    obtain ⟨_, ⟨l, h, rfl⟩, w⟩ := i τ
    exact ⟨_, h n, fun z m => w _ (Multiset.mem_sum.2 ⟨n, Finset.mem_univ _, Multiset.mem_map_of_mem _ m⟩)⟩
  choose a m w e using this
  refine ⟨fun n v => b v n, a, m, fun n => ⟨hb.mono fun v h => h.1 n, w n, e n⟩, hb.mono fun v h => h.2.trans ?_⟩
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [shift, scale, Multiset.map_map, e, rpow_eq]
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring

end

section
open scoped Classical
open GeneralLinearForms.Reciprocity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Descent
theorem parAt {K : Type} [Field K] [NumberField K] (t : GlobalAt K) : St_par K := by
  intro f α a hs hi
  obtain ⟨L, _, _, Θ, Z, N, ι, hE, hA, hI⟩ := group
  obtain ⟨-, hr, hw, hc⟩ := t.covers
  obtain ⟨⟨Λ⟩, -⟩ := hc.group L Θ Z N hE hA
  let Y : RealIsobaricSum K := ⟨1, fun _ => f, fun _ => 0⟩
  have sat : ∀ v x, Sat v f.φ x → Y.HasIsobaricSatakeParameters v x := fun v x h => ⟨fun _ => x, fun _ => h, by simp [Y]⟩
  have al : Algebraic α f.n a := ⟨Y, fun _ => rfl, by simp [RealIsobaricSum.rank, Y], hs.mono fun v => sat v _, fun τ =>
    let ⟨l, h, w⟩ := hi τ; ⟨l, ⟨fun _ => l, fun _ => h, by simp [Y]⟩, w⟩⟩
  refine ⟨al, fun ℓ _ j => ?_⟩
  obtain ⟨ρ₀, w₀, e₀⟩ := ((hw hE hA hI Λ).2 α f.n a).2 al
  obtain ⟨S, c, pc, cc⟩ := (was K).eig (fl K) f (hs.mono fun v h => ⟨_, h⟩)
  have lr := (t.systems.sat Y α ⟨fun _ => rfl, hs.mono fun v => sat v _⟩).2
  let c' : Sys K := fun v => if v ∈ S then Multiset.replicate f.n 1 else c v
  have e1 : c =ᶠ[cofinite] c' := S.eventually_cofinite_notMem.mono fun v h => by simp [c', h]
  have e2 : c =ᶠ[cofinite] α := by
    filter_upwards [S.eventually_cofinite_notMem, hs] with v h h'
    exact (lr v _ (sat v _ (pc v h))).symm.trans (lr v _ (sat v _ h'))
  obtain ⟨wc, ip⟩ := (was K).cuspCondition₂ S c cc
  have rc := (hr L Θ hE c').2 (wc.congr e1)
  obtain ⟨ρ, e, ir⟩ := FormsAsCovers.Close.exists_irreducible (n := f.n) ((rc.absolute hA).2 Λ) (fun β γ hβ hγ h => by
    rcases Part.two ((hr L Θ hE β).1 hβ) ((hr L Θ hE γ).1 hγ) (e1.trans (h.mono fun v hv => hv.2.2)) ip with z | z
    all_goals obtain ⟨v, -, x, x'⟩ := ((degs K).inf.and_eventually (h.and z)).exists
    exacts [x.1 x', x.2.1 x']) fun v => by
      by_cases h : v ∈ S
      · simp [c', h]
      · simpa [c', h] using (pc v h).1
  have e' : FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α := by
    filter_upwards [e, e1, e2] with v h h1 h2 u hu
    rw [h.2 u hu, ← h1, h2]
  refine (FiniteCoverTheory.Main.motivic hE hA hI K Λ f.n a ρ α ℓ j e' ⟨f.pos, ir⟩).1 fun g => ?_
  obtain ⟨h, h1, h2⟩ := w₀ g
  refine ⟨h, h1, fun u => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h2 u
  exact ⟨x, hx, by rw [FiniteCoverTheory.Join.trace_eq e' e₀ x]; exact hx'⟩

end

open scoped Classical
open GeneralLinearForms.Reciprocity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness
theorem members (K : Type) [Field K] [NumberField K] : St_members K := fun Y Y' β h => by
  have hS := fun v => Set.Finite.mem_toFinset (eventually_cofinite.1 h) (a := v)
  set S := (eventually_cofinite.1 h).toFinset
  have g : ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (β v) ∧ Y'.HasIsobaricSatakeParameters v (β v) := fun v hv => not_not.1 fun n => hv ((hS v).2 n)
  obtain ⟨a, s, u, e⟩ := Members.family Y β S fun v hv => (g v hv).1
  obtain ⟨a', s', u', e'⟩ := Members.family Y' β S fun v hv => (g v hv).2
  have o : ∀ᶠ v in cofinite, v ∉ S := S.eventually_cofinite_notMem
  obtain ⟨ε, hε⟩ := Members.equiv_of_map_eq _ _ (Main.Top.s_IsobaricUniqueness_St_uniq satakeSystemTheory Main.Top.s_RankinSelbergIntegrals_St_ok0 K S _ _ u u'
    (o.mono fun v hv => (e v hv).trans (e' v hv).symm))
  refine ⟨ε, fun i => ⟨neg_injective (congrArg Prod.fst (hε i)), o.mono fun v hv => ⟨a i v, s i v hv, ?_⟩⟩⟩
  have : a' (ε i) = a i := congrArg Prod.snd (hε i)
  exact this ▸ s' (ε i) v hv

end SingleFieldReciprocity
end GeneralLinearForms.Fields
