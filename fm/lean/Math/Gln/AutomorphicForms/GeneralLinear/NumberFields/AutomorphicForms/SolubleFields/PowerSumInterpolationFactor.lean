import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace GeneralLinearForms.Soluble.Factor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Descent Submodule
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (lr sm Sliced Tr TraceSystemRules Slices)

theorem interp {B ι : Type} [CommRing B] [Algebra ℂ B] (ev : ι → B →ₐ[ℂ] ℂ) {s : Set B} (s1 : 1 ∈ s) {W : Finset ι} {N : ℕ} (hN : W.card ≤ N)
    (sep : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → ∃ g ∈ s, ev v g ≠ ev w g) (a : ι → ℂ) : ∃ y ∈ span ℂ (s ^ N), ∀ w ∈ W, ev w y = a w := by
  have one : (1 : Submodule ℂ B) ≤ span ℂ s := one_le.2 (subset_span s1)
  have key : ∀ v ∈ W, ∀ U ⊆ W.erase v, ∃ y ∈ span ℂ s ^ U.card, ev v y = 1 ∧ ∀ w ∈ U, ev w y = 0 := fun v hv U => by
    induction U using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simp [one_le.1 le_rfl], map_one _, by simp⟩
    | insert x U hx ih =>
      intro h
      obtain ⟨y, m, y1, y0⟩ := ih ((Finset.subset_insert _ _).trans h)
      obtain ⟨ne, hx'⟩ := Finset.mem_erase.1 (h (Finset.mem_insert_self _ _))
      obtain ⟨g, hg, e⟩ := sep v hv x hx' ne.symm
      refine ⟨y * ((ev v g - ev x g)⁻¹ • (g - ev x g • 1)), ?_, ?_, fun w hw => ?_⟩
      · rw [Finset.card_insert_of_notMem hx, pow_succ]
        exact mul_mem_mul m (smul_mem _ _ (sub_mem (subset_span hg) (smul_mem _ _ (subset_span s1))))
      · simp [y1, inv_mul_cancel₀ (sub_ne_zero.2 e)]
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · simp
        · simp [y0 w hw]
  choose! y m y1 y0 using fun v hv => key v hv _ le_rfl
  refine ⟨∑ v ∈ W, a v • y v, sum_mem fun v hv => smul_mem _ _ ?_, fun w hw => ?_⟩
  · rw [← span_pow]
    exact pow_le_pow_right' one ((Finset.card_erase_le).trans hN) (m v hv)
  · rw [map_sum, Finset.sum_eq_single_of_mem w hw fun v hv ne => by simp [y0 v hv w (Finset.mem_erase.2 ⟨ne.symm, hw⟩)]]
    simp [y1 w hw]

variable {K : Type} [Field K] [NumberField K]

theorem places (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (j : ℕ+) : ∃ W : Finset (Pl K), W.card ≤ Module.finrank ℚ K ∧
    (∀ w ∈ W, 0 < (j : ℕ) / primeDegreeK w ∧ q w ^ ((j : ℕ) / primeDegreeK w) = ((p : ℕ) : ℝ) ^ (j : ℕ)) ∧
    ∀ γ : Sys K, sm γ p j = ∑ w ∈ W, primeDegreeK w * ps (j / primeDegreeK w) (γ w) := by
  have dg := degs K
  obtain ⟨ε, hε⟩ := rational_places_aux_one
  obtain ⟨V, c, hV⟩ := dg.fib (ε p)
  have eV : {w : Pl K | ((p : ℕ) : 𝓞 K) ∈ w.asIdeal} = V := Set.ext fun w => (dg.mem p _ (((hε p).2 p).1.2 dvd_rfl) w).trans (hV w).symm
  refine ⟨V.filter (primeDegreeK · ∣ j), (Finset.card_filter_le _ _).trans c, fun w hw => ?_, fun γ => by
    rw [sm, eV, finsum_mem_coe_finset, Finset.sum_filter]⟩
  obtain ⟨hw, d⟩ := Finset.mem_filter.1 hw
  have u := (numberFieldPlaces_aux_holds ℚ K).2.2 w
  refine ⟨Nat.div_pos (Nat.le_of_dvd j.pos d) ((dg.deg w).1 ▸ u.1), ?_⟩
  rw [u.2, ← (dg.deg w).1, (hV w).1 hw, ← pow_mul, Nat.mul_div_cancel' d, q, (hε p).1]

theorem powerSum_conj₂ (n : ℕ) (γ : Sys K) (v) : ps n (cj γ v) = conj (ps n (γ v)) := by
  simp [FunctorialLifts₂.ps, cj, map_multiset_sum]
theorem ps_tw (n : ℕ) (γ : Sys K) (e v) : ps n (tw γ e v) = e v ^ n * ps n (γ v) := by
  simp only [FunctorialLifts₂.ps, tw, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right, mul_comm (e v ^ n)]
theorem ten_ch_eq_tw (e) (γ : Sys K) : (fun v => ten (ch e v) (γ v)) = tw γ e := funext fun v => by simp [ten, ch, tw, mul_comm]

variable {R : Sys K → Prop} (Λ : Level K R)
abbrev Both : Type := C(Λ.H, ℂ) × (Pl K × ℕ → ℂ)
def Gd : Set (Both Λ) := {x | ∃ γ, Tr Λ x.1 γ ∧ x.2 = fun a => ps a.2 (γ a.1)}
def UnramifiedHeckeCharacterPairs : Set (Both Λ) := {x | ∃ e, Chr e ∧ Tr Λ x.1 (ch e) ∧ x.2 = fun a => e a.1 ^ a.2}
variable {Λ}
theorem UnramifiedHeckeCharacterPairs.gd {x} (h : x ∈ UnramifiedHeckeCharacterPairs Λ) : x ∈ Gd Λ :=
  have ⟨e, _, t, v⟩ := h
  ⟨_, t, v.trans (funext fun a => by simp [FunctorialLifts₂.ps, ch])⟩
theorem UnramifiedHeckeCharacterPairs.one : 1 ∈ UnramifiedHeckeCharacterPairs Λ := ⟨1, (allFieldsUnramifiedCharacterRules_holds K).one, (Local.s_tr K R Λ).one, funext fun a => by simp⟩
theorem UnramifiedHeckeCharacterPairs.mul {x y} (h : x ∈ UnramifiedHeckeCharacterPairs Λ) (h' : y ∈ UnramifiedHeckeCharacterPairs Λ) : x * y ∈ UnramifiedHeckeCharacterPairs Λ := by
  obtain ⟨e, c, t, v⟩ := h
  obtain ⟨e', c', t', v'⟩ := h'
  refine ⟨e * e', (allFieldsUnramifiedCharacterRules_holds K).mul _ _ c c', ?_, funext fun a => by simp [v, v', mul_pow]⟩
  convert (Local.s_tr K R Λ).mul _ _ _ _ t t' using 1
  funext w; simp [ten, ch]
theorem UnramifiedHeckeCharacterPairs.pow {s} (h : s ⊆ UnramifiedHeckeCharacterPairs Λ) (n : ℕ) : s ^ n ⊆ UnramifiedHeckeCharacterPairs Λ := by
  induction n with
  | zero => simpa using UnramifiedHeckeCharacterPairs.one
  | succ n ih => rw [pow_succ]; exact Set.mul_subset_iff.2 fun x hx y hy => UnramifiedHeckeCharacterPairs.mul (ih hx) (h hy)
theorem Gd.mul_star {x y} (h : x ∈ Gd Λ) (h' : y ∈ Gd Λ) : x * star y ∈ Gd Λ := by
  obtain ⟨γ, t, v⟩ := h
  obtain ⟨δ, t', v'⟩ := h'
  have T := Local.s_tr K R Λ
  exact ⟨_, T.mul _ _ _ _ t (T.star _ _ t'), funext fun a => by simp [v, v', ten, FunctorialLifts₂.powerSum_tensor₅, powerSum_conj₂]⟩
theorem exists_tr {γ} (h : R γ) : ∃ φ, Tr Λ φ γ :=
  have ⟨d, ρ, h⟩ := Λ.absolute γ h
  ((Local.s_tr K R Λ).par d ρ γ h).imp fun _ h => h.1

end GeneralLinearForms.Soluble.Factor
