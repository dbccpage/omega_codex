import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.OrderOfVanishing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Counting

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.ConverseTheoremPreliminaries (tR)
variable {Φ : Sys ℚ → Multiset CharacterEntry} {γ δ : Sys ℚ} {x : CharacterEntry}

theorem le_count {P Q : Multiset CharacterEntry} (a : CharacterEntry) {b c : CharacterEntry} (h : b ∈ Q) (e : a + b = c) : P.count a ≤ (tR P Q).count c := by
  obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem h
  simp only [tR, Multiset.map_cons, Multiset.bind_cons, Multiset.count_add, ← e, Multiset.count_map_eq_count' _ _ (add_left_injective b)]
  exact Nat.le_add_right ..

variable (F : ArchimedeanParameterRules Φ) (mv : St_moves)
include F
theorem ArchimedeanParameterRules.mir (h : IsWeaklyAutomorphic γ) (x : CharacterEntry) : (Φ γ).count (x.1, -conj x.2) = (Φ γ).count x := by
  conv_lhs => rw [← (F.ht γ h).1]
  exact Multiset.count_map_eq_count' (fun x : CharacterEntry => (x.1, -conj x.2)) _ (Function.Involutive.injective fun x => by simp) x
theorem ArchimedeanParameterRules.neg_conj_mem_of_wa (h : IsWeaklyAutomorphic γ) (hx : x ∈ Φ γ) : (x.1, -conj x.2) ∈ Φ γ := by rwa [← Multiset.count_pos, F.mir h, Multiset.count_pos]
theorem ArchimedeanParameterRules.neg (h : IsWeaklyAutomorphic γ) (hx : x ∈ Φ γ) : -x ∈ Φ (cj γ) := F.dual γ h ▸ Multiset.mem_map_of_mem _ hx
theorem ArchimedeanParameterRules.forced (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (hx : x ∈ Φ δ) (x1 : 1 / 4 ≤ x.2.re) {S β H U} (m : HasMeromorphicFactorization S β H U) (e : β =ᶠ[cofinite] IR GaussianRationalField (tn γ (cj δ))) :
    ((Φ γ).count x : ℕ∞) ≤ analyticOrderAt H (2 * x.2.re : ℝ) := by
  obtain ⟨S', H', U', m', o⟩ := F.zero γ _ h (weaklyAutomorphic_conj h')
  have := abs_lt.1 ((F.ht δ h').2 x hx)
  rw [(ordersIndependentOmittedPlaces_holds ℚ _ _ _ _ _ _ _ _ m m' e _ (by rw [ofReal_re]; linarith)).1 (by rw [ofReal_re]; linarith), ← F.mir h]
  refine le_trans (Nat.cast_le.2 (le_count _ (F.neg h' hx) ?_)) (o _ (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith))
  rw [← Complex.add_conj]
  exact Prod.ext (by simp) (by simp [add_comm])
include mv
theorem ArchimedeanParameterRules.quarter (h : IsWeaklyAutomorphic γ) (hx : x ∈ Φ γ) : |x.2.re| ≤ 1 / 4 := by
  have key : ∀ x ∈ Φ γ, x.2.re ≤ 1 / 4 := fun x hx => not_lt.1 fun l => by
    obtain ⟨S, H, U, m, nz⟩ := riemannHypothesisIsobaric_holds _ (mv.ir.down _ (mv.ir.up _ (weaklyAutomorphic_tensorSystem mv.2.2 h (weaklyAutomorphic_conj h))))
    have := F.forced h h hx l.le m .rfl
    rw [analyticOrderAt_eq_zero.2 (.inr (nz _ (by rw [ofReal_re]; linarith)))] at this
    simp [hx] at this
  exact abs_le.2 ⟨by have := key _ (F.neg_conj_mem_of_wa h hx); simp only [neg_re, conj_re] at this; linarith, key x hx⟩
theorem ArchimedeanParameterRules.count (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) (x0 : 0 < x.2.re) (x1 : x.2.re < 1 / 2) : (Φ (tn γ δ)).count x = (tR (Φ γ) (Φ δ)).count x := by
  have w := weaklyAutomorphic_tensorSystem mv.2.2 h h'
  refine s_count _ _ x ⟨(F.ht _ w).1, fun y hy => ((F.ht _ w).2 y hy).le⟩ ⟨?_, fun y hy => ?_⟩ ?_ x0 x1
  · conv_rhs => rw [← (F.ht γ h).1, ← (F.ht δ h').1]
    simp [tR, Multiset.map_bind, Multiset.bind_map, add_comm]
  · obtain ⟨a, ha, hy⟩ := Multiset.mem_bind.1 hy
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
    exact (abs_add_le a.2.re b.2.re).trans (by linarith [F.quarter mv h ha, F.quarter mv h' hb])
  · obtain ⟨L, l, e⟩ := s_ExactTransfers_St_hlP ℚ mv.2.2 γ δ _ _ (F.inf γ h) (F.inf δ h')
    rw [congrFun ((exact_transfers_aux_one ℚ).1 _ _ _ _ (F.inf _ w) l .rfl) (Rat.castHom ℂ), e addI, tR, Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun a _ => ?_
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => by simp [rA_complex_eq]; ring
theorem ArchimedeanParameterRules.flat (no : ∀ γ, IsWeaklyAutomorphic γ → ∀ x ∈ Φ γ, x.2.re ≠ 1 / 4) (h : IsWeaklyAutomorphic γ) (hx : x ∈ Φ γ) : x.2.re = 0 := by
  have key : ∀ n : ℕ, ∀ γ, IsWeaklyAutomorphic γ → ∀ x ∈ Φ γ, 2 ^ n * x.2.re < 1 / 4 := fun n => by
    have z : ∀ γ, IsWeaklyAutomorphic γ → ∀ x ∈ Φ γ, x.2.re < 1 / 4 := fun γ h x hx => (abs_le.1 (F.quarter mv h hx)).2.lt_of_ne (no γ h x hx)
    induction n with
    | zero => simpa using z
    | succ n ih =>
      intro γ h x hx
      rcases le_or_gt x.2.re 0 with l | l
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) l).trans_lt (by norm_num)
      have := ih _ (weaklyAutomorphic_tensorSystem mv.2.2 h (weaklyAutomorphic_conj h)) (0, (2 * x.2.re : ℝ)) (by
        rw [← Multiset.count_pos, F.count mv h (weaklyAutomorphic_conj h) (by simpa using l) (by rw [ofReal_re]; linarith [z γ h x hx])]
        refine (Multiset.count_pos.2 hx).trans_le (le_count _ (F.neg h (F.neg_conj_mem_of_wa h hx)) ?_)
        rw [← Complex.add_conj]
        exact Prod.ext (by simp) (by simp))
      rwa [pow_succ, mul_assoc]
  have le : ∀ x ∈ Φ γ, x.2.re ≤ 0 := fun x hx => not_lt.1 fun l => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / 4 / x.2.re) (one_lt_two (α := ℝ))
    exact (key n γ h x hx).not_gt ((div_lt_iff₀ l).1 hn)
  exact (le x hx).antisymm (by simpa using le _ (F.neg_conj_mem_of_wa h hx))

theorem ArchimedeanParameterRules.infinityType_rat_gaussian (no : ∀ γ, IsWeaklyAutomorphic γ → ∀ x ∈ Φ γ, x.2.re ≠ 1 / 4) : HalfIntegralAtInfinity ℚ ∧ HalfIntegralAtInfinity GaussianRationalField := by
  suffices h : HalfIntegralAtInfinity ℚ from ⟨h, s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ GaussianRationalField mv.2.1 h⟩
  intro f hf τ
  have := s_Ra_adelesLocallyCompact ℚ
  have hE : Eigen f := hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨g, l, s, i⟩ : ∃ (g : Form ℚ) (l : _), (∀ᶠ w in cofinite, ∃ a, Sat w f.φ a ∧ Sat w g.φ a) ∧ HasInfinitesimalCharacter τ g.φ l := by
    rcases (s_CayleyRelation_St_exE ℚ τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, p1, p2, -⟩ := (s_PoincareParseval_St_pcI ℚ _ τ rfl).1 e
      obtain ⟨v, l, ⟨h, h1, -⟩, h2⟩ := s_GlobalArchimedeanVectors_St_vec ℚ ℝ P f p1 hE
      exact ⟨_, l, h1, (p2 _ _ _).2 h2⟩
    · obtain ⟨P, p1, p2, -⟩ := (s_PoincareParseval_St_pcI ℚ _ τ rfl).2 e e1 e2
      obtain ⟨v, l, ⟨h, h1, -⟩, h2⟩ := s_GlobalArchimedeanVectors_St_vec ℚ ℂ P f p1 hE
      exact ⟨_, l, h1, (p2 _ _ _).2 h2⟩
  refine ⟨g, l, s, i, fun z hz => ?_⟩
  have w := LocalInverseRoots.wa (unr ℚ) (has_one hE)
  obtain ⟨L, hL, e⟩ := (exact_transfers_aux_one ℚ).2.2.2.1 g (FunctorialLifts₂.sat f) (s.mono fun v ⟨a, x, y⟩ => by rwa [FunctorialLifts₂.sat_eq x])
  rw [e τ l i, (exact_transfers_aux_one ℚ).1 _ _ _ _ hL (F.inf _ w) .rfl] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact ⟨x.1, by simp [rA_complex_eq, F.flat mv no w hx]; ring⟩

end GeneralLinearForms.NoTransfers
