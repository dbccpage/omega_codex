import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolePushforward
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

lemma hasSum_push {β γ : Type*} {F : β → ℂ} {G : γ → ℂ} {s : ℂ} (φ : β → γ) (hF : HasSum F s)
    (h : ∀ c, ∃ t : Finset β, (∀ b ∈ t, φ b = c) ∧ (∀ b, φ b = c → b ∉ t → F b = 0) ∧ G c = ∑ b ∈ t, F b) :
    HasSum G s := by
  have h1 := hF.tsum_fiberwise φ
  have e : G = fun c => ∑' b : ↑(φ ⁻¹' {c}), F b := by
    funext c
    obtain ⟨t, ht, h0, hG⟩ := h c
    have key : HasSum (F ∘ ((↑) : φ ⁻¹' {c} → β)) (G c) := by
      rw [hasSum_subtype_iff_indicator, hG]
      have e2 : ∑ b ∈ t, F b = ∑ b ∈ t, (φ ⁻¹' {c}).indicator F b :=
        Finset.sum_congr rfl fun b hb => (Set.indicator_of_mem (show b ∈ φ ⁻¹' {c} from ht b hb) F).symm
      rw [e2]
      apply hasSum_sum_of_ne_finset_zero
      intro b hb
      by_cases hc : b ∈ φ ⁻¹' {c}
      · rw [Set.indicator_of_mem hc]
        exact h0 b hc (fun hbt => hb hbt)
      · exact Set.indicator_of_notMem hc F
    exact key.tsum_eq.symm
  rw [e]
  exact h1

section
variable {k : Type} [Field k] [NumberField k] {k' : Type} [Field k'] [NumberField k'] [Algebra k k']

def E (γ : Sys k) (x : ℝ) (v : Pl k) (m : ℕ) : ℂ :=
  ((γ v).map (· ^ m)).sum * (Real.log (q v) : ℂ) * (((q v ^ m : ℝ) ^ (-x) : ℝ) : ℂ)

variable (k k') in
def phi (hf : ∀ w : Pl k', 0 < w.asIdeal.inertiaDeg (𝓞 k)) (b : PlaceExponentPair k') : PlaceExponentPair k :=
  (b.1.under (𝓞 k), (⟨b.1.asIdeal.inertiaDeg (𝓞 k) * b.2, Nat.mul_pos (hf b.1) b.2.pos⟩ : ℕ+))

lemma phi_eq (hf : ∀ w : Pl k', 0 < w.asIdeal.inertiaDeg (𝓞 k)) (b : PlaceExponentPair k') (v : Pl k) (m : ℕ+) :
    phi k k' hf b = (v, m) ↔ b.1.under (𝓞 k) = v ∧ b.1.asIdeal.inertiaDeg (𝓞 k) * (b.2 : ℕ) = m := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg (fun p : PlaceExponentPair k => ((p.2 : ℕ+) : ℕ)) h⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (PNat.eq h2)

lemma src_zero (S : Finset (Pl k)) (S' : Finset (Pl k')) (hO : Over S S') (γ : Sys k) (x : ℝ) (b : PlaceExponentPair k')
    (h : b.1.under (𝓞 k) ∈ S) : lw S' (ps 1 (res k' γ)) b * ((Qp b ^ (-x) : ℝ) : ℂ) = 0 := by
  have hw : b.1 ∈ S' := (hO b.1).2 h
  simp only [lw, if_pos hw, zero_mul]

lemma src_ne (S : Finset (Pl k)) (S' : Finset (Pl k')) (hO : Over S S') (γ : Sys k) (x : ℝ) (w : Pl k') (j : ℕ+)
    (hq : q w = q (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k)) (h : w.under (𝓞 k) ∉ S) :
    lw S' (ps 1 (res k' γ)) (w, j) * ((Qp (w, j) ^ (-x) : ℝ) : ℂ) =
      (w.asIdeal.inertiaDeg (𝓞 k) : ℂ) * E γ x (w.under (𝓞 k)) (w.asIdeal.inertiaDeg (𝓞 k) * j) := by
  have hw : w ∉ S' := fun hw => h ((hO w).1 hw)
  simp only [lw, if_neg hw, ps, res, Qp, E, Multiset.map_map, Function.comp_def]
  rw [hq, Real.log_pow, ← pow_mul]
  simp only [one_mul, ← pow_mul]
  push_cast
  ring

lemma tgt_zero (S : Finset (Pl k)) (f : PlaceExponentPair k → ℂ) (x : ℝ) (p : PlaceExponentPair k) (h : p.1 ∈ S) :
    lw S f p * ((Qp p ^ (-x) : ℝ) : ℂ) = 0 := by
  simp only [lw, if_pos h, zero_mul]

lemma tgt_ne (S : Finset (Pl k)) (γ : Sys k) (κ : Pl k → ℂ) (x : ℝ) (v : Pl k) (m : ℕ+) (h : v ∉ S) :
    lw S (ps 1 (dbl γ κ)) (v, m) * ((Qp (v, m) ^ (-x) : ℝ) : ℂ) = (1 + κ v ^ (m : ℕ)) * E γ x v m := by
  simp only [lw, if_neg h, ps, dbl, tw, Qp, E, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, mul_pow, one_mul, Multiset.sum_map_mul_right]
  ring

end

end GeneralLinearForms.Proofs₂.PolePushforward
