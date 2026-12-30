import Gln.AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.OneRow
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelCutOperator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.OneRowCutoff

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem step (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (Mt : MatApi (Ad k) n) {c : k} {S : Finset (Pl k)} {M₀ : (Ad k)ˣ} {l₀ l : ℕ} {μ : G k n →₀ ℂ} {M : (Ad k)ˣ}
    {U : Set (G k n)} (l0l : l₀ ≤ l) (ln : l + 1 < n) (D : UnipotentCutoffData c S M₀ l₀ l μ M U) (ν : G k n →₀ ℂ) (M' : (Ad k)ˣ) (m1 : IsModulus₂ S M')
    (m2 : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) (m3 : ∀ y ∈ ν.support, IsTrivialOffPlaces S y ∧ ∃ x, y = RankinSelbergDefinitions.col (l + 1) x)
    (m4 : ∀ F : G k n → ℂ, Lev S M F → Lev S M' (act ν F) ∧ ∀ g x, IsTrivialOffPlaces S g → IsUnipotentFromRow (l + 1) g → Ofs S x → (IsPartialWhittakerType c S (l + 1) F → act ν F (g * x) = 0) ∧
      ∀ p ≤ l, IsPartialWhittakerType c S p F → act ν F (g * x) = if IsRowCongruentToBasisVector S M l g then F (g * x) else 0) :
    ∃ U', UnipotentCutoffData (n := n) c S M₀ l₀ (l + 1) (cv ν μ) M' U' := by
  have hl : l < n := by omega
  have red : ∀ Λ : G k n → ℂ, Lev S M₀ Λ → ∀ e h x : G k n, Near S 0 M e → Ofs S x → act μ Λ (h * e * x) = act μ Λ (h * x) := by
    intro Λ hΛ e h x he hx
    rw [mul_assoc, comm C (on_near he) hx, ← mul_assoc]; exact D.lev Λ hΛ e _ he
  refine ⟨{η | ∃ η' ∈ U, ∃ e, Near S 0 M e ∧ IsIdentityOffRowSegment l e ∧ η = η' * e}, ?_⟩
  refine { md := m1, le := fun v => (m2 v).trans (D.le v), lt := fun v hv => (m2 v).trans_lt (D.lt v hv), supp := ?_, near := ?_,
           dec := ?_, lev := ?_, zero := ?_, val := ?_ }
  · intro w hw
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset_mul hw
    obtain ⟨o1, x, rfl⟩ := m3 y hy
    obtain ⟨o2, u2⟩ := D.supp z hz
    exact ⟨on_mul o1 o2, (Mt.z0 _).1.2 ((Mt.qs 0).2.1 _ _ ((Mt.z0 _).1.1 (Mt.col (l + 1) x x).1.1) ((Mt.z0 _).1.1 u2))⟩
  · rintro η ⟨η', hU, e, he, hs, rfl⟩
    exact ⟨near_mul C (D.near η' hU).1 (near_mono he D.le), blk hs ⟨l, hl⟩ rfl (D.near η' hU).2⟩
  · intro η hn' hq
    have hn : Near S 0 M η := near_mono hn' m2
    obtain ⟨e, h, he, hs, qh, -, eq⟩ := split B C hl D.lt (on_near hn) hq (rowCongruent_of_near l hn)
    have hh : Near S 0 M h := by
      rw [show h = η * e⁻¹ from eq_mul_inv_of_mul_eq eq.symm]; exact near_mul C hn (near_inv C he)
    obtain ⟨b, η', hU, qb, nb, e2⟩ := D.dec h hh qh
    exact ⟨b, η' * e, ⟨η', hU, e, he, hs, rfl⟩, qb, nb, by rw [eq, e2, mul_assoc]⟩
  · intro Λ hΛ
    rw [act_convolution_eq_comp]; exact (m4 _ (D.lev Λ hΛ)).1
  · intro Λ g x p hΛ hg hq hx l0p hp hT
    obtain ⟨z1, z2⟩ := (m4 _ (D.lev Λ hΛ)).2 g x hg hq hx
    rw [act_convolution_eq_comp]
    rcases Nat.lt_or_ge l p with h | h
    · obtain rfl : p = l + 1 := by omega
      exact z1 (equivarianceType_act μ hT)
    · rw [z2 p h (equivarianceType_act μ hT)]
      split_ifs with hr
      · obtain ⟨e, h', he, hs, qh, oh, eq⟩ := split B C hl D.lt hg hq hr
        rw [eq, red Λ hΛ e h' x he hx]; exact D.zero Λ h' x p hΛ oh qh hx l0p h hT
      · rfl
  · intro Λ g x hΛ hg hq hx hT
    have E := ((m4 _ (D.lev Λ hΛ)).2 g x hg hq hx).2 0 (Nat.zero_le _) (equivarianceType_act μ hT)
    rw [act_convolution_eq_comp, E]
    constructor
    · rintro b η ⟨η', hU, e, he, hs, rfl⟩ qb hgb
      have qh : IsUnipotentFromRow l (b * η') := (Mt.qs l).2.1 _ _ (mirabolic_mono l0l qb) (mirabolic_of_identity_outside_block (D.near η' hU).2)
      have eq : g = b * η' * e := by rw [hgb, mul_assoc]
      have oh : IsTrivialOffPlaces S (b * η') := by
        rw [show b * η' = g * e⁻¹ from eq_mul_inv_of_mul_eq eq.symm]; exact on_mul hg (on_inv (on_near he))
      have hr : IsRowCongruentToBasisVector S M l g := fun v hv a b' ha hb' => by
        have : g.val a b' = e.val a b' := by rw [eq]; exact row_of hs a ha qh b' (by rw [Fin.le_def]; omega)
        show ‖pv v (g.val a b') - _‖ ≤ _
        rw [this]; exact rowCongruent_of_near l he v hv a b' ha hb'
      rw [if_pos hr, eq, red Λ hΛ e _ x he hx]
      exact (D.val Λ _ x hΛ oh qh hx hT).1 b η' hU qb rfl
    · intro hno
      split_ifs with hr
      · obtain ⟨e, h', he, hs, qh, oh, eq⟩ := split B C hl D.lt hg hq hr
        rw [eq, red Λ hΛ e h' x he hx]
        exact (D.val Λ h' x hΛ oh qh hx hT).2 fun b η' hU qb hh => hno b (η' * e) ⟨η', hU, e, he, hs, rfl⟩ qb (by rw [eq, hh, mul_assoc])
      · rfl

theorem base (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (h0 : IsModulus₂ S M) (hl : ∀ v ∈ S, ‖pv v M.val‖ < 1) :
    UnipotentCutoffData (n := n) c S M 0 0 (Finsupp.single 1 1) M {1} := by
  refine ⟨h0, fun v => le_rfl, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have : y = 1 := by
      have := Finsupp.support_single_subset hy
      simpa using this
    subst this
    exact ⟨⟨map_one _, fun v _ => map_one _⟩, fun a b _ => by simp [Matrix.one_apply]⟩
  · intro η hη
    rw [Set.mem_singleton_iff] at hη; subst hη
    exact ⟨EisensteinCutoff.near_one _ _, fun a b _ => by simp [Matrix.one_apply]⟩
  · intro η h1 h2
    exact ⟨η, 1, rfl, h2, h1, (mul_one _).symm⟩
  · intro Λ hΛ
    rw [EisensteinCutoff.act_one]; exact hΛ
  · intro Λ g x p _ _ _ _ h1 h2
    omega
  · intro Λ g x _ _ hg _ _
    rw [EisensteinCutoff.act_one]
    refine ⟨fun b η hη _ h => ?_, fun h => ?_⟩
    · rw [Set.mem_singleton_iff] at hη; subst hη
      rw [h, mul_one]
    · exact absurd (mul_one g).symm (h g 1 rfl hg)

theorem isModulus_pow {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (j : ℕ) : IsModulus₂ S (M ^ j) := by
  refine ⟨by rw [Units.val_pow_eq_pow_val, map_pow, h.1, one_pow], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v)
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → LevelCuts.SingleColumnCutOperator → LevelCuts.St_cut := by
  intro _ hb hB k _ _ m S M hD
  obtain ⟨D₀, hD₀⟩ := hb.dif k
  have lt : ∀ v ∈ S, ‖pv v M.val‖ < 1 := fun v hv => by
    have h1 := hD.2.2 D₀ hD₀ v hv
    have h2 : ‖pv v (D₀⁻¹).val‖ ≤ 1 := hD₀.2.1 v
    have h3 : ‖pv v D₀.val‖ * ‖pv v (D₀⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    have h4 : 0 ≤ ‖pv v M.val‖ := norm_nonneg _
    have h5 : 0 ≤ ‖pv v D₀.val‖ := norm_nonneg _
    nlinarith
  have key : ∀ l, l < m + 1 → ∃ μ U, UnipotentCutoffData (n := m + 1) 1 S M 0 l μ (M ^ 5 ^ l) U := by
    intro l
    induction l with
    | zero => intro _; exact ⟨_, _, by simpa using base (n := m + 1) 1 S M hD.2.1 lt⟩
    | succ l ih =>
      intro hl
      obtain ⟨μ, U, D⟩ := ih (by omega)
      obtain ⟨ν, m3, m4⟩ := hB k (m + 1) S (M ^ 5 ^ l) l hl
        ⟨hD.1, D.md, fun D' hD' v hv => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (D.le v) (norm_nonneg _)) (hD.2.2 D' hD' v hv)⟩
      obtain ⟨U', D'⟩ := step (hb.bas k) (hb.cmp k (m + 1)) (hb.mat (Ad k) (m + 1)) (Nat.zero_le l) hl D ν ((M ^ 5 ^ l) ^ 5) (isModulus_pow D.md 5)
        (fun v => by
          rw [Units.val_pow_eq_pow_val (M ^ 5 ^ l) 5, map_pow, norm_pow]
          exact pow_le_of_le_one (norm_nonneg _) (D.md.2.1 v) (by norm_num)) m3 m4
      rw [← pow_mul, ← pow_succ] at D'
      exact ⟨_, _, D'⟩
  obtain ⟨μ, U, D⟩ := key m (by omega)
  exact ⟨μ, U, D, D.md, D.supp, fun η h => (D.near η h).1, D.dec, fun Λ hΛ => ⟨D.lev Λ hΛ, fun g x hg hq hx =>
    ⟨fun p h1 h2 hT => D.zero Λ g x p hΛ hg hq hx h1 h2 hT, fun hT => D.val Λ g x hΛ hg hq hx hT⟩⟩⟩

end GeneralLinearForms.Proofs₂.LevelCutOperator
