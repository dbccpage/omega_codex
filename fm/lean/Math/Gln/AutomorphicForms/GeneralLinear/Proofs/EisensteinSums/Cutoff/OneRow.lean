import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.RowSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRowCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def cv {H : Type} [Group H] (ν μ : H →₀ ℂ) : H →₀ ℂ := ν.sum fun y a => μ.sum fun z b => Finsupp.single (y * z) (a * b)

theorem act_convolution_eq_comp {H : Type} [Group H] (ν μ : H →₀ ℂ) (Λ : H → ℂ) : act (cv ν μ) Λ = act ν (act μ Λ) := by
  funext g
  unfold act cv
  rw [Finsupp.sum_sum_index (by simp) (by intros; ring)]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [Finsupp.sum_sum_index (by simp) (by intros; ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [Finsupp.sum_single_index (by simp), ← mul_assoc g y z]; ring

theorem support_convolution_subset_mul {H : Type} [Group H] {ν μ : H →₀ ℂ} {w : H} (hw : w ∈ (cv ν μ).support) :
    ∃ y ∈ ν.support, ∃ z ∈ μ.support, w = y * z := by
  have h1 := Finsupp.support_sum hw
  rw [Finset.mem_biUnion] at h1
  obtain ⟨y, hy, h2⟩ := h1
  have h3 := Finsupp.support_sum h2
  rw [Finset.mem_biUnion] at h3
  obtain ⟨z, hz, h4⟩ := h3
  exact ⟨y, hy, z, hz, Finset.mem_singleton.1 (Finsupp.support_single_subset h4)⟩

theorem equivarianceType_act {c : k} {S : Finset (Pl k)} {p : ℕ} {Λ : G k n → ℂ} (μ : G k n →₀ ℂ) (h : IsPartialWhittakerType c S p Λ) : IsPartialWhittakerType c S p (act μ Λ) := by
  intro y g hy hS
  unfold act
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [mul_assoc y g z, h y _ hy hS]; ring

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → CutoffSingleStep → CutoffDataInductionStep := by
  intro hb hc hm hB k _ _ n c S M₀ l₀ l μ M U c0 l0l ln Sne D
  obtain ⟨ν, M', m1, m2, m3, m4⟩ := hB k n c S M l c0 ln Sne D.md D.lt
  have B := hb k
  have C := hc k n
  have Mt := hm (Ad k) n
  have hl : l < n := by omega
  have red : ∀ Λ : G k n → ℂ, Lev S M₀ Λ → ∀ e h x : G k n, Near S 0 M e → Ofs S x → act μ Λ (h * e * x) = act μ Λ (h * x) := by
    intro Λ hΛ e h x he hx
    rw [mul_assoc, comm C (on_near he) hx, ← mul_assoc]; exact D.lev Λ hΛ e _ he
  refine ⟨cv ν μ, M', {η | ∃ η' ∈ U, ∃ e, Near S 0 M e ∧ IsIdentityOffRowSegment l e ∧ η = η' * e}, ?_⟩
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

end GeneralLinearForms.Proofs₂.OneRowCutoff
