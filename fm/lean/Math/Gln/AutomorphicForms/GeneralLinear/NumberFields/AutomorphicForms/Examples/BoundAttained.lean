import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SharpBoundStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions

theorem hecke_eigen_sy {n N : ℕ} (χ : DirichletCharacter ℂ N) {m : ℕ} (hm : m ≠ 0) {ψ : GL (Fin (n + 1)) ℝ → ℂ} {c : ℂ} (h : Tm χ m ψ = fun x => c * ψ x) (g) :
    Tm χ m (LaplaceEigenvalues.sy ψ) g = c * LaplaceEigenvalues.sy ψ g := by
  have e (x) : Tm χ m (ClassicalHecke.pl ψ) x = c * ClassicalHecke.pl ψ x := by
    rw [(s_ClassicalHecke_St_tmL n N χ m).2 hm, h, ClassicalHecke.pl, ClassicalHecke.pl]; split_ifs <;> simp
  change _ = c * (ClassicalHecke.pl ψ g + ClassicalHecke.pl ψ (g * LaplaceEigenvalues.ep))
  rw [mul_add, ← e, ← e, Tm, Tm, Tm, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun C _ => ?_)
  rw [← mul_add, ← mul_assoc]; rfl

theorem s_attained (h24 : St_field) (l6 : Least.St_one) (l8 : Least.St_sa) (l9 : Least.CharacterParityCorrespondence) (l11 : Least.St_sum) (l15 : Least.St_conj) : St_attained := fun t m hm => by
  have := s_Ra_adelesLocallyCompact ℚ
  have B := (l15 t).1 m hm
  obtain ⟨E, _, _, _, r, ir, re⟩ := h24 (m + 1) m.succ_pos
  obtain ⟨x, hx⟩ := B.data E r 0 ir fun τ c hc => by
    have : c = 1 := AlgEquiv.ext fun y => τ.injective ((hc y).trans (DFunLike.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ)) y))
    simp [this]
  have S := (B.system x).2 ⟨E, _, _, ‹_›, r, ir, hx⟩
  obtain ⟨F, X, ⟨sp, l, s0, f, β, pa⟩, -⟩ := (l11.2 m hm _ x).1 S
  obtain ⟨χ, d⟩ := S.char
  have n0 := x.pos.ne'
  have dv : X.f ∣ x.f := f ▸ dvd_rfl
  obtain ⟨Φ, hΦ, ne⟩ : ∃ Φ ∈ X.V x.f, Φ ≠ 0 := by
    by_contra! h
    have := (((l6.2 m F X hm).2 _ pa).2 sp _ n0).1 dv
    rw [f, Nat.div_self x.pos, (classical_hecke_aux_three.2.2.2 _).1, Set.finrank, Submodule.span_eq_bot.2 h, finrank_bot] at this
    exact zero_ne_one this
  obtain ⟨M, -, hM⟩ := (s_TwistsAndSmoothing_St_lvN ℚ _ n0).1
  obtain ⟨a, pc, -⟩ := (l9.2 m F X hm sp (l ▸ s0) _ n0 dv).2.2 Φ hΦ
  replace a := l ▸ a M hM
  replace pc := (pc ne χ).2 (β ▸ d)
  have lc : ClassicalHecke.IsLevelFunctionWithCharacter χ M Φ := ⟨n0, hM, a.cu.1, a.lev, pc⟩
  have ma := ((l9.1 m hm _ n0 χ M _ X.er _ hM (Multiset.card_replicate ..)).1.mapsTo ⟨a, pc⟩).resolve_left fun z => ne ((l8 m hm _ χ M _ X.er Φ lc).2 a.cont z)
  refine ⟨_, χ, _, ma, ⟨m.succ_pos, n0, ma.2.1.2.2.1, ?_⟩, fun p hp nd => ?_⟩
  · simpa [laplaceEigenvalue] using s_LaplaceEigenvalues_St_omI _ _ _ ma.2.1.2.2.2
  · obtain ⟨v, hv⟩ := s_ClassicalHecke_St_q3a.1 p hp
    obtain ⟨w, fu⟩ := X.full
    obtain ⟨c0, b⟩ := X.names.2.2 p v hv
    have z : X.𝔠 v = 0 := by rw [← c0, f, Nat.factorization_eq_zero_of_not_dvd nd]
    have fx := hΦ.2.2 p v hv
    rw [← f, c0] at fx
    have sat : Sat v Φ (X.b v) := ((fu.place v).hecke Φ (hΦ.1.resolve_left ne) fx).1 z
    exact ⟨_, fun j => ⟨pow_ne_zero _ hp.ne_zero, Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 nd), hecke_eigen_sy χ (pow_ne_zero _ hp.ne_zero)
      (hecke_prime_power_satake_action m _ χ _ X.er M Φ p j v _ lc hp hv nd sat (by rw [← b, β]; exact (S.roots p hp).1))⟩⟩

end GeneralLinearForms.Examples₂
