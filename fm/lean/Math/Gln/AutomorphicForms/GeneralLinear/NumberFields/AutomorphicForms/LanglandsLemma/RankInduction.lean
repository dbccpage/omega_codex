import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.FullConstantTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RankInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem consN {k : Type} [Field k] [NumberField k] (f : Form k) (y : ℝ) (Y : RealIsobaricSum k) : ∃ Y' : RealIsobaricSum k, ∀ v (b a : Multiset ℂ),
    Sat v f.φ b → Y.HasIsobaricSatakeParameters v a → Y'.HasIsobaricSatakeParameters v (b.map (· * ((q v ^ (-y) : ℝ) : ℂ)) + a) := by
  refine ⟨⟨Y.r + 1, vecCons f Y.f, vecCons y Y.x⟩, ?_⟩
  rintro v b a hb ⟨β, hβ, rfl⟩
  have key : ∀ (f f' : Form k) (x x' : Multiset ℂ), f' = f → x' = x → Sat v f.φ x → Sat v f'.φ x' := by
    rintro _ _ _ _ rfl rfl h; exact h
  have h1 : ∀ j : Fin (Y.r + 1), Sat v (vecCons f Y.f j).φ (vecCons b β j) :=
    Fin.forall_fin_succ.2 ⟨key _ _ _ _ (cons_val_zero f Y.f) (cons_val_zero b β) hb,
      fun j => key _ _ _ _ (cons_val_succ f Y.f j) (cons_val_succ b β j) (hβ j)⟩
  have h2 := Fin.sum_univ_succ fun j : Fin (Y.r + 1) => (vecCons b β j).map fun z : ℂ => z * ((q v ^ (-vecCons y Y.x j) : ℝ) : ℂ)
  simp only [cons_val_zero, cons_val_succ] at h2
  exact ⟨vecCons b β, h1, h2.symm⟩

theorem langlandsIsobaricLemma_of_rank_induction : ConverseTheoremPreliminaries.St_base → ConstantTermScalarEigenfunction → ShiftedCuspFormSplitting → LanglandsIsobaricLemma := by
  intro hb hup hdn k _ _ n
  have : AdeleTopologyProperties k := hb.adl k
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a Φ hE
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, hE.2.2.2.mono fun v hv => ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩⟩
    exact (Multiset.card_eq_zero.1 hv.1).trans (Fin.sum_univ_zero _).symm
  · obtain ⟨i, hi0, hi1, hle, hmin⟩ : ∃ i, 0 < i ∧ ct i Φ ≠ 0 ∧ i ≤ n ∧ ∀ i', 0 < i' → i' < i → ct i' Φ = 0 := by
      have hn' : 0 < n ∧ ct n Φ ≠ 0 := ⟨hn, by rw [constantTerm_full_eq_self]; exact hE.1⟩
      have hex : ∃ i, 0 < i ∧ ct i Φ ≠ 0 := ⟨n, hn'⟩
      exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, Nat.find_min' hex hn',
        fun i' h0 hlt => by_contra fun hc => Nat.find_min hex hlt ⟨h0, hc⟩⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨Θ, r, z, c, w, hw, hz, h1, hr, hP, hcu, hs⟩ := hup k i l a Φ hi0 hE hi1 hmin
    obtain ⟨f, y, b, a', Ψ, hΨ, hab⟩ := hdn k i l r z c w a Θ hi0 hw hz h1 hr hP hcu hs
    obtain ⟨Y, hY⟩ := ih l (by omega) a' Ψ hΨ
    obtain ⟨Y', hY'⟩ := consN f y Y
    refine ⟨Y', ?_⟩
    filter_upwards [hab, hY] with v hv hv'
    rw [hv.2]
    exact hY' v _ _ hv.1 hv'

end GeneralLinearForms.GodementJacquet.RankInduction
