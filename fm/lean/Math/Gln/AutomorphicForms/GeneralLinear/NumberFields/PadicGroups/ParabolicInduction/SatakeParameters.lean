import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParabolicInduction.SatakeUnramifiedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace SatakeLc
open BoundedParameterInverseRoots
theorem sum_join {n m m' : ℕ} (h : m + m' = n) (s : Fin m → ℂ) (s' : Fin m' → ℂ) : (∑ j, nu (join h s s' j) : CompletionLanglandsSubgroup t → ℂ) = ∑ j, nu (s j) + ∑ j, nu (s' j) := by
  simp only [sum_lo_hi h, join_lo, join_hi]
theorem principal [Footing] (H : Ctx L R a ε par) (S : St_split par) (n : ℕ) : ∀ π : Irr v n, (∃ x ≠ 0, Fixed π.ρ (KO v n) x) → Principal par π := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro π ⟨x, hx, f⟩
  rcases S n π with ⟨π₀, y, d, T⟩ | ⟨m, m', h, τ, τ', y, ⟨ℓ, ne, J⟩, e, -⟩
  · obtain ⟨x₀, b, c⟩ := twist_fixed T.absPow_neg ⟨x, hx, f⟩
    obtain ⟨γ, G⟩ := H.built.global.discrete _ d
    exact (base H d T (global H G b c)).1
  · obtain ⟨g, b⟩ := π.exists_apply_ne ne hx
    obtain ⟨s, l, B, c⟩ := ih m (by have := τ'.pos; omega) τ (down J f b).1
    obtain ⟨s', l', B', c'⟩ := ih m' (by have := τ.pos; omega) τ' (down J f b).2
    exact ⟨_, _, B.step B' J fun _ => π.exists_apply_ne ne, by rw [e, c, c', sum_join]⟩
theorem fixed [Footing] (H : Ctx L R a ε par) (S : St_split par) (n : ℕ) : ∀ π : Irr v n, (∀ g ∈ degreeZero t, par π g = n) → ∃ x ≠ 0, Fixed π.ρ (KO v n) x := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro π u
  have P := H.built.bijection
  rcases S n π with ⟨π₀, y, d, T⟩ | ⟨m, m', h, τ, τ', y, -, e, -⟩
  · exact (base H d T fun g hg => by simpa [P.twist _ _ _ T, nu_of_deg _ hg] using u g hg).2
  · beta_reduce at e
    have b {g} (hg : g ∈ degreeZero t) := norm_le H.set.place (P.parameter τ) hg
    have b' {g} (hg : g ∈ degreeZero t) := norm_le H.set.place (P.parameter τ') hg
    have f := ih m (by have := τ'.pos; omega) τ fun g hg => eq_of_add (b hg) (b' hg) (by rw [h, ← u g hg, e]; rfl)
    have f' := ih m' (by have := τ.pos; omega) τ' fun g hg => eq_of_add (b' hg) (b hg) (by rw [add_comm, add_comm m', h, ← u g hg, e]; rfl)
    obtain ⟨s, l, B, c⟩ := principal H S m τ f
    obtain ⟨s', l', B', c'⟩ := principal H S m' τ' f'
    obtain ⟨J, ℓ, hJ⟩ := (s_induced L n m m' h τ τ').1
    obtain ⟨x, hx, fx⟩ := up hJ f.choose_spec.2 f'.choose_spec.2 f.choose_spec.1 f'.choose_spec.1
    obtain ⟨σ, U, i, F, ne⟩ := (s_simple v).quotient n J x π.pos hx
    have hF (g z) : F.toLinearMap (U.toRepresentation g z) = σ.ρ g (F.toLinearMap z) := F.isIntertwining _ _ g z
    have fσ : Fixed σ.ρ (KO v n) (F ⟨x, i⟩) := Fixed.map (ρ := U.toRepresentation) (x := ⟨x, i⟩) (fun κ k => Subtype.ext (fx κ k)) _ hF
    have E : Eigenvalues U.toRepresentation (roots v (join h s s')) ⟨x, i⟩ :=
      .of_injective U.toSubmodule.subtype (fun _ _ => rfl) Subtype.val_injective ((B.step B' hJ.jacquet fun _ => hJ.exists_ne).eigen fx)
    obtain ⟨s₀, l₀, B₀, c₀⟩ := principal H S n σ ⟨_, ne, fσ⟩
    beta_reduce at c c' c₀
    rw [sum_nu_congr H.set.place ((B₀.eigen fσ).unique (E.map _ hF) ne (card_roots _) (card_roots _)), sum_join, ← c, ← c', ← e, P.injective, ← Irr.twist_zero] at c₀
    exact twist_fixed c₀ ⟨_, ne, fσ⟩
end SatakeLc
open SatakeLc BoundedParameterInverseRoots

theorem c_satake [Footing] (H : Ctx L R a ε par) (F : St_factors v t ε) (S : St_split par) : KeepsSatake par := fun n π => by
  have key (f : ∃ x ≠ 0, Fixed π.ρ (KO v n) x) : Set.finrank ℂ {x | Fixed π.ρ (KO v n) x} ≤ 1 ∧ ∃ β : Multiset ℂ, β.card = n ∧ (∀ β', π.Satake β' ↔ β' = β) ∧
      ∀ (g : CompletionLanglandsSubgroup t) (j : ℕ), WeilGroup.deg g.1.1 = primeDegreeK v * j → par π g = FunctorialLifts₂.ps j β := by
    obtain ⟨s, l, B, c⟩ := principal H S n π f
    refine ⟨B.finrank, roots v s, card_roots s, fun β => ⟨fun ⟨d, x, i, j, k⟩ => Eigenvalues.unique k (B.eigen j) i d (card_roots s), ?_⟩, fun g j e => ?_⟩
    · rintro rfl
      exact ⟨card_roots s, f.imp fun x i => ⟨i.1, i.2, B.eigen i.2⟩⟩
    · simp only [c, sum_nu H.set.place s e, zpow_natCast, FunctorialLifts₂.ps]
  refine ⟨⟨fun f g hg => ?_, fixed H S n π⟩, fun f => (key f).2.imp fun β b => (b.2.1 β).2 rfl, ?_, fun β => ⟨fun s => ?_, fun u => ?_⟩⟩
  · obtain ⟨β, b, -, c⟩ := (key f).2
    exact (c g 0 (hg.trans (by simp))).trans (by simp [FunctorialLifts₂.ps, b])
  · by_cases f : ∃ x ≠ 0, Fixed π.ρ (KO v n) x
    · exact (key f).1
    · rw [Set.finrank, (Submodule.span_eq_bot (s := {x | Fixed π.ρ (KO v n) x})).2 fun x i => by_contra fun j => f ⟨x, j, i⟩, finrank_bot]
      exact zero_le_one
  · obtain ⟨β', -, b, c⟩ := (key (s.2.imp fun x i => ⟨i.1, i.2.1⟩)).2
    exact (b β).1 s ▸ c
  · beta_reduce at u
    obtain ⟨β', -, b, c⟩ := (key (fixed H S n π fun g hg => by
      rw [u g 0 (hg.trans (by simp)), ← u 1 0 (deg_one.trans (by simp)), (((s_slopes H.set.place).1 _ _).1 (H.built.bijection.parameter π)).1])).2
    obtain ⟨g, -, d, -⟩ := exists_frobenius H.set.place
    refine (b β).2 (Rules.ps_inj fun j => ?_)
    have e : WeilGroup.deg (g ^ j).1.1 = primeDegreeK v * j := by rw [deg_pow, d, mul_comm]
    rw [← u _ j e, c _ j e]

end GeneralLinearForms.LocalBijection
