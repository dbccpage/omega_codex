import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.WeilGroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.SatakeLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents

open NumberField Filter Complex RamanujanSelberg Matrix
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

namespace Infty
theorem eW_pow_eq_eW_mul (ζ : ℂ) (k : ℕ) : eW ζ ^ k = eW (k * ζ) := by
  rw [eW, eW, ← map_pow]
  exact congrArg _ (Units.ext (by simp [expUnit₃, Complex.exp_nat_mul]))

theorem roots_eq {d : ℕ} (U : UnitaryMatrixGroup₂ d) (l : Multiset ℂ) (ζ : ℂ) (h : ∀ k : ℕ, (U ^ k).val.trace = tx l (k * ζ)) : U.val.charpoly.roots = l.map (LanglandsGroupStatements.ex · ζ) :=
  Local.Rules.ps_inj fun k => by
    rw [FunctorialLifts₂.ps, uni_pow, h, FunctorialLifts₂.ps, tx, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => s_ex.pow z ζ k)
end Infty
open Infty

theorem s_infty : St_infty := by
  intro A ok K _ _ N _ _ _ _ D m r γ oδ wa oγ ex l l' hl hl' τ ζ
  have no : ∀ ζ, ¬ Outer (eW ζ) := fun ζ => (s_weil.1 _).2 ⟨ζ, rfl⟩
  have id : ∀ ζ, ac (eW ζ) = RingHom.id ℂ := fun ζ => ite_eq_right (no ζ)
  obtain ⟨G, hG⟩ := (ex τ (eW ζ)).1 fun o => (no ζ o).elim
  have one : G.right = 1 := AlgEquiv.ext fun y => τ.injective (by rw [hG.1, id]; rfl)
  obtain ⟨U, σ⟩ := G
  obtain rfl : σ = 1 := one
  change D.ValueInf A τ (eW ζ) (inl U) at hG
  have c : ∀ i x (k : ℕ), (U i x ^ k).val.trace = A (τ.comp (D.em i x)) (D.δ i) (eW ζ ^ k) := fun i x k => by
    refine .trans ?_ (hG.2 i x k (by simp))
    rw [cycleEntryTrace, ← map_pow]
    rfl
  refine ⟨U, fun i x => roots_eq _ _ _ fun k => ?_, roots_eq _ _ _ fun k => ?_⟩
  · rw [c, eW_pow_eq_eW_mul]
    exact (ok _ _ _ ((s_lr _ (Descent.unr _)).sat _ _ (D.has i)).1 (oδ i)).2 _ _ (hl i)
  · rw [← map_pow, ← map_pow, ← (ex τ (eW (k * ζ))).2 (inl (U ^ k)) ⟨fun y => by rw [id]; rfl, fun i x j _ => ?_⟩]
    · exact (ok _ _ _ wa oγ).2 _ _ hl'
    · beta_reduce
      rw [← eW_pow_eq_eW_mul, ← pow_mul, ← c, cycleEntryTrace, ← map_pow, ← pow_mul]
      rfl

end GeneralLinearForms.GoodFieldModel
