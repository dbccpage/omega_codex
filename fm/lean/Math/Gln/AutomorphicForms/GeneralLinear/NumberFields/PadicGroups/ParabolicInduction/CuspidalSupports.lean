import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.GenericSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace SupportsLc
theorem sum_eq (H : Ctx L R a ε par) (J : St_induce v) (C : St_cuspidal v) (M : St_mackey v) {n} {π : Irr v n} {S₀} (h : π.Support S₀) :
    ∀ (I : Adm v n) S, I.Product S → I.Subquotient π.toAdm → (S.map fun ρ => par ρ.2).sum = (S₀.map fun ρ => par ρ.2).sum := by
  induction h with
  | cusp ρ c =>
    intro I S b d
    obtain ⟨ρ', rfl, e⟩ := C _ I S ρ b c d
    simpa using (H.built.bijection.injective _ _).2 e
  | step h π τ τ' S₁ S₂ e _ _ i j =>
    intro I S b d
    obtain ⟨J₁, J₂, T₁, T₂, rfl, k₁, k₂, l₁, l₂⟩ := M _ _ _ h I S π τ τ' b d e
    simp only [Multiset.map_add, Multiset.sum_add, i _ _ k₁ l₁, j _ _ k₂ l₂]
end SupportsLc

theorem c_supports (H : Ctx L R a ε par) (P : St_parts t) (J : St_induce v) (C : St_cuspidal v) (M : St_mackey v) (S : KeepsSupports par) : KeepsAllSupports par := fun n π σ hσ => by
  obtain ⟨S₀, h₀, e₀⟩ := (S n π σ hσ).1
  refine ⟨fun T h => ?_, fun m m' h τ τ' I ℓ σ₁ σ₂ hI s p₁ p₂ => ?_⟩
  · obtain ⟨I, b, c⟩ := J.support n π T h
    exact (SupportsLc.sum_eq H J C M h₀ I T b ((J.order n I _ I).1 c)).trans e₀
  · obtain ⟨S₁, h₁, e₁⟩ := (S m τ σ₁ p₁).1
    obtain ⟨S₂, h₂, e₂⟩ := (S m' τ' σ₂ p₂).1
    obtain ⟨I₁, b₁, c₁⟩ := J.support m τ S₁ h₁
    obtain ⟨I₂, b₂, c₂⟩ := J.support m' τ' S₂ h₂
    obtain ⟨I', ℓ', d⟩ := J.ex n m m' h I₁ I₂
    rw [← e₀, ← e₁, ← e₂, ← Multiset.sum_add, ← Multiset.map_add]
    exact (SupportsLc.sum_eq H J C M h₀ I' _ (.node h I' I₁ I₂ ℓ' S₁ S₂ d b₁ b₂) (((J.order n I' I I).1 ((J.exact n m m' h I₁ _ I₂ _ I' I ℓ' ℓ d hI).1 c₁ c₂)).trans s)).symm

end GeneralLinearForms.LocalBijection
