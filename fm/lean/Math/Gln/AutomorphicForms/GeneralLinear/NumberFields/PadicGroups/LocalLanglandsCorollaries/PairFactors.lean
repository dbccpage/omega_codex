import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.LanglandsData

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

namespace PairsLc
omit [AdeleTopologyProperties K] in
theorem factors_list (F : St_factors v t ε) {ι : Type*} (l : List ι) {φ : ι → CompletionLanglandsSubgroup t → ℂ} {b : ι → Multiset ℂ} {E : ι → ℂ → ℂ} (h : ∀ i, Factors v ε (φ i) (b i) (E i)) :
    Factors v ε (l.map φ).sum (l.map b).sum fun s => (l.map (E · s)).prod := by
  induction l with
  | nil => exact F.zero
  | cons i l k => exact F.add _ _ _ _ _ _ (h i) k
theorem sum_mul_sum {ι A : Type*} [Semiring A] (l l' : List ι) (f : ι → A) : (l.map f).sum * (l'.map f).sum = ((l ×ˢ l').map fun y => f y.1 * f y.2).sum := by
  induction l with
  | nil => simp
  | cons i l k => simp [List.product_cons, add_mul, k, Function.comp_def, List.sum_map_mul_left]
theorem rankin (H : Ctx L R a ε par) (F : St_factors v t ε) {n m} (le : m ≤ n) {π : Irr v n} {σ : Irr v m} {μ ψ ϖ β P} (s : IsStandard μ ψ) (u : Unif v ϖ) (h : π.Tempered) (h' : σ.Tempered)
    (f : Factors v ε (par π * par σ) β P) : π.Rankin μ ψ ϖ le σ β P := by
  obtain ⟨e, β', P', l, c, r, d, k⟩ := H.loc.correspondence.factors n m le π σ μ ψ ϖ s u h h'
  obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f ((F.bounded _ _ _ ((H.built.byLimits.eff h).mul (H.built.byLimits.eff h'))).2 ⟨r, l, d⟩)
  exact ⟨e, c, k⟩
end PairsLc

open PairsLc in
theorem c_pairs (H : Ctx L R a ε par) (F : St_factors v t ε) (G : GivesData par) : KeepsPairs ε par := fun n m π π' l l' μ ψ ϖ β P s u h h' f => by
  have B := H.built.bijection
  choose x k using fun d e : Piece v => (F.factors _ _ (F.closed _ _ _ _ (B.parameter d.τ) (B.parameter e.τ)).2).exists
  refine ⟨fun d e => (x d e).1, fun d e => (x d e).2, fun d i e j => ⟨fun le => rankin H F le s u (DataLc.tempered h d i) (DataLc.tempered h' e j) (k d e),
    fun le => rankin H F le s u (DataLc.tempered h' e j) (DataLc.tempered h d i) (mul_comm (par d.τ) _ ▸ k d e)⟩, F.unique _ _ _ _ _ f ?_⟩
  beta_reduce
  rw [show par π = _ from (G n π).2 _ _ h, show par π' = _ from (G m π').2 _ _ h', sum_mul_sum]
  exact factors_list F _ fun y => by rw [mul_mul_mul_comm, ← BoundedParameterInverseRoots.nu_add]; exact F.shift _ _ _ _ (k y.1 y.2)

end GeneralLinearForms.LocalBijection
