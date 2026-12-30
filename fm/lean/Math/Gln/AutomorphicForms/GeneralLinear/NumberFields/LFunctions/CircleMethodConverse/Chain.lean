import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ChainTwistedInvariance
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Recursion

noncomputable section
namespace GeneralLinearForms.Arcs.TwistedChainBound
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

lemma isBoundedContinuous_cut_lastRow (D : Data E n) : Bc fun g : GA (n + 1) E => D.cut (g.1 (.last n)) :=
  ⟨(RecursiveChain.cut_cont D).comp (continuous_pi fun j => Units.continuous_val.matrix_elem _ j), (RecursiveChain.cut_bdd D).imp fun _ h _ => h _⟩

lemma nice_chain (hk : St_ker E) (D : Data E n) {a : ℕ → Place E → ℂ} (ha : Bdd a) (i : ℕ) : Nice (D.chain a i) := by
  induction i with
  | zero =>
    have c : Continuous (D.chain a 0) := continuous_whittaker (a := 1) (RecursiveChain.kap_cont D)
    have s : HasCompactSupport (D.chain a 0) := hasCompactSupport_whittaker (a := 1) (RecursiveChain.kap_compact D hk)
    exact ⟨c, c.integrable_of_hasCompactSupport s, fun _ => ⟨_, s, fun x hx _ => subset_tsupport _ hx⟩⟩
  | succ i ih =>
    obtain ⟨C, h⟩ := RecursiveChain.good D hk ha
    exact (ih.mul_compatibility (isBoundedContinuous_cut_lastRow D)).conv (nice_good (h i))

end GeneralLinearForms.Arcs.TwistedChainBound

namespace GeneralLinearForms.Arcs
open TwistedChainBound

theorem s_chain {E : Type} [Field E] [NumberField E] (hk : St_ker E) : St_chain E := by
  intro n D a ha
  have h := nice_chain hk D ha
  have c := (h (n + 1)).1
  refine ⟨h, ?_, fun j => ?_, RecursiveChain.rows_upper hk D a ha h⟩
  · refine (h (n + 1)).cont_tsum continuous_snd (fun γ => (c.comp (by fun_prop)).mul (Automorphic.Tate.continuous_coe_psi.comp ?_))
      fun γ x e => by simp [e]
    exact Continuous.dotProduct (continuous_pi fun j => (Units.continuous_val.comp (by fun_prop)).matrix_elem _ j) continuous_fst
  · refine (h (n + 1)).cont_tsum continuous_id (fun γ => ?_) fun γ x e => by simp [show D.chain a (n + 1) (RamanujanBound.Cusp.global γ * x) = 0 from e]
    split_ifs <;> fun_prop

end GeneralLinearForms.Arcs
