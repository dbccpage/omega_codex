import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BruhatDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

theorem s_bruhat {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) : St_bruhat v := fun n m m' h k g hk => by
  obtain ⟨i, j, hi, hj, rfl, y, hy, p, hp, rfl⟩ := exists_bruhat_decomposition_shuffle h hk g
  rw [cornerRank_right hp, cornerRank_left hy, cornerRank_shuffle_unit]
  obtain ⟨b, hb, κ, hκ, rfl⟩ := iwasawa_upperTri p
  have pb := parab_of_upperTri (i + j) hb
  obtain ⟨κ', k1, k2, -, k3, -⟩ := parab_split ((mul_mem_cancel_left pb).1 hp)
  obtain ⟨d, d1, -, d2, -⟩ := parab_split pb
  have td : d ∈ upperTri := by simpa using mul_mem hb (inv_mem (upperTri_of_uni (uni_of_upper d2)))
  have : shuffleElement v hi hj * d * (shuffleElement v hi hj)⁻¹ ∈ parab m := mem_parab.2 fun r c e f => by
    rw [shuffleElement, permUnit_conj]
    by_cases H : shufflePerm hi hj c < shufflePerm hi hj r
    · exact mem_upperTri.1 td _ _ H
    · have := shufflePerm_cases hi hj r
      have := shufflePerm_cases hi hj c
      exact (d1 _ _ (by omega) (by omega)).1
  obtain ⟨a, a', H⟩ := exists_blocks h (mul_mem hy this)
  exact ⟨i, hi, by omega, rfl, _, a, a', _, H, shuffleElement_val hi hj, _, (upperGrp _).mul_mem d2 k2, κ', k3 hκ, k1, by group⟩

end GeneralLinearForms.LocalBijection
