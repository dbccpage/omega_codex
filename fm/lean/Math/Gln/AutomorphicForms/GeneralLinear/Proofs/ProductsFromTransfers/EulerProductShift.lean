import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.NoImaginaryShift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers

theorem eul_sh (l : Multiset ℂ) (c X : ℂ) : eulerFactorPolynomial (l.map (· * c)) X = eulerFactorPolynomial l (c * X) := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; ring

theorem rpow_mul_qs_eq_qs_sub {k : Type} [Field k] [NumberField k] (v : Pl k) (hq : 0 < q v) (s : ℂ) (y : ℝ) :
    ((q v ^ y : ℝ) : ℂ) * qs v s = qs v (s - y) := by
  unfold qs
  rw [ofReal_cpow hq.le, ← cpow_add _ _ (by exact_mod_cast hq.ne')]
  congr 1; ring

theorem qs0 {k : Type} [Field k] [NumberField k] (v : Pl k) : qs v (((0 : ℝ) : ℂ) * I) = 1 := by
  simp [qs]

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → ShiftedPairsEulerProduct := by
  intro hq hok k _ _ S n a b y ha hb
  have api := hok.api k
  choose H u p dH nH hE hc using fun j => hok.g3 k S (a j) (b j) (ha j) (hb j)
  refine ⟨H, u, p, dH, nH, fun j he => ?_, fun j hp hu => ?_, fun s hs => ?_⟩
  · rcases hc j with ⟨h1, h2⟩ | ⟨-, h2⟩
    · refine ⟨h1, ?_⟩
      obtain ⟨m, hm, hcard⟩ := api.card S (b j) (hb j)
      refine EulerFactorShiftLemmas.u0 hq S (b j) m hm hcard (fun v hv => (api.nrm S (b j) (hb j) v hv).2) (u j) fun v hv => ?_
      have := h2 v hv
      rw [SatakeSystemBackground.tw, he v hv] at this
      exact this
    · exact absurd he h2
  · rcases hc j with ⟨-, h2⟩ | ⟨h1, -⟩
    · intro v hv
      rw [h2 v hv, SatakeSystemBackground.tw, hu, qs0]; simp
    · exact absurd h1 hp
  · have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a j v.1) (SatakeSystemBackground.cj (b j) v.1)) (qs v.1 (s - y j)))⁻¹) (H j (s - y j) / (s - y j - 1 - u j * I) ^ p j) :=
      fun j _ => hE j (s - y j) (by simpa using hs j)
    have := hasProd_prod h1
    convert this using 1
    funext v
    rw [EulerFactorShiftLemmas.eul_sum, Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hq0 : 0 < q v.1 := lt_of_lt_of_le (by norm_num) ((hq k).1 v.1)
    rw [eul_sh, rpow_mul_qs_eq_qs_sub v.1 hq0, SatakeSystemBackground.cj, (api.uni S (b j) (hb j) v.1 v.2).1]

end GeneralLinearForms.Proofs₂.EulerProductShift
