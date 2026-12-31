import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerAxis
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.AxisForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.InducedEulerFactor
import Gln.ArtinConjecture.SolubleLayers.Complements.ZetaCocycles.InducedUnramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

namespace EulerAxis
open DworkFamily.St (Gal Fld)

end EulerAxis

theorem exists_axis_point (hF : Main.FamilyTheorems) (M : Model G B) (hv : v.char = J.p) {F : Set ℂ_[J.p]} (fin : F.Finite) :
    ∃ (χ : _) (e : G.A.AxisIwasawaAlgebra c →+* PadicAlgCl J.p) (π : _), HasAppr G χ (e.comp G.axis.α) π ∧ (∀ o : c.O, e (algebraMap c.O _ o) = o) ∧
      (IsHida G v → ∀ᶠ n in NatHyperfilter, ¬ (π n).Unr v) ∧ ∃ (d : ℕ) (α : Fin d → ℂ_[J.p]),
      (∀ i, α i ≠ 0) ∧ (∀ᶠ n in NatHyperfilter, (π n).H B.ι v = ∏ i, (1 - C (α i) * X)) ∧ Pairwise fun i j => α i / α j ∉ F := by
  classical
  obtain ⟨g, rfl⟩ := B.toZ.exists_inducedPlace hv
  obtain ⟨K, _, eq⟩ := EulerAxis.exists_fld B.toZ G.D.K g
  let x (i) (u : Kˣ) := G.A.xi (B.toZ.loc (g * G.A.t i) (art K u))
  choose a a0 ha using fun i => EulerAxis.root (EulerAxis.loc_eq eq i)
  choose! u u1 hu using fun i (n : ¬ EulerAxis.Unram G B.toZ g K i) => not_forall₂.1 n
  obtain ⟨η, n, pw, gen⟩ := EulerAxis.exists_eta (Sum.elim (fun i => x i (u i)) fun z : _ × _ => x z.1 (Multivectors.Par.ϖ K) / x z.2 (Multivectors.Par.ϖ K))
    ((Set.finite_iUnion fun z : _ × _ => fin.preimage ((mul_right_injective₀ (div_ne_zero (a0 z.1) (a0 z.2))).comp (algebraMap (PadicHodge.Qp J.p) ℂ_[J.p]).injective).injOn).insert 1)
  obtain ⟨χ, e, π, α, ev, ap, pG, N, aG, av, ind⟩ := EulerAxis.exists_ind hF M pw
  have le : π.G ≤ B.E := fun x m => by simpa using M.X.le_E (ofAbsGaloisRat _ x) ((M.fits.K _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact pG.le m))
  obtain ⟨d, f, hf⟩ := (Set.toFinite {i | α.euler (α.pl (B.toZ.inducedPlace (g * G.A.t i))) ≠ 1}).fin_embedding
  replace ha (i) := ha (f i) η n pw α aG av (hf.le ⟨i, rfl⟩)
  have un (i) : EulerAxis.Unram G B.toZ g K (f i) := by_contra fun r => hu _ r (gen (.inl (f i)) (.inl ((ha i).1 _ (u1 _ r))))
  have H : π.H B.ι (B.toZ.inducedPlace g) = ∏ i, (1 - C (a (f i) * algebraMap _ _ (η (x (f i) (Multivectors.Par.ϖ K))).1) * X) := by
    rw [Z.Form.H, EulerAxis.euler_ind pG aG le ind, Polynomial.map_prod]
    exact (Fintype.prod_of_injective f f.injective _ _ (fun i n => by rw [not_not.1 (mt (Set.ext_iff.1 hf i).2 n), Polynomial.map_one]) fun i => (ha i).2.symm).symm
  refine ⟨χ, e, _, ap, ev.1, fun hi => .of_forall fun _ r => ?_, d, _, fun i => ?_, .of_forall fun _ => H, fun i j ne m => ?_⟩
  · obtain ⟨i, n⟩ := EulerAxis.ramified eq hi
    have l := Z.Ind.le_natDegree (B := B.toZ) le r
    rw [← natDegree_map B.ι, ← Z.Form.H, H, N] at l
    have dg (z : ℂ_[J.p]) : (1 - C z * X).natDegree ≤ 1 := by compute_degree
    exact (Fintype.card_lt_of_injective_of_notMem f f.injective (b := i) fun ⟨j, e⟩ => n (e ▸ un j)).not_ge
      (by simpa using l.trans ((natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => dg _)))
  · exact mul_ne_zero (a0 _) ((_root_.map_ne_zero _).2 (Units.ne_zero _))
  rw [mul_div_mul_comm, ← map_div₀, ← Units.val_div_eq_div_val, ← _root_.map_div] at m
  exact ne (f.injective (EulerAxis.distinct eq (un i) (un j) (u := Multivectors.Par.ϖ K) (Multivectors.Par.unif _).lt.ne (div_eq_one.1 (gen (.inr (f i, f j)) (.inr (Set.mem_iUnion.2 ⟨(f i, f j), m⟩))))))

end ArtinSoluble.L.PatchedFamilies
