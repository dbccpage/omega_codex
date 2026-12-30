import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.InitialModel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AxisInduction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AxisDistinct
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

namespace EulerAxis
open DworkFamily.St (Gal Fld)

theorem ground_le {F Ω F' : Fld} (h : ArtinGalois.Data.Ground F Ω F') : F ≤ F' := by
  obtain ⟨m, t, rfl, rfl, h⟩ := h
  induction m with
  | zero => rfl
  | succ m ih => exact (ih fun i k => h i (by omega)).trans (h m (by omega)).2.choose_spec.1


theorem root {K : PField J.p} [FiniteDimensional ℚ_[J.p] K] {g} (eq : PadicHodge.localGaloisComap (B.toZ.emb g) (G.D.K ⊔ G.A.M) (B.toZ.inducedPlace g).ideal = K.fixingSubgroup) :
    ∃ a : ℂ_[J.p], a ≠ 0 ∧ ∀ (η : G.A.Wax →* (PadicHodge.Qp J.p)ˣ) (n : ℕ), (∀ g, η g ^ J.p ^ n = 1) → ∀ α : Z.Form, α.G = Gal (G.D.K ⊔ G.A.M) →
      (α.IsPadicAvatar B.ι fun g => (psiEta η g : ℂ_[J.p])) → α.euler (α.pl (B.toZ.inducedPlace g)) ≠ 1 → (∀ u : Kˣ, ‖u.1‖ = 1 → (η (G.A.xi (B.toZ.loc g (art K u)))).1 = 1) ∧
      α.H B.ι (B.toZ.inducedPlace g) = 1 - C (a * algebraMap _ _ (η (G.A.xi (B.toZ.loc g (art K (Multivectors.Par.ϖ K))))).1) * X := by
  obtain ⟨_, cr⟩ := Construct.allCrys Δ B.toZ
  choose w hw using cr.exists_wt Δ.d3.ι
  obtain ⟨w, cr⟩ : ∃ w : Emb J.p K → ℤ, ∀ u : Kˣ, ‖u.1‖ = 1 → psi G (PadicHodge.res (B.toZ.emb g) (art K u)) = ∏ σ : Emb J.p K, σ u ^ w σ := by
    simp only [psi, G.initialFamilyOf.1]
    refine ⟨_, fun u n => eq_of_div_eq_one ((cr.satake Δ.d3.ι hw (B.toZ.emb g) (fun s m => ?_) u rfl).1 n)⟩
    exact FrobeniusInertiaGalois₂.Gal_anti (sup_le (G.initialFamilyOf.2.2.2.2.2.1.ge.trans G.A.hGv.2) ((ground_le G.datumOf.1).trans (le_sup_of_le_left le_sup_right))) (le_H G (eq.ge m).2)
  rw [B.toZ.loc_eq_res]
  refine ⟨algebraMap _ _ (psi G (PadicHodge.res (B.toZ.emb g) (art K (Multivectors.Par.ϖ K))) / ∏ σ : Emb J.p K, σ (Multivectors.Par.ϖ K) ^ w σ), (_root_.map_ne_zero _).2 (div_ne_zero
    ((Matrix.det_fin_one _).symm.trans_ne (G.A.ψ _).det_ne_zero) (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ ((_root_.map_ne_zero σ).2 (Units.ne_zero _)))), fun η n pw α aG av ne => ?_⟩
  obtain ⟨un, z, e, ez⟩ := euler_tw (K := K) av (B.toZ.ind_inducedPlace g) (by rw [← eq]; exact Subgroup.ext fun s => and_congr_right' (SetLike.ext_iff.1 aG _))
    (ε := fun u => (η (G.A.xi (PadicHodge.res (B.toZ.emb g) (art K u)))).1) (by exact fun _ => rfl) (NeZero.pos (J.p ^ n)) (fun _ => congrArg Units.val (pw _)) cr ne
  exact ⟨un, by rw [Z.Form.H, e, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_X, map_C, ez, mul_div_right_comm, map_mul]⟩

end EulerAxis

end ArtinSoluble.L.PatchedFamilies
