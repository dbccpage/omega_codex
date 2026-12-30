import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerAxis
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

namespace EulerAxis
open DworkFamily.St (Gal Fld)

theorem euler_ind {π α : Z.Form} (pG : π.G = Gal G.D.K) (aG : α.G = Gal (G.D.K ⊔ G.A.M)) (le : π.G ≤ B.E) (ind : π.IsInd α) (g) :
    π.euler (π.pl (B.toZ.inducedPlace g)) = ∏ i, α.euler (α.pl (B.toZ.inducedPlace (g * G.A.t i))) := by
  classical
  have : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  have inj : Function.Injective (α.pl ∘ fun i => B.toZ.inducedPlace (g * G.A.t i)) := fun i j e => by
    obtain ⟨h, m, e⟩ := Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 e
    simp only [B.toZ.inducedPlace_mul] at e
    refine (apart G B.toZ (g := g) (h := G.A.t j * h * (G.A.t i)⁻¹) (MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, mul_smul, e, smul_inv_smul])) ?_).1.symm
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using (Main.LayerFamilies.mem_sup.1 (aG.le m)).2
  have hs : Set.BijOn α.pl (Finset.univ.image fun i => B.toZ.inducedPlace (g * G.A.t i)) (α.pl '' {w | π.pl w = π.pl (B.toZ.inducedPlace g)}) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨?_, inj.injOn_range, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨_, Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨_, pG.ge (G.A.cos.1 i), by simp only [B.toZ.inducedPlace_mul, smul_inv_smul]⟩, rfl⟩
    rintro _ ⟨w, e, rfl⟩
    obtain ⟨h, m, e⟩ := Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 e
    obtain ⟨i, m⟩ := G.A.cos.2.2 h (pG.le m)
    exact ⟨_, ⟨i, rfl⟩, (Z.PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨_, aG.ge m, by simp only [mul_smul, e, B.toZ.inducedPlace_mul]⟩).symm⟩
  rw [(((Fam.Partner.inductionBaseChangeExact₂ Fam.Partner.locWell Fam.Partner.twEx Fam.Partner.lamEx Fam.Partner.functionalEquationInput_holds _ B.toZ this.out _ _ _ ind.le le).choose_spec.2.2
    _ _ _ rfl rfl hs).1 ind).1, Finset.prod_image inj.of_comp.injOn]
  refine Finset.prod_congr rfl fun i _ => ?_
  have d0 (w) : Z.resDeg π.G w / Z.resDeg π.G w ≠ 0 := deg_ne (ovDeg (le_refl π.K) w)
  rw [Z.resDeg, aG, Crys.CrystallineJets.CrystallineEulerFactor.split G (B.toZ.char_inducedPlace _), ← pG, ← Z.resDeg, Nat.div_self (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 (d0 _)).1), pow_one, comp_X]

end EulerAxis

end ArtinSoluble.L.PatchedFamilies
