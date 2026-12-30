import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Construction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeParameters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.FamilyZeta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines Multivectors.Germ Polynomial

theorem base_eq {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.Seed} {A₀ A : Type} [CommRing A₀] [Algebra (PadicAlgCl p) A₀] [NormedCommRing A]
    [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {r : A₀ →ₐ[PadicAlgCl p] _} (V : Vert S r) (i : A₀ →ₐ[PadicAlgCl p] A)
    {L} (le : L ≤ D.K) (η : Multivectors.Blocks D.basic.N A fun v : D.B.PrimesAboveP L => v.K) (v k j u) (h : η v k u = i (Multivectors.Par.unr v.K (V.α v.emb j v.K) u)) :
    Multivectors.base D.basic 1 η v k u = V.ψ i (D.B.place v.emb) j (D.B.dec v.emb (art _ u)) *
      (∏ e : Emb p v.K, Blk.emb A e ^ (D.basic.top - S.w (D.B.place v.emb) j (side e)).toNat) u := by
  obtain ⟨E, hE⟩ : ∃ E : (v.Kˣ →ₜ* Aˣ) →* A, ∀ δ : v.Kˣ →ₜ* Aˣ, δ u = E δ := ⟨⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  have one (f c) : E (Blk.push (R := ℂ_[p]) f c (D.B.comp v.emb 1)) = 1 := (hE _).symm.trans f.map_one
  have emb (σ : Emb p v.K) : E (Blk.emb A σ) = algebraMap _ A (σ u) := (hE _).symm
  ext
  rw [Units.val_mul, V.vertexCharacter_artin i v.emb_mem le, ← h]
  simp only [hE, Multivectors.base, map_mul, map_pow, map_prod, one, emb]
  simp only [← map_pow, ← map_prod]
  rw [mul_one, Algebra.smul_def, mul_right_comm, ← map_mul, ← Finset.prod_mul_distrib, ← Finset.prod_pow, mul_comm]
  refine congrArg (algebraMap (PadicAlgCl p) A · * _) (Finset.prod_congr rfl fun σ _ => ?_)
  have : S.w (D.B.place v.emb) j (side σ) ≤ D.basic.top := by
    obtain ⟨e, h⟩ := S.w_range _ (D.B.place_mem v.emb) (side σ)
    have := Nat.mul_le_mul_right D.basic.κ (Nat.le_of_lt_succ (e j).2 : (e j).1 ≤ 2 * D.basic.b)
    rw [h, Basic.wt, Basic.top]; zify at this; push_cast; linarith
  rw [map_pow, ← zpow_natCast, ← zpow_natCast, Int.toNat_sub_of_le this, ← zpow_add₀ (u.isUnit.map σ).ne_zero, add_sub_cancel]

end ArtinSoluble.L.Crys.CrystallineJets
