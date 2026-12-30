import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Operator
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Smoothing.Kernel
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Source
variable {p : ℕ} [Fact p.Prime] {B : Base p} (𝔰 : Source B) {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {ν : Ch L}

open Op.OperatorSummands Matrix
open ArtinGalois.Z (auxiliaryObject₂)

set_option synthInstance.maxHeartbeats 200000 in
theorem op (hW : 0 < W.κ) (bnd s) (fix : IsFix ν) (S) [Fact (IsLevel L.toSubgroup S)] : (𝔰.values W).BoundaryOperatorLaws bnd s ν S := by
  intro hν unr st G D C _ hG hS hk hO
  have hK : G.K = st.K := by rw [← InfiniteGalois.fixedField_fixingSubgroup G.K, ← InfiniteGalois.fixedField_fixingSubgroup st.K]; exact congrArg _ hG
  have : NumberField.IsTotallyComplex G.K := hK ▸ inferInstance
  have wts (σ) : Finset.univ.image (G.k σ) = Finset.univ.image (𝔰.𝒱 W).wt := by
    rw [hk, show (𝔰.𝒱 W).wt = W.wt ∘ Fin.rev from funext (𝔰.basic W hW), ← Finset.image_image, Finset.image_univ_of_surjective Fin.rev_surjective]; rfl
  have hN : G.N = W.N := by
    simpa [Finset.card_image_of_injective, (G.lat.1 _).injective, (𝔰.𝒱 W).anti.injective] using congrArg Finset.card (wts (Classical.arbitrary _))
  have fin : (auxiliaryObject₂ G.K G.S).Finite := Op.finite_pls_of_isFinitePlaceSet (by rw [hK, hS]; exact st.lev.1)
  obtain ⟨neat, σ, hρ, hσ, std⟩ := exists_rows D fin
  have sm : IsLocallyConstant D.κ := std.smooth.comp (·⁻¹)
  have : CompactSpace D.U := isCompact_iff_compactSpace.1 neat.compact
  have : Fintype D.κ.range := sm.range_finite.fintype
  have neb : IsNebentypus p (auxiliaryObject₂ G.K st.T ∩ Op.tame p G.K) D.κ.rangeRestrict⁻¹ := hS ▸ ⟨neat, std.le, std.prod,
    fun a m => (std.full a m).imp fun u e => ⟨e.1, Subtype.ext e.2⟩, .desc _ Subtype.val std.smooth Subtype.val_injective⟩
  obtain ⟨f, M, Θ, F, fund, ov, far⟩ := exists_ker 𝔰 hW s fix C (fun g => C.Wr_le_unramifiedCompositumRing (hν g)) unr st hK hN neb (V := G.V) (k := G.k) (hO ▸ G.lat) wts
  obtain ⟨I, r, summ⟩ := exists_isCochainSummand (L := ⟨D.U, neat, σ⟩) hρ D.summ
  obtain ⟨J, _, x, c, chain, acts⟩ := summ.exists_mat fund
  refine ⟨fun n a a' β => Θ (∑ j, ∑ g : D.κ.range, Subring.inclusion (hO.le.trans C.Oc_le_Br) (D.b.repr (g.1 * c j n a a') β) •
    F g (x j).1 (x j).2.1 (x j).2.2.1 (x j).2.2.2.1 (x j).2.2.2.2), fun _ _ _ _ => ov _, far.mono fun n d _ far z => ?_⟩
  intro χ e adm
  obtain ⟨val, far⟩ := far z χ rfl adm
  choose τ k hτ coc ent scal using far
  have key (A : Type) [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A] (y : D.R →+* A) (pt : D.IsCoefficientAlgebraMap (.id _) y) : ∃ γ,
      lev ⟨D.U, neat, σ⟩ y = lev ⟨D.U, neat, τ γ⟩ (algebraMap _ A) ∧ D.push e y = mat x c y fun t a a' => (algebraMap _ A).mapMatrix (k γ t a a') := by
    obtain ⟨γ, hγ⟩ := exists_scalar (p := p) (y.toMonoidHom.comp ((Units.coeHom _).comp D.κ.range.subtype))
    refine ⟨γ, congrArg _ (MonoidHom.ext fun (u : D.U) => Matrix.ext fun i j => ?_), funext fun n => Matrix.ext fun a a' => ?_⟩
    · obtain ⟨o, a, b⟩ := hσ u i j
      show y (σ u i j) = algebraMap _ A (τ γ u i j)
      rw [b, hτ, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, hγ, pt o, a]; rfl
    have b (r : D.R) (z : ℂ_[p]) : ∑ β, ((D.b.repr r β).1 * z) • y (D.b β) = algebraMap _ A z * y r := by
      conv_rhs => rw [← D.b.sum_repr r]
      simp only [map_sum, Finset.mul_sum, Algebra.smul_def, map_mul, pt _, RingHom.id_apply, mul_assoc, mul_left_comm]
    simp only [ArtinGalois.Z.Lev.push, of_apply, e, val]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, Subring.smul_def, Subring.coe_inclusion, smul_eq_mul, Finset.sum_smul,
      Finset.sum_comm (s := (.univ : Finset (Fin D.nb))), b]
    simp only [mat, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, ent, map_sum, map_mul, hγ, smul_eq_mul, Finset.sum_mul, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  clear_value e
  refine ⟨fun A _ _ y pt n => Matrix.ext fun a a' => sub_eq_zero.1 (eq_zero_of_localization _ fun 𝔪 _ => ?_), fun y π ⟨pt, ⟨wt, un⟩, _⟩ z hz => ?_⟩
  · obtain ⟨γ, l, m⟩ := key (Localization.AtPrime 𝔪) ((algebraMap _ _).comp y) fun o => congrArg (algebraMap A _) (pt o)
    have := chain _ ((algebraMap A _).comp y) _ (l ▸ (coc γ).map (algebraMap _ (Localization.AtPrime 𝔪)))
    rw [← m] at this
    simpa only [mul_apply, map_sub, sub_eq_zero, map_sum, map_mul, ArtinGalois.Z.Lev.push, of_apply, map_apply, RingHom.comp_apply, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply] using congrFun₂ (this n) a a'
  obtain ⟨γ, l, m⟩ := key _ y pt
  have g := wt.1.trans hG
  have rk := wt.2.1.trans hN
  have := acts _ y (k γ)
  rw [l] at this
  rw [m]
  refine this _ _ (scal γ π ⟨g ▸ st.le_E, g ▸ st.le_E₀, rk, fun _ => (wt.2.2 _).trans (hk _)⟩ g (un _ (hS ▸ st.q_notMem _))) _ ?_ z
    ⟨hz.1, fin.eventually_cofinite_notMem.mp ((Op.CentralCharacterReciprocity.of_ae (K := G.K) (.of_forall fun _ => trivial)).mono fun w ⟨v, u, _⟩ hw => ?_)⟩
  · rw [ArtinGalois.Z.Geo.q, ArtinGalois.Z.deg, Op.low, Nat.choose_two_right, Nat.div_mul_div_comm G.N.even_mul_pred_self.two_dvd ⟨_, NumberField.IsTotallyComplex.finrank _⟩]; rfl
  have hv : v ∉ G.S := fun m => hw ⟨v, m, u⟩
  refine ⟨hw, ?_, fun j hj => ?_⟩
  · rintro g _ ⟨θ, m, rfl⟩
    have std : (lev ⟨D.U, neat, σ⟩ y).IsStd p _ _ := neb.std ((Units.map y.toMonoidHom).comp D.κ.range.subtype) _ fun u t =>
      (congrArg y.mapMatrix (std.σ_eq u t)).trans (by ext; simp [Matrix.one_apply, apply_ite y])
    obtain ⟨c, hc, e, -⟩ := Op.StandardTests.exists_cor std ⟨(Op.mem_tame u).2 fun e => hv (hS ▸ st.lev.2 v e), fun m => hw (hS ▸ m.1)⟩ g
    exact ⟨_, hc.isCo_hecke m, (hc.cob_hecke θ).trans (e _ (isCo_cob _ m))⟩
  · have := hz.2 v hv w u j (wt.2.1 ▸ hj)
    rw [rk] at this
    rw [eigen_eq w _ (hj.trans hN.le), Op.eulerAt_eq wt.1 u, 𝔰.ι_eq]; exact this

end ArtinSoluble.L.Fam.Source
