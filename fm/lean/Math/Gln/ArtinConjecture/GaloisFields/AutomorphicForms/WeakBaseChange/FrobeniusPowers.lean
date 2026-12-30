import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.ComponentTransfer
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
set_option autoImplicit false
noncomputable section
open NumberField DworkFamily.St Polynomial
open LocalCorrespondence (lf)
namespace ArtinGaloisProofs.BaseChangeSatake

theorem charpoly_pow_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (f : ℕ) :
    (M ^ f).charpoly = (M.charpoly.roots.map fun z => X - C (z ^ f)).prod := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp only [pow_zero, Matrix.charpoly_one, Multiset.map_const', Multiset.prod_replicate, map_one]
    congr 1
    rw [IsAlgClosed.card_roots_eq_natDegree (k := ℂ), Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · exact ArtinGaloisProofs.SpecialUnitaryWeylMoments.charpoly_pow M f hf

theorem unip_pow {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ} (hu : IsNilpotent (u - 1)) (f : ℕ) :
    IsNilpotent (u ^ f - 1) := by
  have e : u ^ f - 1 = (∑ i ∈ Finset.range f, u ^ i) * (u - 1) := (geom_sum_mul u f).symm
  rw [e]
  have hc : Commute (∑ i ∈ Finset.range f, u ^ i) (u - 1) :=
    Commute.sum_left _ _ _ fun i _ => ((Commute.refl u).pow_left i).sub_right (Commute.one_right _)
  exact hc.isNilpotent_mul_left hu

theorem frob_pow {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n}
    {P : Ideal Zb} (hP : P.IsMaximal) {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} (θ : (lf v).W ≃* WeilDeligneTheory.WW F P)
    (himg : ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1) (hdeg : ∀ w, WeilDeligneTheory.deg F P (θ w).1 = LocalCorrespondence.LF.deg w)
    {V : LocalCorrespondence.WD (lf v) n} {a : Multiset ℂ} (hU : V.Unr)
    (hroots : ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a) (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0)
    {g : AbsGaloisRat} {f : ℕ} (hg : WeilDeligneTheory.IsDeg F P g f) :
    (ρ g⁻¹).val.charpoly = ((a.map fun z => X - C (z ^ f)).prod).map ι.symm.toRingHom := by
  have := hP
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := id h
  obtain ⟨u, Y, hu, hcomm, hrel⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.exists_weilDeligne_relation hU.1 h
  have h2 : WeilDeligneTheory.IsDeg F P g⁻¹ (-(f : ℤ)) := hg.inv
  have hW : g⁻¹ ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, h2⟩
  have hθ : (θ (θ.symm ⟨g⁻¹, hW⟩)).1 = g⁻¹ := by simp
  have hd : LocalCorrespondence.LF.deg (θ.symm ⟨g⁻¹, hW⟩) = -(f : ℤ) := by rw [← hdeg, hθ]; exact h2.deg_eq
  have e := hrel _ g⁻¹ (hθ ▸ himg _)
  set w := θ.symm ⟨g⁻¹, hW⟩
  rw [hd, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val] at e
  have hc : LocalCorrespondence.LF.deg (Φ ^ (-(f : ℤ)) * w) = 0 := by
    rw [ArtinGaloisProofs.UnipotentCharpolySatake.deg_mul, ArtinGaloisProofs.UnipotentCharpolySatake.deg_zpow, hΦ, hd]; ring
  have hw : w = Φ ^ f * (Φ ^ (-(f : ℤ)) * w) := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have hV : V.ρ w = (V.ρ Φ) ^ f := by
    rw [hw, map_mul, ArtinGaloisProofs.UnipotentCharpolySatake.unr_one hU _ hc, mul_one, map_pow]
  apply ArtinGaloisProofs.UnipotentCharpolySatake.charpoly_back
  rw [ArtinGaloisProofs.UnipotentCharpolySatake.charpoly_of_conj Y e,
    ArtinGaloisProofs.UnipotentCharpolySatake.charpoly_mul_unip _ _ ((hcomm w).symm.pow_right f) (unip_pow hu f), hV,
    charpoly_pow_all, hroots Φ hΦ]

end ArtinGaloisProofs.BaseChangeSatake
