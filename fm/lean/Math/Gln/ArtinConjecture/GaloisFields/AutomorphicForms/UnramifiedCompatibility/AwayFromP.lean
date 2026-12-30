import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.UnipotentCharpoly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.WeilDeligneRelation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnipotentCharpolySatake
open NumberField DworkFamily.St Polynomial
open LocalCorrespondence (lf)

theorem unr_one {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} (hU : V.Unr) (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) :
    V.ρ w = 1 := by
  have h2 := hU.2
  simp only [LocalCorrespondence.WD.inv, iInf_eq_top, LinearMap.ker_eq_top] at h2
  have h3 := h2 w hw
  have h4 : V.ρ w - 1 = 0 := by
    exact (Matrix.toLin' (R := ℂ) (m := Fin n) (n := Fin n)).map_eq_zero_iff.1 h3
  exact sub_eq_zero.mp h4

theorem map_eq_one {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {M : GL (Fin n) (Ql p)} (X : GL (Fin n) ℂ)
    (h : M.val.map ι * X.val = X.val) : M = 1 := by
  have e1 : M.val.map ι = 1 := by
    have := congrArg (· * X⁻¹.val) h
    simpa [mul_assoc] using this
  have e2 : M.val.map ι = (1 : Matrix (Fin n) (Fin n) (Ql p)).map ι := by
    rw [Matrix.map_one ι (map_zero ι) (map_one ι)]; exact e1
  exact Units.ext (Matrix.map_injective ι.injective e2)

theorem charpoly_back {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Matrix (Fin n) (Fin n) (Ql p))
    (Q : ℂ[X]) (h : (M.map ι).charpoly = Q) : M.charpoly = Q.map ι.symm.toRingHom := by
  have e : (M.map ι).charpoly = M.charpoly.map ι.toRingHom := Matrix.charpoly_map M ι.toRingHom
  rw [← h, e, Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id]

theorem part1 {p n : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {ι : Ql p ≃+* ℂ} {ρ : Rep p n}
    {P : Ideal Zb} (hP : P.IsMaximal) {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} (θ : (lf v).W ≃* WeilDeligneTheory.WW F P)
    (himg : ∀ w, RegularReciprocity.St.IsWeilGroupImage i w (θ w).1) (hdeg : ∀ w, WeilDeligneTheory.deg F P (θ w).1 = LocalCorrespondence.LF.deg w)
    {V : LocalCorrespondence.WD (lf v) n} {a : Multiset ℂ} (hU : V.Unr)
    (hroots : ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a) (h : RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i V 0) :
    RegularReciprocity.St.UnrAt F P ρ ∧ ∀ f, IsFrob F P f →
      (ρ f⁻¹).val.charpoly = ((a.map fun z => X - C z).prod).map ι.symm.toRingHom := by
  have := hP
  obtain ⟨u, Y, hu, hcomm, hrel⟩ := exists_weilDeligne_relation hU.1 h
  refine ⟨fun g hg => ?_, fun f hf => ?_⟩
  · have hII : g ∈ WeilDeligneTheory.LocalInertiaGroup F P := hg
    have hW : g ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.localInertiaGroup_le_weilGroup hII
    have hθ : (θ (θ.symm ⟨g, hW⟩)).1 = g := by simp
    have hd : LocalCorrespondence.LF.deg (θ.symm ⟨g, hW⟩) = 0 := by rw [← hdeg, hθ]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup hII
    have e := hrel _ g (hθ ▸ himg _)
    rw [hd, unr_one hU _ hd] at e
    simp only [neg_zero, zpow_zero, Units.val_one, one_mul] at e
    exact map_eq_one ι Y (by rw [e, mul_one])
  · have h1 : WeilDeligneTheory.IsDeg F P f 1 := WeilDeligneTheory.frob_iff.1 hf
    have h2 : WeilDeligneTheory.IsDeg F P f⁻¹ (-1) := h1.inv
    have hW : f⁻¹ ∈ WeilDeligneTheory.WW F P := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, h2⟩
    have hθ : (θ (θ.symm ⟨f⁻¹, hW⟩)).1 = f⁻¹ := by simp
    have hd : LocalCorrespondence.LF.deg (θ.symm ⟨f⁻¹, hW⟩) = -1 := by rw [← hdeg, hθ]; exact h2.deg_eq
    have e := hrel _ f⁻¹ (hθ ▸ himg _)
    rw [hd] at e
    simp only [neg_neg, zpow_one] at e
    apply charpoly_back
    rw [charpoly_of_conj Y e, charpoly_mul_unip _ _ (hcomm _).symm hu, ← charpoly_eq_prod, hroots _ hd]

end ArtinGaloisProofs.UnipotentCharpolySatake
