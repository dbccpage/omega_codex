import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.ReverseCharpoly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SeedIsBaseChange
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob qN)
open ArtinGalois.Data (IndRep Cosets)
open ArtinGalois.Fam
variable {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ}

theorem mem_iff (h : Cyc A A' f) {y : AbsGaloisRat} (hy : y ∈ Gal D'.K) :
    y ∈ Gal (D'.kF ⊔ A'.M) ↔ y ∈ Gal (D.kF ⊔ A.M) := by
  have hK : y ∈ Gal D.K := IntermediateField.fixingSubgroup_antitone h.cK.1 hy
  have hF' : y ∈ Gal D'.F := IntermediateField.fixingSubgroup_antitone D'.hFK hy
  have hF : y ∈ Gal D.F := IntermediateField.fixingSubgroup_antitone D.hFK hK
  rw [ArtinGaloisProofs.DescendedBaseChange.gal_sup, ArtinGaloisProofs.DescendedBaseChange.gal_sup, A'.hM, A.hM, h.same.2.2.1]
  simp [hF, hF', ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hK, ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hy]

theorem psi_one (A : F0 D) : A.psiEta 1 = A.ψ := by
  funext g
  simp [F0.psiEta]

theorem perm (h : Cyc A A' f) : ∃ e : Fin B.p ≃ Fin B.p, ∀ a, (A.t (e a))⁻¹ * A'.t a ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.cos' A
  obtain ⟨k1, k2, -⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.cos' A'
  choose σ hσ using fun a => h3 (A'.t a) (IntermediateField.fixingSubgroup_antitone h.cK.1 (k1 a))
  have inj : Function.Injective σ := fun a b e => k2 a b <| (mem_iff h (mul_mem (inv_mem (k1 a)) (k1 b))).2 <| by
    have := mul_mem (inv_mem (hσ a)) (hσ b)
    rw [e] at this
    simpa [mul_assoc] using this
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), hσ⟩

theorem pol_eq (h : Cyc A A' f) {g : AbsGaloisRat} (hg : g ∈ Gal D'.K) :
    A'.Pol 1 g = A.Pol 1 g := by
  obtain ⟨e, he⟩ := perm h
  have rA : DworkFamily.St.IsRep (D.kF ⊔ A.M) A.ψ := A.rep
  have rA' : DworkFamily.St.IsRep (D'.kF ⊔ A'.M) A'.ψ := A'.rep
  have gK : g ∈ Gal D.K := IntermediateField.fixingSubgroup_antitone h.cK.1 hg
  have hψ : A'.ψ = A.ψ := h.same.1
  have k1 := (ArtinGaloisProofs.DescentMatchAlmostAll.cos' A').1
  let m : Fin B.p → AbsGaloisRat := fun a => (A.t (e a))⁻¹ * A'.t a
  let u : Fin B.p → Ql B.p := fun a => (A.ψ (m a)).val 0 0
  let v : Fin B.p → Ql B.p := fun a => (A.ψ (m a)⁻¹).val 0 0
  have huv : ∀ a, v a * u a = 1 := fun a => by
    have := ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul rA (inv_mem (he a)) (he a)
    rw [inv_mul_cancel, ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_one rA] at this
    exact this.symm
  let U : GL (Fin B.p) (Ql B.p) := ⟨Matrix.diagonal u, Matrix.diagonal v,
    by rw [Matrix.diagonal_mul_diagonal]; simp [mul_comm (u _), huv],
    by rw [Matrix.diagonal_mul_diagonal]; simp [huv]⟩
  let M := ArtinGaloisProofs.InducedHodgeTateWeightStep.mat A.t (D.kF ⊔ A.M) A.ψ g
  have key : ArtinGaloisProofs.InducedHodgeTateWeightStep.mat A'.t (D'.kF ⊔ A'.M) A'.ψ g =
      (U⁻¹ : GL (Fin B.p) (Ql B.p)).val * (Matrix.reindex e.symm e.symm M) * U.val := by
    show _ = Matrix.diagonal v * _ * Matrix.diagonal u
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, M, ArtinGaloisProofs.InducedHodgeTateWeightStep.mat]
    have hy : (A'.t a)⁻¹ * g * A'.t b ∈ Gal D'.K := mul_mem (mul_mem (inv_mem (k1 a)) hg) (k1 b)
    have hd : (A'.t a)⁻¹ * g * A'.t b = (m a)⁻¹ * ((A.t (e a))⁻¹ * g * A.t (e b)) * m b := by
      simp only [m]; group
    by_cases hx : (A.t (e a))⁻¹ * g * A.t (e b) ∈ Gal (D.kF ⊔ A.M)
    · have hyM : (A'.t a)⁻¹ * g * A'.t b ∈ Gal (D.kF ⊔ A.M) := by
        rw [hd]; exact mul_mem (mul_mem (inv_mem (he a)) hx) (he b)
      rw [if_pos hx, if_pos ((mem_iff h hy).2 hyM), hψ, hd,
        ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul rA (mul_mem (inv_mem (he a)) hx) (he b), ArtinGaloisProofs.InducedHodgeTateWeightStep.psi_mul rA (inv_mem (he a)) hx]
    · rw [if_neg hx, if_neg, mul_zero, zero_mul]
      intro hyM
      have := (mem_iff h hy).1 hyM
      rw [hd, Subgroup.mul_mem_cancel_right _ (he b), Subgroup.mul_mem_cancel_left _ (inv_mem (he a))] at this
      exact hx this
  unfold F0.Pol
  rw [psi_one, psi_one, ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep rA (ArtinGaloisProofs.DescendedBaseChange.cosets_kF_sup_M A) (ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K gK),
    ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep rA' (ArtinGaloisProofs.DescendedBaseChange.cosets_kF_sup_M A') (ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hg), key]
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.coe_units_inv, Matrix.charpoly_units_conj',
    Matrix.charpoly_reindex]

theorem main (h0 : AxisWeightMapUnique) (ha : TwistedFormsAreAnchors) (h : Cyc A A' f) {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (hs : Seed A c φ0) (hs' : Seed A' c φ0') : IsCuspidalBaseChange₃ φ0 φ0' ∧ ContainsBadPlacesAbove D D' := by
  obtain ⟨hOK, hS, -, hPi⟩ := hs
  obtain ⟨hyp227, hS', -, hPi'⟩ := hs'
  have h1 : IsOfFinOrder (1 : A.Wax →* (Ql B.p)ˣ) := IsOfFinOrder.one
  have h1' : IsOfFinOrder (1 : A'.Wax →* (Ql B.p)ˣ) := IsOfFinOrder.one
  have hA := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 h1
  have polarization_condition := (ha B D A 1 φ0 hOK hS h1 hPi).2.1
  have hpol' := (ha B D' A' 1 φ0' hyp227 hS' h1' hPi').2.1
  obtain ⟨hc, hbel, -, -⟩ := hPi
  obtain ⟨hc', hbel', -, -⟩ := hPi'
  have hsph : ArtinGalois.Aut.Sph φ0 := hbel.1
  have hsph' : ArtinGalois.Aut.Sph φ0' := hbel'.1
  refine ⟨⟨hc, hc', hsph, hsph', ?_⟩, fun v' v ho hv => ?_⟩
  · filter_upwards [hsph', ArtinGaloisProofs.DescentsExistUnique.ev_off B.p B.fp.out.ne_zero] with w' hw' hpw' w d a ho hsat
    obtain ⟨a', ha'⟩ := hw'
    obtain ⟨⟨P, hP, e', e⟩, hn⟩ := ho
    have L' : Lies P w' := ⟨hP, e'⟩
    have L : Lies P w := ⟨hP, e⟩
    rw [ArtinGaloisProofs.DescentsExistUnique.norm_lies L', ArtinGaloisProofs.DescentsExistUnique.norm_lies L] at hn
    have hpP : (B.p : Zb) ∉ P := fun hm => hpw' (by
      rw [← L'.2]; show algebraMap (𝓞 D'.K) Zb (B.p : 𝓞 D'.K) ∈ P; rwa [map_natCast])
    have hpw : (B.p : 𝓞 D.K) ∉ w.asIdeal := fun hm => hpP (by
      rw [← L.2] at hm; simpa using hm)
    obtain ⟨f', hf'⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob L'
    obtain ⟨g, hg, hi⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.frob_pow h.cK.1 hn hf'
    have gk : g ∈ Gal D.kF := ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hg.1
    have hik : (g ^ d)⁻¹ * f' ∈ Ine P ⊓ Gal D.kF := ⟨hi.1, ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hi.2⟩
    have hM : ArtinGaloisProofs.DescendedBaseChange.ir A 1 f'⁻¹ = ArtinGaloisProofs.DescendedBaseChange.ir A 1 g⁻¹ ^ d := by
      conv_lhs => rw [← mul_inv_cancel_left (g ^ d) f']
      rw [mul_inv_rev, ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hA (inv_mem hik.2) (inv_mem (pow_mem gk d)),
        ArtinGaloisProofs.DescendedBaseChange.ir_eq_one_of_mem_inertia A hA hpP (inv_mem hik), one_mul, ← inv_pow, ArtinGaloisProofs.DescendedBaseChange.inducedRep_pow A hA (inv_mem gk)]
    have z : (0 : ℂ) ∉ a := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero hc.ne hsat
    have z' : (0 : ℂ) ∉ a' := ArtinGaloisProofs.WeakTransferDataEquality.sat_zero hc'.ne ha'
    have q := polarization_condition w P g a hpw L hg (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat ⟨hc, hsph⟩ hsat)
    have q' := hpol' w' P f' a' hpw' L' hf' (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat ⟨hc', hsph'⟩ ha')
    rw [pol_eq h (inv_mem hf'.1)] at q'
    suffices e : a' = a.map (· ^ d) from e ▸ ha'
    refine ArtinGaloisProofs.DescentsExistUnique.hp_inj z' (fun hm => by
      obtain ⟨x, hx, hx'⟩ := Multiset.mem_map.1 hm
      exact z (eq_zero_of_pow_eq_zero hx' ▸ hx)) (q'.trans ?_)
    show (ArtinGaloisProofs.DescendedBaseChange.ir A 1 f'⁻¹).val.charpolyRev = _
    unfold ArtinGalois.Fam.hp
    rw [hM, ArtinGaloisProofs.DescendedBaseChange.lp_map]
    have z0 : (0 : Ql B.p) ∉ a.map B.iC.symm := fun hm => by
      obtain ⟨x, hx, hx'⟩ := Multiset.mem_map.1 hm
      exact z ((map_eq_zero B.iC.symm).1 hx' ▸ hx)
    have := ArtinGaloisProofs.DescendedBaseChange.pow_step (ArtinGaloisProofs.DescendedBaseChange.ir A 1 g⁻¹) z0 1 d (by
      rw [pow_one, show (a.map B.iC.symm).map (· ^ 1) = a.map B.iC.symm by simp]
      simp only [ArtinGaloisProofs.DescendedBaseChange.lp, Multiset.map_map]
      exact q)
    rw [one_mul] at this
    exact this.symm
  · obtain ⟨P, hP, e', e⟩ := ho
    refine (hS' v').2 ?_
    have hm := (hS v).1 hv
    rw [← e] at hm
    rw [← e']
    have : (B.p : Zb) ∈ P := by simpa using hm
    simpa using this

end ArtinGaloisProofs.SeedIsBaseChange

theorem ArtinGalois.Fam.seedIsBaseChange_holds : ArtinGalois.Fam.N_F12_seed := by
  unfold ArtinGalois.Fam.N_F12_seed
  intro _ _ _ h0 ha _ B D D' c A A' f h φ0 φ0' hs hs'
  exact ArtinGaloisProofs.SeedIsBaseChange.main h0 ha h hs hs'
