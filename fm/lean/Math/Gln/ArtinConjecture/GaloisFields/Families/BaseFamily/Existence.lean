import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import Gln.ArtinConjecture.GaloisFields.Families.BaseFamily.SlicePoints
import Gln.ArtinConjecture.GaloisFields.Families.BaseFamily.Places
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z
open ArtinGalois.Fam (Datum Coef FamilyThroughAnchor CanP Lies PadicComplexUltrapower)
open ArtinGalois.ZW (IsOf IsBase)
open ArtinGaloisProofs.SliceBaseFamily

namespace ArtinGaloisProofs.SliceBaseFamily

set_option maxHeartbeats 800000 in
theorem base_core [CanP] (hden : ArtinGalois.ZW.FiniteOrderPointsDense₂) (hcnt : ArtinGalois.ZW.FiniteOrderPointsCountable) (h2a : ArtinGalois.Fam.SliceCompleteLocal)
    (hex : ArtinGalois.ZV.ApprExC) (hF : ArtinGalois.ZV.ApproximantEulerConvergence) {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : ArtinGalois.Fam.F0 D}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : ArtinGalois.Fam.Axis A 𝓕} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}
    (Sl : ArtinGalois.Fam.Slice a b) (Bz : ArtinSoluble.Z.Base J.p) (hS : ArtinGalois.Fam.Seed A c φ0) (hcyc : DworkFamily.St.cyc J.p ≤ D.K)
    (hΩ : ∃ Ω, A.IsDisjointTotallyRealField Ω) (hN : D.N = J.p) (hfit : ArtinGalois.ZW.Fits Bz) :
    ∃ X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ, IsBase Sl X := by
  have := D.nK
  obtain ⟨hnoe, -, ⟨hloc, hcompl⟩, -, hres, -⟩ := h2a J D c A 𝔊 φ0 𝓕 a hS b Sl
  let pts : Set (Sl.Λ →+* PadicComplexUltrapower J.p) := {x | Sl.IsFiniteOrderSlicePoint x ∧ 𝓕.ClW (x.comp Sl.s)}
  have dense : ∀ t, (∀ x ∈ pts, x t = 0) → t = 0 := fun t ht =>
    hden J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hN hfit t fun x h1 h2 => ht x ⟨h1, h2⟩
  obtain ⟨x0, hx0⟩ : pts.Nonempty := by
    by_contra h
    exact one_ne_zero (dense 1 fun x hx => (h ⟨x, hx⟩).elim)
  have hap : ∀ x ∈ pts, ∃ χ y Fs, 𝓕.Appr χ y Fs ∧ 𝓕.Ext y (x.comp Sl.s) ∧ ∀ᶠ n in NatHyperfilter, ∃ π : Form, IsOf π (Fs n) := by
    rintro x ⟨-, χ, y, hc, he⟩
    obtain ⟨Fs, hFs⟩ := hex J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcyc hΩ hN hfit χ y hc
    exact ⟨χ, y, Fs, hFs, he, (hF J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcyc hΩ hN hfit χ y Fs hFs).1⟩
  have : Nonempty Form := by
    obtain ⟨χ, y, Fs, -, -, h⟩ := hap x0 hx0
    obtain ⟨n, π, -⟩ := h.exists
    exact ⟨π⟩
  have hπ : ∀ x, ∃ π : ℕ → Form, x ∈ pts →
      ∃ χ y Fs, 𝓕.Appr χ y Fs ∧ 𝓕.Ext y (x.comp Sl.s) ∧ ∀ᶠ n in NatHyperfilter, IsOf (π n) (Fs n) := by
    intro x
    by_cases hx : x ∈ pts
    · obtain ⟨χ, y, Fs, h1, h2, h3⟩ := hap x hx
      obtain ⟨π, hπ⟩ := h3.choice
      exact ⟨π, fun _ => ⟨χ, y, Fs, h1, h2, hπ⟩⟩
    · exact ⟨fun _ => Classical.arbitrary Form, fun h => absurd h hx⟩
  choose π hπ using hπ
  have hform : ∀ x ∈ pts, ∀ᶠ n in NatHyperfilter, (π x n).G = D.K.fixingSubgroup ∧ (π x n).N = J.p ∧
      ∀ v v' : QPlace, plK D v = plK D v' →
        ((π x n).Unr v → (π x n).Unr v') ∧ (π x n).H Bz.ι v = (π x n).H Bz.ι v' := by
    intro x hx
    obtain ⟨χ, y, Fs, -, -, h⟩ := hπ x hx
    refine h.mono fun n ⟨pos, cusp, odd, sph, k, inf, e⟩ => ?_
    rw [e]
    refine ⟨rfl, hN, fun v v' hv => ?_⟩
    unfold Form.Unr Form.H
    have hv' : (⟨D.K, ⟨D.N, pos, Fs n, cusp⟩, 0, odd, sph, k, inf⟩ : Form).pl v =
        (⟨D.K, ⟨D.N, pos, Fs n, cusp⟩, 0, odd, sph, k, inf⟩ : Form).pl v' := hv
    exact ⟨fun h => hv' ▸ h, by rw [hv']⟩
  let H : Place J.p → Polynomial Sl.Λ := fun w =>
    (𝓕.FamilyHeckePolynomial fun n => plK D (repr D w n)).map (Sl.s.comp 𝓕.toW)
  have hlim : ∀ x ∈ pts, ∀ (v : ℕ → QPlace) (w : ℕ → RamanujanSelberg.Pl D.K), Place.ofSeq J.p v ∉ FamilyThroughAnchor.SR D →
      (∀ n, Lies (v n).ideal (w n)) → (∀ᶠ n in NatHyperfilter, (π x n).Unr (v n)) ∧ ∀ i,
        Ultra.HasLim (fun n => ((π x n).H Bz.ι (v n)).coeff i) (x (((𝓕.FamilyHeckePolynomial w).map (Sl.s.comp 𝓕.toW)).coeff i)) := by
    intro x hx v w hv hw
    obtain ⟨χ, y, Fs, h1, h2, h3⟩ := hπ x hx
    have h4 := (hF J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcyc hΩ hN hfit χ y Fs h1).2 (π x) (x.comp Sl.s) h2 h3 v w hv hw
    exact ⟨h4.1, fun i => by rw [Polynomial.coeff_map]; exact h4.2 i⟩
  have euler : ∀ x ∈ pts, ∀ v, Place.ofSeq J.p v ∉ FamilyThroughAnchor.SR D → ∀ i,
      Ultra.HasLim (fun n => ((π x n).H Bz.ι (v n)).coeff i) (x ((H (Place.ofSeq J.p v)).coeff i)) := by
    intro x hx v hv i
    refine ((hlim x hx _ _ (repr_notMem D hv) fun n => lies_placeBelow D _).2 i).congr ?_
    exact ((hform x hx).and (repr_ofSeq D v)).mono fun n hn => by
      rw [(hn.1.2.2 _ _ hn.2).2]
  have point : ∀ x ∈ pts, ∀ o : c.WW, x (Sl.s (𝓕.sW (algebraMap c.WW _ o))) = o.1 := by
    rintro x hx o
    obtain ⟨χ, y, Fs, -, h2, -⟩ := hπ x hx
    exact h2.2 o
  let X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ :=
  { le_E := fun g hg => by
      show toAbsoluteGalois J.p g ∈ Bz.E.toSubgroup
      rw [hfit.E]
      exact IntermediateField.fixingSubgroup_le D.hEK hg
    isLocalRing := hloc
    isNoetherianRing := hnoe
    complete := hcompl
    pts := pts
    countable := (hcnt J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hN hfit).mono fun x hx => hx.1
    dense := dense
    norm_lt := fun x hx t ht => (@norm_point _ _ _ _ _ _ _ _ _ _ Sl hloc x hx.1).2 t ht
    consts := fun cs => by
      obtain ⟨z, hz⟩ := exists_const c cs
      exact ⟨Sl.s (𝓕.sW (algebraMap c.WW _ z)), fun x hx => by rw [point x hx]; exact hz⟩
    residue := fun t => by
      obtain ⟨o, ho⟩ := hres t
      obtain ⟨cs, z, hz, hoz⟩ := exists_residue c o
      refine ⟨cs, Sl.s (𝓕.sW (algebraMap c.WW _ z)), fun x hx => by rw [point x hx]; exact hz, fun hu => ?_⟩
      have hd : ¬ IsUnit (Sl.s (𝓕.sW (algebraMap c.WW _ (o - z)))) := by
        rintro ⟨u, hu⟩
        have h1 : x0 u * x0 ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
        have h2 : ‖x0 u‖ < 1 := by rw [hu, point x0 hx0]; exact hoz
        have h3 := congrArg norm h1
        rw [norm_mul, norm_one] at h3
        nlinarith [(norm_point Sl x0 hx0.1).1 ↑u⁻¹, norm_nonneg (x0 u), norm_nonneg (x0 ↑u⁻¹)]
      refine (IsLocalRing.mem_maximalIdeal _).1 (Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).2 ho)
        ((IsLocalRing.mem_maximalIdeal _).2 hd)) ?_
      convert hu using 1
      simp only [map_sub]
      ring
    N := J.p
    S₀ := FamilyThroughAnchor.SR D
    level := level D
    π := π
    field := fun x hx s => (fieldSeq D s).trans
      ⟨fun h => (h.and (hform x hx)).mono fun n hn => by show _ ∈ (π x n).G; rw [hn.2.1]; exact hn.1,
       fun h => (h.and (hform x hx)).mono fun n hn => hn.2.1 ▸ (show _ ∈ (π x n).G from hn.1)⟩
    rank := fun x hx => (hform x hx).mono fun n hn => hn.2.1
    unr := fun x hx v hv => by
      refine (((hlim x hx v _ hv fun n => lies_placeBelow D _).1))
    H := H
    H_smul := fun w g hg => by simp only [H, repr_smul D hg]
    euler := euler }
  refine ⟨X, { rank := rfl, level := rfl, pts := fun x => Iff.rfl, forms := hπ, H := fun v w hv hw => ?_ }⟩
  refine Polynomial.ext fun i => sub_eq_zero.1 (dense _ fun x hx => ?_)
  rw [map_sub, sub_eq_zero]
  exact (euler x hx v hv i).unique ((hlim x hx v w hv hw).2 i)

end ArtinGaloisProofs.SliceBaseFamily

theorem ArtinGalois.ZV.baseFamilyExists_holds : ArtinGalois.ZV.SliceBaseFamilyOfHypotheses := by
  unfold ArtinGalois.ZV.SliceBaseFamilyOfHypotheses
  intro _ hden hcnt h2a hex hF J D c A 𝔊 φ0 𝓕 a b Sl Bz hS hcyc hΩ hN hfit
  exact ArtinGaloisProofs.SliceBaseFamily.base_core hden hcnt h2a hex hF Sl Bz hS hcyc hΩ hN hfit
