import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InvariantCyclicDescent
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob Ine qN)
open ArtinGalois.Fam
open RegularReciprocity (AEv resDeg)

variable {L L' : Fld} [NumberField L] [NumberField L'] {n : ℕ}

theorem frob_up (le : L ≤ L') :
    ∀ᶠ w' : RamanujanSelberg.Pl L' in cofinite, ∀ P, Lies P w' → ∀ f, IsFrob L P f → ∃ d, qN L' P = qN L P ^ d ∧ f ^ d ∈ Gal L' := by
  obtain ⟨S, hS⟩ := (RegularReciprocity.fFrob L' inferInstance).2.1
  have hA : AEv fun P => Ine P ≤ Gal L' := ⟨S, fun P hP o => (hS P hP o).1⟩
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := L') hA] with w' hw P hP f hf
  have hI := hw P hP
  obtain ⟨q1, ek, k0, -, htow, -⟩ := (RegularReciprocity.fFrob L inferInstance).1 P hP.1
  obtain ⟨-, ek', -, ⟨f', hf'⟩, -⟩ := (RegularReciprocity.fFrob L' inferInstance).1 P hP.1
  obtain ⟨⟨d, hd⟩, htow'⟩ := htow L' inferInstance le
  refine ⟨d, by rw [ek', ek, hd, pow_mul], ?_⟩
  have h1 := htow' f f' hf hf'
  rw [hd, Nat.mul_div_cancel_left _ k0] at h1
  simpa using mul_mem hf'.1 (hI h1)

theorem tt_of_tw {χ : Gal L →* ℂˣ} {φ ψ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm ψ) (h : Tw χ φ ψ) : HasTwistedParameters χ φ ψ := by
  filter_upwards [h, eventually_satake_pr c] with w a b P f hP hf
  exact satakeParameter_eq c' (a P f _ hP hf b)

theorem tw_of_tt {χ : Gal L →* ℂˣ} {φ ψ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm ψ) (h : HasTwistedParameters χ φ ψ) : Tw χ φ ψ := by
  filter_upwards [h, eventually_satake_pr c'] with w a b P f x hP hf hx
  rwa [a P f hP hf, satakeParameter_eq c hx] at b

theorem tt_one {χ : Gal L →* ℂˣ} (h : χ = 1) {φ ψ : RamanujanSelberg.G L n → ℂ} : HasTwistedParameters χ φ ψ ↔ Eqv φ ψ := by
  subst h
  constructor
  · intro h
    filter_upwards [h] with w a
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
    obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
    have := a P ⟨f, hf.1⟩ hP hf
    simpa using this.symm
  · intro h
    filter_upwards [h] with w a P f _ _
    simpa using a.symm

theorem tt_comp {χ χ' : Gal L →* ℂˣ} {φ ψ ξ : RamanujanSelberg.G L n → ℂ} (h : HasTwistedParameters χ φ ψ) (h' : HasTwistedParameters χ' ψ ξ) : HasTwistedParameters (χ * χ') φ ξ := by
  filter_upwards [h, h'] with w a b P f hP hf
  rw [b P f hP hf, a P f hP hf, Multiset.map_map]
  simp [Function.comp_def, mul_assoc, mul_comm, mul_left_comm]

theorem tt_symm {χ : Gal L →* ℂˣ} {φ ψ : RamanujanSelberg.G L n → ℂ} (h : HasTwistedParameters χ φ ψ) : HasTwistedParameters χ⁻¹ ψ φ := by
  filter_upwards [h] with w a P f hP hf
  rw [a P f hP hf, Multiset.map_map]
  simp [Function.comp_def, mul_assoc]

theorem tt_eqv_right {χ : Gal L →* ℂˣ} {φ ψ ψ' : RamanujanSelberg.G L n → ℂ} (h : HasTwistedParameters χ φ ψ) (e : Eqv ψ ψ') : HasTwistedParameters χ φ ψ' := by
  filter_upwards [h, e] with w a b P f hP hf
  rw [← b, a P f hP hf]

theorem hasBaseChangeParameters_twist (le : L ≤ L') {χ : Gal L →* ℂˣ} (hχ : ∀ g : Gal L, g.1 ∈ Gal L' → χ g = 1)
    {φ φ₁ : RamanujanSelberg.G L n → ℂ} {ψ : RamanujanSelberg.G L' n → ℂ} (b : HasBaseChangeParameters φ ψ) (t : HasTwistedParameters χ φ φ₁) : HasBaseChangeParameters φ₁ ψ := by
  filter_upwards [b, frob_up le, ArtinGaloisProofs.DescentsExistUnique.ev_up (K' := L') t] with w' h1 h2 h3 w d ho
  obtain ⟨P, hP, e1, e2⟩ := ho.1
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob (⟨hP, e2⟩ : Lies P w)
  obtain ⟨d', hd', hfd⟩ := h2 P ⟨hP, e1⟩ f hf
  obtain rfl : d = d' := ArtinGaloisProofs.DescentsExistUnique.ovDeg_lies ho ⟨hP, e2⟩ ⟨hP, e1⟩ hd'
  have e : ((χ ⟨f, hf.1⟩⁻¹ : ℂˣ) : ℂ) ^ d = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ _ (by simpa using inv_mem hfd), Units.val_one]
  rw [h1 w d ho, h3 P w ⟨hP, e1⟩ ⟨hP, e2⟩ P ⟨f, hf.1⟩ ⟨hP, e2⟩ hf, Multiset.map_map]
  simp only [Function.comp_def, mul_pow, e, mul_one]

theorem ac_tt {E : Fld} {g : AbsGaloisRat} (hg : ∀ x ∈ L, g x ∈ L) {χ : Gal L →* ℂˣ}
    (hχ : ∀ (f : Gal L) (h : g⁻¹ * f.1 * g ∈ Gal L), χ ⟨_, h⟩ = χ f)
    {φ φ₁ ψ ψ₁ : RamanujanSelberg.G L n → ℂ} (a : HasConjugateParameters E g φ ψ) (t : HasTwistedParameters χ φ φ₁) (a₁ : HasConjugateParameters E g φ₁ ψ₁) :
    HasTwistedParameters (if g ∈ Gal E then χ else χ⁻¹) ψ ψ₁ := by
  filter_upwards [pres_back hg ((a.and a₁).and t)] with u hu P f hP hf
  obtain ⟨w, hw⟩ := lies_ex (L := L) g⁻¹ hP.1
  have hu' : Lies (g • (g⁻¹ • P)) u := by rwa [smul_inv_smul]
  obtain ⟨⟨x, y⟩, z⟩ := hu P w hP hw
  have nz : ArtinGaloisProofs.DescentDualInvariance.PreservesSubfield L g⁻¹ := ⟨ArtinGaloisProofs.F8_pol.pres_inv hg, by simpa using hg⟩
  have hf' : IsFrob L (g⁻¹ • P) (g⁻¹ * f.1 * g) := by simpa using nz.frob hf
  have e := z (g⁻¹ • P) ⟨_, hf'.1⟩ hw hf'
  rw [map_inv, hχ f hf'.1] at e
  rw [x _ u hw hu', y _ u hw hu', e]
  unfold ee
  split_ifs <;> simp [Multiset.map_map, Function.comp_def, mul_comm]

theorem ac_of_inv {B : Base} {D : Datum B} [CanP] (hI : AutomorphicInputs) (A : F0 D) {φ : RamanujanSelberg.G D.K D.N → ℂ} (c : IsAlmostSphericalCuspForm φ)
    (h : IsInv φ) {g : AbsGaloisRat} (hg : g ∈ Gal D.F) : HasConjugateParameters B.E g φ φ := by
  have hp : ∀ x ∈ D.K, g x ∈ D.K := A.gal g hg
  obtain ⟨ψ, -, hψ, hs⟩ := (hI.smo D.K D.N φ (show 0 < D.N from B.fp.out.pos) c).2.2
  filter_upwards [h g ⟨hg, hp⟩, eventually_satake_pr c, ArtinGaloisProofs.F8_pol.cof_image hp (eventually_satake_pr c)] with w h1 h2 h3 P w' hP hP'
  have hR : HasSatakeParameters₂ w φ (pr φ w) := ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm c.2 c.1, c.1.ne, h2⟩
  have e := h1 w' _ ⟨P, hP.1, hP.2, hP'.2⟩ hR
  have e' : SatAt w' φ (pr φ w') := ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm c.2 c.1, c.1.ne, h3 P w' hP hP'⟩
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w' _ e') (hs w' _ e)

theorem inv_of_ac {B : Base} {D : Datum B} [CanP] (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (c : IsAlmostSphericalCuspForm φ)
    (h : ∀ g, GalK D g → HasConjugateParameters B.E g φ φ) : IsInv φ := by
  obtain ⟨ψ, -, hψ, hs⟩ := (hI.smo D.K D.N φ (show 0 < D.N from B.fp.out.pos) c).2.2
  intro g hg
  filter_upwards [h g hg, eventually_satake_pr c, ArtinGaloisProofs.F8_pol.cof_image hg.2 (eventually_satake_pr c)] with w h1 h2 h3 w' a ⟨P, hP, e1, e2⟩ ha
  have hP' : Lies (g • P) w' := ⟨ArtinGaloisProofs.F8_pol.smul_max g hP, e2⟩
  have hR : SatAt w φ (pr φ w) := ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm c.2 c.1, c.1.ne, h2⟩
  obtain rfl : a = pr φ w := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w _ ha) (hs w _ hR)
  have e := h3 P w' ⟨hP, e1⟩ hP'
  rw [h1 P w' ⟨hP, e1⟩ hP'] at e
  exact ⟨φ, ArtinGaloisProofs.F8_pol.mem_span_self_of_isCuspForm c.2 c.1, c.1.ne, e⟩

theorem hasConjugateParameters_of_conjugate {E : Fld} {g : AbsGaloisRat} (hgE : g ∈ Gal E) {φ ψ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) (c' : IsAlmostSphericalCuspForm ψ) (h : IsGaloisConjugateForm g φ ψ) :
    HasConjugateParameters E g φ ψ := by
  filter_upwards [h, eventually_satake_pr c] with w a b P w' hP hP'
  rw [ee, if_pos hgE]
  exact satakeParameter_eq c' (a P w' _ hP hP' b)

theorem conjugate_of_hasConjugateParameters {E : Fld} {g : AbsGaloisRat} (hgE : g ∈ Gal E) (hp : ∀ x ∈ L, g x ∈ L) {φ ψ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ)
    (c' : IsAlmostSphericalCuspForm ψ) (h : HasConjugateParameters E g φ ψ) : IsGaloisConjugateForm g φ ψ := by
  filter_upwards [h, ArtinGaloisProofs.F8_pol.cof_image hp (eventually_satake_pr c')] with w a b P w' x hP hP' hx
  have e := b P w' hP hP'
  rwa [a P w' hP hP', ee, if_pos hgE, satakeParameter_eq c hx] at e

theorem ac_ex (hT : InTw) {E : Fld} {g : AbsGaloisRat} (hg : ∀ x ∈ L, g x ∈ L) {φ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) :
    ∃ ψ, IsAlmostSphericalCuspForm ψ ∧ HasConjugateParameters E g φ ψ := by
  obtain ⟨ψ, c1, h1⟩ := (hT L n φ c).2.1 g hg
  by_cases hgE : g ∈ Gal E
  · exact ⟨ψ, c1, hasConjugateParameters_of_conjugate hgE c c1 h1⟩
  · obtain ⟨ξ, c2, h2⟩ := (hT L n ψ c1).2.2.1
    refine ⟨ξ, c2, ?_⟩
    filter_upwards [h1, eventually_satake_pr c, ArtinGaloisProofs.F8_pol.cof_image hg h2] with w a b d P w' hP hP'
    rw [ee, if_neg hgE]
    exact satakeParameter_eq c2 (d P w' hP hP' _ (a P w' _ hP hP' b))

theorem tt_ex (hT : InTw) {χ : Gal L →* ℂˣ} (ho : IsOpen (χ.ker : Set (Gal L))) {φ : RamanujanSelberg.G L n → ℂ} (c : IsAlmostSphericalCuspForm φ) :
    ∃ ψ, IsAlmostSphericalCuspForm ψ ∧ HasTwistedParameters χ φ ψ := by
  obtain ⟨ψ, c1, h1⟩ := (hT L n φ c).1 χ ho
  exact ⟨ψ, c1, tt_of_tw c c1 h1⟩

end ArtinGaloisProofs.InvariantCyclicDescent
