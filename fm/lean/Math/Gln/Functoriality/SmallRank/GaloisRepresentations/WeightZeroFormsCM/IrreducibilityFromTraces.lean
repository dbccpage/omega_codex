import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BigImageIrreducible
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (UnramifiedWithFrobeniusCharpoly)
noncomputable section
namespace ModularityOverCMFields
namespace IrreducibilityFromTraces
variable {l : ℕ} [Fact l.Prime]

theorem tr_two {E : Type} [Field E] (h2 : (2 : E) ≠ 0) {M N : Matrix (Fin 2) (Fin 2) E} {v : Fin 2 → E} (v0 : v ≠ 0)
    {a b : E} (hM : M *ᵥ v = a • v) (hN : N *ᵥ v = b • v) : (M * N * (M * N)).trace = (M * M * (N * N)).trace := by
  have hC : (M * N - N * M) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM, hN, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hM, hN, smul_smul, smul_smul, mul_comm, sub_self]
  have d : (M * N - N * M).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, hC⟩
  rw [Matrix.det_fin_two] at d
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at d
  have e : 2 * ((M * N * (M * N)).trace - (M * M * (N * N)).trace) = 0 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2) * d
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left h2)

theorem eig {E : Type} [Field E] {V : Submodule E (Fin 2 → E)} (hV : V ≠ ⊤) {v : Fin 2 → E} (hv : v ∈ V) (v0 : v ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) E} (hM : ∀ z ∈ V, M *ᵥ z ∈ V) : ∃ a : E, M *ᵥ v = a • v := by
  have lt : Module.finrank E V < 2 := by
    have := Submodule.finrank_lt hV
    simpa using this
  have ne : Nontrivial V := ⟨⟨⟨v, hv⟩, 0, fun h => v0 (congrArg Subtype.val h)⟩⟩
  have pos : 0 < Module.finrank E V := Module.finrank_pos
  have one : Module.finrank E V = 1 := by omega
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : V) fun h => v0 (congrArg Subtype.val h)).1 one
    ⟨M *ᵥ v, hM v hv⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

theorem irr_tr {E : Type} [Field E] (h2 : (2 : E) ≠ 0) {H : Subgroup G} {A B : Rep 2 E} (hA : IsHom H A)
    (tr : ∀ g ∈ H, (A g).val.trace = (B g).val.trace) {x y : G} (hx : x ∈ H) (hy : y ∈ H)
    (ne : (B (x * y * (x * y))).val.trace ≠ (B (x * x * (y * y))).val.trace) : Irr H A := by
  intro V hV
  by_contra c
  push Not at c
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c.1
  obtain ⟨a, ha⟩ := eig c.2 hv v0 (hV x hx)
  obtain ⟨b, hb⟩ := eig c.2 hv v0 (hV y hy)
  apply ne
  have hxy := mul_mem hx hy
  rw [← tr _ (mul_mem hxy hxy), ← tr _ (mul_mem (mul_mem hx hx) (mul_mem hy hy)), hA _ hxy _ hxy, hA _ hx _ hy,
    hA _ (mul_mem hx hx) _ (mul_mem hy hy), hA _ hx _ hx, hA _ hy _ hy]
  exact tr_two h2 v0 ha hb

theorem irr_red {F : Fld} {ρb A : Rep 2 (kl l)} (h2 : (2 : kl l) ≠ 0) (hb : IsHom (Gal F) ρb) (hA : IsHom (Gal F) A)
    (tr : ∀ g ∈ Gal F, (A g).val.trace = (ρb g).val.trace) (hI : ImA F ρb) : Irr (Gal F) A := by
  obtain ⟨X, -, h⟩ := hI
  obtain ⟨x, hx, ex⟩ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  obtain ⟨y, hy, ey⟩ := h !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])
  have conj : ∀ g, (X * ρb g * X⁻¹).val.trace = (ρb g).val.trace := fun g => by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  have hom : ∀ a ∈ Gal F, ∀ b ∈ Gal F, X * ρb (a * b) * X⁻¹ = (X * ρb a * X⁻¹) * (X * ρb b * X⁻¹) := fun a ha b hb' => by
    simp only [hb a ha b hb']; group
  have h1 : x ∈ Gal F := hx.1
  have h3 : y ∈ Gal F := hy.1
  refine irr_tr (B := fun g => X * ρb g * X⁻¹) h2 hA (fun g hg => (tr g hg).trans (conj g).symm) h1 h3 ?_
  have hxy : x * y ∈ Gal F := mul_mem h1 h3
  show (X * ρb (x * y * (x * y)) * X⁻¹).val.trace ≠ (X * ρb (x * x * (y * y)) * X⁻¹).val.trace
  rw [hom _ hxy _ hxy, hom _ h1 _ h3, hom _ (mul_mem h1 h1) _ (mul_mem h3 h3), hom _ h1 _ h1, hom _ h3 _ h3]
  simp only [Units.val_mul] at ex ey ⊢
  rw [ex, ey]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  simp
  intro e
  simp only [BigImageIrreducibility.residueEmbedding_one, BigImageIrreducibility.residueEmbedding_zero] at e
  have : (1 : kl l) = 0 := by linear_combination e
  exact one_ne_zero this

theorem near (c : TotallyRealModularity.ChebotarevDegreeOne₂) {L N₀ : Fld} (hLN : L ≤ N₀) (fN : FiniteDimensional ℚ N₀) {g : G} (hg : g ∈ Gal L)
    {t : Set G} (ht : t ∈ 𝓝 g) (B : Finset ℕ) : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off B P ∧ Dec P ≤ Gal L ∧
      φ ∈ t ∧ IsFrob L P φ ∧ g⁻¹ * φ ∈ Gal N₀ := by
  have cc : ContinuousAt (fun x : G => g * x) 1 := by fun_prop
  have := cc.tendsto (by rwa [mul_one])
  obtain ⟨Nn, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have := hN
  obtain ⟨P, hP, o, hD, -, φ, hφ, hg'⟩ := c L (N₀ ⊔ Nn) (hLN.trans le_sup_left) inferInstance g hg B
  have e : g⁻¹ * φ ∈ Gal (N₀ ⊔ Nn) := by simpa using inv_mem hg'
  refine ⟨P, φ, hP, o, hD, ?_, hφ, Gal_anti le_sup_left e⟩
  have h3 := hs (Gal_anti le_sup_right e)
  simpa using h3

theorem fr_up {F K : Fld} [NumberField F] [NumberField K] {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {r : Rep 2 (Ol l)}
    {H : ℂ[X]} (h : F ≤ K) (hP : P.IsMaximal) (hl : loc F P ≤ Gal K) (f : UnramifiedWithFrobeniusCharpoly ι F P r H) : UnramifiedWithFrobeniusCharpoly ι K P r H :=
  ⟨fun g hg => f.1 g ⟨hg.1, Gal_anti h hg.2⟩, fun φ hφ => f.2 φ (((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP hl).2 φ).1 hφ)⟩

theorem img_up {K F Y : Fld} {ρb : Rep 2 (kl l)} (hKF : K ≤ F) (hR : IsHom (Gal K) ρb) (hI : ImA K ρb)
    (hY : ∀ g ∈ Gal Y, ρb g = 1 ∧ g ∈ Gal (cyc l)) (hD : LinearlyDisjointFromGalois K F Y) : ImA F ρb := by
  obtain ⟨X, h1, h2⟩ := hI
  refine ⟨X, fun g hg => h1 g ⟨Gal_anti hKF hg.1, hg.2⟩, fun s hs => ?_⟩
  obtain ⟨g, ⟨hgK, hgc⟩, e⟩ := h2 s hs
  obtain ⟨h, hh, hy⟩ := hD g hgK
  have hhK := Gal_anti hKF hh
  obtain ⟨r1, rc⟩ := hY _ hy
  have ec : ρb g = ρb h := by
    have := hR h hhK (h⁻¹ * g) (mul_mem (inv_mem hhK) hgK)
    rw [r1, mul_one] at this
    rwa [show h * (h⁻¹ * g) = g by group] at this
  have hc : h ∈ Gal (cyc l) := by
    have := (Gal (cyc l)).mul_mem hgc ((Gal (cyc l)).inv_mem rc)
    simpa using this
  exact ⟨h, ⟨hh, hc⟩, ec ▸ e⟩

theorem residualHypotheses_extend {k F : Fld} {ρb : Rep 2 (kl l)} (hkF : k ≤ F) (hF : FiniteDimensional ℚ F) (hb : Q.Rb k ρb)
    (hsl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F) (hI : ImA F ρb) : Q.Rb F ρb := by
  have hg := Gal_anti hkF
  obtain ⟨N, fN, hN⟩ := hb.fin
  refine ⟨fun a ha b hb' => hb.hom a (hg ha) b (hg hb'), ⟨N, fN, fun g h => hN g ⟨hg h.1, h.2⟩⟩,
    fun g h => hb.det g (hg h), fun P hP hl => ?_, hI⟩
  obtain ⟨s, hs, box, dr⟩ := hb.fl P hP hl
  have d := hsl P hP hl
  have e : AutomorphyLiftingStatement.loc F P = AutomorphyLiftingStatement.loc k P := by simp only [AutomorphyLiftingStatement.loc, inf_eq_left.2 (d.trans hg), inf_eq_left.2 d]
  have eh : ∀ j : Qb →+* Ql l, PadicHodge.localGaloisComap j F P = PadicHodge.localGaloisComap j k P := fun j => by simp only [PadicHodge.localGaloisComap, e]
  refine ⟨s, e ▸ hs, LiftingHypothesesRestriction.box_of hF (d.trans hg) d box, ?_⟩
  obtain ⟨⟨_, hm, hl', hr⟩, hc⟩ := dr
  exact ⟨⟨hF, hm, hl', e ▸ hr⟩, fun j hj => eh j ▸ hc j hj⟩

theorem exK {F K₀ : Fld} [NumberField K₀] (hF : F ≤ K₀) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ GalOver F K ∧ K₀ ≤ K ∧
      ∀ P : Ideal Zb, (∀ x ∈ Gal F, loc F (x • P) ≤ Gal K₀) → loc F P ≤ Gal K := by
  obtain ⟨L, fL, hKL, nL⟩ := exists_normal K₀
  have sub : Gal L ≤ TotallyRealModularity.PotentialModularityFields₂.nc F K₀ := fun g hg => TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => by
    have := nL x⁻¹ g hg
    rw [inv_inv] at this
    exact Gal_anti hKL this
  obtain ⟨K₁, f₁, e₁⟩ := fld_of_sub (TotallyRealModularity.PotentialModularityFields₂.nc F K₀) fL sub
  have h01 : K₀ ≤ K₁ := TotallyRealModularity.PotentialModularityFields₂.le_of_gal (e₁ ▸ fun g hg => by simpa using TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hg 1 (one_mem _))
  refine ⟨K₁, f₁, ⟨hF.trans h01, fun g hg h hh => ?_⟩, h01, fun P hP g hg => ?_⟩
  · rw [e₁] at hh ⊢
    refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx => ?_
    have := TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hh (g⁻¹ * x) (mul_mem (inv_mem hg) hx)
    simpa [mul_assoc] using this
  · have hgF : g ∈ Gal F := hg.2
    rw [e₁]
    refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x hx => ?_
    have : x⁻¹ * g * x ∈ loc F (x⁻¹ • P) :=
      Subgroup.mem_inf.2 ⟨mem_Dec_smul.2 (by simpa [mul_assoc] using hg.1),
        mul_mem (mul_mem (inv_mem hx) hgF) hx⟩
    exact hP _ (inv_mem hx) this

end IrreducibilityFromTraces
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
namespace IrreducibilityFromTraces
open BigImageIrreducibility
variable {l : ℕ} [Fact l.Prime]

def GaloisRepExistenceWithBound (C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π : Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → Q.Rb F ρb → Gen F ρb →
  Lev U π → HeckeCongruentResidual ι B U π ρb → ∃ R : Rep 2 (Ol l), Q.IsLiftWithInverseCyclotomicDet F ρb R ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)

theorem fam {C : ℕ} (hG : GaloisRepExistenceWithBound C) (hBc : Q.BcB) (hFl : L.SplitCMExtensionExists) (hGO : L.GenOf) (hLA : Z.LocalParameterDetOne₂) {k : Fld} [NumberField k]
    [IsCMField k] (ι : Ql l ≃+* ℂ) {ρb : Rep 2 (kl l)} {q : ℕ} {π : Cusp k (Fin 2)} (lt : C < l)
    (h2 : (2 : kl l) ≠ 0) (hsl : EllipticTateModule.SplC l k) (hb : Q.Rb k ρb) (hq : L.IsDecomposedGenericPrime k ρb q) (hF : Q.IsWeightZeroSphericalCongruent ι ρb π)
    {T₀ T₁ : Finset ℕ} (hlT : l ∈ T₀) (hqT : q ∉ T₀)
    (hT₀ : ∀ P hP, Off T₀ P → Sph π P ∧ ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X],
      (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly)
    (T₁T₀ : ∀ p ∈ T₁, p ∉ T₀) :
    ∃ (K : Fld) (r : Rep 2 (Ol l)) (B : Finset ℕ), FiniteDimensional ℚ K ∧ GalOver k K ∧ IsRep (Gal K) r ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ∧ (∀ g ∈ Gal K, eps l g * (gen r g).val.det = 1) ∧
      (∀ g ∈ Gal K, (red r g).val.trace = (ρb g).val.trace) ∧
      (∀ P hP, ¬ Off T₁ P → AutomorphyLiftingStatement.loc k P ≤ Gal K ∧ UnramifiedWithFrobeniusCharpoly ι K P r (hp2 π P hP)) ∧
      ∀ P hP, Off B P → Dec P ≤ Gal K → UnramifiedWithFrobeniusCharpoly ι K P r (hp2 π P hP) := by
  have hkp : kp k ≤ k := inf_le_left
  have fkp : FiniteDimensional ℚ (kp k) :=
    Module.Finite.of_injective (IntermediateField.inclusion hkp).toLinearMap (IntermediateField.inclusion hkp).injective
  obtain ⟨Z₁, z1, -, z3⟩ := AutomorphyLiftingStatement.reps fkp (fun P => P.IsMaximal ∧ ¬ Off T₁ P) T₁ (fun P h => h)
  obtain ⟨N, fN, hN⟩ := hb.fin
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' (AutomorphyLiftingStatement.fd_sup (inferInstance : FiniteDimensional ℚ k) fN)
  have gX : GalOver ⊥ X := ⟨bot_le, fun g _ h hh => nml g h hh⟩
  have hY : ∀ g ∈ Gal (X ⊔ cyc l), ρb g = 1 ∧ g ∈ Gal (cyc l) := fun g h => by
    rw [Gal_sup] at h
    have := Gal_anti le h.1
    rw [Gal_sup] at this
    exact ⟨hN g this, h.2⟩
  obtain ⟨-, NA, fNA, gNA, kNA⟩ := hLA k π hF.1.2.2
  obtain ⟨n, hn1, hn⟩ := Nat.exists_infinite_primes (T₀.sup id + l + 51)
  have nS : n ∉ T₀.erase l := fun h => by
    have h2 : id n ≤ T₀.sup id := Finset.le_sup (Finset.mem_of_mem_erase h)
    simp only [id] at h2
    omega
  obtain ⟨F, S', hkF, ⟨nF, cmF⟩, bF, lF, qF, SS', lS', qS', lvF, hU, dF, hZF⟩ :=
    hFl C l k (T₀.erase l) Z₁ X NA (X ⊔ cyc l) q n fX gX fNA gNA
      (AutomorphyLiftingStatement.fd_sup fX (fd_cyc (Nat.Prime.pos Fact.out))) (go_sup gX (PolarisedDeformation.mm1.galOver_cyc l)) lt hsl hq.1
      hq.2.2.1 hn (by omega) (by omega) (by simp) nS (fun h => hqT (Finset.mem_of_mem_erase h))
      (fun P m => have o := off_of T₁T₀ (z1 P m).1 (z1 P m).2
        ⟨(z1 P m).1, off_mono (Finset.erase_subset l T₀) o, o l hlT Fact.out⟩)
  have zP : ∀ P, P.IsMaximal → ¬ Off T₁ P → Off S' P ∧ AutomorphyLiftingStatement.loc k P ≤ Gal F ∧ Spl F P := by
    intro P hP no
    obtain ⟨P', m', g, hgk, e⟩ := z3 P ⟨hP, no⟩
    obtain ⟨o', hz'⟩ := hZF P' m'
    obtain ⟨hl', hs'⟩ := hz' g hgk
    subst e
    exact ⟨fun p hp pp => TotallyRealModularity.ModularityQuadraticParameters.nat_smul hgk (o' p hp pp), hl', hs'⟩
  have goodS : ∀ P (hP : P.IsMaximal), Off S' P → (l : Zb) ∉ P → Off T₀ P :=
    fun P _ o hl => off_erase (off_mono SS' o) hl
  have imF : ImA F ρb := img_up hkF hb.hom hb.img hY dF
  have rbF : Q.Rb F ρb := residualHypotheses_extend hkF inferInstance hb lF.2 imF
  obtain ⟨π₂, B, hB, lev₂, cg₂, eq₂⟩ := hBc l k F NA ι ρb π S' T₁ hkF hF kNA hb (irreducible_of_big_image imF)
    (fun P hP o => by
      by_cases hl : (l : Zb) ∈ P
      · exact hF.2.1 P hP hl
      · exact (hT₀ P hP (goodS P hP o hl)).1) (fun P hP no => (hU P hP no).2)
    (fun P hP no => ⟨(zP P hP no).1, (zP P hP no).2.1, (hT₀ P hP (off_of T₁T₀ hP no)).2⟩)
  obtain ⟨R, ⟨repR, detR, trR⟩, frR⟩ := hG l F ι B _ π₂ ρb bF lF lvF rbF (hGO l k F ρb q hkF hq qF) lev₂ cg₂
  obtain ⟨K, fK, gK, hFK, sp⟩ := exK hkF
  have nK : NumberField K := { to_finiteDimensional := fK }
  have hg := Gal_anti hFK
  have spT : ∀ P, P.IsMaximal → ¬ Off T₁ P → AutomorphyLiftingStatement.loc k P ≤ Gal K := fun P hP no => sp P fun x hx =>
    (zP _ (isMaximal_galois_smul₃ x hP) fun o => no fun p hp pp m => o p hp pp (natCast_mem_galois_smul hx m)).2.1
  have homG : IsHom (Gal F) (gen R) := fun a ha b hb' => by simp only [gen, repR.1 a ha b hb', map_mul]
  have homR : IsHom (Gal F) (red R) := fun a ha b hb' => by simp only [red, repR.1 a ha b hb', map_mul]
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff 2 l F K (gen R) inferInstance hFK homG
    (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (irr_red h2 rbF.hom homR trR imF)))
  have key : ∀ P hP, Off B P → Off T₀ P → Off S' P → Spl F P → AutomorphyLiftingStatement.loc k P ≤ Gal K → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP) := by
    intro P hP oB oT oS s hloc
    have f := frR P hP ⟨oB, fun h => h.2 oS, oT l hlT Fact.out, s⟩
    rw [eq₂ P hP oS (hloc.trans hg)] at f
    exact fr_up hFK hP ((loc_mono hkF).trans hloc) f
  refine ⟨K, R, B ∪ T₀ ∪ S', inferInstance, gK, ⟨fun a ha b hb' => repR.1 a (hg ha) b (hg hb'), repR.2.mono hg⟩, ss,
    fun g h => detR g (hg h), fun g h => trR g (hg h), fun P hP no => ⟨spT P hP no, ?_⟩, ?_⟩
  · simp only [Off, not_forall, not_not] at no
    obtain ⟨p, hpT, pp, hpP⟩ := no
    have no' : ¬ Off T₁ P := fun o => o p hpT pp hpP
    exact key P hP (off_one hP pp hpP fun h => hB p h hpT) (off_of T₁T₀ hP no') (zP P hP no').1 (zP P hP no').2.2
      (spT P hP no')
  · intro P hP o hD
    obtain ⟨o1, o3⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o1
    exact key P hP o1 o2 o3 (fun x hx => hg (hD hx.1)) (inf_le_left.trans hD)

end IrreducibilityFromTraces
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
namespace IrreducibilityFromTraces
variable {l : ℕ} [Fact l.Prime]

theorem red_tr (a : GL (Fin 2) (Ol l)) :
    (Matrix.GeneralLinearGroup.map (residue (Ol l)) a).val.trace = residue (Ol l) a.val.trace := by
  simp [Matrix.trace]

theorem conj_tr {E : Type} [Field E] (X a : GL (Fin 2) E) : (X * a * X⁻¹).val.trace = a.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

theorem conj_det {E : Type} [Field E] (X a : GL (Fin 2) E) : (X * a * X⁻¹).val.det = a.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]

end IrreducibilityFromTraces
open IrreducibilityFromTraces BigImageIrreducibility in
theorem Q.galKOf : Q.GalKOf := by
  rintro ⟨C, hG⟩ hBc hFl hGO hGQ - hLA pg ch
  refine ⟨C + 2, fun l _ k _ _ ι ρb q π hCl hsl hb hq hF => ?_⟩
  have h2 : (2 : kl l) ≠ 0 := fun h => by
    have c : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff (kl l) l 2).1 (by exact_mod_cast h))
    omega
  obtain ⟨B₀, hB₀⟩ := hF.2.2
  let T₀ := insert l B₀
  have hT₀ : ∀ P hP, Off T₀ P → Sph π P ∧ ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X],
      (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly :=
    fun P hP o => hB₀ P hP (off_mono (Finset.subset_insert _ _) o)
  obtain ⟨q', qT, hq'⟩ := hGQ l k ρb q T₀ inferInstance hb.hom hb.fin hq
  let I := {T : Finset ℕ // ∀ p ∈ T, p ∉ T₀}
  choose d r bad fd gal rep ss det trr frT frB using fun i : I =>
    fam (T₁ := i.1) hG hBc hFl hGO hLA ι (by omega) h2 hsl hb hq' hF (Finset.mem_insert_self _ _) qT hT₀ i.2
  have nd : ∀ i, NumberField (d i) := fun i => { to_finiteDimensional := fd i }
  let D : Set G := {φ | ∃ P, ∃ _ : P.IsMaximal, Off T₀ P ∧ IsFrob k P φ}
  have dense : (Gal k : Set G) ⊆ closure (Subgroup.closure D : Set G) := fun g hg => by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨P, φ, hP, o, -, hφt, hφ, -⟩ := near ch le_rfl inferInstance hg ht T₀
    exact ⟨φ, hφt, Subgroup.subset_closure ⟨P, hP, o, hφ⟩⟩
  have under : ∀ P, P.IsMaximal → Off T₀ P → ∃ p : ℕ, p ∉ T₀ ∧ p.Prime ∧ (p : Zb) ∈ P := fun P hP o => by
    obtain ⟨p, pp, hp⟩ := exPrime hP
    exact ⟨p, fun h => o p h pp hp, pp, hp⟩
  have fin : ∀ s : Finset G, (s : Set G) ⊆ D → ∃ i, (s : Set G) ⊆ Gal (d i) := fun s hs => by
    have h : ∀ φ : s, ∃ p : ℕ, p ∉ T₀ ∧ p.Prime ∧ ∃ P, ∃ _ : P.IsMaximal, (p : Zb) ∈ P ∧ IsFrob k P (φ : G) := fun φ => by
      obtain ⟨P, hP, o, h⟩ := hs φ.2
      obtain ⟨p, h0, h1, h2⟩ := under P hP o
      exact ⟨p, h0, h1, P, hP, h2, h⟩
    choose f f0 f1 f2 using h
    refine ⟨⟨Finset.univ.image f, fun p hp => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp; exact f0 x
    · obtain ⟨P, hP, h1, h2⟩ := f2 ⟨φ, hφ⟩
      exact (frT _ P hP fun o => o _ (Finset.mem_image_of_mem f (Finset.mem_univ ⟨φ, hφ⟩)) (f1 _) h1).1 ⟨frob_Dec h2, h2.1⟩
  have tr : ∀ i j, ∀ g ∈ Gal (d i) ⊓ Gal (d j), (r i g).val.trace = (r j g).val.trace := by
    intro i j g ⟨gi, gj⟩
    apply UnitarySimilitudeShimura.FromSplitPrimes.trace_eq_of_map_trace_eq
    by_contra ne
    have c1 : ContinuousOn (fun g => (gen (r i) g).val.trace) (Gal (d i)) :=
      continuous_id.matrix_trace.comp_continuousOn (rep i).2
    have c2 : ContinuousOn (fun g => (gen (r j) g).val.trace) (Gal (d j)) :=
      continuous_id.matrix_trace.comp_continuousOn (rep j).2
    have t := ((c1 g gi).continuousAt ((isOpen_Gal _).mem_nhds gi)).ne_iff_eventually_ne
      ((c2 g gj).continuousAt ((isOpen_Gal _).mem_nhds gj)) |>.1 ne
    have t' := (continuous_inv.tendsto g⁻¹).eventually (by simpa using t)
    have fL : FiniteDimensional ℚ ↥(d i ⊔ d j) := AutomorphyLiftingStatement.fd_sup (fd i) (fd j)
    have nL : NumberField ↥(d i ⊔ d j) := { to_finiteDimensional := fL }
    have gL : g⁻¹ ∈ Gal (d i ⊔ d j) := by
      rw [Gal_sup]; exact inv_mem (show g ∈ Gal (d i) ⊓ Gal (d j) from ⟨gi, gj⟩)
    obtain ⟨P, φ, hP, o, hD, hφt, hφ, -⟩ := near ch le_rfl fL gL t' (bad i ∪ bad j)
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
    have p1 : IsFrob (d i) P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff le_sup_left hP (inf_le_left.trans hD)).2 φ).1 hφ
    have p2 : IsFrob (d j) P φ := ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff le_sup_right hP (inf_le_left.trans hD)).2 φ).1 hφ
    have f1 := frB i P hP o1 (hD.trans (Gal_anti le_sup_left))
    have f2 := frB j P hP o2 (hD.trans (Gal_anti le_sup_right))
    have e := Polynomial.map_injective _ ι.toRingHom.injective ((f1.2 φ p1).trans (f2.2 φ p2).symm)
    apply hφt
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  obtain ⟨R, iR, sR, hR⟩ := pg l 2 k I d r D (fun i => ⟨fd i, gal i, rep i, ss i⟩)
    (fun φ ⟨_, _, _, h⟩ => h.1) dense fin tr
  have one : ∀ φ ∈ D, ∃ i, φ ∈ Gal (d i) := fun φ h => by
    obtain ⟨i, hi⟩ := fin {φ} (by simpa using h)
    exact ⟨i, hi (by simp)⟩
  refine ⟨R, ⟨iR, fun g hg => ?_, fun g hg => ?_⟩, T₀, fun P hP o => ⟨(hT₀ P hP o).1, ?_⟩⟩
  · by_contra ne
    have c : ContinuousOn (fun g => eps l g * (gen R g).val.det) (Gal k) :=
      (GaloisComparison.eps_cont l).continuousOn.mul (continuous_id.matrix_det.comp_continuousOn iR.2)
    have t := ((c g hg).continuousAt ((isOpen_Gal _).mem_nhds hg)).eventually_ne ne
    obtain ⟨P, φ, hP, o, -, hφt, hφ, -⟩ := near ch le_rfl inferInstance hg t T₀
    apply hφt
    obtain ⟨i, m⟩ := one φ ⟨P, hP, o, hφ⟩
    obtain ⟨X, hX⟩ := hR i
    have := det i φ m
    rwa [hX φ m, conj_det] at this
  · obtain ⟨N, fN, hN⟩ := hb.fin
    obtain ⟨M, fM, hM⟩ := exists_ker' (inferInstance : FiniteDimensional ℚ k) iR
    have fA : FiniteDimensional ℚ ↥(k ⊔ N ⊔ M) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup inferInstance fN) fM
    obtain ⟨P, φ, hP, o, -, -, hφ, u⟩ := near ch (le_sup_left.trans le_sup_left) fA hg Filter.univ_mem T₀
    have uM : g⁻¹ * φ ∈ Gal M := Gal_anti le_sup_right u
    have uN : g⁻¹ * φ ∈ Gal k ⊓ Gal N := by
      have := Gal_anti (le_sup_left (b := M)) u
      rwa [Gal_sup] at this
    have e : g * (g⁻¹ * φ) = φ := by group
    have e1 : red R φ = red R g := by
      rw [← e]; exact LiftingHypothesesRestriction.red_one_of iR.1 hg uN.1 ((hM _).1 uM).2
    have e2 : ρb φ = ρb g := by
      have := hb.hom g hg _ uN.1
      rwa [hN _ uN, mul_one, e] at this
    obtain ⟨i, m⟩ := one φ ⟨P, hP, o, hφ⟩
    obtain ⟨X, hX⟩ := hR i
    have e3 : (R φ).val.trace = (r i φ).val.trace := UnitarySimilitudeShimura.FromSplitPrimes.trace_eq_of_map_trace_eq (by
      show (gen R φ).val.trace = (gen (r i) φ).val.trace
      rw [hX φ m, conj_tr])
    rw [← e1, ← e2, ← trr i φ m]
    simp only [red, red_tr, e3]
  · obtain ⟨p, h0, h1, h2⟩ := under P hP o
    let i : I := ⟨{p}, by simpa using h0⟩
    obtain ⟨s, f⟩ := frT i P hP fun o' => o' p (by simp [i]) h1 h2
    obtain ⟨X, hX⟩ := hR i
    exact UnitarySimilitudeShimura.FromSplitPrimes.frobeniusPolynomial_of_iso_of_decomposition_le (gal i).1 hP s ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩ f
end ModularityOverCMFields
end
end
