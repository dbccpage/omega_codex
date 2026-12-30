import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace Z
theorem gal_sup {M L : Fld} {g : G} (h : g ∈ Gal (M ⊔ L)) : g ∈ Gal M ∧ g ∈ Gal L :=
  ⟨IntermediateField.fixingSubgroup_antitone le_sup_left h, IntermediateField.fixingSubgroup_antitone le_sup_right h⟩
theorem gal_le {M L : Fld} (hl : M ≤ L) {g : G} (h : g ∈ Gal L) : g ∈ Gal M :=
  IntermediateField.fixingSubgroup_antitone hl h
theorem innerAut_one {n : ℕ} {K : Type} [Field K] : C.inn (1 : Mat n K) = id := by
  funext M; simp [C.inn]
theorem adjoint_eq_one_of_isTargetRep {L : Fld} {S : Sg (kp L)} {n q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)}
    {om : G →* (kl q)ˣ} (h : IsTargetRep B T om) (k : FunctionFieldGaloisGroup (kp L)) (hk : S.σ k = 1) : B.Ad k = 1 := by
  have h1 : S.σ k ∈ Gal L := hk ▸ one_mem _
  have h2 : T 1 = 1 := by
    have := h.hom 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (left_eq_mul.mp this)
  apply Equiv.ext; intro M
  rw [B.adi k h1, h.hρ k h1, hk, h2]
  simp [C.inn]
theorem dec_conj {P : Ideal Zb} {s g : G} (h : g ∈ Dec (s • P)) : s⁻¹ * g * s ∈ Dec P := by
  have h' : g • s • P = s • P := h
  show (s⁻¹ * g * s) • P = P
  rw [mul_smul, mul_smul, h', inv_smul_smul]
theorem conj_mem_inertia_of_mem_smul {P : Ideal Zb} {s g : G} (h : g ∈ Ine (s • P)) : s⁻¹ * g * s ∈ Ine P := by
  intro x
  have := h (s • x)
  have h2 : g • s • x - s • x ∈ s • P := this
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h2
  simpa [smul_sub, mul_smul] using h2
theorem mem_decomposition_of_mem_inertia₅ {P : Ideal Zb} {g : G} (h : g ∈ Ine P) : g ∈ Dec P := Ideal.inertia_le_stabilizer P h
theorem l_mem {P : Ideal Zb} {s : G} {l : ℕ} (h : (l : Zb) ∈ s • P) : (l : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
  have : s⁻¹ • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l
  rwa [this] at h
theorem iso_tw {n : ℕ} {K : Type} [Field K] (H : Subgroup G) (r r' : Rep n K) (X : GL (Fin n) K) (η : G → Kˣ)
    (h : Iso H (TensorProductLifting.tw (fun τ => X * r τ * X⁻¹) η) r') : Iso H (TensorProductLifting.tw r η) r' := by
  obtain ⟨Y, hY⟩ := h
  refine ⟨Y * X, fun g hg => ?_⟩
  rw [hY g hg]
  have : ∀ Z : GL (Fin n) K, TensorProductLifting.dg (fun _ => η) g * Z = Z * TensorProductLifting.dg (fun _ => η) g := by
    intro Z; apply Units.ext
    ext i j
    simp [TensorProductLifting.dg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  simp only [TensorProductLifting.tw, mul_inv_rev, mul_assoc]
  rw [← mul_assoc _ X, this X, mul_assoc]
end Z
open Z
theorem res2_of (sig : ConstantActionExists) (img : PlaceImageStatement) (gm : ConjugationTransportExists) (om : CyclotomicCharacterPowerExists) (prx : PolarisedRepConstruction) (spc : SpecialisationStatement) (polarisation_matrix_form : PolarisationMatrixForm) (brauerNesbittIrreducibleCase_holds : C.BrauerNesbittIrreducibleCase)
    (tf0 : FamilyPolarisedRepresentation) (goursatTransport_holds : GoursatTransport) (targetRepModP_holds : TargetRepModP) (targetRepModL_holds : TargetRepModL) (key : KeyPolarisedMatching) (referencePointDivisionPlace_holds : ReferencePointDivisionPlace) (rfl' : ReferencePointLocal) (referencePointComplexConj_holds : ReferencePointComplexConj) (fi : OpenSubgroupFiniteIndex₂)
    (kx : KX) (moretBaillyAdjointAction_holds : MoretBaillyAdjointAction) (exists_place_representatives_division : PlaceRepresentativesExist) (good : GoodParameterAtPrime) (out : ResidualMatchingConclusion) (trl : TwistingCharacterTrivial) (unr : TwistCharacterUnramified) : ResidualMatchRationalPolarisation := by
  intro N n u p l _ _ jp jl Jp Jl Fp Fl L D c ρb hJ par hpl hpN hlN hp1 hl1 hpn hp2 auxiliary_condition fd hK0 hout hc hc0 hD hDl
    rok hirr hex locm hL
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := gm img N n u L c S par hK0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Y, hY⟩ := goursatTransport_holds N n u p l jp jl Jp Jl Fp Fl L c S Θ par hp1 hpn cm auxiliary_condition
  obtain ⟨Ap, tp, hAp⟩ := tf0 prx spc N n u p jp Jp Fp L c S Θ Y op par cm hK0 hout hc hc0 hop
    (polarisation_matrix_form brauerNesbittIrreducibleCase_holds N n u p jp Jp Fp par hp1 auxiliary_condition.residual_irreducible_at_p) auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := tf0 prx spc N n u l jl Jl Fl L c S Θ 1 ol par cm hK0 hout hc hc0 hol
    (polarisation_matrix_form brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par hl1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr := hY Ap Al hAp hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨Bp, gp, rBp, jBp⟩ := targetRepModP_holds prx N n p L S ρb op cm hop rok hJ
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  obtain ⟨k1, k2⟩ := key n p l L S Ap Bp Al Bl p0 gr rBp jBp hBl
  obtain ⟨K, Kn, Ko, Ki, Kp⟩ := kx N n p l L S c Fp.R Fl.R op ol Ap Bp Al Bl ρb _ p0 hN hc0 cm tp tl gp gl
  obtain ⟨Ss, s1, s2, s3⟩ := exists_place_representatives_division p l L D Fact.out cm.tr.1 hD
  have spl : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ D ∨ (l : Zb) ∈ P) → loc (kp L) P ≤ Gal L := by
    rintro P hP (h | h)
    · exact hD.spl P h
    · exact (hL P hP h).2.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : HasReferencePoint Ap Bp p0 (loc (kp L) P) := by
        rcases (s1 P hP).2 with h | h
        · obtain ⟨Y', μ, -, hμ⟩ := locm P h
          exact referencePointDivisionPlace_holds N n p L S c Fp.R op Ap Bp ρb p0 P hN hc0 par.np hpn cm tp gp gr.rat rok (hD.spl P h)
            (hirr P h) ⟨Y', μ, hμ⟩
        · have := hL P (s1 P hP).1 h
          exact rfl' N n p L S c Fp.R op Ap Bp ρb p0 P hN hc0 cm tp gp this.2.1 this.2.2
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  have hodd : Odd n := par.np.odd_of_ne_two par.n2
  obtain ⟨M, a, pb, gal, tr, ha, hd, hfix, hS⟩ := moretBaillyAdjointAction_holds img fi (kp L) S _ (Ap.Ad.prod Al.Ad) (Bp.Ad.prod Bl.Ad) K p0 Ss
    (Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩) k₀ cm.tr (fun P hP => (s1 P hP).1) s2
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h)) Kn Ko Ki
    (fun h hh => by
      obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
      simp [Prod.ext_iff, a1, a2, a3, a4])
    (fun k hk => by simp [Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk])
    (fun h => by
      obtain ⟨k, e1, e2, e3⟩ := k1 h
      exact ⟨k, e1, Prod.ext e2 e3⟩)
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (referencePointComplexConj_holds N n p L S c Fp.R op Ap Bp ρb p0 s hN hc0 hodd hp2 cm tp gp gr.isProjRationalOutside jBp hs)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L M S c a Fp.R op Ap Bp ρb pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L M S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ D ∨ (l : Zb) ∈ P) → loc (kp L) P ≤ Gal M := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s3 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (M ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P := ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [(hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P (s1 P hP).1 (s1 P hP).2 hm⟩
  refine ⟨M, a, η, η', tr, gal, ha, fun P h => splM P (hD.max P h) (Or.inl h), fun P h h' => splM P h (Or.inr h'),
    ?_, iso_tw _ _ _ X _ isol, isop, cdl, cdp, ?_, ?_⟩
  · intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s3 P' hP' (Or.inr h)
    exact good N P s a c hN (s1 P hP).1 (hS P hP s⁻¹ (inv_mem hs)).2.1 (hL _ hP' h).1
  · intro P' hP' h τ hτ
    obtain ⟨P, hP, s, hs, rfl⟩ := s3 P' hP' h
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  · intro P' h τ hτ
    obtain ⟨P, hP, s, hs, rfl⟩ := s3 P' (hD.max P' h) (Or.inl h)
    have hPD : P ∈ D := by simpa using hD.inv _ h s⁻¹ (inv_mem hs)
    obtain ⟨w, g, g₂, w1, -, g1, g2, e1, e2, e3, e4, e5⟩ := setup P hP s hs τ (mem_decomposition_of_mem_inertia₅ hτ.1) hτ.2
    obtain ⟨m, hm, hm'⟩ := hex _ h
    obtain ⟨Y', μ, hμ1, hμ⟩ := locm P hPD
    have h0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne']; exact hc0.symm
    obtain ⟨-, -, X0, hX0⟩ := tp.spc 0 p0 L h0 cm.fd le_rfl (zero_mem _)
    have hi : μ (S.σ g₂) = 1 := hμ1 _ ⟨e2 ▸ conj_mem_inertia_of_mem_smul hτ.1, e3.2⟩
    have hr : red (Fp.R c 0) (S.σ g₂) = Y' * ρb (S.σ g₂) * Y'⁻¹ := by
      apply Units.ext
      rw [hμ _ e3, hi]; simp
    have := hη g g1 (g2 ▸ hτ.2)
    rw [← g2]
    refine unr n p L S Ap Bp ρb op K w g g₂ _ (X0 * Y') m hn cm gp (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.1⟩) e3.2
      ?_ (tp.lamD 0 p0 h0 g₂ e1 e3.2) e4 e5 this hm ?_
    · rw [hX0 g₂ e1 e3.2, hr]; group
    · rw [g2]; exact hm' τ ⟨hτ.1, (gal_sup hτ.2).2⟩
end DworkFamily.R
