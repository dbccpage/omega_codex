import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open TotallyRealModularity (hp2 pl IsEllipticCurveGaloisRep SphericalWithParameterAt sE PotentialModularityGaloisCM HasIrreducibleReduction)
noncomputable section
namespace ModularityOverCMFields
namespace LiftingChainCMField
variable {l : ℕ} [Fact l.Prime]

theorem ind_hom {F M : Fld} {σ : Fin 2 → G} {θ : G → (Ol l)ˣ} {T : Rep 2 (Ol l)} (hθ : IsHom (Gal M) θ)
    (hσ : ∀ j, σ j ∈ Gal F) (hc : ∀ g ∈ Gal F, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (I : TensorProductLifting.IsInd F M σ θ T) :
    IsHom (Gal F) T := fun a ha b hb => by
  choose p hp hu using fun i => hc (a⁻¹ * σ i) (mul_mem (inv_mem ha) (hσ i))
  have e1 : ∀ i j, (σ i)⁻¹ * a * σ j ∈ Gal M ↔ j = p i := fun i j =>
    ⟨fun hm => hu i j (by simpa [mul_assoc] using inv_mem hm),
      fun e => by subst e; simpa [mul_assoc] using inv_mem (hp i)⟩
  refine Units.ext ?_
  ext i k
  have q := (e1 i _).2 rfl
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (p i) (fun j _ hj => by
    rw [I a ha i j, if_neg (by rw [e1]; exact hj), zero_mul]) (by simp), I a ha, if_pos q, I b hb,
    I _ (mul_mem ha hb)]
  have e : (σ i)⁻¹ * (a * b) * σ k = ((σ i)⁻¹ * a * σ (p i)) * ((σ (p i))⁻¹ * b * σ k) := by group
  rw [e]
  simp only [mul_mem_cancel_left q]
  split_ifs with x
  · rw [hθ _ q _ x, Units.val_mul]
  · simp

theorem det_one {R : Rep 2 (Ol l)} {g : G} (hg : g ∈ Gal (cyc l)) (hd : eps l g * (gen R g).val.det = 1) :
    (red R g).val.det = 1 := by
  obtain ⟨e, he, he'⟩ := eps_res (l := l) g
  have e1 : residue (Ol l) e = 1 := by rw [he', modCyclotomicCharacter_one hg]; simp
  have g1 : (gen R g).val.det = ((R g).val.det : Ql l) :=
    (RingHom.map_det (algebraMap (Ol l) (Ql l)) (R g).val).symm
  have r1 : (red R g).val.det = residue (Ol l) (R g).val.det :=
    (RingHom.map_det (residue (Ol l)) (R g).val).symm
  rw [← he, g1] at hd
  have d1 : e * (R g).val.det = 1 := Subtype.ext hd
  have d2 := congrArg (residue (Ol l)) d1
  simp only [map_mul, map_one, e1, one_mul] at d2
  rw [r1, d2]

theorem irreducible_reduction_of_isLiftingTarget (hI : ImIrr) {F : Fld} {U : Set (Ideal Zb)} {R : Rep 2 (Ol l)} (h5 : 5 < l) (t : Tg₀ F U R) :
    Irr (Gal F) (red R) :=
  TotallyRealModularity.ModularityQuadraticParameters.irr_mono inf_le_left (hI l F (red R) h5 t.rep.1.red
    (fun g hg => det_one hg.2 (t.det g hg.1)) t.img)

theorem irr_seed {F M : Fld} {θ σ} {T S : Rep 2 (Ol l)} (D : IsDihedralCMDatum F M θ σ T)
    (e : ∀ g ∈ Gal F, (AutomorphyLiftingStatement.red T g).val.charpoly = (AutomorphyLiftingStatement.red S g).val.charpoly) (hS : IsHom (Gal F) S)
    (i : Irr (Gal F) (red S)) : Irr (Gal F) (red T) := by
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  refine PolarisedDeformation.ka.irr_of_tr two_pos (ind_hom (PolarisedDeformation.hf.c1_hom D.rep) D.cos.1 D.cos.2 D.ind).red hS.red i fun g hg => ?_
  rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, e g hg]

theorem cg_seed {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) {π : Cusp F (Fin 2)} {U : Set (Ideal Zb)}
    (T S : Rep 2 (Ol l)) (h : ∀ P hP, Sph π P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι F P T (hp2 π P hP)))
    (e : ∀ g ∈ Gal F, (red T g).val.charpoly = (red S g).val.charpoly) : HeckeCongruentResidual ι ∅ U π (red S) :=
  fun P hP c φ f => ⟨(T φ⁻¹).val.charpoly, by
    have := ((h P hP).2 c.2.2.1).2 φ f
    rw [TotallyRealModularity.HeckeCharpolyCongruence.charpoly_gen_eq_map] at this
    exact this, by rw [← TotallyRealModularity.HeckeCharpolyCongruence.charpoly_red_eq_map, e _ (inv_mem f.1)]⟩

theorem cg_int {l' : ℕ} [Fact l'.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (ι' : Ql l' ≃+* ℂ)
    {π : Cusp F (Fin 2)} {U : Set (Ideal Zb)} {R : Rep 2 (Ol l)} {S : Rep 2 (Ol l')}
    (cmp : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → (l' : Zb) ∉ P → ∀ φ, IsFrob F P φ → ∃ H : ℤ[X],
      (S φ⁻¹).val.charpoly = H.map (Int.castRingHom _) ∧ (red R φ⁻¹).val.charpoly = H.map (Int.castRingHom _))
    (f : ∀ P hP, Cmp l' F ∅ U P → UnramifiedWithFrobeniusCharpoly ι' F P S (hp2 π P hP)) : HeckeCongruentResidual ι {l'} U π (red R) := fun P hP c φ hφ => by
  have hl' : (l' : Zb) ∉ P := c.1 l' (Finset.mem_singleton_self l') Fact.out
  obtain ⟨H, h1, h2⟩ := cmp P hP c.2.1 c.2.2.1 hl' φ hφ
  have fr := (f P hP ⟨fun p hp => absurd hp (by simp), c.2.1, hl', c.2.2.2⟩).2 φ hφ
  rw [TotallyRealModularity.HeckeCharpolyCongruence.charpoly_gen_eq_map, h1, Polynomial.map_map, Polynomial.map_map] at fr
  refine ⟨H.map (Int.castRingHom _), ?_, ?_⟩
  · rw [← fr, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  · rw [h2, Polynomial.map_map]
    congr 1
end LiftingChainCMField

theorem chainOf : ChainOf := by
  rintro ⟨C, hL⟩ hT hS hI
  refine ⟨max C 5, fun l l' _ _ F _ U R S ι h => ?_⟩
  obtain ⟨ι'⟩ : Nonempty (Ql l' ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l'
  obtain ⟨M, θ, σ, T, D, e⟩ := h.dih
  obtain ⟨-, cm⟩ := D.cm.1
  have up : ∀ {p : ℕ}, Lrg (max C 5) p F → Lrg C p F ∧ 5 < p := fun a =>
    ⟨⟨lt_of_le_of_lt (le_max_left _ _) a.1, a.2⟩, lt_of_le_of_lt (le_max_right _ _) a.1⟩
  obtain ⟨a1, a2⟩ := up h.lrg.1
  obtain ⟨b1, b2⟩ := up h.lrg.2
  have iS := LiftingChainCMField.irreducible_reduction_of_isLiftingTarget hI b2 h.tg.2.toTg₀
  have iR := LiftingChainCMField.irreducible_reduction_of_isLiftingTarget hI a2 h.tg.1.toTg₀
  obtain ⟨π₀, w, s⟩ := hS l' F M ι' θ σ T D (LiftingChainCMField.irr_seed D e h.tg.2.rep.1 iS)
  have l₀ : Lev U π₀ := ⟨w, fun P hP _ => (s P hP).1, fun P m => PolarisedDeformation.kb.iwa_of_sph₂ (s P (h.lv.1.max P m)).1⟩
  obtain ⟨π₁, c1', f₁⟩ := hL l' F ι' ∅ U π₀ S h.bs b1 h.lv.2 h.tg.2 l₀ (LiftingChainCMField.cg_seed ι' T S s e) (hT F π₀ w) h.has.2
  obtain ⟨π, c, f⟩ := hL l F ι {l'} U π₁ R h.bs a1 h.lv.1 h.tg.1 c1' (LiftingChainCMField.cg_int ι ι' h.cmp f₁) (hT F π₁ c1'.1) h.has.1
  exact ⟨π, c, iR, f⟩
namespace LiftingChainCMField
section
variable {K : Fld} [NumberField K]

def gd (W : WeierstrassCurve K) (v : TotallyRealModularity.Pl K) : Prop := ∀ P hP, pl K P hP = v → IsGoodAtConjugatePlaces W P

theorem isMaximal_galois_smul₂ (u : G) {Q : Ideal Zb} (hQ : Q.IsMaximal) : (u • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

theorem eventually_goodReduction₂ (gm : TotallyRealModularity.GoodModelsExist) (W : WeierstrassCurve K) [W.IsElliptic] : ∀ᶠ v in cofinite, gd W v := by
  obtain ⟨B, hB⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_good gm W
  refine (AutomorphyLifting.SplitPrimesAndLiftingRestatement.ev_off (F := K) B).mono fun v hv P hP e g hg => ?_
  have hO : Off B P := hv P (by rw [← e]; rfl)
  exact ⟨isMaximal_galois_smul₂ g hP, hB _ _ fun p hp pp => TotallyRealModularity.ModularityQuadraticParameters.nat_smul hg (hO p hp pp)⟩

theorem good_of_isGoodAtConjugatePlaces (W : WeierstrassCurve K) {P : Ideal Zb} (hP : P.IsMaximal) (h : IsGoodAtConjugatePlaces W P) : gd W (pl K P hP) := by
  intro P' hP' e g hg
  have := hP
  have := hP'
  obtain ⟨u, hu, rfl⟩ := CharactersWithLocalConditions.trans_primes K P P' (congrArg (·.asIdeal) e).symm
  rw [← mul_smul]
  exact h (g * u) (mul_mem hg (Gal_anti inf_le_left hu))

theorem satakeParameter_curve_prod (W : WeierstrassCurve K) (v : TotallyRealModularity.Pl K) : (sE W v).prod = 1 := by
  set f : ℂ[X] := X ^ 2 - C ((TotallyRealModularity.a W v : ℂ) / (√(TotallyRealModularity.q v) : ℝ)) * X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have := (IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic hm
  rw [hd] at this
  simpa [hf, sE] using this.symm

theorem potentialModularitySplitPlaces_of_bigImage (gm : TotallyRealModularity.GoodModelsExist) (st : Setup) {C : ℕ} (hC : ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F : Fld) [NumberField F]
    (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) (ι : Ql l ≃+* ℂ), LiftingChainData C F U R S →
    ∃ π : Cusp F (Fin 2), Lev U π ∧ Irr (Gal F) (red R) ∧ ∀ P hP, Cmp l F {l'} U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP))
    [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic] (hb : HasUniformlyBigImage K (W.map (algebraMap K Qb))) :
    PotentialModularitySplitPlaces₂ K (gd W) (sE W) := by
  intro Z hZ
  have hZ' : ∀ P ∈ Z, IsGoodAtConjugatePlaces W P := fun P m => let ⟨hP, h⟩ := hZ P m; h P hP rfl
  obtain ⟨l, l', i1, i2, F, U, R, S, hKF, hE, hc, hz⟩ := st C K W Z hb hZ'
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨M, θ, σ, T, D, -⟩ := hc.dih
  obtain ⟨nf, cm⟩ := D.cm.1
  obtain ⟨π, hL, -, hF⟩ := hC l l' F U R S ι hc
  obtain ⟨B₁, hB₁⟩ := hc.lv.1.fin
  obtain ⟨B₂, hB₂⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_good gm W
  have key : ∀ P hP, P ∉ U → (l : Zb) ∉ P → (l' : Zb) ∉ P → Spl F P → TotallyRealModularity.Good W (pl K P hP) → loc K P ≤ Gal F →
      SphericalWithParameterAt K (sE W) π P hP := fun P hP hU hl hl' hs hG hloc =>
    TotallyRealModularity.ModularityQuadraticParameters.sphericalWithParameterAt_of_frobenius_poly ι W hE hKF hP hl hG hloc (hL.2.1 P hP hU)
      (hF P hP ⟨fun p hp pp => by rw [Finset.mem_singleton.1 hp]; exact hl', hU, hl, hs⟩)
  refine ⟨F, nf, cm, π, insert l (insert l' (B₁ ∪ B₂)), hKF, hL.1, ?_, ?_⟩
  · intro P hP o hD
    obtain ⟨h1, h2⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert (Fact.out) o
    obtain ⟨h3, h4⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert (Fact.out) h2
    obtain ⟨h5, h6⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union h4
    exact key P hP (fun hU => hB₁ P hU h5) h1 h3 (inf_le_left.trans hD) (hB₂ P hP h6) (inf_le_left.trans hD)
  · intro P hPZ g hg
    obtain ⟨hl, hl', hzz⟩ := hz P hPZ
    have hg' : g ∈ Gal (kp K) := Gal_anti inf_le_left hg
    obtain ⟨hloc, hs, hU⟩ := hzz g hg'
    refine ⟨hloc, fun hP' => ?_⟩
    obtain ⟨_, hG⟩ := hZ' P hPZ g hg'
    exact key _ hP' hU (TotallyRealModularity.ModularityQuadraticParameters.nat_smul hg hl) (TotallyRealModularity.ModularityQuadraticParameters.nat_smul hg hl') hs hG hloc
end
end LiftingChainCMField

theorem mod2Of : Mod2Of := by
  rintro gm st ⟨C, hC⟩ pm eg K _ _ W _ hb
  obtain ⟨l, l', i1, i2, F, U, R, S, hKF, hE, hc, -⟩ := st C K W ∅ hb (by simp)
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨M, θ, σ, T, D, -⟩ := hc.dih
  obtain ⟨nf, -⟩ := D.cm.1
  obtain ⟨-, -, hI, -⟩ := hC l l' F U R S ι hc
  have hg := LiftingChainCMField.eventually_goodReduction₂ gm W
  have h1 := pm K (LiftingChainCMField.gd W) (sE W) hg l ι R
    (TotallyRealModularity.ModularityQuadraticParameters.irrD gm ι W hE (TotallyRealModularity.ModularityQuadraticParameters.irr_mono (Gal_anti hKF) hI)) (LiftingChainCMField.potentialModularitySplitPlaces_of_bigImage gm st hC W hb)
  obtain ⟨π, w, hM⟩ := eg K (LiftingChainCMField.gd W) (sE W) hg (Eventually.of_forall (LiftingChainCMField.satakeParameter_curve_prod W)) h1
  exact ⟨π, w, fun P hP h => hM P hP (LiftingChainCMField.good_of_isGoodAtConjugatePlaces W hP h)⟩
end ModularityOverCMFields
