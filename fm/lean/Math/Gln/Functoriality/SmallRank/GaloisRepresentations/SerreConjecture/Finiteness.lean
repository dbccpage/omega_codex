import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CoefficientField
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.UnramifiedFamily
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightTilings
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ParallelWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SubgroupsNormalizedBySL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Polarization
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugationTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PrimeField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.HilbertFormStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HarrisIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.BrauerDataLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.UnipotentTameInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.EvenCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.H

open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res in
open AutomorphyLifting.E AutomorphyLifting.AuxiliaryPlaceCoefficients in
theorem automorphyLiftingFiniteness_of_DimLe_of_At_of_ExpF (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hSY : AutomorphyLifting.E.SystemSmallAuxiliaryLevel) (hSV : AutomorphyLifting.T.SuppV) (hSm : AutomorphyLifting.T.SmoothUnramifiedPoint) (hCF : PolarisedDeformation.C.CopFlat)
    (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hBE : PerfectRingCohomology.T.BoxEta) (hDL : PerfectRingCohomology.T.DimLe) (hAt : AutomorphyLifting.E.At) (hE : BaseChangeAndInduction.LocalExponentBounds) : AutomorphyLiftingFiniteness := by
  intro l a _ K _ ι π' R' T₁ hk hB hR1 hl1 hc1
  have ha : 0 < a := by have := hk.one; omega
  obtain ⟨-, B, hAtt⟩ := hk.att
  obtain ⟨P₃, m3, o3, n3, s3⟩ := ex_place (l := l) K B
  have f3 := (hAtt P₃ m3 o3).2
  obtain ⟨T, hs, h3, hT, hC, hTm⟩ := exists_place_representatives hk.bf.fd m3 s3 n3 T₁
    (fun P hP => ⟨hR1.1 P hP, hl1 P hP⟩) hR1.2
  obtain ⟨E₁, f₁, H⟩ := _root_.TotallyRealModularity.H.l.fin0 hPA hSY hSV hCF hBR hBE hDL hE TameTaylorWilesSystems.tameGal hk hB m3 s3 n3 f3 hT hC h3 hTm
  refine ⟨E₁, f₁, fun E hE₁ fE A r _ _ hlift polarization_condition hunr hLim g hg => ?_⟩
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have hi := H E hE₁ fE A r ⟨hlift, polarization_condition, fun P hP hO _ g hg => hunr P hP ((hC P hP).1 hO).2 g hg,
    fun i => i.elim0⟩ hunr (fun P hP hl => by
      obtain ⟨P', hP', s⟩ := hc1 P (hTm P hP).1 hl
      rw [← hT.2 P' (hs hP') P hP s]
      exact hLim P' hP') g hg (a - 1)
  have tr := Matrix.trace_eq_neg_charpoly_coeff (r g).val
  rw [Fintype.card_fin] at tr
  rw [tr]
  exact hi.neg

end TotallyRealModularity.H

end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Pol FieldTower₃ tn kp CM)
open PolarisedDeformation.mk1 (cs tensor_cj_left isLift_tensor lift_iff trace_tensor_val cont_conj₂)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.H.f
variable {l n : ℕ} [Fact l.Prime]

lemma of_cm (L : Fld) [NumberField L] [IsCMField L] {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∉ Gal L := by
  intro h
  obtain ⟨φ, hφ⟩ := hc
  let ψ : L →+* ℂ := φ.comp (algebraMap L Qb)
  have hr : ComplexEmbedding.IsReal ψ := by
    refine ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_)
    rw [ComplexEmbedding.conjugate_coe_eq]
    have e : c (x : Qb) = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h x x.2
    have := hφ (x : Qb)
    rw [e] at this
    exact this.symm
  have a := IsTotallyComplex.isComplex (K := L) (InfinitePlace.mk ψ)
  exact InfinitePlace.not_isReal_iff_isComplex.2 a (InfinitePlace.isReal_mk_iff.2 hr)

lemma not_gal' (L : Fld) [NumberField L] [IsCMField L] {L' : Fld} (hL : CM (kp L') L') (h : L ≤ L') {s : G}
    (hs : s ∈ Gal (kp L')) (hn : s ∉ Gal L') : s ∉ Gal L := fun z => by
  obtain ⟨c, hc⟩ := PolarisedDeformation.mh1.exists_conj
  have a := hL.two s hs c (PolarisedDeformation.kb.conj_mem hc) hn (hL.cx c hc)
  exact of_cm L hc (by simpa using mul_mem (inv_mem z) (Gal_anti h a))

lemma hom_of_iso {A : Type} [CommRing A] {H : Subgroup G} {ρ ρ' : Rep n A} (i : Iso H ρ ρ') (h : IsHom H ρ') : IsHom H ρ := by
  obtain ⟨X, e⟩ := i
  have e' : ∀ g ∈ H, ρ g = X⁻¹ * ρ' g * X := fun g hg => by rw [e g hg]; group
  intro a ha b hb
  rw [e' _ (mul_mem ha hb), e' _ ha, e' _ hb, h a ha b hb]
  group

lemma kill {E : Cf l} (A : CompleteNoetherianLocalAlgebra E) [IsDomain A.R] (l0 : (l : A.R) = 0) {o : OE E} (ho : rs E o = 0) :
    algebraMap (OE E) A.R o = 0 := by
  have hm : o ∈ maximalIdeal (OE E) := by
    by_contra z
    have u : IsUnit o := by simpa using z
    exact (u.map (rs E)).ne_zero ho
  have n1 := mem_lam.1 hm
  have lp : l.Prime := Fact.out
  have l0' : ((l : OE E) : Ql l) ≠ 0 := by simpa using lp.ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 l0') n1
  obtain ⟨c, hc⟩ := dvd_of_norm (a := (l : OE E)) (b := o ^ k) l0' (by simpa using hk.le)
  have := congrArg (algebraMap (OE E) A.R) hc
  rw [map_pow, map_mul, map_natCast, l0, zero_mul] at this
  exact IsNilpotent.eq_zero ⟨k, this⟩

lemma exists_map_eq_of_entries_mem {E : Cf l} (Y₀ : GL (Fin n) (Ol l)) (a : ∀ i j, ((Y₀.val i j : Ol l) : Ql l) ∈ E)
    (b : ∀ i j, (((Y₀⁻¹).val i j : Ol l) : Ql l) ∈ E) : ∃ Y : GL (Fin n) (OE E), map (coefficientRingInclusion₂ E) Y = Y₀ := by
  let M : Matrix (Fin n) (Fin n) (OE E) := fun i j => ⟨_, a i j, (Y₀.val i j).2⟩
  let M' : Matrix (Fin n) (Fin n) (OE E) := fun i j => ⟨_, b i j, ((Y₀⁻¹).val i j).2⟩
  have inj : Function.Injective ((coefficientRingInclusion₂ E).mapMatrix (m := Fin n)) :=
    Matrix.map_injective (Subring.inclusion_injective _)
  have hM : (coefficientRingInclusion₂ E).mapMatrix M = Y₀.val := rfl
  have hM' : (coefficientRingInclusion₂ E).mapMatrix M' = (Y₀⁻¹).val := rfl
  refine ⟨⟨M, M', inj (by rw [map_mul, hM, hM', ← Units.val_mul]; simp),
    inj (by rw [map_mul, hM, hM', ← Units.val_mul]; simp)⟩, Units.ext ?_⟩
  exact hM

lemma gl_lift (X₀ : GL (Fin n) (kl l)) : ∃ Y₀ : GL (Fin n) (Ol l), map (residue (Ol l)) Y₀ = X₀ := by
  choose a ha using IsLocalRing.residue_surjective (R := Ol l)
  let M : Matrix (Fin n) (Fin n) (Ol l) := fun i j => a (X₀.val i j)
  have hM : (residue (Ol l)).mapMatrix M = X₀.val := by
    ext i j; exact ha _
  have u : IsUnit M.det := by
    have d : residue (Ol l) M.det = X₀.val.det := by
      rw [RingHom.map_det, hM]
    have : IsUnit (residue (Ol l) M.det) := by
      rw [d]; exact (Matrix.isUnit_iff_isUnit_det _).1 X₀.isUnit
    exact (isUnit_map_iff (residue (Ol l)) _).1 this
  refine ⟨((Matrix.isUnit_iff_isUnit_det M).2 u).unit, Units.ext ?_⟩
  exact hM

def XX {E : Cf l} (c : ℕ) (Y : GL (Fin n) (OE E)) : GL (Fin (n * c)) (OE E) :=
  tn (fun _ => Y) (fun _ => 1) 1

lemma conj_tensor_eq_tensor_conj {E : Cf l} {c : ℕ} {A : Type} [CommRing A] (f : OE E →+* A) (Y : GL (Fin n) (OE E)) (r : Rep n A)
    (w : Rep c A) (g : G) : cj (map f (XX c Y)) (tn r w) g = tn (cj (map f Y) r) w g := by
  rw [tensor_cj_left]
  have e : map f (XX c Y) = tn (fun _ => map f Y) (fun _ => (1 : GL (Fin c) A)) 1 := by
    rw [XX, PolarisedDeformation.mt1.map_tensor_rep]
    apply Units.ext
    rw [PolarisedDeformation.mt1.tensor_val_eq_reindex_kronecker, PolarisedDeformation.mt1.tensor_val_eq_reindex_kronecker]
    simp
  simp only [cj] at *
  rw [e]

lemma trace_conj_rep {A : Type} [CommRing A] (X : GL (Fin n) A) (r : Rep n A) (g : G) :
    (cj X r g).val.trace = (r g).val.trace := by
  simp only [cj, Units.val_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel]
  simp

lemma trace_conj_tensor {E : Cf l} {c : ℕ} {A : Type} [CommRing A] (f : OE E →+* A) (Y : GL (Fin n) (OE E)) (r : Rep n A)
    (w : Rep c A) (g : G) : (cj (map f (XX c Y)) (tn r w) g).val.trace = (r g).val.trace * (w g).val.trace := by
  rw [conj_tensor_eq_tensor_conj, trace_tensor_val, trace_conj_rep]

theorem isLift_conj_tensor {E : Cf l} {c : ℕ} {A : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb ρ₃ : Rep n (kl l)} {wb : Rep c (kl l)} {r : Rep n A.R}
    {w : Rep c A.R} {Rb : Rep (n * c) (kl l)} (Y : GL (Fin n) (OE E)) (lr : IsLift E H ρb (maximalIdeal A.R) r)
    (lw : IsLift E H wb (maximalIdeal A.R) w) (hY : ∀ g ∈ H, ρ₃ g = map (rs E) Y * ρb g * (map (rs E) Y)⁻¹)
    (hR : ∀ g ∈ H, Rb g = tn ρ₃ wb g) :
    IsLift E H Rb (maximalIdeal A.R) (cj (map (algebraMap (OE E) A.R) (XX c Y)) (tn r w)) := by
  have rY : map (LocalLiftingRing.A.rr A) (map (algebraMap (OE E) A.R) Y) = map (rs E) Y := by
    apply Units.ext; ext i j; exact LocalLiftingRing.A.residueMap_algebraMap₃ A _
  obtain ⟨a, b, d⟩ := (lift_iff A).1 lr
  have l1 : IsLift E H ρ₃ (maximalIdeal A.R) (cj (map (algebraMap (OE E) A.R) Y) r) :=
    (lift_iff A).2 ⟨fun x hx y hy => by simp only [cj, a x hx y hy]; group, cont_conj₂ _ b, fun g hg => by
      simp only [cj, map_mul, map_inv, rY, d g hg, hY g hg]⟩
  have l2 := isLift_tensor l1 lw
  obtain ⟨a', b', d'⟩ := (lift_iff A).1 l2
  have e : ∀ g, cj (map (algebraMap (OE E) A.R) (XX c Y)) (tn r w) g = tn (cj (map (algebraMap (OE E) A.R) Y) r) w g :=
    conj_tensor_eq_tensor_conj _ Y r w
  rw [show cj (map (algebraMap (OE E) A.R) (XX c Y)) (tn r w) = tn (cj (map (algebraMap (OE E) A.R) Y) r) w from funext e]
  exact (lift_iff A).2 ⟨a', b', fun g hg => by rw [d' g hg, hR g hg]⟩

end TotallyRealModularity.H.f
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Pol FieldTower₃ tn kp CM eta Big IsUnitaryConjSelfDual Sph)
open PolarisedDeformation.mk1 (cs hom_cs hom_conj)
open PolarisedDeformation.mh1 (reps_of not_out le_of_fieldTower₃)
open AutomorphicRepresentationsGL (Cusp)
open AutomorphyLifting.E (Known IsAttachedHalfExponent hf IsPlaceCMType InfinityTypeMatchesHodgeTate htx HarrisFieldsEveryRank Fil stepProductWeight LocalGlobalCompatibleEveryRank)
open AutomorphyLifting.E.CMTypeWeightTiling (H2 sumM_htx_wC_eq_apM regularAlgebraic_of_infinityType_htx)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.H.f
variable {l : ℕ} [Fact l.Prime]

lemma exists_big {T : Finset (Ideal Zb)} (F : Ideal Zb → Fld) (h : ∀ P ∈ T, FiniteDimensional ℚ (F P)) (N₁ : Fld)
    (f₁ : FiniteDimensional ℚ N₁) : ∃ N : Fld, FiniteDimensional ℚ N ∧ N₁ ≤ N ∧ (∀ P ∈ T, F P ≤ N) ∧
      ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N := by
  obtain ⟨M, fM, a, b⟩ : ∃ M : Fld, FiniteDimensional ℚ M ∧ N₁ ≤ M ∧ ∀ P ∈ T, F P ≤ M := by
    induction T using Finset.induction_on with
    | empty => exact ⟨N₁, f₁, le_rfl, by simp⟩
    | insert P T _ ih =>
      obtain ⟨M, fM, a, b⟩ := ih fun Q hQ => h Q (Finset.mem_insert_of_mem hQ)
      refine ⟨M ⊔ F P, fd_sup fM (h P (Finset.mem_insert_self _ _)), a.trans le_sup_left, fun Q hQ => ?_⟩
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact le_sup_right
      · exact (b Q hQ).trans le_sup_left
  obtain ⟨N, fN, c, d⟩ := exists_normal M
  exact ⟨N, fN, a.trans c, fun P hP => (b P hP).trans c, d⟩

lemma isRep_cs {H H₀ : Subgroup G} {σ : Rep 2 (Ol l)} {s : G} (hc : ∀ x ∈ H, s⁻¹ * x * s ∈ H₀) (h : IsRep H₀ σ) :
    IsRep H (cs s σ) := by
  refine ⟨hom_cs hc h.1, ?_⟩
  have ct : Continuous fun x : G => s⁻¹ * x * s := (continuous_const.mul continuous_id).mul continuous_const
  exact h.2.comp ct.continuousOn hc

lemma localPoint_smul_crystalline_deRham {L K k : Fld} {ρb : Rep 2 (kl l)} {P : Ideal Zb} {σ r₃ : Rep 2 (Ol l)} {s : G} {N₀ : Fld} (fK : FiniteDimensional ℚ K)
    (LK : L ≤ K) (hb : IsHom (Gal L) ρb) (i₃ : Iso (Gal K) ρb (red r₃)) (mP : P.IsMaximal) (lP : (l : Zb) ∈ P)
    (hs : s ∈ Gal L) (hσ : σ ∈ Lifts (loc L P) ρb) (dr : PadicHodge.D.dR 2 l L P σ (eta l 2))
    (cr : PadicHodge.D.cris 2 l k P σ) (kN : k ≤ N₀)
    (nor : ∀ g : G, ∀ h ∈ Gal N₀, g * h * g⁻¹ ∈ Gal N₀) (ab : loc K (s • P) ≤ Gal N₀) :
    IsRep (loc K (s • P)) (cs s σ) ∧ Iso (loc K (s • P)) (red (cs s σ)) (red r₃) ∧
      PadicHodge.D.cris 2 l K (s • P) (cs s σ) ∧ PadicHodge.D.dR 2 l K (s • P) (cs s σ) (eta l 2) := by
  have t : At l K (s • P) := ⟨fK, TotallyRealModularity.SolubleFieldChebotarev.max_smul mP s, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 lP⟩
  have KL : Gal K ≤ Gal L := Gal_anti LK
  have dec : ∀ g ∈ loc K (s • P), s⁻¹ * g * s ∈ Dec P := fun g hg => mem_Dec_smul.1 hg.1
  have le : ∀ g ∈ loc K (s • P), s⁻¹ * g * s ∈ loc L P := fun g hg =>
    ⟨dec g hg, (Gal L).mul_mem ((Gal L).mul_mem ((Gal L).inv_mem hs) (KL hg.2)) hs⟩
  have le' : ∀ g ∈ loc K (s • P), s⁻¹ * g * s ∈ loc k P := fun g hg => by
    refine ⟨dec g hg, Gal_anti kN ?_⟩
    simpa using nor s⁻¹ g (ab hg)
  obtain ⟨X, hX⟩ := i₃
  refine ⟨isRep_cs le hσ.1, ⟨X * ρb s, fun g hg => ?_⟩, (PadicHodge.move (PadicHodge.local_admissibility_laws l) t le' σ).1 cr,
    (PadicHodge.move (PadicHodge.local_admissibility_laws l) t le σ).2 _ dr⟩
  have e : red (cs s σ) g = (ρb s)⁻¹ * ρb g * ρb s := by
    have := hσ.2 _ (le g hg)
    rw [← hom_conj hb hs (KL hg.2)]
    exact this
  rw [e, hX g hg.2]
  group

lemma exists_local_lifts_finset (hFl : PolarisedDeformation.K.Fl) {L K N₀ : Fld} {ρb : Rep 2 (kl l)} {T₀ : Finset (Ideal Zb)} {x : Ideal Zb → Rep 2 (Ol l)}
    {kf : Ideal Zb → Fld} {r₃ : Rep 2 (Ol l)} (fK : FiniteDimensional ℚ K) (LK : L ≤ K) (hb : IsHom (Gal L) ρb)
    (i₃ : Iso (Gal K) ρb (red r₃))
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P₀ ∈ T₀, ∃ s ∈ Gal L, P = s • P₀)
    (hx : ∀ P ∈ T₀, P.IsMaximal ∧ (l : Zb) ∈ P ∧ x P ∈ Lifts (loc L P) ρb ∧ PadicHodge.D.IsPotentiallyCrystalline₂ L P (x P) ∧
      PadicHodge.D.dR 2 l L P (x P) (eta l 2))
    (hkf : ∀ P ∈ T₀, L ≤ kf P ∧ FiniteDimensional ℚ (kf P) ∧ PadicHodge.D.cris 2 l (kf P) P (x P))
    (leF : ∀ P ∈ T₀, kf P ≤ N₀) (nor : ∀ g : G, ∀ h ∈ Gal N₀, g * h * g⁻¹ ∈ Gal N₀)
    (ab : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal N₀) :
    ∃ (T' : Finset (Ideal Zb)) (x' : Ideal Zb → Rep 2 (Ol l)),
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P₀ ∈ T', ∃ s ∈ Gal K, P = s • P₀) ∧
      (∀ P ∈ T', P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsRep (loc K P) (x' P) ∧ Iso (loc K P) (red (x' P)) (red r₃) ∧
        PadicHodge.D.cris 2 l K P (x' P) ∧ PadicHodge.D.dR 2 l K P (x' P) (eta l 2)) ∧
      ∀ Q ∈ T', ∃ P₀ ∈ T₀, ∃ s ∈ Gal L, Q = s • P₀ ∧ x' Q = cs s (x P₀) := by
  have lp : l.Prime := Fact.out
  have e : ∀ Q : Ideal Zb, ∃ (p : Ideal Zb) (s : G), Q.IsMaximal → (l : Zb) ∈ Q → p ∈ T₀ ∧ s ∈ Gal L ∧ Q = s • p := fun Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨p, hp, s, hs, e⟩ := cov Q h.1 h.2
      exact ⟨p, s, fun _ _ => ⟨hp, hs, e⟩⟩
    · exact ⟨Q, 1, fun a b => (h ⟨a, b⟩).elim⟩
  choose p st hp using e
  obtain ⟨T, -, tT, cT⟩ := reps_of hFl fK (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  refine ⟨T, fun Q => cs (st Q) (x (p Q)), fun Q hQ hl => ?_, fun Q hQ => ?_, fun Q hQ => ?_⟩
  · obtain ⟨Q', h', g, hg, e⟩ := not_out (cT Q ⟨hQ, hl⟩)
    exact ⟨Q', h', g, hg, e⟩
  · obtain ⟨m, lQ⟩ := tT Q hQ
    obtain ⟨h1, h2, e⟩ := hp Q m lQ
    obtain ⟨mP, lP, li, -, dr⟩ := hx _ h1
    obtain ⟨-, -, c⟩ := hkf _ h1
    have := localPoint_smul_crystalline_deRham fK LK hb i₃ mP lP h2 li dr c (leF _ h1) nor (by rw [← e]; exact ab Q m lQ)
    rw [← e] at this
    exact ⟨m, lQ, this⟩
  · obtain ⟨m, lQ⟩ := tT Q hQ
    obtain ⟨h1, h2, e⟩ := hp Q m lQ
    exact ⟨_, h1, _, h2, e, rfl⟩

theorem known (hI : AutomorphyLifting.E.T.AbelianInductionEveryRank) (hBf : AutomorphyLifting.T.BfF) (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) {K L M : Fld} [NumberField K]
    [NumberField L] [NumberField M] {Φ : Set (Ideal Zb)} {a : ℤ} {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin 2)} {r : Rep 2 (Ol l)}
    {σ : Fin (2 * 1) → G} {θ : G → (Ol l)ˣ} {W : Rep (2 * 1) (Ol l)} {χ : Cusp M (Fin 1)} (l2 : l ≠ 2) (bf : AutomorphyLifting.IsDefiniteUnitaryBaseField l 4 K)
    (conjSelfDual₂ : IsUnitaryConjSelfDual π) (inf : InfinityTypeMatchesHodgeTate ι π (htx l Φ 2 2 a)) (sph : ∀ P : Ideal Zb, P.IsMaximal → Sph π P) (att : IsAttachedHalfExponent π ι (hf 2) r)
    (tL : FieldTower₃ K L) (har : HarrisFieldsEveryRank (2 * 1) L M M L σ) (filF : Fil L M M L σ ι 1 Φ (stepProductWeight 2 1 1 (-a)) ∅ θ W χ)
    (irM : Irr (Gal M) (red r)) (bT : Big L (red (tn r W))) :
    ∃ B : Cusp L (Fin (2 * (2 * 1))), Known L ι B (tn r W) := by
  have lp : l.Prime := Fact.out
  have fdK := bf.fd
  have fL := har.fdL
  have hU : π.Unitary := conjSelfDual₂.1
  have leL := le_of_fieldTower₃ tL
  have leML : Gal M ≤ Gal L := Gal_anti har.le
  have rA : π.IsRegularAlgebraic := regularAlgebraic_of_infinityType_htx (by norm_num : 0 < 2) inf
  have irG : Irr (Gal M) (gen r) := TensorProductLifting.irr_gen irM
  have irK : Irr (Gal K) (gen r) := irG.mono (Gal_anti (leL.trans har.le))
  have cm : LocalGlobalCompatibleEveryRank π ι r := (hG l 2 K ι π (by norm_num) fdK conjSelfDual₂ rA).2 r att (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ irK)
  have atK := (hAt l 2 K ι π (hf 2) r).2 (by norm_num) hU att
  obtain ⟨πL, uL, bc⟩ := atK.2.2.2.2.2.2 L tL (irG.mono leML)
  obtain ⟨-, csL, uI, -, -, -, spL⟩ := hUp 2 K L π πL fdK tL hU uL bc
  have aL : IsAttachedHalfExponent πL ι (hf 2) r := (atK.1 L πL leL).1 bc
  have tileB : ∀ φ, PolarisedDeformation.multisetSumset (πL.inf (PolarisedDeformation.rsC L φ)) (AutomorphyLifting.E.characterInfinityType ι Φ 1 (stepProductWeight 2 1 1 (-a)) φ) = PolarisedDeformation.apM (2 * (2 * 1)) 1 := fun φ => by
    rw [uI φ, inf φ]
    exact sumM_htx_wC_eq_apM Φ ι φ (H2 2 1 a) rfl
  obtain ⟨B, w0, aB, sB⟩ := hI l 2 (2 * 1) 1 L M σ ι Φ _ θ W χ πL r har filF (by norm_num)
    (csL conjSelfDual₂) aL rfl tileB (fun P hP => (spL P).2.1 (sph P hP)) irG
  have polarisedCondition : PolarisedDeformation.IsPolarisedOnTraces₂ (2 - 1) (kp L) L (eps l) (gen r) := PolarisedDeformation.mt1.polarisation_of_le fdK.1 fL.1 leL cm.1
  have pF : Pol (kp L) L (eps l) (gen (tn r W)) := by
    have := PolarisedDeformation.mt1.polarisation_tensor₂ polarisedCondition filF.pol
    have h3 : 2 - 1 + 2 * 1 = 2 * (2 * 1) - 1 := rfl
    rwa [h3] at this
  have n1 : 1 < 2 * (2 * 1) := by norm_num
  have unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → AutomorphyLiftingStatement.Unram L P (tn r W) := fun P hP hl g hg =>
    PolarisedDeformation.mt1.tensor_eq_one_of_eq_one₂ _ _ _ (((cm.2 P hP hl).1 (sph P hP)).1 g ⟨hg.1, Gal_anti leL hg.2⟩) ((filF.out P hP (by simp)).2.2 hl g hg)
  exact ⟨B, ⟨l2, n1, (hBf l (2 * (2 * 1)) K lp).1 L bf tL, w0, aB, sB, bT.1, pF, unr⟩⟩

end TotallyRealModularity.H.f
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (Pol FieldTower₃ tn kp CM eta Big IsUnitaryConjSelfDual Sph integralCyclotomicChar Lim)
open PolarisedDeformation.mk1 (cs exists_lift_of_entries_mem tensor_congr_apply trace_tensor_val)
open PolarisedDeformation.mh1 (le_of_fieldTower₃ maximalReal_mono conj_mem_gal_of_cm_kp)
open AutomorphicRepresentationsGL (Cusp)
open AutomorphyLifting.E (Known IsAttachedHalfExponent hf IsPlaceCMType InfinityTypeMatchesHodgeTate htx HarrisFieldsEveryRank Fil stepProductWeight)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.H
open TotallyRealModularity.H.f

theorem finCOf (kit : LocalLiftingRing.LiftingRingHypotheses PadicHodge.D) (hUp : PolarisedDeformation.K.Up) (hFl : PolarisedDeformation.K.Fl) : FinCOf := by
  intro hL hKn hHs hLim hH hI hBf hG hAt l _ L N₁ _ _ ι ρb B T₀ x l2 raut big fN₁ cov hx
  have lp : l.Prime := Fact.out
  have hk : ∀ P, ∃ k' : Fld, P ∈ T₀ → L ≤ k' ∧ FiniteDimensional ℚ k' ∧ PadicHodge.D.cris 2 l k' P (x P) := fun P => by
    by_cases h : P ∈ T₀
    · obtain ⟨k', a, b, c⟩ := (hx P h).2.2.2.1
      exact ⟨k', fun _ => ⟨a, b, c⟩⟩
    · exact ⟨⊥, fun z => (h z).elim⟩
  choose kf hkf using hk
  obtain ⟨N₀, f₀, le₁, leF, nor⟩ := exists_big kf (fun P h => (hkf P h).2.1) N₁ fN₁
  obtain ⟨K, _, Φ, a, π, r₃, LK, -, bf, cmt, conjSelfDual₂, inf, sph, att, i₃, bK, abs⟩ :=
    hKn l L N₀ ι ρb (insert l B) l2 raut big f₀
  have fdK := bf.fd
  have hbρ : IsHom (Gal L) ρb := by
    obtain ⟨_, r₀, _, _, a₀, i₀⟩ := raut
    exact hom_of_iso i₀ (IsHom.push _ a₀.1.1)
  have bR : Big K (red r₃) := AutomorphyLifting.CrystallineTwistWeights.big_iso i₃ bK
  have cr := hH l 2 2 a K ι Φ π r₃ l2 (by norm_num) (by norm_num) (by decide)
    (fun z => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 z)) bf cmt conjSelfDual₂ inf sph att bR
  obtain ⟨T', x', cv', dt', rel⟩ := exists_local_lifts_finset hFl fdK.1.fd LK hbρ i₃ cov hx hkf leF nor fun P hP hl =>
    abs P hP fun o => o l (by simp) lp hl
  obtain ⟨L', M, _, σ, θ, W, χ, T₁, tL, har, hred, filF, filT, irM, bT, rT₁, tT₁, cT₁, sim⟩ :=
    hHs l a Φ K ι r₃ T' x' l2 cmt fdK att.1 bR cr cv' dt'
  have fL := har.fdL
  have fL' : FiniteDimensional ℚ L' := fL.1.fd
  have : NumberField L' := { to_finiteDimensional := fL' }
  have KL' := le_of_fieldTower₃ tL
  have LL' : L ≤ L' := LK.trans KL'
  have gLL : Gal L' ≤ Gal L := Gal_anti LL'
  have gKL : Gal L' ≤ Gal K := Gal_anti KL'
  obtain ⟨Bf, kn⟩ := known hI hBf hG hAt hUp l2 bf conjSelfDual₂ inf sph att tL har filF irM bT
  obtain ⟨E₀, fE₀, H10⟩ := hL l _ L' ι Bf _ T₁ kn bT rT₁ tT₁ cT₁
  obtain ⟨E₁, f₁, h₁⟩ := AutomorphicRepresentationsGL.LB.def_fld (AutomorphicRepresentationsGL.isRep_genericFibre filT.rep)
  obtain ⟨X₀, hX₀⟩ := i₃
  obtain ⟨Y₀, hY₀⟩ := gl_lift X₀
  obtain ⟨E₂, f₂, h₂⟩ := LarsenPink.fin_fld fun c : Fin 2 × Fin 2 => ((Y₀.val c.1 c.2 : Ol l) : Ql l)
  obtain ⟨E₃, f₃, h₃⟩ := LarsenPink.fin_fld fun c : Fin 2 × Fin 2 => (((Y₀⁻¹).val c.1 c.2 : Ol l) : Ql l)
  obtain ⟨N₂, fN₂, hN₂⟩ := exists_ker fL' filT.rep
  refine ⟨E₀ ⊔ E₁ ⊔ E₂ ⊔ E₃, N₂, inferInstance, fN₂, fun E hE fE A r dom l0 lr pr ur lm g hg => ?_⟩
  have e₀ : E₀ ≤ E := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans hE))
  have e₁ : E₁ ≤ E := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans hE))
  have e₂ : E₂ ≤ E := le_sup_right.trans (le_sup_left.trans hE)
  have e₃ : E₃ ≤ E := le_sup_right.trans hE
  obtain ⟨Y, hY⟩ := exists_map_eq_of_entries_mem (E := E) Y₀ (fun i j => e₂ (h₂ (i, j))) (fun i j => e₃ (h₃ (i, j)))
  obtain ⟨WE, lW, en⟩ := exists_lift_of_entries_mem fE (H := Gal L') (W := W true) (ρb := red (W true)) ⟨filT.rep, fun _ _ => rfl⟩
    fun g hg i j => e₁ (h₁ g hg i j)
  set f : OE E →+* A.R := algebraMap (OE E) A.R with hf'
  have lWA : IsLift E (Gal L') (red (W true)) (maximalIdeal A.R) (push f WE) :=
    LocalLiftingRing.A.lift_push (f := Algebra.ofId _ _) lW fun o ho => A.lam o (mem_lam.1 ho)
  have eW : ∀ y ∈ Gal L', push (coefficientRingInclusion₂ E) WE y = W true y := fun y hy =>
    Units.ext (Matrix.ext fun i j => Subtype.ext (en y hy i j))
  have hYr : map (rs E) Y = X₀ := by
    rw [← hY₀, ← hY]
    rfl
  have lr' : IsLift E (Gal L') ρb (maximalIdeal A.R) r :=
    ⟨lr.hom.mono gLL, TameTaylorWilesSystems.TameRingComponents.rep_continuous_mono lr.cont gLL, fun y hy => lr.red y (gLL hy)⟩
  have l4 := isLift_conj_tensor (ρ₃ := red r₃) (Rb := red (tn r₃ (W false))) Y lr' lWA
    (fun y hy => by rw [hYr]; exact hX₀ y (gKL hy))
    (fun y hy => by rw [PolarisedDeformation.mt1.red_tensor]; exact tensor_congr_apply rfl (hred y hy))
  have trW : ∀ y, (push f WE y).val.trace = f (WE y).val.trace := fun y => by
    simp [push, Matrix.trace]
  have cv : ∀ z ∈ Gal L', (((WE z).val.trace : OE E) : Ql l) = (gen (W true) z).val.trace := fun y hy => by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [show (((∑ i, (WE y).val i i : OE E)) : Ql l) = ∑ i, (((WE y).val i i : OE E) : Ql l) from map_sum (OE E).subtype (fun i => (WE y).val i i) Finset.univ]
    exact Finset.sum_congr rfl fun i _ => en y hy i i
  have pol4 : Pol (kp L') L' (fun y => f (integralCyclotomicChar E y)) (cj (map f (XX (2 * 1) Y)) (tn r (push f WE))) := fun s hs hn y hy => by
    have e1 := pr s (Gal_anti (maximalReal_mono LL') hs) (not_gal' L fL.1 LL' hs hn) y (gLL hy)
    have h1 := filT.pol s hs hn y hy
    have e2 : integralCyclotomicChar E y ^ (2 * 1) * (WE (s * y * s⁻¹)).val.trace = (WE y⁻¹).val.trace := by
      apply Subtype.ext
      rw [show (((integralCyclotomicChar E y ^ (2 * 1) * (WE (s * y * s⁻¹)).val.trace : OE E)) : Ql l) =
        eps l y ^ (2 * 1) * (((WE (s * y * s⁻¹)).val.trace : OE E) : Ql l) from rfl,
        cv _ (conj_mem_gal_of_cm_kp fL.1 hs hy), cv _ (inv_mem hy)]
      exact h1
    have e3 := congrArg f e2
    rw [map_mul, map_pow] at e3
    have e4 : f (integralCyclotomicChar E y) ^ (2 * (2 * 1) - 1) = f (integralCyclotomicChar E y) ^ (2 - 1) * f (integralCyclotomicChar E y) ^ (2 * 1) := by rw [← pow_add]
    beta_reduce at e1 ⊢
    rw [trace_conj_tensor, trace_conj_tensor, trW, trW, ← e1, ← e3, e4]
    ring
  have un4 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
      AutomorphyLiftingStatement.Unram L' P (cj (map f (XX (2 * 1) Y)) (tn r (push f WE))) := fun P hP hl y hy => by
    have hr : r y = 1 := by
      by_cases o : AutomorphyLiftingStatement.Off B P
      · exact (ur P hP hl).1 o y ⟨hy.1, gLL hy.2⟩
      · exact (ur P hP hl).2 y ⟨⟨hy.1, gLL hy.2⟩, Gal_anti le₁ (abs P hP (fun z => o fun p hp => z p (Finset.mem_insert_of_mem hp))
          ⟨Ine_le_Dec P hy.1, gKL hy.2⟩)⟩ o
    have hw : push f WE y = 1 := by
      have a1 := eW y hy.2
      rw [(filT.out P hP (by simp)).2.2 hl y hy] at a1
      have a2 : WE y = 1 := by
        apply Units.ext
        ext i j
        exact congrArg (fun u : GL (Fin (2 * 1)) (Ol l) => ((u.val i j : Ol l) : Ql l))
          (a1.trans (map_one (map (coefficientRingInclusion₂ E))).symm)
      simp [push, a2]
    rw [conj_tensor_eq_tensor_conj]
    exact PolarisedDeformation.mt1.tensor_eq_one_of_eq_one₂ _ _ _ (by simp [cj, hr]) hw
  have repW : IsRep (Gal L') (push (coefficientRingInclusion₂ E) WE) := TensorProductLifting.IsRep.congr filT.rep eW
  have lim4 : ∀ Q ∈ T₁, Lim (loc L' Q) (red (tn r₃ (W false))) A (cj (map f (XX (2 * 1) Y)) (tn r (push f WE)))
      (fun τ => simB PadicHodge.D (2 * (2 * 1)) l L' Q τ (tn r₃ (W false))) := fun Q₁ hQ₁ => by
    obtain ⟨Q, hQ, s', hs', e, sm⟩ := sim Q₁ hQ₁
    obtain ⟨P₀, hP₀, s, hs, eQ, ex⟩ := rel Q hQ
    obtain ⟨mP, lP, -⟩ := hx P₀ hP₀
    have ht : s' * s ∈ Gal L := (Gal L).mul_mem (Gal_anti LK hs') hs
    have et : Q₁ = (s' * s) • P₀ := by rw [e, eQ, mul_smul]
    rw [et] at sm ⊢
    have ell := filT.ell _ (TotallyRealModularity.SolubleFieldChebotarev.max_smul mP (s' * s)) ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 lP)
    have iso : Iso (loc L' ((s' * s) • P₀)) (gen (W true)) (gen (push (coefficientRingInclusion₂ E) WE)) := ⟨1, fun y hy => by
      simp only [gen, eW y hy.2, one_mul, inv_one, mul_one]⟩
    have sm' := kit.res (ρ' := tn r₃ (W false)) (σ' := tn r₃ (W false))
      (σ := tn (fun g => x P₀ ((s' * s)⁻¹ * g * (s' * s))) (push (coefficientRingInclusion₂ E) WE)) fL' le_rfl ⟨1, fun y hy => by
        refine (tensor_congr_apply ?_ (eW y hy.2)).trans (by rw [one_mul, inv_one]; exact (mul_one _).symm)
        simp only [ex, cs, mul_inv_rev, mul_assoc]⟩ (.refl _ _) sm
    exact hLim l (2 * 1) E L L' P₀ (s' * s) ρb A r (x P₀) WE (push (coefficientRingInclusion₂ E) WE) (tn r₃ (W false)) (XX (2 * 1) Y) fE LL' fL'
      mP lP ht lr repW ⟨L', le_rfl, fL', PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fL' le_rfl iso ell.2.1⟩
      ⟨_, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL' le_rfl iso ell.2.2⟩ (fun _ _ _ => rfl) l4 (lm P₀ hP₀) sm'
  have gL' : g ∈ Gal L' := (hN₂ g hg.2).1
  have int := H10 E e₀ fE A _ dom l0 l4 pol4 un4 lim4 g gL'
  rw [trace_conj_tensor, trW] at int
  have two : f (WE g).val.trace = 2 := by
    have a1 : rs E (WE g).val.trace = (red (W true) g).val.trace := by
      have b : ∀ i j, rs E ((WE g).val i j) = (red (W true) g).val i j := fun i j => by
        show rs E _ = (map (residue (Ol l)) (W true g)).val i j
        rw [← eW g gL']
        rfl
      simp only [Matrix.trace, Matrix.diag_apply, map_sum, b]
    have z : rs E ((WE g).val.trace - 2) = 0 := by
      rw [map_sub, a1, (hN₂ g hg.2).2]
      simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin]
      rw [map_ofNat]
      norm_num
    have := dom
    have := kill A l0 z
    rw [map_sub, map_ofNat] at this
    exact sub_eq_zero.1 this
  rw [two] at int
  obtain ⟨m, hm⟩ := lp.odd_of_ne_two l2
  have h2 : (2 : A.R) * ((m + 1 : ℕ) : A.R) = 1 := by
    have := congrArg (Nat.cast : ℕ → A.R) hm
    rw [l0] at this
    push_cast at this ⊢
    linear_combination -this
  have e : (r g).val.trace = ((m + 1 : ℕ) : A.R) * ((r g).val.trace * 2) := by
    linear_combination (-(r g).val.trace) * h2
  rw [e]
  refine IsIntegral.mul ?_ int
  have := isIntegral_algebraMap (R := OE E) (A := A.R) (x := ((m + 1 : ℕ) : OE E))
  rwa [map_natCast] at this

end TotallyRealModularity.H
end
end
section
open PadicHodge PadicHodge.W Matrix
namespace TotallyRealModularity.H
open CharactersWithLocalConditions AutomorphyLiftingStatement
theorem kummerUnitExtensionsCrystalline_holds : KummerUnitExtensionsCrystalline := fun l _ k P ζ I _ y κ a σ _ fd mx hl mu hy r e => by
  have E : ∀ j : Qb →+* Ql l, ∀ g ∈ localGaloisComap j k P, (localPullbackRep j σ g).val = !![1, (∑ i, (a i : Ql l) *
      algebraMap _ _ (κ i (res j g))) * (epsL g : Qp l)⁻¹; 0, (epsL g : Qp l)⁻¹] := fun j g hg => by
    rw [← eps_res j]; exact e _ hg
  have C : ∀ j : Qb →+* Ql l, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j σ) := fun j hj =>
    TotallyRealModularity.H.k.crys (((PadicHodge.trans l).rep 2 P j k σ hj fd).1 r) (ζ := fun n => j (ζ n)) (y := fun i n => j (y i n))
      (by simpa using congrArg j (mu 0).1.pow_eq_one)
      (fun c => (mu 1).1.ne_one (by simpa using (Fact.out : l.Prime).one_lt) (j.injective (by simpa using c)))
      (fun n => by rw [← map_pow, (mu n).2]) (fun i n => by rw [← map_pow, (hy i).1.2.1])
      (fun i => (FontaineLaffaille.w.val_one mx hj (FontaineLaffaille.w.centered_comap_of_induces hj) _).1 ((hy i).2 _ (FontaineLaffaille.w.centered_comap_of_induces hj)))
      (fun i g hg n => by rw [← res_spec, (hy i).1.2.2 _ hg, map_mul, map_pow]) (E j)
  exact ⟨cris_mk ⟨fd, mx, hl⟩ C, dR_of_forall_deR_hasHT ⟨fd, mx, hl⟩ fun j hj => ⟨deRham_of_crystalline (C j hj), TotallyRealModularity.H.k.hasHodgeTateWeights_kummerExtension (C j hj) (E j)⟩⟩
end TotallyRealModularity.H
end
section
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
theorem localComponentAwayFromL_holds : LocalComponentAwayFromL := famWOf TameTaylorWilesSystems.L.kWloc SerreNebentypus.retr
theorem ptV : PtV := localPointTameImplication_holds TotallyRealModularity.minEx SerreNebentypus.nebentypusInertiaDichotomy_holds _root_.TameTaylorWilesSystems.tameGal
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem automorphyLiftingFiniteness_holds : AutomorphyLiftingFiniteness := automorphyLiftingFiniteness_of_DimLe_of_At_of_ExpF RankTwoModularityLifting.LI.patchMain (sys1 (inp s)) (AutomorphyLifting.T.suppV_of_copIrr PolarisedDeformation.C.copIrr) (AutomorphyLifting.T.smoothUnramifiedPoint_of_tameGalois _root_.TameTaylorWilesSystems.tameGal)
  PolarisedDeformation.C.copFlat PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.boxEta PerfectRingCohomology.dimLe at' exponent_finite_place_holds
theorem serreLiftFiniteness_holds : KnF := knF global_property_holds upF_holds (w2 (inp s)) potentiallyIwahoriLevel_holds bf AutomorphyLifting.tw at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds lifting_first_hypotheses_hold.kill fieldConstructions_unconditional PolarisedDeformation.H.imUp
theorem finitenessOverCMField_of_lifting (h : RankTwoLocalRepLiftingStatement) : FinitenessOverCMField := finCOf BreuilKisin.deformationRing_hypotheses_holds lifting_auxiliary_third_holds fieldConstructions_unconditional (automorphyLiftingFiniteness_holds s) (serreLiftFiniteness_holds s) h (closureConditionsTensorRestrict_holds PolarisedDeformation.K.sim)
  (AutomorphyLifting.E.T.crystallineExpectedWeightsEveryRank_of_attached (first_lifting_theorem_of_spectral (inp s)) fiG inG AutomorphyLifting.T.adT bf (galoisRepresentationExistsEveryRank_holds (inp s)) at' lifting_auxiliary_third_holds lifting_auxiliary_first_holds PolarisedDeformation.K.sim PolarisedDeformation.H.imUp fieldConstructions_unconditional)
  inG bf (galoisRepresentationExistsEveryRank_holds (inp s)) at'
theorem liftG2 (h : RankTwoLocalRepLiftingStatement) (d : PotCrystallineLiftingRingDimension) (c : CrystallineDeterminant) (C : ℕ) (Q : G.ResidualMatrixCondition) (hC : 6 ≤ C) (r : G.ResidualPotentialAutomorphy C Q) : LiftG2 C Q :=
  potCrystallineLiftImplicationC_holds SerreNebentypus.kw (famSOf PolarisedDeformation.K.sim BreuilKisin.kisin_potentially_crystalline_lifting_rings d c SerreNebentypus.retr) localComponentAwayFromL_holds (finitenessOverCMField_of_lifting s h) G.lgK C Q hC r
theorem serre_of (h : RankTwoLocalRepLiftingStatement) (d : PotCrystallineLiftingRingDimension) (c : CrystallineDeterminant) (i : PtI) (r : ReducibleLocalLiftExists) : SerreAny :=
  serreOf (liftG2 s h d c 6 G.entriesInPrimeField le_rfl (G.residualPotentialAutomorphy_primeField G.lgK G.intersectionSolubleTotallyReal_holds)) i r ptV
    (G.fontaineMazurOddWeight_of_residual s G.lgK 6 G.entriesInPrimeField le_rfl (G.residualPotentialAutomorphy_primeField G.lgK G.intersectionSolubleTotallyReal_holds)) SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
end TotallyRealModularity.H
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace TotallyRealModularity.H.h
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (htx sw)
open PolarisedDeformation.mh1
variable {l m : ℕ} [Fact l.Prime]

lemma htx_two_one_zero_eq_eta (Φ : Set (Ideal Zb)) (τ : Qb →+* Ql l) : htx l Φ 2 1 0 τ = eta l 2 τ := by
  have e' : eta l 2 τ = {0, 1} := by
    have : (Finset.univ.val.map fun i : Fin 2 => (i.val : ℤ)) = {0, 1} := by decide
    exact this
  rw [e']
  by_cases h : ∃ P ∈ Φ, Induces τ P
  · simp [htx, sw, h, Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _
  · simp [htx, sw, h, Multiset.insert_eq_cons]

lemma conj_mem {k : Fld} {P : Ideal Zb} {s g : G} (hs : s ∈ Gal k) (hg : g ∈ loc k (s • P)) :
    s⁻¹ * g * s ∈ loc k P :=
  ⟨mem_Dec_smul.1 hg.1, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hs) hg.2) hs⟩

lemma rep_move {k : Fld} {P : Ideal Zb} {s : G} {ρ : Rep m (Ol l)} (hs : s ∈ Gal k) (r : IsRep (loc k P) ρ) :
    IsRep (loc k (s • P)) fun g => ρ (s⁻¹ * g * s) := by
  simpa [conjRep_one₂] using isRep_move (H' := loc k (s • P)) r 1 fun g hg => conj_mem hs hg

lemma dR_eta_conj_smul {k : Fld} {P : Ideal Zb} {s : G} {ρ : Rep m (Ol l)} (fk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hs : s ∈ Gal k) (d : PadicHodge.D.dR m l k P ρ (eta l m)) :
    PadicHodge.D.dR m l k (s • P) (fun g => ρ (s⁻¹ * g * s)) (eta l m) :=
  (PadicHodge.move (PadicHodge.local_admissibility_laws l) ⟨fk, smul_max s hP, nat_mem_smul.2 hl⟩ (fun _ hg => conj_mem hs hg) ρ).2 _ d

theorem exists_connects_sum_crystalline_characters {n : ℕ} {K : Fld} (fd : FiniteDimensional ℚ K) {T₀ : Finset (Ideal Zb)} {x : Ideal Zb → Rep n (Ol l)}
    (h : ∀ P ∈ T₀, P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsRep (loc K P) (x P) ∧ PadicHodge.D.cris n l K P (x P)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧ K ≤ N ∧ ∀ P ∈ T₀, ∀ s : G,
      ∃ χ : Fin n → G → (Ol l)ˣ, IsRep (loc N (s • P)) (TensorProductLifting.dg χ) ∧ PadicHodge.D.cris n l N (s • P) (TensorProductLifting.dg χ) ∧
        simB PadicHodge.D n l N (s • P) (fun g => x P (s⁻¹ * g * s)) (TensorProductLifting.dg χ) := by
  have ex : ∀ P : Ideal Zb, ∃ k' : Fld, P ∈ T₀ → K ≤ k' ∧ FiniteDimensional ℚ k' ∧ IsDiagonalizableLift PadicHodge.D k' P (x P) := fun P => by
    by_cases hP : P ∈ T₀
    · obtain ⟨m₀, l₀, r₀, c₀⟩ := h P hP
      obtain ⟨k', a, b, d⟩ := BreuilKisin.potentiallyDiagonalisable_of_potentiallyCrystalline n l K P (x P) fd m₀ l₀ r₀ ⟨K, le_rfl, fd, c₀⟩
      exact ⟨k', fun _ => ⟨a, b, d⟩⟩
    · exact ⟨⊥, fun z => (hP z).elim⟩
  choose k hk using ex
  obtain ⟨N, f, nN, le, b⟩ := TensorProductLifting.big_normal T₀ k (fun P h => (hk P h).2.1) fd
  refine ⟨N, f, nN, le, fun P hP s => ?_⟩
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨m₀, l₀, r₀, -⟩ := h P hP
  obtain ⟨a1, a2, a3⟩ := hk P hP
  obtain ⟨-, χ, u, v, w⟩ := Kt.dgl_of_le ⟨a2, m₀, l₀⟩ f (b P hP) (r₀.mono (loc_mono a1)) a3
  obtain ⟨θ, θ1, θ2⟩ := exists_theta (l := l) 0
  exact (Kt.dgl_transport_data ⟨f, m₀, l₀⟩ nN s θ1 θ2 ⟨χ, u, v, w⟩).1

theorem chL (hSim : PolarisedDeformation.K.Sim) {K K₁ N : Fld} {Q : Ideal Zb} {r : Rep m (Ol l)} {H : (Qb →+* Ql l) → Multiset ℤ}
    (le1 : K ≤ K₁) (fK : FiniteDimensional ℚ K) (f1 : FiniteDimensional ℚ K₁) (fN : FiniteDimensional ℚ N)
    (hQ : Q.IsMaximal) (hl : (l : Zb) ∈ Q)
    (ch : ∃ χ : Fin m → G → (Ol l)ˣ, IsRep (loc N Q) (TensorProductLifting.dg χ) ∧ PadicHodge.D.cris m l N Q (TensorProductLifting.dg χ) ∧
      simB PadicHodge.D m l N Q r (TensorProductLifting.dg χ)) (sub : loc K₁ Q ≤ Gal N) (rr : IsRep (loc K Q) r)
    (dH : PadicHodge.D.dR m l K Q r H) (kill : ∀ g ∈ loc K₁ Q, red r g = 1) :
    ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ), IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = H τ := by
  obtain ⟨χ, x, y, z⟩ := ch
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have Lw := Kt.L
  have t1 : LocalLiftingRing.At l K₁ Q := ⟨f1, hQ, hl⟩
  have tN : LocalLiftingRing.At l N Q := ⟨fN, hQ, hl⟩
  have tK : LocalLiftingRing.At l K Q := ⟨fK, hQ, hl⟩
  have lo : loc K₁ Q ≤ loc N Q := fun g hg => ⟨hg.1, sub hg⟩
  have r1 := x.mono lo
  have c1' := (Lw.res m l N K₁ Q _ _ tN t1 lo x r1 (.refl _ _)).1 y
  have s1 : simB PadicHodge.D m l K₁ Q r (TensorProductLifting.dg χ) := Kt.res f1 lo (.refl _ _) (.refl _ _) z
  have rK : IsRep (loc K₁ Q) r := rr.mono (loc_mono le1)
  obtain ⟨h5a, h5b⟩ := (hSim l m m K₁ Q _ _ t1 r1 r1).2.2.2.2.1 χ rfl
  have ci := h5a.1 c1'
  have ri : ∀ i, IsRep (loc K₁ Q) (c1 (χ i)) := fun i => TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => TensorProductLifting.isRep_diagonalCharacters_iff.1 r1 i
  choose a ha using fun i => char_wt hSim t1 (ri i) (ci i)
  have dD := h5b a ha
  obtain ⟨-, -, -, -, -, h2⟩ := id s1
  obtain ⟨X, e, -, -, h, d1, d2, -⟩ := h2 hl
  have u1 := (Lw.uniq m l K₁ Q _ h _ t1 r1 d2).1 dD
  have dK := (Lw.res m l K K₁ Q r r tK t1 (loc_mono le1) rr rK (.refl _ _)).2 _ dH
  have u2 := (Lw.uniq m l K₁ Q r h _ t1 rK d1).1 dK
  exact ⟨χ, a, r1, c1', s1, fun g hg => reduction_eq_one_of_conj_eq_one ((e g hg).trans (kill g hg)), fun i => ⟨ri i, ci i, ha i⟩,
    fun τ hτ => (u1 τ hτ).symm.trans (u2 τ hτ)⟩

theorem sim_cl {K₁ L : Fld} {Q : Ideal Zb} {ρ : Rep m (Ol l)} {χ : Fin m → G → (Ol l)ˣ} {s : G}
    (le2 : K₁ ≤ L) (f1 : FiniteDimensional ℚ K₁) (fL : FiniteDimensional ℚ L) (hQ : Q.IsMaximal)
    (hl : (l : Zb) ∈ Q) (hs : s ∈ Gal K₁) (r1 : IsRep (loc K₁ Q) (TensorProductLifting.dg χ))
    (c1' : PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ)) (s1 : simB PadicHodge.D m l K₁ Q ρ (TensorProductLifting.dg χ))
    (rd : ∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) :
    simB PadicHodge.D m l L (s • Q) (fun g => ρ (s⁻¹ * g * s)) (TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s)) ∧
      PadicHodge.D.cris m l L (s • Q) (TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s)) ∧
      ∀ g ∈ loc L (s • Q), red (TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s)) g = 1 := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  have hs' : ∀ g ∈ loc L (s • Q), s⁻¹ * g * s ∈ loc K₁ Q := fun g hg =>
    ⟨mem_Dec_smul.1 hg.1, (Gal K₁).mul_mem ((Gal K₁).mul_mem ((Gal K₁).inv_mem hs) (Gal_anti le2 hg.2)) hs⟩
  have t : LocalLiftingRing.At l K₁ Q := ⟨f1, hQ, hl⟩
  have t' : LocalLiftingRing.At l L (s • Q) := ⟨fL, smul_max s hQ, nat_mem_smul.2 hl⟩
  have s2 := Kt.connects_transport_of_structure s fL hs' s1
  have e : (fun g => TensorProductLifting.dg χ (s⁻¹ * g * s)) = TensorProductLifting.dg fun i g => χ i (s⁻¹ * g * s) :=
    funext fun g => TensorProductLifting.diagonalCharacters_eq_iff.2 fun _ => rfl
  rw [e] at s2
  refine ⟨s2, ?_, fun g hg => ?_⟩
  · have := (Kt.L.move m l K₁ L Q s t t' hs').1 _ r1 c1'
    rwa [e] at this
  · have := rd _ (hs' g hg)
    rw [reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_one_iff] at this ⊢
    exact this

lemma red_iso_one {k : Fld} {P : Ideal Zb} {ρ r : Rep m (Ol l)} {g : G} (i : Iso (loc k P) (red ρ) (red r))
    (hg : g ∈ loc k P) (h : red r g = 1) : red ρ g = 1 := by
  obtain ⟨X, e⟩ := i
  have := e g hg
  rw [h] at this
  have z : X⁻¹ * (X * red ρ g * X⁻¹) * X = red ρ g := by group
  rw [← z, ← this]
  group

end TotallyRealModularity.H.h
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace TotallyRealModularity.H
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (htx stepProductWeight)
open PolarisedDeformation.b2 PolarisedDeformation.mh1

theorem HsBL_of_Fl_of_Sim_of_FillG_of_AdT_of_ImUp (hFl : PolarisedDeformation.K.Fl) (hSim : PolarisedDeformation.K.Sim) (hF : AutomorphyLifting.E.T.HarrisInducedUnramifiedEveryRank) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hIm : PolarisedDeformation.H.ImUp) : RankTwoLocalRepLiftingStatement := by
  intro l _ a Φ K ι r T₀ x l2 cm fdK rr bg cb cov hx0
  have lp : l.Prime := Fact.out
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  have lm : ¬ l ∣ 2 * 1 := fun h => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 (by simpa using h))
  obtain ⟨X, fX, gX, KX, kill, cX, up⟩ := hIm l 2 K r fdK rr
  obtain ⟨Na, fNa, -, -, pNa⟩ := exists_connects_crystalline_diagonal hFl fK rr fun P h h' => (cb P h h').1
  obtain ⟨Nb, fNb, -, -, pNb⟩ := TotallyRealModularity.H.h.exists_connects_sum_crystalline_characters fK (T₀ := T₀) (x := x) fun P h =>
    ⟨(hx0 P h).1, (hx0 P h).2.1, (hx0 P h).2.2.1, (hx0 P h).2.2.2.2.1⟩
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup fNa fNb) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  have dv : IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨K₁, t1, f1, dj1, -, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dv
  have le1 := le_of_fieldTower₃ t1
  have fK₁ : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have subA : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal Na := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_left.trans (le_sup_left.trans l0)))
  have subB : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal Nb := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_right.trans (le_sup_left.trans l0)))
  have subX : ∀ Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal X := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_right.trans l0))
  have chF : ∀ P₀ ∈ T₀, ∀ s ∈ Gal K, ∃ (c : Fin 2 → G → (Ol l)ˣ) (w : Fin 2 → (Qb →+* Ql l) → ℤ),
      IsRep (loc K₁ (s • P₀)) (TensorProductLifting.dg c) ∧ PadicHodge.D.cris 2 l K₁ (s • P₀) (TensorProductLifting.dg c) ∧
      simB PadicHodge.D 2 l K₁ (s • P₀) (fun g => x P₀ (s⁻¹ * g * s)) (TensorProductLifting.dg c) ∧
      (∀ g ∈ loc K₁ (s • P₀), red (TensorProductLifting.dg c) g = 1) ∧
      (∀ i, IsRep (loc K₁ (s • P₀)) (c1 (c i)) ∧ PadicHodge.D.cris 1 l K₁ (s • P₀) (c1 (c i)) ∧
        PadicHodge.D.dR 1 l K₁ (s • P₀) (c1 (c i)) fun τ => {w i τ}) ∧
      ∀ τ, Induces τ (s • P₀) → (Finset.univ.val.map fun i => w i τ) = htx l Φ 2 1 0 τ := fun P₀ h s hs => by
    obtain ⟨m₀, l₀, rx, ir, -, dx⟩ := hx0 P₀ h
    have mq := smul_max s m₀
    have lq : (l : Zb) ∈ s • P₀ := nat_mem_smul.2 l₀
    rw [show htx l Φ 2 1 0 = eta l 2 from funext (TotallyRealModularity.H.h.htx_two_one_zero_eq_eta Φ)]
    refine TotallyRealModularity.H.h.chL (H := eta l 2) hSim le1 fK fK₁ fNb mq lq (pNb P₀ h s) (subB _ mq lq) (TotallyRealModularity.H.h.rep_move hs rx)
      (TotallyRealModularity.H.h.dR_eta_conj_smul fK m₀ l₀ hs dx) fun g hg => ?_
    have hk : g ∈ loc K (s • P₀) := ⟨hg.1, Gal_anti le1 hg.2⟩
    have hX : s⁻¹ * g * s ∈ Gal X := by
      have := gX.2 s⁻¹ (Gal_bot _) g (subX _ mq lq hg)
      rwa [inv_inv] at this
    have z : red (x P₀) (s⁻¹ * g * s) = 1 := TotallyRealModularity.H.h.red_iso_one ir (TotallyRealModularity.H.h.conj_mem (k := K) hs hk) (kill _ hX)
    exact z
  have ex : ∀ Q : Ideal Zb, ∃ (P₀ : Ideal Zb) (s : G), (Q.IsMaximal ∧ (l : Zb) ∈ Q) →
      P₀ ∈ T₀ ∧ s ∈ Gal K ∧ Q = s • P₀ := fun Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨P₀, hP, s, hs, e⟩ := cov Q h.1 h.2
      exact ⟨P₀, s, fun _ => ⟨hP, hs, e⟩⟩
    · exact ⟨⊥, 1, fun z => (h z).elim⟩
  choose pp ss hps using ex
  have ch : ∀ (b : Bool) (Q : Ideal Zb), ∃ (c : Fin 2 → G → (Ol l)ˣ) (w : Fin 2 → (Qb →+* Ql l) → ℤ),
      (Q.IsMaximal ∧ (l : Zb) ∈ Q) → IsRep (loc K₁ Q) (TensorProductLifting.dg c) ∧ PadicHodge.D.cris 2 l K₁ Q (TensorProductLifting.dg c) ∧
      simB PadicHodge.D 2 l K₁ Q (cond b r fun g => x (pp Q) ((ss Q)⁻¹ * g * ss Q)) (TensorProductLifting.dg c) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg c) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (c i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (c i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (c i)) fun τ => {w i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => w i τ) = htx l Φ 2 (cond b 2 1) (cond b a 0) τ := fun b Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · cases b
      · obtain ⟨hp, hs, e⟩ := hps Q h
        have := chF _ hp _ hs
        rw [← e] at this
        obtain ⟨c, w, p⟩ := this
        exact ⟨c, w, fun _ => p⟩
      · obtain ⟨c, w, p⟩ := TotallyRealModularity.H.h.chL hSim le1 fK fK₁ fNa h.1 h.2 (pNa Q h.1 h.2) (subA Q h.1 h.2) (rr.mono loc_le)
          (cb Q h.1 h.2).2 fun g hg => kill g (subX Q h.1 h.2 hg)
        exact ⟨c, w, fun _ => p⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 0, fun z => (h z).elim⟩
  choose xc aa hx using ch
  have cm1 : AutomorphyLifting.E.IsPlaceCMType l K₁ Φ := AutomorphyLifting.E.CMTypeCharacterWeights₃.isPlaceCMType_extension cm fdK f1 le1
  obtain ⟨T, rT, tT₀, cT₀⟩ := reps_of hFl f1.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ P ∈ Φ})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  have tT : ∀ Q ∈ T, Q.IsMaximal ∧ (l : Zb) ∈ Q := fun Q h => ⟨(tT₀ Q h).1, (tT₀ Q h).2.1⟩
  have tΦ : ∀ Q ∈ T, Q ∈ Φ := fun Q h => (tT₀ Q h).2.2
  have cT : ∀ P : Ideal Zb, (P.IsMaximal ∧ (l : Zb) ∈ P) → ¬ GreenbergWilesCohomology.Out (kp K₁) T P := fun P h =>
    AutomorphyLifting.E.CMTypeCharacterWeights₃.cov_of f1 cm1 cT₀ P h.1 h.2
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  choose θe hθ using fun b : ℤ => exists_eps (l := l) b
  obtain ⟨Bz, hBz⟩ : ∃ Bz : Fin 1 → ℤ, ∀ k, Bz k = ((k : ℕ) : ℤ) + (-a) := ⟨_, fun _ => rfl⟩
  have sim0 : ∀ Q ∈ T, ∀ b : ℤ, IsRep (loc K₁ Q) (c1 (θe b)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (θe b)) ∧
      PadicHodge.D.dR 1 l K₁ Q (c1 (θe b)) (fun _ => {b}) := fun Q h b => by
    have rq : IsRep (loc K₁ Q) r := rr.mono (loc_le.trans (Gal_anti le1))
    exact (hSim l 2 2 K₁ Q _ _ ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ rq rq).2.2.2.2.2.1 b (θe b) (hθ b)
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, -, hW1, hred, hb⟩ :=
    hF l (2 * 1) 1 true K₁ (X ⊔ K₁) ι Φ T (fun b => stepProductWeight 2 1 (cond b 2 1) (cond b 0 (-a)))
      (fun b Q j τ => aa b Q (finProdFinEquiv.symm j).1 τ + Bz (finProdFinEquiv.symm j).2)
      (fun b Q j g => xc b Q (finProdFinEquiv.symm j).1 g * θe (Bz (finProdFinEquiv.symm j).2) g) (by norm_num)
      cm1 tΦ lm f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right))
      rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1)
      (fun b Q h τ hτ => by
        simp only [hBz]
        exact AutomorphyLifting.E.CMTypeCharacterWeights₃.map_add_eq_map_stepProductWeight ⟨Q, tΦ Q h, hτ⟩ ((hx b Q (tT Q h)).2.2.2.2.2 τ hτ) (by cases b <;> simp))
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci (finProdFinEquiv.symm j).1
        obtain ⟨d1, d2, d3⟩ := sim0 Q h (Bz (finProdFinEquiv.symm j).2)
        obtain ⟨e1, e2, e3⟩ := c1_mul hSim ⟨fK₁, (tT Q h).1, (tT Q h).2⟩ c1 d1 c2 d2 c3 d3
        refine ⟨e1, e2, e3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        rw [red_c1_mul (red_char (rd g hg') _), red_c1_mul (red_char (rd' g hg') _)])
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : K ≤ M := leL.trans har.le
  have djL : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  have djM : LinearlyDisjointFromGalois K M X := disj_trans dj1 (disj_mono dj3 le_sup_left)
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, har, hred, (hb false).1, (hb true).1,
    AutomorphyLifting.TensorBigImage.irr_mono inf_le_left ((up X M le_rfl leM djM).2.2 bg.1), ?_, r₁, fun P h => (t₁ P h).2.1, ?_, ?_⟩
  · obtain ⟨e, -, i⟩ := up X L le_rfl leL djL
    exact AutomorphyLifting.TensorBigImage.big_reduction_tensor hA (by norm_num) (by norm_num) fK rr (hb false).1.rep leL
      (cX.trans le_sup_left) (fun g hg => kill g (Gal_anti le_sup_left hg)) bg e (i bg.1)
      (hb false).2.1 (hb false).2.2.1
  · intro P hm hl
    obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (cT P ⟨hm, hl⟩)
    by_cases hgK : g ∈ Gal K₁
    · obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ ⟨hm, hl, Q, hQ, g, hgK, rfl⟩)
      exact ⟨P', h', t, ht, e⟩
    · obtain ⟨c, hc⟩ := mh1.exists_conj
      have cL : c ∈ Gal (kp L) := kb.conj_mem hc
      have cg : c * g ∈ Gal K₁ := f1.1.two c (kb.conj_mem hc) g hg (f1.1.cx c hc) hgK
      have hS : (c * g) • Q ∈ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q} :=
        ⟨smul_max _ (tT Q hQ).1, nat_mem_smul.2 (tT Q hQ).2, Q, hQ, _, cg, rfl⟩
      obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ hS)
      refine ⟨P', h', c⁻¹ * t, mul_mem (inv_mem cL) ht, ?_⟩
      rw [mul_smul, ← e, ← mul_smul]
      simp
  · intro Q₁ hQ₁
    obtain ⟨mQ, lQ, Q, hQ, t, ht, rfl⟩ := t₁ Q₁ hQ₁
    obtain ⟨mQ₀, lQ₀⟩ := tT Q hQ
    obtain ⟨hp, hs, e⟩ := hps Q ⟨mQ₀, lQ₀⟩
    refine ⟨pp Q, hp, t * ss Q, (Gal K).mul_mem (Gal_anti le1 ht) hs, by rw [mul_smul, ← e], ?_⟩
    have ee : (fun g => x (pp Q) ((t * ss Q)⁻¹ * g * (t * ss Q))) =
        fun g => (fun g => x (pp Q) ((ss Q)⁻¹ * g * ss Q)) (t⁻¹ * g * t) :=
      funext fun g => by simp only [mul_inv_rev, mul_assoc]
    rw [ee]
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2.2 Q hQ t ht
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2.2 Q hQ t ht
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := TotallyRealModularity.H.h.sim_cl le2 fK₁ fLd mQ₀ lQ₀ ht r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ ht rr r1 c1 s1 rd1
    have iL : IsRep (loc L (t • Q)) r := rr.mono (loc_le.trans (Gal_anti leL))
    refine sim_at1 hSim ⟨fLd, mQ, lQ⟩ sa.2.2.1 iL ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (phi finProdFinEquiv.symm π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg]
    simp only [phi_fst, phi_snd]
    exact mul_left_comm _ _ _

end TotallyRealModularity.H

end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Big eta)
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.m
open G Pg CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime]
def ModularityLiftingRankTwo (C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin 2)) (r R : Rep 2 (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < 2 →
  2 * 2 < (Gal (cyc l)).relIndex (Gal K) → PolarisedDeformation.IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) r → AutomorphyLifting.IsPolarisedLift K R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR 2 l K P R h ∧ Regular 2 P h) →
  ∃ π₁ : Cusp K (Fin 2), PolarisedDeformation.IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ AutomorphyLifting.E.InfinityTypeMatchesHodgeTate ι π₁ h ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₁ ι (AutomorphyLifting.E.hf 2) R
theorem hodgeTateWeights_two_eq (j) : eta l 2 j = {0, 1} := rfl
theorem reg_eta (P : Ideal Zb) : Regular 2 P (eta l 2) := fun j _ => by
  rw [hodgeTateWeights_two_eq]
  simp
theorem ap_of {L : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {π : Cusp L (Fin 2)} (h : AutomorphyLifting.E.InfinityTypeMatchesHodgeTate ι π (eta l 2)) : PolarisedDeformation.HasArithmeticProgressionWeights π 1 := fun φ => by
  obtain ⟨ψ, rfl⟩ := DworkFamily.X.AttachedPairOverSubgroup.ex_psi φ
  rw [h ψ, hodgeTateWeights_two_eq, PolarisedDeformation.apM]
  simp only [Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero]
  norm_num
theorem lift_at {C : ℕ} (lg : ModularityLiftingRankTwo C) {F N K L : Fld} [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ)
    {R : Rep 2 (Ol l)} (hC : C < l) (t : H.PotCrystallineAnyRamificationRep F R) (hFN : F ≤ N) (hNK : N ≤ K)
    (tK : TR K) (hKL : K ≤ L) (hd : ∀ g ∈ Gal N, eps l g * (gen R g).val.det = 1) (big : Big L (red R))
    (hi : 4 < (Gal (cyc l)).relIndex (Gal L))
    (ra : IsResiduallyAutomorphicOverCM ι L (red R)) : ∃ π : Cusp L (Fin 2), π.Unitary ∧ PolarisedDeformation.HasArithmeticProgressionWeights π 1 ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf 2) R := by
  obtain ⟨π, r, cs, rA, at', iso⟩ := ra
  have hNL := hNK.trans hKL
  have le := Gal_anti (hFN.trans hNL)
  have fL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨B, hB⟩ := t.ae
  have lf : AutomorphyLifting.IsPolarisedLift L R r := ⟨t.rep.mono le, pol_of (hNK.trans (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield tK hKL)) hNL
    (t.rep.1.mono (Gal_anti hFN)) hd, iso, ⟨B, fun P hm o g hg => hB P hm o g ⟨hg.1, le hg.2⟩⟩, big⟩
  obtain ⟨π₁, c, -, ih, at₁⟩ := lg l L ι π r R (eta l 2) hC (by omega) hi cs rA at' lf
    (fun P hP hl => by
      obtain ⟨⟨k, lek, fk, c⟩, d⟩ := t.pcr P hP hl
      have lo : AutomorphyLiftingStatement.loc L P ≤ AutomorphyLiftingStatement.loc F P := inf_le_inf_left _ le
      have lo' : AutomorphyLiftingStatement.loc (k ⊔ L) P ≤ AutomorphyLiftingStatement.loc k P := inf_le_inf_left _ (Gal_anti le_sup_left)
      exact ⟨⟨k ⊔ L, le_sup_right, inferInstance, PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) inferInstance lo' ⟨1, by simp⟩ c⟩,
        PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL lo ⟨1, by simp⟩ d, reg_eta P⟩)
  exact ⟨π₁, c.1, ap_of ih, at₁⟩
theorem fontaineMazurAnyRamificationImplication_holds₂ : H.FontaineMazurAnyRamificationImplication := by
  intro lg lk eg su rpa
  obtain ⟨C₀, lg⟩ := lg 2
  refine ⟨max 6 C₀, fun l _ F N _ ι R k₀ Y hl tF tN sN hi dN t rs => ?_⟩
  have l6 : 6 < l := lt_of_le_of_lt (le_max_left _ _) hl
  have hC : C₀ < l := lt_of_le_of_lt (le_max_right _ _) hl
  have l7 : 7 ≤ l := by omega
  have fF := tF.1
  have fN := tN.1
  have : NumberField N := nf N
  have hFN := sN.1
  have leN := Gal_anti hFN
  have fzU : ∀ {M : Fld}, F ≤ M → IsOpenKernelHom (Gal M) (red R) := fun h => by
    obtain ⟨a₁, M₀, f₀, k₀'⟩ := rs.fz
    exact ⟨a₁.mono (Gal_anti h), M₀, f₀, fun g hg => k₀' g ⟨Gal_anti h hg.1, hg.2⟩⟩
  have lgN : HasLargeImage₂ (Gal N) (red R) k₀ Y := (lk l F (red R) k₀ Y l7 fF rs.fz rs.lg).2.1 N sN
  have rsN : LargeResidualData entriesInPrimeField N (red R) k₀ Y := ⟨fzU hFN, lgN, fun g hg => rs.cnd g (leN hg)⟩
  have dtN : ∀ g ∈ Gal N, ek l g * (red R g).val.det = 1 := fun g hg => ek_mul_det_red_eq_one (dN g hg)
  have gN : GalOver N N := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K₁, E₁, L₁, _, _, rfl, g₁, tK₁, iE₁, lg₁, ra₁, i₁, -⟩ := rpa l N N ι (red R) k₀ Y l6 tN fN gN rsN dtN
  have gL₁ : GalOver N (K₁ ⊔ E₁) := go_sup g₁ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₁ g hh
  have fL₁ : FiniteDimensional ℚ (K₁ ⊔ E₁ : Fld) := inferInstance
  obtain ⟨K₂, E₂, L₂, _, _, rfl, g₂, tK₂, iE₂, lg₂, ra₂, i₂, B, sB, tB, bK₂, bL₁, dj⟩ :=
    rpa l N (K₁ ⊔ E₁) ι (red R) k₀ Y l6 tN fL₁ gL₁ rsN dtN
  have gL₂ : GalOver N (K₂ ⊔ E₂) := go_sup g₂ fun g _ h hh => conj_mem_galois_imaginaryQuadratic iE₂ g hh
  have fL₂ : FiniteDimensional ℚ (K₂ ⊔ E₂ : Fld) := inferInstance
  have fB := tB.1
  have : NumberField B := nf B
  have hNB := Gal_anti sB.1
  have hN₁ : F ≤ K₁ ⊔ E₁ := hFN.trans gL₁.1
  have hN₂ : F ≤ K₂ ⊔ E₂ := hFN.trans gL₂.1
  have lgLL := ((lk l N (red R) k₀ Y l7 fN (fzU hFN) lgN).2.2.2) _ _ gL₁ gL₂ lg₁ lg₂
  have fLL : FiniteDimensional ℚ ((K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂) : Fld) := inferInstance
  have irr : Irr (Gal ((K₁ ⊔ E₁) ⊔ (K₂ ⊔ E₂))) (red R) :=
    (lk l _ (red R) k₀ Y l7 fLL (fzU (hN₁.trans le_sup_left)) lgLL).1.1
  have big₁ := (lk l _ (red R) k₀ Y l7 fL₁ (fzU hN₁) lg₁).1.2 fun g hg => dtN g (Gal_anti gL₁.1 hg)
  have big₂ := (lk l _ (red R) k₀ Y l7 fL₂ (fzU hN₂) lg₂).1.2 fun g hg => dtN g (Gal_anti gL₂.1 hg)
  obtain ⟨π₁, u₁, ap₁, at₁⟩ := lift_at lg ι hC t hFN g₁.1 tK₁ le_sup_left dN big₁ (i₁ ▸ hi) ra₁
  obtain ⟨π₂, u₂, ap₂, at₂⟩ := lift_at lg ι hC t hFN g₂.1 tK₂ le_sup_left dN big₂ (i₂ ▸ hi) ra₂
  have hFB := Gal_anti (hFN.trans sB.1)
  obtain ⟨S, hS⟩ := t.ae
  have aeN : AutomorphyLifting.UnrAe N R := ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, leN hg.2⟩⟩
  have m := eg l 1 B _ _ ι R π₁ π₂ odd_one tB ⟨bL₁, fun g hg h hh => gL₁.2 g (hNB hg) h hh⟩
    ⟨bK₂.trans le_sup_left, fun g hg h hh => gL₂.2 g (hNB hg) h hh⟩ dj (t.rep.mono hFB)
    ⟨S, fun P hP o g hg => hS P hP o g ⟨hg.1, hFB hg.2⟩⟩ (fun g hg => dN g (hNB hg)) irr u₁ u₂ ap₁ ap₂ at₁ at₂
  have iB : Irr (Gal B) (red R) := Irr.mono irr (Gal_anti (bL₁.trans le_sup_left))
  have iN : Irr (Gal N) (red R) := Irr.mono iB hNB
  exact su l 1 F N ι R odd_one tF tN sN t.rep t.ae iN (su l 1 N B ι R odd_one tN tB sB (t.rep.mono leN) aeN iB m)
end TotallyRealModularity.H.m
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf)
noncomputable section
namespace TotallyRealModularity.H.m
open G PrimeCyclicDescent CyclicDescentNormLemmas
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]
def cO (ι : Ql l ≃+* ℂ) : (Ol l)ˣ →* ℂˣ := Units.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))).toMonoidHom
def psi (ι : Ql l ≃+* ℂ) {θ : G → (Ol l)ˣ} (h : IsHom (Gal F) θ) : Gal F →* ℂˣ :=
  MonoidHom.mk' (fun g => cO ι (θ g)) fun a b => by
    show cO ι (θ (a * b)) = _
    rw [h a a.2 b b.2, map_mul]
theorem re_one {χ : Gal F →* ℂˣ} {η : Hecke F} (hc : Continuous χ) (ev : ∀ c : Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj (c : G) → χ c = 1)
    (a : AutomorphicRepresentationsGL.IsArt χ η) (v : AutomorphicRepresentationsGL.RP F) (y : ℝˣ) : η.χ ((Pi.mulSingle v y, 1), 1) = 1 := by
  obtain ⟨c, φ, hcv, -, hz⟩ := AutomorphicRepresentationsGL.conj_ex' F v
  rw [a]
  have hy : (y : ℝ) ≠ 0 := y.ne_zero
  rcases lt_or_gt_of_ne hy with n | p
  · rw [((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F hc).1 v y).2 n c hcv, ev c ⟨φ, hz⟩]
  · exact ((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F hc).1 v y).1 p
theorem inf_one [IsTotallyReal F] {η : Hecke F} (re : ∀ (v : AutomorphicRepresentationsGL.RP F) (y : ℝˣ), η.χ ((Pi.mulSingle v y, 1), 1) = 1) (x) :
    η.χ (x, 1) = 1 := by
  obtain ⟨a, c⟩ := x
  have : IsEmpty (AutomorphicRepresentationsGL.CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  obtain rfl : c = 1 := Subsingleton.elim _ _
  let f : (AutomorphicRepresentationsGL.RP F → ℝˣ) →* ℂˣ := (η.χ.comp (MonoidHom.inl _ _)).comp (MonoidHom.inl _ _)
  have e : f = 1 := MonoidHom.functions_ext _ _ _ fun i y => re i y
  exact DFunLike.congr_fun e a
theorem parR_eq {η : Hecke F} (re : ∀ (v : AutomorphicRepresentationsGL.RP F) (y : ℝˣ), η.χ ((Pi.mulSingle v y, 1), 1) = 1) (π : Cusp F (Fin 2))
    (v : AutomorphicRepresentationsGL.RP F) : (π.tw η).parR v = π.parR v := by
  have e : ∀ y : ℝˣ, (η.χ (AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
      AutomorphicRepresentationsGL.chR (false).toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) y := fun y => by
    have e0 : AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y)) = ((Pi.mulSingle v y, 1), 1) :=
      Prod.ext (Prod.ext (by
        ext x
        by_cases h : x = v
        · subst h; simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR]
        · simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR, Pi.mulSingle_eq_of_ne h]) (by funext x; simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR])) (by simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR])
    rw [e0, re]
    simp [AutomorphicRepresentationsGL.chR]
  rw [((LocalCoefficients.locInf F 2 π).1 v).2.2.2.1 η false 0 0 e, TotallyRealFunctoriality.tensorParameter_absChar]
  simp
theorem inf_eq [IsTotallyReal F] {η : Hecke F} (re : ∀ (v : AutomorphicRepresentationsGL.RP F) (y : ℝˣ), η.χ ((Pi.mulSingle v y, 1), 1) = 1)
    (π : Cusp F (Fin 2)) (τ : F →+* ℂ) : (π.tw η).inf τ = π.inf τ := by
  rw [Cusp.inf, Cusp.inf, dif_pos (IsTotallyReal.isReal _), dif_pos (IsTotallyReal.isReal _), parR_eq re]
theorem twU_end : H.TwU := by
  intro l _ F _ ι R θ tF rep fz ev m
  have := tF.2
  obtain ⟨hθ, N, fN, hN⟩ := fz
  have tr : ∀ g : Gal F, (g : G) ∈ Gal N → psi ι hθ g = 1 := fun g hg => by
    show cO ι (θ g) = 1
    rw [hN g ⟨g.2, hg⟩, map_one]
  obtain ⟨η, uη, hc, a⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := N) (psi ι hθ) tr
  have evχ : ∀ c : Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj (c : G) → psi ι hθ c = 1 := fun c h => by
    show cO ι (θ c) = 1
    rw [ev c c.2 h, map_one]
  have re := re_one hc evχ a
  obtain ⟨π, ⟨uπ, ap, ω, c, t⟩, B, hB⟩ := m
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre rep
  have f : AutomorphicRepresentationsGL.HasFr F ι (gen R) (tf π) := ⟨B, fun P hP o => by
    have f := (hB P hP o).2
    exact ⟨unr_gen f.1, fun φ h => by rw [polyOf_tf_eq_hp2 π hP]; exact f.2 φ h⟩⟩
  have F2 : AutomorphicRepresentationsGL.HasFr F ι (gen (TensorProductLifting.tw R θ)) (tf (π.tw η)) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l F ι _ _ inferInstance (AutomorphicRepresentationsGL.characterTwist_spec fN ι tr rQ).1 (fr_tw fN ι tr a rQ f)).1 _
      ⟨1, fun g hg => Units.ext ?_⟩
  · have un : AutomorphyLifting.UnrAe F (TensorProductLifting.tw R θ) := by
      obtain ⟨S, hS⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fN
      refine ⟨B ∪ S, fun P hP o g hg => Units.ext ?_⟩
      have oB : Off B P := fun p m => o p (Finset.mem_union_left _ m)
      have oS : Off S P := fun p m => o p (Finset.mem_union_right _ m)
      rw [Crystallinity.CrystallineTwistLimits.val_tw, hN g ⟨hg.2, hS P hP oS hg.1⟩, (hB P hP oB).2.1 g hg]
      simp
    refine isAttachedToParallelWeightForm_of_frobenius ι ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist uη (PairingOfInductions.unit_s uπ) (cf (π.tw η) two_pos)
      (Multiset.mem_map.2 ⟨_, Multiset.mem_singleton_self _, rfl⟩), fun φ => ?_, ω.mul (η.pow 2), AutomorphicRepresentationsGL.cc_tw c η, fun x => ?_⟩ un F2
    · rw [inf_eq re]
      exact ap φ
    · show ω.χ (x, 1) * η.χ (x, 1) ^ (2 : ℤ) = 1
      rw [t x, inf_one re x]
      simp
  · have e2 : ι.symm ((psi ι hθ ⟨g, hg⟩ : ℂˣ) : ℂ) = algebraMap (Ol l) (Ql l) (θ g : Ol l) := by
      show ι.symm (ι (algebraMap (Ol l) (Ql l) (θ g : Ol l))) = _
      simp
    rw [show (1 * AutomorphicRepresentationsGL.twF ι (gen R) (psi ι hθ) g * 1⁻¹) = AutomorphicRepresentationsGL.twF ι (gen R) (psi ι hθ) g by simp, AutomorphicRepresentationsGL.characterTwist_val ι (gen R) _ hg, e2]
    show ((TensorProductLifting.tw R θ g).val).map (algebraMap (Ol l) (Ql l)) = _ • ((R g).val).map (algebraMap (Ol l) (Ql l))
    rw [Crystallinity.CrystallineTwistLimits.val_tw]
    ext i j
    simp [Matrix.map_apply]
end TotallyRealModularity.H.m
end
end
section
noncomputable section
namespace TotallyRealModularity.H
theorem fontaineMazurAnyRamificationImplication_holds : FontaineMazurAnyRamificationImplication := m.fontaineMazurAnyRamificationImplication_holds₂
theorem twU : TwU := m.twU_end
end TotallyRealModularity.H
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek)
open TotallyRealModularity.PrimeFieldRepresentation (it det_invTranspose_mul_det eq_of_invTranspose_eq invTranspose_invTranspose₄ mp mp_inj io)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.H.p
variable {l : ℕ} [Fact l.Prime] {F : Fld} {e : ℕ → Fin 2 → Pt E₁} {ρ : Rep 2 ℤ_[l]}

theorem tr_rho (t : Tate F E₁ e ρ) {g : G} (hg : g ∈ Gal F) (hi : g ii = -ii) : (ρ g).val.trace = 0 := by
  obtain ⟨f, hf⟩ := ex_f EllipticTateModule.L.pm
  obtain ⟨hex, hid, hcomp, -⟩ := (ta l _).2 e t.1
  obtain ⟨M, hM, -⟩ := hex f
  let a := ga EllipticTateModule.L.pm g
  have m0 : Mx l e (0 : Pt E₁ →+ Pt E₁) 0 := fun n j => by simp
  have x := (hcomp a f _ M (t.2 g hg) hM).1
  have y := (hcomp f a M _ hM (t.2 g hg)).1
  have s1 : Mx l e ⇑(a.comp f + f.comp a) _ := (hcomp (a.comp f) (f.comp a) _ _ x y).2
  have h0 : a.comp f + f.comp a = 0 := by
    ext Q
    show act E₁ g (f Q) + f (act E₁ g Q) = 0
    rw [comm_m hf g hi Q, neg_add_cancel]
  rw [h0] at s1
  have c : (ρ g).val * M + M * (ρ g).val = 0 := (hex 0).unique s1 m0
  have x2 := (hcomp f f M M hM hM).1
  have s2 : Mx l e ⇑(f.comp f + AddMonoidHom.id (Pt E₁)) _ := (hcomp (f.comp f) (AddMonoidHom.id _) _ _ x2 hid).2
  have h1 : f.comp f + AddMonoidHom.id (Pt E₁) = 0 := by
    ext Q
    show f (f Q) + Q = 0
    rw [f_sq hf Q, neg_add_cancel]
  rw [h1] at s2
  have d : M * M + 1 = 0 := (hex 0).unique s2 m0
  set A := (ρ g).val with hA
  have d' : M * M = -1 := eq_neg_of_add_eq_zero_left d
  have c' : A * M = -(M * A) := eq_neg_of_add_eq_zero_left c
  have e1 : (M * A * M) = A := by
    rw [Matrix.mul_assoc, c', Matrix.mul_neg, ← Matrix.mul_assoc, d']; simp
  have e2 : (M * A * M).trace = -A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, d']; simp
  rw [e1] at e2
  have t2 : (2 : ℤ_[l]) * A.trace = 0 := by linear_combination e2
  exact (mul_eq_zero.1 t2).resolve_left two_ne_zero

theorem trace_mod_eq_zero_of_map_I_eq_neg (t : Tate F E₁ e ρ) {g : G} (hg : g ∈ Gal F) (hi : g ii = -ii) : (md ρ g).val.trace = 0 := by
  have h := tr_rho t hg hi
  rw [Matrix.trace_fin_two] at h ⊢
  have := congrArg (PadicInt.toZMod (p := l)) h
  simpa [md] using this

theorem torsionIso_and_central_of_trace_eq_zero (tF : TR F) (l2 : l ≠ 2) (r : Rep 2 (ZMod l)) (P : Ideal Zb) (φ : G) (hz : IsOpenKernelHom (Gal F) r)
    (hdet : ∀ g ∈ Gal F, (r g).val.det = eb l g) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h2 : (2 : Zb) ∉ P)
    (hU : Unram F P r) (hφ : IsFrob F P φ) (hr : (r φ).val.trace = 0)
    (hm : ∀ (e : ℕ → Fin 2 → Pt E₁) (ρ : Rep 2 ℤ_[l]), Tate F E₁ e ρ → (md ρ φ).val.trace = 0) :
    TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r := by
  have fF := tF.1
  have lp : l.Prime := Fact.out
  have o : IsEllipticCurveOver F E₁ := ovr F
  have hL := EllipticTateModule.li1 EllipticTateModule.ine
  have fzl : ∀ s : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) s → IsOpenKernelHom (loc F P) s := fun s h =>
    ⟨fun a ha b hb => h.1 a ha.2 b hb.2, let ⟨N, fN, hN⟩ := h.2; ⟨N, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩⟩
  obtain ⟨-, -, -, tor, tat⟩ := EllipticTateModule.L.existenceProperty F E₁ o
  obtain ⟨a, ga⟩ := good F hP h2
  refine ⟨fun e ρ T => ?_, (hL l F P φ r r l2 fF hP hφ (fzl r hz) (fzl r hz) hU hU).2 hr⟩
  obtain ⟨hom, -, -, -⟩ := (tat l).2 e ρ T
  have fz : IsOpenKernelHom (Gal F) (md ρ) := ⟨TotallyRealModularity.SmoothingRotationAverages.isHom_modReduction hom, tf F E₁ l, (tor l lp.ne_zero).1,
    fun g hg => md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty o T hg.2⟩
  have un : Unram F P (md ρ) := fun g hg => by
    have := (EllipticTateModule.L.tateModuleGoodReduction₂ l F E₁ e ρ P a o T hP ga hl).1 g hg
    simp [md, this]
  have dm : (md ρ φ).val.det = eb l φ := TotallyRealModularity.SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T hφ.1
  have dr := hdet φ hφ.1
  have n0 : (md ρ φ).val.trace ^ 2 ≠ 4 * (md ρ φ).val.det := fun z => by
    rw [hm e ρ T, dm] at z
    have u : eb l φ ≠ 0 := (um l (ez l φ)).ne_zero
    have : (2 : ZMod l) * 2 * eb l φ = 0 := by linear_combination -z
    have h2' : (2 : ZMod l) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact mul_self_eq_zero.1 h
      · exact absurd h u
    have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h2'
    exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 l).1 this))
  exact (hL l F P φ (md ρ) r l2 fF hP hφ (fzl _ fz) (fzl r hz) un hU).1 (by rw [hm e ρ T, hr])
    (by rw [dm, dr]) (Or.inl n0)

theorem sl_r {H : Subgroup G} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} {r : Rep 2 (ZMod l)}
    (hH : H ≤ Gal F) (lg : HasLargeImage₂ H ρb k₀ Y) (hρ : ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹)
    (s : GL (Fin 2) (ZMod l)) (hs : s.val.det = 1) : ∃ t ∈ H, r t = s := by
  have mem : ∀ x, io l x ∈ k₀ := fun x => by
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact natCast_mem k₀ _
  let j : ZMod l →+* k₀ := (io l).codRestrict k₀ mem
  have dj : (Matrix.GeneralLinearGroup.map j (it s)).val.det = 1 := by
    have a := TotallyRealModularity.PrimeFieldRepresentation.det_invTranspose_mul_det s
    rw [hs, mul_one] at a
    have : (Matrix.GeneralLinearGroup.map j (it s)).val.det = j (it s).val.det := (RingHom.map_det j _).symm
    rw [this, a, map_one]
  obtain ⟨g, hg, e⟩ := lg.sl _ dj
  refine ⟨g, hg, eq_of_invTranspose_eq (mp_inj ?_)⟩
  rw [hρ g (hH hg)] at e
  have e2 : Matrix.GeneralLinearGroup.map k₀.subtype (Matrix.GeneralLinearGroup.map j (it s)) = mp l (it s) :=
    Units.ext (by ext a b; rfl)
  rw [TotallyRealModularity.G.em, e2] at e
  exact mul_left_cancel (mul_right_cancel e)

theorem coe_modCyclotomicCharacter_eq_eb (g : G) : ((modCyclotomicCharacter l g : (ZMod l)ˣ) : ZMod l) = eb l g := rfl

theorem rel_eq {L : Fld} (hFL : F ≤ L) (h : ∀ g ∈ Gal F, ∃ x ∈ Gal L, x⁻¹ * g ∈ Gal (cyc l)) :
    (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) := by
  have nC : (Gal (cyc l)).Normal := ⟨fun n hn x => mem_Gal_cyc.2 fun z hz => by
    have u : (x⁻¹ z) ^ l = 1 := by rw [← map_pow, hz, map_one]
    show x (n (x⁻¹ z)) = z
    rw [mem_Gal_cyc.1 hn _ u]
    exact (by simp : (x * x⁻¹) z = z)⟩
  rw [← Subgroup.relIndex_sup_right (Gal L) (Gal (cyc l)), ← Subgroup.relIndex_sup_right (Gal F) (Gal (cyc l))]
  congr 1
  refine le_antisymm (sup_le_sup_right (Gal_anti hFL) _) (sup_le ?_ le_sup_right)
  intro g hg
  obtain ⟨x, hx, m⟩ := h g hg
  have := Subgroup.mul_mem_sup hx m
  simpa using this

theorem cyc_of {g : G} (h : modCyclotomicCharacter l g = 1) : g ∈ Gal (cyc l) := mem_Gal_cyc.2 fun z hz => by
  have e := modCyclotomicCharacter_spec₂ g hz
  rw [h] at e
  have lp : l.Prime := Fact.out
  have : Fact (1 < l) := ⟨lp.one_lt⟩
  simpa [ZMod.val_one] using e

theorem ex_gen (tF : TR F) : ∃ g₀ ∈ Gal F, g₀ ii = -ii ∧ ∀ g ∈ Gal F, ∃ k : ℤ, modCyclotomicCharacter l g = modCyclotomicCharacter l g₀ ^ k := by
  obtain ⟨⟨h, hh⟩, gh⟩ := IsCyclic.exists_generator (α := (Gal F).map (modCyclotomicCharacter l))
  have zp : ∀ g ∈ Gal F, ∃ k : ℤ, modCyclotomicCharacter l g = h ^ k := fun g hg => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (gh ⟨modCyclotomicCharacter l g, g, hg, rfl⟩)
    exact ⟨k, by simpa using (congrArg Subtype.val hk).symm⟩
  obtain ⟨g₁, h₁, rfl⟩ := hh
  by_cases i1 : g₁ ii = -ii
  · exact ⟨g₁, h₁, i1, zp⟩
  have i2 : g₁ ii = ii := (TotallyRealModularity.SmoothingRotationAverages.galois_ii_eq_or_eq_neg g₁).resolve_right i1
  obtain ⟨c, hc⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc
  have ci : c ii = -ii := by
    obtain ⟨φ, hφ⟩ := hc
    have a := hφ ii
    have s : φ ii ^ 2 = -1 := by rw [← map_pow, sqrtNegOne_sq, map_neg, map_one]
    have b : star (φ ii) = -φ ii := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (s.trans Complex.I_sq.symm)) with e | e <;> simp [e]
    rw [b, ← map_neg] at a
    exact φ.injective a
  obtain ⟨k, hk⟩ := zp c cF
  have m : g₁ ^ (-k) ∈ Gal (IntermediateField.adjoin ℚ {ii}) :=
    zpow_mem (mem_Gal_adjoin.2 i2) _
  have i3 : (g₁ ^ (-k)) ii = ii := mem_Gal_adjoin.1 m
  have f₁ : g₁ ^ (-k) ∈ Gal F := zpow_mem h₁ _
  refine ⟨g₁ * (c * g₁ ^ (-k)), mul_mem h₁ (mul_mem cF f₁), ?_, ?_⟩
  · simp only [AlgEquiv.mul_apply, i3, ci, map_neg, i2]
  · have : modCyclotomicCharacter l (g₁ * (c * g₁ ^ (-k))) = modCyclotomicCharacter l g₁ := by
      rw [map_mul, map_mul, hk, map_zpow, zpow_neg, mul_inv_cancel, mul_one]
    rw [this]; exact zp
end TotallyRealModularity.H.p
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt Tate du md E₁ IsComplexConjugation₄ tf TorIso SplC Cen)
open EllipticTateModule.SolubleExtensionBadPlaces (md_eq_one_of_mem_gal_torsionField)
open EllipticTateModule.TeichmullerQuadraticTwisting (ii)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek ResidualPotentialAutomorphy LgK IntersectionSolubleTotallyReal)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.PrimeFieldRepresentation TotallyRealModularity.H.p
namespace TotallyRealModularity.H

theorem residualPotAutomorphyPrimeField_of_baseChange (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ym : EllipticTateModule.T.TwistedModularCurvePoint) (mf : ModularityTotallyRealSubfields) (kp : LgK) (sk : IntersectionSolubleTotallyReal) (se : CMCurveTorsionFieldSoluble) (ch : ChebotarevDegreeOne₂)
    (bx : BcX) (cu : CuspCM) : ResidualPotAutomorphyPrimeField₂ := by
  intro l _ F X ι ρb k₀ Y hl tF fX gX rs dt
  have lp : l.Prime := Fact.out
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨r, fz, dr, hρ⟩ := ex_r rs dt
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := id fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX fF) (fd_sup sT.2.1 fNr))
  have FV : F ≤ V := (le_sup_right.trans le_sup_left).trans le
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have TV : tf F E₁ l ≤ V := (le_sup_left.trans le_sup_right).trans le
  have kV : ∀ g ∈ Gal V, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨S₀, aS, cS⟩ := SolubleFieldChebotarev.exT ch (insert l (insert 2 ∅)) hr le_rfl FV TV fV kV
  have oF := EllipticTateModule.TeichmullerQuadraticTwisting.ovr F
  obtain ⟨g₀, g₀F, g₀i, g₀z⟩ := ex_gen (l := l) tF
  obtain ⟨P₁, φ₁, m₁, o₁, d₁, i₁, f₁, r₁, e₁⟩ : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off (insert l (insert 2 ∅)) P ∧
      Dec P ≤ Gal F ∧ Ine P ≤ Gal V ∧ IsFrob F P φ ∧ (r φ).val.trace = 0 ∧ g₀⁻¹ * φ ∈ Gal (tf F E₁ l) := by
    let d := (r g₀).val.det
    have d0 : d ≠ 0 := (Matrix.isUnits_det_units (r g₀)).ne_zero
    let M : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, 0]
      (by simp [Matrix.det_fin_two_of, d0])
    have dM : M.val.det = d := by simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of]
    have tM : M.val.trace = 0 := by simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two]
    have lgT := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.1 _ sT
    obtain ⟨t, tT, rt⟩ := sl_r (Gal_anti sT.1) lgT hρ ((r g₀)⁻¹ * M) (by
      rw [Units.val_mul, Matrix.det_mul, dM]
      have := Matrix.det_mul (r g₀)⁻¹.val (r g₀).val
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one] at this
      exact this.symm)
    have tF' : t ∈ Gal F := Gal_anti sT.1 tT
    obtain ⟨P, m, o, d', i, φ, f, e⟩ := ch F V FV fV (g₀ * t) (mul_mem g₀F tF') (insert l (insert 2 ∅))
    have rφ : r φ = M := by
      have h1 := hr φ f.1 _ (Gal_anti FV e)
      rw [mul_inv_cancel_left, kV _ e, mul_one, hr _ g₀F _ tF', rt, mul_inv_cancel_left] at h1
      exact h1.symm
    refine ⟨P, φ, m, o, d', i, f, by rw [rφ, tM], ?_⟩
    have c : t * (φ⁻¹ * (g₀ * t))⁻¹ = g₀⁻¹ * φ := by group
    rw [← c]
    exact mul_mem tT (inv_mem (Gal_anti TV e))
  have φ₁F : φ₁ ∈ Gal F := f₁.1
  have nF : NumberField F := { to_finiteDimensional := fF }
  have mdφ : ∀ (e : ℕ → Fin 2 → EllipticTateModule.Pt E₁) (ρ : Rep 2 ℤ_[l]), Tate F E₁ e ρ → md ρ φ₁ = md ρ g₀ := fun e ρ T => by
    obtain ⟨hom, -, -, -⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l).2 e ρ T
    have e1 : φ₁ = g₀ * (g₀⁻¹ * φ₁) := by group
    rw [e1, SmoothingRotationAverages.isHom_modReduction hom _ g₀F _ (Gal_anti sT.1 e₁), md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty oF T e₁, mul_one]
  obtain ⟨o₁a, o₁b⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o₁
  have h2₁ : (2 : Zb) ∉ P₁ := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o₁b).1
  have tc₁ := torsionIso_and_central_of_trace_eq_zero tF l2 r P₁ φ₁ fz dr m₁ o₁a h2₁ (fun g hg => kV g (i₁ hg.1)) f₁ r₁
    fun e ρ T => by rw [mdφ e ρ T]; exact trace_mod_eq_zero_of_map_I_eq_neg T g₀F g₀i
  obtain ⟨l₀, hl₀, h5, hne⟩ : ∃ l₀ : ℕ, Fact l₀.Prime ∧ 5 < l₀ ∧ l₀ ≠ l := by
    by_cases h : l = 7
    · exact ⟨11, ⟨by norm_num⟩, by norm_num, by omega⟩
    · exact ⟨7, ⟨by norm_num⟩, by norm_num, fun e => h e.symm⟩
  obtain ⟨e₀, ρ₀, T₀⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l₀).1
  have aS' : ∀ P ∈ insert P₁ S₀, P.IsMaximal ∧ Dec P ≤ Gal F ∧ IsEllipticCurveOver F E₁ ∧ (∃ a, GoodAt F E₁ P a) ∧
      TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r := fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact ⟨m₁, d₁, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F m₁ h2₁, tc₁⟩
    · have a := aS P hP
      obtain ⟨φ, f, c, hc, c1, c2⟩ := a.fr
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp a.off
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      exact ⟨a.max, a.dec, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F a.max o3, (se l F l2 tF).2 r P φ c fz dr a.max o1 o3
        (fun g hg => kV g (a.ine hg.1)) f hc c1 c2⟩
  obtain ⟨F', A, hF', tF', oA, hP', -, iA⟩ := ym l₀ l F E₁ e₀ ρ₀ r (insert P₁ S₀) (fun _ => E₁) tF oF h5 (by omega) hne T₀ fz dr
    fun P hP => by
      obtain ⟨a1, -, a2, a3, a4⟩ := aS' P hP
      exact ⟨a1, a2, a3, .inl rfl, a4⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) hF' tF'
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K, E₀, gK, lK, bs, dL'⟩ := exists_galois_field_split_quadratic_compositum (S := insert P₁ S₀) tK' gK' fun P hP => ⟨(aS' P hP).1, dK' P fun x hx y hy =>
    (hP' P hP x hx).1 ⟨hy, SolubleFieldChebotarev.dec_smul gFF hx (aS' P hP).2.1 hy⟩⟩
  have dL : ∀ P ∈ S₀, Dec P ≤ Gal (K ⊔ E₀) := fun P hP => dL' P (Finset.mem_insert_of_mem hP)
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have tK := bs.1
  have nK : NumberField K := { to_finiteDimensional := tK.1 }
  have := tK.2
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have FL := gL.1
  have φ₁L : φ₁ ∈ Gal (K ⊔ E₀) := dL' P₁ (Finset.mem_insert_self _ _) (frob_Dec f₁)
  have ebφ : AutomorphyLiftingStatement.modCyclotomicCharacter l φ₁ = AutomorphyLiftingStatement.modCyclotomicCharacter l g₀ := by
    obtain ⟨e, ρ, T⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l).1
    refine Units.ext ?_
    show eb l φ₁ = eb l g₀
    rw [← SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T φ₁F, ← SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T g₀F, mdφ e ρ T]
  have idx := rel_eq (l := l) FL fun g hg => by
    obtain ⟨k, hk⟩ := g₀z g hg
    refine ⟨φ₁ ^ k, zpow_mem φ₁L k, cyc_of ?_⟩
    rw [map_mul, map_inv, map_zpow, ebφ, hk, inv_mul_cancel]
  have cl : ∀ g ∈ Gal F, SolubleFieldChebotarev.ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dL P hP d, Gal_anti XV m⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨φ₀, φL, φr⟩ : ∃ φ ∈ Gal (K ⊔ E₀), φ ∈ Gal F ∧ ρb φ = ρb c₀ := by
    obtain ⟨P, hP, φ, d, m⟩ := cS c₀ cF ⟨c₀, .inr hc₀, by simp, rfl⟩
    have φF := (aS P hP).dec d
    have e : r c₀ = r φ := by
      have := hr φ φF _ (Gal_anti FV m)
      rw [mul_inv_cancel_left, kV _ m, mul_one] at this
      exact this
    exact ⟨φ, dL P hP d, φF, by rw [hρ φ φF, hρ c₀ cF, e]⟩
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.2.1 _ gL
    ⟨φ₀, φL, fun z => by rw [φr.2]; exact not_scalar l2 rs.fz.1 hc₀ cF (dt c₀ cF) z⟩
  have fzL : IsOpenKernelHom (Gal (K ⊔ E₀)) ρb := ⟨fun a ha b hb => rs.fz.1 a (Gal_anti FL ha) b (Gal_anti FL hb),
    let ⟨N, fN, hN⟩ := rs.fz.2; ⟨N, fN, fun g hg => hN g ⟨Gal_anti FL hg.1, hg.2⟩⟩⟩
  have irL := (kp l _ ρb k₀ Y (by omega) fL fzL lgL).1.1
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk l F (tf F E₁ l) (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => cl g (Gal_anti sT.1 hg) ⟨1, .inl rfl, by simpa using hg, by
      have a : mp l (it (r g)) = mp l (it 1) := by
        have := hρ g (Gal_anti sT.1 hg)
        rw [e] at this
        rw [invTranspose_one, map_one]
        have h2 : Y⁻¹ * 1 * Y = mp l (it (r g)) := by rw [this]; group
        rw [← h2]; group
      rw [eq_of_invTranspose_eq (mp_inj a), SmoothingRotationAverages.hom_one hr]⟩)
    fun c hc => cl c (PolarisedDeformation.hf.tr_conj tF hc) ⟨c, .inr hc, by simp, rfl⟩
  have FK : F' ≤ K := lK'.trans lK
  have oK : IsEllipticCurveOver K A := EllipticTateModule.SolubleExtensionBadPlaces.isEllipticCurveOver_mono FK tK.1 oA
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  have iso : Iso (Gal (K ⊔ E₀)) ρb (red (du ρ)) := iso_red (fun g hg => hρ g (Gal_anti FL hg))
    ((iA e ρ hT).mono (Gal_anti (FK.trans le_sup_left)))
  obtain ⟨π, c, ra, at'⟩ := aut mf bx cu hS gl (le_sup_left : K ≤ K ⊔ E₀) bs.2.2.1.1 bs.2.2.2 oK
    (⟨hT.1, fun g hg => hT.2 g (Gal_anti FK hg)⟩ : Tate K A e ρ) ι (AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso iso irL)
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, ⟨π, du ρ, c, ra, at', iso⟩, idx, B, b1, b2,
    bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
end TotallyRealModularity.H
end
end
section
namespace TotallyRealModularity.H
open AutomorphicTensorProduct.TensorProductFromCohomology AutomorphyLifting AutomorphyLifting.E
theorem hsb : RankTwoLocalRepLiftingStatement := HsBL_of_Fl_of_Sim_of_FillG_of_AdT_of_ImUp fieldConstructions_unconditional PolarisedDeformation.K.sim fiG AutomorphyLifting.T.adT PolarisedDeformation.H.imUp
theorem ptI : PtI := localPointCrystallineDetImplication_holds crystallineCharacterUnramQuadratic_holds₂ crDet
theorem ptR : ReducibleLocalLiftExists := reducibleLocalLiftImplication_holds kummerUnitExtensionsCrystalline_holds
theorem localComponentAtL_holds : LocalComponentAtL := famSOf PolarisedDeformation.K.sim BreuilKisin.kisin_potentially_crystalline_lifting_rings dimP crDet SerreNebentypus.retr
theorem residualPotAutomorphyPrimeField_holds : ResidualPotAutomorphyPrimeField₂ :=
  residualPotAutomorphyPrimeField_of_baseChange BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob MoretBaillyTheory.twistedModularCurvePoint_holds modFld G.lgK G.intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds bcX (cuspCMOf chebotarevDegreeOne_holds)
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem potCrystalline_lift_of_residualPotentialAutomorphy (C : ℕ) (Q : G.ResidualMatrixCondition) (hC : 6 ≤ C) (r : G.ResidualPotentialAutomorphy C Q) : LiftG2 C Q := liftG2 s hsb dimP crDet C Q hC r
theorem serreAny : SerreAny := serre_of s hsb dimP crDet ptI ptR
theorem serreAnyB : SerreModularityOrdinary.SerreAny := serreAny_transfer GT.main (serreAny s)
theorem fontaine_mazur_weight_two : FontaineMazurWeightTwo := fontaineMazurAnyRamificationImplication_holds (AutomorphyLifting.X.lifting_monodromy_cm_field s) G.lgK (G.egU s) (G.solubleDescentParallelWeight_holds s) residualPotAutomorphyPrimeField_holds
theorem liftG3 : LiftG3 := potCrystallineLiftOfLocalPoints_holds SerreNebentypus.kw localComponentAtL_holds localComponentAwayFromL_holds (SerreNebentypus.locBOf KhareWintenbergerLifts.locB) SerreNebentypus.nebentypusInertiaDichotomy_holds (finitenessOverCMField_of_lifting s hsb) G.lgK
  (G.residualPotentialAutomorphy_primeField G.lgK G.intersectionSolubleTotallyReal_holds) ptI ptR ptV
theorem serreAll : SerreAll := serreAllOf (liftG3 s) (fontaine_mazur_weight_two s) twU psiEx SerreNebentypus.nebentypusFormOfModel_holds weightTwoIffInfinitesimalCharacter_holds mdlEx
theorem serreAllB : SerreModularityOrdinary.SerreAll := serreAll_transfer GT.main (serreAll s)
end TotallyRealModularity.H
end
section
namespace TotallyRealModularity
theorem serreAny : SerreAny := H.serreAny (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec)
theorem serreAnyB : SerreModularityOrdinary.SerreAny := H.serreAnyB (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec)
theorem serreAll : SerreAll := H.serreAll (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec)
theorem serreAllB : SerreModularityOrdinary.SerreAll := H.serreAllB (UnitaryTraceFormula.spec_of TwistedTraceFormula.spec)
end TotallyRealModularity
end
