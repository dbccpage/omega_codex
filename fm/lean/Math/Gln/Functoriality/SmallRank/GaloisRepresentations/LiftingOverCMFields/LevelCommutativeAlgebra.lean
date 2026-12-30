import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.PatchingTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.GaussianElimination
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.TraceOneIdempotents
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.FrobeniusDensityDiscreteLogarithms
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.TaylorWilesPlace
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CMField
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.EnormousImageCommutator
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.EnormousImageCocycles
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.PermutationModuleSplitting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.TameEquations
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SystemExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.Augmentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.DeformationRingPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.InertiaCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.BaseLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.SphericalHeckePolynomial
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.CoefficientHeckeAction
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriInclusionTrace
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.AuxiliaryPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.FiniteComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.TopDegreeFiniteness
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.HeightFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Main
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.HarmonicCochain
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.NeatCongruenceSubgroups
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.HeckeData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.AugmentationLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.HeckePoint
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Existence
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LocalData
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnramifiedLiftingCM.CohomologicalCondition
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnramifiedLiftingCM.BaseLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnramifiedLiftingCM.LevelComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnramifiedLiftingCM.LiftingTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnramifiedLiftingCM.Main
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 PolarisedDeformation.th1

namespace DerivedPatching.At
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fin_lift {A D : Type} [CommRing A] [CommRing D] [Finite D] {h : ℕ} (c : A →+* D) (x : Fin h → D)
    (hx : ∀ i, IsNilpotent (x i)) :
    ∃ f : MvPowerSeries (Fin h) A →+* D, (∀ a, f (C a) = c a) ∧ ∀ i, f (X i) = x i := by
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical D
  have := compl_nil hN
  exact Ultrapatching.exists_lift (nilradical D) c x hx
theorem nil_max {R D : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing D] [Finite D]
    (g : R →+* D) {r} (h : r ∈ maximalIdeal R) : IsNilpotent (g r) :=
  ⟨Nat.card D, by
    rw [← map_pow, pow_ker g (s := 0) (by simpa using Ideal.pow_mem_pow h _), map_zero]⟩
theorem sub_cc {A : Type} [CommRing A] {h : ℕ} (g : MvPowerSeries (Fin h) A) :
    g - C (constantCoeff g) ∈ Ideal.span (Set.range X) := by
  have := Ultrapatching.ker_constantCoeff (σ := Fin h) (A := A)
  exact this.le (by simp [RingHom.mem_ker])

variable {T D : Type} [CommRing T] [Algebra (OE E) T] [CommRing D] [Finite D] {RN : CompleteNoetherianLocalAlgebra E}
  {κ : T →ₐ[OE E] RN.R}
theorem dens (dn : IsTopologicallyGeneratedBy RN (Set.range κ)) (𝔧 : Ideal RN.R) [Finite (RN.R ⧸ 𝔧)] (y) : ∃ t, y - κ t ∈ 𝔧 := by
  obtain ⟨b, hb, e⟩ := dn y (Nat.card (RN.R ⧸ 𝔧))
  obtain ⟨t, rfl⟩ := Algebra.adjoin_le (S := κ.range) (fun _ h => h) hb
  exact ⟨t, Ideal.Quotient.eq.1 (pow_ker _ e)⟩
omit [Finite D] in
theorem b_ex (dn : IsTopologicallyGeneratedBy RN (Set.range κ)) (𝔧 : Ideal RN.R) [Finite (RN.R ⧸ 𝔧)] (ψ : T →+* D)
    (hψ : ∀ t, κ t ∈ 𝔧 → ψ t = 0) : ∃ b : RN.R →+* D, (∀ t, b (κ t) = ψ t) ∧ ∀ y ∈ 𝔧, b y = 0 := by
  let g : T →+* RN.R ⧸ 𝔧 := (Ideal.Quotient.mk 𝔧).comp κ
  have sj : Function.Surjective g := fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (dens dn 𝔧 y).imp fun t ht => (Ideal.Quotient.eq.2 ht).symm
  refine ⟨(g.liftOfSurjective sj ⟨ψ, fun t ht => hψ t (Ideal.Quotient.eq_zero_iff_mem.1 ht)⟩).comp
    (Ideal.Quotient.mk 𝔧), fun t => RingHom.liftOfSurjective_comp_apply _ _ _ t, fun y hy => ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]

theorem alg_ex (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {q h₀ G : ℕ} (w : Fin G → R.R)
    (hw : Ideal.span (Set.range w) = maximalIdeal R.R) (dn : IsTopologicallyGeneratedBy RN (Set.range κ))
    (p : R.R →ₐ[OE E] (psC RN h₀).R) (ps : Function.Surjective p) (δ : Fin q → T)
    (hδ : ∀ i, κ (δ i) ∈ maximalIdeal RN.R) (φ : T →+* D) (β : PS E (q + h₀) →+* D)
    (h0 : ∀ o, φ (algebraMap (OE E) _ o) = β (C o)) (h1 : ∀ i, β (X (Fin.castAdd h₀ i)) = φ (δ i))
    (nl : ∀ t, κ t ∈ maximalIdeal RN.R → IsNilpotent (φ t)) (𝔧 : Bool → Ideal RN.R)
    (fj : ∀ k, Finite (RN.R ⧸ 𝔧 k)) :
    ∃ (θ : (psC (mvPowerSeriesCompleteLocal fd (Fin (q + h₀))) G).R →ₐ[OE E] R.R) (α : MvPowerSeries (Fin G) (PS E (q + h₀)) →+* D),
      Function.Surjective θ ∧ (∀ s, α (C s) = β s) ∧
      (∀ i, constantCoeff (R := RN.R) (p (θ (constPowerSeriesAlgHom (mvPowerSeriesCompleteLocal fd _) G (X i : PS E _)))) ∈
        Ideal.span (Set.range fun i => κ (δ i))) ∧
      (∀ k f, p (θ f) ∈ (𝔧 k).map (constPowerSeriesAlgHom RN h₀) → α f ∈ ((𝔧 k).comap κ).map φ) ∧
      (∀ f, constantCoeff (R := RN.R) (p (θ f)) ∈ Ideal.span (Set.range fun i => κ (δ i)) →
        α f ∈ ((𝔧 true).comap κ).map φ ⊔ Ideal.span (Set.range fun i => β (X i))) ∧
      ∀ f t, p (θ f) = constPowerSeriesAlgHom RN h₀ (κ t) → α f - φ t ∈ ((𝔧 true).comap κ).map φ := by
  have := noethO fd
  let 𝔨 : Ideal RN.R := ⨅ k : Option Bool, k.elim (maximalIdeal _ ^ 1) 𝔧
  have : Finite (RN.R ⧸ 𝔨) := by
    have : ∀ k : Option Bool, Finite (RN.R ⧸ k.elim (maximalIdeal RN.R ^ 1) 𝔧) :=
      fun k => by cases k; exacts [fin_pow fd RN 1, fj _]
    exact .of_injective _ (Ideal.quotientInfToPiQuotient_inj _)
  let I : Ideal D := (𝔨.comap κ).map φ
  have hI : ∀ k, I ≤ ((𝔧 k).comap κ).map φ := fun k => Ideal.map_mono (Ideal.comap_mono (iInf_le _ (some k)))
  have hn : I ≤ nilradical D := Ideal.map_le_iff_le_comap.2 fun t ht =>
    nl t (by simpa using (iInf_le _ none : 𝔨 ≤ _) ht)
  let m := Ideal.Quotient.mk I
  have : Finite (D ⧸ I) := .of_surjective m Ideal.Quotient.mk_surjective
  obtain ⟨b₀, b1, b2⟩ := b_ex dn 𝔨 (m.comp φ) fun t ht =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ht)
  obtain ⟨b, b3, b4⟩ := fin_lift b₀ (fun j => m (β (X (Fin.natAdd q j)))) fun j =>
    nil_max (m.comp β) (X_max _)
  let y : Fin (q + h₀) → MvPowerSeries (Fin h₀) RN.R := Fin.addCases (fun i => C (κ (δ i))) X
  choose x hx using fun i => ps (y i)
  have := R.complete
  obtain ⟨θ₀, e0, e1⟩ := Ultrapatching.exists_lift (maximalIdeal R.R) (algebraMap (OE E) _) x fun i =>
    max_of p (hx i ▸ by
      induction i using Fin.addCases with
      | left i => exact mem_max.2 (by simpa [y] using hδ i)
      | right i => exact mem_max.2 (by simp [y]))
  have wm : ∀ i, w i ∈ maximalIdeal R.R := fun i => hw ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨θ, ⟨t1, t2⟩, -⟩ := (cop_ps (mvPowerSeriesCompleteLocal fd (Fin (q + h₀))) G).up R
    (fun _ => ⟨θ₀, fun o => (congrArg θ₀ (RingHom.congr_fun c_eq_algebraMap o)).symm.trans (e0 o)⟩) w wm
  have t3 : ∀ s : PS E (q + h₀), θ (constPowerSeriesAlgHom (mvPowerSeriesCompleteLocal fd _) G s) = θ₀ s := AlgHom.congr_fun (t1 ())
  choose u hu using fun i => Ideal.Quotient.mk_surjective (b (p (w i)))
  obtain ⟨α, a1, a2⟩ := fin_lift β u fun i => by
    obtain ⟨r, hr⟩ := nil_max (b.comp (p : R.R →+* _)) (wm i)
    have : u i ^ r ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_pow, hu]; exact hr)
    exact IsNilpotent.of_pow (hn this)
  have key : ∀ f, m (α f) = b (p (θ f)) := by
    refine ps_ext (α := m.comp α) (β := (b.comp (p : R.R →+* _)).comp θ.toRingHom) (fun s => ?_) fun i => ?_
    · refine (congrArg m (a1 s)).trans (.trans ?_ (congrArg (fun r => b (p r)) (t3 s)).symm)
      refine ps_ext (α := m.comp β) (β := (b.comp (p : R.R →+* _)).comp θ₀) (fun o => ?_) (fun i => ?_) s
      · change m _ = b (p _)
        rw [e0, p.commutes, ← (constPowerSeriesAlgHom RN h₀).commutes, jC_eq_C, b3, ← κ.commutes, b1, ← h0]; rfl
      · change m _ = b (p _)
        rw [e1, hx]
        induction i using Fin.addCases with
        | left i => simp [y, b3, b1, h1]
        | right i => simp [y, b4]
    · exact (congrArg m (a2 i)).trans ((hu i).trans (congrArg (fun r => b (p r)) (t2 i)).symm)
  refine ⟨θ, α, surj_hom θ (hw ▸ Ideal.span_le.2 ?_), a1, fun i => ?_, fun k f hf => ?_, fun f hf => ?_,
    fun f t e => hI _ (Ideal.Quotient.eq.1 ((key f).trans (by rw [e, jC_eq_C, b3, b1]; rfl)))⟩
  · rintro _ ⟨i, rfl⟩
    exact t2 i ▸ Ideal.mem_map_of_mem _ (X_max i)
  · rw [t3, e1, hx]
    induction i using Fin.addCases with
    | left i => exact Ideal.subset_span ⟨i, by simp [y]⟩
    | right i => simp [y]
  · refine (Ideal.mem_quotient_iff_mem (hI k)).1 (key f ▸ ?_)
    refine Ideal.mem_comap.1 (Ideal.map_le_iff_le_comap.2 (fun z hz => ?_) hf)
    obtain ⟨t, ht⟩ := dens dn 𝔨 z
    have e := b2 _ ht
    rw [map_sub, sub_eq_zero, b1] at e
    change b (C z) ∈ Ideal.map m (((𝔧 k).comap κ).map φ)
    rw [b3, e]
    refine Ideal.mem_map_of_mem m (Ideal.mem_map_of_mem φ ?_)
    simpa using sub_mem hz ((iInf_le _ (some k) : 𝔨 ≤ _) ht)
  · refine (Ideal.mem_quotient_iff_mem ((hI true).trans le_sup_left)).1 (key f ▸ ?_)
    rw [← sub_add_cancel (p (θ f)) (C (constantCoeff (R := RN.R) (p (θ f)))), map_add, b3]
    refine add_mem (Ideal.mem_comap.1 (Ideal.span_le.2 ?_ (sub_cc _)))
      (Ideal.mem_comap.1 (Ideal.span_le.2 ?_ hf)) <;> rintro _ ⟨i, rfl⟩
    · exact Ideal.mem_comap.2 <| (b4 i).symm ▸ Ideal.mem_map_of_mem m (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
    · exact Ideal.mem_comap.2 <| (b1 _).symm ▸ Ideal.mem_map_of_mem m (Ideal.mem_sup_right (Ideal.subset_span ⟨_, h1 i⟩))
end DerivedPatching.At
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 PolarisedDeformation.th1

namespace DerivedPatching.At
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}

theorem extended_maximalIdeal_eq_map (A : Type) [CommRing A] [Algebra (OE E) A] :
    maximalIdealExtension₂ E A = (maximalIdeal (OE E)).map (algebraMap _ _) :=
  le_antisymm (Ideal.span_le.2 fun _ ⟨_, h, e⟩ => e ▸ Ideal.mem_map_of_mem _ (mem_lam.2 h))
    (Ideal.map_le_iff_le_comap.2 fun _ h => Ideal.subset_span ⟨_, mem_lam.1 h, rfl⟩)
theorem extended_maximalIdeal_map {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]
    (f : A →ₐ[OE E] B) : (maximalIdealExtension₂ E A).map (f : A →+* B) = maximalIdealExtension₂ E B := by
  rw [extended_maximalIdeal_eq_map, extended_maximalIdeal_eq_map, Ideal.map_map, f.comp_algebraMap]
theorem gr_ext' {B : Type} [CommRing B] {f g : DiamondGroupRing E q N →+* B}
    (h0 : ∀ o, g (algebraMap (OE E) _ o) = f (algebraMap _ _ o)) (h : ∀ i, f (gn E q N i) = g (gn E q N i)) :
    f = g :=
  letI := (f.comp (algebraMap (OE E) _)).toAlgebra
  congrArg AlgHom.toRingHom (gr_ext (α := ⟨f, fun _ => rfl⟩) (β := ⟨g, h0⟩) h)
theorem quo_eqv {A O : Type} [CommRing A] [CommRing O] (ε : A →+* O) (c : O →+* A) (h : ∀ o, ε (c o) = o)
    {𝔟 : Ideal A} {𝔠 : Ideal O} (h1 : ∀ a, a - c (ε a) ∈ 𝔟) (h2 : 𝔟 ≤ 𝔠.comap ε) (h3 : 𝔠.map c ≤ 𝔟) :
    ∃ e : (A ⧸ 𝔟) ≃+* (O ⧸ 𝔠), ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ε a) := by
  have e : 𝔟 = RingHom.ker ((Ideal.Quotient.mk 𝔠).comp ε) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact le_antisymm h2 fun a ha => by simpa using add_mem (h1 a) (h3 (Ideal.mem_map_of_mem c ha))
  exact ⟨(Ideal.quotEquivOfEq e).trans (RingHom.quotientKerEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp fun o => ⟨c o, h o⟩)), fun _ => rfl⟩
noncomputable def aG (E : Cf l) (q N r : ℕ) : Ideal (DiamondGroupRing E q N) :=
  Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E _ ^ r
theorem augmentation_group_generator (i) : aug E q N (gn E q N i) = 1 := by simp [aug, gn]
theorem aug_eqv {A : Type} [CommRing A] [Algebra (OE E) A] (ε : A →ₐ[OE E] OE E) (K : Ideal A)
    (h1 : ∀ a, a - algebraMap (OE E) A (ε a) ∈ K) (h2 : ∀ a ∈ K, ε a = 0) (r : ℕ) :
    ∃ e : (A ⧸ K ⊔ maximalIdealExtension₂ E A ^ r) ≃+* (OE E ⧸ maximalIdeal (OE E) ^ r),
      ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ε a) := by
  have e0 : ∀ o, ε (algebraMap _ _ o) = o := ε.commutes
  refine quo_eqv (ε : A →+* OE E) (algebraMap (OE E) A) e0 (fun a => Ideal.mem_sup_left (h1 a))
    (sup_le (fun a ha => ?_) ?_) (by rw [Ideal.map_pow, ← extended_maximalIdeal_eq_map]; exact le_sup_right)
  · exact Ideal.mem_comap.2 (by rw [RingHom.coe_coe, h2 a ha]; exact zero_mem _)
  · refine (Ideal.pow_right_mono (Ideal.span_le.2 ?_) r).trans (Ideal.le_comap_pow _ r)
    rintro _ ⟨o, ho, rfl⟩
    exact Ideal.mem_comap.2 ((e0 o).symm ▸ mem_lam.2 ho)
theorem gr_aug (K : Ideal (DiamondGroupRing E q N)) (hK : ∀ i, gn E q N i - 1 ∈ K) (a) :
    a - algebraMap (OE E) _ (aug E q N a) ∈ K := by
  have e : Ideal.Quotient.mkₐ (OE E) K = ((Ideal.Quotient.mkₐ (OE E) K).comp
      (Algebra.ofId (OE E) (DiamondGroupRing E q N))).comp (aug E q N) := gr_ext (B := DiamondGroupRing E q N ⧸ K) fun i => by
    rw [AlgHom.comp_apply, augmentation_group_generator, map_one]
    exact Ideal.Quotient.eq.2 (hK i)
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun e a)
theorem exists_ringEquiv_quotient_aG (r) : ∃ e : (DiamondGroupRing E q N ⧸ aG E q N r) ≃+* (OE E ⧸ maximalIdeal (OE E) ^ r),
    ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (aug E q N a) :=
  aug_eqv (aug E q N) (Ideal.span (Set.range fun i => gn E q N i - 1))
    (gr_aug _ fun i => Ideal.subset_span (Set.mem_range_self i)) (fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (aug E q N))).2 ?_ ha
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, augmentation_group_generator, map_one, sub_self]) r
theorem exists_ringEquiv_quotient_aN (h r) : ∃ e : (PS E h ⧸ aN E h r) ≃+* (OE E ⧸ maximalIdeal (OE E) ^ r),
    ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (constantCoeff a) := by
  refine quo_eqv (𝔟 := aN E h r) (cc E h) C constantCoeff_C (fun a => Ideal.mem_sup_left (sub_cc a))
    (sup_le (Ideal.span_le.2 ?_) ((Ideal.pow_right_mono (fun _ => mem_max.1) _).trans (Ideal.le_comap_pow _ _)))
    (le_sup_of_le_right ?_)
  · rintro _ ⟨i, rfl⟩; simp [cc]
  · rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun o ho => mem_max.2 (by simpa using ho)) _
theorem map_aG_eq_span_sup {T : Type} [CommRing T] [Algebra (OE E) T] (s : DiamondGroupRing E q N →ₐ[OE E] T) (r) :
    (aG E q N r).map (s : DiamondGroupRing E q N →+* T) =
      Ideal.span (Set.range fun i => s (gn E q N i) - 1) ⊔ maximalIdealExtension₂ E T ^ r := by
  simp [aG, Ideal.map_sup, Ideal.map_pow, extended_maximalIdeal_map, Ideal.map_span, ← Set.range_comp, Function.comp_def]
theorem isMaximal_aG_one : (aG E q N 1).IsMaximal := by
  obtain ⟨e, -⟩ := exists_ringEquiv_quotient_aG (E := E) (q := q) (N := N) 1
  rw [pow_one] at e
  exact Ideal.Quotient.maximal_of_isField _ (e.toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 inferInstance))
theorem group_generator_pow_eq_one (i) : gn E q N i ^ l ^ N = 1 := by
  rw [gn, AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.one_def]
  congr 1; ext j; simp only [Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, Pi.zero_apply]
theorem gr_noeth (fd : FiniteDimensional ℚ_[l] E) : IsNoetherianRing (DiamondGroupRing E q N) :=
  have := noethO fd
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  .of_finite (OE E) _
theorem exists_aG_pow_le_lamS_pow (fd : FiniteDimensional ℚ_[l] E) (M) : ∃ r, aG E q N 1 ^ r ≤ maximalIdealExtension₂ E _ ^ M := by
  have := gr_noeth (q := q) (N := N) fd
  suffices h : aG E q N 1 ≤ (maximalIdealExtension₂ E _).radical by
    obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
    exact ⟨r * M, by rw [pow_mul]; exact Ideal.pow_right_mono hr M⟩
  refine sup_le (Ideal.span_le.2 ?_) (by simpa using Ideal.le_radical)
  rintro _ ⟨i, rfl⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : l.Prime) (gn E q N i - 1) 1 N
  rw [sub_add_cancel, group_generator_pow_eq_one, one_pow] at hr
  have : (l : DiamondGroupRing E q N) ∈ maximalIdealExtension₂ E _ := Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, by simp⟩
  exact ⟨l ^ N, by
    rw [show (gn E q N i - 1) ^ l ^ N = l * -((gn E q N i - 1) * r) by linear_combination -hr]
    exact Ideal.mul_mem_right _ _ this⟩
theorem gr_fin (fd : FiniteDimensional ℚ_[l] E) (M) : Finite (DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ M) := by
  have := gr_noeth (q := q) (N := N) fd
  obtain ⟨r, hr⟩ := exists_aG_pow_le_lamS_pow (q := q) (N := N) fd M
  obtain ⟨e, -⟩ := exists_ringEquiv_quotient_aG (E := E) (q := q) (N := N) 1
  have : Finite (OE E ⧸ maximalIdeal (OE E) ^ 1) := fin_pow fd (integersCompleteLocal E fd) 1
  have := Finite.of_equiv _ e.symm.toEquiv
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (aG E q N 1)) r
  exact .of_surjective _ (Ideal.Quotient.factor_surjective hr)

theorem card_pow {A T : Type} [CommRing A] [CommRing T] (s : A →+* T) (𝔪A : Ideal A) [𝔪A.IsMaximal]
    (K : Cx T) (𝔪 : Ideal T) [𝔪.IsPrime] (j) [Finite (K.LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j)] :
    ∃ n, Nat.card (K.LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j) = Nat.card (A ⧸ 𝔪A) ^ n := by
  let := Module.compHom (K.LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j) s
  have h : Module.IsTorsionBySet A (K.LocalizedQuotientCohomology 𝔪 (𝔪A.map s) j) 𝔪A := fun x a => by
    induction x using LocalizedModule.induction_on with | _ v t => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    change s a • LocalizedModule.mk (Submodule.Quotient.mk v : K.H (𝔪A.map s) j) t = 0
    rw [LocalizedModule.smul'_mk, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2,
      LocalizedModule.zero_mk]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.mem_map_of_mem s a.2) trivial)
  let := h.module
  let := Ideal.Quotient.field 𝔪A
  exact ⟨_, Module.natCard_eq_pow_finrank⟩
theorem exists_degree_function_with_card (m : ℕ) (a : ℕ → ℕ) : ∃ (n : ℕ) (dg : Fin n → ℕ), (∀ i, dg i ≤ m) ∧
    ∀ j ≤ m, (Finset.univ.filter fun i => dg i = j).card = a j := by
  let M : Multiset ℕ := ∑ j ∈ Finset.range (m + 1), Multiset.replicate (a j) j
  refine ⟨_, List.Vector.get ⟨M.toList, rfl⟩, fun i => ?_, fun j hj => ?_⟩
  · have : M.toList.get i ∈ M := Multiset.mem_toList.1 (List.get_mem ..)
    obtain ⟨j, h1, h2⟩ := Multiset.mem_sum.1 this
    exact (Multiset.eq_of_mem_replicate h2).trans_le (by simpa [Nat.lt_succ_iff] using h1)
  · refine (Fin.card_filter_univ_eq_vector_get_eq_count j _).trans ?_
    change M.toList.count j = _
    rw [← Multiset.coe_count, Multiset.coe_toList]
    simp [M, Multiset.count_sum', Multiset.count_replicate, hj]
end DerivedPatching.At
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 PolarisedDeformation.th1 DerivedPatching.GradedMatrixComplexes Filter

namespace DerivedPatching.At
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {R R₀ : CompleteNoetherianLocalAlgebra E} {J : Bool → Ideal R.R} {q h₀ δ N m n : ℕ}
  {W : Type} {c : ℕ → ℕ} {dg : Fin n → ℕ}

theorem map_aG_one_le_maximal (L : Lw R R₀ J q h₀ δ N W c) (fd : FiniteDimensional ℚ_[l] E) :
    (aG E q N 1).map (L.ι.comp L.s : DiamondGroupRing E q N →+* L.T) ≤ L.𝔪 := by
  obtain ⟨r, hr⟩ := exists_aG_pow_le_lamS_pow (q := q) (N := N) fd 1
  refine Ideal.IsPrime.le_of_pow_le (n := r) ?_
  rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  refine hr.trans ((pow_one _).le.trans (Ideal.span_le.2 ?_))
  rintro _ ⟨o, ho, rfl⟩
  have : algebraMap _ _ o ∈ L.𝔪.comap L.ι := L.loc ▸ Ideal.mem_comap.2 (L.κ.commutes o ▸ L.RN.lam o ho)
  have h := Ideal.mem_comap.1 this
  rw [L.ι.commutes] at h
  exact Ideal.mem_comap.2 (by rw [RingHom.coe_coe, AlgHom.commutes]; exact h)

theorem kil_map_iff_of_nul_sub {B B' : Type} [CommRing B] [CommRing B'] {d X Y : SquareMatrix₉ n B} (g : B →+* B')
    (h : IsMatrixNullHomotopic dg d (X - Y)) {j} : KillsCohomology₃ dg (d.map g) (X.map g) j ↔ KillsCohomology₃ dg (d.map g) (Y.map g) j := by
  have e := isMatrixNullHomotopic_map g h
  rw [Matrix.map_sub _ (map_sub g)] at e
  exact ⟨killsCohomology_congr_homotopic (isMatrixNullHomotopic_sub_symm e), killsCohomology_congr_homotopic e⟩

theorem cong_map {A B P : Type} [CommRing A] [CommRing B] (u : A →+* B) {𝔩 : Ideal A} {𝔩' : Ideal B}
    (h : 𝔩.map u ≤ 𝔩') {d d' : SquareMatrix₉ n A} {τ τ' : P → SquareMatrix₉ n A} (c : Cong 𝔩 dg d d' τ τ') :
    Cong 𝔩' dg (d.map u) (d'.map u) (fun f => (τ f).map u) (fun f => (τ' f).map u) := by
  let g := Ideal.quotientMap 𝔩' u (I := 𝔩) (Ideal.map_le_iff_le_comap.1 h)
  have e : ∀ M : SquareMatrix₉ n A, (M.map u).map (Ideal.Quotient.mk 𝔩') = (M.map (Ideal.Quotient.mk 𝔩)).map g :=
    fun M => by ext i j; simp [g]
  refine ⟨by rw [e, e, c.1], fun f => ?_⟩
  have := isMatrixNullHomotopic_map g (c.2 f)
  rw [← e, ← e, Matrix.map_sub _ (map_sub u)] at this
  exact this
theorem killsCohomology_map_iff_of_comm_square {A B₁ B₂ D : Type} [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing D] (u : A →+* B₂)
    (v : A →+* B₁) (e₁ : B₁ ≃+* D) (e₂ : B₂ ≃+* D) (e : (e₂ : B₂ →+* D).comp u = (e₁ : B₁ →+* D).comp v)
    (d X : SquareMatrix₉ n A) (j) : KillsCohomology₃ dg (d.map u) (X.map u) j ↔ KillsCohomology₃ dg (d.map v) (X.map v) j := by
  have k : ∀ M : SquareMatrix₉ n A, (M.map u).map (e₂ : B₂ →+* D) = (M.map v).map (e₁ : B₁ →+* D) :=
    fun M => by ext i j; exact RingHom.congr_fun e (M i j)
  rw [← killsCohomology_map_coe_ringEquiv_iff e₂, k, k, killsCohomology_map_coe_ringEquiv_iff e₁]
theorem kill_q {A S : Type} [CommRing A] [Algebra (OE E) A] [CommRing S] [Algebra (OE E) S] {M : Ideal S}
    (ω : A →ₐ[OE E] S ⧸ M ^ N) (hl : maximalIdealExtension₂ E S ≤ M) (a) (ha : a ∈ maximalIdealExtension₂ E A ^ (N + 1)) : ω a = 0 := by
  have := Ideal.mem_map_of_mem (ω : A →+* S ⧸ M ^ N) ha
  rw [Ideal.map_pow, extended_maximalIdeal_map, ← extended_maximalIdeal_map (Ideal.Quotient.mkₐ (OE E) (M ^ N)), ← Ideal.map_pow] at this
  have h := Ideal.map_mono ((Ideal.pow_right_mono hl _).trans (Ideal.pow_le_pow_right N.le_succ)) this
  rw [show Ideal.map ((Ideal.Quotient.mkₐ (OE E) (M ^ N) : _ →ₐ[OE E] _) : _ →+* S ⧸ M ^ N) (M ^ N) = ⊥
    from Ideal.map_quotient_self _] at h
  exact Ideal.mem_bot.1 h
theorem lift_q {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] (ω : A →ₐ[OE E] B)
    (𝔫 : Ideal A) (h : ∀ a ∈ 𝔫, ω a = 0) (𝔩 : Ideal A) (𝔩' : Ideal B) (hl : 𝔩.map (ω : A →+* B) ≤ 𝔩') :
    ∃ u : (A ⧸ 𝔫) →+* B, (∀ a, u (Ideal.Quotient.mk _ a) = ω a) ∧ (𝔩.map (Ideal.Quotient.mk 𝔫)).map u ≤ 𝔩' := by
  have e : ∀ a, Ideal.Quotient.lift 𝔫 (ω : A →+* B) h (Ideal.Quotient.mk _ a) = ω a := fun _ => rfl
  refine ⟨Ideal.Quotient.lift 𝔫 (ω : A →+* B) h, e, ?_⟩
  rw [Ideal.map_map, show (Ideal.Quotient.lift 𝔫 (ω : A →+* B) h).comp (Ideal.Quotient.mk _) = ω from RingHom.ext e]
  exact hl
theorem sq_gr {h r : ℕ} {M : Ideal (PS E h)} (ω : DiamondGroupRing E q N →ₐ[OE E] PS E h ⧸ M)
    {𝔠 : Ideal (OE E)} (f : DiamondGroupRing E q N →+* OE E ⧸ 𝔠 ^ r)
    (hf : ∀ a s, ω a = Ideal.Quotient.mk _ s → f a = Ideal.Quotient.mk _ (constantCoeff s))
    (g : DiamondGroupRing E q N →+* OE E ⧸ 𝔠 ^ r) (hg : ∀ a, g a = Ideal.Quotient.mk _ (aug E q N a))
    (hω : ∀ i, ∃ s, ω (gn E q N i) = Ideal.Quotient.mk _ s ∧ constantCoeff s = 1) : f = g := by
  refine gr_ext' (fun o => ?_) fun i => ?_
  · rw [hg, (aug E q N).commutes, hf _ (algebraMap _ _ o) (by rw [ω.commutes]; rfl),
      MvPowerSeries.algebraMap_apply, constantCoeff_C]
  · obtain ⟨s, h1, h2⟩ := hω i
    rw [hg, augmentation_group_generator, hf _ s h1, h2]
theorem omega_ex (fd : FiniteDimensional ℚ_[l] E) : ∃ (ω : DiamondGroupRing E q (N + 1) →ₐ[OE E] PowerSeriesModMaximalPow E (q + h₀) N)
    (u : (DiamondGroupRing E q (N + 1) ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q (N + 1)) ^ (N + 1)) →+* PowerSeriesModMaximalPow E (q + h₀) N),
    (∀ i, ω (gn E q (N + 1) i) = Ideal.Quotient.mk _ (1 + X (Fin.castAdd h₀ i))) ∧
    (∀ a, u (Ideal.Quotient.mk _ a) = ω a) ∧
    ((maximalIdealExtension₂ E (DiamondGroupRing E q (N + 1))).map (Ideal.Quotient.mk (maximalIdealExtension₂ E (DiamondGroupRing E q (N + 1)) ^ (N + 1)))).map u ≤
      maximalIdealExtension₂ E (PowerSeriesModMaximalPow E (q + h₀) N) := by
  have hl : maximalIdealExtension₂ E (PS E (q + h₀)) ≤ maximalIdeal _ := lam_le (A := mvPowerSeriesCompleteLocal fd (Fin (q + h₀)))
  obtain ⟨ω, hω⟩ := gr_lift (E := E) (N := N + 1) (fun i : Fin q =>
    (Ideal.Quotient.mk _ (1 + X (Fin.castAdd h₀ i)) : PowerSeriesModMaximalPow E (q + h₀) N)) fun i =>
      Ideal.Quotient.eq.2 (Ideal.pow_le_pow_right (by omega) (pow_prime_pow_sub_one_mem_ideal_pow (hl (l_lam (A := mvPowerSeriesCompleteLocal fd (Fin (q + h₀)))))
        (by simpa using X_max (R := OE E) (Fin.castAdd h₀ i)) (N + 1)))
  obtain ⟨u, h1, h2⟩ := lift_q ω _ (kill_q ω hl) _ _ (extended_maximalIdeal_map ω).le
  exact ⟨ω, u, hω, h1, h2⟩
theorem min_app (hM : C.Min) (fd : FiniteDimensional ℚ_[l] E) (L : Lw R R₀ J q h₀ δ (N + 1) W c)
    (hc : ∀ j, c j = Nat.card (OE E ⧸ maximalIdeal (OE E) ^ 1) ^
      (Finset.univ.filter fun i => dg i = j).card) :
    ∃ (d : Bool → SquareMatrix₉ n (DiamondGroupRing E q (N + 1) ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q (N + 1)) ^ (N + 1)))
      (τ : Bool → L.T → SquareMatrix₉ n (DiamondGroupRing E q (N + 1) ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q (N + 1)) ^ (N + 1))),
      (∀ k, Act (L.ι.comp L.s : DiamondGroupRing E q (N + 1) →+* L.T) (Ideal.Quotient.mk _) dg (d k) (τ k)) ∧
      Cong ((maximalIdealExtension₂ E _).map (Ideal.Quotient.mk _)) dg (d true) (d false) (τ true) (τ false) ∧
      (∀ k, ∀ f ∈ L.𝔪, ∃ r, IsMatrixNullHomotopic dg (d k) (τ k f ^ r)) ∧
      ∀ k (𝔟 : Ideal (DiamondGroupRing E q (N + 1))) (h𝔟 : maximalIdealExtension₂ E _ ^ (N + 1) ≤ 𝔟) j,
        Ann (A' := DiamondGroupRing E q (N + 1) ⧸ 𝔟) (Ideal.Quotient.factor h𝔟) dg (d k) (τ k) j =
          (L.C k).Ann L.𝔪 (𝔟.map (L.ι.comp L.s : DiamondGroupRing E q (N + 1) →+* L.T)) j := by
  have := isMaximal_aG_one (E := E) (q := q) (N := N + 1)
  obtain ⟨e₁, -⟩ := exists_ringEquiv_quotient_aG (E := E) (q := q) (N := N + 1) 1
  exact hM _ _ (L.ι.comp L.s : DiamondGroupRing E q (N + 1) →+* L.T) (maximalIdealExtension₂ E _ ^ (N + 1)) (maximalIdealExtension₂ E _)
    (aG E q _ 1) L.𝔪 L.C n dg (gr_noeth fd) this (gr_fin fd _) (Ideal.pow_le_self N.succ_ne_zero)
    (le_sup_of_le_right (pow_one _).ge) (exists_aG_pow_le_lamS_pow fd _) (map_aG_one_le_maximal L fd) L.pf (by rw [extended_maximalIdeal_map]; exact L.eqv)
    (by rw [map_aG_eq_span_sup, pow_one, Nat.card_congr e₁.toEquiv]; exact fun j => hc j ▸ L.rk j)

theorem model (hM : C.Min) (hG : C.Ghost) (fd : FiniteDimensional ℚ_[l] E) (L : Lw R R₀ J q h₀ δ (N + 1) W c)
    (hm : ∀ i, dg i ≤ m) (hc : ∀ j, c j = Nat.card (OE E ⧸ maximalIdeal (OE E) ^ 1) ^
      (Finset.univ.filter fun i => dg i = j).card) :
    ∃ (ω : DiamondGroupRing E q (N + 1) →ₐ[OE E] PowerSeriesModMaximalPow E (q + h₀) N) (d : Bool → SquareMatrix₉ n (PowerSeriesModMaximalPow E (q + h₀) N))
      (τ : Bool → L.T₀ → SquareMatrix₉ n (PowerSeriesModMaximalPow E (q + h₀) N)),
      (∀ i, ω (gn E q (N + 1) i - 1) = Ideal.Quotient.mk _ (X (Fin.castAdd h₀ i))) ∧
      (∀ k, Act (L.s : DiamondGroupRing E q (N + 1) →+* L.T₀) (ω : DiamondGroupRing E q (N + 1) →+* PowerSeriesModMaximalPow E (q + h₀) N) dg (d k) (τ k)) ∧
      Cong (maximalIdealExtension₂ E _) dg (d true) (d false) (τ true) (τ false) ∧
      (∀ k f, L.κ f ∈ maximalIdeal L.RN.R → ∃ r, IsMatrixNullHomotopic dg (d k) (τ k f ^ r)) ∧
      (∀ k (𝔠 : Ideal L.T₀), (∀ j, ∀ f ∈ 𝔠, L.ι f ∈ (L.C k).Ann L.𝔪 (maximalIdealExtension₂ E L.T ^ (N + 1)) j) →
        ∀ f ∈ 𝔠 ^ (m + 1), IsMatrixNullHomotopic dg (d k) (τ k f)) ∧
      ∀ r ≤ N, ∀ (hr : maximalIdeal _ ^ N ≤ aN E (q + h₀) r) j f,
        f ∈ Ann (Ideal.Quotient.factor hr) dg (d true) (τ true) j ↔ L.ι f ∈ L.Ann j r := by
  obtain ⟨ω, u, hω, hu, hg⟩ := omega_ex (h₀ := h₀) (q := q) (N := N) fd
  obtain ⟨d, τ, h1, h2, h3, h4⟩ := min_app hM fd L hc
  have h5 := fun k => act_comp (h1 k) (L.ι : L.T₀ →+* L.T) (σ' := (L.s : DiamondGroupRing E q (N + 1) →+* L.T₀)) (RingHom.id _)
    (s' := Ideal.Quotient.mk _) (fun _ => rfl) fun _ => rfl
  have hu' : u.comp (Ideal.Quotient.mk _) = (ω : DiamondGroupRing E q (N + 1) →+* PowerSeriesModMaximalPow E (q + h₀) N) := RingHom.ext hu
  refine ⟨ω, fun k => (d k).map u, fun k f => (τ k (L.ι f)).map u, fun i => ?_, fun k => ?_,
    ?_, fun k f hf => ?_, fun k 𝔠 h f hf => isMatrixNullHomotopic_map u (ghost hG (h5 k) hm
      (fun f hf j => ?_) hf), fun r hr hr' j f => ?_⟩
  · rw [map_sub, hω, map_one, ← map_one (Ideal.Quotient.mk _), ← map_sub, add_sub_cancel_left]
  · exact hu' ▸ act_map_ringHom (h5 k) u
  · exact cong_map u hg ⟨h2.1, fun f => h2.2 (L.ι f)⟩
  · refine (h3 k (L.ι f) (L.loc.ge hf)).imp fun r hr => ?_
    rw [← Matrix.map_pow]
    exact isMatrixNullHomotopic_map u hr
  · have := h4 k _ le_rfl j
    rw [Ideal.map_pow, extended_maximalIdeal_map] at this
    simpa [Ann] using this.ge (h j f hf)
  · have h𝔟 : maximalIdealExtension₂ E _ ^ (N + 1) ≤ aG E q (N + 1) r := le_sup_of_le_right (Ideal.pow_le_pow_right (by omega))
    obtain ⟨e₁, p₁⟩ := exists_ringEquiv_quotient_aG (E := E) (q := q) (N := N + 1) r
    obtain ⟨e₂, p₂⟩ := exists_ringEquiv_quotient_aN (E := E) (q + h₀) r
    have e := sq_gr ω (((e₂ : (PS E (q + h₀) ⧸ aN E (q + h₀) r) →+* (OE E ⧸ maximalIdeal (OE E) ^ r)).comp
      (Ideal.Quotient.factor hr')).comp ((u).comp (Ideal.Quotient.mk _)))
      (fun a s h => by
        simp only [RingHom.comp_apply, hu, h, Ideal.Quotient.factor_mk]; exact p₂ s)
      ((e₁ : (DiamondGroupRing E q (N + 1) ⧸ aG E q (N + 1) r) →+* (OE E ⧸ maximalIdeal (OE E) ^ r)).comp
        (Ideal.Quotient.mk _)) p₁ fun i => ⟨_, hω i, by simp⟩
    have e' : (e₂ : (PS E (q + h₀) ⧸ aN E (q + h₀) r) →+* (OE E ⧸ maximalIdeal (OE E) ^ r)).comp
        ((Ideal.Quotient.factor hr').comp u) =
        (e₁ : (DiamondGroupRing E q (N + 1) ⧸ aG E q (N + 1) r) →+* (OE E ⧸ maximalIdeal (OE E) ^ r)).comp
          (Ideal.Quotient.factor h𝔟) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun a => RingHom.congr_fun e a)
    have := h4 true _ h𝔟 j
    rw [map_aG_eq_span_sup] at this
    refine .trans ?_ (Set.ext_iff.1 this (L.ι f))
    have k : ∀ M : SquareMatrix₉ n (DiamondGroupRing E q (N + 1) ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q (N + 1)) ^ (N + 1)),
        (M.map u).map (Ideal.Quotient.factor hr') = M.map ((Ideal.Quotient.factor hr').comp u) :=
      fun _ => rfl
    change KillsCohomology₃ dg (((d true).map u).map (Ideal.Quotient.factor hr'))
      (((τ true (L.ι f)).map u).map (Ideal.Quotient.factor hr')) j ↔
      KillsCohomology₃ dg ((d true).map (Ideal.Quotient.factor h𝔟)) ((τ true (L.ι f)).map (Ideal.Quotient.factor h𝔟)) j
    rw [k, k]
    exact killsCohomology_map_iff_of_comm_square _ _ e₁ e₂ e' _ _ j

set_option maxHeartbeats 1000000 in
theorem level (hM : C.Min) (hG : C.Ghost) (fd : FiniteDimensional ℚ_[l] E) (L : Lw R R₀ J q h₀ δ (N + 1) W c)
    (hm : ∀ i, dg i ≤ m) (hc : ∀ j, c j = Nat.card (OE E ⧸ maximalIdeal (OE E) ^ 1) ^
      (Finset.univ.filter fun i => dg i = j).card) {G : ℕ} (w : Fin G → R.R)
    (hw : Ideal.span (Set.range w) = maximalIdeal R.R) :
    ∃ F : Fl (psC (mvPowerSeriesCompleteLocal fd (Fin (q + h₀))) G) R R₀ J (q + h₀) n (δ * (m + 1)) N
        (constPowerSeriesAlgHom (mvPowerSeriesCompleteLocal fd (Fin (q + h₀))) G) dg W,
      (∀ f, F.π f = L.a (constantCoeff (R := L.RN.R) (L.p f))) ∧
      (∀ v, F.π (F.θ (F.c v)) = L.a (L.κ (L.η v)) ∧
        IsMatrixNullHomotopic dg (F.d true) ((F.ρ (MvPolynomial.X v) - F.τ true (F.c v)) ^ (δ * (m + 1)))) ∧
      ∀ r ≤ N, ∀ (hr : maximalIdeal _ ^ N ≤ aN E (q + h₀) r) j f,
        f ∈ Ann (Ideal.Quotient.factor hr) dg (F.d true) F.ρ j ↔
          L.ι (MvPolynomial.aeval L.η f) ∈ L.Ann j r := by
  obtain ⟨ω, d, τ, m1, m2, m3, m4, m5, m6⟩ := model hM hG fd L hm hc
  have := fin_ps fd (q + h₀) N
  obtain ⟨D, _, _, φ, β, μ, r1, r2, r3, r4, r5⟩ := hom_ring m2 m3
  choose 𝔧 j1 j2 j3 using L.gal
  have h0 : ∀ o, φ (algebraMap (OE E) _ o) = β (algebraMap _ _ o) := fun o => by
    rw [← L.s.commutes, ← ω.commutes]; exact r1 _
  have nu : ∀ k t, IsMatrixNullHomotopic dg (d k) (τ k t) → φ t ∈ NullHomotopicIdeal₂ (r2 k) := fun k t h => isMatrixNullHomotopic_of_sub h (r4 k t)
  obtain ⟨θ, α, a1, a2, a3, a4, a5, a6⟩ := alg_ex fd w hw L.dn L.p L.ps (fun i => L.s (gn E q (N + 1) i - 1))
    (fun i => le_maximalIdeal (RingHom.ker_ne_top L.a) (L.ker.ge (Ideal.subset_span ⟨i, by simp⟩)))
    φ (β.comp (Ideal.Quotient.mk _)) h0 (fun i => (congrArg β (m1 i).symm).trans (r1 _).symm) (fun t ht => by
      choose r hr using fun k => m4 k t ht
      refine ⟨r true + r false, map_pow φ t _ ▸ r5 _ fun k => nu k _ ?_⟩
      have : t ^ r k ∈ NullHomotopicIdeal₂ (m2 k) := isMatrixNullHomotopic_of_sub (hr k) (act_pow (m2 k) t _)
      rw [pow_add]
      cases k; exacts [Ideal.mul_mem_left _ _ this, Ideal.mul_mem_right _ _ this]) 𝔧 j1
  have hI : ∀ k, ∀ x ∈ ((𝔧 k).comap L.κ).map φ, x ^ (δ * (m + 1)) ∈ NullHomotopicIdeal₂ (r2 k) := fun k x hx => by
    have := Ideal.pow_mem_pow hx (δ * (m + 1))
    rw [← Ideal.map_pow, pow_mul _ δ] at this
    exact (Ideal.map_le_iff_le_comap.2 fun t ht => Ideal.mem_comap.2 (nu k t (m5 k _ (j3 k) t ht)) :
      _ ≤ NullHomotopicIdeal₂ (r2 k)) this
  have hk : Ideal.span (Set.range fun i => L.κ (L.s (gn E q (N + 1) i - 1))) = RingHom.ker L.a := by simp [L.ker]
  let π : (psC L.RN h₀).R →ₐ[OE E] L.RN.R := ⟨constantCoeff, fun o => by
    change constantCoeff _ = _; rw [MvPowerSeries.algebraMap_apply]; exact constantCoeff_C _⟩
  choose cw hcw using fun v => (L.ps.comp a1) (constPowerSeriesAlgHom _ _ (L.κ (L.η v)))
  let η : MvPolynomial W (OE E) →+* D := φ.comp (MvPolynomial.aeval L.η : _ →ₐ[OE E] _)
  refine ⟨⟨θ, (L.a.comp π).comp L.p, d, fun k f => μ k (α f), fun f => μ true (η f), cw, a1,
    (L.as.comp fun y => ⟨C y, constantCoeff_C y⟩).comp L.ps, fun i => hk.le (a3 i),
    fun k => act_comp (r2 k) α (Ideal.Quotient.mk _) a2 fun _ => rfl, ⟨r3.1, fun f => r3.2 _⟩,
    fun k f hf => isMatrixNullHomotopic_pow_of_mem_ideal (r2 k) (hI k _ (a4 k f (j2 k (Ideal.mem_map_of_mem _ hf)))), fun f hf => ?_,
    act_comp (r2 true) η (algebraMap _ _) (fun o => by simp [η, h0]) fun _ => rfl, fun f g => ?_⟩,
    fun _ => rfl, fun v => ⟨congrArg (fun x => L.a (π x)) (hcw v) |>.trans (congrArg _ (constantCoeff_C _)), ?_⟩,
    fun r hr hr' j f => (kil_map_iff_of_nul_sub _ (r4 true _)).trans (m6 r hr hr' j _)⟩
  · let u := Ideal.Quotient.factor (le_sup_right : _ ≤ aN E (q + h₀) N)
    rw [Matrix.map_pow]
    refine isMatrixNullHomotopic_pow_of_mem_ideal (act_map_ringHom (r2 true) u) ?_
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (a5 f (hk.ge hf))
    have hz' : z ∈ NullHomotopicIdeal₂ (act_map_ringHom (r2 true) u) := Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have : u (Ideal.Quotient.mk _ (X i)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      change IsMatrixNullHomotopic dg ((d true).map u) ((μ true _).map u)
      simpa [this] using (act_map_ringHom (r2 true) u).sc (Ideal.Quotient.mk _ (X i))) hz
    rw [← e, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hz', add_zero,
      ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact isMatrixNullHomotopic_map u (hI true y hy)
  · exact isMatrixNullHomotopic_sub_trans (isMatrixNullHomotopic_sub_symm ((r2 true).mul _ _)) (mul_comm (η f) _ ▸ (r2 true).mul _ _)
  · have := hI true _ (neg_mem (a6 _ _ (hcw v)))
    rw [neg_sub] at this
    refine isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_pow_of_mem_ideal (r2 true) this) (isMatrixNullHomotopic_pow_sub_pow (isMatrixChainMap_sub ((r2 true).chn _) ((r2 true).chn _))
      ((r2 true).chn _) (isMatrixNullHomotopic_sub_symm ?_) _)
    simpa [η] using act_sub (r2 true) _ _
end DerivedPatching.At

open DerivedPatching.At in
theorem DerivedPatching.C.patching_towers_of_complexes (hM : DerivedPatching.C.Min) (hG : DerivedPatching.C.Ghost) (hD : DerivedPatching.C.DerivedPatchingTheorem) : DerivedPatching.C.TowerPatching₂ := by
  intro l _ E R R₀ J q h₀ δ e d₀ a m W c t 𝔞 L z₀ z fd h1 h2 h3 h4 h5 h6 h7 h8
  have := isMaximal_aG_one (E := E) (q := q) (N := 0)
  obtain ⟨e₁, -⟩ := exists_ringEquiv_quotient_aG (E := E) (q := q) (N := 0) 1
  have hc : ∀ j, ∃ k, c j = Nat.card (OE E ⧸ maximalIdeal (OE E) ^ 1) ^ k := fun j => by
    have h := (L 0).rk j
    have e := map_aG_eq_span_sup ((L 0).ι.comp (L 0).s) 1
    rw [pow_one] at e
    erw [← e] at h
    have := h.1
    rw [← h.2, ← Nat.card_congr e₁.toEquiv]
    exact card_pow _ _ _ _ j
  choose k hk using hc
  obtain ⟨n, dg, g1, g2⟩ := exists_degree_function_with_card m k
  obtain ⟨G, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (maximalIdeal R.R).fg_of_isNoetherianRing
  choose F f1 f2 f3 using fun N => level hM hG fd (L (N + 1)) g1 (fun j => by
    rcases le_or_gt j m with h | h
    · rw [g2 j h, hk]
    · rw [h4 j h, Finset.filter_false_of_mem fun i _ => ((g1 i).trans_lt h).ne]; rfl) w hw
  refine hD l E _ R R₀ J _ n _ e d₀ a _ dg W t 𝔞 F z₀ z fd h1 h2 h3 (fun v => ?_) (fun f j r => ?_) h7
    fun N f hf => (congrArg z (f1 N f)).trans (h8 _ f hf)
  · exact ((tendsto_add_atTop_nat 1).eventually (h5 v)).mono fun N h => ⟨(f2 N v).1.trans h, (f2 N v).2⟩
  · exact (((tendsto_add_atTop_nat 1).eventually (h6 f j r)).and (eventually_ge_atTop r)).mono
      fun N h hr => (f3 N r h.2 hr j f).trans h.1

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca2 DerivedPatching.GradedMatrixComplexes Filter
open Ideal.Quotient (mk factor)

namespace DerivedPatching.DerivedPatchingTowers
section
variable {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ} {dg : Fin n → ℕ} {I : ℕ → Ideal A}
  {d X X' : SquareMatrix₉ n A} {D Y Y' : ∀ N, SquareMatrix₉ n (A ⧸ I N)}
theorem ev_ge (r : ℕ) : ∀ᶠ N in hyperfilter ℕ, r ≤ N :=
  (eventually_ge_atTop r).filter_mono Nat.hyperfilter_le_atTop
def IsMatrixUltralimit₂ (X : SquareMatrix₉ n A) (Y : ∀ N, SquareMatrix₉ n (A ⧸ I N)) : Prop := ∀ r, ∀ᶠ N in hyperfilter ℕ,
  ∀ (J : Ideal A) (h : I N ≤ J), maximalIdeal A ^ r ≤ J → (mk J).mapMatrix X = (factor h).mapMatrix (Y N)
theorem ex_lim (ul : ∀ a : ℕ → A, ∃ L, ∀ r, ∀ᶠ N in hyperfilter ℕ, L - a N ∈ maximalIdeal A ^ r)
    (m : ∀ N, SquareMatrix₉ n (A ⧸ I N)) : ∃ L, IsMatrixUltralimit₂ L m := by
  choose a ha using fun N i j => Ideal.Quotient.mk_surjective (m N i j)
  choose L hL using fun i j => ul fun N => a N i j
  refine ⟨Matrix.of L, fun n => (eventually_all.2 fun i => eventually_all.2 fun j =>
    hL i j n).mono fun N hN J h1 h2 => Matrix.ext fun i j => ?_⟩
  exact (Ideal.Quotient.eq.2 (h2 (hN i j))).trans (congrArg (factor h1) (ha N i j))
theorem IsMatrixUltralimit₂.add (h : IsMatrixUltralimit₂ X Y) (h' : IsMatrixUltralimit₂ X' Y') : IsMatrixUltralimit₂ (X + X') fun N => Y N + Y' N := fun r =>
  ((h r).and (h' r)).mono fun N e J a b => by rw [map_add, map_add, e.1 J a b, e.2 J a b]
theorem IsMatrixUltralimit₂.sub (h : IsMatrixUltralimit₂ X Y) (h' : IsMatrixUltralimit₂ X' Y') : IsMatrixUltralimit₂ (X - X') fun N => Y N - Y' N := fun r =>
  ((h r).and (h' r)).mono fun N e J a b => by rw [map_sub, map_sub, e.1 J a b, e.2 J a b]
theorem IsMatrixUltralimit₂.mul (h : IsMatrixUltralimit₂ X Y) (h' : IsMatrixUltralimit₂ X' Y') : IsMatrixUltralimit₂ (X * X') fun N => Y N * Y' N := fun r =>
  ((h r).and (h' r)).mono fun N e J a b => by rw [map_mul, map_mul, e.1 J a b, e.2 J a b]
theorem IsMatrixUltralimit₂.pow (h : IsMatrixUltralimit₂ X Y) (k : ℕ) : IsMatrixUltralimit₂ (X ^ k) fun N => Y N ^ k := fun r =>
  (h r).mono fun N e J a b => by rw [map_pow, map_pow, e J a b]
theorem IsMatrixUltralimit₂.const (X : SquareMatrix₉ n A) : IsMatrixUltralimit₂ X fun N => X.map (mk (I N)) := fun _ =>
  .of_forall fun _ _ _ _ => rfl
variable [IsNoetherianRing A]
theorem IsMatrixUltralimit₂.mem (h : IsMatrixUltralimit₂ X Y) (𝔟 : Ideal A) {i j} (e : ∀ r, ∀ᶠ N in hyperfilter ℕ,
    ∃ a : I N ≤ 𝔟 ⊔ maximalIdeal A ^ r, factor a (Y N i j) = 0) : X i j ∈ 𝔟 := mem_of_sup fun r => by
  obtain ⟨N, h1, a, h2⟩ := ((h r).and (e r)).exists
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((congrFun (congrFun (h1 _ a le_sup_right) i) j).trans h2)
variable (ul : ∀ a : ℕ → A, ∃ L, ∀ r, ∀ᶠ N in hyperfilter ℕ, L - a N ∈ maximalIdeal A ^ r)
include ul
theorem isMatrixNullHomotopic_of_forall_sup_pow (𝔟 : Ideal A) (h : ∀ r, IsMatrixNullHomotopic dg (d.map (mk (𝔟 ⊔ maximalIdeal A ^ r)))
    (X.map (mk (𝔟 ⊔ maximalIdeal A ^ r)))) : IsMatrixNullHomotopic dg (d.map (mk 𝔟)) (X.map (mk 𝔟)) := by
  choose H h1 h2 using h
  obtain ⟨L, hL⟩ := ex_lim ul H
  have z : ∀ {Y : ∀ N, SquareMatrix₉ n (A ⧸ (𝔟 ⊔ maximalIdeal A ^ N))} {i j}, (∀ N, Y N i j = 0) → ∀ r,
      ∀ᶠ N in hyperfilter ℕ, ∃ a : _ ≤ 𝔟 ⊔ maximalIdeal A ^ r, factor a (Y N i j) = 0 :=
    fun e r => (ev_ge r).mono fun N h =>
      ⟨sup_le_sup_left (Ideal.pow_le_pow_right h) _, by rw [e, map_zero]⟩
  refine ⟨L.map (mk 𝔟), fun i j e => Ideal.Quotient.eq_zero_iff_mem.2
    (hL.mem 𝔟 (z fun N => h1 N i j e)), ?_⟩
  simp only [← RingHom.mapMatrix_apply, ← map_mul, ← map_add]
  exact Matrix.ext fun i j => Ideal.Quotient.eq.2 (((IsMatrixUltralimit₂.const X).sub (((IsMatrixUltralimit₂.const d).mul hL).add
    (hL.mul (.const d)))).mem 𝔟 (z fun N => by rw [← h2, sub_self]; rfl))
theorem isMatrixNullHomotopic_of_forall_quotient (h : ∀ r J, maximalIdeal A ^ r ≤ J → IsMatrixNullHomotopic dg (d.map (mk J)) (X.map (mk J))) :
    IsMatrixNullHomotopic dg d X :=
  isMatrixNullHomotopic_map (Ideal.Quotient.lift ⊥ (RingHom.id A) fun _ h => h)
    (isMatrixNullHomotopic_of_forall_sup_pow ul ⊥ fun r => h r _ le_sup_right)
variable {D Y : ∀ N, SquareMatrix₉ n (A ⧸ maximalIdeal A ^ N)}
omit ul in
theorem IsMatrixUltralimit₂.zero (h : IsMatrixUltralimit₂ X Y) {i j} (e : ∀ N, Y N i j = 0) : X i j = 0 :=
  h.mem ⊥ fun r => (ev_ge r).mono fun N h =>
    ⟨le_sup_of_le_right (Ideal.pow_le_pow_right h), by rw [e, map_zero]⟩
omit ul [IsNoetherianRing A] in
theorem isMatrixNullHomotopic_of_ultralimit (hd : IsMatrixUltralimit₂ d D) (hX : IsMatrixUltralimit₂ X Y) {r} {J} (hJ : maximalIdeal A ^ r ≤ J)
    (h : ∀ᶠ N in hyperfilter ℕ, ∀ a : _ ≤ J, IsMatrixNullHomotopic dg ((D N).map (factor a)) ((Y N).map (factor a))) :
    IsMatrixNullHomotopic dg (d.map (mk J)) (X.map (mk J)) := by
  obtain ⟨N, h1, h2, h3, h4⟩ := ((hd r).and ((hX r).and (h.and (ev_ge r)))).exists
  have a := (Ideal.pow_le_pow_right h4).trans hJ
  exact (show _ = d.map (mk J) from (h1 J a hJ).symm) ▸
    (show _ = X.map (mk J) from (h2 J a hJ).symm) ▸ h3 a
theorem nul_of_uLim_of_forall_nul (hd : IsMatrixUltralimit₂ d D) (hX : IsMatrixUltralimit₂ X Y) (h : ∀ N, IsMatrixNullHomotopic dg (D N) (Y N)) : IsMatrixNullHomotopic dg d X :=
  isMatrixNullHomotopic_of_forall_quotient ul fun _ _ hJ => isMatrixNullHomotopic_of_ultralimit hd hX hJ (.of_forall fun N _ => isMatrixNullHomotopic_map _ (h N))
theorem lim_act {B P : Type} [CommRing B] [CommRing P] {σ : B →+* P} (s : B →+* A) {τ : P → SquareMatrix₉ n A}
    {T : ∀ N, P → SquareMatrix₉ n (A ⧸ maximalIdeal A ^ N)} {s' : ∀ N, B →+* _} (hs : ∀ N b, s' N b = mk _ (s b))
    (hd : IsMatrixUltralimit₂ d D) (hτ : ∀ f, IsMatrixUltralimit₂ (τ f) fun N => T N f) (h : ∀ N, Act σ (s' N) dg (D N) (T N)) :
    Act σ s dg d τ where
  dif := ⟨fun i j e => hd.zero fun N => (h N).dif.1 i j e, Matrix.ext fun i j =>
    (hd.mul hd).zero fun N => by rw [(h N).dif.2]; rfl⟩
  chn f := ⟨fun i j e => (hτ f).zero fun N => ((h N).chn f).1 i j e, sub_eq_zero.1 (Matrix.ext fun i j =>
    (((hτ f).mul hd).sub (hd.mul (hτ f))).zero fun N => by rw [((h N).chn f).2, sub_self]; rfl)⟩
  add f g := nul_of_uLim_of_forall_nul ul hd ((hτ _).sub ((hτ f).add (hτ g))) fun N => (h N).add f g
  mul f g := nul_of_uLim_of_forall_nul ul hd ((hτ _).sub ((hτ f).mul (hτ g))) fun N => (h N).mul f g
  sc b := nul_of_uLim_of_forall_nul ul hd ((hτ _).sub (.const _)) fun N => by
    convert (h N).sc b using 2
    rw [hs]; ext i j; by_cases e : i = j <;> simp [e]
end

section
variable {A B P : Type} [CommRing A] [CommRing B] [CommRing P] {n : ℕ} {dg : Fin n → ℕ} {d X Y : SquareMatrix₉ n A}
  {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A}
theorem isMatrixNullHomotopic_pow_of_near [IsLocalRing P] [IsNoetherianRing P] {Q : Type} [CommRing Q] [Finite Q] (φ : A →+* Q)
    (h : Act σ s dg d τ) (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) {f g : P} (e : X - Y = τ f - τ g)
    (hf : f - g ∈ maximalIdeal P ^ Nat.card (SquareMatrix₉ n Q)) {k : ℕ} (hk : IsMatrixNullHomotopic dg (d.map φ) ((Y ^ k).map φ)) :
    IsMatrixNullHomotopic dg (d.map φ) ((X ^ k).map φ) := by
  have := act_cont (act_map_ringHom h φ) hf
  rw [Matrix.map_pow] at hk ⊢
  refine isMatrixNullHomotopic_pow_of_homotopic (isMatrixChainMap_map φ hX) (isMatrixChainMap_map φ hY) ?_ k hk
  simpa only [← RingHom.mapMatrix_apply, ← map_sub, e] using this
noncomputable def cohomologyActionAlgHom [Algebra A P] (h : Act σ s dg d τ) (hb : ∀ a, ∃ b, σ b = algebraMap A P a ∧ s b = a)
    (j : ℕ) : P →ₐ[A] Module.End A (GradedMatrixComplexes.Q dg d j) :=
  ⟨endo h j, fun a => LinearMap.ext fun x => by
    obtain ⟨b, h1, h2⟩ := hb a
    exact h1 ▸ h2 ▸ endo_sc h j b x⟩
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {P R : CompleteNoetherianLocalAlgebra E}
theorem lim_surj (fd : FiniteDimensional ℚ_[l] E) {f : ℕ → P.R →ₐ[OE E] R.R} {F : P.R →ₐ[OE E] R.R}
    (hf : ∀ N, Function.Surjective (f N))
    (h : ∀ b n, ∀ᶠ N in hyperfilter ℕ, F b - f N b ∈ maximalIdeal R.R ^ n) : Function.Surjective F := by
  intro y
  have := R.complete
  choose r hr using fun N => hf N y
  obtain ⟨L, hL⟩ := ulim fd P r
  refine ⟨L, haus_eq (I := maximalIdeal R.R) fun n => ?_⟩
  obtain ⟨N, h1, h2⟩ := ((hL n).and (h L n)).exists
  simpa [hr] using add_mem h2 (map_pow_max (f N) h1)
theorem eigensystem_occurs_in_quotient (fd : FiniteDimensional ℚ_[l] E) {n : ℕ} {dg : Fin n → ℕ} {d : SquareMatrix₉ n (OE E)} {W B B' : Type}
    [CommRing B] [CommRing B'] {σ : B →+* P.R} {s : B →+* OE E} {τ : P.R → SquareMatrix₉ n (OE E)}
    {σ' : B' →+* MvPolynomial W (OE E)} {s' : B' →+* OE E} {ρ : MvPolynomial W (OE E) → SquareMatrix₉ n (OE E)}
    (hτ : Act σ s dg d τ) (hρ : Act σ' s' dg d ρ) (hb : ∀ a, ∃ b, σ b = algebraMap _ _ a ∧ s b = a)
    (hb' : ∀ a, ∃ b, σ' b = algebraMap _ _ a ∧ s' b = a)
    (κ : P.R →ₐ[OE E] R.R) (hκ : Function.Surjective κ) {t : W → R.R} {c : W → P.R}
    (hc : ∀ w, κ (c w) = t w) (dn : th1.IsTopologicallyGeneratedBy R (Set.range t)) {δ : ℕ}
    (cm : ∀ f g, IsMatrixNullHomotopic dg d (ρ f * τ g - τ g * ρ f)) (h0 : ∀ f, κ f = 0 → IsMatrixNullHomotopic dg d (τ f ^ δ))
    (h1 : ∀ w, IsMatrixNullHomotopic dg d ((ρ (.X w) - τ (c w)) ^ δ))
    {Q : ℕ → Type} [∀ r, CommRing (Q r)] (φ : ∀ r, OE E →+* Q r) (hφ : ∀ r, Function.Surjective (φ r))
    (ha : ∀ r, RingHom.ker (φ r) ≤ maximalIdeal _ ^ r) {𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))}
    (h𝔞 : ∀ f j r, f ∈ 𝔞 j r ↔ KillsCohomology₃ dg (d.map (φ r)) ((ρ f).map (φ r)) j) (z : Pt R) :
    (∀ j, (∀ f, KillsCohomology₃ dg d (τ f) j → z (κ f) = 0) → EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j) ∧
    ∀ j, EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j → ∃ j, ∀ f, KillsCohomology₃ dg d (τ f) j → z (κ f) = 0 := by
  have := noethO fd
  have := valuationRing_integers₂ (E := E)
  have : IsPrincipalIdealRing (OE E) := inferInstance
  have ha' : ∀ r, ∃ a ∈ maximalIdeal _ ^ r, RingHom.ker (φ r) = Ideal.span {a} := fun r =>
    ⟨_, ha r (Submodule.IsPrincipal.generator_mem _), (Ideal.span_singleton_generator _).symm⟩
  have K : ∀ j, (∀ f, KillsCohomology₃ dg d (τ f) j → z (κ f) = 0) ↔
      ∀ f, KillsCohomology₃ dg d (ρ f) j → MvPolynomial.aeval (fun w => z (t w)) f = 0 := fun j => by
    simp only [← cohomologyMap_eq_zero_iff_killsCohomology (hτ.chn _), ← cohomologyMap_eq_zero_iff_killsCohomology (hρ.chn _)]
    refine ker_iff fd κ hκ hc dn (cohomologyActionAlgHom hτ hb j) (cohomologyActionAlgHom hρ hb' j) (fun f g => ?_)
      (fun f h => isNilpotent_qm_of_nul_pow (hτ.chn f) j δ (h0 f h)) (fun w => ?_) z
    · exact (cohomologyMap_mul₂ (hρ.chn f) (hτ.chn g) j).symm.trans ((qm_eq_of_nul_sub _ _ (cm f g) j).trans
        (cohomologyMap_mul₂ (hτ.chn g) (hρ.chn f) j))
    · exact (qm_chainMap_sub (hρ.chn _) (hτ.chn _) j).subst (isNilpotent_qm_of_nul_pow _ j δ (h1 w))
  simp only [K]
  refine ⟨fun j h f hf => h f (kil_of_forall_kil_map φ hφ ha' fun r => (h𝔞 f j r).1 (hf r)), fun j h => ?_⟩
  by_contra! e
  obtain ⟨f, f1, f2⟩ := e j
  obtain ⟨g, g1, g2⟩ := e (j + 1)
  refine mul_ne_zero f2 g2 ((map_mul _ f g).symm.trans (h _ fun r => (h𝔞 _ j r).2 ?_))
  obtain ⟨a, -, a2⟩ := ha' r
  refine killsCohomology_of_sub_nullHomotopic ?_ (torsion_kil_map_mul_universal_coefficients (hφ r) a2 hρ.dif (hρ.chn g) g1 f1)
  simpa only [← RingHom.mapMatrix_apply, map_sub] using isMatrixNullHomotopic_map (φ r) (hρ.mul f g)
end DerivedPatching.DerivedPatchingTowers
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca2 DerivedPatching.GradedMatrixComplexes Filter
open Ideal.Quotient (mk factor)

namespace DerivedPatching.DerivedPatchingTowers
section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ} {dg : Fin n → ℕ} {d X : SquareMatrix₉ n A}
theorem isMatrixNullHomotopic_map_of_factor {φ : A →+* B} (g : B →+* C) {q : A →+* C} (hq : ∀ x, g (φ x) = q x)
    (h : IsMatrixNullHomotopic dg (d.map φ) (X.map φ)) : IsMatrixNullHomotopic dg (d.map q) (X.map q) := by
  have e : ∀ Y : SquareMatrix₉ n A, (Y.map φ).map g = Y.map q := fun Y => Matrix.ext fun i j => hq _
  simpa only [e] using isMatrixNullHomotopic_map g h
end
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {P R R₀ : CompleteNoetherianLocalAlgebra E} {J : Bool → Ideal R.R} {h n δ : ℕ}
  [IsLocalRing (PS E h)] {σ : PS E h →ₐ[OE E] P.R} {dg : Fin n → ℕ} {W : Type}
structure Pat (L : ∀ N, Fl P R R₀ J h n δ N σ dg W) : Type where
  θ : P.R →ₐ[OE E] R.R
  π : R.R →ₐ[OE E] R₀.R
  d : Bool → SquareMatrix₉ n (PS E h)
  τ : Bool → P.R → SquareMatrix₉ n (PS E h)
  ρ : MvPolynomial W (OE E) → SquareMatrix₉ n (PS E h)
  c : W → P.R
  hθ : ∀ b r, ∀ᶠ N in hyperfilter ℕ, θ b - (L N).θ b ∈ maximalIdeal R.R ^ r
  hπ : ∀ b r, ∀ᶠ N in hyperfilter ℕ, π b - (L N).π b ∈ maximalIdeal R₀.R ^ r
  hd : ∀ k, IsMatrixUltralimit₂ (d k) fun N => (L N).d k
  hτ : ∀ k f, IsMatrixUltralimit₂ (τ k f) fun N => (L N).τ k f
  hρ : ∀ f, IsMatrixUltralimit₂ (ρ f) fun N => (L N).ρ f
  hc : ∀ w r, ∀ᶠ N in hyperfilter ℕ, c w - (L N).c w ∈ maximalIdeal P.R ^ r
variable (fd : FiniteDimensional ℚ_[l] E) {L : ∀ N, Fl P R R₀ J h n δ N σ dg W}
  (ul : ∀ a : ℕ → PS E h, ∃ L, ∀ r, ∀ᶠ N in hyperfilter ℕ, L - a N ∈ maximalIdeal (PS E h) ^ r)
  (fS : ∀ r, Finite (PS E h ⧸ maximalIdeal (PS E h) ^ r)) [IsNoetherianRing (PS E h)] (p : Pat L)
omit [IsNoetherianRing (PS E h)] in
include fd ul in
theorem nonempty_pat (L : ∀ N, Fl P R R₀ J h n δ N σ dg W) : Nonempty (Pat L) := by
  obtain ⟨θ, hθ⟩ := limAlg fd R fun N => (L N).θ
  obtain ⟨π, hπ⟩ := limAlg fd R₀ fun N => (L N).π
  choose d hd using fun k => ex_lim ul fun N => (L N).d k
  choose τ hτ using fun k f => ex_lim ul fun N => (L N).τ k f
  choose ρ hρ using fun f => ex_lim ul fun N => (L N).ρ f
  choose c hc using fun w => ulim fd P fun N => (L N).c w
  exact ⟨⟨θ, π, d, τ, ρ, c, hθ, hπ, hd, hτ, hρ, hc⟩⟩
omit [IsNoetherianRing (PS E h)] in
theorem Pat.near (x : P.R) (r : ℕ) : ∀ᶠ N in hyperfilter ℕ,
    p.π (p.θ x) - (L N).π ((L N).θ x) ∈ maximalIdeal R₀.R ^ r :=
  ((p.hπ (p.θ x) r).and (p.hθ x r)).mono fun N e => by
    simpa using add_mem e.1 (map_pow_max (L N).π e.2)
include ul in
theorem Pat.act (k) : Act (σ : PS E h →+* P.R) (RingHom.id _) dg (p.d k) (p.τ k) :=
  lim_act ul (RingHom.id (PS E h)) (s' := fun N => Ideal.Quotient.mk (maximalIdeal (PS E h) ^ N))
    (fun _ _ => rfl) (p.hd k) (p.hτ k) fun N => (L N).act k
include ul in
theorem Pat.patched_hecke_action : Act (algebraMap (OE E) (MvPolynomial W (OE E))) (algebraMap (OE E) (PS E h)) dg
    (p.d true) p.ρ :=
  lim_act ul _ (s' := fun _ => algebraMap _ _) (fun _ _ => rfl) (p.hd true) p.hρ fun N => (L N).actT
include ul in
theorem Pat.comm (f g) : IsMatrixNullHomotopic dg (p.d true) (p.ρ f * p.τ true g - p.τ true g * p.ρ f) :=
  nul_of_uLim_of_forall_nul ul (p.hd true) (((p.hρ f).mul (p.hτ true g)).sub ((p.hτ true g).mul (p.hρ f)))
    fun N => (L N).comm f g
omit [IsNoetherianRing (PS E h)] in
theorem lam_van {N} {Jd : Ideal (PS E h)} (a : maximalIdeal (PS E h) ^ N ≤ Jd) (hl : maximalIdealExtension₂ E _ ≤ Jd) :
    maximalIdealExtension₂ E (PowerSeriesModMaximalPow E h N) ≤ RingHom.ker (factor a) :=
  Ideal.span_le.2 fun _ ⟨o, ho, e⟩ => e ▸ Ideal.Quotient.eq_zero_iff_mem.2 (hl (Ideal.subset_span ⟨o, ho, rfl⟩))
include ul in
theorem Pat.cong : Cong (maximalIdealExtension₂ E _) dg (p.d true) (p.d false) (p.τ true) (p.τ false) := by
  refine ⟨Matrix.ext fun i j => Ideal.Quotient.eq.2 (((p.hd true).sub (p.hd false)).mem _ fun r =>
    (ev_ge r).mono fun N hN => ?_), fun f => ?_⟩
  · have a : maximalIdeal (PS E h) ^ N ≤ maximalIdealExtension₂ E _ ⊔ maximalIdeal _ ^ r :=
      le_sup_of_le_right (Ideal.pow_le_pow_right hN)
    exact ⟨a, lam_van a le_sup_left (Ideal.Quotient.eq.1 (congrFun (congrFun (L N).cong.1 i) j))⟩
  · refine isMatrixNullHomotopic_of_forall_sup_pow ul _ fun r => isMatrixNullHomotopic_of_ultralimit (p.hd true) ((p.hτ true f).sub (p.hτ false f)) le_sup_right
      (.of_forall fun N a => ?_)
    exact isMatrixNullHomotopic_map_of_factor (Ideal.Quotient.lift _ (factor a) (lam_van a le_sup_left))
      (fun x => Ideal.Quotient.lift_mk _ _ _) ((L N).cong.2 f)
include ul fS in
theorem Pat.nil (k f) (hf : p.θ f ∈ J k) :
    IsMatrixNullHomotopic dg (p.d k) (p.τ k f ^ δ) := isMatrixNullHomotopic_of_forall_quotient ul fun r Jd hJ => by
  have : Finite (PS E h ⧸ Jd) := have := fS r; .of_surjective _ (Ideal.Quotient.factor_surjective hJ)
  refine isMatrixNullHomotopic_of_ultralimit (p.hd k) ((p.hτ k f).pow δ) hJ ((p.hθ f (Nat.card (SquareMatrix₉ n (PS E h ⧸ Jd)))).mono fun N hN a => ?_)
  obtain ⟨m, m1, m2⟩ := lift_pow (L N).θ (L N).θs hN
  refine isMatrixNullHomotopic_pow_of_near (g := f + m) (factor a) ((L N).act k) ((L N).act k |>.chn f) ((L N).act k |>.chn _) rfl
    (by simpa using neg_mem m1) (isMatrixNullHomotopic_map _ ((L N).nil k _ ?_))
  simpa [m2] using hf
include ul fS in
theorem Pat.patched_sub_pow_isMatrixNullHomotopic (w) (hw : ∀ᶠ N in hyperfilter ℕ,
    IsMatrixNullHomotopic dg ((L N).d true) (((L N).ρ (.X w) - (L N).τ true ((L N).c w)) ^ δ)) :
    IsMatrixNullHomotopic dg (p.d true) ((p.ρ (.X w) - p.τ true (p.c w)) ^ δ) := isMatrixNullHomotopic_of_forall_quotient ul fun r Jd hJ => by
  have : Finite (PS E h ⧸ Jd) := have := fS r; .of_surjective _ (Ideal.Quotient.factor_surjective hJ)
  refine isMatrixNullHomotopic_of_ultralimit (p.hd true) (((p.hρ _).sub (p.hτ true _)).pow δ) hJ
    ((hw.and (p.hc w (Nat.card (SquareMatrix₉ n (PS E h ⧸ Jd))))).mono fun N hN a => ?_)
  have A := (L N).act true
  have T := (L N).actT
  exact isMatrixNullHomotopic_pow_of_near (f := (L N).c w) (g := p.c w) (Y := (L N).ρ (.X w) - (L N).τ true ((L N).c w)) (factor a) A
    (isMatrixChainMap_sub (T.chn _) (A.chn _)) (isMatrixChainMap_sub (T.chn _) (A.chn _)) (by abel)
    (by simpa using neg_mem hN.2) (isMatrixNullHomotopic_map _ hN.1) |> fun e => by simpa using e
end DerivedPatching.DerivedPatchingTowers
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 DerivedPatching.GradedMatrixComplexes Filter
open Ideal.Quotient (mk factor)

namespace DerivedPatching.DerivedPatchingTowers
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {P R R₀ : CompleteNoetherianLocalAlgebra E} {J : Bool → Ideal R.R} {h n δ : ℕ}
  [IsLocalRing (PS E h)] {σ : PS E h →ₐ[OE E] P.R} {dg : Fin n → ℕ} {W : Type}
  {L : ∀ N, Fl P R R₀ J h n δ N σ dg W}
omit [IsLocalRing (PS E h)] in
theorem cc_alg (o : OE E) : cc E h (algebraMap _ _ o) = o := by
  simp [cc, MvPowerSeries.algebraMap_apply]
omit [IsLocalRing (PS E h)] in
theorem cc_span : Ideal.span (Set.range MvPowerSeries.X) ≤ RingHom.ker (cc E h) :=
  Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp [cc])
theorem mk_augmentation_ideal_eq_algebraMap (r : ℕ) (s : PS E h) : mk (aN E h r) s = algebraMap (OE E) _ (cc E h s) :=
  Ideal.Quotient.eq.2 (Ideal.mem_sup_left (show _ ∈ Ultrapatching.VariablesIdeal₅ (Fin h) (OE E) by
    rw [← Ultrapatching.ker_constantCoeff]
    exact RingHom.mem_ker.2 (by simp [cc, MvPowerSeries.algebraMap_apply])))
theorem ker_algebraMap_quotient_le_maximalIdeal_pow (r : ℕ) : RingHom.ker (algebraMap (OE E) (PS E h ⧸ aN E h r)) ≤ maximalIdeal (OE E) ^ r := by
  have e : aN E h r ≤ (maximalIdeal (OE E) ^ r).comap (cc E h) :=
    sup_le (cc_span.trans (Ideal.comap_mono bot_le)) ((Ideal.pow_right_mono
      (fun _ hx => mem_max.1 hx : maximalIdeal (PS E h) ≤ (maximalIdeal (OE E)).comap (cc E h)) r).trans
      (Ideal.le_comap_pow _ r))
  exact fun o ho => cc_alg (h := h) o ▸ e (Ideal.Quotient.eq_zero_iff_mem.1 ho)
variable (ul : ∀ a : ℕ → PS E h, ∃ L, ∀ r, ∀ᶠ N in hyperfilter ℕ, L - a N ∈ maximalIdeal (PS E h) ^ r)
  (fS : ∀ r, Finite (PS E h ⧸ maximalIdeal (PS E h) ^ r)) [IsNoetherianRing (PS E h)] (p : Pat L)
include ul fS in
theorem Pat.nil₀ (hs : ∀ N, Function.Surjective ((L N).π.comp (L N).θ)) (f) (hf : p.π (p.θ f) = 0) :
    IsMatrixNullHomotopic dg ((p.d true).map (cc E h)) ((p.τ true f ^ δ).map (cc E h)) := by
  refine isMatrixNullHomotopic_map_of_factor (Ideal.Quotient.lift _ (cc E h) fun _ e => cc_span e)
    (fun x => Ideal.Quotient.lift_mk _ _ _) (isMatrixNullHomotopic_of_forall_sup_pow ul _ fun r => ?_)
  change IsMatrixNullHomotopic dg ((_ : SquareMatrix₉ n _).map (Ideal.Quotient.mk (aN E h r))) ((_ : SquareMatrix₉ n _).map (Ideal.Quotient.mk (aN E h r)))
  have hJ : maximalIdeal (PS E h) ^ r ≤ aN E h r := le_sup_right
  have : Finite (PS E h ⧸ aN E h r) := have := fS r; .of_surjective _ (Ideal.Quotient.factor_surjective hJ)
  refine isMatrixNullHomotopic_of_ultralimit (p.hd true) ((p.hτ true f).pow δ) hJ
    (((p.near f (Nat.card (SquareMatrix₉ n (PS E h ⧸ aN E h r))))).mono fun N hN a => ?_)
  obtain ⟨m, m1, m2⟩ := lift_pow ((L N).π.comp (L N).θ) (hs N) hN
  have A := (L N).act true
  have b : aN E h N ≤ aN E h r := sup_le le_sup_left a
  refine isMatrixNullHomotopic_pow_of_near (g := f + m) (factor a) A (A.chn f) (A.chn _) rfl (by simpa using neg_mem m1)
    (isMatrixNullHomotopic_map_of_factor (factor b) (fun x => Ideal.Quotient.factor_comp_apply _ _ _) ((L N).nil₀ _ ?_))
  simpa [hf] using congrArg ((L N).π ((L N).θ f) + ·) m2
end DerivedPatching.DerivedPatchingTowers

open DerivedPatching DerivedPatching.DerivedPatchingTowers in
theorem DerivedPatching.C.dPM (hCG : C.CalegariGeraghtySupport) (hCy : C.Cyc) (hN : C.ComplexNakayama) : C.DerivedPatchingTheorem := by
  intro l _ E P R R₀ J h n δ e d₀ a _ σ dg W t 𝔞 L z₀ z fd hh hI dn hL h𝔞 hA hz
  have : IsNoetherianRing (PS E h) := (mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  have ul : ∀ a : ℕ → PS E h, ∃ L, ∀ r, ∀ᶠ N in hyperfilter ℕ, L - a N ∈ maximalIdeal (PS E h) ^ r :=
    fun a => ulim fd (mvPowerSeriesCompleteLocal fd (Fin h)) a
  have fS : ∀ r, Finite (PS E h ⧸ maximalIdeal (PS E h) ^ r) := fin_pow fd (mvPowerSeriesCompleteLocal fd (Fin h))
  obtain ⟨p⟩ := nonempty_pat fd ul L
  have hU {q : ℕ → Prop} (e : ∀ᶠ N in atTop, q N) : ∀ᶠ N in hyperfilter ℕ, q N :=
    e.filter_mono Nat.hyperfilter_le_atTop
  have θs := lim_surj fd (fun N => (L N).θs) p.hθ
  have πs := lim_surj fd (fun N => (L N).πs) p.hπ
  let κ := p.π.comp p.θ
  have hκ : Function.Surjective κ := πs.comp θs
  have R₀c := R₀.complete
  have act := p.act ul
  have aug : ∀ i, κ (σ (MvPowerSeries.X i)) = 0 := fun i => haus_eq (I := maximalIdeal R₀.R) fun r => by
    obtain ⟨N, h1⟩ := (p.near (σ (MvPowerSeries.X i)) r).exists
    simpa [(L N).aug i, κ] using h1
  have hc : ∀ w, κ (p.c w) = t w := fun w => haus_eq (I := maximalIdeal R₀.R) fun r => by
    obtain ⟨N, h1, h2, h3⟩ := ((hU (hL w)).and ((p.near (p.c w) r).and (p.hc w r))).exists
    simpa [κ, h1.1] using add_mem h2 (map_pow_max ((L N).π.comp (L N).θ) h3)
  have hcm : ∀ f g, IsMatrixNullHomotopic dg ((p.d true).map (cc E h)) ((p.ρ f).map (cc E h) * (p.τ true g).map (cc E h) -
      (p.τ true g).map (cc E h) * (p.ρ f).map (cc E h)) := fun f g => by
    simpa only [← RingHom.mapMatrix_apply, map_sub, map_mul] using isMatrixNullHomotopic_map (cc E h) (p.comm ul f g)
  have h0 : ∀ f, κ f = 0 → IsMatrixNullHomotopic dg ((p.d true).map (cc E h)) ((p.τ true f).map (cc E h) ^ δ) := fun f hf => by
    simpa only [← RingHom.mapMatrix_apply, map_pow] using
      p.nil₀ ul fS (fun N => (L N).πs.comp (L N).θs) f hf
  have h1 : ∀ w, IsMatrixNullHomotopic dg ((p.d true).map (cc E h))
      (((p.ρ (.X w)).map (cc E h) - (p.τ true (p.c w)).map (cc E h)) ^ δ) := fun w => by
    simpa only [← RingHom.mapMatrix_apply, map_pow, map_sub] using isMatrixNullHomotopic_map (cc E h)
      (p.patched_sub_pow_isMatrixNullHomotopic ul fS w ((hU (hL w)).mono fun _ e => e.2))
  have hφ : ∀ r, Function.Surjective (algebraMap (OE E) (PS E h ⧸ aN E h r)) := fun r x => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_, (mk_augmentation_ideal_eq_algebraMap r s).symm⟩
  have ha : ∀ f j r, f ∈ 𝔞 j r ↔ KillsCohomology₃ dg (((p.d true).map (cc E h)).map (algebraMap (OE E) (PS E h ⧸ aN E h r)))
      (((p.ρ f).map (cc E h)).map (algebraMap (OE E) (PS E h ⧸ aN E h r))) j := fun f j r => by
    obtain ⟨N, a1, a2, a3, a4⟩ := ((hU (h𝔞 f j r)).and ((p.hd true r).and ((p.hρ f r).and (ev_ge r)))).exists
    have hr : maximalIdeal (PS E h) ^ N ≤ aN E h r := (Ideal.pow_le_pow_right a4).trans le_sup_right
    have e : ∀ Y : SquareMatrix₉ n (PS E h), (Y.map (cc E h)).map (algebraMap (OE E) (PS E h ⧸ aN E h r)) =
        Y.map (Ideal.Quotient.mk (aN E h r)) := fun Y => Matrix.ext fun i j => (mk_augmentation_ideal_eq_algebraMap r _).symm
    rw [e, e, show (p.d true).map _ = _ from a2 _ hr le_sup_right,
      show (p.ρ f).map _ = _ from a3 _ hr le_sup_right]
    exact (a1 hr).symm
  have o := fun z' : Pt R₀ => eigensystem_occurs_in_quotient fd (act_map_ringHom (act true) (cc E h)) (act_map_ringHom (p.patched_hecke_action ul) (cc E h))
    (fun o => ⟨algebraMap _ _ o, σ.commutes o, cc_alg o⟩) (fun o => ⟨o, rfl, cc_alg (h := h) o⟩) κ hκ hc dn
    (δ := δ) hcm h0 h1 (Q := fun r => PS E h ⧸ aN E h r) (fun r => algebraMap (OE E) (PS E h ⧸ aN E h r))
    hφ ker_algebraMap_quotient_le_maximalIdeal_pow (𝔞 := 𝔞) ha z'
  have hIP := iharaAvoidance_comap p.θ θs hI
  have zV : ∀ b ∈ J true, z (p.π b) = 0 := fun b hb => by
    refine (mem_of_sup fun r => ?_ : p.π b ∈ RingHom.ker z)
    obtain ⟨N, h1⟩ := (p.hπ b r).exists
    simpa using add_mem (Ideal.mem_sup_right (S := RingHom.ker z) h1)
      (Ideal.mem_sup_left (show (L N).π b ∈ RingHom.ker z from hz N hb))
  have ann : ∀ {k f j}, f ∈ Ann (RingHom.id _) dg (p.d k) (p.τ k) j ↔ KillsCohomology₃ dg (p.d k) (p.τ k f) j := by
    intro k f j; simp [Ann]
  obtain ⟨j₁, hj₁⟩ := hA.1
  obtain ⟨j₂, hj₂⟩ := (o z₀).2 j₁ hj₁
  obtain ⟨x, j₀, x1, x2, x3, x4⟩ := hCG l E P h n e d₀ a σ dg (p.d true) (p.τ true) (z₀.comp κ) fd (act true) hh
    (fun 𝔭 j hp hs => by
      have h2 : (J true).comap p.θ ≤ 𝔭 := fun f hf => hp.mem_of_pow_mem δ (hs (ann.2
        (killsCohomology_of_sub_nullHomotopic (act_pow (act true) f δ) (killsCohomology_of_isMatrixNullHomotopic (p.nil ul fS true f hf) j))))
      refine (quotientKrullDim_antitone h2).trans ((kd_le_kd_sup_lam_add_one fd).trans ?_)
      have := hIP.dim true
      push_cast
      gcongr)
    (fun i => by simp only [AlgHom.comp_apply]; rw [show κ _ = 0 from aug i, map_zero]) ⟨j₂, fun f hf => hj₂ f hf⟩ (fun j hj => hA.2 j ((o z₀).1 j fun f hf => hj hf))
  obtain ⟨j, hj⟩ := hCy l E P h n e δ σ dg p.d p.τ (fun k => (J k).comap p.θ) x j₀ fd act (p.cong ul)
    (fun k f hf => p.nil ul fS k f hf) hIP x1 x3 x4 (z.comp κ) fun f hf => zV _ hf
  have h2 := hN l E P h n σ dg (p.d true) (p.τ true) (z.comp κ) j fd (act true) (fun i => by
    simp only [AlgHom.comp_apply]; rw [show κ _ = 0 from aug i, map_zero]) hj
  exact ⟨j, (o z).1 j fun f hf => h2 hf⟩

end
section

open scoped Matrix

namespace DerivedPatching.GradedMatrixComplexes
section
variable {A : Type} [CommRing A] {n : ℕ} {dg : Fin n → ℕ} {d G Y : SquareMatrix₉ n A}

theorem chainMap_d_mul_add_mul_d (hd : Dif dg d) {W : SquareMatrix₉ n A} (hW : RaisesDegreeBy dg (-1) W) : IsMatrixChainMap dg d (d * W + W * d) := by
  refine ⟨gr_add (by simpa using gr_mul hd.1 hW) (by simpa using gr_mul hW hd.1), ?_⟩
  simp only [add_mul, mul_add, mul_assoc, hd.2, ← mul_assoc d d, mul_zero, zero_mul, add_zero, zero_add]

theorem van_step (hd : Dif dg d) (hG : IsMatrixChainMap dg d G) (hK : ∀ j, KillsCohomology₃ dg d G j) (hY : IsMatrixChainMap dg d Y) {k : ℕ}
    (hv : ∀ i j, k + 1 ≤ dg j → Y i j = 0) :
    ∃ Y', IsMatrixChainMap dg d Y' ∧ (∀ i j, k ≤ dg j → Y' i j = 0) ∧ IsMatrixNullHomotopic dg d (G * Y - Y') := by
  have hz : ∀ j, dg j = k → d *ᵥ (fun m => Y m j) = 0 := by
    intro j hj
    ext i
    change (d * Y) i j = 0
    rw [← hY.2, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : (dg m : ℤ) = dg j + 1
    · rw [hv i m (by omega), zero_mul]
    · rw [hd.1 m j hm, mul_zero]
  have hc : ∀ j, ∃ u, dg j = k → G *ᵥ (fun m => Y m j) = d *ᵥ u := fun j => by
    by_cases hj : dg j = k
    · obtain ⟨u, hu⟩ := hK k _ (fun i hi => hY.1 i j (by omega)) (hz j hj)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose u hu using hc
  let W : SquareMatrix₉ n A := Matrix.of fun i j => if dg j = k then pr dg ((k : ℤ) - 1) (u j) i else 0
  have hWa : ∀ i j, dg j ≠ k → W i j = 0 := fun i j hj => if_neg hj
  have hW : RaisesDegreeBy dg (-1) W := fun i j hij => by
    by_cases hj : dg j = k
    · change (if dg j = k then _ else _) = _
      rw [if_pos hj]
      exact degreeProj_apply_of_ne _ (by omega)
    · exact hWa i j hj
  refine ⟨G * Y - (d * W + W * d), isMatrixChainMap_sub (isMatrixChainMap_mul hG hY) (chainMap_d_mul_add_mul_d hd hW), fun i j hj => ?_,
    ⟨W, hW, by abel⟩⟩
  have h3 : (W * d) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : (dg m : ℤ) = dg j + 1
    · rw [hWa i m (by omega), zero_mul]
    · rw [hd.1 m j hm, mul_zero]
  rw [Matrix.sub_apply, Matrix.add_apply, h3, add_zero]
  by_cases hj' : dg j = k
  · have e : (fun m => W m j) = pr dg ((k : ℤ) - 1) (u j) := by
      ext m
      change (if dg j = k then _ else _) = _
      rw [if_pos hj']
    have e2 : (d * W) i j = (d *ᵥ fun m => W m j) i := rfl
    have e3 : (G * Y) i j = (G *ᵥ fun m => Y m j) i := rfl
    have hs : ∀ a, dg a ≠ k → (G *ᵥ fun m => Y m j) a = 0 := fun a ha =>
      gr_mul hG.1 hY.1 a j (by omega)
    rw [e2, e, mulVec_degreeProj_of_raisesDegreeBy hd.1, ← hu j hj', e3, sub_add_cancel, degreeProj_eq_self hs, sub_self]
  · have h1 : (G * Y) i j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ => by rw [hv m j (by omega), mul_zero]
    have h2 : (d * W) i j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ => by rw [hWa m j hj', mul_zero]
    rw [h1, h2, sub_zero]

theorem ghost_list {m : ℕ} (hd : Dif dg d) (hm : ∀ i, dg i ≤ m) : ∀ (l : List (SquareMatrix₉ n A)) (k : ℕ),
    l.length + k = m + 1 → (∀ X ∈ l, IsMatrixChainMap dg d X ∧ ∀ j, KillsCohomology₃ dg d X j) →
    ∃ Y, IsMatrixChainMap dg d Y ∧ (∀ i j, k ≤ dg j → Y i j = 0) ∧ IsMatrixNullHomotopic dg d (l.prod - Y) := by
  intro l
  induction l with
  | nil =>
    intro k hk _
    refine ⟨1, isMatrixChainMap_one, fun i j hj => ?_, by simpa using isMatrixNullHomotopic_zero⟩
    have := hm j
    simp at hk
    omega
  | cons a l ih =>
    intro k hk hl
    obtain ⟨Y, hY, hv, hn⟩ := ih (k + 1) (by simp at hk; omega) fun X hX => hl X (by simp [hX])
    have ha := hl a (by simp)
    obtain ⟨Y', h1, h2, h3⟩ := van_step hd ha.1 ha.2 hY hv
    refine ⟨Y', h1, h2, ?_⟩
    have := isMatrixNullHomotopic_add (isMatrixNullHomotopic_mul_left ha.1 hn) h3
    rw [List.prod_cons]
    convert this using 1
    noncomm_ring

end

theorem ghost : DerivedPatching.C.Ghost := by
  intro A _ n m dg d X hd hm hX
  obtain ⟨Y, _, hv, hn⟩ := ghost_list hd hm (List.ofFn X) 0 (by simp) (by
    intro Z hZ
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hZ
    exact hX i)
  have : Y = 0 := by ext i j; exact hv i j (Nat.zero_le _)
  simpa [this] using hn

end DerivedPatching.GradedMatrixComplexes
end
section

open scoped Matrix

namespace DerivedPatching.GradedMatrixComplexes
section
open Polynomial in
theorem mem_prime_of_smul_le_smul_of_support_via_nakayama {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {𝔭 : Ideal R}
    [𝔭.IsPrime] {x f : R} (hx : x ∈ 𝔭) (hann : ∀ g, (∀ m : M, g • m = 0) → g ∈ 𝔭)
    (hf : ∀ m : M, ∃ m' : M, f • m = x • m') : f ∈ 𝔭 := by
  obtain ⟨p, hp, -, hc, h0⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
    R (algebraMap R (Module.End R M) f) (Ideal.span {x}) (by
      rintro _ ⟨m, rfl⟩
      obtain ⟨m', hm⟩ := hf m
      rw [Module.algebraMap_end_apply, hm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial)
  rw [aeval_algebraMap_apply] at h0
  have hg : aeval f p ∈ 𝔭 := hann _ fun m => by
    simpa using congrArg (· m) h0
  have hI : Ideal.span {x} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).2 hx
  rw [coe_aeval_eq_eval, eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, hp.leadingCoeff,
    one_mul] at hg
  refine Ideal.IsPrime.mem_of_pow_mem ‹_› p.natDegree ((Ideal.add_mem_iff_right _ ?_).1 hg)
  refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hI ?_)
  exact Ideal.pow_le_self (by have := Finset.mem_range.1 hi; omega) (hc i)

variable {A A' B P : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing P] {n : ℕ}
  {dg : Fin n → ℕ} {d Y : SquareMatrix₉ n A} {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A} {φ : A →+* A'} {j : ℕ}

theorem killsCohomology_mem_prime_nakayama_step [IsNoetherianRing A] (h : Act σ s dg d τ) (hs : Function.Surjective s) {b : B}
    (L : IsQuotientByNonZeroDivisor φ (s b)) {𝔭 : Ideal P} [𝔭.IsPrime] (hb : σ b ∈ 𝔭) (hK : ∀ f, KillsCohomology₃ dg d (τ f) j → f ∈ 𝔭)
    (f : P) (hf : KillsCohomology₃ dg (d.map φ) ((τ f).map φ) j) : f ∈ 𝔭 := by
  have := finite_H h hs j
  refine mem_prime_of_smul_le_smul_of_support_via_nakayama (M := H h j) hb (fun g hg => hK g ?_) fun m => ?_
  · have : g ∈ Module.annihilator P (H h j) := Module.mem_annihilator.2 hg
    have e := ann_H h j
    exact (e ▸ (show g ∈ (Module.annihilator P (H h j) : Set P) from this) : g ∈ {f | KillsCohomology₃ dg d (τ f) j})
  · have h1 : mapH h φ j (f • m) = 0 := by
      obtain ⟨z, rfl⟩ := cl_surj h m
      rw [map_smul, cohomologyBaseChangeMap_class, smul_cl, cl_eq_zero]
      exact hf _ (zf φ z).2.1 (zf φ z).2.2
    obtain ⟨m', hm⟩ := (exact_smul_mapH h L j (f • m)).1 h1
    exact ⟨m', hm.symm⟩

theorem kil_of_kil_map_of_bijective (hφ : Function.Bijective φ) (hk : KillsCohomology₃ dg (d.map φ) (Y.map φ) j) : KillsCohomology₃ dg d Y j := by
  intro v h1 h2
  obtain ⟨u', hu'⟩ := hk (φ ∘ v) (fun i hi => by simp [h1 i hi]) (by rw [← map_mv, h2]; ext; simp)
  obtain ⟨u, rfl⟩ := hφ.2.comp_left u'
  rw [← map_mv, ← map_mv] at hu'
  exact ⟨u, hφ.1.comp_left hu'⟩

open MvPowerSeries

def em (k : ℕ) : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩

noncomputable def kl (R : Type) [CommRing R] (k : ℕ) :
    MvPowerSeries (Fin (k + 1)) R →+* MvPowerSeries (Fin k) R := (killCompl (R := R) (em k) :)

theorem les_killCompl (R : Type) [CommRing R] {U W : Type} (e : U ↪ W) (t : W) (ht : t ∉ Set.range e)
    (hall : ∀ i, i ≠ t → i ∈ Set.range e) :
    IsQuotientByNonZeroDivisor ((killCompl (R := R) e :) : MvPowerSeries W R →+* MvPowerSeries U R) (X t) where
  surj p := ⟨rename e p, killCompl_rename_app p⟩
  ker x := by
    constructor
    · intro hx
      refine X_dvd_iff.2 fun m hm => ?_
      have hS : (↑(Finsupp.support m) : Set W) ⊆ Set.range e := fun i hi =>
        hall i (by rintro rfl; exact (Finsupp.mem_support_iff.1 hi) hm)
      rw [← Finsupp.embDomain_comapDomain hS, ← coeff_killCompl]
      exact congrArg (coeff _) hx
    · rintro ⟨y, rfl⟩
      have : killCompl (R := R) e (X t) = 0 := killCompl_X_eq_zero ht
      simp [this]
  reg x hx := by
    ext m
    have := coeff_add_monomial_mul (Finsupp.single t 1) m x (1 : R)
    rw [one_mul] at this
    rw [← this]
    change coeff _ (X t * x) = _
    rw [hx]
    simp

theorem les_kl_X_last (R : Type) [CommRing R] (k : ℕ) : IsQuotientByNonZeroDivisor (kl R k) (X (Fin.last k)) :=
  les_killCompl R (em k) _ (by rintro ⟨c, hc⟩; exact (Fin.castSucc_lt_last c).ne hc)
    fun i hi => by obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.2 hi; exact ⟨c, hc⟩

theorem kl_cc (R : Type) [CommRing R] (k : ℕ) (a : MvPowerSeries (Fin (k + 1)) R) :
    constantCoeff (kl R k a) = constantCoeff a := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  exact (coeff_killCompl (R := R) (e := em k) a 0).trans (by simp)

theorem killsCohomology_mem_prime_nakayama_induction {R : Type} [CommRing R] [IsNoetherianRing R] {𝔭 : Ideal P} [𝔭.IsPrime] (k : ℕ) :
    ∀ (s : B →+* MvPowerSeries (Fin k) R) (d : SquareMatrix₉ n (MvPowerSeries (Fin k) R))
      (τ : P → SquareMatrix₉ n (MvPowerSeries (Fin k) R)), Function.Surjective s →
      (∀ c, ∃ b, s b = X c ∧ σ b ∈ 𝔭) → Act σ s dg d τ → (∀ f, KillsCohomology₃ dg d (τ f) j → f ∈ 𝔭) →
      ∀ f, KillsCohomology₃ dg (d.map (constantCoeff (R := R))) ((τ f).map (constantCoeff (R := R))) j → f ∈ 𝔭 := by
  induction k with
  | zero =>
    intro s d τ _ _ _ hK f hf
    refine hK f (kil_of_kil_map_of_bijective (φ := constantCoeff (R := R)) ⟨fun a b e => ?_, fun r => ⟨C r, by simp⟩⟩ hf)
    ext m
    rw [Subsingleton.elim m 0, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, e]
  | succ k ih =>
    intro s d τ hs hX h hK f hf
    obtain ⟨b, hb, hbp⟩ := hX (Fin.last k)
    have L : IsQuotientByNonZeroDivisor (kl R k) (s b) := hb ▸ les_kl_X_last R k
    have hm : ∀ M : SquareMatrix₉ n (MvPowerSeries (Fin (k + 1)) R), M.map (constantCoeff (R := R)) =
        (M.map (kl R k)).map (constantCoeff (R := R)) := fun M => by ext i c; simp [kl_cc]
    refine ih ((kl R k).comp s) (d.map (kl R k)) (fun f => (τ f).map (kl R k))
      ((les_kl_X_last R k).surj.comp hs) (fun c => ?_) (act_map_ringHom h _)
      (fun g hg => killsCohomology_mem_prime_nakayama_step h hs L hbp hK g hg) f (by rw [← hm, ← hm]; exact hf)
    obtain ⟨b', hb', hp⟩ := hX (em k c)
    exact ⟨b', by rw [RingHom.comp_apply, hb']; exact killCompl_X c, hp⟩

end
end DerivedPatching.GradedMatrixComplexes
end
section

open MvPowerSeries RingTheory.Sequence
open scoped Pointwise

namespace DerivedPatching.GradedMatrixComplexes

theorem seq_step {S T : Type} [CommRing S] [CommRing T] {ψ : S →+* T} {r : S} (L : IsQuotientByNonZeroDivisor ψ r) (rs : List S)
    (hT : IsWeaklyRegular T (rs.map ψ)) : IsWeaklyRegular S (r :: rs) := by
  let _ := ψ.toAlgebra
  have hk : r • (⊤ : Submodule S S) = LinearMap.ker (Algebra.linearMap S T) := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    change _ ↔ ψ x = 0
    rw [L.ker]
    exact ⟨fun ⟨y, _, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, trivial, e.symm⟩⟩
  let e : QuotSMulTop r S ≃ₗ[S] T := (Submodule.quotEquivOfEq _ _ hk).trans
    ((Algebra.linearMap S T).quotKerEquivOfSurjective L.surj)
  refine (isWeaklyRegular_cons_iff S r rs).2 ⟨fun a b hab => ?_, (e.isWeaklyRegular_congr rs).2 ?_⟩
  · exact sub_eq_zero.1 (L.reg _ (by rw [mul_sub]; exact sub_eq_zero.2 hab))
  · exact (isWeaklyRegular_map_algebraMap_iff T T rs).1 hT

def ef (k : ℕ) : Fin k ↪ Fin (k + 1) := ⟨Fin.succ, Fin.succ_injective k⟩

noncomputable def kf (R : Type) [CommRing R] (k : ℕ) :
    MvPowerSeries (Fin (k + 1)) R →+* MvPowerSeries (Fin k) R := (killCompl (R := R) (ef k) :)

theorem les_kf_X_zero (R : Type) [CommRing R] (k : ℕ) : IsQuotientByNonZeroDivisor (kf R k) (X 0) :=
  les_killCompl R (ef k) _ (by rintro ⟨c, hc⟩; exact Fin.succ_ne_zero c hc)
    fun i hi => ⟨i.pred hi, Fin.succ_pred i hi⟩

theorem mvPowerSeries_X_isWeaklyRegular (R : Type) [CommRing R] (k : ℕ) :
    IsWeaklyRegular (MvPowerSeries (Fin k) R) (List.ofFn (X : Fin k → MvPowerSeries (Fin k) R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ]
    refine seq_step (les_kf_X_zero R k) _ ?_
    have e : (⇑(kf R k) ∘ fun i : Fin k => (X i.succ : MvPowerSeries (Fin (k + 1)) R)) = X :=
      funext fun c => killCompl_X (e := ef k) c
    rw [List.map_ofFn, e]
    exact ih

theorem span_X_eq_ker_constantCoeff₂ (R : Type) [CommRing R] (k : ℕ) :
    Ideal.ofList (List.ofFn (X : Fin k → MvPowerSeries (Fin k) R)) =
      RingHom.ker (constantCoeff (R := R) (σ := Fin k)) := by
  induction k with
  | zero =>
    refine le_antisymm (by simp) fun a ha => ?_
    have : a = 0 := by
      ext m
      rw [Subsingleton.elim m 0, coeff_zero_eq_constantCoeff_apply]
      simpa using ha
    simp [this]
  | succ k ih =>
    refine le_antisymm (Ideal.span_le.2 ?_) fun a ha => ?_
    · rintro _ hx
      obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      simp
    · have hcc : ∀ b, constantCoeff (kf R k b) = constantCoeff b := fun b => by
        rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
        exact (coeff_killCompl (R := R) (e := ef k) b 0).trans (by simp)
      let ρ : MvPowerSeries (Fin k) R →+* MvPowerSeries (Fin (k + 1)) R := (rename (R := R) (ef k) :)
      have h1 : kf R k a ∈ Ideal.ofList (List.ofFn (X : Fin k → MvPowerSeries (Fin k) R)) := by
        rw [ih]; exact (RingHom.mem_ker).2 ((hcc a).trans ha)
      have h2 : ρ (kf R k a) ∈ Ideal.ofList (List.ofFn (X : Fin (k + 1) → MvPowerSeries (Fin (k + 1) ) R)) := by
        have := Ideal.mem_map_of_mem ρ h1
        rw [Ideal.map_ofList, List.map_ofFn] at this
        rw [List.ofFn_succ, Ideal.ofList_cons]
        refine Ideal.mem_sup_right ?_
        have e : (⇑ρ ∘ X : Fin k → _) = fun i : Fin k => (X i.succ : MvPowerSeries (Fin (k + 1)) R) :=
          funext fun c => rename_X (ef k) c
        rwa [e] at this
      have h3 : kf R k (a - ρ (kf R k a)) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (killCompl_rename_app (e := ef k) (kf R k a)).symm
      obtain ⟨y, hy⟩ := ((les_kf_X_zero R k).ker _).1 h3
      have h4 : a = ρ (kf R k a) + X 0 * y := by rw [← hy]; ring
      rw [h4]
      refine add_mem h2 (Ideal.mul_mem_right _ _ (Ideal.subset_span ?_))
      exact (List.mem_ofFn' _ _).2 ⟨0, rfl⟩

theorem cc_surj (R : Type) [CommRing R] (k : ℕ) :
    Function.Surjective (constantCoeff (R := R) (σ := Fin k)) := fun r => ⟨C r, by simp⟩

end DerivedPatching.GradedMatrixComplexes
end
section

open DerivedPatching

theorem DerivedPatching.C.ghostM : DerivedPatching.C.Ghost := DerivedPatching.GradedMatrixComplexes.ghost

theorem DerivedPatching.C.nakayama_complexes : DerivedPatching.C.ComplexNakayama := by
  intro l _ E P h n σ dg d τ y j fd hA hX hAnn f hf
  have := LocalLiftingRing.noethO fd
  have hp : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  refine DerivedPatching.GradedMatrixComplexes.killsCohomology_mem_prime_nakayama_induction (R := LocalLiftingRing.OE E) (𝔭 := RingHom.ker y) h (RingHom.id _) d τ Function.surjective_id
    (fun c => ⟨MvPowerSeries.X c, rfl, hX c⟩) hA (fun g hg => hAnn ?_) f hf
  simpa [Ann] using hg

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.ca1 DerivedPatching.GradedMatrixComplexes Function

namespace DerivedPatching.ModuleLengths
theorem inj_zero {A A' B P : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing P] {n : ℕ} {dg : Fin n → ℕ}
    {d : SquareMatrix₉ n A} {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A} {φ : A →+* A'} (h : Act σ s dg d τ) {b : B}
    (L : IsQuotientByNonZeroDivisor φ (s b)) : Injective (LinearMap.lsmul P (H h 0) (σ b)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨z, rfl⟩ := cl_surj h y
  rw [LinearMap.lsmul_apply, sc_cl, cl_eq_zero] at hy
  obtain ⟨u, hu⟩ := hy
  have h1 := mulVec_degreeProj_of_raisesDegreeBy h.dif.1 (k := -1) u
  have h2 : pr dg (-1) u = 0 := funext fun i => degreeProj_apply_of_ne u (by omega)
  have h3 := degreeProj_eq_self (j := 0) (s b • z).2.1
  rw [h2, Matrix.mulVec_zero, ← hu] at h1
  exact (cl_eq_zero h z).2 ⟨0, by rw [Matrix.mulVec_zero]; exact reg_v L (h3.symm.trans h1.symm)⟩

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {P : CompleteNoetherianLocalAlgebra E} {I x : Ideal P.R} {e : ℕ}

theorem krullDim_le_succ_of_sup_le (fd : FiniteDimensional ℚ_[l] E) (hI : quotientKrullDim P (I ⊔ lam P) ≤ e) (h : I ≤ x) :
    quotientKrullDim P x ≤ (e + 1 : ℕ) :=
  (quotientKrullDim_antitone h).trans ((kd_le_kd_sup_lam_add_one fd).trans (by push_cast; gcongr))

theorem l_not (hI : quotientKrullDim P (I ⊔ lam P) ≤ e) (hx : x.IsPrime) (h : I ≤ x) (h1 : (e + 1 : ℕ) ≤ quotientKrullDim P x) :
    (l : P.R) ∉ x := fun hl => by
  have := h1.trans ((quotientKrullDim_antitone (sup_le h (lam_le_of hx hl))).trans hI)
  norm_cast at this; omega

theorem big {r q : Ideal P.R} (hr : r.IsPrime) (h : r ≤ q) (hq : (e : ℕ) ≤ quotientKrullDim P q) :
    (e + 1 : ℕ) ≤ quotientKrullDim P r ∨ r = q :=
  or_iff_not_imp_right.2 fun t => le_trans (by push_cast; gcongr) (kd_add_one_le_of_prime_lt hr (lt_of_le_of_ne h t))

theorem ex_pt (fd : FiniteDimensional ℚ_[l] E) (hI : quotientKrullDim P (I ⊔ lam P) ≤ e) (hx : x.IsPrime) (h : I ≤ x)
    (h1 : (e + 1 : ℕ) ≤ quotientKrullDim P x) : ∃ y ∈ V P x, ∀ D : Ideal P.R, D.IsPrime → I ≤ D → y ∈ V P D →
      (e + 1 : ℕ) ≤ quotientKrullDim P D → D = x := by
  classical
  let S := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).toFinset.erase x
  have h2 : ¬ S.inf id ≤ van P (V P x) := fun t => by
    obtain ⟨p, hp, t⟩ := (hx.inf_le').1 (t.trans (van_le fd hx (l_not hI hx h h1) le_rfl))
    simp only [S, Finset.mem_erase, Set.Finite.mem_toFinset] at hp
    exact hp.1 (eq_of_le_of_quotientKrullDim hp.2.1.1 t (krullDim_le_succ_of_sup_le fd hI hp.2.1.2) h1)
  simp only [van, le_iInf_iff, not_forall] at h2
  obtain ⟨y, hy, h2⟩ := h2
  refine ⟨y, hy, fun D hD hID hyD hk => by_contra fun t => h2 (le_trans (Finset.inf_le (b := D) ?_) hyD)⟩
  obtain ⟨p, hp, hpD⟩ := Ideal.exists_minimalPrimes_le hID
  obtain rfl := eq_of_le_of_quotientKrullDim hp.1.1 hpD (krullDim_le_succ_of_sup_le fd hI hp.1.2) hk
  simpa [S, t] using hp
end DerivedPatching.ModuleLengths

open DerivedPatching.ModuleLengths in
theorem DerivedPatching.C.cycM : DerivedPatching.C.Cyc := by
  intro l _ E P h n e δ σ dg d τ I x j₀ fd act cong nil iha hx hk hj y hy
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  have L : IsQuotientByNonZeroDivisor (Ideal.Quotient.mk (maximalIdealExtension₂ E (PS E h))) (RingHom.id _ (algebraMap _ _ ϖ)) := by
    refine les_of_surjective_of_ker_eq_span Ideal.Quotient.mk_surjective ?_ (mem_nonZeroDivisors_of_ne_zero fun t => h0 ?_)
    · rw [Ideal.mk_ker]
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (by rintro _ rfl; exact ⟨ϖ, h1, rfl⟩))
      rintro _ ⟨o, ho, rfl⟩
      exact Ideal.mem_span_singleton.2 (map_dvd (algebraMap (OE E) (PS E h)) (h2 o ho))
    · simpa [MvPowerSeries.algebraMap_apply] using congrArg MvPowerSeries.constantCoeff t
  have fin k j := finite_H (act k) surjective_id j
  have sup k j (r : PrimeSpectrum P.R) : r ∈ Module.support P.R (H (act k) j) ↔
      Ann (RingHom.id _) dg (d k) (τ k) j ⊆ r.1 := by
    rw [Module.mem_support_iff_of_finite, ← ann_id (act k)]; rfl
  have sI k j (r : Ideal P.R) (hr : r.IsPrime) (t : Ann (RingHom.id _) dg (d k) (τ k) j ⊆ r) : I k ≤ r :=
    fun f hf => hr.mem_of_pow_mem δ (t (by
      simpa [Ann] using killsCohomology_of_isMatrixNullHomotopic (isMatrixNullHomotopic_of_sub (nil k f hf) (act_pow (act k) f δ)) j))
  let N := Finset.univ.sup dg + 1
  have hN k : Subsingleton (H (act k) N) :=
    sub_H _ fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have ha : (σ : PS E h →+* P.R) (algebraMap _ _ ϖ) = algebraMap _ _ ϖ := σ.commutes ϖ
  have cmp k (p q : PrimeSpectrum P.R) (hl : (l : P.R) ∉ p.1) (hq : p.1 ⊔ lam P ≤ q.1) (hkq : (e : ℕ) ≤ quotientKrullDim P q.1)
      (hu : ∀ r : Ideal P.R, r.IsPrime → I k ≤ r → r ≤ q.1 → (e + 1 : ℕ) ≤ quotientKrullDim P r → r = p.1) :=
    chi_iff (x := p) (q := q) (le_sup_left.trans hq) (fun t => hl (by
        obtain ⟨c, hc⟩ := h2 l norm_natCast_coefficientRing_lt_one
        rw [← map_natCast (algebraMap (OE E) P.R), hc, map_mul, ← ha]; exact p.1.mul_mem_right _ t))
      (ha ▸ hq (Ideal.mem_sup_right (mem_lam' h1))) (mapH (act k) _) (conn (act k) L) (exact_smul_mapH _ L) (exact_mapH_conn _ L)
      (exact_conn_smul _ L) (inj_zero _ L) N fun j r hr t => (big r.2 t hkq).imp
        (fun s => PrimeSpectrum.ext (hu _ r.2 (sI k j _ r.2 ((sup k j r).1 hr)) t s)) PrimeSpectrum.ext
  obtain ⟨x', hx', hl', hu', hia⟩ := iha.ex
  have main z (hz : z ∈ V P (I true)) : ∃ D : PrimeSpectrum P.R, I true ≤ D.1 ∧ z ∈ V P D.1 ∧
      (e + 1 : ℕ) ≤ quotientKrullDim P D.1 ∧ (chi D (H (act true)) N = 0 ↔ chi ⟨x', hx'⟩ (H (act false)) N = 0) := by
    obtain ⟨D, hD, hI, hz, -, hkD, hq⟩ := hia z hz
    obtain ⟨q, q1, q2, q3⟩ := ex_prime (le_kd_sup_lam_of_succ_le fd hD hkD)
    obtain ⟨q4, q5⟩ := hq q q1 q2 q3
    refine ⟨⟨D, hD⟩, hI, hz, hkD, ?_⟩
    rw [← cmp true ⟨D, hD⟩ ⟨q, q1⟩ (l_not (iha.dim _) hD hI hkD) q2 q3 q5,
      ← cmp false ⟨x', hx'⟩ ⟨q, q1⟩ hl' (sup_le q4 (le_sup_right.trans q2)) q3 fun r a b _ => hu' r a b]
    simp only [chi, fun j => len_eqv (p := ⟨q, q1⟩) (congIso (act true) (act false) cong j)]
  have hIx := sI true j₀ x hx ((hj _).2 rfl)
  obtain ⟨y', hy', hu⟩ := ex_pt fd (iha.dim true) hx hIx hk
  obtain ⟨⟨D', hD'⟩, a1, a2, a3, a4⟩ := main y' (hIx.trans hy')
  obtain rfl := hu D' hD' a1 a2 a3
  obtain ⟨D, -, b2, -, b4⟩ := main y hy
  by_contra! hn
  have c1 : chi D (H (act true)) N = 0 := Finset.sum_eq_zero fun j _ => by
    rw [len_zero.2 fun t => hn j (((sup true j D).1 t).trans b2)]; simp
  have c2 := a4.2 (b4.1 c1)
  have c3 := (sup true j₀ ⟨D', hD'⟩).2 ((hj _).2 rfl)
  have c4 : j₀ < N := by_contra fun t => by
    have := sub_H (act true) (j := j₀) fun i =>
      (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))).trans_le (not_lt.1 t)
    simp [Module.support_eq_empty] at c3
  rw [chi, Finset.sum_eq_single_of_mem j₀ (Finset.mem_range.2 c4) fun j _ t => by
    rw [len_zero.2 fun s => t ((hj j).1 ((sup true j _).1 s))]; simp] at c2
  have c5 : len ⟨D', hD'⟩ (H (act true) j₀) ≠ ⊤ := len_fin (fin _ _) fun r hr t => PrimeSpectrum.ext
    (eq_of_le_of_quotientKrullDim r.2 t (krullDim_le_succ_of_sup_le fd (iha.dim true) (sI true j₀ _ r.2 ((sup true j₀ r).1 hr))) hk)
  simp [c5, len_zero, c3] at c2

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation MvPowerSeries

namespace DerivedPatching.RegularSequencesModulo
open GradedMatrixComplexes

theorem kil_map_of_ringEquiv {B B' : Type} [CommRing B] [CommRing B'] (e : B ≃+* B') {n : ℕ} {dg : Fin n → ℕ}
    {D X : SquareMatrix₉ n B} {j : ℕ} (k : KillsCohomology₃ dg D X j) :
    KillsCohomology₃ dg (D.map (e : B →+* B')) (X.map (e : B →+* B')) j := fun v h1 h2 => by
  have ev : (e : B →+* B') ∘ (e.symm ∘ v) = v := funext fun i => e.apply_symm_apply _
  obtain ⟨u, hu⟩ := k (e.symm ∘ v) (fun i hi => by simp [h1 i hi]) (by
    have := map_mv (e.symm : B' →+* B) (D.map (e : B →+* B')) v
    rw [h2, Matrix.map_map] at this
    refine Eq.trans ?_ (rfl : (fun _ => (0 : B)) = 0)
    simpa [Function.comp_def] using this.symm)
  refine ⟨e ∘ u, ?_⟩
  have a1 := map_mv (e : B →+* B') X (e.symm ∘ v)
  have a2 := map_mv (e : B →+* B') D u
  rw [hu, a2] at a1
  rw [ev] at a1
  exact a1.symm

variable {S P B : Type} [CommRing S] [CommRing P] [CommRing B] {n : ℕ} {dg : Fin n → ℕ} {d : SquareMatrix₉ n S}
  {σ : S →+* P} {τ : P → SquareMatrix₉ n S} (h : Act σ (RingHom.id S) dg d τ)

theorem annihilator_ker_eq (φ : S →+* B) (hφ : Function.Surjective φ) (j : ℕ) :
    (AnJ h (RingHom.ker φ) j : Set P) = Ann φ dg d τ j := by
  rw [AnJ, ann_H]
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have c : ∀ X : SquareMatrix₉ n S, (X.map (Ideal.Quotient.mk (RingHom.ker φ))).map (e : _ →+* B) = X.map φ :=
    fun X => by ext; rfl
  have c' : ∀ X : SquareMatrix₉ n S, (X.map φ).map (e.symm : B →+* _) = X.map (Ideal.Quotient.mk (RingHom.ker φ)) :=
    fun X => by rw [← c, Matrix.map_map]; ext; simp
  ext f
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := kil_map_of_ringEquiv e k
    simp only [c] at this
    exact this
  · have := kil_map_of_ringEquiv e.symm k
    simp only [c'] at this
    exact this

theorem annihilator_bot_eq (j : ℕ) : (AnJ h ⊥ j : Set P) = Ann (RingHom.id _) dg d τ j := by
  rw [← annihilator_ker_eq h _ Function.surjective_id, (RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id]

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ker_cc {h' : ℕ} {A : CompleteNoetherianLocalAlgebra E} (σ : PS E h' →ₐ[OE E] A.R) (y : Pt A) (hX : ∀ i, y (σ (X i)) = 0) :
    (RingHom.ker y).comap (σ : PS E h' →+* A.R) = RingHom.ker (cc E h') := by
  have k : ∀ s : Finset (Fin h'), VariablesIdeal₄ (OE E) s ≤ (RingHom.ker y).comap (σ : PS E h' →+* A.R) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [variablesIdeal_empty]; exact bot_le
    | insert a s _ ih =>
      rw [XJ_insert]
      exact sup_le ih ((Ideal.span_singleton_le_iff_mem _).2 (hX a))
  have e : ∀ f, y (σ f) = algebraMap (OE E) (Ql l) (cc E h' f) := fun f => by
    have m : f - algebraMap (OE E) _ (cc E h' f) ∈ RingHom.ker (cc E h') := by
      simp [RingHom.mem_ker, cc, MvPowerSeries.algebraMap_apply]
    have := k _ (by rw [variablesIdeal_univ]; exact m)
    rw [Ideal.mem_comap, RingHom.mem_ker] at this
    simpa [sub_eq_zero] using this
  ext f
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  change y (σ f) = 0 ↔ _
  rw [e]
  exact ⟨fun h0 => Subtype.ext h0, fun h0 => by rw [h0, map_zero]⟩
end DerivedPatching.RegularSequencesModulo

open DerivedPatching.RegularSequencesModulo in
theorem DerivedPatching.C.cgM : DerivedPatching.C.CalegariGeraghtySupport := by
  intro l _ E P h n e d₀ a σ dg d τ y fd act hed hk hX hex hbd
  have := noethO fd
  have : IsNoetherianRing (PS E h) := inferInstance
  have hp : (RingHom.ker y).IsPrime := RingHom.ker_isPrime _
  have hl : (l : P.R) ∉ RingHom.ker y := by
    rw [RingHom.mem_ker, map_natCast]
    exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨e', -, -, -, h1, -⟩ := PolarisedDeformation.C.norm l E P _ fd hp hl
  have hq := ker_cc σ y hX
  have hk' : ∀ x j, x.IsPrime → AnJ act ⊥ j ≤ x → quotientKrullDim P x ≤ (e + 1 : ℕ) := fun x j hx hj =>
    hk x j hx (by rw [← annihilator_bot_eq act]; exact hj)
  have hA : ∀ j, AnJ act ((RingHom.ker y).comap (σ : PS E h →+* P.R)) j ≤ RingHom.ker y →
      a ≤ j ∧ j ≤ a + d₀ := fun j hj => hbd j (by
    rw [← annihilator_ker_eq act (cc E h) (fun o => ⟨MvPowerSeries.C o, by simp [cc]⟩) j, ← hq]; exact hj)
  have Q : HasRegularSequenceModulo ((RingHom.ker y).comap (σ : PS E h →+* P.R)) h ⊥ ∧ ∃ i, AnJ act ⊥ i ≤ RingHom.ker y := by
    have := variables_regular_descending_induction (O := OE E) (ι := Fin h) (Q := fun k J =>
      HasRegularSequenceModulo ((RingHom.ker y).comap (σ : PS E h →+* P.R)) k J ∧ ∃ i, AnJ act J i ≤ RingHom.ker y)
      ⟨trivial, by
        obtain ⟨j, hj⟩ := hex
        refine ⟨j, ?_⟩
        rw [← annihilator_ker_eq act (cc E h) (fun o => ⟨MvPowerSeries.C o, by simp [cc]⟩) j] at hj
        exact hj⟩
      fun k J a r ⟨d1, i, hi⟩ => ⟨⟨MvPowerSeries.X a, hX a, r, d1⟩, exists_cohomologyAnnihilator_le_of_sup act r hp hi⟩
    simpa using this
  have U : ∀ j, AnJ act ⊥ j ≤ RingHom.ker y → j = a + d₀ ∧ ∃ x : Ideal P.R, x.IsPrime ∧
      x ≤ RingHom.ker y ∧ (∃ i, AnJ act ⊥ i ≤ x) ∧ (e + 1 : ℕ) ≤ quotientKrullDim P x := fun j hj => by
    obtain ⟨x, x1, x2, ⟨i, x3⟩, x4⟩ := main act hp (quotientKrullDim P) a (fun p q hp l => PolarisedDeformation.ca1.kd_add_one_le_of_prime_lt hp l)
      (by rw [show quotientKrullDim P (RingHom.ker y) = (e' + 1 : ℕ) from h1]; exact_mod_cast (by omega : 1 ≤ e' + 1))
      (fun j hj => (hA j hj).1) h ⊥ j Q.1 hj
    have u := (hA j (cohomologyAnnihilator_comap_le act hp ⊥ hj)).2
    have v : h + a - j + 1 ≤ e + 1 := by exact_mod_cast x4.trans (hk' x i x1 x3)
    have w : j = a + d₀ := by omega
    exact ⟨w, x, x1, x2, ⟨i, x3⟩, le_trans (by exact_mod_cast (by omega : e + 1 ≤ h + a - j + 1)) x4⟩
  obtain ⟨b, hb⟩ := Q.2
  obtain ⟨-, x, x1, x2, ⟨i, x3⟩, x4⟩ := U b hb
  refine ⟨x, i, x1, x2, x4, fun j => ⟨fun hj => ?_, ?_⟩⟩
  · rw [← annihilator_bot_eq act] at hj
    exact (U j (le_trans hj x2)).1.trans (U i (x3.trans x2)).1.symm
  · rintro rfl
    rw [← annihilator_bot_eq act]
    exact x3

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.ca1

namespace DerivedPatching.IharaVanishingRadical
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem vanishing_ideal_torsion_free {A : CompleteNoetherianLocalAlgebra E} (Z : Set (Pt A)) : QuotientEllTorsionFree A (van A Z) := fun r h => mem_van.2 fun y hy => by
  have h1 := mem_van.1 h y hy
  rw [map_mul, map_natCast] at h1
  exact (mul_eq_zero.1 h1).resolve_left l_ne
theorem V_van {A : CompleteNoetherianLocalAlgebra E} {I : Ideal A.R} : V A (van A (V A I)) = V A I :=
  Set.ext fun _ => ⟨fun h => (le_van subset_rfl).trans h, fun h _ hr => mem_van.1 hr _ h⟩

variable {ι : Type} [Fintype ι] {Rv : ι → CompleteNoetherianLocalAlgebra E} {g : ℕ} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ v, (Rv v).R →ₐ[OE E] R.R} {x : Fin g → R.R} {e : ι → ℕ}

theorem zero_locus_local_ideals_vanishing {I : ∀ v, Ideal (Rv v).R} :
    V R (loI f fun v => van _ (V _ (I v))) = V R (loI f I) :=
  Set.ext fun z => by rw [mem_V, mem_V]; simp only [V_van]
theorem V_eq {I : ∀ v, Ideal (Rv v).R} : V R (loI f I) = {z | ∀ v, z.comp (f v) ∈ V _ (I v)} :=
  Set.ext fun _ => mem_V
theorem irr_V (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) {I : ∀ v, Ideal (Rv v).R}
    (h : ∀ v, IsGeometricallyIrreducibleSet _ (V _ (I v))) : IsGeometricallyIrreducibleSet R (V R (loI f I)) := by
  rw [V_eq]; exact (PolarisedDeformation.C.copIrr l E ι Rv g R f x _ fd c h).1
theorem no_l (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) {I : ∀ v, Ideal (Rv v).R}
    (hI : ∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v) {Q : Ideal R.R} (hQ : Q.IsPrime) (h : loI f I ≤ Q)
    (h1 : (g + ∑ v, e v + 1 : ℕ) ≤ quotientKrullDim R Q) : (l : R.R) ∉ Q := fun hl => by
  have h2 := h1.trans ((quotientKrullDim_antitone (sup_le h (lam_le_of hQ hl))).trans
    (PolarisedDeformation.C.copDim l E ι Rv g R f x I e fd c hI).1)
  have h3 : g + ∑ v, e v + 1 ≤ g + ∑ v, e v := by exact_mod_cast h2
  omega
theorem krullDim_comap_ge_of_sum_le (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) {I : ∀ v, Ideal (Rv v).R}
    (hI : ∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v) {Q : Ideal R.R} (hQ : Q.IsPrime) (h : loI f I ≤ Q)
    (h1 : (g + ∑ v, e v + 1 : ℕ) ≤ quotientKrullDim R Q) (v) : (e v + 1 : ℕ) ≤ quotientKrullDim _ (Q.comap (f v)) := by
  have h0 : (l : (Rv v).R) ∉ Q.comap (f v) := by simpa using no_l fd c hI hQ h h1
  exact le_trans (by
    rw [Nat.cast_succ]; gcongr
    exact count (h := g + ∑ v, e v) fd c le_rfl hQ (le_kd_sup_lam_of_succ_le fd hQ h1) (fun v =>
      (quotientKrullDim_antitone (sup_le_sup_right (loI_le_iff_le_comap.1 h v) _)).trans (hI v)) v) (kd_sup_lam_add_one_le (hQ.comap (f v)) h0)
theorem van_rad (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) {X : ∀ v, Ideal (Rv v).R}
    (hX : ∀ v, QuotientEllTorsionFree _ (X v)) : van R (V R (loI f X)) ≤ (loI f X).radical := by
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun P hP => van_le fd hP.isPrime (fun hl => ?_) fun z hz => hP.le.trans hz
  obtain ⟨r, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hl
  exact a (PolarisedDeformation.C.copFlat l E ι Rv g R f x X fd c hX r b)
end DerivedPatching.IharaVanishingRadical

open DerivedPatching.IharaVanishingRadical in
theorem DerivedPatching.C.ihara_completed_tensor : DerivedPatching.C.IharaCompletedTensor := by
  intro l _ E ι _ Rv g R f x I e fd c h1 h2 _ h4
  refine ⟨fun k => (PolarisedDeformation.C.copDim l E ι Rv g R f x _ e fd c (h1 k)).1, ?_⟩
  have a1 := irr_V fd c h2
  have a2 := van_prime a1
  obtain ⟨z, hz⟩ := a1.1
  have hle : loI f (I false) ≤ van R (V R (loI f (I false))) := le_van subset_rfl
  have a3 : z ∈ V R (van R (V R (loI f (I false)))) := fun r hr => mem_van.1 hr z hz
  refine ⟨_, a2, l_not a3, fun 𝔭 p1 p2 p3 => ?_, fun y hy => ?_⟩
  · exact (eq_of_le_of_quotientKrullDim a2 (van_le fd p1 (no_l fd c (h1 false) p1 p2 p3) fun z hz => p2.trans hz)
      (quotientKrullDim_le_succ_of_loI_le fd c le_rfl (h1 false) hle) p3).symm
  choose D d1 d2 d3 d4 d5 d6 using fun v => h4 v _ (mem_V.1 hy v)
  have b1 := irr_V fd c d4
  have b2 := van_prime b1
  have b3 : (g + ∑ v, e v + 1 : ℕ) ≤ quotientKrullDim R (van R (V R (loI f D))) := by
    rw [V_eq]
    exact (PolarisedDeformation.C.copIrr l E ι Rv g R f x _ fd c d4).2 e fun v =>
      (d5 v).trans (quotientKrullDim_antitone (van_le fd (d1 v) (l_not (d3 v)) le_rfl))
  have b4 : loI f (I true) ≤ loI f D := loI_le_iff_le_comap.2 fun v => (d2 v).trans (loI_le_iff_le_comap.1 le_rfl v)
  have b5 : loI f D ≤ van R (V R (loI f D)) := le_van subset_rfl
  have b6 : IsGeometricallyIrreducibleSet R (V R (van R (V R (loI f D)))) := by rwa [V_van]
  refine ⟨_, b2, b4.trans b5, fun r hr => mem_van.1 hr y (mem_V.2 d3), b6, b3,
    fun 𝔮 q1 q2 q3 => ?_⟩
  have q4 : lam R ≤ 𝔮 := le_sup_right.trans q2
  have q5 : ∀ v, lam _ ≤ 𝔮.comap (f v) := fun v => by
    rwa [← Ideal.map_le_iff_le_comap, lam_map]
  have q6 := loI_le_iff_le_comap.1 (b5.trans (le_sup_left.trans q2))
  have q7 := fun v => d6 v _ (q1.comap (f v)) (sup_le (q6 v) (q5 v))
    ((count (h := g + ∑ v, e v) fd c le_rfl q1 (by rwa [sup_eq_left.2 q4]) (fun v =>
      (quotientKrullDim_antitone (sup_le_sup_right ((d2 v).trans (q6 v)) _)).trans (h1 true v)) v).trans
        (quotientKrullDim_antitone le_sup_left))
  refine ⟨?_, fun D' r1 r2 r3 r4 => ?_⟩
  · have h5 := van_rad fd c (X := fun v => van _ (V _ (I false v))) fun v => vanishing_ideal_torsion_free _
    rw [zero_locus_local_ideals_vanishing] at h5
    exact h5.trans (q1.radical_le_iff.2 (loI_le_iff_le_comap.2 fun v => (q7 v).1))
  · have r6 : loI f D ≤ D' := loI_le_iff_le_comap.2 fun v => ((q7 v).2 _ (r1.comap (f v)) (loI_le_iff_le_comap.1 r2 v)
      (Ideal.comap_mono r3) (krullDim_comap_ge_of_sum_le fd c (h1 true) r1 r2 r4 v)).ge
    exact (eq_of_le_of_quotientKrullDim b2 (van_le fd r1 (no_l fd c (h1 true) r1 r2 r4) fun z hz => r6.trans hz)
      (quotientKrullDim_le_succ_of_loI_le fd c le_rfl (h1 true) (b4.trans b5)) r4).symm

end
section

namespace DerivedPatching
theorem C.dpMain : C.DerivedPatchingTheorem := C.dPM C.cgM C.cycM C.nakayama_complexes
theorem C.minMain : C.Min := C.minimal_models_exist C.minimal_model_exists
theorem C.atMain : C.TowerPatching₂ := C.patching_towers_of_complexes C.minMain C.ghostM C.dpMain
end DerivedPatching
end
section

namespace DerivedPatching
theorem B.congruent_characters_cohomology : B.CongruentCharacterCohomology := B.congruent_characters_same_cohomology B.cohomology_base_change pglTwo_system_exists
theorem A.levOf (hf : A1f) (hl : A1l) : A.Lev :=
  A.level_comparison_holds G.exists_taylorWiles_place G.enormous_image_commutator G.enormousImage_holds G.discreteLog_character_exists
    (A.galois_side_patching_data G.universal_deformation_ring_holds G.densM G.frmExM G.taylorWiles_diagonalization G.adjoint_data_exists G.greenberg_wiles_cm_field (G.gen_of_framed_exists G.frmExM)) (A.liftGivesLevelQuotient_of_hypotheses G.taylorWiles_diagonalization G.discreteLog_character_exists) pglTwo_system_exists hf
    B.complexProFree_holds B.primary_part_localization (B.level_lowering_holds hl pglTwo_system_exists B.cohomology_base_change G.discreteLog_character_exists) G.frmExM
theorem A.coreOf (hf : A1f) (hl : A1l) : A.Core :=
  A.lifting_theorem_core_of_components C.atMain C.ihara_completed_tensor (G.local_lifting_rings_of_framed_exists G.frmExM) G.universal_deformation_ring_holds G.adjoint_data_exists G.greenberg_wiles_cm_field hf B.point_statement_holds A.deformation_ring_points_hold (A.levOf hf hl)
    (A.base_level_lifting_holds G.universal_deformation_ring_holds G.densM B.cohomology_base_change pglTwo_system_exists)
theorem lift1Of (hf : A1f) (hb : A1b) (hl : A1l) (hi : A2i) (ho : A2o) (h2 : LocalGlobalTorsionTheorem) : ModularityOverCMFields.ModularityLiftingOnePlaceBound :=
  A.lift1M pglTwo_system_exists hi ho h2 (B.occurrenceTorsionToComplex_of_proFree hf hb B.complexProFree_holds B.cohomology_base_change) (B.eigensystem_integral_of_pgl2System hb pglTwo_system_exists) B.point_statement_holds (A.setup_exists G.discreteLog_character_exists) (A.coreOf hf hl)
theorem liftOf (hf : A1f) (hb : A1b) (hl : A1l) (hi : A2i) (ho : A2o) (h2 : LocalGlobalTorsionTheorem) : ModularityOverCMFields.Lift' :=
  A.liftM pglTwo_system_exists hi ho h2 (B.occurrenceTorsionToComplex_of_proFree hf hb B.complexProFree_holds B.cohomology_base_change) (B.eigensystem_integral_of_pgl2System hb pglTwo_system_exists) B.point_statement_holds (A.setup_exists G.discreteLog_character_exists) (A.coreOf hf hl)
theorem local_global_at_p_of_finite_bounded (hf : A1f) (hb : A1b) (hi : A2i) (h2 : LocalGlobalModUniformizer) : ModularityOverCMFields.LGp :=
  A.local_global_compatibility_at_p_of_pglTwo_system pglTwo_system_exists hi h2 (B.occurrenceTorsionToComplex_of_proFree hf hb B.complexProFree_holds B.cohomology_base_change) (B.eigensystem_integral_of_pgl2System hb pglTwo_system_exists)
end DerivedPatching
end
section

namespace DerivedPatching
variable (hH : ArithmeticGroupCohomology.Top.TopFinH) (hG : ArithmeticGroupCohomology.GeometryPGL) (hN : ArithmeticGroupCohomology.NeatLevelPGL) (hD : ArithmeticGroupCohomology.DoubleCosetFinitePGL)
include hH hG hN
theorem cohomology_bounded : A1b := cohomologicalCondition_implication (top_cohomology_of_neat_auxiliary (topH_of hH) hG hN B.auxiliary_places)
include hD
theorem cohomology_finite : A1f := cohomology_finite_of_neat_auxiliary (ArithmeticGroupCohomology.topFin_of hH) hG hN hD ArithmeticGroupCohomology.compTest B.auxiliary_places
theorem lift1Top (hi : A2i) (ho : A2o) (h2 : LocalGlobalTorsionTheorem) : ModularityOverCMFields.ModularityLiftingOnePlaceBound :=
  lift1Of (cohomology_finite hH hG hN hD) (cohomology_bounded hH hG hN) (iwahori_to_spherical_level (cohomology_finite hH hG hN hD)) hi ho h2
theorem liftTop (hi : A2i) (ho : A2o) (h2 : LocalGlobalTorsionTheorem) : ModularityOverCMFields.Lift' :=
  liftOf (cohomology_finite hH hG hN hD) (cohomology_bounded hH hG hN) (iwahori_to_spherical_level (cohomology_finite hH hG hN hD)) hi ho h2
theorem local_global_at_p_of_galois (hi : A2i) (h2 : LocalGlobalModUniformizer) : ModularityOverCMFields.LGp := local_global_at_p_of_finite_bounded (cohomology_finite hH hG hN hD) (cohomology_bounded hH hG hN) hi h2
end DerivedPatching
end
section
namespace LocallySymmetricDeRham
theorem cuspForm_weight_zero_gives_eigenclass : DerivedPatching.A2i := a2i_of archCoch_holds
theorem tempered_eigenclass_comes_from_cuspForm : DerivedPatching.A2o := a2o_of archCoch_holds
theorem a2out_holds : CuspFormOfCohomologyClass := a2outOf_holds (inTwo_of archCoch_holds)
theorem cuspFormToClass_holds : CuspFormToClass := cuspFormToClassOfInputs_holds₂ (inTwo_of archCoch_holds)
theorem main : Chr ∧ DerivedPatching.A2i ∧ DerivedPatching.A2o ∧ CuspFormOfCohomologyClass ∧ CuspFormToClass ∧ DeRhamIsomorphism₂ := ⟨chr_holds, cuspForm_weight_zero_gives_eigenclass, tempered_eigenclass_comes_from_cuspForm, a2out_holds, cuspFormToClass_holds, deRhamIsomorphism_holds₂⟩
end LocallySymmetricDeRham
end
section

namespace DerivedPatching
theorem cohomology_finite_of_top_finite (hH : ArithmeticGroupCohomology.Top.TopFinH) : A1f := cohomology_finite hH ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ ArithmeticGroupCohomology.dCfinP
theorem cohomology_bounded_of_top_finite (hH : ArithmeticGroupCohomology.Top.TopFinH) : A1b := cohomology_bounded hH ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂
theorem lifting_of_finiteness_and_degree_shifting (hH : ArithmeticGroupCohomology.Top.TopFinH) (hm : LocalGlobalTorsion.Main2) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.ModularityLiftingOnePlaceBound :=
  lift1Top hH ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ ArithmeticGroupCohomology.dCfinP LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass LocallySymmetricDeRham.tempered_eigenclass_comes_from_cuspForm (LocalGlobalTorsion.T.th2_of_main2_of_degreeShiftingUniform hm hd (ModularityOverCMFields.resOf ModularityOverCMFields.imIrr))
theorem localGlobal_at_p_of_topFinite (hH : ArithmeticGroupCohomology.Top.TopFinH) (hl : LocalGlobalTorsion.DistinctConjugateCharacters) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.LGp :=
  local_global_at_p_of_galois hH ArithmeticGroupCohomology.geoP ArithmeticGroupCohomology.neatLevelPGL₂ ArithmeticGroupCohomology.dCfinP LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass
    (LocalGlobalTorsion.T.th2p_of_pglTwoSystemExists hl hd (ModularityOverCMFields.resOf ModularityOverCMFields.imIrr) pglTwo_system_exists B.congruent_characters_cohomology B.uOperator_invertible B.cohomology_base_change)
end DerivedPatching
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1
open DerivedPatching.PowerSeriesFramings LocalGlobalTorsion.T.HeckeDataPlaces

noncomputable section
namespace DerivedPatching.PrimaryPartGroupRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

def polynomialToEmptyDataGroupRing (I : Set (TameTaylorWilesSystems.Pl F)) : MvPolynomial I (OE E) →+* MvPolynomial ((emptyTaylorWilesData F E).off I) (DiamondGroupRing E 0 0) :=
  (rename (placeOffEmptyData (E := E) I)).toRingHom.comp (map (algebraMap (OE E) (DiamondGroupRing E 0 0)))

theorem psi_pow {I : Set (TameTaylorWilesSystems.Pl F)} {A : CompleteNoetherianLocalAlgebra E} (ev : MvPolynomial ((emptyTaylorWilesData F E).off I) (DiamondGroupRing E 0 0) →ₐ[OE E] A.R) (n : ℕ)
    {f : MvPolynomial I (OE E)}
    (hf : f ∈ RingHom.ker (aeval (fun w => ev (X (placeOffEmptyData I w))) : MvPolynomial I (OE E) →ₐ[OE E] A.R) ^ n) :
    polynomialToEmptyDataGroupRing I f ∈ RingHom.ker ev ^ n := by
  have h : (RingHom.ker (aeval (fun w => ev (X (placeOffEmptyData I w))) : MvPolynomial I (OE E) →ₐ[OE E] A.R)).map (polynomialToEmptyDataGroupRing I) ≤
      RingHom.ker ev := Ideal.map_le_iff_le_comap.2 fun x hx => by
    have e := ev_off ev x
    exact e.trans hx
  have h2 := Ideal.mem_map_of_mem (polynomialToEmptyDataGroupRing I) hf
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h n h2

theorem psi_back {I : Set (TameTaylorWilesSystems.Pl F)} (f : MvPolynomial I (OE E)) :
    map (aug E 0 0).toRingHom (rename (Set.inclusion fun _ h => h.1) (polynomialToEmptyDataGroupRing I f)) = f := by
  show map (aug E 0 0).toRingHom (rename (Set.inclusion fun _ h => h.1)
    (rename (placeOffEmptyData (E := E) I) (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) f))) = f
  rw [rename_inclusion_rename_placeOffEmptyData, map_aug]

theorem primary_ne_bot_groupRing_of_ne_bot {D : Finset (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    {I : Set (TameTaylorWilesSystems.Pl F)} (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (a : I → OE E) (Z : PGL2IwahoriSystem (DiamondGroupRing E 0 0) ((emptyTaylorWilesData F E).lev D) 1 I ϖ)
    (Y : PGL2IwahoriSystem (OE E) D 1 I ϖ) (m j : ℕ) (hne : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ m) j) ≠ ⊥) :
    PrimaryPart (residualSystemMaximalIdeal (aug E 0 0).toRingHom a) (Z.H (DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ m) j) ≠ ⊥ := fun h0 =>
  hne ((Submodule.eq_bot_iff _).2 fun z hz => by
    obtain ⟨y, hy, hf⟩ := trans_e DerivedPatching.B.cohomology_base_change (nil_lev D) hϖ a Z Y m j hz
    rw [h0] at hy
    have h1 := hf 1 (by rw [(Submodule.mem_bot _).1 hy, smul_zero])
    simpa using h1)
end DerivedPatching.PrimaryPartGroupRing

open DerivedPatching DerivedPatching.PrimaryPartGroupRing in
theorem DerivedPatching.Q.liftingTheoremBaseLevel_of_degree_shifting (hm : LocalGlobalTorsion.Main2) (hds : LocalGlobalTorsion.DegreeShiftingUniform) : DerivedPatching.Q.LiftingTheoremBaseLevel := by
  obtain ⟨C₁, hm⟩ := hm
  obtain ⟨C₀, hds⟩ := hds
  refine ⟨max C₁ C₀, fun F _ _ => ?_⟩
  obtain ⟨δ, hδ⟩ := hds F
  refine ⟨2 * δ, ?_⟩
  intro l _ E B U D ρb ϖ a Y m bs lrg lv hu fd res hϖ htr ⟨j₀, hne⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have l1 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (le_max_left C₁ C₀) lrg
  have l2 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (le_max_right C₁ C₀) lrg
  have tm : Tm ((emptyTaylorWilesData F E).lev D) (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E 0 0) ϖ := tame_characters_one _ hϖ
  obtain ⟨Z⟩ := DerivedPatching.pglTwo_system_exists F (DiamondGroupRing E 0 0) _ 1 (HeckePolynomialComparisonPlaces l F B U) ϖ tm
  have hok : (emptyTaylorWilesData F E).Ok (HeckePolynomialComparisonPlaces l F B U) ρb 0 := emptyTaylorWilesData_admissible _ _
  have hch : (emptyTaylorWilesData F E).Ch 0 D (HeckePolynomialComparisonPlaces l F B U) ρb 1 1 a := emptyTaylorWilesData_characters htr
  have hI := heckePolynomialComparisonPlaces_eq (B := B) hu hok
  have hJ : (emptyTaylorWilesData F E).off (HeckePolynomialComparisonPlaces l F B U) =
      {w : TameTaylorWilesSystems.Pl F | w ∉ TaylorWilesBadPlaces l F B D (emptyTaylorWilesData F E) ∧ UnitaryLift.cP (E := F) w ≠ w} := by
    rw [hI]; exact off_eq
  have hk := hkOf_heckeData_spec fd bs lv hu hok tm hch
  obtain ⟨A, ev, ρ, hfin, ht, ev', -, hX, hann⟩ := LocalGlobalTorsion.T.HeckeDataPlaces.core (m := m) (δ := δ) ι ρb ((emptyTaylorWilesData F E).lev D)
    (TaylorWilesPlaces₆ (emptyTaylorWilesData F E)) (TaylorWilesBadPlaces l F B D (emptyTaylorWilesData F E)) 1 ϖ (uQ (emptyTaylorWilesData F E) a) (HeckePolynomialComparisonPlaces l F B U) ((emptyTaylorWilesData F E).off (HeckePolynomialComparisonPlaces l F B U)) a Z
    hI hJ (fun _ h => h.1)
    (fun a' Z' ha' => hδ l ι E 0 0 m ((emptyTaylorWilesData F E).lev D) (TaylorWilesPlaces₆ (emptyTaylorWilesData F E)) (TaylorWilesBadPlaces l F B D (emptyTaylorWilesData F E)) 1 ϖ a'
      (uQ (emptyTaylorWilesData F E) a) Z' ρb bs res.bs.1 l2 hk ha')
    (fun 𝔞 h => hm l F ι E _ ρb 𝔞 δ l1 hk res h) (fun w => a_cond hch w) ⟨j₀, primary_ne_bot_groupRing_of_ne_bot hϖ a Z Y m j₀ hne⟩
  refine ⟨A, aeval fun w => ev' (X (placeOffEmptyData _ w)), ρ, hfin, ht.lift, ht.det, fun P hP hU hl => ?_, ht.fl,
    fun w P φ o hφ => ?_, fun j f hf z hz => ?_⟩
  · obtain ⟨w, o⟩ := DerivedPatching.PlaceRepresentatives₂.exists_place_under₅ (F := F) hP
    refine ht.unr w (fun hY => hU ?_) (fun h => hl ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o l).2 h)) P o
    have hD : w ∈ D := (nil_lev (E := E) D) ▸ hY
    obtain ⟨P₁, h₁, o₁⟩ := (hu w).1 hD
    obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o₁ o
    exact lv.inv _ h₁ g (CharactersWithLocalConditions.Gal_anti inf_le_left hg)
  · have hw := (Set.ext_iff.1 hJ w.1).1 (placeOffEmptyData _ w).2
    have h := ht.tr w.1 hw.1 hw.2 P φ o hφ
    have e : (LocalGlobalTorsion.heckeDataOfPGL2System (DiamondGroupRing E 0 0) (aug E 0 0) ((emptyTaylorWilesData F E).lev D) (TaylorWilesPlaces₆ (emptyTaylorWilesData F E)) (TaylorWilesBadPlaces l F B D (emptyTaylorWilesData F E)) 1 ϖ
      (uQ (emptyTaylorWilesData F E) a)).t w.1 = X ⟨w.1, hw⟩ := dif_pos hw
    rw [e] at h
    rw [aeval_X, hX (placeOffEmptyData _ w) hw, h]
    rfl
  · obtain ⟨y, hy, hf'⟩ := trans_e DerivedPatching.B.cohomology_base_change (nil_lev D) hϖ a Z Y m j hz
    have h2 := hf' _ (hann j _ (psi_pow ev' _ hf) y hy)
    rwa [psi_back] at h2

end
end
section

namespace DerivedPatching
variable (hH : ArithmeticGroupCohomology.Top.TopFinH) (hd : LocalGlobalTorsion.DegreeShiftingUniform)
include hH hd
theorem first_lifting_theorem_holds₂ : ModularityOverCMFields.ModularityLiftingOnePlaceBound := lifting_of_finiteness_and_degree_shifting hH LocalGlobalTorsion.Final.main2 hd
theorem localGlobal_at_p : ModularityOverCMFields.LGp := localGlobal_at_p_of_topFinite hH LocalGlobalTorsion.Final.lg1 hd
theorem crystalline_galois_rep_of_residual (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep :=
  Q.galois_representation_base_field_aux (cohomology_finite_of_top_finite hH) (cohomology_bounded_of_top_finite hH) LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass (Q.liftingTheoremBaseLevel_of_degree_shifting LocalGlobalTorsion.Final.main2 hd) Q.point_kills_intersection Q.residual_setup_exists hr
theorem galois_rep_base_field_of_residual (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : ModularityOverCMFields.Q.GaloisRepOverBaseField := Q.galois_representation_base_field (crystalline_galois_rep_of_residual hH hd hr)
end DerivedPatching
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

namespace DerivedPatching.U.UnramifiedLocalLiftingRing
open DerivedPatching.TameEquationsCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def UnramifiedLocalLiftingRingConclusion (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (τ : G) (c : (OE E)ˣ) : Prop :=
  ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (I : Bool → Ideal Rv.R) (e : ℕ), IsUniv E (loc F P) ρb Rv ρv ∧
    (∀ k, quotientKrullDim Rv (I k ⊔ lam _) ≤ e) ∧ IsGeometricallyIrreducibleSet _ (V _ (I false)) ∧ quotientKrullDim Rv (van _ (V _ (I false)) ⊔ lam _) ≤ e ∧
    (∀ y ∈ V _ (I true), IharaAvoidanceHypotheses Rv (I true) (van _ (V _ (I false))) e y) ∧
    (e ≤ 4 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l F P else 0) ∧
    (∀ (y : Pt Rv) σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ → LcP F P τ σ → y ∈ V _ (I true)) ∧
    ∀ k (A B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (j : A.R →ₐ[OE E] B.R) γ t f, IsLift E (loc F P) ρb (maximalIdeal A.R) σ →
      LcA F ρb P τ (if k then 1 else c) A σ → One B γ → t - 1 ∈ maximalIdeal B.R →
      ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ) γ t f → I k ≤ RingHom.ker f

theorem unramifiedLocalLiftingRingConclusion_of_not_over_l {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} {τ : G} {c : (OE E)ˣ} (hl : (l : Zb) ∉ P)
    (h : LocalLiftingRingConclusion E F P ρb τ c) : UnramifiedLocalLiftingRingConclusion E F P ρb τ c := by
  obtain ⟨Rv, ρv, I, e, a, b, c', d, f, g, r, s⟩ := h
  rw [if_neg hl] at g
  exact ⟨Rv, ρv, I, e, a, b, c', d, f, by rwa [if_neg hl], r, s⟩

theorem above (hF : DerivedPatching.G.FrmEx) {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} {τ : G} {c : (OE E)ˣ} {σ₀ : Rep 2 (Ol l)}
    (h11 : 10 < l) (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hine : Ine P ≤ Gal F) (lar : Large E F P) (ov : Over E (loc F P) ρb) (h₀ : σ₀ ∈ Lifts (loc F P) ρb)
    (b₀ : TameTaylorWilesSystems.Box 2 1 F P σ₀) : UnramifiedLocalLiftingRingConclusion E F P ρb τ c := by
  obtain ⟨Rv, ρv, u⟩ := LocalLiftingRing.univ_exists l 2 E F P ρb fE fF hP ov
  have t : At l F P := ⟨fF, hP, hl⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E ρb Rv ρv := ⟨t, fE, lar, u⟩
  obtain ⟨J, qJ, -, ι, fι, μ, I, hI, hJ, hμ⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds 2 l F P E ρb Rv ρv 1 sit
  have hpt : ∀ (x : Pt Rv) σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box 2 1 F P σ) := fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt Rv, ∃ σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ := fun x =>
    ((LocalLiftingRing.A.alg.ptInt l E Rv x fE).2.2 2 _ ρb ρv u.1).1
  have hV : V Rv (van Rv (V Rv J)) = V Rv J := th3.V_van J
  obtain ⟨x₀, hx₀⟩ := LocalLiftingRing.A.alg.pt_ex fE (LocalLiftingRing.goodLoc l F P Fact.out fF hP) u h₀
  have hZ : (V Rv J).Nonempty := ⟨x₀, (hpt x₀ σ₀ hx₀).2 b₀⟩
  have hZe : V Rv J = {y : Pt Rv | ∃ σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box 2 1 F P σ} := by
    ext x; obtain ⟨σ, hσ⟩ := hex x
    exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', h1, h2⟩ => (hpt x σ' h1).2 h2⟩
  have hG : IsGeometricallyIrreducibleSet Rv (V Rv J) := TotallyRealModularity.FontaineLaffaille.fontaineLaffaille_irreducible_unramified 2 1 l E F P ρb Rv ρv _ (by omega) t hine fE u hZe hZ
  have hPr : (van Rv (V Rv J)).IsPrime := ca1.van_prime hG
  obtain ⟨i, hi⟩ : ∃ i, I i ≤ van Rv (V Rv J) := by
    have := Fintype.ofFinite ι
    have h0 : Finset.univ.inf I ≤ van Rv (V Rv J) := by
      rw [Finset.inf_univ_eq_iInf, ← hJ]; exact ca1.le_van le_rfl
    obtain ⟨i, -, h⟩ := (Ideal.IsPrime.inf_le' hPr).1 h0
    exact ⟨i, h⟩
  have qD : IsQuot (loc F P) Rv ρv (PadicHodge.D.S F F P (μ i)) (van Rv (V Rv J)) := by
    refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => ca1.mem_van.2 fun y hy =>
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact ca1.mem_van.1 hn y hy), th3.quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
    change x ∈ V Rv (van Rv (V Rv J)) ↔ _
    rw [hV, ← (hI i).pts x σ hx]
    refine ⟨fun hb r hr => ca1.mem_van.1 (hi hr) x hb, fun hb => ?_⟩
    rw [hJ]; exact (iInf_le I i).trans hb
  have hk := (PerfectRingCohomology.dimLe 2 l F P E ρb Rv ρv _ _ sit qD).1
  have hkd := PerfectRingCohomology.dimEq 2 l F P E ρb Rv ρv _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩
  have hG' : IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv J))) := by rw [hV]; exact hG
  have hb := TotallyRealModularity.FontaineLaffaille.c.dm_two_le_of_card_eq_two (l := l) fF P (μ i) fun j hj => (hμ i j hj).1
  refine ⟨Rv, ρv, fun _ => van Rv (V Rv J), _, u, fun _ => hk, hG', by rw [hV]; exact hk,
    fun y hy => ?_, ?_, fun y s hy hL => ?_, fun k A B σ j γ t' f _ hL hγ ht hC => ?_⟩
  · rw [hV]
    exact th3.iharaAvoidance_self_of_kd_eq hPr hG' hy hkd
  · rw [if_pos hl]
    refine hb.trans ?_
    norm_num
  · rw [LcP, if_pos hl] at hL
    show y ∈ V Rv (van Rv (V Rv J))
    rw [hV]; exact (hpt y s hy).2 hL
  · rw [LcA, if_pos hl] at hL
    exact cov_le hF fF fE t u hpt hL hγ ht hC

end DerivedPatching.U.UnramifiedLocalLiftingRing

open DerivedPatching.CocycleAveragingTwoByTwo in
theorem DerivedPatching.U.G.unramified_adjointResidualImage_holds : DerivedPatching.U.G.AdjointResidualImageProperty := by
  rintro l _ E F T ρb D hR hl ⟨M, θ, hq, hn, ⟨X, s₀, hs₀, -, hdg⟩, ⟨g₁, hg₁, hg₁'⟩, ⟨y, hy, ho⟩⟩ N s hs
  have h : Hy (T := T) D M θ X s₀ s g₁ y := ⟨hR, hl, hq, hn, hdg, hs₀, hg₁, hg₁', hy, ho, hs⟩
  exact ⟨part1 h N, fun c hc hnc => part2 h N hc.1 hnc⟩

theorem DerivedPatching.U.G.unramified_local_rings_of_framed_exists (hF : DerivedPatching.G.FrmEx) : DerivedPatching.U.G.Loc := by
  refine ⟨10, ?_⟩
  intro l _ E F P ρb τ c σ₀ hL hu fF fE hP hLa ov h₀ hLc hA
  by_cases hl : (l : Zb) ∈ P
  · rw [DerivedPatching.LcP, if_pos hl] at hLc
    exact DerivedPatching.U.UnramifiedLocalLiftingRing.above hF hL fF fE hP hl (hu P hP hl) (hLa hl) ov h₀ hLc
  · obtain ⟨a, b, c', d, e⟩ := hA hl
    exact DerivedPatching.U.UnramifiedLocalLiftingRing.unramifiedLocalLiftingRingConclusion_of_not_over_l hl (DerivedPatching.TameEquationsCharpoly.away (by omega) fF fE hP hl ov a b c' d e)

end
section

namespace DerivedPatching
theorem a1f : A1f := cohomology_finite_of_top_finite ArithmeticGroupCohomology.Top.topFinH
theorem a1b : A1b := cohomology_bounded_of_top_finite ArithmeticGroupCohomology.Top.topFinH
theorem a1l : A1l := iwahori_to_spherical_level a1f
theorem U.A.lev : U.A.Lev :=
  U.A.levelComparison_of_pglTwoSystemExists G.exists_taylorWiles_place G.enormous_image_commutator U.G.unramified_adjointResidualImage_holds G.discreteLog_character_exists
    (DerivedPatching.A.galois_side_patching_data G.universal_deformation_ring_holds G.densM G.frmExM G.taylorWiles_diagonalization G.adjoint_data_exists G.greenberg_wiles_cm_field (G.gen_of_framed_exists G.frmExM)) (U.A.unramified_liftGivesLevelQuotient_of_hypotheses G.taylorWiles_diagonalization G.discreteLog_character_exists) pglTwo_system_exists U.a1f
    B.complexProFree_holds B.primary_part_localization (U.B.weight_zero_level_lowering_holds U.a1l pglTwo_system_exists B.cohomology_base_change G.discreteLog_character_exists) G.frmExM
theorem U.A.core : U.A.Core :=
  U.A.unramifiedLifting_of_levelComparison C.atMain C.ihara_completed_tensor (U.G.unramified_local_rings_of_framed_exists G.frmExM) G.universal_deformation_ring_holds G.adjoint_data_exists G.greenberg_wiles_cm_field U.a1f B.point_statement_holds DerivedPatching.A.deformation_ring_points_hold U.A.lev
    (U.A.baseLevel_of_pglTwoSystemExists G.universal_deformation_ring_holds G.densM B.cohomology_base_change pglTwo_system_exists)
theorem lift1U (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift1U :=
  U.A.lift1M pglTwo_system_exists LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass LocallySymmetricDeRham.tempered_eigenclass_comes_from_cuspForm h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
theorem lift0U (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (h2 : U.WeightZeroLiftingTheorem) : ModularityOverCMFields.Lift0U :=
  U.A.lift0M pglTwo_system_exists LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass ho h2 (U.B.occurrenceTorsionToComplex_of_hypotheses U.a1f U.a1b B.complexProFree_holds B.cohomology_base_change) (U.B.eigensystem_of_pglTwoSystemExists U.a1b pglTwo_system_exists)
    (U.A.setup_exists G.discreteLog_character_exists) U.A.core
theorem lifting_of_untempered_and_degree_shifting (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.Lift :=
  A.lift0M pglTwo_system_exists LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass ho (LocalGlobalTorsion.Final.th2 hd) (B.occurrenceTorsionToComplex_of_proFree a1f a1b B.complexProFree_holds B.cohomology_base_change) (B.eigensystem_integral_of_pgl2System a1b pglTwo_system_exists)
    (A.setup_exists G.discreteLog_character_exists) (A.coreOf a1f a1l)
theorem lifting_of_degree_shifting (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := first_lifting_theorem_holds₂ ArithmeticGroupCohomology.Top.topFinH hd
theorem localGlobal_at_p_of_degreeShifting (hd : LocalGlobalTorsion.DegreeShiftingUniform) : ModularityOverCMFields.LGp := localGlobal_at_p ArithmeticGroupCohomology.Top.topFinH hd
theorem crystalline_galois_rep_of_degree_shifting (hd : LocalGlobalTorsion.DegreeShiftingUniform) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := crystalline_galois_rep_of_residual ArithmeticGroupCohomology.Top.topFinH hd hr
end DerivedPatching
end
