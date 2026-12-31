import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.ComplexQuadraticExtensions
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La
open TotallyRealFunctoriality.V4

theorem isTotallyComplex_of_sq_eq_neg {E : Fld} [NumberField E] {y : Qb} (hy : y ∈ E) {q : ℕ} (hq : 0 < q) (e : y ^ 2 = -(q : Qb)) :
    IsTotallyComplex E := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hr
  have hφ := InfinitePlace.isReal_iff.1 hr
  let z : E := ⟨y, hy⟩
  have hz : z ^ 2 = -(q : E) := Subtype.ext (by simpa [z] using e)
  have h1 : (v.embedding z) ^ 2 = -(q : ℂ) := by
    have := congrArg v.embedding hz
    simpa using this
  have h2 : (starRingEnd ℂ) (v.embedding z) = v.embedding z := by
    have := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hφ) z
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  obtain ⟨r, hr'⟩ := Complex.conj_eq_iff_real.1 h2
  rw [hr'] at h1
  have h3 : r ^ 2 = -(q : ℝ) := by exact_mod_cast h1
  have h4 : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith [sq_nonneg r]

theorem ex_new (F : Fld) [NumberField F] (B : Finset (AutomorphicTensorProduct.Pl F)) : ∃ (Q : TotallyComplexQuadraticExt F) (v : AutomorphicTensorProduct.Pl F), v ∉ B ∧ ¬ Q.η.Unr v := by
  obtain ⟨A, hA0, hA⟩ := TotallyRealFunctoriality.V4.exists_A F
  have hT0 : 0 < A * ∏ v ∈ B, Ideal.absNorm v.asIdeal :=
    Nat.mul_pos hA0 (Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  obtain ⟨T, hT⟩ : ∃ T, T = A * ∏ v ∈ B, Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
  rw [← hT] at hT0
  have hTA : ∀ P : Ideal Zb, P.IsMaximal → (T : Zb) ∉ P → Ine P ≤ Gal F :=
    fun P hP h => hA P hP fun a => h (nat_dvd_mem ⟨_, hT⟩ a)
  have hTB : ∀ v ∈ B, (T : 𝓞 F) ∈ v.asIdeal := fun v hv => by
    obtain ⟨c, hc⟩ : Ideal.absNorm v.asIdeal ∣ T := hT ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hv) _
    rw [hc]; push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  obtain ⟨q, t, -, p, e, d, z, -⟩ := ex_q T 0 hT0
  obtain ⟨X, h⟩ := exists_root t
  obtain ⟨P, hP, a⟩ := ex_P p
  have b : (T : Zb) ∉ P := fun c => q_notMem e d c a
  obtain ⟨g, i, n⟩ := exists_mem_Ine_not_mem_Gal_Qf h e p a
  have f : g ∈ Gal F := hTA P hP b i
  obtain ⟨E, hE⟩ : ∃ E : Fld, E = F ⊔ RootQuadraticField X := ⟨_, rfl⟩
  have fE : FiniteDimensional ℚ E := hE ▸ inferInstance
  have nE := nf E
  have lE : F ≤ E := hE ▸ le_sup_left
  have GE : Gal E = Gal F ⊓ Gal (RootQuadraticField X) := by rw [hE, Gal_sup]
  have i1 : (Gal E).relIndex (Gal F) = 2 := by
    rw [GE, Subgroup.inf_relIndex_left]; exact relIndex_gal_rootQuadraticField_eq_two h f n
  obtain ⟨s, σ, χ, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) lE i1
  have GE₁ : Gal E ≤ Gal (RootQuadraticField X) := by rw [GE]; exact inf_le_right
  have x : (X : Qb) ∈ E := hE ▸ (le_sup_right : RootQuadraticField X ≤ F ⊔ RootQuadraticField X) root_mem_rootQuadraticField
  have y : 2 * (X : Qb) - 1 ∈ E := sub_mem (mul_mem (ofNat_mem E 2) x) (one_mem E)
  refine ⟨{ E := E, nE := nE, s := s, σ := σ, η := χ, C := C, tc := isTotallyComplex_of_sq_eq_neg y p.pos (sq_y h e) }, placeUnderMaximalIdeal₃ F P, ?_, ?_⟩
  · exact fun c => b ((nat_mem_under F P T).1 (hTB _ c))
  · exact not_unr C GE₁ i f n

theorem adm_of {F : Fld} [NumberField F] (Q : TotallyComplexQuadraticExt F) (a : SolubleTowers.Adm F) : SolubleTowers.Adm Q.E :=
  (SolubleTowers.twF.1 1 F Q.E (SolubleTowers.PrimeCyclicTowerLe.step 0 F F Q.E 2 Q.s Q.σ Q.η Q.C (SolubleTowers.PrimeCyclicTowerLe.refl 0 F) Nat.prime_two)).2.2.2.2.2 inferInstance a

end CompletedLFunctionTheory.ComplexQuadraticExtensions
namespace CompletedLFunctionTheory
theorem qEx : QEx := fun F _ => ⟨fun hfin => by
  let B : Finset (AutomorphicTensorProduct.Pl F) := hfin.toFinset.biUnion fun η => (Filter.eventually_cofinite.1 (LocalCoefficients.BaseChangeRankOne.unr_ae η)).toFinset
  obtain ⟨Q, v, hv, hu⟩ := ComplexQuadraticExtensions.ex_new F B
  exact hv (Finset.mem_biUnion.2 ⟨Q.η, hfin.mem_toFinset.2 ⟨Q, rfl⟩, (Set.Finite.mem_toFinset _).2 hu⟩),
  fun Q a => ComplexQuadraticExtensions.adm_of Q a⟩
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.ComplexQuadraticExtensions
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk Langlands GaloisRepresentationFacts
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A
open CyclicBaseChange.A.QuadraticCMBaseChange
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem bc1 (hb : WeakBaseChangeAdmissible) (P : TemperedTraceOrthogonality) (M : DirichletMeanRules₂) (Pk : PlK) (ak : SolubleTowers.Adm k) (ak' : SolubleTowers.Adm k') (C : CycExt k k' 2 s σ η)
    {ρ : UC k} (h : Tm {ρ}) (h1 : HasPlaceMean (fun v => tr {ρ} v * conj (tr {ρ} v) * (1 + cx η v)) 1) :
    ∃ ρ' : UC k', ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C.le w)).map (· ^ fd C.le w) := by
  obtain ⟨A, W'⟩ := hb k k' C.le ak ak' ρ
  have un : ∀ᶠ w in cofinite, ∀ x ∈ saI A w, ‖x‖ = 1 := by
    filter_upwards [W', eventually_cofinite_under₄ C.le (tempered_singleton_iff.1 h)] with w a b x hx
    rw [a] at hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_pow, b y hy, one_pow]
  have tA : Tm A := un
  have bA : ∀ᶠ w in cofinite, ‖tr A w‖ ≤ (ρ.1.1 : ℝ) := by
    filter_upwards [W', un, eventually_cofinite_under₄ C.le (card_sa Pk ρ)] with w a b c
    refine (norm_sum_le_card_of_norm_eq_one₃ _ b).trans ?_
    rw [a, Multiset.card_map, c]
  have bg : Bdd fun w => tr A w * conj (tr A w) := ⟨(ρ.1.1 : ℝ) * ρ.1.1, by
    filter_upwards [bA] with w a
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul a a (norm_nonneg _) (Nat.cast_nonneg _)⟩
  have hI := P k' A A tA tA
  have hg : ∀ᶠ w in cofinite, fd C.le w = 1 →
      tr A w * conj (tr A w) = (fun v => tr {ρ} v * conj (tr {ρ} v)) (und C.le w) := by
    filter_upwards [W'] with w a f
    have e : tr A w = tr {ρ} (und C.le w) := by
      rw [tr_one, tr, a]
      simp only [f, pow_one, Multiset.map_id']
    simp only [e]
  have e1 := (mean_up M Pk C _ (fun v => tr {ρ} v * conj (tr {ρ} v)) _ bg hg).1 hI
  have e2 : (pr A A : ℂ) = 1 := (M _ _ (Pk k).1).2.2.2.2.1 _ _ _ e1 h1
  have e3 : pr A A = 1 := by exact_mod_cast e2
  obtain ⟨a, rfl⟩ := singleton_of_pairing_self_eq_one A e3
  exact ⟨a, W'.mono fun w e => by simpa [saI] using e⟩

end
variable {F : Fld} [NumberField F]
theorem per (hb : WeakBaseChangeAdmissible) (P : TemperedTraceOrthogonality) (D : Dua) (M : DirichletMeanRules₂) (Pk : PlK) (aF : SolubleTowers.Adm F) {ρ R Dd : UC F} {χ : Hecke F}
    (h : Tm {ρ}) (hR : Tm {R}) (hD : Tm {Dd}) (eR : ∀ᶠ v in cofinite, sa R v = (sa ρ v).map (cx χ v * ·))
    (eD : ∀ᶠ v in cofinite, sa Dd v = (sa ρ v).map (·⁻¹)) (Q : TotallyComplexQuadraticExt F) (aQ : SolubleTowers.Adm Q.E) (u : UH Q.η)
    (n1 : ¬ ∀ᶠ v in cofinite, cx Q.η v * tr {ρ} v = tr {ρ} v)
    (n2 : ¬ ∀ᶠ v in cofinite, cx Q.η v * tr {R} v = tr {Dd} v) :
    ∃ ρ' : UC Q.E, (∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und Q.C.le w)).map (· ^ fd Q.C.le w)) ∧
      (IsTwistedSelfDual ρ' (fun w => cx χ (und Q.C.le w) ^ fd Q.C.le w) ↔ IsTwistedSelfDual ρ (cx χ)) := by
  obtain ⟨m1, m2, -, -, -, -, -, -⟩ := M _ _ (Pk F).1
  obtain ⟨Y, tY, eY⟩ := tw D h u
  obtain ⟨X, tX, eX⟩ := tw D hR u
  have ne1 : Y ≠ ρ := fun c => n1 (by
    subst c
    filter_upwards [eY] with v a
    rw [tr_one, ← sum_tw, ← a])
  have ne2 : X ≠ Dd := fun c => n2 (by
    subst c
    filter_upwards [eX] with v a
    rw [tr_one, tr_one, ← sum_tw, ← a])
  have i1 := ip2 P h h
  rw [if_pos rfl] at i1
  have i2 := ip2 P tY h
  rw [if_neg ne1] at i2
  have i2' : HasPlaceMean (fun v => cx Q.η v * tr {ρ} v * conj (tr {ρ} v)) 0 := by
    refine m1 _ _ _ ?_ i2
    filter_upwards [eY] with v a
    rw [tr_one Y, a, sum_tw, tr_one]
  have bt : ∀ᶠ v in cofinite, ‖tr {ρ} v * conj (tr {ρ} v)‖ ≤ (ρ.1.1 : ℝ) * ρ.1.1 := by
    filter_upwards [tr_bd Pk h] with v a
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul a a (norm_nonneg _) (Nat.cast_nonneg _)
  have b2 : Bdd fun v => cx Q.η v * tr {ρ} v * conj (tr {ρ} v) := ⟨(ρ.1.1 : ℝ) * ρ.1.1, by
    filter_upwards [bt] with v a
    rw [mul_assoc, norm_mul, norm_heckeUniformizerValue u, one_mul]
    exact a⟩
  have h1 : HasPlaceMean (fun v => tr {ρ} v * conj (tr {ρ} v) * (1 + cx Q.η v)) 1 := by
    have := m2 _ _ _ _ ⟨_, bt⟩ b2 i1 i2'
    rw [add_zero] at this
    exact m1 _ _ _ (Eventually.of_forall fun v => by ring) this
  obtain ⟨ρ', e'⟩ := bc1 hb P M Pk aF aQ Q.C h h1
  exact ⟨ρ', e', sd_iff P M Pk Q.C h hR hD tX eR eD eX ne2 h1 e'⟩

end CompletedLFunctionTheory.ComplexQuadraticExtensions
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk Langlands GaloisRepresentationFacts
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A
open CyclicBaseChange.A.QuadraticCMBaseChange
theorem bCx : BCx := by
  intro hq hw F _ aF ρ χ h uχ
  have P := ip'
  have D := dual_cusp_form_properties
  have M := meanB
  have Pk := plK'
  obtain ⟨R, tR, eR⟩ := tw D h uχ
  obtain ⟨Dd, tD, eD⟩ := QuadraticCMBaseChange.dual D Pk h
  let H : Set (Hecke F) := {η | ∃ Q : TotallyComplexQuadraticExt F, Q.η = η}
  have sq : ∀ η ∈ H, ∀ a, η.χ a ^ 2 = 1 := fun η ⟨Q, e⟩ a => e ▸ TotallyRealFunctoriality.V4.eta_sq Q.C a
  have uh : ∀ η ∈ H, UH η := fun η m a => by
    have : ‖((η.χ a : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, sq η m a]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have sn : ∀ η ∈ H, ∀ᶠ v in cofinite, cx η v = 1 ∨ cx η v = -1 := fun η ⟨Q, e⟩ => e ▸ sign' Q.C
  have inf : H.Infinite := (hq F).1
  have i1 := ip2 P h h
  rw [if_pos rfl] at i1
  have i2 := ip2 P tD tD
  rw [if_pos rfl] at i2
  have f1 := bad_fin M Pk P D H uh sn (tr {ρ}) (tr {ρ}) _ (tr_bd Pk h) i1
  have f2 := bad_fin M Pk P D H uh sn (tr {R}) (tr {Dd}) _ (tr_bd Pk tD) i2
  have inf' := (inf.sdiff f1).sdiff f2
  let e := inf'.natEmbedding
  have hH : ∀ i, (e i).1 ∈ H := fun i => (e i).2.1.1
  choose Q hQ using hH
  have u : ∀ i, UH (Q i).η := fun i => by rw [hQ]; exact uh _ (e i).2.1.1
  have aQ : ∀ i, SolubleTowers.Adm (Q i).E := fun i => (hq F).2 (Q i) aF
  have ex2 := fun i => ComplexQuadraticExtensions.per hw P D M Pk aF h tR tD eR eD (Q i) (aQ i) (u i)
    (fun c => (e i).2.1.2 ⟨(e i).2.1.1, by rw [← hQ]; exact c⟩) (fun c => (e i).2.2 ⟨(e i).2.1.1, by rw [← hQ]; exact c⟩)
  choose ρ' hρ using ex2
  refine ⟨Q, ρ', aQ, fun i j => ?_, fun i => hρ i⟩
  have := orth P D M Pk (u i) (u j)
  have c : ((Q i).η = (Q j).η) ↔ i = j := by
    rw [hQ, hQ]
    exact Subtype.val_injective.eq_iff.trans e.injective.eq_iff
  simpa only [c] using this
end CompletedLFunctionTheory
end
end
