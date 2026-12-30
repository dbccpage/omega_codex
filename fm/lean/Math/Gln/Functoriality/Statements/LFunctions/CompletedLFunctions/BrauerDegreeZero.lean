import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.LocalLifts
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Part01
import Gln.Functoriality.Statements.ArchimedeanExactness.BrauerInduction
import Gln.Functoriality.Statements.ArchimedeanExactness.PairParameters
import Gln.Functoriality.Statements.ArchimedeanExactness.MackeyInducedCharacter
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.Statements.AutomorphicRepresentations.ParameterExponents
section
open NumberField Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.BrauerDegreeZero
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D ClassFieldsTheory.G Finset
theorem brauer_degree_zero_galois {k : Fld} [NumberField k] {n : ℕ} {ρ : Gal k →* Mat n ℂ} (hρ : SolubleTowers.HasFiniteLevel₅ ρ) :
    ∃ (J : Type) (_ : Fintype J) (m : J → ℤ) (L : J → Fld) (_ : ∀ i, NumberField (L i)) (χ : ∀ i, Gal (L i) →* ℂˣ),
      (∀ i, k ≤ L i ∧ SolubleTowers.HasFiniteLevel₅ (χ i)) ∧ ∀ g ∈ Gal k, WeilDeligneTheory.ch ρ g - n =
        ∑ i, (m i : ℂ) * (induceCharacter (Gal k) (Gal (L i)) (th (χ i)) g - induceCharacter (Gal k) (Gal (L i)) (th (1 : Gal (L i) →* ℂˣ)) g) := by
  obtain ⟨N₀, h0, h⟩ := hρ
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 (inferInstance : FiniteDimensional ℚ k)
  have := gal_fi hN
  let U := (Gal N).subgroupOf (Gal k)
  let ρ' : Gal k ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, hI, m, H, χ, e⟩ := ClassFieldsTheory.brauer0 (Gal k ⧸ U) n ρ'
  choose L nf y1 y2 using fun i => exists_sub hN (((H i).comap (QuotientGroup.mk' U)).map (Gal k).subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, l2 hg⟩, by
      have : (QuotientGroup.mk' U) ⟨g, l2 hg⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  have hj : ∀ i (g : Gal k), (g : G) ∈ Gal (L i) ↔ QuotientGroup.mk' U g ∈ H i := fun i g => by
    rw [y2]
    exact ⟨fun ⟨a, b, c⟩ => (Subtype.ext c : a = g) ▸ b, fun a => ⟨_, a, rfl⟩⟩
  let c : ∀ i, Gal (L i) →* ℂˣ := fun i => (χ i).comp
    (((QuotientGroup.mk' U).comp (Subgroup.inclusion (Gal_anti (y1 i)))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i, SolubleTowers.HasFiniteLevel₅ (c i) := fun i => ⟨N, hN, fun g b =>
    (congrArg (χ i) (Subtype.ext ((QuotientGroup.eq_one_iff (N := U) ⟨g, Gal_anti (y1 i) g.2⟩).2 b))).trans (map_one _)⟩
  refine ⟨I, hI, m, L, nf, c, fun i => ⟨y1 i, hc i⟩, fun g hg => ?_⟩
  have a := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) (χ i) (c i) (fun _ _ _ => rfl) ⟨g, hg⟩
  have b := fun i => ind_quot (QuotientGroup.mk'_surjective U) (hj i) 1 1 (fun _ _ _ => rfl) ⟨g, hg⟩
  have e' := e (QuotientGroup.mk' U ⟨g, hg⟩)
  simp only [← a, ← b] at e'
  rw [ch, subgroupExtendByZero_of_mem₂ _ hg]
  exact e'.symm
theorem twist_eq_zero_of_dual_trivial_of_isOfFinOrder {L : Fld} [NumberField L] {η : Hecke L} (f : IsOfFinOrder η.χ) (t : ℝ)
    (d : RankinSelbergTheory.Du η.cusp (Hecke.one L).cusp t) : t = 0 := by
  obtain ⟨h, e⟩ := d
  have e1 : (Hecke.abs L (t * Complex.I)).cusp = η.cusp.dual := by
    rw [← Hecke.one_tw, ← Cusp.twAbs_eq]; exact e
  have c1 : η.cusp.dual.IsCC (η.pow (-1)) := cc_dual (Cusp.IsChar.isCentralCharacter_of_isChar rfl)
  have c2 : (Hecke.abs L (t * Complex.I)).cusp.IsCC (Hecke.abs L (t * Complex.I)) := Cusp.IsChar.isCentralCharacter_of_isChar rfl
  have e2 : Hecke.abs L (t * Complex.I) = η.pow (-1) := η.cusp.dual.cc_unique (e1 ▸ c2) c1
  obtain ⟨r, r0, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  by_contra ht
  have dk : (dK L : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := L)).ne'
  have rr : (r : ℝ) ≠ 0 := by exact_mod_cast r0.ne'
  let s : ℝ := Real.pi / (t * dK L * r)
  let x : IdeleGroup₃ L := aI s
  have a1 : (((Hecke.abs L (t * Complex.I)).χ x : ℂˣ) : ℂ) = Complex.exp ((t * Complex.I) * dK L * s) :=
    abI_aI_cpow_eq_exp _ s
  have a2 : (Hecke.abs L (t * Complex.I)).χ x ^ r = 1 := by
    rw [e2]
    have this : η.χ x ^ r = 1 := by simpa using DFunLike.congr_fun hr x
    simp [Hecke.pow, this]
  have a3 : Complex.exp ((t * Complex.I) * dK L * s) ^ r = 1 := by
    rw [← a1, ← Units.val_pow_eq_pow_val, a2, Units.val_one]
  rw [← Complex.exp_nat_mul] at a3
  have a4 : (r : ℂ) * ((t * Complex.I) * dK L * s) = Real.pi * Complex.I := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have d2 : (dK L : ℂ) ≠ 0 := by exact_mod_cast (dK_pos (K := L)).ne'
    have r2 : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    simp only [s]
    push_cast
    field_simp
  rw [a4, Complex.exp_pi_mul_I] at a3
  norm_num at a3
theorem Z_eta (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) {P} (hP) (t)
    (w : (ptk k P hP).W) : Z _ (η.cusp.par (ptk k P hP)) t w = χ ⟨w, ((weil.le _).2 w.2).2⟩ := by
  rw [TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' S, Z_parQ LocalCoefficients.wlf _ ((LocalCoefficients.habs _).2 η |>.2 _).1]
  exact congrArg Units.val ((((LocalCoefficients.habs _).2 η |>.2 _).2 _).trans (AutomorphicRepresentationsGL.SymmetricSquarePoles.artinCharacter_local_reciprocity LocalCoefficients.wlf c a hP w))
open AutomorphicRepresentationsGL.CM (TransportedLocalInvariant fam Tg_fam_eq_Z_par Tg_eq_Z_conj transportedLocalInvariant_conj Tg_indFin_eq_sum_reps Tg_add_fam Tg_eq_zero_of_not_mem_gal exists_pt)
open CompletedLFunctionTheory.LocalAdjointLifts (oneF)
section
variable {k L : Fld} [NumberField k] [NumberField L]
def I1 (k : Fld) [NumberField k] (t : ℂˣ) (Q : Ideal Zb) (g : G) : ℂ := TransportedLocalInvariant (oneF k).fin t Q g
theorem I1_eq (S : SupercuspidalCorrespondenceExists) (t) {Q : Ideal Zb} (hQ : Q.IsMaximal) (g) :
    I1 k t Q g = if g ∈ (ptk k Q hQ).W then 1 else 0 := by
  have e : (oneF k).fin = fam (Hecke.one k).cusp := funext fun v => (Du.one_par S (ptV k v)).symm
  have e2 : Cusp.par (ptk k Q hQ) (Hecke.one k).cusp = {((locOf (ptk k Q hQ)).one, 0)} := Du.one_par S (ptk k Q hQ)
  rw [I1, e, Tg_fam_eq_Z_par (LocalCoefficients.Det.parOps S) _ _ hQ, e2]
  split_ifs with m
  · exact Z_one _ t m
  · exact Z_not _ _ _ m
theorem I1_res (S : SupercuspidalCorrespondenceExists) (h : k ≤ L) (t) {Q : Ideal Zb} (hQ : Q.IsMaximal) {g} (hg : g ∈ Gal L) :
    I1 L t Q g = I1 k t Q g := by
  have o : Ov (ptk k Q hQ) (ptk L Q hQ) 1 := ⟨h, one_mem _, (one_smul _ _).symm⟩
  have e : g ∈ (ptk L Q hQ).W ↔ g ∈ (ptk k Q hQ).W := by
    rw [o.eqW weil]
    exact ⟨fun x => x.1, fun x => ⟨x, hg⟩⟩
  rw [I1_eq S t hQ, I1_eq S t hQ]
  simp only [e]
def HasCh (φ : AutomorphicRepresentationsGL.CM.Fam k) (c : G → ℂ) : Prop := ∀ t (Q : Ideal Zb), Q.IsMaximal → ∀ g ∈ Gal k, TransportedLocalInvariant φ t Q g = I1 k t Q g * c g
theorem hasCh_eta (S : SupercuspidalCorrespondenceExists) {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) :
    HasCh (fam η.cusp) (th χ) := fun t Q hQ g hg => by
  rw [Tg_fam_eq_Z_par (LocalCoefficients.Det.parOps S) _ _ hQ, I1_eq S t hQ]
  split_ifs with m
  · rw [one_mul, th_mem χ ((weil.le _).2 m).2]
    exact Z_eta S c a hQ t ⟨g, m⟩
  · rw [zero_mul]; exact Z_not _ _ _ m
theorem hasCh_ind (S : SupercuspidalCorrespondenceExists) (h : k ≤ L) {φ : AutomorphicRepresentationsGL.CM.Fam L} {χ : Gal L →* ℂˣ} (H : HasCh φ (th χ)) :
    HasCh (AutomorphicRepresentationsGL.indFin h φ) (induceCharacter (Gal k) (Gal L) (th χ)) := fun t Q hQ g hg => by
  obtain ⟨T, _, r, R⟩ := AutomorphicRepresentationsGL.CM.reps_gal k L
  rw [Tg_indFin_eq_sum_reps h φ t hQ R, ind_th χ R hg, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  have ri : (r τ)⁻¹ ∈ Gal k := inv_mem (R.mem τ)
  have hQ' : ((r τ)⁻¹ • Q).IsMaximal := WeilDeligneTheory.max_smul _ hQ
  have hg' : (r τ)⁻¹ * g * r τ ∈ Gal k := mul_mem (mul_mem ri hg) (R.mem τ)
  by_cases m : (r τ)⁻¹ * g * r τ ∈ Gal L
  · rw [H t _ hQ' _ m, I1_res S h t hQ' m]
    exact congrArg (· * _) (transportedLocalInvariant_conj _ t hQ (R.mem τ) g)
  · rw [th_not χ m, mul_zero, AutomorphicRepresentationsGL.CM.Tg_eq_zero_of_not_mem_gal _ _ hQ' m, ]
theorem character_eq_trace₂ {N : ℕ} (ρ : Gal k →* Mat N ℂ) {g} (hg : g ∈ Gal k) : WeilDeligneTheory.ch ρ g = (ρ ⟨g, hg⟩).trace :=
  subgroupExtendByZero_of_mem₂ (fun g : Gal k => (ρ g).trace) hg
theorem hasCh_fin_of_artF (S : SupercuspidalCorrespondenceExists) {N : ℕ} {ρ : Gal k →* Mat N ℂ} {φ : TotallyRealAndCMFunctoriality.Fam k} (hF : AutomorphicRepComparison.IsArtinFamily ρ φ) :
    HasCh φ.fin (WeilDeligneTheory.ch ρ) := fun t Q hQ g hg => by
  obtain ⟨w, u, hu, e⟩ := exists_pt k hQ
  obtain ⟨V, v0, v1, v2⟩ := hF w
  rw [I1, Tg_eq_Z_conj _ t hu e, Tg_eq_Z_conj _ t hu e, v2]
  have hg' : u⁻¹ * g * u ∈ Gal k := mul_mem (mul_mem (inv_mem hu) hg) hu
  by_cases m : u⁻¹ * g * u ∈ (ptV k w).W
  · have z1 : Z (ptV k w) ((oneF k).fin w) t (u⁻¹ * g * u) = 1 := Z_one _ t m
    rw [z1, one_mul]
    refine (AutomorphicRepresentationsGL.Wf.Z_N0 (x := ptV k w) V v0 t m).trans ?_
    refine (congrArg Matrix.trace (v1 ⟨_, m⟩ ⟨_, hg'⟩ rfl)).trans ?_
    rw [character_eq_trace₂ ρ hg]
    have e1 : (⟨u⁻¹ * g * u, hg'⟩ : Gal k) = (⟨u, hu⟩ : Gal k)⁻¹ * ⟨g, hg⟩ * ⟨u, hu⟩ := Subtype.ext rfl
    rw [e1, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul]
    simp
  · rw [Z_not _ _ _ m, Z_not _ _ _ m, zero_mul]
theorem hasCh_add {A B : AutomorphicRepresentationsGL.CM.Fam k} {c d : G → ℂ} (hA : HasCh A c) (hB : HasCh B d) : HasCh (A + B) (c + d) := fun t Q hQ g hg => by
  rw [Tg_add_fam, hA t Q hQ g hg, hB t Q hQ g hg, Pi.add_apply, mul_add]
theorem hasCharacter_addFamily {φ ψ : TotallyRealAndCMFunctoriality.Fam k} {c d : G → ℂ} (hA : HasCh φ.fin c) (hB : HasCh ψ.fin d) : HasCh (addFamily φ ψ).fin (c + d) :=
  hasCh_add hA hB
theorem hasCharacter_familySum {ι : Type} [Fintype ι] (f : ι → TotallyRealAndCMFunctoriality.Fam k) (c : ι → G → ℂ) (h : ∀ i, HasCh (f i).fin (c i)) :
    HasCh (familySum f).fin (fun g => ∑ i, c i g) := fun t Q hQ g hg => by
  have e : (familySum f).fin = ∑ i, (f i).fin := funext fun v => (Finset.sum_apply v Finset.univ fun i => (f i).fin).symm
  rw [e, AutomorphicRepresentationsGL.CM.Tg_finset_sum, mul_sum]
  exact sum_congr rfl fun i _ => h i t Q hQ g hg
theorem fin_ext {A B : AutomorphicRepresentationsGL.CM.Fam k} {c d : G → ℂ} (hA : HasCh A c) (hB : HasCh B d) (e : ∀ g ∈ Gal k, c g = d g) : A = B :=
  AutomorphicRepresentationsGL.CM.fam_ext_of_Tg_eq fun t Q hQ g => by
    by_cases m : g ∈ Gal k
    · rw [hA t Q hQ g m, hB t Q hQ g m, e g m]
    · rw [Tg_eq_zero_of_not_mem_gal _ _ hQ m, Tg_eq_zero_of_not_mem_gal _ _ hQ m]
theorem hasCh_one : HasCh (oneF k).fin 1 := fun t Q hQ g hg => by simp [I1]
end
end CompletedLFunctionTheory.BrauerDegreeZero
end
end
section
open NumberField Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.BrauerDegreeZero
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D ClassFieldsTheory.G Finset
open AdmissibleField.In (atEm IndFin IndInf IsArtinInfiniteComponent)
open AutomorphicRepComparison (famC IsArtinFamily IsTemperedFamily)
open ArchimedeanWeilGroup (artinRealParameter₂)
open ArchimedeanWeilGroup.PairParameters₂
open CompletedLFunctionTheory.LocalAdjointLifts (oneF)
section
variable {k L : Fld} [NumberField k] [NumberField L]
def inducedFamily₂ (h : k ≤ L) (φ : TotallyRealAndCMFunctoriality.Fam L) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨indFin h φ.fin, fun v => ∑ w : RP L with w.1.comap (incl h) = v.1, φ.re w + ∑ w : CP L with w.1.comap (incl h) = v.1, weilInductionComplexReal (φ.co w),
    fun v => ∑ τ : L →+* ℂ with τ.comp (incl h) = v.1.embedding, atEm φ τ⟩
theorem inducedFamily_isInduced_finite (h : k ≤ L) (φ : TotallyRealAndCMFunctoriality.Fam L) : IndFin h φ (inducedFamily₂ h φ) := fun _ => rfl
theorem inducedFamily_isInduced_infinite (h : k ≤ L) (φ : TotallyRealAndCMFunctoriality.Fam L) : IndInf h φ (inducedFamily₂ h φ) := ⟨fun _ => rfl, fun _ => rfl⟩
def Good (χ : Gal L →* ℂˣ) (η : Hecke L) : Prop := η.cusp.Unitary ∧ (∃ r : ℕ, 0 < r ∧ ∀ x, η.χ x ^ r = 1) ∧ Continuous χ ∧ IsArt χ η
def cE (h : k ≤ L) (t : k →+* ℂ) : ℕ := (Finset.univ.filter fun u : L →+* ℂ => u.comp (incl h) = t).card
theorem re_pack (h : k ≤ L) {χ : Gal L →* ℂˣ} {η : Hecke L} (G : Good χ η) (v : RP k) (c : Gal k) (hc : IsConjAt k v.1 c) :
    ∃ p q : ℕ, (inducedFamily₂ h (famC η.cusp)).re v = artinRealParameter₂ p q ∧ p + q = cE h v.1.embedding ∧
      (p : ℂ) - q = induceCharacter (Gal k) (Gal L) (th χ) c := by
  obtain ⟨u, ⟨r, r0, hr⟩, cχ, a⟩ := G
  obtain ⟨p, q, e, s, d⟩ := pairRealParameter_heckePair ArchimedeanWeilGroup.wAll.w5 h η u r0 hr (fun w => (a.re ClassFieldsTheory.classFieldTheory_of_reciprocity cχ w).2) v
  have M := ArchimedeanWeilGroup.mackeyInducedCharacter_holds k L h χ
  choose cw hcw using M.2.2.1
  refine ⟨p, q, ?_, ?_, ?_⟩
  · exact (pairRealParameter_pairWithOne ArchimedeanWeilGroup.wAll.w5 h (AutomorphicTensorProduct.cf η.cusp one_pos) u v).symm.trans e
  · rw [s, cE, M.2.1 v]
  · rw [d]
    refine Eq.trans ?_ (M.2.2.2 v c cw hc hcw).symm
    exact Finset.sum_congr rfl fun w _ => congrArg Units.val ((a.re ClassFieldsTheory.classFieldTheory_of_reciprocity cχ w).1 (cw w) (hcw w))
theorem co_pack (h : k ≤ L) {χ : Gal L →* ℂˣ} {η : Hecke L} (G : Good χ η) (v : CP k) :
    (inducedFamily₂ h (famC η.cusp)).co v = Multiset.replicate (cE h v.1.embedding) 0 := by
  obtain ⟨u, ⟨r, r0, hr⟩, cχ, a⟩ := G
  show ∑ τ : L →+* ℂ with τ.comp (incl h) = v.1.embedding, atEm (famC η.cusp) τ = _
  simp only [AutomorphicRepComparison.ParameterExponents.atEmbedding_cuspFamily, embeddingParameter_of_finite_order η r0 hr]
  rw [Finset.sum_const, Multiset.nsmul_singleton]
  rfl
theorem isArtin_one₂ (L : Fld) [NumberField L] : IsArt (1 : Gal L →* ℂˣ) (Hecke.one L) := by
  obtain ⟨η, a, -⟩ := (SolubleTowers.art L).1 1 ⟨⊥, inferInstance, fun _ _ => rfl⟩
  have := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isArtinCharacter_zpow (N := ⊥) inferInstance (fun _ _ => rfl) a 0
  have e0 : ((1 : Gal L →* ℂˣ) ^ (0 : ℤ)) = 1 := by ext g; simp
  have t2 : IsArt 1 (η.pow 0) := e0 ▸ this
  intro x
  have e := t2 x
  simpa [Hecke.pow, Hecke.one] using e
theorem good_one (L : Fld) [NumberField L] : Good (1 : Gal L →* ℂˣ) (Hecke.one L) :=
  ⟨BaseChangeAndInduction.Ar.one_unitary, ⟨1, one_pos, hecke_one_pow_one₂⟩, continuous_const, isArtin_one₂ L⟩
theorem fam_one (S : SupercuspidalCorrespondenceExists) (L : Fld) [NumberField L] : famC (Hecke.one L).cusp = oneF L := by
  have h1 : (famC (Hecke.one L).cusp).fin = (oneF L).fin := funext fun v => Du.one_par S (ptV L v)
  have h2 : (famC (Hecke.one L).cusp).re = (oneF L).re := funext fun w => parR_one LocalHarmonicAnalysis.locAll.2.1 w
  have h3 : (famC (Hecke.one L).cusp).co = (oneF L).co := funext fun w => complexParameter_of_finite_order _ one_pos hecke_one_pow_one₂ w
  exact CompletedLFunctionTheory.Du.fam_ext h1 h2 h3
theorem one_isOne (L : Fld) [NumberField L] : IsOne (oneF L) := fun φ =>
  CompletedLFunctionTheory.Du.fam_ext (funext fun v => LocalAdjointLifts.tensorParameter_one₂ (LocalCorrespondence.PairEpsilonFactors.laws _) _) (funext fun v => LocalAdjointLifts.tensorParameter_one₂ WeilDeligneTheory.laws_real _)
    (funext fun v => tensorComplexParameter_trivial_right _)
variable {J : Type} [Fintype J] {a b : J → ℕ} {x y : J → TotallyRealAndCMFunctoriality.Fam k} {N : ℕ} {φ : TotallyRealAndCMFunctoriality.Fam k}
theorem fin_part {θ : G → ℂ} {cx cy : J → G → ℂ} (hφ : HasCh φ.fin θ) (hx : ∀ j, HasCh (x j).fin (cx j)) (hy : ∀ j, HasCh (y j).fin (cy j))
    (rel : ∀ g ∈ Gal k, θ g - N = ∑ j, ((a j : ℂ) - b j) * (cx j g - cy j g)) :
    (addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1))).fin =
      (addFamily (familySum fun _ : Fin N => oneF k) (addFamily (familySum fun p : Σ j, Fin (a j) => x p.1) (familySum fun p : Σ j, Fin (b j) => y p.1))).fin := by
  refine fin_ext (hasCharacter_addFamily hφ (hasCharacter_addFamily (hasCharacter_familySum _ _ fun p => hx p.1) (hasCharacter_familySum _ _ fun p => hy p.1)))
    (hasCharacter_addFamily (hasCharacter_familySum _ _ fun _ => hasCh_one) (hasCharacter_addFamily (hasCharacter_familySum _ _ fun p => hx p.1) (hasCharacter_familySum _ _ fun p => hy p.1))) fun g hg => ?_
  have e := rel g hg
  simp only [sub_mul, mul_sub, sum_sub_distrib] at e
  simp only [Pi.add_apply, Pi.one_apply, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linear_combination e
theorem re_part {v : RP k} {A B : ℕ} {T : ℂ} {p q p' q' D : J → ℕ} {cx cy : J → ℂ} (hφ : φ.re v = artinRealParameter₂ A B) (hN : A + B = N) (hT : (A : ℂ) - B = T)
    (hx : ∀ j, (x j).re v = artinRealParameter₂ (p j) (q j)) (hy : ∀ j, (y j).re v = artinRealParameter₂ (p' j) (q' j)) (d1 : ∀ j, p j + q j = D j) (d2 : ∀ j, p' j + q' j = D j)
    (c1 : ∀ j, (p j : ℂ) - q j = cx j) (c2 : ∀ j, (p' j : ℂ) - q' j = cy j)
    (rel : T - N = ∑ j, ((a j : ℂ) - b j) * (cx j - cy j)) :
    (addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1))).re v =
      (addFamily (familySum fun _ : Fin N => oneF k) (addFamily (familySum fun p : Σ j, Fin (a j) => x p.1) (familySum fun p : Σ j, Fin (b j) => y p.1))).re v := by
  have o1 : (oneF k).re v = artinRealParameter₂ 1 0 := rfl
  show φ.re v + ((∑ p : Σ j, Fin (b j), (x p.1).re v) + ∑ p : Σ j, Fin (a j), (y p.1).re v) =
    (∑ _ : Fin N, (oneF k).re v) + ((∑ p : Σ j, Fin (a j), (x p.1).re v) + ∑ p : Σ j, Fin (b j), (y p.1).re v)
  simp only [hφ, hx, hy, o1, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_artinRealParameter, artinRealParameter_sum₂, artinRealParameter_add₂, mul_one, mul_zero, zero_add]
  have q1 : ∀ j, (q j : ℂ) = D j - p j := fun j => by rw [← d1 j]; push_cast; ring
  have q2 : ∀ j, (q' j : ℂ) = D j - p' j := fun j => by rw [← d2 j]; push_cast; ring
  have r1 : ∀ j, cx j - cy j = 2 * ((p j : ℂ) - p' j) := fun j => by rw [← c1, ← c2, q1, q2]; ring
  simp only [r1] at rel
  have hN' : (N : ℂ) = A + B := by rw [← hN]; push_cast; ring
  rw [← hT, hN'] at rel
  have s : ∑ j, ((a j : ℂ) - b j) * (2 * ((p j : ℂ) - p' j)) =
      2 * (∑ j, (a j : ℂ) * p j) - 2 * (∑ j, (b j : ℂ) * p j) - 2 * (∑ j, (a j : ℂ) * p' j) + 2 * (∑ j, (b j : ℂ) * p' j) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [s] at rel
  have e1 : ((A + (∑ j, b j * p j + ∑ j, a j * p' j) : ℕ) : ℂ) = ((N + (∑ j, a j * p j + ∑ j, b j * p' j) : ℕ) : ℂ) := by
    push_cast
    rw [hN']
    linear_combination (1 / 2 : ℂ) * rel
  have e2 : ((B + (∑ j, b j * q j + ∑ j, a j * q' j) : ℕ) : ℂ) = ((∑ j, a j * q j + ∑ j, b j * q' j : ℕ) : ℂ) := by
    push_cast
    simp only [q1, q2, mul_sub, sum_sub_distrib]
    linear_combination (-1 / 2 : ℂ) * rel
  simp only [smul_eq_mul]
  rw [Nat.cast_inj.1 e1, Nat.cast_inj.1 e2]
theorem co_part {v : CP k} (hφ : φ.co v = Multiset.replicate N 0) (e : ∀ j, (x j).co v = (y j).co v) :
    (addFamily φ (addFamily (familySum fun p : Σ j, Fin (b j) => x p.1) (familySum fun p : Σ j, Fin (a j) => y p.1))).co v =
      (addFamily (familySum fun _ : Fin N => oneF k) (addFamily (familySum fun p : Σ j, Fin (a j) => x p.1) (familySum fun p : Σ j, Fin (b j) => y p.1))).co v := by
  have o1 : (oneF k).co v = {0} := rfl
  show φ.co v + ((∑ p : Σ j, Fin (b j), (x p.1).co v) + ∑ p : Σ j, Fin (a j), (y p.1).co v) =
    (∑ _ : Fin N, (oneF k).co v) + ((∑ p : Σ j, Fin (a j), (x p.1).co v) + ∑ p : Σ j, Fin (b j), (y p.1).co v)
  simp only [hφ, e, o1, sum_const, card_univ, Fintype.card_fin, Multiset.nsmul_singleton]
  rw [add_comm (∑ p : Σ j, Fin (b j), _)]
theorem isTemperedFamily_of_artF {N : ℕ} {ρ : Gal k →* Mat N ℂ} (hρ : SolubleTowers.HasFiniteLevel₅ ρ) (hF : IsArtinFamily ρ φ) (hI : IsArtinInfiniteComponent ρ φ) : IsTemperedFamily φ := by
  obtain ⟨M, hM, t⟩ := hρ
  refine ⟨fun v c hc => ?_, fun w c hc => ?_, fun w c hc => ?_⟩
  · obtain ⟨V, v0, v1, v2⟩ := hF v
    have e1 : V.ρ = TotallyRealFunctoriality.ArtinLocalParameters₃.rW ρ (ptV k v) le_rfl := MonoidHom.ext fun w => v1 w ⟨w, _⟩ rfl
    have e2 : (φ.fin v) = TotallyRealFunctoriality.ArtinLocalParameters₃.psi ρ (ptV k v) := by
      rw [v2, WeilDeligneTheory.P.par_N0 (x := ptV k v) V v0, e1, TotallyRealFunctoriality.ArtinLocalParameters₃.psi, TotallyRealFunctoriality.ArtinLocalParameters₃.res_eq ρ (ptV k v) le_rfl]
    rw [e2] at hc
    exact TotallyRealFunctoriality.ArtinLocalParameters₃.snd_eq_zero_of_mem_psi hM t (ptV k v) le_rfl c hc
  · obtain ⟨c0, h0⟩ := (ArchimedeanWeilGroup.mackeyInducedCharacter_holds k k le_rfl 1).2.2.1 w
    obtain ⟨A, B, -, -, e⟩ := hI.1 w c0 h0
    rw [e] at hc
    rcases Multiset.mem_add.1 hc with h | h <;> rw [Multiset.eq_of_mem_replicate h]
  · rw [hI.2 w] at hc
    rw [Multiset.eq_of_mem_replicate hc]; rfl
end
end CompletedLFunctionTheory.BrauerDegreeZero
end
end
section
open NumberField Complex
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.D ClassFieldsTheory.G Finset
open CompletedLFunctionTheory.BrauerDegreeZero
open CompletedLFunctionTheory.LocalAdjointLifts (oneF)
theorem brF : BrF := by
  intro S k _ N ρ φ o hρ hF hI ho
  obtain rfl := LocalAdjointLifts.isOne_eq ho
  refine ⟨isTemperedFamily_of_artF hρ hF hI, ?_⟩
  obtain ⟨J, _, m, L, nf, χ, hL, rel⟩ := brauer_degree_zero_galois hρ
  have le : ∀ j, k ≤ L j := fun j => (hL j).1
  have fl : ∀ j, SolubleTowers.HasFiniteLevel₅ (χ j) := fun j => (hL j).2
  have cχ : ∀ j, Continuous (χ j) := fun j => by
    obtain ⟨M, hM, hl⟩ := fl j
    exact cont_fin hM hl
  choose η ha hfo using fun j => (SolubleTowers.art (L j)).1 (χ j) (fl j)
  have G : ∀ j, Good (χ j) (η j) := fun j => ⟨(Hecke.unitary_iff _).2 (SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity SolubleTowers.art (fl j) (ha j)), by
    obtain ⟨r, r0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hfo j)
    exact ⟨r, r0, fun x => by simpa using DFunLike.congr_fun e x⟩, cχ j, ha j⟩
  let a : J → ℕ := fun j => (m j).toNat
  let b : J → ℕ := fun j => (-m j).toNat
  have hab : ∀ j, (m j : ℂ) = (a j : ℂ) - b j := fun j => by
    have : m j = ((m j).toNat : ℤ) - ((-m j).toNat : ℤ) := by omega
    exact_mod_cast this
  let x : J → TotallyRealAndCMFunctoriality.Fam k := fun j => inducedFamily₂ (le j) (AutomorphicRepComparison.famC (η j).cusp)
  let y : J → TotallyRealAndCMFunctoriality.Fam k := fun j => inducedFamily₂ (le j) (AutomorphicRepComparison.famC (Hecke.one (L j)).cusp)
  refine ⟨J, inferInstance, a, b, L, nf, le, fun j => (η j).cusp, fun j => AutomorphicRepComparison.famC (Hecke.one (L j)).cusp, x, y, fun j => ?_, ?_⟩
  · refine ⟨(G j).1, ?_, twist_eq_zero_of_dual_trivial_of_isOfFinOrder (hfo j), inducedFamily_isInduced_finite _ _, inducedFamily_isInduced_infinite _ _, inducedFamily_isInduced_finite _ _, inducedFamily_isInduced_infinite _ _⟩
    show IsOne (AutomorphicRepComparison.famC (Hecke.one (L j)).cusp)
    rw [fam_one S]
    exact one_isOne _
  · have fx : ∀ j, HasCh (x j).fin (induceCharacter (Gal k) (Gal (L j)) (th (χ j))) := fun j =>
      hasCh_ind S (le j) (hasCh_eta S (cχ j) (ha j))
    have fy : ∀ j, HasCh (y j).fin (induceCharacter (Gal k) (Gal (L j)) (th (1 : Gal (L j) →* ℂˣ))) := fun j =>
      hasCh_ind S (le j) (hasCh_eta S continuous_const (isArtin_one₂ _))
    refine CompletedLFunctionTheory.Du.fam_ext (fin_part (hasCh_fin_of_artF S hF) fx fy fun g hg => ?_) (funext fun v => ?_) (funext fun v => ?_)
    · rw [rel g hg]
      exact sum_congr rfl fun j _ => by rw [hab j]
    · obtain ⟨c, hc⟩ := (ArchimedeanWeilGroup.mackeyInducedCharacter_holds k k le_rfl 1).2.2.1 v
      obtain ⟨A, B, hN, hT, hφ⟩ := hI.1 v c hc
      choose p q e1 e2 e3 using fun j => re_pack (le j) (G j) v c hc
      choose p' q' e1' e2' e3' using fun j => re_pack (le j) (good_one (L j)) v c hc
      refine re_part (J := J) (a := a) (b := b) (x := x) (y := y) (D := fun j => cE (le j) v.1.embedding) (T := (ρ c).trace) hφ hN hT.symm e1 e1' e2 e2' e3 e3' ?_
      have := rel c c.2
      rw [character_eq_trace₂ ρ c.2] at this
      refine this.trans (sum_congr rfl fun j _ => by rw [hab j])
    · refine co_part (hI.2 v) fun j => ?_
      exact (co_pack (le j) (G j) v).trans (co_pack (le j) (good_one (L j)) v).symm
end CompletedLFunctionTheory
end
end
