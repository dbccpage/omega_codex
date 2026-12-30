import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.Algebra.Replicas.ChevalleyReplicas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.RamanujanSelberg
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ArtinRepresentations.LocalParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.ArtinRepresentations.QuadraticTwist
section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction
def C5 [Fact CharCusp] : Prop := ∀ (F : TotallyRealSubfield) (N : ℕ) (ρ : GG F →* WeilDeligneTheory.Mat N ℂ), Continuous ρ → WeilDeligneTheory.Irred ρ →
  (∀ (v : TotallyRealFieldInfinitePlace F) (c : GG F), WeilDeligneTheory.IsConjAt F.K v c → ∃ a : ℂ, ρ c = a • 1) →
  ∃ π : UC F.K, π.1.1 = N ∧ UC.par π = WeilDeligneTheory.artinLocalParameters F (WeilDeligneTheory.ch ρ)
end AutomorphicRepresentationsGL
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
structure In : Prop where
  A : AutomorphicRepresentationsGL.All
  P : AutomorphicRepresentationsGL.AutomorphicBaseHypotheses
  H : SymmetricPowerDeduction.Hyp AutomorphicRepresentationsGL.W0
  B9 : ∀ m : ℕ, m.Prime → m ≠ 2 → (automorphicGaloisModel m).SelfDualTotallyRealBaseChange
def satakeUnderPrime {k : Fld} [NumberField k] (π : UC k) (P : Ideal Zb) : Multiset ℂ :=
  if h : P.IsMaximal then sat (π.1.2.par (ptk k P h)) else 0
def Trans (F L : Fld) {d : ℕ} (s : Fin d → G) : Prop :=
  (∀ j, s j ∈ Gal F) ∧ ∀ g ∈ Gal F, ∃! j, g * (s j)⁻¹ ∈ Gal L
namespace T
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData in
def UnitaryIsobaricAnalyticStatement : Prop := ∀ (W : AutomorphicData), Hyp W → ∀ (K : TotallyRealSubfield) (S : W.IsobaricSumRealShifts K) (δ : ℝ), AutomorphicData.Unitary S → 0 < δ →
  (∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ∀ a ∈ isobaricParameter S (.inl v), |a.2| ≤ δ) → ∃ s : ℝ, s < 1 + 4 * δ ∧
    (Summable fun v : TotallyRealFieldFinitePlace K => ‖tr (isobaricParameter S) v 1‖ ^ 4 * (qv v : ℝ) ^ (-s)) ∧
    Summable fun v : TotallyRealFieldFinitePlace K => ‖tr (isobaricParameter S) v 2‖ ^ 2 * (qv v : ℝ) ^ (-s)
def Chi : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L], GalOver F L →
  ∃ (d : ℕ) (s : Fin d → G) (ζ : Fin d → ℂ) (𝒬 : Set (Ideal Zb)) (p : Ideal Zb → Equiv.Perm (Fin d)),
    Trans F L s ∧ (Function.Injective fun j => ζ j ^ 2) ∧ (∀ j, ‖ζ j‖ = 1) ∧ (∀ P ∈ 𝒬, SplitAt P F L) ∧
    (¬ Summable fun v : {v : AdelicSymplecticBasics.Pl F // (ptV F v).P ∈ 𝒬} => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹) ∧
    ∀ (π : UC L) (i : ℕ), ∃ π' : UC L, ForAlmostAllPrimes₂ fun P => P ∈ 𝒬 → ∀ j,
      satakeUnderPrime π' (s j • P) = (satakeUnderPrime π (s j • P)).map (ζ (p P j) ^ i * ·)
def Down : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L] (d : ℕ) (s : Fin d → G), SolStep F L →
  Trans F L s → ∀ π : UC L, ∃ S : Multiset (UC F),
    (ForAlmostAllPrimes₂ fun P => SplitAt P F L → (S.bind fun ρ => satakeUnderPrime ρ P) = ∑ j, satakeUnderPrime π (s j • P)) ∧
    ((∀ ρ ∈ S, Tempered ρ) → Tempered π)
def Up : Prop := ∀ (F K L : Fld) [NumberField K] [NumberField L] (a : ℕ), F ≤ K → K ≤ L → SolStep F L →
  (∀ π : UC L, π.1.1 ≤ a → Tempered π) → ∀ π : UC K, π.1.1 ≤ a → Tempered π
def Sym : Prop := ∀ (k : Fld) [NumberField k] (π : UC k),
  ForAlmostAllPrimes₂ fun P => ∀ s : G, DirichletSeriesPositivity.Stable (satakeUnderPrime π (s • P)) ∧ (satakeUnderPrime π (s • P)).card = π.1.1
end T
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField IsDedekindDomain Filter Topology NumberField.Set WithZero
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
namespace CharacterBounds
lemma aux_le {A : Type} {f g : A → ℝ} (h0 : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ g a) (hs : Summable g) :
    0 ≤ ∑' a, g a ∧ ∑' a, f a ≤ ∑' a, g a :=
  ⟨tsum_nonneg fun a => (h0 a).trans (h a), (Summable.of_nonneg_of_le h0 h hs).tsum_le_tsum h hs⟩
lemma one_le_N {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simp [Ideal.absNorm_eq_zero_iff, v.ne_bot])
lemma primeIdealZetaSum_bounded_of_summable {K : Type} [Field K] [NumberField K] {B : Set (HeightOneSpectrum (𝓞 K))}
    (hs : Summable fun v : B => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 1 ≤ s → primeIdealZetaSum B s ≤ M := by
  have : ∀ s : ℝ, 1 ≤ s → _ := fun s h => aux_le (f := fun v : B => wtN s v.1)
    (fun v => primeWeight_nonneg₃ s v.1) (fun v => by
      rw [wtN, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_N _) (neg_le_neg h)) hs
  refine ⟨_, (this 1 le_rfl).1, fun s h => ?_⟩
  rw [primeIdealZetaSum_eq_tsum_indicator₂, ← tsum_subtype]
  exact (this s h).2
lemma den_zero {K : Type} [Field K] [NumberField K] {B : Set (HeightOneSpectrum (𝓞 K))} {v₀}
    (h0 : HasDirichletDensity ({v₀} : Set (HeightOneSpectrum (𝓞 K))) 0)
    (hs : Summable fun v : B => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹) : HasDirichletDensity B 0 := by
  obtain ⟨M, M0, hM⟩ := primeIdealZetaSum_bounded_of_summable hs
  clear hs
  have h1 := h0.const_mul (M * (Ideal.absNorm v₀.asIdeal : ℝ) ^ (2 : ℝ))
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun s => div_nonneg (primeIdealZetaSum_nonneg _ _)
    (primeIdealZetaSum_nonneg _ _)) ?_ h1
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s h2
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((hM s h2.1.le).trans ?_) (primeIdealZetaSum_nonneg _ _)
  rw [mul_assoc]
  refine le_mul_of_one_le_right M0 ?_
  have h3 : primeIdealZetaSum ({v₀} : Set (HeightOneSpectrum (𝓞 K))) s = wtN s v₀ := by
    rw [primeIdealZetaSum_eq_tsum_indicator₂, ← tsum_subtype, tsum_singleton]
  rw [h3, wtN, ← Real.rpow_add (one_pos.trans_le (one_le_N v₀))]
  exact Real.one_le_rpow (one_le_N _) (by linarith [h2.2])

lemma not_summable_inv_norm_frobenius_class (h : Cheb) (k N : Fld) [NumberField k] (hN : FiniteDimensional ℚ N) (hG : GalOver k N)
    {g : G} (hg : g ∈ Gal k) (B : Set (HeightOneSpectrum (𝓞 k)))
    (hB : ∀ v, LocalInertiaGroup k (ptV k v).P ≤ Gal N → ∀ φ, IsFrob k (ptV k v).P φ → ∀ a ∈ Gal k,
      φ⁻¹ * (a * g * a⁻¹) ∈ Gal N → v ∈ B) :
    ¬ Summable fun v : B => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹ := fun hs => by
  have := fin_quot (k := k) (L := N)
  let C : Set (Gal k ⧸ (Gal N).subgroupOf (Gal k)) :=
    {q | ∃ a : Gal k, q = ((a * ⟨g, hg⟩ * a⁻¹ : Gal k) : Gal k ⧸ _)}
  have hd := h k N hN hG C (by
    rintro x b ⟨a, e⟩
    refine ⟨b * a, ?_⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e ⊢
    have := hG.2 b b.2 _ e
    convert this using 1
    simp [mul_assoc])
  have hpos : 0 < C.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, 1, rfl⟩
  have hp := (div_pos (by exact_mod_cast hpos) (by exact_mod_cast Nat.card_pos) :
    (0 : ℝ) < (C.ncard : ℝ) / Nat.card (Gal k ⧸ (Gal N).subgroupOf (Gal k)))
  obtain ⟨v₀, -⟩ := Set.not_subset.1 (not_sub hd hp hasDirichletDensity_empty)
  refine not_sub hd hp (den_zero (cheb_fin h k (Set.finite_singleton v₀)) hs) fun v hv => ?_
  have := (ptV k v).max
  obtain ⟨φ, hφ⟩ := exists_frob k (ptV k v).P
  obtain ⟨a, e⟩ := (hv _ (ptV k v).max (ptV k v).ov).2 ⟨φ, hφ.1⟩ hφ
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e
  exact hB v (hv _ (ptV k v).max (ptV k v).ov).1 φ hφ a a.2 e

variable {F L : Fld} [NumberField F] [NumberField L]
omit [NumberField F] in
lemma frob_W {P : Ideal Zb} {φ : G} (h : IsFrob F P φ) : φ ∈ WW F P := Subgroup.subset_closure h
lemma split_of (W : T.Weil) {P : Ideal Zb} (hP : P.IsMaximal) (hI : LocalInertiaGroup F P ≤ Gal L) {φ : G}
    (h : IsFrob F P φ) (hφ : φ ∈ Gal L) : SplitAt P F L := fun d hd => by
  let x := ptk F P hP
  obtain ⟨w, hw, e⟩ := W.dense x L inferInstance d hd
  have : WW F P ≤ Gal L := (Subgroup.closure_le _).2 fun ψ hψ => by
    have m : φ⁻¹ * ψ ∈ x.W := mul_mem (inv_mem (frob_W h)) (frob_W hψ)
    have e1 := W.mul x φ (frob_W h) _ m
    rw [mul_inv_cancel_left, (W.ker x φ (frob_W h)).2.2 h, (W.ker x ψ (frob_W hψ)).2.2 hψ] at e1
    have := mul_mem hφ (hI ((W.ker x _ m).1.1 (by omega)))
    rwa [mul_inv_cancel_left] at this
  have := mul_mem (this hw) e
  rwa [mul_inv_cancel_left] at this
lemma frob_up (W : T.Weil) (le : F ≤ L) {P : Ideal Zb} (hP : P.IsMaximal) {φ : G}
    (h : IsFrob F P φ) (hφ : φ ∈ Gal L) : IsFrob L P φ := by
  let x := ptk F P hP
  let y := ptk L P hP
  obtain ⟨e, f, f0, -, hf, -⟩ := W.sub x y ⟨le, rfl⟩
  have m : φ ∈ y.W := e ▸ ⟨frob_W h, hφ⟩
  have := hf φ m
  rw [show deg x.k x.P φ = 1 from (W.ker x φ (frob_W h)).2.2 h] at this
  refine (W.ker y φ m).2.1 ?_
  exact (Int.eq_one_of_mul_eq_one_left (by nlinarith) this.symm)

omit [NumberField F] in
lemma exists_trans : ∃ (d : ℕ) (s : Fin d → G), Trans F L s := by
  have := fin_quot (k := F) (L := L)
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin (Gal F ⧸ (Gal L).subgroupOf (Gal F))
  refine ⟨d, fun j => ((e.symm j).out : G)⁻¹, fun j => inv_mem (e.symm j).out.2, fun g hg => ?_⟩
  have key : ∀ j, g * (((e.symm j).out : G)⁻¹)⁻¹ ∈ Gal L ↔
      j = e ((⟨g, hg⟩⁻¹ : Gal F) : Gal F ⧸ (Gal L).subgroupOf (Gal F)) := fun j => by
    rw [← e.symm_apply_eq, eq_comm, ← (e.symm j).out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf,
      (e.symm j).out_eq']
    simp
  simp only [key]
  exact existsUnique_eq
end CharacterBounds
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem tempered_restrict_parameter {x y : Pt} (s : G) {φ : Par x} (h : IsTemperedParameter₂ φ) : IsTemperedParameter₂ (resP x y s φ) := fun a ha => by
  obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  exact h b hb
theorem restrictRealComplex_re_eq_zero_iff (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : (∀ a ∈ restrictRealParameterToComplex φ, a.2.re = 0) ↔ ∀ a ∈ φ, a.2 = 0 := by
  simp only [restrictRealParameterToComplex, Multiset.mem_bind]
  refine ⟨fun h a ha => ?_, ?_⟩
  · obtain ⟨c | c, x⟩ := a
    · simpa using h _ ⟨_, ha, Multiset.mem_singleton_self _⟩
    · simpa using h _ ⟨_, ha, Multiset.mem_cons_self _ _⟩
  · rintro h a ⟨⟨c | c, x⟩, hb, ha⟩
    · rw [Multiset.mem_singleton.1 ha]; simpa using h _ hb
    · rcases Multiset.mem_cons.1 ha with rfl | ha
      · simpa using h _ hb
      · rw [Multiset.mem_singleton.1 ha]; simpa using h _ hb
variable {k : Fld} [NumberField k]
theorem tempered_iff_finite_and_infinite (I : In) (π : UC k) : Tempered π ↔ (∀ P hP, IsTemperedParameter₂ (π.1.2.par (ptk k P hP))) ∧
    ∀ φ, ∀ a ∈ π.1.2.parameterAtEmbedding φ, a.2.re = 0 := by
  have O := I.A.X.K.parOps π.1.1
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun P hP => ?_, fun φ => ?_⟩, fun ⟨h1, h2⟩ => ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩⟩
  · obtain ⟨a, b⟩ := weil.mv (ptV k (ptk k P hP).v) (ptk k P hP) le_rfl rfl
    have := (O (ptV k (ptk k P hP).v) π.1.2).2.2.2.2.2.2 (ptk k P hP) _ (RingEquiv.refl _) π.1.2 b
      (fun z => (mem_Gal.1 a z z.2).symm) (isConj_refl _)
    rw [this]
    exact tempered_restrict_parameter _ (h1 _)
  · unfold Cusp.parameterAtEmbedding
    split_ifs with c1 c2
    · exact (restrictRealComplex_re_eq_zero_iff _).2 (h2 _)
    · exact h3 _
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      exact h3 _ b hb
  · have := (O (ptk k _ (ptV k v).max) π.1.2).2.2.2.2.2.2 (ptV k v) 1 (RingEquiv.refl _) π.1.2
      (one_smul _ _).symm (fun z => rfl) (isConj_refl _)
    show IsTemperedParameter₂ (π.1.2.par (ptV k v))
    rw [this]
    exact tempered_restrict_parameter _ (h1 _ _)
  · have := h2 w.1.embedding
    rw [embeddingParam_eq_embeddingCases, embeddingCases_real] at this
    exact (restrictRealComplex_re_eq_zero_iff _).1 this
  · have := h2 w.1.embedding
    rwa [embeddingParam_eq_embeddingCases, embeddingCases_complex] at this
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
def sC (π : Cusp k (Fin n)) (P : Ideal Zb) : Multiset ℂ :=
  if h : P.IsMaximal then sat (π.par (ptk k P h)) else 0
def tC (π : Cusp k (Fin n)) : Prop := (∀ P hP, IsTemperedParameter₂ (π.par (ptk k P hP))) ∧ ∀ φ, ∀ a ∈ π.parameterAtEmbedding φ, a.2.re = 0
theorem unr_ae (I : In) (π : Cusp k (Fin n)) : ForAlmostAllPrimes₂ fun P => ∀ hP, Unr (π.par (ptk k P hP)) :=
  (I.A.X.K.satGal.1 n ⟨k, inferInstance, π⟩).mono fun P _ a hP =>
    (I.A.X.K.parOps n (ptk k P hP) π).2.2.2.2.2.1.1 (a hP).1
theorem sC_conj (I : In) {π π' : Cusp k (Fin n)} {τ : k ≃+* k} {u : G} (h : ∀ a, (τ a : Qb) = u a)
    (c : IsConj τ π π') : ForAlmostAllPrimes₂ fun P => sC π' (u • P) = sC π P :=
  (unr_ae I π).mono fun P hP a => by
    have hQ := AutomorphicRepresentationsGL.max_smul u hP
    have := (I.A.X.K.parOps n (ptk k P hP) π).2.2.2.2.2.2 (ptk k _ hQ) u τ π' rfl h c
    rw [sC, sC, dif_pos hP, dif_pos hQ, this]
    exact (GaloisRepresentationBasics.unr_tr (x := ptk k P hP) (y := ptk k _ hQ) rfl (GaloisRepresentationBasics.Tr.of τ h) (a hP)).2
theorem sC_gal (I : In) (π : Cusp k (Fin n)) {u : G} (h : u ∈ Gal k) : ForAlmostAllPrimes₂ fun P => sC π (u • P) = sC π P :=
  sC_conj I (τ := RingEquiv.refl _) (fun z => (mem_Gal.1 h z z.2).symm) (isConj_refl _)
theorem fdeg_eq_one_of_splitAt (le : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) (s : SplitAt P k k') : relativeResidueDegree₂ k k' P = 1 := by
  obtain ⟨a, f, -, e, c, -⟩ := weil.sub (ptk k P hP) (ptk k' P hP) ⟨le, rfl⟩
  obtain ⟨p1, p2, q, -⟩ := weil.phi (ptk k P hP)
  have := c _ (a.ge ⟨p1, s ((weil.le (ptk k P hP)).2 p1)⟩)
  rw [p2] at this
  have f1 : f = 1 := Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (dvd_neg.1 ⟨_, this⟩))
  rw [relativeResidueDegree₂, show GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f from e, Nat.log_pow (show 1 < GaloisComparison.qq k P from q), f1]
theorem satake_eq_sum_of_splitAt (I : In) {h : k ≤ k'} {π : Cusp k (Fin n)} {Pi : Fin d → Cusp k' (Fin m)} (L : IsStrongLifting h π Pi) :
    ForAlmostAllPrimes₂ fun P => SplitAt P k k' → sC π P = ∑ j, sC (Pi j) P :=
  (unr_ae I π).mono fun P hP a s => by
    have e := (GaloisRepresentationBasics.unr_res (x := ptk k P hP) (y := ptk k' P hP) ⟨h, rfl⟩ (a hP)).2
    rw [L.1 P hP] at e
    have e2 : relativeResidueDegree₂ (ptk k P hP).k (ptk k' P hP).k (ptk k P hP).P = 1 := fdeg_eq_one_of_splitAt h hP s
    simp only [e2, pow_one, Multiset.map_id'] at e
    simp only [sC, dif_pos hP]
    exact e.symm.trans (ArthurClozelStrongLifting.multiset_map_finset_sum₂₁ _ _ _)
theorem tC_of_sLift {h : k ≤ k'} {π : Cusp k (Fin n)} {Pi : Fin d → Cusp k' (Fin m)} (L : IsStrongLifting h π Pi)
    (t : tC π) (j) : tC (Pi j) :=
  ⟨fun P hP a ha => tempered_restrict_parameter (y := ptk k' P hP) 1 (t.1 P hP) a (by
    rw [L.1 P hP]; exact Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, ha⟩),
   fun φ a ha => t.2 _ a (by rw [L.2.1 φ]; exact Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, ha⟩)⟩
theorem step (I : In) {s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (π : UC k') : ∃ S : Multiset (UC k),
    (ForAlmostAllPrimes₂ fun P => SplitAt P k k' → (S.bind fun ρ => satakeUnderPrime ρ P) = ∑ j : Fin d, satakeUnderPrime π ((s ^ j.val)⁻¹ • P)) ∧
    ((∀ ρ ∈ S, Tempered ρ) → Tempered π) := by
  obtain ⟨⟨m, π⟩, hm, u⟩ := π
  have A := I.P.arthurClozelCyclicBaseChange₂ k k' d s σ η C hd
  have S := I.P.arthurClozelWeakLiftingIsStrong k k' d s σ η C hd
  by_cases c : π.cj σ = π
  · obtain ⟨⟨ρ, u', w⟩, -⟩ := A.2.1 m π hm u c
    have L := S m m 1 ρ _ hm (by simp) u' (fun j => by fin_cases j; exact u) w
    refine ⟨Multiset.replicate d ⟨⟨m, ρ⟩, hm, u'⟩, ?_, fun h => (tempered_iff_finite_and_infinite I _).2 (tC_of_sLift L
      ((tempered_iff_finite_and_infinite I _).1 (h _ (Multiset.mem_replicate.2 ⟨hd.ne_zero, rfl⟩))) 0)⟩
    have h1 : ForAlmostAllPrimes₂ fun P => sC π (s • P) = sC π P := sC_conj I C.res (by simpa [c] using π.isConj_cusp_conj σ)
    have h2 : ∀ j : ℕ, ForAlmostAllPrimes₂ fun P => sC π ((s ^ j)⁻¹ • P) = sC π P := fun j => by
      induction j with
      | zero => exact ⟨∅, fun _ _ _ => by simp⟩
      | succ j ih =>
        refine (ih.and (h1.smul (s ^ (j + 1))⁻¹)).mono fun P _ a => a.2.symm.trans (Eq.trans ?_ a.1)
        rw [smul_smul, pow_succ, mul_inv_rev, mul_inv_cancel_left]
    refine ((satake_eq_sum_of_splitAt I L).and (ForAlmostAllPrimes₂.all Finset.univ fun j : Fin d => h2 j)).mono fun P _ a sp => ?_
    have e : ∀ j : Fin d, satakeUnderPrime ⟨⟨m, π⟩, hm, u⟩ ((s ^ j.val)⁻¹ • P) = sC ρ P := fun j =>
      (a.2 j (Finset.mem_univ _)).trans (by simpa using (a.1 sp).symm)
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (congrArg Multiset.sum (Multiset.map_replicate _ _ _)).trans (Multiset.sum_replicate _ _)
  · obtain ⟨ρ, u', w, -⟩ := A.2.2 m π hm u c
    have L := S _ m d ρ _ hm rfl u' (fun j => ArthurClozelStrongLifting.unitary_cj_of_unitary u _) w
    have τp : ∀ (i : ℕ) a, ((σ ^ i : _ ≃+* _) a : Qb) = (s ^ i) a := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih => intro a; rw [pow_succ, pow_succ, RingAut.mul_apply, ih, C.res]; rfl
    refine ⟨{⟨⟨m * d, ρ⟩, mul_pos hm hd.pos, u'⟩}, ?_, fun h => ?_⟩
    · refine ((satake_eq_sum_of_splitAt I L).and (ForAlmostAllPrimes₂.all Finset.univ fun j : Fin d =>
        (sC_conj I (τp j) (ArthurClozelStrongLifting.conj_symm π _)).smul (s ^ j.val)⁻¹)).mono fun P _ a sp => ?_
      refine ((Multiset.singleton_bind _ _).trans (a.1 sp)).trans (Finset.sum_congr rfl fun j hj => ?_)
      have := a.2 j hj
      rwa [smul_inv_smul] at this
    · have := tC_of_sLift L ((tempered_iff_finite_and_infinite I _).1 (h _ (Multiset.mem_singleton_self _))) ⟨0, hd.pos⟩
      have e : π.cj (σ ^ 0 : k' ≃+* k').symm = π :=
        ((I.A.B.conj _ _ _ m).2 π).unique (π.isConj_cusp_conj _) (isConj_refl π)
      exact (tempered_iff_finite_and_infinite I _).2 ((congrArg tC e).mp this)
end TotallyRealAndCMFunctoriality
end
end
section
open Polynomial Finset
open scoped Classical Matrix
noncomputable section
namespace TotallyRealAndCMFunctoriality
open WeilDeligneTheory
def hm (u v : ℂ[X]) (n : ℕ) (p : ℂ[X]) : ℂ[X] := MvPolynomial.aeval ![v, u] (p.homogenize n)
theorem hm_eq (u v : ℂ[X]) (n : ℕ) (p : ℂ[X]) :
    hm u v n p = ∑ l : Fin (n + 1), C (p.coeff l) * (u ^ (n - l.val) * v ^ l.val) := by
  rw [hm, homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two, mul_comm]
theorem lin_deg (a b : ℂ) : (C a + C b * X).natDegree ≤ 1 := by compute_degree
theorem homogenize_mul₂ (u v : ℂ[X]) {p q : ℂ[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    hm u v (m + n) (p * q) = hm u v m p * hm u v n q := by
  rw [hm, homogenize_mul _ _ hp hq, map_mul]; rfl
theorem pow_deg (a b : ℂ) (n : ℕ) : ((C a + C b * X) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by have := lin_deg a b; nlinarith)
theorem homogenize_linear_pow (u v : ℂ[X]) (a b : ℂ) (n : ℕ) :
    hm u v n ((C a + C b * X) ^ n) = (C a * u + C b * v) ^ n := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    rw [pow_succ, homogenize_mul₂ u v (pow_deg a b n) (lin_deg a b), ih, pow_succ]
    congr 1
    rw [hm_eq]; simp [Fin.sum_univ_two, coeff_one, coeff_X]
theorem symPowerMatrix_mul (k : ℕ) (g h : Mat 2 ℂ) : symPowerMatrix k (g * h) = symPowerMatrix k g * symPowerMatrix k h := by
  ext i j
  have e := homogenize_mul₂ (C (g 0 0) + C (g 1 0) * X) (C (g 0 1) + C (g 1 1) * X)
    (pow_deg (h 0 0) (h 1 0) (k - j.val)) (pow_deg (h 0 1) (h 1 1) j.val)
  rw [homogenize_linear_pow, homogenize_linear_pow, Nat.sub_add_cancel (by omega), hm_eq] at e
  have e2 := congrArg (coeff · i) e
  simp only [finsetSum_coeff, coeff_C_mul] at e2
  simp only [symPowerMatrix, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [sum_congr rfl fun l _ => mul_comm _ _, e2]
  congr 2 <;> congr 1 <;> simp only [map_add, map_mul] <;> ring
theorem symPowerMatrix_one (k : ℕ) : symPowerMatrix k 1 = 1 := by
  ext i j
  simp [symPowerMatrix, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]
theorem symPowerMatrix_degree_one (g : Mat 2 ℂ) : symPowerMatrix 1 g = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPowerMatrix, coeff_one, coeff_X]
def hs (a d : ℂ) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), a ^ (k - j) * d ^ j
theorem hs_succ (a d : ℂ) (k : ℕ) : hs a d (k + 1) = a * hs a d k + d ^ (k + 1) := by
  rw [hs, sum_range_succ, hs, mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (by simpa [Nat.lt_succ_iff] using hi), pow_succ]; ring
theorem hs_rec (a d : ℂ) (k : ℕ) : (a + d) * hs a d (k + 1) = hs a d (k + 2) + hs a d k * (a * d) := by
  rw [hs_succ a d (k + 1), hs_succ a d k]; ring
theorem coeff_top (b d : ℂ) (j : ℕ) : ((C b + C d * X) ^ j).coeff j = d ^ j := by
  have := coeff_pow_of_natDegree_le (m := j) (lin_deg b d)
  simpa [coeff_C] using this
theorem tr_tri (k : ℕ) (g : Mat 2 ℂ) (h : g 1 0 = 0) : (symPowerMatrix k g).trace = hs (g 0 0) (g 1 1) k := by
  rw [hs, ← Fin.sum_univ_eq_sum_range (fun j => g 0 0 ^ (k - j) * g 1 1 ^ j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [symPowerMatrix, Matrix.diag_apply, Matrix.of_apply, h, map_zero, zero_mul, add_zero, ← C_pow, coeff_C_mul,
    coeff_top]
theorem tr_sym (g : Mat 2 ℂ) : ∃ a d, a * d = g.det ∧ a + d = g.trace ∧ ∀ k, (symPowerMatrix k g).trace = hs a d k := by
  by_cases h : g 1 0 = 0
  · exact ⟨g 0 0, g 1 1, by simp [Matrix.det_fin_two, h], by simp [Matrix.trace_fin_two], fun k => tr_tri k g h⟩
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l ^ 2 - g.trace * l + g.det = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (g.trace ^ 2 - 4 * g.det) two_pos
    exact ⟨(g.trace + s) / 2, by linear_combination hs / 4⟩
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at hl
  let A : Mat 2 ℂ := !![l - g 1 1, 1; g 1 0, 0]
  let B : Mat 2 ℂ := !![0, (g 1 0)⁻¹; 1, (g 1 1 - l) * (g 1 0)⁻¹]
  let T : Mat 2 ℂ := !![l, 1; 0, g 0 0 + g 1 1 - l]
  have h1 : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply] <;> field_simp <;> ring
  have h2 : g * A = A * T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, T, Matrix.mul_apply]
    · linear_combination -hl
    · ring
  refine ⟨l, g 0 0 + g 1 1 - l, by rw [Matrix.det_fin_two]; linear_combination -hl,
    by rw [Matrix.trace_fin_two]; ring, fun k => ?_⟩
  have : g = A * T * B := by rw [← h2, mul_assoc, h1, mul_one]
  rw [this, symPowerMatrix_mul, symPowerMatrix_mul, Matrix.trace_mul_comm, ← mul_assoc, ← symPowerMatrix_mul, mul_eq_one_comm.1 h1,
    symPowerMatrix_one, one_mul, tr_tri _ _ rfl, ← this]
  rfl
def E2 : Mat 2 ℂ := !![0, 1; 0, 0]
theorem symPowerDerivation_nilpotent_apply (k : ℕ) (i j : Fin (k + 1)) : symPowerDerivation k E2 i j = if j.val = i.val + 1 then (j.val : ℂ) else 0 := by
  simp only [symPowerDerivation, E2, Matrix.of_apply]
  obtain ⟨j, hj⟩ := j
  have : C ((j : ℕ) : ℂ) * (C (1 : ℂ) + C 0 * X) * X ^ (j - 1) = C ((j : ℕ) : ℂ) * X ^ (j - 1) := by simp
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, this]
  simp only [map_zero, zero_mul, add_zero, mul_zero, zero_add, coeff_C_mul, coeff_X_pow]
  rcases j with _ | j
  · simp
  · simp [eq_comm]
theorem symPowerDerivation_zero (k : ℕ) : symPowerDerivation k 0 = 0 := by ext i j; simp [symPowerDerivation]
theorem sym_rel (k : ℕ) (g : Mat 2 ℂ) (ν : ℂ) (h : g 1 0 = 0) (h' : g 0 0 = ν * g 1 1) :
    symPowerMatrix k g * symPowerDerivation k E2 = ν • (symPowerDerivation k E2 * symPowerMatrix k g) := by
  ext i j
  have R : (symPowerDerivation k E2 * symPowerMatrix k g) i j =
      (derivative (C (g 0 0 ^ (k - j.val)) * (C (g 0 1) + C (g 1 1) * X) ^ j.val)).coeff i := by
    rw [coeff_derivative]
    simp only [Matrix.mul_apply, symPowerDerivation_nilpotent_apply, symPowerMatrix, Matrix.of_apply, h, map_zero, zero_mul, add_zero, ← C_pow]
    by_cases hi : i.val + 1 < k + 1
    · rw [sum_eq_single ⟨i.val + 1, hi⟩ (fun b _ hb => by rw [if_neg (fun e => hb (Fin.ext e)), zero_mul]) (by simp)]
      rw [if_pos rfl, mul_comm]; push_cast; rfl
    · rw [sum_eq_zero fun b _ => by rw [if_neg (by omega), zero_mul], coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt ((pow_deg _ _ _).trans_lt (by omega))]; simp
  rw [Matrix.smul_apply, R]
  simp only [Matrix.mul_apply, symPowerDerivation_nilpotent_apply, symPowerMatrix, Matrix.of_apply, h, map_zero, zero_mul, add_zero, ← C_pow]
  obtain ⟨j, hj⟩ := j
  rcases j with _ | j
  · simp [-map_pow]
  · rw [sum_eq_single ⟨j, by omega⟩ (fun b _ hb => by
      rw [if_neg (fun e => hb (Fin.ext (by simpa using e.symm))), mul_zero]) (by simp)]
    have : k - j = k - (j + 1) + 1 := by omega
    simp only [if_true, this, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow_succ,
      derivative_add, derivative_X, mul_one, coeff_C_mul, add_zero, coeff_mul_C, smul_eq_mul, mul_assoc]
    rw [pow_succ (g 0 0)]
    nth_rewrite 2 [h']
    push_cast; ring
end TotallyRealAndCMFunctoriality
end
end
section
open Finset Module
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions SymmetricPowerDeduction.Loc
theorem symPowerDerivation_degree_one (g : Mat 2 ℂ) : symPowerDerivation 1 g = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPowerDerivation, Polynomial.coeff_one, Polynomial.coeff_X]
theorem symPowerDerivation_pow_apply_eq_zero (k m : ℕ) : ∀ i j : Fin (k + 1), j.val < i.val + m → (symPowerDerivation k E2 ^ m) i j = 0 := by
  induction m with
  | zero => intro i j h; rw [pow_zero, Matrix.one_apply_ne (by rintro rfl; omega)]
  | succ m ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun l _ => ?_
    rw [symPowerDerivation_nilpotent_apply]
    split_ifs with e
    · rw [ih _ _ (by omega), zero_mul]
    · rw [mul_zero]
theorem symPowerDerivation_pow_succ_eq_zero (k : ℕ) : symPowerDerivation k E2 ^ (k + 1) = 0 := by
  ext i j; exact symPowerDerivation_pow_apply_eq_zero k _ i j (by omega)
theorem symPowerDerivation_single (k j : ℕ) (h : j + 1 < k + 1) :
    L (symPowerDerivation k E2) (Pi.single ⟨j + 1, h⟩ 1) = ((j + 1 : ℕ) : ℂ) • Pi.single (M := fun _ => ℂ) ⟨j, by omega⟩ 1 := by
  ext i
  simp [symPowerDerivation_nilpotent_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
theorem single_mem_range_symPowerDerivation_pow (k : ℕ) : ∀ (m j : ℕ) (h : j + m < k + 1),
    Pi.single (M := fun _ => ℂ) (⟨j, by omega⟩ : Fin (k + 1)) 1 ∈ LinearMap.range (L (symPowerDerivation k E2) ^ m) := by
  intro m
  induction m with
  | zero => intro j h; simp [End.one_eq_id]
  | succ m ih =>
    intro j h
    obtain ⟨u, hu⟩ := ih (j + 1) (by omega)
    refine ⟨((j + 1 : ℕ) : ℂ)⁻¹ • u, ?_⟩
    rw [pow_succ', End.mul_apply, map_smul, hu, map_smul, symPowerDerivation_single, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero), one_smul]
theorem symPowerDerivation_filtration_eq_span (k j : ℕ) (h : j ≤ k) :
    KerInfRangePow₂ (L (symPowerDerivation k E2)) j = Submodule.span ℂ {Pi.single (M := fun _ => ℂ) (0 : Fin (k + 1)) 1} := by
  refine le_antisymm (fun v hv => Submodule.mem_span_singleton.2 ⟨v 0, funext fun i => ?_⟩) ?_
  · obtain ⟨i, hi⟩ := i
    rcases i with _ | i
    · simp
    · have := congrFun (LinearMap.mem_ker.1 hv.1) ⟨i, by omega⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, symPowerDerivation_nilpotent_apply, Pi.zero_apply] at this
      rw [sum_eq_single ⟨i + 1, hi⟩ (fun b _ hb => by rw [if_neg (fun e => hb (Fin.ext e)), zero_mul])
        (by simp), if_pos rfl] at this
      rw [(mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 i.succ_ne_zero)]
      simp [Pi.single_apply, Fin.ext_iff]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨LinearMap.mem_ker.2 (by ext i; simp [symPowerDerivation_nilpotent_apply]), single_mem_range_symPowerDerivation_pow k j 0 (by omega)⟩
theorem primitiveTrace_symPowerMatrix (k j : ℕ) (g : Mat 2 ℂ) (h : g 1 0 = 0) (hj : j ≤ k) :
    pr (L (symPowerMatrix k g)) (L (symPowerDerivation k E2)) j = if j = k then g 0 0 ^ k else 0 := by
  have e : tO (L (symPowerMatrix k g)) (Submodule.span ℂ {Pi.single (M := fun _ => ℂ) (0 : Fin (k + 1)) 1}) = g 0 0 ^ k := by
    rw [traceOn_congr₂ (B := g 0 0 ^ k • (1 : End ℂ _)), traceOn_smul (fun v hv => hv), EquivariantJordanDecomposition.traceOn_one,
      finrank_span_singleton (by simp)]
    · simp
    · intro v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, map_smul]
      congr 1
      ext i
      have : symPowerMatrix k g i 0 = if i.val = 0 then g 0 0 ^ k else 0 := by
        simp only [symPowerMatrix, Matrix.of_apply, h, map_zero, zero_mul, add_zero, ← Polynomial.C_pow, Fin.val_zero,
          pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_C]
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply, this, LinearMap.smul_apply,
        End.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact if_congr (by rw [Fin.ext_iff]; rfl) rfl rfl
  rw [pr, symPowerDerivation_filtration_eq_span k j hj]
  split_ifs with c
  · subst c
    rw [e, KerInfRangePow₂, ← L_pow, symPowerDerivation_pow_succ_eq_zero]; simp [traceOn_bot]
  · rw [symPowerDerivation_filtration_eq_span k _ (by omega), sub_self]
variable {x : Pt}
theorem tri_of (V : WeilDeligneRep₂ x.k x.P ℂ 2) (h : V.N = E2) (w) :
    V.ρ w 1 0 = 0 ∧ V.ρ w 0 0 = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w * V.ρ w 1 1 := by
  have r := V.rel w
  rw [h] at r
  have a := congrFun (congrFun r 0) 0
  have b := congrFun (congrFun r 0) 1
  simp only [E2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at a b
  exact ⟨by simpa [nu_ne ℂ x] using a, by simpa using b⟩
def symPowerWeilDeligne (V : WeilDeligneRep₂ x.k x.P ℂ 2) (h : V.N = 0 ∨ V.N = E2) (k : ℕ) : WeilDeligneRep₂ x.k x.P ℂ (k + 1) where
  ρ := { toFun := fun w => symPowerMatrix k (V.ρ w)
         map_one' := by rw [map_one, symPowerMatrix_one]
         map_mul' := fun a b => by rw [map_mul, symPowerMatrix_mul] }
  N := symPowerDerivation k V.N
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => by
    show symPowerMatrix k (V.ρ g) = 1
    rw [h.2 g a b, symPowerMatrix_one]⟩
  nil := by
    rcases h with h | h <;> rw [h]
    · rw [symPowerDerivation_zero]; exact IsNilpotent.zero
    · exact ⟨_, symPowerDerivation_pow_succ_eq_zero k⟩
  rel := fun w => by
    rcases h with h | h
    · simp [h, symPowerDerivation_zero]
    · rw [h]; exact sym_rel k _ _ (tri_of V h w).1 (tri_of V h w).2
theorem symPowerWeilDeligne_one (V : WeilDeligneRep₂ x.k x.P ℂ 2) (h) : symPowerWeilDeligne V h 1 = V := by
  obtain ⟨ρ, N, _, _, _⟩ := V
  simp only [symPowerWeilDeligne, symPowerMatrix_degree_one, symPowerDerivation_degree_one]
  rfl
theorem exists_conj_eq_of_sq_eq_zero (N : Mat 2 ℂ) (h : N ^ 2 = 0) (h0 : N ≠ 0) : ∃ A B : Mat 2 ℂ, A * B = 1 ∧ B * N * A = E2 := by
  have e := fun i j => congrFun (congrFun h i) j
  have a := e 0 0; have b := e 0 1; have c := e 1 0; have d := e 1 1
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at a b c d
  by_cases q : N 0 1 = 0
  · have p : N 0 0 = 0 := by simpa [q] using a
    have s : N 1 1 = 0 := by simpa [q] using d
    have r : N 1 0 ≠ 0 := fun r => h0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [*])
    refine ⟨!![0, 1; N 1 0, 0], !![0, (N 1 0)⁻¹; 1, 0], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply, Matrix.vecMul, dotProduct, *]
  · have tr : N 0 0 + N 1 1 = 0 := mul_left_cancel₀ q (by linear_combination b)
    refine ⟨!![N 0 1, 0; N 1 1, 1], !![(N 0 1)⁻¹, 0; -N 1 1 * (N 0 1)⁻¹, 1], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, *]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [E2, Matrix.mul_apply, Matrix.vecMul, dotProduct, q]
      · field_simp; linear_combination tr
      · field_simp; linear_combination d - N 1 1 * tr
theorem normal (φ : Par x) (h : parameterDim φ = 2) :
    ∃ V : WeilDeligneRep₂ x.k x.P ℂ 2, V.IsFrobeniusSemisimple ∧ V.par = φ ∧ (V.N = 0 ∨ V.N = E2) := by
  obtain ⟨V, f, p⟩ : ∃ V : WeilDeligneRep₂ x.k x.P ℂ 2, V.IsFrobeniusSemisimple ∧ V.par = φ := by
    have := par_surj x φ
    rwa [h] at this
  by_cases h0 : V.N = 0
  · exact ⟨V, f, p, .inl h0⟩
  obtain ⟨A, B, h1, h2⟩ := exists_conj_eq_of_sq_eq_zero V.N (L_inj (by rw [L_pow, N_pow]; simp)) h0
  have h3 := mul_eq_one_comm.1 h1
  have c : ∀ Y : Mat 2 ℂ, A * (B * Y) = Y := fun Y => by rw [← mul_assoc, h1, one_mul]
  let V' : WeilDeligneRep₂ x.k x.P ℂ 2 :=
    { ρ := { toFun := fun w => B * V.ρ w * A
             map_one' := by simp [h3]
             map_mul' := fun a b => by simp [mul_assoc, c] }
      N := E2
      smooth := V.smooth.imp fun _ h => ⟨h.1, fun g a b => by simp [h.2 g a b, h3]⟩
      nil := ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> simp [E2, pow_two]⟩
      rel := fun w => by
        have := congrArg (fun Y => B * Y * A) (V.rel w)
        simpa [← h2, mul_assoc, c] using this }
  obtain ⟨V'', hf⟩ := exists_isFrobeniusSemisimplification V'
  refine ⟨V'', (isFrobeniusSemisimplification_spec hf).1, (par_ext (isFrobeniusSemisimplification_spec hf).2).trans ?_, .inr hf.1⟩
  rw [← p]
  refine (par_ext (prim_iso ⟨⟨B, A, h3, h1⟩, ?_, fun w => ?_⟩)).symm
  · show B * V.N = E2 * B
    rw [← h2, mul_assoc, h1, mul_one]
  · show B * V.ρ w = B * V.ρ w * A * B
    rw [mul_assoc _ A, h1, mul_one]
end TotallyRealAndCMFunctoriality
end
end
section
open Finset Module
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions SymmetricPowerDeduction.Loc
variable {x : Pt}
theorem Z_N0 {n} (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.N = 0) (t) (w : x.W) : Z x V.par t w = (V.ρ w).trace := by
  rw [WeilDeligneTheory.P.par_N0 V h, invariant_parameterOfCharacter weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩, ch, subgroupExtendByZero_coe]
theorem Z_E (V : WeilDeligneRep₂ x.k x.P ℂ 2) (h) (e : V.N = E2) (k t) (w : x.W) :
    Z x (symPowerWeilDeligne V h k).par t w = (V.ρ w 0 0 * nrm x.k x.P (-(1 / 2)) w) ^ k * sg k t := by
  rw [Z_par _ le_rfl, sum_range_succ, sum_eq_zero, zero_add, prim_eq, mul_pow, ← nrm_nat weil]
  · change pr (L (symPowerMatrix k (V.ρ w))) (L (symPowerDerivation k V.N)) k * _ * _ = _
    rw [e, primitiveTrace_symPowerMatrix _ _ _ (tri_of V e w).1 le_rfl, if_pos rfl]
    congr 3; ring
  · intro j hj
    rw [mem_range] at hj
    rw [prim_eq]
    change pr (L (symPowerMatrix k (V.ρ w))) (L (symPowerDerivation k V.N)) j * _ * _ = _
    rw [e, primitiveTrace_symPowerMatrix _ _ _ (tri_of V e w).1 hj.le, if_neg hj.ne]; simp
theorem c_sq (V : WeilDeligneRep₂ x.k x.P ℂ 2) (e : V.N = E2) (w : x.W) :
    (V.ρ w 0 0 * nrm x.k x.P (-(1 / 2)) w) ^ 2 = (V.ρ w).det := by
  have := nrm_neg x 1 w
  rw [mul_pow, ← nrm_nat weil, show ((2 : ℕ) : ℂ) * -(1 / 2) = -(1 : ℕ) by norm_num, this, Matrix.det_fin_two,
    (tri_of V e w).1, sq]
  nth_rewrite 2 [(tri_of V e w).2]
  have := nu_ne ℂ x (deg x.k x.P w)
  field_simp
  ring
theorem Z_sym (V : WeilDeligneRep₂ x.k x.P ℂ 2) (h) (t) (w : x.W) :
    ∃ a d, a * d = (V.ρ w).det ∧ ∀ k, Z x (symPowerWeilDeligne V h k).par t w = hs a d k := by
  rcases id h with e | e
  · obtain ⟨a, d, h1, -, h2⟩ := tr_sym (V.ρ w)
    exact ⟨a, d, h1, fun k => (Z_N0 _ (by show symPowerDerivation k V.N = 0; rw [e, symPowerDerivation_zero]) t w).trans (h2 k)⟩
  · refine ⟨(V.ρ w 0 0 * nrm x.k x.P (-(1 / 2)) w) * t, (V.ρ w 0 0 * nrm x.k x.P (-(1 / 2)) w) * (t⁻¹ : ℂˣ),
      by rw [mul_mul_mul_comm, ← sq, c_sq V e]; simp, fun k => ?_⟩
    rw [Z_E V h e, hs, sg, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [mul_pow _ (t : ℂ), mul_pow _ ((t⁻¹ : ℂˣ) : ℂ), mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (by omega)]
theorem Z_inv (V : WeilDeligneRep₂ x.k x.P ℂ 2) (h : V.N = 0 ∨ V.N = E2) (t) (w : x.W) :
    Z x V.par t (w⁻¹ : x.W) * (V.ρ w).det = Z x V.par t w := by
  have m : V.ρ w⁻¹ * V.ρ w = 1 := by rw [← map_mul]; simp
  have e := fun i j => congrFun (congrFun m i) j
  have a := e 0 0; have b := e 0 1; have c := e 1 0; have d := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at a b c d
  norm_num at a b c d
  rcases id h with e | e
  · rw [Z_N0 V e, Z_N0 V e, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    linear_combination V.ρ w 1 1 * a - V.ρ w 1 0 * b - V.ρ w 0 1 * c + V.ρ w 0 0 * d
  · have z := Z_E V h e 1 t
    rw [symPowerWeilDeligne_one] at z
    rw [z, z, ← c_sq V e]
    have n : nrm x.k x.P (-(1 / 2)) (w⁻¹ : x.W) * nrm x.k x.P (-(1 / 2)) w = 1 :=
      ((weilNormHom weil x (-(1 / 2))).map_mul w⁻¹ w).symm.trans (by simp)
    rw [(tri_of V e w).1, mul_zero, add_zero] at a
    linear_combination (V.ρ w 0 0 * nrm x.k x.P (-(1 / 2)) w * sg 1 t) *
      (nrm x.k x.P (-(1 / 2)) (w⁻¹ : x.W) * nrm x.k x.P (-(1 / 2)) w * a + n)
def IsDet (x : Pt) (φ ω : Par x) : Prop := ∀ σ : x.W →* Mat 2 ℂ, Smooth σ → ch σ = chP x φ →
  ∀ t (w : x.W), Z x ω t w = (σ w).det
theorem parameter_ext_of_forall_eq {φ ψ : Par x} (h : ∀ t (w : x.W), Z x φ t w = Z x ψ t w) : φ = ψ := Z_inj weil x (by
  funext t g
  by_cases hg : g ∈ x.W
  · exact h t ⟨g, hg⟩
  · rw [Z_not _ _ _ hg, Z_not _ _ _ hg])
theorem dual_det {φ ω : Par x} (h : parameterDim φ = 2) (d : IsDet x φ ω) : tenP (dualP φ) ω = φ := by
  obtain ⟨V, -, rfl, hV⟩ := normal φ h
  refine parameter_ext_of_forall_eq fun t w => ?_
  rw [z_tenP weil, Z_dual weil, d V.ρ V.smooth (character_par V).symm]
  exact Z_inv V hV t w
theorem isSymPowerFinitePlace_of_recurrence (x : Pt) (φ ω : Par x) (ψ : ℕ → Par x) (h : parameterDim φ = 2) (d : IsDet x φ ω)
    (h0 : ψ 0 = {((locOf x).one, 0)}) (h1 : ψ 1 = φ)
    (hr : ∀ k, tenP φ (ψ (k + 1)) = ψ (k + 2) + tenP (ψ k) ω) (k : ℕ) : IsSymPowerFinitePlace x k φ (ψ k) := by
  obtain ⟨V, f, p, hV⟩ := normal φ h
  refine ⟨V, symPowerWeilDeligne V hV k, f, p, fun _ => rfl, rfl, parameter_ext_of_forall_eq fun t w => ?_⟩
  obtain ⟨a, b, e1, e2⟩ := Z_sym V hV t w
  have e3 := e2 1
  rw [symPowerWeilDeligne_one, p] at e3
  have e4 := d V.ρ V.smooth (p ▸ (character_par V).symm) t w
  have : ∀ k, Z x (ψ k) t w = hs a b k ∧ Z x (ψ (k + 1)) t w = hs a b (k + 1) := fun k => by
    induction k with
    | zero => exact ⟨by rw [h0, AutomorphicRepresentationsGL.Z_one x t w.2]; simp [hs], by rw [h1, e3]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have r := congrArg (fun y => Z x y t w) (hr k)
      simp only [map_add, Pi.add_apply, z_tenP weil] at r
      rw [ih.1, ih.2, e3, e4, ← e1, hs_succ a b 0] at r
      have := hs_rec a b k
      simp only [hs, zero_add, range_one, sum_singleton, Nat.sub_self, pow_zero, mul_one, pow_one] at r this ⊢
      linear_combination this - r
  rw [e2, (this k).1]
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField Filter
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open WeilDeligneTheory AutomorphicRepresentationsGL CharactersWithLocalConditions SymmetricPowerDeduction.Loc
theorem In.ax (I : In) : AutomorphicLFunctionHypotheses := ⟨I.A.O.weilGroupTheorems_of_hypotheses, I.A.B, I.A.G, I.A.X.K.parOps⟩
theorem cc_unitary {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {ω : Hecke K}
    (u : π.Unitary) (h : π.IsCC ω) : ω.cusp.Unitary := by
  obtain ⟨s, h1, h2⟩ := u
  obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
  exact ⟨s, h1, ω.cen fun t => mul_right_cancel₀ h0 ((h φ hφ _ g).symm.trans (h2 φ hφ t g))⟩
theorem cc_det (A : AutomorphicLFunctionHypotheses) (x : Pt) (π : Cusp x.k (Fin 2)) {ω} (h : π.IsCC ω) :
    IsDet x (π.par x) (ω.cusp.par x) := fun σ s e t w => by
  have L := A.B.locF _ 2 π x.v
  rw [char_par A.W A.B A.G A.O x ω, Z_parQ A.W x ((A.B.abs _).2 ω |>.2 x.v).1]
  exact ((A.G.recs.1 x).cc _ _ _ _ σ L.1.1 (L.2.2.2.2.2.1 ω h) s e w).symm
theorem cc_sign (B : Bas) {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) {ω : Hecke K}
    (h : π.IsCC ω) (w) : SymmetricPowerDeduction.detSign (ω.cusp.parR w) = SymmetricPowerDeduction.detSign (π.parR w) := by
  have a := ((B.locInf _ _ π).1 w).2.2.2.2 _ h
  have b := ((B.locInf _ _ ω.cusp).1 w).2.2.2.2 _ (Cusp.IsChar.isCentralCharacter_of_isChar (π := ω.cusp) (χ := ω) rfl)
  rw [a] at b
  generalize SymmetricPowerDeduction.detSign (π.parR w) = d at b
  generalize SymmetricPowerDeduction.detSign (ω.cusp.parR w) = d' at b
  fin_cases d <;> fin_cases d'
  · rfl
  · have : (-1 : ℂ) ^ 0 = (-1) ^ 1 := b
    norm_num at this
  · have : (-1 : ℂ) ^ 1 = (-1) ^ 0 := b
    norm_num at this
  · rfl
theorem exists_centralCharacter₂ (I : In) (K : SymmetricPowerDeduction.TotallyRealSubfield) (π : UC K.K) (h : π.1.1 = 2) : ∃ ω : UC K.K, ω.1.1 = 1 ∧
    π.dual.tw ω = π ∧ (∀ v, IsDet (pt K v) (π.par (.inl v)) (ω.par (.inl v))) ∧
    ∀ w, SymmetricPowerDeduction.detSign (ω.par (.inr w)) = SymmetricPowerDeduction.detSign (π.par (.inr w)) := by
  obtain ⟨⟨n, π⟩, hn, u⟩ := π
  obtain rfl : n = 2 := h
  obtain ⟨ω, hω⟩ := π.exists_cc
  have d := fun v => cc_det I.ax (pt K v) π hω
  refine ⟨⟨⟨1, ω.cusp⟩, one_pos, cc_unitary u hω⟩, rfl, ?_, d, fun w => cc_sign I.A.B π hω _⟩
  have := I.A.af.smo (K := K) {(UC.tw (UC.dual ⟨⟨2, π⟩, hn, u⟩) ⟨⟨1, ω.cusp⟩, one_pos, cc_unitary u hω⟩, 0)}
    {(⟨⟨2, π⟩, hn, u⟩, 0)} (Eventually.of_forall fun v => ?_)
  · exact (Prod.mk.inj (Multiset.singleton_inj.1 this)).1
  · simp only [SymmetricPowerDeduction.AutomorphicData.isobaricParameter, Multiset.singleton_bind]
    congr 1
    refine (I.ax.par_tw (K := K) (UC.dual ⟨⟨2, π⟩, hn, u⟩) ⟨⟨1, ω.cusp⟩, one_pos, cc_unitary u hω⟩ rfl
      (.inl v)).trans ?_
    rw [I.ax.par_dual]
    exact dual_det (I.ax.par_dim ⟨⟨2, π⟩, hn, u⟩ (.inl v)) (d v)
def RealSymPowerShape : Prop := ∀ (φ ω : locR.Par) (ψ : ℕ → locR.Par),
  parameterDim (l := locR) φ = 2 → parameterDim (l := locR) ω = 1 → tenP (l := locR) (dualP (l := locR) φ) ω = φ →
  SymmetricPowerDeduction.detSign ω = SymmetricPowerDeduction.detSign φ → ψ 0 = {(.inl (false, 0), 0)} → ψ 1 = φ →
  (∀ k, tenP (l := locR) φ (ψ (k + 1)) = ψ (k + 2) + tenP (l := locR) (ψ k) ω) → ∀ k, IsSymPowerRealPlace k φ (ψ k)
theorem c4_of (I : In) (R : RealSymPowerShape) : SymmetricPowerFunctorialityGL2 := by
  intro F _ tr π h k
  let K : SymmetricPowerDeduction.TotallyRealSubfield := ⟨F, inferInstance, tr⟩
  obtain ⟨ω, r, e, d, s⟩ := exists_centralCharacter₂ I K π h
  obtain ⟨V, u, h0, h1, hr⟩ := SymmetricPowerDeduction.main_C4 I.H K π ω h r e
  refine ⟨V k, (u k).1, fun v => ?_, fun w => ?_⟩
  · exact isSymPowerFinitePlace_of_recurrence (pt K v) _ _ (fun k => SymmetricPowerDeduction.AutomorphicData.isobaricParameter (V k) (.inl v)) ((I.ax.par_dim (K := K) π (.inl v)).trans h)
      (d v) ((congrFun h0 _).trans (I.ax.par_one (K := K) (.inl v))) (congrFun h1 _)
      (fun k => congrFun (hr k) (.inl v)) k
  · refine R _ (UC.par (K := K) ω (.inr w.1)) (fun k => SymmetricPowerDeduction.AutomorphicData.isobaricParameter (V k) (.inr w.1))
      ((I.ax.par_dim (K := K) π (.inr w.1)).trans h) ((I.ax.par_dim (K := K) ω (.inr w.1)).trans r) ?_ (s w.1)
      ((congrFun h0 _).trans (I.ax.par_one (K := K) (.inr w.1))) (congrFun h1 _)
      (fun k => congrFun (hr k) (.inr w.1)) k
    have := I.ax.par_tw (K := K) π.dual ω r (.inr w.1)
    rw [e, I.ax.par_dual] at this
    exact this.symm
end TotallyRealAndCMFunctoriality
end
end
section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open WeilDeligneTheory SymmetricPowerDeduction SymmetricPowerDeduction.Loc
namespace RealParameterComparison
abbrev M : Type := Multiset (RI × ℝ)
abbrev tn (a b : M) : M := tenP (l := locR) a b
lemma tn_add_left₂ (a b c : M) : tn (a + b) c = tn a c + tn b c := Multiset.add_bind ..
lemma tn_add_right₂ (a b c : M) : tn a (b + c) = tn a b + tn a c := by
  simp only [tn, tenP, Multiset.add_bind, Multiset.bind_add]
lemma tn_zero_right₂ (a : M) : tn a 0 = 0 := by simp [tn, tenP]
lemma tn_zero_left₂ (a : M) : tn 0 a = 0 := by simp [tn, tenP]
lemma tn_singleton_singleton (a b : RI × ℝ) : tn {a} {b} = (RI.realWeilTensorDecomposition a.1 b.1).map fun c => (c, a.2 + b.2) := by
  simp [tn, tenP, locR]
lemma uniq {φ ω : M} {ψ ψ' : ℕ → M} (h0 : ψ 0 = ψ' 0) (h1 : ψ 1 = ψ' 1)
    (h : ∀ k, tn φ (ψ (k + 1)) = ψ (k + 2) + tn (ψ k) ω)
    (h' : ∀ k, tn φ (ψ' (k + 1)) = ψ' (k + 2) + tn (ψ' k) ω) (k : ℕ) : ψ k = ψ' k := by
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k a b =>
    have := h k
    rw [a, b, h' k] at this
    exact (add_right_cancel this).symm
lemma dim_pos (a : RI) : 0 < a.dim := by rcases a with a | a <;> simp [RI.dim]
lemma dim0 {φ : M} (h : parameterDim (l := locR) φ = 0) : φ = 0 := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ _ => have := dim_pos a.1; simp [parameterDim, locR] at h; omega
lemma dim_cons (a : RI × ℝ) (φ : M) : parameterDim (l := locR) (a ::ₘ φ) = a.1.dim + parameterDim (l := locR) φ := by
  simp [parameterDim, locR]
lemma param_of_dim_one {φ : M} (h : parameterDim (l := locR) φ = 1) : ∃ e t x, φ = {(.inl (e, t), x)} := by
  induction φ using Multiset.induction_on with
  | empty => simp [parameterDim] at h
  | cons a φ _ =>
    rw [dim_cons] at h
    obtain ⟨⟨e, t⟩ | a, x⟩ := a
    · rw [dim0 (φ := φ) (by simpa [RI.dim] using h)]; exact ⟨e, t, x, rfl⟩
    · simp [RI.dim] at h; omega
lemma param_of_dim_two {φ : M} (h : parameterDim (l := locR) φ = 2) : (∃ e t x e' t' x', φ = {(.inl (e, t), x), (.inl (e', t'), x')}) ∨
    ∃ m t x, φ = {(.inr (m, t), x)} := by
  induction φ using Multiset.induction_on with
  | empty => simp [parameterDim] at h
  | cons a φ _ =>
    rw [dim_cons] at h
    obtain ⟨⟨e, t⟩ | ⟨m, t⟩, x⟩ := a
    · obtain ⟨e', t', x', rfl⟩ := param_of_dim_one (φ := φ) (by simp [RI.dim] at h; omega)
      exact .inl ⟨e, t, x, e', t', x', rfl⟩
    · rw [dim0 (φ := φ) (by simpa [RI.dim] using h)]; exact .inr ⟨m, t, x, rfl⟩
section split
variable (e e' : Bool) (t t' x x' : ℝ)
def c (a b : ℕ) : RI × ℝ := (.inl (decide (Odd (a * e.toNat + b * e'.toNat)), a * t + b * t'), a * x + b * x')
lemma c_mul (a b a' b' : ℕ) : tn {c e e' t t' x x' a b} {c e e' t t' x x' a' b'} =
    {c e e' t t' x x' (a + a') (b + b')} := by
  rw [tn_singleton_singleton]
  simp only [c, RI.realWeilTensorDecomposition, Multiset.map_singleton, Multiset.singleton_inj, Prod.mk.injEq, Sum.inl.injEq]
  refine ⟨⟨?_, by push_cast; ring⟩, by push_cast; ring⟩
  rw [show (a + a') * e.toNat + (b + b') * e'.toNat = (a * e.toNat + b * e'.toNat) + (a' * e.toNat + b' * e'.toNat) by ring]
  generalize a * e.toNat + b * e'.toNat = p, a' * e.toNat + b' * e'.toNat = q
  rcases Nat.even_or_odd p with h | h <;> rcases Nat.even_or_odd q with h' | h' <;>
    simp [Nat.odd_add, h, h', Nat.not_odd_iff_even.2, Nat.not_even_iff_odd.2]
lemma tn_sum_range_right (a : M) (n : ℕ) (f : ℕ → M) : tn a (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, tn a (f j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, tn_add_right₂, ih]
lemma tn_sum_range_left (a : M) (n : ℕ) (f : ℕ → M) : tn (∑ j ∈ Finset.range n, f j) a = ∑ j ∈ Finset.range n, tn (f j) a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, tn_add_left₂, ih]
lemma sum_sing (n : ℕ) (f : ℕ → RI × ℝ) : ∑ j ∈ Finset.range n, ({f j} : M) = (Multiset.range n).map f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Multiset.range_succ, Multiset.map_cons, add_comm, Multiset.singleton_add]
def S (k : ℕ) : M := ∑ j ∈ Finset.range (k + 1), {c e e' t t' x x' (k - j) j}
lemma S_rec (k : ℕ) : tn ({c e e' t t' x x' 1 0} + {c e e' t t' x x' 0 1}) (S e e' t t' x x' (k + 1)) =
    S e e' t t' x x' (k + 2) + tn (S e e' t t' x x' k) {c e e' t t' x x' 1 1} := by
  rw [tn_add_left₂, S, S, S, tn_sum_range_right, tn_sum_range_right, tn_sum_range_left]
  simp only [c_mul]
  rw [Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ (fun j => ({c e e' t t' x x' (0 + (k + 1 - j)) (1 + j)} : M)),
    add_assoc (∑ j ∈ Finset.range (k + 2), _), add_comm ({c e e' t t' x x' (k + 2 - (k + 2)) (k + 2)} : M)]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj; congr 2 <;> omega
  · congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj; congr 2 <;> omega
    · congr 2 <;> omega
end split
section disc
variable (m : ℕ+)
def E (n : ℕ) (s y : ℝ) : M := (RI.D (m * n) s).map fun c => (c, y)
lemma E_pos (n : ℕ) (s y : ℝ) : E m (n + 1) s y = {(.inr (m * n.succPNat, s), y)} := by
  rw [E, RI.D, dif_pos (by positivity)]; rfl
lemma tE (n : ℕ) (t x s y : ℝ) : tn {(.inr (m, t), x)} (E m (n + 1) s y) =
    E m (n + 2) (t + s) (x + y) + E m n (t + s) (x + y) := by
  rw [E_pos, tn_singleton_singleton, E, E, ← Multiset.map_add]
  simp only [RI.realWeilTensorDecomposition, PNat.mul_coe, Nat.succPNat_coe]
  congr 3
  · rw [Nat.succ_eq_add_one]; ring
  · rw [Nat.succ_eq_add_one, ← Int.natAbs_neg, show -(((m : ℕ) : ℤ) - (((m : ℕ) * (n + 1) : ℕ) : ℤ)) = (((m : ℕ) * n : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_natCast]
lemma oE (n : ℕ) (b : Bool) (t x s y : ℝ) : tn (E m (n + 1) s y) {(.inl (b, t), x)} = E m (n + 1) (s + t) (y + x) := by
  rw [E_pos, E_pos, tn_singleton_singleton]; rfl
def A : ℕ → ℝ → ℝ → M
  | 0, _, _ => 0
  | 1, s, y => E m 1 s y
  | k + 2, s, y => E m (k + 2) s y + A k s y
lemma A_eq (k : ℕ) (s y : ℝ) : A m k s y = ∑ j ∈ Finset.range ((k + 1) / 2), E m (k - 2 * j) s y := by
  induction k using Nat.twoStepInduction with
  | zero => simp [A]
  | one => simp [A]
  | more k a _ =>
    rw [A, a, show (k + 2 + 1) / 2 = (k + 1) / 2 + 1 by omega, Finset.sum_range_succ', add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by congr 1; omega
lemma twist_archimedeanParameter_by_character (k : ℕ) (b : Bool) (t x s y : ℝ) : tn (A m k s y) {(.inl (b, t), x)} = A m k (s + t) (y + x) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [A]
  | one => exact oE ..
  | more k a _ => rw [A, A, tn_add_left₂, a, oE]
lemma tA (k : ℕ) (t x s y : ℝ) : tn {(.inr (m, t), x)} (A m (k + 1) s y) + (if Even k then 0 else E m 1 (t + s) (x + y)) =
    A m (k + 2) (t + s) (x + y) + A m k (t + s) (x + y) + if Even k then E m 0 (t + s) (x + y) else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [A, tE]
  | one => simp [A, tE]
  | more k a _ =>
    have p : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
    rw [show k + 2 + 1 = (k + 1) + 2 from rfl, A, tn_add_right₂, show k + 1 + 2 = (k + 2) + 1 from rfl, tE, add_assoc]
    simp only [p]
    rw [a, show A m (k + 2 + 2) _ _ = E m (k + 2 + 2) _ _ + A m (k + 2) _ _ from rfl,
      show A m (k + 2) _ _ = E m (k + 2) _ _ + A m k _ _ from rfl]
    abel
def T (t x : ℝ) (k : ℕ) : M := A m k (k * t) (k * x) +
  if Even k then {(.inl (decide (Odd (m * (k / 2))), k * t), k * x)} else 0
lemma T_rec (t x : ℝ) (k : ℕ) : tn {(.inr (m, t), x)} (T m t x (k + 1)) =
    T m t x (k + 2) + tn (T m t x k) {(.inl (decide (Odd ((m : ℕ) + 1)), 2 * t), 2 * x)} := by
  have h := tA m k t x (((k + 1 : ℕ) : ℝ) * t) (((k + 1 : ℕ) : ℝ) * x)
  have e1 : ∀ t : ℝ, t + ((k + 1 : ℕ) : ℝ) * t = ((k + 2 : ℕ) : ℝ) * t := fun t => by push_cast; ring
  have e2 : ∀ t : ℝ, (k : ℝ) * t + 2 * t = ((k + 2 : ℕ) : ℝ) * t := fun t => by push_cast; ring
  have p : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
  rw [T, T, T, tn_add_right₂, tn_add_left₂, twist_archimedeanParameter_by_character, e2, e2]
  rw [e1, e1] at h
  simp only [p, Nat.even_add_one]
  by_cases q : Even k
  · simp only [q, if_true, not_true, if_false, tn_zero_right₂] at h ⊢
    rw [h, tn_singleton_singleton]
    simp only [RI.realWeilTensorDecomposition, Multiset.map_singleton, e2]
    rw [add_add_add_comm]
    congr 1
    rw [show (k + 2) / 2 = k / 2 + 1 by omega, mul_add, mul_one]
    generalize (m : ℕ) * (k / 2) = a
    rcases Nat.even_or_odd a with h | h <;> rcases Nat.even_or_odd (m : ℕ) with h' | h' <;>
      simp [E, RI.D, Nat.odd_add, h, h', Nat.not_odd_iff_even.2, Nat.not_even_iff_odd.2] <;>
      exact Multiset.pair_comm ..
  · simp only [q, if_true, not_false_iff, if_false, tn_zero_left₂, add_zero] at h ⊢
    rw [← h, tn_singleton_singleton, E_pos]
    simp only [RI.realWeilTensorDecomposition, Multiset.map_singleton, e1]
    simp
    rfl
end disc
end RealParameterComparison
open RealParameterComparison in
theorem real_symPower_of_recurrence (φ ω : Multiset (SymmetricPowerDeduction.RI × ℝ)) (ψ : ℕ → Multiset (SymmetricPowerDeduction.RI × ℝ)) (h2 : parameterDim (l := locR) φ = 2)
    (h1 : parameterDim (l := locR) ω = 1) (hd : tenP (l := locR) (dualP (l := locR) φ) ω = φ)
    (hs : SymmetricPowerDeduction.detSign ω = SymmetricPowerDeduction.detSign φ) (h0 : ψ 0 = {(.inl (false, 0), 0)}) (h1' : ψ 1 = φ)
    (hr : ∀ k, tn φ (ψ (k + 1)) = ψ (k + 2) + tn (ψ k) ω) (k : ℕ) :
    IsSymPowerRealPlace k φ (ψ k) := by
  obtain ⟨b, s, y, rfl⟩ := param_of_dim_one h1
  rcases param_of_dim_two h2 with ⟨e, t, x, e', t', x', rfl⟩ | ⟨m, t, x, hφ⟩
  · have a1 := congrArg (fun z : M => (z.map fun a => a.2).sum) hd
    have a2 := congrArg (fun z : M => (z.map fun a => Sum.elim (·.2) (·.2) a.1).sum) hd
    simp [tenP, dualP, locR, RI.realWeilTensorDecomposition, RI.dual] at a1 a2
    have w : ({(.inl (b, s), y)} : M) = {c e e' t t' x x' 1 1} := by
      simp only [c, Multiset.singleton_inj, Prod.mk.injEq, Sum.inl.injEq]
      refine ⟨⟨?_, by push_cast; linarith⟩, by push_cast; linarith⟩
      revert hs; cases b <;> cases e <;> cases e' <;> simp [detSign] <;> decide
    have w' : ({(.inl (e, t), x), (.inl (e', t'), x')} : M) = {c e e' t t' x x' 1 0} + {c e e' t t' x x' 0 1} := by
      cases e <;> cases e' <;> simp [c]
    refine .inl ⟨e, e', t, t', x, x', rfl, ?_⟩
    rw [w, w'] at hr
    rw [uniq (ψ' := S e e' t t' x x') (by simp [h0, S, c]) (by rw [h1', w']; simp [S, Finset.sum_range_succ]) hr
      (S_rec e e' t t' x x') k, S, sum_sing]
    refine Multiset.map_congr rfl fun j hj => ?_
    rw [c, Nat.cast_sub (Nat.lt_succ_iff.1 (Multiset.mem_range.1 hj))]
  · subst hφ
    simp [tenP, dualP, locR, RI.realWeilTensorDecomposition, RI.dual] at hd
    have w : ({(.inl (b, s), y)} : M) = {(.inl (decide (Odd ((m : ℕ) + 1)), 2 * t), 2 * x)} := by
      simp only [Multiset.singleton_inj, Prod.mk.injEq, Sum.inl.injEq]
      refine ⟨⟨?_, by linarith [hd.1]⟩, by linarith [hd.2]⟩
      have : ((b.toNat : ℕ) : ZMod 2) = ((m : ℕ) + 1 : ℕ) := by simpa [detSign] using hs
      rw [ZMod.natCast_eq_natCast_iff'] at this
      cases b <;> simp [Nat.odd_iff] at this ⊢ <;> omega
    refine .inr ⟨m, t, x, rfl, ?_⟩
    rw [w] at hr
    rw [uniq (ψ' := T m t x) (by simp [h0, T, A]) (by rw [h1']; simp [T, A, E_pos m 0]; rfl) hr (T_rec m t x) k,
      T, A_eq, Multiset.map_add, Multiset.map_bind]
    congr 1
    split_ifs <;> rfl
end TotallyRealAndCMFunctoriality
end
end
section
namespace TotallyRealAndCMFunctoriality
theorem c4 (I : In) : SymmetricPowerFunctorialityGL2 := c4_of I real_symPower_of_recurrence
end TotallyRealAndCMFunctoriality
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
abbrev Br.nf (F : Fld) [NumberField F] [IsTotallyReal F] : SymmetricPowerDeduction.TotallyRealSubfield := ⟨F, inferInstance, inferInstance⟩
theorem primeRankGaloisRepresentations₂ (I : In) : PrimeRankGaloisRepresentations := by
  intro m F K _ tF _ tK τ hm ho h ra sd hi
  obtain ⟨⟨⟨k, fd, τK⟩, ra'⟩, s, e⟩ := I.B9 m hm (by rintro rfl; revert ho; decide) F K
    ⟨⟨F, inferInstance, τ⟩, ra⟩ h ⟨inferInstance, tK⟩
    ((sd_iff I.A.X.K).2 ⟨⟨inferInstance, tF⟩, rfl, tF, ra, sd⟩) hi
  obtain ⟨-, hk, -, h'⟩ := (sd_iff I.A.X.K).1 s
  obtain rfl : k = K := hk
  exact ⟨τK, h'.1, h'.2, fun l _ ι => (e l ι).symm⟩
namespace Br
theorem realParam_eq {E : SymmetricPowerDeduction.TotallyRealSubfield} (φ : W0.Fam E) (v) : SymmetricPowerDeduction.AutomorphicData.reP φ v = φ (.inr v) := Multiset.map_id' _
section
variable {F : Fld} [NumberField F] [IsTotallyReal F]
omit [NumberField F] in
theorem no_complexPlace (w : CP F) : False :=
  absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)
theorem tempered_of_temperedAt (π : UC F) (h : ∀ v, SymmetricPowerDeduction.AutomorphicData.IsTemperedAt (W := W0) (K := nf F) π v) : Tempered π :=
  ⟨fun v => h (.inl v), fun w => h (.inr w.1), fun w => (no_complexPlace w).elim⟩
end
end Br
open Br
theorem c3a (I : In) : RamanujanRankLeFive := fun F _ _ π h => tempered_of_temperedAt π (SymmetricPowerDeduction.main_C3 I.H (nf F) π h)
theorem c3c (I : In) : TemperedOfUnitarySupportAtOnePlace := fun F _ _ π h => by
  have p := SymmetricPowerDeduction.main_temperedAECriterion I.H (nf F) π
  have t : SymmetricPowerDeduction.AutomorphicData.TemperedAlmostEverywhere (W := W0) (K := nf F) π := p.1 (.inr (h.imp id fun ⟨w, hw⟩ => ⟨w.1, by
    rw [realParam_eq]; exact hw⟩))
  refine tempered_of_temperedAt π fun v => ?_
  rcases v with v | v
  exacts [p.2 t v, SymmetricPowerDeduction.main_archimedeanTemperedOfTemperedAE I.H (nf F) π t v]
theorem c2 (I : In) : C2 := fun F _ _ π₁ π₂ => by
  obtain ⟨S, r, w, u, -⟩ := SymmetricPowerDeduction.main_weakTensorProductTransfer I.H (nf F) π₁ π₂
  refine ⟨S, r, fun v => (w v).1, fun h => ?_⟩
  obtain ⟨S', -, e⟩ := SymmetricPowerDeduction.main_C2 I.H (nf F) π₁ π₂ h
  obtain rfl : S = S' := I.H.af.smo S S' (.of_forall fun v => by rw [(w v).2.2 (u h), e])
  exact ⟨u h, fun v => congrFun e (.inl v), fun v => congrFun e (.inr v.1)⟩
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
theorem towerUp {Q : Fld → Prop} {F' : Fld} : ∀ (N : ℕ) (F : Fld), ((Gal F').subgroupOf (Gal F)).index = N →
    SolStep F F' → (∀ d F₁ F₂, F ≤ F₁ → F₂ ≤ F' → IsCyclicPrimeDegreeExtension d F₁ F₂ → (Q F₂ → Q F₁)) → (Q F' → Q F) := fun N => by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F hN S h
  obtain ⟨le, fd, nm, sol⟩ := S
  have := finiteIndex_gal_of_finiteDimensional F'
  by_cases c : Nontrivial (Gal F ⧸ (Gal F').subgroupOf (Gal F))
  swap
  · have : (Gal F').subgroupOf (Gal F) = ⊤ := by simpa [QuotientGroup.nontrivial_iff] using c
    rw [le_antisymm le fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (Subgroup.subgroupOf_eq_top.1 this hg) a ha]
    exact id
  obtain ⟨d, f, s, hd, hs⟩ := ex_zmod (Γ := Gal F ⧸ (Gal F').subgroupOf (Gal F))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  let x := f.comp (QuotientGroup.mk' _)
  let H : Subgroup G := x.ker.map (Gal F).subtype
  have l1 : Gal F' ≤ H := fun g hg => ⟨⟨g, gal_anti le hg⟩, by
    show f _ = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := (Gal F').subgroupOf (Gal F)) _).2 hg, map_one], rfl⟩
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono l1 (isOpen_Gal F')
  let k : Fld := IntermediateField.fixedField H
  have e : Gal k = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have l2 : Gal k ≤ Gal F := e ▸ Subgroup.map_subtype_le _
  have a1 : F ≤ k := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) a ha
  have a2 : k ≤ F' := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (e ▸ l1 hg) a ha
  have mk : ∀ g : Gal F, x g = 1 ↔ (g : G) ∈ Gal k := fun g => by
    rw [e]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  have : Fact d.Prime := ⟨hd⟩
  refine (h d F k le_rfl a2 ⟨hd, a1, R.ext1 x, s, fun a ha b hb => by
    rw [R.ext1_mem _ ha, R.ext1_mem _ hb, R.ext1_mem _ (mul_mem ha hb), ← map_mul]; rfl,
    fun g hg => by rw [R.ext1_mem _ hg, mk], s.2, (R.ext1_coe _ _).trans hs⟩) ∘
    (ih _ ?_ k rfl ?_ fun d F₁ F₂ a => h d F₁ F₂ (a1.trans a))
  · rw [← hN]
    have m := Subgroup.relIndex_mul_relIndex (Gal F') (Gal k) (Gal F) (gal_anti a2) l2
    have i0 : (Gal F').relIndex (Gal F) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have i1 : (Gal k).relIndex (Gal F) ≠ 1 := fun h => by
      have := (mk s).2 (Subgroup.relIndex_eq_one.1 h s.2)
      exact one_ne_zero (α := ZMod d) (hs.symm.trans this)
    show (Gal F').relIndex (Gal k) < (Gal F').relIndex (Gal F)
    rw [← m] at i0 ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0))
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨right_ne_zero_of_mul i0, i1⟩)
  · obtain ⟨m, hm⟩ := sol
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hm
    exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨a2, fun g hg a ha => nm.conj_mem ⟨a, gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
      fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
theorem solStep_mid {F K L : Fld} (a : F ≤ K) (b : K ≤ L) (S : SolStep F L) : SolStep K L := by
  obtain ⟨le, fd, nm, ⟨m, hm⟩⟩ := S
  have l2 := gal_anti a
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hm
  exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨b, fun g hg a ha => nm.conj_mem ⟨a, gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
    fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
theorem restrict_irreducible_ne_zero (W : WeilGroupTheorems) {x y : Pt} (le : x.IsLocalExtension y) (a : IrrF x) : restrictIndecomposable x y 1 a ≠ 0 := fun h => by
  have := dim_restrictParameter W.weil (x := x) (y := y) (s := 1) ⟨le.1, one_mem _, by simp [le.2]⟩ {(a, 0)}
  rw [restrictParameter₂, Multiset.singleton_bind, h] at this
  have p := (W.laws x).dim_pos a
  simp [parameterDim] at this
  omega
theorem emb_ext {k k' : Type} [Field k] [Field k'] [NumberField k] [NumberField k'] (f : k →+* k')
    (φ : k →+* ℂ) : ∃ ψ : k' →+* ℂ, ψ.comp f = φ := by
  let _ := f.toAlgebra
  let _ := φ.toAlgebra
  have : IsScalarTower ℚ k k' := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic k k' := .tower_top (K := ℚ) _
  exact ⟨(IsAlgClosed.lift (R := k) (S := k') (M := ℂ)).toRingHom,
    RingHom.ext (IsAlgClosed.lift (R := k) (S := k') (M := ℂ)).commutes⟩
theorem tempered_of_sLift_of_tempered (I : In) {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (π : UC k) {m r : ℕ}
    {Pi : Fin r → Cusp k' (Fin m)} (hm : 0 < m) (u : ∀ j, (Pi j).Unitary) (s : IsStrongLifting h π.1.2 Pi)
    (t : ∀ j, Tempered (⟨⟨m, Pi j⟩, hm, u j⟩ : UC k')) : Tempered π := by
  have t := fun j => (tempered_iff_finite_and_infinite I _).1 (t j)
  refine (tempered_iff_finite_and_infinite I _).2 ⟨fun P hP a ha => ?_, fun φ a ha => ?_⟩
  · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero
      (restrict_irreducible_ne_zero I.A.O.weilGroupTheorems_of_hypotheses (x := ptk k P hP) (y := ptk k' P hP) ⟨h, rfl⟩ a.1)
    have : (c, a.2) ∈ resP (ptk k P hP) (ptk k' P hP) 1 (π.1.2.par (ptk k P hP)) :=
      Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [s.1 P hP] at this
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 this
    exact (t j).1 P hP _ hj
  · obtain ⟨ψ, rfl⟩ := emb_ext (incl h) φ
    rw [s.2.1 ψ] at ha
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 ha
    exact (t j).2 ψ _ hj
theorem up_step (I : In) {k k' : Fld} [NumberField k] [NumberField k'] {d a : ℕ} (p : IsCyclicPrimeDegreeExtension d k k')
    (H : ∀ π : UC k', π.1.1 ≤ a → Tempered π) (π : UC k) (ha : π.1.1 ≤ a) : Tempered π := by
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := p
  obtain ⟨σ, η, C⟩ := I.A.hk.2.1 k k' d ξ s hd le h1 h2 h3 h4
  have S := I.P.arthurClozelWeakLiftingIsStrong k k' d s σ η C hd
  by_cases e : π.1.2.tw η = π.1.2
  · obtain ⟨m, ρ, en, u, -, w⟩ := I.P.cyclicBaseChangeSelfTwist k k' d s σ η C hd _ _ π.2.1 π.2.2 e
    have hm : 0 < m := Nat.pos_of_mul_pos_right (en ▸ π.2.1)
    exact tempered_of_sLift_of_tempered I C.le π hm (fun j => ArthurClozelStrongLifting.unitary_cj_of_unitary u _)
      (S _ m d _ _ hm en π.2.2 (fun j => ArthurClozelStrongLifting.unitary_cj_of_unitary u _) w) fun j => H _
        ((Nat.le_mul_of_pos_right m hd.pos).trans (en ▸ ha))
  · obtain ⟨ρ, u, w, -⟩ := (I.P.arthurClozelCyclicBaseChange₂ k k' d s σ η C hd).1 _ _ π.2.1 π.2.2 e
    have u' : ∀ j, (![ρ] j).Unitary := fun j => by fin_cases j; exact u
    exact tempered_of_sLift_of_tempered I C.le π π.2.1 u' (S _ _ 1 _ _ π.2.1 (by simp) π.2.2 u' w) fun j => H _ ha
theorem up (I : In) : T.Up := fun F K L iK iL a h1 h2 S H => by
  have fin : ∀ M : Fld, M ≤ L → NumberField M := fun M h =>
    { to_finiteDimensional := .of_injective (IntermediateField.inclusion h).toLinearMap
        (IntermediateField.inclusion h).injective }
  refine towerUp (Q := fun M => ∀ [NumberField M], ∀ π : UC M, π.1.1 ≤ a → Tempered π) _ K rfl
    (solStep_mid h1 h2 S) (fun d F₁ F₂ _ b p q _ => ?_) (fun {_} => H)
  have := fin F₂ b
  exact up_step I p q
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
namespace CharacterBounds
variable {F L : Fld} [NumberField F] [NumberField L]
def lg (v : HeightOneSpectrum (𝓞 L)) (r : ℕ) (c : ZMod r) : (v.adicCompletion L)ˣ →* Multiplicative (ZMod r) where
  toFun b := Multiplicative.ofAdd (c * (log (Valued.v (b : v.adicCompletion L)) : ℤ))
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul, Valuation.map_mul, log_mul (by simp) (by simp), ← ofAdd_add]; congr 1; push_cast; ring
lemma exists_xi (I : In) {d r : ℕ} (hr : r.Prime) (Q : Fin d → Ideal Zb) (hQ : ∀ j, (Q j).IsMaximal)
    (inj : ∀ i j, (Q i).under (𝓞 L) = (Q j).under (𝓞 L) → i = j) (c : Fin d → ZMod r) :
    ∃ (ξ : Gal L →* Multiplicative (ZMod r)) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal L, (g : G) ∈ Gal N → ξ g = 1) ∧
      ∀ j (g : Gal L), IsFrob L (Q j) g → ξ g = Multiplicative.ofAdd (c j) := by
  have W := I.A.O.weilGroupTheorems_of_hypotheses
  let v : Fin d → HeightOneSpectrum (𝓞 L) := fun j => (ptk L (Q j) (hQ j)).v
  obtain ⟨ξ, N, hN, h0, h1, -⟩ := B.grunwald_character_exists (chebotarev I.A.O.cheb) I.A.O.cft.gr W.hecke hr
    (Finset.univ.image v) (∏ j, (lg (v j) r (c j)).comp (evI (v j))) (by
      have : ∀ᶠ a : IdeleGroup₄ L in 𝓝 1, ∀ j, ∃ y, evI (v j) a = y ^ r := eventually_all.2 fun j =>
        (continuous_ideleComponent₄ _).continuousAt.eventually (by rw [map_one]; exact pow_nhds (v j) hr.ne_zero)
      filter_upwards [this] with a h
      rw [MonoidHom.finsetProd_apply]
      refine Finset.prod_eq_one fun j _ => ?_
      obtain ⟨y, e⟩ := h j
      rw [MonoidHom.comp_apply, e, map_pow]; exact pow_r _)
  refine ⟨ξ, N, hN, h0, fun j g hg => ?_⟩
  let x := ptk L (Q j) (hQ j)
  obtain ⟨a, ha⟩ := exists_isLocalIdeleAtFinitePlace (v j) (weilReciprocityMap x ⟨g, frob_W hg⟩)
  refine (h1 (v j) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Q j) (hQ j) x.ov ⟨g, frob_W hg⟩ g a
    rfl ha).trans ?_
  rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single j (fun i _ hi => by
    rw [MonoidHom.comp_apply, ha.ne fun e => hi (inj i j (congrArg HeightOneSpectrum.asIdeal e)), map_one])
    (by simp), MonoidHom.comp_apply, ha.self]
  have e := W.rc.val x ⟨g, frob_W hg⟩
  rw [show deg x.k x.P g = 1 from (W.weil.ker x g (frob_W hg)).2.2 hg] at e
  show Multiplicative.ofAdd (c j * (log (Valued.v (weilReciprocityMap x ⟨g, frob_W hg⟩ : x.K)) : ℤ)) = _
  rw [e]; simp

lemma exists_chi (I : In) (hG : GalOver F L) {d : ℕ} {s : Fin d → G} (hs : Trans F L s) :
    ∃ (χ : Gal L →* ℂˣ) (N : Fld) (g : G) (ζ : Fin d → ℂ), FiniteDimensional ℚ N ∧ GalOver F N ∧ L ≤ N ∧
      (∀ g : Gal L, (g : G) ∈ Gal N → χ g = 1) ∧ g ∈ Gal L ∧ (Function.Injective fun j => ζ j ^ 2) ∧
      (∀ j, ‖ζ j‖ = 1) ∧ ∀ j (a : Gal L), (a : G) = s j * g * (s j)⁻¹ → (χ a⁻¹ : ℂ) = ζ j := by
  have W := I.A.O.weilGroupTheorems_of_hypotheses.weil
  obtain ⟨P, hP, -, hI, g, hg, hgL⟩ := chebotarev I.A.O.cheb F L inferInstance hG 1 (one_mem _) ∅ (by simp)
  have gL : g ∈ Gal L := by simpa using hgL
  have sp : SplitAt P F L := split_of W hP hI hg gL
  obtain ⟨r, hdr, hr⟩ := Nat.exists_infinite_primes (d + 3)
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨ξ, N, hN, h0, h1⟩ := exists_xi (L := L) I hr (fun j => s j • P) (fun j => smul_max hP _)
    (fun i j e => by
      have := smul_max hP (s i)
      have := smul_max hP (s j)
      obtain ⟨t, ht, e⟩ := trans_primes L _ _ e
      have m : (s j)⁻¹ * t * s i ∈ Gal L := sp ⟨by
        show _ • P = P
        rw [mul_smul, mul_smul, ← e, inv_smul_smul],
        (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hs.1 j)) (Gal_anti hG.1 ht)) (hs.1 i)⟩
      have m' : s i * (s j)⁻¹ ∈ Gal L := by
        have := mul_mem (inv_mem ht) (hG.2 _ (hs.1 j) _ m)
        simpa [mul_assoc] using this
      exact (hs.2 _ (hs.1 i)).unique (by simp) m') fun j => -(j.val : ZMod r)
  obtain ⟨N', hN', le, nm⟩ := exists_normal (N ⊔ L)
  let e : Multiplicative (ZMod r) →* ℂˣ := Circle.toUnits.comp (ZMod.toCircle (N := r)).toMonoidHom
  refine ⟨e.comp ξ, N', g, fun j => ZMod.toCircle (j.val : ZMod r), hN',
    ⟨hG.1.trans (le_sup_right.trans le), fun a _ => nm a⟩, le_sup_right.trans le,
    fun a ha => by rw [MonoidHom.comp_apply, h0 a (Gal_anti (le_sup_left.trans le) ha), map_one], gL,
    fun i j h => ?_, fun j => Circle.norm_coe _, fun j a ha => ?_⟩
  · simp only [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow] at h
    have h2 := ZMod.injective_toCircle (Circle.coe_injective h)
    have : (2 : ZMod r) ≠ 0 := fun e => by
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 r).1 (by exact_mod_cast e))
      omega
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h2
    have h3 := congrArg ZMod.val (mul_left_cancel₀ this h2)
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at h3
    exact Fin.ext h3
  · have f : IsFrob L (s j • P) a := ha ▸ frob_up W hG.1 (smul_max hP _) (WeilDeligneTheory.IsFrob.conj hg (hs.1 j))
      (ha ▸ a.2)
    rw [MonoidHom.comp_apply, map_inv, h1 j a f, ← ofAdd_neg, neg_neg]
    rfl

lemma sat_tw (I : In) (χ : Gal L →* ℂˣ) {N : Fld} (hN : FiniteDimensional ℚ N)
    (h : ∀ g : Gal L, (g : G) ∈ Gal N → χ g = 1) (π : UC L) : ∃ π' : UC L, ForAlmostAllPrimes₂ fun P =>
      ∀ φ : Gal L, IsFrob L P φ → satakeUnderPrime π' P = (satakeUnderPrime π P).map ((χ φ⁻¹ : ℂ) * ·) := by
  obtain ⟨η, a, ⟨r, r0, hr⟩, -⟩ := I.A.hk.1.2 L χ N hN h
  refine ⟨⟨⟨_, π.1.2.tw η⟩, π.2.1, π.2.2.tw (η.unitary_fin r0 hr)⟩,
    ((I.A.X.K.satOps _ L inferInstance π.1.2).2.2.2.1 χ η N hN h a).mono fun P hP e φ hφ => ?_⟩
  have e := e φ hφ
  rw [GaloisRepresentationBasics.sat_eq I.A.B I.A.G _ hP, GaloisRepresentationBasics.sat_eq I.A.B I.A.G _ hP] at e
  rw [satakeUnderPrime, satakeUnderPrime, dif_pos hP, dif_pos hP]
  have q0 : (GaloisComparison.qq L P : ℂ) ^ (((π.1.1 : ℂ) - 1) / 2) ≠ 0 := by
    have := (I.A.O.weilGroupTheorems_of_hypotheses.weil.phi (ptk L P hP)).2.2.1
    have : GaloisComparison.qq L P ≠ 0 := by change 1 < GaloisComparison.qq L P at this; omega
    simp [this]
  refine Multiset.map_injective (mul_left_injective₀ q0) (e.trans ?_)
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; ring

omit [NumberField F] [NumberField L] in
lemma exists_perm {d : ℕ} {s : Fin d → G} (hs : Trans F L s) {h : G} (hh : h ∈ Gal F) :
    ∃ p : Equiv.Perm (Fin d), ∀ j, s j * h * (s (p j))⁻¹ ∈ Gal L := by
  choose f hf using fun j => (hs.2 _ (mul_mem (hs.1 j) hh)).exists
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun i j e => ?_), hf⟩
  have := mul_mem (hf i) (inv_mem (hf j))
  rw [e] at this
  exact (hs.2 _ (hs.1 i)).unique (by simp) (by simpa [mul_assoc] using this)
end CharacterBounds
open CharacterBounds in
theorem chi (I : In) : T.Chi := fun F L _ _ hG => by
  have W := I.A.O.weilGroupTheorems_of_hypotheses.weil
  obtain ⟨d, s, hs⟩ := exists_trans (F := F) (L := L)
  obtain ⟨χ, N, g, ζ, hN, hGN, le, h0, gL, inj, nm, hζ⟩ := exists_chi I hG hs
  let 𝒬 : Set (Ideal Zb) := {P | P.IsMaximal ∧ LocalInertiaGroup F P ≤ Gal N ∧ ∃ φ, IsFrob F P φ ∧ ∃ a ∈ Gal F,
    φ⁻¹ * (a * g * a⁻¹) ∈ Gal N}
  have key : ∀ P, ∃ p : Equiv.Perm (Fin d), P ∈ 𝒬 → SplitAt P F L ∧
      ∀ j, ∃ φ : Gal L, IsFrob L (s j • P) φ ∧ (χ φ⁻¹ : ℂ) = ζ (p j) := fun P => by
    by_cases hP : P ∈ 𝒬
    swap
    · exact ⟨1, fun h => (hP h).elim⟩
    obtain ⟨hP, hI, φ, hφ, a, ha, e⟩ := hP
    obtain ⟨p, hp⟩ := exists_perm hs ha
    have φL : φ ∈ Gal L := by
      have := mul_mem (hG.2 a ha g gL) (inv_mem (Gal_anti le e))
      simpa [mul_assoc] using this
    refine ⟨p, fun _ => ⟨split_of W hP (hI.trans (Gal_anti le)) hφ φL, fun j => ?_⟩⟩
    have m := hG.2 _ (hs.1 j) _ φL
    refine ⟨⟨_, m⟩, frob_up W hG.1 (smul_max hP _) (WeilDeligneTheory.IsFrob.conj hφ (hs.1 j)) m, ?_⟩
    let b : Gal L := ⟨_, hG.2 _ (hs.1 (p j)) _ gL⟩
    let t : Gal L := ⟨_, hp j⟩
    rw [← hζ (p j) b rfl]
    have := h0 ((⟨_, m⟩ : Gal L)⁻¹ * (t * b * t⁻¹)) (by
      have := hGN.2 _ (hs.1 j) _ e
      convert this using 1
      simp [t, b, mul_assoc])
    rw [map_mul, map_mul, map_mul, map_inv χ t, mul_inv_cancel_comm, mul_eq_one_iff_eq_inv] at this
    rw [this, map_inv]
  choose p hp using key
  refine ⟨d, s, ζ, 𝒬, p, hs, inj, nm, fun P h => (hp P h).1,
    not_summable_inv_norm_frobenius_class I.A.O.cheb F N hN hGN (Gal_anti hG.1 gL) {v | (ptV F v).P ∈ 𝒬}
      fun v a φ b c e f => ⟨(ptV F v).max, a, φ, b, c, e, f⟩, fun π i => ?_⟩
  obtain ⟨π', h⟩ := sat_tw I (χ ^ i) hN (fun g hg => by simp [h0 g hg]) π
  refine ⟨π', (ForAlmostAllPrimes₂.all Finset.univ fun j => h.smul (s j)).mono fun P _ h hP j => ?_⟩
  obtain ⟨φ, f, e⟩ := (hp P hP).2 j
  rw [h j (Finset.mem_univ _) φ f, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, e]
end TotallyRealAndCMFunctoriality
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc Br AutomorphicRepresentationsGL.ArtinLocalParameters₂
theorem c5_of (c : AutomorphicRepresentationsGL.C5) : ArtinAutomorphyTotallyReal := by
  intro F _ _ N ρ hc hi hs
  obtain ⟨π, r, e⟩ := c (nf F) N ρ hc hi hs
  obtain ⟨M, hM, t⟩ := open_ker (F := nf F) hc
  refine ⟨π, r, fun v => ?_, fun w c h => ?_⟩
  · have le : WW F (ptV F v).P ≤ Gal F := fun g hg => ((weil.le (ptV F v)).2 hg).2
    let V : WeilDeligneRep₂ F (ptV F v).P ℂ N := ⟨ρ.comp (Subgroup.inclusion le), 0,
      ⟨M, hM, fun g _ hg => t ⟨g, le g.2⟩ hg⟩, IsNilpotent.zero, fun _ => by simp⟩
    refine ⟨V, rfl, fun w g hg => congrArg ρ (Subtype.ext hg.symm), ?_⟩
    refine (congrFun e (.inl v)).trans (Eq.trans ?_ (WeilDeligneTheory.par_N0 (x := ptV F v) weil V rfl).symm)
    refine congrArg (parameterOfCharacter (ptV F v)) ?_
    unfold restrictConjCharacter
    refine congrArg subgroupExtendByZero₃ (funext fun g => ?_)
    rw [inv_one, one_mul, mul_one]
    exact subgroupExtendByZero_of_mem₂ _ (le g.2)
  · have key : ∀ a : ℂ, ρ c = a • 1 → ρ (cj (nf F) w.1) = a • 1 := fun a ha => by
      obtain ⟨φ, p1, p2⟩ := h
      obtain ⟨ψ, q1, q2⟩ := isConjAt_chosen_conjugation (F := nf F) w.1
      obtain ⟨g, hg⟩ := emb_rel φ ψ
      obtain rfl : twistedEmbedding₃ φ g = ψ := RingHom.ext hg
      have hu : (1 : G)⁻¹ * g ∈ CharactersWithLocalConditions.Gal F := (infinitePlace_eq_iff_inv_mul_mem_gal (K := nf F) (φ := φ)).1 (p1.trans q1.symm)
      rw [inv_one, one_mul] at hu
      have e : @Eq (Gal F) (cj (nf F) w.1) ((⟨g, hu⟩ : Gal F)⁻¹ * c * ⟨g, hu⟩) := by
        rw [mul_assoc]
        exact eq_inv_mul_of_mul_eq (Subtype.ext
          (AlgEquiv.ext fun z => φ.injective ((q2 z).trans (p2 _).symm)))
      rw [e, map_mul, map_mul, ha, mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul, inv_mul_cancel, map_one]
    exact ⟨fun p => (congrFun e (.inr w.1)).trans (fam_real (F := nf F) ρ w.1 false (key _ (by simpa using p))),
      fun p => (congrFun e (.inr w.1)).trans (fam_real (F := nf F) ρ w.1 true (key _ (by simpa using p)))⟩
end TotallyRealAndCMFunctoriality
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealAndCMFunctoriality
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.ArtinLocalParameters₂
theorem c5' (H : SymmetricPowerDeduction.Hyp W0) (C : CFT) (hc : Chebotarev) (BF : AutomorphicRepresentationsGL.T.LocalComponentsAdmissible) (BI : AutomorphicRepresentationsGL.T.LocInf) (ht : LocalLanglandsGL) : AutomorphicRepresentationsGL.C5 := by
  intro F N ρ c hi hs
  obtain ⟨M, hM, t⟩ := open_ker c
  have : Nonempty (Fin N) := ⟨⟨0, hi.1⟩⟩
  have sg : ∀ v, ∃ e : Bool, ∀ c : GG F, IsConjAt F.K v c → ρ c = ((-1 : ℂ) ^ e.toNat) • 1 := fun v => by
    obtain ⟨a, ha⟩ := hs v _ (isConjAt_chosen_conjugation v)
    have sq : a * a = 1 := by
      have : ρ (cj F v * cj F v) = 1 := by
        rw [show cj F v * cj F v = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq (isConjAt_chosen_conjugation v)), map_one]
      rw [map_mul, ha] at this
      simpa using congrFun (congrFun this ⟨0, hi.1⟩) ⟨0, hi.1⟩
    have all : ∀ c : GG F, IsConjAt F.K v c → ρ c = a • 1 := by
      rintro c ⟨φ, p1, p2⟩
      obtain ⟨ψ, q1, q2⟩ := isConjAt_chosen_conjugation v
      obtain ⟨g, hg⟩ := emb_rel φ ψ
      obtain rfl : twistedEmbedding₃ φ g = ψ := RingHom.ext hg
      have hu : (1 : G)⁻¹ * g ∈ CharactersWithLocalConditions.Gal F.K := infinitePlace_eq_iff_inv_mul_mem_gal.1 (p1.trans q1.symm)
      rw [inv_one, one_mul] at hu
      have e : c = ⟨g, hu⟩ * cj F v * ⟨g, hu⟩⁻¹ := eq_mul_inv_of_mul_eq (Subtype.ext
        (AlgEquiv.ext fun z => φ.injective ((p2 _).trans (q2 z).symm)))
      rw [e, map_mul, map_mul, ha, mul_smul_comm, smul_mul_assoc, mul_one, ← map_mul, mul_inv_cancel, map_one]
    rcases mul_self_eq_one_iff.1 sq with rfl | rfl
    exacts [⟨false, by simpa using all⟩, ⟨true, by simpa using all⟩]
  choose j hj using sg
  obtain ⟨η, M', hM', t', e2, s⟩ := exists_eta F j
  obtain ⟨N', hN, -, l1, l2⟩ := exists_normal_gal_le_gal hM hM'
  let η' := (Units.coeHom ℂ).comp η
  obtain ⟨L, hg, tL⟩ := exists_L (ρ := twR η' ρ) hN
    (fun g b => by simp [twistRep_apply₅, η', t g (l1 b), t' g (l2 b)])
    fun v c h => by simp [twistRep_apply₅, η', hj v c h, s v c h, smul_smul, ← mul_pow]
  obtain ⟨π, hπ⟩ := even (R := rest galoisHodgeTateData₂) H (artinMapCompatible_of_localLanglandsGL C BF BI ht galoisHodgeTateData₂) hc hg tL (hi.tw η')
  obtain ⟨χ, r1, hχ⟩ := exists_hecke_of_finite_order_character C BF BI ht hM' t'
  have e : twR η' (twR η' ρ) = ρ := MonoidHom.ext fun g => by
    rw [twistRep_apply₅, twistRep_apply₅, smul_smul, ← map_mul]
    simp [η', ← Units.val_mul, e2 g]
  have p : W0.par (W0.tw π χ) = artinLocalParameters F (ch ρ) := by
    rw [H.af.par_tw π χ r1, show W0.par π = _ from hπ, show W0.par χ = _ from hχ]
    exact (tensor_character_artinParameter hM' tL t').trans (congrArg (fun x => artinLocalParameters F (ch x)) e)
  refine ⟨W0.tw π χ, ?_, p⟩
  obtain ⟨v⟩ : Nonempty (TotallyRealFieldInfinitePlace F) := inferInstance
  refine (H.af.par_dim (W0.tw π χ) (.inr v)).symm.trans ?_
  rw [p, fam_real ρ v (j v) (hj v _ (isConjAt_chosen_conjugation v))]
  simp only [parameterDim, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
  exact mul_one N
theorem artinAutomorphy_holds (I : In) : AutomorphicRepresentationsGL.C5 :=
  c5' I.H I.A.O.cft I.A.O.weilGroupTheorems_of_hypotheses.cheb I.A.B.locF I.A.B.locInf I.A.G.loc.ht
end TotallyRealAndCMFunctoriality
end
end
