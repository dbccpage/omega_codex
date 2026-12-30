import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (incl CP RP)
open PolarisedDeformation (pt)
open GaloisComparison (qq)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.D.w.FermatQuadraticExtension
structure CMExtensionUnramifiedAway (N : ℕ) (F L : Fld) : Prop where
  tr : TR F
  le : F ≤ L
  fd : FiniteDimensional ℚ L
  two : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal L → h ∉ Gal L → g * h ∈ Gal L
  cx : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∉ Gal L
  unr : ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Ine P ⊓ Gal F ≤ Gal L
variable {N : ℕ} {K M : Fld} (cm : CMExtensionUnramifiedAway N K M)
include cm
lemma mul_iff {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) : a * b ∈ Gal M ↔ (a ∈ Gal M ↔ b ∈ Gal M) := by
  by_cases h : a ∈ Gal M
  · simp [h, mul_mem_cancel_left h]
  · by_cases h' : b ∈ Gal M
    · simp [h, h', mul_mem_cancel_right h']
    · simp [h, h', cm.two a ha b hb h h']
lemma conj_mem_gal_iff₂ {s x : G} (hs : s ∈ Gal K) (hx : x ∈ Gal K) : s⁻¹ * x * s ∈ Gal M ↔ x ∈ Gal M := by
  rw [mul_iff cm (mul_mem (inv_mem hs) hx) hs, mul_iff cm (inv_mem hs) hx, inv_mem_iff]; tauto
lemma complexConj_mem_gal₃ {φ : Qb →+* ℂ} {c : G} (h : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) : c ∈ Gal K :=
  haveI := cm.tr.2
  mem_Gal.2 fun x hx => φ.injective ((h x).trans
    (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩))
lemma stab {s : G} (hs : s ∈ Gal K) {a : Qb} (ha : a ∈ M) : s a ∈ M := mem_of_fixed fun g hg => by
  have := mem_Gal.1 ((conj_mem_gal_iff₂ cm hs (Gal_anti cm.le hg)).2 hg) a ha
  simpa using congrArg s this
lemma isCMField_quadraticExtension₂ [NumberField M] : IsCMField M := by
  obtain ⟨φ, -⟩ := CharactersWithLocalConditions.exists_ext M (Classical.choice inferInstance)
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have cc : ∀ x, c (c x) = x := fun x => φ.injective (by simp [hc])
  have st := fun a : M => stab cm (complexConj_mem_gal₃ cm hc) a.2
  let σ : M ≃ₐ[ℚ] M :=
    { toFun := fun a => ⟨c a, st a⟩
      invFun := fun a => ⟨c a, st a⟩
      left_inv := fun a => Subtype.ext (cc a)
      right_inv := fun a => Subtype.ext (cc a)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      commutes' := fun q => Subtype.ext (by simp) }
  refine AutomorphicTensorProduct.isCMField_of_isConj _ (σ := σ) (fun h => cm.cx c ⟨φ, hc⟩ (mem_Gal.2 fun x hx =>
    congrArg (fun f : M ≃ₐ[ℚ] M => ((f ⟨x, hx⟩ : M) : Qb)) h)) fun ψ => ?_
  obtain ⟨ψ', hψ'⟩ := CharactersWithLocalConditions.exists_ext M ψ
  obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj ψ'
  have e := cm.two c (complexConj_mem_gal₃ cm hc) c' (complexConj_mem_gal₃ cm hc') (cm.cx c ⟨φ, hc⟩) (cm.cx c' ⟨ψ', hc'⟩)
  refine RingHom.ext fun x => ?_
  have e1 : c' (x : Qb) = c x := by
    have := congrArg c (CharactersWithLocalConditions.mem_Gal.1 e x x.2)
    rwa [AlgEquiv.mul_apply, cc] at this
  show starRingEnd ℂ (ψ x) = ψ (σ x)
  rw [← hψ', ← hψ', ← hc', e1]
  rfl
variable [NumberField K] [NumberField M]
lemma over_inf [IsTotallyComplex M] (v : InfinitePlace K) :
    ∃ w : CP M, Finset.univ.filter (fun w : CP M => w.1.comap (incl cm.le) = v) = {w} := by
  have := cm.tr.2
  obtain ⟨j, hj⟩ := AutomorphicRepresentationsGL.exists_ext K v.embedding
  obtain ⟨c, hc⟩ := exists_conj j
  refine ⟨⟨.mk (j.comp (algebraMap M Qb)), IsTotallyComplex.isComplex _⟩, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (congrArg InfinitePlace.mk hj).trans v.mk_embedding⟩, fun w hw => Subtype.ext ?_⟩⟩
  obtain ⟨j', hj'⟩ := AutomorphicRepresentationsGL.exists_ext M w.1.embedding
  obtain ⟨g, hg⟩ := WeilDeligneTheory.emb_rel j j'
  have e : InfinitePlace.mk (w.1.embedding.comp (incl cm.le)) = .mk v.embedding := by
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding]
    exact (Finset.mem_filter.1 hw).2
  rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _), or_self,
    ← hj, ← hj'] at e
  have g1 : g ∈ Gal K := mem_Gal.2 fun x hx => j.injective ((hg x).trans (RingHom.congr_fun e ⟨x, hx⟩))
  rw [← w.1.mk_embedding, ← hj']
  by_cases x : g ∈ Gal M
  · exact congrArg _ (RingHom.ext fun y => (hg y).symm.trans (congrArg j (mem_Gal.1 x y y.2)))
  · have x := cm.two _ (inv_mem (complexConj_mem_gal₃ cm hc)) g g1 (by simpa using cm.cx c ⟨j, hc⟩) x
    rw [← InfinitePlace.mk_conjugate_eq (j.comp _)]
    refine congrArg _ (RingHom.ext fun y => (hg y).symm.trans (Eq.trans (congrArg j ?_) (hc y)))
    conv_rhs => rw [← mem_Gal.1 x y y.2]
    simp
variable {P : Ideal Zb} {φ : G}
lemma frob_spl (hP : P.IsMaximal) (h : IsFrob K P φ) (m : φ ∈ Gal M) : qq M P = qq K P ^ 1 ∧ IsFrob M P φ := by
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ cm.le P
  have w : φ ∈ WeilDeligneTheory.WW M P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) cm.le ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
  have d := WeilDeligneTheory.deg_sub cm.le hf w
  rw [WeilDeligneTheory.deg_frob h] at d
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩
lemma frob_in (hP : P.IsMaximal) (NP : (N : Zb) ∉ P) (h : IsFrob K P φ) (m : φ ∉ Gal M) : qq M P = qq K P ^ 2 ∧ IsFrob M P (φ * φ) := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ cm.le P
  have w0 := WeilDeligneTheory.mem_weilGroup_of_isFrob h
  have w : φ * φ ∈ WeilDeligneTheory.WW M P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) cm.le ▸ Subgroup.mem_inf.2 ⟨mul_mem w0 w0, cm.two _ h.1 _ h.1 m m⟩
  have d := WeilDeligneTheory.deg_sub cm.le hf w
  rw [WeilDeligneTheory.deg_mul w0 w0, WeilDeligneTheory.deg_frob h] at d
  have f1 : f ≠ 1 := by
    rintro rfl
    obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob M P
    have d' := WeilDeligneTheory.deg_sub cm.le hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)
    rw [WeilDeligneTheory.deg_frob hψ] at d'
    have := cm.unr P hP NP (WeilDeligneTheory.frob_dec h (WeilDeligneTheory.weilGroup_le_of_le cm.le (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)))
    rw [d', mul_mem_cancel_right hψ.1] at this
    exact m (by simpa using this)
  obtain rfl : f = 2 := ((Nat.dvd_prime Nat.prime_two).1 (Int.natCast_dvd_natCast.1 ⟨_, d⟩)).resolve_left f1
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by push_cast at d; omega)⟩
omit cm in
lemma pl_eq_pl_iff_same {Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal) : (pl M P hP) = (pl M Q hQ) ↔ Same M P Q :=
  ⟨fun e => trans_primes M P Q (congrArg (·.asIdeal) e), fun e => IsDedekindDomain.HeightOneSpectrum.ext e.under⟩
section
variable [Algebra K M] (inc : RamanujanSelberg.Inc K M)
include inc
lemma pl_under₂ (hP : P.IsMaximal) : (pl M P hP).under (𝓞 K) = (pl K P hP) := by
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 K) (B := 𝓞 M) P)
lemma ram_one (w : AutomorphicTensorProduct.Pl M) (NP : (N : Zb) ∉ (WeilDeligneTheory.ptV M w).P) : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  have := (WeilDeligneTheory.ptV M w).max
  rw [← show (WeilDeligneTheory.ptV M w).P.under (𝓞 M) = w.asIdeal from (WeilDeligneTheory.ptV M w).ov, WeilDeligneTheory.ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
  exact Subgroup.relIndex_eq_one.2 (cm.unr _ this NP)
lemma inertiaDeg_pl_eq_of_qq_eq_pow (hP : P.IsMaximal) {f : ℕ} (hf : qq M P = qq K P ^ f) : (pl M P hP).asIdeal.inertiaDeg (𝓞 K) = f := by
  have : (pl M P hP).asIdeal.LiesOver (pl K P hP).asIdeal := ⟨by rw [← pl_under₂ cm inc hP]; rfl⟩
  have := (pl M P hP).isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (pl K P hP).asIdeal (pl M P hP).asIdeal
  exact Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ K P) (e.trans hf)
variable {σ : Fin 2 → G} (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
include h1 h2
lemma over_fin (hP : P.IsMaximal) : {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = (pl K P hP)} =
    {(pl M _ (LocalLiftingRing.smul_max (σ 0)⁻¹ hP)), (pl M _ (LocalLiftingRing.smul_max (σ 1)⁻¹ hP))} := by
  have a : ∀ j, (pl M _ (LocalLiftingRing.smul_max (σ j)⁻¹ hP)).under (𝓞 K) = (pl K P hP) := fun j =>
    (pl_under₂ cm inc _).trans ((pl_eq_pl_iff_same _ _).2 ⟨_, inv_mem (h1 j), rfl⟩).symm
  ext w
  refine ⟨fun hw => ?_, by rintro (rfl | rfl) <;> exact a _⟩
  have e : (pl M _ (WeilDeligneTheory.ptV M w).max) = w := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV M w).ov
  obtain ⟨g, hg, e'⟩ := (pl_eq_pl_iff_same hP (WeilDeligneTheory.ptV M w).max).1 (by rw [← pl_under₂ cm inc (WeilDeligneTheory.ptV M w).max, e]; exact hw.symm)
  obtain ⟨j, hj, -⟩ := h2 _ (inv_mem hg)
  have : w = (pl M _ (LocalLiftingRing.smul_max (σ j)⁻¹ hP)) := e.symm.trans ((pl_eq_pl_iff_same _ _).2 ⟨_, hj, by rw [e', smul_smul]; simp⟩)
  fin_cases j
  · exact .inl this
  · exact .inr this
end
variable {σ : Fin 2 → G} (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
include h1 h2
lemma ent_iff {x : G} (hx : x ∈ Gal K) (i j) : (σ i)⁻¹ * x * σ j ∈ Gal M ↔ (x ∈ Gal M ↔ i = j) := by
  have c : (σ i)⁻¹ * σ j ∈ Gal M ↔ i = j := ⟨fun h => (h2 _ (h1 j)).unique h (by simp), by rintro rfl; simp⟩
  rw [← c, mul_iff cm (mul_mem (inv_mem (h1 i)) hx) (h1 j), mul_iff cm (inv_mem (h1 i)) hx,
    mul_iff cm (inv_mem (h1 i)) (h1 j)]
  tauto
lemma same_iff (hP : P.IsMaximal) (NP : (N : Zb) ∉ P) (h : IsFrob K P φ) : Same M ((σ 0)⁻¹ • P) ((σ 1)⁻¹ • P) ↔ φ ∉ Gal M := by
  refine ⟨fun ⟨g, hg, e⟩ m => ?_, fun m => ⟨_, (ent_iff cm h1 h2 h.1 1 0).2 (by simp [m]), ?_⟩⟩
  · have k : σ 1 * g * (σ 0)⁻¹ ∈ Gal K := mul_mem (mul_mem (h1 1) (Gal_anti cm.le hg)) (inv_mem (h1 0))
    have := (ent_iff cm h1 h2 k 1 0).1 (by simpa [mul_assoc] using hg)
    refine absurd (this.1 (ClassFieldsTheory.R.loc_le_Gal cm.le h m (cm.unr P hP NP) ⟨?_, k⟩)) (by decide)
    show _ • P = P
    rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  · rw [smul_smul, mul_inv_cancel_right, mul_smul, show φ • P = P from (WeilDeligneTheory.frob_loc h).1]
end TotallyRealModularity.D.w.FermatQuadraticExtension
