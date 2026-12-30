import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.LFunctions.Asai.FieldModels
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTransport
import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
section
open NumberField IsDedekindDomain Filter Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A.DichotomyMeans
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
section
variable {k : Fld} [NumberField k]

theorem heckeUniformizerValue_eq (ξ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : cx ξ v = ((ξ.χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂˣ) : ℂ) := by
  show ((ξ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = _
  rw [Hecke.loc_apply]

theorem cx_abs_eq_cpow (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : cx (Hecke.abs k z) v = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  rw [heckeUniformizerValue_eq]
  show ((abI (localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ z = _
  rw [ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← zpow_neg_one, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ v)]; simp

theorem heckeUniformizerValue_mul (χ ψ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : cx (χ.mul ψ) v = cx χ v * cx ψ v := by
  rw [heckeUniformizerValue_eq, heckeUniformizerValue_eq, heckeUniformizerValue_eq]
  rfl

theorem unitary_mul_abs_imaginary {χ : Hecke k} (u : UH χ) (t : ℝ) : UH (χ.mul (Hecke.abs k (t * I))) := by
  intro x
  show ‖((χ.χ x : ℂˣ) : ℂ) * ((abI x : ℝ) : ℂ) ^ (t * I : ℂ)‖ = 1
  rw [norm_mul, u x, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ x)]
  simp

theorem unitarySatake_singleton_eq (π : UC k) (w : AutomorphicTensorProduct.Pl k) : saI {π} w = sa π w := by simp [saI]

theorem pairing_singleton_eq_ite (a b : UC k) : pr {a} {b} = if a = b then 1 else 0 := by
  simp [pr, Multiset.count_singleton]

end

lemma conj_sum {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : conj ((a.map (·⁻¹)).sum) = a.sum := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, map_add,
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz)]
    congr 1
    rw [Complex.inv_eq_conj (h y (Multiset.mem_cons_self y s)), Complex.conj_conj]

lemma map_tw {a : Multiset ℂ} {c u : ℂ} (hu : u ≠ 0) :
    a.map ((c * u) * ·) = a.map (·⁻¹) ↔ a.map (c * ·) = a.map fun z => u⁻¹ / z := by
  constructor
  · intro h
    have := congrArg (Multiset.map (u⁻¹ * ·)) h
    simp only [Multiset.map_map, Function.comp_def] at this
    convert this using 2
    · field_simp
    · field_simp
  · intro h
    have := congrArg (Multiset.map (u * ·)) h
    simp only [Multiset.map_map, Function.comp_def] at this
    convert this using 2
    · ring
    · simp [div_eq_mul_inv, hu]

lemma mean_tr {ι κ : Type} (e : κ ≃ ι) {q : ι → ℝ} {q' : κ → ℝ} (hq : ∀ v, q (e v) = q' v) {g : ι → ℂ} {m : ℂ}
    (h : Mean q g m) : Mean q' (fun v => g (e v)) m := by
  unfold Mean at *
  refine h.congr fun s => ?_
  rw [← e.tsum_eq]
  simp only [hq]

variable {F : Type} [Field F] [NumberField F]

theorem aut (hM : TotallyRealOrCMModelExists) (hC : FieldModelCorrespondenceExists) (hP : PlK) (hD : Dua) (hIP : TemperedTraceOrthogonality) (hFS : FrobeniusSchurSign) (hB : DirichletMeanRules₂)
    (hF : IsTotallyReal F ∨ IsCMField F) (f χ : RamanujanSelberg.Form F) (a : RamanujanSelberg.Pl F → Multiset ℂ) (c : RamanujanSelberg.Pl F → ℂ) (hχ : χ.n = 1)
    (h : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (a v) ∧ RamanujanSelberg.Sat v χ.φ {c v} ∧ ∀ z ∈ a v, ‖z‖ = 1) :
    (∀ᶠ v in cofinite, (a v).card = f.n ∧ ‖c v‖ = 1) ∧ ∀ t : ℝ, ∃ (d : ℕ) (ε : ℤ),
      Mean (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) (fun v => (a v).sum ^ 2 * (c v * (RamanujanSelberg.q v : ℂ) ^ (-(t * I)))) d ∧
      Mean (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) (fun v => ((a v).map (· ^ 2)).sum * (c v * (RamanujanSelberg.q v : ℂ) ^ (-(t * I)))) ε ∧
      ((∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (RamanujanSelberg.q v : ℂ) ^ (t * I) / z) → d = 1 ∧ (ε = 1 ∨ ε = -1)) ∧
      (¬ (∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (RamanujanSelberg.q v : ℂ) ^ (t * I) / z) → d = 0 ∧ ε = 0) := by
  obtain ⟨k, hk, hTR, ⟨σ⟩⟩ := hM F hF
  obtain ⟨pl, c1, -, c3, -⟩ := hC F k σ
  obtain ⟨π, r1, r2, -⟩ := c3 f
  obtain ⟨ω, w1, w2, -⟩ := c3 χ
  obtain ⟨d1, -, -, d4, d5⟩ := hD k
  obtain ⟨pk0, -, pk⟩ := hP k
  obtain ⟨χ₀, u₀, e₀⟩ := d4 ω (w1.trans hχ)
  have tf : ∀ {P : AutomorphicTensorProduct.Pl k → Prop}, (∀ᶠ w in cofinite, P w) → ∀ᶠ v in cofinite, P (pl v) := fun h =>
    pl.injective.tendsto_cofinite.eventually h
  have tb : ∀ {P : RamanujanSelberg.Pl F → Prop}, (∀ᶠ v in cofinite, P v) → ∀ᶠ w in cofinite, P (pl.symm w) := fun h =>
    pl.symm.injective.tendsto_cofinite.eventually h
  have G : ∀ᶠ v in cofinite, sa π (pl v) = a v ∧ cx χ₀ (pl v) = c v ∧ RamanujanSelberg.sph π (pl v) ∧ ∀ z ∈ a v, ‖z‖ = 1 := by
    filter_upwards [h, tf e₀] with v s e
    obtain ⟨b1, b2⟩ := r2 v _ s.1
    obtain ⟨-, b4⟩ := w2 v _ s.2.1
    exact ⟨b2, Multiset.singleton_inj.1 (e.symm.trans b4), b1, s.2.2⟩
  have cn : ∀ {ψ : Hecke k}, UH ψ → ∀ v : AutomorphicTensorProduct.Pl k, ‖cx ψ v‖ = 1 := fun {ψ} u v => by
    show ‖((ψ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = 1
    rw [Hecke.loc_apply]
    exact u _
  have K : ∀ᶠ w in cofinite, RamanujanSelberg.sph π w ∧ ∀ z ∈ sa π w, ‖z‖ = 1 := by
    have : ∀ᶠ v in cofinite, RamanujanSelberg.sph π (pl v) ∧ ∀ z ∈ sa π (pl v), ‖z‖ = 1 := G.mono fun v g => ⟨g.2.2.1, by
      rw [g.1]; exact g.2.2.2⟩
    simpa using tb this
  have Tπ : Tm {π} := K.mono fun w g => by rw [unitarySatake_singleton_eq]; exact g.2
  refine ⟨?_, fun t => ?_⟩
  · filter_upwards [G, tf (pk π).1] with v g s
    refine ⟨?_, ?_⟩
    · rw [← g.1]
      exact ((pk π).2 _ s).2.1.trans r1
    · rw [← g.2.1]; exact cn u₀ _
  set ψ := χ₀.mul (Hecke.abs k (t * I)) with hψd
  have uψ : UH ψ := unitary_mul_abs_imaginary u₀ t
  have cψ : ∀ v, cx ψ (pl v) = cx χ₀ (pl v) * (RamanujanSelberg.q v : ℂ) ^ (-(t * I)) := fun v => by
    rw [hψd, heckeUniformizerValue_mul, cx_abs_eq_cpow, c1]
  obtain ⟨ε, me, s1, s2⟩ := hFS k hTR π ψ Tπ uψ
  obtain ⟨π₂, -, p1, -⟩ := d1 π
  obtain ⟨π₃, -, p3⟩ := d5 π ψ uψ
  have T₂ : Tm {π₂} := by
    show ∀ᶠ v in cofinite, ∀ a ∈ saI {π₂} v, ‖a‖ = 1
    filter_upwards [K] with w g
    rw [unitarySatake_singleton_eq, ((p1 w).2 g.1)]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    simp [g.2 y hy]
  have T₃ : Tm {π₃} := by
    show ∀ᶠ v in cofinite, ∀ a ∈ saI {π₃} v, ‖a‖ = 1
    filter_upwards [K, p3] with w g e
    rw [unitarySatake_singleton_eq, e]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, cn uψ, g.2 y hy, one_mul]
  have ip := hIP k {π₃} {π₂} T₃ T₂
  have ip3 := hIP k {π₃} {π₃} T₃ T₃
  obtain ⟨b1, -, -, -, b5, -⟩ := hB (AutomorphicTensorProduct.Pl k) _ pk0
  have hSD : IsTwistedSelfDual π (cx ψ) ↔ π₃ = π₂ := by
    constructor
    · intro hs
      by_contra hne
      have hs' : ∀ᶠ w in cofinite, (sa π w).map (cx ψ w * ·) = (sa π w).map (·⁻¹) := hs
      have ee : ∀ᶠ w in cofinite, sa π₃ w = sa π₂ w := by
        filter_upwards [K, p3, hs'] with w g e s
        rw [e, s, (p1 w).2 g.1]
      have m2 : HasPlaceMean (fun v => tr {π₃} v * conj (tr {π₂} v)) ((pr {π₃} {π₃} : ℕ) : ℂ) :=
        b1 _ _ _ (by filter_upwards [ee] with w e; simp only [tr, unitarySatake_singleton_eq, e]) ip3
      have := b5 _ _ _ ip m2
      rw [pairing_singleton_eq_ite, pairing_singleton_eq_ite, if_neg hne, if_pos rfl] at this
      norm_num at this
    · rintro rfl
      show ∀ᶠ w in cofinite, (sa π w).map (cx ψ w * ·) = (sa π w).map (·⁻¹)
      filter_upwards [K, p3] with w g e
      exact e.symm.trans ((p1 w).2 g.1)
  have ME1 : Mean (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) (fun v => tr {π₃} (pl v) * conj (tr {π₂} (pl v))) ((pr {π₃} {π₂} : ℕ) : ℂ) :=
    mean_tr (ι := AutomorphicTensorProduct.Pl k) (q := fun v => (SymplecticTransfer.qv v : ℝ)) (g := fun v => tr {π₃} v * conj (tr {π₂} v)) pl c1 ip
  have ME2 : Mean (RamanujanSelberg.q : RamanujanSelberg.Pl F → ℝ) (fun v => p2 {π} (pl v) * cx ψ (pl v)) (ε : ℂ) :=
    mean_tr (ι := AutomorphicTensorProduct.Pl k) (q := fun v => (SymplecticTransfer.qv v : ℝ)) (g := fun v => p2 {π} v * cx ψ v) pl c1 me
  obtain ⟨f1, -, -, -, -, -⟩ := hB (RamanujanSelberg.Pl F) RamanujanSelberg.q isSummableNormSystem_places
  have E : ∀ᶠ v in cofinite, ((sa π (pl v)).map (cx ψ (pl v) * ·) = (sa π (pl v)).map (·⁻¹) ↔
      (a v).map (c v * ·) = (a v).map fun z => (RamanujanSelberg.q v : ℂ) ^ (t * I) / z) := by
    filter_upwards [G] with v g
    have hu : (RamanujanSelberg.q v : ℂ) ^ (-(t * I)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (q_ne v)]
      exact Complex.exp_ne_zero _
    rw [g.1, cψ, g.2.1, map_tw hu, Complex.cpow_neg, inv_inv]
  have DS : (∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (RamanujanSelberg.q v : ℂ) ^ (t * I) / z) ↔ IsTwistedSelfDual π (cx ψ) := by
    constructor
    · intro hd
      show ∀ᶠ w in cofinite, (sa π w).map (cx ψ w * ·) = (sa π w).map (·⁻¹)
      filter_upwards [tb (E.and hd)] with w x
      have y := x.1.2 x.2
      rwa [pl.apply_symm_apply] at y
    · intro hs
      have hs' : ∀ᶠ w in cofinite, (sa π w).map (cx ψ w * ·) = (sa π w).map (·⁻¹) := hs
      filter_upwards [tf hs', E] with v x y
      exact y.1 x
  refine ⟨pr {π₃} {π₂}, ε, f1 _ _ _ ?_ ME1, f1 _ _ _ ?_ ME2, ?_, ?_⟩
  · filter_upwards [G, tf p3] with v g e
    have h3 : tr {π₃} (pl v) = cx ψ (pl v) * (a v).sum := by
      simp only [tr, unitarySatake_singleton_eq]
      rw [e, Multiset.sum_map_mul_left, Multiset.map_id', g.1]
    have h2 : tr {π₂} (pl v) = ((a v).map (·⁻¹)).sum := by
      simp only [tr, unitarySatake_singleton_eq]
      rw [(p1 _).2 g.2.2.1, g.1]
    rw [h3, h2, conj_sum g.2.2.2, cψ, g.2.1]
    ring
  · filter_upwards [G] with v g
    simp only [p2, unitarySatake_singleton_eq]
    rw [g.1, cψ, g.2.1]
  · intro hd
    have hS := DS.1 hd
    rw [pairing_singleton_eq_ite, if_pos (hSD.1 hS)]
    exact ⟨rfl, s1 hS⟩
  · intro hd
    have hS := mt DS.2 hd
    rw [pairing_singleton_eq_ite, if_neg (mt hSD.2 hS)]
    exact ⟨rfl, s2 hS⟩
end CyclicBaseChange.A.DichotomyMeans
end
end
section
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.DichotomyMeans
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

lemma ev_ne (p a : ℂ) : ∀ᶠ s in 𝓝[≠] p, s ≠ a := by
  by_cases h : a = p
  · subst h
    exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h))

lemma mero_of {L g : ℂ → ℂ} {t : ℝ} (gd : Differentiable ℂ g)
    (ge : ∀ s : ℂ, s ≠ t * I → s ≠ 1 + t * I → g s = (s - t * I) * (s - 1 - t * I) * L s) :
    MeromorphicOn L Set.univ := by
  intro p _
  have d : AnalyticAt ℂ (fun s : ℂ => (s - t * I) * (s - 1 - t * I)) p := by fun_prop
  have A := (gd.analyticAt p).meromorphicAt.div d.meromorphicAt
  refine A.congr ?_
  filter_upwards [ev_ne p (t * I), ev_ne p (1 + t * I)] with s a b
  have a' : s - t * I ≠ 0 := sub_ne_zero.2 a
  have b' : s - 1 - t * I ≠ 0 := fun h => b (by linear_combination h)
  simp only [Pi.div_apply]
  rw [ge s a b]
  field_simp

lemma bdd_of {T : Pl F → Multiset ℂ} {c : Pl F → ℂ} {S : Finset (Pl F)} {M : ℕ}
    (hT : ∀ v ∉ S, (T v).card ≤ M ∧ (∀ z ∈ T v, ‖z‖ = 1) ∧ ‖c v‖ = 1) (t : ℝ) :
    Bdd fun v => (T v).sum * (c v * (q v : ℂ) ^ (-(t * I))) := by
  refine ⟨M, ?_⟩
  have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  filter_upwards [this] with v hv
  obtain ⟨b1, b2, b3⟩ := hT v hv
  have h0 : 0 < q v := by linarith [(isSummableNormSystem_places (F := F)).1 v]
  rw [norm_mul, norm_mul, b3, Complex.norm_cpow_eq_rpow_re_of_pos h0]
  simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, neg_zero, Real.rpow_zero,
    mul_one]
  exact (norm_sum_le b2).trans (by exact_mod_cast b1)

omit [NumberField F] in
lemma bdd_neg {g : Pl F → ℂ} (h : Bdd g) : Bdd fun v => -1 * g v := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun v hv => by simpa using hv⟩

end CyclicBaseChange.A.DichotomyMeans
namespace CyclicBaseChange.A
open RamanujanSelberg DichotomyMeans

theorem orthogonalSymplecticDichotomy_of_frobeniusSchurSign (hE : ExtSq) (hFS : FrobeniusSchurSign) (hIP : TemperedTraceOrthogonality) (hD : Dua) (hP : PlK) (hL : LogEulerProductOrderEqMean) (hB : DirichletMeanRules₂) (hC : FieldModelCorrespondenceExists) (hM : TotallyRealOrCMModelExists) :
    OrthogonalSymplecticDichotomy := by
  intro F _ _ hF f χ a c hχ h
  obtain ⟨g1, g2⟩ := aut hM hC hP hD hIP hFS hB hF f χ a c hχ h
  have ex := hE F f χ a c hχ (h.mono fun v x => ⟨x.1, x.2.1⟩)
  have hbad : ∀ᶠ v in cofinite, ((a v).card = f.n ∧ ‖c v‖ = 1) ∧ ∀ z ∈ a v, ‖z‖ = 1 :=
    g1.and (h.mono fun v x => x.2.2)
  have hfin := Filter.eventually_cofinite.1 hbad
  filter_upwards [ex, eventually_ge_atTop hfin.toFinset] with S e hS
  obtain ⟨L, L', x, t₀, e1, e2, m', g, gd, ge⟩ := e
  have hv : ∀ v ∉ S, ((a v).card = f.n ∧ ‖c v‖ = 1) ∧ ∀ z ∈ a v, ‖z‖ = 1 := by
    intro v hv
    by_contra hc
    exact hv (hS (hfin.mem_toFinset.2 hc))
  have hT1 : ∀ v ∉ S, (exteriorSquareProducts (a v)).card ≤ f.n.choose 2 ∧ (∀ z ∈ exteriorSquareProducts (a v), ‖z‖ = 1) ∧ ‖c v‖ = 1 := fun v h' => by
    obtain ⟨⟨b1, b2⟩, b3⟩ := hv v h'
    exact ⟨by rw [card_exteriorSquareProducts, b1], norm_eq_one_of_mem_exteriorSquareProducts b3, b2⟩
  have hT2 : ∀ v ∉ S, (sym2 (a v)).card ≤ f.n + f.n.choose 2 ∧ (∀ z ∈ sym2 (a v), ‖z‖ = 1) ∧ ‖c v‖ = 1 := fun v h' => by
    obtain ⟨⟨b1, b2⟩, b3⟩ := hv v h'
    exact ⟨by rw [card_sym2, b1], norm_sym2 b3, b2⟩
  obtain ⟨L₁, E1, M1, O1, R1⟩ := one hL hT1 (mero_of gd ge) e1
  obtain ⟨L₂, E2, M2, O2, R2⟩ := one hL hT2 m' e2
  obtain ⟨b1, b2, b3, -, b5, -⟩ := hB (Pl F) q isSummableNormSystem_places
  have key : ∀ t : ℝ, ∃ e e' : ℤ, meromorphicOrderAt L₁ (1 + t * I) = ((-e : ℤ) : WithTop ℤ) ∧
      meromorphicOrderAt L₂ (1 + t * I) = ((-e' : ℤ) : WithTop ℤ) ∧ (e = 0 ∨ e = 1) ∧ (e' = 0 ∨ e' = 1) ∧
      ((∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (q v : ℂ) ^ (t * I) / z) → e + e' = 1) ∧
      (¬ (∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (q v : ℂ) ^ (t * I) / z) → e + e' = 0) := by
    intro t
    obtain ⟨e, o1, m1⟩ := R1 t
    obtain ⟨e', o2, m2⟩ := R2 t
    obtain ⟨d, ε, n1, n2, y1, y2⟩ := g2 t
    have B1 := bdd_of hT1 t
    have B2 := bdd_of hT2 t
    have s1 := b1 _ (fun v => (a v).sum ^ 2 * (c v * (q v : ℂ) ^ (-(t * I)))) _
      (Eventually.of_forall fun v => by rw [← add_mul, sym2_add]) (b2 _ _ _ _ B2 B1 m2 m1)
    have s2 := b1 _ (fun v => ((a v).map (· ^ 2)).sum * (c v * (q v : ℂ) ^ (-(t * I)))) _
      (Eventually.of_forall fun v => by rw [← sym2_sub]; ring)
      (b2 _ _ _ _ B2 (bdd_neg B1) m2 (b3 _ _ (-1) m1))
    have u1 : (e' : ℂ) + e = d := b5 _ _ _ s1 n1
    have u2 : (e' : ℂ) + -1 * e = ε := b5 _ _ _ s2 n2
    have w1 : e' + e = (d : ℤ) := by exact_mod_cast u1
    have w2 : e' - e = ε := by
      have : ((e' - e : ℤ) : ℂ) = ε := by push_cast; linear_combination u2
      exact_mod_cast this
    refine ⟨e, e', o1, o2, ?_⟩
    by_cases hDt : ∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (q v : ℂ) ^ (t * I) / z
    · obtain ⟨z1, z2⟩ := y1 hDt
      subst z1
      refine ⟨by omega, by omega, fun _ => by omega, fun h => absurd hDt h⟩
    · obtain ⟨z1, z2⟩ := y2 hDt
      subst z1
      refine ⟨by omega, by omega, fun h => absurd h hDt, fun _ => by omega⟩
  have nz : ∀ {L₀ : ℂ → ℂ}, MeromorphicOn L₀ Set.univ → (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L₀ s = 0) →
      (∀ t : ℝ, ∃ e : ℤ, meromorphicOrderAt L₀ (1 + t * I) = ((-e : ℤ) : WithTop ℤ) ∧ (e = 0 ∨ e = 1)) → NoZero L₀ := by
    intro L₀ hm ho hk
    refine ⟨hm, fun s hs => ?_⟩
    rcases hs.lt_or_eq with h1 | h1
    · exact .inl (ho s h1)
    · obtain ⟨e, q1, q2⟩ := hk s.im
      have es : (1 : ℂ) + s.im * I = s := by
        apply Complex.ext <;> simp [← h1]
      rw [es] at q1
      rcases q2 with rfl | rfl
      · exact .inl (by simpa using q1)
      · exact .inr ⟨h1.symm, by simpa using q1⟩
  refine ⟨L₁, L₂, E1, E2, nz M1 O1 fun t => ?_, nz M2 O2 fun t => ?_, fun t => ?_⟩
  · obtain ⟨e, e', o1, -, u, -⟩ := key t
    exact ⟨e, o1, u⟩
  · obtain ⟨e, e', -, o2, -, u, -⟩ := key t
    exact ⟨e', o2, u⟩
  · obtain ⟨e, e', o1, o2, u, u', y1, y2⟩ := key t
    rw [o1, o2]
    by_cases hDt : ∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (q v : ℂ) ^ (t * I) / z
    · rw [if_pos hDt]
      have := y1 hDt
      have e3 : -e + -e' = -1 := by omega
      exact_mod_cast e3
    · rw [if_neg hDt]
      have := y2 hDt
      have e3 : -e + -e' = 0 := by omega
      exact_mod_cast e3

end CyclicBaseChange.A
end
end
section
namespace CyclicBaseChange
open A
theorem A.op : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh
theorem A.asFMain : AsF := asF' A.op.core.gl
theorem sym2GL3 : SymmetricSquareAdjointLiftsGL3 := A.sym2GL3 (a1' A.op) (tm5 A.op.op4.op3.op2.tensorSymmetricClause_cmField) dual_cusp_form_properties plK' corrEx modF
theorem frobSchur : FrobSchur := A.frobSchur (fS' A.op) dual_cusp_form_properties plK' meanB corrEx modF
end CyclicBaseChange
end
section
namespace CyclicBaseChange
open A
theorem asaiPole : AsaiPole := A.asaiPole A.asFMain corrEx A.modQ plK'
theorem orthogonalSymplecticDichotomy_of_exteriorSquare (h : ExtSq) : OrthogonalSymplecticDichotomy := A.orthogonalSymplecticDichotomy_of_frobeniusSchurSign h (fS' A.op) ip' dual_cusp_form_properties plK' logEulerProductOrderEqMean_holds meanB corrEx modF
theorem A.symmSquare_GL3_exact : A1x := a1x A.op (a1c' A.op) (tm5 A.op.op4.op3.op2.tensorSymmetricClause_cmField) dual_cusp_form_properties plK'
end CyclicBaseChange
end
section
namespace CyclicBaseChange
open A A.AsaiPoleEmbedding
theorem asaiPoleAll (hE : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    Module.finrank K L = 2 → Nonempty (CMBaseChange.Emb K L)) : AsaiPoleAll :=
  asaiPole' (twistedAsaiOrdersAnyBase_of A.op.core.gl (asaiPoleAnyBase_of_flicker_distinction hE (globP dominatedFamilyContinuation_holds) (dist hkE)) (unramifiedHeckeExtensionAnyBase_of hE (SolubleTowers.extC SolubleTowers.extA)) (splitStrongMultiplicityOneAnyBase_of (SolubleTowers.splitC A.op.core.gl))) corrEx quadraticModelAnyBase_holds
end CyclicBaseChange
end
