import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev gaussFieldAlgebraOverPadicAlgCl {n : ℕ} (G : GaussField₂ p n) : Algebra (Qb p) G.CC := (G.io.comp (algebraMap (Qb p) ℂ_[p])).toAlgebra

theorem algebraicIndependent_theta_over_algClosure {n : ℕ} (G : GaussField₂ p n) : letI := gaussFieldAlgebraOverPadicAlgCl G; AlgebraicIndependent (Qb p) G.θ :=
  letI := gaussFieldAlgebraOverPadicAlgCl G
  algebraicIndependent_theta_over_constants G fun c => (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩

open Classical in
def scaledLatticeFactor (p : ℕ) [Fact p.Prime] {n : ℕ} (J : Set (Fin n)) (N : ℕ) (l : Fin n) : Qb p := if l ∈ J then 1 else (p : Qb p) ^ N

theorem scaledLatticeFactor_ne_zero {n : ℕ} (J : Set (Fin n)) (N : ℕ) (l : Fin n) : (scaledLatticeFactor p J N l : Qb p) ≠ 0 := by
  unfold scaledLatticeFactor
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

variable {X : Ctx p} {A : Arith X} {M M' : Mod X}

theorem form_scale₂ (z : Pt M) (J : Set (Fin (M.d + 1))) (N : ℕ) (l : Fin (M.d + 1)) (a : M.B) :
    form ((z.scale J N).c l) a = algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l) * form (z.c l) a := by
  simp only [form, Pt.scale, scaledLatticeFactor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · simp
  · simp; ring

theorem smul_sc0 (σ : padicAbsGaloisGroup p) {n : ℕ} (J : Set (Fin n)) (N : ℕ) (l : Fin n) :
    σ • algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l) = algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l) := by
  change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ _ = _
  unfold scaledLatticeFactor
  split_ifs
  · rw [map_one, map_one]
  · rw [map_pow, map_natCast, map_pow, map_natCast]

theorem smul_sc (σ : padicAbsGaloisGroup p) {n : ℕ} (J : Set (Fin n)) (N : ℕ) (l : Fin n) (a : ℂ_[p]) :
    σ • (algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l) * a) = algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l) * σ • a :=
  (map_mul (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) _ _).trans (congrArg (· * σ • a) (smul_sc0 σ J N l))

theorem alg_scale (z : Pt M) (J : Set (Fin (M.d + 1))) (N : ℕ) (h : z.Alg A) : (z.scale J N).Alg A := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨U, hU, fun u hu v hv => ⟨(h u hu v hv).1, fun j => ?_⟩⟩
  rw [form_scale₂, form_scale₂, (h u hu v hv).2, smul_sc]
  ring

theorem scale_grp (z : Pt M) (J : Set (Fin (M.d + 1))) (N : ℕ) {U : Subgroup (padicInertiaSubgroup p)} (h : z.Grp U) :
    (z.scale J N).Grp U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun u hu v hv j => ?_⟩
  rw [form_scale₂, form_scale₂, h.2.2.2 u hu v hv, smul_sc]
  ring

theorem grp_of_le_of_isOpen (z : Pt M) {U U' : Subgroup (padicInertiaSubgroup p)} (h : z.Grp U) (h' : IsOpen (U' : Set (padicInertiaSubgroup p)))
    (hle : U' ≤ U) : z.Grp U' :=
  ⟨h', hle.trans h.2.1, fun σ hσ => h.2.2.1 σ (hle hσ), fun u hu => h.2.2.2 u (hle hu)⟩

theorem gens_of_le_of_isOpen (T : Pre0 A) {V : Subgroup X.F} {B : Finset T.KK} {U U' : Subgroup (padicInertiaSubgroup p)}
    (h : Gens T V B U) (h' : IsOpen (U' : Set (padicInertiaSubgroup p))) (hle : U' ≤ U) : Gens T V B U' :=
  ⟨h', h.2.1, h.2.2.1, fun u hu => h.2.2.2 u (hle hu)⟩

theorem pointDifferentials_scale (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : Pre A) (z : Pt M)
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphisms A M.V) {g : Fin (M.d + 1) → T.KK} (h : OmZ T.toPre0 z g)
    (J : Set (Fin (M.d + 1))) (N : ℕ) :
    OmZ T.toPre0 (z.scale J N) fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l := fun l =>
  characterDifferential_congr _ (characterDifferential_smul hg ho T M.ex.1 (hw l) (h l) (scaledLatticeFactor p J N l)).2 fun v _ => (form_scale₂ z J N l _).symm

theorem exists_hyperplane_points_tendsto_branch_place (hg : CrossedProductTowers.GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (hl : LimitProperties) (T : Pre A) (z : Pt M)
    [FiniteDimensional (RatFunc (Qb p)) (T.M M.V)] (hn : HyperplanePointsTendToPlace (Qb p) (T.M M.V))
    (hw : ∀ l, (fun v => form (z.c l) (M.ab v)) ∈ WeightOneHomomorphisms A M.V) {g : Fin (M.d + 1) → T.KK} (h : OmZ T.toPre0 z g)
    (J : Set (Fin (M.d + 1))) {O : Place (Qb p) T.KK} {ν : X.F} (hν : T.Gen M.V O ν)
    (hold : ∀ j ∈ J, form (z.c j) (M.ab ν) = 0) (hnew : ∃ l, form (z.c l) (M.ab ν) ≠ 0) (hne : ∃ j ∈ J, g j ≠ 0) :
    ∃ io : ℕ → (T.KK →+* z.G.CC), (∀ N, IsEmbeddingOverAlgClosure₃ T.toPre0 z.G (io N)) ∧
      (∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∑ l, z.G.θ l * io N (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l) = 0) ∧
      ∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) (hyperfilter ℕ) (𝓝 0) := by
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, characterDifferential_mem hg ho T hV (hw l) (h l)⟩
  obtain ⟨b, hb⟩ := exists_place_below₃ hg T.toPre0 hV O
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  have hdx := dx_ne_zero_of_uniformiser b ht
  have hv := fun l => (value_at_generator_eq_zero_iff_regular₂ hg ho T hV (hw l) (g := g0 l) (h l) hb hν ht).2.1
  obtain ⟨l, hl0⟩ := hnew
  obtain ⟨φ, h1, h2⟩ := hn z.G.CC _ g0 z.G.θ J b (fun N => (p : Qb p) ^ N) (scaledLatticeFactor p J) (hyperfilter ℕ) (algebraicIndependent_theta_over_algClosure z.G)
    (by obtain ⟨j, hj, h0⟩ := hne; exact ⟨j, hj, fun h1 => h0 (congrArg Subtype.val h1)⟩)
    ⟨l, fun hl => hl0 (hold l hl), fun j hj => by
      have a1 := (b.1.valuation_le_one_iff _).mpr ((hv j).mp (hold j hj))
      have a2 : 1 < b.1.valuation (g0 l / dx (Qb p) (T.M M.V) t) :=
        lt_of_not_ge fun h3 => hl0 ((hv l).mpr ((b.1.valuation_le_one_iff _).mp h3))
      have a3 := a1.trans_lt a2
      rw [map_div₀, map_div₀] at a3
      exact (div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).mpr hdx)).mp a3⟩
    (fun N => ⟨pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), fun j =>
      ⟨fun hj => if_pos hj, fun hj => if_neg hj⟩⟩)
    (by
      simp only [map_pow, map_natCast, norm_pow, z.G.norm_p]
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_).mono_left Nat.hyperfilter_le_atTop
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  obtain ⟨io, h3, h4⟩ := exists_embeddings_tendsto_place₂ hg hl T.toPre0 hV O z.G (hyperfilter ℕ) (fun N => (φ N : T.M M.V →+* z.G.CC))
    (fun N s => (φ N).commutes s) fun a => by
      refine Iff.trans ?_ (h2 a)
      refine (valuation_lt_one_iff_map_of_inv_mem_iff b.1 O.1 (algebraMap (T.M M.V) T.KK) a ?_).symm
      rw [← hb]
      rfl
  refine ⟨io, fun N => (h3 N).1, h1.mono fun N hN => ?_, h4⟩
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hN
  congr 1
  refine Eq.trans ?_ ((h3 N).2 (scaledLatticeFactor p J N l • g0 l))
  congr 1
  exact (Algebra.smul_def _ _).symm

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_ne_automorphisms_agree_on_generators₂ (T : Pre A) {V : Subgroup X.F} {n : ℕ} (G : GaussField₂ p n)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hc : OrbitCountBound (Qb p) (T.M V)) (g : Fin n → T.M V) (hne : g ≠ 0)
    (J : Set (Fin n)) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (hB : Gens T.toPre0 V B U)
    (hgB : ∀ l, (g l : T.KK) ∈ B) :
    ∃ d : ℕ, ∀ (N : ℕ) (io : T.KK →+* G.CC), IsEmbeddingOverAlgClosure₃ T.toPre0 G io →
      ∑ l, G.θ l * io (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l) = 0 →
      ∀ (σ : Fin (d + 1) → RingAut G.CC) (u : Fin (d + 1) → padicInertiaSubgroup p), (∀ i, u i ∈ U ∧ G.IsIsometricAutomorphismOver (σ i) (u i)) →
        ∃ i j, i ≠ j ∧ ∀ b ∈ B, σ i (io b) = σ j (io b) := by
  classical
  letI := gaussFieldAlgebraOverPadicAlgCl G
  obtain ⟨m, f, hf, hsp⟩ : ∃ (m : ℕ) (f : Fin m → T.M V), LinearIndependent (Qb p) f ∧
      Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g) := by
    haveI : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g))
    refine ⟨_, (Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · refine (hne (funext fun l => ?_)).elim
      have : g l ∈ Submodule.span (Qb p) (Set.range f) := hsp ▸ Submodule.subset_span ⟨l, rfl⟩
      simpa using this
    · exact h
  refine ⟨(FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat, fun N io hio h0 σ u hσ => ?_⟩
  obtain ⟨hfin, hcard, -⟩ := hc G.CC n m (fun l => scaledLatticeFactor p J N l • g l) G.θ f (algebraicIndependent_theta_over_algClosure G) hf hm (by
    rw [hsp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨l, rfl⟩
      have : g l = (scaledLatticeFactor p J N l : Qb p)⁻¹ • scaledLatticeFactor p J N l • g l := by rw [smul_smul, inv_mul_cancel₀ (scaledLatticeFactor_ne_zero J N l), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rintro _ ⟨l, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  choose e he1 he2 he3 using fun i => hB.2.2.2 (u i) (hσ i).1
  have hinv : ∀ i, ∀ b ∈ B, T.act (e i)⁻¹ b = b := fun i b hb => by
    conv_lhs => rw [← he3 i b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hK : ∀ i s, σ i (io (T.act (e i)⁻¹ (algebraMap (Qb p) T.KK s))) = G.io (algebraMap (Qb p) ℂ_[p] s) := fun i s => by
    rw [T.semi, hio, (hσ i).2.2.1]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : ((((e i)⁻¹ : T.E) : ArithSemidirectProduct₂ A).right : padicAbsGaloisGroup p) = (u i : padicAbsGaloisGroup p)⁻¹ := by rw [← he2]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u i : padicAbsGaloisGroup p).apply_symm_apply s)
  let φ : Fin ((FunctionFieldAdelesRiemannRoch.sysDeg (Qb p) f).toNat + 1) → (T.M V →ₐ[Qb p] G.CC) := fun i =>
    { ((σ i).toRingHom.comp (io.comp (T.act (e i)⁻¹ : T.KK ≃+* T.KK).toRingHom)).comp (algebraMap (T.M V) T.KK) with
      commutes' := hK i }
  have hφ : ∀ i a, φ i a = σ i (io (T.act (e i)⁻¹ a)) := fun i a => rfl
  have hmem : ∀ i, φ i ∈ HyperplanePointSet (Qb p) (fun l => scaledLatticeFactor p J N l • g l) G.θ := fun i => by
    change ∑ l, G.θ l * φ i (scaledLatticeFactor p J N l • g l) = 0
    rw [← map_zero (σ i), ← h0, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, hφ, hinv i _ (hgB l), map_mul, map_mul, map_mul, (hσ i).2.2.2, hio,
      (hσ i).2.2.1]
    congr 2
    exact congrArg G.io (smul_sc0 (u i : padicAbsGaloisGroup p) J N l).symm
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ φ i = φ j := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective φ := fun i j h => by_contra fun h' => hcon i j h' h
    have := Set.ncard_le_ncard (s := Set.range φ) (by rintro _ ⟨i, rfl⟩; exact hmem i) hfin
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  refine ⟨i, j, hij, fun b hb => ?_⟩
  have := congrArg (fun ψ => ψ ⟨b, hB.2.1 b hb⟩) h
  simp only [hφ] at this
  rwa [hinv i b hb, hinv j b hb] at this

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
