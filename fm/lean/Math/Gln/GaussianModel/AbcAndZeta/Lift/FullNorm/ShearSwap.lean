import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Rules
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Perturbation
import Gln.ForMathlib.Polynomial.ProjectiveLine.PrimeFieldPoint
later_mathlib

open NumberField Function Discrete CatZeroCone EuclideanCone ModP Filter Topology Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ κ}
  {a c a' c' : κ → DigitProfile} {m n : ℕ} {V U : SampleSpace → R}

open LocalFrame

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) A
local notation "red" => ResiduePoint.red (place Φ)

section HasFullNorm

open AdelicModel

variable {P : SpectralMeasure.PolynomialCoords κ} {γ : DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {ϱ : ℝ≥0} (h : A.HasFullNorm (fun _ => γ) W) (le : ∀ i, a i ≤ ϱ • γ)
include h le

omit [DecidableEq κ] in
theorem HasFullNorm.randomTaylorCoeffs (s) : A.HasFullNorm a (P.randomTaylorCoeffs W s) :=
  (h.linearMap (T := (P.chart s).toLinearMap) (P.chart s).isUnit_det'.ne_zero).of_le_smul le

omit [DecidableEq κ] in
theorem HasFullNorm.taylorNormLoss_eq : A.taylorNormLoss P a W = 0 := by
  simp [taylorNormLoss, (h.randomTaylorCoeffs le _).normLoss_eq]

theorem HasFullNorm.isLocalDegreeCondition_digitPoint {ϱ' : ℝ≥0} (le' : ∀ i, c i ≤ ϱ' • γ) {s b}
    (contact : P.HasLocalParabolicDegreeGE a c b) :
    IsLocalDegreeCondition P a W s b (A.digitPoint c (P.randomTaylorCoeffs W s)) :=
  have full := h.randomTaylorCoeffs le' s
  ⟨inferInstance, c, _, full.isCompactlySupported, full.absorbsTranslation, by
    simpa [h.taylorNormLoss_eq le]⟩

end HasFullNorm

section Exact

open DigitProfile

variable {l l' : ℝ} {θ : DigitProfile} (ha : IsPencilProfile n l l' a c)
  (full : EqOneOnSupport θ a) {W : SampleSpace → κ ⊕ κ → 𝓞 F} (near : A.HasFullNorm (fun _ => θ) W)
include full

omit [DecidableEq κ] in
include ha in
theorem IsPencilProfile.exists_le_smul : ∃ M : ℝ≥0, ∀ x, Sum.elim a c x ≤ M • θ :=
  (exists_le_smul_one _).imp fun _ => EqOneOnSupport.le_smul
    (Sum.rec full (full.of_le ha.le))

theorem LocalFrame.hasFullContact_pencil {r : ℝ≥0} (ne : r ≠ 0)
    (small : (linearPolynomialCoords κ).HasSmallGaps (r • Sum.elim a c)) :
    (pencil A ha near.isLocal).HasFullContact r := by
  obtain ⟨M, le⟩ := ha.exists_le_smul full
  set C := Sum.elim a c
  have test (s) : (pencil A ha near.isLocal).IsCondition s (A.digitPoint (r • C) (charted s W))
      (profileInner C (r • C)) :=
    near.isLocalDegreeCondition_digitPoint le (ϱ' := r * M)
      (fun x => by grw [Pi.smul_apply, le, smul_smul]) small.hasLocalParabolicDegreeGE
  have value : profileInner C (r • C) = r * pencilNorm a c ^ 2 := by
    rw [profileInner_smul_right, Real.sq_sqrt (profileInner_nonneg ..)]
  exact ⟨ne.bot_lt, by simpa only [value, digitPoint_smul] using! test⟩

theorem LocalFrame.isCondition_smul_of_hasFullNorm {s} {y : A} [IsCentered y]
    (absorbs : A.AbsorbsTranslation (fun _ => θ) (charted s W · ∘ .inl) (A.reduce y)) (t : ℝ≥0) :
    (pencil A ha near.isLocal).IsCondition s (t • y) (t * profileMass c + gapWeight a c t - 0) :=
  isCondition_smul_of_eq_one ha _ (near.isCompactlySupported <| .inl ·)
    (by simp [near.taylorNormLoss_eq (ha.exists_le_smul full).choose_spec]) full absorbs

end Exact

theorem IsWindowSum.isOpposite_reducedDigitPoint {θ : DigitProfile} (h : IsWindowSum Φ.p m θ)
    (uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U)) {o}
    (ho : IsOppositeInfo (pair (coordMod Φ.basis m ∘ V) (coordMod Φ.basis m ∘ U)) o) :
    IsOpposite (Φ.reducedDigitPoint (fun _ => θ) V)
      (Φ.reducedDigitPoint (fun _ => θ) U ∔ red o) := by
  rw [h.reducedDigitPoint_digitPoint uniform.fst, h.reducedDigitPoint_digitPoint uniform.snd,
    ← Φ.place.red_info_coneAdd ho uniform.uniform_pair]
  exact Φ.place.isOpposite_red_info ho uniform.uniform_pair

open ParabolicBundle LimitBundleFiltration InterpolationProblem

theorem primeFieldPoint_coe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] (w : ZMod p) :
    primeFieldPoint p K w = (w.val : K) := congrArg OnePoint.some (ZMod.natCast_val w).symm

variable {θ : DigitProfile} {t lo t' lo' τ : ℝ≥0}

variable (Φ a c m V U θ t lo) in
structure LocalFrame.NarrowPencil where
  {n : ℕ} {l l' : ℝ}
  pos : 0 < l
  inside : θ.IsSupportedIn n l l'
  isWindowSum : IsWindowSum Φ.p m θ
  eqOneOnSupport : EqOneOnSupport θ a
  uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U)
  step : AddsDigitOn a c (Set.Icc lo (Φ.p * t))
  lt : t < lo

omit [DecidableEq κ] in
theorem IsWindowSum.nonempty_narrowPencil (h : IsWindowSum Φ.p m θ) (full : EqOneOnSupport θ a)
    (uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U))
    (step : AddsDigitOn a c (Set.Ioc t (Φ.p * t))) (lt : t < lo) :
    Nonempty (Φ.NarrowPencil (cutBelow a c lo) c m V U θ t lo) := by
  obtain ⟨n, l, pos, l', inside⟩ := h.isCompactlySupported
  obtain ⟨c_le, le_a⟩ : cutBelow a c lo ∈ Set.Icc c a := cutBelow_mem_Icc step.le
  have narrow : AddsDigitOn (cutBelow a c lo) c (Set.Icc lo (Φ.p * t)) :=
    { interlaced k := ⟨c_le k, fun i μ => (le_a k (i + 1) μ).trans ((step.interlaced k).drop_le i μ)⟩
      le_add k i μ pos := (NNReal.coe_le_coe.2 (le_a k i μ)).trans (step.le_add k i μ pos)
      mem ne := (lt_and_ne_of_cutBelow_ne ne).imp le_of_lt (step.mem · |>.2) }
  exact ⟨pos, inside, h, full.of_le le_a, uniform, narrow, lt⟩

namespace LocalFrame.NarrowPencil

variable (g : Φ.NarrowPencil a c m V U θ t lo) {j j' : ℕ} {r : R} {u : 𝓞 F} {W W' : SampleSpace → R}
  {s : AlgebraicClosure (ZMod Φ.p)} {γ : Type} {Z : SampleSpace → γ} {o : A}

local notation "𝐳" => Φ.reducedDigitPoint fun _ => θ
local notation "φ" j:max => RationalMap.pow _ (Φ.p ^ j)

omit [DecidableEq κ] in
theorem profile : IsPencilProfile g.n g.l g.l' a c :=
  ⟨g.pos, fun k i μ ne => g.inside (by simp [g.eqOneOnSupport k i μ ne]), g.step.interlaced⟩

include g in
theorem hasFullNorm : A.HasFullNorm (fun _ => θ) (Φ.pairSheetImages V U) :=
  g.isWindowSum.hasFullNorm_hom (C := Φ.prod) g.uniform

abbrev pencil : InterpolationProblem A := LocalFrame.pencil A g.profile g.hasFullNorm.isLocal

omit [DecidableEq κ] in
include g in
theorem hasWindowModulus : HasWindowModulus Φ.p m a := ⟨θ, g.isWindowSum, g.eqOneOnSupport⟩

theorem pencil_fibre (gap : ∀ k i μ, a k i μ ≠ c k i μ → Φ.hom r k = u) :
    g.pencil.fibre u = ζ a (V + r • U) ∔ ζ c U := by
  let T := Matrix.toLin' (m := κ ⊕ κ) (n := κ ⊕ κ) (.fromBlocks 1 (.diagonal (Φ.hom r · - u)) 0 1)
  have graded (x) (ne : Φ.hom r x ≠ u) : a x ≤ c x :=
    fun i μ => (not_imp_comm.1 (gap x i μ) ne).le
  have sheared : Φ.pairSheetImages (V + r • U) U = T ∘ charted u (Φ.pairSheetImages V U) := funext fun o => by
    simp [T, Matrix.fromBlocks_mulVec, funext_iff, Matrix.mulVec_diagonal, sub_mul]
  have respects : ∀ i j, T.toMatrix' i j ≠ 0 → Sum.elim a c i ≤ Sum.elim a c j := by
    simp +contextual [T, Matrix.one_apply, Matrix.diagonal_apply, sub_eq_zero, graded]
  rw [← g.hasWindowModulus.digitPoint_pairSheetImages g.step.le (g.uniform.pair_add_smul r), sheared]
  exact (A.digitPoint_linearMap (g.hasFullNorm.isLocal.comp _) (by simp [T]) respects).symm

abbrev redSolution :
    LimitBundleFiltration (A.LimitFibre Φ.place) := Φ.place.redBundleFiltration g.pencil.solution

theorem hasFullContact : g.pencil.HasFullContact 1 :=
  hasFullContact_pencil g.profile g.eqOneOnSupport g.hasFullNorm one_ne_zero
    fun (k, ⟨0, _⟩) => by simpa using! g.step.le_add k

theorem neg_le_inner_fibre (ho : IsOppositeInfo Z o) (s) :
    -(profileMass a + profileMass c) ≤ ⟪g.redSolution.fibre s, red o⟫ :=
  (neg_le_inner_redBundleFiltration _ _ g.hasFullContact.isMean_solution ho).trans
    (inner_const_le_inner_fibre ..)

theorem inner_add_inner_le_profileMass (hW : UniformMod (Φ.basis.prod Φ.basis) m (pair W W')) (s) :
    ⟪g.redSolution.fibre s, 𝐳 W⟫ + ⟪g.redSolution.fibre s, 𝐳 W'⟫ ≤
      profileMass a + profileMass c := by
  rw [g.isWindowSum.reducedDigitPoint_digitPoint hW.fst,
    g.isWindowSum.reducedDigitPoint_digitPoint hW.snd]
  exact Φ.inner_add_inner_le_of_coneAdd_eq hW.uniform_pair (Φ.red_info_pair hW.uniform_pair).symm
    (g.neg_le_inner_fibre · s)

include g in
theorem profileMass_le_inner (hW : UniformMod (Φ.basis.prod Φ.basis) m (pair W W')) :
    profileMass a ≤ ⟪red (ζ a W ∔ ζ c W'), 𝐳 W⟫ ∧ profileMass c ≤ ⟪red (ζ a W ∔ ζ c W'), 𝐳 W'⟫ := by
  have sees {b b' W W'} (one : EqOneOnSupport θ b) (hW : UniformMod Φ.basis m W)
      (hW' : IsLocal W') :
      profileMass b ≤ ⟪red (ζ b W ∔ ζ b' W'), 𝐳 W⟫ := by
    have covers : HasWindowModulus Φ.p m ((fun _ => θ) + b) := ⟨θ, g.isWindowSum, fun k i μ ne =>
      (g.isWindowSum.isIndicator k i μ).elim (fun zero => one k i μ (by simpa [zero] using ne)) id⟩
    have own : ⟪ζ (fun _ => θ) W, ζ b W⟫ = profileMass b := by
      rw [covers.inner_digitPoint_eq_profileInner hW, profileInner_comm,
        one.profileInner_eq_profileMass]
    have acute : 0 ≤ ⟪ζ b' W', ζ (fun _ => θ) W⟫ :=
      (g.isWindowSum.hasFullNorm_hom hW).inner_digitPoint_nonneg
        (Φ.isFinitelySupported_digitPoint hW')
    grw [← Φ.inner_le_inner_red, inner_comm, ← inner_add_inner_le, own, inner_comm,
      ← acute, add_zero]
  exact ⟨sees g.eqOneOnSupport hW.fst hW.snd.isLocal,
    coneAdd_comm (ζ c W') _ ▸ sees (g.eqOneOnSupport.of_le g.step.le) hW.snd hW.fst.isLocal⟩

theorem isCondition_infty : g.pencil.IsCondition .infty ((Φ.p * t) • ζ (fun _ => θ) U)
    (Φ.p * t * profileMass c - 0 + g.pencil.degree) :=
  isCondition_add_degree (t := Φ.p * t)
    (isCondition_smul_of_hasFullNorm _ g.eqOneOnSupport g.hasFullNorm
    (by simpa using! (g.isWindowSum.hasFullNorm_hom g.uniform.snd).absorbsTranslation) _)
    fun _ _ _ ne => (g.step.mem ne).2

theorem degree_le_degree_redBundleFiltration : g.pencil.degree ≤ g.redSolution.degree := by
  let y (W) := ζ (fun _ => θ) W
  have tops (w : ℕ) (τ : ℝ≥0) : g.pencil.IsCondition (w : 𝓞 F) (τ • y (V + (w : R) • U))
      (τ * profileMass c + gapWeight a c τ - 0) := by
    have top : (charted (w : 𝓞 F) (Φ.pairSheetImages V U) · ∘ .inl) = Φ.hom ∘ (V + (w : R) • U) := by
      simp [funext_iff]
    exact isCondition_smul_of_hasFullNorm g.profile g.eqOneOnSupport g.hasFullNorm
      (top ▸ (g.isWindowSum.hasFullNorm_hom (g.uniform.pair_add_smul w).fst).absorbsTranslation) τ
  have linear (w : ℕ) :
      g.pencil.IsCondition (w : 𝓞 F) (lo • y (V + (w : R) • U)) (lo * profileMass a - 0) :=
    isCondition_mul_profileMass_sub_of_le_gaps (tops w _) fun _ _ _ ne => (g.step.mem ne).1
  have meets := g.hasFullContact.degreeLE_solution.mono (add_zero g.pencil.degree).ge
  have keeps {u : 𝓞 F} {x b} (test : g.pencil.IsCondition u x b) :
      b ≤ localParabolicDegree (Φ.toResidue u) (red x) g.redSolution := by
    simpa using meets.le_localParabolicDegree (P := Φ.place) le_rfl g.lt
      (hub := g.isCondition_infty)
      (linear ·) (residue := by simp)
      (cap := fun w => g.inner_add_inner_le_profileMass (g.uniform.pair_add_smul w) _) test
  let v := g.redSolution.fibre (Φ.toResidue 0)
  have seen : lo * profileMass a ≤ lo * ⟪v, 𝐳 V⟫ := by
    have test : g.pencil.IsCondition (0 : 𝓞 F) (lo • y V) (lo * profileMass a) := by
      simpa using linear 0
    grw [keeps test, localParabolicDegree_le_inner_fibre, Φ.red_smul,
      EuclideanCone.inner_smul_left, inner_comm]
  have unseen : ⟪v, 𝐳 (U + (1 : R) • V)⟫ ≤ profileMass c := by
    linarith [le_of_mul_le_mul_left seen g.lt.pos,
      g.inner_add_inner_le_profileMass (g.uniform.swap.pair_add_smul 1) (Φ.toResidue 0)]
  let x := (Φ.p * t) • y (U + (1 : R) • V)
  have test : g.pencil.IsCondition (1 : 𝓞 F) x (Φ.p * t * profileMass c + g.pencil.degree) := by
    simpa [x, add_comm U] using!
      isCondition_add_degree (tops 1 (Φ.p * t)) fun _ _ _ ne => (g.step.mem ne).2
  have finite : g.redSolution.HasFiniteDegree :=
    ⟨_, g.hasFullContact.degreeLE_redBundleFiltration _⟩
  refine le_of_add_le_add_left (a := Φ.p * t * profileMass c) ?_
  calc _ ≤ localParabolicDegree (Φ.toResidue 1) (red x) g.redSolution := keeps test
    _ ≤ ⟪g.redSolution, const (red x)⟫ + g.redSolution.degree :=
      finite.degreeLE.localParabolicDegree_le ..
    _ ≤ ⟪v, red x⟫ + g.redSolution.degree := add_le_add_left (inner_const_le_inner_fibre ..) _
    _ ≤ _ := by
        grw [Φ.red_smul, EuclideanCone.inner_smul_right, unseen]
        rfl

theorem fibre_infty : g.redSolution.fibre .infty = red (ζ a U ∔ ζ c V) := by
  have reversed : charted .infty (Φ.pairSheetImages V U) = Φ.pairSheetImages U V :=
    funext fun _ => chart_infty_elim ..
  rw [← g.hasWindowModulus.digitPoint_pairSheetImages g.step.le g.uniform.swap, ← reversed]
  exact fibre_eq_of_le_localParabolicDegree
    (g.hasFullContact.norm_sq_add_le_localParabolicDegree
      g.degree_le_degree_redBundleFiltration .infty)

theorem profileInner_le_inner_redSolution {e} (covers : HasWindowModulus Φ.p m e) (r : R) :
    profileInner c e ≤ ⟪g.pencil.solution, const (ζ e (V + r • U))⟫ := by
  refine g.hasFullContact.le_inner_solution fun s => ?_
  obtain ⟨M, le⟩ := g.profile.exists_le_smul g.eqOneOnSupport
  let T : (κ ⊕ κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F :=
    .pi fun k => .proj (.inl k) + (Φ.hom r k - s) • .proj (.inr k)
  have eq : T ∘ charted s (Φ.pairSheetImages V U) = Φ.hom ∘ (V + r • U) := by
    simp [T, funext_iff, sub_mul]
  have graded : ∀ i j, T.toMatrix' i j ≠ 0 → c i ≤ Sum.elim a c j := by
    simp +contextual [T, Pi.single_apply, g.profile.le _]
  have absorbs : A.AbsorbsTranslation c (Φ.hom ∘ (V + r • U)) (A.reduce (g.pencil.fibre s)) :=
    eq ▸ (g.hasFullNorm.randomTaylorCoeffs le s).absorbsTranslation.comp T graded
  have full : A.HasFullNorm e (Φ.hom ∘ (V + r • U)) :=
    covers.hasFullNorm_hom (g.uniform.pair_add_smul r).fst
  grw [profileInner_comm, inner_comm,
    full.profileInner_le_inner absorbs (g.profile.isCompactlySupported <| .inr ·),
    ← full.reduce_digitPoint, A.isConeEmbedding_reduce.map_inner]
  rfl

theorem profileMass_add_le_localParabolicDegree {b : κ → DigitProfile}
    (gap : ∀ k i μ, a k i μ ≠ c k i μ →
      b k i μ = 0 ∨ Φ.hom r k = u ∧ b k i μ ≤ τ ∧ b k i μ ≤ μ) :
    τ * profileMass c + (profileInner a b - profileInner c b) ≤
      localParabolicDegree (Φ.toResidue u) (τ • 𝐳 (V + r • U)) g.redSolution := by
  classical
  have ha := g.profile
  have full := g.eqOneOnSupport
  let e (k) := if Φ.hom r k = u then θ else 0
  let e' (k) := if Φ.hom r k = u then 0 else θ
  have split : e + e' = fun _ => θ := by simp [e, e', funext_iff, ite_add_ite]
  have covers : HasWindowModulus Φ.p m (e + e') := split ▸ g.isWindowSum.hasWindowModulus
  have masses : profileInner c e + profileInner c e' = profileMass c := by
    rw [← profileInner_add_right (a := c) (ha.isCompactlySupported <| .inr ·), split]
    exact (full.of_le ha.le).profileInner_eq_profileMass
  let y (b) := ζ b (V + r • U)
  have line := g.uniform.pair_add_smul r
  have low (k i μ) (ne : a k i μ ≠ c k i μ) : b k i μ ≤ τ * e k i μ ∧ b k i μ ≤ μ := by
    obtain zero | ⟨image, le⟩ := gap k i μ ne
    · simpa [zero] using (g.step.mem ne).1.trans' lo.2
    · simpa [e, image, full k i μ (ha.ne_zero ne)] using le
  set d := profileInner a b - profileInner c b
  have absorbs : A.AbsorbsTranslation e (Φ.hom ∘ (V + r • U)) (A.reduce (y e)) :=
    (covers.left_of_add.hasFullNorm_hom line.fst).absorbsTranslation
  have first (k) (ne : e k ≠ 0) (o) :
      charted u (Φ.pairSheetImages V U) o (.inl k) = Φ.hom ((V + r • U) o) k := by
    simp [(ite_ne_right_iff.1 ne).1]
  have lossless :
      A.taylorNormLoss (linearPolynomialCoords κ) (Sum.elim a c) (Φ.pairSheetImages V U) = 0 :=
    g.hasFullNorm.taylorNormLoss_eq (ha.exists_le_smul full).choose_spec
  have test : g.pencil.IsCondition u (τ • y e) (τ * profileInner c e + d - 0) :=
    isCondition_smul ha _ covers.left_of_add.isCompactlySupported
      (by simp [lossless]) absorbs first low
  have rest : τ * profileInner c e' ≤ ⟪const (τ • y e'), g.pencil.solution⟫ := by
    rw [const_smul, EuclideanCone.inner_smul_left, inner_comm]
    gcongr
    exact g.profileInner_le_inner_redSolution covers.right r
  have whole : y e ∔ y e' = y fun _ => θ := by rw [← covers.digitPoint_add line.fst, split]
  calc τ * profileMass c + d
    _ = τ * profileInner c e + d - 0 + τ * profileInner c e' := by linear_combination -τ * masses
    _ ≤ τ * profileInner c e + d - 0 + ⟪const (τ • y e'), g.pencil.solution⟫ := by gcongr
    _ ≤ localParabolicDegree (Φ.toResidue u) (red (τ • y e ∔ τ • y e')) g.redSolution :=
        add_inner_le_localParabolicDegree_redBundleFiltration g.degree_le_degree_redBundleFiltration
          g.hasFullContact test _
    _ = localParabolicDegree (Φ.toResidue u) (τ • 𝐳 (V + r • U)) g.redSolution := by
        rw [← smul_coneAdd, whole, Φ.red_smul]

theorem mul_profileMass_le_localParabolicDegree (gap : ∀ k i μ, a k i μ ≠ c k i μ → Φ.hom r k = u)
    (le : τ ≤ lo) :
    τ * profileMass a ≤ localParabolicDegree (Φ.toResidue u) (τ • 𝐳 (V + r • U)) g.redSolution := by
  simpa [profileInner_smul_right, profileInner_one_right] using
    g.profileMass_add_le_localParabolicDegree (τ := τ) (b := τ • 1)
      fun k i μ ne => .inr ⟨gap k i μ ne, by simpa using (g.step.mem ne).1.trans' le⟩

theorem hasFullContactAt (gap : ∀ k i μ, a k i μ ≠ c k i μ → Φ.hom r k = u) (lt : τ < lo) :
    g.redSolution.HasFullContactAt (Φ.toResidue u) (red (ζ a (V + r • U) ∔ ζ c U))
      (τ • 𝐳 (V + r • U)) (1 - τ / lo) := by
  set x := red (ζ a (V + r • U) ∔ ζ c U)
  let κ (z) := localParabolicDegree (Φ.toResidue u) z g.redSolution
  have full : ‖x‖ ^ 2 + ‖g.redSolution‖ ^ 2 ≤ 2 * κ x := by
    simpa only [g.pencil_fibre gap] using!
      g.hasFullContact.norm_sq_add_le_localParabolicDegree g.degree_le_degree_redBundleFiltration u
  have value : g.redSolution.fibre (Φ.toResidue u) = x := fibre_eq_of_le_localParabolicDegree full
  have norm_eq : ‖g.redSolution‖ = ‖x‖ := by
    nlinarith [localParabolicDegree_le_norm_mul_norm (Φ.toResidue u) x g.redSolution]
  have touches : ‖x‖ ^ 2 ≤ κ x := by
    rw [norm_eq] at full
    linarith
  have inner_le : ⟪x, 𝐳 (V + r • U)⟫ ≤ profileMass a := by
    have line := g.uniform.pair_add_smul r
    linarith [value ▸ g.inner_add_inner_le_profileMass line (Φ.toResidue u),
      (g.profileMass_le_inner line).2]
  have small : τ / lo < 1 := (div_lt_one lt.pos).2 lt
  obtain ⟨β, rfl⟩ : ∃ β, τ = β * lo := ⟨_, (div_mul_cancel₀ τ lt.pos.ne').symm⟩
  rw [mul_div_cancel_right₀ β g.lt.pos.ne'] at small ⊢
  refine ⟨tsub_pos_of_lt small, value, norm_eq, ?_⟩
  calc _ ≤ (1 - β : ℝ≥0) * ‖x‖ ^ 2 + β * (lo * profileMass a) := by
        grw [EuclideanCone.inner_smul_left, inner_comm, inner_le, NNReal.coe_mul, mul_assoc]
    _ ≤ (1 - β : ℝ≥0) * κ x + β * κ (lo • 𝐳 (V + r • U)) := by
        grw [touches, g.mul_profileMass_le_localParabolicDegree gap le_rfl]
    _ ≤ κ ((1 - β) • x ∔ β • lo • 𝐳 (V + r • U)) :=
        mul_localParabolicDegree_add_le _ _ _ _ (tsub_add_cancel_of_le small.le)
    _ = _ := by rw [mul_smul]

variable (Φ V U θ o) in
def lineWeight (v : OnePoint (ZMod Φ.p)) : A.LimitFibre Φ.place :=
  v.elim ((Φ.p : ℝ≥0) • (𝐳 U ∔ red o)) fun w => 𝐳 (V + (w.val : R) • U)

theorem degreeLE_sum_localParabolicDegree_lineWeight (ho : IsOppositeInfo Z o) :
    g.redSolution.DegreeLE
    (∑ v, localParabolicDegree (primeFieldPoint Φ.p _ v)
      (t • lineWeight Φ V U θ o v) g.redSolution - 0) := by
  let κ (v) :=
    localParabolicDegree (primeFieldPoint Φ.p _ v) (t • lineWeight Φ V U θ o v) g.redSolution
  have gain : Φ.p * t * profileMass c + g.pencil.degree ≤
      localParabolicDegree .infty ((Φ.p * t) • 𝐳 U) g.redSolution := by
    simpa [Φ.red_smul] using!
      le_localParabolicDegree_redBundleFiltration g.degree_le_degree_redBundleFiltration
        g.hasFullContact g.isCondition_infty
  have cost : Φ.p * t * -(profileMass a + profileMass c) ≤
      ⟪const ((Φ.p * t) • red o), g.redSolution⟫ := by
    grw [const_smul, EuclideanCone.inner_smul_left, inner_comm,
      ← neg_le_inner_redBundleFiltration _ _ g.hasFullContact.isMean_solution ho]
    rfl
  have hub : g.pencil.degree - Φ.p * t * profileMass a ≤ κ .infty :=
    calc _ ≤ localParabolicDegree .infty ((Φ.p * t) • 𝐳 U ∔ (Φ.p * t) • red o) g.redSolution := by
          grw [← localParabolicDegree_add_inner_le, ← gain, ← cost]
          exact le_of_eq (by ring)
      _ = _ := by
          rw [← smul_coneAdd, mul_comm, mul_smul]
          rfl
  have spoke (w : ZMod Φ.p) : t * profileMass a ≤ κ w := by
    simpa only [κ, primeFieldPoint_coe, map_natCast] using!
      g.mul_profileMass_le_localParabolicDegree (r := w.val) (u := w.val)
        (by simp [-ZMod.natCast_val]) g.lt.le
  refine (g.hasFullContact.degreeLE_redBundleFiltration _).mono (show _ ≤ ∑ v, κ v - 0 from ?_)
  grw [OnePoint.sum_eq_apply_infty_add_sum, ← hub, ← spoke]
  simp [mul_assoc]

open Classical in
theorem degreeLE_sum_localParabolicDegree_images {τ : Set.range (Φ.hom r) → ℝ≥0}
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → μ ≤ τ (Set.rangeFactorization _ k)) : g.redSolution.DegreeLE
      (∑ v, localParabolicDegree (Φ.toResidue v.1) (τ v • 𝐳 (V + r • U)) g.redSolution -
        (∑ v, τ v) * profileMass c) := by
  set f := Set.rangeFactorization (Φ.hom r)
  let μ' := DigitProfile.onAllDigits (.ramp g.l'.toNNReal)
  let b (v k) := if f k = v then μ' else 0
  have total : ∑ v, b v = fun _ => μ' := funext (by simp [b])
  have gains (v) : profileInner a (b v) - profileInner c (b v) ≤
      localParabolicDegree (Φ.toResidue v.1) (τ v • 𝐳 (V + r • U)) g.redSolution -
        τ v * profileMass c := by
    refine le_sub_iff_add_le'.2 (g.profileMass_add_le_localParabolicDegree fun k i μ ne => ?_)
    obtain rfl | off := eq_or_ne (f k) v
    · simp [b, f, μ', Profile.ramp, ← NNReal.coe_le_coe, gap k i μ ne,
        (g.step.mem ne).1.trans' lo.2]
    · simp [b, off]
  have compact := g.profile.isCompactlySupported
  refine (g.hasFullContact.degreeLE_redBundleFiltration _).mono ?_
  calc g.pencil.degree = profileInner a (∑ v, b v) - profileInner c (∑ v, b v) := total ▸ rfl
    _ = ∑ v, (profileInner a (b v) - profileInner c (b v)) := by
        rw [profileInner_sum_right (a := a) (compact <| .inl ·),
          profileInner_sum_right (a := c) (compact <| .inr ·), Finset.sum_sub_distrib]
    _ ≤ _ := by
        grw [gains]
        simp [Finset.sum_mul]

theorem inner_red_coneAdd_le_inner_redSolution (g : Φ.NarrowPencil a c m V U θ (Φ.p ^ j * t) lo)
    (g' : Φ.NarrowPencil a' c' m V U θ (Φ.p ^ j' * t) lo') :
    ⟪red (ζ a V ∔ ζ c U), red (ζ a' V ∔ ζ c' U)⟫ ≤
      ⟪g.redSolution.pullback (φ j'), g'.redSolution.pullback (φ j)⟫ := by
  classical
  obtain ⟨o, ho⟩ := g.uniform.uniform_pair.exists_isOppositeInfo A
  let ν := primeFieldPoint Φ.p (AlgebraicClosure (ZMod Φ.p))
  let x := lineWeight Φ V U θ o
  let y := 𝐳 U ∔ red o
  have opposite (w : ZMod Φ.p) : IsOpposite (x w) y := by
    have sheared : IsOppositeInfo
        (pair (coordMod Φ.basis m ∘ (V + (w.val : R) • U)) (coordMod Φ.basis m ∘ U)) o := by
      simpa only [comp_def, Nat.cast_smul_eq_nsmul, Pi.add_apply, Pi.smul_apply, map_add, map_nsmul]
        using! ho.comp (f := fun x => (x.1 + w.val • x.2, x.2)) fun _ _ => by grind
    exact g.isWindowSum.isOpposite_reducedDigitPoint (g.uniform.pair_add_smul _) sheared
  have balanced (τ : ℝ≥0) : harderNarasimhanFiltration₂ ν (τ • x ·) = 0 := by
    have at_infty : τ • x .infty = (Φ.p : ℝ≥0) • τ • y := smul_comm ..
    have cancel : ∀ v ≠ .infty, τ • x v ∔ τ • y = 0 :=
      OnePoint.forall.2 ⟨(absurd rfl ·), fun w _ => (opposite w).smul τ⟩
    simpa [LimitBundleFiltration.const_zero] using
      harderNarasimhanFiltration₂_eq_const_smul ν (z := (τ • x ·)) (by simp [OnePoint.card_eq]) at_infty cancel
  have fixed (j v) : (φ j) (ν v) = ν v :=
    (RationalMap.pow_apply ..).trans (map_pow_primeFieldPoint ..)
  have degree {a c t lo} (g : Φ.NarrowPencil a c m V U θ t lo) (j) :
      letI ω := g.redSolution.pullback (φ j)
      ω.DegreeLE (∑ v, localParabolicDegree (ν v) ((Φ.p ^ j * t) • x v) ω) := by
    have before :
        g.redSolution.DegreeLE (∑ v, localParabolicDegree (ν v) (t • x v) g.redSolution - 0) :=
      g.degreeLE_sum_localParabolicDegree_lineWeight ho
    simpa [mul_smul] using before.pullback_pow (fixed j)
  have full {a c t lo} (g : Φ.NarrowPencil a c m V U θ t lo) (j) :
      (g.redSolution.pullback (φ j)).HasFullContactAt (ν (.some 0)) (red (ζ a V ∔ ζ c U))
        ((Φ.p ^ j * t) • x (.some 0)) (Φ.p ^ j * (1 - t / lo)) := by
    have before : g.redSolution.HasFullContactAt (ν (.some 0)) (red (ζ a V ∔ ζ c U))
        (t • x (.some 0)) (1 - t / lo) := by
      simpa [ν, x, lineWeight, primeFieldPoint_coe] using
        g.hasFullContactAt (r := 0) (u := 0) (by simp) g.lt
    simpa only [mul_smul] using before.pullback (fixed j _)
  let T := Φ.p ^ j' * (Φ.p ^ j * t)
  have T_eq : Φ.p ^ j * (Φ.p ^ j' * t) = T := mul_left_comm ..
  exact (full g j').inner_fibre_le_inner (z := (T • x ·)) (balanced T) (degree g j')
    (T_eq ▸ full g' j) (T_eq ▸ degree g' j)

theorem inner_redSolution_le_inner_red_coneAdd (g' : Φ.NarrowPencil a' c' m V U θ t' lo')
    (apart : Set.InjOn Φ.toResidue (Set.range (Φ.hom r))) {k₀}
    (root : s ^ Φ.p ^ j = Φ.toResidue u) (root' : s ^ Φ.p ^ j' = Φ.residueMap k₀ r)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → Φ.hom r k = u) (above : Φ.p ^ j' * τ < lo)
    (below : ∀ k i μ, a' k i μ ≠ c' k i μ → Φ.hom r k = Φ.hom r k₀ → μ ≤ Φ.p ^ j * τ) :
    ⟪g.redSolution.pullback (φ j), g'.redSolution.pullback (φ j')⟫ ≤
      ⟪red (ζ a (V + r • U) ∔ ζ c U), red (ζ a' U ∔ ζ c' V)⟫ := by
  classical
  let z := 𝐳 (V + r • U)
  let f := Set.rangeFactorization (Φ.hom r)
  let T (v) := if v = f k₀ then Φ.p ^ j * τ else Φ.p * t'
  have heavy (k i μ) (ne : a' k i μ ≠ c' k i μ) : μ ≤ T (f k) := by
    by_cases same : f k = f k₀
    · simpa [T, same] using below k i μ ne congr($same)
    · simpa [T, same] using (g'.step.mem ne).2
  let ρ := (iterateFrobeniusEquiv (AlgebraicClosure (ZMod Φ.p)) Φ.p j').symm
  let ν : Set.range (Φ.hom r) ↪ OnePoint _ :=
    ⟨_, OnePoint.coe_injective.comp (ρ.injective.comp apart.injective)⟩
  have roots (v) : (φ j') (ν v) = .some (Φ.toResidue v.1) :=
    (RationalMap.pow_apply ..).trans (congrArg OnePoint.some (ρ.symm_apply_apply _))
  have node : ν (f k₀) = s := congrArg OnePoint.some (ρ.symm.symm_apply_eq.2 root'.symm)
  let q' : ℝ≥0 := Φ.p ^ j'
  set ω' := g'.redSolution.pullback (φ j')
  have degree :
      ω'.DegreeLE (∑ v, localParabolicDegree (ν v) ((q' * T v) • z) ω' -
        (∑ v, q' * T v) * profileMass c') := by
    simpa [q', mul_smul, ← Finset.mul_sum, mul_assoc] using
      (g'.degreeLE_sum_localParabolicDegree_images heavy).pullback_pow roots
  set x := red (ζ a (V + r • U) ∔ ζ c U)
  have before := g.hasFullContactAt gap above
  have full : (g.redSolution.pullback (φ j)).HasFullContactAt (ν (f k₀)) x ((q' * T (f k₀)) • z)
      (Φ.p ^ j * (1 - q' * τ / lo)) := by
    simpa [T, q', smul_smul, mul_left_comm] using
      before.pullback (j := j) (s' := ν (f k₀)) (by simp [node, RationalMap.pow_apply, root])
  have line := g.uniform.pair_add_smul r
  obtain ⟨o, ho⟩ := line.uniform_pair.exists_isOppositeInfo A
  let z' := 𝐳 U ∔ red o
  have opposite : IsOpposite z z' := g.isWindowSum.isOpposite_reducedDigitPoint line ho
  have splits : Splits z z' x := by
    have cost : -(profileMass a + profileMass c) ≤ ⟪x, red o⟫ := by
      grw [g.neg_le_inner_fibre ho, before.fibre_eq]
    refine (opposite.inner_add_inner_nonpos x).antisymm ?_
    linarith [g.profileMass_le_inner line, inner_add_inner_le x (𝐳 U) (red o)]
  have same : ω'.fibre .infty = g'.redSolution.fibre .infty := by
    rw [fibre_pullback, RationalMap.pow_apply, OnePoint.map_infty]
  have far : -profileMass c' ≤ ⟪g'.redSolution.fibre .infty, z'⟫ := by
    have gain : profileMass a' ≤ ⟪g'.redSolution.fibre .infty, 𝐳 U⟫ :=
      g'.fibre_infty ▸ (g'.profileMass_le_inner g.uniform.swap).1
    linarith [g'.neg_le_inner_fibre ho .infty,
      inner_add_inner_le (g'.redSolution.fibre .infty) (𝐳 U) (red o)]
  calc _ ≤ ⟪x, ω'.fibre .infty⟫ :=
        full.inner_le_inner_fibre (τ := (q' * T ·)) opposite splits (same ▸ far) degree
    _ = _ := by rw [same, g'.fibre_infty]

end LocalFrame.NarrowPencil

theorem HasWindowModulus.samePairing_shear (covers : HasWindowModulus Φ.p m a) {lo : ℝ}
    (pos : 0 < lo) (step : AddsDigitOn a c (Set.Ioc lo (Φ.p * lo)))
    (uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U)) :
    Φ.pairing.SamePairing (ζ a (V - Φ.p • U) ∔ ζ c U) (ζ a V ∔ ζ c U) := by
  lift lo to ℝ≥0 using pos.le
  obtain ⟨θ, fills, full⟩ := id covers
  intro η
  have continuous : Continuous fun y => Φ.pairing.pair η (y ∔ ζ c U) :=
    (LipschitzWith.of_le_add_mul' ‖η‖ fun x x' => by
      linarith [Φ.pairing.pair_sub_pair_le_mul_dist_right η x x']).continuous.comp (by fun_prop)
  have limit (W) : Tendsto (fun s => Φ.pairing.pair η (ζ (cutBelow a c s) W ∔ ζ c U)) (𝓝[>] lo)
      (𝓝 (Φ.pairing.pair η (ζ a W ∔ ζ c U))) :=
    (continuous.tendsto _).comp (A.tendsto_digitPoint_cutBelow
      covers.isCompactlySupported step.le (fun _ _ _ ne => (step.mem ne).1) _)
  refine tendsto_nhds_unique_of_eventuallyEq (limit _) (limit _)
    (eventually_mem_nhdsWithin.mono fun s lt => ?_)
  obtain ⟨g⟩ := fills.nonempty_narrowPencil full uniform step lt
  have sheared : g.pencil.fibre (-Φ.p : 𝓞 F) = ζ (cutBelow a c s) (V - Φ.p • U) ∔ ζ c U := by
    simpa only [neg_smul, Nat.cast_smul_eq_nsmul, sub_eq_add_neg] using
      g.pencil_fibre (r := -Φ.p) (u := -Φ.p) (by simp)
  have plain : g.pencil.fibre (0 : 𝓞 F) = ζ (cutBelow a c s) V ∔ ζ c U := by
    simpa using g.pencil_fibre (r := 0) (by simp)
  simp only [← sheared, ← plain]
  exact (g.hasFullContact.pair_fibre_eq_discPairing g.degree_le_degree_redBundleFiltration
    (by simp) η).trans
    (g.hasFullContact.pair_fibre_eq_discPairing g.degree_le_degree_redBundleFiltration rfl η).symm

theorem HasWindowModulus.inner_red_coneAdd_le_swap (h : HasWindowModulus Φ.p m (a + a'))
    (uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U)) {j j' : ℕ}
    (step : AddsDigitOn a c (period Φ.p t j)) (step' : AddsDigitOn a' c' (period Φ.p t j')) {r : R}
    (apart : Set.InjOn Φ.toResidue (Set.range (Φ.hom r))) {k₀ k₀' s}
    (root : s ^ Φ.p ^ j' = Φ.residueMap k₀ r) (root' : s ^ Φ.p ^ j = Φ.residueMap k₀' r) {β : ℝ≥0}
    (le : t ≤ β) (above : ∀ k i μ, a k i μ ≠ c k i μ → Φ.hom r k = Φ.hom r k₀ ∧ Φ.p ^ j * β < μ)
    (below : ∀ k i μ, a' k i μ ≠ c' k i μ → Φ.hom r k = Φ.hom r k₀' → μ ≤ Φ.p ^ j' * β) :
    ⟪red (ζ a V ∔ ζ c U), red (ζ a' V ∔ ζ c' U)⟫ ≤
      ⟪red (ζ a (V + r • U) ∔ ζ c U), red (ζ a' U ∔ ζ c' (V + r • U))⟫ := by
  obtain ⟨θ, fills, full⟩ := id h
  let x (lo) (T W) := red (ζ (cutBelow a c lo) T ∔ ζ c W)
  let x' (lo') (T W) := red (ζ (cutBelow a' c' lo') T ∔ ζ c' W)
  have cuts {lo lo'} (lt : Φ.p ^ j * β < lo) (lt' : Φ.p ^ j' * t < lo') :
      ⟪x lo V U, x' lo' V U⟫ ≤ ⟪x lo (V + r • U) U, x' lo' U V⟫ := by
    obtain ⟨g⟩ := fills.nonempty_narrowPencil (full.of_le (by simp)) uniform (t := Φ.p ^ j * t) step
      ((mul_le_mul_right le _).trans_lt lt)
    obtain ⟨g'⟩ := fills.nonempty_narrowPencil (full.of_le (by simp)) uniform step' lt'
    calc ⟪x lo V U, x' lo' V U⟫
      _ ≤ ⟪g.redSolution.pullback (.pow _ (Φ.p ^ j')),
        g'.redSolution.pullback (.pow _ (Φ.p ^ j))⟫ :=
          g.inner_red_coneAdd_le_inner_redSolution g'
      _ ≤ ⟪x lo (V + r • U) U, x' lo' U V⟫ :=
          g.inner_redSolution_le_inner_red_coneAdd g' apart root root' (above := lt)
            (gap := fun k i μ ne => (above k i μ (lt_and_ne_of_cutBelow_ne ne).2).1)
            (below := fun k i μ ne => below k i μ (lt_and_ne_of_cutBelow_ne ne).2)
  have continuous (y : A) : Continuous fun z => red (z ∔ y) :=
    (LipschitzWith.mk_one Φ.isNormPreservingContraction.dist_le).continuous.comp (by fun_prop)
  have left (T W) : Tendsto (x · T W) (𝓝[>] (Φ.p ^ j * β)) (𝓝 (red (ζ a T ∔ ζ c W))) :=
    ((continuous _).tendsto _).comp <| A.tendsto_digitPoint_cutBelow (t := Φ.p ^ j * β)
      h.left_of_add.isCompactlySupported step.le (fun k i μ ne => (above k i μ ne).2) _
  have right (T W) : Tendsto (x' · T W) (𝓝[>] (Φ.p ^ j' * t)) (𝓝 (red (ζ a' T ∔ ζ c' W))) :=
    ((continuous _).tendsto _).comp <| A.tendsto_digitPoint_cutBelow (t := Φ.p ^ j' * t)
      h.right.isCompactlySupported step'.le (fun _ _ _ ne => (step'.mem ne).1) _
  have limit (T W T' W') : Tendsto (fun lo : ℝ≥0 × ℝ≥0 => ⟪x lo.1 T W, x' lo.2 T' W'⟫)
      (𝓝[>] (Φ.p ^ j * β) ×ˢ 𝓝[>] (Φ.p ^ j' * t))
      (𝓝 ⟪red (ζ a T ∔ ζ c W), red (ζ a' T' ∔ ζ c' W')⟫) :=
    ((left T W).comp tendsto_fst).coneInner ((right T' W').comp tendsto_snd)
  calc ⟪red (ζ a V ∔ ζ c U), red (ζ a' V ∔ ζ c' U)⟫
    _ ≤ ⟪red (ζ a (V + r • U) ∔ ζ c U), red (ζ a' U ∔ ζ c' V)⟫ := by
        refine le_of_tendsto_of_tendsto (limit V U V U) (limit (V + r • U) U U V) ?_
        filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with lo lt
        exact cuts lt.1 lt.2
    _ = _ := by rw [h.right.coneAdd_digitPoint_add_smul step'.le uniform.swap]

end FiltrationCone
