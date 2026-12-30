import Gln.GaussianModel.AbcAndZeta.ModuloPrime.NearlyUniform.Defs
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.ParabolicDegree
import Gln.GaussianModel.AbcAndZeta.Lift.DigitPoint.RingMaps
later_mathlib

open Function Discrete CatZeroCone EuclideanCone ParabolicBundle OnePoint Finset ModP CenteredFamily
  IsSelfAbsorbing DigitProfile FiltrationCone LatticeBox
open scoped NNReal RealInnerProductSpace

theorem Int.abs_add_mul_sub_div_le {x t : ℤ} {q s e : ℕ} (hx : |x| ≤ (2 * q) ^ (e + 4))
    (ht : |t| ≤ q ^ e) (hs : s < q ^ 2) (large : 2 + 2 ^ (e + 4) ≤ q) :
    |x + (q ^ 3 - s) * (t - x / q ^ 3)| ≤ q ^ (e + 4) := by
  zify at hs large
  have one_le : (1 : ℤ) ≤ q := by linarith [pow_pos (two_pos : (0 : ℤ) < 2) (e + 4)]
  have pos : (0 : ℤ) < q ^ 3 := by positivity
  have factor : |(q ^ 3 - s : ℤ)| ≤ q ^ 3 := by grind [pow_le_pow_right₀ one_le (Nat.le_succ 2)]
  have quotient : |x / q ^ 3| ≤ 2 ^ (e + 4) * q ^ (e + 1) :=
    abs_le.2 ⟨Int.le_ediv_of_mul_le pos (by linear_combination neg_le_of_abs_le hx),
      Int.ediv_le_of_le_mul pos (by linear_combination le_of_abs_le hx)⟩
  calc _ = |x % q ^ 3 + (q ^ 3 - s) * t + s * (x / q ^ 3)| := by rw [emod_def]; ring_nf
    _ ≤ q ^ 3 * 1 + q ^ 3 * q ^ e + q ^ 2 * (2 ^ (e + 4) * q ^ (e + 1)) := by
        grw [abs_add_three, abs_mul, abs_mul, factor, ht, quotient, s.abs_cast, hs,
          abs_of_nonneg (x.emod_nonneg pos.ne'), x.emod_lt_of_pos pos, mul_one]
    _ ≤ (2 + 2 ^ (e + 4)) * q ^ (e + 3) := by
        grw [one_le_pow₀ (n := e) one_le]
        exact le_of_eq (by ring)
    _ ≤ _ := by grw [large, ← pow_succ']

variable {κ Θ Λ ι : Type} [Fintype κ] [DecidableEq κ] [Finite Θ] [Nonempty Θ] [AddCommGroup Λ]
  [Fintype ι] {ω : Module.Basis ι ℤ Λ} {a c : κ → DigitProfile} {n j q L : ℕ} {δ δ' d l l' : ℝ}

namespace ModP.SpectralMeasure

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {G : GaussianModel K} [G.IsModP p]
  {S : SpectralMeasure G p} {π : Λ →+ κ → ZMod (p ^ n)}

local notation "ζ" => SpectralMeasure.piFiltration S n

variable (S ω π a L δ) in
def NearlyUniformBelow : Prop := ∃ (Θ : Type) (_ : Finite Θ) (_ : Nonempty Θ) (I : Θ → Λ),
  (∀ t i, |ω.repr (I t) i| ≤ L) ∧ (ζ a).NearlyUniform (π ∘ I) δ

omit [DecidableEq κ] in
theorem nearlyUniformBelow_of_pow_le (onto : Surjective π)
    (inside : ∀ x, (a x).IsSupportedIn j l l')
    (le : p ^ j ≤ L) (nonneg : 0 ≤ δ) : S.NearlyUniformBelow ω a L δ π := by
  obtain ⟨σ, hσ⟩ := onto.hasRightInverse
  let I := boxRep ω ∘ coordMod ω (p ^ j) ∘ σ
  have division (t) : p ^ j * π (boxDiv ω (p ^ j) (σ t)) = t - π (I t) := by
    simpa [hσ t, eq_sub_iff_add_eq'] using! congr(π $(boxRep_add_smul_boxDiv ω (p ^ j) (σ t)))
  have high (i) : LeAlong (AddMonoidHom.mulLeft ((p : ZMod _) ^ j)) (S.filtration n (a i)) 0 :=
    S.filtration_zero ▸ S.filtration_leAlong_pow_mul fun i' _ μ =>
      ((inside i).apply_eq_zero_of_le (j.le_add_left i') μ).le
  have unseen : LeAlong (id - π ∘ I) (ζ a) 0 :=
    .pi_left fun i => ((high i).trans .zero_left).congr fun t => congrFun (division t) i
  exact ⟨_, inferInstance, inferInstance, I,
    fun _ i => mod_cast (abs_repr_boxRep_le ω _ i).trans (Nat.cast_le.2 le),
    (nearlyUniform_id.of_leAlong_sub unseen le_rfl).mono (by simpa)⟩

omit [DecidableEq κ] in
theorem leAlong_piFiltration_iff {V : Θ → κ → ZMod (p ^ n)} {y} :
    LeAlong V (ζ a) y ↔ ∀ i, LeAlong (V · i) (S.filtration n (a i)) y :=
  ⟨fun h i => (LeAlong.trans (g := Pi.evalAddMonoidHom _ i) le_self.pi_right h :), .pi_left⟩

variable {W : Θ → κ ⊕ κ → ZMod (p ^ n)} in
omit [DecidableEq κ] in
theorem nearlyUniform_sumElim_iff :
    (ζ (Sum.elim a c)).NearlyUniform W δ ↔ ∀ y, LeAlong (W · ∘ .inl) (ζ a) y →
    LeAlong (W · ∘ .inr) (ζ c) y → ‖ζ a‖ ^ 2 + ‖ζ c‖ ^ 2 ≤ ‖y‖ ^ 2 + δ := by
  simp [NearlyUniform, leAlong_piFiltration_iff, ← inner_self (ζ _), inner_piFiltration]

omit [DecidableEq κ] in
theorem _root_.ModP.CenteredFamily.NearlyUniform.comp_inl {W : Θ → _}
    (h : (ζ (Sum.elim a c)).NearlyUniform W δ) :
    (ζ a).NearlyUniform (W · ∘ .inl) δ := fun y absorbs => by
  let u := (ζ c).joinAlong y (W · ∘ .inr)
  have short : ‖u‖ ^ 2 ≤ ‖ζ c‖ ^ 2 + ‖y‖ ^ 2 := LeAlong.zero_left.dist_joinAlong_sq_le ..
  linarith [nearlyUniform_sumElim_iff.1 h u (absorbs.prod_snd.coneAdd_right _).map_right
    leAlong_joinAlong_left]

local notation "P" => linearPolynomialCoords κ
local notation "A" => Sum.elim a c

variable [NeZero n] [NeZero q] {r : ℝ≥0} [NeZero r] (interlaced : ∀ x, Interlaced (a x) (c x))
  (gaps : (linearPolynomialCoords κ).HasSmallGaps (r • Sum.elim a c))
  (hA : ∀ x, S.IsInRange n (Sum.elim a c x)) (room : q ^ 2 ≤ p)
  (cost : 2 * √(2 * (linearPolynomialCoords κ).orbitDegreeBound (Sum.elim a c) / r) *
    ‖S.piFiltration n (Sum.elim a c)‖ ≤ d)
include interlaced gaps hA room cost

open JetFlag in
theorem exists_nearlyUniform_shear {W : Θ → _} (h : (ζ A).NearlyUniform W δ) (b : ℤ) :
    ∃ i : Fin (q ^ 2), (ζ A).NearlyUniform ((P).chart ↑((b - i : ℤ) : ZMod (p ^ n)) ∘ W)
      (δ + d / q) := by
  by_contra! none
  simp only [NearlyUniform, not_forall, not_le] at none
  choose z absorbs short using none
  obtain ⟨i₀, longest⟩ := Finite.exists_max (‖z ·‖)
  let ν : Fin (q ^ 2) ↪ OnePoint K := ⟨fun i => ((b - i : ℤ) : K), fun i i' eq =>
    Fin.ext (CharP.natCast_injOn_Iio K p (i.2.trans_le room) (i'.2.trans_le room)
      (by simpa using eq))⟩
  have := Fintype.ofFinite Θ
  let w := S.scale⁻¹ • harderNarasimhanFibre ν (S.scale • r • z ·) (0 : K)
  let t := r * q ^ 2
  set e := (P).orbitDegreeBound A
  have nodes (i) : ν i = pointModP K (.some ((b - i : ℤ) : ZMod (p ^ n))) :=
    (pointModP_intCast (NeZero.ne n) (b - i)).symm
  have scaled (i : Fin (q ^ 2)) :
      LeAlong ((P).chart ↑((b - i : ℤ) : ZMod (p ^ n)) ∘ W) (ζ (r • A)) (r • z i) :=
    S.piFiltration_smul r A ▸ (absorbs i).smul r
  obtain ⟨m, fibre, large, small⟩ :=
    (P).exists_leAlong_harderNarasimhanFibre (fun (x, ⟨0, _⟩) => interlaced x) hA nodes
      (fun _ => gaps.hasLocalParabolicDegreeGE) (fun _ x => (hA x).smul r) scaled (.some 0)
  replace fibre : LeAlong W m w := by simpa [comp_def, (P).chart_zero] using fibre
  have contact : profileInner A (r • A) = r * ‖ζ A‖ ^ 2 := by
    rw [profileInner_smul_right, ← inner_piFiltration_eq hA, inner_self]
  replace large : t * ‖ζ A‖ ^ 2 - e ≤ ⟪ζ A, m⟫ := by
    simpa [t, contact, mul_assoc, mul_left_comm] using large
  replace small : ‖m‖ ≤ t * ‖ζ A‖ := by
    simpa [t, piFiltration_smul, EuclideanCone.norm_smul, mul_assoc, mul_left_comm] using small
  have near : dist (ζ A) (t⁻¹ • m) ≤ √(2 * e / t) :=
    Real.le_sqrt_of_sq_le (dist_inv_smul_sq_le (NeZero.pos t) le_rfl small large)
  have norm_w : ‖t⁻¹ • w‖ ≤ ‖z i₀‖ :=
    calc _ = t⁻¹ * (S.scale⁻¹ * ‖harderNarasimhanFibre ν (S.scale • r • z ·) (0 : K)‖) := by
          simp [w, EuclideanCone.norm_smul]
      _ ≤ t⁻¹ * (S.scale⁻¹ * ∑ i, ‖S.scale • r • z i‖) := by
          grw [harderNarasimhanFibre, LimitBundleFiltration.norm_fibre_le, norm_harderNarasimhanFiltration₂_le]
      _ ≤ t⁻¹ * (S.scale⁻¹ * ∑ _ : Fin (q ^ 2), S.scale * (r * ‖z i₀‖)) := by
          simp only [EuclideanCone.norm_smul]
          grw [longest]
      _ = _ := by
          simp [t]
          field [NeZero.ne]
  refine (short i₀).not_ge ?_
  calc ‖ζ A‖ ^ 2 ≤ ‖t⁻¹ • w‖ ^ 2 + (δ + 2 * √(2 * e / t) * ‖ζ A‖) :=
        h.norm_sq_le_of_leAlong (fibre.smul _) near
    _ ≤ _ := by
        grw [norm_w, ← cost]
        exacts [le_of_eq (by simp [t, ← div_div]; ring), EuclideanCone.norm_nonneg _]

theorem NearlyUniformBelow.step {e : ℕ} (top : S.NearlyUniformBelow ω a ((2 * q) ^ (e + 4)) δ π)
    (bottom : S.NearlyUniformBelow ω c (q ^ e) δ' π) (large : 2 + 2 ^ (e + 4) ≤ q) :
    S.NearlyUniformBelow ω a (q ^ (e + 4)) (δ + δ' + d / q) π := by
  obtain ⟨⟨Θ, _, _, I, I_le, hI⟩, Θ', _, _, T, T_le, hT⟩ := And.intro top bottom
  let Q := boxDiv ω (q ^ 3) ∘ I
  let W (t : Θ' × Θ) := Sum.elim (π (I t.2)) (π (T t.1) + -π (Q t.2))
  have pair : (ζ A).NearlyUniform W (δ + δ') :=
    nearlyUniform_sumElim_iff.2 fun _ => hT.norm_sq_add_le (κ := -π ∘ Q) hI
  obtain ⟨s, sheared⟩ := exists_nearlyUniform_shear interlaced gaps hA room cost pair (q ^ 3)
  let I' (t : Θ' × Θ) := I t.2 + (q ^ 3 - s : ℤ) • (T t.1 - Q t.2)
  have small (t i) : |ω.repr (I' t) i| ≤ q ^ (e + 4) := by
    simpa [I', Q] using
      Int.abs_add_mul_sub_div_le (mod_cast I_le t.2 i) (mod_cast T_le t.1 i) s.2 large
  refine ⟨_, inferInstance, inferInstance, I', mod_cast small, ?_⟩
  convert sheared.comp_inl
  simp [I', W, linearPolynomialCoords_chart_some, funext_iff, ← sub_eq_add_neg]

end ModP.SpectralMeasure

namespace FiltrationCone

open SpectralMeasure NumberField Filter

variable {F R : Type} [Field F] [NumberField F] [CommRing R] (A : FiltrationCone F)
  (C : SplittingHoms F R κ) (ω : Module.Basis ι ℤ R) (pos : 0 < l)
  (inside : ∀ x, (a x).IsSupportedIn j l l')
include pos inside

local notation "π" k:max => RingHom.toAddMonoidHom
  (RingHom.comp (RingHom.compLeft (PadicPoint.toZModPow (Prod.snd k) (Prod.fst k)) κ) C.hom)

theorem exists_nearlyUniformBelow : ∃ c : ℕ, ∀ᶠ k in stageUltrafilter F, ∀ q > c,
    (A.spectralMeasure k).NearlyUniformBelow ω a (q ^ (4 * j)) (c / q) (π k) := by
  induction j generalizing a with
  | zero =>
    exact ⟨0, .of_forall fun _ _ _ =>
      nearlyUniformBelow_of_pow_le (C.surjective _ _) inside le_rfl (by simp)⟩
  | succ j ih =>
  let a' (x) := (a x).drop 1
  have inside' (x) : (a' x).IsSupportedIn j l l' :=
    fun _ _ ne => (inside x ne).imp_left Nat.lt_of_succ_lt_succ
  obtain ⟨c, lower⟩ := ih inside'
  have interlaced (x) : Interlaced (a x) (a' x) := ⟨drop_le _ _, le_rfl⟩
  let b := Sum.elim a a'
  have both : ∀ x, (b x).IsSupportedIn (j + 1) l l' :=
    Sum.rec inside fun x => (inside x).of_le (drop_le _ _)
  have compact (x) := (both x).isCompactlySupported pos
  let P := linearPolynomialCoords κ
  obtain ⟨r, ne, gaps⟩ := P.exists_hasSmallGaps pos both
  obtain ⟨d, cost, lt_d⟩ : ∃ d : ℕ,
      2 * √(2 * P.orbitDegreeBound b / r) * √(profileInner b b) ≤ d ∧ 2 ^ (4 * j + 4) < d :=
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (eventually_gt_atTop _)).exists
  use 2 * (c + d)
  filter_upwards [lower, A.eventually_isInRange compact, A.eventually_norm_sum_eq compact,
    eventually_le_depth F 1] with k lower range norm_eq deep q lt
  set p := k.2.p
  induction he : p - q using Nat.strong_induction_on generalizing q with | _ e claim
  obtain few | many := le_or_gt (p ^ (j + 1)) ((q ^ 4) ^ (j + 1))
  · exact nearlyUniformBelow_of_pow_le (C.surjective _ _) inside (by rwa [pow_mul]) (by positivity)
  have large : 2 + 2 ^ (4 * j + 4) ≤ q := by omega
  have one_lt : 1 < q := le_of_add_le_left large
  have room : q ^ 2 ≤ p :=
    calc q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right one_lt.le (by simp)
      _ ≤ p := (lt_of_pow_lt_pow_left' _ many).le
  have closer : p - 2 * q < e := by lia [lt_self_pow₀ one_lt one_lt_two]
  have top : (A.spectralMeasure k).NearlyUniformBelow ω a ((2 * q) ^ (4 * j + 4))
      ((2 * (c + d) : ℕ) / (2 * q : ℕ)) (π k) := claim _ closer (2 * q) (by omega) rfl
  have bottom : (A.spectralMeasure k).NearlyUniformBelow ω a' (q ^ (4 * j)) (c / q) (π k) :=
    lower q (by omega)
  have error : ((2 * (c + d) : ℕ) / q : ℝ) = (2 * (c + d) : ℕ) / (2 * q : ℕ) + c / q + d / q := by
    push_cast
    ring
  obtain ⟨_, _, _⟩ : NeZero k.1 ∧ NeZero q ∧ NeZero r := ⟨.of_pos deep, .of_gt one_lt, ⟨ne⟩⟩
  rw [error]
  exact top.step interlaced gaps range room (by rwa [norm_eq]) bottom large

theorem exists_nearlyUniform_box : ∃ c : ℝ, ∀ᶠ q : ℕ in atTop, ∀ᶠ k in stageUltrafilter F,
    ∀ {M r : ℕ} [NeZero M] {Θ} [Finite Θ] [Nonempty Θ] {Y : Θ → R} {T}, Uniform T →
      UniformMod ω M (Y ∘ T) → NearBox ω M (Y ∘ T) r → q ^ (4 * j + 4) * (1 + r) ≤ M →
        (A.digitFiltrationModP k a).NearlyUniform (residuesAt k (C.hom ∘ Y)) (c / q) := by
  obtain ⟨c, below⟩ := A.exists_nearlyUniformBelow C ω pos inside
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  use c + 4 * ϱ * √(Fintype.card ι) * √(profileInner a a)
  filter_upwards [eventually_gt_atTop c] with q lt
  filter_upwards [below, A.eventually_norm_sum_eq (inside · |>.isCompactlySupported pos)]
    with k below norm_eq M r _ Θ _ _ Y T hT flat near le_M
  obtain ⟨Θ', _, _, I, I_le, hI⟩ := below q lt
  obtain ⟨T', hT', fresh⟩ := hT.isLocal.exists_uniform_independent Θ'
  have joint : Uniform (pair T' T) := uniform_pair_iff.2 ⟨hT', hT, fresh⟩
  let W (t : Θ' × Θ) := Y t.2 + -I t.1
  have hW : UniformMod ω M (W ∘ pair T' T) T' :=
    (flat.of_independent (fresh.symm.comp_left Y)).add (.comp_left .rfl (-I ·))
  have balanced : IsBalanced fun t => (t.1, coordMod ω M (W t)) :=
    joint.isBalanced_of_comp (hW.uniform_pair_of_factorsThrough hT' .rfl).swap
  let E (t : Θ' × Θ) := (π k) (I t.1) + (π k) (boxRep ω (coordMod ω M (W t)))
  have hE : (A.digitFiltrationModP k a).NearlyUniform E (c / q) :=
    (nearlyUniform_comp_iff balanced).2 (hI.add (π k ∘ boxRep ω))
  let Q := boxDiv ω M ∘ W
  have difference : E - (π k ∘ Y) ∘ Prod.snd = (fun x => -(π k) (M • x)) ∘ Q := funext fun t => by
    simp [E, Q, eq_sub_of_add_eq (boxRep_add_smul_boxDiv ..), eq_add_of_add_neg_eq (rfl : _ = W t)]
    ring
  have short : CoordLE ω (-I ∘ T') (q ^ (4 * j)) := fun o i => by simpa using I_le _ i
  have near_W : NearBox ω M (W ∘ pair T' T) (r + q ^ (4 * j)) := near.add short
  have low : q ^ 4 * (r + q ^ (4 * j)) ≤ M := by
    grw [← le_M, Nat.le_mul_of_pos_left r (pow_pos lt.pos (4 * j))]
    exact le_of_eq (by ring)
  have entropy_le : √(entropy (Q ∘ pair T' T)) ≤ 2 * √(Fintype.card ι) / q :=
    hW.sqrt_entropy_boxDiv_le near_W (mod_cast lt.pos) (mod_cast low)
  have := Fintype.ofFinite (Θ' × Θ)
  let z := ϱ • infoComp (A.fibre k.2).M.Filtration Q
  have carry : ‖z‖ ≤ ϱ * (2 * √(Fintype.card ι) / q) := by
    grw [EuclideanCone.norm_smul, Real.le_sqrt_of_sq_le (norm_infoComp_sq_le Q joint), entropy_le]
  have absorbs : LeAlong (E - (π k ∘ Y) ∘ Prod.snd) (A.digitFiltrationModP k a) z :=
    difference ▸ leAlong_infoComp ((A.spectralMeasure k).piFiltration_le_smul_one bounded) _ Q
  have hY : (A.digitFiltrationModP k a).NearlyUniform ((π k ∘ Y) ∘ Prod.snd)
      (c / q + 2 * (ϱ * (2 * √(Fintype.card ι) / q)) * ‖A.digitFiltrationModP k a‖) :=
    hE.of_leAlong_sub absorbs carry
  refine ((nearlyUniform_comp_iff isBalanced_snd).1 hY).mono (le_of_eq ?_)
  rw [norm_eq]
  ring

end FiltrationCone
