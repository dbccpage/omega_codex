import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Split
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.FullContact
import Gln.ForMathlib.Polynomial.ProjectiveLine.StandardNodes
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Plane.Superadditivity
later_mathlib

open Set Filter RankModule CatZeroCone EuclideanCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [IsPrimeFieldClosure K p] {M : RankModule K}

namespace ParabolicBundle

open LimitBundleFiltration

variable {ξ : LimitBundleFiltration M.Filtration} {ν : Fin 3 ↪ OnePoint K} {n n' x y : M.Filtration}

theorem parabolicDegree_triple : parabolicDegree ν ![n, y, n'] ξ =
    localParabolicDegree (ν 1) y ξ +
      (localParabolicDegree (ν 0) n ξ + localParabolicDegree (ν 2) n' ξ - ξ.degree) := by
  simp only [parabolicDegree, Fin.sum_univ_three, Matrix.cons_val]
  ring

theorem norm_sq_le_localParabolicDegree_triple (h : IsOpposite n n') :
    letI η := harderNarasimhanFiltration₂ ν ![n, y, n']
    ‖η‖ ^ 2 ≤ localParabolicDegree (ν 1) y η := by
  have gradient := isGradientOn_harderNarasimhanFiltration₂ ν ![n, y, n']
  set η := harderNarasimhanFiltration₂ ν ![n, y, n']
  have apart : ν 0 ≠ ν 2 := ν.injective.ne (by decide)
  have ends : localParabolicDegree (ν 0) n η + localParabolicDegree (ν 2) n' η - η.degree ≤ 0 := by
    simpa [show n ∔ n' = 0 from h, const_zero] using
      add_localParabolicDegree_sub_degree_le apart gradient.mem n n'
  grw [gradient.norm_sq_le, parabolicDegree_triple, ends, add_zero]

variable (ν y) in
theorem norm_harderNarasimhanFiltration₂_triple_le (h : IsOpposite n n') : ‖harderNarasimhanFiltration₂ ν ![n, y, n']‖ ≤ ‖y‖ := by
  set η := harderNarasimhanFiltration₂ ν ![n, y, n']
  have product : ‖η‖ ^ 2 ≤ ‖y‖ * ‖η‖ :=
    (norm_sq_le_localParabolicDegree_triple h).trans (localParabolicDegree_le_norm_mul_norm ..)
  nlinarith [EuclideanCone.norm_nonneg y]

theorem harderNarasimhanFibre_triple_eq_of_norm_le (h : IsOpposite n n')
    (le : ‖y‖ ≤ ‖harderNarasimhanFiltration₂ ν ![n, y, n']‖) :
    harderNarasimhanFibre ν ![n, y, n'] (ν 1) = y := by
  refine fibre_eq_of_le_localParabolicDegree ?_
  grw [← norm_sq_le_localParabolicDegree_triple h, le, two_mul]
  exact EuclideanCone.norm_nonneg y

theorem degree_le_add_localParabolicDegree (fixed : harderNarasimhanFibre ν ![n, y, n'] (ν 1) = y) :
    letI η := harderNarasimhanFiltration₂ ν ![n, y, n']
    η.degree ≤ localParabolicDegree (ν 0) n η + localParabolicDegree (ν 2) n' η := by
  set η := harderNarasimhanFiltration₂ ν ![n, y, n']
  have middle : localParabolicDegree (ν 1) y η ≤ ‖η‖ ^ 2 := by
    grw [localParabolicDegree_le_norm_mul_norm, ← norm_harderNarasimhanFibre _ _ (ν 1), fixed, sq]
  have gradient : ‖η‖ ^ 2 ≤ parabolicDegree ν ![n, y, n'] η :=
    (isGradientOn_harderNarasimhanFiltration₂ ..).norm_sq_le
  rw [parabolicDegree_triple] at gradient
  linarith

theorem degree_harderNarasimhanFiltration₂_triple_le (fixed : harderNarasimhanFibre ν ![n, y, n'] (ν 1) = y) :
    (harderNarasimhanFiltration₂ ν ![n, y, n']).degree ≤
      ⟪n, harderNarasimhanFibre ν ![n, y, n'] (ν 0)⟫ + ⟪n', harderNarasimhanFibre ν ![n, y, n'] (ν 2)⟫ :=
  (degree_le_add_localParabolicDegree fixed).trans
    (add_le_add (localParabolicDegree_le_inner_fibre _ _ _)
      (localParabolicDegree_le_inner_fibre _ _ _))

theorem harderNarasimhanFiltration₂_triple_eq (h : IsOpposite n n') (hξ : ξ.HasFiniteDegree)
    (ends : ξ.degree ≤ localParabolicDegree (ν 0) n ξ + localParabolicDegree (ν 2) n' ξ)
    (norm_eq : ‖ξ‖ = ‖y‖)
    (full : ‖y‖ ^ 2 ≤ localParabolicDegree (ν 1) y ξ) : harderNarasimhanFiltration₂ ν ![n, y, n'] = ξ :=
  harderNarasimhanFiltration₂_eq_of_norm_le ν hξ (norm_eq ▸ norm_harderNarasimhanFiltration₂_triple_le ν y h) <| by
    grw [parabolicDegree_triple, ends, sub_self, add_zero, norm_eq, full]

theorem le_localParabolicDegree_harderNarasimhanFiltration₂_triple (h : IsOpposite n n')
    (fixed : harderNarasimhanFibre ν ![n, y, n'] (ν 1) = y) (hx : Splits n n' x) :
    ⟪x ∔ n', y⟫ - ⟪n', y⟫ ≤ localParabolicDegree (ν 0) x (harderNarasimhanFiltration₂ ν ![n, y, n']) := by
  set η := harderNarasimhanFiltration₂ ν ![n, y, n']
  have ends : η.degree ≤ localParabolicDegree (ν 0) n η + localParabolicDegree (ν 2) n' η :=
    degree_le_add_localParabolicDegree fixed
  have last : localParabolicDegree (ν 2) n' η - η.degree ≤ ⟪n', y⟫ :=
    calc _ ≤ ⟪η, const n'⟫ :=
          localParabolicDegree_sub_degree_le_inner_const _ (isGradientOn_harderNarasimhanFiltration₂ ν _).mem n'
      _ ≤ ⟪η.fibre (ν 1), n'⟫ := η.inner_const_le_inner_fibre (ν 1) _
      _ = ⟪n', y⟫ := by rw [fibre_harderNarasimhanFiltration₂, fixed, EuclideanCone.inner_comm]
  have split := calc ⟪x ∔ n', y⟫
    _ = ∑ v, ⟪![n, y, n'] v, x ∔ n'⟫ := by
        simp [Fin.sum_univ_three, EuclideanCone.inner_comm _ (x ∔ n'),
          (hx.coneAdd h h.splits_right).inner_eq_neg]
    _ ≤ ⟪const (x ∔ n'), η⟫ := by grw [sum_inner_le_inner_harderNarasimhanFiltration₂ ν, EuclideanCone.inner_comm]
  calc _ ≤ localParabolicDegree (ν 0) n η + ⟪const (x ∔ n'), η⟫ := by
        linarith only [ends, last, split]
    _ ≤ localParabolicDegree (ν 0) (n ∔ (x ∔ n')) η := localParabolicDegree_add_inner_le ..
    _ = localParabolicDegree (ν 0) x η := by
      rw [coneAdd_comm n, hx.symm.coneAdd_coneAdd_eq_self h.symm]

omit [Fact p.Prime] in
theorem harderNarasimhanFibre_triple_coneAdd {X : Type*} [CatZeroCone X] [WeightCone K M X]
    {x y z n : X} {s} (tight : ⟪harderNarasimhanFibre ν ![x, y, z] s, n⟫ ≤ ∑ v, ⟪![x, y, z] v, n⟫) :
    harderNarasimhanFibre ν ![x ∔ n, y, z] s = harderNarasimhanFibre ν ![x, y, z] s ∔ n := by
  have data : ![x ∔ n, y, z] = fun v => ![x, y, z] v ∔ (![1, 0, 0] v : ℝ≥0) • n := by
    simp [funext_iff, Fin.forall_fin_succ, EuclideanCone.zero_smul]
  simp [data, harderNarasimhanFibre_coneAdd_smul_of_inner_le _ _ tight, Fin.sum_univ_three]

end ParabolicBundle

theorem OnePoint.eventually_eq_units : ∀ᶠ s : OnePoint K in cofinite, ∃ t : Kˣ, s = (t : K) := by
  filter_upwards
    [eventually_cofinite_ne OnePoint.infty, eventually_cofinite_ne ((0 : K) : OnePoint K)]
    with s ne_infty ne
  obtain ⟨s, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ne_infty
  exact ⟨.mk0 s (by grind), rfl⟩

namespace RealFiltration.Splitting

open LimitBundleFiltration

variable {n n' : Splitting (M.Sub Unit)} {y y' : M.Filtration}

variable (n) in
noncomputable def orbitMap (t : Kˣ) (y : M.Filtration) : M.Filtration :=
  harderNarasimhanFibre (zeroOneInfty K) ![n.down, y, n.up] (t : K)

variable (n y) in
def HasOrbit : Prop := n.orbitMap 1 y = y

variable (n y) in
noncomputable abbrev orbitHNFiltration : LimitBundleFiltration M.Filtration :=
  harderNarasimhanFiltration₂ (zeroOneInfty K) ![n.down, y, n.up]

theorem orbitMap_eq_of_splits (h : n.Splits y) (t : Kˣ) : n.orbitMap t y = y := by
  have constant : n.orbitHNFiltration y = .const y :=
    harderNarasimhanFiltration₂_triple_eq n.isOpposite.symm (hasFiniteDegree_const y)
      (by simp [degree_const, localParabolicDegree_const, inner_comm _ y, h.inner_eq_neg])
      (LimitBundleFiltration.norm_const y) (by rw [localParabolicDegree_const, inner_self])
  rw [orbitMap, harderNarasimhanFibre, ← orbitHNFiltration, constant, fibre_const]

theorem splits_of_forall_orbitMap_eq (fixed : ∀ t, n.orbitMap t y = y) : n.Splits y := by
  have single : harderNarasimhanFiltration₂ (.punit ∞) (fun _ : Unit => y) = .const y :=
    harderNarasimhanFiltration₂_eq_const_of_forall_ne_eq_zero _ () (by simp)
  have constant : n.orbitHNFiltration y = .const y := by
    refine (harderNarasimhanFiltration₂_eq_of_eventually ?_).trans single
    filter_upwards [eventually_eq_units] with _ ⟨t, eq⟩
    rw [eq, ← orbitMap, fixed, harderNarasimhanFibre, single, fibre_const]
  have ends : 0 ≤ ⟪y, n.down⟫ + ⟪y, n.up⟫ := by
    simpa [constant, degree_const, localParabolicDegree_const, inner_comm _ y] using
      degree_le_add_localParabolicDegree (ν := zeroOneInfty K) (fixed 1)
  exact (n.isOpposite.inner_add_inner_nonpos y).antisymm (by linarith)

theorem HasOrbit.inner_sub_inner_le_localParabolicDegree [DecidableEq K] (h : n'.HasOrbit y')
    (γ : GL (Fin 2) K)
    (same : ∀ s t : Kˣ, γ • ((s : K) : OnePoint K) = (t : K) → n'.orbitMap s y' = n.orbitMap t y)
    {x : M.Filtration} (hx : n'.Splits x) :
    ⟪x ∔ n'.up, y'⟫ - ⟪n'.up, y'⟫ ≤
      localParabolicDegree (γ • ((0 : K) : OnePoint K)) x (n.orbitHNFiltration y) := by
  let ν := (zeroOneInfty K).trans (MulAction.toPerm γ : Equiv.Perm (OnePoint K)).toEmbedding
  let z := ![n'.down, y', n'.up]
  have moved (s : Kˣ) : n'.orbitMap s y' = harderNarasimhanFibre ν z (γ • ((s : K) : OnePoint K)) :=
    harderNarasimhanFibre_mobius ν z _ γ fun _ => rfl
  have bundle : n.orbitHNFiltration y = harderNarasimhanFiltration₂ ν z := by
    refine harderNarasimhanFiltration₂_eq_of_eventually ?_
    filter_upwards [eventually_eq_units,
      (MulAction.injective γ⁻¹).tendsto_cofinite.eventually eventually_eq_units]
    rintro _ ⟨t, rfl⟩ ⟨s, eq⟩
    have image : γ • ((s : K) : OnePoint K) = (t : K) := (inv_smul_eq_iff.1 eq).symm
    calc _ = n'.orbitMap s y' := (same s t image).symm
      _ = _ := by rw [moved, image]
  have fixed : harderNarasimhanFibre ν z (ν 1) = y' := (moved 1).symm.trans h
  exact bundle ▸ le_localParabolicDegree_harderNarasimhanFiltration₂_triple n'.isOpposite.symm fixed hx.symm

theorem orbitMap_translate (t : Kˣ) (b c : ℝ) :
    (n.translate c).orbitMap t (y.translate b) = (n.orbitMap t y).translate b := by
  have moved :=
    harderNarasimhanFibre_translate (zeroOneInfty K) (z := ![n.down, y, n.up]) (t : K) ![-c, b, c]
  rw [show ∑ v, ![-c, b, c] v = b by simp [Fin.sum_univ_three]] at moved
  exact .trans (congrArg (harderNarasimhanFibre _ · _) (funext fun v => by fin_cases v <;> rfl)) moved

namespace HasOrbit

variable (h : n.HasOrbit y)
include h

theorem norm_orbitHNFiltration : ‖n.orbitHNFiltration y‖ = ‖y‖ :=
  (norm_harderNarasimhanFibre ..).symm.trans (congrArg _ h)

theorem coneAdd_of_commute (h' : n'.HasOrbit y) (commute : n.Commute n')
    {N : Splitting (M.Sub Unit)}
    (up : N.up = n.up ∔ n'.up) (down : N.down = n.down ∔ n'.down) : N.HasOrbit y := by
  let e : Unit ⊕ Fin 2 ↪ Fin 3 := ⟨Sum.elim 1 ![0, 2], by decide⟩
  let ν := e.trans (zeroOneInfty K)
  let ends (m : Splitting (M.Sub Unit)) := ![m.down, m.up]
  let H (x : Fin 2 → M.Filtration) := harderNarasimhanFibre ν (Sum.elim (fun _ => y) x) (ν (.inl ()))
  have fibre (m) : H (ends m) = m.orbitMap 1 y := by
    have data : Sum.elim (fun _ => y) (ends m) = (![m.down, y, m.up] <| e ·) :=
      funext (Sum.rec (fun _ => rfl) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    have onto : Function.Surjective e := by decide
    simp only [H, ν, data, harderNarasimhanFibre,
      harderNarasimhanFiltration₂_comp_of_eq_zero _ _ e fun v => absurd (onto v)]
    rfl
  have sum : (fun a => ends n a ∔ ends n' a) = ends N := by simp [ends, up, down, funext_iff]
  have cancel : ∑ a, ∑ b, ⟪ends n a, ends n' b⟫ = 0 := by
    rw [Finset.sum_comm]
    simp [ends, inner_comm n.down, inner_comm n.up, commute.up.inner_eq_neg,
      commute.down.inner_eq_neg]
  have long := calc ‖y‖ ^ 2
    _ = ‖H (ends n)‖ ^ 2 + ‖H (ends n')‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪ends n a, ends n' b⟫ -
        ∑ _ : Unit, ‖y‖ ^ 2 := by
      rw [fibre, fibre, h, h', cancel]
      simp
    _ ≤ ‖H fun a => ends n a ∔ ends n' a‖ ^ 2 :=
      (norm_harderNarasimhanFibre_sq_superadditive (by simp) ..).1
    _ = ‖N.orbitHNFiltration y‖ ^ 2 := by rw [sum, fibre, orbitMap, norm_harderNarasimhanFibre]
  exact harderNarasimhanFibre_triple_eq_of_norm_le N.isOpposite.symm
    (le_of_sq_le_sq long (EuclideanCone.norm_nonneg _))

theorem norm_sq_le_localParabolicDegree (t : Kˣ) :
    ‖n.orbitHNFiltration y‖ ^ 2 ≤ localParabolicDegree (t : K) (n.orbitMap t y)
      (n.orbitHNFiltration y) := by
  obtain rfl | ne := eq_or_ne t 1
  ·
    rw [show n.orbitMap 1 y = y from h]
    exact norm_sq_le_localParabolicDegree_triple n.isOpposite.symm
  ·
    have off : ((t : K) : OnePoint K) ∉ Set.range (zeroOneInfty K) := by simp [coe_zeroOneInfty, ne]
    let I : Finset (Fin 3) := {2}ᶜ
    have finite : ∀ v ∉ I, zeroOneInfty K v = .infty := by simp [I, coe_zeroOneInfty]
    have budget : (1 : ℝ≥0) * I.card ≤ 1 + 1 := by norm_num [I, Finset.card_compl]
    have full : (1 : ℝ≥0) * ‖n.orbitHNFiltration y‖ ^ 2 ≤
        localParabolicDegree (t : K) ((1 : ℝ≥0) • n.orbitMap t y) (n.orbitHNFiltration y) :=
      mul_norm_sq_le_localParabolicDegree ![n.down, y, n.up] off I finite one_ne_zero budget
    simpa using full

open Polynomial in
theorem orbitMap_orbitMap {k : ℕ} {N : Splitting (M.Sub Unit)} (up : N.up = (k : ℝ≥0) • n.up)
    (down : N.down = (k : ℝ≥0) • n.down) (s t : Kˣ) :
    N.orbitMap s (n.orbitMap t y) = n.orbitMap (t * s ^ k) y := by
  obtain rfl | pos := k.eq_zero_or_pos
  · have splits : N.Splits (n.orbitMap t y) := by
      simp [EuclideanCone.Splits, up, down, EuclideanCone.inner_smul_right]
    simpa using N.orbitMap_eq_of_splits splits s
  obtain ⟨φ, degree_eq, at_infty, multiplicity⟩ :=
    RationalMap.exists_of_isCoprime (isCoprime_one_right (x := C t.1 * X ^ k)) pos (by simp)
  have at_zero : k ≤ φ.multiplicity (0 : K) (0 : K) := (multiplicity ..).2 (by simp)
  have value (u : K) : (1 : ℕ) ≤ φ.multiplicity u (t * u ^ k : K) :=
    (multiplicity ..).2 (by simp [dvd_iff_isRoot])
  let η := n.orbitHNFiltration y
  let ξ := η.pullback φ
  have finite : η.HasFiniteDegree := (isGradientOn_harderNarasimhanFiltration₂ ..).mem
  have tight : η.degree ≤ localParabolicDegree (0 : K) n.down η + localParabolicDegree ∞ n.up η :=
    degree_le_add_localParabolicDegree h
  have ends := calc ξ.degree
    _ ≤ k * η.degree := by simpa [degree_eq] using finite.degree_pullback_le φ
    _ ≤ k * localParabolicDegree (0 : K) n.down η + k * localParabolicDegree ∞ n.up η := by
      grw [tight, mul_add]
    _ ≤ localParabolicDegree (0 : K) N.down ξ + localParabolicDegree ∞ N.up ξ := by
        grw [up, down, mul_localParabolicDegree_le_pullback _ _ _ at_zero,
          mul_localParabolicDegree_le_pullback _ _ _ at_infty]
  set y' := n.orbitMap t y
  have norm_eq : ‖y'‖ = ‖η‖ := norm_harderNarasimhanFibre ..
  have full := calc ‖y'‖ ^ 2
    _ ≤ localParabolicDegree (t : K) y' η := norm_eq ▸ h.norm_sq_le_localParabolicDegree t
    _ ≤ localParabolicDegree (1 : K) y' ξ := by
      simpa using mul_localParabolicDegree_le_pullback _ y' η (value 1)
  have same : N.orbitHNFiltration y' = ξ :=
    harderNarasimhanFiltration₂_triple_eq N.isOpposite.symm (finite.pullback φ)
    ends (by rw [norm_pullback, norm_eq]) full
  calc (N.orbitHNFiltration y').fibre (s : K) = ξ.fibre (s : K) := by rw [same]
    _ = η.fibre (t * s ^ k : Kˣ) := by
      rw [fibre_pullback, φ.apply_eq_of_le_multiplicity one_ne_zero (value s)]
      simp

end HasOrbit

end RealFiltration.Splitting
