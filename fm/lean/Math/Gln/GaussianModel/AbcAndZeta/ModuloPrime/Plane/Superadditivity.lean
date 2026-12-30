import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Plane.Inequality
import Gln.ForMathlib.Polynomial.ProjectiveLine.PrimeFieldPoint

open Function ParabolicBundle RankModule RealFiltration CatZeroCone EuclideanCone ModP Plane
  Polynomial OnePoint Fintype MetricLattice
open scoped NNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsPrimeFieldClosure K p] {M : RankModule K}
  {ι : Type} [Fintype ι]

theorem ParabolicBundle.harderNarasimhanFibre_punit (t s : OnePoint K) (z : Unit → M.Filtration) :
    harderNarasimhanFibre (.punit t) z s = z () := by
  simp [harderNarasimhanFibre, harderNarasimhanFiltration₂_eq_const_of_forall_ne_eq_zero (z := z) _ ()]

variable {J : Type} [Fintype J] {ν : J ⊕ ι ↪ OnePoint K} {s : OnePoint K}
  (common : ∀ v, ν v = s ↔ v.isLeft)

include common in
private theorem exists_harderNarasimhanFibre_eq_at_infty :
    ∃ (ν' : J ⊕ ι ↪ OnePoint K) (c : ι → K), (∀ v, ν' v = v.elim (fun _ => ∞) (c ·)) ∧
      ∀ z : _ → M.Filtration, harderNarasimhanFibre ν z s = harderNarasimhanFibre ν' z ∞ := by
  classical
  obtain ⟨γ, rfl⟩ := exists_mem_SL2 K s
  let ν' := ν.trans (MulAction.toPerm (γ.mapGL K)⁻¹).toEmbedding
  have infty (v) : ν' v = ∞ ↔ v.isLeft := inv_smul_eq_iff.trans (common v)
  choose c nodes using fun a : ι => ne_infty_iff_exists.1 ((infty (.inr a)).not.2 nofun)
  exact ⟨ν', c, by simp [infty, nodes],
    fun z => (harderNarasimhanFibre_mobius ν z ∞ (γ.mapGL K) (by simp [ν'])).symm⟩

include common in
theorem ParabolicBundle.norm_harderNarasimhanFibre_sq_superadditive (w : J → M.Filtration)
    (x x' : ι → M.Filtration) :
    letI h (y : ι → M.Filtration) := harderNarasimhanFibre ν (Sum.elim w y) s
    letI bound := ‖h x‖ ^ 2 + ‖h x'‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2
    letI h'' := h fun a => x a ∔ x' a
    bound ≤ ‖h''‖ ^ 2 ∧
      (IsEmpty J → min (‖h''‖ ^ 2) (‖h x ∔ h x'‖ ^ 2) ≤ bound → h'' = h x ∔ h x') := by
  obtain ⟨ν, c, nodes, moved⟩ := exists_harderNarasimhanFibre_eq_at_infty (M := M) common
  have injective : Injective c := fun a b eq => Sum.inr.inj (ν.injective (by simp [nodes, eq]))
  let ℓ : J ⊕ Fin 2 × ι → Line K := Sum.map (fun _ => ∞) (.map ![0, 1] c)
  let y : Fin 2 → _ := ![x, x']
  let z := Sum.elim w (uncurry y)
  let slope : Fin 2 ↪ OnePoint K := ⟨![(0 : K), (1 : K)], by simp⟩
  let parallel (i : Fin 2) : Pencil ℓ :=
    { centre := .some (∞, ![0, 1] i), line := Sum.map id (i, ·), direction := ν
      through_eq := by simp [ℓ, Point.through, linearFormThrough, nodes] }
  let crossing (a b : ι) : Pencil ℓ :=
    { centre := .some (↑(c a - c b), c a), line i := .inr (i, ![a, b] i), direction := slope
      through_eq := by simp [ℓ, slope, Point.through, linearFormThrough] }
  let C : Crossings _ ℓ :=
    { pencil := Sum.elim parallel (uncurry crossing)
      injective_centre := by
        simp [Injective, parallel, crossing, ← injective.eq_iff]
        grind
      meets := by simp +instances [Pairwise, parallel, crossing] }
  let h (y : ι → M.Filtration) := harderNarasimhanFibre ν (Sum.elim w y) ∞
  have weights (i) : z ∘ (parallel i).line = Sum.elim w (y i) := Sum.elim_comp_map ..
  have at_parallel (i) :
      (parallel i).excess z = ‖h (y i)‖ ^ 2 - (∑ j, ‖w j‖ ^ 2 + ∑ a, ‖y i a‖ ^ 2) := by
    simp only [Pencil.excess, weights, h, norm_harderNarasimhanFibre]
    simp +instances [z, parallel]
  have at_crossing (a b) : (crossing a b).excess z = 2 * ⟪x a, x' b⟫ := calc
    _ = ‖x a ∔ x' b‖ ^ 2 - (‖x a‖ ^ 2 + ‖x' b‖ ^ 2) := by
      simp +instances [Pencil.excess, crossing, z, y, ← norm_harderNarasimhanFibre _ _ ∞,
        harderNarasimhanFibre_fin_two]
    _ = _ := by rw [norm_coneAdd_sq, add_sub_cancel_left]
  have bound : C.chernNumber z =
      ‖h x‖ ^ 2 + ‖h x'‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2 := by
    have lines : ∑ l, ‖z l‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 + ∑ i, ∑ a, ‖y i a‖ ^ 2 := by
      simp [z, sum_prod_type]
    simp [Crossings.chernNumber, lines, C, at_parallel, at_crossing, y, sum_prod_type,
      ← Finset.mul_sum]
    ring
  let origin (j : J) : Pencil ℓ :=
    { centre := ∞, line := fun _ => .inl j, direction := .punit ∞, through_eq _ := rfl }
  let L : Transversal ℓ (.some 0) ν :=
    { pencil := Sum.elim origin fun a => crossing a a
      notMem_range := by simp [ℓ]
      centre_eq := by simp [origin, crossing, nodes]
      cover := by simp +instances [origin, crossing] }
  have sums : L.weight z = Sum.elim w fun a => x a ∔ x' a :=
    funext (Sum.rec (fun _ => harderNarasimhanFibre_punit ..) fun _ => harderNarasimhanFibre_fin_two ..)
  simp only [moved]
  rw [← bound, ← sums, norm_harderNarasimhanFibre]
  refine ⟨C.chernNumber_le z L, fun empty tight => ?_⟩
  let L' : Transversal ℓ ∞ slope :=
    { pencil := parallel
      notMem_range := by simp [ℓ]
      centre_eq := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
      cover := by simp +instances [parallel] }
  have fibres : harderNarasimhanFibre slope (L'.weight z) ∞ = h x ∔ h x' := by
    simp only [harderNarasimhanFibre_fin_two, Transversal.weight, L', weights]
    rfl
  have off : ∞ ∉ Set.range ν := by simp [nodes]
  have off' : ∞ ∉ Set.range slope := by simp [slope]
  rw [← fibres] at tight ⊢
  rw [norm_harderNarasimhanFibre, min_le_iff] at tight
  exact tight.elim (C.harderNarasimhanFibre_eq_of_norm_sq_le_chernNumber z L L' rfl off off')
    fun le => (C.harderNarasimhanFibre_eq_of_norm_sq_le_chernNumber z L' L
      Sym2.eq_swap off' off le).symm

section Additivity

variable {ν : ι ↪ OnePoint K} (x x' : ι → M.Filtration)

local notation "h" => harderNarasimhanFibre ν
local notation "x''" => fun a => x a ∔ x' a

theorem ParabolicBundle.norm_harderNarasimhanFibre_sq_superadditive_of_notMem (off : s ∉ Set.range ν) :
    letI bound := ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫
    bound ≤ ‖h x'' s‖ ^ 2 ∧
      (min (‖h x'' s‖ ^ 2) (‖h x s ∔ h x' s‖ ^ 2) ≤ bound → h x'' s = h x s ∔ h x' s) := by
  let e := (Equiv.emptySum Empty ι).toEmbedding
  have common : ∀ v, e.trans ν v = s ↔ v.isLeft := by simpa [e] using off
  have same (y : ι → M.Filtration) :
      harderNarasimhanFibre (e.trans ν) (Sum.elim Empty.elim y) s = h y s := calc
    _ = harderNarasimhanFibre (e.trans ν) (y <| e ·) s := by congr! with (⟨⟨⟩⟩ | a)
    _ = _ := congrArg (·.fibre s) (harderNarasimhanFiltration₂_comp_of_eq_zero ν y e (by simp [e]))
  simpa only [same, sum_empty, sub_zero, Empty.instIsEmpty, forall_const] using
    norm_harderNarasimhanFibre_sq_superadditive common Empty.elim x x'

theorem ParabolicBundle.harderNarasimhanFibre_coneAdd_of_inner_le
    (le : ∀ t, ⟪h x t, h x' t⟫ ≤ ∑ a, ∑ b, ⟪x a, x' b⟫) : h x'' s = h x s ∔ h x' s := by
  let B (t) := ‖h x t‖ ^ 2 + ‖h x' t‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫
  have right (t) : ‖h x t ∔ h x' t‖ ^ 2 ≤ B t := by grw [norm_coneAdd_sq, le]
  obtain ⟨t, off⟩ := (Set.finite_range ν).exists_notMem
  have additive : h x'' t = h x t ∔ h x' t :=
    (norm_harderNarasimhanFibre_sq_superadditive_of_notMem x x' off).2 (min_le_of_right_le (right t))
  have left : ‖h x'' s‖ ^ 2 ≤ B s := by
    simpa only [B, ← additive, norm_harderNarasimhanFibre] using right t
  have test (y y' : ι → M.Filtration) :
      ‖h y s‖ ^ 2 + ∑ b, ∑ a, ⟪y a, y' b⟫ ≤ ⟪h (fun a => y a ∔ y' a) s, h y s⟫ := by
    refine .trans ?_ (inner_harderNarasimhanFiltration₂_le_inner_fibre_harderNarasimhanFibre ..)
    grw [norm_harderNarasimhanFibre, sum_inner_le_inner_harderNarasimhanFiltration₂ ν]
    simpa only [inner_comm] using norm_sq_add_sum_inner_le ν y y'
  have first : ‖h x s‖ ^ 2 + ∑ a, ∑ b, ⟪x a, x' b⟫ ≤ ⟪h x'' s, h x s⟫ := by
    grw [← test, Finset.sum_comm]
  have second : ‖h x' s‖ ^ 2 + ∑ a, ∑ b, ⟪x a, x' b⟫ ≤ ⟪h x'' s, h x' s⟫ := by
    simpa only [coneAdd_comm, inner_comm] using test x' x
  have product : B s ≤ ⟪h x'' s, h x s ∔ h x' s⟫ := by
    linarith [inner_add_inner_le (h x'' s) (h x s) (h x' s)]
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith only [left, right s, product])

end Additivity

namespace ModP

variable {t : K} (ht : t ^ p = t + 1)

local notation "σ" => ZMod.castHom (dvd_refl p) K
local notation "ℙ" => primeFieldPoint p K

theorem sum_through (f : Line (ZMod p) → ℝ) :
    ∑ Q : Point (ZMod p), ∑ s, f (Q.through s) = (p + 1) * ∑ l, f l := by
  have bijective := (bijective_iff_injective_and_card _).2
    ⟨injective_position_through (R := ZMod p), by simp [OnePoint.card_eq]; ring⟩
  simpa [sum_prod_type, OnePoint.card_eq, -sum_sum_type] using bijective.sum_comp (f ·.2)

include ht in
theorem pow_sub_self (w : ZMod p × ZMod p) :
    (σ w.2 + t * σ w.1) ^ p - (σ w.2 + t * σ w.1) = σ w.1 := by
  simp only [add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, ht]
  ring

noncomputable def artinSchreierPoint : OnePoint (ZMod p × ZMod p) ↪ OnePoint K where
  toFun := OnePoint.map fun w => σ w.2 + t * σ w.1
  inj' := Option.map_injective fun w w' eq => by
    have first : w.1 = w'.1 := (σ).injective (by rw [← pow_sub_self ht w, ← pow_sub_self ht w', eq])
    exact Prod.ext first ((σ).injective (by simpa only [first, add_left_inj] using eq))

theorem sum_norm_harderNarasimhanFiltration₂_sq_le (z : Line (ZMod p) → M.Filtration) :
    ∑ Q : Point (ZMod p), ‖harderNarasimhanFiltration₂ ℙ (z ∘ Q.through)‖ ^ 2 ≤
      ‖harderNarasimhanFiltration₂ (artinSchreierPoint ht)
      (·.elim (harderNarasimhanFibre ℙ (z ∘ .inl) t) (z ∘ .inr))‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := by
  let ℓ : Line (ZMod p) → Line K := Sum.map (.map σ) (.map σ σ)
  have rational : ∀ (Q : Point (ZMod p)) (s : OnePoint (ZMod p)),
      Point.through (Q.map (.map (.map σ) σ)) (s.map σ) = ℓ (Q.through s) := by
    simp [OnePoint.forall, ℓ, Point.through, linearFormThrough, -ZMod.castHom_apply]
  let P (Q : Point (ZMod p)) : Pencil ℓ :=
    { centre := Q.map (.map (.map σ) σ), line := Q.through, direction := ℙ, through_eq := rational Q }
  let C : Crossings _ ℓ :=
    { pencil := P
      injective_centre := Option.map_injective ((ℙ).injective.prodMap (σ).injective)
      meets l l' _ := Point.exists_through_eq l l' }
  have irrational (s) (eq : ℙ s = t) : False := by
    simpa [eq, ht] using map_pow_primeFieldPoint (K := K) 1 s
  let onGraph (w : ZMod p × ZMod p) : Pencil ℓ :=
    { centre := .some (t, σ w.2 + t * σ w.1)
      line := fun _ => .inr w
      direction := .punit (σ w.1)
      through_eq _ := congrArg Sum.inr (Prod.ext rfl (add_sub_cancel_right ..)) }
  let L : Transversal ℓ t (artinSchreierPoint ht) :=
    { pencil := (·.elim (P ∞) onGraph)
      notMem_range := by simpa [ℓ] using! irrational
      centre_eq := OnePoint.rec rfl fun _ => rfl
      cover := Sum.rec (fun s => ⟨∞, s, rfl⟩) fun w => ⟨w, (), rfl⟩ }
  have restricted : L.weight z = (·.elim (harderNarasimhanFibre ℙ (z ∘ .inl) t) (z ∘ .inr)) :=
    funext (OnePoint.rec rfl fun _ => harderNarasimhanFibre_punit ..)
  calc _ = C.chernNumber z + p * ∑ l, ‖z l‖ ^ 2 := by
        simp only [Crossings.chernNumber, Pencil.excess]
        rw [Finset.sum_sub_distrib, sum_through (‖z ·‖ ^ 2)]
        ring
    _ ≤ _ := by grw [C.chernNumber_le z L, restricted]

theorem exists_hasFibres_artinSchreierPoint :
    ∃ φ : RationalMap K, φ.HasFibres (artinSchreierPoint ht) ℙ (OnePoint.map Prod.fst)
    (·.elim p fun _ => 1) := by
  have one_lt := (Fact.out : p.Prime).one_lt
  let f : K[X] := X ^ p - X
  have natDegree_eq : f.natDegree = p := by simp [f, natDegree_sub_eq_left_of_natDegree_lt, one_lt]
  obtain ⟨φ, degree_eq, ramified, finite⟩ := RationalMap.exists_of_isCoprime
    (isCoprime_one_right (x := f)) one_lt.pos (by simp [natDegree_eq])
  have simple (c : K) : (1 : ℕ) ≤ φ.multiplicity c (f.eval c : K) :=
    (finite ..).2 (by simp [dvd_iff_isRoot])
  have value (c : K) : φ c = ↑(f.eval c) := φ.apply_eq_of_le_multiplicity one_ne_zero (simple c)
  have root (a b : ZMod p) : f.eval (σ b + t * σ a) = σ a := by
    simpa only [f, eval_sub, eval_pow, eval_X] using pow_sub_self ht (a, b)
  refine ⟨φ,
    { eventually_notMem := ?finite, pos := ?pos, le_multiplicity := ?le, sum_eq r := ?sum }⟩
  case finite =>
    have := f.tendstoCofinite_of_natDegree_ne_zero (by omega)
    have roots := Filter.TendstoCofinite.finite_preimage (f.eval ·)
      ((Set.finite_range ℙ).preimage coe_injective.injOn)
    exact ((roots.image (↑)).insert ∞).subset (OnePoint.rec (by simp) fun c => by simp [value])
  case pos => exact OnePoint.rec one_lt.pos fun _ => one_pos
  case le =>
    rintro (_ | ⟨a, b⟩)
    · show p ≤ φ.multiplicity ∞ ∞
      exact ramified
    · show 1 ≤ φ.multiplicity ↑(σ b + t * σ a) ↑(σ a)
      simpa only [root, Nat.cast_one] using simple (σ b + t * σ a)
  case sum =>
    calc _ = p * r ∞ + ∑ a : ZMod p, ∑ _b : ZMod p, r a := by
          simp [sum_eq_apply_infty_add_sum, Fintype.sum_prod_type]
      _ = p * ∑ v, r v := by simp [sum_eq_apply_infty_add_sum, mul_add, Finset.mul_sum]
      _ = _ := by rw [degree_eq, natDegree_eq]

end ModP
