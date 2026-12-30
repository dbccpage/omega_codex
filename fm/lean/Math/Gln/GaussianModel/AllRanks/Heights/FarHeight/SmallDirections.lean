import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
import Gln.GaussianModel.AllRanks.SmallDirections.SmallDirectionsDense
import Gln.GaussianModel.AllRanks.AmbientModel.ErrorTermRules
import Gln.GaussianModel.Foundations.CodesAndCurves.Length
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Reduction Maass RankTwoForms.Planes Filter Topology 𝔸 Far Scalar NumberField Real Finset IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open Weil (abv zeros)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] {ε : ℝ}

namespace Height
variable {K α : Type} [Field K] [NumberField K] (e : K →+* Qbar) (𝔭 : HeightOneSpectrum (𝓞 K))

theorem posDiv_ideal {d : ℝ} (p : 0 < d) : PosDiv (d • (W.wide e).div (some 𝔭)) :=
  ⟨smul_nonneg p.le ((W.wide e).div_nonneg _), by simpa [(W.wide e).divisorDegree_div] using mul_pos p (W.wide e).unit_pos⟩

theorem motion_ideal {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) {S : Finset α} {s s' : α → K} {a d M : ℝ} (a0 : 0 < a) (d0 : 0 < d) (M0 : 0 < M)
    (sc : 0 < Q.scale) (h : ∀ t ∈ S, abv (.inr 𝔭) (s' t) ≤ 1 ∧ abv (.inr 𝔭) (s t - s' t) ≤ exp (-(M * d))) (w ψ) :
    distAt ((a * d) • (W.wide e).div (some 𝔭)) (F.model w S (fun t => e (s t)) ψ) (F.model w S (fun t => e (s' t)) ψ) ≤ 2 * (a / Q.scale / M) * #S := by
  have o := posDiv_ideal W e 𝔭 (mul_pos a0 d0)
  have : Fact (W.infty ⊓ (a * d) • (W.wide e).div (some 𝔭) = 0) := ⟨by
    rw [W.infty_eq e]; exact Probe.smul_inf_smul (by positivity) (by positivity) ((W.wide e).div_inf (by simp))⟩
  have int {y : K} (h : abv (.inr 𝔭) y ≤ 1) := Powers.of_abs e o.nonneg le_rfl h
  have i t (m : t ∈ S) := int (y := s t) <| by
    simpa using (Weil.ultra 𝔭 (s t - s' t) (s' t)).trans (max_le ((h t m).2.trans (by simp; positivity)) (h t m).1)
  have z : 0 ≤ a / Q.scale / M := by positivity
  rw [distAt_eq o, F.red_model i, F.red_model fun t m => int (h t m).1]
  refine (F.mod _).motion i (fun t m => int (h t m).1) z fun t m => F.kills o ?_
  have r := Q.ratio_N (Q.ratio_len z)
  simp only [← map_sub, ← map_pow]
  refine AllFields.vanishes_of_abs e (by simpa only [map_pow] using Adm.pow _ (.of_ratio r)) (S := {𝔭}) (d := fun _ => a * d) o.nonneg (by simp) ?_
  simp only [mem_singleton, forall_eq]
  intro c l
  filter_upwards [(r.mul_const (-(M * d))).eventually_le_const (lt_of_eq_of_lt (by field) l)] with i l
  change abv (.inr 𝔭) _ ≤ _
  grw [map_pow, (h t m).2, ← exp_nat_mul, ← l]
  have := τ.N_pos i
  exact le_of_eq (congrArg exp (by simp; field))

theorem exists_place {I : Type*} [Fintype I] {ι : I → Type} [∀ i, Finite (ι i)] {A C : ∀ i, L.Sub (ι i)} (b : ∀ i, Bdl (A i)) (c : ∀ i, Bdl (C i)) {p : ℕ}
    (prime : p.Prime) {a : ℝ} (a0 : 0 < a) (big : ∑ i, (ht (A i) + ht (C i)) < a * log p * ε) : ∃ 𝔭, 0 < zeros K p (.inr 𝔭) ∧
      ∀ i, (red ((a * zeros K p (.inr 𝔭)) • (W.wide e).div (some 𝔭))).loss (A i) (C i) ≤ ε := by
  let V 𝔭 := (a * zeros K p (.inr 𝔭)) • (W.wide e).div (some 𝔭)
  have z 𝔭 : 0 ≤ a * zeros K p (.inr 𝔭) := mul_nonneg a0.le (Weil.zeros_nonneg p _)
  have pos 𝔭 : 0 ≤ V 𝔭 := smul_nonneg (z 𝔭) ((W.wide e).div_nonneg _)
  have total : ∑ 𝔭 ∈ (zeros K p).support.toRight, ddeg (V 𝔭) = a * log p := by
    rw [← Weil.deg_zeros (K := K), Weil.deg_eq_sum (s := .disjSum ∅ (zeros K p).support.toRight) (by simp)]
    simp [V, (W.wide e).divisorDegree_div, W.unit_wide, div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]
  have le := sum_le_sum (s := univ) fun i _ => sum_loss_le (S := (zeros K p).support.toRight) (fun 𝔭 _ => pos 𝔭)
    (fun 𝔭 _ 𝔮 _ n => Probe.smul_inf_smul (z 𝔭) (z 𝔮) ((W.wide e).div_inf (by simpa))) (b i) (c i)
  rw [sum_comm] at le; rw [← total, sum_mul] at big
  obtain ⟨𝔭, m, lt⟩ := exists_lt_of_sum_lt (le.trans_lt big)
  rw [← mul_sum] at lt
  exact ⟨𝔭, (Weil.zeros_nonneg p _).lt_of_ne' (by simpa using m), fun i =>
    (single_le_sum (f := fun i => (red (V 𝔭)).loss (A i) (C i)) (by simp) (mem_univ i)).trans (lt_of_mul_lt_mul_left lt (divisor_degree_nonneg (pos 𝔭))).le⟩

theorem exists_test (t : FarTest L n) (x : FarPoint n) (p : 0 < ε) : ∃ A C : L.Sub t.Slots, Bdl A ∧ Bdl C ∧ ∀ β V, PosDiv V →
    FarPoint.count W ⟨x.g, β⟩ t ≤ x.count W t + 2 * ε + (red V).loss A C + ∑ s, distAt V (t.kernels (FarPoint.model W ⟨x.g, β⟩) s) (t.kernels (x.model W) s) := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  obtain ⟨g, h⟩ := (eventually_countable_forall.2 fun β => t.eventually_value (constants L).incl (FarPoint.model W ⟨x.g, β⟩)).exists
  obtain ⟨A, a, d⟩ := Degrees.dense.exists_dist_lt (t.input (x.model W) g) p
  obtain ⟨C, c, d'⟩ := Degrees.dense.exists_dist_lt ((constants L).incl t.coeff) p
  refine ⟨A, C, a, c, fun β V o => ?_⟩
  have e : ∑ s, distAt V (t.kernels (FarPoint.model W ⟨x.g, β⟩) s) (t.kernels (x.model W) s) =
      dist (red V (t.input (FarPoint.model W ⟨x.g, β⟩) g)) (red V (t.input (x.model W) g)) := by
    simp only [Layout.input, spread, map_directSumSub, dist_directSum₂, ← distAt_eq o, distAt_perm]
  rw [FarPoint.count, FarPoint.count, ← h β, ← h x.α, e]
  generalize t.input (x.model W) g = Y at *; generalize t.input (FarPoint.model W ⟨x.g, β⟩) g = Z; generalize (constants L).incl t.coeff = D at *
  linarith [(red V).loss_le_add Y D A C, (red V).loss_nonneg Z D, Spec.loss.eq_1 (red V) Y D, Spec.loss.eq_1 (red V) Z D,
    rk_le_rk_add_excess (red V Z ⊓ red V D) (red V Y ⊓ red V D), excess_inf_right_le (red V Z) (red V Y) (red V D), excess_le_dist₂ (red V Z) (red V Y)]

theorem exists_depth {I : Type*} [Fintype I] (t : I → FarTest L n) {g : GL (Fin n) 𝔸} {α} {y : Fin (frank n) → Fld n}
    (lin : ∀ u, FarPoint.site ⟨g, α⟩ u = embeddingInAlgebraicClosure₂ n (∑ i, (restrictionCoordinates n).symm u i * y i)) (pos : 0 < ε) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ M : ℕ,
    ∀ {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (ι : Fld n →+* K), e.comp ι = embeddingInAlgebraicClosure₂ n → ∃ 𝔭 : HeightOneSpectrum (𝓞 K), Weil.char (.inr 𝔭) = p ∧
      ∀ (x : Fin (frank n) → K) β, (∀ i, abv (.inr 𝔭) (x i - ι (y i)) ≤ abv (.inr 𝔭) (p : K) ^ M) →
        (∀ u, FarPoint.site ⟨g, β⟩ u = e (∑ i, ι ((restrictionCoordinates n).symm u i) * x i)) → ∀ i, FarPoint.count W ⟨g, β⟩ (t i) ≤ FarPoint.count W ⟨g, α⟩ (t i) + 4 * ε := by
  choose A C b c le using fun i => exists_test W (t i) ⟨g, α⟩ pos
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun s => (vectors g ((t i).label s).1).eventually_all.2 fun u _ =>
    (eventually_integralAt (∑ i, (restrictionCoordinates n).symm u i * y i)).and (eventually_all.2 fun i => eventually_integralAt ((restrictionCoordinates n).symm u i))] with p den prime
  obtain ⟨a, a0, big⟩ := exists_pos_lt_mul (mul_pos (log_pos (Nat.one_lt_cast.2 prime.one_lt)) pos) (∑ i, (ht (A i) + ht (C i)))
  obtain ⟨M, M0, deep⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun i => (tendsto_finsetSum univ fun s _ =>
    ((tendsto_const_div_atTop_nhds_zero_nat (a / ((levels W).width ((t i).kind ((t i).frame s) * density g)).scale)).const_mul 2).mul_const
      (#(vectors g ((t i).label s).1) : ℝ)).eventually_le_const (u := ε) (by simpa)).exists
  refine ⟨M, fun {K} _ _ e ι emb => ?_⟩
  obtain ⟨𝔭, z, loss⟩ := exists_place W e b c prime a0 (by rwa [mul_assoc])
  have ch := Weil.char_eq_of_zeros prime z.ne'
  refine ⟨𝔭, ch, fun x β near site i => ?_⟩
  grw [le i β _ (posDiv_ideal W e 𝔭 (mul_pos a0 z)), loss i, (sum_le_sum fun j _ => ?_).trans (deep i)]
  · linarith
  have f u : FarPoint.site ⟨g, α⟩ u = e (ι (∑ i, (restrictionCoordinates n).symm u i * y i)) := by rw [lin, ← emb]; rfl
  have w := mul_pos ((t i).kind ((t i).frame j)).2 (density_pos g)
  simp only [Layout.kernels, FarPoint.model, FarPoint.frame, funext site, funext f]
  refine motion_ideal W e 𝔭 _ a0 z (mod_cast M0) (by rwa [(levels W).scale_width w]) (fun u m => ?_) _ _
  refine ⟨(den i j u m).1 ι 𝔭 ch, ?_⟩
  rw [Weil.zeros_inr, mul_neg, neg_neg, exp_nat_mul, exp_log (by simp [prime.ne_zero]), map_sum ι, ← sum_sub_distrib]
  refine sum_induction _ (abv (.inr 𝔭) · ≤ _) (fun _ _ a b => (Weil.ultra 𝔭 ..).trans (max_le a b)) (by simp) fun l _ => ?_
  grw [map_mul ι, ← mul_sub, map_mul, near, (den i j u m).2 l ι 𝔭 ch, one_mul]

theorem exists_small_coords {X : ℝ} {α} (h : intDir α ∈ linearAt (shrink n X)) :
    ∃ y : Fin (frank n) → Fld n, ∀ u, FarPoint.site ⟨shrink n X, intDir α⟩ u = embeddingInAlgebraicClosure₂ n (∑ i, (restrictionCoordinates n).symm u i * y i) := by
  have : IsLinDir n (intDir α) := isLinDir_iff.2 fun c t => by
    simpa [FarPoint.site, Rat.smul_def, algebraMap_eq_fieldEmb] using FarPoint.IsLinear.site_multAt (x := ⟨shrink n X, intDir α⟩) ⟨isStable_shrink X, h⟩ c t
  refine ⟨headDir n (α ·), fun u => ?_⟩
  have e := sum_linDir n ((restrictionCoordinates n).symm u) (headDir n (intDir α))
  rw [this.eq] at e
  simpa [FarPoint.site, Rat.smul_def, algebraMap_eq_fieldEmb, headDir, intDir] using e

theorem small_mem_linearAt {X : ℝ} {α} {y : Fin (frank n) → Qbar} (h : ∀ u, FarPoint.site ⟨shrink n X, α⟩ u = ∑ i, embeddingInAlgebraicClosure₂ n ((restrictionCoordinates n).symm u i) * y i) :
    α ∈ linearAt (shrink n X) := mem_linearAt.2 fun c => funext fun j => by
  have (u : Fin n → ℚ) : FarPoint.site ⟨shrink n X, α⟩ ((mult n c).mulVec u) = embeddingInAlgebraicClosure₂ n c * FarPoint.site ⟨shrink n X, α⟩ u := by simp [h, mul_sum, mul_assoc]
  simpa [FarPoint.site, Matrix.vecMul, dotProduct, mul_comm (α _), Pi.single_apply, apply_ite (Rat.cast : ℚ → Qbar)] using this (Pi.single j 1)

variable (n) in
structure SmallTerm (C : ℝ) (x : FarPoint n) where
  side : ℕ
  K : Type
  [isField : Field K]
  [numberField : NumberField K]
  e : K →+* Qbar
  dir : SmallDir n C side K
  b : Fin side → K
  lattice_eq : x.g = shrink n side
  site_eq (t) : x.site t = e (dir.site t)
  injective : Function.Injective dir.site
  offsets : dir.Offsets b

attribute [instance] SmallTerm.isField SmallTerm.numberField

variable (n) in
theorem frequently_small [NeZero n] : ∃ C, ∃ᶠ x in generic W n, Nonempty (SmallTerm n C x) := by
  classical
  obtain ⟨C, small⟩ := SmallDir.exists_near (restrictionCoordinates n).symm
  have (i : ℕ × Finset (FarTest L n)) : ∃ (x : _) (S : SmallTerm n C x), S.side = i.1 + 1 ∧ x.IsLinear ∧
      ∀ t ∈ i.2, x.count W t ≤ leastCount W t x.g + 5 * (1 / (i.1 + 1)) := by
    have pos : (0 : ℝ) < 1 / (i.1 + 1) := by positivity
    obtain ⟨α, lin, -, low⟩ := exists_int_direction W (fun t : i.2 => t.1) (shrink n (i.1 + 1 : ℕ)) isCompact_empty pos
    obtain ⟨y, lin⟩ := exists_small_coords lin
    obtain ⟨p, prime, h, k⟩ := ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually <|
      (exists_depth W (fun t : i.2 => t.1) lin pos).and (small (i.1 + 1 : ℕ) (by simp) y)).exists
    obtain ⟨M, h⟩ := h prime
    obtain ⟨K, _, _, ι, k⟩ := k prime M (i.1 + 1)
    obtain ⟨e, emb⟩ : ∃ e : K →+* Qbar, e.comp ι = embeddingInAlgebraicClosure₂ n :=
      let _ := ι.toAlgebra
      let e : K →ₐ[Fld n] AlgebraicClosure ℚ := IsAlgClosed.lift
      ⟨e, e.comp_algebraMap⟩
    obtain ⟨𝔭, ch, h⟩ := h e ι emb
    obtain ⟨S, b, x, inj, off, eq, near⟩ := k 𝔭 ch
    have site u : FarPoint.site ⟨shrink n (i.1 + 1 : ℕ), fun i => e (S.site fun j => if i = j then 1 else 0)⟩ u = e (S.site u) := by
      rw [S.site.pi_apply_eq_sum_univ u]; simp [FarPoint.site, Rat.smul_def]
    exact ⟨_, ⟨_, K, e, S, b, rfl, site, inj, off⟩, rfl, ⟨isStable_shrink _, small_mem_linearAt (y := e ∘ x) fun u => by rw [site, eq, ← emb]; simp⟩,
      fun t m => by linarith [h _ _ near (fun u => eq u ▸ site u) ⟨t, m⟩, low ⟨t, m⟩]⟩
  choose x S side lin low using this
  have fst : Tendsto (fun i : ℕ × Finset (FarTest L n) => i.1) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  refine ⟨C, Tendsto.frequently (l₁ := atTop) (f := x) ((tendsto_generic_iff W).2 ⟨?_, .of_forall lin,
    fun _ _ => .of_forall fun i t _ u _ e => ?_, fun t ε p => ?_⟩)
    (.of_forall fun i => ⟨S i⟩)⟩
  · exact (tendsto_shrink.comp (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp fst))).congr fun i => by rw [(S i).lattice_eq, side]; rfl
  · exact (S i).injective ((S i).e.injective (by rwa [← (S i).site_eq, ← (S i).site_eq]))
  filter_upwards [eventually_ge_atTop (0, {t}), ((tendsto_one_div_add_atTop_nhds_zero_nat.comp fst).const_mul 5).eventually_le_const (u := ε) (by simpa)] with i l le
  exact (low i t (l.2 (by simp))).trans (add_le_add le_rfl le)

end Height

theorem exists_small (n : ℕ) [HasField n] [NeZero n] : ∃ (H : FarHeight W n) (C : ℝ), (∀ k, H.excess k = C) ∧ ∀ k, Function.Injective (H.dir k).site := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  obtain ⟨C, f⟩ := Height.frequently_small W n
  obtain ⟨x, h⟩ := GenericPoint.exists_mem (S := {x | Nonempty (Height.SmallTerm n C x)})
    ((Set.countable_range fun p : ℕ × (Fin n → Qbar) => FarPoint.mk (shrink n p.1) p.2).mono (by
      rintro x ⟨S⟩; exact ⟨(S.side, x.α), by simp only [← S.lattice_eq]⟩)) f
  have S k := (h k).some
  have t : Tendsto (fun k => (S k).side) x.𝒰 atTop := tendsto_atTop.2 fun m =>
    ((tendsto_density.comp ((tendsto_lattice W).comp x.tendsto)).eventually_ge_atTop (m ^ n : ℝ)).mono fun k l => by
      simp only [Function.comp, (S k).lattice_eq, density_shrink (one_pos.trans_le (S k).dir.one_le)] at l
      exact (Nat.pow_le_pow_iff_left (NeZero.ne n)).1 (mod_cast l)
  refine ⟨⟨x, fun k => (S k).side, fun _ => C, fun k => (S k).K, fun k => (S k).e, fun k => (S k).dir, fun k => (S k).lattice_eq, fun k => (S k).site_eq,
    tendsto_natCast_atTop_atTop.comp t, fun j k => if l : j < (S k).side then (S k).b ⟨j, l⟩ else 0, fun j => ?_, fun {J m _} z _ => ?_⟩,
    C, fun _ => rfl, fun k => (S k).injective⟩
  · filter_upwards [t.eventually_gt_atTop j] with k l
    simp only [l, dite_true]
    exact ⟨(S k).offsets.mem _, ((S k).offsets.house_le _).trans (exp_le_exp.2 (by linarith [(S k).dir.one_le_const]))⟩
  filter_upwards [t.eventually_ge_atTop J] with k l u _ e
  have := (S k).offsets.indep (c := Function.extend (Fin.castLE l) (m ·) 0) (t := u) <| .trans (Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _
    (fun i n => by rw [Function.extend_apply' _ _ _ n]; simp) fun j => by rw [(Fin.castLE_injective l).extend_apply]; simp [j.2.trans_le l, Rat.smul_def, Fin.castLE]).symm e
  exact z (funext fun j => by simpa [(Fin.castLE_injective l).extend_apply] using congrFun this (j.castLE l))

end Grand
