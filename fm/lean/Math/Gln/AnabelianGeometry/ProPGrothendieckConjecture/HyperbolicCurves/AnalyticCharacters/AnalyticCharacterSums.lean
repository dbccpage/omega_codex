import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterGrowth.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
section
variable {p : ℕ} [Fact p.Prime]
theorem exists_continuous_addChar_one_eq {R : Type} [NormedField R] [IsUltrametricDist R] [CompleteSpace R] (f : ℤ_[p] →+* R) (hf : ∀ a, ‖f a‖ = ‖a‖) {d : R} (h : ‖d - 1‖ < 1) :
    ∃ κ : AddChar ℤ_[p] R, Continuous κ ∧ κ 1 = d := by
  let : Algebra ℤ_[p] R := f.toAlgebra
  have : IsBoundedSMul ℤ_[p] R := .of_norm_smul_le fun a y => by
    change ‖f a * y‖ ≤ _
    rw [norm_mul, hf]
  have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  exact ⟨_, PadicInt.continuous_addChar_of_value_at_one t, by simp⟩

theorem norm_coeff_le_of_fourier_sum_le {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} (q0 : 0 < q) {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω q) (c : (I → Fin q) → ℂ_[p]) {M : ℝ}
    (H : ∀ j : I → Fin q, ‖∑ b, (∏ i, (ω ^ (j i : ℕ)) ^ (b i : ℕ)) * c b‖ ≤ M) (a : I → Fin q) : ‖(q : ℂ_[p])‖ ^ Fintype.card I * ‖c a‖ ≤ M := by
  have w0 := hω.ne_zero q0.ne'
  have w1 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) q0.ne').1 (by rw [← norm_pow, hω.pow_eq_one, norm_one])
  have g : ∀ s t : Fin q, ∑ j : Fin q, (ω ^ (s : ℕ) / ω ^ (t : ℕ)) ^ (j : ℕ) = if s = t then (q : ℂ_[p]) else 0 := fun s t => by
    split_ifs with e
    · simp [e, div_self (pow_ne_zero _ w0)]
    · rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ (s : ℕ) / ω ^ (t : ℕ)) ^ j), geom_sum_eq, div_pow, pow_right_comm, pow_right_comm ω t, hω.pow_eq_one]
      · simp
      · exact fun k => e (Fin.ext (hω.pow_inj s.2 t.2 ((div_eq_one_iff_eq (pow_ne_zero _ w0)).1 k)))
  have e : ∑ j : I → Fin q, (∏ i, (ω ^ (j i : ℕ)) ^ (a i : ℕ))⁻¹ * ∑ b, (∏ i, (ω ^ (j i : ℕ)) ^ (b i : ℕ)) * c b = (q : ℂ_[p]) ^ Fintype.card I * c a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : I → Fin q, ∑ j : I → Fin q, (∏ i, (ω ^ (j i : ℕ)) ^ (a i : ℕ))⁻¹ * ((∏ i, (ω ^ (j i : ℕ)) ^ (b i : ℕ)) * c b) =
        (∏ i, if b i = a i then (q : ℂ_[p]) else 0) * c b := fun b => by
      simp only [← g]
      rw [Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [div_pow, pow_right_comm, pow_right_comm ω (b i), div_eq_inv_mul]
    simp only [this]
    rw [Finset.sum_eq_single a (fun b _ k => ?_) (by simp)]
    · simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 k
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  rw [← norm_pow, ← norm_mul, ← e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (H a)) fun j _ => ?_
  rw [norm_mul, norm_inv, norm_prod]
  simpa [w1] using H j

theorem norm_prime_pow_mul_mul_le_inv {n : ℕ} {z a : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (ha : ‖a‖ ≤ 1) : ‖(p : ℂ_[p]) ^ (n + 2) * z * a‖ ≤ (p : ℝ)⁻¹ := by
  have p0 := zero_lt_one.trans (rw_p1 (p := p))
  rw [norm_mul, norm_mul, norm_pow, padicComplex_norm_prime₆]
  calc _ ≤ (p : ℝ)⁻¹ ^ (n + 2) * p ^ n * 1 := by gcongr
    _ = (p : ℝ)⁻¹ * (p : ℝ)⁻¹ := by rw [pow_add, inv_pow]; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ rw_p1.le)

variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]}
theorem isExponentialOnLine_mono (hp : p ≠ 2) (hb : IsBoundedHom O l) {n m : ℕ} (h : n ≤ m) {z : ℂ_[p]} {ψ : CharacterSpace₂ p O} (o : IsExponentialOnLine l n z ψ) : IsExponentialOnLine l m z ψ := by
  induction h with
  | refl => exact o
  | step _ o =>
    refine ⟨o.1.trans (pow_le_pow_right₀ rw_p1.le (Nat.le_succ _)), fun u hu => ?_⟩
    rw [Nat.succ_add, pow_succ, pow_mul, o.2 u hu, rw_exp_pow ex_holds₂ hp (norm_prime_pow_mul_mul_le_inv o.1 (hb.2 u hu))]
    congr 1
    rw [pow_succ _ (_ + 2)]
    ring
variable (l) in
def isAnalyticCharacterSum (n : ℕ) (F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]) : Prop := ∃ (ι : Type) (_ : Fintype ι) (a : ι → O) (f : ι → ℂ_[p]⟦X⟧), (∀ k, MpB (p ^ n) (f k)) ∧
  ∀ z ψ, IsExponentialOnLine l n z ψ → F z ψ = ∑ k, ψ.1 (a k) * sv (f k) z
theorem isAnalyticCharacterSum_pow {n : ℕ} {F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n F) (k : ℕ) : isAnalyticCharacterSum l n (F ^ k) := by
  induction k with
  | zero => exact ⟨Unit, inferInstance, 1, 1, fun _ => overconvergent_one, fun z ψ _ => by simp [mp_one, ψ.2.1.2.2.1]⟩
  | succ k ih =>
    obtain ⟨ι, _, a, f, b, e⟩ := ih
    obtain ⟨ι', _, a', f', b', e'⟩ := H
    refine ⟨ι × ι', inferInstance, fun k => a k.1 * a' k.2, fun k => f k.1 * f' k.2, fun k => boundedBeyondRadius_mul (by positivity) (b _) (b' _), fun z ψ o => ?_⟩
    rw [pow_succ, Pi.mul_apply, Pi.mul_apply, e z ψ o, e' z ψ o, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [seriesValue_mul₂ o.1 (b _) (b' _), Subgroup.coe_mul, (ψ.2.1.2.2.2 _ (a i).2 _ (a' j).2).1]
    ring
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {r : ℕ} {x : Fin (r + 1) → Q} (ec' : CharactersCocyclesFromValues) (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p O x)
include ec' hp r1 fr
theorem exists_digits_apply_eq_prod_pow_mul_pow (m : ℕ) (u : O) : ∃ (b : Fin (r + 1) → Fin (p ^ m)) (v : O), ∀ ψ : CharacterSpace₂ p O, ψ.1 u = (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * ψ.1 v ^ p ^ m := by
  obtain ⟨e1, -, -, E, s2, s3⟩ := ec' p Q O r x hp r1 fr
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, -, w, e, -⟩ := fr; rw [e]; exact (w i).2
  have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ norm_zC₂
  have E1 := fun w => E 1 w ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
  let L := fun i => ec O x 1 (Pi.single i (1 : ℂ_[p]))
  have Lx : ∀ i j, L i (x j) = (Pi.single i (1 : ℂ_[p]) : _ → _) j := fun i j => congrFun (E1 _).2.1 j
  choose! ν hν using s3
  have k' : ∀ u ∈ O, ∀ i, zC p (ν u i) = L i u := fun u hu i => by
    rw [hν u hu (L i) (E1 _).1]; simp [Lx, Pi.single_apply]
  have ad : ∀ u ∈ O, ∀ v ∈ O, ∀ i, ν (u * v) i = ν u i + ν v i := fun u hu v hv i => iso.injective (by
    rw [map_add, k' _ hu, k' _ hv, k' _ (mul_mem hu hv)]; simpa using ((E1 _).1.2.2.2 u hu v hv).2)
  choose γ hγ using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (ν u i))
  obtain ⟨v, hv, ev⟩ := s2 γ
  have nv : ∀ i, ν v i = γ i := fun i => iso.injective (by rw [k' v hv, ev (L i) (E1 _).1]; simp [Lx, Pi.single_apply])
  refine ⟨fun i => ⟨_, PadicInt.appr_lt (ν u i) m⟩, ⟨v, hv⟩, fun ψ => ?_⟩
  choose κ kc k1 using fun i => exists_continuous_addChar_one_eq (zC p) norm_zC₂ ((e1 _).2 ⟨ψ, rfl⟩ i)
  have := ((E ψ.1 0 ψ.2.1).2.2.2 (fun u => ∏ i, κ i (ν u i)) 0 ⟨continuousOn_finsetProd _ fun i _ => (kc i).comp_continuousOn
    (iso.isEmbedding.isInducing.continuousOn_iff.2 ((E1 _).1.2.1.congr fun u hu => k' u hu i)), continuousOn_const, Finset.prod_eq_one fun i _ => ?_,
    fun u hu v hv => ⟨by simp only [ad u hu v hv, AddChar.map_add_eq_mul, Finset.prod_mul_distrib], by simp⟩⟩ (funext fun j => ?_) rfl).1
  · rw [← this u.2, ← this hv, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : ν u i = (ν u i).appr m • 1 + p ^ m • γ i := by
      simp only [nsmul_eq_mul]; push_cast; linear_combination hγ i
    rw [nv]
    conv_lhs => rw [e]
    rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, k1]
    rfl
  · have := ad 1 O.one_mem 1 O.one_mem i
    rw [mul_one, left_eq_add] at this
    rw [this, AddChar.map_zero_eq_one]
  · have e : ∀ i, κ i (ν (x j) i) = if i = j then ψ.1 (x i) else 1 := fun i => by
      have := (k' _ (xO j) i).trans (Lx i j)
      split_ifs with c
      · subst c
        rw [Pi.single_eq_same, ← map_one (zC p)] at this
        rw [iso.injective this, k1]; rfl
      · rw [Pi.single_eq_of_ne' c, ← map_zero (zC p)] at this
        rw [iso.injective this, AddChar.map_zero_eq_one]
    simp [e]
variable (hb : IsBoundedHom O l) {n : ℕ}
include hb
theorem exists_isExponentialOnLine_comp_eq {z : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (d : Fin (r + 1) → ℂ_[p]) (hd : ∀ i, d i ^ p ^ (n + 2) = exp (p ^ (n + 2) * z * l (x i))) :
    ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d ∧ IsExponentialOnLine l n z ψ := by
  obtain ⟨e1, -, -, E, -⟩ := ec' p Q O r x hp r1 fr
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, -, w, e, -⟩ := fr; rw [e]; exact (w i).2
  have b := fun u hu => norm_prime_pow_mul_mul_le_inv hz (hb.2 u hu)
  have w := (ex_holds₂ p ℂ_[p] hp norm_one.le).1
  obtain ⟨ψ, e⟩ := (e1 d).1 fun i => rw_root (n + 2) (by
    rw [hd, exp_norm ex_holds₂ hp norm_one.le (b _ (xO i))]; exact (b _ (xO i)).trans_lt (inv_lt_one_of_one_lt₀ rw_p1))
  have c : ContinuousOn (exp : ℂ_[p] → ℂ_[p]) {y | ‖y‖ ≤ (p : ℝ)⁻¹} :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => by simp [dist_eq_norm, (w s t hs ht).2.1]).continuousOn
  refine ⟨ψ, e, hz, ((E (fun u => exp (p ^ (n + 2) * z * l u)) 0 ⟨c.comp (continuousOn_const.mul hb.1.2.1) b, continuousOn_const, by simp [twistedCocycle_apply_one₂ hb.1],
    fun u hu v hv => ⟨?_, by simp⟩⟩).2.2.2 (fun u => ψ.1 u ^ p ^ (n + 2)) 0 ⟨ψ.2.1.1.pow _, continuousOn_const, by simp [ψ.2.1.2.2.1],
    fun u hu v hv => ⟨by simp only [(ψ.2.1.2.2.2 u hu v hv).1, mul_pow], by simp⟩⟩ (funext fun i => ?_) rfl).1⟩
  · dsimp only
    rw [(hb.1.2.2.2 u hu v hv).2, Pi.one_apply, one_mul, mul_add, (w _ _ (b u hu) (b v hv)).2.2 (Commute.all _ _)]
  · exact (congrArg (· ^ _) (congrFun e i)).trans (hd i)
theorem isAnalyticCharacterSum_normal_form {F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n F) : ∃ g : (Fin (r + 1) → Fin (p ^ (n + 2))) → ℂ_[p]⟦X⟧, (∀ b, MpB (p ^ n) (g b)) ∧
    ∀ z ψ, IsExponentialOnLine l n z ψ → F z ψ = ∑ b, (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * sv (g b) z := by
  classical
  obtain ⟨ι, _, a, f, bd, e⟩ := H
  choose b v hv using fun k => exists_digits_apply_eq_prod_pow_mul_pow ec' hp r1 fr (n + 2) (a k)
  have p1 := rw_p1 (p := p)
  have m : ∀ k, MpB (p ^ n) (ex ((p : ℂ_[p]) ^ (n + 2) * l (v k))) := fun k => boundedBeyondRadius_expSeries (R := p ^ (n + 1)) (by positivity) (pow_lt_pow_right₀ p1 n.lt_succ_self) (by
    rw [norm_mul, norm_pow, padicComplex_norm_prime₆]
    calc _ = ‖l (v k)‖ := by rw [inv_pow]; field_simp; ring
      _ ≤ 1 := hb.2 _ (v k).2)
  have m' := fun k => boundedBeyondRadius_mul (by positivity) (m k) (bd k)
  refine ⟨fun c => ∑ k with b k = c, ex ((p : ℂ_[p]) ^ (n + 2) * l (v k)) * f k, fun c => boundedBeyondRadius_sum (by positivity) _ fun k _ => m' k, fun z ψ o => ?_⟩
  rw [e z ψ o, ← Finset.sum_fiberwise Finset.univ b]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [seriesValue_sum o.1 _ fun k _ => m' k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [seriesValue_mul₂ o.1 (m k) (bd k), mp_ex, hv, o.2 _ (v k).2, (Finset.mem_filter.1 hk).2, mul_assoc, mul_left_comm z, mul_assoc _ z]
theorem norm_coeff_le_of_character_sum_le {z : ℂ_[p]} (hz : ‖z‖ ≤ p ^ n) (c : (Fin (r + 1) → Fin (p ^ (n + 2))) → ℂ_[p]) {M : ℝ}
    (H : ∀ ψ : CharacterSpace₂ p O, IsExponentialOnLine l n z ψ → ‖∑ b, (∏ i, ψ.1 (x i) ^ (b i : ℕ)) * c b‖ ≤ M) (a) : ‖c a‖ ≤ ((p : ℝ) ^ (n + 2)) ^ (r + 1) * M := by
  have q0 : 0 < p ^ (n + 2) := pow_pos (Fact.out : p.Prime).pos _
  have p1 := rw_p1 (p := p)
  have : NeZero ((p ^ (n + 2) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 q0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (n + 2))
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (exp (p ^ (n + 2) * z * l (x i))) q0
  obtain ⟨ψ, e, -⟩ := exists_isExponentialOnLine_comp_eq ec' hp r1 fr hb hz d hd
  have d1 : ∀ i, ‖d i‖ = 1 := fun i => by
    have := ((ec' p Q O r x hp r1 fr).1 d).2 ⟨ψ, e⟩ i
    rw [← sub_add_cancel (d i) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using this.ne), norm_one, max_eq_right this.le]
  have := norm_coeff_le_of_fourier_sum_le (M := M) q0 hω (fun b => (∏ i, d i ^ (b i : ℕ)) * c b) (fun j => by
    obtain ⟨χ, e, o⟩ := exists_isExponentialOnLine_comp_eq ec' hp r1 fr hb hz (fun i => ω ^ (j i : ℕ) * d i) fun i => by
      rw [mul_pow, pow_right_comm, hω.pow_eq_one, one_pow, one_mul, hd]
    have e' : ∀ i, χ.1 (x i) = ω ^ (j i : ℕ) * d i := congrFun e
    simpa only [e', mul_pow, Finset.prod_mul_distrib, mul_assoc] using H χ o) a
  simp only [norm_mul, norm_prod, norm_pow, d1, one_pow, Finset.prod_const_one, one_mul, Nat.cast_pow, padicComplex_norm_prime₆, Fintype.card_fin, inv_pow] at this
  rwa [inv_mul_le_iff₀ (by positivity)] at this
theorem norm_le_div_pow_of_norm_mul_le {F : ℂ_[p] → CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n F) {M : ℝ} (B : ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z * F z ψ‖ ≤ M) {z ψ} (o : IsExponentialOnLine l n z ψ) : ‖F z ψ‖ ≤ M / p ^ n := by
  have p1 := rw_p1 (p := p)
  have M0 := (norm_nonneg _).trans (B z ψ o)
  have nr : ‖((p : ℂ_[p]) ^ n)⁻¹‖ = p ^ n := by rw [norm_inv, norm_pow, padicComplex_norm_prime₆, inv_pow, inv_inv]
  have d1 : ∀ i, ‖ψ.1 (x i)‖ ≤ 1 := fun i => by
    have := IsUltrametricDist.norm_add_le_max (ψ.1 (x i) - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le (((ec' p Q O r x hp r1 fr).1 _).2 ⟨ψ, rfl⟩ i).le le_rfl)
  have K : ∀ k : ℕ, ‖F z ψ‖ ^ k ≤ ((p : ℝ) ^ (n + 2)) ^ (r + 1) * (M / p ^ n) ^ k := fun k => by
    obtain ⟨g, bd, e⟩ := isAnalyticCharacterSum_normal_form ec' hp r1 fr hb (isAnalyticCharacterSum_pow H k)
    have mx := boundedBeyondRadius_pow (p := p) (ρ := p ^ n) (by positivity) (overconvergent_X (by positivity)) k
    rw [← norm_pow, show F z ψ ^ k = _ from e z ψ o]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => ?_
    obtain ⟨R, hR, N, h⟩ := boundedBeyondRadius_mul (by positivity) mx (bd b)
    have := mp_max h (nr.trans_lt hR) fun y hy => norm_coeff_le_of_character_sum_le ec' hp r1 fr hb (hy.trans nr.le) (fun b => sv (X ^ k * g b) y) (M := M ^ k) (fun χ w => by
      have := pow_le_pow_left₀ (norm_nonneg _) (B y χ w) k
      rw [← norm_pow, mul_pow, show F y χ ^ k = _ from e y χ w, Finset.mul_sum] at this
      simpa only [seriesValue_mul₂ w.1 mx (bd _), mp_X_pow, mul_left_comm (y ^ k)] using this) b
    rw [nr] at this
    have := mp_le (series_bounded_of_X_pow_mul (by positivity) k this) o.1
    rw [norm_mul, div_pow, ← mul_div_assoc]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans this
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (d1 i)
  have := series_bounded_of_pow (f := PowerSeries.C (F z ψ)) (L := ((p : ℝ) ^ (n + 2)) ^ (r + 1)) (M := M / p ^ n) one_pos (by positivity) (fun k j => by
    rw [← map_pow, coeff_C]
    split_ifs
    · simpa using K k
    · simp only [norm_zero, zero_mul]; positivity) 0
  simpa using this
theorem norm_le_norm_mul_div_pow_of_vanishing {φ : CharacterSpace₂ p O → ℂ_[p]} (H : isAnalyticCharacterSum l n fun _ => φ) {M : ℝ} (B : ∀ z ψ, IsExponentialOnLine l n z ψ → ‖φ ψ‖ ≤ M) (h0 : ∀ ζ, Tr ζ → φ ζ = 0) {z ψ} (o : IsExponentialOnLine l n z ψ) :
    ‖φ ψ‖ ≤ ‖z‖ * (M / p ^ n) := by
  have p1 := rw_p1 (p := p)
  obtain ⟨g, bd, e⟩ := isAnalyticCharacterSum_normal_form ec' hp r1 fr hb H
  have g0 : ∀ b, constantCoeff (g b) = 0 := fun b => by
    have := norm_coeff_le_of_character_sum_le ec' hp r1 fr hb (z := 0) (by simp) (fun b => sv (g b) 0) (M := 0) (fun ζ w => by
      rw [← e 0 ζ w, h0 ζ ⟨n + 2, fun u hu => by simpa using w.2 u hu⟩, norm_zero]) b
    simpa [mp_at_zero] using this
  choose h hh using fun b => X_dvd_iff.2 (g0 b)
  have bh : ∀ b, MpB (p ^ n) (h b) := fun b => by
    obtain ⟨R, hR, N, t⟩ := bd b
    rw [hh, ← pow_one X] at t
    exact ⟨R, hR, _, series_bounded_of_X_pow_mul (lt_trans (by positivity) hR) 1 t⟩
  have A : ∀ b : Fin (r + 1) → Fin (p ^ (n + 2)), ∃ a : O, (fun ψ : CharacterSpace₂ p O => ψ.1 a) = ∏ i, (fun ψ : CharacterSpace₂ p O => ψ.1 (x i)) ^ (b i : ℕ) := fun b => by
    let t : O →* (CharacterSpace₂ p O → ℂ_[p]) := ⟨⟨fun a ψ => ψ.1 a, funext fun ψ => ψ.2.1.2.2.1⟩, fun a c => funext fun ψ => (ψ.2.1.2.2.2 _ a.2 _ c.2).1⟩
    obtain ⟨-, -, w, k, -⟩ := fr
    exact prod_mem (S := MonoidHom.mrange t) fun i _ => pow_mem (MonoidHom.mem_mrange.2 ⟨w i, by rw [k]; rfl⟩) _
  choose a ha using A
  have E : ∀ z ψ, IsExponentialOnLine l n z ψ → φ ψ = z * ∑ b, ψ.1 (a b) * sv (h b) z := fun z ψ w => by
    rw [e z ψ w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hh, seriesValue_mul₂ w.1 (overconvergent_X (by positivity)) (bh b), mp_X, show ψ.1 (a b) = _ from congrFun (ha b) ψ, Finset.prod_apply, mul_left_comm]
    rfl
  rw [E z ψ o, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_div_pow_of_norm_mul_le ec' hp r1 fr hb ⟨_, _, a, h, bh, fun _ _ _ => rfl⟩ (fun z ψ w => E z ψ w ▸ B z ψ w) o) (norm_nonneg _)
end
theorem vn_of_ec (ec : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues) : ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing := by
  rintro p _ Q _ _ _ _ _ _ O r x hp r1 fr l θ φ hb hθ ⟨c, W⟩ h0 n z ψ o
  have t := (tendsto_rpow_div_rpow_zero (Fact.out : p.Prime).one_lt c hθ).const_mul ‖z‖
  simp only [mul_one, mul_zero] at t
  refine norm_le_zero_iff.1 (ge_of_tendsto t ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨s, a, f, R, M, hR, bd, w⟩ := W m
  exact norm_le_norm_mul_div_pow_of_vanishing ec hp r1 fr hb ⟨_, _, a, f, fun k => overconvergent_of_bound (bd k) hR, fun z ψ o => (w z ψ o).1⟩ (fun z ψ o => (w z ψ o).2) h0 (isExponentialOnLine_mono hp hb hm o)
theorem smallGrowthVanishing_of_ringLawsAndGerms (ec : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues) (wa : ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms) : ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing := (fun _ => vn_of_ec ec) wa
end ProPGrothendieck.HyperbolicCurves
