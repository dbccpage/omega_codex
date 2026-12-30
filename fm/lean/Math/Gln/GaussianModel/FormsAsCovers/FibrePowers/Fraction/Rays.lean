import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Basic
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Basic
import Gln.GaussianModel.AllRanks.CountingFunctions.RuzsaInequalityFieldExtensions

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Finset Real

section
variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω}

theorem isMeter_emb [Complete F] [Complete Ω] (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (r₀ : k₀.Rich) (r : k.Rich) {S : Sys Ω} (s : S.Over k ⊤) :
    IsMeter k₀ fun N => (sysMap σ N * S).hull k := by
  have h := RawMeter.single r s one_pos
  simp only [mul_one, div_one] at h
  have ex (N A : F.Sub Unit) : exc (σ N) (σ A) = exc N A := σ.toEmb.excess_hom_eq ..
  have e {N Λ} (n : k₀ N) (l : 0 ≤ Λ) (A) : exc N A * (sysMap σ (sys N A) * S).hull k Λ = (sys (σ N) (σ A) * S).raw k Λ / S.rank := by
    rw [← Sys.excess_mul_hull_mul (c n) s l, sysMap_sys, ex]
  refine RawMeter.isMeter ⟨fun A l n => ?_, fun A B l n o => ?_, fun A l n o => ?_, fun {a b N A B M U U'} a0 b0 n o u u' d on oa ob => ?_⟩ r₀
  · simpa only [e n l, ex] using h.mem (σ A) l (c n)
  · rw [e n l, e o l, ← ex, ← ex]; simpa using h.le (σ A) (σ B) l (c n) (c o)
  · rw [e n l, e o l, e (k₀.sup n o) l, e (k₀.inf n o) l]; simpa using h.submodular (σ A) l (c n) (c o)
  · rw [e k₀.top b0, e n a0.le, e (k₀.inf o n) a0.le, ← ex, ← ex, ← ex]
    simpa using h.petridis a0 b0 (c n) (c o) u u' d (σ.on on) (σ.on oa) (σ.on ob)

def Flow.ofScaling (φ : Scaling k) : Flow k := ⟨φ.emb, φ.emb_one, φ.emb_mul, fun _ m => (φ.emb_const _ m).symm ▸ m⟩

variable {φ : Scaling k} {O X : Sys Ω} {E t : ℝ}

variable (φ O) in
def words : Submonoid (Sys Ω) := .closure (Set.range fun t : Set.Ioi (0 : ℝ) => φ.flow t O)

theorem self_mem_words : O ∈ words φ O := Submonoid.subset_closure ⟨⟨1, by simp⟩, by simp⟩

theorem flow_mem_words (p : 0 < t) (m : X ∈ words φ O) : φ.flow t X ∈ words φ O :=
  (Submonoid.closure_le (S := (words φ O).comap (φ.flow t))).2
    (Set.range_subset_iff.2 fun (s : Set.Ioi (0 : ℝ)) => Submonoid.subset_closure ⟨⟨t * s, mul_pos p s.2⟩, (φ.flow_flow p s.2 O).symm⟩) m

theorem tower_mem_words {q} (p : 0 < q) : ∀ i, Ray.tower φ q O i ∈ words φ O
  | 0 => one_mem _
  | i + 1 => mul_mem self_mem_words (pow_mem (flow_mem_words (by positivity) (tower_mem_words p i)) _)

theorem grows_of_mem (g : φ.Grows E O) (m : X ∈ words φ O) : φ.Grows E X := by
  rw [words, ← FreeMonoid.mrange_lift] at m
  obtain ⟨w, rfl⟩ := m
  obtain ⟨b, g⟩ := g
  obtain ⟨B, B1, len, mem⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_ge_atTop (w.toList.length : ℝ)).and <|
    eventually_all.2 fun a : Fin w.toList.length => (eventually_ge_atTop w.toList[a.1].1).and (eventually_ge_atTop w.toList[a.1].1⁻¹)).exists
  refine ⟨E * log B + b, fun s t D D1 card icc => ?_⟩
  have pos i (m : i ∈ s) : 0 < t i := (icc i m).1.trans_lt' (by positivity)
  have := g (s ×ˢ univ) (fun x : _ × Fin w.toList.length => t x.1 * w.toList[x.2.1].1) (D * B) (by nlinarith) (by simp; gcongr) fun x m =>
    have m := (mem_product.1 m).1
    have z : 0 < w.toList[x.2.1].1 := w.toList[x.2.1].2
    ⟨mul_inv D B ▸ mul_le_mul (icc _ m).1 (inv_le_of_inv_le₀ z (mem _).2) (by positivity) (pos _ m).le, mul_le_mul (icc _ m).2 (mem _).1 z.le (by positivity)⟩
  rw [log_mul (by positivity) (by positivity), mul_add, add_assoc, prod_product] at this
  refine le_trans (le_of_eq (congrArg _ (prod_congr rfl fun i m => ?_))) this
  rw [FreeMonoid.lift_apply, ← Fin.prod_univ_fun_getElem, map_prod]
  exact prod_congr rfl fun a _ => φ.flow_flow (pos i m) w.toList[a.1].2 O

end

variable {J : Type} [Fintype J] {𝓕 : J → Factor} {δ η Λ μ : ℝ}

namespace Compositum
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {φ : Flow k} (𝓚 : Compositum 𝓕 φ) {N O : ∀ j, Sys (𝓕 j).F} {K : J → ℝ} {M : Sys Ω} [Complete Ω] (r : k.Rich)
include r

theorem hull_prod_le (n : ∀ j, (N j).Over (𝓕 j).k ⊤) (o : ∀ j, (O j).Over (𝓕 j).k ⊤) (pos : ∀ j, 0 < K j)
    (h : ∀ j m, IsMeter (𝓕 j).k m → ∀ Λ > 0, m (N j) (K j * Λ) / (K j * Λ) ≤ m (O j) Λ / Λ + η) (m : M.Over k ⊤) (l : 0 < Λ) :
    (𝓚.prod N * M).hull k ((∏ j, K j) * Λ) / ((∏ j, K j) * Λ) ≤ (𝓚.prod O * M).hull k Λ / Λ + Fintype.card J * η := by
  simp only [prod_apply, ← card_univ]
  induction (univ : Finset J) using Finset.cons_induction generalizing M with
  | empty => simp
  | cons j s _ ih =>
    have a := h j _ (isMeter_emb (𝓚.const j) (𝓕 j).stable.rich r ((Sys.Over.prod (s := s) fun j _ => over_emb (𝓚.const j) (n j)).mul m)) _
      (mul_pos (prod_pos (s := s) fun j _ => pos j) l)
    have b := ih ((over_emb (𝓚.const j) (o j)).mul m)
    simp only [mul_left_comm _ (sysMap _ (O j))] at b
    simp only [prod_cons, card_cons, mul_assoc, Nat.cast_succ]
    linarith

theorem hull_prod_le_inv (n : ∀ j, (N j).Over (𝓕 j).k ⊤) (pos : ∀ j, 0 < K j) (h : ∀ j, (N j).hull (𝓕 j).k (K j) / K j ≤ η) (l : 0 < Λ) :
    (𝓚.prod N).hull k ((∏ j, K j) * Λ) / ((∏ j, K j) * Λ) ≤ Λ⁻¹ + Fintype.card J * η := by
  have := 𝓚.hull_prod_le (O := 1) (η := η) r n (fun _ => .one) pos (fun j m meter Λ l => by
    have := meter.ruzsa .one (n j) one_pos (pos j) l
    rw [Sys.Over.hull_of_le_one (F := ⊤) .one zero_le_one le_rfl, one_mul, mul_one, mul_comm Λ] at this
    simp only [Pi.one_apply]; linarith [h j]) .one l
  rw [mul_one, mul_one, map_one] at this
  grw [this, ← one_div]; gcongr
  simpa [Sys.one_def, Sys.hull_sys] using rawHull_le (k := k) (N := (⊤ : Ω.Sub Unit)) (A := ⊥) l.le k.bot

theorem le_hull_ray {V : ℕ → ∀ j, Sys (𝓕 j).F} {L e : ℕ} (ov : ∀ l j, (V l j).Over (𝓕 j).k ⊤) (one : ∀ l ≥ L, V l = 1) (z : 0 ≤ μ)
    (lo : ∀ l, (1 - δ / 2 ^ l) * (μ / 2 ^ (e * l)) ≤ (𝓚.prod (V l)).hull k (μ / 2 ^ (e * l))) :
    (1 - δ) * μ ≤ (𝓚.prod (∏ l ∈ range L, V l ^ 2 ^ l)).hull k μ := by
  have e : ∏ l ∈ range L, V l ^ 2 ^ l = ∏ l ∈ range (L + 1), V l ^ 2 ^ l := by simp [prod_range_succ, one L le_rfl]
  rw [e, prod_range_succ', map_mul, pow_zero, pow_one, map_prod]
  exact le_trans (by simpa using lo 0) (hull_le_mul_left r (𝓚.over_prod (ov 0)) (.prod fun l _ => 𝓚.over_prod fun j => (ov _ j).pow _) z)

end Compositum

open RayClassTheory Ray in
variable (𝓕) in
theorem exists_ray (E : J → ℝ) (δ0 : 0 < δ) : ∃ (e : ℕ) (C M : ℝ), 0 < C ∧ 0 ≤ M ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {φ : Flow k} (𝓚 : Compositum 𝓕 φ), k.Rich →
      ∀ (O : ∀ j, Sys (𝓕 j).F) s, (∀ j, (𝓕 j).H.Size (O j) s) → (∀ j, (𝓕 j).φ.Grows (E j) (O j)) →
        ∃ μ ≥ (1 : ℝ), ∃ (L : ℕ) (V : ℕ → ∀ j, Sys (𝓕 j).F), (∀ l j, (V l j).Over (𝓕 j).k ⊤) ∧ (∀ l ≥ L, V l = 1) ∧
          (∀ l, (1 - δ / 2 ^ l) * (μ / 2 ^ (e * l)) ≤ (𝓚.prod (V l)).hull k (μ / 2 ^ (e * l))) ∧
          (∀ j, (𝓕 j).H.Size ((∏ l ∈ range L, V l ^ 2 ^ l) j) (M * s) ∧ (∏ l ∈ range L, V l ^ 2 ^ l) j ∈ words (𝓕 j).φ (O j)) ∧
          (𝓚.prod (O * ∏ l ∈ range L, V l ^ 2 ^ l)).hull k (C * μ) / (C * μ) ≤ δ / 2 := by
  obtain ⟨η, η0, ηδ, η1⟩ : ∃ η > 0, η ≤ δ / 4 ∧ η ≤ 1 / 2 := ⟨min (δ / 4) (1 / 2), by positivity, by simp⟩
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one η0 (sub_lt_self 1 η0)
  obtain ⟨q, eq⟩ : ∃ q, q = 2 * m + 8 := ⟨_, rfl⟩
  have q0 : 0 < q := by omega
  obtain ⟨θ, θ0, θη⟩ := exists_pos_mul_lt η0 (Fintype.card J)
  choose e' big using fun j => exists_nat_ge (E j * log (2 * q) / (θ * log 2))
  obtain ⟨e, sum⟩ : ∃ e, ∑ j, e' j = e := ⟨_, rfl⟩
  refine ⟨e + 1, 2 ^ (e + 2) / η, m * 4, by positivity, by positivity, fun {Ω _ _ k φ} 𝓚 r O s size g => ?_⟩
  have o j := (size j).over
  let T (i : ℕ) (j) := tower (𝓕 j).φ q (O j) i
  have ot' i j : (T i j).Over (𝓕 j).k ⊤ := over_tower (o j) i
  have ot i := 𝓚.over_prod (ot' i)
  obtain ⟨c, few⟩ : ∃ c, ∀ i, (𝓚.prod (T i)).hull k (2 ^ (e * i + c)) / 2 ^ (e * i + c) < 2 * η := by
    choose b g using fun j => ent_tower (g j) (o j) q0
    choose c large using fun j => exists_nat_gt ((b j + 2) / (θ * log 2))
    obtain ⟨c₀, lt⟩ := exists_pow_lt_of_lt_one η0 (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨∑ j, c j + c₀, fun i => ?_⟩
    have := 𝓚.hull_prod_le_inv (K := fun j => 2 ^ (e' j * i + c j)) (η := θ) (Λ := 2 ^ c₀) r (ot' i) (fun _ => by positivity) (fun j => by
      by_contra! h
      have a := hull_div_mul_log_le (Λ := 2 ^ (e' j * i + c j)) (ot' i j) (by positivity)
      rw [log_pow] at a; grw [← h.le] at a; push_cast at a
      exact ((div_lt_iff₀ (by positivity)).1 (large j)).not_ge (by linear_combination a + g j i + (i : ℝ) * (div_le_iff₀ (by positivity)).1 (big j))) (by positivity)
    rw [prod_pow_eq_pow_sum, ← pow_add, sum_add_distrib, ← sum_mul, sum, add_assoc, ← inv_pow] at this
    linarith
  obtain ⟨n, hi, lo, le⟩ : ∃ n : ℕ → ℕ, (∀ j, (𝓚.prod (T j)).hull k (2 ^ n j) / 2 ^ n j < 2 * η) ∧
      (∀ j, ∀ i < n j, 2 * η ≤ (𝓚.prod (T j)).hull k (2 ^ i) / 2 ^ i) ∧ ∀ j, n j ≤ e * j + c :=
    have ex (j) : ∃ n : ℕ, (𝓚.prod (T j)).hull k (2 ^ n) / 2 ^ n < 2 * η := ⟨_, few j⟩
    ⟨fun j => Nat.find (ex j), fun j => Nat.find_spec (ex j), fun j _ l => not_lt.1 (Nat.find_min (ex j) l), fun j => Nat.find_min' _ (few j)⟩
  obtain ⟨a, min⟩ := exists_minimum le
  let V (l : ℕ) (j) := (𝓕 j).φ.flow ((2 * q : ℝ)⁻¹ ^ l) ((T (a + 1 - l) ^ (m * 2 ^ l)) j)
  have ov (l j) : (V l j).Over (𝓕 j).k ⊤ := (𝓕 j).φ.over_flow _ ((ot' _ j).pow _)
  have prod j : (∏ l ∈ range (a + 1), V l ^ 2 ^ l) j = whole (𝓕 j).φ q (O j) (a + 1) ^ m := by
    rw [whole, ← prod_pow, Finset.prod_apply]
    exact prod_congr rfl fun l _ => by simp only [V, Pi.pow_apply, map_pow, ← pow_mul]; rw [mul_assoc, ← mul_pow, mul_comm m]; rfl
  have sz j : (𝓕 j).H.Size ((∏ l ∈ range (a + 1), V l ^ 2 ^ l) j) (m * 4 * s) := by
    rw [prod, mul_assoc]; exact (size_whole (𝓕 j).stable.scales (size j) (by omega) _).2.pow m
  refine ⟨max 1 (2 ^ n (a + 2) / (2 ^ (e + 2) / η)), le_max_left .., a + 1, V, ov, fun l h => funext fun j => by simp [V, T, Nat.sub_eq_zero_of_le h, tower],
    fun l => ?_, fun j => ⟨sz j, prod j ▸ pow_mem (prod_mem fun l _ => pow_mem (flow_mem_words (by positivity) (tower_mem_words q0 _)) _) _⟩, ?_⟩
  · obtain h | h := max_choice 1 (2 ^ n (a + 2) / (2 ^ (e + 2) / η)) <;> rw [h]
    · rw [(𝓚.over_prod (ov l)).hull_of_le_one (by positivity) (div_le_self zero_le_one (one_le_pow₀ one_le_two))]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
    obtain ⟨i, ei⟩ : ∃ i, n (a + 1 - l) = i + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
      have := hi (a + 1 - l)
      rw [z, pow_zero, (ot _).hull_of_le_one zero_le_one le_rfl] at this; linarith
    simp only [V]
    rw [← 𝓚.flow_prod (by positivity), φ.hull_flow (by positivity), map_pow]
    refine le_trans ?_ (le_hull_pow r (ot _) (by positivity) η0 ((lo _ i (by omega)).trans (hull_div_anti (by positivity) ?_)) _)
    · have : 0 ≤ 1 - η := by linarith
      gcongr (1 - ?_) * _
      calc _ ≤ η ^ 2 ^ l := by rw [pow_mul]; gcongr
        _ ≤ η * η ^ l := pow_succ' η l ▸ pow_le_pow_of_le_one η0.le (by linarith) Nat.lt_two_pow_self
        _ ≤ δ * (1 / 2) ^ l := by gcongr; linarith
        _ = _ := by rw [one_div_pow, mul_one_div]
    · have : (2 : ℝ) ^ n (a + 2) ≤ 2 ^ (i + 1 + (e + 1) * (l + 1)) := pow_le_pow_right₀ one_le_two (ei ▸ min l)
      grw [this]; exact le_of_eq (by field_simp; ring)
  choose Q oq eQ using fun j => whole_dvd (φ := (𝓕 j).φ) (q := q) (o j) (by omega) (a + 1)
  have ow := 𝓚.over_prod (N := O * ∏ l ∈ range (a + 1), V l ^ 2 ^ l) fun j => (o j).mul (sz j).over
  have z : (0 : ℝ) < 2 ^ n (a + 2) := by positivity
  have inv : (0 : ℝ) < (2 * q : ℝ)⁻¹ := by positivity
  refine (hull_div_anti z ((div_le_iff₀' (by positivity)).1 (le_max_right ..))).trans (le_trans ?_ ((hi (a + 2)).le.trans (by linarith)))
  gcongr ?_ / _
  calc _ ≤ _ := Sys.hull_le_mul r ow.source
        (𝓚.over_prod fun j => (((𝓕 j).φ.over_flow (2 * q)⁻¹ (ot' a j)).pow q).mul (((oq j).pow m).mul ((ot' (a + 1) j).pow 7))) z.le
    _ = (φ.flow (2 * q)⁻¹ (𝓚.prod (T (a + 1))) ^ q).hull k (2 ^ n (a + 2)) := by
      rw [← map_pow, φ.hull_flow inv, ← map_pow, ← map_mul]
      congr 2; ext j
      simp only [Pi.mul_apply, prod, Pi.pow_apply, T]
      rw [mul_mul_mul_comm, ← tower, ← mul_assoc (_ ^ m), ← mul_pow, eQ, ← pow_mul, ← pow_add, ← pow_succ']; congr 1; omega
    _ ≤ _ := hull_le_mul_left r ((φ.over_flow inv (ot _)).pow q) (𝓚.over_prod o) z.le
    _ = _ := by rw [𝓚.flow_prod inv, ← map_pow, ← map_mul]; rfl

theorem Factor.exists_growing (𝓕 : Factor) : ∃ E, ∀ η > 0, ∀ s > 0, ∀ s₀, ∃ T > 0, ∃ K > 0, ∀ N : Sys 𝓕.F, N.Over 𝓕.k ⊤ → 𝓕.H.tilt N T ≤ s₀ →
    ∃ X, 𝓕.H.Size X s ∧ 𝓕.φ.Grows E X ∧ ∀ m, IsMeter 𝓕.k m → ∀ Λ > 0, m N (K * Λ) / (K * Λ) ≤ m X Λ / Λ + η := by
  refine 𝓕.grows.imp fun E g η η0 s s0 s₀ => ?_
  have r := 𝓕.stable.rich
  have sc := 𝓕.stable.scales
  let 𝓚 : Compositum (fun _ : Unit => 𝓕) (.ofScaling 𝓕.φ) := ⟨fun _ => .id _, fun _ _ _ _ h => h, fun _ _ _ _ _ _ => rfl⟩
  have self N : 𝓚.prod N = N () := by simp [Compositum.prod_apply, 𝓚]
  obtain ⟨D, K, K0, absorbs⟩ := 𝓕.upLow.absorbs r
  obtain ⟨e, C, M, C0, -, ray⟩ := exists_ray (fun _ : Unit => 𝓕) (fun _ => E) (half_pos η0)
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt s0 (M * D)
  obtain ⟨T, T1, big⟩ := exists_ge_ge 1 (K (η / 4) * (t⁻¹ * s₀))
  have := K0 (η / 4)
  refine ⟨T / t⁻¹, by positivity, K (η / 4) * T ^ 𝓕.d * C, by positivity, fun N n tl => ?_⟩
  obtain ⟨O, tame, o, h⟩ := absorbs _ T (𝓕.φ.over_flow t⁻¹ n) T1
  obtain ⟨μ, μ1, L, V, ov, one, lo, size, hi⟩ := ray 𝓚 r (fun _ => O) D (fun _ => o) fun _ => g O tame o.over
  replace lo := 𝓚.le_hull_ray r ov one (by positivity) lo
  obtain ⟨size, mem⟩ := size ()
  simp only [self, Pi.mul_apply] at lo hi
  generalize (∏ l ∈ range L, V l ^ 2 ^ l) () = R at *
  refine ⟨_, (size.flow sc t0).mono (by linarith), grows_of_mem (g O tame o.over) (flow_mem_words t0 mem), fun m meter Λ l => ?_⟩
  have a := meter.ruzsa (u := μ) (Λ := K (η / 4) * T ^ 𝓕.d * (C * μ)) (t := Λ / μ) (𝓕.φ.over_flow t size.over) n (by positivity) (by positivity) (by positivity)
  have b := h (η / 4) (by positivity) (by grw [Sizes.tilt_flow' sc N (by positivity) (by positivity), tl, big]) _ (C * μ) size.over (by positivity)
  rw [← 𝓕.φ.hull_flow t, map_mul, 𝓕.φ.flow_flow t0 (by positivity), mul_inv_cancel₀ t0.ne', 𝓕.φ.flow_one, mul_comm N] at b
  rw [div_mul_cancel₀ _ (by positivity), 𝓕.φ.hull_flow, show Λ / μ * (K (η / 4) * T ^ 𝓕.d * (C * μ)) = K (η / 4) * T ^ 𝓕.d * C * Λ by field_simp] at a
  linarith [(le_div_iff₀ (by positivity)).2 lo]

theorem hasRays (𝓕 : J → Factor) : HasRays 𝓕 := by
  intro δ δ0 s s0 s₀
  choose E h using fun j => (𝓕 j).exists_growing
  obtain ⟨e, C, M, C0, -, ray⟩ := exists_ray 𝓕 E δ0
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt s0 M
  obtain ⟨η, η0, few⟩ := exists_pos_mul_lt (half_pos δ0) (Fintype.card J)
  choose T T0 K K0 h using fun j => h j η η0 t t0 s₀
  obtain ⟨U, U0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (T j))).exists
  refine ⟨U, U0, e, (∏ j, K j) * C, mul_pos (prod_pos fun j _ => K0 j) C0, fun {Ω _ _ k φ} 𝓚 r N n => ?_⟩
  choose O size g meter using fun j => h j _ (n j).1 ((Sizes.tilt_mono _ _ (T0 j).le (le j)).trans (n j).2)
  obtain ⟨μ, μ1, L, V, ov, one, lo, sz, hi⟩ := ray 𝓚 r O t size g
  refine ⟨μ, μ1, L, V, ov, one, lo, fun j => (sz j).1.mono small.le, ?_⟩
  have z : 0 < C * μ := by positivity
  rw [map_mul] at hi
  rw [map_mul, mul_assoc, ← div_le_iff₀ (mul_pos (prod_pos fun j _ => K0 j) z)]
  linarith [𝓚.hull_prod_le r (n · |>.1) (size · |>.over) K0 meter (𝓚.over_prod fun j => (sz j).1.over) z]

end FormsAsCovers.Powers
