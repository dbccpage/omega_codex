import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Twists
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.EulerFactorVolume
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars Classical
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C G ι : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] [CharZero C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] {φ : Kˣ →ₜ* G} {r R : Rad C}

omit hp in
theorem tendsto_dd_one {z : ℕ → C} (hz : Tendsto (‖z ·‖) dv atTop) {t : C} (t0 : t ≠ 0) (q : C) (k : ℕ → ℤ) (a b) :
    Tendsto (fun m => dd (fun j => (z m * t ^ j - q) ^ k m) a b) dv (𝓝 1) := by
  have i : Tendsto (fun m => (z m)⁻¹) dv (𝓝 0) := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hz)
  have l (j : ℕ) := (i.mul_const q).const_sub (t ^ j)
  have h : Tendsto (fun m => dd (fun j => z m * t ^ j - q) a b) dv (𝓝 1) := by
    convert (((l 0).mul (l (b + a))).div ((l a).mul (l b)) (by simp [t0])).congr' ?_ using 2
    · simp only [zero_mul, sub_zero, pow_add]; field_simp
    filter_upwards [hz.eventually_gt_atTop 0] with m h
    have := norm_pos_iff.1 h
    simp only [Pi.div_apply, dd]; field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero' (by simp) ((h.eventually (gt_mem_nhds one_pos)).mono fun m => ?_) h
  rw [show dd (fun j => (z m * t ^ j - q) ^ k m) a b = dd (fun j => z m * t ^ j - q) a b ^ k m by simp only [dd, div_zpow, mul_zpow]]
  generalize dd (fun j => z m * t ^ j - q) a b = x
  intro h
  obtain ⟨x, rfl⟩ : IsUnit x := Ne.isUnit (by rintro rfl; simp at h)
  simpa using (Pow.nearOne C (norm_nonneg _) h).zpow_mem (x := x) (by simp) (k m)

variable (φ) in
def LargeIntegerWeightTwists (w : Emb p K → C) (N : ℕ) : Set (Chars G C) := {χ | ∀ σ, ∃ k > N, w σ + lw φ σ χ = k}

theorem Data.germDense_largeIntegerWeightTwists (D : Data φ r) {w : Emb p K → C} {χ} (h : ∀ σ, ∃ k : ℤ, w σ + lw φ σ χ = k) (N) :
    GermDense {η : Chars G C | χ * η ∈ LargeIntegerWeightTwists φ w N ∧ ∀ σ, ∃ k : ℕ, lw φ σ η = D.M * k} := by
  choose m h using h
  refine (D.dense (Nat.cast_ne_zero.2 D.pos.ne') fun σ => (m σ).natAbs + N + 1).mono fun η k => ⟨fun σ => ?_, fun σ => (k σ).imp fun _ => And.right⟩
  obtain ⟨k, l, e⟩ := k σ
  have := Nat.le_mul_of_pos_left k D.pos
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := m σ + (D.M * k : ℕ)) (by omega)
  exact ⟨n, by omega, by rw [characterWeight_mul, ← add_assoc, h, e]; exact_mod_cast hn⟩

theorem gen_dense' {P : Chars G C → Prop} {χ} (m : χ ∈ bl G R) (h : GermDense {η | P (χ * η)}) : ∃ᶠ χ in gen G R, P χ :=
  fun k => gen_dense h (gen_left m k)

set_option maxHeartbeats 800000 in
theorem Data.wild [HasQuad K] [Fintype ι] (D : Data φ r) (p2 : p ≠ 2) {F : Frame K} (B : Bd F) (hr : r.1 < (p : ℝ)⁻¹) {η : ι → Kˣ →ₜ* Cˣ}
    (inj : Function.Injective η) {w : Emb p K → C} (hw : ∀ i σ, wt (η i) σ = w σ) {V : ι → Chars G C → C}
    (hV : ∀ i χ, V i χ = B.vol (twist (η i) φ χ) (F.exp _)) {i χ₀ m} (m₀ : χ₀ ∈ bl G R)
    (alg : ∀ u : Kˣ, ‖(u : K)‖ = 1 → twist (η i) φ χ₀ u = algebraMap _ C (mono m u)) :
    ∃ᶠ χ in gen G R, χ ∈ LargeIntegerWeightTwists φ w 0 ∧ ∀ τ, (¬ Tame fun m k => V i (χ * (D.x τ ^ m * D.α ^ k))) ∧ ∀ j ≠ i, ∀ N > 0,
      ¬ Tame fun m k => (V i (χ * (D.x τ ^ m * D.α ^ k)) * (V j (χ * (D.x τ ^ m * D.α ^ k)))⁻¹) ^ (N : ℕ) := by
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  have lt : ‖(recip Φ : K)‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne').1
    ((norm_recip Φ).trans_lt (zpow_lt_one_of_neg₀ (Nat.one_lt_cast.2 hp.out.one_lt) (neg_neg_of_pos hΦ.1)))
  have lt' (σ : Emb p K) : ‖σ (recip Φ)‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by
    simpa only [Function.comp_def, map_pow, map_zero] using ((LocalCharacterWeights.continuous_emb σ).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt))
  obtain ⟨q, hq, q1⟩ : ∃ q, q = algebraMap _ C (absK (recip Φ)) ∧ 1 < ‖q‖ := by
    refine ⟨_, rfl, ?_⟩
    rw [absK, map_zpow₀, map_natCast, norm_zpow, Pow.norm_p, inv_zpow, ← Padic.norm_eq_zpow_neg_valuation (by simp), algNorm_recip]
    simpa using one_lt_zpow₀ (Nat.one_lt_cast (α := ℝ).2 hp.out.one_lt) hΦ.1
  have m0 (m) (u : Kˣ) : algebraMap _ C (mono m u) ≠ 0 := (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (by simp))
  obtain ⟨z, hz⟩ : ∃ z : ι → Chars G C → (Emb p K → ℕ) → C, ∀ i χ k, z i χ k = twist (η i) φ χ (recip Φ) / algebraMap _ C (mono (k ·) (recip Φ)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have z0 (i χ k) : z i χ k ≠ 0 := hz i χ k ▸ div_ne_zero (Units.ne_zero _) (m0 _ _)
  have big (A : ℝ) (τ i) : ∀ᶠ n in atTop, ∀ χ k, k τ = n → A < ‖z i χ k‖ := by
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (lt' τ)).const_mul |A|).eventually
      (gt_mem_nhds ((mul_zero _).trans_lt (η i (recip Φ)).norm_pos))] with n h χ k e
    rw [hz, norm_div, lt_div_iff₀ (norm_pos_iff.2 (m0 _ _)), twist_apply, norm_mul, norm_algebraMap', norm_algebraMap', Chars.norm_eq_one χ, mul_one]
    refine (mul_le_mul (le_abs_self A) ?_ (norm_nonneg _) (abs_nonneg _)).trans_lt h
    simp only [mono, zpow_natCast, norm_prod, norm_pow]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), e]
    exact mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun _ _ => by positivity) fun σ _ => pow_le_one₀ (norm_nonneg _) (lt' σ).le)
  obtain ⟨N, hN⟩ := (eventually_all.2 (big ‖q‖ K.val)).exists_forall_of_atTop
  have w0 := (wt_eq_int_iff (twist (η i) φ χ₀) m).2 (Data.near_one.mono alg)
  simp only [wt_twist, hw] at w0
  have : ∃ᶠ χ in gen G R, ∃ k : Emb p K → ℕ, (∀ σ, N < k σ) ∧ (∀ σ, w σ + lw φ σ χ = k σ) ∧
      ∀ u : Kˣ, ‖(u : K)‖ = 1 → twist (η i) φ χ u = algebraMap _ C (mono (k ·) u) := by
    refine gen_dense' m₀ (((D.germDense_largeIntegerWeightTwists (fun σ => ⟨_, w0 σ⟩) N).inter_ball r.2.pos).mono ?_)
    rintro ψ ⟨⟨a, b⟩, mem⟩
    choose k a e using a; choose l b using b
    have (σ : Emb p K) : (k σ : ℤ) = m σ + (D.M * l σ : ℕ) := Int.cast_injective (α := C) (by push_cast; rw [← e, characterWeight_mul, ← add_assoc, w0, b])
    refine ⟨k, a, e, fun u h => ?_⟩
    have s (σ : Emb p K) := zpow_add₀ (a := σ u) (by simp)
    simp only [mono, this, s, Finset.prod_mul_distrib, map_mul]
    rw [← mono, ← alg u h]
    simp only [zpow_natCast, map_prod, map_pow, ← D.alg hr mem b h]; simp [mul_assoc]
  refine this.mono ?_
  clear this alg w0 m₀
  rintro χ ⟨k, kN, hk, alg⟩
  refine ⟨fun σ => ⟨_, (kN σ).pos, hk σ⟩, fun τ => ?_⟩
  let k' (m σ) := k σ + m * if σ = τ then D.M else 0
  choose c e a b c0 ha hb H using fun i m => B.euler p2 hΦ (χ := twist (η i) φ (χ * D.x τ ^ m)) (m := (k' m ·))
    (fun σ => Nat.cast_pos.2 (Nat.add_pos_left (kN σ).pos _)) (fun σ => by simp [wt_twist, hw, ← add_assoc, hk, k'])
  have ti := D.inj _ lt.ne
  have t1 := Chars.norm_eq_one D.α (φ (recip Φ))
  have t0 := (D.α (φ (recip Φ))).ne_zero
  generalize ht : (D.α (φ (recip Φ)) : C) = t at ti t1 t0
  let Z (i m) := z i (χ * D.x τ ^ m) (k' m)
  replace H (i) (m j : ℕ) : V i (χ * (D.x τ ^ m * D.α ^ j)) =
      c i m * (Z i m * t ^ j - 0) ^ e i m * (Z i m * t ^ j - 1) ^ a i m * (Z i m * t ^ j - q) ^ b i m := by
    have : ‖q‖ < ‖Z i m * t ^ j‖ := by simpa [t1] using hN _ ((kN K.val).le.trans le_self_add) i _ (k' m) rfl
    rw [hV, sub_zero]
    refine H i m _ _ q (fun u h => Units.ext (by simp [D.unr u h])) ?_ hq (fun e => by simpa [e] using q1.trans this) fun e => this.ne' (congrArg _ e)
    simp only [Z, hz]; rw [mul_right_comm, div_mul_cancel₀ _ (m0 _ _)]; simp [ht, mul_assoc]
  have lim (i x y) : Tendsto (fun m => dd (fun j => V i (χ * (D.x τ ^ m * D.α ^ j))) x y) dv (𝓝 1) := by
    have h : Tendsto (k' · τ) dv atTop := tendsto_atTop_mono (f := id) (fun m => le_add_left (Nat.le_mul_of_pos_right m (by simpa using D.pos))) divisibleFilter_le_atTop
    have l (q k) := tendsto_dd_one (z := Z i) (tendsto_atTop.2 fun A => (h.eventually (big A τ i)).mono fun _ h => (h _ _ rfl).le) t0 q k x y
    have (m : ℕ) : dd (fun _ => c i m) x y = 1 := by simp [dd, c0]
    simpa only [H, secondDifference_mul, this, one_mul] using ((l 0 (e i)).mul (l 1 (a i))).mul (l q (b i))
  have k0 : k' 0 = k := by simp [k']
  obtain ⟨d, div, hd⟩ : ∃ d : ι → C → ℤ, (∀ i, IsDiv t (fun j => V i (χ * (D.x τ ^ 0 * D.α ^ j))) (d i)) ∧
      ∀ i, ∀ l ≠ 0, d i l = (if l * z i χ k = 1 then a i 0 else 0) + if l * z i χ k = q then b i 0 else 0 := by
    have l (i q) := (IsDiv.linear (t := t) (z := Z i 0) (z0 _ _ _) q).zpow
    simp only [H]
    exact ⟨_, fun i => (((IsDiv.const (c0 i 0)).mul (l i 0 (e i 0))).mul (l i 1 (a i 0))).mul (l i q (b i 0)), fun i l h => by simp [h, Z, z0, k0]⟩
  replace ha := (ha · 0)
  simp only [pow_zero, mul_one, k0] at ha
  have ai := (ha i).1 alg
  have q' : 1 ≠ q := by rintro rfl; simp at q1
  refine ⟨fun T => ai ?_, fun j ne N N0 T => ?_⟩
  · simpa [hd, z0, q'] using IsDiv.eq_zero (T := T) (div i) ti (lim i) (inv_ne_zero (z0 i χ k))
  have eq (n) : d i (z n χ k)⁻¹ = d j (z n χ k)⁻¹ := by
    simpa [N0.ne', add_neg_eq_zero] using IsDiv.eq_zero (T := T) (((div i).mul (div j).inv).pow N) ti
      (fun x y => by simpa [secondDifference_pow, secondDifference_mul, secondDifference_inv] using ((lim i x y).mul ((lim j x y).inv₀ one_ne_zero)).pow N) (inv_ne_zero (z0 n χ k))
  have aj : a j 0 ≠ 0 := fun h => ai (by simpa [hd, z0, q', h, hb _ _ h] using eq i)
  have zz : z j χ k ≠ z i χ k := fun h => ne <| inj <| ext_val <| hom_ext hΦ ((Units.coeHom C).comp (η j).toMonoidHom) ((Units.coeHom C).comp (η i).toMonoidHom)
    (fun u k => mul_right_cancel₀ (χ (φ u)).ne_zero (((ha j).2 aj u k).trans (alg u k).symm))
    (mul_right_cancel₀ (χ (φ (recip Φ))).ne_zero (by rwa [hz, hz, div_left_inj' (m0 _ _)] at h))
  have e1 : (z i χ k)⁻¹ * z j χ k = q := by_contra fun h => ai (by simpa [hd, z0, q', h, inv_mul_eq_one₀, zz.symm] using eq i)
  have e2 : (z j χ k)⁻¹ * z i χ k = q := by_contra fun h => aj (by simpa [hd, z0, q', h, inv_mul_eq_one₀, zz] using (eq j).symm)
  have : 1 = ‖q‖ * ‖q‖ := by simpa [mul_assoc, z0] using congr(‖$e1 * $e2‖)
  exact (one_lt_mul_of_lt_of_le q1 q1.le).ne this

end ArtinSoluble.L.Blk.Dens
