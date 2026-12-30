import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.Construction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
theorem exists_antitone_normal_pGroup_filtration {p : ℕ} [Fact p.Prime] {F Λ Γ : Type} [Group F] [Group.FG F] [CommRing Λ] [CommGroup Γ] (B : ℕ → AddSubgroup Λ)
    (hm : ∀ {a b x y}, x ∈ B a → y ∈ B b → x * y ∈ B (a + b)) (an : Antitone B) (hp : (p : Λ) ∈ B 1) (φ : F →* kzG Λ) (π : F →* Γ) (t : ℕ) (hq : ∀ γ : Γ, γ ^ p ^ t = 1)
    (hu : ∀ f, ((φ f).u : Λ) ∈ B 0 ∧ (φ f).c ∈ B 0) (hk : ∀ f, π f = 1 → ((φ f).u : Λ) - 1 ∈ B 1) :
    ∃ (N : ℕ → Subgroup F) (_ : ∀ n, (N n).Normal), Antitone N ∧ (∀ n, Finite (F ⧸ N n) ∧ IsPGroup p (F ⧸ N n)) ∧ ∀ n f g, f⁻¹ * g ∈ N n → (φ g).c - (φ f).c ∈ B (n - t) := by
  have m0 : ∀ {a y} f, y ∈ B a → ((φ f).u : Λ) * y ∈ B a := fun f h => by simpa using hm (hu f).1 h
  have u0 : ∀ f, ((φ f).u : Λ) - 1 ∈ B 0 := fun f => sub_mem (hu f).1 (by have := (hu 1).1; rw [map_one] at this; exact this)
  let N : ℕ → Subgroup F := fun n =>
    { carrier := {f | (∃ γ, γ ^ p ^ n = π f) ∧ ((φ f).u : Λ) - 1 ∈ B (n - t) ∧ (φ f).c ∈ B (n - t)}
      one_mem' := ⟨⟨1, by simp⟩, by rw [map_one]; exact ⟨by change ((1 : Λˣ) : Λ) - 1 ∈ _; simp, zero_mem _⟩⟩
      mul_mem' := by
        rintro a b ⟨⟨γ, a0⟩, a1, a2⟩ ⟨⟨δ, b0⟩, b1, b2⟩
        refine ⟨⟨γ * δ, by rw [mul_pow, a0, b0, map_mul]⟩, ?_, by rw [map_mul]; exact add_mem a2 (m0 a b2)⟩
        convert add_mem a1 (m0 a b1) using 1
        rw [map_mul, affineMap_mul_unit]; push_cast; ring
      inv_mem' := by
        rintro a ⟨⟨γ, a0⟩, a1, a2⟩
        refine ⟨⟨γ⁻¹, by rw [inv_pow, a0, map_inv]⟩, ?_, ?_⟩
        · convert neg_mem (m0 a⁻¹ a1) using 1
          rw [map_inv, affineMap_inv_u]; simp [mul_sub]
        · convert neg_mem (m0 a⁻¹ a2) using 1
          rw [map_inv, affineMap_inv_u, affineMap_inv_c, neg_mul] }
  have hN : ∀ n f, f ∈ N n ↔ (∃ γ, γ ^ p ^ n = π f) ∧ ((φ f).u : Λ) - 1 ∈ B (n - t) ∧ (φ f).c ∈ B (n - t) := fun _ _ => Iff.rfl
  have nn : ∀ n, (N n).Normal := fun n => ⟨fun b ⟨b0, b1, b2⟩ a => by
    rw [hN, map_mul φ, map_mul φ, map_inv φ, affineMap_conj]
    exact ⟨by simpa using b0, b1, sub_mem (m0 a b2) (hm b1 (hu a).2)⟩⟩
  have st : ∀ n f, (∃ γ, γ ^ p ^ (n + 1) = π f) → (t ≤ n → ((φ f).u : Λ) - 1 ∈ B (1 + (n - t)) ∧ (φ f).c ∈ B (1 + (n - t))) → f ∈ N (n + 1) := fun n f a b => by
    refine ⟨a, ?_⟩
    by_cases h : t ≤ n
    · rw [show n + 1 - t = 1 + (n - t) by omega]; exact b h
    · rw [show n + 1 - t = 0 by omega]; exact ⟨u0 f, (hu f).2⟩
  have k1 : ∀ n f, f ∈ N n → t ≤ n → π f = 1 := fun n f ⟨⟨γ, e⟩, _⟩ h => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← e, pow_add, pow_mul, hq, one_pow]
  refine ⟨N, nn, fun m n h f ⟨⟨γ, e⟩, a1, a2⟩ => ⟨⟨γ ^ p ^ (n - m), ?_⟩, an (by omega) a1, an (by omega) a2⟩,
    finite_isPGroup_quotient_of_filtration N (eq_top_iff.2 fun f _ => ⟨⟨π f, by simp⟩, by simpa using u0 f, by simpa using (hu f).2⟩) (fun n a ha b hb => st n _ ⟨1, by simp⟩ fun h => ?_)
      (fun n a ha => st n _ ?_ fun h => ?_), fun n f g h => ?_⟩
  · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h, e]
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, affineMap_commutator]
    exact ⟨by simp, sub_mem (hm (hk a (k1 n a ha h)) hb.2.2) (hm (hk b (k1 n b hb h)) ha.2.2)⟩
  · obtain ⟨γ, e⟩ := ha.1
    exact ⟨γ, by rw [pow_succ, pow_mul, e, map_pow]⟩
  · have k : ∑ i ∈ Finset.range p, ((φ a).u : Λ) ^ i ∈ B 1 := by
      have := add_mem (sum_mem (t := Finset.range p) fun i _ => hk (a ^ i) (by rw [map_pow, k1 n a ha h, one_pow])) hp
      simpa [affineMap_pow] using this
    rw [map_pow, affineMap_pow]
    exact ⟨by simpa [geom_sum_mul] using hm k ha.2.1, hm k ha.2.2⟩
  · rw [show φ g = φ f * φ (f⁻¹ * g) by simp, affineMap_mul_translation, add_sub_cancel_left]
    exact m0 f h.2.2
open Classical in
theorem exists_exp_cocycle_with_generator_values {p : ℕ} [hp : Fact p.Prime] {G I Γ : Type} [Fintype I] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup Γ] {x : I → G} (hs : njF p x)
    (hD : Dense (Subgroup.closure (Set.range x) : Set G)) (π : G →* Γ) (hπ : IsLocallyConstant π) (s : Γ → G) (πs : ∀ γ, π (s γ) = γ) (t : ℕ) (hq : ∀ γ : Γ, γ ^ p ^ t = 1)
    {l : G → ℂ_[p]} (lc : Continuous l) (lm : ∀ a b, l (a * b) = l a + l b) {R : ℝ} (hR : 0 < R) (hl : ∀ u, π u = 1 → ‖l u‖ * R * p ≤ 1) (j : I) :
    ∃ f : G → Γ → ℂ_[p]⟦X⟧, (∀ γ k, Continuous fun u => coeff k (f u γ)) ∧ (∀ u γ, Bd R 1 (f u γ)) ∧
      (∀ u v γ, f (u * v) γ = f u γ + ex (l ((s γ)⁻¹ * u * s ((π u)⁻¹ * γ))) * f v ((π u)⁻¹ * γ)) ∧ ∀ i γ, f (x i) γ = if i = j ∧ 1 = γ then ex (l (s γ)⁻¹) else 0 := by
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have p0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have em : ∀ a b, ex (l (a * b)) = ex (l a) * ex (l b) := fun a b => by rw [lm, expSeries_add₂]
  have e1 : ex (l 1) = 1 := by rw [show l 1 = 0 by simpa using lm 1 1, expSeries_zero₃]
  let B : ℕ → AddSubgroup (MonoidAlgebra ℂ_[p]⟦X⟧ Γ) := fun m =>
    { carrier := {y | ∀ v, Bd R ((p : ℝ)⁻¹ ^ m) (ex (l v⁻¹) * y.coeff (π v))}
      zero_mem' := fun v => by simpa using series_bounded_zero (by positivity)
      add_mem' := fun a b v => by simpa [mul_add] using series_bounded_add hR.le (a v) (b v)
      neg_mem' := fun a v => by simpa using series_bounded_neg (a v) }
  have hm : ∀ {a b x y}, x ∈ B a → y ∈ B b → x * y ∈ B (a + b) := fun {a b x y} hx hy v => by
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finset.mul_sum, pow_add]
    refine series_bounded_sum _ _ hR.le (by positivity) fun γ _ => ?_
    convert series_bounded_mul hR.le (hx (s γ)) (hy ((s γ)⁻¹ * v)) using 1
    rw [mul_mul_mul_comm, mul_comm (ex _) (ex _), ← em]; simp [πs]
  have sg : ∀ m u e, Bd R ((p : ℝ)⁻¹ ^ m) e → MonoidAlgebra.single (π u) (ex (l u) * e) ∈ B m := fun m u e h v => by
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with k
    · rw [← mul_assoc, ← em]
      exact bd_one_mul hR.le (series_bounded_expSeries hp.out (padicComplex_norm_prime₂ p) hR.le (hl _ (by simp [k]))) h
    · simpa using series_bounded_zero (by positivity)
  have s1 : ∀ m e, Bd R ((p : ℝ)⁻¹ ^ m) e → MonoidAlgebra.single 1 e ∈ B m := fun m e h => by simpa [e1] using sg m 1 e h
  let U : G →* MonoidAlgebra ℂ_[p]⟦X⟧ Γ := ⟨⟨fun u => .single (π u) (ex (l u)), by simp [e1, MonoidAlgebra.one_def]⟩, fun a b => by simp [em, MonoidAlgebra.single_mul_single]⟩
  let φ : FreeGroup I →* kzG (MonoidAlgebra ℂ_[p]⟦X⟧ Γ) := FreeGroup.lift fun i => ⟨U.toHomUnits (x i), if i = j then 1 else 0⟩
  have φu : ∀ f, (φ f).u = U.toHomUnits (FreeGroup.lift x f) := fun f => by
    induction f using CompatibilityTheory.FreeGroup.induction_on with
    | C1 => simp; rfl
    | of i => simp [φ]
    | inv_of i h => rw [map_inv, affineMap_inv_u, h, map_inv, map_inv]
    | mul a b ha hb => rw [map_mul, affineMap_mul_unit, ha, hb, map_mul, map_mul]
  have φv : ∀ f, (φ f).u.1 = .single (π (FreeGroup.lift x f)) (ex (l (FreeGroup.lift x f))) := fun f => by rw [φu]; rfl
  have u0 : ∀ f, (φ f).u.1 ∈ B 0 := fun f => by simpa [φv] using sg 0 _ 1 (by simpa using series_bounded_one)
  have c0 : ∀ f, (φ f).c ∈ B 0 := fun f => by
    induction f using CompatibilityTheory.FreeGroup.induction_on with
    | C1 => rw [map_one]; exact zero_mem _
    | of i =>
      simp only [φ, FreeGroup.lift_apply_of]
      split_ifs
      exacts [s1 0 1 (by simpa using series_bounded_one), zero_mem _]
    | inv_of i h => rw [map_inv, affineMap_inv_c, ← affineMap_inv_u, ← map_inv]; exact hm (neg_mem (u0 _)) h
    | mul a b ha hb => rw [map_mul, affineMap_mul_translation]; exact add_mem ha (hm (u0 _) hb)
  obtain ⟨N, _, ha, hf, hN⟩ := exists_antitone_normal_pGroup_filtration B hm (fun m n h y a v => series_bounded_mono (a v) hR.le le_rfl (pow_le_pow_of_le_one p0 p1.le h))
    (s1 1 p (by simpa [padicComplex_norm_prime₂, Nat.cast_smul_eq_nsmul] using series_bounded_smul (r := R) (p : ℂ_[p]) series_bounded_one)) φ (π.comp (FreeGroup.lift x)) t hq (fun f => ⟨u0 f, c0 f⟩) fun f h => by
      rw [φv, show π _ = 1 from h, MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub]
      exact s1 1 _ (by simpa using expSeries_sub_one_bounded hR.le (hl _ h))
  have lim : ∀ k : ℕ, Tendsto (fun n => (p : ℝ)⁻¹ ^ (n - t) / R ^ k) atTop (nhds 0) := fun k => by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one p0 p1).comp (tendsto_sub_atTop_nat t)).div_const (R ^ k)
  choose L L1 L2 using fun γ k => exists_continuous_extension_freeGroup hs N ha hf (fun f => coeff k (ex (l (s γ)⁻¹) * (φ f).c.coeff γ)) _ (lim k) fun n a b h => by
    rw [dist_comm, dist_eq_norm, le_div_iff₀ (by positivity)]
    simpa [πs, mul_sub] using hN n a b h (s γ) k
  have hF : DenseRange (FreeGroup.lift x) := by
    rw [← FreeGroup.range_lift_eq_closure] at hD
    exact hD
  let f : G → Γ → ℂ_[p]⟦X⟧ := fun u γ => mk fun k => L γ k u
  have f1 : ∀ γ k, Continuous fun u => coeff k (f u γ) := fun γ k => by simpa [f] using L1 γ k
  have f2 : ∀ a γ, f (FreeGroup.lift x a) γ = ex (l (s γ)⁻¹) * (φ a).c.coeff γ := fun a γ => by ext k; simp [f, L2]
  clear_value f
  refine ⟨f, f1, fun u γ k => ?_, fun u v γ => PowerSeries.ext fun k => ?_, fun i γ => ?_⟩
  · refine hF.induction_on u (isClosed_le ((f1 γ k).norm.mul continuous_const) continuous_const) fun a => ?_
    simpa [f2, πs] using c0 a (s γ) k
  · refine hF.induction_on u (isClosed_eq ((f1 γ k).comp (by fun_prop)) ?_) fun a => hF.induction_on v (isClosed_eq ((f1 γ k).comp (by fun_prop)) ?_) fun b => ?_
    · simp only [map_add, coeff_mul, coeff_expSeries₂]
      have : Continuous fun u => s ((π u)⁻¹ * γ) := (hπ.comp fun δ => s (δ⁻¹ * γ)).continuous
      exact (f1 γ k).add (continuous_finsetSum _ fun y _ => Continuous.mul (((lc.comp ((continuous_const.mul continuous_id).mul this)).pow _).mul continuous_const) (hπ.comp fun δ => coeff y.2 (f v (δ⁻¹ * γ))).continuous)
    · simp only [map_add, coeff_mul]
      exact continuous_const.add (continuous_finsetSum _ fun y _ => continuous_const.mul (f1 _ _))
    · rw [← map_mul, f2, f2, f2, map_mul φ, affineMap_mul_translation, φv, ← mul_assoc, ← em]
      simp [MonoidAlgebra.coeff_single_mul_apply, em, mul_add, mul_assoc]
  · rw [← FreeGroup.lift_apply_of (f := x), f2]
    by_cases h : i = j <;> simp [φ, h, MonoidAlgebra.one_def, Finsupp.single_apply]
section
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {z : ℂ_[p]}
theorem norm_lt_pow_succ_of_norm_le_pow (h : ‖z‖ ≤ p ^ n) : ‖z‖ < p ^ (n + 1) := h.trans_lt (pow_lt_pow_right₀ (by exact_mod_cast hp.out.one_lt) n.lt_succ_self)
theorem bd_ex_of_norm_mul_pow_le_one {a : ℂ_[p]} (h : ‖a‖ * p ^ (n + 2) ≤ 1) : Bd (p ^ (n + 1)) 1 (ex a) :=
  series_bounded_expSeries hp.out (padicComplex_norm_prime₂ p) (by positivity) (by rw [mul_assoc, ← pow_succ]; exact h)
theorem continuous_sv_of_continuous_coeff_of_bd {T : Type} [TopologicalSpace T] {F : T → ℂ_[p]⟦X⟧} {R : ℝ} (hz : ‖z‖ < R) (c : ∀ k, Continuous fun u => coeff k (F u)) (b : ∀ u, Bd R 1 (F u)) :
    Continuous fun u => sv (F u) z := by
  have R0 := (norm_nonneg _).trans_lt hz
  refine continuous_tsum (fun k => (c k).mul continuous_const) (summable_geometric_of_lt_one (r := ‖z‖ / R) (by positivity) ((div_lt_one R0).2 hz)) fun k u => ?_
  simpa using mp_term (b u) (norm_nonneg z) hz k
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (hl : IsBoundedHom O l)
theorem dc_apply_mul (ψ : CharacterSpace₂ p O) (a b : O) : ψ.1 (a * b : O) = ψ.1 a * ψ.1 b := (ψ.2.1.2.2.2 a a.2 b b.2).1
include hl
theorem exponentialLocus_map_mul_eq_add (a b : O) : l (a * b : O) = l a + l b := by simpa using (hl.1.2.2.2 a a.2 b b.2).2
theorem exponentialLocus_map_one_eq_zero : l 1 = 0 := by simpa using exponentialLocus_map_mul_eq_add hl 1 1
variable (n) in
def fxN : Subgroup O where
  carrier := {u | ‖l u‖ * p ^ (n + 2) ≤ 1 ∧ ∀ z ψ, IsExponentialOnLine (O := O) l n z ψ → ψ.1 u = exp (z * l u)}
  one_mem' := ⟨by simp [exponentialLocus_map_one_eq_zero hl], fun z ψ _ => by simpa [exponentialLocus_map_one_eq_zero hl] using ψ.2.1.2.2.1⟩
  mul_mem' := fun {a b} ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    refine ⟨by rw [exponentialLocus_map_mul_eq_add hl]; exact norm_add_mul_le_ultrametric (by positivity) a1 b1, fun z ψ o => ?_⟩
    rw [dc_apply_mul, exponentialLocus_map_mul_eq_add hl, a2 z ψ o, b2 z ψ o, ← mp_ex, ← mp_ex, ← mp_ex, expSeries_add₂, mp_mul (bd_ex_of_norm_mul_pow_le_one a1) (bd_ex_of_norm_mul_pow_le_one b1) (norm_lt_pow_succ_of_norm_le_pow o.1)]
  inv_mem' := fun {a} ⟨a1, a2⟩ => by
    have e : l (a⁻¹ : O) = -l a := eq_neg_of_add_eq_zero_left (by rw [← exponentialLocus_map_mul_eq_add hl, inv_mul_cancel]; exact exponentialLocus_map_one_eq_zero hl)
    have b1 : ‖l (a⁻¹ : O)‖ * p ^ (n + 2) ≤ 1 := by rwa [e, norm_neg]
    refine ⟨b1, fun z ψ o => left_inv_eq_right_inv (a := ψ.1 a) ?_ ?_⟩
    · rw [← dc_apply_mul, inv_mul_cancel]; exact ψ.2.1.2.2.1
    · rw [a2 z ψ o, ← mp_ex, ← mp_ex, ← mp_mul (bd_ex_of_norm_mul_pow_le_one a1) (bd_ex_of_norm_mul_pow_le_one b1) (norm_lt_pow_succ_of_norm_le_pow o.1), e, mul_comm, expSeries_neg_mul, mp_one]
theorem mul_swap_mem_fxN {a b c : O} (h : a * b * c ∈ fxN n hl) : b * a * c ∈ fxN n hl := by
  have e : l (b * a * c : O) = l (a * b * c : O) := by simp only [exponentialLocus_map_mul_eq_add hl, add_comm (l a)]
  exact ⟨e ▸ h.1, fun z ψ o => by rw [e, ← h.2 z ψ o]; simp only [dc_apply_mul, mul_comm (ψ.1 a)]⟩
theorem pow_prime_pow_add_two_mem (a : O) : a ^ p ^ (n + 2) ∈ fxN n hl := by
  have e : ∀ k : ℕ, l (a ^ k : O) = k * l a ∧ ∀ ψ : CharacterSpace₂ p O, ψ.1 (a ^ k : O) = ψ.1 a ^ k := fun k => by
    induction k with
    | zero => exact ⟨by simp [exponentialLocus_map_one_eq_zero hl], fun ψ => by simpa using ψ.2.1.2.2.1⟩
    | succ k ih => exact ⟨by rw [pow_succ, exponentialLocus_map_mul_eq_add hl, ih.1]; push_cast; ring, fun ψ => by rw [pow_succ, dc_apply_mul, ih.2, pow_succ]⟩
  refine ⟨?_, fun z ψ o => ?_⟩
  · have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    rw [(e _).1, Nat.cast_pow, norm_mul, norm_pow, padicComplex_norm_prime₂, inv_pow, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
    exact hl.2 a a.2
  · rw [(e _).1, (e _).2, o.2 a a.2]; congr 1; push_cast; ring
theorem isClosed_fxN : IsClosed (fxN n hl : Set O) := by
  have lc : Continuous fun a : O => l a := hl.1.2.1.domRestrict
  have K : IsClosed {u : O | ‖l u‖ * p ^ (n + 2) ≤ 1} := isClosed_le (lc.norm.mul continuous_const) continuous_const
  have : (fxN n hl : Set O) = {u : O | ‖l u‖ * p ^ (n + 2) ≤ 1} ∩ ⋂ z, ⋂ ψ : CharacterSpace₂ p O, ⋂ _ : IsExponentialOnLine l n z ψ, {u ∈ {u : O | ‖l u‖ * p ^ (n + 2) ≤ 1} | ψ.1 u = sv (ex (l u)) z} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, mp_ex]
    exact ⟨fun h => ⟨h.1, fun z ψ o => ⟨h.1, h.2 z ψ o⟩⟩, fun h => ⟨h.1, fun z ψ o => (h.2 z ψ o).2⟩⟩
  rw [this]
  refine K.inter (isClosed_iInter fun z => isClosed_iInter fun ψ => isClosed_iInter fun o => K.isClosed_eq ψ.2.1.1.domRestrict.continuousOn
    (continuousOn_iff_continuous_domRestrict.2 (continuous_sv_of_continuous_coeff_of_bd (norm_lt_pow_succ_of_norm_le_pow o.1) (fun k => ?_) fun u => bd_ex_of_norm_mul_pow_le_one u.2)))
  simp only [coeff_expSeries₂]
  exact ((lc.comp continuous_subtype_val).pow k).mul continuous_const
end
theorem exponentialLocus_of_charactersFromValues (ec : CharactersCocyclesFromValues) : FX := by
  classical
  intro p hp Q _ _ _ _ _ _ O r x p2 r1 fr l j n hl
  have E := (ec p Q O r x p2 r1 fr).2.2.2.1
  obtain ⟨oO, hi, y, xy, hs⟩ := fr
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  have hD := dense_closure_range_of_proP (p := p) (x := y) hs fun U => by
    obtain ⟨e, he⟩ := hi ⟨U.toSubgroup.map O.subtype, oO.isOpenMap_subtype_val _ U.isOpen⟩
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype U.toSubgroup).symm.trans he))
    exact ⟨k, hk⟩
  let N := fxN n hl
  have : N.Normal := ⟨fun a h g => mul_swap_mem_fxN hl (by simpa using h)⟩
  have : IsClosed (N : Set O) := isClosed_fxN hl
  let : CommGroup (O ⧸ N) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (by rw [mul_inv_rev]; exact mul_swap_mem_fxN hl (by simp))⟩
  let π : O →* O ⧸ N := QuotientGroup.mk' N
  have πN : ∀ u, π u = 1 ↔ u ∈ N := QuotientGroup.eq_one_iff
  have πs : ∀ γ : O ⧸ N, π γ.out = γ := QuotientGroup.out_eq'
  have hq : ∀ γ : O ⧸ N, γ ^ p ^ (n + 2) = 1 := fun γ => by rw [← πs γ, ← map_pow, πN]; exact pow_prime_pow_add_two_mem hl _
  have : Finite (O ⧸ N) := by
    have f : Finite (Subgroup.closure (Set.range (π ∘ y))) := CommGroup.finite_of_fg_isMulTorsion _ fun a =>
      isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos _, Subtype.ext (hq _)⟩
    have g : (Subgroup.closure (Set.range (π ∘ y)) : Set (O ⧸ N)).Finite := f
    refine Set.finite_univ_iff.1 (g.subset fun γ _ => πs γ ▸ hD.induction (P := fun u => π u ∈ Subgroup.closure (Set.range (π ∘ y))) (fun u h => ?_)
      (g.isClosed.preimage QuotientGroup.continuous_mk) _)
    rw [Set.range_comp, ← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem _ h
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have oN := N.isOpen_of_isClosed_of_finiteIndex (isClosed_fxN hl)
  have hπ : IsLocallyConstant π := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_exp_cocycle_with_generator_values (p := p) (x := y) hs hD π hπ Quotient.out πs _ hq (l := fun a => l a) hl.1.2.1.domRestrict (exponentialLocus_map_mul_eq_add hl) (R := p ^ (n + 1)) (by positivity)
    (fun u h => by rw [mul_assoc, ← pow_succ]; exact ((πN u).1 h).1) j
  have := Fintype.ofFinite (O ⧸ N)
  let e := (Fintype.equivFin (O ⧸ N)).symm
  let F : Q → O ⧸ N → ℂ_[p]⟦X⟧ := fun u => if h : u ∈ O then f ⟨u, h⟩ else 0
  have hF : ∀ u : O, F u = f u := fun u => dif_pos u.2
  clear_value F
  refine ⟨_, fun k => (e k).out, fun u k => F u (e k), ⟨N.map O.subtype, oO.isOpenMap_subtype_val _ oN⟩, Subgroup.map_subtype_le N, fun k i => ?_, fun u m => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 ((f1 (e k) i).congr fun a => by rw [← hF]; rfl)
  lift u to O using m
  have hN : (u : Q) ∈ N.map O.subtype → u ∈ N := fun ⟨a, h, k⟩ => Subtype.ext k ▸ h
  refine ⟨fun k => by simpa only [hF] using f2 u _, fun h => ⟨(hN h).1, fun v m => funext fun k => ?_⟩, fun z ψ o => ⟨fun h => (hN h).2 z ψ o, ?_⟩⟩
  · lift v to O using m
    change F (u * v : O) _ = F u _ + ex (l u) * F v _
    rw [hF, hF, hF, f3, (πN u).2 (hN h), inv_one, one_mul, exponentialLocus_map_mul_eq_add hl, exponentialLocus_map_mul_eq_add hl, add_right_comm, ← exponentialLocus_map_mul_eq_add hl, inv_mul_cancel]
    simp [exponentialLocus_map_one_eq_zero hl]
  have k : ∀ a ∈ N, ∀ g, Bd (p ^ (n + 1)) 1 g → Bd (p ^ (n + 1)) 1 (ex (l a) * g) ∧ sv (ex (l a) * g) z = ψ.1 a * sv g z := fun a h g b =>
    ⟨bd_one_mul (by positivity) (bd_ex_of_norm_mul_pow_le_one h.1) b, by rw [mp_mul (bd_ex_of_norm_mul_pow_le_one h.1) b (norm_lt_pow_succ_of_norm_le_pow o.1), mp_ex, h.2 z ψ o]⟩
  refine (((E ψ.1 _ ψ.2.1).2.2.2 ψ.1 (fun u => ∑ γ : O ⧸ N, ψ.1 (γ.out : O) * sv (F u γ) z) ⟨ψ.2.1.1, ?_, ψ.2.1.2.2.1, fun a ma b mb => ?_⟩ rfl (funext fun i => ?_)).2 u.2).symm.trans
    (e.sum_comp fun γ => ψ.1 (γ.out : O) * sv (F u γ) z).symm
  · refine continuousOn_iff_continuous_domRestrict.2 ((continuous_finsetSum Finset.univ fun γ _ =>
      (continuous_const (y := ψ.1 (γ.out : O))).mul (continuous_sv_of_continuous_coeff_of_bd (norm_lt_pow_succ_of_norm_le_pow o.1) (f1 γ) fun u => f2 u γ)).congr fun a => ?_)
    simp only [← hF]; rfl
  · lift a to O using ma
    lift b to O using mb
    refine ⟨dc_apply_mul ψ a b, ?_⟩
    simp only [← O.coe_mul, hF]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π a)⁻¹) fun γ => ψ.1 a * (ψ.1 (γ.out : O) * sv (f b γ) z), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have := k (γ.out⁻¹ * a * ((π a)⁻¹ * γ).out) ((πN _).1 (by simp [πs])) _ (f2 b ((π a)⁻¹ * γ))
    rw [f3, mp_add (f2 _ _) this.1 (norm_lt_pow_succ_of_norm_le_pow o.1), this.2, mul_add, ← mul_assoc, ← dc_apply_mul, ← mul_assoc (ψ.1 a), ← dc_apply_mul]
    simp [mul_assoc]
  · have := k (Quotient.out (1 : O ⧸ N))⁻¹ ((πN _).1 (by simp [πs])) 1 series_bounded_one
    simp only [Function.comp, xy, hF, f4]
    rw [Finset.sum_eq_single 1 (fun γ _ h => by simp [h.symm, mp_zero]) (by simp), Pi.single_apply]
    by_cases h : i = j
    · rw [if_pos ⟨h, rfl⟩, if_pos h, ← mul_one (ex _), this.2, mp_one, mul_one, ← dc_apply_mul, mul_inv_cancel]
      exact ψ.2.1.2.2.1
    · simp [h, mp_zero]
end ProPGrothendieck.HyperbolicCurves
