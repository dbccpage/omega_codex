import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ArchimedeanHeights
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Cutoff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArthurParameters.Change.Cusp
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan Arithmetic
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open GaussianFoundations.Ideles (Place arch cube Idele)
open scoped AdeleRing Pointwise MatrixGroups ENNReal
variable {ι ι' n R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [Field E]
  [NumberField E] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
variable {G} {F : Type} [Field F] [NumberField F] {c r : ℝ} {g h : G.points 𝔸[F]} {ω ω' : G.Space F} {i : ι}

def Short (c : ℝ) (h : G.points 𝔸[F]) : Prop := ∀ g i, |alt G (h * g) i - alt G g i| ≤ c

theorem Short.deep (s : Short c h) (d : Deep G i r g) : Deep G i (r - 2 * c) (h * g) := fun u a γ b no => by
  rw [mul_assoc h, mul_assoc h]
  linarith [d u a γ b no, abs_le.1 (s g i), abs_le.1 (s (g * u * γ) i)]

theorem short_pow {Γ : Type} [Group Γ] [TopologicalSpace Γ] (φ : Γ →* G.points 𝔸[F]) (cont : Continuous φ) {Z : Set Γ} (k : IsCompact Z) :
    ∀ᶠ c : ℝ in atTop, ∀ N : ℕ, ∀ z ∈ Z ^ N, Short (c * N) (φ z) := by
  obtain ⟨c, -, le⟩ := alt_lipschitz G (k.image cont)
  filter_upwards [eventually_ge_atTop c] with c l N
  induction N with
  | zero => simp [Short]
  | succ N ih =>
    rw [pow_succ]
    rintro _ ⟨x, p, y, q, rfl⟩ g i
    rw [map_mul, mul_assoc, Nat.cast_succ, mul_add_one]
    exact (abs_sub_le _ _ _).trans (add_le_add (ih x p _ i) ((le _ ⟨y, q, rfl⟩ g i).trans l))

theorem mem_par_of_adjoin {ν} {g h t : G.points R} (p : g⁻¹ * h * g ∈ par R G ν) (m : t.1.1 ∈ Algebra.adjoin R {h.1.1}) : g⁻¹ * t * g ∈ par R G ν := by
  refine (mem_par G ν).2 (Algebra.adjoin_induction (p := fun X _ => G.Above ν 0 (g.1⁻¹.1 * X * g.1.1)) (fun _ e => e ▸ (mem_par G ν).1 p) (fun r a b lt => ?_)
    (fun _ _ _ _ p q => by simpa only [mul_add, add_mul] using p.add q) (fun _ _ _ _ p q => by simpa only [mul_assoc, Units.mul_inv_cancel_left] using p.mul q (m := 0)) m)
  rw [← Algebra.commutes, Units.inv_mul_cancel_right]
  simp [algebraMap_matrix_apply, show a ≠ b from fun e => by simp [e] at lt]

theorem lift_compact {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] {Λ : Subgroup A} {Z : Set (A ⧸ Λ)} (k : IsCompact Z) :
    ∃ W : Set A, IsCompact W ∧ Z ⊆ (↑) '' W := by
  choose W c m using fun x : A ⧸ Λ => exists_compact_mem_nhds x.out
  obtain ⟨s, -, sub⟩ := k.elim_nhds_subcover (fun x => (↑) '' W x) fun x _ => by simpa using (QuotientGroup.isOpenMap_coe (N := Λ)).image_mem_nhds (m x)
  exact ⟨_, s.isCompact_biUnion fun x _ => c x, by rwa [Set.image_iUnion₂]⟩

theorem alt_flat {t Z} (s : Short c h) (d : Deep G i r g) (lt : c < r) (fix : h • (g : G.Space F) = g) (m : (Subtype.val t).1 ∈ Algebra.adjoin 𝔸[F] {h.1.1})
    (k : IsCompact Z) (orbit : ∀ k : ℤ, (t : G.points 𝔸[F]) ^ k • (g : G.Space F) ∈ Z) (j : ℤ) (z) : alt G (z * (t ^ j * g)) i = alt G (z * g) i := by
  obtain ⟨γ, p, e⟩ := d.mem (g' := h * g) fix.symm (by linarith [abs_le.1 (s g i)])
  have p := mem_par_of_adjoin (g := g) (by rw [mul_assoc, ← e, inv_mul_cancel_left]; exact (Subgroup.mem_inf.1 p).2) m
  let χ : par 𝔸[F] G (face (node C i)) →* Multiplicative ℝ := .mk' (fun p => .ofAdd (alt G p.1 i)) fun p q => alt_par q.2 p.1
  have key (j : ℤ) (z) : alt G (z * (t ^ j * g)) i = alt G (z * g) i + j • alt G (g⁻¹ * t * g) i := by
    rw [← show alt G ((g⁻¹ * t * g) ^ j) i = j • alt G (g⁻¹ * t * g) i from map_zpow χ ⟨_, p⟩ j, ← alt_par (zpow_mem p j)]
    nth_rw 4 [← inv_inv g]
    rw [conj_zpow]; simp [mul_assoc]
  obtain ⟨W, cW, sub⟩ : ∃ W : Set (G.points 𝔸[F]), IsCompact W ∧ Z ⊆ (↑) '' W := lift_compact k
  obtain ⟨a, -, le⟩ := alt_lipschitz G cW
  have (j : ℤ) : alt G g i + j * alt G (g⁻¹ * t * g) i ≤ peak G ((1 : G.points 𝔸[F]) : G.Space F) i + a := by
    obtain ⟨w, m, e⟩ := sub (orbit j)
    have := key j 1
    rw [one_mul, one_mul, zsmul_eq_mul] at this
    linarith [abs_le.1 (peak_near (ω := ((1 : G.points 𝔸[F]) : G.Space F)) (le w m · i)),
      alt_le_peak (i := i) (g := t ^ j * g) (ω := w • ((1 : G.points 𝔸[F]) : G.Space F)) (by simpa using e.symm)]
  rw [key, add_eq_left]
  refine smul_eq_zero_of_right _ (by_contra fun ne => ?_)
  obtain ⟨N, lt⟩ := exists_lt_nsmul (abs_pos.2 ne) (peak G ((1 : G.points 𝔸[F]) : G.Space F) i + a - alt G g i)
  have p := this N
  have q := this (-N)
  push_cast at p q
  rw [← abs_nsmul, nsmul_eq_mul] at lt
  exact lt.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)

def Level (c : ℝ) (ω ω' : G.Space F) : Prop :=
  ∀ i, ∀ r > c, ∀ g, Deep G i r g → ↑g = ω → ∃ g' : G.points 𝔸[F], ↑g' = ω' ∧ ∀ z, alt G (z * g') i = alt G (z * g) i

theorem level_flat (s : Short c h) (f : SameFlat G h ω ω') (a b) : Level c (cond a ω' ω) (cond b ω' ω) := by
  obtain ⟨fix, t, rfl, m, Z, k, orbit⟩ := f
  have comm : Commute h t := Subtype.ext (Units.ext (Algebra.commute_of_mem_adjoin_self m))
  have pow (a) : ∃ j : ℤ, cond a (t • ω) ω = t ^ j • ω := a.rec ⟨0, by simp⟩ ⟨1, by simp⟩
  obtain ⟨⟨j, p⟩, l, q⟩ := And.intro (pow a) (pow b)
  rw [p, q]
  exact fun i r lt g d e => ⟨t ^ (l - j) * g, (congrArg (t ^ (l - j) • ·) e).trans (by simp [smul_smul, ← _root_.zpow_add]),
    alt_flat s d lt (by rw [e, smul_smul, (comm.zpow_right j).eq, mul_smul, fix]) m k (fun _ => by rw [e, smul_smul, ← _root_.zpow_add]; exact orbit _) _⟩

variable [Algebra E F] {θ : Gal(F/E)} {m : ℕ} (S : Splitting G θ m)

theorem exists_mean : ∃ τ : (ι → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ ∧ HasCompactSupport τ ∧ τ 0 = 1 ∧ ∃ a, ∀ c ≥ 0, ∀ T > a + 2 * c, ∀ h y ω ω', Short c h →
    Short c (factors S y) → (∀ k, Short c (factors S fun _ => y k)) → spin G θ ω = ω → SameFlat G h ω ω' →
      τ (T⁻¹ • peak G (factors S y • ω')) = τ (T⁻¹ • (m + 1 : ℝ)⁻¹ • ∑ k, peak G (factors S (fun _ => y k) • ω)) := by
  obtain ⟨τ, smooth, compact, one, cut⟩ := exists_cutoff C
  obtain ⟨a, pa, deep⟩ := exists_deep F G
  refine ⟨τ, smooth, compact, one, a, fun c pc T big h y ω ω' sh sy sk fix flat => ?_⟩
  have le (b b' i) (lt : T < pair (peak G (cond b ω' ω)) (C.A i)) : peak G (cond b ω' ω) i ≤ peak G (cond b' ω' ω) i := by
    obtain ⟨-, g, e, d⟩ := deep (cond b ω' ω) i
    obtain ⟨g', e', same⟩ := level_flat sh flat b b' i _ (by linarith) g d e
    exact le_of_eq_of_le (by simpa only [one_mul, e, ← d.peak_eq (by linarith)] using (same 1).symm) (alt_le_peak e')
  refine cut T (by linarith) (fun b => peak G (cond b ω' ω)) (cond · (peak G (factors S y • ω')) ((m + 1 : ℝ)⁻¹ • ∑ k, peak G (factors S (fun _ => y k) • ω)))
    (fun b i => le_trans ?_ (show c ≤ _ by linarith)) (fun b i => by linarith [(deep (cond b ω' ω) i).1]) le fun i lt => ?_
  · refine b.rec ?_ (peak_near (sy · i))
    have := (convex_closedBall (peak G ω i) c).sum_mem (t := .univ) (w := fun _ => (m + 1 : ℝ)⁻¹) (z := fun k => peak G (factors S (fun _ => y k) • ω) i)
      (fun _ _ => by positivity) (by simp [field]) fun k _ => peak_near (sk k · i)
    simpa [Finset.mul_sum, Real.dist_eq] using this
  have p := lt true
  have q := lt false
  have l := le true false i p
  simp only [Bool.cond_true, Bool.cond_false, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at p q l ⊢
  obtain ⟨⟨-, g, rfl, d⟩, -, x, e, d'⟩ := And.intro (deep ω i) (deep ω' i)
  obtain ⟨g', rfl : _ = ω', same⟩ := level_flat sh flat false true i _ (by linarith) g d rfl
  obtain ⟨δ, hδ, f⟩ := d'.mem e (by have := same 1; rw [one_mul, one_mul] at this; linarith [d.peak_eq (by linarith), alt_le_peak (i := i) e])
  obtain ⟨γ, hγ, tw⟩ := d.mem (g' := twist G θ g) fix.symm (by rw [twist, alt_map]; linarith)
  refine ((sy.deep (f ▸ d'.mul (Subgroup.mem_sup_right hδ) : Deep G i (pair (peak G (g' : G.Space F)) (C.A i) - a) g')).peak_eq (by linarith)).trans ?_
  rw [same, alt_mean S hγ tw]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => (((sk k).deep d).peak_eq (by linarith)).symm)

theorem mem_pi_pow {J Γ : Type} [Monoid Γ] {Y : Set Γ} {N : ℕ} {y : J → Γ} (h : ∀ k, y k ∈ Y ^ N) : y ∈ (Set.univ.pi fun _ => Y) ^ N := by
  induction N generalizing y with
  | zero => exact funext h
  | succ N ih =>
    simp only [pow_succ, Set.mem_mul] at h ⊢
    choose a p b q e using h
    exact ⟨a, ih p, b, fun k _ => q k, funext e⟩

variable (G) in
omit [Algebra E F] in
theorem exists_polynomial_card_cover_of_peak_le (f : E →+* F) : ∃ (Z : Set (G.points 𝔸[E])) (c : ℝ) (d : ℕ), IsCompact Z ∧ ∀ T ≥ 1, ∃ s : Finset (G.Space E), s.card ≤ c * T ^ d ∧
    ∀ ω : G.Space E, ‖peak G (G.mapPoints (adeleMap f) ω.out : G.Space F)‖ ≤ T → ∃ x ∈ s, ∃ z ∈ Z, z • x = ω := by
  classical
  obtain ⟨Z, k, red⟩ := exists_reduced E G
  obtain ⟨⟨a, pa, lip⟩, b, pb, le⟩ := And.intro (peak_lipschitz (k.image (Norms.continuous_mapPoints (isClosedEmbedding_adeleMap f).continuous))) (exists_pair_le C)
  refine ⟨_, (b * (1 + a) + 1) ^ Fintype.card ι, Fintype.card ι, k.mul ((isCompact_Icc (a := 0) (b := 1)).image (continuous_split G E).fun_inv), fun T one =>
    ⟨(Fintype.piFinset fun _ : ι => Finset.Iic ⌊b * (T + a)⌋₊).image fun j => ↑(split G E (j ·))⁻¹, ?_, fun ω l => ?_⟩⟩
  · grw [Finset.card_image_le, ← mul_pow]
    simp only [Fintype.card_piFinset, Nat.card_Iic, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_succ]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith [Nat.floor_le (show 0 ≤ b * (T + a) by positivity), mul_nonneg pa pb]
  obtain ⟨z, m, s, pos, e⟩ := red ω
  have lip := lip _ ⟨z, m, rfl⟩ ↑(split G F s)⁻¹
  rw [peak_split pos, MulAction.Quotient.smul_mk, smul_eq_mul, ← map_split G f, ← map_inv, ← map_mul, norm_sub_rev,
    QuotientGroup.eq (b := G.mapPoints (adeleMap f) ω.out) |>.2 (by rwa [← map_inv, ← map_mul, Norms.map_mem_rational, ← QuotientGroup.eq, QuotientGroup.out_eq'])] at lip
  refine ⟨_, Finset.mem_image_of_mem _ (a := (⌊s ·⌋₊)) (Fintype.mem_piFinset.2 fun i => Finset.mem_Iic.2 (Nat.floor_mono ?_)), _,
    Set.mul_mem_mul m ⟨fun i => s i - ⌊s i⌋₊, ⟨fun i => Nat.zero_le_self_sub_floor (pos i), fun i => (Nat.self_sub_floor_lt_one _).le⟩, rfl⟩, .trans (congrArg QuotientGroup.mk ?_) e⟩
  · exact (pair_simple (C := C) s i).ge.trans ((le_abs_self _).trans ((le _ i).trans (mul_le_mul_of_nonneg_left ((norm_le_insert' _ _).trans (add_le_add l lip)) pb)))
  simp only [smul_eq_mul, mul_assoc, ← _root_.mul_inv_rev, ← split_add, Pi.add_def, add_sub_cancel]

end ArthurParameters.Change.Cusp
