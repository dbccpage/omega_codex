import Gln.GaussianModel.AllRanks.Growth.ReductionModPrime
import Gln.GaussianModel.AllRanks.Growth.Pencil
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameLimit
import Gln.GaussianModel.AllRanks.Heights.Pencil.ResidueField

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois RankTwoForms.Planes Filter Topology 𝔸 Finset Lin.Sub
open Maass hiding Frame
open Far hiding res
open Mirror (res lineMass)
open scoped Pointwise

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N : ℕ} {p : Nat.Primes} {Λ : Type} {ε M : ℝ}

def Parallel (f : Λ → (Fin n → ZMod p) → ℝ) (π : Fin n → ZMod p) (ε M : ℝ) : Prop := ∃ φ : Λ → ZMod p → ℝ, 0 ≤ φ ∧
  (∀ l, (∀ j, φ l j ≤ f l (j • π)) ∧ ∑ j, φ l j + ε ≤ M) ∧ ∀ x, ∃ b, ∀ l, (∀ j, φ l j ≤ f l ((j + b) • π + x)) ∧ ∑ j : ZMod p, f l (j • π + x) ≤ ∑ j, φ l j + ε

theorem eventually_shift_lt {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] (ψ : CompactlySupportedContinuousMap A ℝ) (pos : 0 < ε) :
    ∀ᶠ v in 𝓝 0, ∀ u, |ψ (u + v) - ψ u| < ε := by
  let _ := IsTopologicalAddGroup.rightUniformSpace A
  obtain ⟨V, m, h⟩ := ψ.hasCompactSupport.uniformContinuous_of_continuous ψ.continuous (Metric.dist_mem_uniformity pos)
  exact mem_of_superset m fun v k u => (abs_sub_comm ..).trans_lt (@h (u, u + v) (by simpa))

theorem Crosses.parallel {ψ : Λ → ContinuousProfile n} {G g α U S δ} {π : Fin n → ZMod p} (c : Crosses N G g α π) (level : ∀ l, HasLevel N (ψ l)) (unit : (N : ZMod p) ≠ 0) (δ0 : 0 < δ)
    (zero : 0 ∈ U) (dense : ∀ v, ∃ t, address g t - v ∈ U ∩ finite ⁻¹' (lattice (Fin n) 1 : Set (Fin n → 𝔸f)))
    (near : ∀ v ∈ U, ∀ l, vectors g ((ψ l).shift v) ⊆ S ∧ ∀ u, |ψ l (u + v) - ψ l u| < δ) (card : #S * (2 * δ) ≤ ε) (deg : ∀ l, Far.degree g (ψ l) * density g + ε ≤ M) :
    Parallel (fun l => order N G (ψ l)) π ε M := by
  have sub (l) : vectors g (ψ l) ⊆ S := fun t h => (near 0 zero l).1 (by simpa using h)
  refine ⟨fun l j => ∑ t ∈ S with res p α t = j, max (ψ l (address g t) - δ) 0, fun _ _ => sum_nonneg fun _ _ => le_max_right .., fun l => ⟨fun j => ?_, ?_⟩, fun x => ?_⟩
  · simp only [c.order_eq (level l) unit (sub l)]; gcongr; linarith
  · grw [sum_fiberwise, ← deg l, Far.degree, div_mul_cancel₀ _ (density_pos g).ne', sum_subset (sub l) (by simp +contextual)]; gcongr; linarith
  obtain ⟨b, v, m, h⟩ := c.exists_shift dense (fun z => unit (by simp [z])) x
  refine ⟨b, fun l => ?_⟩
  obtain ⟨sub, near⟩ := near v m l
  rw [← Equiv.sum_comp (.addRight b)]
  simp only [Equiv.coe_addRight, (h _ (level l)).2, c.order_eq (h _ (level l)).1 unit sub, sum_fiberwise, ContinuousProfile.shift_apply]
  refine ⟨fun j => by gcongr with t; linarith [abs_lt.1 (near (address g t))], (sum_le_sum (g := fun t => max (ψ l (address g t) - δ) 0 + 2 * δ) fun t _ => ?_).trans ?_⟩
  · exact max_le (by linarith [abs_lt.1 (near (address g t)), le_max_left (ψ l (address g t) - δ) 0]) (by positivity)
  · grw [sum_add_distrib, sum_const, nsmul_eq_mul, card]

theorem exists_parallel [Finite Λ] (ψ : Λ → ContinuousProfile n) (level : ∀ l, HasLevel N (ψ l)) : ∃ M : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ g in recedingFilter n, ∀ {p : Nat.Primes} {G α}
    {π : Fin n → ZMod p}, Crosses N G g α π → (N : ZMod p) ≠ 0 → Parallel (fun l => order N G (ψ l)) π (ε * density g) (M * density g) := by
  obtain ⟨U, compact, nhd⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  have big := (isCompact_iUnion fun l => (ψ l).hasCompactSupport.isCompact).add compact.neg
  obtain ⟨D, card⟩ := Mirror.exists_card_le big
  obtain ⟨B, le⟩ := (eventually_all.2 fun l => eventually_gt_atTop (∫ u, max (ψ l u) 0)).exists
  refine ⟨B + 1, fun ε ⟨e0, e1⟩ => ?_⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e0 (2 * D)
  have near := inter_mem nhd (eventually_all.2 fun l => eventually_shift_lt (ψ l) δ0)
  filter_upwards [card, eventually_all.2 fun l => (tendsto_degree (ψ l)).eventually_le_const (le l),
    eventually_dense (inter_mem near (((isOpen_lattice (ι := Fin n) one_ne_zero).preimage continuous_finite).mem_nhds (by simp)))] with g card deg dense p G α π c unit
  have r0 := density_pos g
  exact c.parallel (S := (finite_address g big).toFinset) level unit δ0 (mem_of_mem_nhds near) dense (fun v m l => ⟨fun t h => (Set.Finite.mem_toFinset _).2
    ⟨address g t + v, Set.mem_iUnion.2 ⟨l, subset_tsupport _ (mem_vectors.1 h)⟩, -v, Set.neg_mem_neg.2 m.1, add_neg_cancel_right ..⟩, m.2 l⟩)
    (by grw [(div_le_iff₀ r0).1 card, ← small]; linarith) fun l => by grw [deg l, e1, add_mul]

theorem distAt_relImage_le {k : Lin} [Tensor k] {V : L.Div} (v : PosDiv V) (j : SitedFieldEmbedding k L) (neutral : IsNeutral j) {R : k.Sub (Fin n ⊕ Unit)} {K : L.Sub Unit}
    (i : Indep (j (R.comap .inl)) K) (K' : k.Sub Unit) : distAt V ((j R).relImage (K.pow _)) (j (R.relImage (K'.pow _))) ≤
      2 * (n * dist (red V K) (red V (j K'))) + (rk (R.relImage (Lin.Sub.pow _ K')) - rk ((j R).relImage (K.pow _))) := by
  have loss := relLoss_red_le (neutral R) V (K.pow _)
  have rank := (abs_le.1 (abs_rk_sub_le ((red V (j R)).relImage (red V (K.pow _))) (red V (j (R.relImage (K'.pow _)))))).2
  have near : dist ((red V (j R)).relImage (red V (K.pow _))) (red V (j (R.relImage (K'.pow _)))) ≤ n * dist (red V K) (red V (j K')) := by
    rw [Hom.map_relImage, show red V ((j R).relImage _) = _ from (redNeutral V).map_relImage (neutral R) (neutral _)]
    exact (dist_relImage ..).trans (by simp)
  have zero := congr(rk $(red_inf_pow (V := V) i))
  rw [← Lax.map_pow, inf_comm, inf_comm (red V _), Hom.map_comap] at zero
  rw [rk_relImage, ← red_map _ (neutral R), ← red_comap _ (neutral R), ← red_comap _ (neutral R)] at rank
  simp only [Spec.relLoss, Spec.loss, Spec.rk_eq, Emb.rk_eq] at loss rank zero
  rw [distAt_eq v, rk_relImage (R := j R)]
  linarith [dist_triangle (red V ((j R).relImage (K.pow _))) ((red V (j R)).relImage (red V (K.pow _))) (red V (j (R.relImage (K'.pow _))))]

variable {𝕜 : Residue W p}

theorem dist_residueOrderPolys_le {Q : Width (deepScale τ p)} [Q.Linear] (F : 𝕜.ordinary.Frame Q) {o o' : ZMod p → ℝ} (l : o ≤ o') (w) :
    dist (F.residueOrderPolys w o) (F.residueOrderPolys w o') ≤ ∑ j, o' j - ∑ j, o j :=
  (F.dist_model_le (fun _ _ => .nat _) ..).trans_eq (by simp [abs_of_nonpos (sub_nonpos.2 (l _))])

theorem exists_member {Q : Width (deepScale τ p)} [Q.Linear] (F : 𝕜.ordinary.Frame Q) (pos : 0 < Q.scale) {f : Λ → (Fin n → ZMod p) → ℝ} {κ u a ε' M' : ℝ} {m M : ℕ}
    (f0 : 0 ≤ f) (le : ∀ l x, f l x ≤ κ) (u0 : 0 < u) (κu : κ ≤ u) (a0 : 0 < a) (thin : a < ε * Q.scale) (two : 2 ≤ m) (wide : 2 * (p : ℕ) * (κ / u) * Q.scale < m * a)
    (M0 : 0 < M) (lε : ε' ≤ ε * u) (lM : M' ≤ M * u) (v : Λ → ℝ) (π e) {c₀ : ZMod p} (start : Parallel f (π + c₀ • e) ε' M') :
    ∃ Z : Λ → 𝕜.line.Ω.Sub Unit, (∀ l, HasSize (Z l) (M * (m * a)) 0) ∧ ∀ c : ZMod p, Parallel f (π + c • e) ε' M' → ∃ T,
      Akin (3 * ε) (fun l => F.residueOrderPolys (v l) fun j => f l (j • (π + c • e)) / u) T ∧ ∀ l, distAt ((ε * a / (2 * M)) • 𝕜.line.div c) (Z l) (𝕜.line.emb (T l)) ≤ 6 * ε := by
  have e0 := pos_of_mul_pos_left (a0.trans thin) pos.le
  have m1 : (m : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one m
  have scale := 𝕜.frames.scale_width (l := m * a) (by positivity)
  let F' := 𝕜.frames.frame (m * a)
  let o l (x : ZMod p × ZMod p) := f l (x.1 • π + x.2 • e) / u
  have row (l c j k) : o l (j, k + c * j) = f l (j • (π + c • e) + k • e) / u := by simp only [o]; congr 2; module
  have mass {c : ZMod p} {l b} (h : ∀ x, ∑ j : ZMod p, f l (j • (π + c • e) + x) ≤ b) : lineMass (o l) ≤ b / u := by
    rw [lineMass, Fintype.sum_prod_type, sum_congr rfl fun j _ => (Equiv.sum_comp (.addRight (c * j)) _).symm, sum_comm, div_le_iff₀' (mod_cast p.2.pos)]
    simp only [Equiv.coe_addRight, row, ← sum_div]
    grw [sum_le_sum fun k _ => h _]; simp [mul_div_assoc]
  obtain ⟨R, off, rank, near⟩ := Mirror.exists_lang_off (n := m * M) (o := o) F' F pos two (wide.trans_eq scale.symm) e0.le v (fun l _ => div_nonneg (f0 l _) u0.le)
    (fun l _ => div_le_div_of_nonneg_right (le l _) u0.le) fun l => by
      obtain ⟨φ, -, b, h⟩ := start
      grw [mass fun x => ((h x).choose_spec l).2.trans ((b l).2.trans lM), mul_div_cancel_right₀ _ u0.ne', Nat.cast_mul]
  obtain ⟨K, mem⟩ := 𝕜.exists_member F' (by rw [scale]; positivity) 1 (by positivity : 0 ≤ (m : ℝ)⁻¹)
  have cell (c : ZMod p) : F'.kernel Unit 1 c.val (m : ℝ)⁻¹ = F'.residueOrderPolys 1 (Pi.single c (m : ℝ)⁻¹) := by
    rw [Ordinary.Frame.residueOrderPolys, ← F'.model_subset (subset_univ {c}) (by simp +contextual), F'.model_eq_finsetInf (fun _ _ => .nat _) (by simp)]; simp [Acts.kernel]
  have cell0 (c : ZMod p) : 0 ≤ (Pi.single c (m : ℝ)⁻¹ : ZMod p → ℝ) := Pi.single_nonneg.2 (by positivity)
  simp only [cell, scale] at mem
  refine ⟨fun l => (𝕜.line.emb (R l)).relImage (K.pow _), fun l => ((HasSize.of_neutral (𝕜.line.neutral _)).relImage (.of_height_le₂ (Bdl.pow mem.bdl) le_rfl)).mono
    (by grw [ht_pow mem.bdl, mem.ht_le]; simp; exact le_of_eq (by field_simp)) (by simp), fun c ⟨φ, φ0, low, h⟩ => ?_⟩
  choose b h using h
  obtain ⟨U, bij, near⟩ := near (Pi.single c (m : ℝ)⁻¹) (fun k => b (k • e)) (cell0 c) (by simpa) fun c' => thin.trans_le' (by
    rw [scale, Pi.single_apply]; split; exacts [le_of_eq (by field_simp), by simpa using a0.le])
  have total (l) : lineMass (o l) ≤ ∑ j, φ l j / u + ε := (mass fun x => (h x l).2).trans (by grw [lε, add_div, sum_div, mul_div_cancel_right₀ _ u0.ne'])
  replace near (l) : dist (U.image ((R l).relImage ((F'.residueOrderPolys 1 (Pi.single c (m : ℝ)⁻¹)).pow _))) (F.residueOrderPolys (v l) (φ l · / u)) ≤ 2 * ε := by
    refine (near l _ (fun j => div_nonneg (φ0 l j) u0.le) (fun j => (div_le_one u0).2 (((low l).1 j).trans ((le l _).trans κu))) fun k j c' pos => ?_).trans ?_
    · obtain rfl : c' = c := by_contra fun ne => by simp [ne] at pos
      rw [row]; exact div_le_div_of_nonneg_right ((h _ l).1 j) u0.le
    · rw [Fintype.sum_pi_single', mul_right_comm, mul_inv_cancel₀ (by positivity), sub_self, abs_zero]
      linarith [max_le (show 1 * lineMass (o l) - ∑ j, φ l j / u ≤ ε by linarith [total l]) e0.le]
  refine ⟨fun l => (R l).relImage ((F'.residueOrderPolys 1 (Pi.single c (m : ℝ)⁻¹)).pow _), 
    ((Akin.of_dist (ε := 3 * ε) fun l => ?_).trans ⟨(Alike.image bij _).le, (Alike.image bij _).ge⟩).mono (by simp), fun l => ?_⟩
  · have := (h 0 l).2
    simp only [add_zero] at this
    grw [dist_comm, dist_triangle _ (F.residueOrderPolys (v l) (φ l · / u)), near, dist_residueOrderPolys_le F fun j => div_le_div_of_nonneg_right ((low l).1 j) u0.le, ← sum_div, ← sum_div, this, lε]
    exact le_of_eq (by field_simp; ring)
  have d := mem.dist_le c (θ := ε * a / (2 * M)) (by positivity)
  have V := 𝕜.line.posDiv c (θ := ε * a / (2 * M)) (by positivity)
  replace rank := rank l 𝕜.line.emb K mem.on
  replace near := (abs_le.1 ((abs_rk_sub_le ..).trans (near l))).2
  rw [mem.rk_eq c, F'.rk_residueOrderPolys (cell0 c), Fintype.sum_pi_single', min_self, max_eq_left (sub_nonneg.2 m1), sub_sub_cancel, mul_right_comm, mul_inv_cancel₀ (by positivity)] at rank
  rw [Lin.Map.rk_image_eq _ _ bij.injective, F.rk_residueOrderPolys fun j => div_nonneg (φ0 l j) u0.le] at near
  refine (distAt_relImage_le V 𝕜.line.emb (fun _ _ => 𝕜.line.neutral) (Indep.symm ⟨_, mem.on, 𝕜.line.emb.on (off l)⟩) _).trans ?_
  grw [d, show ((m * M : ℕ) : ℝ) * (2 / (m * a) * (ε * a / (2 * M))) = ε by push_cast; field_simp]
  have ⟨_, _⟩ := And.intro (total l) (rk_nonneg ((𝕜.line.emb (R l)).relImage (K.pow _)))
  grind

variable (𝕜) in
def family (N : ℕ) (G : GL (Fin n) 𝔸) (r s : ℝ) (π : Fin n → ZMod p) : FarModel 𝕜.k n :=
  fun w l => (𝕜.frames.frame (w * (s * r))).residueOrderPolys (l.2 / w) fun j => order N G l.1 (j • π) / (w * r)

theorem Crosses.family_eq {G g α} {π : Fin n → ZMod p} (c : Crosses N G g α π) (unit : (N : ZMod p) ≠ 0) {l : Cond n} (h : HasLevel N l.1) {s} (pos : 0 < s) (w) :
    family 𝕜 N G (density g) s π w l = 𝕜.farModel g α s w l := by
  have ⟨_, _⟩ := And.intro w.2 (density_pos g)
  rw [Residue.farModel, Ordinary.Frame.model_eq_residueOrderPolys (a := res p α) _ (by rw [𝕜.frames.scale_width] <;> positivity) fun _ _ => by simp [Residue.Has], family]
  congr! 2 with j
  rw [c.order_eq h unit Subset.rfl, sum_div]; congr! 1; rw [← max_div_div_right (by positivity), zero_div]

theorem isPencil_family (s : Finset (Pos × Cond n)) {G : GL (Fin n) 𝔸} {K κ r t D M' : ℝ} {M : ℕ} (K0 : 0 < K) (wide : ∀ x ∈ s, (x.1 : ℝ)⁻¹ ≤ K) (κ0 : 0 ≤ κ)
    (le : ∀ x ∈ s, ∀ y : Fin n → ZMod p, order N G x.2.1 y ≤ κ) (r0 : 0 < r) (big : κ * K ≤ r) (range : t ∈ Set.Icc 1 D) (e0 : 0 < ε) (M0 : 0 < M) (lM : M' * K ≤ M)
    (π e : Fin n → ZMod p) {C : Set (ZMod p)} (ne : C.Nonempty) (h : ∀ c ∈ C, Parallel (fun x : s => order N G x.1.2.1) (π + c • e) (ε / K * r) (M' * r)) :
    letI a := ε * r / (2 * K)
    IsPencil 𝕜.line s (6 * ε) (ε * a / (2 * M)) (M * (2 * (p : ℕ) * κ * D + 2 * a)) C fun c => family 𝕜 N G r t (π + c • e) := by
  classical
  obtain ⟨c₀, m₀⟩ := ne
  have ⟨t1, D1⟩ := And.intro range.1 (range.1.trans range.2)
  have a0 : 0 < ε * r / (2 * K) := by positivity
  have key (w : Pos) : ∃ Z : Cond n → 𝕜.line.Ω.Sub Unit, (∀ l, (w, l) ∈ s → HasSize (Z l) (M * (2 * (p : ℕ) * κ * D + 2 * (ε * r / (2 * K)))) 0) ∧ ∀ c ∈ C,
      ∃ T : Cond n → 𝕜.k.Sub Unit, Akin (6 * ε) (fun l : {l // (w, l) ∈ s} => family 𝕜 N G r t (π + c • e) w l) (T ·) ∧
        ∀ l, (w, l) ∈ s → distAt ((ε * (ε * r / (2 * K)) / (2 * M)) • 𝕜.line.div c) (Z l) (𝕜.line.emb (T l)) ≤ 6 * ε := by
    by_cases! none : ∀ l, (w, l) ∉ s
    · exact ⟨⊥, by simp [none], fun c _ => ⟨family 𝕜 N G r t (π + c • e) w, .of_dist fun l => (none l l.2).elim, by simp [none]⟩⟩
    obtain ⟨l₀, some⟩ := none
    have ⟨w0, lw⟩ := And.intro w.2 (inv_le_of_inv_le₀ w.2 (wide _ some))
    have scale := 𝕜.frames.scale_width (l := w * (t * r)) (by positivity)
    obtain ⟨Z, size, near⟩ := exists_member (𝕜.frames.frame (w * (t * r))) (ε := ε) (u := w * r) (m := ⌊2 * (p : ℕ) * κ * D / (ε * r / (2 * K))⌋₊ + 2) (by rw [scale]; positivity)
      (fun _ => order_nonneg _ _ _) (fun x : s => le x x.2) (by positivity) (by grw [← lw, ← big]; exact le_of_eq (by field_simp)) a0
      (by grw [scale, ← lw, ← t1]; field_simp; norm_num) (by omega) (by
        rw [scale, show 2 * (p : ℕ) * (κ / (w * r)) * (w * (t * r)) = 2 * (p : ℕ) * κ * t by field_simp]
        grw [range.2, ← div_lt_iff₀ a0]; push_cast; exact (Nat.lt_floor_add_one _).trans (by simp)) M0
      (by grw [← lw]; exact le_of_eq (by ring)) (by grw [← lw, ← lM]; exact le_of_eq (by field_simp)) (fun x => x.1.2.2 / w) π e (h c₀ m₀)
    let i (l) : s := if m : (w, l) ∈ s then ⟨_, m⟩ else ⟨_, some⟩
    refine ⟨fun l => Z (i l), fun l _ => (size _).mono (by push_cast; grw [Nat.floor_le (by positivity), add_mul, div_mul_cancel₀ _ a0.ne']) le_rfl, fun c m => ?_⟩
    obtain ⟨T, akin, d⟩ := near c (h c m)
    refine ⟨fun l => T (i l), ?_, fun l _ => d _⟩
    have eq (l : {l // (w, l) ∈ s}) : (i l).1 = (w, l.1) := by simp [i, l.2]
    simpa only [eq, family] using (akin.comp fun l : {l // (w, l) ∈ s} => i l).mono (by linarith : 3 * ε ≤ 6 * ε)
  choose Z size near using key
  refine ⟨Z, fun x => size x.1 x.2, fun c m => ?_⟩
  choose T akin d using fun w => near w c m
  exact ⟨T, fun w => ⟨(akin w).le, (akin w).ge⟩, fun x => d x.1 x.2⟩

end Grand.Growth
