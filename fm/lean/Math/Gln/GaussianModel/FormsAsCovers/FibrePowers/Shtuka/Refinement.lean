import Gln.GaussianModel.AllRanks.Growth.Tame

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Growth Filter Topology 𝔸 Grand.Far Finset Real
open GaussianFoundations.Integers (constants)
open scoped NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {I : Type} [Fintype I] [Nonempty I] {Y : FarRule L n Unit} {ρ θ ν η δ : ℝ} {𝒞 : Counter Y ρ} {ξ : I → ℝ}
  (F : Factors I Y.sites) {G : Set (FarPoint n)}

theorem eventually_refine (far : 𝒞.IsFar (matrices L)) (slack : 2 ≤ 𝒞.slack) {K} (K0 : 0 < K) (wide : ∀ x ∈ Y.labels, (x.1 : ℝ)⁻¹ ≤ K) (θ0 : 0 < θ)
    (thin : fdeg n * θ ≤ 𝒞.depth / 4 / K) : ∀ᶠ X in atTop, ∀ g (α : Fin n → 𝓞 (Fld n)), Shaped X g → α ≠ 0 → 𝒞.Good (matrices L) 2 ⟨g, intDir α⟩ → ∀ ξ ≥ 0,
    ∀ᶠ p : FPrime (Fld n) in cofinite, ∀ Z > 0, Z ^ n = (p.p : ℕ) * X ^ n → ∃ x : FarPoint n, density x.g = (p.p : ℕ) * density g ∧ Shaped Z x.g ∧ 𝒞.Good (matrices L) 7 x ∧
      dist (red (depthAt L θ (log (X ^ n)) p) (F.far (matrices L) ξ ⟨g, intDir α⟩)) (red _ (F.far (matrices L) ξ x)) ≤ 𝒞.step I := by
  obtain ⟨N, ne, clusters⟩ := far.eventually_refine K0 wide
  filter_upwards [eventually_shaped clusters, eventually_forall_ge_atTop.2 (eventually_shaped far.eventually_low)] with X clusters low g α s nz good ξ ξ0
  choose B near using fun i => clusters g s α good (ξ i) (ξ0 i)
  filter_upwards [FPrime.tendsto_p.eventually_gt_atTop N, s.eventually_refines ne good.linear nz,
    eventually_all.2 fun i => (tendsto_depthAt (L := L) θ0 (log (X ^ n))).eventually_ge_atTop (B i)] with p big refines deep Z Z0 vol
  obtain ⟨M, g', α', r, c, lin, shaped⟩ := refines
  have ⟨_, _, _, _⟩ := And.intro s.pos (And.intro 𝒞.δ_pos (And.intro (density_pos g) (unit_pos I 𝒞.ρ_pos)))
  have v := posDiv_depthAt (L := L) θ0 (log (X ^ n)) p
  replace near (i) := near i r ⟨⟨1, by simp⟩, c.1, c.2.1, c.2.2⟩ big lin (low Z (le_of_pow_le_pow_left₀ (NeZero.ne n) Z0.le (vol ▸ le_mul_of_one_le_left (by positivity) (mod_cast p.p.2.pos))) _
    (shaped Z Z0 vol) (shaped Z Z0 vol).stable _ lin) v (deep i) (depthAt_le (by grw [exp_log (by positivity), ← thin, s.le_density]) p)
  exact ⟨⟨g', intDir α'⟩, c.1 ▸ r.density_eq, shaped Z Z0 vol, (near (Classical.arbitrary I)).1, (F.distAt_le v (fun _ => Y.on_val ..) (fun _ => Y.on_val ..)
    (fun i => by linarith [(good (ξ i)).corank' slack]) 𝒞.ρ_pos fun i => (near i).2).trans (by unfold Counter.step; gcongr; linarith)⟩

theorem eventually_replace (far : 𝒞.IsFar (matrices L)) (ξ0 : 0 ≤ ξ) (slack : 7 + 9 * n ≤ 𝒞.slack) (gen : G ∈ generic (matrices L) n) :
    ∀ᶠ X in atTop, ∀ {Λ} (x : Fin Λ → FarPoint n), (∀ b, Shaped X (x b).g ∧ 𝒞.Good (matrices L) 7 (x b)) → ∃ α : Fin Λ → Fin n → 𝓞 (Fld n),
      (∀ b, α b ≠ 0 ∧ 𝒞.Good (matrices L) 2 ⟨(x b).g, intDir (α b)⟩ ∧ ⟨(x b).g, intDir (α b)⟩ ∈ G) ∧
      rk (univ.inf fun b => F.far (matrices L) ξ ⟨(x b).g, intDir (α b)⟩) ≤ rk (univ.inf fun b => F.far (matrices L) ξ (x b)) + Λ * ((n + 1) * 𝒞.step I) := by
  obtain ⟨K, -, slides⟩ := exists_slides (matrices L) Y
  obtain ⟨D, le⟩ := Finite.exists_le fun i => exp (ξ i)
  filter_upwards [slides 𝒞 far, eventually_shaped (eventually_stableRecedingFilter.1 (eventually_most _ (far.eventually_good.and gen)))] with X slides most Λ x h
  obtain ⟨α, a, b⟩ := exists_replace univ (M := fun b => F.far (matrices L) ξ (x b)) (M' := fun b (α : Fin n → 𝓞 (Fld n)) => F.far (matrices L) ξ ⟨(x b).g, intDir α⟩)
    (P := fun b α => α ≠ 0 ∧ 𝒞.Good (matrices L) 2 ⟨(x b).g, intDir α⟩ ∧ ⟨(x b).g, intDir α⟩ ∈ G) fun b _ Z =>
      ((slides _ (h b).1 F ξ D fun i => ⟨one_le_exp (ξ0 i), le i⟩).exists_int (h b).2 (by norm_num) slack
        ((directions_site_ne (x b).g (one_ne_zero (α := Fin n → ℚ))).and (most _ (h b).1 (h b).1.stable)) Z).imp
          fun _ h => ⟨⟨fun z => h.1.1 (by simp [z, FarPoint.site, intDir]), h.1.2⟩, h.2.2⟩
  exact ⟨α, fun b => a b (mem_univ b), by simpa only [card_fin, Nat.cast_succ] using b⟩

def IsPlain (x : FarPoint n) : Prop := (∃ X, Shaped X x.g) ∧ ∃ α : Fin n → 𝓞 (Fld n), α ≠ 0 ∧ intDir α = x.α

variable {A : (Sht (matrices L) n).Sub Unit} (gives : Y.Gives A) (ne : A ≠ ⊤) (ξ0 : 0 ≤ ξ) (δ0 : 0 < δ) (η0 : 0 < η) (gen : G ∈ generic (matrices L) n)
  (h : ∃ᶠ ζ in atTop, ∀ {Λ} (x : Fin Λ → FarPoint n), (∀ b, x b ∈ G ∧ |log (density (x b).g) - ζ| ≤ δ ∧ IsPlain (x b)) →
    1 - rk (univ.inf fun b => F.far (matrices L) ξ (x b)) ≤ ν + Λ * η)
include gives ne ξ0 δ0 η0 gen h

theorem count_narrow : ∃ G' ∈ generic (matrices L) n, ∀ᶠ X in atTop, ∀ (t Λ) (x : Fin Λ → FarPoint n), (∀ b, (Shaped X (x b).g ∧ x b ∈ G') ∧ log (density (x b).g) ∈ Set.Icc t (t + δ)) →
    1 - rk (univ.inf fun b => F.far (matrices L) ξ (x b)) ≤ ν + η + Λ * (2 * η) := by
  obtain ⟨_, K, -, K1, box⟩ := exists_boxed Y.labels
  obtain ⟨M, counter, big, fine⟩ := ((gives.eventually_counter ne).and <| ((tendsto_id.const_mul_atTop (corank_pos ne)).eventually_ge_atTop ((2 * (7 + 9 * n) + 41) * 1)).and <|
    ((tendsto_const_nhds (x := (2 * n + 4) * (7 + 9 * n + 35) * Growth.unit I ((1 - rk A) * (1 + 1⁻¹)))).div_atTop tendsto_id).eventually_le_const η0).exists
  obtain ⟨𝒞, far, eδ, -, es⟩ := counter 1 le_rfl _ big
  replace fine : (2 * n + 4) * 𝒞.step I ≤ η := fine.trans' (le_of_eq (by rw [Counter.step, eδ, es, id]; ring))
  have := 𝒞.depth_pos
  obtain ⟨θ, θ0, thin⟩ := exists_pos_mul_lt (a := 𝒞.depth / 4 / K) (by positivity) (fdeg n)
  have general := eventually_replace F far ξ0 es.ge gen
  refine ⟨_, far.eventually_good, ?_⟩
  filter_upwards [general, eventually_gt_atTop 0, eventually_refine F far (by linarith [n.cast_nonneg (α := ℝ)]) (one_pos.trans_le K1) (fun x m => (box x m).width) θ0 thin.le]
    with X first X0 refines t Λ x old
  obtain ⟨α, good, h₁⟩ := first x fun b => ⟨(old b).1.1, Counter.Good.mono (old b).1.2 (by norm_num)⟩
  have side : Tendsto (fun p : FPrime (Fld n) => ((p.p : ℕ) * X ^ n) ^ (n : ℝ)⁻¹) cofinite atTop :=
    (tendsto_rpow_atTop (by have := NeZero.pos n; positivity)).comp ((tendsto_natCast_atTop_atTop.comp FPrime.tendsto_p).atTop_mul_const (by positivity))
  obtain ⟨c, large⟩ := ((eventually_cofinite.1 <| (side.eventually general).and <| (eventually_all.2 fun b => refines _ _ (old b).1.1 (good b).1 (good b).2.1 ξ ξ0).and <|
    eventually_loss_lt (FPrime.divisors (matrices L) (embeddingInAlgebraicClosure₂ n)) (stack fun b => F.far (matrices L) ξ ⟨(x b).g, intDir (α b)⟩) (diag _ L) η0
      (by positivity : 0 < θ * exp (log (X ^ n)) * log 2)).image fun p => log (p.p : ℕ)).bddAbove
  obtain ⟨ζ, count, high, pos⟩ := (h.and_eventually ((tendsto_atTop_add_const_right _ (-t - δ) tendsto_id).eventually
    ((eventually_gt_atTop c).and ((FPrime.tendsto_sum (F := Fld n) δ0.le).eventually_const_lt δ0)))).exists
  obtain ⟨p, mem⟩ := nonempty_of_sum_ne_zero pos.ne'
  rw [FPrime.mem_window, id] at mem
  obtain ⟨second, refines, loss⟩ := not_not.1 fun bad => (high.trans_le mem.1).not_ge (large ⟨p, bad, rfl⟩)
  have p0 := p.p.2.pos
  choose y dens shaped good' near using fun b => refines b (((p.p : ℕ) * X ^ n) ^ (n : ℝ)⁻¹) (by positivity) (rpow_inv_natCast_pow (by positivity) (NeZero.ne n))
  obtain ⟨β, new, h₂⟩ := second y fun b => ⟨shaped b, good' b⟩
  have h₃ := count (fun b => ⟨(y b).g, intDir (β b)⟩) fun b => ⟨(new b).2.2, by
    rw [dens, log_mul (by positivity) (density_pos _).ne', abs_le]; constructor <;> linarith only [mem.1, mem.2, (old b).2.1, (old b).2.2], ⟨_, shaped b⟩, _, (new b).1, rfl⟩
  have h₄ := (exc_nonneg ..).trans (rankExcess_red_inf_le near ⊤)
  replace loss : (red (depthAt L θ (log (X ^ n)) p)).loss _ _ < η := loss _ (by gcongr; exact mod_cast p.p.2.two_le)
  rw [top_inf_eq] at h₄
  linarith only [h₁, h₂, h₃, h₄, loss, mul_le_mul_of_nonneg_left fine Λ.cast_nonneg]

theorem counts_of_frequently : F.Counts (matrices L) ξ ((⌊δ⁻¹⌋₊ + 1) * (ν + η)) (2 * η) := by
  obtain ⟨G, m, count⟩ := count_narrow F gives ne ξ0 δ0 η0 gen h
  refine ⟨G, m, fun Λ => count.mono fun X count x h => ?_⟩
  have mem b : log (density (x b).g) - log (X ^ n) ∈ Set.Icc 0 1 := by
    have ⟨X1, _, lo, hi, _, _⟩ := (h b).1
    refine ⟨sub_nonneg.2 (by gcongr), ?_⟩
    grw [log_le_log (density_pos _) hi, log_mul two_ne_zero (by positivity)]; linarith [log_le_sub_one_of_pos two_pos]
  let c b := ⌊(log (density (x b).g) - log (X ^ n)) / δ⌋₊
  have into b : c b ∈ range (⌊δ⁻¹⌋₊ + 1) := mem_range_succ_iff.2 (Nat.floor_le_floor (by grw [(mem b).2, one_div]))
  have each i : 1 - rk (Finset.inf {b | c b = i} fun b => F.far (matrices L) ξ (x b)) ≤ ν + η + #{b | c b = i} * (2 * η) := by
    refine le_trans ?_ (count (log (X ^ n) + i * δ) _ (x <| (Finset.equivFin {b | c b = i}).symm ·) fun b => ⟨h _, ?_⟩)
    · exact sub_le_sub_left (rk_mono (Finset.le_inf fun b m => inf_le_of_le (mem_univ (Finset.equivFin _ ⟨b, m⟩)) (by simp))) _
    obtain ⟨b, m⟩ := (Finset.equivFin {b | c b = i}).symm b
    have := (Nat.floor_eq_iff (div_nonneg (mem b).1 δ0.le)).1 (mem_filter.1 m).2
    rw [le_div_iff₀ δ0, div_lt_iff₀ δ0] at this
    constructor <;> linarith only [this]
  grw [← rk_mono (show (range (⌊δ⁻¹⌋₊ + 1)).inf (fun i => Finset.inf {b | c b = i} fun b => F.far (matrices L) ξ (x b)) ≤ univ.inf fun b => F.far (matrices L) ξ (x b) from
    Finset.le_inf fun b _ => inf_le_of_le (into b) (inf_le (by simp))), corank_finsetInf, sum_le_sum fun i _ => each i, sum_add_distrib, ← sum_mul, ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise fun b _ => into b]
  simp only [sum_const, card_range, card_fin, nsmul_eq_mul, Nat.cast_succ, le_rfl]

end FormsAsCovers.Powers.Shtuka
