import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.PartitionAndTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.LatticeSumSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.PowerNorm

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.SubgroupCharts
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pc1_q (n : ℕ) (z : ℤ_[p]) : ℤ_[p] := by
  classical
  exact if h : (p : ℤ_[p]) ^ n ∣ z then Classical.choose h else 0

theorem pc1_q_spec {n : ℕ} {z : ℤ_[p]} (h : ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    z = (p : ℤ_[p]) ^ n * pc1_q n z := by
  have hd : (p : ℤ_[p]) ^ n ∣ z :=
    Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow z n).1 h)
  unfold pc1_q
  rw [dif_pos hd]
  exact Classical.choose_spec hd

theorem pc1_q_norm {n : ℕ} {z : ℤ_[p]} (h : ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    ‖z‖ = (p : ℝ) ^ (-(n : ℤ)) * ‖pc1_q n z‖ := by
  conv_lhs => rw [pc1_q_spec h]
  rw [norm_mul, PadicInt.norm_p_pow]

theorem pc1_zmod_zero (m : ℕ) (q : ℤ_[p]) :
    PadicInt.toZModPow m q = 0 ↔ ‖q‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have := AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_sub_le_iff (p := p) q 0 m
  rw [sub_zero, map_zero] at this
  exact this.symm

theorem pc1_zmod_eq (m : ℕ) (q q' : ℤ_[p]) (h : PadicInt.toZModPow m q = PadicInt.toZModPow m q') :
    ‖q - q'‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
  (AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_sub_le_iff (p := p) q q' m).2 h

variable {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {Ψ : Module.End ℤ_[p] (Lat p ι)}
  {s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]} {k C₀ : ℕ}

abbrev pc1_eta (Ψ : Module.End ℤ_[p] (Lat p ι)) (k : ℕ) (a : ℕ × ℕ) (y : Lat p ι) : Lat p ι :=
  (1 + (p : ℤ_[p]) ^ k) ^ a.1 • (Ψ ^ a.2) y

theorem mem_slice_zero_of_mem_slice {m : ℕ} {y₀ : ℤ_[p]} {z : Lat p ι} (h : z ∈ SL p s s'' k C₀ m y₀) :
    z ∈ SL p s s'' k C₀ 0 y₀ :=
  ⟨h.1.trans (zpow_le (by push_cast; omega)), h.2.trans (zpow_le (by push_cast; omega))⟩

theorem mem_slice_iff_toZModPow_eq_zero {y₀ : ℤ_[p]} {z : Lat p ι} (hz : z ∈ SL p s s'' k C₀ 0 y₀) (m : ℕ) :
    z ∈ SL p s s'' k C₀ m y₀ ↔ PadicInt.toZModPow m (pc1_q k (s z - 1)) = 0 ∧
      PadicInt.toZModPow m (pc1_q C₀ (s'' z - y₀)) = 0 := by
  rw [pc1_SL0] at hz
  obtain ⟨h1, h2⟩ := hz
  rw [pc1_zmod_zero, pc1_zmod_zero]
  show (‖s z - 1‖ ≤ _ ∧ ‖s'' z - y₀‖ ≤ _) ↔ _
  rw [prime_zpow_neg_add, prime_zpow_neg_add, pc1_q_norm h1, pc1_q_norm h2]
  have pk := prime_zpow_pos (p := p) (-(k : ℤ))
  have pC := prime_zpow_pos (p := p) (-(C₀ : ℤ))
  constructor
  · rintro ⟨a, b⟩
    exact ⟨le_of_mul_le_mul_left a pk, le_of_mul_le_mul_left b pC⟩
  · rintro ⟨a, b⟩
    exact ⟨mul_le_mul_of_nonneg_left a pk.le, mul_le_mul_of_nonneg_left b pC.le⟩

theorem pc1_part (hP : NormOneAddPowPowSubOne p) (hD : LatticePassData p μ Ψ s s'' k C₀) (y₀ : ℤ_[p]) (m : ℕ)
    (x₀ y : Lat p ι) (hy : y ∈ SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x₀) :
    ∃ a ∈ Finset.range (p ^ m) ×ˢ Finset.range (p ^ m),
      pc1_eta Ψ k a y ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x₀ ∧
      ∀ a' ∈ Finset.range (p ^ m) ×ˢ Finset.range (p ^ m),
        pc1_eta Ψ k a' y ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x₀ → a' = a := by
  classical
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set S := Finset.range (p ^ m) ×ˢ Finset.range (p ^ m) with hS
  have hZ : ∀ a : ℕ × ℕ, pc1_eta Ψ k a y ∈ SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x₀ :=
    fun a => (pc1_Z_iff hP hD y₀ x₀ y a.1 a.2).2 hy
  have hz : ∀ a : ℕ × ℕ, ‖s (pc1_eta Ψ k a y) - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧
      ‖s'' (pc1_eta Ψ k a y) - y₀‖ ≤ (p : ℝ) ^ (-(C₀ : ℤ)) := fun a => by
    have := (hZ a).1; rw [pc1_SL0] at this; exact this
  have hyU : y ∈ FormCongruentOneSet p s k := by
    have := hy.1; rw [pc1_SL0] at this; exact this.1
  let Φ : ℕ × ℕ → ZMod (p ^ m) × ZMod (p ^ m) := fun a =>
    (PadicInt.toZModPow m (pc1_q k (s (pc1_eta Ψ k a y) - 1)),
     PadicInt.toZModPow m (pc1_q C₀ (s'' (pc1_eta Ψ k a y) - y₀)))
  have hmem : ∀ a, pc1_eta Ψ k a y ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x₀ ↔ Φ a = 0 := by
    intro a
    constructor
    · rintro ⟨h1, -⟩
      obtain ⟨e1, e2⟩ := (mem_slice_iff_toZModPow_eq_zero (hZ a).1 m).1 h1
      exact Prod.ext e1 e2
    · intro h
      have hh := Prod.ext_iff.1 h
      exact ⟨(mem_slice_iff_toZModPow_eq_zero (hZ a).1 m).2 ⟨hh.1, hh.2⟩, (hZ a).2⟩
  have pk := prime_zpow_pos (p := p) (-(k : ℤ))
  have pC := prime_zpow_pos (p := p) (-(C₀ : ℤ))
  have hinj : ∀ a ∈ S, ∀ a' ∈ S, Φ a = Φ a' → a = a' := by
    intro a ha a' ha' h
    have hh := Prod.ext_iff.1 h
    have h1 := pc1_zmod_eq m _ _ hh.1
    have h2 := pc1_zmod_eq m _ _ hh.2
    have E1 : s (pc1_eta Ψ k a y) - s (pc1_eta Ψ k a' y) =
        (p : ℤ_[p]) ^ k * (pc1_q k (s (pc1_eta Ψ k a y) - 1) - pc1_q k (s (pc1_eta Ψ k a' y) - 1)) := by
      rw [mul_sub, ← pc1_q_spec (hz a).1, ← pc1_q_spec (hz a').1]; ring
    have E2 : s'' (pc1_eta Ψ k a y) - s'' (pc1_eta Ψ k a' y) =
        (p : ℤ_[p]) ^ C₀ * (pc1_q C₀ (s'' (pc1_eta Ψ k a y) - y₀) -
          pc1_q C₀ (s'' (pc1_eta Ψ k a' y) - y₀)) := by
      rw [mul_sub, ← pc1_q_spec (hz a).2, ← pc1_q_spec (hz a').2]; ring
    have n1 : ‖s (pc1_eta Ψ k a y) - s (pc1_eta Ψ k a' y)‖ ≤
        (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (-(m : ℤ)) := by
      rw [E1, norm_mul, PadicInt.norm_p_pow]; exact mul_le_mul_of_nonneg_left h1 pk.le
    have n2 : ‖s'' (pc1_eta Ψ k a y) - s'' (pc1_eta Ψ k a' y)‖ ≤
        (p : ℝ) ^ (-(C₀ : ℤ)) * (p : ℝ) ^ (-(m : ℤ)) := by
      rw [E2, norm_mul, PadicInt.norm_p_pow]; exact mul_le_mul_of_nonneg_left h2 pC.le
    obtain ⟨i1, i2⟩ := pc1_inj hP hD hyU m a.1 a'.1 a.2 a'.2 n1 n2
    rw [hS, Finset.mem_product, Finset.mem_range, Finset.mem_range] at ha ha'
    have z0 : ∀ j : ℕ, ‖(j : ℤ_[p]) - j‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := fun j => by
      rw [sub_self, norm_zero]; exact (prime_zpow_pos _).le
    exact Prod.ext (nat_unique ha.1 ha'.1 (z0 _) i1) (nat_unique ha.2 ha'.2 (z0 _) i2)
  have hcard : (S.image Φ).card = S.card :=
    Finset.card_image_of_injOn (by intro a ha a' ha' h; exact hinj a ha a' ha' h)
  have huniv : S.image Φ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard, hS, Finset.card_product, Finset.card_range, Fintype.card_prod, ZMod.card]
  have h0 : (0 : ZMod (p ^ m) × ZMod (p ^ m)) ∈ S.image Φ := by
    rw [huniv]; exact Finset.mem_univ _
  obtain ⟨a, ha, hΦ⟩ := Finset.mem_image.1 h0
  exact ⟨a, ha, (hmem a).2 hΦ, fun a' ha' h' => hinj a' ha' a ha (((hmem a').1 h').trans hΦ.symm)⟩

theorem smul_mem_slice_inter_cell_iff (hP : NormOneAddPowPowSubOne p) (hD : LatticePassData p μ Ψ s s'' k C₀) (m : ℕ) (y₀ : ℤ_[p])
    (x₀ y : Lat p ι) :
    (1 + (p : ℤ_[p]) ^ k) ^ p ^ m • y ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x₀ ↔
      y ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x₀ := by
  have hk : 2 ≤ k := by have := hD.2.2.2.1; have := hD.2.2.2.2.1; omega
  have hCk : C₀ ≤ k := by have := hD.2.2.2.2.1; omega
  set c := (1 + (p : ℤ_[p]) ^ k) ^ p ^ m
  have hc : ‖c - 1‖ = (p : ℝ) ^ (-((k + m : ℕ) : ℤ)) := by
    rw [hP k (p ^ m) hk, prime_zpow_neg_add, mul_comm]
    congr 1
    push_cast
    exact PadicInt.norm_p_pow m
  have B := prime_zpow_pos (p := p) (-((k + m : ℕ) : ℤ))
  have bound : ∀ z : ℤ_[p], ‖c * z - z‖ ≤ (p : ℝ) ^ (-((k + m : ℕ) : ℤ)) := fun z => by
    rw [show c * z - z = (c - 1) * z by ring, norm_mul, hc]
    calc _ ≤ (p : ℝ) ^ (-((k + m : ℕ) : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) B.le
      _ = _ := mul_one _
  have d1 : ‖s (c • y) - s y‖ ≤ (p : ℝ) ^ (-((k + m : ℕ) : ℤ)) := by
    rw [map_smul, smul_eq_mul]; exact bound _
  have d2 : ‖s'' (c • y) - s'' y‖ ≤ (p : ℝ) ^ (-((C₀ + m : ℕ) : ℤ)) := by
    rw [map_smul, smul_eq_mul]; exact (bound _).trans (zpow_le (by push_cast; omega))
  have d3 : ∀ i, ‖(c • y) i - y i‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul]; exact (bound _).trans (zpow_le (by push_cast; omega))
  show (c • y ∈ SL p s s'' k C₀ m y₀ ∧ c • y ∈ cell p 1 x₀) ↔ (y ∈ SL p s s'' k C₀ m y₀ ∧ y ∈ cell p 1 x₀)
  refine and_congr ?_ ⟨fun h i => (norm_sub_le_iff_of_norm_sub_le (d3 i)).1 (h i), fun h i => (norm_sub_le_iff_of_norm_sub_le (d3 i)).2 (h i)⟩
  show (‖s (c • y) - 1‖ ≤ _ ∧ ‖s'' (c • y) - y₀‖ ≤ _) ↔ (‖s y - 1‖ ≤ _ ∧ ‖s'' y - y₀‖ ≤ _)
  rw [norm_sub_le_iff_of_norm_sub_le d1, norm_sub_le_iff_of_norm_sub_le d2]

theorem pc1_of (hP : NormOneAddPowPowSubOne p) : SliceOrbitPartitionTrace p := by
  intro ι _ μ Ψ s s'' k C₀ hD hT y₀ m x₀ f g hf hg
  classical
  have hk : 2 ≤ k := by have := hD.2.2.2.1; have := hD.2.2.2.2.1; omega
  set b : ℤ_[p] := 1 + (p : ℤ_[p]) ^ k with hb
  set S := Finset.range (p ^ m) ×ˢ Finset.range (p ^ m) with hS
  let F : ℕ → LocallyConstant (Lat p ι) ℂ_[p] := fun β =>
    LocallyConstant.comap ⟨fun x => b ^ β • x, continuous_const_smul _⟩ g
  let G : ℕ × ℕ → LocallyConstant (Lat p ι) ℂ_[p] := fun a =>
    LocallyConstant.comap ⟨Ψ ^ a.2, pc1_end_cont (Ψ ^ a.2)⟩ (F a.1)
  have hG : ∀ a x, G a x = g (pc1_eta Ψ k a x) := fun a x => rfl
  have hfe : f = ∑ a ∈ S, (1 : ℂ_[p]) • G a := by
    ext y
    rw [gc_sum_apply]
    simp only [one_mul, hG]
    by_cases hy : y ∈ SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x₀
    · rw [(hf y).1 hy]
      obtain ⟨a, ha, ha1, ha2⟩ := pc1_part hP hD y₀ m x₀ y hy
      rw [Finset.sum_eq_single a]
      · exact ((hg _).1 ha1).symm
      · intro a' ha' hne; exact (hg _).2 (fun h => hne (ha2 a' ha' h))
      · intro h; exact absurd ha h
    · rw [(hf y).2 hy]
      symm
      refine Finset.sum_eq_zero fun a _ => (hg _).2 fun h => hy ?_
      exact (pc1_Z_iff hP hD y₀ x₀ y a.1 a.2).1 ⟨mem_slice_zero_of_mem_slice h.1, h.2⟩
  have hGF : ∀ a, μ (G a) = μ (F a.1) := fun a =>
    pc1_inv_pow hD.2.2.1 a.2 (F a.1) (G a) (fun x => rfl)
  have hsum : μ f = (p : ℂ_[p]) ^ m * ∑ β ∈ Finset.range (p ^ m), μ (F β) := by
    rw [hfe, map_sum]
    simp only [map_smul, smul_eq_mul, one_mul, hGF]
    rw [hS, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.mul_sum]
  have hstab : ∀ x, g (b ^ p ^ m • x) = g x := fun x => by
    by_cases hx : x ∈ SL p s s'' k C₀ m y₀ ∩ cell p 1 x₀
    · rw [(hg x).1 hx, (hg _).1 ((smul_mem_slice_inter_cell_iff hP hD m y₀ x₀ x).2 hx)]
    · rw [(hg x).2 hx, (hg _).2 (fun h => hx ((smul_mem_slice_inter_cell_iff hP hD m y₀ x₀ x).1 h))]
  have hb1 : ‖b - 1‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    rw [hb, add_sub_cancel_left, PadicInt.norm_p_pow]
  have htr := hT ι μ k m b g _ hD.1 hk hb1 hg hstab F (fun β x => rfl)
  rw [hsum, norm_mul, norm_pow, AbsoluteGrothendieck.SecondMomentDistributions.D.d_norm_p_C]
  have hp0 := pc1_hp0 (p := p)
  calc ((p : ℝ)⁻¹) ^ m * ‖∑ β ∈ Finset.range (p ^ m), μ (F β)‖ ≤
        ((p : ℝ)⁻¹) ^ m * ((p : ℝ) * (p : ℝ) ^ (-(m : ℤ)) * ‖μ g‖) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = _ := by
      rw [show (-(2 * (m : ℤ))) = (-(m : ℤ)) + (-(m : ℤ)) by ring, zpow_add₀ hp0.ne', zpow_neg,
        zpow_natCast, inv_pow]
      ring

theorem pc1 : SliceOrbitPartitionTrace p := pc1_of normOneAddPowPowSubOne_holds

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
