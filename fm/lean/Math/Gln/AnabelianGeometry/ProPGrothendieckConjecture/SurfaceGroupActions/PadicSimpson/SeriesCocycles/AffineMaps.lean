import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence IsUltrametricDist

@[ext] structure kzG (R : Type) [CommRing R] where
  u : Rˣ
  c : R

instance kzGroup (R : Type) [CommRing R] : Group (kzG R) where
  mul a b := ⟨a.u * b.u, a.c + a.u * b.c⟩
  one := ⟨1, 0⟩
  inv a := ⟨a.u⁻¹, -(a.u⁻¹ : Rˣ) * a.c⟩
  mul_assoc a b c := kzG.ext (mul_assoc _ _ _) (by
    change a.c + a.u * b.c + (a.u * b.u : Rˣ) * c.c = a.c + a.u * (b.c + b.u * c.c); push_cast; ring)
  one_mul a := kzG.ext (one_mul _) (by change 0 + (1 : Rˣ) * a.c = a.c; simp)
  mul_one a := kzG.ext (mul_one _) (by change a.c + a.u * 0 = a.c; simp)
  inv_mul_cancel a := kzG.ext (inv_mul_cancel _) (by change -(a.u⁻¹ : Rˣ) * a.c + (a.u⁻¹ : Rˣ) * a.c = 0; ring)

section
variable {R : Type} [CommRing R] (a b : kzG R)
theorem affineMap_mul_unit : (a * b).u = a.u * b.u := rfl
theorem affineMap_mul_translation : (a * b).c = a.c + a.u * b.c := rfl
theorem affineMap_inv_u : a⁻¹.u = a.u⁻¹ := rfl
theorem affineMap_inv_c : a⁻¹.c = -(a.u⁻¹ : Rˣ) * a.c := rfl
theorem affineMap_conj : a * b * a⁻¹ = ⟨b.u, a.u * b.c - (b.u - 1) * a.c⟩ := by
  rw [mul_inv_eq_iff_eq_mul]
  exact kzG.ext (mul_comm _ _) (by simp only [affineMap_mul_translation]; ring)
theorem affineMap_commutator : a * b * a⁻¹ * b⁻¹ = ⟨1, (a.u - 1) * b.c - (b.u - 1) * a.c⟩ := by
  rw [mul_inv_eq_iff_eq_mul, affineMap_conj]
  exact kzG.ext (one_mul _).symm (by simp only [affineMap_mul_translation]; push_cast; ring)
theorem affineMap_pow (n : ℕ) : a ^ n = ⟨a.u ^ n, (∑ i ∈ Finset.range n, (a.u : R) ^ i) * a.c⟩ := by
  induction n with
  | zero => exact kzG.ext (pow_zero _).symm (by simp; rfl)
  | succ n ih =>
    rw [pow_succ, ih]
    exact kzG.ext (pow_succ _ _).symm (by simp only [affineMap_mul_translation, Finset.sum_range_succ]; push_cast; ring)
def affineTranslationHom : Multiplicative R →* kzG R where
  toFun z := ⟨1, z.toAdd⟩
  map_one' := rfl
  map_mul' y z := kzG.ext (one_mul _).symm (by simp [affineMap_mul_translation])
theorem affineMap_rel_eq_one_of_sy_eq_zero {h : ℕ} (g : Ix h → kzG R) (d w : Ix h → R) (hu : ∀ i, (g i).u = d i + 1) (hc : ∀ i, (g i).c = w i)
    (hs : sy d w = 0) : rel (g ∘ .inl) (g ∘ .inr) = 1 := by
  have : rel (g ∘ .inl) (g ∘ .inr) = affineTranslationHom (.ofAdd (sy d w)) := by
    rw [sy, ofAdd_sum, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn, rel]
    congr 2
    funext i
    rw [affineMap_commutator]
    simp [affineTranslationHom, hu, hc]
  rw [this, hs]; exact map_one _
end

section
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] (h1 : ‖(1 : R)‖ ≤ 1)
theorem ultrametric_norm_sub_le_of_le_of_le {x y : R} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x - y‖ ≤ s := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
theorem ultrametric_norm_add_le_of_le_of_le {x y : R} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x + y‖ ≤ s :=
  (norm_add_le_max _ _).trans (max_le hx hy)
omit [IsUltrametricDist R] in
theorem norm_mul_le_mul_of_le_of_le {x y : R} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖x * y‖ ≤ s * t :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
include h1
theorem norm_le_one_of_norm_sub_one_lt_one {u : R} (hu : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := by
  simpa using ultrametric_norm_add_le_of_le_of_le hu.le h1
theorem norm_units_inv_le_one_of_norm_sub_one_lt_one {u : Rˣ} (hu : ‖(u : R) - 1‖ < 1) : ‖((u⁻¹ : Rˣ) : R)‖ ≤ 1 := by
  have e : ((u⁻¹ : Rˣ) : R) = 1 - (u - 1) * (u⁻¹ : Rˣ) := by simp [sub_mul]
  have := ultrametric_norm_sub_le_of_le_of_le (h1.trans (le_max_left _ _)) ((norm_mul_le ((u : R) - 1) (u⁻¹ : Rˣ)).trans (le_max_right 1 _))
  rw [← e] at this
  rcases le_max_iff.1 this with k | k
  · exact k
  · by_contra k'
    nlinarith
theorem norm_geom_sum_sub_natCast_le {u : R} {r : ℝ} (hr : r < 1) (hu : ‖u - 1‖ ≤ r) (n : ℕ) : ‖∑ i ∈ Finset.range n, u ^ i - n‖ ≤ r := by
  have k : ∀ i : ℕ, ‖u ^ i - 1‖ ≤ r := by
    intro i
    induction i with
    | zero => simpa using (norm_nonneg _).trans hu
    | succ i ih =>
      have : u ^ (i + 1) - 1 = u * (u ^ i - 1) + (u - 1) := by ring
      rw [this]
      exact ultrametric_norm_add_le_of_le_of_le (by simpa using norm_mul_le_mul_of_le_of_le (norm_le_one_of_norm_sub_one_lt_one h1 (hu.trans_lt hr)) ih) hu
  induction n with
  | zero => simpa using (norm_nonneg _).trans hu
  | succ n ih =>
    convert ultrametric_norm_add_le_of_le_of_le ih (k n) using 2
    rw [Finset.sum_range_succ]; push_cast; ring
def kzB (s t : ℝ) (h0 : 0 ≤ s) (hs : s < 1) (ht : 0 ≤ t) : Subgroup (kzG R) where
  carrier := {g | ‖(g.u : R) - 1‖ ≤ s ∧ ‖g.c‖ ≤ t}
  one_mem' := ⟨by change ‖((1 : Rˣ) : R) - 1‖ ≤ s; simpa, by change ‖(0 : R)‖ ≤ t; simpa⟩
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    have k := norm_le_one_of_norm_sub_one_lt_one h1 (a1.trans_lt hs)
    refine ⟨?_, ultrametric_norm_add_le_of_le_of_le a2 (by simpa using norm_mul_le_mul_of_le_of_le k b2)⟩
    convert ultrametric_norm_add_le_of_le_of_le a1 (by simpa using norm_mul_le_mul_of_le_of_le k b1) using 2
    rw [affineMap_mul_unit]; push_cast; ring
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    have k := norm_units_inv_le_one_of_norm_sub_one_lt_one h1 (a1.trans_lt hs)
    rw [← norm_neg] at k
    refine ⟨?_, by simpa only [one_mul, affineMap_inv_c] using norm_mul_le_mul_of_le_of_le k a2⟩
    convert (by simpa only [one_mul] using norm_mul_le_mul_of_le_of_le k a1) using 2
    rw [affineMap_inv_u]; simp [mul_sub]; ring
end

theorem cocyclesWithGivenValues_holds : CocyclesWithGivenValues := by
  intro p h _ O R _ _ _ _ _ _ _ _ x d w hp hs h1 hpn hd hsy
  have hD := dense_closure_of_isProPSurfaceGroup x hp hs
  refine ⟨hD, ?_⟩
  have hdi : ∀ i, ‖-d i‖ < 1 := fun i => by rw [norm_neg]; exact (norm_le_pi_norm d i).trans_lt hd
  let g : Ix h → kzG R := fun i => ⟨Units.oneSub (-d i) (hdi i), w i⟩
  have hg : ∀ i, ((g i).u : R) = d i + 1 := fun i => by simp [g, add_comm]
  let φ := FreeGroup.lift g
  obtain ⟨r, rd, rp, r1⟩ : ∃ r : ℝ, ‖d‖ ≤ r ∧ ‖(p : R)‖ ≤ r ∧ r < 1 := ⟨_, le_max_left _ _, le_max_right _ _, max_lt hd hpn⟩
  have r0 : 0 ≤ r := (norm_nonneg _).trans rd
  have d0 := norm_nonneg d
  have w0 := norm_nonneg w
  have rn : ∀ n, r ^ n * ‖d‖ ≤ ‖d‖ := fun n => mul_le_of_le_one_left d0 (pow_le_one₀ r0 r1.le)
  let N : ℕ → Subgroup (FreeGroup (Ix h)) := fun n =>
    (kzB h1 (r ^ n * ‖d‖) (r ^ n * ‖w‖) (by positivity) ((rn n).trans_lt hd) (by positivity)).comap φ
  have hN : ∀ n f, f ∈ N n ↔ ‖((φ f).u : R) - 1‖ ≤ r ^ n * ‖d‖ ∧ ‖(φ f).c‖ ≤ r ^ n * ‖w‖ := fun _ _ => Iff.rfl
  have h0 : N 0 = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine (hN _ _).2 ?_
    simp only [φ, FreeGroup.lift_apply_of, hg, pow_zero, one_mul, add_sub_cancel_right]
    exact ⟨norm_le_pi_norm d i, norm_le_pi_norm w i⟩
  have hb : ∀ f, ‖((φ f).u : R) - 1‖ ≤ ‖d‖ ∧ ‖(φ f).c‖ ≤ ‖w‖ := fun f => by
    simpa using (hN 0 f).1 (h0 ▸ trivial)
  have hb1 : ∀ f, ‖((φ f).u : R)‖ ≤ 1 := fun f => norm_le_one_of_norm_sub_one_lt_one h1 ((hb f).1.trans_lt hd)
  haveI : ∀ n, (N n).Normal := fun n => ⟨fun b hb' a => by
    obtain ⟨b1, b2⟩ := (hN _ _).1 hb'
    rw [hN, map_mul, map_mul, map_inv, affineMap_conj]
    refine ⟨b1, ultrametric_norm_sub_le_of_le_of_le (by simpa using norm_mul_le_mul_of_le_of_le (hb1 a) b2) ((norm_mul_le_mul_of_le_of_le b1 (hb a).2).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hd.le) w0⟩
  have hf := finite_isPGroup_quotient_of_filtration (p := p) N h0 (fun n a ha b hb' => by
      rw [hN, map_mul, map_mul, map_mul, map_inv, map_inv, affineMap_commutator, pow_succ', mul_assoc r _ ‖w‖]
      exact ⟨by simp; positivity, ultrametric_norm_sub_le_of_le_of_le (norm_mul_le_mul_of_le_of_le ((hb a).1.trans rd) ((hN _ _).1 hb').2) (norm_mul_le_mul_of_le_of_le ((hb b).1.trans rd) ((hN _ _).1 ha).2)⟩)
    (fun n a ha => by
      obtain ⟨a1, a2⟩ := (hN _ _).1 ha
      have k : ‖∑ i ∈ Finset.range p, ((φ a).u : R) ^ i‖ ≤ r := by
        simpa using ultrametric_norm_add_le_of_le_of_le (norm_geom_sum_sub_natCast_le h1 r1 ((hb a).1.trans rd) p) rp
      rw [hN, map_pow, affineMap_pow, pow_succ', mul_assoc, mul_assoc]
      refine ⟨?_, norm_mul_le_mul_of_le_of_le k a2⟩
      simpa [geom_sum_mul] using norm_mul_le_mul_of_le_of_le k a1)
  have ha : Antitone N := fun m n hmn f hf' => by
    obtain ⟨a1, a2⟩ := (hN _ _).1 hf'
    have := pow_le_pow_of_le_one r0 r1.le hmn
    exact (hN _ _).2 ⟨a1.trans (by gcongr), a2.trans (by gcongr)⟩
  have hr : ∀ n, rel (FreeGroup.of ∘ .inl) (FreeGroup.of ∘ .inr) ∈ N n := fun n => by
    have : φ (rel (FreeGroup.of ∘ .inl) (FreeGroup.of ∘ .inr)) = 1 := by
      rw [map_surface_relator₃]
      convert affineMap_rel_eq_one_of_sy_eq_zero g d w hg (fun _ => rfl) hsy using 2 <;> funext i <;> simp [φ]
    rw [Subgroup.mem_comap, this]; exact one_mem _
  have lim : ∀ s : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n * s) Filter.atTop (nhds 0) := fun s => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).mul_const s
  have e : ∀ a b, φ b = φ a * φ (a⁻¹ * b) := fun a b => by simp
  obtain ⟨ψ, ψ1, ψ2⟩ := exists_continuous_extension_of_freeGroup x hs N ha hf hr (fun f => ((φ f).u : R)) _ (lim ‖d‖) fun n a b hab => by
    rw [dist_comm, dist_eq_norm, e a b, affineMap_mul_unit]
    simpa only [one_mul, mul_sub, mul_one, Units.val_mul] using norm_mul_le_mul_of_le_of_le (hb1 a) ((hN _ _).1 hab).1
  obtain ⟨c, c1, c2⟩ := exists_continuous_extension_of_freeGroup x hs N ha hf hr (fun f => (φ f).c) _ (lim ‖w‖) fun n a b hab => by
    rw [dist_comm, dist_eq_norm, e a b, affineMap_mul_translation, add_sub_cancel_left]
    simpa only [one_mul] using norm_mul_le_mul_of_le_of_le (hb1 a) ((hN _ _).1 hab).2
  have hR : DenseRange (FreeGroup.lift x) := by
    rw [← FreeGroup.range_lift_eq_closure] at hD
    exact hD
  refine ⟨ψ, c, ψ1, c1, funext fun i => ?_, funext fun i => ?_, fun a => ⟨?_, ?_, fun b => ?_⟩⟩
  · simpa [φ, hg] using ψ2 (.of i)
  · simpa [φ] using c2 (.of i)
  · refine hR.induction_on a (isClosed_le (by fun_prop) continuous_const) fun f => ?_
    rw [ψ2]; exact (hb f).1
  · refine hR.induction_on a (isClosed_le (by fun_prop) continuous_const) fun f => ?_
    rw [c2]; exact (hb f).2
  · refine hR.induction_on₂ (p := fun a b => ψ (a * b) = ψ a * ψ b ∧ c (a * b) = c a + ψ a * c b)
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) (fun f f' => ?_) a b
    rw [← map_mul]
    simp only [ψ2, c2, map_mul φ, affineMap_mul_unit, affineMap_mul_translation, Units.val_mul, and_self]

theorem cocyclesWithGivenValues_of_hypothesis : W0 → CocyclesWithGivenValues := fun _ => cocyclesWithGivenValues_holds
end ProPGrothendieck.PadicSimpsonCocycles
