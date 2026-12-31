import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.PadicSimpsonCocycles IsUltrametricDist
section
variable (p : ℕ) {O I : Type} [Group O] [TopologicalSpace O] (x : I → O)
def njF : Prop := ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a : I → P, ∃! t : O →* P, IsLocallyConstant t ∧ t ∘ x = a
variable {p x} [Fact p.Prime] (hs : njF p x)
include hs
theorem dense_closure_range_of_proP [IsTopologicalGroup O] [CompactSpace O] [TotallyDisconnectedSpace O] (hp : ∀ U : OpenSubgroup O, ∃ e, U.toSubgroup.index = p ^ e) :
    Dense (Subgroup.closure (Set.range x) : Set O) := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨a, ha⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun y => a * y) ⁻¹' W) (hW.preimage (by fun_prop)) (by simpa using ha)
  obtain ⟨e, he⟩ := hp U.toOpenSubgroup
  set N : Subgroup O := U.toOpenSubgroup.toSubgroup with hN
  have : N.Normal := U.isNormal'
  have hcard : Nat.card (O ⧸ N) = p ^ e := he
  have : Finite (O ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hP : IsPGroup p (O ⧸ N) := IsPGroup.of_card hcard
  set q := QuotientGroup.mk' N with hq
  set K : Subgroup (O ⧸ N) := (Subgroup.closure (Set.range x)).map q with hK
  let y : I → K := fun i => ⟨q (x i), Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := hs K (hP.to_subgroup K) y
  have hql : IsLocallyConstant q := by
    have : DiscreteTopology (O ⧸ N) := QuotientGroup.discreteTopology U.isOpen'
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have : K.subtype.comp t = q :=
    (hs _ hP _).unique ⟨t1.comp K.subtype, funext fun i => congrArg Subtype.val (congrFun t2 i)⟩ ⟨hql, rfl⟩
  have ha' : q a ∈ K := by rw [← this]; exact (t a).2
  obtain ⟨b, hb, hab⟩ := ha'
  have : a⁻¹ * b ∈ N := QuotientGroup.eq.1 hab.symm
  exact ⟨b, by simpa using hU this, hb⟩
omit [Fact p.Prime] in
theorem exists_continuous_extension_freeGroup (N : ℕ → Subgroup (FreeGroup I)) [∀ n, (N n).Normal] (ha : Antitone N)
    (hf : ∀ n, Finite (FreeGroup I ⧸ N n) ∧ IsPGroup p (FreeGroup I ⧸ N n))
    {R : Type} [MetricSpace R] [CompleteSpace R] (c : FreeGroup I → R) (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hc : ∀ n f g, f⁻¹ * g ∈ N n → dist (c f) (c g) ≤ δ n) :
    ∃ L : O → R, Continuous L ∧ ∀ f, L (FreeGroup.lift x f) = c f := by
  have hu := fun n => haveI := (hf n).1
    hs _ (hf n).2 (QuotientGroup.mk' (N n) ∘ FreeGroup.of)
  choose t ht using fun n => (hu n).exists
  have h1 : ∀ n f, t n (FreeGroup.lift x f) = QuotientGroup.mk f := by
    intro n f
    have : (t n).comp (FreeGroup.lift x) = QuotientGroup.mk' (N n) := by
      ext i
      simpa using congrFun (ht n).2 i
    exact DFunLike.congr_fun this f
  have h2 : ∀ m n, m ≤ n → ∀ a f, t n a = QuotientGroup.mk f → t m a = QuotientGroup.mk f := by
    intro m n hmn a f haf
    let j : FreeGroup I ⧸ N n →* FreeGroup I ⧸ N m := QuotientGroup.map _ _ (MonoidHom.id _) (ha hmn)
    have : t m = j.comp (t n) :=
      (hu m).unique (ht m) ⟨(ht n).1.comp j, funext fun i => (congrArg j (congrFun (ht n).2 i)).trans rfl⟩
    rw [this, MonoidHom.comp_apply, haf]; rfl
  have h3 : ∀ a, ∃ L, ∀ n f, t n a = QuotientGroup.mk f → dist L (c f) ≤ δ n := by
    intro a
    choose s hs' using fun n => QuotientGroup.mk_surjective (t n a)
    have k : ∀ n m f, n ≤ m → t n a = QuotientGroup.mk f → dist (c (s m)) (c f) ≤ δ n := fun n m f hnm e =>
      hc n _ _ (QuotientGroup.eq.1 ((h2 n m hnm a _ (hs' m).symm).symm.trans e))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => c (s n)) δ
      (fun n m hnm => by rw [dist_comm]; exact k n m _ hnm (hs' n).symm) hδ)
    refine ⟨L, fun n f e => le_of_tendsto (hL.dist tendsto_const_nhds) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop n] with m hm using k n m f hm e
  choose L hL using h3
  refine ⟨L, ?_, fun f => ?_⟩
  · refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨f, e⟩ := QuotientGroup.mk_surjective (t n a)
    filter_upwards [(ht n).1.eventually_eq a] with b hb
    have := hL a n f e.symm
    have := hL b n f (hb.trans e.symm)
    have := dist_triangle_right (L b) (L a) (c f)
    linarith
  · exact dist_le_zero.1 (ge_of_tendsto' hδ fun n => hL _ n f (h1 n f))
end
section
variable {R : Type} [NormedRing R] [IsUltrametricDist R] (h1 : ‖(1 : R)‖ ≤ 1)
theorem ultrametric_norm_add_le₄ {x y : R} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x + y‖ ≤ s := (norm_add_le_max _ _).trans (max_le hx hy)
theorem ultrametric_norm_sub_le₄ {x y : R} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) : ‖x - y‖ ≤ s := by
  rw [sub_eq_add_neg]; exact ultrametric_norm_add_le₄ hx (by rwa [norm_neg])
omit [IsUltrametricDist R] in
theorem norm_mul_le_mul_of_le₂ {x y : R} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖x * y‖ ≤ s * t :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
include h1
theorem norm_le_one_of_norm_sub_one_lt {u : R} (hu : ‖u - 1‖ < 1) : ‖u‖ ≤ 1 := by simpa using ultrametric_norm_add_le₄ hu.le h1
theorem norm_inv_le_one_of_norm_sub_one_lt {u : Rˣ} (hu : ‖(u : R) - 1‖ < 1) : ‖((u⁻¹ : Rˣ) : R)‖ ≤ 1 := by
  have e : ((u⁻¹ : Rˣ) : R) = 1 - (u - 1) * (u⁻¹ : Rˣ) := by simp [sub_mul]
  have := ultrametric_norm_sub_le₄ (h1.trans (le_max_left _ _)) ((norm_mul_le ((u : R) - 1) (u⁻¹ : Rˣ)).trans (le_max_right 1 _))
  rw [← e] at this
  rcases le_max_iff.1 this with k | k
  · exact k
  · by_contra k'
    nlinarith
def unitCongruenceSubgroup (s : ℝ) (h0 : 0 ≤ s) (hs : s < 1) : Subgroup Rˣ where
  carrier := {g | ‖(g : R) - 1‖ ≤ s}
  one_mem' := by simpa
  mul_mem' := fun {a b} a1 b1 => by
    have := ultrametric_norm_add_le₄ a1 (by simpa only [one_mul] using norm_mul_le_mul_of_le₂ (norm_le_one_of_norm_sub_one_lt h1 (LE.le.trans_lt a1 hs)) b1)
    simpa [mul_sub] using this
  inv_mem' := fun {a} a1 => by
    have := norm_mul_le_mul_of_le₂ (norm_inv_le_one_of_norm_sub_one_lt h1 (LE.le.trans_lt a1 hs)) a1
    rw [← norm_neg] at this
    simpa [mul_sub] using this
theorem exists_continuous_hom_of_near_one {p : ℕ} [Fact p.Prime] [CompleteSpace R] (hp : ‖(p : R)‖ < 1) {O I : Type} [Fintype I] [Group O] [TopologicalSpace O] [IsTopologicalGroup O] {x : I → O} (hs : njF p x)
    (hD : Dense (Subgroup.closure (Set.range x) : Set O)) (g : I → R) (hg : ‖g - 1‖ < 1) : ∃ ρ : O →* R, Continuous ρ ∧ ρ ∘ x = g := by
  have hdi : ∀ i, ‖1 - g i‖ < 1 := fun i => by rw [norm_sub_rev]; exact (norm_le_pi_norm (g - 1) i).trans_lt hg
  let φ := FreeGroup.lift fun i => Units.oneSub _ (hdi i)
  obtain ⟨r, rd, rp, r1⟩ : ∃ r : ℝ, ‖g - 1‖ ≤ r ∧ ‖(p : R)‖ ≤ r ∧ r < 1 := ⟨_, le_max_left _ _, le_max_right _ _, max_lt hg hp⟩
  have r0 : 0 ≤ r := (norm_nonneg _).trans rd
  let N : ℕ → Subgroup (FreeGroup I) := fun n => (unitCongruenceSubgroup h1 (r ^ (n + 1)) (by positivity) (pow_lt_one₀ r0 r1 n.succ_ne_zero)).comap φ
  have hN : ∀ n f, f ∈ N n ↔ ‖(φ f : R) - 1‖ ≤ r ^ (n + 1) := fun _ _ => Iff.rfl
  have h0 : N 0 = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine (hN _ _).2 ?_
    simpa [φ] using (norm_le_pi_norm (g - 1) i).trans rd
  have hb : ∀ f, ‖(φ f : R) - 1‖ ≤ r := fun f => by simpa using (hN 0 f).1 (h0 ▸ trivial)
  have hb1 : ∀ f, ‖(φ f : R)‖ ≤ 1 := fun f => norm_le_one_of_norm_sub_one_lt h1 ((hb f).trans_lt r1)
  have : ∀ n, (N n).Normal := fun n => ⟨fun b hb' a => by
    have := norm_mul_le_mul_of_le₂ (norm_mul_le_mul_of_le₂ (hb1 a) ((hN _ _).1 hb')) (hb1 a⁻¹)
    rw [hN]
    simpa [mul_sub, sub_mul] using this⟩
  have hf := finite_isPGroup_quotient_of_filtration (p := p) N h0 (fun n a ha b hb' => by
      have := norm_mul_le_mul_of_le₂ (norm_mul_le_mul_of_le₂ (ultrametric_norm_sub_le₄ (norm_mul_le_mul_of_le₂ (hb a) ((hN _ _).1 hb')) (norm_mul_le_mul_of_le₂ (hb b) ((hN _ _).1 ha))) (hb1 a⁻¹)) (hb1 b⁻¹)
      rw [hN, pow_succ']
      have e : ((φ a : R) - 1) * (φ b - 1) - (φ b - 1) * (φ a - 1) = φ a * φ b - φ b * φ a := by noncomm_ring
      rw [e] at this
      simpa [sub_mul] using this)
    (fun n a ha => by
      have k : ‖∑ i ∈ Finset.range p, (φ a : R) ^ i‖ ≤ r := by
        have := ultrametric_norm_add_le₄ (norm_sum_le_of_forall_le_of_nonneg (s := Finset.range p) r0 fun i _ => hb (a ^ i)) rp
        simpa using this
      rw [hN, pow_succ']
      simpa [geom_sum_mul] using norm_mul_le_mul_of_le₂ k ((hN _ _).1 ha))
  have ha : Antitone N := fun m n hmn f hf' => (hN _ _).2 (((hN _ _).1 hf').trans (pow_le_pow_of_le_one r0 r1.le (by omega)))
  obtain ⟨ρ, ρ1, ρ2⟩ := exists_continuous_extension_freeGroup hs N ha hf (fun f => (φ f : R)) _ ((Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1)) fun n a b hab => by
    rw [dist_comm, dist_eq_norm]
    simpa [mul_sub] using norm_mul_le_mul_of_le₂ (hb1 a) ((hN _ _).1 hab)
  have hR : DenseRange (FreeGroup.lift x) := by
    rw [← FreeGroup.range_lift_eq_closure] at hD
    exact hD
  refine ⟨⟨⟨ρ, by simpa using ρ2 1⟩, fun a b => ?_⟩, ρ1, funext fun i => by simpa [φ] using ρ2 (.of i)⟩
  refine hR.induction_on₂ (p := fun a b => ρ (a * b) = ρ a * ρ b) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f f' => ?_) a b
  rw [← map_mul]
  simp only [ρ2, map_mul φ, Units.val_mul]
end
end ProPGrothendieck.HyperbolicCurves
