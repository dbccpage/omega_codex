import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.SimpleSystemsOnChart
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands
namespace Minimal₂
open HE LocalSystemEquidistribution FrobeniusDegreeDensity FrobeniusElementExistence₄
theorem pick {E X : Type} [Field E] (N : ℕ) (t : Set X) (a : Fin N → X → E) (h : ∀ μ : Fin N → E, (∀ x ∈ t, ∑ i, μ i * a i x = 0) → μ = 0) :
    ∃ y : Fin N → X, (∀ j, y j ∈ t) ∧ (Matrix.of fun i j => a i (y j)).det ≠ 0 := by
  let v : t → Fin N → E := fun x i => a i x
  have hs : Submodule.span E (Set.range v) = ⊤ := by
    by_contra hc
    obtain ⟨φ, h0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
    have := h (fun i => φ fun j => if i = j then 1 else 0) fun x hx => by
      have := hφ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      simpa [v, mul_comm] using this
    refine h0 (LinearMap.ext fun w => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun i _ => by rw [show (φ fun j => if i = j then 1 else 0) = 0 from congrFun this i, smul_zero]
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' E v
  let B := Module.Basis.mk hli (hsp.trans hs).ge
  let e : Fin N ≃ κ := (Pi.basisFun E (Fin N)).indexEquiv B
  refine ⟨fun j => b (e j), fun j => (b (e j)).2, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  exact hli.comp e e.injective
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem lin (hp : Pts) (hb : Base ka kb l) {a : A} (h : Nice ka A a) (Q : ℕ → (A →ₐ[ka] kb) → Prop)
    (hc : ∀ U : Subgroup (FractionFieldGaloisGroup A), IsOpen (U : Set (FractionFieldGaloisGroup A)) → ∃ n₀, ∀ n g, n₀ ≤ n → Deg ka g n → ∃ z ∈ RationalPointsOfBasicOpen ka kb a n, Q n z ∧ ∃ g', Frb z n g' ∧ g⁻¹ * g' ∈ U) {ι : Type} [Fintype ι] (R : ι → LadicGaloisSystem l A) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ c : ι → PadicAlgCl l, (∀ z ∈ RationalPointsOfBasicOpen ka kb a n, Q n z → ∀ g, Frb z n g → ∑ j, c j * ((R j).ρ g⁻¹).val.trace = 0) →
      ∀ g, Deg ka g n → ∑ j, c j * ((R j).ρ g⁻¹).val.trace = 0 := by
  let f : FractionFieldGaloisGroup A → ((j : ι) × Fin (R j).d × Fin (R j).d) → PadicAlgCl l := fun g x => ((R x.1).ρ g⁻¹).val x.2.1 x.2.2
  obtain ⟨V, hV, κ, u, hu⟩ := near (G0 A) f (continuous_pi fun x => ((R x.1).cont _ _).comp continuous_inv)
  obtain ⟨E, hE, hV⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hV
  obtain ⟨n₀, h0⟩ := hc _ E.fixingSubgroup_isOpen
  refine ⟨n₀, fun n hn c H g hg => ?_⟩
  have hd : ∀ k, Deg ka (g * (u k).1) n := fun k => deg_mul hg (deg_zero.2 (u k).2)
  choose z hz hq g' h1 h2 using fun k => h0 n _ hn (hd k)
  have h3 := hu (fun k => ⟨(g * (u k).1)⁻¹ * g' k, geo_of (hd k) (deg_of hp hb h (hz k).1 (h1 k))⟩) (fun k => hV (h2 k)) 1 (one_mem _)
  have h4 : ∀ v ∈ Submodule.span (PadicAlgCl l) (Set.range fun k => f ((u k).1 * ((g * (u k).1)⁻¹ * g' k))),
      ∑ j, c j * (Matrix.of (fun s t => v ⟨j, s, t⟩) * ((R j).ρ g⁻¹).val).trace = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [← H _ (hz k) (hq k) _ (h1 k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (g' k)⁻¹ = ((u k).1 * ((g * (u k).1)⁻¹ * g' k))⁻¹ * g⁻¹ := by group
      rw [this, map_mul]; rfl
    | zero => 
      refine Finset.sum_eq_zero fun j _ => ?_
      show c j * (0 * ((R j).ρ g⁻¹).val).trace = 0
      simp
    | add x y _ _ hx hy =>
      show ∑ j, c j * ((Matrix.of (fun s t => x ⟨j, s, t⟩) + Matrix.of (fun s t => y ⟨j, s, t⟩)) * ((R j).ρ g⁻¹).val).trace = 0
      simp only [add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x _ hx =>
      show ∑ j, c j * ((r • Matrix.of (fun s t => x ⟨j, s, t⟩)) * ((R j).ρ g⁻¹).val).trace = 0
      simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, hx, mul_zero]
  rw [← h4 _ h3]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = c j * (((R j).ρ 1⁻¹).val * _).trace
  simp
theorem big {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (c : ℝ) : ∃ n₀, ∀ n, n₀ ≤ n → c * (q ^ n) ^ (1 / 2 : ℝ) < δ * (q ^ n) ^ 1 := by
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (((tendsto_rpow_atTop one_half_pos).comp (tendsto_pow_atTop_atTop_of_one_lt hq)).eventually_gt_atTop (c / δ))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : c < (q ^ n) ^ (1 / 2 : ℝ) * δ := (div_lt_iff₀ hδ).1 (h n hn)
  have h0 : 0 < q ^ n := by positivity
  have h2 : (q ^ n) ^ (1 / 2 : ℝ) * (q ^ n) ^ (1 / 2 : ℝ) = q ^ n := by rw [← Real.rpow_add h0]; norm_num
  nlinarith [Real.rpow_pos_of_pos h0 (1 / 2)]
end Minimal₂
open HE LocalSystemEquidistribution Minimal₂ SimpleSystemsOnChart GeometricEquivalenceCharacter ArtinSchreierMonodromy FrobeniusDegreeDensity
theorem xMin_of (hp : Pts) (hD : CurveAsChartDictionary) (hC : ChebotarevPositiveProportion) (hA : HAv) : SimpleSystemTraceIndependence := by
  intro l _ ka K _ _ _ C S h hl S₁ N R _ h1 r1 r2
  have : Fact C.p.Prime := ⟨h.1⟩
  have hA := av h hA hl
  set c := Finset.univ.lcm fun i => (R i).c
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun i _ => (Nat.succ_le_iff.1 (R i).hc).ne')
  have cd : ∀ i, (R i).c ∣ c := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  obtain ⟨k, kb, A, _, _, _, _, _, _, i, S', a, φ, hb, d1, d2, d3, ⟨F, hF⟩, d4, -, d5, d6, d7⟩ := dic h hp hD hl hc h1
  have := hb.1
  obtain ⟨c₀, e0⟩ := hA.2.2.2.1
  obtain ⟨n₀, H⟩ := lin hp hb d5 (fun n z => Prim C (c * n) (φ z)) (fun U hU => by
    obtain ⟨n₁, δ, hδ, e1⟩ := hC k kb l A a 1 U hb d5 (by simpa using d2) hU
    obtain ⟨n₂, e2⟩ := big (q := Nat.card k) (by exact_mod_cast Finite.one_lt_card) hδ c₀
    refine ⟨n₁ + n₂ + 1, fun n g hn hg => by_contra fun u => ?_⟩
    have hn' : 1 ≤ c * n := Nat.mul_pos hc (by omega)
    have e3 := e0 _ hn'
    rw [← mul_assoc, pow_mul, ← d1, Nat.cast_pow] at e3
    refine ((e3.trans_lt (e2 n (by omega))).trans_le (e1 n g (by omega) hg)).not_ge (Nat.cast_le.2 ?_)
    exact Set.ncard_le_ncard_of_injOn φ (fun z hz => ⟨mem_XQ_of_subset (Set.subset_union_left.trans d4) ((d6 n (by omega)).1 hz.1), fun v => u ⟨z, hz.1, v, hz.2⟩⟩)
      ((d6 n (by omega)).2.1.mono fun z hz => hz.1) ((hA.1 _ hn').1.subset fun z hz => hz.1)) fun j => sy i (R j) (cd j)
  refine ⟨c * (n₀ + 1), fun n hn hd => ?_⟩
  obtain ⟨n, rfl⟩ : c ∣ n := Finset.lcm_dvd fun i _ => hd i
  have hn := Nat.le_of_mul_le_mul_left hn hc
  refine pick N {z | z ∈ RationalChartPoints C S₁ (c * n) ∧ Prim C (c * n) z} _ fun μ hμ => funext fun j => ?_
  have H := H n (by omega) μ fun z hz q g hg => by
    rw [← hμ (φ z) ⟨mem_XQ_of_subset (Set.subset_union_right.trans d4) ((d6 n (by omega)).1 hz), q⟩]
    exact Finset.sum_congr rfl fun j _ => by rw [← FrobeniusElementExistence₄.tr_eq hp hb d5 (d7 _ _).1 hz.1 hg, LadicGaloisSystem.tr, (d7 _ _).2 n (by omega) z hz, Sys.tr]
  let B : ∀ j, GL (Fin (R j).d) (PadicAlgCl l) := fun j => (sy i (R j) (cd j)).ρ (F ^ n)⁻¹
  have := auxiliaryFullCondition h R r1 r2 ⟨⟨⟨{X | ∑ j, μ j * (X j * (B j).val).trace = 0}, fun {x y} hx hy => by
      simp only [Set.mem_ofPred_eq] at *
      simp only [Pi.add_apply, add_mul, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]⟩, by simp⟩, fun r x hx => by
      simp only [Set.mem_ofPred_eq] at *
      simp only [Pi.smul_apply, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, hx, mul_zero]⟩ (fun w => by
    obtain ⟨g, g1, g2⟩ := lift (l := l) h hc d3 w
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (H (F ^ n * g⁻¹) (deg_mul (GeometricSubgroupClosure.deg_pow_of_deg_one hF n) (deg_zero.2 ((G0 A).inv_mem g1))))
    rw [mul_inv_rev, inv_inv, map_mul, g2]; rfl) j (B j)⁻¹.val
  change ∑ j', _ = 0 at this
  rw [Subsingleton.elim (fun a b : Fin N => propDecidable (a = b)) (instDecidableEqFin N)] at this
  rw [Finset.sum_eq_single j (fun b _ e => by simp [Pi.single_eq_of_ne e]) (by simp), Pi.single_eq_same, Units.inv_mul, Matrix.trace_one] at this
  have d0 := (r1 j).1
  simpa [show (R j).d ≠ 0 by omega] using this
end PadicSections.G.FunctionFieldLanglands
