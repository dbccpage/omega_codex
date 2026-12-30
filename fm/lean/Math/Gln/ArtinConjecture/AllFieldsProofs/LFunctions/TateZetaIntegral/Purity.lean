import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.FiniteOrderCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.Unfolding
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K]

section range
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

theorem mem_range_of_pow {z : ℂ_[p]} {N : ℕ} (hN : 0 < N) (h : z ^ N ∈ ι.range) : z ∈ ι.range := by
  obtain ⟨a, ha⟩ := h
  rcases eq_or_ne z 0 with rfl | hz
  · exact zero_mem _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hN
  have hb0 : b ≠ 0 := fun h0 => pow_ne_zero N hz (by rw [← ha, ← hb, h0, zero_pow hN.ne', map_zero])
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, -, hi⟩ := ((Complex.isPrimitiveRoot_exp N hN.ne').map_of_injective (f := ι) ι.injective).eq_pow_of_pow_eq_one
    (ξ := z / ι b) (by rw [div_pow, ← ha, ← map_pow, hb, div_self (by rw [ha]; exact pow_ne_zero N hz)])
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / N) ^ i * b, ?_⟩
  rw [map_mul, map_pow, hi, div_mul_cancel₀ _ (by simpa using hb0)]

theorem inv_apply (a : ℂ) : ArtinAllFieldsProofs.Z.inv ι (ι a) = a :=
  ι.injective (Classical.epsilon_spec (p := fun x => ι x = ι a) ⟨a, rfl⟩)

theorem inv_spec {z : ℂ_[p]} (h : z ∈ ι.range) : ι (ArtinAllFieldsProofs.Z.inv ι z) = z := Classical.epsilon_spec (p := fun x => ι x = z) h

end range

section char
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ)

theorem emb_hom (σ : K →+* ℂ) : ∃ (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (e : w.adicCompletion K →+* ℂ_[p]), (p : 𝓞 K) ∈ w.asIdeal ∧ Induces ι σ w ∧
    (∀ x : K, e (algebraMap K _ x) = ι (σ x)) ∧ ∀ y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, padicEmb ι σ y.val = e (y.val w) := by
  obtain ⟨w, hw, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, h1, -, h2⟩ := padicEmb_spec hw
  exact ⟨w, e, (exists_induces ι w).1 ⟨σ, hw⟩, hw, h1, fun y => h2 y.val⟩

theorem padicEmb_ne_zero (σ : K →+* ℂ) (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : padicEmb ι σ y.val ≠ 0 := by
  obtain ⟨w, e, -, -, -, h⟩ := emb_hom ι σ
  rw [h]
  exact (map_ne_zero e).2 (Units.ne_zero (loc w y))

theorem padicEmb_mul (σ : K →+* ℂ) (y z : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) :
    padicEmb ι σ (y * z).val = padicEmb ι σ y.val * padicEmb ι σ z.val := by
  obtain ⟨w, e, -, -, -, h⟩ := emb_hom ι σ
  rw [h, h, h, ← map_mul]
  rfl

theorem padicEmb_one {σ : K →+* ℂ} {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (h1 : ∀ w, Induces ι σ w → y.val w = 1) : padicEmb ι σ y.val = 1 := by
  obtain ⟨w, e, -, hw, -, h⟩ := emb_hom ι σ
  rw [h, h1 w hw, map_one]

def smH : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ℂ_[p] where
  toFun y := ArtinAllFieldsProofs.Z.sm ι χ k y
  map_one' := by
    have h : ∀ σ : K →+* ℂ, padicEmb ι σ (1 : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ).val = 1 := fun σ => padicEmb_one ι fun w _ => rfl
    simp only [ArtinAllFieldsProofs.Z.sm, h, one_zpow, Finset.prod_const_one, mul_one]
    rw [show ArtinAllFieldsProofs.Z.cls K S 1 = 1 from rfl, map_one, Units.val_one]
  map_mul' y z := by
    simp only [ArtinAllFieldsProofs.Z.sm, padicEmb_mul, mul_zpow, Finset.prod_mul_distrib]
    rw [show ArtinAllFieldsProofs.Z.cls K S (y * z) = ArtinAllFieldsProofs.Z.cls K S y * ArtinAllFieldsProofs.Z.cls K S z from rfl, map_mul, Units.val_mul]
    ring

theorem eq_chi {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (h : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → y.val w = 1) :
    smH ι χ k y = (χ (ArtinAllFieldsProofs.Z.cls K S y) : ℂ_[p]) := by
  show ArtinAllFieldsProofs.Z.sm ι χ k y = _
  rw [ArtinAllFieldsProofs.Z.sm, Finset.prod_eq_one fun σ _ => by
    rw [padicEmb_one ι fun w hw => h w ((exists_induces ι w).1 ⟨σ, hw⟩), one_zpow], mul_one]

theorem smoothPartHom_principalIdele (l : Kˣ) : smH ι χ k (ArtinAllFieldsProofs.Z.X.principalIdele K l) = ι (∏ σ, σ (l : K) ^ (-k σ)) := by
  show ArtinAllFieldsProofs.Z.sm ι χ k _ = _
  have hc : ArtinAllFieldsProofs.Z.cls K S (ArtinAllFieldsProofs.Z.X.principalIdele K l) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨l, rfl⟩))
  rw [ArtinAllFieldsProofs.Z.sm, hc, map_one, Units.val_one, one_mul, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨w, e, -, -, h1, h⟩ := emb_hom ι σ
  rw [h, map_zpow₀, ← h1]
  rfl

theorem smoothPartHom_eq_one_of_unit_outside (hS : ∀ σ w, Induces ι σ w → w ∈ S) {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ}
    (hy : ∀ w, (w ∈ S → y.val w = 1) ∧ (w ∉ S → Valued.v (y.val w) = 1)) : smH ι χ k y = 1 := by
  show ArtinAllFieldsProofs.Z.sm ι χ k y = _
  have hc : ArtinAllFieldsProofs.Z.cls K S y = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure hy)))
  rw [ArtinAllFieldsProofs.Z.sm, hc, map_one, Units.val_one, one_mul]
  exact Finset.prod_eq_one fun σ _ => by rw [padicEmb_one ι fun w hw => (hy w).1 (hS σ w hw), one_zpow]

theorem isOpen_ker_smoothPartHom_comp_localIdele (hA : ArtinAllFieldsProofs.Z.IsAlg ι χ k) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    IsOpen ((((smH ι χ k).comp (localIdeleHom₂ w)).ker : Subgroup (w.adicCompletion K)ˣ) : Set (w.adicCompletion K)ˣ) := by
  obtain ⟨n, hn⟩ := hA
  have hp0 : ((p : K) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have ho := ((ArtinSoluble.Z.K.Ad.isClopen_v w hp0).2.preimage
    ((Units.continuous_val (M := w.adicCompletion K)).sub (continuous_const (y := (1 : w.adicCompletion K)))))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (ho.mem_nhds (x := 1) (by simp)) fun x hx => ?_)
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  show ArtinAllFieldsProofs.Z.sm ι χ k (localIdeleHom₂ w x) = 1
  have hN : ArtinAllFieldsProofs.Z.Near (p := p) n (localIdeleHom₂ w x) := fun v => by
    rcases eq_or_ne v w with rfl | h
    · refine ⟨fun _ => ?_, fun hh => absurd hw hh⟩
      rw [localIdele_val_self, ← map_natCast (algebraMap K (v.adicCompletion K)), ← map_pow, ArtinSoluble.Z.K.Ad.v_alg]
      exact hx
    · exact ⟨fun _ => by rw [localIdele_val_of_ne h, sub_self, map_zero]; exact zero_le, fun _ => localIdele_val_of_ne h x⟩
  rw [ArtinAllFieldsProofs.Z.sm, hn _ hN, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun σ _ => by
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (padicEmb_ne_zero ι σ _))]

theorem exists_smoothPartHom_localUnit_pow_eq_one (hA : ArtinAllFieldsProofs.Z.IsAlg ι χ k) (hC : ArtinAllFieldsProofs.Z.Cont χ) {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {x : (w.adicCompletion K)ˣ}
    (hx : Valued.v (x : w.adicCompletion K) = 1) : ∃ N : ℕ, 0 < N ∧ smH ι χ k (localIdeleHom₂ w x) ^ N = 1 := by
  by_cases hw : (p : 𝓞 K) ∈ w.asIdeal
  · obtain ⟨N, hN, h⟩ := unit_pow_mem (isOpen_ker_smoothPartHom_comp_localIdele ι χ k hA hw) hx
    refine ⟨N, hN, ?_⟩
    rw [MonoidHom.mem_ker, map_pow] at h
    exact h
  · obtain ⟨N, hN, h⟩ := exists_pow_eq_one hw (f := χ.comp ((QuotientGroup.mk' _).comp (localIdeleHom₂ w)))
      (hC.comp (QuotientGroup.continuous_mk.comp (continuous_localIdele w))) hx
    refine ⟨N, hN, ?_⟩
    rw [eq_chi ι χ k fun v hv => localIdele_val_of_ne (v := v) (w := w) (fun e => hw (by rw [← e]; exact hv)) x, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val h

theorem units_pow (hA : ArtinAllFieldsProofs.Z.IsAlg ι χ k) (hC : ArtinAllFieldsProofs.Z.Cont χ) (hSf : S.Finite) (hS : ∀ σ w, Induces ι σ w → w ∈ S)
    {y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (hy : ∀ w, Valued.v (y.val w) = 1) : ∃ N : ℕ, 0 < N ∧ smH ι χ k y ^ N = 1 := by
  let y' : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := y * (∏ w ∈ hSf.toFinset, localIdeleHom₂ w (loc w y))⁻¹
  have hy' : smH ι χ k y' = 1 := by
    refine smoothPartHom_eq_one_of_unit_outside ι χ k hS fun v => ?_
    have e : loc v y' = if v ∈ S then 1 else loc v y := by
      simp only [y', map_mul, map_inv, map_prod]
      by_cases hv : v ∈ S
      · rw [Finset.prod_eq_single v (fun b _ hb => localComponent_localIdele_of_ne hb.symm _) (fun h => absurd (hSf.mem_toFinset.2 hv) h),
          localComponent_localIdele_self, mul_inv_cancel, if_pos hv]
      · rw [Finset.prod_eq_one fun b hb => localComponent_localIdele_of_ne (fun e => hv (by rw [e]; exact hSf.mem_toFinset.1 hb)) _, inv_one,
          mul_one, if_neg hv]
    constructor
    · intro hv
      rw [← loc_val, e, if_pos hv, Units.val_one]
    · intro hv
      rw [← loc_val, e, if_neg hv]
      exact hy v
  choose N hN hN1 using fun w : ArtinAllFieldsProofs.Z.FinitePlaceType K => exists_smoothPartHom_localUnit_pow_eq_one ι χ k hA hC (w := w) (x := loc w y) (hy w)
  refine ⟨∏ w ∈ hSf.toFinset, N w, Finset.prod_pos fun w _ => hN w, ?_⟩
  have e : y = y' * ∏ w ∈ hSf.toFinset, localIdeleHom₂ w (loc w y) := by simp [y']
  rw [e, map_mul, hy', one_mul, map_prod, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun w hw => ?_
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N hw
  rw [hd, pow_mul, hN1, one_pow]

theorem purity (h : ∀ γ : (𝓞 K)ˣ, ∏ σ : K →+* ℂ, ‖σ (γ : K)‖ ^ (k σ) = 1) :
    ∃ r : ℝ, ∀ l : Kˣ, ∏ σ : K →+* ℂ, ‖σ (l : K)‖ ^ (-k σ) = (|(Algebra.norm ℚ (l : K) : ℚ)| : ℝ) ^ (-r) := by
  let W : InfinitePlace K → ℝ := fun v => ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v), (k σ : ℝ)
  have hlog : ∀ x : K, x ≠ 0 → ∀ e : (K →+* ℂ) → ℤ, Real.log (∏ σ : K →+* ℂ, ‖σ x‖ ^ (e σ)) =
      ∑ v : InfinitePlace K, (∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v), (e σ : ℝ)) * Real.log (v x) := by
    intro x hx e
    rw [Real.log_prod fun σ _ => zpow_ne_zero _ (norm_ne_zero_iff.2 ((map_ne_zero σ).2 hx)),
      ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Real.log_zpow, ← (Finset.mem_filter.1 hσ).2, InfinitePlace.apply]
  let m : InfinitePlace K → ℝ := fun v => (v.mult : ℝ)
  have hm : ∀ v, m v ≠ 0 := fun v => Nat.cast_ne_zero.2 InfinitePlace.mult_ne_zero
  let r : ℝ := W w₀ / m w₀
  let f : logSpace K →ₗ[ℝ] ℝ := ∑ v : {v : InfinitePlace K // v ≠ w₀}, (W v.1 / m v.1 - r) • LinearMap.proj v
  have hf : ∀ z, f z = ∑ v : {v : InfinitePlace K // v ≠ w₀}, (W v.1 / m v.1 - r) * z v := fun z => by simp [f]
  have hsplit : ∀ g : InfinitePlace K → ℝ, ∑ v, g v = g w₀ + ∑ v : {v : InfinitePlace K // v ≠ w₀}, g v.1 := fun g => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), Finset.sum_subtype (Finset.univ.erase w₀) (p := (· ≠ w₀)) (by simp)]
  have h0 : f = 0 := by
    refine LinearMap.ext_on (unitLattice_span_eq_top K) fun z hz => ?_
    obtain ⟨γ, -, rfl⟩ := Submodule.mem_map.1 hz
    obtain ⟨γ, rfl⟩ := Additive.ofMul.surjective γ
    have hg : ((γ : 𝓞 K) : K) ≠ 0 := by simp
    have a1 := hlog _ hg k
    rw [h γ, Real.log_one, hsplit] at a1
    have a2 := sum_logEmbedding_component γ
    simp only [logEmbedding_component] at a2
    rw [LinearMap.zero_apply, hf]
    show ∑ v : {v : InfinitePlace K // v ≠ w₀}, (W v.1 / m v.1 - r) * logEmbedding K (Additive.ofMul γ) v = 0
    simp only [logEmbedding_component, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [a2, Finset.sum_congr rfl (g := fun v => W v.1 * Real.log (v.1 (γ : K))) fun v _ => by
      rw [← mul_assoc, show ((v.1.mult : ℕ) : ℝ) = m v.1 from rfl, div_mul_cancel₀ _ (hm v.1)]]
    rw [show r * (-((InfinitePlace.mult (w₀ : InfinitePlace K) : ℕ) : ℝ) * Real.log (w₀ (γ : K))) =
      -(W w₀ * Real.log (w₀ (γ : K))) by simp only [r, m]; field_simp]
    linarith
  have hW : ∀ v, W v = r * m v := by
    intro v
    rcases eq_or_ne v w₀ with rfl | hv
    · simp only [r]; rw [div_mul_cancel₀ _ (hm _)]
    · have := hf (Pi.single ⟨v, hv⟩ 1)
      rw [h0, LinearMap.zero_apply, Finset.sum_eq_single ⟨v, hv⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp),
        Pi.single_eq_same, mul_one, eq_comm, sub_eq_zero, div_eq_iff (hm v)] at this
      exact this
  refine ⟨r, fun l => ?_⟩
  have hl : (l : K) ≠ 0 := l.ne_zero
  have hn : (0 : ℝ) < (|(Algebra.norm ℚ (l : K) : ℚ)| : ℝ) := abs_pos.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hl))
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (Finset.prod_pos fun σ _ => zpow_pos (norm_pos_iff.2 ((map_ne_zero σ).2 hl)) _))
    (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hn _)) ?_
  rw [hlog _ hl, Real.log_rpow hn]
  push_cast
  rw [Finset.sum_congr rfl (g := fun v : InfinitePlace K => -r * ((v.mult : ℝ) * Real.log (v (l : K)))) fun v _ => by
    rw [Finset.sum_neg_distrib, show (∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v), (k σ : ℝ)) = W v from rfl, hW]
    ring, ← Finset.mul_sum]
  congr 1
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun v _ => pow_ne_zero _ ((map_ne_zero v).2 hl)]
  simp only [Real.log_pow]

end char

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
