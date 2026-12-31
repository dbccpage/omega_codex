import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Lattice
import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Permutation
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.CyclicAction
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormIndex.RamifiedPlaces

noncomputable section
namespace ClassFieldTheory
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open GroupIndex HerbrandQuotient AlgebraicNumberTheory
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

section
open InfinitePlace

def shiftedLog : (𝓞 L)ˣ × Multiplicative ℤ →* Multiplicative (InfinitePlace L → ℝ) where
  toFun p := Multiplicative.ofAdd fun w =>
    Real.log (w ((p.1 : 𝓞 L) : L)) + ((Multiplicative.toAdd p.2 : ℤ) : ℝ)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext w
    simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    funext w
    simp [Real.log_mul]
    ring

omit [NumberField L] in
theorem toAdd_shiftedLog (p : (𝓞 L)ˣ × Multiplicative ℤ) (w : InfinitePlace L) :
    Multiplicative.toAdd (shiftedLog p) w =
      Real.log (w ((p.1 : 𝓞 L) : L)) + ((Multiplicative.toAdd p.2 : ℤ) : ℝ) := rfl

theorem finite_norm_shiftedLog_le_one : {x : (𝓞 L)ˣ × Multiplicative ℤ | ‖Multiplicative.toAdd (shiftedLog x)‖ ≤ 1}.Finite := by
  have h2 : {u : (𝓞 L)ˣ | ∀ w : InfinitePlace L, w ((u : 𝓞 L) : L) ≤ Real.exp 2}.Finite := by
    refine Set.Finite.of_finite_image ?_ (coe_injective L).injOn
    refine (Embeddings.finite_of_norm_le L ℂ (Real.exp 2)).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u.val.prop, (le_iff_le _ _).mp hu⟩
  refine (h2.prod ((Set.finite_Icc (-1 : ℤ) 1).preimage Multiplicative.toAdd.injective.injOn)).subset ?_
  intro p hp
  have hb : ∀ w : InfinitePlace L, |Real.log (w ((p.1 : 𝓞 L) : L)) + ((Multiplicative.toAdd p.2 : ℤ) : ℝ)| ≤ 1 := by
    intro w
    rw [← toAdd_shiftedLog, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ w).trans hp
  have hsum := sum_mult_mul_log p.1
  have hm : (0:ℝ) < ∑ w : InfinitePlace L, (mult w : ℝ) :=
    Finset.sum_pos (fun w _ => Nat.cast_pos.2 mult_pos) Finset.univ_nonempty
  have hk : |((Multiplicative.toAdd p.2 : ℤ) : ℝ)| * ∑ w : InfinitePlace L, (mult w : ℝ)
      ≤ 1 * ∑ w : InfinitePlace L, (mult w : ℝ) := by
    calc _ = |∑ w : InfinitePlace L, (mult w : ℝ) *
            (Real.log (w ((p.1 : 𝓞 L) : L)) + ((Multiplicative.toAdd p.2 : ℤ) : ℝ))| := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [hsum, zero_add, abs_mul, abs_of_pos hm, mul_comm]
      _ ≤ _ := by
          rw [one_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hb w)
  have hk1 : |((Multiplicative.toAdd p.2 : ℤ) : ℝ)| ≤ 1 := le_of_mul_le_mul_right hk hm
  refine ⟨fun w => ?_, ?_⟩
  · rw [← Real.log_le_iff_le_exp (pos_at_place _ w)]
    linarith [(abs_le.1 (hb w)).2, (abs_le.1 hk1).1]
  · have : |Multiplicative.toAdd p.2| ≤ (1 : ℤ) := by exact_mod_cast hk1
    exact abs_le.1 this

theorem span_range_shiftedLog :
    Submodule.span ℝ (Set.range fun x => Multiplicative.toAdd (shiftedLog (L := L) x)) = ⊤ := by
  set S := Submodule.span ℝ (Set.range fun x => Multiplicative.toAdd (shiftedLog (L := L) x)) with hS
  have hone : (fun _ => 1 : InfinitePlace L → ℝ) ∈ S := by
    refine Submodule.subset_span ⟨(1, Multiplicative.ofAdd 1), ?_⟩
    funext w
    simp [toAdd_shiftedLog]
  let Q : logSpace L →ₗ[ℝ] (InfinitePlace L → ℝ) :=
    { toFun := fun g w =>
        if h : w = w₀ then -(∑ i, g i) / mult w else g ⟨w, h⟩ / mult w
      map_add' := fun g g' => by
        funext w
        by_cases h : w = w₀ <;> simp [h, Finset.sum_add_distrib] <;> ring
      map_smul' := fun c g => by
        funext w
        by_cases h : w = w₀ <;> simp [h, ← Finset.mul_sum] <;> ring }
  have hQ : LinearMap.range Q ≤ S := by
    rw [LinearMap.range_eq_map, ← unitLattice_span_eq_top, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨(Additive.toMul u, 1), ?_⟩
    funext w
    have hm : (mult w : ℝ) ≠ 0 := mult_coe_ne_zero
    simp only [toAdd_shiftedLog, toAdd_one, Int.cast_zero, add_zero]
    change _ = Q (logEmbedding L (Additive.ofMul (Additive.toMul u))) w
    by_cases h : w = w₀
    · subst h
      simp only [Q, LinearMap.coe_mk, AddHom.coe_mk, dite_true, sum_logEmbedding_component]
      field_simp
    · simp only [Q, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h, logEmbedding_component]
      field_simp
  rw [eq_top_iff]
  intro v _
  have hm : (0:ℝ) < ∑ w : InfinitePlace L, (mult w : ℝ) :=
    Finset.sum_pos (fun w _ => Nat.cast_pos.2 mult_pos) Finset.univ_nonempty
  set c : ℝ := (∑ w : InfinitePlace L, (mult w : ℝ) * v w) / ∑ w : InfinitePlace L, (mult w : ℝ)
  have hz : ∑ w : InfinitePlace L, (mult w : ℝ) * (v w - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c]
    field_simp
    ring
  have hv : v = Q (fun w => (mult w.1 : ℝ) * (v w.1 - c)) + c • (fun _ => 1) := by
    funext w
    have hmw : (mult w : ℝ) ≠ 0 := mult_coe_ne_zero
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hz
    by_cases h : w = w₀
    · subst h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Q, LinearMap.coe_mk,
        AddHom.coe_mk, dite_true]
      rw [eq_neg_of_add_eq_zero_right hz]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Q, LinearMap.coe_mk,
        AddHom.coe_mk, dif_neg h]
      field_simp
      ring
  rw [hv]
  exact S.add_mem (hQ (LinearMap.mem_range_self _ _)) (S.smul_mem c hone)

def placePerm (σ : Gal(L/K)) : Equiv.Perm (InfinitePlace L) := MulAction.toPermHom Gal(L/K) _ σ⁻¹

omit [NumberField K] [NumberField L] in
theorem placePerm_apply (σ : Gal(L/K)) (w : InfinitePlace L) (x : L) : placePerm σ w x = w (σ x) := rfl

omit [NumberField K] [NumberField L] in
theorem orbit_zpowers_placePerm (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (w : InfinitePlace L) :
    MulAction.orbit (Subgroup.zpowers (placePerm σ)) w = MulAction.orbit Gal(L/K) w := by
  ext w'
  constructor
  · rintro ⟨⟨_, k, rfl⟩, rfl⟩
    refine ⟨σ⁻¹ ^ k, ?_⟩
    change _ = (MulAction.toPermHom Gal(L/K) _ σ⁻¹ ^ k) w
    rw [← map_zpow]
    rfl
  · rintro ⟨τ, rfl⟩
    obtain ⟨k, rfl⟩ := hσ τ
    refine ⟨⟨placePerm σ ^ (-k), -k, rfl⟩, ?_⟩
    change (MulAction.toPermHom Gal(L/K) _ σ⁻¹ ^ (-k)) w = _
    rw [← map_zpow, inv_zpow', neg_neg]
    rfl

theorem finrank_div_minimalPeriod_placePerm [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (w : InfinitePlace L) :
    Module.finrank K L / Function.minimalPeriod (placePerm σ) w =
      if (w.comap (algebraMap K L)).IsUnramifiedIn L then 1 else 2 := by
  have hp : Function.minimalPeriod (placePerm σ) w = Nat.card (MulAction.orbit Gal(L/K) w) := by
    rw [← orbit_zpowers_placePerm σ hσ w, Nat.card_eq_fintype_card]
    exact MulAction.minimalPeriod_eq_card (a := placePerm σ) (b := w)
  have h : Nat.card (MulAction.orbit Gal(L/K) w) * Nat.card (MulAction.stabilizer Gal(L/K) w) =
      Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gal(L/K) w)
  have hpos : 0 < Nat.card (MulAction.orbit Gal(L/K) w) := by
    have := (MulAction.nonempty_orbit (M := Gal(L/K)) w).to_subtype
    exact Nat.card_pos
  rw [hp, ← h, Nat.mul_div_cancel_left _ hpos, card_stabilizer]
  exact if_congr isUnramifiedIn_comap.symm rfl rfl

theorem prod_finrank_div_minimalPeriod_placePerm [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) :
    ∏ o : Quotient (MulAction.orbitRel (Subgroup.zpowers (placePerm σ)) (InfinitePlace L)),
      Module.finrank K L / Function.minimalPeriod (placePerm σ) o.out = 2 ^ nrRamifiedPlaces K L := by
  let e : Quotient (MulAction.orbitRel (Subgroup.zpowers (placePerm σ)) (InfinitePlace L)) ≃
      InfinitePlace K :=
    (Quotient.congrRight fun a b => by
      rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, orbit_zpowers_placePerm σ hσ]).trans
      (orbitRelEquiv (k := K) (K := L))
  have he : ∀ o, e o = o.out.comap (algebraMap K L) := by
    intro o
    conv_lhs => rw [← Quotient.out_eq o]
    rfl
  calc _ = ∏ v : InfinitePlace K, if v.IsUnramifiedIn L then 1 else 2 := by
        refine Fintype.prod_equiv e _ _ fun o => ?_
        rw [finrank_div_minimalPeriod_placePerm σ hσ, he]
    _ = 2 ^ nrRamifiedPlaces K L := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        rw [nrRamifiedPlaces, Nat.card_eq_fintype_card, Fintype.card_subtype]

end

theorem finrank_mul_cardH0_units [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (a : (𝓞 L)ˣ →* (𝓞 L)ˣ) (ha : ∀ u, (((a u : (𝓞 L)ˣ) : 𝓞 L) : L) = σ ((u : 𝓞 L) : L)) :
    Module.finrank K L * cardH0 a (Module.finrank K L) = 2 ^ nrRamifiedPlaces K L * cardH1 a (Module.finrank K L) := by
  set n := Module.finrank K L with hndef
  have hn : 0 < n := Module.finrank_pos
  have hσn : σ ^ n = 1 := by
    rw [hndef, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have hτ : placePerm σ ^ n = 1 := by
    rw [placePerm, ← map_pow, inv_pow, hσn, inv_one, map_one]
  have haP : HasPeriod a n := hasPeriod_finrank_of_injective a _ (Units.coe_injective L) σ ha
  let a' := a.prodMap (MonoidHom.id (Multiplicative ℤ))
  have ha'P : HasPeriod a' n := ⟨hn, fun p => by
    change (Prod.map a id)^[n] p = p
    rw [Prod.map_iterate]
    exact Prod.ext (haP.2 p.1) (by simp)⟩
  let b : (InfinitePlace L → Multiplicative ℤ) →* (InfinitePlace L → Multiplicative ℤ) :=
    { toFun := fun f w => f (placePerm σ w)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hbit : ∀ (k : ℕ) f w, b^[k] f w = f ((placePerm σ ^ k) w) := by
    intro k
    induction k with
    | zero => intro f w; rfl
    | succ k ih =>
      intro f w
      rw [Function.iterate_succ_apply, ih, pow_succ']
      rfl
  have hbP : HasPeriod b n := ⟨hn, fun f => by
    funext w
    rw [hbit, hτ]
    rfl⟩
  let s : (InfinitePlace L → ℝ) →ₗ[ℝ] (InfinitePlace L → ℝ) := LinearMap.funLeft ℝ ℝ (placePerm σ)
  have hsit : ∀ (k : ℕ) f w, (s ^ k) f w = f ((placePerm σ ^ k) w) := by
    intro k
    induction k with
    | zero => intro f w; rfl
    | succ k ih =>
      intro f w
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ']
      rfl
  have hs : s ^ n = 1 := by
    refine LinearMap.ext fun f => funext fun w => ?_
    rw [hsit, hτ]
    rfl
  let g : (InfinitePlace L → Multiplicative ℤ) →* Multiplicative (InfinitePlace L → ℝ) :=
    { toFun := fun x => Multiplicative.ofAdd fun w => ((Multiplicative.toAdd (x w) : ℤ) : ℝ)
      map_one' := by
        apply Multiplicative.toAdd.injective
        funext w
        simp
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        funext w
        simp }
  have hgfin : {x | ‖Multiplicative.toAdd (g x)‖ ≤ 1}.Finite := by
    refine (Set.Finite.pi' fun _ : InfinitePlace L =>
      (Set.finite_Icc (-1 : ℤ) 1).preimage Multiplicative.toAdd.injective.injOn).subset ?_
    intro x hx w
    have h := (norm_le_pi_norm (Multiplicative.toAdd (g x)) w).trans hx
    rw [Real.norm_eq_abs] at h
    change |((Multiplicative.toAdd (x w) : ℤ) : ℝ)| ≤ 1 at h
    have : |Multiplicative.toAdd (x w)| ≤ (1 : ℤ) := by exact_mod_cast h
    exact abs_le.1 this
  have hgs : Submodule.span ℝ (Set.range fun x => Multiplicative.toAdd (g x)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (InfinitePlace L)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨Pi.mulSingle i (Multiplicative.ofAdd 1), ?_⟩
    funext w
    by_cases h : w = i
    · subst h
      simp [g]
    · simp [g, h]
  obtain ⟨hfk, hfd⟩ := finite_ker_and_discrete_range (shiftedLog (L := L)) finite_norm_shiftedLog_le_one
  obtain ⟨hgk, hgd⟩ := finite_ker_and_discrete_range g hgfin
  have := fg_units_ringOfIntegers (K := L)
  have h := cardH_mul_of_lattice n a' b ha'P hbP s hs shiftedLog g hfk hgk
    (fun x => by
      funext w
      change Real.log (w (((a x.1 : (𝓞 L)ˣ) : 𝓞 L) : L)) + _ = Real.log (placePerm σ w ((x.1 : 𝓞 L) : L)) + _
      rw [ha, placePerm_apply]
      rfl)
    (fun x => by funext w; rfl) hfd hgd span_range_shiftedLog hgs
  obtain ⟨hb1, hb0⟩ := cardH_permutation (placePerm σ) n hn hτ b (fun _ _ => rfl)
  rw [prod_finrank_div_minimalPeriod_placePerm σ hσ] at hb0
  obtain ⟨hp0, hp1⟩ := cardH_prodMap n a (MonoidHom.id (Multiplicative ℤ))
  obtain ⟨hi0, hi1⟩ := cardH_id_int n hn
  rw [hb0, hb1, hp0, hp1, hi0, hi1, mul_one, mul_one] at h
  linarith

end ClassFieldTheory
