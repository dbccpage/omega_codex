import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v)
include na
theorem abv_rootOfUnity_sub_one_le {u μ : F} (h : IsPrimitiveRoot u p) (m : μ ^ p = 1) : v (μ - 1) ≤ v (u - 1) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one m
  have : v u = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg u) hp.out.ne_zero).1 (by rw [← map_pow, h.pow_eq_one, map_one])
  simpa using abv_pow_sub_pow_le_abv_sub na this.le (map_one v).le i
theorem a5_et {u G y : F} (h : IsPrimitiveRoot u p) (u1 : v (u - 1) < 1) (vG : v G ≤ 1) (e : y ^ p = 1 + (u - 1) ^ p * G) (σ : F →+* F) (su : σ u = u)
    (sy : σ (y ^ p) = y ^ p) (hs : ∀ a, v a ≤ 1 → v (σ a - a) < 1) : σ y = y := by
  have p0 := hp.out.ne_zero
  have u0 : u - 1 ≠ 0 := sub_ne_zero.2 (h.ne_one hp.out.one_lt)
  have e1 : v (y ^ p - 1) ≤ v (u - 1) ^ p := by
    rw [e, add_sub_cancel_left, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) vG
  have vy : v y = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg y) p0).1 (by
    rw [← map_pow, ← map_one v]
    exact abv_eq_of_abv_sub_lt₂ na (e1.trans_lt (by rw [map_one]; exact pow_lt_one₀ (v.nonneg _) u1 p0)))
  have y0 : y ≠ 0 := fun k => by simp [k] at vy
  have vz : v (y - 1) ≤ v (u - 1) := by
    by_contra! k
    have e2 := h.pow_sub_pow_eq_prod_sub_mul y 1 hp.out.pos
    rw [one_pow] at e2
    rw [e2, map_prod, Finset.prod_congr rfl (g := fun _ => v (y - 1)) fun μ m => abv_eq_of_abv_sub_lt₂ na (by
      rw [mul_one, show y - μ - (y - 1) = -(μ - 1) by ring, v.map_neg]
      exact (abv_rootOfUnity_sub_one_le na h ((Polynomial.mem_nthRootsFinset hp.out.pos _).1 m)).trans_lt k), Finset.prod_const, h.card_nthRootsFinset] at e1
    exact (pow_lt_pow_left₀ k (v.nonneg _) p0).not_ge e1
  by_contra n
  have m : (σ y / y) ^ p = 1 := by rw [div_pow, ← map_pow, sy, div_self (pow_ne_zero _ y0)]
  have pr : IsPrimitiveRoot (σ y / y) p := by
    have := IsPrimitiveRoot.orderOf (σ y / y)
    rwa [orderOf_eq_prime m fun k => n ((div_eq_one_iff_eq y0).1 k)] at this
  have k := hs ((y - 1) / (u - 1)) (by rw [map_div₀]; exact div_le_one_of_le₀ vz (v.nonneg _))
  rw [map_div₀ σ, σ.map_sub, σ.map_sub, su, σ.map_one, show (σ y - 1) / (u - 1) - (y - 1) / (u - 1) = (σ y / y - 1) * y / (u - 1) by field_simp; ring,
    map_div₀, map_mul, vy, mul_one, div_lt_one (v.pos u0)] at k
  exact k.not_ge (abv_rootOfUnity_sub_one_le na pr h.pow_eq_one)
omit hp na in
theorem a5_iso (σ : F →+* F) {c : F} (c0 : c ≠ 0) (c1 : v c < 1) (sc : σ c = c) (h : ∀ a, v (σ a) < 1 ↔ v a < 1) (a : F) : v (σ a) = v a := by
  obtain ⟨t, t0, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 (AbsoluteValue.isEquiv_iff_lt_one_iff.2 h : (v.comp σ.injective).IsEquiv v)
  have e1 : v c ^ t = v c ^ (1 : ℝ) := by rw [Real.rpow_one]; exact (congrArg (v · ^ t) sc).symm.trans (congrFun e c)
  rw [Real.rpow_right_inj (v.pos c0) c1.ne] at e1
  exact (Real.rpow_one _).symm.trans (e1 ▸ congrFun e a)
omit hp na in
theorem a5_log {k I : Type} [Field k] [Algebra k F] (D : Derivation k F F) (s : Finset I) (y : I → F) (c : I → ℤ) (h : ∀ i, y i ≠ 0) :
    D (∏ i ∈ s, y i ^ c i) / ∏ i ∈ s, y i ^ c i = ∑ i ∈ s, c i * (D (y i) / y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s n ih =>
    have := h i
    have : ∏ i ∈ s, y i ^ c i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h i)
    have := zpow_ne_zero (c i) (h i)
    rw [Finset.prod_insert n, Finset.sum_insert n, ← ih, D.leibniz, D.leibniz_zpow, zpow_sub_one₀ (h i)]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
    ring
end
theorem a5_cnt {p : ℕ} [hp : Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O : Subgroup Y.Q) (o : IsOpen (O : Set Y.Q)) (I : O → Prop) {h : ℕ} (eh : h = O.index * (Y.g - 1) + 1)
    (le : Nat.card {l : O →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O, I d → l d = 1} ≤ p ^ h) (P : ℕ → Prop)
    (hP : ∀ n (l : Fin n → O →* Multiplicative (ZMod p)), (∀ i, Continuous (l i)) → (∀ c : Fin n → ℤ, (∀ d, I d → ∏ i, l i d ^ c i = 1) → ∀ i, (p : ℤ) ∣ c i) → P n)
    (nP : ¬ P (h + 1)) : P h ∧ Nat.card {l : O →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O, I d → l d = 1} = p ^ h := by
  obtain ⟨h', x, sy⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain rfl : h' = h := ((systemsCocyclesSecondHomology_holds p Y O).2 h' x sy).1.trans eh.symm
  obtain ⟨-, z, -, sf⟩ := sy
  let H : Submodule (ZMod p) (O → ZMod p) :=
    { carrier := {f | Continuous f ∧ ∀ a b, f (a * b) = f a + f b}
      add_mem' := fun {f g} a b => ⟨a.1.add b.1, fun s t => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
      zero_mem' := ⟨continuous_const, by simp⟩
      smul_mem' := fun c f a => ⟨continuous_const.mul a.1, fun s t => by simp only [Pi.smul_apply, a.2, smul_add]⟩ }
  let Λ : H → O →* Multiplicative (ZMod p) := fun f => MonoidHom.mk' (fun d => ofAdd (f.1 d)) f.2.2
  have hz : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  have u := fun α β => sf.2.2 _ hz α β (by simp [rel])
  let ev : H →ₗ[ZMod p] (SeriesGrowthTranscendence.Ix h' → ZMod p) := (LinearMap.funLeft _ _ z).comp H.subtype
  have bj : Function.Bijective ev := by
    refine ⟨fun f g e => ?_, fun w => ?_⟩
    · have := (u _ _).unique (y₁ := Λ f) (y₂ := Λ g) ⟨(IsLocallyConstant.iff_continuous _).2 f.2.1, rfl, rfl⟩
        ⟨(IsLocallyConstant.iff_continuous _).2 g.2.1, funext fun i => (congrFun e (.inl i)).symm, funext fun i => (congrFun e (.inr i)).symm⟩
      exact Subtype.ext (funext fun d => DFunLike.congr_fun this d)
    · obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := u (w ∘ .inl) (w ∘ .inr)
      exact ⟨⟨fun d => (t d).toAdd, t1.continuous, t.map_mul⟩, funext fun i => i.rec (congrFun t2) (congrFun t3)⟩
  have : Module.Finite (ZMod p) H := .of_injective ev bj.1
  have fH : Module.finrank (ZMod p) H = h' + h' := by rw [(LinearEquiv.ofBijective ev bj).finrank_eq]; simp
  let U : Submodule (ZMod p) H :=
    { carrier := {f | ∀ d, I d → f.1 d = 0}
      add_mem' := fun {f g} a b d k => by simp [a d k, b d k]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c f a d k => by simp [a d k] }
  have cU : Nat.card {l : O →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O, I d → l d = 1} = p ^ Module.finrank (ZMod p) U := by
    refine Eq.trans ?_ ((Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)).trans (by rw [Nat.card_zmod]))
    exact Nat.card_congr ⟨fun l => ⟨⟨fun d => (l.1 d).toAdd, l.2.1, l.1.map_mul⟩, l.2.2⟩, fun f => ⟨Λ f.1, f.1.2.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  have q := U.finrank_quotient_add_finrank
  have k : ∀ n ≤ Module.finrank (ZMod p) (H ⧸ U), P n := fun n hn => by
    obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank hn
    choose f hf using fun i => U.mkQ_surjective (b i)
    refine hP n (fun i => Λ (f i)) (fun i => (f i).2.1) fun c hc i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Fintype.linearIndependent_iff.1 hb (fun i => c i) ?_ i)
    simp only [← hf, ← map_smul, ← map_sum]
    refine (Submodule.Quotient.mk_eq_zero U).2 fun d k => ?_
    have : toAdd (∏ i, ofAdd ((f i).1 d) ^ c i) = 0 := congrArg toAdd (hc d k)
    simpa [toAdd_prod] using this
  rw [cU] at le ⊢
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 le
  have : ¬ h' + 1 ≤ _ := fun a => nP (k _ a)
  exact ⟨k _ (by omega), by congr 1; omega⟩
end ProPGrothendieck.CurveTowers.G
