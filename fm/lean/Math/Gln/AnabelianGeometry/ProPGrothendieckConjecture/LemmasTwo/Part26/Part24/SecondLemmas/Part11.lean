import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {H : Subgroup X.P} {s : X.P} (hs : s ∈ Subgroup.normalizer (H : Set X.P)) {θ ζ : Qb p} {m : ℕ} {E : H → ℤ_[p]} {y ξ : X.T.KK}
omit hs in
theorem exists_kummer_root_of_mem_homClassModule (oH : IsOpen (H : Set X.P)) (hθ : IsPrimitiveRoot θ (p ^ m)) (hE : E ∈ HomClassModule p) : ∃ y ≠ 0, ∀ d : H, X.T.af d y = θ ^ (E d).appr m • y := by
  have cE : Continuous (classAsMonoidHom hE) := continuous_ofAdd.comp (mem_Hm_iff_continuous_additive.1 hE).1
  obtain ⟨U, u, j⟩ := g2_op cE m
  exact exists_ne_zero_resolvent_act_eq_smul X.T ⟨H, oH⟩ ((g2c hθ.1).comp (classAsMonoidHom hE)) (Subgroup.isOpen_mono (fun d b => (g2_c1 hθ _).2 ((j d).1 b)) u)
theorem towerAction_norm_eq_pow_appr_sum_smul (h1 : θ ^ p ^ m = 1) (kr : ∀ d : H, X.T.af d y = θ ^ (E d).appr m • y) (l : ℕ) (d : H) :
    X.T.af ((conjugationOnSubgroup hs ^ (l - 1) : MulAut H) d) (∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y) = θ ^ ((∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E d).appr m • ∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y := by
  have key : ∀ j t : ℕ, (((conjugationOnSubgroup hs ^ (j + t) : MulAut H) d : H) : X.P) * s ^ j = s ^ j * ((conjugationOnSubgroup hs ^ t : MulAut H) d : H) := fun j t => by
    have a := conj_zpow_apply_coe H s (conjugationOnSubgroup hs) (o3_k hs) ((j + t : ℕ) : ℤ) d
    have b := conj_zpow_apply_coe H s (conjugationOnSubgroup hs) (o3_k hs) (t : ℤ) d
    rw [zpow_natCast, zpow_natCast] at a b
    rw [a, b, pow_add]; group
  have st : ∀ j ∈ Finset.range l, X.T.af ((conjugationOnSubgroup hs ^ (l - 1) : MulAut H) d) ((elementAsConstantAlgEquiv X s ^ j) y) = algebraMap _ _ (g2c h1 (ofAdd (E ((conjugationOnSubgroup hs ^ (l - 1 - j) : MulAut H) d)))) * (elementAsConstantAlgEquiv X s ^ j) y := fun j hj => by
    have jl : j + (l - 1 - j) = l - 1 := by have := Finset.mem_range.1 hj; omega
    have e := key j (l - 1 - j)
    rw [jl] at e
    rw [elementAsConstantAlgEquiv_pow_apply, ← af_mul_apply, e, af_mul_apply, kr, fieldAction_smul, Algebra.smul_def]; rfl
  rw [map_prod, Finset.prod_congr rfl st, Finset.prod_mul_distrib, ← map_prod, ← map_prod, ← ofAdd_sum, Finset.sum_range_reflect (fun j => E ((conjugationOnSubgroup hs ^ j : MulAut H) d)) l, ← o3_ev, Algebra.smul_def]; rfl
theorem o3_n0 (h1 : θ ^ p ^ m = 1) (kr : ∀ d : H, X.T.af d y = θ ^ (E d).appr m • y) {l : ℕ} (hN : (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E = 0) :
    ∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y ∈ fx (Qb p) X.T.af H := (tower_mem_fixedField_iff X.T _ _).2 fun d hd => by
  obtain ⟨d', e⟩ := (conjugationOnSubgroup hs ^ (l - 1) : MulAut H).surjective ⟨d, hd⟩
  have := towerAction_norm_eq_pow_appr_sum_smul hs h1 kr l d'
  rw [e, hN] at this
  exact this.trans ((congrArg (· • _) (g2c h1).map_one).trans (one_smul _ _))
theorem o3_n1 (hθ : IsPrimitiveRoot θ (p ^ m)) (y0 : y ≠ 0) (kr : ∀ d : H, X.T.af d y = θ ^ (E d).appr m • y) {l : ℕ} (hB : ∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y ∈ fx (Qb p) X.T.af H) (d : H) :
    (p : ℤ_[p]) ^ m ∣ (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E d := by
  have := towerAction_norm_eq_pow_appr_sum_smul hs hθ.1 kr l d
  rw [(tower_mem_fixedField_iff X.T _ _).1 hB _ (Subtype.prop _), Algebra.smul_def, eq_comm, mul_eq_right₀ (Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 y0), map_eq_one_iff _ (algebraMap (Qb p) X.T.KK).injective] at this
  exact (g2_c1 hθ _).1 this
theorem o3_b1 (ly : LayerLevelsStatement) (oH : IsOpen (H : Set X.P)) (z : IsPrimitiveRoot ζ p) {l : ℕ} (hN : (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E = 0) (y0 : y ≠ 0) (kr : ∀ d : H, X.T.af d y = ζ ^ (E d).appr 1 • y) :
    CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (y ^ p) :=
  ⟨((ly p X ⟨H, oH⟩ p _ hp.1.ne_zero rfl).2.2.2.1 (y ^ p)).2 ⟨pow_ne_zero _ y0, pow_prime_mem_fixedField_of_eigenvector z kr, y, rfl⟩, _, o3_n0 hs (m := 1) (by rw [pow_one]; exact z.1) kr hN, by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => map_pow _ _ _⟩
theorem exists_projection_to_norm_zero_classes {l : ℕ} (hl : l.Prime) (lp : l ≠ p) (sl : s ^ l ∈ H) (hE : E ∈ HomClassModule p) : ∃ w ∈ HomClassModule p, (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) w = 0 ∧
    ∀ n : ℕ, (∀ d, (p : ℤ_[p]) ^ n ∣ (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E d) → ∀ d, (p : ℤ_[p]) ^ n ∣ E d - w d := by
  obtain ⟨u, ul⟩ := o3_u (p := p) hl lp
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j := ⟨_, rfl⟩
  rw [← hN]
  have pM : ∀ (j : ℕ), ∀ x ∈ HomClassModule p, (conjugationOnFunctions p hs ^ j) x ∈ HomClassModule p := fun j => j.rec (fun x h => h) fun j ih x h => by rw [pow_succ]; exact ih _ (o3_cM hs h)
  have NM : N E ∈ HomClassModule p := by rw [hN, LinearMap.sum_apply]; exact (HomClassModule p).sum_mem fun j _ => pM j E hE
  have cN : conjugationOnFunctions p hs (N E) = N E := sub_eq_zero.1 (by
    show (conjugationOnFunctions p hs - 1) (N E) = 0
    rw [← Module.End.mul_apply, hN, mul_geom_sum, LinearMap.sub_apply, o3_cl hs sl hE, Module.End.one_apply, sub_self])
  have pj : ∀ j : ℕ, (conjugationOnFunctions p hs ^ j) (N E) = N E := fun j => j.rec rfl fun j ih => by rw [pow_succ, Module.End.mul_apply, cN, ih]
  have gN : ∀ x, (∀ j : ℕ, (conjugationOnFunctions p hs ^ j) x = x) → N x = (l : ℤ_[p]) • x := fun x h => by
    rw [hN, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have NN : N (N E) = (l : ℤ_[p]) • N E := gN _ pj
  refine ⟨E - u • N E, (HomClassModule p).sub_mem hE ((HomClassModule p).smul_mem u NM), by rw [map_sub, map_smul, NN, smul_smul, ul, one_smul, sub_self], fun n h d => ?_⟩
  show (p : ℤ_[p]) ^ n ∣ E d - (E d - u * N E d)
  rw [sub_sub_cancel]; exact (h d).mul_left u
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
