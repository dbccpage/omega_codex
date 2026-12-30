import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.TruncatedPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP MvPolynomial
namespace Vl
variable {k G V ι κ σ ν ν' μ : Type} [CommRing k] [Group G] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype μ]
  [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] [DecidableEq μ] {M : FiniteLengthSystem.{0} k} {α : FiniteLengthSystem.Act G M}
  {e n N : V → ℕ}
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {ψ : PolynomialModuleStructure V k ν} {ψ' : PolynomialModuleStructure V k ν'} {x : M.Sub σ}
abbrev cpS (μ : Type) [Fintype μ] (x : M.Sub σ) : M.Sub (σ × μ) := Sub.pi fun _ => x
abbrev oneKronecker (ι : Type) [DecidableEq ι] (c : Matrix κ σ k) : Matrix (ι × κ) (ι × σ) k := (1 : Matrix ι ι k) ⊗ₖ c
theorem length_copies_eq_card_mul : lg (cpS μ x) = card μ * lg x := by rw [length_pi₂]; simp
theorem scal_le {t : Matrix σ σ k} (r : k) (h : ∀ a' a, t a' a = if a' = a then r else 0) : x.map t ≤ x :=
  (congrArg (Sub.map · x) (show t = r • 1 by ext; simp [h, one_apply])).trans_le ((sub_map_smul_le _ _ _).trans_eq (Sub.map_one _))
theorem copy_map_oneKronecker_le (c : Matrix κ μ k) : (cpS μ x).map (oneKronecker σ c) ≤ cpS κ x := pi_map_pi fun q' q => scal_le (c q' q) fun _ _ => by simp [one_apply]
theorem copy_map_eq_map_kronecker_one (t : Matrix κ σ k) : cpS μ (x.map t : M.Sub κ) = (cpS μ x).map (t ⊗ₖ (1 : Matrix μ μ k)) := by
  have q : ∀ z a m, act M.W (t ⊗ₖ (1 : Matrix μ μ k)) z (a, m) = act M.W t (fun i => z (i, m)) a := fun z a m => by
    simp [act_apply, Fintype.sum_prod_type, one_apply, ite_smul]
  refine le_antisymm (fun y hy => ?_) (by rintro _ ⟨z, hz, rfl⟩; exact Sub.mem_pi.2 fun m => ⟨_, Sub.mem_pi.1 hz m, funext fun a => (q z a m).symm⟩)
  choose z hz e using Sub.mem_pi.1 hy
  exact ⟨fun p => z p.2 p.1, Sub.mem_pi.2 hz, funext fun p => (q _ p.1 p.2).trans (congrFun (e p.2) p.1)⟩
theorem length_map_of_leftInverse {t : Matrix κ σ k} {s : Matrix σ κ k} (h : s * t = 1) : lg (x.map t : M.Sub κ) = lg x :=
  le_antisymm (length_map_le₆ _ _) (by simpa [Sub.map_map, h] using length_map_le₆ s (x.map t))
theorem transpose_indexMatrix_mul_self {f : σ → κ} (h : f.Injective) : (mx k f)ᵀ * mx k f = 1 := by ext; simp [Matrix.mul_apply, mx, one_apply, h.eq_iff, eq_comm]
variable (k ι e) in
def gen : Matrix ι (ι × ExponentBox₅ e) (MvPolynomial V k) := fun i x => if i = x.1 then monomial (mon x.2) 1 else 0
theorem cyc_eq (w : Matrix ν μ k) : cyc ι e ψ w = atM ψ (gen k ι e) * oneKronecker _ w := by
  ext ⟨i, q⟩ ⟨⟨i', a⟩, m⟩
  refine Eq.symm (Matrix.mul_apply.trans (Eq.symm ?_))
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (i', a) (fun _ _ z => by simp [one_apply_ne z]) (by simp)]
  by_cases h : i = i' <;> simp [cyc, atM, gen, h, Matrix.mul_apply]
theorem evalAtModule_map_C (t : Matrix κ ι k) : atM ψ (t.map C) = t ⊗ₖ (1 : Matrix ν ν k) := by
  ext y x; simp [atM, algebraMap_matrix_apply, one_apply]
theorem gen_mul {t : Matrix (κ × ExponentBox₅ N) σ k} {i s} {p : MvPolynomial V k} (h : ∀ c, t (i, c) s = p.coeff (mon c)) (z : ∀ m, p.coeff m ≠ 0 → ∀ v, m v < N v) :
    (gen k κ N * t.map C : Matrix κ σ _) i s = p := by
  refine Matrix.mul_apply.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun _ _ z => by simp [gen, z.symm]) (by simp)]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (box_sum (e := N) LinearMap.id p fun m a => .inl (z m a))
  simp [gen, h, smul_eq_C_mul, mul_comm]
theorem mul_gen (θ : Matrix κ ι (MvPolynomial V k)) (i s) : (θ * gen k ι n) i s = θ i s.1 * monomial (mon s.2) 1 := by simp [Matrix.mul_apply, gen]
theorem generators_mul_mulCoeffMatrix {θ : Matrix κ ι (MvPolynomial V k)} {i} {s : ι × ExponentBox₅ n} (h : ∀ v, (θ i s.1).degreeOf v + s.2 v < N v) :
    (gen k κ N * (truncatedMulMatrix N n θ).map C : Matrix κ _ _) i s = (θ * gen k ι n) i s := by
  rw [mul_gen]; exact gen_mul (fun _ => rfl) fun _ => lt_of_coeff h
abbrev Val (θ : Matrix κ σ (MvPolynomial V k)) (x : M.Sub σ) (ψ : PolynomialModuleStructure V k ν) : M.Sub (κ × ν) := (cpS ν x).map (atM ψ θ)
variable {θ θ' : Matrix κ σ (MvPolynomial V k)}
theorem val_mono {y} (h : x ≤ y) : Val θ x ψ ≤ Val θ y ψ := Sub.map_mono _ (Sub.pi_mono fun _ => h)
theorem cyc_val {u : M.Sub (ι × ExponentBox₅ e)} (w : Matrix ν μ k) : (cpS μ u).map (cyc ι e ψ w) ≤ Val (gen k ι e) u ψ := by
  rw [cyc_eq, ← Sub.map_map]; exact Sub.map_mono _ (copy_map_oneKronecker_le w)
theorem val_map (θ : Matrix ι κ (MvPolynomial V k)) (t : Matrix κ σ k) : Val θ (x.map t : M.Sub κ) ψ = Val (θ * t.map C) x ψ := by
  rw [Val, copy_map_eq_map_kronecker_one, Sub.map_map, Val, atM_mul, evalAtModule_map_C]
theorem val_congr {B : σ → Prop} (h : x ≤ vanishingOnSubmodule M B) (h' : ∀ i s, ¬B s → θ i s = θ' i s) : Val θ x ψ ≤ Val θ' x ψ := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, hz, funext fun y => Finset.sum_congr rfl fun s _ => ?_⟩
  by_cases u : B s.1
  · rw [show z s = 0 from mem_vanishingOnSubmodule.1 (h (Sub.mem_pi.1 hz s.2)) _ u, _root_.smul_zero, _root_.smul_zero]
  · rw [atM, atM, h' _ _ u]
theorem value_copy_le_of_mul {θ₁ : Matrix κ (σ × μ) (MvPolynomial V k)} (p : μ → MvPolynomial V k) (h : ∀ i s, θ₁ i s = θ i s.1 * p s.2) : Val θ₁ (cpS μ x) ψ ≤ Val θ x ψ :=
  pi_map_le fun q => pi_map_le fun m => by
    refine (Eq.trans (congrArg (Sub.map · x) ?_) (Sub.map_map (atM ψ θ) (.of fun y s => if y.1 = s then ψ (p m) y.2 q else 0) x).symm).trans_le
      (Sub.map_mono _ (map_le_pi fun q' => scal_le (ψ (p m) q' q) fun _ _ => rfl))
    ext y s; simp [atM, h, Matrix.mul_apply, Fintype.sum_prod_type_right]
theorem cyc_le (d : ∀ i s v, (θ i s).degreeOf v ≤ e v) (l : n + e ≤ N) (w : Matrix ν μ k) :
    (cpS μ ((cpS (ExponentBox₅ n) x).map (truncatedMulMatrix N n θ) : M.Sub _)).map (cyc κ N ψ w) ≤ Val θ x ψ :=
  (cyc_val w).trans ((val_map _ _).trans_le (value_copy_le_of_mul (fun a => monomial (mon a) 1) fun i s => (generators_mul_mulCoeffMatrix fun v => by
    have := d i s.1 v; have := (s.2 v).2; have : n v + e v ≤ N v := l v; omega).trans (mul_gen _ _ _)))
variable (k ν) in
abbrev inc (c : μ) : Matrix (μ × ν) ν k := mx k fun q => (c, q)
theorem inc_hom (c : μ) (p) : inc k ν c * ψ p = T0 μ ψ p * inc k ν c := by
  ext ⟨c', q'⟩ q; by_cases h : c' = c <;> simp [Matrix.mul_apply, mx, T0_apply, h]
abbrev dg (y : κ × ExponentBox₅ N × ν) : ℕ := lex y.2.1
theorem map_inclusion_le_vanishingOnSubmodule {P : M.Sub (κ × ν)} (c : ExponentBox₅ N) : P.map (oneKronecker κ (inc k ν c)) ≤ vanishingOnSubmodule M (dg · ≠ lex c) := by
  rintro _ ⟨z, -, rfl⟩
  refine mem_vanishingOnSubmodule.2 fun y h => Finset.sum_eq_zero fun s _ => ?_
  rw [show oneKronecker κ (inc k ν c) y s = 0 from mul_eq_zero_of_right _ (if_neg fun e => h (by rw [dg, e])), _root_.zero_smul]
theorem cnt (α : FiniteLengthSystem.Act G M) {P : M.Sub (κ × ν)} {Z : M.Sub (κ × ExponentBox₅ N × ν)} {f : μ → ExponentBox₅ N} (i : f.Injective)
    (h : ∀ c, P.map (oneKronecker κ (inc k ν (f c))) ≤ pcR dg (lex (f c)) Z) : card μ * lg P ≤ lg Z := by
  rw [← length_copies_eq_card_mul, ← length_map_of_leftInverse (transpose_indexMatrix_mul_self (f := fun s : (κ × ν) × μ => (s.1.1, f s.2, s.1.2)) fun a c h => by
    simp only [Prod.ext_iff, i.eq_iff] at h ⊢; tauto), ← length_graded_over_ring (α := α) (d := dg) (ρ := fun _ => 1) (S := Z) fun _ _ _ => rfl]
  refine sub_length_mono (pi_map_le fun c => ?_)
  rcases isEmpty_or_nonempty (κ × ν) with z | ⟨⟨a, q⟩⟩
  · exact ((congrArg (Sub.map · P) (by ext _ s; exact z.elim s)).trans (Sub.map_zero_matrix _)).le.trans bot_le
  refine (congrArg (Sub.map · P) ?_).le.trans ((h c).trans ((α.one _ _).ge.trans (le_grR (ρ := fun _ => 1) (d := dg) (a, f c, q))))
  ext y s; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
theorem cyc_T {o : ExponentBox₅ N} (h : mon o = 0) (y s) : cyc σ n (T N ψ) (inc k ν o) y s = if y.1 = s.1.1 then ψ (bin k n N y.2.1 s.1.2) y.2.2 s.2 else 0 := by
  simp [cyc, Matrix.mul_apply, mx, T_apply, h, bin]
theorem bin_inv (l : n ≤ N) (c : ExponentBox₅ n) (a : ExponentBox₅ N) : (bin k n N * (bin k n n)⁻¹) a c = if a = (fun v => (c v).castLE (l v)) then 1 else 0 := by
  by_cases h : ∀ v, mon a v < n v
  · obtain ⟨a', e⟩ := ex_mon h
    rw [show (bin k n N * (bin k n n)⁻¹) a c = (bin k n n * (bin k n n)⁻¹) a' c by simp only [Matrix.mul_apply, bin, e], mul_nonsing_inv _ bin_unit, one_apply]
    exact if_congr (by rw [← mon_inj, ← mon_inj, e]; rfl) rfl rfl
  · rw [if_neg fun e => h fun v => by rw [e]; exact (c v).2]
    exact Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (by_contra fun z => h fun v => (bin_le z v).trans_lt (s v).2) _
theorem val_le (α : FiniteLengthSystem.Act G M) (d : ∀ i s v, (θ i s).degreeOf v ≤ e v) (l : n + e ≤ N) :
    (∏ v, n v : ℕ) * lg (Val θ x ψ) ≤ card ν * lg ((cpS (ExponentBox₅ n) x).map (truncatedMulMatrix N n θ) : M.Sub _) := by
  have l' : n ≤ N := fun v => le_self_add.trans (l v)
  rw [← length_copies_eq_card_mul, show ∏ v, n v = card (ExponentBox₅ n) by simp]
  rcases isEmpty_or_nonempty (ExponentBox₅ n) with z | ⟨⟨c₀⟩⟩
  · simpa using sub_length_nonneg _
  let o : ExponentBox₅ N := fun v => ⟨0, (c₀ v).pos.trans_le (l' v)⟩
  have ho : mon o = 0 := Finsupp.ext fun _ => rfl
  refine (cnt α (f := fun (c : ExponentBox₅ n) v => (c v).castLE (l' v)) (fun a c h => funext fun v => Fin.castLE_injective _ (congrFun h v)) fun c => ?_).trans
    (length_map_le₆ (cyc κ N (T N ψ) (inc k ν o)) _)
  rw [Sub.map_map, atM_hom _ _ (inc_hom _), ← Sub.map_map]
  refine (Sub.map_mono _ (le_gradedPiece le_rfl (map_inclusion_le_vanishingOnSubmodule _))).trans ((map_gradedPiece_le_of_triangular (atM_tri (T_tri ψ) θ)).trans (gradedPiece_mono₂ ?_))
  have a : oneKronecker σ (inc k ν fun v => (c v).castLE (l' v)) = cyc σ n (T N ψ) (inc k ν o) *
      Matrix.of fun (y : (σ × ExponentBox₅ n) × ν) (s : σ × ν) => if y.1.1 = s.1 then ψ ((bin k n n)⁻¹ y.1.2 c) y.2 s.2 else 0 := by
    ext ⟨i, a, q⟩ ⟨i', q'⟩
    have := congrArg (fun p => ψ p q q') (bin_inv (k := k) l' c a)
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply] at this
    refine Eq.symm (Matrix.mul_apply.trans ?_)
    by_cases h : i = i'
    · simp only [cyc_T ho, Fintype.sum_prod_type, of_apply, h, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, this]
      split_ifs with u <;> simp [mx, u, one_apply]
    · simp [cyc_T ho, Fintype.sum_prod_type, h]
  have g : θ * gen k σ n = gen k κ N * (truncatedMulMatrix N n θ).map C := Matrix.ext fun i s => (generators_mul_mulCoeffMatrix fun v => by
    have := d i s.1 v; have := (s.2 v).2; have : n v + e v ≤ N v := l v; omega).symm
  rw [a, ← Sub.map_map, Sub.map_map (atM _ θ), cyc_eq, cyc_eq, ← Matrix.mul_assoc, ← atM_mul, g, atM_mul, evalAtModule_map_C, copy_map_eq_map_kronecker_one, Sub.map_map _ (_ ⊗ₖ _),
    Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]
  exact Sub.map_mono _ (pi_map_pi fun q' q => map_le_pi fun a => scal_le (ψ ((bin k n n)⁻¹ a c) q' q) fun _ _ => rfl)
end Vl

end JetModuleSystems
