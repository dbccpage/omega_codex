import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.CapelliConjugation
section semi
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
theorem semi_list (R : A) {ι : Type} (l : List ι) (F F' : ι → A) (h : ∀ i, R * F i = F' i * R) :
    R * (l.map F).prod = (l.map F').prod * R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, h, mul_assoc, ih, mul_assoc]
theorem mul_cdet_of_semiconj (R : A) (E E' : Fin n → Fin n → A) (u : ℂ) (h : ∀ a b, R * E a b = E' a b * R) :
    R * capelliColumnDet E u = capelliColumnDet E' u * R := by
  unfold capelliColumnDet
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, semi_list R _ _ _ fun b => ?_]
  split_ifs
  · rw [mul_add, add_mul, h, Algebra.commutes]
  · rw [add_zero, add_zero, h]
end semi
section ev
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
def T (E : Fin n → Fin n → Module.End ℂ W) (s : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n) : Module.End ℂ W :=
  E (σ c) c + if σ c = c then algebraMap ℂ _ (s c) else 0
variable (ev : W →ₗ[ℂ] ℂ) (S : Submodule ℂ W) (E : Fin n → Fin n → Module.End ℂ W) (s l : Fin n → ℂ)
theorem T_mem (σ) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S) (L : List (Fin n)) (x : W) (hx : x ∈ S) :
    (L.map (T E s σ)).prod x ∈ S := by
  induction L with
  | nil => simpa using hx
  | cons c L ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    generalize (L.map (T E s σ)).prod x = y at ih
    unfold T
    split_ifs
    · simpa using S.add_mem (hS _ _ _ ih) (S.smul_mem _ ih)
    · simpa using hS _ _ _ ih
theorem ev_list (σ : Equiv.Perm (Fin n)) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (h0 : ∀ a b, a < b → ∀ x ∈ S, ev (E a b x) = 0) (h1 : ∀ a, ∀ x ∈ S, ev (E a a x) = l a * ev x)
    (x : W) (hx : x ∈ S) (L : List (Fin n)) (hL : L.Pairwise (· > ·)) (hd : ∀ d, d ∉ L → σ d = d) :
    ev ((L.map (T E s σ)).prod x) = if ∀ c ∈ L, σ c = c then (L.map fun c => l c + s c).prod * ev x else 0 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have hy := T_mem S E s σ hS L x hx
    obtain ⟨hc, hL'⟩ := List.pairwise_cons.1 hL
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    by_cases e : σ c = c
    · have := ih hL' fun d h => by
        by_cases dc : d = c
        · rw [dc, e]
        · exact hd d (by simp [dc, h])
      have t : T E s σ c ((L.map (T E s σ)).prod x) =
          E c c ((L.map (T E s σ)).prod x) + s c • (L.map (T E s σ)).prod x := by
        simp [T, e, Module.algebraMap_end_apply]
      rw [t, map_add, map_smul, h1 _ _ hy, this]
      by_cases q : ∀ c ∈ L, σ c = c
      · rw [if_pos q, if_pos (by simpa [e] using q)]
        simp only [smul_eq_mul]; ring
      · rw [if_neg q, if_neg (by simpa [e] using q)]; simp
    · have lt : σ c < c := by
        by_contra h
        have h' : c < σ c := lt_of_le_of_ne (not_lt.1 h) (Ne.symm e)
        have : σ c ∉ c :: L := by
          intro m
          rcases List.mem_cons.1 m with m | m
          · exact e m
          · exact absurd (hc _ m) (not_lt.2 h'.le)
        exact e (σ.injective (hd _ this))
      have t : T E s σ c ((L.map (T E s σ)).prod x) = E (σ c) c ((L.map (T E s σ)).prod x) := by
        simp [T, e]
      rw [t, h0 _ _ lt _ hy, if_neg]
      intro q; exact e (q c (by simp))
theorem ev_rdet_eq_prod_mul (lam : Fin n → ℂ) (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S)
    (h0 : ∀ a b, a < b → ∀ x ∈ S, ev (E a b x) = 0)
    (h1 : ∀ a, ∀ x ∈ S, ev (E a a x) = (lam a + AutomorphicRepresentationsGL.rhoB n a) * ev x) (z : ℂ) (x : W) (hx : x ∈ S) :
    ev (capelliReversedDet E z x) = (∏ a, (z + lam a)) * ev x := by
  set s : Fin n → ℂ := fun c => z + ((n : ℂ) - 1) / 2 - c.rev.val with hs
  set L : List (Fin n) := (List.finRange n).map Fin.rev with hLd
  have hL : L.Pairwise (· > ·) := by
    rw [hLd, List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp fun {a b} h => ?_
    exact Fin.rev_lt_rev.2 h
  have hmem : ∀ d, d ∈ L := fun d => List.mem_map.2 ⟨d.rev, List.mem_finRange _, Fin.rev_rev d⟩
  have hr : ∀ σ : Equiv.Perm (Fin n), ((List.finRange n).map fun b => E (σ b.rev) b.rev +
      if σ b.rev = b.rev then algebraMap ℂ (Module.End ℂ W) (z + ((n : ℂ) - 1) / 2 - b.val) else 0).prod =
      (L.map (T E s σ)).prod := by
    intro σ
    rw [hLd, List.map_map]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp, T, hs, Fin.rev_rev]
  have hv := fun σ => ev_list ev S E s (fun a => lam a + AutomorphicRepresentationsGL.rhoB n a) σ hS h0 h1 x hx L hL (fun d h => absurd (hmem d) h)
  unfold capelliReversedDet
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single 1]
  · rw [hr, Equiv.Perm.sign_one]
    have := hv 1
    simp only [Units.val_one, one_smul]
    rw [this, if_pos (by simp)]
    congr 1
    have e : (fun c => lam c + AutomorphicRepresentationsGL.rhoB n c + s c) = fun c => z + lam c := by
      funext c
      have h : ((c.rev.val : ℕ) : ℂ) = n - 1 - c.val := by
        have h2 : c.rev.val + c.val + 1 = n := by simp [Fin.val_rev]; omega
        have h3 : ((c.rev.val : ℕ) : ℂ) + (c.val : ℂ) + 1 = n := by exact_mod_cast h2
        linear_combination h3
      simp only [hs, AutomorphicRepresentationsGL.rhoB, h]; ring
    rw [e, hLd, List.map_map, ← Fin.prod_univ_def]
    exact Equiv.prod_comp Fin.revPerm (fun a => z + lam a)
  · intro σ _ h
    rw [hr, LinearMap.smul_apply, map_zsmul, hv σ, if_neg, smul_zero]
    intro q
    exact h (Equiv.ext fun d => q d (hmem d))
  · simp
end ev
end RamanujanSelberg.CapelliConjugation
end
end
section
open Matrix Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.CapelliConjugation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def Eqv (μ : Fin n → 𝕜 → ℂ) (f : GLFin n 𝕜 → ℂ) : Prop := ∀ b g : GLFin n 𝕜, b.val.BlockTriangular id →
  f (b * g) = (∏ a, μ a (b.val a a)) * f g
variable {μ : Fin n → 𝕜 → ℂ} {f : GLFin n 𝕜 → ℂ}
theorem lie_eqv (h : Eqv μ f) (X : SquareMatrix₇ n 𝕜) : Eqv μ (lie (.id _) X f) := by
  intro b g hb
  simp only [lie, MonoidHom.id_apply, mul_assoc]
  simp only [h b _ hb]
  exact deriv_const_mul_field _
theorem eqv_dE (h : Eqv μ f) (a b : Fin n) : Eqv μ (elementaryLieDerivative (.id _) a b f) := by
  intro x g hx
  simp only [elementaryLieDerivative]
  rw [lie_eqv h _ x g hx, lie_eqv h _ x g hx]; ring
theorem tri_off {a b : Fin n} (h : a < b) (s : 𝕜) (t : ℝ) :
    (matrixExpGL (single a b s) t).val.BlockTriangular id ∧ ∀ i, (matrixExpGL (single a b s) t).val i i = 1 := by
  rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_neg h.ne]
  constructor
  · intro i j hij
    have hij' : j < i := hij
    rw [Matrix.add_apply, one_apply_ne hij'.ne', single_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; exact absurd h (not_lt.2 hij'.le)
  · intro i
    rw [Matrix.add_apply, one_apply_eq, single_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; exact absurd h (lt_irrefl _)
theorem tri_diag (a : Fin n) (s : 𝕜) (t : ℝ) :
    (matrixExpGL (single a a s) t).val.BlockTriangular id ∧
      (matrixExpGL (single a a s) t).val a a = NormedSpace.exp ((t : 𝕜) * s) ∧
      ∀ i, i ≠ a → (matrixExpGL (single a a s) t).val i i = 1 := by
  rw [AutomorphicRepresentationsGL.ArchimedeanBaseChange.exp_s, if_pos rfl]
  refine ⟨?_, by simp, ?_⟩
  · intro i j hij
    have hij' : j < i := hij
    rw [Matrix.add_apply, one_apply_ne hij'.ne', single_apply, if_neg, add_zero]
    rintro ⟨rfl, rfl⟩; exact absurd hij' (lt_irrefl _)
  · intro i hi
    rw [Matrix.add_apply, one_apply_eq, single_apply, if_neg, add_zero]
    rintro ⟨rfl, -⟩; exact hi rfl
theorem lie_off (h1 : ∀ a, μ a 1 = 1) (h : Eqv μ f) {a b : Fin n} (hab : a < b) (s : 𝕜) :
    lie (.id _) (single a b s) f 1 = 0 := by
  have e : (fun t : ℝ => f (1 * MonoidHom.id _ (Matrix.isUnit_exp ((t : 𝕜) • single a b s)).unit)) = fun _ => f 1 := by
    funext t
    obtain ⟨p, q⟩ := tri_off hab s t
    have := h (matrixExpGL (single a b s) t) 1 p
    simp only [q, h1, Finset.prod_const_one, one_mul, mul_one] at this
    simpa [matrixExpGL] using this
  rw [lie, e]; simp
theorem lie_diag (h1 : ∀ a, μ a 1 = 1) (h : Eqv μ f) (a : Fin n) (s : 𝕜) :
    lie (.id _) (single a a s) f 1 = deriv (fun t : ℝ => μ a (NormedSpace.exp ((t : 𝕜) * s))) 0 * f 1 := by
  have e : (fun t : ℝ => f (1 * MonoidHom.id _ (Matrix.isUnit_exp ((t : 𝕜) • single a a s)).unit)) =
      fun t : ℝ => μ a (NormedSpace.exp ((t : 𝕜) * s)) * f 1 := by
    funext t
    obtain ⟨p, q, r⟩ := tri_diag a s t
    have := h (matrixExpGL (single a a s) t) 1 p
    rw [Finset.prod_eq_single a (fun b _ hb => by rw [r b hb, h1]) (by simp), q, mul_one] at this
    simpa [matrixExpGL] using this
  rw [lie, e]; exact deriv_mul_const_field _
def RightTranslationOn₂ (W : Submodule ℂ (GLFin n 𝕜 → ℂ)) (g : GLFin n 𝕜) (hr : ∀ f ∈ W, rt g f ∈ W) : Module.End ℂ W where
  toFun w := ⟨rt g w.1, hr _ w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def Sv (W : Submodule ℂ (GLFin n 𝕜 → ℂ)) (μ : Fin n → 𝕜 → ℂ) : Submodule ℂ W where
  carrier := {w | Eqv μ w.1}
  add_mem' {x y} hx hy b g hb := by
    simp only [Submodule.coe_add, Pi.add_apply]; rw [hx b g hb, hy b g hb]; ring
  zero_mem' b g hb := by simp
  smul_mem' c x hx b g hb := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; rw [hx b g hb]; ring
def evOne (W : Submodule ℂ (GLFin n 𝕜 → ℂ)) : W →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp W.subtype
theorem key (hA : CapAlg) (hC : CapCalc) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (μ : Fin n → 𝕜 → ℂ) (lam : Fin n → ℂ)
    (h1 : ∀ a, μ a 1 = 1)
    (hl : ∀ a, (deriv (fun t : ℝ => μ a (NormedSpace.exp ((t : 𝕜) * 1))) 0 -
      I * deriv (fun t : ℝ => μ a (NormedSpace.exp ((t : 𝕜) * RCLike.I))) 0) / Module.finrank ℝ 𝕜 = lam a + rhoB n a)
    (f : GLFin n 𝕜 → ℂ) (hf : SmoothG f) (he : Eqv μ f) (z : ℂ) (g : GLFin n 𝕜) :
    capelli (.id _) z f g = (∏ a, (z + lam a)) * f g := by
  obtain ⟨W, E, θ, hW, hE, hG, hc, hr, hi⟩ := hC 𝕜 n
  set x : W := ⟨f, (hW f).2 hf⟩ with hxd
  set R := RightTranslationOn₂ W g (hr g) with hRd
  set g' : GLFin n ℂ := GeneralLinearGroup.map θ g with hg'
  have hR : ∀ a b, R * E a b = (∑ c, ∑ d, (g'.val c a * g'⁻¹.val b d) • E c d) * R := by
    intro a b
    refine LinearMap.ext fun w => Subtype.ext ?_
    have e1 : ((R * E a b) w).1 = rt g (elementaryLieDerivative (.id _) a b w.1) := by
      show rt g (E a b w).1 = _
      rw [hE]
    have e2 : ∀ c d, elementaryLieDerivative (.id _) c d (rt g w.1) = (E c d (R w)).1 := fun c d => (hE c d (R w)).symm
    have e3 : ∀ c d, g'.val c a * g'⁻¹.val b d = θ (g.val c a) * θ (g⁻¹.val b d) := by
      intro c d
      rw [hg', ← map_inv]; rfl
    rw [e1, hi g a b _ w.2]
    simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, e2, e3]
  have hcd := hA n _ E z hG
  have key2 : R * capelliColumnDet E z = capelliColumnDet E z * R := by
    have := mul_cdet_of_semiconj R E _ z hR
    rwa [hcd.2 g'] at this
  have e3 : capelli (.id _) z f g = (R (capelliColumnDet E z x)).1 1 := by
    show _ = rt g (capelliColumnDet E z x).1 1
    rw [hc]; simp [rt, hxd]
  have hx : R x ∈ Sv W μ := by
    intro b y hb
    show f (b * y * g) = _ * f (y * g)
    rw [mul_assoc, he b _ hb]
  have hv := ev_rdet_eq_prod_mul (evOne W) (Sv W μ) E lam
    (fun a b w hw => by
      show Eqv μ (E a b w).1
      rw [hE]; exact eqv_dE hw a b)
    (fun a b hab w hw => by
      show (E a b w).1 1 = 0
      rw [hE, elementaryLieDerivative, lie_off h1 hw hab, lie_off h1 hw hab]; simp)
    (fun a w hw => by
      show (E a a w).1 1 = _ * w.1 1
      rw [hE, elementaryLieDerivative, lie_diag h1 hw, lie_diag h1 hw, ← hl a]; ring) z (R x) hx
  rw [e3, ← Module.End.mul_apply, key2, Module.End.mul_apply, hcd.1]
  have e4 : evOne W (R x) = f g := by
    show f (1 * g) = _
    rw [one_mul]
  rw [e4] at hv
  exact hv
end RamanujanSelberg.CapelliConjugation
end
end
section
open Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.CapelliConjugation
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {n : ℕ}
theorem cp (t : ℝ) (w : ℂ) : ((Real.exp t : ℝ) : ℂ) ^ w = Complex.exp (t * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'), ← Complex.ofReal_log (Real.exp_pos t).le,
    Real.log_exp, mul_comm]
theorem deriv_exp_mul_zero (w : ℂ) : deriv (fun t : ℝ => Complex.exp (t * w)) 0 = w := by
  have : HasDerivAt (fun z : ℂ => Complex.exp (z * w)) w ((0 : ℝ) : ℂ) := by
    have := ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const w).cexp
    simpa using this
  exact this.comp_ofReal.deriv
theorem holomorphicDeriv_comp_exp_eq {𝕜 : Type} [RCLike 𝕜] (m : 𝕜 → ℂ) (w1 w2 : ℂ)
    (h1 : ∀ t : ℝ, m (NormedSpace.exp ((t : 𝕜) * 1)) = Complex.exp (t * w1))
    (h2 : ∀ t : ℝ, m (NormedSpace.exp ((t : 𝕜) * RCLike.I)) = Complex.exp (t * w2)) :
    (deriv (fun t : ℝ => m (NormedSpace.exp ((t : 𝕜) * 1))) 0 -
      I * deriv (fun t : ℝ => m (NormedSpace.exp ((t : 𝕜) * RCLike.I))) 0) / Module.finrank ℝ 𝕜 =
      (w1 - I * w2) / Module.finrank ℝ 𝕜 := by
  simp only [h1, h2, deriv_exp_mul_zero]
def muR (e : Fin n → ℕ) (u : Fin n → ℂ) (a : Fin n) (x : ℝ) : ℂ :=
  chR (e a) (u a) x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * rhoB n a)
theorem realShiftedChar_one (e : Fin n → ℕ) (u : Fin n → ℂ) (a : Fin n) : muR e u a 1 = 1 := by simp [muR, chR]
theorem realShiftedChar_exp (e : Fin n → ℕ) (u : Fin n → ℂ) (a : Fin n) (t : ℝ) :
    muR e u a (Real.exp t) = Complex.exp (t * (u a + rhoB n a)) := by
  simp only [muR, chR, Module.finrank_self, Nat.cast_one, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
    sign_pos (Real.exp_pos t)]
  rw [cp, cp, show (((1 : SignType) : ℝ) : ℂ) = 1 by simp, one_pow, one_mul, ← Complex.exp_add, mul_add]
def muC (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) (x : ℂ) : ℂ :=
  chC (k a) (u a) x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℂ : ℂ) * rhoB n a)
theorem complexShiftedChar_one (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) : muC k u a 1 = 1 := by simp [muC, chC]
theorem complexShiftedChar_exp_ofReal (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) (t : ℝ) :
    muC k u a (Complex.exp t) = Complex.exp (t * (2 * (u a + rhoB n a))) := by
  have hn : ‖Complex.exp (t : ℂ)‖ = Real.exp t := by rw [Complex.norm_exp]; simp
  have hz : Complex.exp t / ((Real.exp t : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_exp]; exact div_self (Complex.exp_ne_zero _)
  simp only [muC, chC, hn, hz, _root_.one_zpow, one_mul, Complex.finrank_real_complex, cp]
  rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem complexShiftedChar_exp_mul_I (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) (t : ℝ) :
    muC k u a (Complex.exp (t * I)) = Complex.exp (t * (k a * I)) := by
  have hn : ‖Complex.exp (t * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  simp only [muC, chC, hn, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
  rw [← Complex.exp_int_mul]; congr 1; ring
theorem complexShiftedChar_conj (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) (x : ℂ) :
    muC k u a (conj x) = muC (fun a => -k a) u a x := by
  have h : conj x / (‖x‖ : ℂ) = (x / (‖x‖ : ℂ))⁻¹ := by
    by_cases e : x = 0
    · simp [e]
    · have hy : ‖x / (‖x‖ : ℂ)‖ = 1 := by simp [e]
      rw [Complex.inv_eq_conj hy]; simp
  simp only [muC, chC, RCLike.norm_conj, h, _root_.inv_zpow, _root_.zpow_neg]
theorem hlC (k : Fin n → ℤ) (u : Fin n → ℂ) (a : Fin n) :
    (deriv (fun t : ℝ => muC k u a (NormedSpace.exp ((t : ℂ) * 1))) 0 -
      I * deriv (fun t : ℝ => muC k u a (NormedSpace.exp ((t : ℂ) * RCLike.I))) 0) / Module.finrank ℝ ℂ =
      (u a + k a / 2) + rhoB n a := by
  refine (holomorphicDeriv_comp_exp_eq (muC k u a) (2 * (u a + rhoB n a)) (k a * I) (fun t => ?_) (fun t => ?_)).trans ?_
  · rw [mul_one, ← Complex.exp_eq_exp_ℂ]; exact complexShiftedChar_exp_ofReal k u a t
  · rw [← Complex.exp_eq_exp_ℂ]; exact complexShiftedChar_exp_mul_I k u a t
  · rw [Complex.finrank_real_complex]; push_cast
    linear_combination (-(k a : ℂ) / 2) * Complex.I_mul_I
theorem conjGL_conjGL₄ (g : GLFin n ℂ) : cj n (cj n g) = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show conj (conj (g.val i j)) = _
  simp
theorem elementaryLieDerivative_comp_conjGL (G : GLFin n ℂ → ℂ) (a b : Fin n) (x : GLFin n ℂ) :
    elementaryLieDerivative (cj n) a b (G ∘ cj n) x = elementaryLieDerivative (.id _) a b G (cj n x) := by
  simp only [elementaryLieDerivative, lie, Function.comp, map_mul, conjGL_conjGL₄, MonoidHom.id_apply]
theorem capelli_conjGL (φ : GLFin n ℂ → ℂ) (z : ℂ) (g : GLFin n ℂ) :
    capelli (cj n) z φ g = capelli (.id _) z (φ ∘ cj n) (cj n g) := by
  unfold capelli
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  have : ∀ l : List (Fin n),
      l.foldr (fun b f x => elementaryLieDerivative (cj n) (σ b) b f x + if σ b = b then (z + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ =
      (l.foldr (fun b f x => elementaryLieDerivative (.id _) (σ b) b f x + if σ b = b then (z + ((n : ℂ) - 1) / 2 - b.val) * f x else 0)
        (φ ∘ cj n)) ∘ cj n := by
    intro l
    induction l with
    | nil => funext x; simp [conjGL_conjGL₄]
    | cons c l ih =>
      funext x
      simp only [List.foldr_cons]
      rw [ih, elementaryLieDerivative_comp_conjGL]; rfl
  exact congrFun (this _) g
theorem smooth_comp_conjGL {f : GLFin n ℂ → ℂ} (hf : SmoothG f) : SmoothG (f ∘ cj n) := by
  obtain ⟨F, hF, e⟩ := hf
  refine ⟨fun x => F fun a b => conj (x a b), ?_, fun g => e _⟩
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Fin n → Fin n → ℂ => fun a b => conj (x a b) :=
    contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ b).comp (contDiff_apply ℝ (Fin n → ℂ) a))
  refine hF.comp hc.contDiffOn fun x hx => ?_
  have h : Matrix.of (fun a b => conj (x a b)) = (starRingEnd ℂ).mapMatrix (Matrix.of x) := rfl
  show (Matrix.of fun a b => conj (x a b)).det ≠ 0
  rw [h, ← RingHom.map_det]
  exact (map_ne_zero _).2 hx
theorem equivariant_comp_conjGL {k : Fin n → ℤ} {u : Fin n → ℂ} {f : GLFin n ℂ → ℂ} (he : Eqv (muC k u) f) :
    Eqv (muC (fun a => -k a) u) (f ∘ cj n) := by
  intro b g hb
  have t : (cj n b).val.BlockTriangular id := fun i j hij => by
    show conj (b.val i j) = 0
    rw [hb hij, map_zero]
  show f (cj n (b * g)) = _ * f (cj n g)
  rw [map_mul, he _ _ t]
  congr 1
  exact Finset.prod_congr rfl fun a _ => complexShiftedChar_conj k u a _
end RamanujanSelberg.CapelliConjugation
namespace RamanujanSelberg
open CapelliConjugation AutomorphicRepresentationsGL in
theorem capelliOnPrincipalSeries_holds : CapelliOnPrincipalSeries := by
  intro hA hC n
  refine ⟨fun e u f hf z g => ?_, fun k u f hf z g => ⟨?_, ?_⟩⟩
  · refine key hA hC ℝ n (muR e u) u (realShiftedChar_one e u) (fun a => ?_) f hf.1 hf.2.2 z g
    refine (holomorphicDeriv_comp_exp_eq (muR e u a) (u a + rhoB n a) 0 (fun t => ?_) (fun t => ?_)).trans ?_
    · rw [← realShiftedChar_exp e u a t]; simp [Real.exp_eq_exp_ℝ]
    · simp [realShiftedChar_one]
    · simp
  · exact key hA hC ℂ n (muC k u) (fun a => u a + k a / 2) (complexShiftedChar_one k u) (hlC k u) f hf.1 hf.2.2 z g
  · have := key hA hC ℂ n (muC (fun a => -k a) u) (fun a => u a + ((-k a : ℤ) : ℂ) / 2) (complexShiftedChar_one _ u) (hlC _ u)
      (f ∘ cj n) (smooth_comp_conjGL hf.1) (equivariant_comp_conjGL hf.2.2) z (cj n g)
    rw [capelli_conjGL, this]
    simp only [Function.comp, conjGL_conjGL₄]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    push_cast; ring
end RamanujanSelberg
end
end
