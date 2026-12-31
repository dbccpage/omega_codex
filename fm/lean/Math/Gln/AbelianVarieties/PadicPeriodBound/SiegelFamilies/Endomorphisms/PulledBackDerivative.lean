import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.UnitIdeal

open Complex Matrix MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ}

def fac (Φ : Raw K₀ n g) (z : Fin n → ℂ) (m : Fin (g + g) → ℤ) (v : Fin g → ℂ) : ℂ := exp ((Φ.η z *ᵥ zc (4 • m)) ⬝ᵥ (v + Φ.P z *ᵥ zc (2 • m)))
theorem th_iff {e f} : f ∈ Th Φ z e ↔ Differentiable ℂ f ∧ ∀ m v, f (v + Φ.P z *ᵥ zc (4 • m)) = fac Φ z m v ^ e * f v := by
  simp only [Th, Set.mem_setOf_eq, fac, exp_nat_mul]
def ThetaLogDeriv (Φ : Raw K₀ n g) (z : Fin n → ℂ) (i : Φ.ι) (v : Fin g → ℂ) (k : Fin g) : ℂ := pd k (Φ.θ i z) v / Φ.θ i z v
def uj (Φ : Raw K₀ n g) (z : Fin n → ℂ) (j : Φ.ι) (v : Fin g → ℂ) : Φ.ι → ℂ := (Φ.θ j z v)⁻¹ • fun i => Φ.θ i z v

variable (h : FibreProperties Φ z K)
include h
theorem FibreProperties.per (i m v) : Φ.θ i z (v + Φ.P z *ᵥ zc (4 • m)) = fac Φ z m v * Φ.θ i z v := by simpa using (th_iff.1 (h.th i)).2 m v
theorem FibreProperties.frm_per {F : MP Φ.ι ℂ} {e} (a : F.IsHomogeneous e) (m v) : frm Φ z F (v + Φ.P z *ᵥ zc (4 • m)) = fac Φ z m v ^ e * frm Φ z F v := by
  simp only [frm, h.per]
  exact D.eval_smul a _ _
theorem FibreProperties.partialDeriv_theta_add_period (i k m v) : pd k (Φ.θ i z) (v + Φ.P z *ᵥ zc (4 • m)) =
    fac Φ z m v * ((Φ.η z *ᵥ zc (4 • m)) k * Φ.θ i z v + pd k (Φ.θ i z) v) := by
  have l : ∀ w, HasDerivAt (fun t : ℂ => Φ.θ i z (w + t • Pi.single k 1)) (pd k (Φ.θ i z) w) 0 := fun w => by
    simpa [Function.comp_def, pd] using ((h.th i).1 _).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single k (1 : ℂ))).const_add w)
  have d := (((hasDerivAt_id (0 : ℂ)).mul_const ((Φ.η z *ᵥ zc (4 • m)) k)).cexp.const_mul (fac Φ z m v)).fun_mul (l v)
  refine ((l _).unique (d.congr_of_eventuallyEq (.of_forall fun t => ?_))).trans (by simp [mul_add, mul_assoc])
  simp only [id]
  rw [add_right_comm, h.per, fac, fac, add_right_comm, dotProduct_add _ _ (t • _), exp_add, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
theorem FibreProperties.zeta (k i j) : ∃ c : Φ.ι × Φ.ι → K, ∀ v (s : ℂ), Φ.θ i z v ≠ 0 → Φ.θ j z v ≠ 0 →
    (ThetaLogDeriv Φ z i v k - ThetaLogDeriv Φ z j v k) * (s * Φ.θ i z v * (s * Φ.θ j z v)) = ∑ p, c p * (s * Φ.θ p.1 z v * (s * Φ.θ p.2 z v)) := by
  obtain ⟨c, hc⟩ := h.wr k i j
  refine ⟨c, fun v s a b => ?_⟩
  simp only [mul_mul_mul_comm s _ s, mul_left_comm _ (s * s), ← Finset.mul_sum, ← hc, ThetaLogDeriv]
  field_simp

theorem FibreProperties.desc {φ : ℂ →ₗ[K] ℂ} (h0 : φ 1 = 0) {G G' D D' E Q : MP Φ.ι ℂ} {r m} (a : G.IsHomogeneous r) (a' : G'.IsHomogeneous r)
    (d : D.IsHomogeneous r) (d' : D'.IsHomogeneous r) (e : E.IsHomogeneous m) (q : Q.IsHomogeneous m) (kd : D ∈ PolynomialsWithCoeffsInField Φ.ι K) (kd' : D' ∈ PolynomialsWithCoeffsInField Φ.ι K)
    (ke : E ∈ PolynomialsWithCoeffsInField Φ.ι K) (kq : Q ∈ PolynomialsWithCoeffsInField Φ.ι K) (n0 : frm Φ z E ≠ 0)
    (H : ∀ v, frm Φ z E v ≠ 0 → frm Φ z ((G * D' - G' * D) * E - D * D' * Q) v = 0) (v) :
    frm Φ z (cut φ G) v * frm Φ z D' v = frm Φ z (cut φ G') v * frm Φ z D v := by
  have := h.cut_van (φ := φ) ((((a.mul d').sub (a'.mul d)).mul e).sub ((d.mul d').mul q))
    (funext (eq_zero_of_entire_mul_eq_zero (h.df _) (h.df _) n0 fun v => mul_eq_zero.2 (or_iff_not_imp_left.2 (H v))))
  rw [cut_sub, cut_K h0 (mul_mem (mul_mem kd kd') kq), sub_zero, cut_mul ke, cut_sub, cut_mul kd, cut_mul kd'] at this
  simpa [frm, sub_eq_zero] using eq_zero_of_entire_mul_eq_zero (h.df E) (h.df (cut φ G * D' - cut φ G' * D)) n0 (fun v => by simpa only [frm, map_mul, mul_comm] using this v) v

theorem FibreProperties.psi {τ : Type} {e} {H : τ → Φ.ι → MP Φ.ι ℂ} {φ : Mx g ℤ} {a Y X' : Mat ℂ g} (hP : Φ.P z * φ.map ((↑) : ℤ → ℂ) = a * Φ.P z)
    (hη : Φ.η z * φ.map ((↑) : ℤ → ℂ) = Y * Φ.P z + X' * Φ.η z) (kX : ∀ k l, X' k l ∈ K) (hom : ∀ t i, (H t i).IsHomogeneous e) (kH : ∀ t i, H t i ∈ PolynomialsWithCoeffsInField Φ.ι K)
    (pr : ∀ t i j v, frm Φ z (H t i) v * Φ.θ j z (a *ᵥ v) = frm Φ z (H t j) v * Φ.θ i z (a *ᵥ v)) (ne : ∀ t i, frm Φ z (H t i) ≠ 0)
    (nz : ∀ v, ∃ t i, frm Φ z (H t i) v ≠ 0) (k) : ∃ (c : ℂ) (G : τ × Φ.ι × Φ.ι → MP Φ.ι ℂ), ∀ t i j, G (t, i, j) ∈ PolynomialsWithCoeffsInField Φ.ι K ∧ ∀ v, Φ.θ j z v ≠ 0 →
      Φ.θ i z (a *ᵥ v) ≠ 0 → eval (uj Φ z j v) (H t i) * (ThetaLogDeriv Φ z i (a *ᵥ v) k - (Y *ᵥ v) k - (X' *ᵥ ThetaLogDeriv Φ z j v) k - c) = eval (uj Φ z j v) (G (t, i, j)) := by
  have dθ := fun i => (h.th i).1
  have da : Differentiable ℂ fun v : Fin g → ℂ => a *ᵥ v := (LinearMap.toContinuousLinearMap a.mulVecLin).differentiable
  have dY : Differentiable ℂ fun v : Fin g → ℂ => (Y *ᵥ v) k := by simp only [mulVec, dotProduct]; fun_prop
  choose s ds hs using fun t => quot (fun i => h.df (H t i)) (fun i => (dθ i).comp da) (pr t) fun v => h.nz _
  simp only [Function.comp] at hs
  have zz : ∀ m, φ.map ((↑) : ℤ → ℂ) *ᵥ zc (4 • m) = zc (4 • φ *ᵥ m) := fun m => by
    funext i; simp [zc, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have av : ∀ m v, a *ᵥ (v + Φ.P z *ᵥ zc (4 • m)) = a *ᵥ v + Φ.P z *ᵥ zc (4 • φ *ᵥ m) := fun m v => by
    rw [mulVec_add, mulVec_mulVec, ← hP, ← mulVec_mulVec, zz]
  let ψ := fun i j v => ThetaLogDeriv Φ z i (a *ᵥ v) k - (Y *ᵥ v) k - (X' *ᵥ ThetaLogDeriv Φ z j v) k
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ (e + 1) = r + (e + 1) := ⟨_, (Nat.sub_add_cancel Nat.lt_two_pow_self.le).symm⟩
  let D := fun b : τ × Φ.ι × Φ.ι => X b.2.2 ^ r * (H b.1 b.2.1 * X b.2.2)
  have hD : ∀ b, (D b).IsHomogeneous (r + (e + 1)) := fun b => by
    simpa using ((isHomogeneous_X ℂ b.2.2).pow r).mul ((hom _ _).mul (isHomogeneous_X ℂ b.2.2))
  have kD : ∀ b, D b ∈ PolynomialsWithCoeffsInField Φ.ι K := fun b => mul_mem (pow_mem (X_mem_polysWithCoeffIn _) _) (mul_mem (kH _ _) (X_mem_polysWithCoeffIn _))
  have eD : ∀ t i j v, frm Φ z (D (t, i, j)) v = Φ.θ j z v ^ r * (frm Φ z (H t i) v * Φ.θ j z v) := fun t i j v => by simp [D, frm]
  have ex : ∀ b : τ × Φ.ι × Φ.ι, ∃ G : MP Φ.ι ℂ, G.IsHomogeneous (r + (e + 1)) ∧ ∀ v, Φ.θ b.2.2 z v ≠ 0 → Φ.θ b.2.1 z (a *ᵥ v) ≠ 0 →
      frm Φ z G v = frm Φ z (D b) v * ψ b.2.1 b.2.2 v := fun ⟨t, i, j⟩ => by
    have m : (fun v => Φ.θ j z v ^ r * (s t v * pd k (Φ.θ i z) (a *ᵥ v) * Φ.θ j z v - frm Φ z (H t i) v * (Φ.θ j z v * (Y *ᵥ v) k +
        ∑ l, X' k l * pd l (Φ.θ j z) v))) ∈ Th Φ z (2 ^ (e + 1)) := by
      refine th_iff.2 ⟨((dθ j).pow r).mul ((((ds t).mul ((AH.differentiable_partialDeriv (dθ i) k).comp da)).mul (dθ j)).sub ((h.df _).mul (((dθ j).mul dY).add
        (.fun_sum fun l _ => (AH.differentiable_partialDeriv (dθ j) l).const_mul _)))), fun m v => ?_⟩
      obtain ⟨o, ho⟩ := h.nz (a *ᵥ v)
      have e1 := hs t o (v + Φ.P z *ᵥ zc (4 • m))
      rw [h.frm_per (hom _ _), hs, av, h.per, ← mul_assoc, ← mul_assoc, mul_left_inj' ho] at e1
      have e2 : (Φ.η z *ᵥ zc (4 • φ *ᵥ m)) k = (Y *ᵥ Φ.P z *ᵥ zc (4 • m)) k + ∑ l, X' k l * (Φ.η z *ᵥ zc (4 • m)) l := by
        rw [← zz, mulVec_mulVec, hη, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
      have e3 : ∑ l, X' k l * pd l (Φ.θ j z) (v + Φ.P z *ᵥ zc (4 • m)) = fac Φ z m v * ((∑ l, X' k l * (Φ.η z *ᵥ zc (4 • m)) l) * Φ.θ j z v +
          ∑ l, X' k l * pd l (Φ.θ j z) v) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [h.partialDeriv_theta_add_period]; ring
      rw [h.frm_per (hom _ _), av, hr, mulVec_add, e3, h.per, h.partialDeriv_theta_add_period, e2, hs t i v, Pi.add_apply, ← mul_assoc (s t _), ← e1]; ring
    obtain ⟨G, h1, h2⟩ := h.span _ ▸ m
    refine ⟨G, hr ▸ h1, fun v a b => ?_⟩
    simp only [h2, eD, hs t i, ψ, ThetaLogDeriv, mulVec.eq_1 X', dotProduct, ← mul_div_assoc, ← Finset.sum_div] at a b ⊢
    field_simp
    ring
  choose G hG eG using ex
  obtain ⟨l, h0, h1⟩ := exists_cut K
  have nD : ∀ v, ∃ b, frm Φ z (D b) v ≠ 0 := fun v => by
    obtain ⟨t, i, h1⟩ := nz v
    obtain ⟨j, h2⟩ := h.nz v
    exact ⟨(t, i, j), eD t i j v ▸ mul_ne_zero (pow_ne_zero _ h2) (mul_ne_zero h1 h2)⟩
  obtain ⟨S, dS, hS⟩ := quot (fun b => h.df (cut l (G b))) (fun b => h.df (D b)) (fun ⟨t, i, j⟩ ⟨t', i', j'⟩ => by
    obtain ⟨c, hc⟩ := h.zeta k i i'
    choose c' hc' using fun l => h.zeta l j j'
    have x := isHomogeneous_X ℂ (σ := Φ.ι)
    refine h.desc h0 (hG _) (hG _) (hD _) (hD _) (E := H t i * H t i' * (X j * X j'))
      (Q := (∑ p, C (c p : ℂ) * (H t p.1 * H t p.2)) * (X j * X j') - H t i * H t i' * ∑ l, C (X' k l) * ∑ p, C (c' l p : ℂ) * (X p.1 * X p.2))
      (((hom _ _).mul (hom _ _)).mul ((x _).mul (x _)))
      (((IsHomogeneous.sum _ _ _ fun p _ => ((hom _ _).mul (hom _ _)).C_mul _).mul ((x _).mul (x _))).sub (((hom _ _).mul (hom _ _)).mul
        (.sum _ _ _ fun l _ => (IsHomogeneous.sum _ _ _ fun p _ => ((x _).mul (x _)).C_mul _).C_mul _)))
      (kD _) (kD _) (mul_mem (mul_mem (kH _ _) (kH _ _)) (mul_mem (X_mem_polysWithCoeffIn _) (X_mem_polysWithCoeffIn _)))
      (sub_mem (mul_mem (sum_mem fun p _ => mul_mem (C_mem_polysWithCoeffIn (c p).2) (mul_mem (kH _ _) (kH _ _))) (mul_mem (X_mem_polysWithCoeffIn _) (X_mem_polysWithCoeffIn _)))
        (mul_mem (mul_mem (kH _ _) (kH _ _)) (sum_mem fun l _ => mul_mem (C_mem_polysWithCoeffIn (kX k l)) (sum_mem fun p _ => mul_mem (C_mem_polysWithCoeffIn (c' l p).2) (mul_mem (X_mem_polysWithCoeffIn _) (X_mem_polysWithCoeffIn _))))))
      (h.mul_ne (h.mul_ne (ne _ _) (ne _ _)) (h.mul_ne (h.X_ne _) (h.X_ne _))) fun v hv => ?_
    have n' : ∀ i', frm Φ z (H t i') v ≠ 0 → Φ.θ i' z (a *ᵥ v) ≠ 0 := fun i' u => right_ne_zero_of_mul (hs t i' v ▸ u)
    simp only [frm, map_mul, eval_X, mul_ne_zero_iff] at hv
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hv
    have e1 := eG (t, i, j) v n3 (n' _ n1)
    have e2 := eG (t', i', j') v n4 (n' _ n2)
    have e3 := hc _ (s t v) (n' _ n1) (n' _ n2)
    have e4 := fun l => hc' l v 1 n3 n4
    simp only [← hs, one_mul] at e3 e4
    simp only [frm, ψ, mulVec.eq_1 X', dotProduct] at e1 e2 e3
    simp only [frm, map_mul, map_sub, map_sum, eval_X, eval_C, e1, e2, ← e3, ← e4, ← mul_assoc (X' k _), ← Finset.sum_mul, mul_sub (X' k _), Finset.sum_sub_distrib]
    ring) nD
  have cS := liouville_const_of_periodic h.onto dS fun m v => by
    obtain ⟨b, hb⟩ := nD v
    have := hS b (v + Φ.P z *ᵥ zc (4 • m))
    rw [h.frm_per (cut_hom (hG _)), h.frm_per (hD _), hS, mul_left_comm] at this
    exact (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) hb) this).symm
  refine ⟨S 0, fun b => G b - cut l (G b), fun t i j => ⟨sub_cut h1, fun v a b => ?_⟩⟩
  have e1 := eG (t, i, j) v a b
  have e2 := hS (t, i, j) v
  rw [eD] at e1 e2
  simp only [frm] at e1 e2
  rw [uj, LevelRing.D.eval_smul (hom _ _), LevelRing.D.eval_smul ((hG _).sub (cut_hom (hG _))), map_sub, e1, e2, cS v 0]
  simp only [ψ, inv_pow]
  field_simp
  ring

end MumfordTateTateForms.LG.LevelRing.B
