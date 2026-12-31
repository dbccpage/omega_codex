import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Iε (x : LocalCorrespondence.LF) (ε : WithZero (Multiplicative ℤ)) : Ideal (x.v.adicCompletionIntegers x.F) where
  carrier := {r | Valued.v ((x.v.adicCompletionIntegers x.F).subtype r) ≤ ε}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    show Valued.v ((x.v.adicCompletionIntegers x.F).subtype (a + b)) ≤ ε
    rw [map_add]; exact Valuation.map_add_le _ ha hb
  smul_mem' := fun c r hr => by
    show Valued.v ((x.v.adicCompletionIntegers x.F).subtype (c * r)) ≤ ε
    rw [map_mul]
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' c.2) hr

theorem mem_Iε {ε : WithZero (Multiplicative ℤ)} {r : x.v.adicCompletionIntegers x.F} :
    r ∈ Iε x ε ↔ Valued.v ((x.v.adicCompletionIntegers x.F).subtype r) ≤ ε := Iff.rfl

theorem det_int {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι x.K} (h : ∀ a b, Valued.v (M a b) ≤ 1) :
    Valued.v M.det ≤ 1 := by
  let O := x.v.adicCompletionIntegers x.F
  let M' : Matrix ι ι O := Matrix.of fun a b => ⟨M a b, h a b⟩
  have : M.det = O.subtype M'.det := by rw [RingHom.map_det]; rfl
  rw [this]; exact (M'.det).2

theorem det_cong {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι x.K} {ε : WithZero (Multiplicative ℤ)}
    (hM : ∀ a b, Valued.v (M a b) ≤ 1) (hN : ∀ a b, Valued.v (N a b) ≤ 1)
    (h : ∀ a b, Valued.v (M a b - N a b) ≤ ε) : Valued.v (M.det - N.det) ≤ ε := by
  let O := x.v.adicCompletionIntegers x.F
  let M' : Matrix ι ι O := Matrix.of fun a b => ⟨M a b, hM a b⟩
  let N' : Matrix ι ι O := Matrix.of fun a b => ⟨N a b, hN a b⟩
  have e : Ideal.Quotient.mk (Iε x ε) M'.det = Ideal.Quotient.mk (Iε x ε) N'.det := by
    rw [RingHom.map_det, RingHom.map_det]; congr 1
    exact Matrix.ext fun a b => Ideal.Quotient.eq.2 (mem_Iε.2 (by rw [map_sub]; exact h a b))
  have e' : Valued.v (O.subtype (M'.det - N'.det)) ≤ ε := mem_Iε.1 (Ideal.Quotient.eq.1 e)
  have h1 : M.det = O.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : N.det = O.subtype N'.det := by rw [RingHom.map_det]; rfl
  rw [h1, h2, ← map_sub]; exact e'

theorem chi_cong {c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) {a b : x.K} (ha : Valued.v a = 1)
    (h : Valued.v (b - a) ≤ Valued.v ((ϖ : x.K) ^ c)) : χ b = χ a := by
  have ha0 : a ≠ 0 := fun e => by simp [e] at ha
  have : χ (b / a) = 1 := hχ.2.2 _ (by rw [div_sub_one ha0, map_div₀, ha, div_one]; exact h)
  calc χ b = χ (a * (b / a)) := by rw [mul_div_cancel₀ b ha0]
    _ = χ a := by rw [map_mul, this, mul_one]

theorem chi_ne {χ : x.K →*₀ ℂ} {a : x.K} (ha : a ≠ 0) : χ a ≠ 0 := fun h => ha ((map_eq_zero χ).1 h)

theorem v_unif {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) < 1 := by
  rw [show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from h, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.2 (by norm_num)

theorem v_pow_lt {c : ℕ} {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) : Valued.v ((ϖ : x.K) ^ c) < 1 := by
  rw [map_pow]; exact pow_lt_one₀ zero_le (v_unif h) (by omega)

def IsParahoricCongruenceMatrix (i : ℕ) (ε : WithZero (Multiplicative ℤ)) (g : GL (Fin n) x.K) : Prop :=
  g ∈ RamanujanSelberg.KO x.v n ∧ ∀ a b : Fin n, i ≤ a.val → b.val < i → Valued.v (g.val a b) ≤ ε

theorem inv_blk {R : Type} [CommRing R] (I : Ideal R) {i : ℕ} (u : GL (Fin n) R)
    (hM : ∀ p q : Fin n, i ≤ p.val → q.val < i → u.val p q ∈ I) {a b : Fin n} (ha : i ≤ a.val) (hb : b.val < i) :
    (u⁻¹).val a b ∈ I := by
  let w := Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u
  have e : (w⁻¹).val * w.val = 1 := Units.inv_mul w
  have : Invertible w.val := invertibleOfLeftInverse _ _ e
  have hT : w.val.BlockTriangular (fun a : Fin n => if a.val < i then (0 : ℕ) else 1) := fun p q hpq => by
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    dsimp only at hpq
    split_ifs at hpq with h1 h2 <;> first | omega | exact hM p q (not_lt.1 h2) h1
  have := Matrix.blockTriangular_inv_of_blockTriangular hT (i := a) (j := b) (by simp [hb, not_lt.2 ha])
  rw [Matrix.inv_eq_left_inv e, show w⁻¹ = Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) u⁻¹ from (map_inv _ u).symm] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

def ParahoricCongruenceSubgroup₂ (i : ℕ) (ε : WithZero (Multiplicative ℤ)) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | IsParahoricCongruenceMatrix i ε g}
  one_mem' := ⟨one_mem _, fun a b ha hb => by
    rw [Units.val_one, Matrix.one_apply, if_neg (fun e => by subst e; omega), map_zero]; exact zero_le⟩
  mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, fun a b ha hb => by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    by_cases hk : k.val < i
    · exact le_trans (mul_le_of_le_one_right' ((mem_integralGL_iff_hasIntegralEntries.1 hh.1).1 k b)) (hg.2 a k ha hk)
    · exact le_trans (mul_le_of_le_one_left' ((mem_integralGL_iff_hasIntegralEntries.1 hg.1).1 a k)) (hh.2 k b (not_lt.1 hk) hb)⟩
  inv_mem' := fun {g} hg => by
    refine ⟨inv_mem hg.1, fun a b ha hb => ?_⟩
    obtain ⟨⟨u, hu⟩, hlow⟩ := hg
    subst hu
    rw [← map_inv]
    exact mem_Iε.1 (inv_blk (Iε x ε) u (fun p q hp hq => mem_Iε.2 (hlow p q hp hq)) ha hb)

theorem mem_parahoricCongruence_iff {i c : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K} :
    g ∈ ParahoricCongruenceSubgroup i c ϖ ↔ IsParahoricCongruenceMatrix i (Valued.v ((ϖ : x.K) ^ c)) g :=
  ⟨fun h => (Subgroup.closure_le (ParahoricCongruenceSubgroup₂ i _)).2 (fun _ hy => hy) h, fun h => Subgroup.subset_closure h⟩

theorem mem_parahoricCongruence_of_integralLevi {i c : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K} (h : g ∈ IntegralLeviSubgroup i) : g ∈ ParahoricCongruenceSubgroup i c ϖ := by
  obtain ⟨hl, hk⟩ := mem_integralLevi_iff.1 h
  exact mem_parahoricCongruence_iff.2 ⟨hk, fun a b ha hb => by rw [hl a b (by omega), map_zero]; exact zero_le⟩

theorem blockUnipotent_mem_parahoricCongruence {i c : ℕ} {ϖ : x.Kˣ} {u : RamanujanSelberg.Blk n i → x.K} (h : ∀ p, Valued.v (u p) ≤ 1) :
    RamanujanSelberg.uni u ∈ ParahoricCongruenceSubgroup i c ϖ := by
  refine mem_parahoricCongruence_iff.2 ⟨blockUnipotent_mem_integralGL h, fun a b ha hb => ?_⟩
  have : a ≠ b := fun e => by subst e; omega
  simp [uni_val, RamanujanSelberg.blk, not_lt.2 ha, this]

theorem secondBlockDet_one {i : ℕ} : secondBlockDet i (1 : GL (Fin n) x.K) = 1 := by
  simp [secondBlockDet, Matrix.submatrix_one _ Subtype.val_injective]

theorem valuation_secondBlockDet_le_one {i : ℕ} {g : GL (Fin n) x.K} (hg : g ∈ RamanujanSelberg.KO x.v n) : Valued.v (secondBlockDet i g) ≤ 1 :=
  det_int fun a b => (mem_integralGL_iff_hasIntegralEntries.1 hg).1 a b

theorem secondBlockDet_mul_congr {i c : ℕ} {ϖ : x.Kˣ} {g h : GL (Fin n) x.K} (hu : RamanujanSelberg.Unif x.v ϖ) (hg : g ∈ ParahoricCongruenceSubgroup i c ϖ)
    (hh : h ∈ ParahoricCongruenceSubgroup i c ϖ) : Valued.v (secondBlockDet i (g * h) - secondBlockDet i g * secondBlockDet i h) ≤ Valued.v ((ϖ : x.K) ^ c) := by
  rw [mem_parahoricCongruence_iff] at hg hh
  have hG := (mem_integralGL_iff_hasIntegralEntries.1 hg.1).1
  have hH := (mem_integralGL_iff_hasIntegralEntries.1 hh.1).1
  simp only [secondBlockDet]
  rw [← Matrix.det_mul]
  refine det_cong (fun a b => ((mem_integralGL_iff_hasIntegralEntries.1 (mul_mem hg.1 hh.1)).1) a b) (fun a b => ?_) fun a b => ?_
  · rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]; exact mul_le_one' (hG _ _) (hH _ _)
  · simp only [Matrix.submatrix_apply, Units.val_mul, Matrix.mul_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin n => i ≤ k.val) (by simp) fun k => g.val a.1 k * h.val k b.1,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => i ≤ k.val) (fun k => g.val a.1 k * h.val k b.1),
      add_sub_cancel_left]
    refine Valuation.map_sum_le _ fun k hk => ?_
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_right' (hH k b)) (hg.2 _ _ a.2 (not_le.1 (Finset.mem_filter.1 hk).2))

theorem valuation_secondBlockDet_eq_one {i c : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K} (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) (hg : g ∈ ParahoricCongruenceSubgroup i c ϖ) :
    Valued.v (secondBlockDet i g) = 1 := by
  have h := secondBlockDet_mul_congr hu hg (inv_mem hg)
  rw [mul_inv_cancel, secondBlockDet_one] at h
  have h1 : Valued.v (secondBlockDet i g * secondBlockDet i g⁻¹) = 1 := by
    have := Valuation.map_one_sub_of_lt Valued.v (lt_of_le_of_lt h (v_pow_lt hu hc))
    rwa [sub_sub_cancel] at this
  rw [map_mul] at h1
  refine le_antisymm (valuation_secondBlockDet_le_one (mem_parahoricCongruence_iff.1 hg).1) (h1 ▸ mul_le_of_le_one_right' ?_)
  exact valuation_secondBlockDet_le_one (mem_parahoricCongruence_iff.1 (inv_mem hg)).1

theorem chi_mul {i c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {g h : GL (Fin n) x.K}
    (hg : g ∈ ParahoricCongruenceSubgroup i c ϖ) (hh : h ∈ ParahoricCongruenceSubgroup i c ϖ) : χ (secondBlockDet i (g * h)) = χ (secondBlockDet i g) * χ (secondBlockDet i h) := by
  rw [← map_mul]
  exact chi_cong hχ (by rw [map_mul, valuation_secondBlockDet_eq_one hχ.1 hc hg, valuation_secondBlockDet_eq_one hχ.1 hc hh, mul_one]) (secondBlockDet_mul_congr hχ.1 hg hh)
