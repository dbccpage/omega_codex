import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphyTheorems
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
def mu (n : ℕ) : Fin n → ℤ := fun a => -(a : ℤ)
variable (v n) in
abbrev LowerTriangularBorel : Subgroup (GLv (Fin n) v) := weightParabolicGL v (-mu n)
variable (v n) in
abbrev N0 : Subgroup (GLv (Fin n) v) := unipotentRadicalGL (mu n) (Fv F v) ⊓ IntegralGLSubgroup v (Fin n)
theorem mem_lowerTriangularBorel_iff {g : GLv (Fin n) v} : g ∈ LowerTriangularBorel v n ↔ ∀ a b, a < b → g.val a b = 0 := by simp [mem_weightParabolicGL, mu]
theorem mem_rad {g : GLv (Fin n) v} : g ∈ unipotentRadicalGL (mu n) (Fv F v) ↔ UniT g := by
  simp [mem_unipotentRadicalGL, Rad, mu, UniT]
theorem J_K : Iwb v n 1 ≤ IntegralGLSubgroup v (Fin n) := (Subgroup.closure_le _).2 fun _ h => h.1
theorem N_J : N0 v n ≤ Iwb v n 1 := fun g h => Subgroup.subset_closure ⟨h.2, fun i j e => by
  rw [mem_rad.1 h.1 i j e]; simp [(residueCard_pos₃ v).le]⟩
theorem C_J : PrincipalCongruenceSubgroupGL v (Fin n) 1 ≤ Iwb v n 1 := fun _ h =>
  Subgroup.subset_closure ⟨principalCongruenceSubgroupGL_le₄ 1 h, fun i j _ => h.1 i j⟩
theorem J_fac {a} (h : a ∈ Iwb v n 1) : ∃ u ∈ N0 v n, u * a ∈ LowerTriangularBorel v n ∧ u * a ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1 := by
  have : ∃ u ∈ N0 v n, u * a ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1 := by
    induction h using Subgroup.closure_induction with
    | mem g hg =>
      let M : Matrix (Fin n) (Fin n) (Fv F v) := of fun i j => if j ≤ i then (1 : Matrix _ _ _) i j else g.val i j
      obtain ⟨c, hc, e⟩ := Cong.exists_gl one_pos (g := M * (g⁻¹).val) fun i j => by
        rw [show M * (g⁻¹).val - 1 = (M - g.val) * (g⁻¹).val by rw [sub_mul, Units.mul_inv]]
        refine (norm_mul_entry_le_nonarchimedean (pow_pos (inv_residueCard_pos₂ v) 1).le zero_le_one (fun i j => ?_) (mem_integralGLSubgroup.1 hg.1).2 i j).trans_eq
          (mul_one _)
        simp only [M, Matrix.sub_apply, of_apply]; split_ifs with c
        · rw [norm_sub_rev]; exact hg.2 i j c
        · simp [(residueCard_pos₃ v).le]
      refine ⟨(c * g)⁻¹, inv_mem ⟨mem_rad.2 fun i j h => ?_, mul_mem (principalCongruenceSubgroupGL_le₄ 1 hc) hg.1⟩, ?_⟩
      · rw [Units.val_mul, e, mul_assoc, Units.inv_mul, mul_one]; simp [M, h]
      · simpa [mul_assoc] using principalCongruenceSubgroupGL_conj (inv_mem hg.1) (inv_mem hc)
    | one => exact ⟨1, one_mem _, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, hu, h⟩ := ha; obtain ⟨u', hu', h'⟩ := hb
      exact ⟨u' * u, mul_mem hu' hu, by simpa [mul_assoc] using mul_mem (principalCongruenceSubgroupGL_conj hu'.2 h) h'⟩
    | inv a _ ha =>
      obtain ⟨u, hu, h⟩ := ha
      exact ⟨u⁻¹, inv_mem hu, by simpa [mul_assoc] using principalCongruenceSubgroupGL_conj (inv_mem hu.2) (inv_mem h)⟩
  obtain ⟨u, hu, h⟩ := this
  obtain ⟨u', h1, h2, h3⟩ := iwahori one_pos (mu n) h
  exact ⟨u' * u, mul_mem ⟨h1, principalCongruenceSubgroupGL_le₄ 1 h2⟩ hu, by rwa [mul_assoc], by rw [mul_assoc]; exact mul_mem h2 h⟩
theorem low_conj {ν : Fin n → ℤ} (hν : Antitone ν) {b} (h : b ∈ LowerTriangularBorel v n) (c : b ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1) :
    (tG v ν)⁻¹ * b * tG v ν ∈ PrincipalCongruenceSubgroupGL v (Fin n) 1 := (mem_principalCongruenceSubgroupGL_pos one_pos).2 fun i j => by
  have := uniformizerTorus_conj_val (μ := -ν) (g := b)
  rw [tG_map_neg, inv_inv] at this
  rw [this, norm_torusConj_sub_one]
  by_cases e : i < j
  · simp [mem_lowerTriangularBorel_iff.1 h i j e, e.ne, (residueCard_pos₃ v).le]
  · refine (mul_le_of_le_one_left (norm_nonneg _) (zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le ?_)).trans (c.1 i j)
    simpa using hν (not_lt.1 e)
theorem tG_mem_parGL (ν μ : Fin n → ℤ) : tG v ν ∈ weightParabolicGL v μ := (tG_mem_levGL (ν := μ)).1
theorem up_conj {ν : Fin n → ℤ} (k : ℕ) (hν : ∀ a b, a < b → (k : ℤ) ≤ ν a - ν b) {u} (h : u ∈ N0 v n) :
    tG v ν * u * (tG v ν)⁻¹ ∈ N0 v n ∧ tG v ν * u * (tG v ν)⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) k := by
  have : ∀ u ∈ N0 v n, Cong v k (tG v ν * u * (tG v ν)⁻¹).val := fun u h => by
    rw [uniformizerTorus_conj_val]
    simpa using cong_up (μ := mu n) (ν := ν) k (cong_zero.2 (mem_integralGLSubgroup.1 h.2).1) (mem_unipotentRadicalGL.1 h.1)
      fun a b e _ => hν a b (by simpa [mu] using e)
  have c : tG v ν * u * (tG v ν)⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) k :=
    ⟨this u h, by simpa [mul_assoc] using this _ (inv_mem h)⟩
  exact ⟨⟨par_norm (tG_mem_parGL _ _) h.1, principalCongruenceSubgroupGL_le₄ k c⟩, c⟩
theorem reps_t (ν : Fin n → ℤ) : ∃ R : Finset (GLv (Fin n) v), (∀ r ∈ R, r ∈ N0 v n) ∧ ∀ u ∈ N0 v n,
    ∃! r, r ∈ R ∧ (tG v ν)⁻¹ * (r⁻¹ * u) * tG v ν ∈ N0 v n := by
  let H := (IntegralGLSubgroup v (Fin n)).comap (MulAut.conj (tG v ν)⁻¹).toMonoidHom
  have o : IsOpen (H : Set (GLv (Fin n) v)) :=
    integralGLSubgroup_open.preimage (f := fun g => (tG v ν)⁻¹ * g * (tG v ν)⁻¹⁻¹) (by fun_prop)
  have := Subgroup.quotient_finite_of_isOpen (H.subgroupOf (IntegralGLSubgroup v (Fin n))) (o.preimage continuous_subtype_val)
  obtain ⟨R, h1, h2⟩ := reps (H := H) (N := N0 v n) fun e => (Subgroup.finiteIndex_of_finite_quotient
    (H := H.subgroupOf (IntegralGLSubgroup v (Fin n)))).1 (Subgroup.relIndex_eq_zero_of_le_right inf_le_right e)
  refine ⟨R, h1, fun u hu => (existsUnique_congr fun r => and_congr_right fun hr => ?_).1 (h2 u hu)⟩
  have := par_norm (inv_mem (tG_mem_parGL ν _)) (mul_mem (inv_mem (h1 r hr).1) hu.1)
  rw [inv_inv] at this
  simp [H, this]
theorem NP (u) (h : u ∈ N0 v n) (h' : u ∈ LowerTriangularBorel v n) : u = 1 := rad_opp h.1 h'
def dz (z : ℂ) : GLv (Fin n) v →* ℂˣ := MonoidHom.toHomUnits
  { toFun := fun g => (‖g.val.det‖ : ℂ) ^ z
    map_one' := by simp
    map_mul' := fun g h => by
      simp only [Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)] }
theorem dz_eq_one_of_mem_integralGL (z : ℂ) {k} (h : k ∈ IntegralGLSubgroup v (Fin n)) : dz z k = 1 := Units.ext (by simp [dz, norm_det_integralGLSubgroup h])
theorem w_conj (p : GLv (Fin n) v) (a b) : (Jn n _ * p * Jn n _).val a b = p.val a.rev b.rev := by
  simp [mul_apply, Jn_val, Fin.rev_eq_iff, eq_comm (a := b)]
theorem w_w (g : GLv (Fin n) v) : Jn n _ * (Jn n _ * g) = g := by rw [← mul_assoc, Jn_mul_self_eq_one, one_mul]
theorem borel_rho (i : Fin n) : (borel n).rho i = rhoB n i := by
  have h1 : (Finset.univ.filter fun a : Fin n => i < a) = Finset.Ioi i := by ext; simp
  have h2 : (Finset.univ.filter fun a : Fin n => a < i) = Finset.Iio i := by ext; simp
  have := i.2
  show ((((Finset.univ.filter fun a : Fin n => i < a).card : ℂ)) -
    (Finset.univ.filter fun a : Fin n => a < i).card) / 2 = _
  rw [h1, h2, Fin.card_Ioi, Fin.card_Iio, rhoB, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
theorem act_triv {β : Blocks n} {z w} (e : ∀ i, z i + β.rho i = w) {l p} (h : β.HasLeviComponent l p) (y) :
    Lc.act (v := v) β (fun _ => triv _) z l y = (dz w p : ℂ) • y := by
  show (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + β.rho i)) •
    PiTensorProduct.map (fun _ => 1) y = (‖p.val.det‖ : ℂ) ^ w • y
  rw [PiTensorProduct.map_one, h.det, norm_prod, Lc.cpow_prod _ _ fun _ => norm_nonneg _]
  simp only [e]; rfl
theorem tμ_eq (μ : Fin n → ℤ) : tμ n v μ = tG v μ := Units.ext rfl
theorem mem_A {β : Blocks n} {x z} (e : ∀ i, x i + β.rho i = z) (hβ : ∀ a b, β.blk b < β.blk a ↔ b < a) {f} :
    (fun g => f (Jn n _ * g)) ∈ ParabolicInducedSpace (v := v) β (fun _ => triv _) x ↔ FSmooth f ∧ Eqv (LowerTriangularBorel v n) (dz z) f := by
  have a : ∀ l p y, β.HasLeviComponent l p → Lc.act (v := v) β (fun _ => triv _) x l y =
      (dz z (Jn n _ * p * Jn n _) : ℂ) • y := fun l p y h => by
    rw [map_mul, map_mul, dz_eq_one_of_mem_integralGL z Jn_mem_integralGL, one_mul, mul_one]
    exact act_triv e h y
  refine Lc.mem_I.trans (and_congr ?_ ⟨fun h p hp g => ?_, fun h l p g e => ?_⟩)
  · refine iff_of_eq (congrArg IsOpen (Set.ext fun j => ⟨fun h => funext fun g => ?_, fun h => funext fun g => ?_⟩))
    · have : f (Jn n _ * (Jn n _ * g * j)) = f (Jn n _ * (Jn n _ * g)) := congrFun h (Jn n _ * g)
      rwa [mul_assoc, w_w, w_w] at this
    · exact (congrArg f (mul_assoc ..).symm).trans (congrFun h (Jn n _ * g))
  · obtain ⟨l, e⟩ := Blocks.exists_hasLeviComponent (β := β) (p := Jn n _ * p * Jn n _) fun a b c => by
      rw [w_conj]; exact mem_lowerTriangularBorel_iff.1 hp _ _ (Fin.rev_lt_rev.2 ((hβ _ _).1 c))
    have := h l _ (Jn n _ * g) e
    rw [a l _ _ e] at this
    simpa only [mul_assoc, w_w, Jn_mul_self_eq_one, mul_one] using this
  · rw [a l p _ e, ← h _ (mem_lowerTriangularBorel_iff.2 fun a b c => by rw [w_conj]; exact e.1 _ _ ((hβ _ _).2 (Fin.rev_lt_rev.2 c)))]
    simp only [mul_assoc, w_w]
theorem cover : ∃ S : Finset (GLv (Fin n) v), (∀ s ∈ S, s ∈ IntegralGLSubgroup v (Fin n)) ∧
    ∀ g, ∃ s ∈ S, Om (LowerTriangularBorel v n) (N0 v n) (g * s) := by
  obtain ⟨S, h1, h2⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) 1) integralGLSubgroup_compact
  refine ⟨S, h1, fun g => ?_⟩
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL (Jn n _ * g)
  obtain ⟨s, hs, c⟩ := h2 _ (inv_mem (mul_mem Jn_mem_integralGL hk))
  have p : Jn n _ * (u * tG v μ) * Jn n _ ∈ LowerTriangularBorel v n := mem_lowerTriangularBorel_iff.2 fun a b c => by
    rw [w_conj]
    exact mul_mem (rad_le_par (mem_rad.2 hu)) (tG_mem_parGL μ (mu n)) _ _ (by simpa [mu] using c)
  refine ⟨s, hs, ?_⟩
  rw [show g * s = (Jn n _ * (u * tG v μ) * Jn n _) * (s⁻¹ * (Jn n _ * k)⁻¹)⁻¹ by
    rw [← w_w g, e]; simp [mul_assoc, w_w, tμ_eq],
    memSubgroupProduct_mul_right N_J (fun a h => (J_fac h).imp fun _ h => ⟨h.1, h.2.1⟩) (C_J (inv_mem c))]
  exact ⟨1, one_mem _, by simpa using p⟩
end AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas
