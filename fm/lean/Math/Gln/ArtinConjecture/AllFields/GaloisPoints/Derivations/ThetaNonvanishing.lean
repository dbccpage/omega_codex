import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.ConstantTerm
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
namespace ArtinAllFields.Gal.GaloisPointDerivations
open ArtinSoluble ArtinSoluble.CA Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k ι σ : Type} [CommRing A] [Field k] [Algebra A k]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {ρ : MatRep F.G ι k} {e : F.G → k}

section
variable {b c : F.G → ι → k}
theorem col_mul (hb : b ∈ ρ.cocycles A S.set) (g h) : b (g * h) = b g + ρ g *ᵥ b h := hb.mul g h
theorem row_mul (hc : c ∈ ρ.dual.cocycles A S.set) (g h) : c (g * h)⁻¹ = c h⁻¹ + c g⁻¹ ᵥ* ρ h := by
  simp [col_mul hc, mulVec_transpose]
theorem theta_eq {g x} (h : (ρ g - 1).det ≠ 0) (hx : b g = ρ g *ᵥ x - x) : theta ρ b c e g = e g - c g⁻¹ ⬝ᵥ x := by
  rw [theta, show b g = (ρ g - 1) *ᵥ x by simp [hx, sub_mulVec], mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]
theorem reg_conj (ρ : MatRep F.G ι k) (g h) : (ρ (h * g * h⁻¹) - 1).det = (ρ g - 1).det := by
  rw [← det_units_conj (ρ.toHomUnits h) (ρ g - 1), mul_sub, sub_mul, mul_one, Units.mul_inv, map_mul, map_mul]; rfl
theorem cont_reg (hρ : ρ.IsRep A S.set) : IsCont A fun g => (ρ g - 1).det := .det fun i j => (hρ.cont i j).sub (.const _)
theorem cont_border (hρ : ρ.IsRep A S.set) (hb : ∀ i, IsCont A fun g => b g i) (hc : ∀ i, IsCont A fun g => c g i) :
    IsCont A fun g => (ρ g + vecMulVec (b g) (c g⁻¹) - 1).det - (ρ g - 1).det :=
  .sub (.det fun i j => ((hρ.cont i j).add ((hb i).mul ((hc j).comp continuous_inv))).sub (.const _)) (cont_reg hρ)

variable (hρ : ρ.IsRep A S.set) (hb : b ∈ ρ.cocycles A S.set) (hc : c ∈ ρ.dual.cocycles A S.set) (he : IsCorner A S b c e)
include hb hc he

theorem theta_conj {g g' h} (r : (ρ g - 1).det ≠ 0) (r' : (ρ g' - 1).det ≠ 0) (q : g' * h = h * g) :
    theta ρ b c e g' = theta ρ b c e g := by
  obtain ⟨x, hx⟩ := exists_split r (b g)
  have h1 := congrArg b q
  have h2 := congrArg e q
  have h3 := congrArg (fun g => c g⁻¹ ⬝ᵥ x) q
  have h4 := congrArg (fun g => ρ g *ᵥ x) q
  simp only [col_mul hb, row_mul hc, he.mul, map_mul, ← mulVec_mulVec, hx, mulVec_sub, dotProduct_sub, add_dotProduct,
    ← dotProduct_mulVec] at h1 h2 h3 h4
  rw [theta_eq r hx, theta_eq r' (x := ρ h *ᵥ x - b h) (by rw [mulVec_sub]; linear_combination h1 - h4), dotProduct_sub]
  linear_combination h2 - h3

include hρ

theorem isTest_theta [IsCNL A] {U} (t : IsTest S U) {g} (hg : g ∈ U ∩ {g | (ρ g - 1).det ≠ 0 ∧ theta ρ b c e g ≠ 0}) (ε : F.ε g = 1) :
    IsTest S (U ∩ {g | (ρ g - 1).det ≠ 0 ∧ theta ρ b c e g ≠ 0}) := by
  refine ⟨t.isOpen.inter ?_, fun g ⟨u, r, n⟩ h => ⟨t.conj g u h, ?_⟩, fun g ⟨u, r⟩ h hh => ⟨t.level g u h hh, ?_⟩, g, hg, ε⟩
  · convert ((cont_reg hρ).isOpen_ne 0).inter
      ((((cont_reg hρ).mul he.cont).sub (cont_border hρ hb.cont.apply hc.cont.apply)).isOpen_ne 0) using 1
    refine Set.ext fun g => and_congr_right fun r => ?_
    obtain ⟨x, hx⟩ := exists_split r (b g)
    simp [theta_eq r hx, hx, det_border, ← mul_sub, r]
  · have r' := (reg_conj ρ g h).trans_ne r
    exact ⟨r', (theta_conj hb hc he r r' (inv_mul_cancel_right _ _)).trans_ne n⟩
  · simpa only [Set.mem_setOf, theta, col_mul hb, row_mul hc, he.mul, map_mul, hρ.unr h hh, hb.unr h hh, he.unr h hh, hc.inv h, hc.unr h hh,
      mul_one, map_zero, neg_zero, mulVec_zero, dotProduct_zero, add_zero, zero_add, vecMul_one] using r

theorem exists_shift (m l : ι → k) : ∃ e', IsCorner A S (b - cobd ρ.lin m) (c - cobd ρ.dual.lin l) e' ∧
    ∀ g, (ρ g - 1).det ≠ 0 → theta ρ (b - cobd ρ.lin m) (c - cobd ρ.dual.lin l) e' g = theta ρ b c e g := by
  have eb (g) : (b - cobd ρ.lin m) g = b g - (ρ g *ᵥ m - m) := rfl
  have ec (g) : (c - cobd ρ.dual.lin l) g⁻¹ = c g⁻¹ - (l ᵥ* ρ g - l) := by simp [mulVec_transpose]
  refine ⟨fun g => e g - c g⁻¹ ⬝ᵥ m - l ⬝ᵥ (b - cobd ρ.lin m) g, ⟨fun g h => ?_, ?_, fun h hh => ?_⟩, fun g r => ?_⟩
  · simp only [eb, ec, col_mul hb, row_mul hc, he.mul, map_mul, ← mulVec_mulVec, dotProduct_sub, add_dotProduct, dotProduct_add,
      sub_dotProduct, ← dotProduct_mulVec]
    ring
  · exact (he.cont.sub (.sum _ fun i _ => ((hc.cont.apply i).comp continuous_inv).mul (.const _))).sub
      (.sum _ fun i _ => (IsCont.const _).mul ((hb.cont.sub (hρ.cobd m).cont).apply i))
  · simp [hρ.unr h hh, hb.unr h hh, he.unr h hh, hc.inv h, hc.unr h hh]
  · obtain ⟨x, hx⟩ := exists_split r (b g)
    rw [theta_eq r hx, theta_eq r (x := x - m) (by rw [eb, hx, mulVec_sub]; abel)]
    simp only [eb, ec, hx, dotProduct_sub, sub_dotProduct, ← dotProduct_mulVec]
    ring
end

omit [DecidableEq ι] in
theorem block_mulVec (X : Matrix ι ι k) (x : ι × σ → k) (i s) : ((blockDiagonal fun _ => X) *ᵥ x) (i, s) = (X *ᵥ fun i => x (i, s)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
theorem block_reg {X : Matrix ι ι k} (h : (X - 1).det ≠ 0) : ((blockDiagonal fun _ : σ => X) - 1).det ≠ 0 := by
  rw [← blockDiagonal_one, ← blockDiagonal_sub, det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.2 fun _ _ => h

variable [CharP k p] (pl : Plain ρ)
include pl

theorem exists_gamma (N : OpenSubgroup F.G) : ∃ γ ∈ N, F.ε γ = 1 ∧ Contr (ρ γ) := by
  obtain ⟨g, a, ε, h, ha⟩ := pl.free
  obtain ⟨m, hm, -, mem⟩ := N.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  obtain ⟨q, hq⟩ := exists_contr p _ a h ha hm
  exact ⟨(g ^ m) ^ q, N.toSubgroup.pow_mem mem q, by simp [ε], by simpa using hq⟩

theorem dense_reg : {g | F.ε g = 1} ⊆ closure {g | (ρ g - 1).det ≠ 0 ∧ F.ε g = 1} := by
  refine fun g (hg : _ = _) => mem_closure_iff.2 fun U o m => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_mul_const g)) (by simpa)
  obtain ⟨γ, mem, ε, c⟩ := exists_gamma pl N.toOpenSubgroup
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (ρ γ ^ j * ρ g - 1).det ≠ 0 := by
    by_contra! h
    simpa [h, ← Pi.zero_def] using (c.eq (ρ g)).symm
  exact ⟨γ ^ j * g, hN (pow_mem mem j), by simpa using hj, by simp [ε, hg]⟩

variable [IsCNL A] (hρ : ρ.IsRep A S.set)
include hρ

theorem isTest_reg : IsTest S {g | (ρ g - 1).det ≠ 0} :=
  let ⟨γ, _, ε, c⟩ := exists_gamma pl ⊤
  ⟨(cont_reg hρ).isOpen_ne 0, fun g r h => (reg_conj ρ g h).trans_ne r, fun g r h hh => by simpa [hρ.unr h hh] using r, γ, c.reg, ε⟩

variable {M : MatRep F.G (ι × σ) k} (hΓ : ∀ g, F.ε g = 1 → M g = blockDiagonal fun _ => ρ g) {b c : F.G → ι × σ → k}
  (hb : b ∈ M.cocycles A S.set) (hc : c ∈ M.dual.cocycles A S.set) (he : IsCorner A S b c e)
  (h0 : ∀ g, F.ε g = 1 → (ρ g - 1).det ≠ 0 → theta M b c e g = 0)
include hΓ hb hc he h0

theorem corner_zero {γ} (ε : F.ε γ = 1) (C : Contr (ρ γ)) (bγ : b γ = 0) (cγ : c γ = 0) {g} (hg : F.ε g = 1) : e g = 0 := by
  have H (g) (hg : F.ε g = 1) : e g * (ρ g - 1).det =
      ∑ s, ((ρ g + vecMulVec (fun i => b g (i, s)) (fun i => c g⁻¹ (i, s)) - 1).det - (ρ g - 1).det) := by
    refine closure_minimal (s := {g | (ρ g - 1).det ≠ 0 ∧ F.ε g = 1}) (fun g ⟨r, hg⟩ => ?_) ((he.cont.mul (cont_reg hρ)).isClosed_eq (.sum .univ fun s _ =>
      cont_border hρ (fun i => hb.cont.apply (i, s)) fun i => hc.cont.apply (i, s))) (dense_reg pl hg)
    have r' : (M g - 1).det ≠ 0 := hΓ g hg ▸ block_reg r
    obtain ⟨x, hx⟩ := exists_split r' (b g)
    have (s : σ) : (fun i => b g (i, s)) = ρ g *ᵥ (fun i => x (i, s)) - fun i => x (i, s) := by ext i; simp [hx, hΓ g hg, block_mulVec]
    simp only [Set.mem_setOf, this, det_border]
    rw [← Finset.mul_sum, sub_eq_zero.1 ((theta_eq r' hx).symm.trans (h0 g hg r)), mul_comm, dotProduct, Fintype.sum_prod_type_right]
    rfl
  have eγ : e γ = 0 := by simpa [theta, bγ] using h0 γ ε C.reg
  have cγ' : c γ⁻¹ = 0 := by simp [hc.inv, cγ]
  have J (j : ℕ) : e (γ ^ j * g) = e g ∧ c (γ ^ j * g)⁻¹ = c g⁻¹ ∧ ∀ s, (fun i => b (γ ^ j * g) (i, s)) = (ρ γ ^ j) *ᵥ fun i => b g (i, s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_assoc, he.mul, row_mul hc, col_mul hb γ, ih.1, ih.2.1]
      simp [eγ, cγ', bγ, hΓ γ ε, block_mulVec, ih.2.2]
  have : (e g • fun j : ℕ => (ρ γ ^ j * ρ g - 1).det) = ∑ s,
      ((fun j : ℕ => (ρ γ ^ j * (ρ g + vecMulVec (fun i => b g (i, s)) fun i => c g⁻¹ (i, s)) - 1).det) - fun j : ℕ => (ρ γ ^ j * ρ g - 1).det) := by
    ext j
    simpa only [J j, map_mul, map_pow, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_vecMulVec] using
      H (γ ^ j * g) (by simp [ε, hg])
  simpa [C.eq, -Finset.sum_sub_distrib] using congrArg mean this

theorem row_zero {γ} (ε : F.ε γ = 1) (C : Contr (ρ γ)) (bγ : b γ = 0) (cγ : c γ = 0)
    (bi : ∀ a : σ → k, (∀ g, F.ε g = 1 → ∀ i, ∑ s, a s * b g (i, s) = 0) → a = 0) {g} (hg : F.ε g = 1) : c g = 0 := by
  have Z (g) := corner_zero pl hρ hΓ hb hc he h0 ε C bγ cγ (g := g)
  have H (h) (hh : F.ε h = 1) : c g ⬝ᵥ b h = 0 := by simpa [Z, hg, hh] using (he.mul g⁻¹ h).symm
  ext ⟨i, s⟩
  refine congrFun (bi (fun s => c g (i, s)) fun h hh j => ?_) s
  have (X : Matrix ι ι k) : ∑ s, (fun i => c g (i, s)) ⬝ᵥ X *ᵥ (fun i => b h (i, s)) = 0 := by
    induction Submodule.eq_top_iff'.1 pl.spans X using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨x, (hx : _ = _), rfl⟩ := m
      have := H (x * h) (by simp [hx, hh])
      rw [col_mul hb, dotProduct_add, H x hx, zero_add, hΓ x hx] at this
      simpa only [dotProduct, Fintype.sum_prod_type_right, block_mulVec] using this
    | zero => simp
    | add _ _ _ _ a b => simp [add_mulVec, Finset.sum_add_distrib, a, b]
    | smul t _ _ a => simp [smul_mulVec, ← Finset.mul_sum, a]
  simpa [single_mulVec, dotProduct, Function.update_apply] using this (single i j 1)

theorem mem_cobd (hM : M.IsRep A S.set)
    (bi : ∀ (a : σ → k) (m : ι → k), (∀ g, F.ε g = 1 → ∀ i, ∑ s, a s * b g (i, s) = (ρ g *ᵥ m - m) i) → a = 0) :
    c ∈ LinearMap.range (cobd M.dual.lin) := by
  obtain ⟨γ, -, ε, C⟩ := exists_gamma pl ⊤
  have r : (M γ - 1).det ≠ 0 := hΓ γ ε ▸ block_reg C.reg
  have r' : (M.dual γ⁻¹ - 1).det ≠ 0 := by rw [← det_transpose]; simpa using r
  obtain ⟨m, hm⟩ := exists_split r (b γ)
  obtain ⟨l, hl⟩ := exists_split r' (c γ⁻¹)
  obtain ⟨e', he', q⟩ := exists_shift hM hb hc he m l
  have hc' := Submodule.sub_mem _ hc (hM.dual.cobd l)
  have Z (g) := row_zero (g := g) pl hρ hΓ (Submodule.sub_mem _ hb (hM.cobd m)) hc' he'
    (fun g hg r => (q g (hΓ g hg ▸ block_reg r)).trans (h0 g hg r)) ε C (sub_eq_zero.2 hm)
    (hc'.zeros.inv_mem_iff.1 (sub_eq_zero.2 hl)) fun a h => bi a (∑ s, a s • fun i => m (i, s)) fun g hg i => by
      simpa [hΓ g hg, block_mulVec, mul_sub, sub_eq_zero, mulVec_sum, mulVec_smul] using h g hg i
  refine ⟨l, (sub_eq_zero.1 (funext fun g => eq_zero_of_mulVec_eq_zero r' ?_)).symm⟩
  have := col_mul hc' g (g⁻¹ * (γ⁻¹ * g))
  rw [mul_inv_cancel_left, col_mul hc', Z γ⁻¹ (by simp [ε]), Z (g⁻¹ * _) (by simp [ε]), zero_add] at this
  rw [sub_mulVec, this]; simp

end ArtinAllFields.Gal.GaloisPointDerivations
