import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.HermitianTensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]
  {Ω' : Type} [AddCommGroup Ω'] [Module R Ω'] {ψ : Psi F R}
open TensorProduct

instance : Herm F F := ⟨fun x y => x * star y, fun _ _ _ => add_mul .., fun _ _ _ => mul_assoc .., by simp [mul_comm],
  fun x h => by simpa using h 1⟩
@[simp] lemma form_line (x y : F) : ⟪x, y⟫ = x * star y := rfl
instance : Herm F (V × W) := ⟨fun x y => ⟪x.1, y.1⟫ + ⟪x.2, y.2⟫, fun _ _ _ => by simp; ring, fun _ _ _ => by simp; ring, by simp,
  fun x h => Prod.ext (Herm.nondeg (F := F) _ fun y => by simpa using h (y, 0)) (Herm.nondeg (F := F) _ fun y => by simpa using h (0, y))⟩
@[simp] lemma form_prod (x y : V × W) : ⟪x, y⟫ = ⟪x.1, y.1⟫ + ⟪x.2, y.2⟫ := rfl

def Uni.prod : Uni F V × Uni F W →* Uni F (V × W) :=
  .mk' (fun g => ⟨g.1.1.prodCongr g.2.1, fun x y => by simp⟩) fun _ _ => rfl
@[simp] lemma Uni.prod_apply (g : Uni F V × Uni F W) (x : V × W) : (Uni.prod g).1 x = (g.1.1 x.1, g.2.1 x.2) := rfl
def block : Uni F V × unitary F →* Uni F (V × F) := Uni.prod.comp (.prodMap (.id _) (scal F))
@[simp] lemma block_apply (g : Uni F V × unitary F) (x : V × F) : (block g).1 x = (g.1.1 x.1, g.2.1 * x.2) := rfl
variable (V) in
def refl : unitary F →* Uni F (V × F) := block.comp (.inr _ _)
@[simp] lemma refl_apply (t : unitary F) (x : V × F) : (refl V t).1 x = (x.1, t.1 * x.2) := rfl

lemma block_injective : Function.Injective (block (F := F) (V := V)) := fun g h e =>
  Prod.ext (Uni.ext fun x => congrArg (fun u : Uni F (V × F) => (u.1 (x, 0)).1) e)
    (Subtype.ext (by simpa using congrArg (fun u : Uni F (V × F) => (u.1 (0, 1)).2) e))
lemma exists_block (g : Uni F (V × F)) {c : F} (h : g.1 (0, 1) = (0, c)) : ∃ u : Uni F V × unitary F, u.2.1 = c ∧ block u = g := by
  have hc : c * star c = 1 := by have k := g.2 (0, 1) (0, 1); rw [h] at k; simpa using k
  have h0 : ∀ x : V, (g.1 (x, 0)).2 = 0 := fun x => by
    have k := g.2 (x, 0) (0, 1); rw [h] at k; simpa [left_ne_zero_of_mul_eq_one hc] using k
  refine ⟨(Uni.of (LinearMap.fst F V F ∘ₗ g.1.toLinearMap ∘ₗ LinearMap.inl F V F) fun x y => ?_,
    ⟨c, Unitary.mem_iff_self_mul_star.2 hc⟩), rfl, Uni.ext fun x => ?_⟩
  · simpa [h0, -Uni.form] using g.2 (x, 0) (y, 0)
  · conv_rhs => rw [show x = (x.1, 0) + x.2 • (0, 1) by simp, map_add, map_smul, h]
    ext <;> simp [h0, mul_comm]

def Tens.addLine (T : Tens F W V E) : Tens F W (V × F) (E × W) where
  t := LinearMap.mk₂ F (fun w x => (T.t w x.1, x.2 • w)) (by simp) (fun c w x => by simp [smul_comm c]) (by simp [add_smul]) (by simp [mul_smul])
  form _ _ _ _ := by simp; ring
  spans x h := Prod.ext (T.spans _ fun w v => by simpa using h w (v, 0)) (Herm.nondeg (F := F) _ fun w => by simpa using h w (0, 1))
lemma Tens.addLine_t (T : Tens F W V E) (w : W) (x : V × F) : T.addLine.t w x = (T.t w x.1, x.2 • w) := rfl

lemma mem_refl_smul (t : unitary F) (X : MaximalIsotropic F (V × F)) (x : V × F) : x ∈ (refl V t • X).1 ↔ (x.1, star t.1 * x.2) ∈ X.1 := by
  rw [MaximalIsotropic.smul_val, Submodule.mem_map_equiv]
  change ((refl V t)⁻¹).1 x ∈ _ ↔ _
  rw [← map_inv]; rfl

lemma exists_section (ho : Odd (finrank F V)) : ∃ s : MaximalIsotropic F V → MaximalIsotropic F (V × F),
    Function.Bijective (fun x : unitary F × MaximalIsotropic F V => refl V x.1 • s x.2) ∧
    ∀ B, (∀ x ∈ B.1, (x, 0) ∈ (s B).1) ∧ ∀ x ∈ perp B.1, ∃ c, (x, c) ∈ (s B).1 := by
  have hy : ∀ B : MaximalIsotropic F V, ∃ y ∈ perp B.1, ⟪y, y⟫ = -1 := fun B => by
    obtain ⟨y, hy, h⟩ := B.2.exists_aniso ho
    obtain ⟨c, hc⟩ := exists_norm (a := -1 / ⟪y, y⟫) (by simp)
    exact ⟨c • y, Submodule.smul_mem _ c hy, by simp; linear_combination (eq_div_iff h).1 hc⟩
  choose y hy h1 using hy
  have hs : ∀ B : MaximalIsotropic F V, ∃ X : MaximalIsotropic F (V × F), ∀ x, x ∈ X.1 ↔ x.1 - x.2 • y B ∈ B.1 := fun B => by
    refine ⟨⟨B.1.comap (LinearMap.fst F V F - (LinearMap.snd F V F).smulRight (y B)), fun x hx z hz => ?_, fun x hx h0 => ?_⟩, fun _ => Iff.rfl⟩
    · have a := B.2.iso hx _ hz; have b := orth_symm (hy B _ hx); have c := hy B _ hz
      simp [h1] at a b c ⊢; linear_combination a + star z.2 * b + x.2 * c
    · have a := hx (y B, 1) (by simp); have b := orth_symm a
      refine B.2.max _ (fun z hz => by simpa [hy B z hz] using hx (z, 0) (by simpa)) ?_
      simp [h1] at a b h0 ⊢; linear_combination h0 - star x.2 * a - x.2 * b
  choose s hs using hs
  have lift : ∀ X : MaximalIsotropic F (V × F), ∀ x ∈ perp (X.1.comap (LinearMap.inl F V F)), ∃ c, (x, c) ∈ X.1 := fun X x hx => by
    have e := X.2.perp_eq (by simpa using ho.add_one)
    obtain ⟨u, hu, u0⟩ : ∃ u ∈ X.1, u.2 ≠ 0 := by
      by_contra! h; exact one_ne_zero (h (0, 1) (e.le fun u hu => by simp [h u hu]))
    refine ⟨-⟪x, u.1⟫ / star u.2, e.le fun z hz => ?_⟩
    have k := hx (z.1 - (z.2 / u.2) • u.1) (by
      rw [Submodule.mem_comap]; convert sub_mem hz (X.1.smul_mem (z.2 / u.2) hu) using 1; ext <;> simp [u0])
    simp at k ⊢; linear_combination k
  refine ⟨s, ⟨?_, fun X => ?_⟩, fun B => ⟨fun x hx => by simpa [hs], fun x hx => lift _ x fun z hz => hx z (by simpa [hs] using hz)⟩⟩
  · rintro ⟨t, B⟩ ⟨t', B'⟩ e
    have k : ∀ x, x ∈ (refl V t • s B).1 ↔ x ∈ (refl V t' • s B').1 := fun x => by rw [show refl V t • s B = _ from e]
    simp only [mem_refl_smul, hs] at k
    obtain rfl : B = B' := Subtype.ext (Submodule.ext fun x => by simpa using k (x, 0))
    have a := orth_symm (hy B _ ((k (y B, t.1)).1 (by simp)))
    simp [h1] at a
    exact Prod.ext (Subtype.ext (by linear_combination t'.1 * a - t.1 * t'.2.1)) rfl
  · let B : MaximalIsotropic F V := ⟨X.1.comap (LinearMap.inl F V F), fun x hx z hz => by simpa using X.2.iso hx _ hz, fun x hx h0 => by
      obtain ⟨c, hc⟩ := lift X x hx
      obtain rfl : c = 0 := by simpa [h0] using X.2.iso hc _ hc
      exact hc⟩
    obtain ⟨c, hc⟩ := lift X _ (hy B)
    have k := X.2.iso hc _ hc
    simp [h1] at k
    refine ⟨(⟨c, Unitary.mem_iff_self_mul_star.2 (by linear_combination k)⟩, B), Subtype.ext (MaxIso.eq_of_le (Subtype.prop _) X.2.iso ?_)⟩
    rintro _ ⟨x, hx, rfl⟩
    have a : (x.1 - x.2 • y B, 0) ∈ X.1 := (hs B x).1 hx
    simpa [mul_comm] using add_mem a (X.1.smul_mem x.2 hc)

namespace Heis
def fst (K : Heis (E × W) Ω ψ) : Heis E Ω ψ := ⟨fun x => K.ρ (x, 0), K.zero, fun x y => by simp [K.mul]⟩
def snd (K : Heis (E × W) Ω ψ) : Heis W Ω ψ := ⟨fun x => K.ρ (0, x), K.zero, fun x y => by simp [K.mul]⟩
variable (H : Heis E Ω ψ) (H' : Heis W Ω' ψ)
def tensor : Heis (E × W) (Ω ⊗[R] Ω') ψ := ⟨fun x => TensorProduct.map (H.ρ x.1) (H'.ρ x.2), by simp, fun x y => by
  rw [← TensorProduct.map_mul, H.mul, H'.mul, map_smul_left, map_smul_right, smul_smul, ← AddChar.map_add_eq_mul]; rfl⟩
lemma weil_prod (g : Uni F E × Uni F W) (x : Ω) (y : Ω') : (H.tensor H').weil (Uni.prod g) (x ⊗ₜ y) = H.weil g.1 x ⊗ₜ H'.weil g.2 y := by
  simp [weil, tensor, sum_tmul, tmul_sum, Fintype.sum_prod_type_right]
lemma S_tensor (t : unitary F) (x : Ω) (y : Ω') : (H.tensor H').S t (x ⊗ₜ y) = H.S t x ⊗ₜ H'.S t y := by
  rw [S, MonoidHom.comp_apply, show scal (E × W) t = Uni.prod (scal E t, scal W t) from Uni.ext fun _ => rfl, weil_prod]; rfl
lemma fst_proj (L : Submodule F E) : (H.tensor H').fst.proj L = (H.proj L).rTensor Ω' :=
  TensorProduct.ext' fun x y => by simp [proj, fst, tensor, sum_tmul]
lemma snd_proj (L : Submodule F W) : (H.tensor H').snd.proj L = (H'.proj L).lTensor Ω :=
  TensorProduct.ext' fun x y => by simp [proj, snd, tensor, tmul_sum]
lemma snd_S (t : unitary F) : (H.tensor H').snd.S t = (H'.S t).lTensor Ω :=
  TensorProduct.ext' fun x y => by simp [S, weil, snd, tensor, tmul_sum]
lemma weil_block (T : Tens F W V E) (u : Uni F W) (g : Uni F V × unitary F) (x : Ω) (y : Ω') :
    (H.tensor H').weil (T.addLine.map (u, block g)) (x ⊗ₜ y) = H.weil (T.map (u, g.1)) x ⊗ₜ H'.weil u (H'.S g.2 y) := by
  rw [show T.addLine.map (u, block g) = Uni.prod (T.map (u, g.1), u * scal W g.2) from
    T.addLine.uni_ext fun w v => by rw [Tens.map_t]; simp [T.addLine_t, smul_smul, mul_comm], weil_prod, map_mul]; rfl
lemma weil_refl (T : Tens F W V E) (t : unitary F) : (H.tensor H').weil (T.addLine.map (1, refl V t)) = (H'.S t).lTensor Ω :=
  TensorProduct.ext' fun x y => (H.weil_block H' T 1 (1, t) x y).trans (by simp [Prod.mk_one_one])

lemma S_proj (L : Submodule F E) (t : unitary F) (φ : Ω) : H.S t (H.proj L φ) = H.proj L (H.S t φ) := by
  simp only [proj_apply, map_sum, S_ρ]; exact Fintype.sum_equiv (Equiv.smulRight (unit_ne_zero t)) _ _ fun _ => rfl
lemma proj_S {L : Submodule F E} (hL : L ≤ perp L) (hL' : perp L ≤ L) (t : unitary F) (φ : Ω) : H.proj L (H.S t φ) = H.proj L φ := by
  have hf := H.fixed_proj hL φ
  rw [← (H.fixed_proj hL (H.S t φ)).proj_eq, ← H.S_proj L t φ]
  generalize H.proj L φ = φ at hf
  have h : ∀ a ∈ H.traces, H.proj L (a φ) = 0 := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      rw [LinearMap.sum_apply, map_sum]
      by_cases! h : ∀ y ∈ L, ⟪x, y⟫ = 0
      · simp only [hf _ (L.smul_mem _ (hL' h)), ψ.sum_unitary]
      · obtain ⟨y, hy, h⟩ := h
        exact sum_eq_zero fun s _ => H.proj_eq_zero hL hf hy hy (by simp [h, unit_ne_zero])
    | zero => simp
    | add _ _ _ _ h k => simp [h, k]
    | smul _ _ _ h => simp [h]
  simpa [hf.proj_eq, sub_eq_zero, S] using h _ (H.isWeil (scal E t)).1
end Heis
end ArtinSoluble.T.Weil
