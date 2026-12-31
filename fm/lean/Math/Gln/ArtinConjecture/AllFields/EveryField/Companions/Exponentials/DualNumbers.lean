import Gln.ArtinConjecture.AllFields.EveryField.Companions.Exponentials.PolarParts
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.Bockstein
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂.RigidExponentials
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen Filter Topology LocalAtP
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν α Γ : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [Fintype ν] [DecidableEq ν] [Fintype α]
open Kinds Kinds.MaxNormDualNumber
variable [HasQuad K] (F : Frame K) (hp : p ≠ 2) {T : Finset (Emb p K)} {k : Emb p K → ℕ}

theorem dualNumber_eq_re_add_im (x : MaxNormDualNumber C) : x = algebraMap C _ (re x) + algebraMap C _ (im x) * ε C := by simpa [Algebra.smul_def] using MaxNormDualNumber.eq x

theorem exists_rel_re [DecidableEq α] (N : Matrix Γ α (MaxNormDualNumber C)) (h : ∀ g : α → Γ, re (N.submatrix g id).det = 0) : ∃ v ≠ 0, N.map re *ᵥ v = 0 :=
  exists_rel_field _ fun g => (re.map_det (N.submatrix g id)).symm.trans (h g)

theorem exists_lift [DecidableEq α] (N : Matrix Γ α (MaxNormDualNumber C)) (h : ∀ g : α → Γ, (N.submatrix g id).det = 0) (o) (line : ∀ v, N.map re *ᵥ v = 0 → v o = 0 → v = 0) :
    ∃ b, N *ᵥ b = 0 ∧ re (b o) ≠ 0 := by
  obtain ⟨v, ne, hv⟩ := exists_rel_re N fun g => by rw [h, map_zero]
  have vo := mt (line v hv) ne
  have up (v : α → C) (g) : re ((N *ᵥ (algebraMap C _ ∘ v)) g) = (N.map re *ᵥ v) g := by simp [Matrix.mulVec, dotProduct]
  have eps (x : MaxNormDualNumber C) : ε C * x = re x • ε C := by rw [Algebra.smul_def]; linear_combination ε C * dualNumber_eq_re_add_im x + algebraMap C (MaxNormDualNumber C) (im x) * ε_sq (C := C)
  obtain ⟨y, hy⟩ : ∃ y : Γ → MaxNormDualNumber C, N *ᵥ (algebraMap C _ ∘ v) = ε C • y :=
    ⟨fun g => algebraMap C _ (im ((N *ᵥ (algebraMap C _ ∘ v)) g)), funext fun g => (dualNumber_eq_re_add_im _).trans (by simp [up, hv, mul_comm])⟩
  obtain ⟨u, ne, hu⟩ := exists_rel_re (N.updateCol o y) fun g => by
    have := Matrix.det_updateCol_sum (N.submatrix g id) o (algebraMap C _ ∘ v)
    rw [show (fun a => ∑ i, (algebraMap C (MaxNormDualNumber C) ∘ v) i • N.submatrix g id a i) = ε C • (y ∘ g) from
      funext fun a => (dotProduct_comm ..).trans (congrFun hy (g a)), Matrix.det_updateCol_smul, h, eps] at this
    show re ((N.submatrix g id).updateCol o (y ∘ g)).det = 0
    simpa using congrArg im this
  have e (g) : u o * re (y g) + (N.map re *ᵥ Function.update u o 0) g = 0 := by
    refine .trans ?_ (congrFun hu g)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_eq_add_sum_compl o, ← add_assoc]
    exact congrArg₂ _ (by simp [mul_comm]) (Finset.sum_congr rfl (by simp +contextual))
  have uo : u o ≠ 0 := fun z => ne (line u (funext fun g => by simpa [z, (Function.update_eq_self_iff (f := u) (a := o)).2 z.symm] using e g) z)
  refine ⟨u o • (algebraMap C _ ∘ v) + ε C • (algebraMap C _ ∘ Function.update u o 0), funext fun g => ?_, by simp [uo, vo]⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eps, up, smul_smul, ← add_smul, e, zero_smul, Pi.zero_apply]

structure Fam (f : K.fixingSubgroup → R) (δ : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) (z : T → K.fixingSubgroup → Unit → R) : Prop where
  link : Link (one f) (ofChar δ)
  wt : ∀ σ : T, 0 < k σ ∧ wt δ σ.1 = k σ
  cl : ∀ σ, z σ ∈ cocycles (one f) ∧ ofGal _ (z σ) = F.exp δ σ

def mat (f : Γ → R) (z : T → Γ → Unit → R) : Matrix Γ (Option T) R := .of fun g b => b.elim (f g - 1) (z · g ())

theorem mat_map (f : Γ → R) (z : T → Γ → Unit → R) (φ : R →+* S) : (mat f z).map φ = mat (φ ∘ f) fun σ g i => φ (z σ g i) := by
  ext g (_ | σ) <;> simp [mat]

namespace Fam
variable {F}
include hp

theorem map {f δ} {z : T → _ → _ → R} (h : Fam F f δ k z) {φ : R →+* S} {η} (s : Spec φ δ η) (l : IsLin p φ) : Fam F (φ ∘ f) η k fun σ g i => φ (z σ g i) :=
  have L : Link (one (φ ∘ f)) (ofChar η) := h.link.base s.over
  ⟨L, fun σ => ⟨(h.wt σ).1, by rw [s.wt_eq l, (h.wt σ).2, map_natCast]⟩, fun σ =>
    (h.link.map L s.over (h.cl σ).1).imp_right fun e => e.trans ((congrArg _ (h.cl σ).2).trans (F.map_exp hp s l ⟨_, h.wt σ⟩))⟩

theorem inv {f δ} {z : T → _ → _ → R} (h : Fam F f δ k z) {b} (e : mat f z *ᵥ b = 0) :
    ∃ x, (∀ s, dd (δ / xz R (k ·)) s x = 0) ∧ ∀ σ : T, Associated (b (some σ)) (val F σ x) := by
  have rel := h.link.rel (fun σ => (h.cl σ).1) (a := fun σ => b (some σ)) (v := fun _ => -b none) fun g => funext fun _ => by
    have := (dotProduct_comm ..).trans (congrFun e g)
    simp only [dotProduct, Fintype.sum_option, mat, Matrix.of_apply, Option.elim, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, one_vec]; linear_combination this
  choose u c mem ex hu dvd unit using fun σ : T => pole F hp (k := k) (d := 0) (h.wt σ).2 rfl
  simp only [(h.cl _).2, ex, pow_zero, one_mul] at rel hu
  obtain ⟨y, hy⟩ := (rel_cls mem).1 rel
  refine ⟨∑ σ, b (some σ) • u σ - lk R F k * y (), fun s => ?_, fun σ => ?_⟩
  · rw [map_sub, (eigen_ellMonomial R F k hp).characterCoboundary_eigen_mul, div_mul_cancel, ← cob_char y s (), hy]; simp [hu, Finset.mul_sum]
  have z {x} (d : F.ell R σ ^ k σ ∣ x) : val F σ x = 0 := by obtain ⟨q, rfl⟩ := d; simp [val_ell F hp, (h.wt σ).1.ne']
  rw [map_sub, map_mul, z (x := lk R F k) (Finset.dvd_prod_of_mem (fun σ => F.ell R σ ^ k σ) (Finset.mem_univ _)), zero_mul, sub_zero, map_sum,
    Fintype.sum_eq_single σ fun τ ne => by rw [map_smul, z (dvd τ σ (Subtype.val_injective.ne ne.symm)), smul_zero], map_smul]
  exact associated_mul_unit_right _ _ (unit σ)

theorem centre {f δ} {z : T → _ → _ → C} (h : Fam F f δ k z) {b} (e : mat f z *ᵥ b = 0) (ne : b ≠ 0) (o : T) :
    b (some o) ≠ 0 ∧ ∃ j : Emb p K → ℕ, δ = xz C fun σ => k σ + -j σ := by
  have := char0 p C
  obtain ⟨x, hx, v⟩ := h.inv hp e
  have nx : x ≠ 0 := by
    rintro rfl
    simp only [map_zero, associated_zero_iff_eq_zero] at v
    have n : b none ≠ 0 := fun z => ne (funext (Option.rec z v))
    have (g : _) : f g = 1 := by simpa [Matrix.mulVec, dotProduct, v, n, mat, sub_eq_zero] using congrFun e g
    obtain rfl : δ = 1 := DFunLike.ext δ 1 (recip_surjective.forall.2 fun s => by exact Units.ext ((congrFun₂ (h.link.2 s) () ()).symm.trans (this _)))
    exact (h.wt o).1.ne' (Nat.cast_eq_zero.1 ((h.wt o).2.symm.trans (wt_one _)))
  obtain ⟨j, hj⟩ := exists_mono hp hx nx
  have w (σ) : L.wt ⇑(δ / xz C (k ·)) σ + j σ = 0 := by rw [hj, wt_inv, wt_xz]; simp
  obtain ⟨a, rfl⟩ := h0_eq F hp w hx
  refine ⟨(v o).ne_zero_iff.2 ?_, j, by rw [xz_add, xz_neg, ← hj, mul_div_cancel]⟩
  rw [map_smul]
  refine smul_ne_zero (left_ne_zero_of_smul nx) ?_
  replace w := w o
  rw [wt_div, wt_xz, (h.wt o).2] at w
  rw [lk, val_prod F hp, map_ne_zero, Ne, per_prod F hp]; simpa using w

theorem dual {f δ} {z : T → _ → _ → MaxNormDualNumber C} (h : Fam F f δ k z) (o : T) (det : ∀ g : Option T → _, ((mat f z).submatrix g id).det = 0) (u) : im (δ u).1 = 0 := by
  have l : IsLin p (re (C := C)).toRingHom := fun a => by rw [← MaxNormDualNumber.tower]; exact re.commutes _
  obtain ⟨γ, sp⟩ : ∃ γ, Spec re.toRingHom δ γ := ⟨_, (l.isHom continuous_re).spec δ⟩
  obtain ⟨b, hb, ne⟩ := exists_lift _ det (some o) fun v e z => by_contra fun n =>
    ((h.map hp sp l).centre hp (by rw [← mat_map]; exact e) n o).1 z
  obtain ⟨x, hx, v⟩ := h.inv hp hb
  obtain ⟨x, y, rfl⟩ := pair_bij.1 x
  have nx : x ≠ 0 := by
    rintro rfl
    refine ne (((v o).map re).eq_zero_iff.2 ?_)
    simp [pair]
  obtain ⟨a, ha⟩ : ∃ a : Kˣ → C, ∀ u, im (δ u).1 = γ u * a u := ⟨fun u => im (δ u).1 / γ u, fun u => (mul_div_cancel₀ _ (γ u).ne_zero).symm⟩
  have e (u) : ((δ / xz (MaxNormDualNumber C) (k ·)) u : MaxNormDualNumber C) = algebraMap C _ ((γ / xz C (k ·)) u) * (1 + algebraMap C _ (a u) * ε C) := by
    simp only [div_eq_mul_inv, ← xz_neg]
    rw [BlockBundleRank.mul_val, BlockBundleRank.mul_val, xz_apply, xz_apply, dualNumber_eq_re_add_im (δ u).1, ha, show re (δ u).1 = _ from sp.eq u, map_mul, map_mul, MaxNormDualNumber.tower]; ring
  generalize δ / xz (MaxNormDualNumber C) (k ·) = δ', γ / xz C (k ·) = γ' at e hx
  obtain ⟨c, _, n, z⟩ := exists_smul_eq_smul_of_dd (γ := γ') (z' := 0) (x := -y) (a := a) (a' := 0) hp nx fun w => by
    have : dd δ' w (pair x y) = pair (dd γ' w x) (a (recip w) • (dd γ' w x + x) + dd γ' w y) := by
      simp only [pair, characterCoboundary_apply, e, map_add, map_sub, Per.map_smul, Per.map_act, smul_add w.1, smul_comm w.1 (ε C)]
      generalize w.1 • Per.map (isHom_algebraMap_maxNormDualNumber p C) x = x', w.1 • Per.map (isHom_algebraMap_maxNormDualNumber p C) y = y'
      linear_combination (norm := module) (algebraMap C (MaxNormDualNumber C) (γ' (recip w)) * algebraMap C (MaxNormDualNumber C) (a (recip w)) * ε_sq (C := C)) • y'
    obtain ⟨r, s⟩ := pair_bij.2 (this.symm.trans ((hx w).trans (show _ = pair 0 0 by simp [pair])))
    simpa [r, eq_neg_iff_add_eq_zero] using s
  simpa [ha, n] using congrFun z u

end Fam

end ArtinAllFields.EF.Companions₂.RigidExponentials
