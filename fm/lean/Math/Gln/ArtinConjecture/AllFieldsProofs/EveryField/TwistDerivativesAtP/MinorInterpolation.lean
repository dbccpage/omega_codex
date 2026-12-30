import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

theorem vandermonde_zero {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] {n : ℕ} (x : Fin n → A)
    (hx : ∀ i j, i ≠ j → IsUnit (x i - x j)) (w : Fin n → V) (hw : ∀ r, ∑ j : Fin n, x r ^ (j : ℕ) • w j = 0) : w = 0 := by
  classical
  have hdet : IsUnit (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => ?_
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun j hj => ?_
    exact hx j i (by simp at hj; exact ne_of_gt hj)
  funext i
  have key : ∑ r, (Matrix.vandermonde x).adjugate i r • ∑ j : Fin n, x r ^ (j : ℕ) • w j =
      (Matrix.vandermonde x).det • w i := by
    calc _ = ∑ j, ((Matrix.vandermonde x).adjugate * Matrix.vandermonde x) i j • w j := by
          simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Matrix.vandermonde_apply, Finset.sum_smul]
          exact Finset.sum_comm
      _ = _ := by
          rw [Matrix.adjugate_mul]
          simp [Matrix.smul_apply, Matrix.one_apply, ite_smul]
  simp only [hw, smul_zero, Finset.sum_const_zero] at key
  exact (hdet.smul_left_cancel).1 (key.symm.trans (smul_zero _).symm)

theorem unit_of_r {E : Scal O} {R : ArtinLocalAlgebra E.κ} {x : R} (h : R.r x ≠ 0) : IsUnit x := by
  have hk : RingHom.ker R.r.toRingHom = maximalIdeal R :=
    IsLocalRing.ker_eq_maximalIdeal R.r.toRingHom fun c => ⟨algebraMap E.κ R c, R.r.commutes c⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← hk, RingHom.mem_ker]
  exact h

theorem r_eval_deriv {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) (Q : Polynomial B) (s : E.Λ) :
    R.r ((Q.map y.f.toRingHom).derivative.eval (algebraMap E.Λ R s)) =
      algebraMap E.Λ E.κ ((Q.map y.pt.toRingHom).derivative.eval s) := by
  rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
  have h1 := Polynomial.hom_eval₂ (Polynomial.derivative Q) y.f.toRingHom R.r.toRingHom (algebraMap E.Λ R s)
  have h2 := Polynomial.hom_eval₂ (Polynomial.derivative Q) y.pt.toRingHom (algebraMap E.Λ E.κ) s
  have e : R.r.toRingHom.comp y.f.toRingHom = (algebraMap E.Λ E.κ).comp y.pt.toRingHom :=
    RingHom.ext fun b => y.res b
  have e' : R.r.toRingHom (algebraMap E.Λ R s) = algebraMap E.Λ E.κ s := r_algebraMap s
  rw [e, e'] at h1
  exact h1.trans h2.symm

theorem minor_interp {E' : Scal O} {R' : ArtinLocalAlgebra E'.κ} (y' : Tay E' B R') [IsLocalHom y'.pt] {Q : Polynomial B}
    (d : Q.IsDistinguishedAt (maximalIdeal B)) (sp : (Q.map y'.pt.toRingHom).Splits) (a : E'.Λ → R')
    (ha : ∀ α', (Q.map y'.pt.toRingHom).IsRoot (α' - 1) → (Q.map y'.f.toRingHom).IsRoot (a α' - 1) ∧
      R'.r (a α') = algebraMap _ _ α' ∧ R'.r ((Q.map y'.f.toRingHom).derivative.eval (algebraMap _ R' α' - 1)) ≠ 0)
    {V : Type} [AddCommGroup V] [Module R' V] (v : ℕ → V)
    (hv : ∀ α', (Q.map y'.pt.toRingHom).IsRoot (α' - 1) → ∑ i ∈ Finset.range Q.natDegree, (a α' - 1) ^ i • v i = 0) :
    ∀ i < Q.natDegree, v i = 0 := by
  classical
  intro i hi
  have hmon : (Q.map y'.pt.toRingHom).Monic := d.monic.map _
  have hdeg : (Q.map y'.pt.toRingHom).natDegree = Q.natDegree := d.monic.natDegree_map _
  have hcard : (Q.map y'.pt.toRingHom).roots.card = Q.natDegree := by
    rw [← hdeg]; exact sp.natDegree_eq_card_roots.symm
  have hP0 : Q.map y'.pt.toRingHom ≠ 0 := hmon.ne_zero
  have hsub : ∀ t : E'.Λ, t + 1 - 1 = t := fun t => add_sub_cancel_right t 1
  have hder : ∀ t, (Q.map y'.pt.toRingHom).IsRoot t → ¬ (Polynomial.derivative (Q.map y'.pt.toRingHom)).IsRoot t := by
    intro t ht hd
    have h3 := (ha (t + 1) (by rwa [hsub])).2.2
    apply h3
    have e : algebraMap E'.Λ R' (t + 1) - 1 = algebraMap E'.Λ R' t := by rw [map_add, map_one, add_sub_cancel_right]
    rw [e, r_eval_deriv y' Q t, Polynomial.IsRoot.def.1 hd, map_zero]
  have hnd : (Q.map y'.pt.toRingHom).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra hc0
    have hc := not_le.1 hc0
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).1 hc
    exact hder t this.1 this.2
  have hT : (Q.map y'.pt.toRingHom).roots.toFinset.card = Q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  let e : Fin Q.natDegree ≃ (Q.map y'.pt.toRingHom).roots.toFinset :=
    ((Q.map y'.pt.toRingHom).roots.toFinset.equivFin.trans (finCongr hT)).symm
  let t : Fin Q.natDegree → E'.Λ := fun r => (e r : E'.Λ)
  have htroot : ∀ r, (Q.map y'.pt.toRingHom).IsRoot (t r + 1 - 1) := fun r => by
    rw [hsub]; exact (Polynomial.mem_roots hP0).1 (Multiset.mem_toFinset.1 (e r).2)
  have htinj : Function.Injective t := fun r s h => e.injective (Subtype.ext h)
  let x : Fin Q.natDegree → R' := fun r => a (t r + 1) - 1
  have hx : ∀ r s, r ≠ s → IsUnit (x r - x s) := by
    intro r s hrs
    have hr := (ha _ (htroot r)).2.1
    have hs := (ha _ (htroot s)).2.1
    refine unit_of_r fun h0 => hrs (htinj ?_)
    have h1 : R'.r (x r - x s) = algebraMap E'.Λ E'.κ (t r - t s) := by
      simp only [x, map_sub, hr, hs, map_add, map_one]
      ring
    rw [h1] at h0
    have := FaithfulSMul.algebraMap_injective E'.Λ E'.κ (h0.trans (map_zero _).symm)
    exact sub_eq_zero.1 this
  have hw := vandermonde_zero x hx (fun r => v r) (fun r => by
    have := hv _ (htroot r)
    rw [← Fin.sum_univ_eq_sum_range (fun i => (a (t r + 1) - 1) ^ i • v i)] at this
    exact this)
  exact congrFun hw ⟨i, hi⟩


end ArtinAllFieldsProofs.KuranishiAtP
