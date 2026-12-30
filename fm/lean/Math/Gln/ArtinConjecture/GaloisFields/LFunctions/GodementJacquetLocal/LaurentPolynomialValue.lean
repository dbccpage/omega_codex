import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
set_option autoImplicit false
open MeasureTheory Matrix Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LaurentPolynomialValue
variable {x : LF} {n : ℕ}

theorem q_gt' (x : LF) : (1 : ℝ) < x.q := ArtinGaloisProofs.l4.q_gt x

theorem q_ne (x : LF) : (x.q : ℂ) ≠ 0 := by
  have := q_gt' x
  simp only [ne_eq, Nat.cast_eq_zero]
  intro h; rw [h] at this; norm_num at this

def ev (x : LF) (e : ℤ →₀ ℂ) (s : ℂ) : ℂ := e.sum fun k r => r * (x.q : ℂ) ^ (-(k * s))

def evL (x : LF) (s : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun k : ℤ => (x.q : ℂ) ^ (-((k : ℂ) * s))

theorem evL_eq_ev (e : ℤ →₀ ℂ) (s : ℂ) : evL x s e = ev x e s := rfl

theorem ev_single (k : ℤ) (r s : ℂ) : ev x (Finsupp.single k r) s = r * (x.q : ℂ) ^ (-((k : ℂ) * s)) :=
  Finsupp.sum_single_index (by simp)

theorem base (k : ℤ) (s : ℂ) : (x.q : ℂ) ^ (-((k : ℂ) * s)) = ((x.q : ℂ) ^ s) ^ (-k) := by
  rw [cpow_neg, cpow_int_mul, _root_.zpow_neg]

theorem ev_uniq {e e' : ℤ →₀ ℂ} (h : Far (ev x e) (ev x e')) : e = e' := by
  obtain ⟨c, hc⟩ := h
  let f : ℤ → (Multiplicative ℕ →* ℂ) := fun k => powersHom ℂ ((x.q : ℂ) ^ (-(k : ℂ)))
  have fi : Function.Injective f := fun k l hkl => by
    have := congrArg (fun g : Multiplicative ℕ →* ℂ => ‖g (Multiplicative.ofAdd 1)‖) hkl
    simp only [f, powersHom_apply, toAdd_ofAdd, pow_one] at this
    rw [norm_natCast_cpow_of_pos (by exact_mod_cast (lt_trans zero_lt_one (q_gt' x))),
      norm_natCast_cpow_of_pos (by exact_mod_cast (lt_trans zero_lt_one (q_gt' x)))] at this
    have h1 : (x.q : ℝ) ^ (-k : ℤ) = (x.q : ℝ) ^ (-l : ℤ) := by
      simpa [Real.rpow_neg, Real.rpow_intCast] using this
    have h2 := zpow_right_injective₀ (lt_trans zero_lt_one (q_gt' x)) (ne_of_gt (q_gt' x)) h1
    exact neg_inj.1 h2
  have li : LinearIndependent ℂ (fun k => ((f k : Multiplicative ℕ →* ℂ) : Multiplicative ℕ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp f fi
  let t : ℂ := ((|c| + 1 : ℝ) : ℂ)
  let w : ℤ → ℂ := fun k => (x.q : ℂ) ^ (-((k : ℂ) * t))
  have key : ∀ (g : ℤ →₀ ℂ) (m : ℕ), (g.sum fun k r => (r * w k) * f k (Multiplicative.ofAdd m)) = ev x g (t + m) := by
    intro g m
    refine Finsupp.sum_congr fun k _ => ?_
    simp only [f, w, powersHom_apply, toAdd_ofAdd]
    rw [mul_assoc, ← cpow_nat_mul, ← cpow_add _ _ (q_ne x)]
    congr 2; ring
  let d : ℤ →₀ ℂ := e - e'
  have hd : ∀ m : ℕ, ev x d (t + m) = 0 := fun m => by
    rw [← evL_eq_ev, map_sub, evL_eq_ev, evL_eq_ev, hc _ ?_, sub_self]
    simp only [t, add_re, ofReal_re, natCast_re]
    linarith [le_abs_self c, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have z : ∀ k ∈ d.support, d k * w k = 0 := by
    refine linearIndependent_iff'.1 li d.support (fun k => d k * w k) (funext fun y => ?_)
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [Finset.sum_apply, Pi.zero_apply, ← hd m, ← key]
    exact Finset.sum_congr rfl fun k _ => by simp [Finsupp.sum]
  refine sub_eq_zero.1 (Finsupp.ext fun k => ?_)
  by_contra hk
  exact mul_ne_zero hk (by simp [w, cpow_eq_zero_iff, q_ne x]) (z k (Finsupp.mem_support_iff.2 hk))

theorem ev_ext {e e' : ℤ →₀ ℂ} (h : ∀ s, ev x e s = ev x e' s) : e = e' := ev_uniq ⟨0, fun s _ => h s⟩

theorem of_quot {P Ψ e : ℂ → ℂ} (h : Quot x P Ψ e) :
    ∃ E : ℤ →₀ ℂ, (∀ s, ev x E s = e s) ∧ Far (fun s => Ψ s * P s) (ev x E) := by
  obtain ⟨⟨p, N, hp⟩, c, hc⟩ := h
  let E : ℤ →₀ ℂ := ∑ i ∈ p.support, Finsupp.single ((N : ℤ) - i) (p.coeff i)
  have hE : ∀ s, ev x E s = e s := fun s => by
    have z0 : (x.q : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, q_ne x]
    refine mul_right_cancel₀ (pow_ne_zero N z0) ?_
    rw [hp, Polynomial.eval_eq_sum, Polynomial.sum, ← evL_eq_ev, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evL_eq_ev, ev_single, base, mul_assoc, ← zpow_natCast _ N, ← zpow_add₀ z0, ← zpow_natCast _ i]
    congr 2; ring
  exact ⟨E, hE, c, fun s hs => by rw [hE, hc s hs]⟩

structure Hyp (L : LL) (x : LF) (n : ℕ) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n)) (Φ : x.W) : Prop where
  llc : LocalCorrespondence.LLC
  gj : GodementJacquetGeneric
  pos : 0 < n
  gen : σ.Generic
  haar : μ.IsHaarMeasure
  ne : B ≠ 0
  inv : ∀ g a b, B (σ.π g a) (τ.π g b) = B a b
  dg : LF.deg Φ = -1

variable {L : LL} {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {μ : Measure (x.G n)} {Φ : x.W}

theorem Hyp.dual (H : Hyp L x n σ τ B μ Φ) : (L.r x n σ).IsDual (L.r x n τ) :=
  L.h.2.2.dual x n σ τ ⟨B, H.ne, H.inv⟩

theorem Hyp.ms (H : Hyp L x n σ τ B μ Φ) : Nonempty (Ms x) := (H.llc.2.1.1 x).1

theorem Hyp.flip_eq (H : Hyp L x n σ τ B μ Φ) (a : σ.V) (b : τ.V) :
    (fun g => B.flip (τ.π g b) a) = fun g => B (σ.π g⁻¹ a) b := funext fun g => by
  rw [LinearMap.flip_apply, ← H.inv g⁻¹ a (τ.π g b), ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem Hyp.fe (H : Hyp L x n σ τ B μ Φ) (D : Ms x) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) (a : σ.V) (b : τ.V) :
    ∃ E E', IsZetaMatrixCoefficient L μ Φ B φ a b E ∧ IsZetaMatrixCoefficient L μ Φ B.flip (godementJacquetFourier D φ) b a E' ∧
      ∀ s, ev x E' (1 - s) = (L.r x n σ).eps L.ε Φ D.ψ s * ev x E s := by
  obtain ⟨e, e', q, q', h⟩ :=
    (H.gj L x n σ τ B μ Φ H.pos H.gen H.haar H.ne H.inv H.dg D _ H.dual).2.2 _ ⟨a, b, φ, hφ, rfl⟩
  obtain ⟨E, hE, hq⟩ := of_quot q
  obtain ⟨E', hE', hq'⟩ := of_quot q'
  refine ⟨E, E', hq, ?_, fun s => by rw [hE, hE', h]⟩
  unfold IsZetaMatrixCoefficient
  rw [H.flip_eq]
  exact hq'

theorem isI_unique₂ {φ : Fn x n} {a : σ.V} {b : τ.V} {e e' : ℤ →₀ ℂ} (h : IsZetaMatrixCoefficient L μ Φ B φ a b e) (h' : IsZetaMatrixCoefficient L μ Φ B φ a b e') :
    e = e' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ev_uniq ⟨max c c', fun s hs => (hc s ((le_max_left _ _).trans_lt hs)).symm.trans (hc' s ((le_max_right _ _).trans_lt hs))⟩

theorem Hyp.exI (H : Hyp L x n σ τ B μ Φ) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) (a : σ.V) (b : τ.V) :
    ∃! e, IsZetaMatrixCoefficient L μ Φ B φ a b e := by
  obtain ⟨D⟩ := H.ms
  obtain ⟨E, -, h, -⟩ := H.fe D hφ a b
  exact ⟨E, h, fun e he => isI_unique₂ he h⟩

theorem iOp : IOp := by
  intro llc gj sph L x n σ τ B μ Φ pos gen haar ne inv dg
  have H : Hyp L x n σ τ B μ Φ := ⟨llc, gj, pos, gen, haar, ne, inv, dg⟩
  refine ⟨fun φ a b hφ => H.exI hφ a b, fun hK a b ha hb => ?_, fun D φ a b e e' hφ he he' s => ?_⟩
  · obtain ⟨c, hc⟩ := sph L x n σ τ B μ Φ a b haar hK inv dg ha hb
    refine ⟨c, fun s hs => ?_⟩
    rw [Finsupp.sum_single_index (by simp)]
    rw [Int.cast_zero, zero_mul, neg_zero, cpow_zero, mul_one]
    convert hc s hs using 2
    unfold godementJacquetZeta₂
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    beta_reduce
    by_cases hl : ∀ i j, ‖g.val i j‖ ≤ 1
    · rw [if_pos hl]
    · rw [if_neg hl]
  · obtain ⟨E, E', h, h', hh⟩ := H.fe D hφ a b
    rw [isI_unique₂ he h, isI_unique₂ he' h']
    exact hh s

end ArtinGaloisProofs.LaurentPolynomialValue
