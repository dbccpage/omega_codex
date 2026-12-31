import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Embeddings
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.Norm
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.ModelComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.AlgebraicCoefficients
open Topology NumberField Filter _root_.ArtinAllFields.Cx
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL)
open AdelicSymplecticBasics (Fv)
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : ℚ_[p] →+* ℂ}

variable (K ι) in
structure Ext where
  pl : (K →+* ℂ) → Pl K
  loc : ∀ τ, Fv K (pl τ) →+* ℂ
  mem : ∀ τ, pl τ ∈ wild p K
  alg : ∀ τ a, loc τ (algebraMap K _ a) = τ a
  nm : ∀ x, ι (EpsilonCharacter.nm p x) = ∏ τ, loc τ (ev (pl τ) x)

theorem ext_of (ι : PadicAlgCl p ≃+* ℂ)
    (h : ∀ τ : K →+* PadicAlgCl p, ∃ e : Σ w : Pl K, Fv K w →+* PadicAlgCl p, (p : 𝓞 K) ∈ e.1.asIdeal ∧ Continuous e.2 ∧ e.2.comp (algebraMap K _) = τ) :
    Nonempty (Ext K (ι.toRingHom.comp (algebraMap ℚ_[p] _))) := by
  choose e m c h using fun τ : K →+* ℂ => h (ι.symm.toRingHom.comp τ)
  have alg (τ a) : ι ((e τ).2 (algebraMap K _ a)) = τ a := (congrArg ι (RingHom.congr_fun (h τ) a)).trans (ι.apply_symm_apply _)
  have key (x : Af K) : algebraMap ℚ_[p] (PadicAlgCl p) (EpsilonCharacter.nm p x) = ∏ τ, (e τ).2 (ev (e τ).1 x) := by
    refine ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on x (isClosed_eq ((continuous_algebraMap _ _).comp EpsilonCharacter.continuous_adelicPadicNorm)
      (continuous_finset_prod _ fun τ _ => (c τ).comp (ArtinSoluble.Z.K.Ad.continuous_ev _))) fun a => ι.injective ?_
    rw [EpsilonCharacter.adelicPadicNorm_algebraMap, map_ratCast, map_ratCast, ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings, map_prod]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun τ => alg τ a).symm
  exact ⟨fun τ => (e τ).1, fun τ => ι.toRingHom.comp (e τ).2, m, alg, fun x => (congrArg ι (key x)).trans (map_prod ι _ _)⟩

theorem nonempty_ext {K : DworkFamily.St.Fld} [NumberField K] (ι : PadicAlgCl p ≃+* ℂ) : Nonempty (Ext K (ι.toRingHom.comp (algebraMap ℚ_[p] _))) :=
  ext_of ι GaloisLifts.Classicality₂.ClassicalControl.exists_ext

theorem cont_loc (v : Pl K) : Continuous (localToAdelicGL (ι := Fin N) v) := Continuous.units_map _ (continuous_matrix fun i j =>
  (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) fun u => by rw [Matrix.one_apply]; split_ifs <;> simp).comp
    (continuous_id.matrix_elem i j))

open Matrix in
theorem exists_seq {L : Type} [Field L] [TopologicalSpace L] [IsTopologicalDivisionRing L] [T2Space L] {M : ℕ → Matrix (Fin N) (Fin N) L}
    (h : Tendsto M atTop (𝓝 1)) : ∃ x : ℕ → GL (Fin N) L, Tendsto x atTop (𝓝 1) ∧ ∀ᶠ k in atTop, M k = (x k).val := by
  obtain ⟨x, e⟩ := Eventually.choice (r := fun k (g : GL (Fin N) L) => M k = g.val) <|
    (((continuous_id.matrix_det.tendsto 1).comp h).eventually_ne (b₂ := 0) (by simp)).mono fun k ne => ⟨.mkOfDetNeZero _ ne, rfl⟩
  refine ⟨x, (Units.isEmbedding_val_mk' (f := Inv.inv) (fun A u => (continuousAt_matrix_inv A ?_).continuousWithinAt)
    fun u => (coe_units_inv u).symm).tendsto_nhds_iff.2 (h.congr' e), e⟩
  rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 u).ne_zero

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_glue (S : Finset (Pl K)) (x : ∀ v : Pl K, ℕ → GL (Fin N) (Fv K v)) (h : ∀ v ∈ S, Tendsto (x v) atTop (𝓝 1)) :
    ∃ s : ℕ → GA K N, Tendsto s atTop (𝓝 1) ∧ ∀ k v, localComponentGL v (s k) = if v ∈ S then x v k else 1 := by
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => 1, tendsto_const_nhds, by simp⟩
  | insert w S n ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨s, lim, e⟩ := ih h.2
    refine ⟨fun k => localToAdelicGL w (x w k) * s k, by simpa using (((cont_loc w).tendsto 1).comp h.1).mul lim, fun k v => ?_⟩
    rcases eq_or_ne v w with rfl | c
    · simp [Top.PrincipalSeries₂.cmp_loc_self, e, n]
    · simp [Top.PrincipalSeries₂.cmp_loc_ne c, e, c]

namespace Ext
variable (E : Ext K ι) (τ : K →+* ℂ)

def hom : Af K →+* ℂ := (E.loc τ).comp (ev (E.pl τ))
def gl : GA K N →* GL (Fin N) ℂ := Matrix.GeneralLinearGroup.map (E.hom τ)

theorem hom_apply (x) : E.hom τ x = E.loc τ (ev (E.pl τ) x) := rfl
theorem hom_alg (a) : E.hom τ (algebraMap K _ a) = τ a := E.alg τ a
theorem gl_val (g : GA K N) (i j) : (E.gl τ g).val i j = E.hom τ (g.val i j) := rfl
theorem gl_cmp (g : GA K N) (i j) : (E.gl τ g).val i j = E.loc τ ((localComponentGL (E.pl τ) g).val i j) := rfl

theorem exists_line (M : Matrix (Fin N) (Fin N) K) :
    ∃ s : ℕ → GA K N, Tendsto s atTop (𝓝 1) ∧ ∀ᶠ k in atTop, ∀ τ, (E.gl τ (s k)).val = 1 + ((p ^ k : ℕ) : ℂ) • M.map τ := by
  have pw (v) (w : v ∈ wild p K) : Tendsto (fun k : ℕ => (p : Fv K v) ^ k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    simpa using (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v) (p : 𝓞 K)).2 w
  choose! x lim e using fun v (w : v ∈ wild p K) => exists_seq (M := fun k => 1 + ((p ^ k : ℕ) : Fv K v) • M.map (algebraMap K (Fv K v)))
    (by simpa using ((pw v w).smul_const (M.map (algebraMap K (Fv K v)))).const_add 1)
  obtain ⟨s, l, h⟩ := exists_glue (Finset.univ.image E.pl) x (Finset.forall_mem_image.2 fun τ _ => lim _ (E.mem τ))
  refine ⟨s, l, eventually_all.2 fun τ => (e _ (E.mem τ)).mono fun k e => Matrix.ext fun i j => ?_⟩
  rw [gl_cmp, h, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ τ)), ← e]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul, map_natCast, E.alg, Matrix.one_apply, apply_ite (E.loc τ), map_one, map_zero]

theorem eps_idele [IsTotallyComplex K] (v : Pl K) (u : (Fv K v)ˣ) :
    (‖u.1‖ : ℂ) / ι (eps p .univ ℤ_[p] (Top.idele v u)).1 = (∏ τ, E.loc τ (ev (E.pl τ) (Top.idele v u).1))⁻¹ := by
  have : (EpsilonCharacter.ideleAbsoluteValue (Top.idele v u) : ℝ) = ‖u.1‖ := by
    rw [EpsilonCharacter.cast_absv_real_eq_finprod_norm, finprod_eq_single _ v fun w ne => by rw [Top.ev_idele_of_ne ne, norm_one], Top.ev_idele_self]
  rw [EpsilonCharacter.eps_eq, Lc.part_univ, ι.map_mul, E.nm, map_ratCast, ← Complex.ofReal_ratCast, this, div_mul_cancel_right₀ (by simp)]

theorem prod_eps [IsTotallyComplex K] {S : Finset (Pl K)} (le : wild p K ⊆ S) (m : Pl K → Fin N → ℤ) (t : ∀ v : Pl K, Fin N → (Fv K v)ˣ) :
    ∏ v ∈ S, ∏ i, ((‖(t v i).1‖ : ℂ) / ι (eps p .univ ℤ_[p] (Top.idele v (t v i))).1) ^ m v i = ∏ τ, ∏ i, E.loc τ (t (E.pl τ) i).1 ^ (-m (E.pl τ) i) := by
  simp only [E.eps_idele, inv_zpow', ← Finset.prod_zpow]
  refine Finset.prod_comm.trans (Eq.trans (Fintype.prod_congr _ _ fun i => Finset.prod_comm.trans (Fintype.prod_congr _ _ fun τ => ?_)) Finset.prod_comm)
  rw [Finset.prod_eq_single_of_mem (E.pl τ) (le (E.mem τ)) fun v _ ne => by rw [Top.ev_idele_of_ne ne.symm, map_one, one_zpow], Top.ev_idele_self]

theorem exists_cont (D : Pl K → ℕ) (P : Pl K → MvPolynomial (Fin N × Fin N) ℚ) : ∃ F : GA K N → ℚ_[p], Continuous F ∧
    ∀ g, ι (F g) = ∏ τ, ((P (E.pl τ)).map (algebraMap ℚ ℂ)).eval (fun z => (E.gl τ g).val z.1 z.2) * (E.gl τ g).val.det⁻¹ ^ D (E.pl τ) := by
  have ex (Q : MvPolynomial (Fin N × Fin N) ℚ) : ∃ a : GA K N → Af K, Continuous a ∧
      ∀ τ g, E.hom τ (a g) = (Q.map (algebraMap ℚ ℂ)).eval fun z => (E.gl τ g).val z.1 z.2 := by
    induction Q using MvPolynomial.induction_on with
    | C q => exact ⟨fun _ => algebraMap K _ q, continuous_const, fun τ g => by rw [hom_alg]; simp⟩
    | add _ _ a b =>
      obtain ⟨⟨a, c, e⟩, b, d, f⟩ := a, b
      exact ⟨fun g => a g + b g, c.add d, fun _ _ => by simp only [map_add, e, f]⟩
    | mul_X _ z a =>
      obtain ⟨a, c, e⟩ := a
      exact ⟨fun g => a g * g.val z.1 z.2, c.mul (Units.continuous_val.matrix_elem _ _), fun _ _ => by simp only [map_mul, e, MvPolynomial.map_X, MvPolynomial.eval_X, gl_val]⟩
  choose a c e using ex
  refine ⟨fun g => EpsilonCharacter.nm p (∑ v ∈ Finset.univ.image E.pl, idem {v} * (a (P v) g * g⁻¹.val.det ^ D v)),
    EpsilonCharacter.continuous_adelicPadicNorm.comp (continuous_finset_sum _ fun v _ => continuous_const.mul ((c _).mul (Units.continuous_coe_inv.matrix_det.pow _))),
    fun g => (E.nm _).trans (Fintype.prod_congr _ _ fun τ => ?_)⟩
  have dt : E.hom τ g⁻¹.val.det = (E.gl τ g).val.det⁻¹ := ((E.hom τ).map_det _).trans (show (E.gl τ g)⁻¹.val.det = _ by simp)
  have id (v) : E.hom τ (idem {v}) = if E.pl τ = v then 1 else 0 := by simp [hom_apply, ArtinSoluble.Z.K.Ad.ev_idem]
  rw [← hom_apply, map_sum]
  simp only [map_mul, map_pow, id, dt, e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  exact if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ τ))

end Ext
end ArtinAllFields.EF.Sh.PatchedCuspForms.AlgebraicCoefficients
