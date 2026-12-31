import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
namespace ArtinAllFields.EF.MC.TriangularWords
open IsLocalRing MvPowerSeries ArtinSoluble.CA
open ArtinSoluble.Iwasawa.Adic (series_ext)
variable {R S ι k : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Field k]

def Van (f : MvPowerSeries ι R) (x : ι → R) : Prop := (∀ i, x i ∈ maximalIdeal R) ∧ ∀ φ : MvPowerSeries ι R →+* R, (∀ r, φ (C r) = r) → (∀ i, φ (X i) = x i) → φ f = 0

theorem mem_max {f : MvPowerSeries ι R} : f ∈ maximalIdeal _ ↔ f.constantCoeff ∈ maximalIdeal R := isUnit_iff_constantCoeff.not

theorem X_mem (i : ι) : (X i : MvPowerSeries ι R) ∈ maximalIdeal _ := mem_max.2 (by simp)

variable [Finite ι]

theorem exists_hom [IsAdicComplete (maximalIdeal S) S] (g : R →+* S) (x : ι → S) (hx : ∀ i, x i ∈ maximalIdeal S) :
    ∃ φ : MvPowerSeries ι R →+* S, (∀ r, φ (C r) = g r) ∧ ∀ i, φ (X i) = x i :=
  let _ := g.toAlgebra; (exists_eval (R := R) _ x hx).elim fun φ h => ⟨φ, φ.commutes, h⟩

variable [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

theorem descend [IsDomain R] (g : R →+* S) {f : MvPowerSeries ι R} (f0 : f ≠ 0) :
    ∃ f' : MvPowerSeries ι S, f' ≠ 0 ∧ ∀ x, Van f x → (∀ i, g (x i) ∈ maximalIdeal S) → Van f' (g ∘ x) := by
  let M := Submodule.span R (Set.range (coeff · f))
  let a (d) : M := ⟨coeff d f, Submodule.subset_span ⟨d, rfl⟩⟩
  have : Nontrivial (R ⧸ RingHom.ker g) := g.kerLift.domain_nontrivial
  have : Nontrivial (M →ₗ[R] R ⧸ RingHom.ker g) := not_subsingleton_iff_nontrivial.1 fun h => by
    obtain ⟨r, hr, reg⟩ := IsSMulRegular.subsingleton_linearMap_iff.1 h
    exact f0 (ext fun d => (mul_eq_zero.1 (congrArg Subtype.val (Module.mem_annihilator.1 hr (a d)))).resolve_left fun h => IsSMulRegular.not_zero (h ▸ reg))
  obtain ⟨l, l0⟩ := exists_ne (0 : M →ₗ[R] R ⧸ RingHom.ker g)
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have lin (c : Fin n → R) : g.kerLift (l (∑ j, c j • m j)) = ∑ j, g (c j) * g.kerLift (l (m j)) := by simp [Algebra.smul_def]
  obtain ⟨F, hF⟩ : ∃ F : Fin n → MvPowerSeries ι R, ∀ d, ∑ j, coeff d (F j) • m j = a d := by
    choose c hc using fun d => (Submodule.mem_span_range_iff_exists_fun R).1 (hm.ge (Submodule.mem_top (x := a d)))
    exact ⟨fun j d => c d j, hc⟩
  refine ⟨∑ j, map g (F j) * C (g.kerLift (l (m j))), fun h => l0 ?_, fun x hx hg => ⟨hg, fun ψ hC hX => ?_⟩⟩
  · refine LinearMap.ext_on_range (v := a) ((Submodule.span_range_subtype_eq_top_iff _ _).2 rfl) fun d => g.kerLift_injective ?_
    rw [← hF, lin]; simpa using congrArg (coeff d) h
  obtain ⟨φ, c, e⟩ := exists_hom (.id R) x hx.1
  have nat : ∀ F, ψ (map g F) = g (φ F) := RingHom.congr_fun (series_ext (maximalIdeal S) (F := ψ.comp (map g)) (F' := g.comp φ)
    (by simpa [hX] using hg) (by simp [← c_eq_algebraMap, hC, c]) (by simp [hX, e]))
  have := hx.2 φ c e
  rw [show f = ∑ j, F j * C (m j).1 from ext fun d => by simpa using congrArg Subtype.val (hF d).symm] at this
  simp only [map_sum, map_mul, nat, hC]
  rw [← lin, show ∑ j, φ (F j) • m j = 0 from Subtype.ext (by simpa [c] using this), map_zero, map_zero]

theorem Van.poly {x : ℕ → ι → R} (hx : ∀ j i, x j i ∈ maximalIdeal R) (dense : ∀ f, (∀ j, Van f (x j)) → f = 0) {f : MvPowerSeries ι R} (P : ι → MvPolynomial ι R)
    (h : ∀ j, Van f fun i => (P i).eval (x j)) {t : ι → R} (ht : ∀ i, t i ∈ maximalIdeal R) : Van f fun i => (P i).eval t := by
  have small {t : ι → R} (ht : ∀ i, t i ∈ maximalIdeal R) (P : MvPolynomial ι R) : P.eval t ∈ maximalIdeal R ↔ P.constantCoeff ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← residue_eq_zero_iff, MvPolynomial.eval₂_comp, show residue R ∘ t = 0 from funext fun i => (residue_eq_zero_iff _).2 (ht i), MvPolynomial.eval₂_zero_apply]
  have c (i) := (small (hx 0) _).1 ((h 0).1 i)
  obtain ⟨θ, θC, θX⟩ := exists_hom (C (σ := ι)) (fun i => (P i : MvPowerSeries ι R)) fun i => mem_max.2 (c i)
  have ev (φ : MvPowerSeries ι R →+* R) {t : ι → R} (hC : ∀ r, φ (C r) = r) (hX : ∀ i, φ (X i) = t i) (i) : φ (θ (X i)) = (P i).eval t := by
    rw [θX]; exact RingHom.congr_fun (f := φ.comp MvPolynomial.coeToMvPowerSeries.ringHom) (MvPolynomial.ringHom_ext (by simp [hC]) (by simp [hX])) _
  have z := dense (θ f) fun j => ⟨hx j, fun φ hC hX => (h j).2 (φ.comp θ) (by simp [θC, hC]) (ev φ hC hX)⟩
  obtain ⟨φ, φC, φX⟩ := exists_hom (.id R) t ht
  refine ⟨fun i => (small ht _).2 (c i), fun ψ hC hX => ?_⟩
  rw [series_ext (maximalIdeal R) (F := ψ) (F' := φ.comp θ) (fun i => hX i ▸ (small ht _).2 (c i)) (by simp [← c_eq_algebraMap, hC, θC, φC]) fun i => (hX i).trans (ev φ φC φX i).symm]
  simp [z]

open scoped WithPiTopology in
theorem kronecker {p : ℕ} (hp : 1 < p) (f : MvPowerSeries ι (MvPowerSeries ι k)) (h : ∀ j : ℕ, Van f fun i => X i ^ p ^ j) : f = 0 := by
  classical
  let _ : UniformSpace k := ⊥
  refine ext fun b => ?_
  induction b using WellFoundedLT.induction with | _ b ih
  ext a
  have lt := Nat.lt_pow_self hp (n := a.degree)
  replace h := h a.degree
  generalize p ^ a.degree = q at h lt
  have ev : HasEval fun i => (X i ^ q : MvPowerSeries ι k) := (hasSubst_of_constantCoeff_zero fun i => by simp; omega).hasEval
  have := (hasSum_eval₂ (φ := .id _) continuous_id ev f).map (coeff (a + q • b)) (WithPiTopology.continuous_coeff k _)
  rw [← coe_eval₂Hom (φ := .id _) continuous_id ev, h.2 _ (by simp [coe_eval₂Hom]) (by simp [coe_eval₂Hom])] at this
  have m (d : ι →₀ ℕ) : (d.prod fun i e => (X i ^ q : MvPowerSeries ι k) ^ e) = monomial (q • d) 1 := by
    simp only [pow_right_comm _ q]; rw [Finsupp.prod, Finset.prod_pow, ← one_pow q, ← monomial_pow, monomial_one_eq]; rfl
  simp only [Function.comp_def, m, RingHom.id_apply] at this
  refine Eq.trans (by rw [coeff_add_mul_monomial, mul_one]) ((hasSum_single b fun d n => ?_).unique this)
  rw [coeff_mul_monomial, ite_eq_right_iff]
  intro le
  rw [ih d (lt_of_le_of_ne (fun i => ?_) n)]; · simp
  have : q * d i ≤ a i + q * b i := le i
  by_contra! h; nlinarith [Finsupp.le_degree i a]

end ArtinAllFields.EF.MC.TriangularWords
