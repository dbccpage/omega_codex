import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SwanRationality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.WeilMeasureMass
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Unitarisation

open NumberField MeasureTheory Set Matrix Topology Filter
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Weil.Numbers QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open GeneralLinearForms.Local (LG Means)
open scoped Classical Pointwise

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open SwanExponentTraces Lower
namespace Artin

theorem mem_fixed {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (P : Ideal (𝓞 E)) (i : ℕ) (v) :
    v ∈ fixed r P i ↔ ∀ τ : lower P i, (((Units.coeHom _).comp r).comp (lower P i).subtype) τ *ᵥ v = v := by
  simp [fixed, sub_eq_zero]

theorem sums (c f : ℕ → ℕ) {d n : ℕ} (c0 : c 0 ≠ 0) (z : ∀ i, n ≤ i → f i = d) :
    ((∑ᶠ i, (c i : ℚ) / c 0 * (d - f i) : ℚ) : ℝ) = d - f 0 + ∑ᶠ i, (c (i + 1) : ℝ) * (d - f (i + 1)) / c 0 := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun i k => by_contra fun l => k (by simp [z i (by simp at l; omega)]),
    finsum_eq_sum_of_support_subset (s := Finset.range n) _ fun i k => by_contra fun l => k (by simp [z (i + 1) (by simp at l; omega)]), Finset.sum_range_succ']
  push_cast
  rw [div_self (Nat.cast_ne_zero.2 c0), add_comm]
  simp only [mul_div_right_comm, one_mul]

theorem rank_fixed {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) {P : Ideal (𝓞 E)} {i : ℕ} (h : lower P i = ⊥) : Module.finrank ℂ (fixed r P i) = d := by
  have : fixed r P i = ⊤ := eq_top_iff.2 fun v _ => (mem_fixed r P i v).2 fun τ => by
    rw [show τ = 1 from Subtype.ext (h.le τ.2), map_one, one_mulVec]
  rw [this, finrank_top, Module.finrank_fin_fun]

theorem sum_fixed {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (P : Ideal (𝓞 E)) (i : ℕ) [Fintype (lower P i)] :
    ∑ σ : lower P i, ((d : ℂ) - (r σ).val.trace).re = Nat.card (lower P i) * (d - Module.finrank ℂ (fixed r P i) : ℝ) := by
  simpa only [MonoidHom.comp_apply, Units.coeHom_apply, Subgroup.subtype_apply] using sum_trace_one _ (mem_fixed r P i)

theorem split {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) {P : Ideal (𝓞 E)} {n : ℕ} (hn : ∀ i ≥ n, lower P i = ⊥) [∀ i, Fintype (lower P i)] :
    (exponent r P : ℝ) = d - Module.finrank ℂ (fixed r P 0) + ∑ᶠ i : ℕ, (∑ σ : lower P (i + 1), ((d : ℂ) - (r σ).val.trace).re) / Nat.card (lower P 0) := by
  simp only [sum_fixed]
  rw [exponent]
  exact sums (fun i => Nat.card (lower P i)) (fun i => Module.finrank ℂ (fixed r P i)) Nat.card_pos.ne' fun i l => rank_fixed r (hn i l)

theorem trace_pow {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (A : W →ₗ[ℂ] W) (k : ℕ) : LinearMap.trace ℂ W (A ^ k) = (A.charpoly.roots.map (· ^ k)).sum := by
  let b := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow, GaussianFoundations.Motives.Induction.trace_pow, LinearMap.charpoly_toMatrix]

theorem norm_root {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] {A : W →ₗ[ℂ] W} {n : ℕ} (n0 : n ≠ 0) (h : A ^ n = 1) {z} (m : z ∈ A.charpoly.roots) : ‖z‖ = 1 := by
  obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly A z).2 (Polynomial.isRoot_of_mem_roots m)).exists_hasEigenvector
  have := hv.pow_apply n
  rw [h] at this
  exact Complex.norm_eq_one_of_pow_eq_one (smul_left_injective ℂ hv.2 (this.symm.trans (one_smul _ v).symm)) n0

variable {p : Nat.Primes} (e : Qbar →ₐ[ℚ] PadicAlgCl p) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ)

theorem fix {v} : v ∈ fixed r (place (e.comp E.val)) 0 ↔ ∀ τ ∈ WeilGroup.inertia p, (r (wl e E τ)).val *ᵥ v = v := by
  rw [mem_fixed]
  refine ⟨fun h τ m => h ⟨_, map_inertia e E ▸ Subgroup.mem_map_of_mem _ m⟩, fun h σ => ?_⟩
  obtain ⟨τ, m, k⟩ := (map_inertia e E).ge σ.2
  exact (congrArg (fun x => (r x).val *ᵥ v) k).symm.trans (h τ m)

theorem pres (w : WeilGroup p) : ∀ v ∈ fixed r (place (e.comp E.val)) 0, (r (wl e E w)).val.toLin' v ∈ fixed r (place (e.comp E.val)) 0 := fun v h =>
  (fix e E r).2 fun τ m => by
    conv_rhs => rw [← (fix e E r).1 h _ (normal_inertia.conj_mem' τ m w)]
    simp only [toLin'_apply, mulVec_mulVec, ← Units.val_mul, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

theorem restrict_eq {θ w : WeilGroup p} {k : ℕ} (hθ : WeilGroup.deg θ = 1) (hw : WeilGroup.deg w = k) :
    (r (wl e E θ)).val.toLin'.restrict (pres e E r θ) ^ k = (r (wl e E w)).val.toLin'.restrict (pres e E r w) := by
  rw [Module.End.pow_restrict]
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ((r (wl e E θ)).val.toLin' ^ k) v = (r (wl e E w)).val.toLin' v
  conv_lhs => rw [← (fix e E r).1 v.2 ((θ ^ k)⁻¹ * w) (mem_inertia.2 (by rw [deg_mul, deg_inv, deg_pow, hθ, hw]; simp))]
  rw [← toLin'_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  simp only [toLin'_apply, mulVec_mulVec, ← Units.val_mul, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

variable {F : LG p → ℂ} (hF : IsChar d F) (eF : ∀ g, F g = (r (wl e E g.1)).val.trace) {β : Multiset ℂ} (hβ : Means F β)
include hF eF hβ

theorem roots_eq {θ : WeilGroup p} (hθ : WeilGroup.deg θ = 1) : ((r (wl e E θ)).val.toLin'.restrict (pres e E r θ)).charpoly.roots = β := by
  have one : ∀ z ∈ ((r (wl e E θ)).val.toLin'.restrict (pres e E r θ)).charpoly.roots, ‖z‖ = 1 := fun z =>
    norm_root (Nat.card_pos (α := Gal(E/ℚ))).ne' ((restrict_eq e E r hθ (w := θ ^ Nat.card Gal(E/ℚ)) (by rw [deg_pow, hθ, mul_one])).trans
      (LinearMap.ext fun v => Subtype.ext (by
        change (r (wl e E _)).val.toLin' v = v
        rw [map_pow, pow_card_eq_one', map_one]; simp)))
  refine (EpsilonFactors₂.s_mass EpsilonFactors₂.s_codim p d F β hF hβ).1 _ ⟨fun z m => ⟨0, by simp [one z m]⟩, fun g k hg => ?_⟩
  rw [Multiset.map_congr rfl (g := (· ^ (k : ℕ))) fun z m => by simp [Local.sp, one z m, spinChar], ← trace_pow, restrict_eq e E r hθ hg, EpsilonFactors₂.Mass.mean_eq hF.continuous]
  simp only [eF, Prod.fst_mul, map_mul (wl e E)]
  rw [mean (wl e E) (continuous_weilGroup_map e E) isCompact_inertia fun σ => (r (wl e E g.1 * σ)).val.trace, map_inertia, ← Finset.sum_filter,
    Finset.sum_subtype (F := inferInstance) (p := (· ∈ lower (place (e.comp E.val)) 0)) _ (by simp), ← Finset.smul_sum, inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  simp only [map_mul, Units.val_mul]
  exact sum_trace _ (mem_fixed r _ 0) _ _

theorem exponent_eq : (exponent r (place (e.comp E.val)) : ℝ) = EpsilonFactors₂.artin (WeilGroup.inertia p) F β := by
  obtain ⟨θ, hθ⟩ := deg_surjective (p := p) 1
  obtain ⟨n, hn⟩ := exists_bot e E
  have c := congrArg Multiset.card (roots_eq e E r hF eF hβ hθ)
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree] at c
  rw [EpsilonFactors₂.artin, (s_lower p e E).2 d F (fun σ => (d - (r σ).val.trace).re) hF fun τ m => by rw [hF.map_one, eF], ← c, hF.map_one, split r hn, Complex.natCast_re]

omit hF eF hβ in
theorem frob {σ : Gal(E/ℚ)} (h : ∀ x : 𝓞 E, σ • x - x ^ (p : ℕ) ∈ place (e.comp E.val)) : ∃ θ, WeilGroup.deg θ = 1 ∧ wl e E θ = σ := by
  obtain ⟨θ, hθ⟩ := deg_surjective (p := p) 1
  have k : ∀ x : 𝓞 E, wl e E θ • x - x ^ (p : ℕ) ∈ place (e.comp E.val) := fun x => by
    have := res_smul e (j := 1) hθ (algebraMap _ _ x)
    rw [pow_one, show res e θ • algebraMap (𝓞 E) (𝓞 Qbar) x = algebraMap _ _ (wl e E θ • x) from RingOfIntegers.ext (smul_eq E (res e θ) x).symm, ← map_pow, ← map_sub] at this
    exact this
  obtain ⟨τ, m, t⟩ := (map_inertia e E).ge (show σ * (wl e E θ)⁻¹ ∈ _ from fun x => by
    simpa [mul_smul] using sub_mem (h ((wl e E θ)⁻¹ • x)) (k ((wl e E θ)⁻¹ • x)))
  exact ⟨τ * θ, by rw [deg_mul, hθ, mem_inertia.1 m, zero_add], by rw [map_mul, t, inv_mul_cancel_right]⟩

theorem each (P : Ideal (𝓞 E)) [P.IsPrime] (m : ((p : ℕ) : 𝓞 E) ∈ P) : (exponent r P : ℝ) = EpsilonFactors₂.artin (WeilGroup.inertia p) F β ∧
    ∀ σ : Gal(E/ℚ), (∀ x : 𝓞 E, σ • x - x ^ (p : ℕ) ∈ P) → ∃ h : ∀ w ∈ fixed r P 0, (r σ).val.toLin' w ∈ fixed r P 0, ((r σ).val.toLin'.restrict h).charpoly.roots = β := by
  have := GaussianFoundations.Motives.Arithmetic.liesOver p.2 (prime_mem (e.comp E.val))
  have := GaussianFoundations.Motives.Arithmetic.liesOver p.2 m
  obtain ⟨σ, k⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {((p : ℕ) : ℤ)}) P (place (e.comp E.val)) Gal(E/ℚ)
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Qbar σ
  obtain rfl : P = place ((e.comp g.toAlgHom).comp E.val) := Ideal.ext fun x => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := AlgEquiv.restrictNormalHom E g), k, mem_place, mem_place]
    exact (congrArg (‖e ·‖ < 1) (smul_eq E g x)).to_iff
  have eF' : ∀ x, F x = (r (wl (e.comp g.toAlgHom) E x.1)).val.trace := fun x => by
    rw [eF, MonoidHom.comp_apply, MonoidHom.comp_apply (AlgEquiv.restrictNormalHom E) (res _), show res (e.comp g.toAlgHom) x.1 = g⁻¹ * res e x.1 * g from restrict_comp e g (WeilGroup.gal x.1)]
    simp only [map_mul, map_inv, Units.val_mul]
    exact (trace_units_conj' _ _).symm
  refine ⟨exponent_eq _ E r hF eF' hβ, fun σ h => ?_⟩
  obtain ⟨θ, hθ, rfl⟩ := frob _ E h
  exact ⟨_, roots_eq _ E r hF eF' hβ hθ⟩

end Artin
open Artin

theorem s_artin (B : Base) : B.St_artin := fun E _ _ d r => by
  let π : B.Z →* Gal(E/ℚ) := (AlgEquiv.restrictNormalHom E).comp B.gal.toMonoidHom
  have c : Continuous π := (InfiniteGalois.restrictNormalHom_continuous E).comp B.gal.continuous
  have hφ : IsChar d (B.ofGal r) := by
    obtain ⟨P, hP⟩ := LanglandsGroupStatements.unitarization_by_averaging _ d r (toFinite _)
    exact IsChar.comp (f := fun σ => (r σ).val.trace) ⟨(Units.coeHom _).comp ((MulAut.conj P).toMonoidHom.comp r), continuous_of_discreteTopology, hP,
      fun σ => trace_units_conj _ _⟩ π c
  refine ⟨hφ, fun t => congrArg (fun σ => (r σ).val.trace) (show π _ = π _ from ?_), ?_⟩
  · have i : Continuous B.Z.real := (Isometry.of_dist_eq B.Z.dist_real).continuous
    exact (PreconnectedSpace.constant inferInstance (c.comp i) (x := t) (y := 0)).trans (congrArg π (mul_eq_left.1 ((B.Z.real_add 0 0).symm.trans (by rw [add_zero]))))
  obtain ⟨β, μ, a, ε, h⟩ := B.exists_data hφ
  have key := fun p : Nat.Primes => each (B.e p) E r (F := B.ofGal r ∘ B.j p) (hφ.comp (B.j p).toMonoidHom (B.j p).continuous)
    (fun g => by rw [Function.comp, Base.ofGal, B.usual]; rfl) (h.2.2.2 p).1
  have : ∀ p : Nat.Primes, ∃ x : ℚ, (x : ℝ) = a p := fun p => ⟨_, (key p _ (prime_mem ((B.e p).comp E.val))).1.trans (h.2.2.2 p).2.symm⟩
  replace : ∀ n : ℕ, n.Prime → ∃ x : ℚ, (x : ℝ) = a n := fun n hn => this ⟨n, hn⟩
  choose! x hx using this
  have ha : ∀ p : Nat.Primes, (x p : ℝ) = a p := fun p => hx p p.2
  refine ⟨β, μ, x, ε, fun p P hp _ m => ⟨?_, (key ⟨p, hp⟩ P m).2⟩, ?_⟩
  · exact Rat.cast_injective (α := ℝ) (((key ⟨p, hp⟩ P m).1.trans (h.2.2.2 ⟨p, hp⟩).2.symm).trans (ha ⟨p, hp⟩).symm)
  · simpa only [Base.Data, ha] using h

end GeneralLinearForms.ClassicalNewforms
