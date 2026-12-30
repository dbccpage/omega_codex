import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.PrescribedTraces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

namespace ClassesLc
open Module BoundedParameterInverseRoots LocalConstantContinuity ParameterSlopeDecomposition Finset
open scoped Kronecker
section
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
def rep (r : G →* Matrix (Fin n) (Fin n) ℂ) : Representation ℂ G (Fin n → ℂ) := (toLinAlgEquiv' (R := ℂ) (n := Fin n) : _ →* End ℂ _).comp r
theorem cont_rep {r : G →* Matrix (Fin n) (Fin n) ℂ} (c : Continuous r) : Cont (rep r) := fun _ l => l.continuous_of_finiteDimensional.comp (c.matrix_mulVec continuous_const)
theorem Cont.matrix {ρ : Representation ℂ G V} (c : Cont ρ) : ∃ (n : ℕ) (r : G →* Matrix (Fin n) (Fin n) ℂ) (e : V ≃ₗ[ℂ] Fin n → ℂ), Continuous r ∧ ∀ g x, rep r g (e x) = e (ρ g x) :=
  have b := finBasis ℂ V
  ⟨_, (LinearMap.toMatrixAlgEquiv b : End ℂ V →* _).comp ρ, b.equivFun, continuous_matrix fun i j => (c (b j) (b.coord i)).congr fun g => (LinearMap.toMatrixAlgEquiv_apply b (ρ g) i j).symm,
    fun g x => LinearMap.toMatrix_mulVec_repr b b (ρ g) x⟩
end
theorem telescope (c : ℂ) (τ : ℕ → ℂ) (m : ℕ) : ∑ j ∈ range m, c ^ j * τ j = ∑ k ∈ range m, (τ k - τ (k + 1)) * ∑ j ∈ range (k + 1), c ^ j + (∑ j ∈ range m, c ^ j) * τ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ _ m, sum_range_succ _ m]; ring

variable {K : Type} [Field K] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {n m : ℕ} {φ ψ : CompletionLanglandsSubgroup t → ℂ} {σ : ℕ →₀ (CompletionLanglandsSubgroup t → ℂ)} (D : WeilDeligne n t)
theorem param_mul : IsParameter n φ → IsParameter m ψ → IsParameter (n * m) (φ * ψ) := fun ⟨r, c, e⟩ ⟨r', c', e'⟩ =>
  ⟨⟨⟨fun g => (r g ⊗ₖ r' g).submatrix finProdFinEquiv.symm finProdFinEquiv.symm, by simp⟩, fun g k => by simp [mul_kronecker_mul]⟩,
    continuous_matrix fun i j => (c.matrix_elem _ _).mul (c'.matrix_elem _ _), fun g => (finProdFinEquiv.symm.sum_comp (r g ⊗ₖ r' g).diag).trans (by rw [Pi.mul_apply, ← e, ← e', ← trace_kronecker]; rfl)⟩
def chi : Weil t →* ℂ := (nuHom (-1)).comp up
theorem chi_eq (w : Weil t) : chi w = ((p : ℕ) : ℂ) ^ WeilGroup.deg w.1 := by
  change exp (- -1 * (WeilGroup.deg w.1 : ℂ) * Real.log (p : ℕ)) = _
  rw [neg_neg, one_mul, exp_int_mul, ← ofReal_exp, Real.exp_log (Nat.cast_pos.2 p.2.pos), ofReal_natCast]
theorem chi_pow (g : CompletionLanglandsSubgroup t) (j : ℕ) : (chi (toWeil g))⁻¹ ^ j = nu j g := by
  change (exp (- -1 * (WeilGroup.deg g.1.1 : ℂ) * Real.log (p : ℕ)))⁻¹ ^ j = _
  rw [← exp_neg, ← exp_nat_mul, nu]; congr 1; ring
theorem hom : Hom (rep D.r) (rep D.r) chi (toLin' D.N) := fun w x => by
  change D.r w *ᵥ D.N *ᵥ x = _ • D.N *ᵥ D.r w *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec, D.rel, chi_eq, smul_mulVec]
theorem ss : IsSemisimpleSubspace (rep D.r) ⊤ := semisimple_top_iff.2 D.semisimple
def tau (k : ℕ) (w : Weil t) : ℂ := tr (rep D.r w) (lay (toLin' D.N) k)
theorem tau_eq (k w) : traceOn (D.r w) (D.layer k) = tau D k w := by rw [tau, lay, ← toLin'_pow]; rfl
def part (k : ℕ) : CompletionLanglandsSubgroup t → ℂ := nu ((k : ℂ) / 2) * fun g => tau D k (toWeil g) - tau D (k + 1) (toWeil g)
theorem char_eq : D.weilDeligneCharacter = ∑ k ∈ range n, part D k * sym k := funext fun g => by simp [WeilDeligne.weilDeligneCharacter, tau_eq, part, mul_comm]
theorem param_part (k : ℕ) : ∃ d, IsParameter d (part D k) := by
  obtain ⟨C, i, -, -, e⟩ := (ss D).compl ((hom D).lay ne_zero (k + 1)) ((hom D).lay ne_zero k) (inf_le_inf_left _ (range_le k))
  obtain ⟨d, r, f, c, h⟩ := ((cont_rep D.cont).sub i).matrix
  exact ⟨d, param_twist _ ⟨r.comp down, c.comp continuous_down, fun g => ((trace_congr f (h _)).trans (trace_toLin'_eq _)).symm.trans ((tr_eq (i _)).symm.trans (e _))⟩⟩
theorem Real.matrix {τ} : Real (chi (t := t)) τ → ∃ (n : ℕ) (D : WeilDeligne n t), tau D = τ := by
  rintro ⟨V, _, _, _, ρ, N, h, H, e⟩
  obtain ⟨n, r, f, c, a⟩ := h.cont.matrix
  have b x : toLin' (LinearMap.toMatrix' (f.conj N)) (f x) = f (N x) := by simp [LinearEquiv.conj_apply]
  refine ⟨n, ⟨r, LinearMap.toMatrix' (f.conj N), c, fun w => toLin'.injective (LinearMap.ext fun x => ?_), semisimple_top_iff.1 (by simpa using h.1.map (f := f.toLinearMap) (hom_one.2 a) (by simp))⟩,
    funext₂ fun k w => (trace_lay_eq_of_equiv H ne_zero f (hom_one.2 a) b k w).trans (e k w)⟩
  obtain ⟨x, rfl⟩ := f.surjective x
  have a' : ∀ x, toLin' (r w) (f x) = f (ρ w x) := a w
  simp only [toLin'_mul, map_smul, LinearMap.smul_apply, LinearMap.comp_apply, a', b, H w x, chi_eq]
theorem exists_part (h : ∀ k, NoMonodromy (σ k) ∧ ∃ d, IsParameter d (σ k)) : ∃ (n : ℕ) (D : WeilDeligne n t), part D = σ := by
  obtain ⟨n, D, e⟩ := Real.matrix (sum_induction (fun (k : ℕ) j w => if j ≤ k then (nu (-((k : ℂ) / 2)) * σ k : CompletionLanglandsSubgroup t → ℂ) (up w) else 0) (Real chi) (fun _ _ => .add ne_zero) .zero (s := σ.support) fun k _ => by
    obtain ⟨-, d, c⟩ := h k
    obtain ⟨r, c, e⟩ := param_twist (-((k : ℂ) / 2)) c
    simp only [← e, ← trace_toLin'_eq]
    exact Cont.real (χ := chi) ((continuous_nu _).comp continuous_up) k _ _ _ rfl (cont_rep (r := r.comp up) (c.comp continuous_up)))
  refine ⟨n, D, funext fun k => ?_⟩
  rw [part, ← nu_mul_neg (k / 2) (σ k), e]
  congr 1; ext g
  simp only [Finset.sum_apply, ← sum_sub_distrib]
  rw [sum_eq_single k (fun j _ _ => by split_ifs <;> first | omega | simp) fun z => by simp [Finsupp.notMem_support_iff.1 z]]
  rw [ite_eq_left le_rfl, ite_eq_right k.not_succ_le_self, sub_zero]
  exact congrArg (nu (-((k : ℂ) / 2)) g * ·) ((h k).1 (up (toWeil g)) g rfl)

variable [NumberField K] [AdeleTopologyProperties K] {v : Pl K} (hp : PlaceOf t v)
include hp
theorem nil : toLin' D.N ^ n = 0 := by
  obtain ⟨F, -, d, -⟩ := exists_frobenius hp
  simpa using (hom D).nil (toWeil F) fun a b e => by
    have : chi (toWeil F) = ((p : ℕ) ^ primeDegreeK v : ℕ) := by rw [chi_eq, Nat.cast_pow, ← zpow_natCast, ← d]; rfl
    simp only [this, ← Nat.cast_pow, Nat.cast_inj] at e
    exact Nat.pow_right_injective (one_lt_pow₀ p.2.one_lt (primeDegreeK_pos v).ne') e
theorem tau_zero {k : ℕ} (h : n ≤ k) (w) : tau D k w = 0 := by rw [tau, lay_eq_bot_of_pow_eq_zero (nil D hp) h, tr_bot]
theorem part_zero (k : ℕ) (h : part D k ≠ 0) : k ∈ range n := mem_range.2 (not_le.1 fun l => h (funext fun g => by simp [part, tau_zero D hp l, tau_zero D hp (l.trans k.le_succ)]))
theorem sum_eq {M : Type} [AddCommMonoid M] (h : part D = σ) (f : ℕ → (CompletionLanglandsSubgroup t → ℂ) → M) (z : ∀ k, f k 0 = 0) : σ.sum f = ∑ k ∈ range n, f k (part D k) :=
  h ▸ Finsupp.sum_of_support_subset _ (fun k a => part_zero D hp k (h ▸ Finsupp.mem_support_iff.1 a)) _ fun k _ => z k
theorem parts (h : part D = σ) : Parts D.weilDeligneCharacter σ :=
  ⟨fun k => h ▸ ⟨fun g g' e => by simp [part, nu, toWeil, e], param_part D k⟩, by rw [sum_eq D hp h _ (by simp), char_eq]⟩
theorem trace_eq (h : part D = σ) (g) : (D.r (toWeil g)).trace = flat σ g := by
  have := ((hom D).trace ne_zero (nil D hp) (toWeil g)).trans (telescope _ (tau D · (toWeil g)) n)
  rw [tau_zero D hp le_rfl, mul_zero, add_zero] at this
  rw [← trace_toLin'_eq, flat, sum_eq D hp h _ (by simp), Finset.sum_apply]
  refine this.trans (sum_congr rfl fun k _ => ?_)
  simp only [part, Pi.mul_apply, Finset.sum_apply, chi_pow]
  rw [mul_comm (nu _ g), mul_assoc, mul_sum _ _ (nu _ g), ← sum_range_reflect]
  congr 1
  refine sum_congr rfl fun j l => ?_
  rw [← Pi.mul_apply (nu _), ← nu_add, Nat.add_sub_cancel, Nat.cast_sub (mem_range_succ_iff.1 l)]
  congr 1; ring
variable (P : St_parts t)
include P
theorem param : IsParameter n D.weilDeligneCharacter := by
  obtain ⟨d, h⟩ : ∃ d, IsParameter d D.weilDeligneCharacter := char_eq D ▸ sum_induction _ (fun φ => ∃ d, IsParameter d φ) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, param_add a b⟩) ⟨0, 1, continuous_const, by simp⟩
    fun k _ => (param_part D k).elim fun _ a => ⟨_, param_mul a (param_of_isChar (P.spin k))⟩
  have e : part D = Finsupp.onFinset _ _ (part_zero D hp) := rfl
  have := trace_eq D hp e 1
  rw [flat, sum_eq D hp e _ (by simp), show toWeil (1 : CompletionLanglandsSubgroup t) = 1 from rfl] at this
  obtain rfl : d = n := Nat.cast_injective (R := ℂ) ((param_one h).symm.trans (by simpa [char_eq, nu_one, param_one (param_of_isChar (P.spin _))] using this.symm))
  exact h
theorem part_eq (h : Parts D.weilDeligneCharacter σ) : part D = σ := (P.parts n _ (param D hp P)).unique (parts D hp (σ := .onFinset _ _ (part_zero D hp)) rfl) h ▸ rfl
end ClassesLc
open ClassesLc BoundedParameterInverseRoots

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem c_classes (hp : PlaceOf t v) (P : St_parts t) : St_classes t := by
  refine ⟨fun n => ⟨Set.ext fun φ => ⟨by rintro ⟨D, rfl⟩; exact param D hp P, fun h => ?_⟩, fun D D' => ⟨fun e => ?_, fun ⟨A, a, b⟩ => ?_⟩⟩, fun n D σ g h => trace_eq D hp (part_eq D hp P h) g, fun n D σ g h => ?_⟩
  · obtain ⟨σ, ⟨a, b⟩, -⟩ := P.parts n φ h
    obtain ⟨m, D, e⟩ := exists_part a
    obtain rfl : D.weilDeligneCharacter = φ := (parts D hp e).2.trans b.symm
    obtain rfl : m = n := Nat.cast_injective ((ParameterSlopeDecomposition.param_one (param D hp P)).symm.trans (ParameterSlopeDecomposition.param_one h))
    exact ⟨D, rfl⟩
  · obtain ⟨σ, h, -⟩ := P.parts n _ (param D hp P)
    have a k w : tau D k w - tau D (k + 1) w = tau D' k w - tau D' (k + 1) w :=
      mul_left_cancel₀ (nu_ne_zero _ _) (congrFun₂ ((part_eq D hp P h).trans (part_eq D' hp P (e ▸ h)).symm) k (LocalConstantContinuity.up w))
    have b k w : tau D 0 w - tau D k w = tau D' 0 w - tau D' k w := by simp only [← Finset.sum_range_sub' (tau D · w), ← Finset.sum_range_sub' (tau D' · w), a]
    obtain ⟨f, c, d⟩ := iso (ss D) (ss D') (hom D) (hom D') ne_zero (nil D hp) (nil D' hp) fun k w => by
      have := b n w
      rw [tau_zero D hp le_rfl, tau_zero D' hp le_rfl, sub_left_inj] at this
      exact sub_right_inj.1 (this ▸ b k w)
    refine ⟨⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.toMatrix' f.symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp], by simp [← LinearMap.toMatrix'_comp]⟩, ?_, fun w => ?_⟩ <;>
      refine toLin'.injective (LinearMap.ext fun x => ?_) <;> simp only [toLin'_mul, toLin'_toMatrix']
    exacts [(d x).symm, (c w x).symm]
  · have : tau D' = tau D := funext₂ (trace_lay_eq_of_equiv (hom D) ne_zero (toLinearEquiv' A.val A.invertible)
      (hom_one.2 fun w x => show D'.r w *ᵥ A.val *ᵥ x = A.val *ᵥ D.r w *ᵥ x by simp [b]) fun x => show D'.N *ᵥ A.val *ᵥ x = A.val *ᵥ D.N *ᵥ x by simp [a])
    simp only [char_eq, part, this]
  · rw [sum_eq D hp (part_eq D hp P h) _ (by simp), tau_eq]
    simp only [← Pi.mul_apply (nu _), part, nu_neg_mul]
    rw [Finset.sum_range_sub' (tau D · _), tau_zero D hp le_rfl, sub_zero]

end GeneralLinearForms.LocalBijection
