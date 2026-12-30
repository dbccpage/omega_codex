import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharacterLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TensorPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.LarsenAlternative
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.TraceZeroMatrices
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Lemmas

open Matrix Finset
open LanglandsGroupTheory.Forms (tensorPower)
open SteinbergRankThree.Full.Input (Mean)
open GeneralLinearForms.Link.ST
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted Ten UnitaryCharacterTheory

namespace LarsenAlternative₂
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {k n : ℕ} {ρ : Param Γ n}

theorem alt_zero {A : TensorPowerOperator k n} (h : ∀ U : UnitaryMatrixGroup₂ n, Commute A (tensorPower k U.val)) {u : Fin k → Fin n} (hu : Function.Injective u)
    (z : (proj false k n * A * proj false k n) u u = 0) : proj false k n * A * proj false k n = 0 := by
  have c (U : UnitaryMatrixGroup₂ n) := (((commute_proj_tensorPower (b := false) U.val).mul_left (h U)).mul_left (commute_proj_tensorPower (b := false) U.val)).eq
  ext s t
  by_contra ne
  have hs : Function.Injective s := by_contra fun x => ne (by rw [mul_assoc]; exact alt_mul_zero _ x t)
  have ht : Function.Injective t := by_contra fun x => ne (mul_alt_zero _ s x)
  have ex (j) : ∃ i, s i = t j := by_contra fun x => by
    have := congrFun₂ (c ⟨diagonal fun a => if a = t j then -1 else 1, mem_unitaryGroup_iff.2 (by
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a; by_cases e : a = t j <;> simp [e])⟩) s t
    simp only [tensorPower_diagonal, mul_diagonal, diagonal_mul, ht.eq_iff, prod_ite_eq', mem_univ, ite_true, not_exists.1 x, ite_false, prod_const_one] at this
    exact ne (by rw [Matrix.zero_apply]; linear_combination (-1 / 2) * this)
  choose σ hσ using ex
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin k), s ∘ τ = t := ⟨.ofBijective σ (Finite.injective_iff_bijective.1 fun i j e => ht (by rw [← hσ, ← hσ, e])), funext hσ⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair s u hs hu
  have e (a b : Fin k → Fin n) : tensorPower k (π.permMatrix ℂ) a b = if π ∘ a = b then 1 else 0 := by
    simp [tensorPower_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, prod_ite_zero, funext_iff]
  have := congrFun₂ (c ⟨π.permMatrix ℂ, mem_unitaryGroup_iff.2 (by simp [star_eq_conjTranspose, ← permMatrix_mul])⟩) s (π ∘ s)
  rw [mul_apply, mul_apply (M := tensorPower k _)] at this
  simp only [e, π.injective.comp_left.eq_iff, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at this
  rw [show π ∘ s = u from funext hπ, z] at this
  exact ne (by rw [mul_proj_comp, this, mul_zero, Matrix.zero_apply])

theorem proj_two : proj true 2 n + proj false 2 n = 1 := by
  have : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  simp only [proj_eq, this, sum_pair (show (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 by decide), symmetrizerSign_one, symmetrizerSign_swap (show (0 : Fin 2) ≠ 1 by decide), slot_one]
  norm_num
  module

theorem powerCharacter_eq_trace_proj_mul (b : Bool) (g : Γ) : pw b k ρ g = (proj b k n * tensorPower k (ρ g).val).trace := (trace_proj_mul_tensorPower _).symm

theorem sq_eq : trc ρ * trc ρ = pw true 2 ρ + pw false 2 ρ := funext fun g => by
  simp [powerCharacter_eq_trace_proj_mul, ← trace_add, ← add_mul, proj_two, tensorPower_eq_kronecker, trace_kron, trc, sq]

theorem four (i : Irred (trc ρ)) : ip (trc ρ * star (trc ρ)) (trc ρ * star (trc ρ)) = ip (trc ρ * star (trc ρ) - 1) (trc ρ * star (trc ρ) - 1) + 1 := by
  have a := i.eff_ad
  conv_lhs => rw [← sub_add_cancel (trc ρ * star (trc ρ)) 1]
  rw [innerProduct_add_left₂ a eff_one (a.add eff_one), innerProduct_add_right a a eff_one, innerProduct_add_right eff_one a eff_one, innerProduct_comm₃ a eff_one, i.ip_one_mul_star_sub_one, innerProduct_self_of_irred irred_one]

theorem adjoint (hn : 0 < n) (i : Irred (trc ρ)) : Irred (trc ρ * star (trc ρ) - 1) ↔ Irred (pw true 2 ρ) ∧ Irred (pw false 2 ρ) := by
  have s := effective_powerCharacter true 2 ρ
  have l := effective_powerCharacter false 2 ρ
  have e := four i
  rw [innerProduct_congr₂ (φ' := trc ρ * trc ρ) (ψ' := trc ρ * trc ρ) (by simp only [star_mul', star_star]; ring), sq_eq, innerProduct_add_left₂ s l (s.add l), innerProduct_add_right s s l, innerProduct_add_right l s l, innerProduct_comm₃ l s] at e
  have s1 : pw true 2 ρ 1 = (n + 1).choose 2 := by simp [powerCharacter_eq_trace_proj_mul, trace_proj]
  have l1 : pw false 2 ρ 1 = n.choose 2 := by simp [powerCharacter_eq_trace_proj_mul, trace_proj]
  have c : (n + 1).choose 2 = n + n.choose 2 := by simp [Nat.choose_succ_succ']
  refine ⟨fun a => ?_, fun ⟨a, b⟩ => irred_iff.2 ⟨i.eff_ad, ?_⟩⟩
  · have s0 : ip (pw true 2 ρ) (pw true 2 ρ) ≠ 0 := fun z => by
      rw [eq_zero_of_innerProduct_self s z] at s1
      have := Nat.cast_eq_zero.1 s1.symm
      omega
    have l0 : ip (pw false 2 ρ) (pw false 2 ρ) ≠ 0 := fun z => by
      rw [eq_zero_of_innerProduct_self l z] at l1
      obtain rfl : n = 1 := by have := Nat.choose_eq_zero_iff.1 (Nat.cast_eq_zero.1 l1.symm); omega
      exact ne_zero a (by rw [line_mul_star (isChar_traceCharacter ρ), sub_self])
    rw [innerProduct_self_of_irred a] at e
    exact ⟨irred_iff.2 ⟨s, by omega⟩, irred_iff.2 ⟨l, by omega⟩⟩
  · have : ip (pw true 2 ρ) (pw false 2 ρ) = 0 := by_contra fun z => by
      rw [eq_of_innerProduct_ne_zero a b z, l1, Nat.cast_inj] at s1
      omega
    rw [innerProduct_self_of_irred a, innerProduct_self_of_irred b] at e
    omega

omit [TopologicalSpace Γ] in
theorem mean_closure {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (j : Γ →* H) {f : H → ℂ} (cf : Continuous f) {m : ℂ} :
    Mean (fun g => f (j g)) m → Mean (fun x : j.range.topologicalClosure => f x) m := fun ⟨ι, s, c, g, one, e⟩ =>
  ⟨ι, s, c, fun l => ⟨j (g l), Subgroup.le_topologicalClosure _ ⟨_, rfl⟩⟩, one, fun x y =>
    closure_minimal (t := {y | ∑ l ∈ s, c l * f (x.1 * j (g l) * y) = m}) (by
      rintro _ ⟨y, rfl⟩
      exact closure_minimal (t := {x | ∑ l ∈ s, c l * f (x * j (g l) * j y) = m}) (by rintro _ ⟨x, rfl⟩; simpa using e x y)
        (isClosed_eq (by fun_prop) continuous_const) x.2) (isClosed_eq (by fun_prop) continuous_const) y.2⟩

theorem larsen (i : Irred (trc ρ)) (mv : Moves ρ) (a : Irred (trc ρ * star (trc ρ) - 1)) (j : Γ →* UnitaryGroupProduct₂ fun _ : Unit => n) (hj : ∀ g p, j g p = ρ g) : Full _ j.range.topologicalClosure := by
  have := Link.Artin.compactSpace (d := n)
  have cs (p) : Continuous fun x : UnitaryGroupProduct₂ fun _ : Unit => n => traceNormSq (x p) := continuous_traceNormSq.comp (continuous_apply p)
  obtain ⟨c, cc, ca, cn⟩ := mv
  refine st_larsen _ (st_proj _) _ (isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact) (fun p q m hm => ?_) fun _ =>
    ⟨fun t => j (c t), ⟨continuous_pi fun _ => by simp only [hj]; fun_prop, fun s t => by simp only [ca, map_mul]⟩, fun t => Subgroup.le_topologicalClosure _ ⟨_, rfl⟩, by simpa only [hj] using cn⟩
  have e := mean_mul_star_ip (i.1.mul i.1.star) (i.1.mul i.1.star)
  rw [four i, innerProduct_self_of_irred a, star_mul', star_star, mul_comm (star _)] at e
  have := hm.unique (mean_closure j (f := fun x => traceNormSq (x p) * traceNormSq (x q)) ((cs p).mul (cs q)) (by simp only [hj]; exact e))
  rw [Nat.cast_injective this, ite_eq_left rfl]

theorem whole (hn : 0 < n) (i : Irred (trc ρ)) (mv : Moves ρ) (a : Irred (trc ρ * star (trc ρ) - 1)) (C : Submonoid (UnitaryMatrixGroup₂ n)) (cl : IsClosed (C : Set (UnitaryMatrixGroup₂ n)))
    (im : ∀ g, ρ g ∈ C) (sc : ∀ U : UnitaryMatrixGroup₂ n, Scalar U.val → U ∈ C) (U : UnitaryMatrixGroup₂ n) : U ∈ C := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det hn
  have n1 : ‖U.val.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.2)
  have nz : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').1 (by rw [← norm_pow, hz, n1])
  have zz : conj z * z = 1 := by simp [Complex.conj_mul', nz]
  let Z : UnitaryMatrixGroup₂ n := ⟨z • 1, mem_unitaryGroup_iff.2 (by simp [smul_smul, zz])⟩
  have := larsen i mv a (MonoidHom.pi fun _ => ρ.toMonoidHom) (fun _ _ => rfl) (fun _ => Z⁻¹ * U) fun _ => by
    show (star (z • (1 : Matrix _ _ ℂ)) * U.val).det = 1
    simp [← hz, ← mul_pow, zz]
  rw [← mul_inv_cancel_left Z U]
  exact C.mul_mem (sc Z ⟨z, rfl⟩) (closure_minimal (t := (fun x : UnitaryGroupProduct₂ fun _ : Unit => n => x ()) ⁻¹' C) (by rintro _ ⟨g, rfl⟩; exact im g) (cl.preimage (continuous_apply ())) this)

theorem comm {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 0 < n) (i : Irred (trc ρ)) (mv : Moves ρ) (a : Irred (trc ρ * star (trc ρ) - 1)) (F : UnitaryMatrixGroup₂ n →* Matrix ι ι ℂ) (c : Continuous F)
    (sc : ∀ U : UnitaryMatrixGroup₂ n, Scalar U.val → ∃ z : ℂ, F U = z • 1) {A} (h : ∀ g, Commute A (F (ρ g))) (U : UnitaryMatrixGroup₂ n) : Commute A (F U) :=
  whole hn i mv a ⟨⟨{U | Commute A (F U)}, fun x y => by simpa using Commute.mul_right x y⟩, by simp⟩ (isClosed_eq (f := fun U => A * F U) (g := fun U => F U * A) (by fun_prop) (by fun_prop)) h
    (fun U s => (sc U s).elim fun z e => show Commute A (F U) from e ▸ (Commute.one_right A).smul_right z) U
end LarsenAlternative₂

theorem s_full (_ : St_char) (t : St_tensor) : St_full := fun Γ _ _ n ρ hn i => ⟨LarsenAlternative₂.adjoint hn i, fun mv a => ⟨fun k hk => (t.2 Γ n ρ hn false k).2.2 ⟨fun _ => hk, fun A h => by
    have h := LarsenAlternative₂.comm hn i mv a ((tensorPower k).comp (Submonoid.subtype _)) (continuous_tensorPower.comp continuous_subtype_val)
      (fun U ⟨z, e⟩ => ⟨z ^ k, show tensorPower k U.val = _ by rw [e, tensorPower_smul₂, map_one]⟩) h
    have u := Fin.castLE_injective hk
    have f : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have e (c : ℂ) : proj false k n * (A - c • 1) * proj false k n = proj false k n * A * proj false k n - c • proj false k n := by simp [mul_sub, sub_mul, proj_proj]
    refine ⟨(proj false k n * A * proj false k n) (Fin.castLE hk) (Fin.castLE hk) * k.factorial, sub_eq_zero.1 ((e _).symm.trans
      (LarsenAlternative₂.alt_zero (fun U => (h U).sub_left ((Commute.one_left _).smul_left _)) u ?_))⟩
    rw [e, Matrix.sub_apply, Matrix.smul_apply, proj_inj u, smul_eq_mul, mul_inv_cancel_right₀ f, sub_self]⟩,
  fun m r s => ⟨s.1, fun A h => s.2 A (LarsenAlternative₂.comm hn i mv a ((Submonoid.subtype _).comp r.toMonoidHom) (continuous_subtype_val.comp r.continuous)
    (fun U ⟨z, e⟩ => s.2 _ fun V => Commute.map (Subtype.ext (show U.val * V.val = V.val * U.val by simp [e])) ((Submonoid.subtype _).comp r.toMonoidHom)) h)⟩⟩⟩

end GeneralLinearForms.Cuspidal
