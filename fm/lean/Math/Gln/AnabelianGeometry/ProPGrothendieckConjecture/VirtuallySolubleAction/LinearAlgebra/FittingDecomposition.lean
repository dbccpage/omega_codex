import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open PowerSeries
theorem w2_st {C V W : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] [Module.Finite C W] (D : Module.End C V) (π : V →ₗ[C] W) (h : LinearMap.ker π ≤ (LinearMap.ker π).comap D)
    {G : Submodule C V} (g : G ≤ G.comap D) {v : V} {m : ℕ} (a : (D ^ m) v ∈ G) : ∃ w, w - v ∈ G ∧ ∃ k, (D ^ k) w ∈ LinearMap.ker π := by
  obtain ⟨Q, q, q0⟩ : ∃ Q : Polynomial C, π (Q.aeval D v) = 0 ∧ Q ≠ 0 := by
    by_contra! o
    exact Polynomial.not_finite (Module.Finite.of_injective (π ∘ₗ LinearMap.applyₗ v ∘ₗ (Polynomial.aeval D).toLinearMap) ((injective_iff_map_eq_zero _).2 o))
  obtain ⟨k, R, n, rfl⟩ := WfDvdMonoid.max_power_factor q0 Polynomial.irreducible_X
  obtain ⟨S, T, e⟩ := (Polynomial.irreducible_X.coprime_iff_not_dvd.2 n).pow_left (m := m)
  refine ⟨(T * R).aeval D v, ?_, k, ?_⟩
  · rw [eq_sub_of_add_eq' e]
    simpa using Polynomial.aeval_apply_smul_mem_of_le_comap a S D g
  · have := Polynomial.aeval_apply_smul_mem_of_le_comap (q := LinearMap.ker π) q T D h
    rwa [← Module.End.mul_apply, ← map_mul, mul_left_comm, map_mul, map_pow, Polynomial.aeval_X, Module.End.mul_apply] at this
theorem w2_holds : W2 := by
  intro C _ _ _ r j H E A D hD s e
  let L : Module.End C (Matrix (Fin r) (Fin r) C⟦X⟧) := ⟨⟨D, fun a b => by
    simp only [hD, Matrix.map_add _ (map_add (CompatibilityTheory.PowerSeries.derivative C)), mul_add, add_mul, smul_add]
    abel⟩, fun c a => by
    ext i k : 2
    simp [hD, smul_sub]⟩
  let π : ∀ c : ℕ, Matrix (Fin r) (Fin r) C⟦X⟧ →ₗ[C] Fin r → Fin r → Fin c → C := fun c => .pi fun i => .pi fun k => .pi fun n => coeff n.1 ∘ₗ Matrix.entryLinearMap C _ i k
  have k : ∀ c a, a ∈ LinearMap.ker (π c) ↔ ∀ i k, X ^ c ∣ a i k := fun c a => by
    simp only [LinearMap.mem_ker, funext_iff, X_pow_dvd_iff, Fin.forall_iff (n := c)]
    rfl
  have st : ∀ c, LinearMap.ker (π c) ≤ (LinearMap.ker (π c)).comap L := fun c a m => (k c _).2 fun i l => by
    rw [k] at m
    change _ ∣ D a i l
    simp only [hD, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, nsmul_eq_mul, mul_assoc]
    refine dvd_sub (dvd_sub (dvd_sub (Finset.dvd_sum fun _ _ => (m _ _).mul_left _) (Finset.dvd_sum fun _ _ => (m _ _).mul_right _)) (Dvd.dvd.mul_left (X_pow_dvd_iff.2 ?_) _)) (Finset.dvd_sum fun _ _ => (m _ _).mul_left _)
    rintro (_ | n) o
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, X_pow_dvd_iff.1 (m i l) _ o, zero_mul]
  have pw : ∀ {G : Submodule C _}, G ≤ G.comap L → ∀ m, ∀ a ∈ G, (L ^ m) a ∈ G := fun g m _ a => Module.End.pow_apply_mem_of_forall_mem m g _ a
  let P := fun c v => v - E ∈ A ∧ ∃ m, (L ^ m) v ∈ LinearMap.ker (π c)
  have : ∀ c v, P c v → ∃ w, P (c + 1) w ∧ w - v ∈ LinearMap.ker (π c) := fun c v ⟨a, m, b⟩ => by
    obtain ⟨w, x, y⟩ := w2_st L (π (c + 1)) (st _) (G := LinearMap.ker (π c) ⊓ A.restrictScalars C) (fun a m => ⟨st c m.1, s a m.2⟩) (v := v) (m := m + 1)
      ⟨by rw [pow_succ']; exact st c b, by
        rw [pow_succ, Module.End.mul_apply, ← sub_add_cancel v E, map_add]
        exact pw (G := A.restrictScalars C) s m _ (add_mem (s _ a) e)⟩
    exact ⟨w, ⟨by simpa using A.add_mem x.2 a, y⟩, x.1⟩
  choose! f f1 f2 using this
  let v : ℕ → Matrix (Fin r) (Fin r) C⟦X⟧ := fun c => Nat.rec E f c
  have v1 : ∀ c, P c (v c) := fun c => c.rec ⟨by simp [v], 0, (k 0 _).2 (by simp)⟩ fun c => f1 c _
  have v2 : ∀ n c, n + 1 ≤ c → ∀ i l, coeff n (v c i l) = coeff n (v (n + 1) i l) := fun n c o i l => by
    induction c, o using Nat.le_induction with
    | base => rfl
    | succ c o h => exact (sub_eq_zero.1 ((map_sub ..).symm.trans (X_pow_dvd_iff.1 ((k c _).1 (f2 c _ (v1 c)) i l) n o))).trans h
  let ν : Matrix (Fin r) (Fin r) C⟦X⟧ := .of fun i l => mk fun n => coeff n (v (n + 1) i l)
  have v3 : ∀ c, ν - v c ∈ LinearMap.ker (π c) := fun c => (k c _).2 fun i l => X_pow_dvd_iff.2 fun n o => by simp [ν, v2 n c o]
  refine ⟨ν, (Submodule.Quotient.mk_eq_zero A).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.span {(X : C⟦X⟧)}) (Ideal.span_singleton_ne_top X_prime.not_unit)).le (Submodule.mem_iInf _ |>.2 fun c => ?_)), fun c => ?_⟩
  · choose u hu using (k c _).1 (v3 c)
    rw [← sub_add_sub_cancel ν (v c), Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero A).2 (v1 c).1, add_zero, show ν - v c = (X : C⟦X⟧) ^ c • Matrix.of u from Matrix.ext hu, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) c) trivial
  · obtain ⟨m, h⟩ := (v1 c).2
    have := add_mem (pw (st c) m _ (v3 c)) h
    rw [← map_add, sub_add_cancel, Module.End.pow_apply] at this
    exact ⟨m, (k c _).1 this⟩
theorem w2_of : W2 := w2_holds
end ProPGrothendieck.VirtuallySolubleAction
