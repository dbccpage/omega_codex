import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open NumberField IsDedekindDomain RamanujanSelberg RamanujanBound.Statement Matrix

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.SatakeParameters

section
variable {H : Type} [Group H] (K : Subgroup H) (t : H)

theorem mem_orb (q : H ⧸ K) : q ∈ MulAction.orbit K (QuotientGroup.mk t : H ⧸ K) ↔ ∃ k ∈ K, q = QuotientGroup.mk (k * t) :=
  ⟨fun ⟨k, e⟩ => ⟨k, k.2, e.symm⟩, fun ⟨k, h, e⟩ => ⟨⟨k, h⟩, e.symm⟩⟩

theorem mk_eq (a b : H) : (∃ k ∈ K, a = b * k) ↔ (QuotientGroup.mk b : H ⧸ K) = QuotientGroup.mk a := by
  rw [QuotientGroup.eq]
  exact ⟨fun ⟨k, h, e⟩ => by rwa [e, inv_mul_cancel_left], fun h => ⟨_, h, (mul_inv_cancel_left _ _).symm⟩⟩

theorem reps_grp {r : ℕ} (y : Fin r → H) : ((∀ i, ∃ k ∈ K, ∃ k' ∈ K, y i = k * t * k') ∧
    ∀ k ∈ K, ∃ i, (∃ k' ∈ K, k * t = y i * k') ∧ ∀ j, (∃ k' ∈ K, k * t = y j * k') → j = i) ↔
    (Function.Injective fun i => (QuotientGroup.mk (y i) : H ⧸ K)) ∧
      Set.range (fun i => (QuotientGroup.mk (y i) : H ⧸ K)) = MulAction.orbit K (QuotientGroup.mk t : H ⧸ K) := by
  simp only [mk_eq, Set.ext_iff, mem_orb, Set.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b e => ?_, fun q => ⟨?_, ?_⟩⟩
    · obtain ⟨k, hk, e'⟩ := h1 b
      obtain ⟨i, -, u⟩ := h2 k hk
      exact (u a (e.trans e'.symm)).trans (u b e'.symm).symm
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk, e'⟩ := h1 i
      exact ⟨k, hk, e'.symm⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, e, -⟩ := h2 k hk
      exact ⟨i, e⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · obtain ⟨k, hk, e⟩ := (h2 _).1 ⟨i, rfl⟩
      exact ⟨k, hk, e.symm⟩
    · obtain ⟨i, e⟩ := (h2 _).2 ⟨k, hk, rfl⟩
      exact ⟨i, e, fun j e' => h1 (e'.trans e.symm)⟩

theorem sum_grp {r : ℕ} {y : Fin r → H} (h1 : Function.Injective fun i => (QuotientGroup.mk (y i) : H ⧸ K))
    (h2 : Set.range (fun i => (QuotientGroup.mk (y i) : H ⧸ K)) = MulAction.orbit K (QuotientGroup.mk t : H ⧸ K))
    {f : H → ℂ} (hf : ∀ a, ∀ k ∈ K, f (a * k) = f a) :
    ∑ᶠ x ∈ MulAction.orbit K (QuotientGroup.mk t : H ⧸ K), f x.out = ∑ i, f (y i) := by
  rw [← h2, finsum_mem_range h1, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (y i)
  rw [e, hf _ _ k.2]

theorem ex_grp (h : (MulAction.orbit K (QuotientGroup.mk t : H ⧸ K)).Finite) : ∃ (r : ℕ) (y : Fin r → H),
    (Function.Injective fun i => (QuotientGroup.mk (y i) : H ⧸ K)) ∧
      Set.range (fun i => (QuotientGroup.mk (y i) : H ⧸ K)) = MulAction.orbit K (QuotientGroup.mk t : H ⧸ K) := by
  obtain ⟨r, f, h1, h2⟩ := h.fin_param
  refine ⟨r, fun i => (f i).out, ?_⟩
  simp only [QuotientGroup.out_eq']
  exact ⟨h1, h2⟩
end

variable {E : Type} [Field E] [NumberField E] {n : ℕ} (v : Pl E)

theorem at_inj : Function.Injective (adeleAt v) := fun x y h => by
  classical
  have : (Pi.single v x : ∀ w : Pl E, w.adicCompletion E) v = (Pi.single v y : ∀ w : Pl E, w.adicCompletion E) v := by
    convert congrArg (fun a : Ad E => a.2.1 v) h using 1 <;> congr!
  simpa using this

def M (h : Matrix (Fin n) (Fin n) (v.adicCompletion E)) : Matrix (Fin n) (Fin n) (Ad E) := 1 + (h - 1).map (adeleAt v)

theorem M_val (h : GL (Fin n) (v.adicCompletion E)) : (matrixAt v h).val = M v h.val := rfl
theorem M_one : M v (1 : Matrix (Fin n) (Fin n) _) = 1 := by simp [M]
theorem M_mul (g h : Matrix (Fin n) (Fin n) (v.adicCompletion E)) : M v (g * h) = M v g * M v h := by
  have e : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
  simp only [M, e, Matrix.map_add _ (map_add _), Matrix.map_mul]
  noncomm_ring
theorem M_inj : Function.Injective (M v (n := n)) := fun _ _ h =>
  sub_left_injective (Matrix.map_injective (at_inj v) (add_left_cancel h))
theorem J_inj {g h : GL (Fin n) (v.adicCompletion E)} : (matrixAt v g).val = (matrixAt v h).val ↔ g = h :=
  ⟨fun e => Units.ext (M_inj v e), fun e => e ▸ rfl⟩

theorem subOneIntegralInFactor_iff (loc : St_loc) (k : Matrix (Fin n) (Fin n) (Ad E)) : SubOneIntegralInFactor (adeleAt v 1) k ↔
    ∃ m : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers E), k = M v (m.map (algebraMap _ _)) := by
  simp only [SubOneIntegralInFactor, (loc E v _).2.1]
  constructor
  · intro h
    choose y hy e using h
    refine ⟨1 + of fun a b => ⟨y a b, hy a b⟩, ?_⟩
    rw [M, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), add_sub_cancel_left]
    ext a b : 1
    exact (eq_add_of_add_neg_eq (e a b)).trans (add_comm _ _)
  · rintro ⟨m, rfl⟩ a b
    refine ⟨((m - 1) a b : v.adicCompletionIntegers E), Subtype.prop _, ?_⟩
    rw [M, ← Matrix.map_one (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E)) (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub _)]
    exact add_neg_cancel_comm _ _

theorem max_iff (loc : St_loc) (k : Matrix (Fin n) (Fin n) (Ad E)) : Max (adeleAt v 1) k ↔ ∃ h ∈ maximalCompact n v, k = (matrixAt v h).val := by
  constructor
  · rintro ⟨h1, _, h2, e⟩
    obtain ⟨m, rfl⟩ := (subOneIntegralInFactor_iff v loc _).1 h1
    obtain ⟨m', rfl⟩ := (subOneIntegralInFactor_iff v loc _).1 h2
    rw [mul_eq, diagonalMatrix_one, ← M_mul, ← Matrix.map_mul, ← M_one v, ← Matrix.map_one (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E)) (map_zero _) (map_one _)] at e
    have e' : m * m' = 1 := Matrix.map_injective Subtype.val_injective (M_inj v e)
    exact ⟨_, ⟨(IsUnit.of_mul_eq_one _ e').unit, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨(subOneIntegralInFactor_iff v loc _).2 ⟨u.val, rfl⟩, _, (subOneIntegralInFactor_iff v loc _).2 ⟨u⁻¹.val, rfl⟩, ?_⟩
    refine (mul_eq _ _).trans ((M_mul v (u.val.map (algebraMap _ _)) _).symm.trans ?_)
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), M_one, diagonalMatrix_one]

end GeneralLinearForms.RamanujanBridge.SatakeParameters
