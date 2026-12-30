import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.SecondReduction
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.LogarithmicDerivative
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InducedMonomialCharacters
open HE HR CosetSums InductionInGroup BrauerInductionTensorProduct FiniteQuotientRepresentations LogarithmicDerivative
variable {G k : Type} [Group G] [Finite G] [Field k] {H U V : Subgroup G} {y y' : G → k} {g : G} {d : ℕ}
def id (H U : Subgroup G) (y : G → k) (g : G) : k := cs H U fun x => zx U y (x⁻¹ * g * x)
omit [Finite G] in
theorem cg (h : ∀ x ∈ U, y x = y' x) : id H U y g = id H U y' g := cs_cg fun x _ => by
  unfold zx; split_ifs with e
  exacts [h _ e, rfl]
theorem sm {ι : Type} (S : Finset ι) (y : ι → G → k) : id H U (fun x => ∑ i ∈ S, y i x) g = ∑ i ∈ S, id H U (y i) g := by
  simp only [id, ← cs_sum]
  exact cs_cg fun x _ => by unfold zx; split_ifs <;> simp
theorem tr (h1 : V ≤ U) (h2 : U ≤ H) (e : ∀ g ∈ V, ∀ h ∈ V, y (h * g * h⁻¹) = y g) : id H U (id U V y) g = id H V y g := by
  rw [id, id, ← cs_tr h1 h2 fun x _ b _ hb => zx_conj_mul_right e g x hb]
  refine cs_cg fun x _ => ?_
  have : zx U (id U V y) (x⁻¹ * g * x) = id U V y (x⁻¹ * g * x) := by
    unfold zx; split_ifs with h
    · rfl
    refine (finsum_eq_zero_of_forall_eq_zero fun c => zx_of_not_mem fun q => h ((conj_mem_iff_of_mem_subgroup (U.inv_mem c.out.2)).1 ?_)).symm
    rw [inv_inv]; exact h1 q
  rw [this]
  exact cs_cg fun x' _ => congrArg (zx V y) (by group)
theorem top (e : ∀ g ∈ U, ∀ h ∈ U, y (h * g * h⁻¹) = y g) : Nat.card U * id ⊤ U y g = ∑ᶠ x, zx U y (x⁻¹ * g * x) := by
  have a : cs ⊤ ⊥ (fun x => zx U y (x⁻¹ * g * x)) = ∑ᶠ x, zx U y (x⁻¹ * g * x) :=
    finsum_eq_of_bijective (fun c => c.out.1) ⟨Subtype.val_injective.comp Quotient.out_injective, fun x =>
      ⟨_, out_mk (A := ⊤) (B := ⊥) (φ := fun x => x) (fun x _ b _ hb => by rw [Subgroup.mem_bot.1 hb, mul_one]) ⟨x, trivial⟩⟩⟩ fun _ => rfl
  rw [← a, ← cs_tr (C := U) bot_le le_top fun x _ b _ hb => by rw [Subgroup.mem_bot.1 hb, mul_one]]
  refine (cs_map (AddMonoidHom.mulLeft (Nat.card U : k))).trans (cs_cg fun x _ => ?_)
  rw [cs_cg fun b hb => zx_conj_mul_right e g x hb, cs_c]; simp
omit [Finite G] in
theorem cj {f : MatrixValuedFunction G k d} (hf : IsMultiplicativeOn₄ U f) : ∀ g ∈ U, ∀ h ∈ U, (f (h * g * h⁻¹)).trace = (f g).trace := fun g hg h hh => by
  rw [hf.2 _ (U.mul_mem hh hg) _ (U.inv_mem hh), Matrix.trace_mul_comm, ← hf.2 _ (U.inv_mem hh) _ (U.mul_mem hh hg), inv_mul_cancel_left]
omit [Finite G] in
theorem pw {f : MatrixValuedFunction G k d} (hf : IsMultiplicativeOn₄ U f) (hg : g ∈ U) (n : ℕ) : f (g ^ n) = f g ^ n := by
  induction n with
  | zero => simp [hf.1]
  | succ n ih => rw [pow_succ, pow_succ, hf.2 _ (U.pow_mem hg n) _ hg, ih]
theorem ld [IsAlgClosed k] [CharZero k] {f : MatrixValuedFunction G k d} (hf : IsMultiplicativeOn₄ U f) (g : H) :
    IsNegLogDerivative (ik U H (k1 f) g) (sr 1 fun j => id H U (fun x => (f x).trace) (g ^ j)) := by
  have := Fintype.ofFinite (H ⧸ U.subgroupOf H)
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (H ⧸ U.subgroupOf H))
  have h0 : ∀ c : H ⧸ U.subgroupOf H, 0 < Function.minimalPeriod (g • ·) c := fun c => NeZero.pos _
  rw [ik, finprod_eq_prod_of_fintype]
  refine Eq.mp (congrArg _ (Eq.symm ?_)) (isNegLogDerivative_prod _ _ _ fun (o : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (H ⧸ U.subgroupOf H)) _ =>
    isNegLogDerivative_expand_charpolyRev (Function.minimalPeriod (g • ·) o.out) (h0 o.out)
    (f (o.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) o.out * o.out.out : H)))
  ext j
  simp only [sr, map_sum, PowerSeries.coeff_mk]
  by_cases j0 : j = 0
  · simp [j0]
  simp only [j0, one_dvd, ne_eq, not_false_iff, and_true, if_true, Nat.cast_one, one_mul, Nat.div_one]
  rw [id, cs, finsum_eq_sum_of_fintype, ← (Subgroup.quotientEquivSigmaZMod _ g).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o _ => ?_
  have r := (rp_orbit_out_minimalPeriod (U.subgroupOf H) g).2.2 o
  simp only [Subgroup.mem_subgroupOf] at r
  rw [Finset.sum_congr rfl (g := fun _ => zx U (fun x => (f x).trace) (o.out.out⁻¹ * g ^ j * o.out.out : H)) fun c _ => ?_,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  · split_ifs with e
    · rw [zx_of_mem ((r j).1 e), ← pw hf ((r _).1 dvd_rfl), ← Subgroup.coe_pow]
      congr 4
      conv_lhs => rw [← Nat.mul_div_cancel' e, pow_mul]
      simpa using (conj_pow (a := o.out.out⁻¹)).symm
    · rw [zx_of_not_mem (mt (r j).2 e), mul_zero]
  · rw [Subgroup.quotientEquivSigmaZMod_symm_apply, ← MulAction.Quotient.mk_smul_out,
      out_mk (φ := fun x => zx U (fun x => (f x).trace) (x⁻¹ * g ^ j * x)) fun x _ b _ hb => zx_conj_mul_right (cj hf) _ x hb]
    congr 1
    simp only [smul_eq_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, Subgroup.coe_pow]
    group
theorem uq {P : k[X]} {s t} (h : IsNegLogDerivative P s) (h' : IsNegLogDerivative P t) : s = t :=
  mul_left_cancel₀ (fun e => by have := h.1; simp [Polynomial.coe_eq_zero_iff.1 e] at this) (neg_injective (h.2.2.symm.trans h'.2.2))
theorem mon {l : ℕ} [Fact l.Prime] (hM : Monomiality) {n : ℕ} (E : Fin n → Subgroup G) (hE : ∀ i, Group.IsNilpotent (E i)) (d : Fin n → ℕ) (f : ∀ i, MatrixValuedFunction G (PadicAlgClosure₃ l) (d i))
    (hf : ∀ i, IsMultiplicativeOn₄ (E i) (f i)) : ∃ (ι : Type) (_ : Fintype ι) (U : ι → Subgroup G) (μ : ι → G → PadicAlgClosureIntegers₅ l), (∀ i, Group.IsNilpotent (U i) ∧ IsMultiplicativeOn₄ (U i) (o1 (μ i))) ∧
      ∀ g, ∑ i, id ⊤ (E i) (fun x => (f i x).trace) g = ∑ i, id ⊤ (U i) (fun x => (μ i x : PadicAlgClosure₃ l)) g := by
  choose m U χ e M b1 b2 using fun i => mo hM (SecondReduction.rg l) (N := ⊥) (H := E i) bot_le ⟨E i, _, .id _, hE i, by simp⟩
    ⟨hf i, fun g hg => by rw [Subgroup.mem_bot.1 hg, (hf i).1]⟩
  refine ⟨Σ i, Σ j, Fin (e i j), inferInstance, fun q => U q.1 q.2.1, fun q => χ q.1 q.2.1, fun q => ⟨?_, (b1 _ _).2.2.2.1.1⟩, fun g => ?_⟩
  · exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe (b1 _ _).2.1)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have c : ∀ j, ∀ g ∈ U i j, ∀ h ∈ U i j, (χ i j (h * g * h⁻¹) : PadicAlgClosure₃ l) = χ i j g := fun j g hg a ha => by
    have m := (isMultiplicativeOn_rankOne_iff.1 (b1 i j).2.2.2.1.1).2
    rw [m _ (mul_mem ha hg) _ (inv_mem ha), mul_comm, ← m _ (inv_mem ha) _ (mul_mem ha hg), inv_mul_cancel_left]
  simp only [← tr (y := fun x => (χ i _ x : PadicAlgClosure₃ l)) (b1 i _).2.1 le_top (c _)]
  rw [← sm]
  refine cg fun x hx => ?_
  have s1 : ∀ d (f : MatrixValuedFunction G (PadicAlgClosure₃ l) d), sc 1 f = f := fun d f => funext fun x => one_smul _ _
  have q := b2 i _ _ (hm_o1_one _) ⟨x, hx⟩
  simp only [k2_o1, s1] at q
  have q1 := isNegLogDerivative_expand_charpolyRev 1 le_rfl (f i x)
  rw [expand_one, show (f i x).charpolyRev = _ from q] at q1
  have q2 := congrArg (PowerSeries.coeff 1) (uq q1 (isNegLogDerivative_prod _ _ _ fun j _ => ld (hm_sc_algebraMap (b1 i j).2.2.2.1.1 (b1 i j).2.2.2.1.2.1) _))
  simp only [sr, map_sum, PowerSeries.coeff_mk, one_dvd, ne_eq, one_ne_zero, not_false_iff, and_true, if_true, Nat.cast_one, one_mul, Nat.div_one, pow_one] at q2
  rw [q2, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => Eq.trans (cg fun z hz => ?_) (sm (U := U i j) _ fun (_ : Fin (e i j)) x => (χ i j x : PadicAlgClosure₃ l))
  obtain ⟨-, -, a, b, -, -, c, e⟩ := (b1 i j).2.2.2.1
  have : b = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun q hq h => c q hq h (IsUnit.mk0 _ (by exact_mod_cast hq.ne_zero))
  have : M i j z = 1 := by simpa [this] using (e z hz).2
  simp [sc, this, mul_comm]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InducedMonomialCharacters
