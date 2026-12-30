import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.FrobeniusFixedPoints
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Existence
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.PlaceDegreeDivides
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

theorem exists_char_sum_trace_eq_ite (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : ∃ χ : AddChar k HR.Qb, ∀ (F : Type) [Field F] [Fintype F] (c : F →+* k) (N : ℕ) (y : F),
    Nat.card F = p ^ N → ∑ w : F, χ (∑ i ∈ Finset.range N, (c y * c w) ^ p ^ i) = if y = 0 then ((p ^ N : ℕ) : HR.Qb) else 0 := by
  have hp : p.Prime := Fact.out
  let _ := ZMod.algebra k p
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap (ZMod p) k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap (ZMod p) k).injective)
  have : NeZero (p : HR.Qb) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot HR.Qb p
  refine ⟨(AddChar.zmodChar p hζ.pow_eq_one).compAddMonoidHom φ.toAddMonoidHom, fun F _ _ c N y h => ?_⟩
  have : CharP F p := c.charP c.injective p
  let _ := ZMod.algebra F p
  have hN : Module.finrank (ZMod p) F = N := Nat.pow_right_injective hp.two_le (by
    simp only [← h, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod])
  let ψ := (AddChar.zmodChar p hζ.pow_eq_one).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have e : ∀ w : F, φ (∑ i ∈ Finset.range N, (c y * c w) ^ p ^ i) = Algebra.trace (ZMod p) F (w * y) := fun w => by
    have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F (w * y)
    rw [hN, Nat.card_zmod] at h1
    simp only [← map_mul, ← map_pow c, ← map_sum c, mul_comm y, ← h1]
    rw [← c.comp_apply, Subsingleton.elim (c.comp _) (algebraMap (ZMod p) k)]
    exact LinearMap.congr_fun hφ _
  have h2 : ψ ≠ 1 := fun q => by
    obtain ⟨w, hw⟩ := Algebra.trace_surjective (ZMod p) F 1
    have h3 : ψ w = 1 := by rw [q]; rfl
    have h4 := AddChar.zmodChar_apply' hζ.pow_eq_one 1
    rw [Nat.cast_one, ← hw, pow_one] at h4
    exact hζ.ne_one hp.one_lt (h4.symm.trans h3)
  have := AddChar.sum_mulShift y (AddChar.IsPrimitive.of_ne_one h2)
  rw [← Nat.card_eq_fintype_card, h] at this
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, e]
  refine Eq.trans this ?_
  split_ifs <;> simp

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} {σ τ : Type}
theorem iff_exists_isTermSum_one_on_fixed {h} : R0 C σ h ↔ ∃ g, IsTermSum C 1 σ g ∧ ∀ n, 1 ≤ n → ∀ x, (∀ i, Fx C n (x i)) → h n x = g n x :=
  ⟨fun ⟨L, a⟩ => ⟨_, ⟨L, fun _ _ _ _ => rfl⟩, a⟩, fun ⟨_, ⟨L, a⟩, b⟩ => ⟨L, fun n hn x hx => (b n hn x hx).trans (a n hn (one_dvd n) x)⟩⟩

theorem charP_closure_and_one_le_degree (h : IsAdmissibleCurveCoordinates C ka S) : CharP (Cl K) C.p ∧ 1 ≤ C.f := by
  obtain ⟨i1, i2, hf⟩ := DegreeCharacterDensity.chr h
  exact ⟨charP_of_injective_algebraMap (algebraMap K (Cl K)).injective _, hf⟩

theorem termSum_indicator_zero (h : IsAdmissibleCurveCoordinates C ka S) : R0 C Unit fun _ x => if x () = 0 then 1 else 0 := by
  obtain ⟨_, hf⟩ := charP_closure_and_one_le_degree h
  have := h.2.2.1
  obtain ⟨χ, hχ⟩ := exists_char_sum_trace_eq_ite C.p (Cl K)
  have q0 : ((C.p ^ C.f : ℕ) : HR.Qb) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ h.1.ne_zero)
  refine iff_exists_isTermSum_one_on_fixed.2 ⟨_, isTermSum_of_eq_mul_fixedPointSum (μ := Unit) hf (one_mem _) (Units.mk0 _ q0)⁻¹
    ⟨[(χ.compAddMonoidHom WittVector.constantCoeff.toAddMonoidHom, X (Sum.inl ()) * X (Sum.inr ()))], ?_, fun _ _ => rfl⟩ fun _ _ _ _ => rfl, fun n hn x hx => ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨⟨1, fun w => ?_⟩, (fx_coeff_iff_map_iterateFrobenius_eq _).2 (by simp)⟩
    rw [AddChar.compAddMonoidHom_apply, map_nsmul, pow_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
  obtain ⟨Y, hY, rfl, ⟨ι⟩⟩ := exists_constantExtension_of_degree h.2.2.2.1 hn
  have := hY.1
  have := Fintype.ofFinite Y.kb
  have hm : ∀ w, Fx C Y.n w ↔ ∃ c, cv Y ι c = w := fun w => (Set.ext_iff.1 (range_cv_eq_fx h hY ι) w).symm
  obtain ⟨y, hy⟩ := (hm _).1 (hx ())
  have e := hχ Y.kb ((ι : Y.L →+* Cl K).comp (algebraMap _ _)) _ y (card_extended_constantField h hY)
  have e2 : ∀ G : (Unit → Cl K) → HR.Qb, FixedPointSum C Y.n Unit G = ∑ w : Y.kb, G fun _ => cv Y ι w := fun G => by
    refine (Finset.sum_bij (fun w _ _ => cv Y ι w) (fun w _ => ?_) (fun a _ b _ q => constantEmbedding_injective₂ ι (congrFun q ())) (fun z hz => ?_) fun _ _ => rfl).symm
    · simp only [Fintype.mem_piFinset, mem_frobeniusFixedPoints_iff hf hn, hm]; exact fun _ => ⟨_, rfl⟩
    · simp only [Fintype.mem_piFinset, mem_frobeniusFixedPoints_iff hf hn, hm] at hz
      obtain ⟨w, hw⟩ := hz ()
      exact ⟨w, Finset.mem_univ _, funext fun _ => hw⟩
  simp only [e2, List.map_singleton, List.prod_singleton, AddChar.compAddMonoidHom_apply, map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, ← hy,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  erw [e]
  simp only [cv, map_eq_zero]
  split_ifs
  · rw [pow_mul, Nat.cast_pow _ Y.n, Nat.div_one, one_mul, ← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q0, one_pow]
  · simp

theorem character_sum_closure_holds : FreeVariableSumClosure := by
  intro ka K _ _ _ C _ S T ok _
  obtain ⟨_, hf⟩ := charP_closure_and_one_le_degree ok
  have mul : ∀ (σ : Type) h h', R0 C σ h → R0 C σ h' → R0 C σ (h + h') ∧ R0 C σ (h * h') := fun σ h h' => by
    simp only [iff_exists_isTermSum_one_on_fixed]
    exact fun ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨⟨_, isTermSum_add a a', fun n hn x hx => congrArg₂ (· + ·) (b n hn x hx) (b' n hn x hx)⟩,
      ⟨_, isTermSum_mul hf a a', fun n hn x hx => congrArg₂ (· * ·) (b n hn x hx) (b' n hn x hx)⟩⟩
  have cst : ∀ (σ : Type) a (g : HR.Qbˣ), Cyc a → R0 C σ fun n _ => a * (g : HR.Qb) ^ n := fun σ a g ha =>
    iff_exists_isTermSum_one_on_fixed.2 ⟨_, isTermSum_const_mul_pow hf ha g, fun n _ _ _ => by rw [Nat.div_one]⟩
  have sub : ∀ (σ τ : Type) (f : τ → MvPolynomial σ (Cl K)), (∀ i, HasFrobeniusFixedCoeffs C (f i)) → ∀ h, R0 C τ h → R0 C σ fun n x => h n fun i => MvPolynomial.eval x (f i) := fun σ τ f hq h => by
    simp only [iff_exists_isTermSum_one_on_fixed]
    exact fun ⟨g, a, b⟩ => ⟨_, isTermSum_comp_eval hf a f hq, fun n hn x hx => b n hn _ fun i => frobeniusFixed_eval (fun u => frobeniusFixed_of_dvd (one_dvd n) (hq i u)) hx⟩
  refine ⟨fun s h h' ⟨L, a⟩ b => ⟨L, fun n hn _ x hx => (b n x).trans (a n hn _ fun u => (hx u.1).2 u.2)⟩,
    fun σ τ _ => ⟨mul σ, cst σ, fun f hq => ⟨?_, sub σ τ f hq⟩, fun h => ?_⟩⟩
  · suffices ∀ s : Finset τ, R0 C σ fun _ x => if ∀ i ∈ s, MvPolynomial.eval x (f i) = 0 then 1 else 0 by simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using cst σ 1 1 (one_mem _)
    | insert i s _ ih =>
      refine (mul σ _ _ (sub σ Unit (fun _ => f i) (fun _ => hq i) _ (termSum_indicator_zero ok)) ih).2.imp fun L a n hn x hx => Eq.trans ?_ (a n hn x hx)
      simp only [Finset.forall_mem_insert, Pi.mul_apply, ite_and, ite_mul, one_mul, zero_mul]
  · simp only [iff_exists_isTermSum_one_on_fixed]
    refine fun ⟨g, a, b⟩ => ⟨_, isTermSum_fixedPointSum hf a, fun n hn x hx => ?_⟩
    rw [← finsum_fixed_eq_fixedPointSum hf hn]
    exact finsum_congr fun z => finsum_congr fun hz => b n hn _ (Sum.rec hx hz)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
