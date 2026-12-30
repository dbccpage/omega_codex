import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdelicDimensionFormula

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finset
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (AA)
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] {Y Z : Fn k}
theorem mem_adelesOfDivisorSupField_zero_iff {α : AA k Y.F} : α ∈ adelesOfDivisorSupField 0 ↔ ∃ f, ∀ V : Place k Y.F, α.1 V - f ∈ V.1 := by
  have a (α : AA k Y.F) : α ∈ adelesOfDivisor 0 ↔ ∀ V : Place k Y.F, α.1 V ∈ V.1 := forall_congr' fun V => ⟨fun h => h.elim (fun e => e ▸ zero_mem _) (mem_iff_ord V _).2, fun h => .inr ((mem_iff_ord V _).1 h)⟩
  refine Submodule.mem_sup.trans ⟨?_, fun ⟨f, h⟩ => ⟨α - adeleDiagonal k f, (a _).2 h, _, ⟨f, rfl⟩, sub_add_cancel ..⟩⟩
  rintro ⟨β, h, _, ⟨f, rfl⟩, rfl⟩
  exact ⟨f, fun V => (congrArg (· ∈ V.1) (add_sub_cancel_right (β.1 V) f)).mpr ((a _).1 h V)⟩
def adelePullback (m : CurveMapWithPlaces k Z.F Y.F) : AA k Z.F →ₗ[k] AA k Y.F where
  toFun α := ⟨fun τ => m.ψ (α.1 (m.π τ)), (Set.Finite.biUnion α.2 fun V _ => finite_setOf_poles₃ (m.ψ (α.1 V))).subset fun τ o => Set.mem_biUnion (mt (m.ov τ _).2 o) o⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add m.ψ ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul m.ψ ..)
theorem adelePullback_sub_mem (m : CurveMapWithPlaces k Z.F Y.F) {α : AA k Z.F} {f} (h : ∀ V : Place k Z.F, α.1 V - f ∈ V.1) (τ) : (adelePullback m α).1 τ - m.ψ f ∈ τ.1 := (congrArg (· ∈ τ.1) (map_sub m.ψ ..)).mp ((m.ov τ _).2 (h _))
theorem mem_of_pow_sub_self_mem {F : Type} [Field F] (V : ValuationSubring F) {b : F} (h : b ^ p - b ∈ V) : b ∈ V := by
  rw [← V.valuation_le_one_iff, ← not_lt] at h ⊢
  intro o
  have : V.valuation b < V.valuation (b ^ p) := map_pow V.valuation b p ▸ lt_self_pow₀ o hp.out.one_lt
  exact h (V.valuation.map_sub_eq_of_lt_left this ▸ o.trans this)
omit [IsAlgClosed k] in
theorem finrank_add_finrank_quotient_le_finrank_quotient {A B C : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] (U : Submodule k B) (W : Submodule k C) [Module.Finite k A] [Module.Finite k (B ⧸ U)] [Module.Finite k (C ⧸ W)]
    (L : A →ₗ[k] C) (φ : B →ₗ[k] C) (T : C →ₗ[k] C) {l : k} (l0 : l ≠ 0) (a : ∀ α, φ α ∈ W ↔ α ∈ U) (b : ∀ α, T (φ α) = φ (l • α)) (c : ∀ α ∈ W, T α ∈ W) (d : ∀ x, L x ∈ W → x = 0) (e : ∀ x, T (L x) ∈ W) :
    Module.finrank k A + Module.finrank k (B ⧸ U) ≤ Module.finrank k (C ⧸ W) := by
  refine Module.finrank_prod.ge.trans (LinearMap.finrank_le_finrank_of_injective (f := (W.mkQ ∘ₗ L).coprod (U.mapQ W φ fun α => (a α).2)) ((injective_iff_map_eq_zero _).2 fun ⟨x, α⟩ o => ?_))
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ α
  replace o : L x + φ α ∈ W := (Submodule.Quotient.mk_eq_zero _).1 o
  have u := c _ o
  rw [map_add, b, map_smul, W.add_mem_iff_right (e x), W.smul_mem_iff l0] at u
  exact Prod.ext (d x ((W.add_mem_iff_left u).1 o)) ((Submodule.Quotient.mk_eq_zero _).2 ((a _).1 u))
variable [CharP Y.F p]
theorem wp_iff_mem_adelesOfDivisorSupField_zero {α : AA k Y.F} {f} (h : ∀ V : Place k Y.F, f - (α.1 V ^ p - α.1 V) ∈ V.1) : IsArtinSchreierValue p f ↔ α ∈ adelesOfDivisorSupField 0 := by
  refine ⟨fun ⟨b, e⟩ => mem_adelesOfDivisorSupField_zero_iff.2 ⟨b, fun V => mem_of_pow_sub_self_mem (p := p) _ ?_⟩, fun o => ?_⟩
  · convert neg_mem (h V) using 1
    rw [e, sub_pow_char]; ring
  obtain ⟨b, o⟩ := mem_adelesOfDivisorSupField_zero_iff.1 o
  obtain ⟨c, e⟩ := const_of_regular (k := k) (f := f - (b ^ p - b)) fun V => (mem_iff_ord V _).1 (by
    convert add_mem (h V) (sub_mem (pow_mem (o V) p) (o V)) using 1
    rw [sub_pow_char]; ring)
  obtain ⟨r, u⟩ := IsAlgClosed.exists_root (.X ^ p - .X - Polynomial.C c) fun z => hp.out.ne_zero (by
    rw [← FiniteField.X_pow_card_sub_X_natDegree_eq k hp.out.one_lt, ← Polynomial.natDegree_sub_C (a := c)]; exact Polynomial.natDegree_eq_of_degree_eq_some z)
  refine ⟨b + algebraMap k _ r, ?_⟩
  rw [show c = r ^ p - r by simpa [sub_eq_zero, eq_comm] using u, map_sub, map_pow] at e
  rw [add_pow_char]
  linear_combination e
theorem newUnramifiedClassRank_of_curvePullback (pb : CurvePullbackStatement) : NewUnramifiedClassRank := by
  intro p _ k _ _ _ Y _ _ _ Z φ γ l r g g' f hg hg' l0 γl fx fr h ip
  have : CharP Y.F p := charP_of_injective_algebraMap (algebraMap k Y.F).injective p
  obtain ⟨m, rfl⟩ := (pb k Z Y).1 φ
  choose u hu using exists_isUnif_thm (k := k) (F := Z.F)
  have su := ((pb k Z Y).2 m u hu).1
  choose n hn using fun j : ℕ => (pb k Y Y).1 (γ ^ j :)
  replace hn (j a) : (n j).ψ a = (γ ^ j) a := by rw [hn]; rfl
  have fj (j : ℕ) (b) : (γ ^ j) (m.ψ b) = m.ψ b := j.rec rfl fun j i => by rw [pow_succ, AlgEquiv.mul_apply, fx, i]
  obtain ⟨β, hb⟩ : ∃ β : _ → AA k Y.F, ∀ i (V : Place k Y.F), f i - ((β i).1 V ^ p - (β i).1 V) ∈ V.1 := by
    choose b hb using fun i => (h i).2
    exact ⟨fun i => ⟨b i, (finite_setOf_poles₃ (f i)).subset fun V o u => o (mem_of_pow_sub_self_mem (p := p) _ (by simpa using sub_mem u (hb i V)))⟩, hb⟩
  obtain ⟨T, eT⟩ : ∃ T : _ →ₗ[k] _, ∀ α, T α = ∑ j ∈ range l, adelePullback (n j) α := ⟨_, LinearMap.sum_apply _ _⟩
  have hT (α τ) : (T α).1 τ = ∑ j ∈ range l, (adelePullback (n j) α).1 τ := by rw [eT, Submodule.coe_sum, Finset.sum_apply]
  have t0 (α f) (o : ∀ V : Place k Y.F, α.1 V - f ∈ V.1) (τ) : (T α).1 τ - ∑ j ∈ range l, (γ ^ j) f ∈ τ.1 := by
    rw [hT, ← sum_sub_distrib]; exact sum_mem fun j _ => hn j f ▸ adelePullback_sub_mem _ o τ
  have t1 (α) : T (adelePullback m α) = adelePullback m ((l : k) • α) := by
    rw [map_smul, eT, sum_congr rfl (g := fun _ => adelePullback m α) fun j _ => Subtype.ext (funext fun τ => ?_), sum_const, card_range, Nat.cast_smul_eq_nsmul]
    have : m.π ((n j).π τ) = m.π τ := Subtype.ext (ValuationSubring.ext _ _ fun a => by rw [← m.ov, ← (n j).ov, hn, fj, m.ov])
    exact ((hn ..).trans (fj ..)).trans (congrArg (fun V => m.ψ (α.1 V)) this)
  have t2 (i) : T (β i) ∈ adelesOfDivisorSupField 0 := (wp_iff_mem_adelesOfDivisorSupField_zero fun τ => by
    rw [hT, sum_pow_char, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_mem fun j _ => by have := ((n j).ov τ _).2 (hb i _); rwa [map_sub, map_sub, map_pow, hn] at this).1 (h i).1
  have t3 (α) (o : α ∈ adelesOfDivisorSupField 0) : T α ∈ adelesOfDivisorSupField 0 := let ⟨_, e⟩ := mem_adelesOfDivisorSupField_zero_iff.1 o; mem_adelesOfDivisorSupField_zero_iff.2 ⟨_, t0 _ _ e⟩
  have i1 (α) (o : adelePullback m α ∈ adelesOfDivisorSupField 0) : α ∈ adelesOfDivisorSupField 0 := by
    obtain ⟨a, e⟩ := mem_adelesOfDivisorSupField_zero_iff.1 o
    obtain ⟨c, hc⟩ := fr (∑ j ∈ range l, (γ ^ j) a) (by
      have := (sum_range_succ (fun j => (γ ^ j) a) l).symm.trans (sum_range_succ' ..)
      simpa [γl, pow_succ', map_sum] using this.symm)
    refine (Submodule.smul_mem_iff _ l0).1 (mem_adelesOfDivisorSupField_zero_iff.2 ⟨c, su.forall.2 fun τ => (m.ov τ _).1 ?_⟩)
    have := t0 _ _ e τ
    rw [t1, ← hc] at this
    rwa [map_sub]
  obtain ⟨L, eL⟩ : ∃ L : (Fin r → k) →ₗ[k] _, ∀ c, L c = ∑ i, c i • β i := ⟨_, Fintype.linearCombination_apply k β⟩
  have hL (c V) : (L c).1 V = ∑ i, algebraMap k _ (c i) * (β i).1 V := by
    rw [eL, Submodule.coe_sum, Finset.sum_apply]; exact sum_congr rfl fun i _ => Algebra.smul_def ..
  have i2 := eq_zero_of_no_prime_field_relation (frobenius k p) (fun _ => id) ((adelesOfDivisorSupField 0).comap L) (fun c o => let ⟨a, e⟩ := mem_adelesOfDivisorSupField_zero_iff.1 o; mem_adelesOfDivisorSupField_zero_iff.2 ⟨a ^ p - ∑ i, algebraMap k _ (c i ^ p) * f i, fun V => by
      convert add_mem (pow_mem (e V) p) (sum_mem fun i (_ : i ∈ univ) => mul_mem (V.2.1 (c i ^ p)) (hb i V)) using 1
      simp only [hL, sub_pow_char, sum_pow_char, mul_pow, mul_sub, sum_sub_distrib, map_pow, Function.comp, frobenius_def]; ring⟩)
    fun c o => ip c ((wp_iff_mem_adelesOfDivisorSupField_zero fun V => by
      convert sum_mem fun i (_ : i ∈ univ) => mul_mem (natCast_mem V.1 (c i)) (hb i V) using 1
      simp only [hL, ← frobenius_def, map_sum, map_mul, map_natCast, mul_sub, sum_sub_distrib]).2 o)
  obtain ⟨_, d1⟩ := finrank_adele_quotient_eq hg 0
  obtain ⟨_, d2⟩ := finrank_adele_quotient_eq hg' 0
  have := finrank_add_finrank_quotient_le_finrank_quotient _ _ L (adelePullback m) T l0 (fun α => ⟨i1 α, fun o => let ⟨_, e⟩ := mem_adelesOfDivisorSupField_zero_iff.1 o; mem_adelesOfDivisorSupField_zero_iff.2 ⟨_, adelePullback_sub_mem m e⟩⟩) t1 t3 i2 fun c => by
    rw [eL, map_sum]
    exact sum_mem fun i _ => (map_smul T (c i) (β i)).symm ▸ Submodule.smul_mem _ _ (t2 i)
  rw [riemannRochDim_zero, deg_zero] at d1 d2
  rw [Module.finrank_fin_fun] at this
  omega
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
