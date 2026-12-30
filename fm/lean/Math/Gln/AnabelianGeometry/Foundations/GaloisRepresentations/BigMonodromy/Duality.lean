import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.VariableExtension
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Basic
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.DualExistence
open HE TestFunctionExceptionalSet TestFunctionFixedPoints TestFunctionIndependence TestFunctionOrthogonality ComplexPowerSumRoots ArtinSchreierMonodromy LocalSystemNormalization VariableExtension LocalSystemEquidistribution WittVector
variable {l : ℕ} [Fact l.Prime] {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] [IsAlgClosure ka kb] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
variable (C) in
def IsAddCharWithWittLift (ψ : AddChar (Cl K) HR.Qb) (χ : AddChar (WittVector C.p (Cl K)) HR.Qb) : Prop := ψ 1 ≠ 1 ∧ (∀ w, χ ((C.p ^ 2) • w) = 1) ∧
  (∀ N x, χ (∑ i ∈ Finset.range N, teichmuller C.p (x ^ C.p ^ i)) = ψ (Tr C N x)) ∧ ∀ (Φ : Subfield (Cl K)) [Fintype Φ] N, 1 ≤ N → Fintype.card Φ = C.p ^ N → ∀ a : Φ,
    ∑ x : Φ, ψ (Tr C N (x * a : Φ)) = if a = 0 then (C.p : HR.Qb) ^ N else 0
def vl (ψ : AddChar (Cl K) HR.Qb) (χ : AddChar (WittVector C.p (Cl K)) HR.Qb) {D : ℕ} (u : Fin D → MvPolynomial (Fin C.m) ka) (u₀ v : MvPolynomial (Fin C.m) ka) (g : Fin D → Cl K) (n : ℕ) (x : ClosureCoordinateTuple C) : HR.Qb :=
  χ (∑ i ∈ Finset.range (C.f * n), teichmuller C.p ((aeval x u₀ / aeval x v) ^ C.p ^ i)) * ψ (Tr C (C.f * n) (TestFunctionValue u v g x))
variable (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
include h
theorem ps_ex : ∃ ψ χ, IsAddCharWithWittLift C ψ χ := by
  have := cK h
  have := cp (p := C.p) (K := K)
  obtain ⟨χ, hχ, h1⟩ := exists_char (p := C.p) (Cl K) HR.Qb
  let ψ : AddChar (Cl K) HR.Qb := ⟨fun x => χ (C.p * teichmuller C.p x), by simp, fun x y => by
    rw [← AddChar.map_add_eq_mul, ← mul_add]; exact congr_p hχ (by simp [add_coeff_zero])⟩
  have e : ∀ N (x : Cl K), χ (C.p * ∑ i ∈ Finset.range N, teichmuller C.p (x ^ C.p ^ i)) = ψ (Tr C N x) := fun N x => congr_p hχ (by rw [← constantCoeff_apply, map_sum]; rfl)
  refine ⟨ψ, χ.mulShift C.p, by simpa [ψ] using h1, fun w => by rw [AddChar.mulShift_apply, mul_smul_comm]; exact sq_smul hχ _, e, fun Φ _ N hN hc a => ?_⟩
  simp only [← e]; exact orth hχ h1 Φ hN hc a
variable {ψ : AddChar (Cl K) HR.Qb} {χ₁ χ : AddChar (WittVector C.p (Cl K)) HR.Qb} (hψ : IsAddCharWithWittLift C ψ χ₁) (hχ : ∀ w ∈ J C.p (Cl K), χ w = 1)
  {D : ℕ} (u : Fin D → MvPolynomial (Fin C.m) ka) (u₀ v : MvPolynomial (Fin C.m) ka) (hc : Cut C S v)
omit h [Fact C.p.Prime] in
include hc in
theorem v_ne {n z} (hz : z ∈ RationalChartPoints C S n) : aeval z v ≠ 0 := by
  obtain ⟨⟨s, h1, h2⟩, -⟩ := hz
  exact (hc s z h1).2 h2
include hψ hχ hc
theorem testFunction_value_representable {e : ℕ} (g : Fin D → Cl K) (hg : ∀ i, Fx C e (g i)) : IsFiniteSumOfTermsOnPoints C S e 1 fun n x => vl ψ χ u u₀ v g n (x 0) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  have hq : ((C.p : HR.Qb) ^ (C.f * e)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 h.1.ne_zero)
  let ι : Fin C.m → (Fin 1 × Fin C.m) ⊕ Fin 2 := fun i => Sum.inl (0, i)
  let T : Term C e (Fin 1 × Fin C.m) :=
    { a := 1, ga := (Units.mk0 _ hq)⁻¹, M := 2
      L := [(χ₁, MvPolynomial.map (algebraMap ka _) (X (Sum.inr 0) * (X (Sum.inr 1) * rename ι v - 1))),
        (χ, MvPolynomial.map (algebraMap ka _) (rename ι u₀ * X (Sum.inr 1))),
        (χ₁, ∑ i, g i • MvPolynomial.map (algebraMap ka _) (rename ι (u i) * X (Sum.inr 1)))]
      ha := Subring.one_mem _
      hL := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, MvPolynomial.coeff_map, coeff_sum, coeff_smul]
        refine ⟨⟨⟨2, hψ.2.1⟩, fun _ => Fx_algebraMap h _ _⟩, ⟨⟨2, sq_smul hχ⟩, fun _ => Fx_algebraMap h _ _⟩, ⟨2, hψ.2.1⟩, fun m => ?_⟩
        rw [Fx, sum_pow_char_pow]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_pow, hg i, Fx_algebraMap h] }
  refine ⟨[T], fun n hn hd x hx => ?_⟩
  obtain ⟨Φ, _, hΦ, hcard⟩ := fld h hn
  have hs : ∀ G : (Fin 2 → Cl K) → HR.Qb, ∑ᶠ (z : Fin 2 → Cl K) (_ : ∀ i, Fx C n (z i)), G z = ∑ w : Φ, ∑ y : Φ, G ![y, w] := by
    intro G
    rw [← Fintype.sum_prod_type', ← finsum_eq_sum_of_fintype, ← finsum_mem_univ (fun x : Φ × Φ => G ![x.2, x.1])]
    refine (finsum_mem_eq_of_bijOn (g := G) (t := {z | ∀ i, Fx C n (z i)}) (fun x : Φ × Φ => ![x.2.1, x.1.1]) ⟨fun x _ i => ?_, fun x _ y _ e => ?_, fun z hz => ?_⟩ fun _ _ => rfl).symm
    · fin_cases i
      · exact (hΦ _).1 x.2.2
      · exact (hΦ _).1 x.1.2
    · exact Prod.ext (Subtype.ext (congrFun e 1)) (Subtype.ext (congrFun e 0))
    · exact ⟨(⟨z 1, (hΦ _).2 (hz 1)⟩, ⟨z 0, (hΦ _).2 (hz 0)⟩), trivial, by ext i; fin_cases i <;> rfl⟩
  let v' : Φ := ⟨aeval (x 0) v, (hΦ _).2 (fixed_aeval_of_fixed h (hx 0).2 v)⟩
  have hv' : v' ≠ 0 := fun e => v_ne v hc (hx 0) (congrArg Subtype.val e)
  have he : ∀ z : Fin 2 → Cl K, Sum.elim (fun u : Fin 1 × Fin C.m => x u.1 u.2) z ∘ ι = x 0 := fun _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Term.val, T, List.prod_cons, List.prod_nil, mul_one, eval_sum, smul_eval, eval_map, ← aeval_def, one_mul, hψ.2.2.1]
  rw [hs]
  have e1 : ∀ y w : Φ, aeval (Sum.elim (fun u : Fin 1 × Fin C.m => x u.1 u.2) ![y.1, w.1]) (X (Sum.inr 0) * (X (Sum.inr 1) * rename ι v - 1)) = ((y * (w * v' - 1) : Φ) : Cl K) := by
    intro y w; simp [aeval_rename, he, v']
  have e2 : ∀ (y w : Φ) (u : MvPolynomial (Fin C.m) ka), aeval (Sum.elim (fun u : Fin 1 × Fin C.m => x u.1 u.2) ![y.1, w.1]) (rename ι u * X (Sum.inr 1)) = aeval (x 0) u * w := by
    intro y w u; simp [aeval_rename, he]
  simp only [e1, e2, ← mul_assoc (g _), ← Finset.sum_mul, hψ.2.2.2 Φ _ (Nat.mul_pos (f_pos h) hn) hcard]
  rw [Finset.sum_eq_single v'⁻¹, if_pos (by simp [hv']), ← mul_assoc, vl, TestFunctionValue, div_eq_mul_inv, div_eq_mul_inv]
  · have : (((Units.mk0 _ hq)⁻¹ : HR.Qbˣ) : HR.Qb) ^ (n / e) * (C.p : HR.Qb) ^ (C.f * n) = 1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd, ← mul_assoc C.f, pow_mul _ _ (n / e), Nat.mul_div_cancel' hd, ← mul_pow]
      simp [hq]
    rw [this, one_mul]; rfl
  · intro w _ hw
    rw [if_neg fun e => hw (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 e)), zero_mul]
  · simp
include hl in
theorem rrs (hp : Pts) (hN : Nrm) (hL : Lin) (hPu : Pull) (hD : EquidistributionPlaceCorrespondence) (hAr : TeichmullerTraceCharacters) (hR : RPush) (hA : PointsAndPlaces l ka C S) (j : kb →ₐ[ka] Cl K) (hj : ∀ n, 1 ≤ n → ∀ x, Fx C n x → ∃ y, j y = x)
    (jq : HR.Qb →+* PadicAlgCl l) (W : Sys C l S) (h1 : W.c = 1) (hW : W.Pure) :
    IsGenericallySystemCombination ka ⊥ fun n (g : Fin D → kb) => ∑ᶠ x ∈ RationalChartPoints C S n, W.tr n x * jq (vl ψ χ u u₀ v (j ∘ g) n x) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  have hb : Base ka kb l := base h hl
  have := op_fin (Fin D) (C.m + 1)
  obtain ⟨a, b, H⟩ := ext_ex (Fin D) (C.m + 1)
  have fx : ∀ n (x : kb), Fx C n (j x) ↔ x ^ Nat.card ka ^ n = x := fun n x => by rw [Fx, ← map_pow, (show Function.Injective j from j.injective).eq_iff, h.2.1, pow_mul]
  let Φ : ℕ → Finset kb := fun n => if hn : 1 ≤ n then ((finite_setOf_fixed_of_one_le h hn).preimage j.injective.injOn).toFinset else ∅
  have hΦ : ∀ n, 1 ≤ n → ∀ x, x ∈ Φ n ↔ Fx C n (j x) := fun n hn x => by simp [Φ, hn]
  let cv : AddChar (WittVector C.p (Cl K)) HR.Qb → AddChar (WittVector C.p kb) (PadicAlgCl l) := fun χ => jq.toMonoidHom.compAddChar (χ.compAddMonoidHom (WittVector.map j.toRingHom).toAddMonoidHom)
  have hcv : ∀ χ w, cv χ w = jq (χ (WittVector.map j.toRingHom w)) := fun _ _ => rfl
  have r1 := hAr ka kb (IteratedOptionVariables (Fin D) (C.m + 1)) l C.p C.f ⊥ [(cv χ, rename (a ∘ Fin.succ) u₀ * X (a 0)), (cv χ₁, (∑ i, X (b i) * rename (a ∘ Fin.succ) (u i)) * X (a 0))] hb h.2.1 (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, hcv, map_nsmul]
    exact ⟨⟨2, fun w => by rw [sq_smul hχ, map_one]⟩, 2, fun w => by rw [hψ.2.1, map_one]⟩)
  have r2 := ((hR ka kb _ l ⊥ hb).2 _ _ 1 1 (rr0 h hl hp hN hL hPu hD hA j hc W h1 hW (a ∘ Fin.succ) (a 0)) r1 one_ne_zero isAlgebraic_one).2.1
  refine rationalRep_congr_on_fixed_points (push hR hb Φ (fun n hn x => (hΦ n hn x).trans (fx n x)) _ _ r2) fun n hn g _ => ?_
  have e1 : ∀ (t : Fin (C.m + 1) → kb) s, VariableExtension.ext g _ t (a s) = t s := fun t s => congrFun (H _ g t).1 s
  have e2 : ∀ (t : Fin (C.m + 1) → kb) s, VariableExtension.ext g _ t (b s) = g s := fun t s => congrFun (H _ g t).2 s
  simp only [Pi.mul_apply, ite_mul, zero_mul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul (aeval _), map_sum (aeval _), aeval_rename, aeval_X, Function.comp_def, e1, e2]
  rw [← Finset.sum_filter, ← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn (fun (t : Fin (C.m + 1) → Φ n) k => j (t k.succ)) ⟨fun t ht => (Finset.mem_filter.1 ht).2.1, fun t ht t' ht' e => ?_, fun x hx => ?_⟩ fun t ht => ?_).symm
  · have e' : (fun k : Fin C.m => (t k.succ).1) = fun k => (t' k.succ).1 := funext fun k => j.injective (congrFun e k)
    ext s
    cases s using Fin.cases with
    | zero => rw [eq_inv_of_mul_eq_one_left (Finset.mem_filter.1 ht).2.2, eq_inv_of_mul_eq_one_left (Finset.mem_filter.1 ht').2.2, e']
    | succ s => exact congrFun e' s
  · choose y hy using fun k => hj n hn _ (hx.2 k)
    obtain rfl : x = fun k => j (y k) := (funext hy).symm
    have v0 := v_ne v hc hx
    have v1 := fixed_aeval_of_fixed h hx.2 v
    rw [← comp_aeval_apply _ j] at v0 v1
    exact ⟨Fin.cons ⟨(aeval y v)⁻¹, (hΦ n hn _).2 (by rw [Fx, map_inv₀, inv_pow, v1])⟩ fun k => ⟨y k, (hΦ n hn _).2 (hx.2 k)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, inv_mul_cancel₀ fun e => v0 ((congrArg j e).trans (map_zero j))⟩, rfl⟩
  · rw [eq_inv_of_mul_eq_one_left (Finset.mem_filter.1 ht).2.2, vl, ← hψ.2.2.1, map_mul, hcv, hcv]
    simp only [map_sum, map_teichmuller, TestFunctionValue, ← comp_aeval_apply _ j, div_eq_mul_inv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow j, map_mul j, map_inv₀]
omit hψ hχ hc h in
theorem ind_pure (hA : PointsAndPlaces l ka C S) {T W : Sys C l S} (hT : T.Pure) (h1 : W.c = 1) (hW : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, W.tr n z = ∑ i ∈ Finset.range T.c, T.tr n (th C i z)) : W.Pure := by
  intro io n z hz a ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ev_zero'] at ha
  have hn' := Nat.mul_pos hn T.hc
  have hz' := ((hA.1 n hn).2 z hz).2.1 T.c
  have w := ((hA.2.2.2.2 W).1 _ hn' z hz').1 (h1 ▸ one_dvd _)
  have t := fun i => ((hA.2.2.2.2 T).1 _ hn' _ (th_mem hA hn' hz' i)).1 (dvd_mul_left _ _)
  have := (localSystem_roots_holds _ (W.ev (n * T.c) z) (∑ i ∈ Finset.range T.c, T.ev (n * T.c) (th C i z)) w.2.1 (by simpa using fun i _ => (t i).2.1)).2 1 fun m hm => by
    rw [← w.2.2.2 m hm, ← Sys.tr, hW _ (Nat.mul_pos hn' hm) z (((hA.1 _ hn').2 z hz').2.1 m)]
    simp only [Sys.tr, (t _).2.2.2 m hm]
    exact (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ m))) _ _).symm
  have h2 : a ^ T.c ∈ W.ev (n * T.c) z := by
    rw [(((hA.2.2.2.2 W).1 _ hn z hz).1 (h1 ▸ one_dvd _)).2.2.2 _ T.hc]; exact Multiset.mem_map_of_mem _ ha
  rw [this] at h2
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h2
  have := hT io _ _ (th_mem hA hn' hz' i) _ hi
  rw [map_pow, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt T.hc)).1 this
omit hψ hχ hc h [Fact C.p.Prime] in
theorem tr_inv {R R' : Sys C l S} (hR : R.Pure) (io : PadicAlgCl l →+* ℂ) {n z} (hz : z ∈ RationalChartPoints C S n) (e : R'.ev n z = (R.ev n z).map (·⁻¹)) : io (R'.tr n z) = (starRingEnd ℂ) (io (R.tr n z)) := by
  rw [Sys.tr, Sys.tr, e, map_multiset_sum, map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a ha => (map_inv₀ io a).trans (Complex.inv_eq_conj (hR io n z hz a ha)))
omit hψ hχ hc h [Fact C.p.Prime] in
theorem dual_ex (hM : Mrg l C S) (R : Sys C l S) : ∃ R' : Sys C l S, R'.c = R.c ∧ (R.Simple → R'.Simple) ∧ (R.Pure → R'.Pure) ∧ ∀ n, ∀ z ∈ RationalChartPoints C S n, R'.ev n z = (R.ev n z).map (·⁻¹) := by
  obtain ⟨R', h1, -, h2, -, h3⟩ := hM.2.2 R 1 S norm_one subset_rfl (-1)
  have : ∀ n, ∀ z ∈ RationalChartPoints C S n, R'.ev n z = (R.ev n z).map (·⁻¹) := fun n z hz => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ev_zero']
    · simpa using h3 n hn z hz
  refine ⟨R', h1, h2, fun hR io n z hz a ha => ?_, this⟩
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 (this n z hz ▸ ha)
  simp [hR io n z hz b hb]
omit hψ hχ hc [Fact C.p.Prime] in
include hl in
theorem dual (hD : ProductFormulaTraceTheory.DualityForAllSystems) (hA : PointsAndPlaces l ka C S) (hM : Mrg l C S) (R : Sys C l S) (hR : R.Pure) (io : PadicAlgCl l →+* ℂ)
    (hr : ∀ s, s ≠ ⊤ → below s ∈ S → ∃ (g : ConstantExtensionFixingSubgroup C R.c) (c : PadicAlgCl l), InertAt g.1 s ∧ c ≠ 1 ∧ (R.ρ g).val = c • 1) :
    ∃ B : Multiset (PadicAlgCl l), 0 ∉ B ∧ ∀ k, 1 ≤ k → ∑ᶠ z ∈ RationalChartPoints C S (R.c * k), R.tr (R.c * k) z = - psm B k ∧
      ‖io (psm (B.map (((C.p ^ C.f : ℕ) : PadicAlgCl l) ^ R.c / ·)) k)‖ = ‖io (psm B k)‖ := by
  obtain ⟨R', h1, -, -, h2⟩ := dual_ex hM R
  obtain ⟨B, b1, b2⟩ := hD l ka K C S R R' h hl h1 h2 fun s hs hb w hw => by
    obtain ⟨g, c, g1, g2, g3⟩ := hr s hs hb
    have := hw g g1
    rw [g3, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact (smul_eq_zero.1 (by rw [sub_smul, this, one_smul, sub_self] : (c - 1) • w = 0)).resolve_left (sub_ne_zero.2 g2)
  refine ⟨B, b1, fun k hk => ?_⟩
  have hn := Nat.mul_pos R.hc hk
  obtain ⟨e1, e2⟩ := b2 _ hn (dvd_mul_right _ _)
  rw [Nat.mul_div_cancel_left _ R.hc] at e1 e2
  refine ⟨e1, ?_⟩
  rw [← Nat.cast_pow, ← norm_neg, ← map_neg, ← e2, ← norm_neg (io (psm B k)), ← map_neg, ← e1, ← Complex.norm_conj (io (∑ᶠ z ∈ _, R.tr _ z)),
    finsum_mem_eq_finite_toFinset_sum _ (hA.1 _ hn).1, finsum_mem_eq_finite_toFinset_sum _ (hA.1 _ hn).1, map_sum, map_sum, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun z hz => tr_inv hR io ((Set.Finite.mem_toFinset _).1 hz) (h2 _ z ((Set.Finite.mem_toFinset _).1 hz)))
end PadicSections.G.FunctionFieldLanglands.DualExistence
