import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.PointAndFibre
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.IntegersAtPlace
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.AnalyticZeros

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
theorem lift_hom {L R P : Type} [CommRing L] [CommRing R] [CommRing P] (ι : L →+* R) (hι : Function.Injective ι) (f : P →+* R) (h : ∀ p, ∃ x, ι x = f p) :
    ∃ g : P →+* L, ∀ p, ι (g p) = f p := by
  choose g hg using h
  exact ⟨⟨⟨⟨g, hι (by simp [hg])⟩, fun a b => hι (by simp [hg])⟩, hι (by simp [hg]), fun a b => hι (by simp [hg])⟩, hg⟩
theorem padic_norm_le_one_of_mem_localizedIntegers {q : ℕ} [Fact q.Prime] (j : ℂ →+* ℂ_[q]) {K M} (h : ¬q ∣ M) {c} (hc : c ∈ IntegersAwayFrom₂ K M) : ‖j c‖ ≤ 1 :=
  (Subring.closure_le (t := (ub ℂ_[q]).comap j)).2 (by
    rintro x (rfl | k)
    · show ‖j _‖ ≤ 1
      rw [map_inv₀, map_natCast, norm_inv, norm_natCast_eq_one_of_not_dvd₇ h, inv_one]
    · exact int_le j k.2) hc

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}
theorem tot_onto (hS : Std Φ Z c) (h : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) : ∃ x, ∀ i, Φ.Ψ i x τ 0 ≠ 0 := by
  obtain ⟨o, b, hb⟩ := Q.transl hS h
  obtain ⟨Θ, -, -, -, -, e⟩ := h.klein τ hτ
  obtain ⟨i, hi⟩ : ∃ i, Φ.θ i τ 0 ≠ 0 := by simpa [e] using Θ.nz 0
  have k : ∀ i x, Φ.Ψ i x τ 0 ≠ 0 ↔ Φ.θ i τ (Φ.P τ *ᵥ x) ≠ 0 := fun i x => by simp [Raw.Ψ]
  have k' : ∀ i x, Φ.Ψ i x τ 0 ≠ 0 ↔ Φ.Ψ o (x + b i) τ 0 ≠ 0 := fun i x => by simp [hb τ hτ i x]
  have an : ∀ i, AnalyticOnNhd ℂ (Φ.θ i τ) Set.univ := fun i z _ => Q.function_is_analytic h hτ i z
  haveI : CompleteSpace (Set.univ : Set (Fin g → ℂ)) := isClosed_univ.completeSpace_coe
  haveI : Nonempty (Set.univ : Set (Fin g → ℂ)) := ⟨⟨0, trivial⟩⟩
  obtain ⟨v, hv⟩ := (dense_iInter_of_isOpen (fun i => K.open_ne (an i)) fun j => K.dense_ne isOpen_univ isPreconnected_univ (an j)
    ⟨_, trivial, (k j (0 + b i - b j)).1 ((k' _ _).2 (by rw [sub_add_cancel, ← k', k]; simpa using hi))⟩).nonempty
  obtain ⟨x, hx⟩ := Q.onto h hτ v
  exact ⟨rc x, fun i => (k i _).2 (by rw [hx]; exact Set.mem_iInter.1 hv i)⟩

variable {S : Set (Fin n → ℂ)} {O : Set ℂ} {n' : ℕ} {r : Fin n' → Fin n} {A : Subring (Tot Φ S → ℂ)} {X : Dat A n' g Φ.ι}
def fn (X : Dat A n' g Φ.ι) : X.L →+* (Tot Φ S → ℂ) := A.subtype.comp X.L.subtype
theorem fn_inj : Function.Injective (fn X) := fun _ _ e => Subtype.ext (Subtype.ext e)
variable (m : Model Φ S O r A X)
include m
theorem ex_c {c} (hc : c ∈ O) : ∃ x, fn X x = fun _ => c := by
  obtain ⟨x, hx, e⟩ : (fun _ => c) ∈ X.L.map A.subtype := m.L_eq ▸ Subring.subset_closure (.inl ⟨c, hc, rfl⟩)
  exact ⟨⟨x, hx⟩, e⟩
theorem ex_r {f} (hf : f ∈ Φ.Reg) : ∃ x, fn X x = fun w => f w.1.1 := by
  obtain ⟨x, hx, e⟩ : (fun w : Tot Φ S => f w.1.1) ∈ X.L.map A.subtype := m.L_eq ▸ Subring.subset_closure (.inr ⟨f, hf, rfl⟩)
  exact ⟨⟨x, hx⟩, e⟩
theorem ex_b {c} (hc : c ∈ IntegersAwayFrom₂ K₀ Φ.b) : ∃ x, fn X x = fun _ => c := ex_r m (Φ.Reg.algebraMap_mem ⟨c, hc⟩)
theorem ex_y (i) : ∃ x, fn X x = fun w => Φ.y w.1.1 i := ex_r m (f := fun τ => Φ.y τ i) (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))
theorem ex_a : ∃ x, fn X x = fun w => Φ.a w.1.1 := ex_r m (Algebra.subset_adjoin (.inl rfl))
theorem ex_d : ∃ x, fn X x = fun w => (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹ :=
  ex_r m (f := fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) (Algebra.subset_adjoin (.inr (.inl rfl)))
theorem L_ind (R : Subring (Tot Φ S → ℂ)) (h1 : ∀ c ∈ O, (fun _ => c) ∈ R) (h2 : ∀ c ∈ IntegersAwayFrom₂ K₀ Φ.b, (fun _ => c) ∈ R) (h3 : ∀ i, (fun w => Φ.y w.1.1 i) ∈ R)
    (h4 : (fun w => Φ.a w.1.1) ∈ R) (h5 : (fun w => (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹) ∈ R) (x) : fn X x ∈ R := by
  have : X.L.map A.subtype ≤ R := m.L_eq ▸ Subring.closure_le.2 (by
    rintro _ (⟨c, hc, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact h1 c hc
    induction hf using Algebra.adjoin_induction with
    | mem f hf => rcases hf with rfl | rfl | ⟨i, rfl⟩; exacts [h4, h5, h3 i]
    | algebraMap c => exact h2 c c.2
    | add a b _ _ ha hb => exact R.add_mem ha hb
    | mul a b _ _ ha hb => exact R.mul_mem ha hb)
  exact this ⟨x, x.2, rfl⟩
omit m in
theorem ringHom_mvPolynomial_mem_subring {R : Type} [CommRing R] (f : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* R) (U : Subring R) (h1 : ∀ c, f (.C c) ∈ U) (h2 : ∀ i, f (.X i) ∈ U) (p) : f p ∈ U := by
  induction p using MvPolynomial.induction_on with
  | C c => exact h1 c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (h2 i)
theorem ex_P : ∃ P : MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b) →+* X.L, ∀ p, fn X (P p) = fun w : Tot Φ S => MvPolynomial.aeval (Φ.y w.1.1) p :=
  lift_hom _ fn_inj (Pi.ringHom fun w : Tot Φ S => (MvPolynomial.aeval (R := IntegersAwayFrom₂ K₀ Φ.b) (Φ.y w.1.1)).toRingHom) (ringHom_mvPolynomial_mem_subring _ (fn X).range
    (fun c => (ex_b m c.2).imp fun x e => e.trans (funext fun w => (MvPolynomial.aeval_C (Φ.y w.1.1) c).symm))
    fun i => (ex_y m i).imp fun x e => e.trans (funext fun w => (MvPolynomial.aeval_X (R := IntegersAwayFrom₂ K₀ Φ.b) (Φ.y w.1.1) i).symm))

theorem val_mem {K : IntermediateField ℚ ℂ} (hO : ∀ c ∈ O, c ∈ K) (w : Tot Φ S) (hK : Φ.fld w.1.1 ≤ K) (x) : fn X x w ∈ K := by
  have hc : ∀ c ∈ IntegersAwayFrom₂ K₀ Φ.b, c ∈ K := fun c k => hK ((le_sup_left : K₀ ≤ _) (mem_field_of_mem_localizedIntegers₂ k))
  have hg : ∀ x ∈ insert (Φ.a w.1.1) (Set.range (Φ.y w.1.1)), x ∈ K := fun x hx =>
    hK ((le_sup_right : _ ≤ Φ.fld _) (IntermediateField.subset_adjoin _ _ hx))
  exact L_ind m (K.toSubring.comap (Pi.evalRingHom _ w)) hO hc (fun i => hg _ (.inr ⟨i, rfl⟩)) (hg _ (.inl rfl))
    (K.inv_mem (ringHom_mvPolynomial_mem_subring (MvPolynomial.aeval (Φ.y w.1.1)).toRingHom K.toSubring (fun c => show MvPolynomial.aeval _ _ ∈ K by rw [MvPolynomial.aeval_C]; exact hc c c.2)
      (fun i => by simpa using hg _ (.inr ⟨i, rfl⟩)) Φ.d)) x

theorem val_le (h : Φ.Fam l) {q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} (hO : ∀ c ∈ O, ‖j c‖ ≤ 1) (w : Tot Φ S) (hw : w.1.1 ∈ Φ.T) (gd : Φ.Good j w.1.1) (x) :
    ‖j (fn X x w)‖ ≤ 1 := by
  refine L_ind m ((ub ℂ_[q]).comap (j.comp (Pi.evalRingHom _ w))) hO (fun c => padic_norm_le_one_of_mem_localizedIntegers j gd.1) gd.2.1 ?_
    (show ‖j _⁻¹‖ ≤ 1 by rw [map_inv₀, norm_inv, gd.2.2.1, inv_one]) x
  obtain ⟨B, -, -, mo, -, e⟩ := h.etale
  letI := (MvPolynomial.aeval (R := IntegersAwayFrom₂ K₀ Φ.b) (Φ.y w.1.1)).toRingHom.toAlgebra
  exact int_norm (R := MP (Fin n) (IntegersAwayFrom₂ K₀ Φ.b)) j (ringHom_mvPolynomial_mem_subring (j.comp (MvPolynomial.aeval (Φ.y w.1.1)).toRingHom) (ub _)
    (fun c => show ‖j (MvPolynomial.aeval _ _)‖ ≤ 1 by rw [MvPolynomial.aeval_C]; exact padic_norm_le_one_of_mem_localizedIntegers j gd.1 c.2)
    fun i => show ‖j (MvPolynomial.aeval _ _)‖ ≤ 1 by rw [MvPolynomial.aeval_X]; exact gd.2.1 i) ⟨B, mo, e _ hw⟩

theorem L_root (h : Φ.Fam l) (hS : S ⊆ Φ.T) (U : Subring X.L) (h1 : ∀ x c, (fn X x = fun _ => c) → x ∈ U)
    (h2 : ∀ x i, (fn X x = fun w => Φ.y w.1.1 i) → x ∈ U) (hr : RootCl U) (x) : x ∈ U := by
  obtain ⟨P, hP⟩ := ex_P m
  obtain ⟨a, ha⟩ := ex_a m
  obtain ⟨d, hd⟩ := ex_d m
  obtain ⟨B, u, v, -, e1, e2⟩ := h.etale
  have pU := ringHom_mvPolynomial_mem_subring P U (fun c => h1 _ c ((hP _).trans (funext fun w => MvPolynomial.aeval_C _ c)))
    fun i => h2 _ i ((hP _).trans (funext fun w => MvPolynomial.aeval_X _ i))
  have di : P Φ.d * d = 1 := fn_inj (by
    rw [map_mul, hP, hd, map_one]; exact funext fun w => mul_inv_cancel₀ (h.dom.2.2 _ (hS w.2.1)))
  have z : (B.map P).eval a = 0 := fn_inj (funext fun w => by
    have := Polynomial.hom_eval₂ B P ((Pi.evalRingHom _ w).comp (fn X)) a
    rw [show ((Pi.evalRingHom _ w).comp (fn X)).comp P = (MvPolynomial.aeval (Φ.y w.1.1)).toRingHom from RingHom.ext fun p => congrFun (hP p) w,
      show ((Pi.evalRingHom _ w).comp (fn X)) a = Φ.a w.1.1 from congrFun ha w, e2 _ (hS w.2.1)] at this
    rw [Polynomial.eval_map, map_zero]; exact this)
  have aU : a ∈ U := hr a (B.map P) (fun i => by rw [Polynomial.coeff_map]; exact pU _) z (by
    have := congrArg (fun p => (p.map P).eval a) e1
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, z, mul_zero, zero_add, Polynomial.map_C,
      Polynomial.eval_C, ← Polynomial.derivative_map] at this
    exact isUnit_of_mul_isUnit_right (this ▸ IsUnit.of_mul_eq_one _ di))
  obtain ⟨x', k, e⟩ := L_ind m (U.map (fn X)) (fun c k => (ex_c m k).imp fun x e => ⟨h1 x c e, e⟩) (fun c k => (ex_b m k).imp fun x e => ⟨h1 x c e, e⟩)
    (fun i => (ex_y m i).imp fun x e => ⟨h2 x i e, e⟩) ⟨a, aU, ha⟩ ⟨d, hr.inv di (pU _), hd⟩ x
  exact fn_inj e ▸ k

omit m in
theorem model_baseRing_isNoetherianRing {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (hK : K₀ ≤ K) {M} (m : Model Φ S (IntegersAwayFrom₂ K M) r A X) : IsNoetherianRing X.L := by
  obtain ⟨s, fs, s1, s2⟩ := integerRing_exists_finite_span K
  let ct := Pi.constRingHom (Tot Φ S) ℂ
  let t : Set (Tot Φ S → ℂ) := ct '' insert (M : ℂ)⁻¹ (insert (Φ.b : ℂ)⁻¹ s) ∪ insert (fun w => Φ.a w.1.1)
    (insert (fun w => (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹) (Set.range fun i w => Φ.y w.1.1 i))
  haveI := is_noetherian_subring_closure t ((((fs.insert _).insert _).image _).union (((Set.finite_range _).insert _).insert _))
  have i1 : ∀ x ∈ K, IsIntegral ℤ x → ct x ∈ Subring.closure t := fun x a b =>
    Submodule.span_induction (p := fun x _ => ct x ∈ Subring.closure t) (fun x hx => Subring.subset_closure (.inl ⟨x, .inr (.inr hx), rfl⟩)) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb) (fun a b _ hb => by rw [map_zsmul]; exact zsmul_mem hb a) (s2 x (mem_localizedIntegers_one_iff.2 ⟨a, b⟩))
  have le : Subring.closure t ≤ (fn X).range := Subring.closure_le.2 (by
    rintro _ (⟨c, rfl | rfl | k, rfl⟩ | rfl | rfl | ⟨i, rfl⟩)
    exacts [ex_c m (Subring.subset_closure (.inl rfl)), ex_b m (Subring.subset_closure (.inl rfl)),
      ex_c m (Subring.subset_closure (.inr (mem_localizedIntegers_one_iff.1 (s1 k)))), ex_a m, ex_d m, ex_y m i])
  obtain ⟨f, hf⟩ := lift_hom _ fn_inj (Subring.closure t).subtype fun p => le p.2
  refine isNoetherianRing_of_surjective _ _ f fun x => ⟨⟨_, L_ind m (Subring.closure t) ?_ ?_ (fun i => Subring.subset_closure (.inr (.inr (.inr ⟨i, rfl⟩))))
    (Subring.subset_closure (.inr (.inl rfl))) (Subring.subset_closure (.inr (.inr (.inl rfl)))) x⟩, fn_inj (hf _)⟩ <;>
    refine fun c k => (Subring.closure_le (t := (Subring.closure t).comap ct)).2 ?_ k <;> rintro x (rfl | k)
  exacts [Subring.subset_closure (.inl ⟨_, .inl rfl, rfl⟩), i1 x k.1 k.2, Subring.subset_closure (.inl ⟨_, .inr (.inl rfl), rfl⟩), i1 x (hK k.1) k.2]

end MumfordTateTateForms.LG.LevelRing.S
