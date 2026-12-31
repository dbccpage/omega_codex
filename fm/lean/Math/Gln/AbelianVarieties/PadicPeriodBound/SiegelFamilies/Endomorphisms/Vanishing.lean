import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.PulledBackDerivative

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B

theorem lift_inj {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (l : B →+* R) (i : Function.Injective l) (p : A →+* R) (h : ∀ f, p f ∈ l.range) :
    ∃ b : A →+* B, ∀ f, l (b f) = p f := by
  choose b hb using h
  exact ⟨⟨⟨⟨b, i (by simp [hb])⟩, fun x y => i (by simp [hb])⟩, i (by simp [hb]), fun x y => i (by simp [hb])⟩, hb⟩

theorem alg_pull {A A' R S : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing S] (r : A' →+* R) (i : Function.Injective r) (π : A' →+* S)
    {H : A'} (ur : IsUnit (r H)) (uπ : IsUnit (π H)) (p : A →+* R) (fr : ∀ f, ∃ k y, r (H ^ k) * p f = r y) :
    ∃ (l : Localization.Away H →+* R) (m : Localization.Away H →+* S) (a : A' →+* Localization.Away H) (b : A →+* Localization.Away H),
      Function.Injective l ∧ (∀ x, l (a x) = r x) ∧ (∀ x, m (a x) = π x) ∧ ∀ x, l (b x) = p x := by
  let l : Localization.Away H →+* R := IsLocalization.Away.lift H ur
  have e : ∀ x, l (algebraMap _ _ x) = r x := IsLocalization.Away.lift_eq H ur
  have j : Function.Injective l := (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => by rw [← e, h, e], fun h => congrArg _ (i h)⟩
  obtain ⟨b, hb⟩ := lift_inj l j p fun f => by
    obtain ⟨k, y, h⟩ := fr f
    refine ⟨IsLocalization.Away.invSelf H ^ k * algebraMap _ _ y, ?_⟩
    rw [map_mul, e, ← h, ← e, ← mul_assoc, ← map_mul, map_pow, ← mul_pow, mul_comm _ (algebraMap _ _ H), IsLocalization.Away.mul_invSelf]
    simp
  exact ⟨l, IsLocalization.Away.lift H uπ, algebraMap _ _, b, j, e, IsLocalization.Away.lift_eq H uπ, hb⟩

theorem tors {A : Type} [CommRing A] [IsNoetherianRing A] {H : A} (h : ∀ x, H * x = 0 → x = 0) :
    ∃ m ≠ 0, ∀ q : ℕ, q.Coprime m → ∀ x, (q : A) ∣ H * x → (q : A) ∣ x := by
  let J : Ideal A :=
    { carrier := {y | ∃ m : ℕ, m ≠ 0 ∧ H ∣ m * y}
      add_mem' := fun ⟨m, a, b⟩ ⟨m', a', b'⟩ => ⟨m * m', mul_ne_zero a a', by
        convert (b.mul_left (m' : A)).add (b'.mul_left (m : A)) using 1; push_cast; ring⟩
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := fun c _ ⟨m, a, b⟩ => ⟨m, a, by rw [smul_eq_mul, mul_left_comm]; exact b.mul_left _⟩ }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  choose m m0 hm using fun x : s => show x.1 ∈ J from hs ▸ Ideal.subset_span x.2
  refine ⟨∏ x, m x, Finset.prod_ne_zero_iff.2 fun x _ => m0 x, fun q c x ⟨y, hy⟩ => ?_⟩
  have a : ∀ y ∈ Ideal.span (s : Set A), H ∣ (∏ x, m x : ℕ) * y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => exact (hm ⟨x, hx⟩).trans (mul_dvd_mul_right (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) _)
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact a.add b
    | smul c x _ a => rw [smul_eq_mul, mul_left_comm]; exact a.mul_left _
  obtain rfl | q0 := eq_or_ne q 0
  · rw [h x (by simpa using hy)]; simp
  obtain ⟨w, hw⟩ := a y (hs.ge ⟨q, q0, x, hy.symm⟩)
  obtain ⟨s, t, e⟩ := c.cast (R := A)
  exact ⟨s * x + t * w, sub_eq_zero.1 (h _ (by linear_combination (1 - s * q) * hy + q * t * hw - q * y * e))⟩

def ForAllMultiples (P : ℕ → Prop) : Prop := ∃ M ≠ 0, ∀ b ≠ 0, M ∣ b → P b
theorem ForAllMultiples.all {β : Sort _} [Finite β] {P : β → ℕ → Prop} (h : ∀ i, ForAllMultiples (P i)) : ForAllMultiples fun b => ∀ i, P i b := by
  choose M h0 h using h
  have := Fintype.ofFinite (PLift β)
  exact ⟨∏ i : PLift β, M i.1, Finset.prod_ne_zero_iff.2 fun i _ => h0 _, fun b a c i => h i b a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨i⟩)).trans c)⟩
theorem ForAllMultiples.and {P Q} (h : ForAllMultiples P) (k : ForAllMultiples Q) : ForAllMultiples fun b => P b ∧ Q b := by
  obtain ⟨M, a, h⟩ := h
  obtain ⟨N, b, k⟩ := k
  exact ⟨M * N, mul_ne_zero a b, fun c d e => ⟨h c d (dvd_of_mul_right_dvd e), k c d (dvd_of_mul_left_dvd e)⟩⟩
theorem eventually_mem_polysWithCoeffIn {σ} {K : IntermediateField ℚ ℂ} (f : FiniteDimensional ℚ K) {P : MP σ ℂ} (h : P ∈ PolynomialsWithCoeffsInField σ K) : ForAllMultiples fun b => P ∈ PolynomialsWithCoeffsIn σ (IntegersAwayFrom₂ K b) := by
  obtain ⟨M, a, k⟩ := ForAllMultiples.all fun d : P.support => fieldRow.2.2.2 K f _ (h d)
  refine ⟨M, a, fun b c e d => ?_⟩
  by_cases m : d ∈ P.support
  exacts [k b c e ⟨d, m⟩, notMem_support_iff.1 m ▸ zero_mem _]

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ}
def Dom (Φ : Raw K₀ n g) (z : Fin n → ℂ) : Set (Fin (g + g) → ℂ) := {x | ∀ i, Φ.θ i z (Φ.P z *ᵥ x) ≠ 0}
def pt (x : Dom Φ z) : Tot Φ {z} := ⟨(z, x), rfl, fun i => by simpa [Raw.Ψ] using x.2 i⟩
theorem pt_on (w : Tot Φ {z}) : ∃ x, pt x = w := by
  obtain ⟨⟨_, x⟩, rfl, h⟩ := w
  exact ⟨⟨x, fun i => by simpa [Raw.Ψ] using h i⟩, rfl⟩
def FibreCoefficientSubring (Φ : Raw K₀ n g) (z : Fin n → ℂ) (O : Set ℂ) : Subring ℂ := Subring.closure (O ∪ {c | ∃ h ∈ Φ.Reg, c = h z})
def dir (Φ : Raw K₀ n g) (z : Fin n → ℂ) (s : Fin (g + g)) : Fin (g + g) → ℂ := (2 * Real.pi * I : ℂ)⁻¹ • (Φ.per z)⁻¹ *ᵥ Pi.single s 1
def Rep (f : Tot Φ {z} → ℂ) (G : (Fin (g + g) → ℂ) → ℂ) : Prop := ∀ x : Dom Φ z, DifferentiableAt ℂ G x ∧ f (pt x) = G x
theorem differentiable_matrix_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) : Differentiable ℂ fun v : Fin b → ℂ => M *ᵥ v := (LinearMap.toContinuousLinearMap M.mulVecLin).differentiable
theorem FibreProperties.opn (h : FibreProperties Φ z K) : IsOpen (Dom Φ z) := by
  rw [Dom, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun ((h.th i).1.comp (differentiable_matrix_mulVec _)).continuous continuous_const

variable {O : Set ℂ} {A : Subring (Tot Φ {z} → ℂ)} {X : Dat A 0 g Φ.ι} (m : Model Φ {z} O Fin.elim0 A X)
include m
theorem mL : X.L.map A.subtype = (FibreCoefficientSubring Φ z O).map (Pi.constRingHom _ ℂ) := by
  rw [m.L_eq, FibreCoefficientSubring, RingHom.map_closure, Set.image_union]
  congr 2 <;> ext f
  · exact exists_congr fun c => and_congr_right fun _ => eq_comm
  · have : ∀ h : Fn n, (fun w : Tot Φ {z} => h w.1.1) = Pi.constRingHom _ ℂ (h z) := fun h => funext fun w => congrArg h w.2.1
    exact ⟨fun ⟨h, a, b⟩ => ⟨_, ⟨h, a, rfl⟩, (b.trans (this h)).symm⟩, fun ⟨_, ⟨h, a, rfl⟩, b⟩ => ⟨h, a, b.symm.trans (this h).symm⟩⟩
theorem L_of {c} (hc : c ∈ FibreCoefficientSubring Φ z O) : ∃ f : X.L, ∀ w, f.1.1 w = c := by
  obtain ⟨f, a, b⟩ := (mL m).ge ⟨c, hc, rfl⟩
  exact ⟨⟨f, a⟩, congrFun b⟩
theorem of_L (f : X.L) : ∃ c ∈ FibreCoefficientSubring Φ z O, ∀ w, f.1.1 w = c := by
  obtain ⟨c, a, b⟩ := (mL m).le ⟨f, f.2, rfl⟩
  exact ⟨c, a, congrFun b.symm⟩
theorem chartRing_le_of_generators {s} {V : Subring A} (hL : X.L ≤ V) (hu : ∀ i ∈ s, ∀ j, X.u i j ∈ V) : X.B s ≤ V :=
  (m.gen.1 s).1 ▸ Subring.closure_le.2 (by rintro _ (a | ⟨i, hi, j, rfl⟩); exacts [hL a, hu i hi j])
theorem m_all {V : Subring A} (hL : X.L ≤ V) (hu : ∀ i j, X.u i j ∈ V) (hp : ∀ i k, X.ph i k ∈ V) (f) : f ∈ V := by
  refine (?_ : ⊤ ≤ V) trivial
  rw [← m.gen.2, (m.gen.1 _).2]
  exact Subring.closure_le.2 (by rintro _ (a | ⟨i, -, j, rfl⟩); exacts [chartRing_le_of_generators m hL (fun i _ => hu i) a, hp i j])
theorem baseRing_le_chartRing (s) : X.L ≤ X.B s := fun _ hx => (m.gen.1 s).1 ▸ Subring.subset_closure (.inl hx)
theorem muB {s i} (hi : i ∈ s) (j) : X.u i j ∈ X.B s := (m.gen.1 s).1 ▸ Subring.subset_closure (.inr ⟨i, hi, j, rfl⟩)
theorem u_val (i j x) : (X.u i j).1 (pt x) = uj Φ z i (Φ.P z *ᵥ x) j := by
  rw [(m.val _).1]
  simp only [pt, Raw.Ψ, uj, add_zero, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ (exp_ne_zero _), div_eq_inv_mul]
theorem lift_poly {P : MP Φ.ι ℂ} (hP : P ∈ PolynomialsWithCoeffsIn Φ.ι (FibreCoefficientSubring Φ z O)) (j) : ∃ y ∈ X.B {j}, ∀ x, y.1 (pt x) = eval (uj Φ z j (Φ.P z *ᵥ x)) P := by
  choose c hc using fun d => L_of m (hP d)
  refine ⟨∑ d ∈ P.support, c d * ∏ i, X.u j i ^ d i, sum_mem fun d _ => mul_mem (baseRing_le_chartRing m _ (c d).2) (prod_mem fun i _ => pow_mem (muB m (Set.mem_singleton j) i) _), fun x => ?_⟩
  simp [eval_eq', hc, u_val m]

variable (h : FibreProperties Φ z K)
include h
theorem phi_apply_eq_thetaLogDeriv_sub (i k x) : (X.ph i k).1 (pt x) = ThetaLogDeriv Φ z i (Φ.P z *ᵥ x) k - (Φ.η z *ᵥ x) k := by
  have a : HasFDerivAt (fun b : Fin g → ℂ => -((Φ.η z *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P z *ᵥ x + b))) _ 0 :=
    (HasFDerivAt.fun_sum fun l _ => ((hasFDerivAt_apply (𝕜 := ℂ) l 0).const_add _).const_mul _).fun_neg
  have b := (a.cexp.fun_mul (((h.th i).1 _).hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : Fin g → ℂ)).const_add (Φ.P z *ᵥ x)))).fderiv
  rw [(m.val _).2.1, pd]
  refine (congrArg (fun L => L (Pi.single k 1) / _) b).trans ?_
  have := x.2 i
  simp [pt, Raw.Ψ, ThetaLogDeriv, pd, Pi.single_apply]
  field_simp
  ring
theorem rep (f : A) : ∃ G, Rep f.1 G := by
  let V : Subring A :=
    { carrier := {f | ∃ G, Rep f.1 G}
      mul_mem' := fun ⟨F, a⟩ ⟨G, b⟩ => ⟨F * G, fun x => ⟨(a x).1.mul (b x).1, congrArg₂ (· * ·) (a x).2 (b x).2⟩⟩
      one_mem' := ⟨fun _ => 1, fun x => ⟨differentiableAt_const _, rfl⟩⟩
      add_mem' := fun ⟨F, a⟩ ⟨G, b⟩ => ⟨F + G, fun x => ⟨(a x).1.add (b x).1, congrArg₂ (· + ·) (a x).2 (b x).2⟩⟩
      zero_mem' := ⟨fun _ => 0, fun x => ⟨differentiableAt_const _, rfl⟩⟩
      neg_mem' := fun ⟨F, a⟩ => ⟨-F, fun x => ⟨(a x).1.neg, congrArg (-·) (a x).2⟩⟩ }
  have d := fun i => (h.th i).1.comp (differentiable_matrix_mulVec (Φ.P z))
  refine m_all m (V := V) (fun f hf => ?_) (fun i j => ⟨_, fun x => ⟨((d i x).inv (x.2 i)).mul (d j x), u_val m i j x⟩⟩)
    (fun i k => ⟨fun x => pd k (Φ.θ i z) (Φ.P z *ᵥ x) * (Φ.θ i z (Φ.P z *ᵥ x))⁻¹ - (Φ.η z *ᵥ x) k, fun x =>
      ⟨(((AH.differentiable_partialDeriv (h.th i).1 k).comp (differentiable_matrix_mulVec (Φ.P z)) x).mul ((d i x).inv (x.2 i))).sub (differentiable_pi.1 (differentiable_matrix_mulVec (Φ.η z)) k x), (phi_apply_eq_thetaLogDeriv_sub m h i k x).trans (by rw [ThetaLogDeriv, div_eq_mul_inv])⟩⟩) f
  obtain ⟨c, -, hc⟩ := of_L m ⟨f, hf⟩
  exact ⟨fun _ => c, fun x => ⟨differentiableAt_const _, hc _⟩⟩
theorem d_val {f : A} {G} (r : Rep f.1 G) (s x) : (X.d s f).1 (pt x) = fderiv ℂ G x (dir Φ z s) := by
  have a : HasDerivAt (fun t : ℂ => x.1 + t • dir Φ z s) (dir Φ z s) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (dir Φ z s)).const_add x.1
  rw [(m.val _).2.2.2.1, ← ((r x).1.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)).deriv]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [a.continuousAt.eventually (h.opn.mem_nhds (by simp))] with t ht
  rw [div_eq_mul_inv, mul_smul]
  exact (Subtype.val_injective.extend_apply f.1 0 (pt ⟨_, ht⟩)).trans (r _).2
theorem van {E : (Fin (g + g) → ℂ) → ℂ} (dE : Differentiable ℂ E) (n0 : E ≠ 0) {f : A} (e : ∀ x : Dom Φ z, E x ≠ 0 → f.1 (pt x) = 0) : f = 0 := by
  obtain ⟨G, r⟩ := rep m h f
  ext w
  obtain ⟨x, rfl⟩ := pt_on w
  by_contra k
  refine n0 ((AH.analyticOnNhd_of_differentiableAt_isOpen isOpen_univ fun z _ => dE z).eq_of_eventuallyEq analyticOnNhd_const (z₀ := x.1) ?_)
  filter_upwards [h.opn.mem_nhds x.2, (r x).1.continuousAt.eventually_ne ((r x).2 ▸ k)] with y a b
  exact by_contra fun c => b ((r ⟨y, a⟩).2.symm.trans (e ⟨y, a⟩ c))

end MumfordTateTateForms.LG.LevelRing.B
