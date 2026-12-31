import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Normalization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.FrobeniusElements
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.VariableExtension
open HE TestFunctionExceptionalSet TestFunctionFixedPoints ComplexPowerSumRoots ArtinSchreierMonodromy LocalSystemNormalization LocalSystemEquidistribution FrobeniusDegreeDensity FrobeniusElementExistence₄
section
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {a : A}
variable (hp : Pts) (hb : Base ka kb l) (h : Nice ka A a)
include hp hb h
theorem pure_iff {R : LadicGaloisSystem l A} (hR : R.Unr kb ka a) (io) : R.Pure kb ka a io 0 ↔ ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ∀ x ∈ (R.ρ g⁻¹).val.charpoly.roots, ‖io x‖ = 1 := by
  refine forall₂_congr fun n hn => forall₂_congr fun z hz => ?_
  simp only [zero_mul, Real.rpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  refine ⟨fun H g hg => ev_eq hp hb h hR hz hg ▸ H, fun H x hx => ?_⟩
  by_cases e : ∃ g, Frb z n g
  · obtain ⟨g, hg⟩ := e
    exact H g hg x (ev_eq hp hb h hR hz hg ▸ hx)
  · simp [LadicGaloisSystem.ev, e] at hx
theorem nm (hN : Nrm) {T : LadicGaloisSystem l A} (hs : T.Simple) (hU : T.Unr kb ka a) (hP : ∀ io, T.Pure kb ka a io 0) :
    ∃ (ga : PadicAlgCl l) (R : LadicGaloisSystem l A), (ga ≠ 0 ∧ IsAlgebraic ℚ ga ∧ R.IsNormalizedPureSystem ka kb a) ∧ ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, T.tr n z = ga ^ n * R.tr n z := by
  obtain ⟨ga, R, e, g0, r1, r2, r3, r4⟩ := hN ka kb l A a T hb h hU hs
  have hr : ∀ g n, Deg ka g n → (T.ρ g⁻¹).val.charpoly.roots = (R.ρ g⁻¹).val.charpoly.roots.map (ga ^ n * ·) := fun g n hg => by
    rw [← roots_smul _ (pow_ne_zero n g0), ← r4 g n hg]
    exact congrArg _ (Matrix.charpoly_reindex (finCongr e).symm _).symm
  have hg : ∀ io : PadicAlgCl l →+* ℂ, ‖io ga‖ = 1 := fun io => by
    have := h.2.1
    obtain ⟨n, hn, z, hz⟩ := ex_pt hb h.1
    obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
    have h1 : ‖io (T.ρ g⁻¹).val.det‖ = 1 := by
      rw [Matrix.det_eq_prod_roots_charpoly]
      exact Multiset.prod_induction (fun x => ‖io x‖ = 1) _ (fun a b ha hb => by simp [ha, hb]) (by simp) ((pure_iff hp hb h hU io).1 (hP io) n hn z hz.1 g hg)
    have h2 : IsOfFinOrder (Matrix.GeneralLinearGroup.det (R.ρ g⁻¹)) := by
      rw [← finite_powers]
      refine Set.Finite.of_finite_image (f := Units.val) (Set.Finite.subset r2 ?_) Units.val_injective.injOn
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨g⁻¹ ^ k, by simp only [map_pow, Units.val_pow_eq_pow_val, Matrix.det_pow]; rfl⟩
    have h3 : ‖io (R.ρ g⁻¹).val.det‖ = 1 := ((io.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder h2).norm_eq_one
    have h4 := congrArg Matrix.det (r4 g n (deg_of hp hb h hz.1 hg))
    rw [Matrix.det_smul] at h4
    replace h4 := (Matrix.det_submatrix_equiv_self (finCongr e) _).symm.trans h4
    rw [h4, map_mul, norm_mul, h3, mul_one, ← pow_mul, map_pow, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_pos hn (by rw [Fintype.card_fin]; exact r1.1)).ne').1 h1
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  refine ⟨ga, R, ⟨g0, isAlgebraic_of_forall_embedding_norm_eq_one io ga hg, r1, r2, r3, fun io => (pure_iff hp hb h r3 io).2 fun n hn z hz g hg' x hx => ?_⟩, fun n z hz => ?_⟩
  · have := (pure_iff hp hb h hU io).1 (hP io) n hn z hz g hg' _ (hr g n (deg_of hp hb h hz hg') ▸ Multiset.mem_map_of_mem _ hx)
    simpa [hg] using this
  · obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
    rw [LadicGaloisSystem.tr, LadicGaloisSystem.tr, ev_eq hp hb h hU hz.1 hg, ev_eq hp hb h r3 hz.1 hg, hr g n (deg_of hp hb h hz.1 hg), Multiset.sum_map_mul_left, Multiset.map_id']
theorem cb (hN : Nrm) (hL : Lin) {R : LadicGaloisSystem l A} (hU : R.Unr kb ka a) (hP : ∀ io, R.Pure kb ka a io 0) : IsCombinationOfNormalizedSystems ⊥ a fun n (z : A →ₐ[ka] kb) => R.tr n z := by
  obtain ⟨L, l1, l2, -⟩ := (hL l A).2.1 R
  have u : ∀ T : LadicGaloisSystem l A, T.IsSimpleConstituent R → T.Unr kb ka a := fun T hT z hz g hg => hT.2.1 (hU z hz g hg)
  have : ∀ T : LadicGaloisSystem l A, ∃ (ga : PadicAlgCl l) (R₀ : LadicGaloisSystem l A), T.IsSimpleConstituent R → (ga ≠ 0 ∧ IsAlgebraic ℚ ga ∧ R₀.IsNormalizedPureSystem ka kb a) ∧ ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, T.tr n z = ga ^ n * R₀.tr n z := fun T => by
    by_cases hT : T.IsSimpleConstituent R
    · obtain ⟨ga, R₀, H⟩ := nm hp hb h hN hT.1 (u T hT) fun io => (pure_iff hp hb h (u T hT) io).2 fun n hn z hz g hg x hx => by
        obtain ⟨R', e⟩ := hT.2.2
        refine (pure_iff hp hb h hU io).1 (hP io) n hn z hz g hg x ?_
        rw [e, Polynomial.roots_mul ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero]; exact Multiset.mem_add.2 (Or.inl hx)
      exact ⟨ga, R₀, fun _ => H⟩
    · exact ⟨0, T, fun e => (hT e).elim⟩
  choose ga R₀ H using this
  refine ⟨h, L.map fun T => (1, ga T, R₀ T), List.forall_mem_map.2 fun T hT => (H T (l1 T hT)).1, fun n hn z hz => ?_⟩
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  show (R.ev n z).sum = _
  rw [ev_eq hp hb h hU hz.1 hg, l2]
  clear l2
  induction L with
  | nil => simp
  | cons T L ih =>
    have hT := l1 T (by simp)
    rw [List.map_cons, List.prod_cons, Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (List.prod_ne_zero fun e => by
      obtain ⟨T, -, e⟩ := List.mem_map.1 e; exact (Matrix.charpoly_monic _).ne_zero e)), Multiset.sum_add, ih fun T hT => l1 T (by simp [hT]),
      ← ev_eq hp hb h (u T hT) hz.1 hg, ← LadicGaloisSystem.tr, (H T hT).2 n z hz]
    simp
omit hp hb h
theorem rationalRep_congr_on_fixed_points {σ : Type} {Λ} {f f' : ℕ → (σ → kb) → PadicAlgCl l} (H : IsGenericallySystemCombination ka Λ f) (e : ∀ n, 1 ≤ n → ∀ z, (∀ i, z i ^ Nat.card ka ^ n = z i) → f' n z = f n z) : IsGenericallySystemCombination ka Λ f' := by
  intro I _
  obtain ⟨a, h1, L, h2, h3⟩ := H I
  exact ⟨a, h1, L, h2, fun n hn z hz => (e n hn _ fun i => hz.2 _).trans (h3 n hn z hz)⟩
def IteratedOptionVariables (σ : Type) : ℕ → Type
  | 0 => σ
  | k + 1 => Option (IteratedOptionVariables σ k)
theorem op_fin (σ : Type) [h : Finite σ] (k : ℕ) : Finite (IteratedOptionVariables σ k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact inferInstanceAs (Finite (Option _))
def ext {σ X : Type} (z : σ → X) : (k : ℕ) → (Fin k → X) → IteratedOptionVariables σ k → X
  | 0, _ => z
  | k + 1, t => fun i => Option.elim i (t 0) (ext z k fun s => t s.succ)
theorem ext_ex (σ : Type) (k : ℕ) : ∃ (a : Fin k → IteratedOptionVariables σ k) (b : σ → IteratedOptionVariables σ k), ∀ (X : Type) (z : σ → X) t, ext z k t ∘ a = t ∧ ext z k t ∘ b = z := by
  induction k with
  | zero => exact ⟨Fin.elim0, id, fun _ _ _ => ⟨Subsingleton.elim _ _, rfl⟩⟩
  | succ k ih =>
    obtain ⟨a, b, H⟩ := ih
    refine ⟨Fin.cons none fun s => some (a s), fun s => some (b s), fun X z t => ⟨funext fun s => ?_, (H X z _).2⟩⟩
    cases s using Fin.cases with
    | zero => rfl
    | succ s => exact congrFun (H X z fun s => t s.succ).1 s
theorem push (hR : RPush) (hb : Base ka kb l) {σ : Type} [Finite σ] {Λ} (Φ : ℕ → Finset kb) (hΦ : ∀ n, 1 ≤ n → ∀ x, x ∈ Φ n ↔ x ^ Nat.card ka ^ n = x) (k : ℕ)
    (f : ℕ → (IteratedOptionVariables σ k → kb) → PadicAlgCl l) (H : IsGenericallySystemCombination ka Λ f) : IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => ∑ t : Fin k → Φ n, f n (ext z k fun s => t s) := by
  induction k with
  | zero => exact rationalRep_congr_on_fixed_points H fun n _ z _ => Fintype.sum_unique _
  | succ k ih =>
    have := op_fin σ k
    refine rationalRep_congr_on_fixed_points (ih _ ((hR ka kb (IteratedOptionVariables σ k) l Λ hb).1 f H)) fun n hn z _ => ?_
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Φ n), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [finsum_cond_eq_sum_of_cond_iff _ fun _ => (hΦ n hn _).symm, ← Finset.sum_coe_sort (Φ n)]; rfl
end
variable {l : ℕ} [Fact l.Prime] {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] [IsAlgClosure ka kb] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
  (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
include h
theorem th_ev (b : ℕ) (z : ClosureCoordinateTuple C) (P : MvPolynomial (Fin C.m) ka) : aeval (th C b z) P = aeval z P ^ C.p ^ (C.f * b) := by
  have := cK h
  have := cp (p := C.p) (K := K)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (Fx_algebraMap h b a).symm
  | add p q hp hq => rw [map_add, map_add, add_pow_char_pow, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, mul_pow, hp]; rfl
include hl
theorem base : Base ka kb l := by
  have := charP_constantField₄ h
  exact ⟨h.2.2.1, inferInstance, fun e => hl ((Nat.prime_dvd_prime_iff_eq h.1 Fact.out).1 ((CharP.cast_eq_zero_iff ka C.p l).1 e)).symm⟩
theorem rr0 (hp : Pts) (hN : Nrm) (hL : Lin) (hPu : Pull) (hD : EquidistributionPlaceCorrespondence) (hA : PointsAndPlaces l ka C S) (j : kb →ₐ[ka] Cl K) {v : MvPolynomial (Fin C.m) ka} (hc : Cut C S v)
    (W : Sys C l S) (h1 : W.c = 1) (hW : W.Pure) {σ : Type} [Finite σ] (ι : Fin C.m → σ) (w : σ) :
    IsGenericallySystemCombination ka ⊥ fun n (y : σ → kb) => if (fun k => j (y (ι k))) ∈ RationalChartPoints C S n ∧ y w * aeval (y ∘ ι) v = 1 then W.tr n fun k => j (y (ι k)) else 0 := by
  have hb : Base ka kb l := base h hl
  obtain ⟨A, _, _, _, t, i, a1, -, -, -, -, a2⟩ := hD ka kb ka K C S j 1 h le_rfl (Module.finrank_self ka)
  obtain ⟨n1, n2, n3⟩ := a2 S v (aeval t v) subset_rfl h.2.2.2.2.1 hc rfl
  simp only [one_mul] at n2 n3
  have zv : ∀ (z : A →ₐ[ka] kb) (P : MvPolynomial _ ka), aeval (fun k => z (t k)) P = z (aeval t P) := fun z P => (comp_aeval_apply _ z P).symm
  let R : LadicGaloisSystem l A := ⟨W.d, W.ρ.comp ((Subgroup.inclusion (gc_le h1.dvd)).comp i.toMulEquiv.toMonoidHom),
    fun x y => (W.cont x y).comp ((continuous_inclusion (gc_le h1.dvd)).comp i.continuous), W.fin.imp fun _ k => ⟨k.1, fun _ => k.2 _⟩⟩
  have hU : R.Unr kb ka (aeval t v) := fun z hz g hg => by
    obtain ⟨b, s, s1, s2⟩ := (n3 z g hz).1.1 hg
    refine W.unr s s1.1 ((hc s _ s1).1 ?_) _ s2
    rw [th_ev h, ← comp_aeval_apply _ j, zv]
    exact pow_ne_zero _ ((map_ne_zero j).2 hz)
  have hev : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb (aeval t v) n, R.ev n z = W.ev n fun k => j (z (t k)) := fun n hn z hz => by
    obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb n1 hz
    obtain ⟨b, s, s1, s2, -⟩ := ((n3 z g hz.1).2 n hn).1 hg
    have hx := (n2 n hn).1 hz
    have := ev_per hA W hn (h1 ▸ one_dvd n) hx 0 b
    rw [h1, one_mul, add_zero, th_zero] at this
    rw [← this, ev_eq hp hb n1 hU hz.1 hg, DegreeCharacterDensity.ev_eq h W (th_mem hA hn hx b) s1 ⟨i g, gc_le h1.dvd (i g).2⟩ s2, map_inv, map_inv]; rfl
  intro I _
  have mk : ∀ (z : (MvPolynomial σ ka ⧸ I) →ₐ[ka] kb) P, aeval (fun k => z (Ideal.Quotient.mk I (X k))) P = z (Ideal.Quotient.mk I P) := fun z P =>
    (DFunLike.congr_fun (aeval_unique (z.comp (Ideal.Quotient.mkₐ ka I))) P).symm
  by_cases hI : ∃ P ∉ I, ∀ n, 1 ≤ n → ∀ y : σ → kb, (fun k => j (y (ι k))) ∈ RationalChartPoints C S n ∧ y w * aeval (y ∘ ι) v = 1 → aeval y P = 0
  · obtain ⟨P, p1, p2⟩ := hI
    obtain ⟨b, ⟨c, rfl⟩, b2, -⟩ := (hp ka kb l (MvPolynomial σ ka ⧸ I) hb inferInstance).1 (Ideal.Quotient.mk I P) fun e => p1 (Ideal.Quotient.eq_zero_iff_mem.1 e)
    refine ⟨_, b2, [], by simp, fun n hn z hz => if_neg fun e => hz.1 ?_⟩
    rw [map_mul, ← mk, p2 n hn _ e, zero_mul]
  have hI' : ∀ P, (∀ n, 1 ≤ n → ∀ y : σ → kb, (fun k => j (y (ι k))) ∈ RationalChartPoints C S n ∧ y w * aeval (y ∘ ι) v = 1 → aeval y P = 0) → Ideal.Quotient.mk I P = 0 :=
    fun P hP => Ideal.Quotient.eq_zero_iff_mem.2 (by_contra fun e => hI ⟨P, e, hP⟩)
  have hs : Function.Surjective (aeval t : MvPolynomial (Fin C.m) ka →ₐ[ka] A) := by rwa [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at a1
  let f : A →ₐ[ka] MvPolynomial σ ka ⧸ I := (Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ka I).comp (rename ι)) fun P hP => hI' (rename ι P) fun n hn y hy => by
      obtain ⟨z, -, e⟩ := (n2 n hn).2.2 hy.1
      rw [aeval_rename, show y ∘ ι = fun k => z (t k) from funext fun k => j.injective (congrFun e k).symm, zv, show aeval t P = 0 from hP, map_zero]).comp
    (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toAlgHom
  have hf : ∀ P, f (aeval t P) = Ideal.Quotient.mk I (rename ι P) := fun P => by simp [f]; rfl
  have hft : ∀ k, f (t k) = Ideal.Quotient.mk I (X (ι k)) := fun k => by simpa using hf (X k)
  have hu : Ideal.Quotient.mk I (X w) * f (aeval t v) = 1 := by
    have := hI' (X w * rename ι v - 1) fun n hn y hy => by simp [aeval_rename, hy.2]
    rwa [map_sub, map_mul, map_one, sub_eq_zero, ← hf] at this
  obtain ⟨b, b1, b2, -⟩ := (hp ka kb l (MvPolynomial σ ka ⧸ I) hb inferInstance).1 _ (right_ne_zero_of_mul_eq_one hu)
  obtain ⟨R', r1, -, r2⟩ := hPu ka kb l A _ f _ b R hb n1 b2 b1 hU
  have pq : ∀ n, ∀ z ∈ RationalPointsOfBasicOpen ka kb b n, z.comp f ∈ RationalPointsOfBasicOpen ka kb (aeval t v) n := fun n z hz =>
    ⟨right_ne_zero_of_mul_eq_one ((map_mul z _ _).symm.trans ((congrArg z hu).trans (map_one z))), fun _ => hz.2 _⟩
  obtain ⟨-, L, l1, l2⟩ := cb hp hb b2 hN hL r1 fun io => (pure_iff hp hb b2 r1 io).2 fun n hn z hz g hg x hx => by
    rw [← ev_eq hp hb b2 r1 hz hg, r2 n hn z hz (rat hg), hev n hn _ (pq n z ⟨hz, rat hg⟩)] at hx
    exact hW io n _ ((n2 n hn).1 (pq n z ⟨hz, rat hg⟩)) x hx
  refine ⟨b, b2, L, l1, fun n hn z hz => Eq.trans ?_ (l2 n hn z hz)⟩
  have e1 := (n2 n hn).1 (pq n z hz)
  simp only [LadicGaloisSystem.tr, r2 n hn z hz.1 hz.2, hev n hn _ (pq n z hz), AlgHom.comp_apply, hft] at e1 ⊢
  exact if_pos ⟨e1, by rw [← aeval_rename, mk, ← hf, ← map_mul, hu, map_one]⟩
end PadicSections.G.FunctionFieldLanglands.VariableExtension
