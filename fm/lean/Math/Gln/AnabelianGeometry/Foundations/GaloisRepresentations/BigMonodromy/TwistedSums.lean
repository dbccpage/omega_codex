import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Moments
noncomputable section
open Classical MvPolynomial Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.TwistedSums
open HE TestFunctionExceptionalSet TestFunctionFixedPoints TestFunctionIndependence TestFunctionOrthogonality ComplexPowerSumRoots ArtinSchreierMonodromy LocalSystemNormalization VariableExtension DualExistence ContinuousUnramifiedFunctions TraceMoments LocalSystemEquidistribution WittVector
theorem fill {f : ℕ → ℂ} {c : ℕ} (hc : 1 ≤ c) (h0 : ∀ n, ¬ c ∣ n → f n = 0) (h : Tendsto (fun m => f (c * (m + 1))) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have := ((tendsto_add_atTop_iff_nat (f := fun m => f (c * m)) 1).1 h).comp (Nat.tendsto_div_const_atTop (by omega : c ≠ 0))
  refine squeeze_zero_norm (fun n => ?_) (by simpa using this.norm)
  by_cases e : c ∣ n
  · rw [Nat.mul_div_cancel' e]
  · simp [h0 n e]
theorem not_isOfFinOrder_prod_zpow {F L : Type} [Field F] [Field L] (j : F →+* L) {n M b c₀ : ℕ} {D c : Fin n → ℕ} (h0 : 1 ≤ c₀) (hc : ∀ o, c o ∣ c₀) (be : (o : Fin n) → Fin M → Fin (D o) → Fˣ)
    (α : (o : Fin n) → Fin M → Fin (D o) → Lˣ) (h : ∀ o k a, j (be o k a) ^ c o = α o k a)
    (H : ∀ u : (o : Fin n) → Fin M → Fin (D o) → ℤ, (∑ i, ∑ k, ∑ a, |u i k a|) ≤ (c₀ * b : ℕ) → u ≠ 0 → ¬ IsOfFinOrder (∏ i, ∏ k, ∏ a, α i k a ^ u i k a))
    (u : (o : Fin n) → Fin M → Fin (D o) → ℤ) (hu : (∑ i, ∑ k, ∑ a, |u i k a|) ≤ b) (u0 : u ≠ 0) : ¬ IsOfFinOrder (∏ i, ∏ k, ∏ a, be i k a ^ u i k a) := by
  choose m hm using hc
  intro hf
  refine H (fun o k a => m o * u o k a) ?_ (fun e => u0 ?_) ?_
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg c₀)).trans_eq (by simp))
    simp only [Finset.mul_sum, abs_mul, Nat.abs_cast]
    gcongr with o
    exact Nat.le_of_dvd h0 (Dvd.intro_left _ (hm o).symm)
  · ext o k a
    refine (mul_eq_zero.1 (congrFun (congrFun (congrFun e o) k) a)).resolve_left (Nat.cast_ne_zero.2 fun e => ?_)
    have := hm o
    rw [e] at this; omega
  · convert ((Units.map j.toMonoidHom).isOfFinOrder hf).pow (n := c₀) using 1
    simp only [map_prod, ← Finset.prod_pow, map_zpow]
    refine Finset.prod_congr rfl fun o _ => Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun a _ => ?_
    rw [← show Units.map j.toMonoidHom (be o k a) ^ c o = α o k a from Units.ext (h o k a), hm o, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1; push_cast; ring
variable {l : ℕ} [Fact l.Prime]
theorem root_ex (j : HR.Qb →+* PadicAlgCl l) {d D c : ℕ} (hc : 1 ≤ c) {G : Type} [Group G] (Φ : G →* Matrix (Fin d) (Fin d) (PadicAlgCl l)) (g : G) (hg : ∀ io, ComplexPowerSumRoots.HasUnitCircleRoots io (Φ g))
    (α : Fin D → (PadicAlgCl l)ˣ) (h : ∀ m, 1 ≤ m → (Φ (g ^ (c * m))).trace = c * ∑ a, (α a : PadicAlgCl l) ^ m) (a) : ∃ x : HR.Qbˣ, j x ^ c = α a := by
  have := (localSystem_roots_holds _ (Φ g ^ c).charpoly.roots (c • Finset.univ.val.map fun a => (α a : PadicAlgCl l)) (zero_notMem (N := Φ (g ^ c)⁻¹) (by rw [← map_pow, ← map_mul]; simp))
    (fun e => by simpa using Multiset.mem_of_mem_nsmul e)).2 1 fun m hm => by
      rw [CharpolyRootsOfBlocks.psum_eq _ m hm, ← pow_mul, ← map_pow, h m hm, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_map, nsmul_eq_mul]; rfl
  have h1 : (α a : PadicAlgCl l) ∈ (Φ g ^ c).charpoly.roots := by
    rw [this, Multiset.mem_nsmul_of_ne_zero (by omega)]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a)
  rw [CharpolyRootsOfBlocks.roots_pow _ c hc] at h1
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h1
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l inferInstance
  obtain ⟨y, rfl⟩ := mem_range_of_isAlgebraic_padicAlgCl j x (isAlgebraic_of_forall_embedding_norm_eq_one io x fun io => hg io _ (Multiset.mem_map_of_mem _ hx))
  exact ⟨Units.mk0 y (by rintro rfl; exact (α a).ne_zero (by rw [← e, map_zero, zero_pow (by omega)])), e⟩
variable {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
variable (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (hA : PointsAndPlaces l ka C S)
include h hA in
theorem shift (T τ : Sys C l S) (hc : T.c.Coprime τ.c) {n} (hn : 1 ≤ n) (d1 : T.c ∣ n) (d2 : τ.c ∣ n) (b : ℕ) :
    ∑ᶠ z ∈ RationalChartPoints C S n, T.tr n (th C b z) * τ.tr n z = ∑ᶠ z ∈ RationalChartPoints C S n, T.tr n z * τ.tr n z := by
  have := cK h
  have := cp (p := C.p) (K := K)
  obtain ⟨b', h1, h2⟩ := Nat.chineseRemainder hc b 0
  obtain ⟨k, rfl⟩ := Nat.modEq_zero_iff_dvd.1 h2
  refine finsum_mem_eq_of_bijOn (th C (τ.c * k)) (((hA.1 n hn).1.injOn_iff_bijOn_of_mapsTo fun z hz => th_mem hA hn hz _).1 fun z _ z' _ e =>
    funext fun i => (iterateFrobenius (Cl K) C.p _).injective (congrFun e i)) fun z hz => ?_
  have e1 := ev_per hA τ hn d2 hz 0 k
  rw [add_zero, th_zero] at e1
  rw [Sys.tr, Sys.tr, Sys.tr, Sys.tr, e1, ← Nat.div_add_mod b T.c, ← Nat.div_add_mod (τ.c * k) T.c, ev_per hA T hn d1 hz, ev_per hA T hn d1 hz, h1]
variable {ta : Sys C l S} (t1 : ta.c = 1) (t2 : ta.d = 1) (t4 : ∀ g, ta.ρ g ^ 4 = 1) {ψ : AddChar (Cl K) HR.Qb} (hψ : ψ 1 ≠ 1)
  {D : ℕ} (u : Fin D → MvPolynomial (Fin C.m) ka) {v : MvPolynomial (Fin C.m) ka} (hc : Cut C S v) (j : HR.Qb →+* PadicAlgCl l) {n : ℕ} (hn : 1 ≤ n) (g : Fin D → Cl K) (hg : ∀ i, Fx C n (g i))
include h hl t1 t2 t4 hψ hc hn hg
theorem test : ∃ τ : Sys C l S, τ.c = n ∧ τ.d = 1 ∧ (Set.range τ.ρ).Finite ∧ ∀ m, 1 ≤ m → n ∣ m → ∀ z ∈ RationalChartPoints C S m, τ.tr m z = ta.tr m z * j (ψ (Tr C (C.f * m) (TestFunctionValue u v g z))) := by
  obtain ⟨χ, y, -, -, h3⟩ := as_ex h hl u v hc (j.toMonoidHom.compAddChar ψ) (fun e => hψ (j.injective (e.trans (map_one j).symm))) hn g hg
  have dd : ta.c ∣ n := t1 ▸ one_dvd _
  refine ⟨ArtinSchreierMonodromy.tw ta hn dd χ, rfl, t2, ?_, fun m hm hd z hz => ?_⟩
  · obtain ⟨k, hk, e⟩ := χ.ord
    obtain ⟨k', hk', e'⟩ := (ofOne ta four_pos t4 dd).ord
    refine Set.Finite.of_finite_image (f := Units.val) ((((fin_roots (F := PadicAlgCl l) hk).prod (fin_roots (F := PadicAlgCl l) hk')).image
      fun x => x.1 • x.2 • (1 : Matrix (Fin ta.d) (Fin ta.d) (PadicAlgCl l))).subset ?_) Units.val_injective.injOn
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨e γ, e' γ⟩, congrArg (χ.θ γ • ·) (one_top t2 _).symm⟩
  · obtain ⟨s, γ, hs, hγ⟩ := ex_g h hn hm hd hz
    rw [tw_tr h _ _ _ _ hz hs hγ, h3 s z γ _ hs (DegreeCharacterDensity.off h hz hs) hγ]; rfl
include hA in
theorem clean (hD : ProductFormulaTraceTheory.DualityForAllSystems) (hM : Mrg l C S) (W : Sys C l S) (w1 : W.c = 1) (hW : W.Pure) (io : PadicAlgCl l →+* ℂ)
    (hr : ∀ y, (y ^ C.p - y) * algebraMap K (Cl K) (aeval C.t v) = ∑ i, g i * algebraMap K _ (aeval C.t (u i)) →
      ∀ s, s ≠ ⊤ → below s ∈ S → ∃ γ : GK K, InertAt γ s ∧ γ y ≠ y ∧ (∀ h, ta.ρ ⟨γ, h⟩ = 1) ∧ ∀ h, W.ρ ⟨γ, h⟩ = 1) :
    ∃ B : Multiset (PadicAlgCl l), 0 ∉ B ∧ ∀ k, 1 ≤ k → ∑ᶠ z ∈ RationalChartPoints C S (n * k), W.tr (n * k) z * ta.tr (n * k) z * j (ψ (Tr C (C.f * (n * k)) (TestFunctionValue u v g z))) = - psm B k ∧
      ‖io (psm (B.map (((C.p ^ C.f : ℕ) : PadicAlgCl l) ^ n / ·)) k)‖ = ‖io (psm B k)‖ := by
  obtain ⟨χ, y, h1, h2, h3⟩ := as_ex h hl u v hc (j.toMonoidHom.compAddChar ψ) (fun e => hψ (j.injective (e.trans (map_one j).symm))) hn g hg
  have dd : ta.c ∣ n := t1 ▸ one_dvd _
  have dw : W.c ∣ n := w1 ▸ one_dvd _
  obtain ⟨B, b1, b2⟩ := dual h hl hD hA hM (ArtinSchreierMonodromy.tw (ArtinSchreierMonodromy.tw W hn dw (ofOne ta four_pos t4 dd)) hn dvd_rfl χ) (tw_pure _ h _ _ _ (tw_pure _ h _ _ _ hW)) io fun s hs hb => by
    obtain ⟨γ, g1, g2, g3, g4⟩ := hr y h1 s hs hb
    have hm := bar_gc h hn (inert_bar h hl hs g1)
    refine ⟨⟨γ, hm⟩, _, g1, h2 ⟨γ, hm⟩ g2, ?_⟩
    change χ.θ ⟨γ, hm⟩ • (ta.ρ ⟨γ, gc_le dd hm⟩).val.det • (W.ρ ⟨γ, gc_le dw hm⟩).val = χ.θ ⟨γ, hm⟩ • 1
    rw [g3, g4]; simp
  refine ⟨B, b1, fun k hk => ⟨Eq.trans (finsum_mem_congr rfl fun z hz => ?_) (b2 k hk).1, (b2 k hk).2⟩⟩
  obtain ⟨s, γ, hs, hγ⟩ := ex_g h hn (Nat.mul_pos hn hk) (dvd_mul_right _ _) hz
  refine Eq.trans ?_ (tw_tr h _ _ _ _ hz hs hγ).symm
  rw [tw_tr h _ _ _ _ hz hs hγ, one_tr h ta t2 four_pos t4 dd hz hs hγ, h3 s z γ _ hs (DegreeCharacterDensity.off h hz hs) hγ]; rfl
end PadicSections.G.FunctionFieldLanglands.TwistedSums
