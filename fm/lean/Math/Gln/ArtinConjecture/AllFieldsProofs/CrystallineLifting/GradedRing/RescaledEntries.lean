import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GradedRing.Generators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CompletedGradedRing
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : PField p} [FiniteDimensional ℚ_[p] E]

abbrev linearPowerSeries (ϖ a c : IntegerSubring₂ E) : IntegralPowerSeries₄ E := cX (ϖ * a) + cX c * xX

theorem cont_hom {T R S : Type} [TopologicalSpace T] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {f : T → R} (hf : IsCont R f) (g : R →+* S) [IsLocalHom g] : IsCont S fun t => g (f t) :=
  isCont_self_iff.2 fun n t => (isCont_self_iff.1 hf n t).mono fun s m => by
    rw [← map_sub]; exact Ideal.le_comap_pow g n (by rwa [maximalIdeal_comap])

theorem cont_cancel {T R : Type} [TopologicalSpace T] [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : T → R}
    {a : R} (ha : a ≠ 0) (h : IsCont R fun t => a * f t) : IsCont R f :=
  IsCont.of_injective (LinearMap.mulLeft R a) (mul_right_injective₀ ha) h

theorem cont_smul {T R : Type} [TopologicalSpace T] [CommRing R] {f : T → R} (a : R) (hf : IsCont R f) :
    IsCont R fun t => a * f t := hf.map (LinearMap.mulLeft R a)

theorem cont_sub {T R : Type} [TopologicalSpace T] [CommRing R] {f g : T → R} (hf : IsCont R f) (hg : IsCont R g) :
    IsCont R fun t => f t - g t := hf.sub hg

theorem cont_add {T R : Type} [TopologicalSpace T] [CommRing R] {f g : T → R} (hf : IsCont R f) (hg : IsCont R g) :
    IsCont R fun t => f t + g t := hf.add hg

theorem cont_entry {T R S : Type} [TopologicalSpace T] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {f g : T → R} (ι : R →+* S) [IsLocalHom ι] (a b : R) (s v : S) (hf : IsCont R f) (hg : IsCont R g) :
    IsCont S fun t => ι (a * f t) * s + ι (b * g t) * v :=
  cont_add (by simpa only [mul_comm s] using cont_smul s (cont_hom (cont_smul a hf) ι))
    (by simpa only [mul_comm v] using cont_smul v (cont_hom (cont_smul b hg) ι))

theorem cont_lin {T : Type} [TopologicalSpace T] {a c : T → IntegerSubring₂ E} (ϖ : IntegerSubring₂ E)
    (ha : IsCont (IntegerSubring₂ E) a) (hc : IsCont (IntegerSubring₂ E) c) : IsCont (IntegralPowerSeries₄ E) fun t => linearPowerSeries ϖ (a t) (c t) := by
  have : IsLocalHom (PowerSeries.C : IntegerSubring₂ E →+* IntegralPowerSeries₄ E) := ⟨fun o v => by simpa using v.map PowerSeries.constantCoeff⟩
  exact cont_add (cont_hom (cont_smul ϖ ha) PowerSeries.C)
    (by simpa only [cX, mul_comm (xX : IntegralPowerSeries₄ E)] using cont_smul xX (cont_hom hc PowerSeries.C))

theorem zX_ne_zero (ϖ : IntegerSubring₂ E) : zX ϖ ≠ 0 := by
  refine mul_ne_zero PowerSeries.X_ne_zero fun h => ?_
  have := congrArg (PowerSeries.coeff 1) h
  simp [xX, cX] at this

theorem exists_split {ϖ : IntegerSubring₂ E} (hϖ : ϖ ≠ 0) {f : IntegralPowerSeries₄ E} {m : ℕ} {a c α β : IntegerSubring₂ E}
    (ha : ϖ ^ 3 * a = α) (hc : ϖ ^ 3 * (a + c) = β)
    (h0 : AtX 0 f (ϖ ^ m * α)) (h1 : AtX ϖ f (ϖ ^ m * β)) :
    ∃ h : IntegralPowerSeries₄ E, zX ϖ * h = f - cX (ϖ ^ (m + 2)) * linearPowerSeries ϖ a c := by
  subst ha hc
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 h0
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 h1
  let D := f - cX (ϖ ^ (m + 2)) * linearPowerSeries ϖ a c
  have d0 : D = xX * (q - cX (ϖ ^ (m + 2)) * cX c) := by
    simp only [D, linearPowerSeries, cX, map_mul, map_pow, map_zero, sub_zero] at hq ⊢
    linear_combination hq
  have d1 : D = (xX - cX ϖ) * (r - cX (ϖ ^ (m + 2)) * cX c) := by
    simp only [D, linearPowerSeries, cX, map_mul, map_pow, map_add] at hr ⊢
    linear_combination hr
  have z : PowerSeries.constantCoeff (r - cX (ϖ ^ (m + 2)) * cX c) = 0 := by
    have e := congrArg PowerSeries.constantCoeff (d0.symm.trans d1)
    rw [map_mul, map_mul] at e
    simpa [xX, cX, hϖ] using e
  obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.2 z
  refine ⟨h, ?_⟩
  show _ = D
  rw [d1, hh, zX, xX]
  ring

theorem map_mem_uniformizer_mul_maximalIdeal {ϖ : IntegerSubring₂ E} (h : IsUniformiserCubeDvd ϖ) {A : Dom E} {ι : IntegralPowerSeries₄ E →+* A} [IsLocalHom ι]
    (hι : ι (cX ϖ) = algebraMap (IntegerSubring₂ E) A ϖ) {r : IntegralPowerSeries₄ E} (hr : r ∈ piR ϖ) : ι r ∈ piM ϖ A := by
  refine (Ideal.mul_le.2 fun a ha b hb => ?_ : piR ϖ ≤ (piM ϖ A).comap ι) hr
  rw [Ideal.mem_comap, map_mul]
  have hb' : b ∈ maximalIdeal (IntegralPowerSeries₄ E) :=
    (Ideal.span_le.2 (by rintro _ (rfl | rfl); exacts [powerSeriesConst_mem_maximalIdeal (varpi_mem h), xX_mem_maximalIdeal])) hb
  refine Ideal.mul_mem_mul ?_ ((mem_maximalIdeal _).2 (map_nonunit ι _ ((mem_maximalIdeal _).1 hb')))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 ha
  rw [map_mul, hι]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem not_isUnit_of_mem_uniformizer_mul_maximalIdeal {ϖ : IntegerSubring₂ E} {A : Dom E} {x : A.R} (hx : x ∈ piM ϖ A) : ¬IsUnit x := by
  have h1 : piM ϖ A ≤ maximalIdeal A.R := Ideal.mul_le_right
  exact (mem_maximalIdeal x).1 (h1 hx)

theorem rescale_mul {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : S) {x y : Mat n R}
    (hx : ∀ i j, j < i → x i j = 0) (hy : ∀ i j, j < i → y i j = 0) (i j : Fin (n + 1)) :
    w ^ (j.val - i.val) * f ((x * y) i j) = ∑ l, w ^ (l.val - i.val) * f (x i l) * (w ^ (j.val - l.val) * f (y l j)) := by
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_or_ge l i with h | h
  · simp [hx i l h]
  rcases lt_or_ge j l with h' | h'
  · simp [hy l j h']
  have a : i.val ≤ l.val := h
  have b : l.val ≤ j.val := h'
  rw [map_mul, show j.val - i.val = (l.val - i.val) + (j.val - l.val) by omega, pow_add]
  ring

end ArtinAllFieldsProofs.CompletedGradedRing
