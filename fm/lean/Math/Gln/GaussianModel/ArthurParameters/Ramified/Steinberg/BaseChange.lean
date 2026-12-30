import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.Comparison
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.UnitaryTwist
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.SmoothVectors
import Gln.GaussianModel.ArthurParameters.BaseChange.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module Norms
open GaussianFoundations.Ideles (Place)
open KatoIdentity (localRep setting)
open KatoIdentity.Sign (InSpec)
open scoped AdeleRing
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] {v : Place E} {w : Place F} {c : Convenient v w} {θ : Gal(F/E)} {χ : ι → ℂˣ}

theorem exists_second {H R : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
    [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R] {ρ : Measure R} [ρ.IsHaarMeasure] {S : Level (G.points 𝔸[E]) R} {u} (h : Tamed G u S)
    (ne : v ≠ u) {ℓ : Tame v} {π : _ →* H ≃ₗᵢ[ℂ] H} [IsCont π] {ψ x} (mem : x ∈ eigenvectors G ℓ (π.comp (G.place v)) χ (S.smooth ρ π ψ)) (x0 : x ≠ 0)
    (fix : x ∈ fixed (π.comp (G.place u)) (setting G u).I) :
    ∃ η φ, IsEigen G ℓ (π.comp (G.place v)) χ φ ∧ IsEigen G (bare u) (π.comp (G.place u)) η φ ∧ Acts φ (S.smooth ρ π ψ) 1 := by
  have comm (g) : Commute (S.smooth ρ π ψ) (coset (π.comp (G.place u)) (setting G u).I g) :=
    (commute_coset (π := π.comp (G.place u)) (fun g => S.commute_op ρ π ψ (h.real g)) _ g).symm.mul_left (h.commute_level (KatoIdentity.full u) π g)
  have comm' (μ g) : Commute (shift G ℓ (π.comp (G.place v)) μ) (coset (π.comp (G.place u)) (setting G u).I g) := (commute_coset (π := π.comp (G.place v))
    (fun x => (commute_coset (π := π.comp (G.place u)) (fun y => (commute_places G ne x y).symm.map (op π)) _ g).symm) _ _).smul_left _
  generalize S.smooth ρ π ψ = T, π.comp (G.place v) = σ, π.comp (G.place u) = τ at *
  let W := eigenvectors G ℓ σ χ T
  have : CompleteSpace W := IsClosed.completeSpace_coe (hs := .and (isClosed_eq (by fun_prop) continuous_id) (by
    simp only [Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)))
  obtain ⟨η, φ, stay, second⟩ := KatoIdentity.Sign.exists_eigen G u τ (commute_starProjection (V := W) fun g y m =>
    ⟨by simpa [m.1] using DFunLike.congr_fun (comm g).eq y, fun μ p => by simpa [m.2 μ p] using DFunLike.congr_fun (comm' μ g).eq y⟩) x0 fix (W.starProjection_eq_self_iff.2 mem)
  have key {A : H →L[ℂ] H} {a} (e : ∀ y ∈ W, A y = a • y) : Acts φ A a := KatoIdentity.Sign.acts_cancel
    (by rw [show A * W.starProjection = a • W.starProjection from ContinuousLinearMap.ext fun y => e _ (W.starProjection_apply_mem y)]; exact stay.smul a) stay one_ne_zero
  exact ⟨_, φ, ⟨(second (bare u)).1, fun μ p => key fun _ m => m.2 μ p⟩, second _, key fun _ m => m.1.trans (one_smul ..).symm⟩

section
variable {G} (ρ : Measure (RealGroup G E)) [ρ.IsHaarMeasure] {ℓ : Tame v} {M : ℕ} {u : Place E}

theorem exists_vector [ρ.IsMulRightInvariant] (h : Occurs G ℓ χ) (tight : ¬Escapes G ℓ χ) : ∃ a ≠ 0, ∀ M, a ∣ M → ∀ lev : IsLevel G v (level G v M),
    ∃ ψ, Damps ρ ψ ∧ ∃ x ≠ 0, x ∈ eigenvectors G ℓ (localRep G v) χ (lev.toLevel.smooth ρ (automorphic G E) ψ) := by
  obtain ⟨φ, smooth, eigen⟩ := h
  obtain ⟨x, x0, exact⟩ := exists_exact eigen.1 fun null => tight ⟨φ, smooth, eigen, null⟩
  obtain ⟨a, a0, small⟩ := exists_principal (isSmooth_const (automorphic G E) x _ (half_pos (norm_pos_iff.2 x0)))
  refine ⟨a, a0, fun M p lev => ?_⟩
  have tamed : Tamed G v lev.toLevel := ⟨real_place G, lev.component, lev.place⟩
  have mem {g} (m : g ∈ level G v M) (p : toReal G E g = 1) (q : G.component v g = 1) : g ∈ Norms.principal G E M := by
    rw [ext_away v (g := g) (h := away G v g) (by simpa) (by simpa) (by simp)]; exact (mem_level.1 m).1
  obtain ⟨ψ, φ, d, eigen, acts⟩ := tamed.exists_test ℓ (automorphic G E) ρ x0 (fun μ p => exact _ _ (eigen.2 μ p)) fun g m => small M p g (mem m.1.1 m.1.2 m.2) m.1.2 0
  obtain ⟨x, x0, exact⟩ := exists_exact eigen.1 ((tamed.isolated d (fun φ a b c => tight ⟨φ, a, b, c⟩) (exists_thin G ℓ)).tight φ eigen acts)
  exact ⟨ψ, d, x, x0, (exact _ _ acts).trans (one_smul ..), fun μ p => exact _ _ (eigen.2 μ p)⟩

theorem smooth_eq_self {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : _ →* H ≃ₗᵢ[ℂ] H} [IsCont π] {L ψ x} (h : IsLevel G v L)
    (e : h.toLevel.smooth ρ π ψ x = x) : (∀ g ∈ L, toReal G E g = 1 → π g x = x) ∧ ∀ L' ≤ L, ∀ h : IsLevel G v L', h.toLevel.smooth ρ π ψ x = x := by
  have fix : x ∈ fixed π h.toLevel.K := by rw [← e, Level.smooth_eq]; exact proj_mem π _ _
  refine ⟨fun g p q => fix g ⟨p, q⟩, fun L' le k => ?_⟩
  rw [Level.smooth, mul_apply_eq_comp, proj_eq_self.2] at e ⊢
  exacts [e, fun g m => fix g ⟨le m.1, m.2⟩, fix]

theorem place_mem_level (ne : v ≠ u) (unit : ‖(M : u.adicCompletion E)‖ = 1) {y} (m : y ∈ G.integral u) : G.place u y ∈ level G v M := by
  refine mem_level.2 ⟨away_mem v (Norms.mem_principal.2 fun z => ?_), by simp [component_place_ne, ne]⟩
  obtain rfl | ne := eq_or_ne z u
  · rw [component_place, mem_cong_unit unit]; exact fun a b => GaussianFoundations.Ideles.mem_integers.1 ((G.mem_integral_iff z).1 m a b)
  simp [component_place_ne, ne]

end

theorem occurs_lift (h : Occurs G c.tame χ) (tight : ¬Escapes G c.tame χ) (ne : θ ≠ 1) (descends : Descends G θ) (big : Large G (finrank E F)) : Occurs G (.whole w) χ := by
  obtain ⟨m, ⟨S⟩⟩ := exists_splitting G θ c.prime c.odd ne
  obtain ⟨ρ, _, _⟩ : ∃ ρ : Measure (RealGroup G E), ρ.IsHaarMeasure ∧ ρ.IsMulRightInvariant := ⟨(isLevel G v one_ne_zero).toLevel.push (G.haar E), inferInstance, inferInstance⟩
  obtain ⟨a, a0, small⟩ := exists_vector ρ h tight
  obtain ⟨b, b0, good⟩ := exists_good c ne
  obtain ⟨M, pos, p, q⟩ : ∃ M ≠ 0, a ∣ M ∧ b ∣ M := ⟨a * b, by simp [a0, b0]⟩
  obtain ⟨ψ, d, x, x0, mem⟩ := small M p (isLevel G v pos)
  obtain ⟨fix, finer⟩ := smooth_eq_self ρ _ mem.1
  obtain ⟨u', moved, out⟩ := exists_moved ne pos
  obtain ⟨u, above⟩ : ∃ u, below (algebraMap E F) u' = u := ⟨_, rfl⟩
  obtain ⟨L', h⟩ := exists_lifts₂ c big S pos (good M q) above moved
  have unit := (GaussianFoundations.Ideles.norm_nat_le u M).eq_of_not_lt fun lt => out ((GaussianFoundations.Ideles.norm_int_lt_iff u' _).1 (by simpa using (localMap_lt_one above).2 lt))
  have le : level₂ G M v {u} ≤ level G v M := fun g m => by
    rw [ext_at u (g := g) (h := off G {u} g * G.place u (G.component u g)) (by simp) (by simp) (by simp +contextual [component_place_ne])]
    exact mul_mem (mem_level₂.1 m).1 (place_mem_level h.ne unit (h.level.integral g m u))
  obtain ⟨η, φ, first, second, acts⟩ := exists_second G (χ := χ) (ρ := ρ) (ψ := ψ) (ℓ := c.tame) (π := automorphic G E) h.tamed h.ne ⟨finer _ le h.level, mem.2⟩ x0
    fun y m => fix _ (place_mem_level h.ne unit ((setting G u).le m)) (real_place G y)
  exact h.occurs descends d tight first second acts

theorem eventually_lifts : ∀ᶠ N in atTop, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (v : Place E) (w : Place F) (c : Convenient v w),
    finrank E F = N → ∀ χ, Dominant χ⁻¹ → Occurs G c.tame χ → InSpec (setting G w) (localRep G w) χ := by
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih
  filter_upwards [eventually_large G, eventually_transfers G, eventually_all.2 fun i => ih _ (e ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (by simp)) (omitNode G i) rfl]
  rintro _ big descends ih E F _ _ _ _ _ v w c rfl χ dom h
  by_cases escapes : Escapes G c.tame χ
  · obtain ⟨i, W, inv, no⟩ := Cusp.exists_constant escapes
    obtain ⟨u, pos, one, h⟩ := Cusp.occurs_levi _ W inv no
    refine fun t s => le_of_eq_of_le (by rw [KatoIdentity.eval_turn, s]) (InSpec.induce (χ := turn χ u) (ih i E F v w c rfl _ (fun j => ?_) h) (by rwa [char_turn]) t s)
    refine le_of_le_of_eq ?_ ((norm_char _ χ⁻¹).symm.trans congr(‖$(map_inv (char (u • C.simple j).co) χ).1‖))
    exact Real.one_le_exp (Finset.sum_nonneg fun k _ => mul_nonneg (Int.cast_nonneg (Cartan.Root.pos_iff_co.1 (pos j) k)) (Real.log_nonneg (dom k)))
  have := c.galois
  obtain ⟨θ, ne⟩ := @exists_ne _ (Finite.one_lt_card_iff_nontrivial.1 (IsGalois.card_aut_eq_finrank E F ▸ c.prime.one_lt)) 1
  exact KatoIdentity.Sign.inSpec_of_occurs (occurs_lift G h escapes ne ((descends E F v w c rfl).1 θ ne) (big c.prime)) dom rfl fun _ => Tame.mem_whole.2

theorem baseChange : ∃ N : ℕ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (v : Place E) (w : Place F), Convenient v w → N < finrank E F →
    ∀ χ, InSpec (setting G v) (localRep G v) χ → InSpec (setting G w) (localRep G w) (χ ^ w.asIdeal.inertiaDeg (𝓞 E)) :=
  (eventually_atTop.1 (eventually_lifts G)).imp fun _ h E F _ _ _ _ _ v w c big χ mem t s => not_lt.1 fun lt => by
    have e (t) : (∀ χ, KatoIdentity.eval χ (KatoIdentity.push (c.tame.d • .id) t) = KatoIdentity.eval (χ ^ c.tame.d) t) ∧
        ∀ u : C.Weyl, KatoIdentity.coact u (KatoIdentity.push (c.tame.d • .id) t) = KatoIdentity.push (c.tame.d • .id) (KatoIdentity.coact u t) :=
      KatoIdentity.poly_induction t (by simp [KatoIdentity.Sign.char_pow, -map_pow, -nsmul_eq_mul]) (by simp +contextual) (by simp +contextual)
    have sym : KatoIdentity.Symm C _ := fun u => ((e t).2 u).trans (congrArg _ (s u))
    obtain ⟨η, -, -, lt, dom, occurs⟩ := KatoIdentity.Sign.exists_form sym (norm_nonneg _) (lt.trans_le ((e t).1 χ ▸ mem _ sym :))
    exact lt.not_ge ((e t).1 η ▸ h _ big.le E F v w c rfl _ (fun i => by simpa using one_le_pow₀ (dom i)) (occurs c.tame) t s)

theorem exists_tower (h : InSpec (setting G v) (localRep G v) χ) : ∃ M ≠ 0, ∀ j ≠ 0, ∀ r, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (w : Place F),
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ (1 + M * j) ∧ r ≤ w.asIdeal.ramificationIdx ℤ ∧ InSpec (setting G w) (localRep G w) (χ ^ (1 + M * j)) := by
  obtain ⟨N, change⟩ := baseChange G
  let Q : GaloisExtensionPrimes.Property := fun F _ _ w => ∃ k, w.asIdeal.absNorm = v.asIdeal.absNorm ^ k ∧ InSpec (setting G w) (localRep G w) (χ ^ k)
  have A : Ascends N Q := fun E F _ _ _ _ _ u w c big ⟨k, e, h⟩ => have := c.liesOver
    ⟨k * _, by rw [pow_mul, ← e, Ideal.absNorm_pow_inertiaDeg u.asIdeal w.asIdeal], pow_mul χ k _ ▸ change E F u w c big _ h⟩
  have two := NumberField.HeightOneSpectrum.one_lt_absNorm v
  refine ⟨(N + v.asIdeal.absNorm).factorial, Nat.factorial_ne_zero _, fun j ne r => ?_⟩
  have large (p) (prime : p.Prime) (d : p ∣ 1 + (N + v.asIdeal.absNorm).factorial * j) : N + v.asIdeal.absNorm < p :=
    not_le.1 fun le => prime.not_dvd_one ((Nat.dvd_add_left ((prime.dvd_factorial.2 le).mul_right j)).1 d)
  obtain ⟨d, prime, m, e⟩ := Nat.exists_prime_and_dvd (n := 1 + (N + v.asIdeal.absNorm).factorial * j) (by simp [ne, Nat.factorial_ne_zero])
  rw [e] at large ⊢
  have := large d prime (by simp)
  obtain ⟨r, le, start⟩ := A.reaches (v := v) ⟨1, by simpa⟩ prime (by omega) (by omega) r
  obtain ⟨F, _, _, w, ⟨k, p, h⟩, q, rfl⟩ : GaloisExtensionPrimes.Reaches Q (v.asIdeal.absNorm ^ (d * m)) r := by
    clear e
    induction m using induction_on_primes with
    | zero => have := large 2 Nat.prime_two (by simp); omega
    | one => simpa
    | prime_mul p m prime ih =>
      obtain ⟨F, _, _, w, h, e, rfl⟩ := ih fun l a b => large l a (b.trans ⟨p, by ring⟩)
      have := large p prime ⟨d * m, by ring⟩
      simpa [e, ← pow_mul, mul_assoc, mul_comm m] using A.step h (exists_inert' w prime (by omega)
        fun k => Nat.not_dvd_of_pos_of_lt two.pos (by omega) (prime.dvd_of_dvd_pow (e ▸ k))) (by omega)
  exact ⟨F, _, _, w, q, le, Nat.pow_right_injective two (p.symm.trans q) ▸ h⟩

end ArthurParameters.Change.Steinberg
