import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.GlobalUnitsVanish
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField PhiModuleTheory.PadicCompletionRank
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

lemma cont_lin (φ : CompletionsAboveP p K →ₗ[F0 p] F0 p) : Continuous φ := by
  obtain ⟨β, -⟩ := exists_basisV (p := p) (Module.finBasis ℚ K)
  have := Module.Finite.of_basis β
  exact φ.continuous_of_finiteDimensional

lemma natCast_ne_zero_baseField {n : ℕ} (hn : n ≠ 0) : ((n : ℕ) : F0 p) ≠ 0 := by
  rw [show ((n : ℕ) : F0 p) = padicCompletionEquiv p (n : ℚ_[p]) from (map_natCast _ n).symm]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)

def lv {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) (w : TT p K) (b : CompletionUnits w.1) : FinitePlaceCompletion w.1 :=
  lg p ((((b : (FinitePlaceCompletion w.1)ˣ) ^ M : (FinitePlaceCompletion w.1)ˣ)) : FinitePlaceCompletion w.1)

lemma localUnitLog_mul {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) (w : TT p K) (a b : CompletionUnits w.1) :
    lv hM w (a * b) = lv hM w a + lv hM w b := by
  unfold lv
  rw [Subgroup.coe_mul, mul_pow]
  exact lg_mul_of_mem_UW w (hM w _ a.2) (hM w _ b.2)

lemma localUnitLog_one {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) (w : TT p K) : lv hM w 1 = 0 := by
  unfold lv
  rw [OneMemClass.coe_one, one_pow, Units.val_one]
  exact lg_one_eq_zero w

lemma continuous_localUnitLog {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) (w : TT p K) : Continuous (lv hM w) := by
  obtain ⟨L, hL, hc, -⟩ := exists_continuous_padicLog_hom (F := FinitePlaceCompletion w.1) p (p0w w) (p1w w)
  let r : CompletionUnits w.1 → LocalUnitsNearOne w := fun b => ⟨(b : (FinitePlaceCompletion w.1)ˣ) ^ M, hM w _ b.2⟩
  have hr : Continuous r := Continuous.subtype_mk ((continuous_subtype_val (p := fun x : (FinitePlaceCompletion w.1)ˣ => x ∈ CompletionUnits w.1)).pow M) _
  have e : ∀ b, lv hM w b = (L (r b)).toAdd := fun b => (hL (r b)).symm
  have e' : lv hM w = fun b => (L (r b)).toAdd := funext e
  rw [e']
  exact continuous_toAdd.comp (hc.comp hr)

lemma find_b (φ : CompletionsAboveP p K →ₗ[F0 p] F0 p) (hφ : φ ≠ 0) {M : ℕ} (M0 : 0 < M)
    (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) :
    ∃ (w : TT p K) (b : CompletionUnits w.1), φ (Pi.single w (lv hM w b)) ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hφ (LinearMap.ext h)
  rw [← Finset.univ_sum_single y, map_sum] at hy
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  let φw : FinitePlaceCompletion w.1 →ₗ[F0 p] F0 p := φ ∘ₗ LinearMap.single (F0 p) (fun u : TT p K => FinitePlaceCompletion u.1) w
  have cw : Continuous φw := by
    have h := (cont_lin φ).comp (continuous_single (A := fun u : TT p K => FinitePlaceCompletion u.1) w)
    exact h
  obtain ⟨L, hL, -, hd⟩ := exists_continuous_padicLog_hom (F := FinitePlaceCompletion w.1) p (p0w w) (p1w w)
  obtain ⟨z, hz, ⟨u, k, hu⟩⟩ := hd.inter_open_nonempty {z | φw z ≠ 0} (isOpen_ne_fun cw continuous_const) ⟨y w, hw⟩
  refine ⟨w, ⟨u, mem_OU_of_mem_UW w u.2⟩, ?_⟩
  show φw (lv hM w ⟨u, _⟩) ≠ 0
  have e : lv hM w ⟨u, mem_OU_of_mem_UW w u.2⟩ = ((M * p ^ k : ℕ) : F0 p) • z := by
    unfold lv
    rw [lg_pow_of_mem_UW w u.2 M, hu, Algebra.smul_def, map_natCast]
    push_cast
    ring
  rw [e, map_smul, smul_eq_mul]
  exact mul_ne_zero (natCast_ne_zero_baseField (Nat.mul_ne_zero M0.ne' (pow_ne_zero k (Fact.out : p.Prime).ne_zero))) hz

lemma l_eq {M : ℕ} (hM : ∀ (w : TT p K), ∀ b ∈ CompletionUnits w.1, b ^ M ∈ LocalUnitsNearOne w) {a : G} {s : K ≃+* K} (ha : Acts a s)
    (w : TT p K) (b : CompletionUnits w.1) (b' : CompletionUnits (mvT ha w).1) (hb : ((b' : (FinitePlaceCompletion (mvT ha w).1)ˣ) : FinitePlaceCompletion (mvT ha w).1) = trT ha w ((b : (FinitePlaceCompletion w.1)ˣ) : FinitePlaceCompletion w.1)) :
    (Pi.single (mvT ha w) (lv hM (mvT ha w) b') : CompletionsAboveP p K) = CompletionsTransport ha (Pi.single w (lv hM w b) : CompletionsAboveP p K) := by
  rw [SS_pi_single]
  congr 1
  unfold lv
  have n1 : ‖((((b : (FinitePlaceCompletion w.1)ˣ) ^ M : (FinitePlaceCompletion w.1)ˣ)) : FinitePlaceCompletion w.1) - 1‖ < ‖(p : FinitePlaceCompletion w.1)‖ := hM w _ b.2
  have e : trT ha w ((((b : (FinitePlaceCompletion w.1)ˣ) ^ M : (FinitePlaceCompletion w.1)ˣ)) : FinitePlaceCompletion w.1) = (((b' : (FinitePlaceCompletion (mvT ha w).1)ˣ) ^ M : (FinitePlaceCompletion (mvT ha w).1)ˣ) : FinitePlaceCompletion (mvT ha w).1) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, hb]
  have n2 : ‖trT ha w ((((b : (FinitePlaceCompletion w.1)ˣ) ^ M : (FinitePlaceCompletion w.1)ˣ)) : FinitePlaceCompletion w.1) - 1‖ < ‖(p : FinitePlaceCompletion (mvT ha w).1)‖ := by
    rw [e]; exact hM _ _ b'.2
  have := map_padicLog₂ p (p0w w) (p1w w) (p0w (mvT ha w)) (p1w (mvT ha w)) (trT ha w).toRingHom (tr_ex ha w.1).1 n1 n2
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e] at this
  exact this.symm

end ArtinGaloisProofs.PadicHomomorphismExistence
