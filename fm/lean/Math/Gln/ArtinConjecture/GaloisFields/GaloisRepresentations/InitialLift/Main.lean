import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.Projectors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.MonomialSpan
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.LiftOfSeedRepresentation

section seed
variable {p : ℕ} [Fact p.Prime]
local instance instFintypeZMod : Fintype (ZMod p) := ZMod.fintype p

def toE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def L (X : GL (Fin p) (Ql p)) (e : ZMod p ≃ Fin p) :
    Matrix (Fin p) (Fin p) (Ql p) →ₗ[Ql p] Matrix (ZMod p) (ZMod p) (Ql p) where
  toFun Y := (X.val * Y * X⁻¹.val).submatrix e e
  map_add' Y Z := by rw [mul_add, add_mul]; rfl
  map_smul' c Y := by rw [mul_smul_comm, smul_mul_assoc]; rfl

variable (X : GL (Fin p) (Ql p)) (e : ZMod p ≃ Fin p)

theorem L_mul (Y Z : Matrix (Fin p) (Fin p) (Ql p)) : L X e (Y * Z) = L X e Y * L X e Z := by
  show (X.val * (Y * Z) * X⁻¹.val).submatrix e e = (X.val * Y * X⁻¹.val).submatrix e e * (X.val * Z * X⁻¹.val).submatrix e e
  rw [Matrix.submatrix_mul_equiv]
  simp [mul_assoc]

theorem L_one : L X e 1 = 1 := by
  show (X.val * 1 * X⁻¹.val).submatrix e e = 1
  rw [mul_one, Units.mul_inv, Matrix.submatrix_one_equiv]

theorem L_trace (Y : Matrix (Fin p) (Fin p) (Ql p)) : (L X e Y).trace = Y.trace := by
  show ∑ a, (X.val * Y * X⁻¹.val) (e a) (e a) = _
  rw [Equiv.sum_comp e fun i => (X.val * Y * X⁻¹.val) i i]
  exact Matrix.trace_units_conj X Y

theorem L_inj : Function.Injective (L X e) := by
  intro Y Z h
  have h' : X.val * Y * X⁻¹.val = X.val * Z * X⁻¹.val := by
    ext i j
    simpa [L] using congrFun (congrFun h (e.symm i)) (e.symm j)
  simpa [mul_assoc] using congrArg (fun W => X⁻¹.val * W * X.val) h'

theorem seed_holds (hpf : ProjFacts) : PropB4_2seed := by
  intro p _ δ s F E r X e t H₀ ψ hp7 hok fd hl hH₀ hmon htr hdiag hsep1 hsep2
  set H := Gal (kF δ F)
  obtain ⟨hP1, hP2, -⟩ := hpf p δ s F (OE E) r hp7 hok (isComplete_integers_of_finiteDimensional fd) hl
  obtain ⟨g₀, hg₀, hg₀s⟩ := exists_neg hok
  obtain ⟨e₀, he₀, hip, -⟩ := hP1 g₀ hg₀ hg₀s
  obtain ⟨σ, hσ, hσ2, hσ1, hσe⟩ := id he₀
  have hσw : chi s σ = -1 := by
    by_contra hne
    have hs : σ s = s := by
      by_contra hs
      exact hne (if_neg hs)
    let i : Fin p := ⟨p - 1, by omega⟩
    have h1 := hl.red σ (mem_gal_adjoin_iff_fixes.1 hσ).1 i i
    have h2 := hip.2.2 i i
    have h3 := congrFun (congrFun hσe i) i
    have hi : ¬ (p - 1 ≤ p / 2) := by omega
    simp [sg, eb, chi, hs, i, hi] at h1 h2 h3
    have h4 : (2 : OE E) ∈ Ring.jacobson (OE E) := by
      have e4 : (2 : OE E) = -(((r σ).val i i) - 1) - 2 * (e₀ i i - 1) := by linear_combination h3
      rw [e4]
      exact sub_mem (neg_mem h1) (Ideal.mul_mem_left _ _ h2)
    rw [jac_loc] at h4
    have h5 : ((p : OE E)) ∈ IsLocalRing.maximalIdeal (OE E) := p_mem
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have h6 : (1 : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := by
      have e6 : (1 : OE E) = (p : OE E) - (k : OE E) * 2 := by
        rw [(congrArg Nat.cast hk : (p : OE E) = ((2 * k + 1 : ℕ) : OE E))]; push_cast; ring
      rw [e6]
      exact sub_mem h5 (Ideal.mul_mem_left _ _ h4)
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h6)
  let rQ : G → Matrix (Fin p) (Fin p) (Ql p) := fun g => (push (toPadicAlgClosure E) r g).val
  let R : G → Matrix (ZMod p) (ZMod p) (Ql p) := fun g => L X e (rQ g)
  have hR : ∀ g ∈ H, Mon (R g) ((chi s g : ℤ) : ZMod p) (t g) := fun g hg a a' h => by
    have := hmon g hg a a' h
    simpa [R, rQ, L, Units.val_mul] using this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
    omega
  obtain ⟨τ, hτ, hτs, hτt⟩ := htr (-(t σ) / 2)
  have RR : ∀ g ∈ H, R g * R g⁻¹ = 1 ∧ R g⁻¹ * R g = 1 := fun g hg => by
    have h1 : push (toPadicAlgClosure E) r g⁻¹ = (push (toPadicAlgClosure E) r g)⁻¹ := by
      show Matrix.GeneralLinearGroup.map _ _ = _
      rw [r_inv hl hg, map_inv]
      rfl
    refine ⟨?_, ?_⟩ <;> simp only [R, rQ, ← L_mul, h1, Units.mul_inv, Units.inv_mul, L_one]
  let PQ : Set (Matrix (Fin p) (Fin p) (Ql p)) := (fun x : Matrix (Fin p) (Fin p) (OE E) => x.map (toPadicAlgClosure E)) '' InvolutionProjectors H r
  set S := Submodule.span (Ql p) (L X e '' PQ) with hS
  have hconj : ∀ g ∈ H, ∀ Y ∈ S, R g * Y * R g⁻¹ ∈ S := by
    intro g hg Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hY
      refine Submodule.subset_span ⟨_, ⟨_, projs_conj hl hg hx, rfl⟩, ?_⟩
      simp only [R, rQ, ← L_mul, push_val, r_inv hl hg, Matrix.map_mul]
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul]; exact S.add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact S.smul_mem c hy
  have hone : Mon (1 : Matrix (ZMod p) (ZMod p) (Ql p)) 1 0 := fun a a' h => Matrix.one_apply_ne (by simpa using h)
  have hw1 : ∀ g : G, g s = s → ((chi s g : ℤ) : ZMod p) = 1 := fun g h => by simp [chi, h]
  have hτm : Mon (R τ) 1 (t τ) := by simpa [hw1 τ hτs] using hR τ hτ
  have hτis : τ⁻¹ s = s := by
    conv_lhs => rw [← hτs]
    exact τ.symm_apply_apply s
  have hτim : Mon (R τ⁻¹) 1 (t τ⁻¹) := by simpa [hw1 _ hτis] using hR τ⁻¹ (inv_mem hτ)
  have hti : t τ⁻¹ + t τ = 0 := by
    have h := hτm.mul hτim
    rw [(RR τ hτ).1] at h
    have := h.uniq hone (one_mul 1) 0
    simpa using this
  have hσm : Mon (R σ) (-1) (t σ) := by simpa [hσw] using hR σ hσ
  let M := R τ * R σ * R τ⁻¹
  have hM : Mon M (-1) 0 := by
    have h := (hτm.mul hσm).mul hτim
    have e1 : 1 * -1 * t τ⁻¹ + (1 * t σ + t τ) = (0 : ZMod p) := by
      rw [eq_neg_of_add_eq_zero_left hti, hτt]
      field_simp
      ring
    rwa [e1, show (1 : ZMod p) * -1 * 1 = -1 by ring] at h
  have hσσ : R σ * R σ = 1 := by
    simp only [R, rQ, ← L_mul, push_val, ← Matrix.map_mul]
    rw [show (r σ).val * (r σ).val = 1 by rw [← Units.val_mul, hσ2, Units.val_one]]
    rw [Matrix.map_one _ (map_zero _) (map_one _), L_one]
  have hMM : M * M = 1 := by
    show R τ * R σ * R τ⁻¹ * (R τ * R σ * R τ⁻¹) = 1
    rw [show R τ * R σ * R τ⁻¹ * (R τ * R σ * R τ⁻¹) = R τ * (R σ * (R τ⁻¹ * R τ) * R σ) * R τ⁻¹ by noncomm_ring,
      (RR τ hτ).2, mul_one, hσσ, mul_one, (RR τ hτ).1]
  have hσQ : rQ σ = 1 - (2 : Ql p) • e₀.map (toPadicAlgClosure E) := by
    ext i j
    have h3 := congrArg (toPadicAlgClosure E) (congrFun (congrFun hσe i) j)
    simp [Matrix.one_apply, apply_ite (toPadicAlgClosure E)] at h3
    simp only [map_ofNat] at h3
    simp [rQ, push_val, Matrix.one_apply, h3]
  let m : ZMod p → Ql p := fun a => M (-a) a
  have hMeq : M = Matrix.of (fun a' a => if a' = -a then m a else 0) := by
    ext a' a
    by_cases h : a' = -a
    · simp [h, m]
    · simpa [h] using hM a a' (by simpa using h)
  have hm : ∀ a, m a ≠ 0 := fun a => by simpa [m] using hM.ne_zero hMM a
  have hm0 : m 0 = 1 := by
    have h1 : M.trace = m 0 := by
      rw [Matrix.trace, Finset.sum_eq_single (0 : ZMod p)]
      · simp [m, Matrix.diag]
      · intro b _ hb
        refine hM b b fun h => hb ?_
        have h' : (2 : ZMod p) * b = 0 := by linear_combination h
        exact (mul_eq_zero.1 h').resolve_left h2
      · simp
    rw [← h1]
    show (R τ * R σ * R τ⁻¹).trace = 1
    rw [Matrix.trace_mul_cycle, (RR τ hτ).2, one_mul, L_trace, hσQ, Matrix.trace_sub, Matrix.trace_one,
      Matrix.trace_smul]
    have ht := congrArg (toPadicAlgClosure E) (hP2 e₀ he₀).1
    rw [AddMonoidHom.map_trace, map_natCast] at ht
    rw [show (e₀.map (toPadicAlgClosure E)).trace = ((p / 2 : ℕ) : Ql p) from ht, Fintype.card_fin]
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    rw [show p / 2 = k by omega, (congrArg Nat.cast hk : (p : Ql p) = ((2 * k + 1 : ℕ) : Ql p))]
    push_cast
    simp
  have hP : (1 - Matrix.of (fun a' a => if a' = -a then m a else 0) : Matrix (ZMod p) (ZMod p) (Ql p)) ∈ S := by
    have hx : L X e (e₀.map (toPadicAlgClosure E)) ∈ S := Submodule.subset_span ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
    have h := hconj τ hτ _ (S.smul_mem (2 : Ql p) hx)
    rw [← hMeq]
    convert h using 1
    have hσ' : (2 : Ql p) • L X e (e₀.map (toPadicAlgClosure E)) = 1 - R σ := by
      simp only [R, hσQ, map_sub, map_smul, L_one, sub_sub_cancel]
    rw [hσ', mul_sub, sub_mul, mul_one, (RR τ hτ).1]
  have hshift : ∀ g ∈ H, ∀ c, Mon (R g) 1 c → ∀ Y ∈ S,
      (Matrix.of fun i j => R g i (i - c) * (R g j (j - c))⁻¹ * Y (i - c) (j - c)) ∈ S := by
    intro g hg c hc Y hY
    convert hconj g hg Y hY using 1
    ext i j
    rw [conj_shift hc (RR g hg).1 (RR g hg).2]
    rfl
  have hfull : S = ⊤ := by
    refine full (by omega) S m (fun a _ => hm a) hm0 hP ((fun g a => ψ a g) '' H₀) ?_ ?_ ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      have hd : ∀ a b, R g a b = if a = b then ψ a g else 0 := fun a b => by
        have := congrFun (congrFun (hdiag g hg) (e a)) (e b)
        rw [Matrix.diagonal_apply, Equiv.symm_apply_apply] at this
        simp only [e.injective.eq_iff] at this
        rw [← this]
        simp [R, rQ, L, Units.val_mul]
      have hd0 : Mon (R g) 1 0 := fun a a' h => by
        rw [hd, if_neg (by simpa using h)]
      refine ⟨fun a => ?_, fun Y hY => ?_⟩
      · simpa [hd] using hd0.ne_zero (RR g (hH₀ hg)).2 a
      · simpa [hd] using hshift g (hH₀ hg) 0 hd0 Y hY
    · intro a ha
      obtain ⟨g, hg, h⟩ := hsep1 a ha
      exact ⟨_, ⟨g, hg, rfl⟩, h⟩
    · intro a ha a' ha' h
      obtain ⟨g, hg, h⟩ := hsep2 a ha a' ha' h
      exact ⟨_, ⟨g, hg, rfl⟩, h⟩
    · intro c
      obtain ⟨g, hg, hgs, rfl⟩ := htr c
      have hgm : Mon (R g) 1 (t g) := by simpa [hw1 g hgs] using hR g hg
      refine ⟨fun i => R g i (i - t g), fun a => ?_, hshift g hg _ hgm⟩
      simpa using hgm.ne_zero (RR g hg).2 (a - t g)
  rw [hS, ← Submodule.map_span] at hfull
  show Submodule.span E _ = ⊤
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf0
  let φ : Matrix (Fin p) (Fin p) (Ql p) →ₗ[Ql p] Ql p :=
    { toFun := fun Y => ∑ i, ∑ j, Y i j * (f (Matrix.single i j 1) : E)
      map_add' := fun Y Z => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c Y => by simp [Finset.mul_sum, mul_assoc] }
  have hφ : ∀ Y : Matrix (Fin p) (Fin p) E, φ (Y.map fun x => (x : Ql p)) = (f Y : E) := by
    intro Y
    have e1 : f Y = ∑ i, ∑ j, Y i j * f (Matrix.single i j 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (Y i j) = Y i j • Matrix.single i j (1 : E) by simp, map_smul, smul_eq_mul]
    rw [e1]
    simp [φ]
  have hk : ∀ Y, φ Y = 0 := by
    intro Y
    have hY : Y ∈ Submodule.span (Ql p) PQ := by
      obtain ⟨Z, hZ, hZY⟩ : L X e Y ∈ (Submodule.span (Ql p) PQ).map (L X e) := hfull ▸ Submodule.mem_top
      rwa [L_inj X e hZY] at hZ
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨x, hx, rfl⟩ := hY
      have := hf (Submodule.subset_span ⟨x, hx, rfl⟩)
      rw [LinearMap.mem_ker] at this
      have h' := hφ (x.map fun o => (⟨o, o.2.1⟩ : E))
      rw [this, Matrix.map_map] at h'
      exact h'.trans (by simp)
    | zero => simp
    | add y z _ _ hy hz => simp [map_add, hy, hz]
    | smul c y _ hy => simp [map_smul, hy]
  refine LinearMap.ext fun Y => Subtype.ext ?_
  rw [← hφ, hk]
  simp

end seed

section b43
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem clear (fd : FiniteDimensional ℚ_[p] E) (c : E) :
    ∃ (k : ℕ) (o : OE E), (toE E o) = (p : E) ^ k * c := by
  have hp1 : ‖(p : Ql p)‖ < 1 := by exact_mod_cast norm_natCast_coefficientRing_lt_one (l := p) (E := E)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (show (0 : ℝ) < ‖(c : Ql p)‖ + 1 by positivity)) hp1
  have h : ‖((p : Ql p) ^ k * (c : Ql p))‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc ‖(p : Ql p)‖ ^ k * ‖(c : Ql p)‖ ≤ (‖(c : Ql p)‖ + 1)⁻¹ * (‖(c : Ql p)‖ + 1) :=
          mul_le_mul hk.le (by linarith) (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨k, ⟨((p : E) ^ k * c : E), ⟨SetLike.coe_mem _, ?_⟩⟩, rfl⟩
  show (((p : E) ^ k * c : E) : Ql p) ∈ Ol p
  rw [mem_padicClosureIntegers_iff_norm_le_one₂]
  push_cast
  exact h

theorem half (fd : FiniteDimensional ℚ_[p] E) (π : OO E →+* OE E) (ι : OE E → OO E)
    (hπ : ∀ o, π (ι o) = (p : OE E) * o) (hι : ∀ o w, ι o * w = ι (o * π w))
    (S : Submodule (OO E) (Matrix (Fin p) (Fin p) (OO E)))
    (hS : Submodule.span E ((fun Z : Matrix (Fin p) (Fin p) (OO E) => Z.map fun w => toE E (π w)) '' S) = ⊤)
    (X : Matrix (Fin p) (Fin p) (OO E)) : ∃ m : ℕ, (p : OO E) ^ m • (ι 1 • X) ∈ S := by
  have key : ∀ Y : Matrix (Fin p) (Fin p) E, ∃ (m : ℕ), ∃ Z ∈ S, ∀ i j, toE E (π (Z i j)) = (p : E) ^ m * Y i j := by
    intro Y
    have hY : Y ∈ Submodule.span E ((fun Z : Matrix (Fin p) (Fin p) (OO E) => Z.map fun w => toE E (π w)) '' S) :=
      hS ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨Z, hZ, rfl⟩ := hY
      exact ⟨0, Z, hZ, fun i j => by simp⟩
    | zero => exact ⟨0, 0, S.zero_mem, fun i j => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, Za, hZa, ea⟩ := hy
      obtain ⟨b, Zb, hZb, eb⟩ := hz
      refine ⟨a + b, (p : OO E) ^ b • Za + (p : OO E) ^ a • Zb, S.add_mem (S.smul_mem _ hZa) (S.smul_mem _ hZb),
        fun i j => ?_⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_pow, map_natCast, ea, eb]
      ring
    | smul c y _ hy =>
      obtain ⟨a, Za, hZa, ea⟩ := hy
      obtain ⟨k, o, ho⟩ := clear fd c
      refine ⟨1 + k + a, ι o • Za, S.smul_mem _ hZa, fun i j => ?_⟩
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast, hπ, ea, ho]
      ring
  obtain ⟨m, Z, hZ, eZ⟩ := key (X.map fun w => toE E (π w))
  refine ⟨m, ?_⟩
  have : (p : OO E) ^ m • (ι 1 • X) = ι 1 • Z := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hι, hι, one_mul, one_mul]
    have h : toE E (π ((p : OO E) ^ m * X i j)) = toE E (π (Z i j)) := by
      rw [eZ, Matrix.map_apply, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    exact congrArg ι (Subtype.ext (congrArg (fun x : E => (x : Ql p)) h))
  rw [this]
  exact S.smul_mem _ hZ

theorem spanImg (hpf : ProjFacts) (fd : FiniteDimensional ℚ_[p] E) {δ s : Qb} {F : Fld} (r : Rep p (OO E))
    (h7 : 7 ≤ p) (hok : Ok δ s F) (hl : IsLift δ s F r) (π : OO E →+* OE E)
    (hπj : ∀ a ∈ Ring.jacobson (OO E), π a ∈ Ring.jacobson (OE E))
    (hs : SpansE (Gal (kF δ F)) (push π r)) :
    Submodule.span E ((fun Z : Matrix (Fin p) (Fin p) (OO E) => Z.map fun w => toE E (π w)) ''
      (Submodule.span (OO E) (InvolutionProjectors (Gal (kF δ F)) r) : Set _)) = ⊤ := by
  have hl0 := isLift_push π hπj hl
  obtain ⟨hA1, hA2, -⟩ := hpf p δ s F (OO E) r h7 hok (isComplete_integerModel fd) hl
  obtain ⟨-, hB2, -⟩ := hpf p δ s F (OE E) (push π r) h7 hok (isComplete_integers_of_finiteDimensional fd) hl0
  obtain ⟨g, hg, hgs⟩ := exists_neg hok
  obtain ⟨x, hx, -, -⟩ := hA1 g hg hgs
  obtain ⟨σ, hσ, h1, h2, h3⟩ := id hx
  have hx0 : x.map π ∈ InvolutionProjectors (Gal (kF δ F)) (push π r) := by
    have e3 : (2 : OE E) • x.map π = 1 - (push π r σ).val := by
      refine Matrix.ext fun i j => ?_
      have := congrArg π (congrFun (congrFun h3 i) j)
      simpa [push_val, Matrix.one_apply, apply_ite π, map_ofNat] using this
    refine ⟨σ, hσ, ?_, fun h => ?_, e3⟩
    · show Matrix.GeneralLinearGroup.map π (r σ) * Matrix.GeneralLinearGroup.map π (r σ) = 1
      rw [← map_mul, h1, map_one]
    · rw [h, Units.val_one, sub_self] at e3
      have ht := congrArg (fun M : Matrix (Fin p) (Fin p) (OE E) => ((M.trace : OE E) : Ql p)) e3
      simp only [Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at ht
      have hx' := congrArg π (hA2 x hx).1
      rw [AddMonoidHom.map_trace, map_natCast] at hx'
      rw [show (x.map π).trace = ((p / 2 : ℕ) : OE E) from hx'] at ht
      push_cast at ht
      have : p / 2 ≠ 0 := by omega
      simp [this] at ht
  refine eq_top_iff.2 ?_
  rw [← hs]
  refine Submodule.span_mono ?_
  rintro _ ⟨e', he', rfl⟩
  obtain ⟨g', hg', rfl⟩ := (hB2 _ hx0).2 e' he'
  refine ⟨_, Submodule.subset_span (projs_conj hl hg' hx), ?_⟩
  show Matrix.map _ _ = _
  rw [push_val, show ((push π r g')⁻¹).val = (r g')⁻¹.val.map π by
    rw [push, ← map_inv]; rfl, ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

theorem b43_holds (hpf : ProjFacts) : B4_3 := by
  intro p _ δ s F E r h7 hok fd hl hs0 hs1
  have j0 : ∀ a ∈ Ring.jacobson (OO E), p0 E a ∈ Ring.jacobson (OE E) := fun a ha => by
    rw [jac_loc] at ha ⊢; exact (fiberProduct_mem_maximalIdeal_iff.1 ha).1
  have j1 : ∀ a ∈ Ring.jacobson (OO E), p1 E a ∈ Ring.jacobson (OE E) := fun a ha => by
    rw [jac_loc] at ha ⊢; exact (fiberProduct_mem_maximalIdeal_iff.1 ha).2
  set S := Submodule.span (OO E) (InvolutionProjectors (Gal (kF δ F)) r)
  let ι0 : OE E → OO E := fun o => pr ⟨(p : OE E) * o, Ideal.mul_mem_right _ _ p_mem⟩ 0
  let ι1 : OE E → OO E := fun o => pr 0 ⟨(p : OE E) * o, Ideal.mul_mem_right _ _ p_mem⟩
  have H0 := half fd (p0 E) ι0 (fun o => rfl) (fun o w => fiberProduct_ext (by simp [ι0, pr, p0, mul_assoc]) (by simp [ι0, pr, p1]))
    S (spanImg hpf fd r h7 hok hl _ j0 hs0)
  have H1 := half fd (p1 E) ι1 (fun o => rfl) (fun o w => fiberProduct_ext (by simp [ι1, pr, p0]) (by simp [ι1, pr, p1, mul_assoc]))
    S (spanImg hpf fd r h7 hok hl _ j1 hs1)
  have hsum : ι0 1 + ι1 1 = (p : OO E) :=
    fiberProduct_ext (by rw [map_add, map_natCast]; simp [ι0, ι1, pr, p0]) (by rw [map_add, map_natCast]; simp [ι0, ι1, pr, p1])
  have HX : ∀ X, ∃ m, (p : OO E) ^ m • X ∈ S := fun X => by
    obtain ⟨a, ha⟩ := H0 X
    obtain ⟨b, hb⟩ := H1 X
    refine ⟨a + b + 1, ?_⟩
    have := S.add_mem (S.smul_mem ((p : OO E) ^ b) ha) (S.smul_mem ((p : OO E) ^ a) hb)
    have e : (p : OO E) ^ (a + b + 1) • X =
        (p : OO E) ^ b • (p : OO E) ^ a • ι0 1 • X + (p : OO E) ^ a • (p : OO E) ^ b • ι1 1 • X := by
      simp only [smul_smul, ← add_smul]
      congr 1
      linear_combination (-(p : OO E) ^ (a + b)) * hsum
    rwa [e]
  choose m hm using fun ij : Fin p × Fin p => HX (Matrix.single ij.1 ij.2 1)
  let N := Finset.univ.sup m + 1
  refine ⟨2 * N, by simp [N], even_two_mul N, fun X => ?_⟩
  rw [Nat.mul_div_cancel_left N two_pos, Matrix.matrix_eq_sum_single X, Finset.smul_sum]
  refine S.sum_mem fun i _ => ?_
  rw [Finset.smul_sum]
  refine S.sum_mem fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : OO E) by simp, smul_comm,
    show N = (N - m (i, j)) + m (i, j) from (Nat.sub_add_cancel ((Finset.le_sup (Finset.mem_univ _)).trans
      (Nat.le_succ _))).symm, pow_add, mul_smul]
  exact S.smul_mem _ (S.smul_mem _ (hm (i, j)))

end b43
end ArtinGaloisProofs.LiftOfSeedRepresentation

theorem ArtinGalois.DeformationLinkStatements.seedLiftImplication_holds : ArtinGalois.DeformationLinkStatements.SeedLiftImplication := ArtinGaloisProofs.LiftOfSeedRepresentation.seed_holds
theorem ArtinGalois.DeformationLinkStatements.n_b43_holds : ArtinGalois.DeformationLinkStatements.N_b43 := ArtinGaloisProofs.LiftOfSeedRepresentation.b43_holds
