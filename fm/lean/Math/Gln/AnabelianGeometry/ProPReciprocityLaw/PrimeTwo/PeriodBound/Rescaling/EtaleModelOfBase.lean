import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.IntegralityAtTwo
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.IntegralModel
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.Sheets
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale

open Filter MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing.L MvPolynomial

variable {ι : ℂ →+* ℂ_[2]} {K₀ K K' : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g}

def rescaledBase (Φ : Raw K₀ n g) (Y : Sc K n) : Subring (BaseFunction Φ) := RegK (rescaleFamily Φ Y 1) K

def polynomialOnBase (Φ : Raw K₀ n g) (Q : MvPolynomial (Fin n) ℂ) : BaseFunction Φ := fun τ => eval (Φ.y τ) Q

section generators

variable {Y : Sc K n}

theorem const_mem_rescaledBase {c : ℂ} (hc : c ∈ IntegersAwayFrom₂ K Y.b) : cst Φ c ∈ rescaledBase Φ Y := const_mem_regularFunctions_of_mem_localizedIntegers (Φ := rescaleFamily Φ Y 1) hc

theorem coord_mem_rescaledBase (i : Fin n) : (fun τ : Φ.T => Y.s⁻¹ * (Φ.y τ i - Y.y₀ i)) ∈ rescaledBase Φ Y :=
  twistedConjugate_mem (Φ := rescaleFamily Φ Y 1) i

theorem scaled_primitive_mem_rescaledBase : (fun τ : Φ.T => Y.κ * Φ.a τ) ∈ rescaledBase Φ Y := a_mem (Φ := rescaleFamily Φ Y 1)

theorem inv_discriminant_mem_rescaledBase (hb : Y.b ≠ 0) : (fun τ : Φ.T => (aeval (Y.s⁻¹ • (Φ.y τ - Y.y₀)) Y.d)⁻¹) ∈ rescaledBase Φ Y :=
  inv_denominator_mem_regular (Φ := rescaleFamily Φ Y 1) hb

theorem rescaledBase_le_of_generators_mem {A : Subring (BaseFunction Φ)} (hc : ∀ c ∈ IntegersAwayFrom₂ K Y.b, cst Φ c ∈ A)
    (hy : ∀ i, (fun τ : Φ.T => Y.s⁻¹ * (Φ.y τ i - Y.y₀ i)) ∈ A) (ha : (fun τ : Φ.T => Y.κ * Φ.a τ) ∈ A)
    (hd : (fun τ : Φ.T => (aeval (Y.s⁻¹ • (Φ.y τ - Y.y₀)) Y.d)⁻¹) ∈ A) : rescaledBase Φ Y ≤ A :=
  regK_le (Φ := rescaleFamily Φ Y 1) A hc hy ha hd

theorem const_mul_polynomialOnBase_mem_rescaledBase (hs : Y.s ≠ 0) {κ : ℂ} {Q : MvPolynomial (Fin n) ℂ}
    (h : C κ * sb Y.y₀ Y.s Q ∈ PW _ (IntegersAwayFrom₂ K Y.b)) : cst Φ κ * polynomialOnBase Φ Q ∈ rescaledBase Φ Y :=
  mem_eq (aeval_mem_of_mem_coeffSubring (rescaledBase Φ Y) (fun _ => const_mem_rescaledBase) coord_mem_rescaledBase h) fun τ => by
    refine .trans ?_ (comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ : Φ.T => ℂ) τ) _).symm
    rw [aeval_eq_eval, map_mul, eval_C]
    exact congrArg (κ * ·) (eval_affineSubst Y.y₀ (Φ.y τ) hs Q).symm

end generators

theorem eventually_gauss {x : Fin n → ℂ} {Q : MvPolynomial (Fin n) ℂ} (h : eval x Q ∈ W ι) :
    ∀ᶠ N : ℕ in atTop, ∀ y₀ : Fin n → ℂ, (∀ i, (2 ^ N)⁻¹ * (x i - y₀ i) ∈ W ι) →
      sb y₀ (2 ^ N) Q ∈ PW _ (W ι) := by
  obtain ⟨k, hk⟩ := gauss h
  filter_upwards [eventually_ge_atTop k] with N hN y₀ hy
  have eq (i) : C (x i) + C ((2 : ℂ) ^ N) * (X i - C ((2 ^ N)⁻¹ * (x i - y₀ i))) =
      C (y₀ i) + C (2 ^ N) * X i := by
    rw [mul_sub (C _), ← map_mul, mul_inv_cancel_left₀ (by simp), map_sub]
    ring
  simpa only [Nat.cast_ofNat, eq, sb] using hk N hN _ fun i => sub_mem (X_mem_coeffSubring₂ i) (C_mem_coeffSubring₂ (hy i))

theorem exists_denominator [FiniteDimensional ℚ K] {S : Set (MvPolynomial (Fin n) ℂ)} (hS : S.Finite)
    (h : ∀ Q ∈ S, Q ∈ PW _ (sr K) ∧ Q ∈ PW _ (W ι)) :
    ∃ κ ∈ IntegersAwayFrom₂ K 1, ‖ι κ‖ = 1 ∧ ∀ Q ∈ S, C κ * Q ∈ PW _ (IntegersAwayFrom₂ K 1) := by
  obtain ⟨κ, mem, unit, clears⟩ := kappa (K := K) (io := ι) (S := ⋃ Q ∈ S, (Q.coeffs : Set ℂ))
    (hS.biUnion fun _ _ => Finset.finite_toSet _) fun a ha => by
      obtain ⟨Q, hQ, ha⟩ := Set.mem_iUnion₂.1 ha
      obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨mem_coeffSubring_iff.1 (h Q hQ).1 μ, mem_coeffSubring_iff.1 (h Q hQ).2 μ⟩
  refine ⟨κ, mem, unit, fun Q hQ => mem_coeffSubring_iff.2 fun μ => ?_⟩
  rw [coeff_C_mul]
  by_cases zero : Q.coeff μ = 0
  · simp [zero]
  · exact clears _ (Set.mem_iUnion₂.2 ⟨Q, hQ, coeff_mem_coeffs μ zero⟩)

theorem exists_admissible_rescaling [FiniteDimensional ℚ K] {γ s κ : ℂ} {A B U : Polynomial (MvPolynomial (Fin n) ℂ)}
    {D : MvPolynomial (Fin n) ℂ} {y₀ : Fin n → ℂ} {b : ℕ} (E : Eqn Φ K' γ A D) (le : K₀ ≤ K) (hb : b ≠ 0)
    (hγ : γ ∈ K) (γ0 : γ ≠ 0) (hs : s ∈ K) (s0 : s ≠ 0) (hκ : κ ∈ IntegersAwayFrom₂ K b) (κ0 : κ ≠ 0) (hy : ∀ i, y₀ i ∈ K)
    (degree : B.degree < A.degree) (bezout : U * A + B * A.derivative = .C D)
    (clears : ∀ Q ∈ insert D (Set.range A.coeff ∪ Set.range B.coeff), C κ * sb y₀ s Q ∈ PW _ (IntegersAwayFrom₂ K b)) :
    ∃ (d : MvPolynomial (Fin n) (IntegersAwayFrom₂ K b)) (r : ℕ), Adm Φ ⟨b, d, y₀, s, κ⟩ ∧
      ∀ y, aeval (s⁻¹ • (y - y₀)) d = κ ^ (r + 2) * eval y D := by
  let σ := (sb y₀ s).toRingHom
  have hσ (y) : (eval (s⁻¹ • (y - y₀))).comp σ = eval y := RingHom.ext (eval_affineSubst y₀ y s0)
  obtain ⟨r, d, A₀, u, v, hd, monic, bezout₀, hA₀⟩ := etale_lift (map (σ := Fin n) (IntegersAwayFrom₂ K b).subtype)
    (map_injective _ Subtype.val_injective) (κ := C κ) (κ' := C κ⁻¹) (D := σ D) (A := A.map σ)
    (B := B.map σ) (U := U.map σ) (by rw [← map_mul, mul_inv_cancel₀ κ0, map_one]) (C_mem_coeffSubring₂ hκ) (E.mon.1.map σ)
    (by rw [E.mon.1.natDegree_map]
        exact Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_natDegree degree.le))
    (by simpa using congrArg (Polynomial.map σ) bezout)
    (fun k => by rw [Polynomial.coeff_map]; exact clears _ (.inr (.inl ⟨k, rfl⟩)))
    (fun k => by rw [Polynomial.coeff_map]; exact clears _ (.inr (.inr ⟨k, rfl⟩))) (clears _ (.inl rfl))
  have value (y) : aeval (s⁻¹ • (y - y₀)) d = κ ^ (r + 2) * eval y D := by
    have := congrArg (eval (s⁻¹ • (y - y₀))) hd
    rw [map_mul, map_pow, eval_C, ← RingHom.comp_apply _ σ, hσ] at this
    exact (RingHom.congr_fun (LevelRing.L.eval_map _) d).symm.trans this
  have κK := mem_field_of_mem_localizedIntegers₂ hκ
  refine ⟨d, r, ⟨le, ‹_›, hb, ⟨hy, hs, κK⟩, ⟨s0, κ0⟩, ⟨κ ^ (r + 2) * γ, mul_mem (pow_mem κK _) hγ,
    mul_ne_zero (pow_ne_zero _ κ0) γ0, fun τ => (value _).trans (by rw [E.D_eq, mul_assoc])⟩,
    A₀, u, v, monic, bezout₀, fun τ hτ => ?_⟩, value⟩
  have root := ((E.root τ hτ).2 _).2 ⟨τ, hτ, rfl, rfl⟩
  rw [← hσ, ← Polynomial.eval₂_map] at root
  have := Polynomial.scaleRoots_eval₂_eq_zero (s := C κ) _ root
  rw [← hA₀, Polynomial.eval₂_map, eval_C] at this
  rwa [← LevelRing.L.eval_map]

structure IsCentred (ι : ℂ →+* ℂ_[2]) (Φ : Raw K₀ n g) (Y : Sc K n) (b N : ℕ) (y₀ : Fin n → ℂ) : Prop where
  adm : Adm Φ Y
  b_eq : Y.b = b
  s_eq : Y.s = 2 ^ N
  origin : Y.y₀ = y₀
  κ_mem : Y.κ ∈ IntegersAwayFrom₂ K 1
  norm_d : ∀ x : Fin n → ℂ, (∀ i, ‖ι (x i)‖ < 1) → ‖ι (aeval x Y.d)‖ = 1
  place : ∀ c ∈ IntegersAwayFrom₂ K 1, ‖ι c‖ < 1 → ∃ k : ℕ, cst Φ (c ^ k / 2) ∈ rescaledBase Φ Y

def HasModels (ι : ℂ →+* ℂ_[2]) (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (b : ℕ) (w : Fin n → ℂ)
    (F : Set (BaseFunction Φ)) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ K₁ ≥ K, FiniteDimensional ℚ K₁ → ∀ y₀ : Fin n → ℂ, (∀ i, y₀ i ∈ K₁) →
    (∀ i, ‖ι ((2 ^ N)⁻¹ * (Φ.y w i - y₀ i))‖ < 1) → ∃ Y : Sc K₁ n, IsCentred ι Φ Y b N y₀ ∧ F ⊆ rescaledBase Φ Y

variable {w : Fin n → ℂ} {b : ℕ} (hP : LevelRing.Pre Φ) (hw : w ∈ Φ.T) (hb : Odd b)
  (ha : ∀ τ ∈ LevelRing.Ovr Φ w, ‖ι (Φ.a τ)‖ ≤ 1 ∧ ∀ τ' ∈ LevelRing.Ovr Φ w, Φ.a τ = Φ.a τ' ∨ ‖ι (Φ.a τ - Φ.a τ')‖ = 1)
include hP hw hb ha

theorem hasModels {γ : ℂ} {A D} (E : Eqn Φ K γ A D) (le : K₀ ≤ K) (hγ : γ ∈ K)
    (unit : ‖ι (eval (Φ.y w) D)‖ = 1) {G : Set (MvPolynomial (Fin n) ℂ)} (finite : G.Finite)
    (hG : ∀ Q ∈ G, Q ∈ PW _ (sr K) ∧ eval (Φ.y w) Q ∈ W ι) :
    HasModels ι Φ K b w ({fun τ : Φ.T => Φ.a τ, (polynomialOnBase Φ D)⁻¹} ∪ polynomialOnBase Φ '' G) := by
  have γ0 : γ ≠ 0 := fun h => by simp [E.D_eq, h] at unit
  obtain ⟨intA, intB⟩ := eqn_int E hw unit ha
  obtain ⟨U, B, degree, ratB, bezout⟩ := E.bez
  let S := insert D (Set.range A.coeff ∪ Set.range B.coeff) ∪ G
  have finS : S.Finite := ((A.finite_range_coeff.union B.finite_range_coeff).insert D).union finite
  have hS : ∀ Q ∈ S, Q ∈ PW _ (sr K) ∧ eval (Φ.y w) Q ∈ W ι := by
    rintro Q ((rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩) | h)
    exacts [⟨E.mon.2.2, unit.le⟩, ⟨E.mon.2.1 k, intA k⟩, ⟨ratB k, intB B degree (.inl ⟨U, bezout⟩) k⟩, hG Q h]
  filter_upwards [finS.eventually_all.2 fun Q hQ => eventually_gauss (hS Q hQ).2]
    with N hN K₁ le₁ fin y₀ hy near
  have sK : (2 : ℂ) ^ N ∈ K₁ := pow_mem (ofNat_mem K₁ 2) N
  have s0 : (2 : ℂ) ^ N ≠ 0 := by simp
  obtain ⟨T, finT, hT, place⟩ := exists_only_place ι K₁
  obtain ⟨κ, hκ, unitκ, clears⟩ := exists_denominator (ι := ι) (K := K₁)
    ((finS.union (finT.image C)).image (sb y₀ (2 ^ N))) <| by
      rintro _ ⟨Q, hQ | ⟨x, hx, rfl⟩, rfl⟩
      · exact ⟨aeval_mem_of_mem_coeffSubring _ (fun a h => C_mem_coeffSubring₂ (le₁ h))
          (fun i => add_mem (C_mem_coeffSubring₂ (hy i)) (mul_mem (C_mem_coeffSubring₂ sK) (X_mem_coeffSubring₂ i))) (hS Q hQ).1,
          hN Q hQ y₀ fun i => (near i).le⟩
      · rw [sb, aeval_C]
        exact ⟨C_mem_coeffSubring₂ (hT x hx).1, C_mem_coeffSubring₂ (hT x hx).2⟩
  replace clears (Q) (hQ : Q ∈ S ∪ C '' T) := coeffSubring_mono (integersAway_one_le b) (clears _ ⟨Q, hQ, rfl⟩)
  have κ0 : κ ≠ 0 := fun h => by simp [h] at unitκ
  obtain ⟨d, r, adm, value⟩ := exists_admissible_rescaling E (le.trans le₁) hb.pos.ne' (le₁ hγ) γ0 sK s0 (integersAway_one_le b hκ) κ0 hy
    degree bezout fun Q hQ => clears Q (.inl (.inl hQ))
  let Y : Sc K₁ n := ⟨b, d, y₀, 2 ^ N, κ⟩
  have memκ : cst Φ κ ∈ rescaledBase Φ Y := const_mem_rescaledBase (integersAway_one_le _ hκ)
  have inv : (fun τ : Φ.T => (κ ^ (r + 2) * polynomialOnBase Φ D τ)⁻¹) ∈ rescaledBase Φ Y :=
    mem_eq (inv_discriminant_mem_rescaledBase adm.b_ne) fun τ => congrArg Inv.inv (value _).symm
  have cancel {f : BaseFunction Φ} (h : cst Φ κ * f ∈ rescaledBase Φ Y) : f ∈ rescaledBase Φ Y := by
    refine mem_eq (mul_mem (mul_mem (mul_mem (pow_mem memκ r)
      (const_mul_polynomialOnBase_mem_rescaledBase (Y := Y) s0 (clears D (.inl (.inl (.inl rfl)))))) inv) h) fun τ => ?_
    have : polynomialOnBase Φ D τ ≠ 0 := (E.D_eq _).trans_ne (mul_ne_zero γ0 (hP.dom.2.2 τ τ.2).1)
    simp only [Pi.mul_apply, Pi.pow_apply, constFunction_apply_eq]
    field_simp
    ring
  have mem (Q) (hQ : Q ∈ S ∪ C '' T) := cancel (const_mul_polynomialOnBase_mem_rescaledBase (Y := Y) s0 (clears Q hQ))
  refine ⟨Y, ⟨adm, rfl, rfl, rfl, hκ, fun x hx => ?_, ?_⟩, ?_⟩
  · refine norm_aeval_eq_one (Q := d) (x' := ((2 : ℂ) ^ N)⁻¹ • (Φ.y w - y₀)) (localizedIntegers_le_integers hb) hx near ?_
    rw [value, map_mul, map_pow, norm_mul, norm_pow, unitκ, unit, one_pow, one_mul]
  · exact place ((rescaledBase Φ Y).comap (cst Φ)) (fun c hc => const_mem_rescaledBase (integersAway_one_le _ hc)) fun x hx =>
      mem_eq (mem _ (.inr ⟨x, hx, rfl⟩)) fun τ => (eval_C x).symm
  · rintro _ ((rfl | rfl) | ⟨Q, hQ, rfl⟩)
    · exact cancel (scaled_primitive_mem_rescaledBase (Y := Y))
    · refine mem_eq (mul_mem (pow_mem memκ (r + 2)) inv) fun τ => ?_
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, constFunction_apply_eq]
      field_simp
    · exact mem Q (.inl (.inr hQ))

theorem exists_hasModels {Z c} (hS : LevelRing.Std Φ Z c) (dense : Dense (ι '' MumfordTateTateForms.Qb)) :
    ∃ (K : IntermediateField ℚ ℂ) (R : Subring (BaseFunction Φ)), FiniteDimensional ℚ K ∧ RegK Φ K₀ ≤ away R ∧
      cst Φ (b : ℂ)⁻¹ ∈ R ∧ HasModels ι Φ K b w R := by
  have := hS.fin
  obtain ⟨γ, algebraic, unit⟩ := unit_scale dense (hP.dom.2.2 w hw).1
  have γ0 : γ ≠ 0 := fun h => by simp [h] at unit
  obtain ⟨K, le, fin, hγ⟩ := adj_fin K₀ (fun _ : Unit => γ) fun _ => algebraic
  obtain ⟨A, D, E⟩ := eqn (LevelRing.minimalPolynomialRootsAreSheets_of LevelRing.brgRow) hS hP le (hγ ())
  choose k hk using fun Q => pow_W (io := ι) (eval (Φ.y w) Q)
  let G : Set (MvPolynomial (Fin n) ℂ) := insert (C γ) (insert (C (Φ.b : ℂ)⁻¹) (Set.range X))
  have rational : ∀ Q ∈ G, Q ∈ PW _ (sr K) := by
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    exacts [C_mem_coeffSubring₂ (hγ ()), C_mem_coeffSubring₂ (K.inv_mem (natCast_mem K _)), X_mem_coeffSubring₂ i]
  have models := hasModels hP hw hb ha E le (hγ ()) (by rwa [E.D_eq])
    ((Set.toFinite G).image fun Q => 2 ^ k Q * Q) <| by
      rintro _ ⟨Q, hQ, rfl⟩
      exact ⟨mul_mem (pow_mem (ofNat_mem _ 2) _) (rational Q hQ), by simpa using hk Q⟩
  let R := Subring.closure (insert (cst Φ (b : ℂ)⁻¹) (cst Φ '' IntegersAwayFrom₂ K₀ 1) ∪
    ({fun τ : Φ.T => Φ.a τ, (polynomialOnBase Φ D)⁻¹} ∪ polynomialOnBase Φ '' ((fun Q => 2 ^ k Q * Q) '' G)))
  have mem (Q) (hQ : Q ∈ G) : polynomialOnBase Φ Q ∈ away R :=
    ⟨k Q, Subring.subset_closure (.inr (.inr ⟨_, ⟨Q, hQ, rfl⟩, funext fun τ => by simp [polynomialOnBase]⟩))⟩
  refine ⟨K, R, fin, regK_le _ ?_ (fun i => mem_eq (mem _ (.inr (.inr ⟨i, rfl⟩))) fun τ => (eval_X i).symm)
    (le_away (Subring.subset_closure (.inr (.inl (.inl rfl))))) ?_,
    Subring.subset_closure (.inl (.inl rfl)), ?_⟩
  · exact (Subring.closure_le (t := (away R).comap (cst Φ))).2 (Set.insert_subset
      (mem_eq (mem _ (.inr (.inl rfl))) fun τ => (eval_C _).symm) fun c hc =>
        le_away (Subring.subset_closure (.inl (.inr ⟨c, mem_localizedIntegers_one_iff.2 hc, rfl⟩))))
  · refine mem_eq (mul_mem (mem _ (.inl rfl))
      (le_away (Subring.subset_closure (.inr (.inl (.inr rfl)))))) fun τ => ?_
    simp only [Pi.mul_apply, Pi.inv_apply, polynomialOnBase, eval_C, E.D_eq, mul_inv, mul_inv_cancel_left₀ γ0, di]
  · filter_upwards [models] with N hN K₁ le₁ fin₁ y₀ hy near
    obtain ⟨Y, hY, sub⟩ := hN K₁ le₁ fin₁ y₀ hy near
    refine ⟨Y, hY, Subring.closure_le.2 (Set.union_subset ?_ sub)⟩
    rintro _ (rfl | ⟨c, hc, rfl⟩)
    · exact const_mem_rescaledBase (Subring.subset_closure (.inl (by rw [hY.b_eq])))
    · exact const_mem_rescaledBase (Subring.subset_closure (.inr ((mem_localizedIntegers_one_iff.1 hc).imp_left (hY.adm.le ·))))

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Rescale
