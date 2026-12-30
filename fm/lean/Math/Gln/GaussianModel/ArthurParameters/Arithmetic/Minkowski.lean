import Gln.GaussianModel.ArthurParameters.Arithmetic.CMOrder
import Gln.GaussianModel.ArthurParameters.Arithmetic.CompactForm

noncomputable section
namespace ArthurParameters.Arithmetic
open Matrix Filter Topology RamanujanBound RamanujanBound.Arith
open Chevalley (intMap)
open scoped MatrixGroups ComplexOrder
variable {p : ℕ} {O K m : Type} [Fintype m] [DecidableEq m] [CommRing O] [NormedField K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O]
variable [IsFractionRing O K] [Finite (IsLocalRing.ResidueField O)] (E : CMFieldOrder p O K) {B : Matrix m m ℤ}

theorem eventually_index (g : SL[m, K]) (f : E.Λ →+* K) (int : ∀ x : E.R, f x ∈ (algebraMap O K).range) :
    ∀ᶠ a in atTop, ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Finite Q) (φ : (m → E.R) →+ Q), Nat.card Q ≤ (p ^ a) ^ (Fintype.card m * E.d) ∧
      ∀ x, φ x = 0 → ∀ i, (g.1 *ᵥ fun j => (p ^ a : K)⁻¹ * f (x j)) i ∈ (algebraMap O K).range := by
  let e := (Fintype.equivFin m).symm
  let h : SL(Fintype.card m, K) := ⟨g.1.submatrix e e, by simp⟩
  refine (E.eventually_index (A := h⁻¹ • Lat.std O K _) (V := m → E.R) (by simp) (.mk' (fun x i => f (x (e i))) fun _ _ => by ext; simp)
    fun _ _ => int _).mono fun a ⟨Q, _, _, φ, c, k⟩ => ⟨Q, _, ‹_›, φ, c, fun x z => e.surjective.forall.2 fun i => ?_⟩
  have := Lat.mem_std.1 (Lat.mem_smul.1 (k x z)) i
  rw [← map_inv, inv_inv] at this
  rw [mulVec, dotProduct, ← e.sum_comp]
  exact this

theorem hermitian_form (pos : (intMap ℂ B).PosDef) (R : Type) [CommRing R] [StarRing R] : (intMap R B).IsHermitian :=
  Matrix.ext fun a b => by simp [show B b a = B a b by simpa using pos.1.apply a b]

theorem isUnit_form (pos : (intMap ℂ B).PosDef) (K : Type) [Field K] [CharZero K] : IsUnit (intMap K B) := (isUnit_iff_isUnit_det _).2 <|
  Ne.isUnit ((Int.cast_det B).symm.trans_ne (Int.cast_ne_zero.2 (Int.cast_ne_zero.1 ((Int.cast_det B).trans_ne pos.det_pos.ne'))))

def Fits (g h : SL[m, K]) (x : m → E.Λ) : Prop :=
  (∀ i, (g.1 *ᵥ fun j => E.ι (x j)) i ∈ (algebraMap O K).range) ∧ ∀ i, (h.1 *ᵥ fun j => E.ι (star (x j))) i ∈ (algebraMap O K).range

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Finite (IsLocalRing.ResidueField O)] in
variable {E} in
theorem Fits.pairing {g h : SL[m, K]} {x y} (u : Fits E g h x) (v : Fits E g h y) (e : h.1ᵀ * intMap K B * g = intMap K B) :
    E.ι (star x ⬝ᵥ intMap _ B *ᵥ y) ∈ (algebraMap O K).range := by
  have : _ ⬝ᵥ intMap K B *ᵥ _ ∈ _ := sum_mem fun i _ => mul_mem (u.2 i) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (v.1 j))
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, e] at this
  simpa [dotProduct, mulVec] using this

variable (pos : (intMap ℂ B).PosDef)
include pos

theorem exists_fits : ∀ᶠ ε : ℝ in 𝓝 0, 0 < ε → ∃ k > 0, ∀ g h : SL[m, K], h.1ᵀ * intMap K B * g = intMap K B →
    ∀ j, ∃ y : m → E.Λ, Fits E g h (Pi.single j ((k : ℕ) : E.Λ) + y) ∧ ∀ s i, ‖E.σ s (y i)‖ ≤ k * ε := by
  filter_upwards [eventually_closedBall_subset ((isOpen_lt (f := fun z : m → ℂ => ‖star z ⬝ᵥ intMap ℂ B *ᵥ z‖) (by fun_prop)
    (continuous_const (y := 1))).mem_nhds (x := 0) (by simp))] with ε small ε0
  let b (i) : E.R := ⟨E.b i, E.b_mem i⟩
  obtain ⟨k, k0, near⟩ := exists_near (V := m → E.R) (.mk' (fun x s i => E.σ s (x i)) fun _ _ => by ext; simp)
    (Pi.linearIndependent_single _ fun _ => E.indep.of_comp E.R.subtype.toAddMonoidHom.toIntLinearMap (v := b)) ε0
  refine ⟨k, k0, fun g h e j => ?_⟩
  obtain ⟨a, ⟨Q, _, _, φ, cQ, hφ⟩, Q', _, _, φ', cQ', hφ'⟩ :=
    ((eventually_index E g E.ι (·.2.1)).and (eventually_index E h (E.ι.comp (starRingEnd _)) (·.2.2))).exists
  obtain ⟨c, hc⟩ := (E.isUnit.pow a).exists_left_inv
  have inv {F : Type} [Field F] (f : E.Λ →+* F) : f c = (p ^ a : F)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using congr(f $hc))
  have fits (x) (z : φ.prod φ' x = 0) : Fits E g h fun i => c * x i := by
    have v := hφ' x congr($z.2)
    rw [← inv (E.ι.comp (starRingEnd _))] at v
    simp only [Fits, star_mul', map_mul, inv]
    exact ⟨hφ x congr($z.1), v⟩
  have bound {x : m → E.R} {C : ℝ} (C0 : 0 ≤ C) (h : ‖fun s i => E.σ s (x i)‖ ≤ C * (p ^ a : ℕ)) (s i) : ‖E.σ s (c * x i)‖ ≤ C := by
    rw [map_mul, inv, norm_mul, norm_inv]
    exact inv_mul_le_of_le_mul₀ (norm_nonneg _) C0 (by simpa [mul_comm] using (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ s).trans h))
  have short (x) (f : Fits E g h x) (l : ∀ s i, ‖E.σ s (x i)‖ ≤ ε) (i) : x i = 0 := by
    have o (s) : E.σ s (star x ⬝ᵥ intMap _ B *ᵥ x) = star (E.σ s ∘ x) ⬝ᵥ intMap ℂ B *ᵥ E.σ s ∘ x := by simp [dotProduct, mulVec]
    have r : star (star x ⬝ᵥ intMap _ B *ᵥ x) = star x ⬝ᵥ intMap _ B *ᵥ x := by
      rw [← star_dotProduct, star_mulVec, hermitian_form pos, dotProduct_mulVec]
    have := CMFieldOrder.eq_zero_of_small (E := E) ⟨f.pairing f e, show E.ι (star _) ∈ (algebraMap O K).range from r.symm ▸ f.pairing f e⟩ fun s =>
      (o s).symm ▸ small (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg ε0.le).2 (l s)))
    have : E.σ 0 ∘ x = 0 := by_contra fun ne => (pos.dotProduct_mulVec_pos ne).ne' (by rw [← o, this, map_zero])
    exact injective_of_algebraic (E.σ 0) (by simpa using congrFun this i)
  obtain ⟨y, z, l⟩ := near (p ^ a) _ (φ.prod φ') (by grw [Nat.card_prod, cQ, cQ']; apply le_of_eq; simp; ring)
    (fun x z l => funext fun i => by simpa [left_ne_zero_of_mul_eq_one hc] using short _ (fits x z) (bound ε0.le l) i) (Pi.single j (p ^ a))
  refine ⟨fun i => c * y i, ?_, bound (by positivity) (l.trans (mul_assoc ..).ge)⟩
  convert fits _ z using 2 with i
  by_cases h : i = j <;> simp [h]
  linear_combination -k * hc

variable [CharZero K]

theorem exists_frame : ∃ C, ∀ g : SL[m, K], ∃ H : Matrix m m E.Λ, H.det ≠ 0 ∧ (∀ s i j, ‖E.σ s (H i j)‖ ≤ C) ∧ H.det ∈ E.R ∧
    (∀ i j, (g.1 * H.map E.ι) i j ∈ (algebraMap O K).range) ∧ ∀ i j, E.ι ((Hᴴ * (intMap E.Λ B * H)) i j) ∈ (algebraMap O K).range := by
  obtain ⟨ε, ε0, h, lt⟩ := ((exists_fits E pos).and (((continuous_const_mul (Fintype.card m : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_lt_const one_pos)).exists_gt
  obtain ⟨k, k0, h⟩ := h ε0
  refine ⟨k + k * ε, fun g => ?_⟩
  obtain ⟨g', e⟩ : ∃ h : SL[m, K], h.1ᵀ * intMap K B * g = intMap K B := by
    obtain ⟨b, e⟩ := isUnit_form pos K
    exact ⟨⟨(b * g⁻¹.1 * b⁻¹.1)ᵀ, by rw [det_transpose, det_units_conj, g⁻¹.2]⟩, by simp [← e, mul_assoc, adjugate_mul]⟩
  choose y fits l using h g g' e
  let H : Matrix m m E.Λ := .of fun i j => (Pi.single j (k : E.Λ) + y j : m → _) i
  have det (g : SL[m, K]) (f : E.Λ →+* K) (h : ∀ i j, (g.1 * H.map f) i j ∈ (algebraMap O K).range) : f H.det ∈ (algebraMap O K).range := by
    choose u e using h
    exact ⟨(of u).det, by simp [RingHom.map_det, show (of u).map (algebraMap O K) = g.1 * H.map f from Matrix.ext e]⟩
  refine ⟨H, ne_zero_of_map (f := E.σ 0) ?_, fun s i j => ?_, ⟨det g _ fun i j => (fits j).1 i, det g' _ fun i j => (fits j).2 i⟩,
    fun i j => (fits j).1 i, fun i j => (fits i).pairing (fits j) e⟩
  · rw [RingHom.map_det]
    refine det_ne_zero_of_sum_col_lt_diag fun j => ?_
    rw [Finset.sum_congr (g := fun i => ‖E.σ 0 (y j i)‖) rfl (by simp +contextual [H]), Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_lt_iff_lt_add]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => l j 0 i).trans_lt (lt_of_lt_of_le ?_ (norm_sub_le ..))
    simp [H]; field_simp; linarith
  · simp only [of_apply, H, Pi.add_apply, map_add]
    exact norm_add_le_of_le (by by_cases h : i = j <;> simp [h]) (l j s i)

theorem cocompact_unitary [loc : IsLocal p O K] :
    ∃ γ : SL[m, K] → SL[m, E.Λ], (∀ g, (γ g).toGL ∈ isometries E.Λ B) ∧ Bdd fun g => g * (γ g).map E.ι := by
  obtain ⟨C, h⟩ := exists_frame E pos
  choose H ne l d u v using h
  have b (s) := bdd_of_norm (H := fun g => (H g).map (E.σ s)) (l · s)
  have fin := finite_of_bdd E (x := fun g => (H g).det) ⟨_, loc.compact, fun g => (d g).1⟩ ⟨_, loc.compact, fun g => (d g).2⟩
    fun s => (b s).map det (by fun_prop) fun g => ((E.σ s).map_det _).symm
  have gram := finite_matrices E (X := fun g => (H g)ᴴ * (intMap E.Λ B * H g)) ⟨_, loc.compact.matrix, v⟩
    (by simp only [conjTranspose_mul, conjTranspose_conjTranspose, (hermitian_form pos _).eq, mul_assoc]; exact ⟨_, loc.compact.matrix, v⟩)
    fun s => (b s).map (fun X => Xᴴ * (intMap ℂ B * X)) (by fun_prop) (by simp [conjTranspose_map _ (E.σ_star s)])
  let I := Ideal.span {∏ x ∈ fin.toFinset, x}
  have := Ring.HasFiniteQuotients.finiteQuotient (I := I) (by simpa [I, Finset.prod_eq_zero_iff])
  obtain ⟨r, e, bdd⟩ := exists_reps (c := fun g => ((H g).det, (H g)ᴴ * (intMap E.Λ B * H g), fun i j => Ideal.Quotient.mk I (H g i j)))
    ((fin.prod (gram.prod Set.finite_univ)).subset (Set.range_subset_iff.2 fun g => ⟨⟨g, rfl⟩, ⟨g, rfl⟩, trivial⟩))
  have (g : SL[m, K]) : ∃ γ : SL[m, E.Λ], γ * H (r g) = H g := by
    have h (i j) : (H (r g)).det ∣ H g i j - H (r g) i j := (Finset.dvd_prod_of_mem (·) (by simp)).trans
      (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 congr($(e g).2.2 i j).symm))
    choose X hX using h
    have mul : (1 + of X * (H (r g)).adjugate) * H (r g) = H g := by ext i j; simp [add_mul, Matrix.mul_assoc, adjugate_mul, ← hX]
    exact ⟨⟨_, mul_right_cancel₀ (ne (r g)) (by rw [← det_mul, mul, one_mul]; exact congr($(e g).1).symm)⟩, mul⟩
  choose γ h using this
  refine ⟨γ, fun g => ?_, .of_map SpecialLinearGroup.isClosedEmbedding_val <|
    (Bdd.prod ⟨_, loc.compact.matrix, u⟩ (bdd fun g => ((H g).map E.ι)⁻¹)).map _ continuous_mul fun g => ?_⟩
  · have reg := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero (ne (r g))).1
    exact reg.2 (reg.star.1 (by simpa [← h g, mul_assoc, star_eq_conjTranspose] using congr($(e g).2.1).symm))
  · have : IsUnit ((H (r g)).map E.ι).det := ((E.ι.map_det _).symm.trans_ne ((map_ne_zero_iff _ (injective_of_algebraic _)).2 (ne _))).isUnit
    change g.1 * (H g).map E.ι * _ = _
    simp [← h g, mul_assoc, mul_nonsing_inv _ this]

end ArthurParameters.Arithmetic
