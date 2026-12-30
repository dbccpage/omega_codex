import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixHomotopy
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix Filter
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem matrixHomotopic_congr {A : Type} [CommRing A] {a b : ℕ → ℕ} {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {u v u' v' : GradedMatrixMaps a b A}
    (h : MatrixHomotopic d d' u v) (e : ∀ i, u i = u' i) (e' : ∀ i, v i = v' i) : MatrixHomotopic d d' u' v' := funext e ▸ funext e' ▸ h

theorem liftNC_one {R M : Type} [CommRing R] [Monoid M] (w : R) (h : ∀ x y, Commute ((RingHom.id R) x) ((1 : M →* R) y)) :
    MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : M →* R) h (MonoidAlgebra.single 1 w) = w := by
  simp [MonoidAlgebra.liftNCRingHom]

theorem comp_eval {R S T : Type} [Semiring R] [Semiring S] [Semiring T] (f : S →+* T) (g : R →+* S) {x : R} {y : S} {z : T}
    (h1 : g x = y) (h2 : f y = z) : f.comp g x = z := by rw [RingHom.comp_apply, h1, h2]

theorem resS_algebraMap₂ (o : c.O) : levelAlgebraAugmentation D c n (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o) = o := by
  change levelAlgebraAugmentation D c n (MonoidAlgebra.single 1 (algebraMap c.O (WeightIwasawaAlgebra D c) o)) = o
  unfold levelAlgebraAugmentation
  refine comp_eval _ _ (liftNC_one (algebraMap c.O (WeightIwasawaAlgebra D c) o) _) ?_
  refine comp_eval _ _ (AlgHom.commutes _ o) ?_
  exact liftNC_one o _

theorem pow_dvd {o : c.O} (h : ‖(o : Ql B.p)‖ < 1) : ∃ (N : ℕ) (y : c.O), o ^ N = (B.p : c.O) * y := by
  have hp0 : (B.p : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 B.fp.out.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hp0) h
  have hy : ((o : Ql B.p) ^ N / (B.p : Ql B.p)) ∈ Oof B c.Ep := by
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · have ho : (o : Ql B.p) ∈ c.Ep := (Subring.mem_inf.1 o.2).1
      show _ ∈ c.Ep
      exact div_mem (pow_mem ho N) (natCast_mem c.Ep _)
    · refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
      have : ‖(o : Ql B.p) ^ N / (B.p : Ql B.p)‖ ≤ 1 := by
        rw [norm_div, norm_pow, div_le_one (norm_pos_iff.2 hp0)]
        exact hN.le
      exact_mod_cast (show ((Valued.v ((o : Ql B.p) ^ N / (B.p : Ql B.p)) : NNReal) : ℝ) ≤ 1 from this)
  refine ⟨N, ⟨_, hy⟩, Subtype.ext ?_⟩
  push_cast
  rw [mul_div_cancel₀ _ hp0]

theorem inMax_nil {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} (ha : IsOpenLevelIdeal n 𝔞) {x : LevelWeightDiamondAlgebra D c n} (hx : InMax D c n x) :
    IsNilpotent (Ideal.Quotient.mk 𝔞 x) := by
  obtain ⟨⟨k, hk⟩, k', hk'⟩ := ha
  obtain ⟨N, y, hN⟩ := pow_dvd (o := levelAlgebraAugmentation D c n x) hx
  have h1 : x ^ N - (B.p : LevelWeightDiamondAlgebra D c n) * algebraMap c.O _ y ∈ RingHom.ker (levelAlgebraAugmentation D c n) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_mul, map_natCast, resS_algebraMap₂, hN, sub_self]
  have h2 : IsNilpotent (Ideal.Quotient.mk 𝔞 (x ^ N - (B.p : LevelWeightDiamondAlgebra D c n) * algebraMap c.O _ y)) :=
    ⟨k', by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hk' (Ideal.pow_mem_pow h1 k'))⟩
  have h3 : IsNilpotent (Ideal.Quotient.mk 𝔞 ((B.p : LevelWeightDiamondAlgebra D c n) * algebraMap c.O _ y)) :=
    ⟨k, by rw [← map_pow, mul_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hk)⟩
  refine IsNilpotent.of_pow (m := N) ?_
  have := Commute.isNilpotent_add (Commute.all _ _) h2 h3
  rwa [← map_add, sub_add_cancel, map_pow] at this

theorem openIdeal_inf {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (ha : IsOpenLevelIdeal n 𝔞) (hb : IsOpenLevelIdeal n 𝔟) : IsOpenLevelIdeal n (𝔞 ⊓ 𝔟) := by
  obtain ⟨⟨k, hk⟩, k', hk'⟩ := ha
  obtain ⟨⟨l, hl⟩, l', hl'⟩ := hb
  refine ⟨⟨max k l, Ideal.pow_mem_of_pow_mem _ hk (le_max_left _ _), Ideal.pow_mem_of_pow_mem _ hl (le_max_right _ _)⟩,
    max k' l', le_inf ?_ ?_⟩
  · exact (Ideal.pow_le_pow_right (le_max_left _ _)).trans hk'
  · exact (Ideal.pow_le_pow_right (le_max_right _ _)).trans hl'

theorem openIdeal_top : IsOpenLevelIdeal (D := D) (c := c) n ⊤ := ⟨⟨0, trivial⟩, 0, le_top⟩

variable (D c n) in
abbrev OpenIdealIndex : Type := {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n) // IsOpenLevelIdeal n 𝔞}

theorem sep (hc : IwasawaCompleteForOpenIdeals) (x y : LevelWeightDiamondAlgebra D c n) (h : ∀ 𝔞 : OpenIdealIndex D c n, Ideal.Quotient.mk 𝔞.1 x = Ideal.Quotient.mk 𝔞.1 y) :
    x = y :=
  (hc B D c n (fun 𝔞 => Ideal.Quotient.mk 𝔞.1 x) fun _ _ h => Ideal.Quotient.factor_mk h x).unique (fun _ => rfl)
    fun 𝔞 => (h 𝔞).symm

theorem sep_mat (hc : IwasawaCompleteForOpenIdeals) {ι κ : Type} (M M' : Matrix ι κ (LevelWeightDiamondAlgebra D c n))
    (h : ∀ 𝔞 : OpenIdealIndex D c n, M.map (Ideal.Quotient.mk 𝔞.1) = M'.map (Ideal.Quotient.mk 𝔞.1)) : M = M' :=
  Matrix.ext fun i j => sep hc _ _ fun 𝔞 => congrFun (congrFun (h 𝔞) i) j

theorem limit (hc : IwasawaCompleteForOpenIdeals) (hF : OpenFin) {κ : Type} [Finite κ]
    (P : ∀ 𝔞 : OpenIdealIndex D c n, (κ → LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) → Prop)
    (hmono : ∀ (𝔞 𝔟 : OpenIdealIndex D c n) (h : 𝔟.1 ≤ 𝔞.1) x, P 𝔟 x → P 𝔞 fun k => Ideal.Quotient.factor h (x k))
    (hne : ∀ 𝔞, ∃ x, P 𝔞 x) : ∃ s : κ → LevelWeightDiamondAlgebra D c n, ∀ 𝔞 : OpenIdealIndex D c n, P 𝔞 fun k => Ideal.Quotient.mk 𝔞.1 (s k) := by
  choose y hy using hne
  have : Nonempty (OpenIdealIndex D c n) := ⟨⟨⊤, openIdeal_top⟩⟩
  have : IsDirected (OpenIdealIndex D c n) (· ≥ ·) := ⟨fun a b => ⟨⟨a.1 ⊓ b.1, openIdeal_inf a.2 b.2⟩, (inf_le_left : a.1 ⊓ b.1 ≤ a.1),
    (inf_le_right : a.1 ⊓ b.1 ≤ b.1)⟩⟩
  let U : Ultrafilter (OpenIdealIndex D c n) := Ultrafilter.of atBot
  have ev_le : ∀ 𝔞 : OpenIdealIndex D c n, ∀ᶠ 𝔟 in (U : Filter (OpenIdealIndex D c n)), 𝔟 ≤ 𝔞 := fun 𝔞 =>
    Ultrafilter.of_le atBot (eventually_le_atBot 𝔞)
  let pr : ∀ 𝔞 𝔟 : OpenIdealIndex D c n, κ → LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1 := fun 𝔞 𝔟 =>
    if h : 𝔟.1 ≤ 𝔞.1 then fun k => Ideal.Quotient.factor h (y 𝔟 k) else 0
  have : ∀ 𝔞 : OpenIdealIndex D c n, ∃ x, ∀ᶠ 𝔟 in (U : Filter (OpenIdealIndex D c n)), pr 𝔞 𝔟 = x := fun 𝔞 => by
    have := (hF B D c n 𝔞.1 𝔞.2).2
    obtain ⟨x, hx⟩ := Ultrafilter.eq_pure_of_finite (U.map (pr 𝔞))
    refine ⟨x, ?_⟩
    have h : {z | z = x} ∈ U.map (pr 𝔞) := by rw [hx]; exact rfl
    exact h
  choose x hx using this
  have hP : ∀ 𝔞, P 𝔞 (x 𝔞) := fun 𝔞 => by
    obtain ⟨𝔟, h1, h2⟩ := ((ev_le 𝔞).and (hx 𝔞)).exists
    have := hmono 𝔞 𝔟 h1 _ (hy 𝔟)
    simp only [pr, dif_pos (show 𝔟.1 ≤ 𝔞.1 from h1)] at h2
    rwa [← h2]
  have hcomp : ∀ (𝔞 𝔞' : OpenIdealIndex D c n) (h : 𝔞.1 ≤ 𝔞'.1) k, Ideal.Quotient.factor h (x 𝔞 k) = x 𝔞' k := by
    intro 𝔞 𝔞' h k
    obtain ⟨𝔟, ⟨h1, h2⟩, h3⟩ := (((ev_le 𝔞).and (hx 𝔞)).and (hx 𝔞')).exists
    simp only [pr, dif_pos (show 𝔟.1 ≤ 𝔞.1 from h1)] at h2
    simp only [pr, dif_pos (show 𝔟.1 ≤ 𝔞'.1 from (show 𝔟.1 ≤ 𝔞.1 from h1).trans h)] at h3
    rw [← h2, ← h3]
    exact Ideal.Quotient.factor_comp_apply _ _ _
  choose s hs using fun k => (hc B D c n (fun 𝔞 => x 𝔞 k) fun 𝔞 𝔞' h => hcomp 𝔞 𝔞' h k).exists
  exact ⟨s, fun 𝔞 => by rw [funext fun k => hs k 𝔞]; exact hP 𝔞⟩

variable {a b : ℕ → ℕ}
theorem finite_sigma {m : ℕ} (hb : ∀ i, m < i → b i = 0) (e : ℕ → ℕ) :
    Finite ((i : ℕ) × Fin (b i) × Fin (e i)) :=
  Finite.of_surjective (fun s : (i : Fin (m + 1)) × Fin (b i.val) × Fin (e i.val) => (⟨s.1.val, s.2⟩ : (i : ℕ) × Fin (b i) × Fin (e i)))
    fun ⟨i, x⟩ => by
      by_cases h : m < i
      · exact absurd (lt_of_lt_of_eq x.1.2 (hb i h)) (Nat.not_lt_zero _)
      · exact ⟨⟨⟨i, by omega⟩, x⟩, rfl⟩

theorem matrixHomotopic_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {d : MatrixDifferentials a R} {d' : MatrixDifferentials b R} {u v : GradedMatrixMaps a b R}
    (h : MatrixHomotopic d d' u v) : MatrixHomotopic (fun i => (d i).map f) (fun i => (d' i).map f) (fun i => (u i).map f) (fun i => (v i).map f) := by
  obtain ⟨k, k0, ks⟩ := h
  refine ⟨fun i => (k i).map f, ?_, fun i => ?_⟩
  · rw [← Matrix.map_sub f (map_sub f), k0, Matrix.map_mul]
  · rw [← Matrix.map_sub f (map_sub f), ks, Matrix.map_add f (map_add f), Matrix.map_mul, Matrix.map_mul]

theorem map_factor {ι κ : Type} {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔟 ≤ 𝔞) (M : Matrix ι κ (LevelWeightDiamondAlgebra D c n)) :
    (M.map (Ideal.Quotient.mk 𝔟)).map (Ideal.Quotient.factor h) = M.map (Ideal.Quotient.mk 𝔞) :=
  Matrix.ext fun i j => Ideal.Quotient.factor_mk h _

variable {W0 : BasicWeightData D}

theorem mx_opB_eq_map_opM (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (ω : OperatorIndex D c W0 n) (i : ℕ) :
    mx (opB C n 𝔞 ω) i = (opM C n ω i).map (Ideal.Quotient.mk 𝔞) := by
  unfold opB Cx.opA
  exact mx_toCCHom_apply _ _ i

theorem global (hI : Inputs) (C C' : Cx D c (RamifiedHeckeFunction D c W0)) (hD : D.Neat) (hC : C.Spec2 W0) (hC' : C'.Spec2 W0) (n : ℕ) :
    ∃ (G : GradedMatrixMaps (C'.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n)) (H : GradedMatrixMaps (C.rk n) (C'.rk n) (LevelWeightDiamondAlgebra D c n)),
      (∀ i, G i * H i = 1 ∧ H i * G i = 1) ∧ IsMatrixChainMap₂ (C'.d n) (C.d n) G ∧
      ∀ ω, MatrixHomotopic (C'.d n) (C.d n) (fun i => G i * opM C' n ω i) (fun i => opM C n ω i * G i) := by
  have hc := hI.2.2.1
  have hF := hI.2.2.2.1
  obtain ⟨m₁, hm₁⟩ := C.bnd
  obtain ⟨m₂, hm₂⟩ := C'.bnd
  have := finite_sigma (b := C.rk n) (m := m₁) (hm₁ n) (C'.rk n)
  have := finite_sigma (b := C'.rk n) (m := m₂) (hm₂ n) (C.rk n)
  have := finite_sigma (b := C.rk n) (m := m₁) (hm₁ n) (fun i => C'.rk n (i + 1))
  let dA : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C'.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C'.d n i).map (Ideal.Quotient.mk 𝔞.1)
  let dB : ∀ 𝔞 : OpenIdealIndex D c n, MatrixDifferentials (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) := fun 𝔞 i => (C.d n i).map (Ideal.Quotient.mk 𝔞.1)
  let Ok : ∀ 𝔞 : OpenIdealIndex D c n, GradedMatrixMaps (C'.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) → GradedMatrixMaps (C.rk n) (C'.rk n) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1) → Prop :=
    fun 𝔞 G H => (∀ i, G i * H i = 1 ∧ H i * G i = 1) ∧ IsMatrixChainMap₂ (dA 𝔞) (dB 𝔞) G ∧
      ∀ ω, MatrixHomotopic (dA 𝔞) (dB 𝔞) (fun i => G i * (opM C' n ω i).map (Ideal.Quotient.mk 𝔞.1))
        (fun i => (opM C n ω i).map (Ideal.Quotient.mk 𝔞.1) * G i)
  let κ := ((i : ℕ) × Fin (C.rk n i) × Fin (C'.rk n i)) ⊕ ((i : ℕ) × Fin (C'.rk n i) × Fin (C.rk n i))
  obtain ⟨s, hs⟩ := limit hc hF (κ := κ)
    (fun 𝔞 x => Ok 𝔞 (fun i => Matrix.of fun p q => x (Sum.inl ⟨i, p, q⟩)) (fun i => Matrix.of fun p q => x (Sum.inr ⟨i, p, q⟩)))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2, h3⟩
      let f := Ideal.Quotient.factor h
      refine ⟨fun i => ⟨?_, ?_⟩, fun i => ?_, fun ω => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) (h1 i).1
        simp only [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h1 i).2
        simp only [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_mul, dA, dB, map_factor, f] at this
        exact this
      · have := matrixHomotopic_map f (h3 ω)
        simp only [Matrix.map_mul, dA, dB, map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨g, g', hgg, hg'g, hω⟩ := level hI D c W0 C C' hD hC hC' n 𝔞.1 𝔞.2
      have a1 : MatrixHomotopic (dA 𝔞) (dA 𝔞) (fun i => mx g' i * mx g i) (fun _ => 1) :=
        matrixHomotopic_congr (mh_mx_of_hq hgg) (matrixOfChainMap_comp g g') mx_id_eq_one
      have a2 : MatrixHomotopic (dB 𝔞) (dB 𝔞) (fun i => mx g i * mx g' i) (fun _ => 1) :=
        matrixHomotopic_congr (mh_mx_of_hq hg'g) (matrixOfChainMap_comp g' g) mx_id_eq_one
      obtain ⟨H, hH⟩ := iso_of_equiv (d := dA 𝔞) (d' := dB 𝔞) (fun i p q => inMax_nil 𝔞.2 (C'.minimal n i p q))
        (fun i p q => inMax_nil 𝔞.2 (C.minimal n i p q)) a1 a2
      refine ⟨Sum.elim (fun s => mx g s.1 s.2.1 s.2.2) (fun s => H s.1 s.2.1 s.2.2), hH, isCh_mx g, fun ω => ?_⟩
      exact matrixHomotopic_congr (mh_mx_of_hq (hω ω)) (fun i => (matrixOfChainMap_comp _ _ i).trans (congrArg (mx g i * ·) (mx_opB_eq_map_opM _ _ _ _ i)))
        (fun i => (matrixOfChainMap_comp _ _ i).trans (congrArg (· * mx g i) (mx_opB_eq_map_opM _ _ _ _ i))))
  let G : GradedMatrixMaps (C'.rk n) (C.rk n) (LevelWeightDiamondAlgebra D c n) := fun i => Matrix.of fun p q => s (Sum.inl ⟨i, p, q⟩)
  let H : GradedMatrixMaps (C.rk n) (C'.rk n) (LevelWeightDiamondAlgebra D c n) := fun i => Matrix.of fun p q => s (Sum.inr ⟨i, p, q⟩)
  have hs' : ∀ 𝔞 : OpenIdealIndex D c n, Ok 𝔞 (fun i => (G i).map (Ideal.Quotient.mk 𝔞.1)) (fun i => (H i).map (Ideal.Quotient.mk 𝔞.1)) := hs
  refine ⟨G, H, fun i => ⟨sep_mat hc _ _ fun 𝔞 => ?_, sep_mat hc _ _ fun 𝔞 => ?_⟩, fun i => sep_mat hc _ _ fun 𝔞 => ?_,
    fun ω => ?_⟩
  · rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact ((hs' 𝔞).1 i).1
  · rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact ((hs' 𝔞).1 i).2
  · rw [Matrix.map_mul, Matrix.map_mul]; exact (hs' 𝔞).2.1 i
  obtain ⟨k, hk⟩ := limit hc hF (κ := (i : ℕ) × Fin (C.rk n i) × Fin (C'.rk n (i + 1)))
    (fun 𝔞 x => (((G 0 * opM C' n ω 0 - opM C n ω 0 * G 0).map (Ideal.Quotient.mk 𝔞.1)) =
        (Matrix.of fun p q => x ⟨0, p, q⟩) * dA 𝔞 0) ∧
      ∀ i, (G (i + 1) * opM C' n ω (i + 1) - opM C n ω (i + 1) * G (i + 1)).map (Ideal.Quotient.mk 𝔞.1) =
        dB 𝔞 i * (Matrix.of fun p q => x ⟨i, p, q⟩) + (Matrix.of fun p q => x ⟨i + 1, p, q⟩) * dA 𝔞 (i + 1))
    (by
      rintro 𝔞 𝔟 h x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor h
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, dA, map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_add f (map_add f), Matrix.map_mul, dA, dB, map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨k, k0, ks⟩ := (hs' 𝔞).2.2 ω
      refine ⟨fun s => k s.1 s.2.1 s.2.2, ?_, fun i => ?_⟩
      · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]; exact k0
      · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]; exact ks i)
  refine ⟨fun i => Matrix.of fun p q => k ⟨i, p, q⟩, sep_mat hc _ _ fun 𝔞 => ?_, fun i => sep_mat hc _ _ fun 𝔞 => ?_⟩
  · rw [Matrix.map_mul]; exact (hk 𝔞).1
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]; exact (hk 𝔞).2 i

end ArtinGaloisProofs.CochainHomotopyLifting
