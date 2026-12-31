import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Square
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.Square.SeriesInverses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.JetsToValues.PresentationAtPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt Lg
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.LU.S (jt)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Ic
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open MvPowerSeries (coeff)
def ix (g δ : ℕ) : (Uz δ).σ g δ ≃ TensorIndex₃ g δ where
  toFun α t := (α.1.1 t.castSucc).get ((α.2.2 _).2 t.2)
  invFun s := ⟨(Fin.snoc (α := fun _ => Option _) (some ∘ s) none, ⟨δ, by omega⟩), rfl, fun t => by refine Fin.lastCases ?_ (fun t => ?_) t <;> simp⟩
  left_inv α := Subtype.ext (Prod.ext (funext fun t => by
    refine Fin.lastCases ?_ (fun t => by simp) t
    have := α.2.2 (Fin.last _)
    simp at this
    simp [this]) (Fin.ext α.2.1.symm))
  right_inv s := funext fun t => by simp
def pw' {S : Type} [CommRing S] (δ : ℕ) (a : Mx g S) : Matrix (TensorIndex₃ g δ) (TensorIndex₃ g δ) S := .of fun x y => ∏ s, a (x s) (y s)
theorem tensor_power_mul_eq_one {S : Type} [CommRing S] {a b : Mx g S} (h : a * b = 1) : pw' δ a * pw' δ b = 1 := by
  ext x y
  have : ∏ s, (a * b) (x s) (y s) = (1 : Matrix _ _ S) x y := by simp [h, one_apply, Finset.prod_boole, funext_iff]
  simp only [← this, pw', mul_apply, of_apply, Finset.prod_univ_sum, piFinset_univ, Finset.prod_mul_distrib]
variable {m m' h : ℕ → ℕ} (S : Spn c m m' h) {io : K →+* ℂ_[S.p]}
abbrev Fm (x : Fin n → ℂ_[S.p]) (i : c.σU → Fin S.J) : Matrix c.σU c.σU (Ic.P S.p n) := .of fun α β => tf (S.s (i β)) S.j x α
theorem ex_inv (M : NodeMovesStatement) (e : ∀ t : K, io t = S.j t) {z : Fin n → K} (hz : ∀ i, (z i : ℂ) = Φ.y S.y₀ i) : (∀ t, Φ.Good S.j (S.s t).z) ∧ ∃ i H, H * Fm S (S.j ∘ Φ.y S.y₀) i = 1 ∧
    ∀ x y, HasPolynomialGrowthCoeff (Fm S (S.j ∘ Φ.y S.y₀) i x y) ∧ HasPolynomialGrowthCoeff (H x y) ∧ ∀ β, coeff β (H x y) ∈ io.fieldRange.topologicalClosure := by
  obtain ⟨⟨u, hu⟩, M⟩ := M _ _ _ l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1
  have G := fun t => (M _ S.j _ S.pt.2.1).2 _ (S.pt.2.2 t).1 (S.pt.2.2 t).2.1
  choose J hJ fl using fun t => ((M _ S.j _ (G t).1).1 _ (S.pt.2.2 t).1).fl u hu
  obtain ⟨i, V, hV⟩ := ex_basis _ S.span.2
  obtain ⟨R, r, rc, -⟩ := exists_subring_hasPolynomialGrowthCoeff ℂ_[S.p] n
  let t₀ := i fun _ => ⟨0, Nat.add_pos_left c.std.2.2.2.2 _⟩
  have E : Fm S (S.j ∘ Φ.y S.y₀) (i ∘ ix g δ) = (pw' δ (J t₀).1 * V.1.map (MvPowerSeries.C (σ := Fin n))).submatrix (ix g δ) (ix g δ) := by
    ext1 α β
    have j : (J t₀).1 = (J (i (ix g δ β))).1 := by
      ext a a' γ
      rw [(hJ _ a a').2.2, (hJ _ a a').2.2, (G _).2 _ (u γ a a').2, (G _).2 _ (u γ a a').2]
    rw [j, hV]
    exact (dif_pos fun s => (α.2.2 _).2 s.2).trans ((congrFun (fl (i (ix g δ β)) δ (S.s (i (ix g δ β))).e) (ix g δ α)).trans (by
      simp only [MumfordTateTateForms.slotwiseTensorAction, submatrix_apply, mul_apply, pw', of_apply, map_apply]))
  have q : ∀ {f : Ic.P S.p n}, HasSlowGrowth f → f ∈ R := fun h => (r _).2 ⟨1, h.imp fun _ h => by simpa using h⟩
  have q' : ∀ {f : Mx g (Ic.P S.p n)}, (∀ x y, HasSlowGrowth (f x y)) → ∀ x y, pw' δ f x y ∈ R := fun h x y => by
    rw [pw', of_apply]; exact Subring.prod_mem R fun s _ => q (h (x s) (y s))
  have I : ((V⁻¹).1.map (MvPowerSeries.C (σ := Fin n)) * pw' δ (J t₀)⁻¹.1).submatrix (ix g δ) (ix g δ) * Fm S (S.j ∘ Φ.y S.y₀) (i ∘ ix g δ) = 1 := by
    rw [E, submatrix_mul_equiv, mul_assoc, ← mul_assoc (pw' _ _), tensor_power_mul_eq_one (J t₀).inv_mul, one_mul, ← Matrix.map_mul, V.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      submatrix_one_equiv]
  refine ⟨fun t => (G t).1, _, _, I, fun x y => ⟨(r _).1 ?_, (r _).1 ?_, inv_mem' _ I (fun x y β => ?_) x y⟩⟩
  · rw [E]; exact sum_mem fun _ _ => mul_mem (q' (fun x y => (hJ t₀ x y).1) _ _) (rc _)
  · exact sum_mem fun _ _ => mul_mem (rc _) (q' (fun x y => (hJ t₀ x y).2.1) _ _)
  have := (ser_f (G _).1 (S.pt.2.2 (i (ix g δ y))).1 e x).2 β 0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.choose_zero_right, Finset.prod_const_one, Nat.cast_one, one_mul, add_zero] at this
  refine mem_closure_of_tendsto this (.of_forall fun s => io.fieldRange.sum_mem fun a _ => mul_mem ⟨_, rfl⟩
    (prod_mem fun v _ => mul_mem (natCast_mem _ _) (pow_mem (io.fieldRange.sub_mem ⟨z v, ?_⟩ ⟨(S.s (i (ix g δ y))).y v, ?_⟩) _)))
  · exact (e _).trans (congrArg _ (hz v))
  · exact (e _).trans (congrArg _ ((S.s _).eq.1 v))
omit [Fact l.Prime] in
theorem eventually_bounded_of_polynomialGrowth {p : ℕ} [Fact p.Prime] {f : Ic.P p n} (G : HasPolynomialGrowthCoeff f) : ∀ᶠ j in c.UU, IsSmallUpToOrder (c.Q j) (p ^ c.τ j ^ 2) f := by
  obtain ⟨B, C, b⟩ := G
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
  filter_upwards [c.two_pow, c.τ_top.eventually_ge_atTop (a + 6 * C + 1)] with j q t β u
  have v : β.degree + 2 ≤ 2 ^ (6 * c.τ j) := by
    have := Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by norm_num) (c.τ j + 1)
    have := Nat.pow_le_pow_right two_pos (show 2 * (c.τ j + 1) + 2 ≤ 6 * c.τ j by omega)
    have := Nat.one_le_two_pow (n := 2 * (c.τ j + 1))
    rw [← pow_mul] at *; rw [pow_add] at *; omega
  calc _ ≤ (2 : ℝ) ^ a * (2 ^ (6 * c.τ j)) ^ C := (b β).trans (by gcongr; exact_mod_cast v)
    _ ≤ 2 ^ c.τ j ^ 2 := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by nlinarith)
    _ ≤ _ := by gcongr; exact_mod_cast (Fact.out : p.Prime).two_le
omit [Fact l.Prime] in
theorem jet_shift₂ {R : Type} [CommRing R] (s : Ax → ℕ) (x : Fin n → R) (ω : Ax → R) (G : PolynomialsIn c.V) :
    jt (V := c.V) (Sum.elim x fun u => ω u + (s u : ℕ)) (auxiliaryTransform s G) = jt (V := c.V) (Sum.elim x ω) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [jt, auxiliaryTransform]
  | add p q a b => simp_all [jt, auxiliaryTransform]
  | mul_X p u b =>
    simp only [jt, auxiliaryTransform, map_mul, MvPolynomial.aeval_X] at b ⊢
    rw [b]; congr 1; rcases u with u | u <;> simp; ring
omit [Fact l.Prime] in
theorem jet_sum₂ {R I : Type} [CommRing R] [Fintype I] (s : Ax → ℕ) (x : Fin n → R) (ω : Ax → R) (G G' : I → PolynomialsIn c.V) (q : Prop) [Decidable q] :
    jt (V := c.V) (Sum.elim x fun u => ω u + (s u : ℕ)) (-((if q then 1 else 0) - ∑ t, auxiliaryTransform s (G t) * auxiliaryTransform s (G' t))) =
      ∑ t, jt (V := c.V) (Sum.elim x ω) (G t) * jt (V := c.V) (Sum.elim x ω) (G' t) - if q then 1 else 0 := by
  have := jet_shift₂ (c := c) s x ω
  simp only [jt] at this ⊢
  split_ifs <;> simp [this]
theorem deg_le {a b : ℕ} {β : Fin n →₀ ℕ} (v : ∀ i, β i < a * b) : β.degree ≤ a * n * b := by
  rw [deg_eq]; exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => (v i).le).trans_eq (by simp; ring)
theorem low_ite {V : Type} (s : ℕ) (q : Prop) [Decidable q] : Low s (if q then 1 else 0 : PolynomialsIn V) := by
  refine low_mono (s := 0) ⟨by split_ifs <;> simp, fun μ => ?_⟩ s.zero_le
  split_ifs <;> simp [MvPolynomial.coeff_one]; split_ifs <;> simp
omit [Fact l.Prime] in
theorem shift_eq_aeval_X_sub_C (s : Ax → ℕ) (G : PolynomialsIn c.V) : auxiliaryTransform s G = MvPolynomial.aeval (fun v : c.V => (.X (id v) - .C (Sum.elim 0 (fun u => (s u : ℤ)) v) : PolynomialsIn c.V)) G := by
  rw [auxiliaryTransform]; congr; funext v; rcases v with v | v <;> simp
omit [Fact l.Prime] in
theorem shift_mem_supported_compl (s : Ax → ℕ) {G : PolynomialsIn c.V} {u} (h : G.degreeOf u = 0) : auxiliaryTransform s G ∈ MvPolynomial.supported ℤ ({u}ᶜ : Set c.V) := by
  rw [shift_eq_aeval_X_sub_C]
  exact off fun v z => sub_mem (MvPolynomial.X_mem_supported.2 fun e => z (by rw [show v = u from e, h])) (algebraMap_mem _ _)
omit [Fact l.Prime] in
theorem scale₃ (C : ℕ) (h : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) : ∀ᶠ j in c.UU, c.τ j ^ 2 + C ≤ c.τ j ^ 3 ∧ C ≤ c.τ j ∧ C * (c.τ j + 2) ≤ c.κ j ∧ c.τ j ^ 2 * c.κ j ^ 5 + 1 ≤ c.Q₀ j ∧
    c.τ j ^ 2 ≤ c.Q₀ j ∧ c.Q₀ j * c.τ j ≤ c.Q j ∧ c.Q j ≤ c.κ j ^ (c.B + 1) ∧ c.Q j ≤ 2 ^ (2 * (c.τ j + 1)) ∧ 1 ≤ c.κ j := by
  have E := c.E_pos
  filter_upwards [h, c.τ_top.eventually_ge_atTop (C + 2), c.τ_κ 1 (2 * C), c.κτ_Q₀ 2 (r := 5) (by omega) 1, c.κτ_Q₀ 2 (r := 0) (by omega) 1, c.Q_le,
    c.κ_top.eventually_ge_atTop (2 ^ c.B), c.two_pow, c.κ_pos] with j h t a b d q u w z
  simp only [one_mul, pow_one, pow_zero] at a b d
  refine ⟨by nlinarith [Nat.mul_le_mul t (le_refl (c.τ j ^ 2)), Nat.zero_le (C * c.τ j)], by omega, by nlinarith, by linarith, by omega, le_trans ?_ h, ?_, ?_, z⟩
  · exact (Nat.mul_le_mul_left _ (show c.τ j ≤ c.Q₀ j by nlinarith)).trans ((sq _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact q.trans (pow_succ' (c.κ j) _ ▸ Nat.mul_le_mul_right _ u)
  · exact w.2.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _)
omit [Fact l.Prime] in
theorem eventually_scale_inequalities (C C₂ C₄ : ℕ) (h : ∀ᶠ j in c.UU, c.Q₀ j ^ 18 ≤ c.Q j) : ∀ᶠ j in c.UU, c.τ j ^ 2 + C ≤ c.τ j ^ 3 ∧ 4 * k * n * c.Q₀ j + 2 * k ≤ c.Q j ∧
    C * (C₂ * (c.Q₀ j + c.τ j ^ 2 + c.τ j ^ 2 + 1) + (4 * k * n * c.Q₀ j + 2 * k) + 1) ≤ c.κ j ^ (c.B + 1) ∧
    C * (4 * k * n * c.Q₀ j + (c.Q₀ j + c.τ j ^ 2) + c.τ j ^ 2 * c.κ j ^ 5 + 1) ≤ c.Q₀ j * c.τ j ∧ c.Q j ≤ 2 ^ (2 * (c.τ j + 1)) ∧ 1 ≤ c.κ j ∧
    ∀ a ≤ C₄, ∀ i, ∀ t ≤ 2 * (c.τ j + 1), a * (c.κ j ^ i + 1) * (t + 1) ≤ c.κ j ^ (i + 1) := by
  filter_upwards [scale₃ ((C + 1) * (4 * C₂ + 4 * k * n + 2 * k + 3) + 4 * C₄) h] with j ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉⟩
  have q1 : 1 ≤ c.Q₀ j := by omega
  have u₁ := (Nat.mul_le_mul_left (c.Q₀ j) ((Nat.le_add_right _ _).trans s₂))
  have u₂ : C₂ * (c.Q₀ j + c.τ j ^ 2 + c.τ j ^ 2 + 1) + (4 * k * n * c.Q₀ j + 2 * k) + 3 * c.Q₀ j ≤ c.Q₀ j * (4 * C₂ + 4 * k * n + 2 * k + 3) := by
    linarith [Nat.mul_le_mul_left C₂ s₅, Nat.mul_le_mul_left C₂ q1, Nat.mul_le_mul_left k q1]
  have u₃ := fun a (u : a ≤ C + 1) b v => (Nat.mul_le_mul u (le_trans (a := b) v u₂)).trans ((mul_left_comm _ _ _).trans_le u₁)
  refine ⟨le_trans (by linarith [Nat.zero_le ((C + 1) * (4 * C₂ + 4 * k * n + 2 * k)), C.zero_le, C₄.zero_le]) s₁, (one_mul _).ge.trans ((u₃ 1 (by omega) _ (by omega)).trans s₆),
    (u₃ _ (by omega) _ (by omega)).trans (s₆.trans s₇), u₃ _ (by omega) _ (by omega), s₈, s₉, fun a u i t v => ?_⟩
  calc _ ≤ C₄ * (2 * c.κ j ^ i) * (2 * (c.τ j + 2)) := Nat.mul_le_mul (Nat.mul_le_mul u (by have := Nat.one_le_pow i _ s₉; omega)) (by omega)
    _ = c.κ j ^ i * (4 * C₄ * (c.τ j + 2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans s₃)
section
variable {p : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p])
def IsRegularAtLevel₂ (L : ℕ) (f : Ic.P p n) : Prop := ∀ β, coeff β f ∈ io.range ∧ ‖coeff β f‖ ≤ p ^ L
variable {io} {L : ℕ}
theorem regular_eval_of_mem_coeffFiltration {s : c.NodeClassWithJet} {W} (r : s.JetGridPresentation W m m' h) {z : Fin n → K} (z1 : ∀ i, ‖io (z i)‖ ≤ 1) {j u L'} (b : cB io r j u ∈ MumfordTateTateForms.AW.coeffFiltrationSubgroup _ (Lg.nb p L') 1) (e : L' ≤ L) :
    IsRegularAtLevel₂ io L (ev (fun i => io (z i)) (cB io r j u)) := fun β => by
  rw [ev_coe, MvPolynomial.coeff_coe]
  refine ⟨sh_mem (d := fun _ => io.range.toAddSubgroup) (m := 0) ⟨fun _ _ _ => le_rfl, one_mem io.range, fun _ _ _ a _ b => io.range.mul_mem a b⟩ (fun i => ⟨_, rfl⟩)
    (fun γ => ?_) β, le_trans (sh_mem (filtration_normBall _) (fun i => (z1 i).trans_eq (by simp)) b β) (pow_le_pow_right₀ one_p (by omega))⟩
  rw [cB, MvPolynomial.coeff_smul, MvPolynomial.coeff_map, ← map_inv₀]
  exact io.range.mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩
omit [NumberField K] in
theorem IsRegularAtLevel₂.add {f : Ic.P p n} (h : IsRegularAtLevel₂ io L f) {a : ℂ_[p]} (u : a ∈ io.range) (v : ‖a‖ ≤ 1) (β) {f'} (e : f' = .C a + f) :
    coeff β f' ∈ closure (Set.range io) ∧ ‖coeff β f'‖ ≤ p ^ L := by
  subst e
  rw [map_add, MvPowerSeries.coeff_C]
  split_ifs
  · exact ⟨subset_closure (io.range.add_mem u (h β).1), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (v.trans (one_le_pow₀ one_p)) (h β).2)⟩
  · rw [zero_add]; exact ⟨subset_closure (h β).1, (h β).2⟩
end
theorem glue {J I X Y : Type} [Zero Y] {W : J → Set X} (d : Pairwise (Function.onFun Disjoint W)) (ι : I ↪ X) (o : ∀ t a, ι a ∉ W t) (f : J → X → Y) (f' : I → Y) :
    ∃ ω : X → Y, (∀ t, ∀ u ∈ W t, ω u = f t u) ∧ (∀ a, ω (ι a) = f' a) ∧ ∀ u, (∃ t, ω u = f t u) ∨ (∃ a, ω u = f' a) ∨ ω u = 0 := by
  refine ⟨fun u => if h : ∃ t, u ∈ W t then f h.choose u else Function.extend ι f' 0 u, fun t u m => ?_,
    fun a => (dif_neg fun h => h.elim fun t m => o t _ m).trans (ι.injective.extend_apply _ _ _), fun u => ?_⟩
  · have h : ∃ t, u ∈ W t := ⟨t, m⟩
    have : h.choose = t := by_contra fun a => Set.disjoint_left.1 (d a) h.choose_spec m
    simp only [dif_pos h, this]
  · simp only [Function.extend]
    split_ifs; exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inr (.inr rfl)]
def Okj (S : Sp₀ c) (π : c.Pt S.p) (W : Set Ax) (i : c.σU → Fin S.J) (j : ℕ) (ω : Ax → Ic.P S.p n) (F' : Matrix c.σU c.σU (PolynomialsIn c.V)) : Prop :=
  (∀ t, ∀ u ∈ S.W t, π.io ((S.r t).d j) • ω u = ((S.r t).b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j)) ∧
    (∀ u β, (S.p : ℂ_[S.p]) ^ c.τ j ^ 3 * coeff β (ω u) ∈ PadicFieldIntegerSubring (π.o.k j)) ∧ ∀ (s : Ax → ℕ) w F, (∀ u, s u ≤ c.Q j) →
      w = Sum.elim (π.xs j) (fun u => ω u + (s u : ℕ)) → F = Matrix.of (fun α β => auxiliaryTransform s ((S.r (i β)).F j α)) → InC (V := c.V) π.io (c.τ j ^ 3) w ∧ ∀ α β,
        Low (c.κ j ^ 7) (F α β) ∧ Low (c.κ j ^ 7) (auxiliaryTransform s (F' α β)) ∧ ∀ D, D = (F'.map (auxiliaryTransform s) * F - 1) α β → Low (c.κ j ^ 8) D ∧
          (∀ u ∉ W, (∀ t, u ∉ S.W t) → D.degreeOf (Sum.inr u) = 0) ∧ MumfordTateTateForms.LU.S.Tiny (V := c.V) w (2 * k) (fun _ => 4 * k * c.Q₀ j) ((S.p : ℝ) ^ c.Q₀ j)⁻¹ D
theorem commonCentre_admissible_of_small_jets {S : Sp₀ c} {π : c.Pt S.p} {W : Set Ax} {i : c.σU → Fin S.J} {j : ℕ} {ω : Ax → Ic.P S.p n} {F' : Matrix c.σU c.σU (PolynomialsIn c.V)} {z : Fin n → K}
    (xs : π.xs j = fun i => .C (π.io (z i)) + .X i) (z1 : ∀ i, ‖π.io (z i)‖ ≤ 1)
    (o₁ : ∀ t, ∀ u ∈ S.W t, π.io ((S.r t).d j) • ω u = ((S.r t).b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (fun i => .C (π.io (z i)) + .X i)) (o₃ : ∀ u, IsRegularAtLevel₂ π.io (c.τ j ^ 3) (ω u))
    (ls : ∀ (s : Ax → ℕ) (G : PolynomialsIn c.V), (∀ u, s u ≤ c.Q j) → Low (c.κ j ^ 5) G → Low (c.κ j ^ 7) (auxiliaryTransform s G))
    (l₂ : ∀ (F : PolynomialsIn c.V) (G H : c.σU → PolynomialsIn c.V), Low (c.κ j ^ 7) F → (∀ i, Low (c.κ j ^ 7) (G i) ∧ Low (c.κ j ^ 7) (H i)) → Low (c.κ j ^ 8) (F - ∑ i, G i * H i))
    (f : ∀ t x, Low (c.κ j ^ 5) ((S.r t).F j x) ∧ ∀ u ∉ S.W t, ((S.r t).F j x).degreeOf (Sum.inr u) = 0)
    (f' : ∀ x y, Low (c.κ j ^ 5) (F' x y) ∧ ∀ u ∉ W, (F' x y).degreeOf (Sum.inr u) = 0)
    (T : ∀ x y, IsSmallPolynomial₂ (2 * k) (4 * k * n * c.Q₀ j) ((S.p : ℝ) ^ c.Q₀ j)⁻¹ (∑ t, jt (V := c.V) (Sum.elim (fun i => .C (π.io (z i)) + .X i) ω) (F' x t) * jt (V := c.V) (Sum.elim (fun i => .C (π.io (z i)) + .X i) ω) ((S.r (i y)).F j t) -
      if x = y then 1 else 0)) : Okj S π W i j ω F' := by
  rw [← xs] at o₁ T
  refine ⟨o₁, fun u β => Subring.subset_closure ⟨mul_mem (pow_mem (natCast_mem _ _) _) ?_, ?_⟩, fun s _ F hs e₁ e₂ => ?_⟩
  · obtain ⟨y, a⟩ := (o₃ u β).1; rw [← a]; exact (π.o.fin j).2.2 y
  · rw [norm_mul, norm_pow, np, inv_pow]; exact inv_mul_le_one_of_le₀ (o₃ u β).2 (by positivity)
  subst e₁ e₂
  refine ⟨fun u β => ?_, fun x y => ⟨ls s _ hs (f (i y) x).1, ls _ _ hs (f' x y).1, fun D e₃ => ?_⟩⟩
  · rcases u with u | u
    · refine IsRegularAtLevel₂.add (f := .X u) (fun β => ?_) ⟨_, rfl⟩ (z1 u) β (congrFun xs u)
      rw [MvPowerSeries.coeff_X]; split_ifs; exacts [⟨one_mem _, norm_one.trans_le (one_le_pow₀ one_p)⟩, ⟨zero_mem _, by simp⟩]
    · exact (o₃ u).add (natCast_mem π.io.range (s u)) (IsUltrametricDist.norm_natCast_le_one _ _) β ((add_comm _ _).trans (congrArg (· + ω u) (map_natCast _ _).symm))
  obtain rfl : D = -((if x = y then 1 else 0) - ∑ t, auxiliaryTransform s (F' x t) * auxiliaryTransform s ((S.r (i y)).F j t)) := by
    simp only [e₃, neg_sub, Matrix.sub_apply, mul_apply, one_apply, map_apply, of_apply]
  refine ⟨low_neg (l₂ _ (fun t => auxiliaryTransform s (F' x t)) (fun t => auxiliaryTransform s ((S.r (i y)).F j t)) (low_ite _ _) fun t => ⟨ls _ _ hs (f' x t).1, ls _ _ hs (f _ t).1⟩), fun u a a' => off' ?_, fun α β u v => ?_⟩
  · exact neg_mem (sub_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun t _ => mul_mem (shift_mem_supported_compl _ ((f' _ _).2 u a)) (shift_mem_supported_compl _ ((f _ _).2 u (a' _)))))
  exact (congrArg (fun D : MvPolynomial c.V (Ic.P S.p n) => ‖coeff β (D.coeff α)‖) (jet_sum₂ _ _ _ _ _ _)).trans_le (T x y α u β (deg_le v))
end Ic
set_option backward.isDefEq.respectTransparency false in
open Ic in
theorem common_centre_of_moves (hM : NodeMovesStatement) (hV : MumfordTateTateForms.LU.S.GeneratorAndPrimePowerElement) (hP : MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial) (hL : MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty) : CommonCentreStatement := fun n' B =>
  ⟨card (MumfordTateTateForms.LU.S.Ax (Option (Fin n')) (Fin n') (B + 1)), fun k A dg 𝒮 𝒮₁ => .of_forall fun _ K₀ n g Φ K _ l δ Ax _ _ c _ _ _ _ _ _ _ N e _ _ _ d₃ e₁ e₂ S W π dj ei φ => by
  subst e₁ e₂
  obtain ⟨z, hz⟩ : ∃ z : Fin n → K, ∀ i, (z i : ℂ) = Φ.y S.y₀ i := ⟨fun i => ⟨_, c.Z_finite_nonempty_le.2.2 _ S.pt.1 (le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)))⟩, fun _ => rfl⟩
  have zx : S.j ∘ Φ.y S.y₀ = fun i => π.io (z i) := funext fun i => ((ei _).trans (congrArg _ (hz i))).symm
  have z1 : ∀ i, ‖π.io (z i)‖ ≤ 1 := fun i => (congrArg _ (congrFun zx i)).ge.trans (S.pt.2.1.2.1 i)
  have I : ∀ t, (S.r t).Int π.io := fun t => by rw [show π.io = S.j.comp (algebraMap K ℂ) from RingHom.ext ei]; exact (S.int t).1
  obtain ⟨G, i, H, inv, hH⟩ := ex_inv S hM ei hz
  rw [zx] at inv hH
  choose C₁ J using fun t => jets (x := fun i => π.io (z i)) (S.r t) (G t) (by rw [← zx]; exact (S.pt.2.2 t).1) ei (I t)
  obtain ⟨C₂, mv⟩ := exists_polynomial_approx_series (n := n) hV π.io
  obtain ⟨C₃, po⟩ := hP K S.p π.io (Fin n) z (2 * k) (c.B + 1) z1
  obtain ⟨C₄, l₁⟩ := hL (Fin n ⊕ MumfordTateTateForms.LU.S.Ax (Option (Fin n)) (Fin n) (c.B + 1)) c.V Unit
  obtain ⟨C₅, l₂⟩ := hL c.V c.V c.σU
  obtain ⟨ι, hι⟩ : ∃ ι : MumfordTateTateForms.LU.S.Ax (Option (Fin n)) (Fin n) (c.B + 1) ↪ Ax, ∀ a, ι a ∈ Set.range W := ⟨(equivFin _).toEmbedding.trans W, fun _ => ⟨_, rfl⟩⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, C₁ t ≤ C := ⟨_, fun t => Finset.le_sup (f := C₁) (Finset.mem_univ t)⟩
  suffices h : ∀ᶠ j in c.UU, ∃ y : (Ax → Ic.P S.p n) × Matrix c.σU c.σU (PolynomialsIn c.V), Okj S π (Set.range W) i j y.1 y.2 by
    obtain ⟨y, h⟩ := h.choice
    exact ⟨⟨i, fun j => (y j).1, fun j => (y j).2, h⟩⟩
  filter_upwards [φ, eventually_all.2 J, c.κ_top.eventually po, eventually_all.2 fun t => (eventually_mem_coeffFiltrationSubgroup _ (I t)).and (S.r t).ok,
    eventually_all.2 fun x => eventually_all.2 fun y => (eventually_bounded_of_polynomialGrowth (c := c) (hH x y).1).and (eventually_bounded_of_polynomialGrowth (c := c) (hH x y).2.1),
    eventually_scale_inequalities (C + C₃) C₂ (C₄ + C₅) (d₃.mono fun _ h => h.2)] with j φ J po ok b ⟨s₁, s₂, s₃, s₄, s₈, s₉, κ'⟩
  have xs : π.xs j = fun i => .C (π.io (z i)) + .X i := funext fun i => by rw [Pt.xs, φ, ei, hz]; rfl
  have bn : ∀ {f : Ic.P S.p n} {ε}, IsSmallUpToOrder (c.Q j) ε f → IsSmallUpToOrder (4 * k * n * c.Q₀ j + 2 * k) ε f := fun h β u => h β (u.trans s₂)
  obtain ⟨T, bd, hT⟩ := mv _ _ (c.Q₀ j + c.τ j ^ 2) _ (fun x : c.σU × c.σU => H x.1 x.2) fun x => ⟨bn (b _ _).2, (hH _ _).2.2⟩
  obtain ⟨w, ⟨_, -, -, bw⟩, po⟩ := po _ T _ _ ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans s₃) bd
  obtain ⟨_, -, -, bd⟩ := bd
  choose G' lo sw using po
  obtain ⟨ω, o₀, o₂, o₄⟩ := glue S.dj ι (fun t a => (hι a).elim fun x e => e ▸ dj t x) (fun t u => ev (fun i => π.io (z i)) (cB π.io (S.r t) j u)) fun a => (((w a).map π.io : MvPolynomial _ _) : Ic.P S.p n)
  have o₁ := fun t u m => (cen (ok t).1.1).2 (o₀ t u m)
  have f₁ : ∀ G : MvPolynomial _ ℤ, MvPolynomial.rename (Sum.map (id : Fin n → _) ι) G = MvPolynomial.aeval (fun v => (.X (Sum.map id ι v) - .C 0 : PolynomialsIn c.V)) G := fun G => by
    simp only [map_zero, sub_zero]; exact congr($(MvPolynomial.rename_eq_aeval _) _)
  refine ⟨(_, _), commonCentre_admissible_of_small_jets (ω := ω) (F' := fun x y => MvPolynomial.rename (Sum.map id ι) (G' (x, y))) xs z1 o₁ (fun u => ?_) (fun s G hs a => ?_)
    (fun F G H a b => low_mono ((l₂ _).2 F G H a b) ((mul_one _).ge.trans (κ' _ (Nat.le_add_left _ _) _ 0 (Nat.zero_le _)))) (fun t x => ((ok t).2.2.2 x).imp_right (·.1))
    (fun x y => ?_) fun x y => ?_⟩
  · obtain ⟨t, h⟩ | ⟨a, h⟩ | h := o₄ u
    · exact h.symm ▸ regular_eval_of_mem_coeffFiltration _ z1 ((ok t).1.2 u) ((Nat.le_add_right _ _).trans s₁)
    · intro β
      rw [h, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
      exact ⟨⟨_, rfl⟩, ((bw a).2 β).1.trans (pow_le_pow_right₀ one_p ((Nat.add_le_add_left (Nat.le_add_left _ _) _).trans s₁))⟩
    · intro β
      rw [h, map_zero]; exact ⟨zero_mem _, by simp⟩
  · rw [shift_eq_aeval_X_sub_C]
    refine low_mono ((l₂ _).1 (2 * (c.τ j + 1)) _ _ _ a fun v => ?_) ((κ' _ (Nat.le_add_left _ _) _ _ le_rfl).trans (Nat.pow_le_pow_right s₉ (by norm_num)))
    rcases v with v | v
    · simp
    · simpa using (Nat.cast_le (α := ℤ)).2 ((hs v).trans s₈)
  · beta_reduce; rw [f₁]
    refine ⟨low_mono ((l₁ _).1 0 _ (fun _ => 0) _ (lo _) (by simp)) (κ' _ (Nat.le_add_right _ _) _ _ (Nat.zero_le _)),
      fun u a => off' (off fun v _ => sub_mem (MvPolynomial.X_mem_supported.2 fun e => ?_) (algebraMap_mem _ _))⟩
    rcases v with v | v
    · cases e
    · exact a (Sum.inr.inj e ▸ hι v)
  have J' := fun y => J (i y) ω _ _ (o₁ _) ((Nat.mul_le_mul_right _ ((hC _).trans (Nat.le_add_right _ _))).trans s₄)
  have := tiny (Ax := Ax) inv (fun x y => bn (b x y).1) (T := fun x y => (T (x, y)).map π.io) (fun x y => ⟨fun β _ => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact ((bd _).2 β).1, hT (x, y)⟩)
    (B := fun x y => jt (V := c.V) (Sum.elim (fun i => .C (π.io (z i)) + .X i) ω) ((S.r (i y)).F j x))
    (fun x y => shows π.io (sw (x, y)) ι o₂) (fun x y γ γ' β u v =>
      (congrArg (fun f => ‖MvPowerSeries.coeff β f - _‖) (coeff_jet_eq_aeval_hasseDeriv₂ (V := c.V) _ _ _)).trans_le (J' y x γ γ' β u v)) x y
  exact this.mono (le_of_eq (by rw [pow_add, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (one_pos.trans_le one_p).ne'), mul_one]))⟩

end TranscendenceDegreeOne.E
