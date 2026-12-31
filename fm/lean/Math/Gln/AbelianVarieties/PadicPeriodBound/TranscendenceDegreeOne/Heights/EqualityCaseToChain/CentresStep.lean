import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part13
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.ExactCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.FC
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt MumfordTateTateForms.LU.S
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {l δ p : ℕ} [Fact p.Prime]

def CentresNumericalCondition (κ y q τ r Q b a : ℕ) : Prop :=
    1 ≤ q ∧ κ ≤ q ∧ τ ^ 2 ≤ q ^ 3 ∧ a * q ^ 2 ≤ y ^ 17 ∧ a * y ^ 17 ≤ q ^ 3 ∧ a ≤ q ^ 3 ∧ a * y ^ 17 * q * τ ≤ q ^ 4 ∧ (q ^ 3 + 1) * q * κ ≤ r ∧ a * q ≤ r ∧ q * q ≤ Q ∧
      a * (τ * r + q ^ 3 * κ ^ 5 + 1) ≤ κ ^ (b + 4) ∧ (κ ^ (b + 4) + q ^ 3 + r + 1) * q ≤ 4 * Q
theorem nums {κ y q τ r Q b a : ℕ} (h₁ : a + 2 ≤ κ) (h₂ : κ ≤ y) (h₃ : q = y ^ 8) (h₄ : τ ^ 3 ≤ κ) (h₅ : q ^ 8 ≤ r) (h₆ : r ≤ κ ^ (b + 1)) (h₇ : κ ^ b ≤ r) (h₈ : r ^ 6 ≤ Q) :
    CentresNumericalCondition κ y q τ r Q b a := by
  have ay : a ≤ y := by omega
  have y1 : 1 ≤ y := by omega
  have P : ∀ {i i'}, i ≤ i' → y ^ i ≤ y ^ i' := fun h => Nat.pow_le_pow_right y1 h
  have yq : y ≤ q := h₃ ▸ Nat.le_self_pow (by omega) _
  have q2 : 2 ≤ q := by omega
  have Pq : ∀ {i}, i ≤ 8 → q ^ i ≤ r := fun h => (Nat.pow_le_pow_right (by omega) h).trans h₅
  have τκ : τ ≤ κ := (Nat.le_self_pow (by omega) _).trans h₄
  have qr : q ≤ r := by simpa using Pq (i := 1) (by omega)
  have Pr : ∀ {i}, i ≤ 6 → r ^ i ≤ Q := fun h => (Nat.pow_le_pow_right (by omega) h).trans h₈
  have k5 : q ^ 3 * κ ^ 5 ≤ r := (by gcongr; omega : q ^ 3 * κ ^ 5 ≤ q ^ 3 * q ^ 5).trans (by rw [← pow_add]; exact h₅)
  have k4 : κ ^ 4 ≤ r := (by gcongr; omega : κ ^ 4 ≤ q ^ 4).trans (Pq (by omega))
  refine ⟨by omega, by omega, (by gcongr; omega : τ ^ 2 ≤ q ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)), ?_, ?_,
    (by omega : a ≤ q).trans (Nat.le_self_pow (by omega) _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ y * q ^ 2 := by gcongr
      _ = _ := by rw [h₃]; ring
  · calc _ ≤ y * y ^ 17 := by gcongr
      _ = y ^ 18 := by ring
      _ ≤ _ := by rw [h₃, ← pow_mul]; exact P (by omega)
  · calc _ ≤ y * y ^ 17 * q * y := by gcongr; omega
      _ = y ^ 27 := by rw [h₃]; ring
      _ ≤ _ := by rw [h₃, ← pow_mul]; exact P (by omega)
  · calc _ ≤ (q ^ 3 * q) * q * q := by gcongr; exacts [by nlinarith [Nat.one_le_pow 3 q (by omega)], by omega]
      _ = q ^ 6 := by ring
      _ ≤ _ := Pq (by omega)
  · calc _ ≤ q * q := by gcongr; omega
      _ ≤ _ := by rw [← sq]; exact Pq (by omega)
  · calc _ ≤ r * r := by gcongr
      _ ≤ _ := by rw [← sq]; exact Pr (by omega)
  · calc _ ≤ κ * (κ * r + r + r) := by gcongr <;> omega
      _ = κ * (κ + 2) * r := by ring
      _ ≤ κ * (κ * κ) * κ ^ (b + 1) := by gcongr; nlinarith
      _ = _ := by ring
  · calc _ ≤ (r * r + r * r + r * r + r * r) * r := by
          have : r ≤ r * r := Nat.le_mul_self r
          gcongr
          exacts [by rw [pow_add]; gcongr, (Pq (by omega)).trans this, by omega]
      _ = 4 * r ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Pr (by omega))
theorem ar (Cs cE Cm n k p L : ℕ) : ∃ a, Cs ≤ a ∧ L + cE ≤ a ∧ n * (4 * k) ≤ a ∧ (∀ q, 1 ≤ q → Cs * (n * (4 * k * q) + 2 * k + 1) * Nat.log 2 (n * (4 * k * q) + 2 * k + 2) ≤ a * q ^ 2) ∧
    ∀ R, cE * (p * L + Cm * (R + L + 1) + 1) ≤ a * (R + 1) := by
  refine ⟨Cs * (n * (4 * k) + 2 * k + 2) ^ 2 + cE * (p * L + Cm * (L + 1) + 1) + Cs + L + cE + n * (4 * k), by omega, by omega, by omega, fun q l => ?_, fun R => ?_⟩
  · have : n * (4 * k * q) + 2 * k + 2 ≤ (n * (4 * k) + 2 * k + 2) * q := by nlinarith
    calc _ ≤ Cs * ((n * (4 * k) + 2 * k + 2) * q) * ((n * (4 * k) + 2 * k + 2) * q) := by gcongr; exacts [by omega, (Nat.log_le_self _ _).trans this]
      _ = Cs * (n * (4 * k) + 2 * k + 2) ^ 2 * q ^ 2 := by ring
      _ ≤ _ := by gcongr; omega
  · calc _ ≤ cE * ((p * L + Cm * (L + 1) + 1) * (R + 1)) := by gcongr; nlinarith [Nat.zero_le (p * L * R), Nat.zero_le (Cm * L * R)]
      _ ≤ _ := by rw [← mul_assoc]; gcongr; omega
theorem ar' {cE p Cm n κ q r Q : ℕ} (q1 : 1 ≤ q) (h : (κ + q ^ 3 + r + 1) * q ≤ 4 * Q) :
    (2 : ℝ) ^ (cE * κ + p * q ^ 3 + Cm * (r + q ^ 3 + 1)) ≤ Real.exp ((n + (cE + p + Cm) * 4 : ℕ) * Q / q) := by
  refine (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) _).trans ?_
  rw [Real.exp_one_pow, Real.exp_le_exp, le_div_iff₀ (Nat.cast_pos.2 q1), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  calc _ ≤ (cE + p + Cm) * (κ + q ^ 3 + r + 1) * q := by rw [add_mul _ Cm, add_mul cE]; gcongr (cE * ?_ + p * ?_ + Cm * ?_) * q <;> omega
    _ ≤ (cE + p + Cm) * (4 * Q) := by rw [mul_assoc]; gcongr
    _ ≤ _ := by rw [← mul_assoc]; gcongr; omega
theorem ar'' {C τ r : ℕ} (h : 2 * C ≤ τ) (l : 0 < r) : C * (r + 1) ≤ τ * r := by nlinarith
theorem exists_tensor_coordinate_eq (α : (Uz δ).σ g δ) : ∃ t, ∀ (S : Type) [Zero S] (y : TensorCoordinates₂ g δ S), tn y α = y t :=
  have h : ∀ s : Fin (2 * δ), (α.1.1 s.castSucc).isSome := fun s => (α.2.2 _).2 s.2
  ⟨_, fun _ _ _ => dif_pos h⟩
theorem rat {io : ℂ →+* ℂ_[p]} {φ s} {J : Type} {w : J → _} (S : Std Φ K l) (h : Rat Φ K io φ s w) : ∃ u, φ u ≠ 0 ∧ ∀ t : ℂ_[p], (t = 0 ∨ ∃ a β, t = (w a).coeff β) →
    ∃ f, φ u * t = φ f ∧ ∀ N (X : Tow Φ K N), X.HasIntegralSize s ⟨u, X.le u.2⟩ ∧ X.HasIntegralSize s ⟨f, X.le f.2⟩ := by
  have z : ∀ N (X : Tow Φ K N), X.HasIntegralSize s 0 := fun N X => by simpa using (X.isSz S).sum (J := Unit) ∅ 0 0 s 0 (by simp) (by simp)
  obtain ⟨u, a, b⟩ := h
  rcases isEmpty_or_nonempty J with _ | ⟨⟨j⟩⟩
  · refine ⟨1, by simp, ?_⟩
    rintro _ (rfl | ⟨j, -⟩); exacts [⟨0, by simp, fun N X => ⟨(X.isSz S).mono (X.isSz S).one (Nat.zero_le _), z N X⟩⟩, isEmptyElim j]
  · refine ⟨u, a, ?_⟩
    rintro _ (rfl | ⟨j, β, rfl⟩); exacts [⟨0, by simp, fun N X => ⟨((b j 0).2.2.choose_spec.2 N X).1, z N X⟩⟩, (b j β).2.2]
def sub {b : Base} {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (e : BoxSides b V) (f : V' ↪ V) (E : V' → Prop) : BoxSides b V' :=
  ⟨fun j v => if E v then 1 else e.e j (f v), fun j v => by split_ifs; exacts [one_pos, e.pos _ _], e.small.imp fun C h => h.mono fun j h => le_trans (Real.log_le_log
    (by simp only [card_pi, Fintype.card_fin, Nat.cast_pos]; exact Finset.prod_pos fun v _ => by split_ifs; exacts [one_pos, e.pos _ _]) (Nat.cast_le.2 (by
      simp only [card_pi, Fintype.card_fin]
      refine (Finset.prod_le_prod' fun v _ => show _ ≤ e.e j (f v) by split_ifs; exacts [e.pos _ _, le_rfl]).trans ?_
      rw [← Finset.prod_map]; exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) fun v _ _ => e.pos _ _))) h⟩
section
variable {L : Type} [Field L] (io : L →+* ℂ_[p])
def cl (n : ℕ) : Subring (PadicSeriesRing p n) := (MvPowerSeries.map io.fieldRange.topologicalClosure.subtype).range
variable {io}
theorem mem_cl {f : PadicSeriesRing p n} : f ∈ cl io n ↔ ∀ β, MvPowerSeries.coeff β f ∈ io.fieldRange.topologicalClosure :=
  ⟨by rintro ⟨f, rfl⟩ β; exact Subtype.prop _, fun h => ⟨fun β => ⟨_, h β⟩, rfl⟩⟩
theorem cl_C {t} (h : t ∈ closure (Set.range io)) : .C t ∈ cl io n := ⟨.C ⟨t, h⟩, MvPowerSeries.map_C _ _⟩
theorem C_add_X_mem_closure {t} (h : t ∈ closure (Set.range io)) (i) : .C t + .X i ∈ cl io n := add_mem (cl_C h) ⟨.X i, MvPowerSeries.map_X _ _⟩
theorem cl_div {x : Fin n → PadicSeriesRing p n} (h : ∀ i, x i ∈ cl io n) {d : 𝓞 L} (z : d ≠ 0) {w} {a : MvPolynomial (Fin n) (𝓞 L)}
    (e : io d • w = a.eval₂ (MvPowerSeries.C.comp (io.comp (algebraMap _ L))) x) : w ∈ cl io n := by
  have : a.eval₂ (MvPowerSeries.C.comp (io.comp (algebraMap _ L))) x ∈ cl io n := by
    rw [MvPolynomial.eval₂_eq]
    exact sum_mem fun β _ => mul_mem (cl_C (t := io (a.coeff β)) (subset_closure ⟨_, rfl⟩)) (prod_mem fun i _ => pow_mem (h i) _)
  rw [← inv_smul_smul₀ ((_root_.map_ne_zero io).2 (RingOfIntegers.coe_ne_zero_iff.2 z)) w, e, MvPowerSeries.smul_eq_C_mul]
  exact mul_mem (cl_C (subset_closure ⟨_, map_inv₀ _ _⟩)) this
theorem nC (t : ℂ_[p]) {a} (h : ‖t‖ ≤ a) (β) : ‖MvPowerSeries.coeff β (.C t : PadicSeriesRing p n)‖ ≤ a := by
  rw [MvPowerSeries.coeff_C]; split_ifs; exacts [h, by simpa using (norm_nonneg _).trans h]
theorem pow_mul_mem_integers_of_mem_closure [NumberField L] {r} (o : Pw io r) (j N : ℕ) {t} (h : t ∈ closure (Set.range io) ∧ ‖t‖ ≤ p ^ N) : (p : ℂ_[p]) ^ N * t ∈ PadicFieldIntegerSubring (o.k j) := by
  have := (o.fin j).1
  refine mem_admissible_iff.2 ⟨mul_mem (pow_mem (natCast_mem _ _) _) (closure_minimal (t := (o.k j).toSubalgebra.toSubmodule) ?_ (@Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ _ this) h.1), ?_⟩
  · rintro _ ⟨y, rfl⟩; exact (o.fin j).2.2 y
  · rw [norm_mul, np, inv_mul_le_iff₀ (pow_pos (one_pos.trans_le p1) _), mul_one]; exact h.2
end

theorem step {K Ax σ J J₁ J₃ J₄ : Type} [Field K] [CharZero K] {io : K →+* ℂ_[p]} [Fintype Ax] [Fintype J] [Fintype J₁] {Cm N s L e d D R : ℕ} (hO : OrdStmt) (apx : Apx io Cm)
    (ι : J₁ ⊕ J₃ ⊕ J₄ ↪ Ax) {W : Set Ax} (dj : ∀ u, ι u ∉ W) {x : Fin n → ℂ_[p]} (x1 : ∀ i, x i ∈ closure (Set.range io) ∧ ‖x i‖ ≤ 1) {w' : Ax → PadicSeriesRing p n} (i' : InC io N w')
    {w₁ : J₁ → MvPolynomial (Fin n) ℂ_[p]} (i₁ : InC io N fun u => (w₁ u : PadicSeriesRing p n)) {S : σ → J → _} {T : σ → _} {i₀} {c : J → ℂ_[p]} {c' : J → K} (lo : ∀ α m, Low e (S α m))
    (sh : ∀ α, Shows d x w₁ {i₀} (∑ m, c m • zi _ (S α m)) (T α)) {w₃ : J₃ → _} (b₃ : Bd io s L w₃) (l : L ≤ N) {G : J → _} (lG : ∀ m, Low e (G m))
    (sG : ∀ m, Shows d Empty.elim w₃ ∅ (zi K (G m)) (.C (c' m))) {F : σ → PolynomialsIn (Fin n ⊕ Ax)} {f : σ → PadicSeriesRing p n} (dF : ∀ α, ∀ u ∉ W, (F α).degreeOf (.inr u) = 0)
    (hc : ∀ m, ‖c m - io (c' m)‖ ≤ ((p : ℝ) ^ (R + N * e))⁻¹) (hT : ∀ α (β : Fin n →₀ ℕ), β.degree < n * D + d → (T α).coeff β = MvPowerSeries.coeff β (f α))
    (hF : ∀ α (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < d → β.degree ≤ n * D →
      ‖MvPowerSeries.coeff β (MvPolynomial.aeval (Sum.elim (fun i => (.C (x i) + .X i : PadicSeriesRing p n)) w') (MumfordTateTateForms.AS.hd (Finsupp.sumElim γ γ') (F α))) -
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) (f α) else 0‖ ≤ ((p : ℝ) ^ R)⁻¹) (o : Fin n → ℕ) (r : ℕ) :
    ∃ (v₁ w : Ax → PadicSeriesRing p n) (S' : Matrix σ J (PolynomialsIn (Fin n ⊕ Ax))) (G' : J → PolynomialsIn (Fin n ⊕ Ax)) (N' : 𝓞 K) (a' : Fin n ⊕ Ax → MvPolynomial (Fin n) (𝓞 K)), N' ≠ 0 ∧
      (∀ u, (a' u).totalDegree ≤ ∑ i, o i ∧ ∀ t ∈ insert N' (Set.range (a' u).coeff), HouseBound (s + p * N + Cm * (r + N + 1)) t) ∧ InC io N v₁ ∧ (∀ u, v₁ u = 0 ∨ ∃ y, v₁ u = w₁ y) ∧
      (∀ u ∈ W, w u = w' u) ∧ (∀ u, w u = v₁ u ∨ ∀ α m, (S' α m).degreeOf (.inr u) = 0) ∧ InC io N (Sum.elim (fun i => .C (x i) + .X i) w) ∧
      Nr' io r o (Sum.elim (fun i => .C (x i) + .X i) w) (fun u => .C (N' : K)⁻¹ * (a' u).map (algebraMap _ _)) ∧
      (∀ m, Low e (G' m) ∧ Ord (fun u => .C (N' : K)⁻¹ * (a' u).map (algebraMap _ K)) true d (G' m) ∧ ∀ α, Low e (S' α m)) ∧
      ∀ α, (∀ i, ((F - S' *ᵥ G') α).degreeOf (.inr (ι (.inr (.inr i)))) = 0) ∧
        Tiny (fun u => setVariableZero i₀ (Sum.elim (fun i => .C (x i) + .X i) w u)) d (fun _ => D) ((p : ℝ) ^ R)⁻¹ ((F - S' *ᵥ G') α) := by
  obtain ⟨M, N0, hN, b₃⟩ := b₃
  let v₁ : Ax → PadicSeriesRing p n := Function.extend ι (Sum.elim (fun u => w₁ u) 0) 0
  let v₃ : Ax → PadicSeriesRing p n := Function.extend ι (Sum.elim (fun u => w₁ u) (Sum.elim (fun u => .C (io ((w₃ u).coeff 0))) 0)) 0
  let w : Ax → PadicSeriesRing p n := fun u => if u ∈ W then w' u else v₃ u
  have wι : ∀ u, w (ι u) = _ := fun u => (if_neg (dj u)).trans (ι.injective.extend_apply _ _ u)
  have c₁ : ∀ u, v₁ u = 0 ∧ (∀ y, ι (.inl y) ≠ u) ∨ ∃ y, v₁ u = w₁ y ∧ w u = v₁ u := fun u => by
    by_cases h : ∃ y, ι y = u
    · obtain ⟨y | y, rfl⟩ := h
      exacts [.inr ⟨y, ι.injective.extend_apply _ _ _, (wι _).trans (ι.injective.extend_apply (Sum.elim (fun u => (w₁ u : PadicSeriesRing p n)) 0) _ (.inl y)).symm⟩,
        .inl ⟨ι.injective.extend_apply _ _ _, fun _ e => by cases ι.injective e⟩]
    · exact .inl ⟨Function.extend_apply' _ _ _ h, fun _ e => h ⟨_, e⟩⟩
  have z₀ : ∀ β, MvPowerSeries.coeff β (0 : PadicSeriesRing p n) ∈ closure (Set.range io) ∧ ‖MvPowerSeries.coeff β (0 : PadicSeriesRing p n)‖ ≤ p ^ N :=
    fun β => ⟨subset_closure ⟨0, by simp⟩, by simp⟩
  have i₂ : InC io N (Sum.elim (fun i => .C (x i) + .X i) w) := by
    rintro (i | u) β
    · refine ⟨mem_cl.1 (C_add_X_mem_closure (x1 i).1 i) β, le_trans ?_ (one_le_pow₀ p1)⟩
      rw [Sum.elim_inl, map_add]
      exact ult (nC _ (x1 i).2 _) (by rw [MvPowerSeries.coeff_X]; split_ifs <;> simp)
    · rw [Sum.elim_inr]
      by_cases h : u ∈ W
      · rw [show w u = _ from if_pos h]; exact i' u β
      · by_cases h' : ∃ y, ι y = u
        · obtain ⟨y, rfl⟩ := h'
          rw [wι]
          rcases y with y | y | y
          exacts [i₁ y β, ⟨mem_cl.1 (cl_C (subset_closure ⟨_, rfl⟩)) β, nC _ (((b₃ y).2 0).1.trans (pow_le_pow_right₀ p1 l)) β⟩, z₀ β]
        · rw [show w u = 0 from (if_neg h).trans (Function.extend_apply' _ _ _ h')]; exact z₀ β
  obtain ⟨N', a', z₁, z₂, z₃, z₄⟩ := cen apx i₂ o r N0 hN
  let f₁ : Fin n ⊕ J₁ → Fin n ⊕ Ax := Sum.elim .inl (.inr ∘ fun u => ι (.inl u))
  let f₃ : Empty ⊕ J₃ → Fin n ⊕ Ax := Sum.elim Empty.elim (.inr ∘ fun u => ι (.inr (.inl u)))
  have j₁ : f₁.Injective :=
    Sum.inl_injective.sumElim (Sum.inr_injective.comp (ι.injective.comp Sum.inl_injective)) fun _ _ => Sum.inl_ne_inr
  have j₃ : f₃.Injective :=
    Function.Injective.sumElim (fun u => u.elim) (Sum.inr_injective.comp (ι.injective.comp (Sum.inr_injective.comp Sum.inl_injective))) fun u => u.elim
  refine ⟨v₁, w, .of fun α m => MvPolynomial.rename f₁ (S α m), fun m => MvPolynomial.rename f₃ (G m),
    N', a', z₁, z₂, fun u β => ?_, fun u => (c₁ u).imp (·.1) (·.imp fun _ h => h.1), fun u h => if_pos h,
    fun u => (c₁ u).symm.imp (fun h => h.choose_spec.2) fun h α m => ?_, i₂, z₃, fun m => ⟨low_rename_of_injective₂ j₃ (lG m), ?_, fun α => ?_⟩, fun α => ?_⟩
  · rcases c₁ u with h | ⟨y, h, -⟩
    exacts [h.1 ▸ z₀ β, h ▸ i₁ y β]
  · rw [of_apply]; exact degreeOf_rename_eq_zero_of_notMem_range (by rintro (y | y) e; exacts [Sum.inl_ne_inr e, h.2 y (Sum.inr_injective e)]) _
  · have := hO K (MvPolynomial (Fin n) K) _ (Fin n ⊕ Ax) d w₃ (G m) (c' m) (.inr ∘ fun u => ι (.inr (.inl u))) 0
      (fun u => .C (N' : K)⁻¹ * (a' u).map (algebraMap _ K)) (sG m) (fun u => by
      obtain ⟨y, h, h'⟩ := ((b₃ u).2 0).2
      exact (z₄ (.inr (ι (.inr (.inl u)))) _ y (wι _) h h').trans (by simp)) 1
    rwa [placement_zero_eq_rename, map_one, mul_one] at this
  · rw [of_apply]; exact low_rename_of_injective₂ j₁ (lo _ m)
  simp only [Pi.sub_apply, mulVec, dotProduct, of_apply]
  refine ⟨fun i => deg0.2 fun h => ?_, tiny (ι₁ := fun u => ι (.inl u)) (ι₃ := fun u => ι (.inr (.inl u)))
    (sh α) sG (fun u => wι _) (fun u => wι _) (fun u => (_root_.em (u ∈ W)).imp (fun h => if_pos h) (dF α u))
    (one_le_pow₀ p1) (by positivity) (fun u β => (i₂ u β).2) (fun m => ⟨(lo _ m).1, ?_⟩) (hT α) (hF α)⟩
  · rcases Finset.mem_union.1 (MvPolynomial.vars_sub_subset _ h) with h | h
    · exact deg0.1 (dF α _ (dj _)) h
    · obtain ⟨m, -, h⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_sum_subset _ _ h)
      rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ h) with h | h <;> obtain ⟨y | y, -, e⟩ := MvPolynomial.mem_vars_rename _ _ h
      exacts [Sum.inl_ne_inr e, Sum.inl_ne_inr (ι.injective (Sum.inr_injective e)), y.elim, Sum.inl_ne_inr (Sum.inr_injective (ι.injective (Sum.inr_injective e)))]
  · have : (0 : ℝ) < p := one_pos.trans_le p1
    rw [← le_div_iff₀ (by positivity), div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]; exact hc m

end TranscendenceDegreeOne.E.FC
