import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.JetOrder

open Fintype NumberField MvPolynomial
noncomputable section
namespace TranscendenceDegreeOne.E.FC
open MumfordTateTateForms.LG MumfordTateTateForms.LU.S Classical
open MumfordTateTateForms.AS (hd)
open JetModuleSystems (ExponentBox₅ mon)
variable {p n : ℕ} [Fact p.Prime] {V A K : Type} [Field K] {io : K →+* ℂ_[p]}
abbrev PadicSeriesRing (p n : ℕ) [Fact p.Prime] := MvPowerSeries (Fin n) ℂ_[p]
theorem p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
theorem np (L : ℕ) : ‖(p : ℂ_[p]) ^ L‖ = ((p : ℝ) ^ L)⁻¹ := by
  rw [norm_pow, ← inv_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
theorem ult {x y : ℂ_[p]} {a} (h : ‖x‖ ≤ a) (h' : ‖y‖ ≤ a) : ‖x + y‖ ≤ a := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
def jh {S : Type} [CommRing S] (w : V → S) : MvPolynomial V ℤ →+* MvPolynomial V S := eval₂Hom (Int.castRingHom _) fun u => C (w u) + X u
theorem jet_maps_eq {S : Type} [CommRing S] (w : V → S) (g) : jt w g = jh w g := rfl
def B (a : ℝ) (f : MvPolynomial V (PadicSeriesRing p n)) : Prop := ∀ α β, ‖MvPowerSeries.coeff β (f.coeff α)‖ ≤ a
theorem B.nn {a} {f : MvPolynomial V (PadicSeriesRing p n)} (h : B a f) : 0 ≤ a := (norm_nonneg _).trans (h 0 0)
theorem B.mul {a b} {f g : MvPolynomial V (PadicSeriesRing p n)} (h : B a f) (h' : B b g) : B (a * b) (f * g) := fun α β => by
  simp only [coeff_mul, map_sum, MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nn h'.nn) fun _ _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nn h'.nn) fun _ _ => ?_
  rw [norm_mul]; exact mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) h.nn
theorem B.sum {J : Type} {a} (z : 0 ≤ a) (t : Finset J) {f : J → MvPolynomial V (PadicSeriesRing p n)} (h : ∀ i ∈ t, B a (f i)) : B a (∑ i ∈ t, f i) := fun α β => by
  rw [coeff_sum, map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg z fun i l => h i l _ _
theorem B.C {a} {f : PadicSeriesRing p n} (h : ∀ β, ‖MvPowerSeries.coeff β f‖ ≤ a) : B (V := V) a (C f) := fun α β => by
  rw [coeff_C]; split_ifs; exacts [h β, by simpa using (norm_nonneg _).trans (h 0)]
theorem B.exactCentres_constant_aux (t : ℂ_[p]) : B (V := V) (n := n) ‖t‖ (.C (.C t)) := .C fun β => by rw [MvPowerSeries.coeff_C]; split_ifs <;> simp
theorem B.jt {H : ℝ} {W : V → PadicSeriesRing p n} (l : 1 ≤ H) (h : ∀ u β, ‖MvPowerSeries.coeff β (W u)‖ ≤ H) {g e} (d : g.totalDegree ≤ e) : B (H ^ e) (jt W g) := by
  have o : B (V := V) (p := p) (n := n) 1 1 := by simpa using B.exactCentres_constant_aux (V := V) (p := p) (n := n) 1
  have x : ∀ u k, B (H ^ k) ((.C (W u) + X u : MvPolynomial V (PadicSeriesRing p n)) ^ k) := fun u k => by
    induction k with
    | zero => simpa using o
    | succ k ih =>
      rw [pow_succ, pow_succ]
      refine ih.mul fun α β => ?_
      rw [MvPolynomial.coeff_add, map_add]
      refine ult (B.C (h u) _ _) ?_
      rw [coeff_X']; split_ifs; exacts [(by simpa using o 0 β : _ ≤ (1 : ℝ)).trans l, by simpa using zero_le_one.trans l]
  have y : ∀ (t : Finset V) (μ : V → ℕ), B (H ^ ∑ u ∈ t, μ u) (∏ u ∈ t, (.C (W u) + X u : MvPolynomial V (PadicSeriesRing p n)) ^ μ u) := fun t μ => by
    induction t using Finset.induction_on with
    | empty => simpa using o
    | insert u t m ih => rw [Finset.sum_insert m, Finset.prod_insert m, pow_add]; exact (x _ _).mul ih
  rw [jet_maps_eq, jh, coe_eval₂Hom, eval₂_eq]
  refine .sum (by positivity) _ fun μ m α β => ?_
  have := (B.exactCentres_constant_aux (g.coeff μ : ℂ_[p])).mul (y μ.support μ) α β
  rw [map_intCast, map_intCast] at this
  exact this.trans ((mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (pow_le_pow_right₀ l ((le_totalDegree m).trans d)))
def setVariableZero (i : Fin n) : PadicSeriesRing p n →+* PadicSeriesRing p n := MvPowerSeries.rescale (Function.update 1 i 0)
theorem coeff_setVariableZero (i : Fin n) (f : PadicSeriesRing p n) (β) : MvPowerSeries.coeff β (setVariableZero i f) = if β i = 0 then MvPowerSeries.coeff β f else 0 := by
  rw [setVariableZero, MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_eq_single i (fun j _ e => by simp [e]) (by simp)]
  split_ifs with h <;> simp [h]
theorem setVariableZero_C (i : Fin n) (t) : setVariableZero i (.C t : PadicSeriesRing p n) = .C t := by
  ext β; rw [coeff_setVariableZero, MvPowerSeries.coeff_C]; split_ifs with a b b <;> simp_all
theorem setVariableZero_X (i : Fin n) : setVariableZero i (.X i : PadicSeriesRing p n) = 0 := by
  ext β; rw [coeff_setVariableZero, MvPowerSeries.coeff_X]; split_ifs with a b <;> simp_all
theorem InC.kil [Fintype V] {L} {W : V → PadicSeriesRing p n} (h : InC io L W) (i) : InC io L fun u => setVariableZero i (W u) := fun u β => by
  rw [coeff_setVariableZero]; split_ifs; exacts [h u β, ⟨subset_closure ⟨0, map_zero _⟩, by simp⟩]
theorem coeff_jet_eq_aeval_hasseDeriv {S : Type} [CommRing S] [Algebra ℤ S] (a : V → S) (g : MvPolynomial V ℤ) (α) : (jt a g).coeff α = aeval a (hd α g) := by
  rw [MumfordTateTateForms.AS.hd, ← AlgHom.coe_toRingHom, ← coeff_map, jet_maps_eq, jh]
  refine congrArg (fun P : MvPolynomial V S => P.coeff α) ?_
  induction g using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add a b c d => simp only [map_add, c, d]
  | mul_X a i c => simp only [map_mul, c]; simp
theorem co_sh (T : MvPolynomial (Fin n) ℂ_[p]) (γ β) : ((JetModuleSystems.Vl.sh T).coeff γ).coeff β = (∏ i, (β i + γ i).choose (γ i) : ℕ) * T.coeff (β + γ) := by
  induction T using MvPolynomial.induction_on' with
  | add a b c d => simp only [map_add, MvPolynomial.coeff_add, c, d, mul_add]
  | monomial a c =>
    rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul, coeff_smul, coeff_smul, coeff_smul, JetModuleSystems.Vl.sh_mon, coeff_monomial, coeff_monomial]
    by_cases h : a = β + γ
    · simp [h, mul_comm]
    · rw [if_neg h]
      split_ifs with e
      · obtain ⟨i, l⟩ : ∃ i, a i < γ i := by
          by_contra! l; exact h (by rw [← e, tsub_add_cancel_of_le l])
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt l])]; simp
      · simp
theorem co_T (T : MvPolynomial (Fin n) ℂ_[p]) (γ β) (γ' : A →₀ ℕ) : MvPowerSeries.coeff β ((aeval (fun i => (.C (.X i) + X (.inl i) : MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n))) T).coeff
    (Finsupp.sumElim γ γ')) = if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * T.coeff (β + γ) else 0 := by
  have e : aeval (fun i => (.C (.X i) + X (.inl i) : MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n))) T = rename .inl (map coeToMvPowerSeries.ringHom (JetModuleSystems.Vl.sh T)) := by
    induction T using MvPolynomial.induction_on with
    | C a => simp [JetModuleSystems.Vl.sh]; rfl
    | add a b c d => simp only [map_add, c, d]
    | mul_X a i c => simp only [map_mul, c]; simp [JetModuleSystems.Vl.sh, add_comm]
  rw [e]
  split_ifs with h
  · rw [h, show Finsupp.sumElim γ (0 : A →₀ ℕ) = γ.mapDomain .inl from Finsupp.ext fun x => by
      cases x <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range], coeff_rename_mapDomain _ Sum.inl_injective, coeff_map, ← co_sh]
    rfl
  · rw [coeff_rename_eq_zero _ _ _ fun u e => absurd (Finsupp.ext fun a => by
      simpa [Finsupp.mapDomain_of_notMem_range] using (DFunLike.congr_fun e (.inr a)).symm) h, map_zero]
theorem placement_zero_eq_rename {I J : Type} (ι₀ : I → V) (ι : J → V) (G) : shiftedRename ι₀ ι 0 G = rename (Sum.elim ι₀ ι) G := by
  rw [shiftedRename, rename_eq_aeval]; congr 2; funext x; cases x <;> simp
theorem low_rename_of_injective₂ {V' : Type} {f : V' → V} (i : f.Injective) {s G} (h : Low s G) : Low s (rename f G) := ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
  by_cases z : (rename f G).coeff μ = 0
  · simp [z]
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
    rw [coeff_rename_mapDomain _ i]; exact h.2 u⟩
theorem deg0 {G : MvPolynomial V ℤ} {u} : G.degreeOf u = 0 ↔ u ∉ G.vars := by rw [mem_vars_iff_degreeOf_ne_zero, not_not]
theorem degreeOf_rename_eq_zero_of_notMem_range {V' : Type} {f : V' → V} {u} (h : ∀ x, f x ≠ u) (G : MvPolynomial V' ℤ) : (rename f G).degreeOf u = 0 :=
  deg0.2 fun m => let ⟨x, _, e⟩ := mem_vars_rename _ _ m; h x e
theorem jet_at_exact_centre {S I J : Type} [CommRing S] [Algebra S (PadicSeriesRing p n)] (x : I → S) (ξ : I → PadicSeriesRing p n) (ι₀ : I → V) (ι : J → V) (W : V → PadicSeriesRing p n)
    (h : ∀ i, W (ι₀ i) = algebraMap _ _ (x i) + ξ i) (G) : aeval (Sum.elim (fun i => algebraMap S (MvPolynomial V (PadicSeriesRing p n)) (x i) + (.C (ξ i) + X (ι₀ i)))
      fun a => .C (W (ι a)) + X (ι a)) (zi S G) = jt W (rename (Sum.elim ι₀ ι) G) := by
  rw [jet_maps_eq, zi]
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add a b c d => simp only [map_add, c, d]
  | mul_X a i c => simp only [map_mul, c]; congr 1; cases i <;> simp [h, jh, add_assoc]
theorem cc_aeval {S I : Type} [CommRing S] [Algebra S (PadicSeriesRing p n)] (f : I → MvPolynomial V (PadicSeriesRing p n)) (w : MvPolynomial I S) :
    constantCoeff (aeval f w) = aeval (fun i => constantCoeff (f i)) w := by
  induction w using MvPolynomial.induction_on <;> simp [*]

theorem tiny [Fintype A] {J₁ J₃ J : Type} [Fintype J] {d D e : ℕ} {i₀ : Fin n} {x : Fin n → ℂ_[p]} {w₁ : J₁ → _} {w₃ : J₃ → _} {ι₁ : J₁ → A} {ι₃ : J₃ → A} {w w' : A → PadicSeriesRing p n}
    {S : J → _} {G : J → _} {F : MvPolynomial (Fin n ⊕ A) ℤ} {c : J → ℂ_[p]} {c' : J → K} {T} {f : PadicSeriesRing p n} {δ H : ℝ}
    (s : Shows d x w₁ {i₀} (∑ m, c m • zi _ (S m)) T) (g : ∀ m, Shows d Empty.elim w₃ ∅ (zi K (G m)) (.C (c' m)))
    (e₁ : ∀ a, w (ι₁ a) = w₁ a) (e₃ : ∀ a, w (ι₃ a) = .C (io ((w₃ a).coeff 0))) (e' : ∀ u, w u = w' u ∨ F.degreeOf (.inr u) = 0)
    (l : 1 ≤ H) (z : 0 ≤ δ) (b : ∀ u β, ‖MvPowerSeries.coeff β (Sum.elim (fun i => .C (x i) + .X i) w u)‖ ≤ H) (q : ∀ m, (S m).totalDegree ≤ e ∧ ‖c m - io (c' m)‖ * H ^ e ≤ δ)
    (t : ∀ β : Fin n →₀ ℕ, β.degree < n * D + d → T.coeff β = MvPowerSeries.coeff β f)
    (r : ∀ (γ : Fin n →₀ ℕ) (γ' : A →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < d → β.degree ≤ n * D →
      ‖MvPowerSeries.coeff β (aeval (Sum.elim (fun i => (.C (x i) + .X i : PadicSeriesRing p n)) w') (hd (Finsupp.sumElim γ γ') F)) -
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) f else 0‖ ≤ δ) :
    Tiny (fun u => setVariableZero i₀ (Sum.elim (fun i => .C (x i) + .X i) w u)) d (fun _ => D) δ
      (F - ∑ m, rename (Sum.elim .inl (.inr ∘ ι₁)) (S m) * rename (Sum.elim Empty.elim (.inr ∘ ι₃)) (G m)) := fun α β a o => by
  letI : Algebra K ℂ_[p] := io.toAlgebra
  set W : Fin n ⊕ A → PadicSeriesRing p n := fun u => setVariableZero i₀ (Sum.elim (fun i => .C (x i) + .X i) w u) with hW
  have aK : ∀ t, algebraMap K (PadicSeriesRing p n) t = .C (io t) := fun t => by rw [MvPowerSeries.algebraMap_apply]; rfl
  have aC : ∀ t : ℂ_[p], algebraMap _ (MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n)) t = .C (.C t) := fun _ => rfl
  have k : ∀ P : MvPolynomial (Fin n) ℂ_[p], aeval (fun i => setVariableZero i₀ (.X i : PadicSeriesRing p n)) P = setVariableZero i₀ (P : PadicSeriesRing p n) := fun P => by
    induction P using MvPolynomial.induction_on <;> simp [*, setVariableZero_C]; rfl
  have s' := s (MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n)) (RingHom.ker constantCoeff) (fun i => .C (setVariableZero i₀ (.X i)) + X (.inl i)) (fun a => .C (W (.inr (ι₁ a))) + X (.inr (ι₁ a)))
    (by rintro _ rfl; simp [setVariableZero_X]) fun a => by
      rw [RingHom.mem_ker, map_sub, cc_aeval]; simp only [map_add, constantCoeff_C, constantCoeff_X, add_zero, k, hW, Sum.elim_inr, e₁, sub_self]
  have g' := fun m => g m (MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n)) (RingHom.ker constantCoeff) (fun i => .C i.elim + X i.elim) (fun a => .C (W (.inr (ι₃ a))) + X (.inr (ι₃ a)))
    (by simp) fun a => by
      rw [(w₃ a).eq_C_of_isEmpty]; simp [RingHom.mem_ker, hW, e₃, setVariableZero_C, sub_eq_zero, aK]
  have j₁ := jet_at_exact_centre x (fun i => setVariableZero i₀ (.X i)) .inl (.inr ∘ ι₁) W fun i => by simp [hW, setVariableZero_C]; rfl
  have j₃ := jet_at_exact_centre (S := K) Empty.elim Empty.elim Empty.elim (.inr ∘ ι₃) W fun i => i.elim
  simp only [Function.comp_apply] at j₁ j₃
  simp only [map_sum, map_smul, j₁] at s'
  simp only [j₃, aeval_C] at g'
  have eT : aeval (fun i => (.C (setVariableZero i₀ (.X i)) + X (.inl i) : MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n))) T =
      map (setVariableZero i₀) (aeval (fun i => (.C (.X i) + X (.inl i) : MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n))) T) := by
    clear s' t s
    induction T using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, aC, map_C, setVariableZero_C]
    | add a b c d => simp only [map_add, c, d]
    | mul_X a i c => simp only [map_mul, c]; simp
  have eF : jt W F = map (setVariableZero i₀) (jt (Sum.elim (fun i => (.C (x i) + .X i : PadicSeriesRing p n)) w') F) :=
    hom_congr_vars (f₁ := jh _) (f₂ := (map (setVariableZero i₀)).comp (jh _)) (RingHom.ext_int _ _) (fun u m _ => by
      cases u with
      | inl i => simp [hW, jh]
      | inr u => simp [hW, jh, (e' u).resolve_right fun y => deg0.1 y m]) rfl
  have m := add_mem s' (sum_mem fun m (_ : m ∈ Finset.univ) => Ideal.mul_mem_left _ (jt W (rename (Sum.elim .inl (.inr ∘ ι₁)) (S m))) (g' m))
  have y := congrArg (MvPowerSeries.coeff β) ((MumfordTateTateForms.LU.mem_jetOrderIdeal_iff d _).1 (MumfordTateTateForms.LU.ker_constantCoeff_pow_jetOrder _ _ d m) α a)
  obtain ⟨⟨γ, γ'⟩, rfl : Finsupp.sumElim γ γ' = α⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective α
  have a' : γ.degree + γ'.degree < d := by simpa [Finsupp.degree_eq_sum] using a
  have o' : β.degree ≤ n * D := by
    rw [Finsupp.degree_eq_sum]; exact (Finset.sum_le_sum fun i _ => (o i).le).trans_eq (by simp)
  have u := ult (x := MvPowerSeries.coeff β ((jt W F - aeval (fun i => (.C (setVariableZero i₀ (.X i)) + X (.inl i) : MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n))) T).coeff (Finsupp.sumElim γ γ')))
    (by
      rw [eF, eT, ← map_sub, coeff_map, coeff_setVariableZero]
      split_ifs
      · rw [coeff_sub, map_sub, coeff_jet_eq_aeval_hasseDeriv, co_T, t _ (by rw [map_add]; omega)]; exact r _ _ _ a' o'
      · simpa using z)
    (B.sum z Finset.univ (fun m _ α β => ((B.exactCentres_constant_aux (c m - io (c' m))).mul (B.jt (W := W) l (fun u β => by
      rw [coeff_setVariableZero]; split_ifs; exacts [b _ _, by simpa using zero_le_one.trans l]) ((totalDegree_rename_le (Sum.elim .inl (.inr ∘ ι₁)) _).trans (q m).1)) α β).trans (q m).2)
      (Finsupp.sumElim γ γ') β)
  rw [← sub_zero (_ + _), ← map_zero (MvPowerSeries.coeff β), ← y, ← map_add, ← map_sub, ← MvPolynomial.coeff_add, ← coeff_sub] at u
  refine le_of_eq_of_le (congrArg (fun P : MvPolynomial _ (PadicSeriesRing p n) => ‖MvPowerSeries.coeff β (P.coeff (Finsupp.sumElim γ γ'))‖) ?_) u
  have : ∀ t : K, algebraMap K (MvPolynomial (Fin n ⊕ A) (PadicSeriesRing p n)) t = .C (.C (io t)) := fun _ => by rw [← aK]; rfl
  simp only [jet_maps_eq, map_sub, map_sum, map_mul, Algebra.smul_def, aC, this, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_comm _ (C (MvPowerSeries.C _))]
  ring

def Apx (io : K →+* ℂ_[p]) (C : ℕ) : Prop := ∀ x ∈ closure (Set.range io), ‖x‖ ≤ 1 → ∀ R, ∃ y : 𝓞 K, HouseBound (C * (R + 1)) y ∧ ‖io y - x‖ ≤ ((p : ℝ) ^ R)⁻¹
theorem Apx.ex {C} (h : Apx io C) {x} {L : ℕ} (m : x ∈ closure (Set.range io)) (l : ‖x‖ ≤ p ^ L) (R) :
    ∃ y : 𝓞 K, HouseBound (C * (R + L + 1)) y ∧ ‖io (y / p ^ L) - x‖ ≤ ((p : ℝ) ^ R)⁻¹ := by
  have z : (0 : ℝ) < p := one_pos.trans_le p1
  obtain ⟨y, a, b⟩ := h (p ^ L * x) (map_mem_closure (f := fun z => (p : ℂ_[p]) ^ L * z) (by fun_prop) m (by rintro _ ⟨y, rfl⟩; exact ⟨p ^ L * y, by simp⟩))
    (by rw [norm_mul, np, inv_mul_le_iff₀ (by positivity), mul_one]; exact l) (R + L)
  have n : (p : ℂ_[p]) ^ L ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨y, a, ?_⟩
  rw [map_div₀, map_pow, map_natCast, div_sub' n, norm_div, np, div_le_iff₀ (by positivity), ← mul_inv, ← pow_add]; exact b
theorem hmono {s s'} {y : 𝓞 K} (h : HouseBound s y) (l : s ≤ s') : HouseBound s' y := fun σ => (h σ).trans (pow_le_pow_right₀ one_le_two l)
theorem hmul {s s'} {y y' : 𝓞 K} (h : HouseBound s y) (h' : HouseBound s' y') : HouseBound (s + s') (y * y') := fun σ => by
  rw [pow_add, show ((y * y' : 𝓞 K) : K) = y * y' from map_mul _ _ _, map_mul, norm_mul]; exact mul_le_mul (h σ) (h' σ) (norm_nonneg _) (by positivity)
theorem hp (q L : ℕ) : HouseBound (q * L) ((q : 𝓞 K) ^ L) := fun σ => by
  rw [show σ (((q : 𝓞 K) ^ L : 𝓞 K) : K) = (q : ℂ) ^ L by simp, norm_pow, Complex.norm_natCast, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le) _
variable [CharZero K]
theorem con {J : Type} {C L : ℕ} (h : Apx io C) (i : ∀ y : 𝓞 K, ‖io y‖ ≤ 1) {c : J → ℂ_[p]} (m : ∀ a, c a ∈ closure (Set.range io) ∧ ‖c a‖ ≤ p ^ L) (R) :
    ∃ c' : J → K, Bd io (p * L + C * (R + L + 1)) L (fun a => (.C (c' a) : MvPolynomial Empty K)) ∧ ∀ a, ‖c a - io (c' a)‖ ≤ ((p : ℝ) ^ R)⁻¹ := by
  choose y a b using fun a => h.ex (m a).1 (m a).2 R
  have n := (Fact.out : p.Prime).ne_zero
  refine ⟨_, ⟨p ^ L, by simp [n], hmono (hp p L) (by omega), fun u => ⟨by simp, fun β => ?_⟩⟩, fun u => (norm_sub_rev _ _).trans_le (b u)⟩
  rw [Subsingleton.elim β 0, coeff_zero_C]
  refine ⟨?_, y u, hmono (a u) (by omega), by simp [mul_div_cancel₀, n]⟩
  rw [map_div₀, map_pow, map_natCast, norm_div, np, div_inv_eq_mul]; exact mul_le_of_le_one_left (by positivity) (i _)
theorem cen [Fintype V] {C L s : ℕ} (h : Apx io C) {W : V → PadicSeriesRing p n} (m : InC io L W) (e : Fin n → ℕ) (r : ℕ) {N : 𝓞 K} (z : N ≠ 0) (hN : HouseBound s N) :
    ∃ (N' : 𝓞 K) (a : V → MvPolynomial (Fin n) (𝓞 K)), N' ≠ 0 ∧ (∀ u, (a u).totalDegree ≤ ∑ i, e i ∧ ∀ x ∈ insert N' (Set.range (a u).coeff), HouseBound (s + p * L + C * (r + L + 1)) x) ∧
      Nr' io r e W (fun u => .C (N' : K)⁻¹ * (a u).map (algebraMap _ _)) ∧
      ∀ u (t : K) (y : 𝓞 K), W u = .C (io t) → HouseBound s y → y = N * t → .C (N' : K)⁻¹ * (a u).map (algebraMap _ K) = .C t := by
  have p0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have z' : (N : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 z
  have h0 : ∀ s, HouseBound s (0 : 𝓞 K) := fun s σ => by simp
  have q : ∀ u, ∃ a : MvPolynomial (Fin n) (𝓞 K), (a.totalDegree ≤ ∑ i, e i ∧ ∀ β, HouseBound (s + p * L + C * (r + L + 1)) (a.coeff β)) ∧
      (∀ β : Fin n →₀ ℕ, (∀ i, β i < e i) → ‖io ((N * p ^ L : K)⁻¹ * a.coeff β) - MvPowerSeries.coeff β (W u)‖ ≤ ((p : ℝ) ^ r)⁻¹) ∧
      ∀ (t : K) (y : 𝓞 K), W u = .C (io t) → HouseBound s y → y = N * t → .C (N * p ^ L : K)⁻¹ * a.map (algebraMap _ K) = .C t := fun u => by
    by_cases c : ∃ (t : K) (y : 𝓞 K), W u = .C (io t) ∧ HouseBound s y ∧ y = N * t
    · obtain ⟨t, y, a, b, c⟩ := c
      have : (N * p ^ L : K)⁻¹ * (y * p ^ L : 𝓞 K) = t := by
        rw [show ((y * p ^ L : 𝓞 K) : K) = y * p ^ L by simp, c]; field_simp
      refine ⟨.C (y * p ^ L), ⟨(totalDegree_C _).trans_le (Nat.zero_le _), fun β => ?_⟩, fun β _ => ?_, fun t' _ a' _ _ => ?_⟩
      · rw [coeff_C]; split_ifs; exacts [hmono (hmul b (hp p L)) (by omega), h0 _]
      · rw [a, coeff_C, MvPowerSeries.coeff_C]
        by_cases o : β = 0
        · rw [if_pos o, if_pos o.symm, this]; simp
        · rw [if_neg o, if_neg (Ne.symm o)]; simp
      · rw [map_C, ← map_mul, ← io.injective (MvPowerSeries.C_injective (a.symm.trans a'))]; exact congrArg _ this
    · choose y a b using fun β => h.ex (m u β).1 (m u β).2 r
      have f : ∀ β, (∑ x ∈ Finset.univ.image (mon (e := e)), monomial x (N * y x)).coeff β = if β ∈ Finset.univ.image (mon (e := e)) then N * y β else 0 := fun β => by
        simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      refine ⟨∑ x ∈ Finset.univ.image (mon (e := e)), monomial x (N * y x), ⟨totalDegree_finsetSum_le fun x l => (totalDegree_monomial_le _ _).trans ?_, fun β => ?_⟩, fun β l => ?_,
        fun t y a b d => absurd ⟨t, y, a, b, d⟩ c⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 l
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]; exact Finset.sum_le_sum fun i _ => (x i).2.le
      · rw [f]; split_ifs; exacts [hmono (hmul hN (a β)) (by omega), h0 _]
      · rw [f, if_pos (by exact Finset.mem_image.2 ⟨fun i => ⟨_, l i⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)]
        convert b β using 4
        rw [show ((N * y β : 𝓞 K) : K) = N * y β by simp]; field_simp
  choose a b c d using q
  have : ((N * p ^ L : 𝓞 K) : K) = N * p ^ L := by simp
  refine ⟨N * p ^ L, a, by simp [z, (Fact.out : p.Prime).ne_zero], fun u => ⟨(b u).1, ?_⟩, fun u β l => ?_, this ▸ d⟩
  · rintro _ (rfl | ⟨β, rfl⟩); exacts [hmono (hmul hN (hp p L)) (by omega), (b u).2 β]
  · rw [coeff_C_mul, coeff_map, this]; exact c u β l

end TranscendenceDegreeOne.E.FC
