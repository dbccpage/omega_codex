import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LongWordsKillCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleStability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {Q I : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {A : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]} {z : I → U}
  (dn : ∀ D : Subgroup U, IsClosed (D : Set U) → (∀ i, z i ∈ D) → ∀ y, y ∈ D)
include dn
omit [IsTopologicalGroup Q] in
theorem exists_form_generator_ne_zero (h : IsZeroExtendedHom U x) (x0 : x ≠ 0) : ∃ i, x (z i) ≠ 0 := by_contra fun o => x0 (funext fun y => by
  by_cases w : y ∈ U
  · exact dn (MonoidHom.mk' (fun y : U => Multiplicative.ofAdd (x y)) fun a b => h.2.2 _ a.2 _ b.2).ker (isClosed_eq (X := ℂ_[p]) (h.1.comp continuous_subtype_val) continuous_const) (fun i => not_not.1 (not_exists.1 o i)) ⟨y, w⟩
  · exact h.2.1 y w)
omit [IsTopologicalGroup Q] in
theorem exists_degree_bound_cf_cocycle [Finite I] {N} (b : ∀ y, (A y).natDegree ≤ N) {c} (m : c ∈ PlaneCocycles (PlaneCharacter x A t)) (e1 : PlaneCharacter x A t 1 = 1) (n) : ∃ D, ∀ y, ∀ j < n, ∀ l ≥ D, ∀ i, cf i l j (c y) = 0 := by
  obtain ⟨c1, c2⟩ := mem_planeCocycles_iff.1 m
  choose d hd using fun i => exists_bound_cf_eq_zero (c (z i)) n
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  have c0 : c 1 = 0 := by simpa [e1] using c2 1 1
  have M (y u) (h : ∀ j < n, ∀ l ≥ D + j * N, ∀ i, cf i l j (c u) = 0) : ∀ j < n, ∀ l ≥ D + j * N, ∀ i, cf i l j (PlaneCharacter x A t y * c u) = 0 := fun j a l e i => by
    refine polynomialPowerSeries_coeff_mul.trans (Finset.sum_eq_zero fun q s => Finset.sum_eq_zero fun r v => Finset.sum_eq_zero fun _ _ => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at s v
    by_cases w : r.1 ≤ q.1 * N
    · rw [h _ (by omega) _ (by rw [← s, add_mul] at e; omega), mul_zero]
    · rw [cf_planeCharacter, Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_pow_le_of_le _ (b y)).trans_lt (not_le.1 w))]; simp
  refine ⟨D + n * N, fun y j a l e => dn ⟨⟨⟨{y | ∀ j < n, ∀ l ≥ D + j * N, ∀ i, cf i l j (c y) = 0}, fun u v j a l e i => by rw [c2, polynomialPowerSeries_coeff_add, u j a l e, M _ _ v j a l e, add_zero]⟩, by simp [c0]⟩, fun {u} v j a l e i => ?_⟩ ?_
    (fun i j a l e _ => hd i l (le_trans (hD ⟨i, rfl⟩) (by omega)) _ j a) y j a l (le_trans (by gcongr) e)⟩
  · rw [eq_neg_of_add_eq_zero_left ((c2 u⁻¹ u).symm.trans (by rw [inv_mul_cancel, c0])), polynomialPowerSeries_coeff_neg, M _ _ v j a l e, neg_zero]
  · simp only [Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
end
theorem exists_or_of_or_add_of_injective {k J : Type} [Field k] [Fintype J] {r} (f : (Fin r → PolynomialPowerSeries k⟦X⟧) →ₗ[PolynomialPowerSeries k⟦X⟧] J → PolynomialPowerSeries k⟦X⟧) (i : Function.Injective f) : ∃ c, ∀ n x, (∀ e, HasOrderAtLeast (n + c) (f x e)) → ∀ a, HasOrderAtLeast n (x a) := by
  have (a : Fin r) : ∃ c, ∀ n x, (∀ e, HasOrderAtLeast (n + c) (f x e)) → HasOrderAtLeast n (x a) := by
    obtain ⟨y, y1, y2⟩ := dp (S := (LinearMap.ker (LinearMap.proj a)).map f) (x := f (Pi.single a 1)) fun g g0 ⟨w, w1, w2⟩ => g0 (by
      rw [i (w2.trans (map_smul f ..).symm)] at w1; simpa using w1)
    refine (exists_or_of_or_mul y2).imp fun c o n x h => o n _ ?_
    have := y1 _ ⟨x - x a • Pi.single a 1, by simp, rfl⟩
    rw [map_sub, map_smul, dotProduct_sub, dotProduct_smul, sub_eq_zero, smul_eq_mul, mul_comm] at this
    exact this ▸ sum_mem (S := oI k _) fun e _ => hasOrderAtLeast_mul_left (h e) _
  choose c h using this
  exact ⟨Finset.univ.sup c, fun n x o a => h a n x fun e i m j l => o e i m j (l.trans_le (by have := Finset.le_sup (f := c) (Finset.mem_univ a); omega))⟩
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {U : Subgroup Q}
theorem xt_aw_comp_mem {S : ℕ → Submodule ℂ_[p] (Q → ℂ_[p])} {c : U → _} {i m j} (o : ∀ j', j = j' + 1 → xt (i + 1) m j' c ∈ S j) : xt i m j (aw ∘ c) ∈ S j := by
  cases j with
  | zero => rw [(xt_D0_and_xt_aw (α := 0) (β := 0) i m 0).2.2]; exact zero_mem _
  | succ j => rw [(xt_D0_and_xt_aw (α := 0) (β := 0) i m j).2.1]; exact Submodule.smul_mem _ _ (o j rfl)
variable [TopologicalSpace Q] {L : ℕ → (Q → ℂ_[p]) → Q → ℂ_[p]} (lo : ∀ j, Lo U (L j)) (z0 : IsPolynomialAlongLayer (0 : Q → ℂ_[p]))
include lo z0
theorem exists_filtration_killed_by_words : ∃ S : ℕ → Submodule ℂ_[p] (Q → ℂ_[p]), S 0 = ⊥ ∧ (∀ {s φ}, φ ∈ S (s + 1) ↔ IsPolynomialAlongLayer φ ∧ ∀ j, L j φ ∈ S s) ∧ Monotone S ∧ ∀ s φ, IsPolynomialAlongLayer φ → (∀ w : List ℕ, w.length = s → w.foldr L φ = 0) → φ ∈ S s := by
  let S : ℕ → Submodule ℂ_[p] (Q → ℂ_[p]) := Nat.rec ⊥ fun _ s => ⨅ j, (((lo j).g z0) ⊓ s.comap (.snd ..)).map (.fst ..)
  have s1 {s φ} : φ ∈ S (s + 1) ↔ IsPolynomialAlongLayer φ ∧ ∀ j, L j φ ∈ S s := (Submodule.mem_iInf _).trans ⟨fun o => ⟨by obtain ⟨_, ⟨w, -⟩, rfl⟩ := o 0; exact w.1, fun j => by obtain ⟨_, ⟨w, v⟩, rfl⟩ := o j; exact w.2 ▸ v⟩,
    fun o j => ⟨(φ, _), ⟨⟨o.1, rfl⟩, o.2 j⟩, rfl⟩⟩
  have s0 : S 0 = ⊥ := rfl
  clear_value S
  have s2 : Monotone S := monotone_nat_of_le_succ fun s => by
    induction s with
    | zero => exact s0.le.trans bot_le
    | succ s I => exact fun φ o => s1.2 ⟨(s1.1 o).1, fun j => I ((s1.1 o).2 j)⟩
  have s3 (s) : ∀ φ, IsPolynomialAlongLayer φ → (∀ w : List ℕ, w.length = s → w.foldr (L) φ = 0) → φ ∈ S s := by
    induction s with
    | zero => exact fun φ _ o => s0.ge (o [] rfl)
    | succ s I => exact fun φ q o => s1.2 ⟨q, fun j => I _ ((lo j) _ q).1 fun w v => by simpa using o (w ++ [j]) (by simp [v])⟩
  exact ⟨S, s0, s1, s2, s3⟩
theorem exists_length_or_foldr_de {r n : ℕ} {α β μ B} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {l : (Fin r → PolynomialPowerSeries ℂ_[p]⟦X⟧) → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (lb : ∀ x, l x = ∑ i, x i • b i) (pq : ∀ e i m j, IsPolynomialAlongLayer (xt i m j (b e))) (nw : ∀ φ, IsPolynomialAlongLayer φ → ∃ N, ∀ l : List ℕ, l.length = N → l.foldr L φ = 0)
    (D : ∀ j x, IsCoefficientwiseImage (L j) (l x) ((if j = 0 then aw ∘ l x else 0) - (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ j • l (de α β μ B j x))) (V : Fin r → ℕ) (hV : ∀ e y, ∀ j < n, ∀ l ≥ V e, ∀ i, cf i l j (b e y) = 0) :
    ∃ N, ∀ w : List ℕ, w.length = N → ∀ v y, HasOrderAtLeast n (l (w.foldr (de α β μ B) v) y) := by
  obtain ⟨S, s0, s1, s2, s3⟩ := exists_filtration_killed_by_words lo z0
  have sg (j) (c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧) : (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ j • c = c ∨ (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ j • c = -c := (neg_one_pow_eq_or _ j).imp (fun o => by rw [o, one_smul]) fun o => by rw [o, neg_one_smul]
  choose M hM using fun s : Fin r × ℕ × ℕ × ℕ => (nw _ (pq s.1 s.2.1 s.2.2.1 s.2.2.2)).imp fun s => s3 s _ (pq ..)
  obtain ⟨M, hM⟩ : ∃ M, ∀ e i m j, i + j < n → xt i m j (b e) ∈ S M := ⟨(Finset.univ ×ˢ Finset.range n ×ˢ Finset.range (Finset.univ.sup V) ×ˢ Finset.range n).sup M, fun e i m j o => by
    have := Finset.le_sup (f := V) (Finset.mem_univ e)
    by_cases w : m < V e
    · exact s2 (Finset.le_sup (by simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]; omega)) (hM (e, i, m, j))
    · rw [extendByZero_eq_extend, show cf i m j ∘ b e = 0 from funext fun y => hV e y j (by omega) m (not_lt.1 w) i, Function.extend_zero]; exact zero_mem _⟩
  have W (w : List ℕ) (v) : ∀ i m j, i + j < n → xt i m j (l (w.foldr (de α β μ B) v)) ∈ S (M + j - w.length) := by
    induction w with
    | nil =>
      intro i m j o
      rw [List.foldr_nil, lb, map_sum]
      refine sum_mem fun e _ => xt_mul_eq_sum_antidiagonal (c := b e) _ i m j ▸ sum_mem fun _ s => sum_mem fun _ _ => sum_mem fun _ q => Submodule.smul_mem _ _ (s2 (by simp) (hM _ _ _ _ ?_))
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at s q; omega
    | cons s w I =>
      intro i m j o
      have := sub_mem (show xt i m j (if s = 0 then aw ∘ l (w.foldr (de α β μ B) v) else 0) ∈ S (M + j - (w.length + 1)) by
        split_ifs
        exacts [xt_aw_comp_mem (S := fun j => S (M + j - (w.length + 1))) fun j' q => s2 (by omega) (I _ _ _ (by omega)), by rw [map_zero]; exact zero_mem _]) ((D s _ i m j).2 ▸ (s1.1 (s2 (by omega) (I i m j o))).2 s)
      rw [map_sub, sub_sub_cancel] at this
      rcases sg s _ with q | q <;> rw [q] at this
      exacts [this, by rwa [map_neg, neg_mem_iff] at this]
  exact ⟨M + n, fun w q v s i m j o => (extendByZero_apply_coe₂ ..).symm.trans (congrFun (s0.le (s2 (show _ ≤ 0 by omega) (W w v i m j o))) s)⟩
end
theorem wordKilledCocycles_isSaturatedStable (hl : LogarithmsOnPolynomialFunctions) (ev : CocyclesFromFoxValues) : P.ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U x a => ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ r (b : Fin r → _) μ B n S, Ba θ d α β (PlaneCharacter x a t) b μ B → S = (WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b) →
    IsSaturatedStable α β μ S ∧ ∀ v ∈ S, de α β μ B 0 v ∈ S := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn K k1 ⟨G', _, ri, nm⟩ k3
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  have pw := log_pow_eq_smul hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  rintro t ht r b μ B n _ ba rfl
  obtain ⟨-, -, e4, -⟩ := ev p Q g a _ G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  have ku := fun k o => (preserves_and_fixes_forms_of_trivial_on_homology (k1 (x := k) o)).1
  obtain ⟨T, D⟩ := ax_ad_eq_de H op su (fun c o => (e4 c o).2) ba _ rfl
  have zq (x) := ((Fintype.range_linearCombination _ b).trans ba.2.1).le ⟨x, rfl⟩
  generalize Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b = l at *
  have mm {n v} : v ∈ (WordKilledCocycles K (PlaneCharacter x A t) n).comap l ↔ ∀ i m j, xt i m j (l v) ∈ Fn p K n := (mem_Fk_iff ku).trans (and_iff_right (zq v))
  have st {n φ} {f : _ →₀ ℂ_[p]} (s : ∀ k ∈ f.support, k ∈ κ.range) (q : IsPolynomialAlongLayer φ) (o : φ ∈ Fn p K n) : lw f φ ∈ Fn p K n := sum_mem fun k v => Submodule.smul_mem _ _ (by
    obtain ⟨N, n0, -, w⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero ri (s k v)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n0.ne' : (N : ℂ_[p]) ≠ 0), ← pw k (s k v) φ N q]
    exact log_mem_of_isClosed H w.2 q (isClosed_differenceFiltration n) fun j => sub_mem (normality_property (pow_mem (nm w.1) j) o) o)
  refine ⟨fun v => ⟨fun f f0 o => mm.2 ((words_kill_iff_extendByZero_mem ku n).1 fun w w1 w2 => ?_), fun o => mm.2 fun i m j => ?_⟩, fun v o => mm.2 fun i m j => ?_⟩
  · have := (words_kill_iff_extendByZero_mem ku n).2 (mm.1 o) w w1 w2
    rwa [map_smul, List.foldr_hom (f • ·) (g₁ := fun k b => b ∘ k - b) fun k b => (smul_sub f (b ∘ k) b).symm, smul_eq_zero_iff_right f0] at this
  · have := sub_mem ((xt_D0_and_xt_aw (α := α) (β := β) (c := l v) i m j).1.symm ▸ add_mem (Submodule.smul_mem _ _ (mm.1 o ..)) (Submodule.smul_mem _ _ (mm.1 o ..))) ((T v i m j).2 ▸ st (fun k s => su k (Finset.mem_union_left _ s)) (T v i m j).1 (mm.1 o i m j))
    rwa [map_sub, sub_sub_cancel] at this
  · have := sub_mem (xt_aw_comp_mem (S := fun _ => Fn p K n) (i := i) (m := m) (j := j) fun _ _ => mm.1 o ..) ((D 0 v i m j).2 ▸ show ad θ d α β 0 _ ∈ _ from st (fun k s => su k (Finset.mem_union_right _ s)) (T v i m j).1 (mm.1 o i m j))
    simpa using this
theorem flagInBasis_of_nodalCurveReduction (hl : LogarithmsOnPolynomialFunctions) (ev : CocyclesFromFoxValues) : FlagInBasis := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn K k1 k2 k3
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  refine ⟨2 * h, fun t ht m => ?_⟩
  obtain ⟨⟨e, e1, e2, -⟩, -, e4, e5⟩ := ev p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  have dn := mem_closed_subgroup_of_generators_mem₄ (ub_of_uv pp u)
  have ku := fun k o => (preserves_and_fixes_forms_of_trivial_on_homology (k1 (x := k) o)).1
  have kg : K ≤ κ.range := k1.trans inf_le_left
  have pq : ∀ c ∈ PlaneCocycles (PlaneCharacter x A t), ∀ i n j, IsPolynomialAlongLayer (xt i n j c) := fun c o => (e4 c o).2
  have lo := fun j => lo_lw_and_lo_ad (α := α) (β := β) H op su j
  refine ⟨fun w n _ q => ⟨by rw [q]; exact fun _ _ _ _ => by simp, fun c o c' s => ?_⟩, fun r b μ B y ba lw' nw => ?_⟩
  · rw [q, Pi.zero_apply, map_zero, zero_smul, sub_zero]
    rw [mem_Fk_iff ku] at o ⊢
    have s := (lo m).2.ax (pq c o.1) s
    refine ⟨mem_Zq_of_lw_approximation H kg (fun k v y => ⟨⟨_, (ku k v y).2 y.2⟩, rfl, by rw [← e1, ← e1, character_eq_of_mem_Nn pp u (k1 v) rfl]⟩) (fun k v => ?_) (lo m).2 o.1 s w, fun i l j => ?_⟩
    · choose R _ _ R3 using e5 k v
      exact ⟨_, fun i n j y => (R3 y c o.1 i n j).symm⟩
    obtain ⟨f, f1, f2⟩ := w {xt i l j c} (by simpa using (s i l j).1)
    rw [(s i l j).2, f2 _ (by simp)]
    exact sum_mem fun k v => Submodule.smul_mem _ _ (log_mem_of_isClosed H (kg (f1 k v)) (s i l j).1 (isClosed_differenceFiltration n) fun N => mem_differenceFiltration_succ.1 (o.2 i l j) _ (pow_mem (f1 k v) N))
  have sd := fun n => wordKilledCocycles_isSaturatedStable hl ev p Q g a _ G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn K k1 k2 k3 t ht r b μ B n _ ba rfl
  obtain ⟨-, D⟩ := ax_ad_eq_de H op su pq ba _ rfl
  have ij := ba.1.fintypeLinearCombination_injective
  have zq (x) := ((Fintype.range_linearCombination _ b).trans ba.2.1).le ⟨x, rfl⟩
  have lb := Fintype.linearCombination_apply (PolynomialPowerSeries ℂ_[p]⟦X⟧) b
  generalize Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b = l at *
  have mm {n v} : v ∈ (WordKilledCocycles K (PlaneCharacter x A t) n).comap l ↔ ∀ i m j, xt i m j (l v) ∈ Fn p K n := (mem_Fk_iff ku).trans (and_iff_right (zq v))
  refine ⟨bot_unique fun v o => ij ((map_zero l).symm ▸ funext fun w => polynomialPowerSeries_coeff_ext fun i m j => (extendByZero_apply_coe₂ ..).symm.trans ((congrFun (mm.1 o i m j) w).trans polynomialPowerSeries_coeff_zero.symm)), top_unique fun v _ => ?_,
    fun _ _ o v w => mm.2 fun i m j => monotone_differenceFiltration o (mm.1 w i m j), fun q => (nw q).imp_right fun nw n => ?_, fun n => ⟨(sd n).1, (sd n).2, ?_, fun v o => ?_⟩⟩
  · obtain ⟨i, o⟩ := exists_form_generator_ne_zero dn pn.1 pn.2.1
    have kn := long_words_kill_cocycles p2 pp u k1 (fun k w => (kg w).elim fun s q => q ▸ (sm s).1) k3 (continuous_iff_continuous_cf.2 e2) (i := i)
    rw [show e ∘ χ = _ from funext e1] at kn
    refine kn (fun w => o ?_) (zq v)
    have := congrArg (cf 1 0 0) (e1 (z i))
    rw [u.2.2.2, map_add, w, map_one, cf_planeCharacter] at this
    simpa [cf, coeff_one, ((Group.isUnit _).map t).ne_zero] using this.symm
  · obtain ⟨c, hc⟩ := exists_or_of_or_add_of_injective (LinearMap.funLeft _ _ z ∘ₗ l) ((injective_iff_map_eq_zero _).2 fun v o => ij ((map_zero l).symm ▸ (e4 _ (zq v)).1 o))
    obtain ⟨N, dN⟩ := pn.2.2.2.2.1
    have bq (i) : b i ∈ PlaneCocycles (PlaneCharacter x A t) := ba.2.1.le (Submodule.subset_span ⟨i, rfl⟩)
    choose V hV using fun i => exists_degree_bound_cf_cocycle dn dN (bq i) (by rw [← e1, map_one, map_one]) (n + c)
    exact (exists_length_or_foldr_de (fun j => (lo j).2) (adP H).zero_mem lb (fun e => pq _ (bq e)) nw D V hV).imp fun N o w q v => hc n _ fun s => o w q v (z s)
  · rw [Pi.smul_apply, map_zsmul]; exact zsmul_mem (show _ ∈ oI _ 1 from (lw' n _ rfl).1) _
  · have := Submodule.smul_mem _ ((-1) ^ m) ((lw' n _ rfl).2 _ o _ (D (m + 1) v).ac)
    rw [Submodule.mem_comap, map_sub, map_smul, Pi.smul_apply, map_zsmul]
    convert this using 1
    generalize l (de α β μ B (m + 1) v) = s
    rw [if_neg m.succ_ne_zero, pow_succ, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rcases neg_one_pow_eq_or (PolynomialPowerSeries ℂ_[p]⟦X⟧) m with q | q <;> rw [q] <;> ext1 <;> simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] <;> ring
end ProPGrothendieck.SO.P
