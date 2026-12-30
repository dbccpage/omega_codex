import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
section
variable {k : Type} [Field k] {α β : k} {r : ℕ} {μ : Fin r → k} {S : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧)} (h : IsSaturatedStable α β μ S) {x : Fin r → PolynomialPowerSeries k⟦X⟧}
variable (S) in
abbrev sT (N : ℕ) : Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧) := S ⊔ .pi .univ fun _ => oI k N
theorem sT_or {N} (o : ∀ a, HasOrderAtLeast N (x a)) : x ∈ sT S N := Submodule.mem_sup_right fun a _ => o a
variable (α β μ) in
def wS (N : ℕ) : Finset k := (Finset.range N ×ˢ Finset.range N ×ˢ Finset.univ).image fun z => z.1 * α + z.2.1 * β + μ z.2.2
theorem weight_mem_wS {N i j : ℕ} (l : i + j < N) (a) : i * α + j * β + μ a ∈ wS α β μ N := Finset.mem_image.2 ⟨(i, j, a), by simp; omega, rfl⟩
theorem or_sum_weightComponents_sub_self (N) (x) (a) : HasOrderAtLeast N ((∑ c ∈ wS α β μ N, wt α β μ c x - x) a) := fun i n j l => by simp [weight_mem_wS l]
include h
theorem mem_of_forall_mem_truncation (o : ∀ N, x ∈ sT S N) : x ∈ S := by_contra fun n => by
  obtain ⟨y, a, b⟩ := dp fun f f0 m => n ((h x).1 f f0 m)
  refine b (or_zero fun N => ?_)
  obtain ⟨s, u, z, v, rfl⟩ := Submodule.mem_sup.1 (o N)
  rw [dotProduct_add, a s u, zero_add]
  exact (oI k N).sum_mem fun c _ => (oI k N).mul_mem_left _ (v c trivial)
theorem weightPart_mem (m : x ∈ S) (c : k) : wt α β μ c x ∈ S := mem_of_forall_mem_truncation h fun N => by
  by_cases o : c ∈ wS α β μ N
  swap
  · exact sT_or fun a i n j l => (cf_wt_eq_ite c x a).trans (if_neg (ne_of_mem_of_not_mem (weight_mem_wS l a) o))
  let Θ : Module.End k (Fin r → PolynomialPowerSeries k⟦X⟧) := LinearMap.pi fun a => (DL α β + μ a • 1) ∘ₗ LinearMap.proj a
  have e : ∀ x a, Θ x a = D0 α β (x a) + μ a • x a := fun _ _ => rfl
  let T := (sT S N).restrictScalars k
  have st : T ≤ T.comap Θ := fun x m => by
    obtain ⟨s, u, z, v, rfl⟩ := Submodule.mem_sup.1 m
    rw [Submodule.mem_comap, map_add]
    exact (sT S N).add_mem (Submodule.mem_sup_left ((h s).2 u)) (sT_or fun a i n j l => by simp [e, v a trivial i _ j l])
  have ge : ∀ (c : k) (d : ℕ) y, (∀ a i n j, cf i n j (y a) ≠ 0 → i * α + j * β + μ a = c ∧ (j < N → n < d)) → ((T.mapQ T Θ st - c • 1) ^ d) (T.mkQ y) = 0 := fun c d => d.rec
    (fun y o => (Submodule.Quotient.mk_eq_zero T).2 (sT_or fun a i n j l => by_contra fun e => ((o a i n j e).2 (by omega)).not_ge n.zero_le)) fun d ih y o => by
      rw [pow_succ, Module.End.mul_apply]
      refine ih (Θ y - c • y) fun a i n j w => (o a i (n + 1) j fun z => w ?_).imp_right fun u l => Nat.lt_of_succ_lt_succ (u l)
      obtain u | u := eq_or_ne (cf i n j (y a)) 0
      · simp [e, u, z]
      · simp [e, z, ← (o a i n j u).1, add_mul]
  choose d hd using fun a => exists_bound_cf_eq_zero (x a) N
  refine (Submodule.Quotient.mk_eq_zero T).1 ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 (Module.End.independent_genEigenspace (T.mapQ T Θ st) (Finset.univ.sup d : ℕ)) _ (fun c => T.mkQ (wt α β μ c x))
    (fun c _ => Module.End.mem_genEigenspace_nat.2 (ge c _ _ fun a i n j w => ?_)) ((map_sum _ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero T).2 (Set.mem_of_eq_of_mem (sub_add_cancel _ x).symm (add_mem (sT_or (or_sum_weightComponents_sub_self N x)) (Submodule.mem_sup_left m))))) c o)
  rw [cf_wt_eq_ite, ite_ne_right_iff] at w
  exact ⟨w.1, fun l => (not_le.1 fun o => w.2 (hd a n o i j l)).trans_le (Finset.le_sup (Finset.mem_univ a))⟩
theorem dl_comp_mem_of_mem (m : x ∈ S) : dl ∘ x ∈ S := mem_of_forall_mem_truncation h fun N => Set.mem_of_eq_of_mem (sub_sub_cancel _ _).symm (sub_mem (Submodule.mem_sup_left (sum_mem fun c _ => Set.mem_of_eq_of_mem
  (funext fun a => polynomialPowerSeries_coeff_ext fun i n j => by by_cases o : i * α + j * β + μ a = c <;> simp [o]; rw [← o]; ring) (sub_mem ((h _).2 (weightPart_mem h m c)) (S.smul_of_tower_mem c (weightPart_mem h m c))))) (sT_or (or_sum_weightComponents_sub_self (α := α) (β := β) (μ := μ) N _)))
theorem lc_comp_mem [CharZero k] (m : x ∈ S) (n : ℕ) : lc n ∘ x ∈ S := mem_of_forall_mem_truncation h fun N => by
  have : ∀ d, ∀ x ∈ S, (∀ a, ∀ n ≥ d, ∀ i, ∀ j < N, cf i n j (x a) = 0) → ∀ n, lc n ∘ x ∈ sT S N := fun d => d.rec (fun x _ o n => sT_or fun a i _ j l => by simp [o a n n.zero_le i j (by omega)]) fun d ih x m o => by
    have u : ∀ n, lc (n + 1) ∘ x ∈ sT S N := fun n => Set.mem_of_eq_of_mem (funext fun a => polynomialPowerSeries_coeff_ext fun i _ j => by simp [n.cast_add_one_ne_zero])
      ((sT S N).smul_of_tower_mem (n + 1 : k)⁻¹ (ih _ (dl_comp_mem_of_mem h m) (fun a n l i j w => by simp [o a (n + 1) (by omega) i j w]) n))
    rintro (_ | n)
    · refine Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm (add_mem (sT_or fun a i n j l => ?_) (sub_mem (Submodule.mem_sup_left m) (sum_mem fun n (_ : n ∈ Finset.range d) => (sT S N).smul_mem (C (Polynomial.X ^ (n + 1))) (u n))))
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_sum, cf_C_X_pow_mul_lc, cf_lc_eq_ite]
      obtain _ | n := n
      · simp
      · simpa [sub_eq_zero] using fun w => (o a (n + 1) (by omega) i j (by omega)).symm
    exact u n
  choose d hd using fun a => exists_bound_cf_eq_zero (x a) N
  exact this (Finset.univ.sup d) x m (fun a n l => hd a n ((Finset.le_sup (Finset.mem_univ a)).trans l)) n
theorem exists_echelon_form [CharZero k] (a : Fin r) (o : ∃ x ∈ S, (∀ b < a, constantCoeff (x b) = 0) ∧ constantCoeff (x a) ≠ 0) : ∃ (i : ℕ) (g : _), g ∈ S ∧ (∀ b < a, constantCoeff (g b) = 0) ∧ (α ≠ 0 → constantCoeff (g a) = .C (X ^ i)) ∧
    (∀ b i' n j, cf i' n j (g b) ≠ 0 → n = 0 ∧ i' * α + j * β + μ b = i * α + μ a) ∧ ∀ x ∈ S, (∀ b < a, constantCoeff (x b) = 0) → .C (X ^ i) ∣ constantCoeff (x a) := by
  have c0 : ∀ (f : PolynomialPowerSeries k⟦X⟧) i n, coeff i ((constantCoeff f).coeff n) = cf i n 0 f := fun f i n => by simp [cf]
  have ex : ∃ i, ∃ x ∈ S, (∀ b < a, constantCoeff (x b) = 0) ∧ ∃ n, cf i n 0 (x a) ≠ 0 := by
    by_contra! w
    obtain ⟨x, m, u, v⟩ := o
    exact v (Polynomial.ext fun n => PowerSeries.ext fun i => (c0 _ i n).trans (w i x m u n))
  obtain ⟨x, m, u, n, v⟩ := Nat.find_spec ex
  refine ⟨_, _, S.smul_of_tower_mem (cf (Nat.find ex) n 0 (x a))⁻¹ (weightPart_mem h (lc_comp_mem h m n) (Nat.find ex * α + μ a)), fun b l => Polynomial.ext fun n' => PowerSeries.ext fun i => ?_,
    fun a0 => Polynomial.ext fun n' => PowerSeries.ext fun i => ?_, fun b i n' j w => ?_, fun y m u => (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun n => X_pow_dvd_iff.2 fun i l => (c0 _ i n).trans (by_contra fun w => Nat.find_min ex l ⟨y, m, u, n, w⟩)⟩
  · simp [c0, ← c0 (x b), u b l]
  · rw [c0, Polynomial.coeff_C, apply_ite (coeff i), coeff_X_pow]
    by_cases e : i = Nat.find ex <;> simp [e, a0, v]
  · simp at w
    tauto
end
theorem saturatedStableFree_holds : SaturatedStableFree := by
  intro k _ _ _ α β r a0 μ S h
  choose! i g g1 g2 g3 g4 g5 using exists_echelon_form h
  generalize hP : (fun a => ∃ x ∈ S, (∀ b < a, constantCoeff (x b) = 0) ∧ constantCoeff (x a) ≠ 0) = P
  simp only [show ∀ a, _ = P a from congrFun hP] at g1 g2 g3 g4 g5
  let e := Fintype.equivFin {a // P a}
  let p : Matrix (Fin r) _ _ := of fun b t => g (e.symm t) b
  have pm : ∀ y, p *ᵥ y = ∑ t, y t • g (e.symm t) := fun y => funext fun b => by simp [p, mulVec, dotProduct, mul_comm]
  have pS : ∀ y, p *ᵥ y ∈ S := fun y => pm y ▸ sum_mem fun t _ => S.smul_mem _ (g1 _ (e.symm t).2)
  have dv : ∀ {n} (x : Fin n → PolynomialPowerSeries k⟦X⟧), (∀ b, constantCoeff (x b) = 0) → ∃ z, x = (X : PolynomialPowerSeries k⟦X⟧) • z := fun x o => by
    choose z hz using fun b => X_dvd_iff.2 (o b)
    exact ⟨z, funext hz⟩
  have gen : ∀ d, ∀ x ∈ S, (∀ b, b.1 + d < r → constantCoeff (x b) = 0) → ∃ y : _ → Polynomial k⟦X⟧, ∀ b, constantCoeff ((x - p *ᵥ (C ∘ y)) b) = 0 := fun d => d.rec (fun x _ o => ⟨0, fun b => by simpa [pm] using o b b.2⟩) fun d ih x m o => by
    by_cases w : ∀ b, b.1 + d < r → constantCoeff (x b) = 0
    · exact ih x m w
    obtain ⟨a, l, n⟩ := by simpa using w
    have l' := mt (o a) n
    have u : ∀ b < a, constantCoeff (x b) = 0 := fun b v => o b (by omega)
    have pa : P a := hP ▸ ⟨x, m, u, n⟩
    obtain ⟨c, hc⟩ := g5 a pa x m u
    obtain ⟨y, hy⟩ := ih _ (sub_mem m (S.smul_mem (C c) (g1 a pa))) fun b v => (lt_or_eq_of_le (show b ≤ a by omega)).elim (fun v => by simp [u b v, g2 a pa b v]) fun v => by simp [v, hc, g3 a pa a0, mul_comm]
    exact ⟨y + Pi.single (e ⟨a, pa⟩) c, fun b => by simpa [pm, add_mul, Finset.sum_add_distrib, Pi.single_apply, sub_sub, add_comm] using hy b⟩
  refine ⟨_, fun t => i (e.symm t) * α + μ (e.symm t), p, fun b t => g4 _ (e.symm t).2 b, (injective_iff_map_eq_zero p.mulVecLin).2 fun y o => funext fun t => PowerSeries.ext fun j => ?_, le_antisymm (fun x m => ?_) (by rintro _ ⟨y, rfl⟩; exact pS y)⟩
  · have : ∀ y, p *ᵥ y = 0 → ∀ t, constantCoeff (y t) = 0 := fun y o => by_contra fun n => by
      obtain ⟨t, u, v⟩ := Set.exists_min_image {t | constantCoeff (y t) ≠ 0} (fun t => (e.symm t).1) (Set.toFinite _) (not_forall.1 n)
      have := congrArg (constantCoeff <| · (e.symm t)) ((pm y).symm.trans o)
      simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul] at this
      rw [Finset.sum_eq_single t (fun s _ w => mul_eq_zero.2 ((em _).imp_right fun z => g2 _ (e.symm s).2 _ ((v s z).lt_of_ne fun z => w (e.symm.injective (Subtype.ext z.symm))))) (by simp), g3 _ (e.symm t).2 a0] at this
      exact u (by simpa [X_ne_zero] using this)
    induction j generalizing y with
    | zero => simpa using this y o t
    | succ j ih =>
      obtain ⟨z, rfl⟩ := dv y (this y o)
      simpa [coeff_succ_X_mul] using ih z (by simpa [mulVec_smul, X_ne_zero] using o)
  choose Y Z hZ using fun x : S => show ∃ (y : _ → Polynomial k⟦X⟧) (z : S), x.1 - p *ᵥ (C ∘ y) = (X : PolynomialPowerSeries k⟦X⟧) • z.1 from (gen r x x.2 fun b l => by omega).imp fun y o => (dv _ o).elim fun z w => ⟨⟨z, (h z).1 X X_ne_zero (w ▸ sub_mem x.2 (pS _))⟩, w⟩
  let G : S → _ → PolynomialPowerSeries k⟦X⟧ := fun x t => mk fun j => Y (Z^[j] x) t
  have : ∀ x : S, x.1 - p *ᵥ G x = (X : PolynomialPowerSeries k⟦X⟧) • ((Z x).1 - p *ᵥ G (Z x)) := fun x => by
    rw [show G x = C ∘ Y x + (X : PolynomialPowerSeries k⟦X⟧) • G (Z x) from funext fun t => PowerSeries.ext fun j => by cases j <;> simp [G, coeff_succ_X_mul], mulVec_add, ← sub_sub, hZ, mulVec_smul, smul_sub]
  have : ∀ j (x : S) b, coeff j ((x.1 - p *ᵥ G x) b) = 0 := fun j => j.rec (fun x b => by rw [this]; simp) fun j ih x b => by rw [this]; exact (coeff_succ_X_mul _ _).trans (ih _ b)
  exact ⟨G ⟨x, m⟩, (sub_eq_zero.1 (funext fun b => PowerSeries.ext fun j => this j ⟨x, m⟩ b)).symm⟩
end ProPGrothendieck.SO.P
