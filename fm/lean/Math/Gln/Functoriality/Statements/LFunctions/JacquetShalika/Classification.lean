import Gln.Functoriality.Statements.LFunctions.JacquetShalika.PoleOrders
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaClassificationStep
open TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

theorem cq1 (v : Pl F) (x : ℝ) (s : ℂ) : cq v x * (q v : ℂ) ^ (-s) = (q v : ℂ) ^ (-(s + (x : ℂ))) := by
  have := cq_mul_cq_mul_cpow_neg v x 0 s
  simpa [cq] using this

theorem euler1 {n : ℕ} (v : Pl F) (p : Fin n → Fam F) (x : Fin n → ℝ) (B : Multiset ℂ) (s : ℂ) :
    (inverseEulerFactor (pairs (· / ·) (∑ i, (p i v).map (· * cq v (x i))) B) ((q v : ℂ) ^ (-s)))⁻¹ =
      ∏ i, (inverseEulerFactor (pairs (· / ·) (p i v) B) ((q v : ℂ) ^ (-(s + (x i : ℂ)))))⁻¹ := by
  rw [pairs_finset_sum_left, detF_finset_sum, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro i _
  have hB : B = B.map (· * 1) := by simp
  rw [hB, pairs_div_map, div_one, ← hB, eulerPolynomial_map_mul, cq1]

theorem factor_ne (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (hnz : ∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0)
    (e : ℕ) (he : e ≤ 1) (t c w : ℝ) (hw : 1 ≤ w + c)
    (h : meromorphicOrderAt (fun s : ℂ => φ (s + c) / (s + c - 1 - t * I) ^ e) (w : ℂ) ≠ 0) :
    e = 1 ∧ t = 0 ∧ w + c = 1 := by
  have hφw : φ ((w : ℂ) + c) ≠ 0 := by
    apply hnz
    have : ((w : ℂ) + c).re = w + c := by simp
    rw [this]; exact hw
  by_cases hD : ((w : ℂ) + c - 1 - t * I) ^ e = 0
  · have he1 : e = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with h | h
      · subst h; simp at hD
      · exact h
    subst he1
    rw [pow_one] at hD
    have hre := congrArg Complex.re hD
    have him := congrArg Complex.im hD
    simp at hre him
    exact ⟨rfl, him, by linarith⟩
  · have han : AnalyticAt ℂ (fun s : ℂ => φ (s + c) / (s + c - 1 - t * I) ^ e) (w : ℂ) :=
      (analyticAt_shift φ hφ c _).div (by fun_prop) hD
    exact absurd (order_zero_of han (div_ne_zero hφw hD)) h

end TransferCuspidality.JacquetShalikaClassificationStep
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaClassificationStep
open TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

def val {n : ℕ} (p : Fin n → Fam F) (x : Fin n → ℝ) (v : Pl F) : Multiset ℂ := ∑ i, (p i v).map (· * cq v (x i))

theorem prodL (hR : RankinSelbergFacts) {n : ℕ} (f : Fin n → Form F) (p : Fin n → Fam F) (x : Fin n → ℝ) (g : Form F) (d : Fam F)
    (S : Finset (Pl F)) (hS : ∀ v ∉ S, (∀ i, Sat v (f i).φ (p i v)) ∧ Sat v g.φ (d v)) :
    ∃ (φ : Fin n → ℂ → ℂ) (e : Fin n → ℕ) (t : Fin n → ℝ), (∀ i, Differentiable ℂ (φ i)) ∧
      (∀ i, ∀ s : ℂ, 1 ≤ s.re → φ i s ≠ 0) ∧ (∀ i, e i ≤ 1) ∧ (∀ i, (e i = 1 ∧ t i = 0 ↔ Iso (p i) d)) ∧
      ∀ s : ℂ, 1 + ∑ i, |x i| < s.re →
        HasProd (fun v : {v // v ∉ S} => (inverseEulerFactor (pairs (· / ·) (val p x v.1) (d v.1)) ((q v.1 : ℂ) ^ (-s)))⁻¹)
          (∏ i, φ i (s + (x i : ℂ)) / (s + (x i : ℂ) - 1 - t i * I) ^ e i) := by
  have hrs : ∀ i, ∃ (φ : ℂ → ℂ) (e : ℕ) (t : ℝ), Differentiable ℂ φ ∧
      (∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0) ∧ e ≤ 1 ∧
      Euler (fun v => inverseEulerFactor (hom (p i) d v)) S 1 (fun s => φ s / (s - 1 - t * I) ^ e) ∧
      (e = 1 ∧ t = 0 ↔ Iso (p i) d) := fun i =>
    hR F (f i) g S _ _ fun v hv => ⟨(hS v hv).1 i, (hS v hv).2⟩
  choose φ e t hφ hnz he hE hI using hrs
  refine ⟨φ, e, t, hφ, hnz, he, hI, fun s hs => ?_⟩
  have hb : ∀ i, 1 < (s + (x i : ℂ)).re := fun i => by
    have : |x i| ≤ ∑ i, |x i| := Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have := neg_abs_le (x i)
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have := hasProd_prod (s := Finset.univ) (fun i _ => hE i (s + (x i : ℂ)) (hb i))
  convert this using 1
  funext v
  exact euler1 v.1 p x (d v.1) s

end TransferCuspidality.JacquetShalikaClassificationStep
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaClassificationStep
open TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

def prodF {n : ℕ} (φ : Fin n → ℂ → ℂ) (e : Fin n → ℕ) (t x : Fin n → ℝ) : ℂ → ℂ :=
  fun s => ∏ i, φ i (s + (x i : ℂ)) / (s + (x i : ℂ) - 1 - t i * I) ^ e i

theorem prodF_mero {n : ℕ} (φ : Fin n → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (e : Fin n → ℕ) (t x : Fin n → ℝ) :
    Meromorphic (prodF φ e t x) := fun z =>
  MeromorphicAt.fun_prod fun i _ => factor_mero (φ i) (hφ i) (e i) (t i) (x i) z

theorem prodF_order {n : ℕ} (φ : Fin n → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (e : Fin n → ℕ) (t x : Fin n → ℝ)
    (w : ℂ) : meromorphicOrderAt (prodF φ e t x) w =
      ∑ i, meromorphicOrderAt (fun s : ℂ => φ i (s + (x i : ℂ)) / (s + (x i : ℂ) - 1 - t i * I) ^ e i) w := by
  unfold prodF
  exact meromorphicOrderAt_fun_prod (f := fun i s => φ i (s + (x i : ℂ)) / (s + (x i : ℂ) - 1 - t i * I) ^ e i)
    (fun i _ => factor_mero (φ i) (hφ i) (e i) (t i) (x i) w)

theorem key (hR : RankinSelbergFacts) {n m : ℕ} (f : Fin n → Form F) (p : Fin n → Fam F) (x : Fin n → ℝ)
    (g : Fin m → Form F) (r : Fin m → Fam F) (y : Fin m → ℝ)
    (hp : ∀ i, Par (f i) (p i)) (hr : ∀ j, Par (g j) (r j)) (hsum : ∀ᶠ v in cofinite, val p x v = val r y v)
    (i0 : Fin n) (hmin : ∀ i, x i0 ≤ x i) (hmin' : ∀ j, x i0 ≤ y j) : ∃ j, y j = x i0 ∧ Iso (r j) (p i0) := by
  have hG : ∀ᶠ v in cofinite, ((∀ i, Sat v (f i).φ (p i v)) ∧ Sat v (f i0).φ (p i0 v)) ∧
      ((∀ j, Sat v (g j).φ (r j v)) ∧ Sat v (f i0).φ (p i0 v)) ∧ val p x v = val r y v :=
    ((eventually_all.2 hp).and (hp i0)).and (((eventually_all.2 hr).and (hp i0)).and hsum)
  set S := (Filter.eventually_cofinite.1 hG).toFinset with hS
  have hgood : ∀ v, v ∉ S → ((∀ i, Sat v (f i).φ (p i v)) ∧ Sat v (f i0).φ (p i0 v)) ∧
      ((∀ j, Sat v (g j).φ (r j v)) ∧ Sat v (f i0).φ (p i0 v)) ∧ val p x v = val r y v := fun v hv => by
    by_contra h
    exact hv (by simpa [hS] using h)
  obtain ⟨φ, e, t, hφ, hnz, he, hI, hE⟩ := prodL hR f p x (f i0) (p i0) S (fun v hv => (hgood v hv).1)
  obtain ⟨ψ, e', t', hψ, hnz', he', hI', hE'⟩ := prodL hR g r y (f i0) (p i0) S (fun v hv => (hgood v hv).2.1)
  have hag : ∀ s : ℂ, 1 + ∑ i, |x i| + ∑ j, |y j| < s.re → prodF φ e t x s = prodF ψ e' t' y s := by
    intro s hs
    have n1 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
    have n2 : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun j _ => abs_nonneg (y j)
    have h1 := hE s (by linarith)
    have h2 := hE' s (by linarith)
    refine h1.unique ?_
    convert h2 using 1
    all_goals first | rfl | (funext v; rw [(hgood v.1 v.2).2.2])
  set w : ℝ := 1 - x i0 with hw
  have hord := order_unique (prodF_mero φ hφ e t x) (prodF_mero ψ hψ e' t' y) _ hag (w : ℂ)
  rw [prodF_order φ hφ, prodF_order ψ hψ] at hord
  by_contra hno
  push Not at hno
  have hQ0 : ∀ j, meromorphicOrderAt (fun s : ℂ => ψ j (s + (y j : ℂ)) / (s + (y j : ℂ) - 1 - t' j * I) ^ e' j)
      (w : ℂ) = 0 := by
    intro j
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := factor_ne (ψ j) (hψ j) (hnz' j) (e' j) (he' j) (t' j) (y j) w
      (by have := hmin' j; linarith) hne
    exact hno j (by linarith) ((hI' j).1 ⟨h1, h2⟩)
  rw [Finset.sum_eq_zero fun j _ => hQ0 j] at hord
  have hle : ∀ i, meromorphicOrderAt (fun s : ℂ => φ i (s + (x i : ℂ)) / (s + (x i : ℂ) - 1 - t i * I) ^ e i)
      (w : ℂ) ≤ 0 := fun i =>
    factor_le (φ i) (hφ i) (hnz i) (e i) (he i) (t i) (x i) w (by have := hmin i; linarith)
  obtain ⟨he1, ht0⟩ := (hI i0).2 (Eventually.of_forall fun _ => rfl)
  have hpole : meromorphicOrderAt (fun s : ℂ => φ i0 (s + (x i0 : ℂ)) / (s + (x i0 : ℂ) - 1 - t i0 * I) ^ e i0)
      (w : ℂ) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [he1, ht0]
    exact factor_pole _ (hφ _) (hnz _) _ _ (by rw [hw]; ring)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hpole] at hord
  have hrest := Finset.sum_nonpos (s := Finset.univ.erase i0) fun i _ => hle i
  have hfin : (0 : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) := hord.symm.le.trans (add_le_of_nonpos_right hrest)
  exact absurd hfin (by decide)

end TransferCuspidality.JacquetShalikaClassificationStep
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality.JacquetShalikaClassificationStep
open TransferCuspidality.JacquetShalikaCriterion
variable {F : Type} [Field F] [NumberField F]

theorem pairEx (hR : RankinSelbergFacts) {n m : ℕ} (f : Fin n → Form F) (p : Fin n → Fam F) (x : Fin n → ℝ)
    (g : Fin m → Form F) (r : Fin m → Fam F) (y : Fin m → ℝ)
    (hp : ∀ i, Par (f i) (p i)) (hr : ∀ j, Par (g j) (r j)) (hsum : ∀ᶠ v in cofinite, val p x v = val r y v)
    (hpos : 0 < n + m) : ∃ i j, x i = y j ∧ Iso (p i) (r j) := by
  by_cases h : ∃ i0, (∀ i, x i0 ≤ x i) ∧ ∀ j, x i0 ≤ y j
  · obtain ⟨i0, h1, h2⟩ := h
    obtain ⟨j, hj, hI⟩ := key hR f p x g r y hp hr hsum i0 h1 h2
    exact ⟨i0, j, hj.symm, hI.mono fun v h => h.symm⟩
  · have hj : ∃ j1, (∀ j, y j1 ≤ y j) ∧ ∀ i, y j1 ≤ x i := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0
        have hm : 0 < m := by omega
        obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ y ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        exact ⟨j1, fun j => hj1 j (Finset.mem_univ _), fun i => i.elim0⟩
      · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ x ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
        push Not at h
        obtain ⟨j0, hj0⟩ := h i0 (fun i => hi0 i (Finset.mem_univ _))
        obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image Finset.univ y ⟨j0, Finset.mem_univ _⟩
        refine ⟨j1, fun j => hj1 j (Finset.mem_univ _), fun i => ?_⟩
        have := hj1 j0 (Finset.mem_univ _)
        have := hi0 i (Finset.mem_univ _)
        linarith
    obtain ⟨j1, h1, h2⟩ := hj
    obtain ⟨i, hi, hI⟩ := key hR g r y f p x hr hp (hsum.mono fun v h => h.symm) j1 h1 h2
    exact ⟨i, j1, hi, hI⟩

theorem exists_equiv_of_val_eventually_eq (hR : RankinSelbergFacts) : ∀ (n m : ℕ) (f : Fin n → Form F) (p : Fin n → Fam F) (x : Fin n → ℝ)
    (g : Fin m → Form F) (r : Fin m → Fam F) (y : Fin m → ℝ),
    (∀ i, Par (f i) (p i)) → (∀ j, Par (g j) (r j)) → (∀ᶠ v in cofinite, val p x v = val r y v) →
    ∃ e : Fin n ≃ Fin m, ∀ i, x i = y (e i) ∧ Iso (p i) (r (e i)) := by
  intro n
  induction n with
  | zero =>
    intro m f p x g r y hp hr hs
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact ⟨Equiv.refl _, fun i => i.elim0⟩
    · obtain ⟨i, -⟩ := pairEx hR f p x g r y hp hr hs (by omega)
      exact i.elim0
  | succ k ih =>
    intro m f p x g r y hp hr hs
    obtain ⟨i, j, hx, hI⟩ := pairEx hR f p x g r y hp hr hs (by omega)
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := j.2; omega⟩
    have hs' : ∀ᶠ v in cofinite, val (fun a => p (i.succAbove a)) (fun a => x (i.succAbove a)) v =
        val (fun b => r (j.succAbove b)) (fun b => y (j.succAbove b)) v := by
      filter_upwards [hs, hI] with v h1 h2
      unfold val at h1 ⊢
      rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, h2, hx] at h1
      exact add_left_cancel h1
    obtain ⟨e', he'⟩ := ih l (fun a => f (i.succAbove a)) _ _ (fun b => g (j.succAbove b)) _ _
      (fun a => hp _) (fun b => hr _) hs'
    refine ⟨(finSuccEquiv' i).trans ((Equiv.optionCongr e').trans (finSuccEquiv' j).symm), fun i' => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove i i' with rfl | ⟨a, rfl⟩
    · simp only [Equiv.trans_apply, finSuccEquiv'_at, Equiv.optionCongr_apply, Option.map_none,
        finSuccEquiv'_symm_none]
      exact ⟨hx, hI⟩
    · simp only [Equiv.trans_apply, finSuccEquiv'_succAbove, Equiv.optionCongr_apply, Option.map_some,
        finSuccEquiv'_symm_some]
      exact he' a

end TransferCuspidality.JacquetShalikaClassificationStep
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Complex
open scoped Classical
noncomputable section
namespace TransferCuspidality
open TransferCuspidality.JacquetShalikaCriterion TransferCuspidality.JacquetShalikaClassificationStep

theorem jacquetShalika_classification : CuspidalityInputs → RankinSelbergFacts → JacquetShalikaClassification := by
  intro kit hR F _ _
  have c1 : ∀ (P Q : RealIsobaricSum F) (a : Fam F), (∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v) ∧ Q.HasIsobaricSatakeParameters v (a v)) →
      ∃ e : Fin P.r ≃ Fin Q.r, ∀ i, P.x i = Q.x (e i) ∧ ∃ c, Par (P.f i) c ∧ Par (Q.f (e i)) c := by
    intro P Q a hPQ
    have hsP : ∀ᶠ v in cofinite, P.HasIsobaricSatakeParameters v (a v) := hPQ.mono fun v h => h.1
    have hsQ : ∀ᶠ v in cofinite, Q.HasIsobaricSatakeParameters v (a v) := hPQ.mono fun v h => h.2
    have hsum : ∀ᶠ v in cofinite, val (mem P) P.x v = val (mem Q) Q.x v := by
      filter_upwards [hPQ] with v h
      unfold val
      rw [← a_eq kit.ops P a v h.1, ← a_eq kit.ops Q a v h.2]
    obtain ⟨e, he⟩ := exists_equiv_of_val_eventually_eq hR P.r Q.r P.f (mem P) P.x Q.f (mem Q) Q.x (mem_par P a hsP) (mem_par Q a hsQ) hsum
    refine ⟨e, fun i => ⟨(he i).1, mem P i, mem_par P a hsP i, ?_⟩⟩
    filter_upwards [mem_par Q a hsQ (e i), (he i).2] with v h1 h2
    rw [h2]; exact h1
  refine ⟨c1, fun P a hP => ⟨fun hc => ?_, fun h => ?_⟩⟩
  · obtain ⟨f, hf⟩ := hc
    let Q : RealIsobaricSum F := ⟨1, fun _ => f, fun _ => 0⟩
    have hQ : ∀ᶠ v in cofinite, Q.HasIsobaricSatakeParameters v (a v) := hf.mono fun v h => ⟨fun _ => a v, fun _ => h, by simp [Q]⟩
    obtain ⟨e, he⟩ := c1 P Q a (hP.and hQ)
    have hr : P.r = 1 := by simpa [Q] using Fintype.card_congr e
    exact ⟨hr, fun i => by simpa [Q] using (he i).1⟩
  · exact (kit.jacquetShalikaCriterion₂ F P a hP (Or.inl h.2)).1.2 h.1

end TransferCuspidality

end
end
