import Gln.GaussianModel.Arakelov.Transfer.PowerMultiplication
import Gln.GaussianModel.Varieties.Transfer.SubspaceMatrices

set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Transfer
open MvPolynomial Filter
open Function hiding eval graph
open GaussianVarieties.Transfer (box mem_box box_mono box_le monomial_mem_box cube cube_injective poly)
open Fintype (card)
open scoped Polynomial
attribute [-simp] optionEquivRight_apply optionEquivRight_symm_apply
variable {k A σ L : Type} [Field k] [CommRing A] [Algebra k A] [Fintype σ] [DecidableEq σ] [Fintype L] [DecidableEq L] {n w : ℕ}

section
variable {I : Type} {l : Filter I} {E E' : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] [∀ i, AddCommGroup (E' i)] [∀ i, Module k (E' i)]
  {B : ∀ i, Submodule k (E i)} {B' : ∀ i, Submodule k (E' i)}

theorem Closed.exists_map (𝒟 : Closed l B) (f : ∀ i, E i →ₗ[k] E' i) (onto : ∀ i, (B i).map (f i) = B' i) (ker : 𝒟.Mem fun i => B i ⊓ (f i).ker) :
    ∃ 𝒟' : Closed l B', (∀ {Y}, 𝒟.Mem Y → 𝒟'.Mem fun i => (Y i).map (f i)) ∧ ∀ {Y}, 𝒟'.Mem Y → 𝒟.Mem fun i => B i ⊓ (Y i).comap (f i) := by
  obtain rfl := funext onto
  have := 𝒟.finite
  refine ⟨𝒟.comap (ι := fun _ => Unit) (E' := E') (fun i => LinearMap.pi fun _ : Unit => f i) (fun i => (B i).map (f i)) (fun i => by ext; simp [funext_iff, Unique.forall_iff]) (ker.of_eq (by simp [LinearMap.ker_pi])),
    fun h => ⟨fun i => Submodule.map_mono (𝒟.le h i), (𝒟.sup h ker).of_eq fun i => ?_⟩, fun h => h.2.of_eq fun i => by ext; simp⟩
  rw [inf_comm, ← sup_inf_assoc_of_le _ (𝒟.le h i), ← Submodule.comap_map_eq, inf_comm]; ext; simp
end

theorem exists_cube {m : σ →₀ ℕ} (h : ∀ j, m j < n) : ∃ p, cube n p = m := ⟨fun j => ⟨_, h j⟩, Finsupp.ext fun _ => rfl⟩
@[simp] theorem cube_apply (p : σ → Fin n) (j) : cube n p j = p j := rfl
@[simp] theorem coeff_poly (x : (σ → Fin n) → A) (p) : (poly A (cube n) x).coeff (cube n p) = x p := by
  simp [Fintype.linearCombination_apply, cube_injective.eq_iff]
theorem range_cube : (poly A (cube (L := σ) n)).range = box A fun _ => n :=
  (GaussianVarieties.Transfer.range_poly _).trans (congrArg _ (Set.ext fun _ => ⟨fun ⟨p, e⟩ j => e ▸ (p j).2, exists_cube⟩))
theorem poly_mem (x : (σ → Fin n) → A) : poly A (cube n) x ∈ box A fun _ => n := range_cube.le ⟨x, rfl⟩

theorem forall_cube {G : MvPolynomial σ A} (b : G ∈ box A fun _ => n) {P : A → Prop} (z : P 0) : (∀ p, P (G.coeff (cube n p))) ↔ ∀ m, P (G.coeff m) :=
  ⟨fun h m => (em (G.coeff m = 0)).elim (· ▸ z) fun e => (exists_cube (mem_box.1 b m (mem_support_iff.2 e))).elim fun p e => e ▸ h p, fun h _ => h _⟩

variable (σ A) in
def deep (n : ℕ) : Ideal (MvPowerSeries σ A) where
  carrier := {f | ∀ m : σ →₀ ℕ, (∀ j, m j < n) → f.coeff m = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' g f h m l := (MvPowerSeries.coeff_mul ..).trans <| Finset.sum_eq_zero fun p e => by
    rw [h _ fun j => lt_of_le_of_lt (by simp [← Finset.HasAntidiagonal.mem_antidiagonal.1 e]) (l j), mul_zero]

variable (σ A) in
def Jet (n : ℕ) := MvPowerSeries σ A ⧸ deep A σ n
instance : CommRing (Jet A σ n) := inferInstanceAs (CommRing (_ ⧸ deep A σ n))
instance : Algebra k (Jet A σ n) := inferInstanceAs (Algebra k (_ ⧸ deep A σ n))

variable (k) in
def cut (n : ℕ) : MvPowerSeries σ A →ₐ[k] Jet A σ n := Ideal.Quotient.mkₐ k _
variable (k) in
def coords (n : ℕ) : MvPowerSeries σ A →ₗ[k] (σ → Fin n) → A := .pi fun p => (MvPowerSeries.coeff (cube n p)).restrictScalars k
variable (k) in
def series : MvPolynomial σ A →ₐ[k] MvPowerSeries σ A := ⟨coeToMvPowerSeries.ringHom, by simp [MvPowerSeries.algebraMap_apply]⟩

variable {f g : MvPowerSeries σ A}

theorem cut_surjective : Surjective (cut (A := A) (σ := σ) k n) := Ideal.Quotient.mk_surjective
theorem cut_eq_zero : cut k n f = 0 ↔ f ∈ deep A σ n := Ideal.Quotient.eq_zero_iff_mem
@[simp] theorem coords_apply (p) : coords k n f p = f.coeff (cube n p) := rfl
@[simp] theorem coeff_series (G : MvPolynomial σ A) (m) : (series k G).coeff m = G.coeff m := rfl
theorem coords_eq_zero : coords k n f = 0 ↔ f ∈ deep A σ n :=
  ⟨fun h _ l => (exists_cube l).elim fun p e => e ▸ congr($h p), fun h => funext fun p => h _ fun j => (p j).2⟩
theorem cut_eq : cut k n f = cut k n g ↔ coords k n f = coords k n g := by rw [← sub_eq_zero, ← map_sub, cut_eq_zero, ← coords_eq_zero (k := k), map_sub, sub_eq_zero]
theorem coords_poly (x : (σ → Fin n) → A) : coords k n (series k (poly A (cube n) x)) = x := funext (coeff_poly x)
theorem exists_box (x : Jet A σ n) : ∃ G ∈ box A fun _ => n, cut k n (series k G) = x := (cut_surjective (k := k) x).elim fun _ e => ⟨_, poly_mem _, e ▸ cut_eq.2 (coords_poly _)⟩
theorem deep_anti (l : n ≤ w) : deep A σ w ≤ deep A σ n := fun _ h m k => h m fun j => (k j).trans_le l

theorem pow_mem_deep {K m : ℕ} (h : ∀ e : σ →₀ ℕ, e.degree < K → f.coeff e = 0) (l : card σ * n < K * m) : f ^ m ∈ deep A σ n := fun e b => by
  refine MvPowerSeries.coeff_of_lt_order ?_
  grw [← MvPowerSeries.le_order_pow, ← MvPowerSeries.nat_le_order h, nsmul_eq_mul, mul_comm]
  norm_cast
  exact lt_of_le_of_lt (by simpa [Finsupp.degree_eq_sum] using Finset.sum_le_sum (s := .univ) fun j _ => (b j).le) l

instance [Module.Finite k A] : Module.Finite k (brick k A fun _ : σ => n) :=
  .of_surjective ((poly A (cube n)).restrictScalars k |>.codRestrict _ poly_mem) fun G => (range_cube.ge G.2).imp fun _ => Subtype.ext
instance [Module.Finite k A] : Module.Finite k (Jet A σ n) :=
  .of_surjective (((cut k n).comp (series k)).toLinearMap.domRestrict (brick k A fun _ => n)) fun x => have ⟨G, b, e⟩ := exists_box (k := k) x; ⟨⟨G, b⟩, e⟩

abbrev Spare := Option Bool

variable (k) in
def reduce (n : ℕ) : MvPolynomial (L ⊕ σ) A →ₐ[k] MvPolynomial L (Jet A σ n) := (mapAlgHom ((cut k n).comp (series k))).comp ((sumAlgEquiv A L σ).toAlgHom.restrictScalars k)

variable {G : MvPolynomial (L ⊕ σ) A}

theorem coeff_sumAlgEquiv (p q) : ((sumAlgEquiv A L σ G).coeff p).coeff q = G.coeff (p.sumElim q) := by
  change ((AddMonoidAlgebra.domCongr A A Finsupp.sumFinsuppAddEquivProdFinsupp) G).coeff (p, q) = _
  simp
theorem coeff_reduce (p) : (reduce k n G).coeff p = cut k n (series k ((sumAlgEquiv A L σ G).coeff p)) := coeff_map ..
@[simp] theorem reduce_inl (l : L) : reduce (σ := σ) (A := A) k n (X (.inl l)) = X l := by simp [reduce]
@[simp] theorem reduce_inr (j : σ) : reduce (L := L) (A := A) k n (X (.inr j)) = C (cut k n (series k (X j))) := by simp [reduce]
@[simp] theorem reduce_C (c : A) : reduce (L := L) (σ := σ) k n (C c) = C (cut k n (series k (C c))) := by simp [reduce]

theorem forall_sumElim {P : (L ⊕ σ →₀ ℕ) → Prop} : (∀ m, P m) ↔ ∀ p q, P (.sumElim p q) := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective.forall.trans Prod.forall

theorem support_reduce {p} (h : p ∈ (reduce k n G).support) : ∃ q, p.sumElim q ∈ G.support := by
  contrapose! h
  simp [coeff_reduce, show (sumAlgEquiv A L σ G).coeff p = 0 from ext _ _ (by simpa [coeff_sumAlgEquiv] using h)]

theorem map_brick {N : L ⊕ σ → ℕ} (l : ∀ j, n ≤ N (.inr j)) : (brick k A N).map (reduce k n).toLinearMap = brick k _ fun l => N (.inl l) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun G b => mem_box.2 fun p m l => (support_reduce m).elim fun _ m => mem_box.1 b _ m (.inl l)) fun H b => ?_
  rw [H.as_sum]
  refine sum_mem fun p m => ?_
  obtain ⟨G, c, e⟩ := exists_box (k := k) (H.coeff p)
  refine ⟨(sumAlgEquiv ..).symm (monomial p G), mem_box.2 (forall_sumElim.2 fun p' q h => ?_), by simp [reduce, e]⟩
  rw [mem_support_iff, ← coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply, coeff_monomial] at h
  split_ifs at h with x
  exacts [Sum.forall.2 ⟨x ▸ mem_box.1 b p m, fun j => (mem_box.1 c q (mem_support_iff.2 h) j).trans_le (l j)⟩, (h rfl).elim]

theorem ker_reduce : ⨆ j, sheet k w (.inr j) (C 0) n = (brick k A fun _ : L ⊕ σ => w) ⊓ (reduce k n).toLinearMap.ker := by
  refine le_antisymm (iSup_le fun j G h => ⟨h.1, ?_⟩) fun G h => ?_
  · obtain ⟨H, rfl⟩ := mem_graph.1 h.2
    have : cut k n (series k (X j ^ n : MvPolynomial σ A)) = 0 := cut_eq_zero.2 fun m l => by
      rw [coeff_series, coeff_X_pow, ite_eq_right_iff]; rintro rfl; simpa using l j
    simp only [map_pow] at this
    simp [← C_pow, this]
  rw [G.as_sum]
  refine sum_mem (forall_sumElim.2 fun p q m => ?_)
  obtain ⟨j, l⟩ : ∃ j, n ≤ q j := by
    by_contra! l
    exact mem_support_iff.1 m ((coeff_sumAlgEquiv ..).symm.trans (cut_eq_zero.1 ((coeff_reduce p).symm.trans congr(($(show reduce k n G = 0 from h.2)).coeff p)) q l))
  exact Submodule.mem_iSup_of_mem j ⟨monomial_mem_box _ (mem_box.1 h.1 _ m), mem_graph.2 (by simp [X_pow_eq_monomial, monomial_dvd_monomial, l])⟩

theorem sheet_eq (z : L) (c : A) : sheet k w z (C c) n = (brick k A (update (fun _ => w) z (w - n))).map (.mulLeft k ((X z - C c) ^ n)) := by
  refine le_antisymm (fun G h => exists_quotient h.1 h.2) (Submodule.map_le_iff_le_comap.2 fun H b => ⟨mul_mem_box b fun l => ?_, mem_graph.2 (dvd_mul_right ..)⟩)
  have := degreeOf_graph_le (z := z) (F := C c) (n := n) l
  obtain rfl | ne := eq_or_ne l z
  · simp at this ⊢; omega
  · simp [ne] at this ⊢; omega

theorem sheet_anti {z : L} {F : MvPolynomial L A} : Antitone (sheet k w z F) := fun _ _ l _ m => ⟨m.1, mem_graph.2 ((pow_dvd_pow _ l).trans (mem_graph.1 m.2))⟩

theorem map_sheet (l : n ≤ w) (z : L) (c : A) (m) : (sheet k w (.inl z) (C c) m).map (reduce (σ := σ) k n).toLinearMap = sheet k w z (C (cut k n (series k (C c)))) m := by
  rw [sheet_eq, sheet_eq, show update (fun _ => w) z (w - m) = fun l => update (fun _ : L ⊕ σ => w) (.inl z) (w - m) (.inl l) by ext; simp [update_apply],
    ← map_brick (by simp [l]), ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; exact LinearMap.ext (by simp)

variable {U : Ruler}

structure Closed.Lines (𝒟 : Closed U.l fun i => brick k A fun _ : L => U.w i) : Prop where
  marks (l : L) (c : A) (t : ℝ) : 𝒟.Mem fun i => sheet k (U.w i) l (C c) (U.part t i)
  short (t : L → ℝ) : 𝒟.Mem fun i => brick k A fun l => min (U.w i) (U.part (t l) i)
  const : 𝒟.Mem fun i => (brick k A fun _ => U.w i) ⊓ coeffsIn L (1 : Submodule k A)

theorem brick_inf {N N' : L → ℕ} : brick k A N ⊓ brick k A N' = brick k A fun l => min (N l) (N' l) := by ext; simp [mem_box, forall_and]
@[simp] theorem Ruler.part_one (i) : U.part 1 i = U.w i := by simp [part]
theorem Ruler.part_mono {c c'} (l : c ≤ c') (i) : U.part c i ≤ U.part c' i := Nat.ceil_mono (by gcongr)
theorem Ruler.part_le {c} (l : c ≤ 1) (i) : U.part c i ≤ U.w i := Nat.ceil_le.2 (mul_le_of_le_one_left (by simp) l)

attribute [local irreducible] Ruler.part Jet
variable [CharZero k] {𝒟 : Closed U.l fun i => brick k A fun _ : Spare ⊕ σ => U.w i} {c : ℝ}

theorem Closed.Lines.tight (h : 𝒟.Lines) (pos : 0 < c) (lt : c < 1) {𝒟' : Closed U.l fun i => brick k (Jet A σ (U.part c i)) fun _ => U.w i}
    (map : ∀ {Y}, 𝒟.Mem Y → 𝒟'.Mem fun i => (Y i).map (reduce k _).toLinearMap) (g z) : 𝒟'.Tight z (fun _ => C (cut k _ g)) ((1 - c) / 3) := by
  have const (z a t) := (map (h.marks (.inl z) a t)).of_eq fun i => map_sheet (U.part_le lt.le i) ..
  have step (z) (F : MvPolynomial (Spare ⊕ σ) A) (free : F.degreeOf (.inl z) = 0) (deg : ∀ l, F.degreeOf l ≤ 1) (g : Spare → MvPolynomial σ A)
      (ih : ∀ l, 𝒟'.Tight l (fun _ => C (cut k _ (series k (g l)))) ((1 - c) / 3)) {f}
      (eq : ∀ n, cut k n f = eval (fun l => cut k n (series k (g l))) (reduce k n F)) : 𝒟'.Tight z (fun _ => C (cut k _ f)) ((1 - c) / 3) := by
    simp only [eq]
    replace free : .inl z ∉ F.vars := by simpa [mem_vars_iff_degreeOf_ne_zero]
    refine tight_eval (fun i m => ?_) _ (fun l a t => by simpa using const l a t) (fun t => ?_) (fun l _ => ih l) (fun n n' p l l' => ?_) (by linarith)
    · obtain ⟨p, m, e⟩ := (mem_vars_iff_mem_support _).1 m
      exact (support_reduce m).elim fun q m => free ((mem_vars_iff_mem_support _).2 ⟨_, m, by simpa using e⟩)
    · refine (map (h.short (Sum.elim (update (fun _ => t) z 1) 1))).of_eq fun i => ?_
      rw [map_brick (by simp [U.part_le lt.le]), brick_inf]
      congr! 3 with l; obtain rfl | e := eq_or_ne l z <;> simp [*]
    obtain ⟨T, m, hT⟩ := tight_graph (𝒟 := 𝒟) (fun _ => free) (fun _ => le_rfl) (fun _ _ => h.marks _ _) (fun _ => h.marks _ _) n n' p l l'
    refine ⟨_, map m, ?_⟩
    filter_upwards [hT, show ∀ᶠ i in U.l, U.part n' i + U.part c i < U.w i by by_rates; linarith,
      show ∀ᶠ i in U.l, U.part n' i + U.part ((1 - c) / 3) i < U.w i by by_rates; linarith] with i hT a b
    refine ⟨by rintro _ ⟨G, m, rfl⟩; simpa [mem_graph] using map_dvd (reduce k (U.part c i)) (mem_graph.1 (hT.2 G m)), fun H e => ?_⟩
    obtain ⟨H, m, rfl⟩ := (map_brick (k := k) (n := U.part c i) (N := Sum.elim (update (fun _ => U.part ((1 - c) / 3) i) z (U.w i - U.part n' i)) fun _ => U.part c i) fun _ => le_rfl).ge e
    have d : (X (Sum.inl z) - F) ^ U.part n' i * H ∈ graph (Sum.inl z) F (U.part n' i) := mem_graph.2 (dvd_mul_right ..)
    refine ⟨_, hT.1 (Submodule.mem_inf.2 (.symm ⟨d, mul_mem_box m fun l => ?_⟩)), by simp⟩
    have := (degreeOf_graph_le (z := .inl z) (F := F) (n := U.part n' i) l).trans (mul_le_of_le_one_right' (max_le (by split <;> simp) (deg l)))
    obtain l | j := l <;> simp only [Sum.elim_inl, Sum.elim_inr, update_apply] <;> (try split_ifs) <;> omega
  have poly (g : MvPolynomial σ A) (z) : 𝒟'.Tight z (fun _ => C (cut k _ (series k g))) ((1 - c) / 3) := by
    have dX (l l' : Spare ⊕ σ) : (X l' : MvPolynomial _ A).degreeOf l ≤ if l = l' then 1 else 0 := by simpa using degreeOf_graph_le (z := l') (F := (0 : MvPolynomial _ A)) (n := 1) l
    have two : ∀ z : Spare, ∃ s t, z ≠ s ∧ z ≠ t ∧ t ≠ s := by decide
    induction g using MvPolynomial.induction_on generalizing z with
    | C a => exact fun n n' _ l _ => ⟨_, const z a n', .of_forall fun i => ⟨le_rfl, fun G m => mem_graph.2 ((pow_dvd_pow _ (U.part_mono l.le i)).trans (mem_graph.1 m.2))⟩⟩
    | add p q x y =>
      obtain ⟨s, t, a, b, e⟩ := two z
      refine step z (X (.inl s) + X (.inl t)) (Nat.le_zero.1 (by grw [degreeOf_add_le, dX, dX]; simp [a, b]))
        (fun l => by grw [degreeOf_add_le, dX, dX]; split_ifs <;> simp) (if · = s then p else q) (fun l => by split_ifs; exacts [x l, y l]) (by simp [e])
    | mul_X p j x =>
      obtain ⟨s, -, a, -⟩ := two z
      exact step z (X (.inl s) * X (.inr j)) (Nat.le_zero.1 (by grw [degreeOf_mul_le, dX, dX]; simp [a]))
        (fun l => by grw [degreeOf_mul_le, dX, dX]; cases l <;> simp <;> split_ifs <;> simp) (fun _ => p) x (by simp)
  intro n n' p l l'
  obtain ⟨K, hK⟩ := exists_lt_nsmul (show 0 < (n' - n) / 4 by linarith) (card σ * c)
  obtain ⟨T, m, hT⟩ := poly (g.truncTotal K) z ((2 * n + n') / 3) ((n + 2 * n') / 3) (by linarith) (by linarith) (by linarith)
  refine ⟨T, m, ?_⟩
  filter_upwards [hT, show ∀ᶠ i in U.l, card σ * U.part c i < K * U.part ((n' - n) / 4) i by by_rates; simpa using hK,
    show ∀ᶠ i in U.l, U.part ((n' - n) / 4) i + U.part ((n + 2 * n') / 3) i < U.part n' i by by_rates; linarith,
    show ∀ᶠ i in U.l, U.part ((n' - n) / 4) i + U.part n i < U.part ((2 * n + n') / 3) i by by_rates; linarith] with i hT a b e
  have near {f g : MvPowerSeries σ A} {n₁ n₂} (h : ∀ e : σ →₀ ℕ, e.degree < K → (g - f).coeff e = 0) (l : U.part ((n' - n) / 4) i + n₁ < n₂) :
      graph z (C (cut k (U.part c i) f)) n₂ ≤ graph z (C (cut k _ g)) n₁ := by
    refine le_trans ((Ideal.span_singleton_le_iff_mem _).2 ?_) (bot_sup_eq _).le
    refine GaussianVarieties.Transfer.pow_mem_sup (a := C (cut k _ (g - f))) ?_ (Ideal.mem_span_singleton_self _) l (by simp)
    rw [← map_pow, ← map_pow, cut_eq_zero.2 (pow_mem_deep h a)]; simp
  exact ⟨fun G m => hT.1 ⟨m.1, near (by simp +contextual [MvPowerSeries.coeff_truncTotal]) b m.2⟩, fun G m => near (by simp +contextual [MvPowerSeries.coeff_truncTotal]) e (hT.2 G m)⟩

theorem coeff_optionEquivRight (G : MvPolynomial (Option L) A) (q j) : ((optionEquivRight A L G).coeff q).coeff j = G.coeff (q.optionElim j) := by
  induction G using MvPolynomial.induction_on' with
  | add _ _ x y => simp [x, y]
  | monomial m a =>
    have : optionEquivRight A L (monomial m a) = monomial m.some (.monomial (m none) a) := by
      simp [monomial_eq, Fintype.prod_option, optionEquivRight_C, optionEquivRight_X_none, optionEquivRight_X_some, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
    have e : m = q.optionElim j ↔ m.some = q ∧ m none = j := by simp [Finsupp.ext_iff, Option.forall, and_comm]
    rw [this, coeff_monomial, coeff_monomial]
    by_cases x : m.some = q <;> simp [e, x, Polynomial.coeff_monomial]

theorem forall_optionElim {P : (Option L →₀ ℕ) → Prop} : (∀ m, P m) ↔ ∀ q j, P (.optionElim j q) := ⟨fun h _ _ => h _, fun h m => m.optionElim_some ▸ h ..⟩

theorem box_option {G : MvPolynomial (Option L) A} {N} :
    G ∈ box A N ↔ (optionEquivRight A L G ∈ box _ fun l => N (some l)) ∧ ∀ q, (optionEquivRight A L G).coeff q ∈ polyDegreeLTCoeffIn (k := k) ⊤ (N none) := by
  simp only [mem_box, mem_polyDegreeLTCoeffIn, mem_support_iff, Ne, Polynomial.ext_iff, coeff_optionEquivRight]
  rw [forall_optionElim]; simp [Option.forall]; grind

variable (k) in
def lift (w n : ℕ) (Y : Submodule k (MvPowerSeries σ A)) : Submodule k (MvPolynomial (Spare ⊕ σ) A) :=
  (brick k A fun _ => w) ⊓ (coeffsIn _ (Y.map (cut k n).toLinearMap)).comap (reduce k n).toLinearMap

theorem Closed.Lines.exists_line [Module.Finite k A] (h : 𝒟.Lines) (pos : 0 < c) (lt : c < 1) :
    ∃ ℒ : Closed U.l fun i => polyDegreeLTCoeffIn (⊤ : Submodule k (Jet A σ (U.part c i))) (U.w i), (∀ t, ℒ.Mem fun i => polyDegreeLTCoeffIn ⊤ (U.w i) ⊓ polyDegreeLTCoeffIn ⊤ (U.part t i)) ∧
      (∀ a : ℕ, ℒ.Marks (fun _ => a) 1) ∧ (∀ g, ℒ.Marks (fun _ => cut k _ g) ((1 - c) / 3)) ∧
      ∀ Y : U → Submodule k _, (ℒ.Mem fun i => polyDegreeLTCoeffIn ((Y i).map (cut k _).toLinearMap) (U.w i)) ↔ 𝒟.Mem fun i => lift k (U.w i) (U.part c i) (Y i) := by
  have le := U.part_le lt.le
  have onto (i) := map_brick (k := k) (A := A) (N := fun _ : Spare ⊕ σ => U.w i) fun _ => le i
  obtain ⟨𝒟', map, back⟩ := 𝒟.exists_map _ onto ((𝒟.iSup fun j => h.marks (.inr j) 0 c).of_eq fun _ => ker_reduce)
  let f (i) : MvPolynomial Spare (Jet A σ (U.part c i)) →ₗ[k] (Bool → Fin (U.w i)) → (Jet A σ (U.part c i))[X] :=
    .pi fun p => (lcoeff _ (cube _ p)).restrictScalars k ∘ₗ (optionEquivRight _ _).toLinearMap.restrictScalars k
  have mem {i G} {Y : Submodule k _} : G ∈ (brick k _ fun _ => U.w i) ⊓ (Submodule.pi .univ fun _ => Y).comap (f i) ↔
      (G ∈ box _ fun _ => U.w i) ∧ ∀ q, (optionEquivRight _ _ G).coeff q ∈ Y :=
    and_congr_right fun b => Set.mem_univ_pi.trans (forall_cube ((box_option (k := k)).1 b).1 Y.zero_mem)
  have all (i) : (brick k _ fun _ => U.w i).map (f i) = .pi .univ fun _ => polyDegreeLTCoeffIn ⊤ (U.w i) :=
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun G b p _ => (box_option.1 b).2 _) fun x m => ⟨(optionEquivRight _ _).symm (poly _ (cube _) x), (box_option (k := k)).2 (by
      rw [AlgEquiv.apply_symm_apply]; exact ⟨poly_mem x, (forall_cube (poly_mem x) (zero_mem _)).1 (by simpa using m)⟩), funext (by simp [f])⟩
  have inj (i) : ⊥ = (brick k _ fun _ => U.w i) ⊓ (f i).ker := (le_bot_iff.1 fun G m => (optionEquivRight _ _).injective (ext _ _ (by
    simpa using (mem (Y := ⊥).1 (by simpa using m)).2))).symm
  let ℒ := 𝒟'.comap f _ all (𝒟'.bot.of_eq inj)
  have eq (i g n) : sheet k (U.w i) none (C g) n = (brick k _ fun _ => U.w i) ⊓ (Submodule.pi .univ fun _ => multiples k (U.w i) g n).comap (f i) :=
    Submodule.ext fun G => .trans (and_congr_right fun b => mem_graph.trans <| by
      rw [← map_dvd_iff (optionEquivRight _ _), map_pow, map_sub, optionEquivRight_X_none, optionEquivRight_C, ← map_sub, ← map_pow, C_dvd_iff_dvd_coeff]
      exact forall_congr' fun q => (mem_multiples.trans (and_iff_right (mem_coeffSubspace_top.1 (((box_option (k := k)).1 b).2 q)))).symm) mem.symm
  have marks {g s} (le : s ≤ 1) (h : 𝒟'.Tight none (fun i => C (g i)) s) : ℒ.Marks g s := fun n t r p l => by
    refine ⟨fun _ => inf_le_left, (𝒟'.of_tight (Y := fun i => sheet k (U.w i) none (C (g i))) (fun _ _ => inf_le_left) (fun _ => sheet_anti) (fun i => ?_) le
      (fun n n' p l l' => (h n n' p l l').imp fun _ h => ⟨h.1, h.2.mono fun i e => ⟨e.1, le_inf (𝒟'.le h.1 i) e.2⟩⟩) r p l).of_eq fun _ => eq ..⟩
    have size {Y} (le : Y ≤ polyDegreeLTCoeffIn ⊤ (U.w i)) : dim ((brick k _ fun _ => U.w i) ⊓ (Submodule.pi .univ fun _ => Y).comap (f i)) = U.w i ^ 2 * dim Y := by
      rw [← dim_map (Y := _ ⊓ _) (f i) fun G m e => (inj i).ge ⟨m.1, e⟩, ← Submodule.map_inf_eq_map_inf_comap, all, inf_eq_right.2 (Submodule.pi_mono fun _ _ => le)]
      have := Submodule.finiteDimensional_of_le le
      simp [dim_pi]
    refine ⟨U.w i ^ 2 * dim (⊤ : Submodule k (Jet A σ (U.part c i))), mul_nonneg (by simp) dim_nonneg, ?_, fun n l => by rw [eq, size (Y := multiples ..) inf_le_left, dim_multiples l, mul_left_comm]⟩
    rw [left_eq_inf.2 (Submodule.map_le_iff_le_comap.1 (all i).le), size le_rfl, dim_coeffSubspace, mul_left_comm]
  refine ⟨ℒ, fun t => ⟨fun _ => inf_le_left, (map (h.short (Sum.elim (·.elim t 1) 1))).of_eq fun i => ?_⟩, fun a => marks le_rfl fun n n' _ l _ => ?_,
    fun g => marks (by linarith) (h.tight pos lt map g _), fun Y => ?_⟩
  · rw [map_brick (by simp [le])]; ext G
    rw [mem, Submodule.restrictScalars_mem, box_option (k := k), box_option (k := k)]
    simp [mem_polyDegreeLTCoeffIn, or_imp, forall_and]; tauto
  · exact ⟨_, (map (h.marks (.inl none) a n')).of_eq (Y := fun i => sheet k (U.w i) none (C (a : Jet A σ (U.part c i))) (U.part n' i)) fun i => by rw [map_sheet (le i)]; simp,
      .of_forall fun i => ⟨le_rfl, fun G m => (sheet_anti (U.part_mono l.le i) m).2⟩⟩
  have e (i) (Y : Submodule k _) : (brick k _ fun _ => U.w i) ⊓ (Submodule.pi .univ fun _ => polyDegreeLTCoeffIn Y (U.w i)).comap (f i) = (brick k _ fun _ => U.w i) ⊓ coeffsIn _ Y :=
    Submodule.ext fun G => mem.trans (and_congr_right fun b => .trans (forall_congr' fun q => by
      simp only [mem_polyDegreeLTCoeffIn, and_iff_right (mem_polyDegreeLTCoeffIn.1 (((box_option (k := k)).1 b).2 q)).1]; simp only [coeff_optionEquivRight]) (forall_optionElim (P := (G.coeff · ∈ Y))).symm)
  exact ⟨fun m => (back m.2).of_eq fun i => by beta_reduce; rw [e, Submodule.comap_inf, ← inf_assoc, inf_eq_left.2 (Submodule.map_le_iff_le_comap.1 (onto i).le)]; rfl,
    fun m => ⟨fun _ => polyDegreeLTCoeffIn_mono le_top le_rfl, (map m).of_eq fun i => .trans (by rw [lift, ← Submodule.map_inf_eq_map_inf_comap, onto]) (e ..).symm⟩⟩

end Arakelov.Transfer
