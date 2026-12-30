import Mathlib
open MeasureTheory
open scoped Classical ENNReal
namespace ArtinSoluble.X.Fr.LargeSieve₂.PoincareWhittakerCoefficient

section
variable {U Q : Type} [Group U] [MeasurableSpace U] [MeasurableMul U] {Λ : Subgroup U} [Countable Λ] [Countable Q]
  {μ : Measure U} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set U} {Φ : Q → U → ℂ}

omit [Group U] [MeasurableMul U] in
theorem hasSum_integral {ν : Measure U} (m : ∀ q, Measurable (Φ q)) (b : ∑' q, ∫⁻ v, ‖Φ q v‖ₑ ∂ν ≠ ⊤) :
    HasSum (fun q => ∫ v, Φ q v ∂ν) (∫ v, ∑' q, Φ q v ∂ν) := by
  rw [integral_tsum (fun q => (m q).aestronglyMeasurable) b]
  exact (Summable.of_enorm (ne_top_of_le_ne_top b (ENNReal.tsum_le_tsum fun q => enorm_integral_le_lintegral_enorm _))).hasSum

theorem integral_right (fd : IsFundamentalDomain Λ D μ) {f : U → ℂ} (h : ∀ (a : Λ) v, f (a * v) = f v) (n) :
    ∫ v in D, f (v * n) ∂μ = ∫ v in D, f v ∂μ := by
  have mp := measurePreserving_mul_right μ n
  rw [← mp.setIntegral_preimage_emb (measurableEmbedding_mulRight n) f]
  exact fd.setIntegral_eq (fd.preimage_of_equiv mp.quasiMeasurePreserving Function.bijective_id fun a v => mul_assoc a.1 v n)
    fun a v => (congrArg f (mul_assoc a.1 v n)).trans (h _ _)

theorem integral_sum (fd : IsFundamentalDomain Λ D μ) (one : μ D = 1) (m : ∀ q, Measurable (Φ q)) (b : ∑' q, ∫⁻ v in D, ‖Φ q v‖ₑ ∂μ ≠ ⊤)
    (perm : ∀ a : Λ, ∃ σ : Q ≃ Q, ∀ q v, Φ (σ q) v = Φ q (a * v)) {q₀ c} (h₀ : ∀ v, Φ q₀ v = c)
    (h : ∀ q ≠ q₀, ∃ n, ∃ z ≠ 1, ∀ v, Φ q (v * n) = z * Φ q v) : ∫ v in D, ∑' q, Φ q v ∂μ = c := by
  let ℓ (q : Q) (n : U) (z : ℂ) : Prop := ∀ v, Φ q (v * n) = z * Φ q v
  refine ((hasSum_integral m b).tsum_fiberwise ℓ).unique ((hasSum_ite_eq (ℓ q₀) c).congr_fun fun l => ?_)
  by_cases! k : ∀ q ≠ q₀, ℓ q ≠ l
  · rw [tsum_subtype _ fun q => ∫ v in D, Φ q v ∂μ, tsum_eq_single q₀ fun q n => by simp [k q n]]
    simp [Set.indicator_apply, h₀, Measure.real, one, eq_comm (a := l)]
  obtain ⟨q, ne, rfl⟩ := k
  obtain ⟨n, z, z1, hz⟩ := h q ne
  have ev {s} (e : ℓ s = ℓ q) : ℓ s n z := e ▸ hz
  rw [ite_eq_right_iff.2 fun e => eq_zero_of_mul_eq_self_left z1 (by simpa only [h₀] using (ev e.symm 1).symm),
    (hasSum_integral (Φ := fun s : ℓ ⁻¹' {ℓ q} => Φ s) (fun s => m s)
      (ne_top_of_le_ne_top b (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        fun q => ∫⁻ v in D, ‖Φ q v‖ₑ ∂μ))).tsum_eq]
  apply eq_zero_of_mul_eq_self_left z1
  refine .trans ?_ (integral_right fd (fun a v => ?_) n)
  · simp only [← integral_const_mul, ← tsum_mul_left]
    exact congrArg _ (funext fun v => tsum_congr fun s => (ev s.2 v).symm)
  obtain ⟨σ, e⟩ := perm a
  have k (s) : ℓ (σ s) = ℓ s := funext₂ fun n z => propext <| (Equiv.mulLeft a.1).forall_congr fun v => by simp [e, mul_assoc]
  rw [← (σ.subtypeEquiv (p := (· ∈ ℓ ⁻¹' {ℓ q})) (q := (· ∈ ℓ ⁻¹' {ℓ q})) (by simp [k])).tsum_eq fun s => Φ s v]
  exact tsum_congr fun s => (e s v).symm
end

theorem poincare {G : Type} [Group G] {Γ U : Subgroup G} [Countable Γ] {_ : MeasurableSpace U} [MeasurableMul U] [Countable (Γ.subgroupOf U)]
    {μ : Measure U} [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set U} (fd : IsFundamentalDomain (Γ.subgroupOf U) D μ) (one : μ D = 1)
    {χ : U → ℂ} (mul : ∀ a b, χ (a * b) = χ a * χ b) (nrm : ∀ a, ‖χ a‖ = 1) (rat : ∀ a : U, a.1 ∈ Γ → χ a = 1) (mχ : Measurable χ)
    {f : G → ℂ} (m : ∀ a, Measurable fun x : U × U => f (x.2.1⁻¹ * a * x.1)) {B} (top : B ≠ ⊤)
    (bd : ∀ u v : U, ∑' a : Γ, ‖f (u.1⁻¹ * a * v)‖ₑ ≤ B)
    (irr : ∀ a ∈ Γ, a ∉ U → (∃ u v : U, f (u * a * v) ≠ 0) → ∃ n : U, ∃ z ≠ χ n, ∀ v : U, ∃ u : U, χ u = z ∧ a * v * n = u * (a * v)) :
    ∫ v in D, (∫ u in D, (∑' a : Γ, f (u.1⁻¹ * a * v)) * χ u ∂μ) * (χ v)⁻¹ ∂μ = ∫ u, f u.1⁻¹ * χ u ∂μ := by
  have ne (a) : χ a ≠ 0 := norm_ne_zero_iff.1 (by simp [nrm])
  have en (a) : ‖χ a‖ₑ = 1 := by simp [← ofReal_norm, nrm]
  have : SFinite μ := by
    have fin (a : Γ.subgroupOf U) : IsFiniteMeasure (μ.restrict (open scoped Pointwise in a • D)) := ⟨by simp [one]⟩
    rw [← fd.sum_restrict]; infer_instance
  let K (x : G) (u : U) := f (u.1⁻¹ * x) * χ u
  have mK (x) : Measurable (K x) := .mul (by simpa [Function.comp_def] using (m x).comp (measurable_prodMk_left (x := 1))) mχ
  let F (x) := ∫ u, K x u ∂μ
  have left (u : U) (x) : F (u * x) = χ u * F x := by
    refine (integral_mul_left_eq_self _ u).symm.trans (.trans (congrArg _ (funext fun v => ?_)) (integral_const_mul ..))
    simp [K, mul, mul_assoc, mul_left_comm]
  let Q := Γ ⧸ U.subgroupOf Γ
  have : Countable Q := Quotient.countable
  have out (a : Γ) (x) : F ((QuotientGroup.mk a : Q).out.1⁻¹ * x) = F (a.1⁻¹ * x) := by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf Γ) a
    have := left ⟨u.1.1, u.2⟩⁻¹ (a.1⁻¹ * x)
    rw [rat _ (by exact Γ.inv_mem u.1.2)] at this
    simpa [e, mul_assoc] using this
  obtain ⟨e, he⟩ : ∃ e : Q × Γ.subgroupOf U ≃ Γ, ∀ q l x u, K (e (q, l) * x) u = K (q.out.1⁻¹ * x) (l • u) := by
    refine ⟨.trans (.ofBijective (fun x => x.1.out * ⟨x.2.1.1, x.2.2⟩) ⟨?_, fun a => ?_⟩) (.inv _), fun q l x u => ?_⟩
    · rintro ⟨q, l⟩ ⟨q', l'⟩ e
      have k (q : Q) (l : Γ.subgroupOf U) : QuotientGroup.mk (q.out * ⟨l.1.1, l.2⟩) = q :=
        (QuotientGroup.mk_mul_of_mem _ (by exact l.1.2)).trans q.out_eq
      obtain rfl := (k q l).symm.trans ((congrArg _ e).trans (k q' l'))
      exact congrArg _ (Subtype.ext (Subtype.ext (congrArg Subtype.val (mul_left_cancel e) :)))
    · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf Γ) a
      exact ⟨(QuotientGroup.mk a, ⟨⟨u.1.1, u.2⟩, u.1.2⟩⁻¹), mul_inv_eq_of_eq_mul e⟩
    · show K ((q.out.1 * l.1.1)⁻¹ * x) u = K _ (l.1 * u)
      simp [K, mul, rat _ l.2, mul_assoc]
  have b1 (v : U) : ∑' a : Γ, ∫⁻ u in D, ‖K (a * v) u‖ₑ ∂μ ≤ B := by
    rw [← lintegral_tsum fun a => (mK _).enorm.aemeasurable]
    exact (lintegral_mono (g := fun _ => B) fun u => by simpa [K, en, mul_assoc] using bd u v).trans (by simp [one])
  have b2 (v : U) : ∑' q : Q, ∫⁻ u, ‖K (q.out.1⁻¹ * v) u‖ₑ ∂μ ≤ B := by
    refine le_of_eq_of_le ?_ (b1 v)
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    simp only [he]
    exact tsum_congr fun q => fd.lintegral_eq_tsum'' _
  have unf (v : U) : ∫ u in D, (∑' a : Γ, f (u.1⁻¹ * a * v)) * χ u ∂μ = ∑' q : Q, F (q.out.1⁻¹ * v) := by
    have s := e.hasSum_iff.2 (hasSum_integral (fun a : Γ => mK (a * v)) (ne_top_of_le_ne_top top (b1 v)))
    simp only [← tsum_mul_right, mul_assoc]
    refine s.tsum_eq.symm.trans (s.summable.tsum_prod.trans (tsum_congr fun q => ?_))
    simp only [Function.comp_apply, he]
    exact (fd.integral_eq_tsum'' _ ⟨(mK _).aestronglyMeasurable, ((ENNReal.le_tsum q).trans (b2 v)).trans_lt top.lt_top⟩).symm
  simp only [unf]
  simp only [← tsum_mul_right]
  have mF (a : G) : Measurable fun v : U => F (a * v) * (χ v)⁻¹ := by
    simp only [F, K, ← mul_assoc]
    exact .mul (((m a).mul (mχ.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable mχ.inv
  refine integral_sum (Φ := fun (q : Q) (v : U) => F (q.out.1⁻¹ * v) * (χ v)⁻¹) fd one (fun q => mF _) ?_ (fun a => ?_)
    (q₀ := QuotientGroup.mk 1) (fun v => ?_) fun q hq => ?_
  · rw [← lintegral_tsum fun a => (mF _).enorm.aemeasurable]
    refine ne_top_of_le_ne_top top ((lintegral_mono (g := fun _ => B) fun v => (ENNReal.tsum_le_tsum fun q => ?_).trans (b2 v)).trans (by simp [one]))
    rw [enorm_mul, enorm_inv (ne v), en, inv_one, mul_one]
    exact enorm_integral_le_lintegral_enorm _
  · refine ⟨MulAction.toPerm (⟨a.1.1, a.2⟩⁻¹ : Γ), fun q v => ?_⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    rw [out, mul, rat _ a.2, one_mul]
    exact congrArg (· * _) ((out _ _).trans (show F ((a.1.1⁻¹ * b)⁻¹ * v) = _ by simp [mul_assoc]))
  · rw [out, show (1 : Γ).1⁻¹ * v = v.1 * 1 by simp, left, mul_right_comm, mul_inv_cancel₀ (ne v)]; simp [F, K]
  by_cases! z : ∀ u v : U, f (u * q.out.1⁻¹ * v) = 0
  · have z (u v : U) : f (u.1⁻¹ * q.out.1⁻¹ * v) = 0 := z u⁻¹ v
    exact ⟨1, 0, zero_ne_one, fun v => by simp [F, K, ← mul_assoc, z]⟩
  obtain ⟨n, z, nz, h⟩ := irr _ (Γ.inv_mem q.out.2)
    (fun h => hq (q.out_eq.symm.trans (QuotientGroup.eq.2 (by rw [mul_one]; exact h)))) z
  refine ⟨n, z / χ n, div_ne_one_of_ne nz, fun v => ?_⟩
  obtain ⟨u, rfl, e⟩ := h v
  rw [U.coe_mul, ← mul_assoc, e, left, mul]; ring

variable {R : Type} [CommRing R] {r : ℕ} {x y v : Matrix (Fin r) (Fin r) R} {i j m : Fin r}

def Row (x : Matrix (Fin r) (Fin r) R) (i : Fin r) : Prop := ∀ l ≤ i, x i l = if i = l then 1 else 0

theorem Row.lt (h : Row x i) (l : j < i) : x i j = 0 := (h j l.le).trans (if_neg l.ne')
theorem Row.eq (h : Row x i) : x i i = 1 := (h i le_rfl).trans (if_pos rfl)

theorem rows : (x.BlockTriangular id ∧ ∀ i, x i i = 1) ↔ ∀ i, Row x i :=
  ⟨fun h i l le => by split_ifs with e; exacts [e ▸ h.2 i, h.1 (le.lt_of_ne' e)], fun h => ⟨fun i _ => (h i).lt, fun i => (h i).eq⟩⟩

def sup (x : Matrix (Fin r) (Fin r) R) : R := ∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then x i j else 0

theorem sup_mul (a : ∀ i, Row x i) (b : ∀ i, Row y i) : sup (x * y) = sup x + sup y := by
  simp only [sup, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with e
  swap
  · simp
  rw [Matrix.mul_apply, Fintype.sum_eq_add j i (by omega), (a i).eq, (b j).eq, mul_one, one_mul]
  intro l h
  rcases (by omega : l < i ∨ j < l) with h | h
  exacts [by rw [(a i).lt h, zero_mul], by rw [(b l).lt h, mul_zero]]

theorem lead (hv : ∀ i, Row v i) (h : ∀ l < m, x j l = 0) : (x * v) j m = x j m := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single m, (hv m).eq, mul_one]
  exact fun l n => n.lt_or_gt.elim (fun k => by rw [h l k, zero_mul]) fun k => by rw [(hv l).lt k, mul_zero]

theorem Row.mul (h : Row x i) (hv : ∀ i, Row v i) : Row (x * v) i := fun l le => (lead hv fun _ k => h.lt (k.trans_le le)).trans (h l le)

theorem Row.left (h : Row x i) (k : ∀ l > i, y l m = 0) : (x * y) i m = y i m := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single i, h.eq, one_mul]
  exact fun l n => n.lt_or_gt.elim (fun k => by rw [h.lt k, zero_mul]) fun h => by rw [k l h, mul_zero]

theorem conj (e : x * y = 1) (h : ∀ i > j, Row x i) (le : m ≤ j) (s : j.val + 1 = i.val) (t : R) :
    (∀ l, Row (x * Matrix.transvection m i t * y) l) ∧ sup (x * Matrix.transvection m i t * y) = x j m * t := by
  have inv (i) : j < i → Row y i := by
    induction i using WellFoundedGT.induction with
    | ind i ih => exact fun lt l le => by rw [← (h i lt).left fun a k => (ih a k (lt.trans k)).lt (le.trans_lt k), e]; rfl
  have inv := inv i (by omega)
  have ent (a b) : (x * Matrix.transvection m i t * y) a b = (if a = b then 1 else 0) + x a m * t * y i b := by
    rw [Matrix.transvection, mul_add, add_mul, mul_one, e]
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  have z {a b} (k : j < a ∨ b < i) : x a m * t * y i b = 0 := k.elim (fun k => by simp [(h a k).lt (le.trans_lt k)]) fun k => by simp [inv.lt k]
  refine ⟨fun a b k => by rw [ent, z (by omega), add_zero], ?_⟩
  rw [sup, Fintype.sum_eq_single j, Fintype.sum_eq_single i fun _ _ => if_neg (by omega), if_pos s, ent, if_neg (by omega), inv.eq, zero_add, mul_one]
  exact fun a n => Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun k => by rw [ent, z (by omega), if_neg (by omega), add_zero]

theorem exists_bad (h : ¬ ∀ i, Row x i) : ∃ j m, (∀ i > j, Row x i) ∧ m ≤ j ∧ (∀ l < m, x j l = 0) ∧ x j m ≠ if j = m then 1 else 0 := by
  obtain ⟨j, a, b⟩ := wellFounded_gt.has_min {i | ¬ Row x i} (not_forall.1 h)
  obtain ⟨m, ⟨le, c⟩, d⟩ := wellFounded_lt.has_min {m | m ≤ j ∧ x j m ≠ if j = m then 1 else 0} (by simpa [Row, Set.Nonempty] using a)
  exact ⟨j, m, fun i k => not_not.1 (b i · k), le, fun l k => not_not.1 fun n => d l ⟨k.le.trans le, by rwa [if_neg (k.trans_le le).ne']⟩ k, c⟩

theorem irrelevant {k : Type} [Field k] (φ : k →+* R) {ψ : AddChar R Circle} (ne : ψ ≠ 1) {U : Subgroup (GL (Fin (r + 1)) R)}
    (mem : ∀ u, u ∈ U ↔ ∀ i, Row u.1 i) {a} (rat : a ∈ (Matrix.GeneralLinearGroup.map φ).range) (out : a ∉ U) (last : Row a.1 (.last r)) :
    ∃ n : U, ∃ z ≠ (ψ (sup n.1.1) : ℂ), ∀ v : U, ∃ u : U, ψ (sup u.1.1) = z ∧ a * v * n = u * (a * v) := by
  obtain ⟨j, m, hi, le, lo, bad⟩ := exists_bad (mt (mem a).2 out)
  obtain ⟨i, s⟩ : ∃ i : Fin (r + 1), j.val + 1 = i.val :=
    ⟨⟨j + 1, Nat.succ_lt_succ (Fin.val_lt_last (by rintro rfl; exact bad (last m le)))⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, φ c = a.1 j m - if j = m then 1 else 0 := by
    obtain ⟨a, rfl⟩ := rat
    exact ⟨a.1 j m - if j = m then 1 else 0, by simp⟩
  have c0 : c ≠ 0 := by rintro rfl; exact bad (sub_eq_zero.1 (hc.symm.trans φ.map_zero))
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 ne
  obtain ⟨t, rfl⟩ := (c0.isUnit.map φ).dvd (a := t)
  obtain ⟨n, hn⟩ : IsUnit (Matrix.transvection m i t) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transvection_of_ne _ _ (by omega)]; exact isUnit_one
  have one := conj (x := 1) (mul_one _) (fun _ _ _ _ => rfl) le s t
  rw [one_mul, mul_one, ← hn] at one
  refine ⟨⟨n, (mem _).2 one.1⟩, ψ (a.1 j m * t), fun e => ht ?_, fun v => ?_⟩
  · rw [hc, sub_mul, ψ.map_sub_eq_div, div_eq_one, Circle.ext e, one.2]; rfl
  have hv := (mem _).1 v.2
  have two := conj (a * v).mul_inv (fun i h => (hi i h).mul hv) le s t
  rw [← hn, show (a * v).1 j m = _ from lead hv lo] at two
  exact ⟨⟨a * v * n * (a * v)⁻¹, (mem _).2 two.1⟩, congrArg (fun x => (ψ x : ℂ)) two.2, (inv_mul_cancel_right ..).symm⟩

theorem mirabolic {k : Type} [Field k] [TopologicalSpace R] [IsTopologicalRing R] (φ : k →+* R) {ψ : AddChar R Circle} (ne : ψ ≠ 1)
    (triv : ∀ a, ψ (φ a) = 1) {Γ U : Subgroup (GL (Fin (r + 1)) R)} (hΓ : Γ = (Matrix.GeneralLinearGroup.map φ).range)
    (mem : ∀ u, u ∈ U ↔ ∀ i, Row u.1 i) {_ : MeasurableSpace U} {μ : Measure U} {D : Set U} (fd : IsFundamentalDomain (Γ.subgroupOf U) D μ)
    (one : μ D = 1) (_ : BorelSpace U) [SecondCountableTopology U] [Countable Γ] (_ : Countable (Γ.subgroupOf U))
    (_ : μ.IsMulLeftInvariant) (_ : μ.IsMulRightInvariant) (cχ : Continuous fun u : U => (ψ (sup u.1.1) : ℂ))
    {f : GL (Fin (r + 1)) R → ℂ} (c : Continuous f) (g) {B} (sum : ∀ x y, Summable fun a : Γ => f (x⁻¹ * a * y))
    (bd : ∀ (u : U) y, ‖∑' a : Γ, (‖f (u.1⁻¹ * a * y)‖ : ℂ)‖ ≤ B) :
    ∫ v in D, (∫ u in D, (∑' a : {a : Γ // a.1.val (Fin.last r) = Pi.single (Fin.last r) 1}, f (u.1⁻¹ * a.1.1 * (v.1 * g))) * ψ (sup u.1.1) ∂μ) *
      (ψ (sup v.1.1) : ℂ)⁻¹ ∂μ = ∫ u, f (u.1⁻¹ * g) * ψ (sup u.1.1) ∂μ := by
  have row (u : U) := (mem _).1 u.2
  have imp (u v : U) {a : GL _ R} (h : Row a.1 (.last r)) : Row (u.1 * a * v).1 (.last r) :=
    .mul (fun l le => ((row u _).left fun i k => absurd k i.le_last.not_gt).trans (h l le)) (row v)
  have iff (u v : U) (a : GL _ R) : Row (u.1⁻¹ * a * v).1 (.last r) ↔ Row a.1 (.last r) :=
    ⟨fun h => by simpa [-Units.val_mul, mul_assoc] using imp u v⁻¹ h, imp u⁻¹ v⟩
  have := poincare fd one (χ := fun u => ψ (sup u.1.1)) (fun a b => by simp [sup_mul (row a) (row b), ψ.map_add_eq_mul]) (fun _ => Circle.norm_coe _)
    (fun a h => by
      obtain ⟨b, e⟩ := hΓ.le h
      rw [show sup a.1.1 = φ (sup b.1) by simp [← e, sup, apply_ite φ], triv]; rfl)
    cχ.measurable (f := fun x => if Row x.1 (.last r) then f (x * g) else 0)
    (fun a => by simp only [iff]; apply Continuous.measurable; split_ifs <;> fun_prop) (B := .ofReal B) ENNReal.ofReal_ne_top
    (fun u v => by
      have := bd u (v * g)
      rw [← Complex.ofReal_tsum, Complex.norm_real] at this
      refine .trans ?_ (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans this))
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (sum _ _).norm]
      exact ENNReal.tsum_le_tsum fun a => by split_ifs <;> simp [mul_assoc])
    fun a h out ⟨u, v, n⟩ => irrelevant φ ne mem (hΓ.le h) out ((iff u⁻¹ v a).1 (ite_ne_right_iff.1 n).1)
  have inv (u : U) : Row (u.1⁻¹).1 (.last r) := row u⁻¹ _
  simp only [iff, inv, if_true] at this
  rw [← this]
  refine congrArg _ (funext fun v => congrArg (· * _) (congrArg _ (funext fun u => congrArg (· * _) ?_)))
  refine (tsum_subtype {a : Γ | a.1.val (Fin.last r) = Pi.single (Fin.last r) 1} fun a => f (u.1⁻¹ * a * (v * g))).trans (tsum_congr fun a => ?_)
  simp [Set.indicator_apply, Row, Fin.le_last, funext_iff, Pi.single_apply, eq_comm (a := Fin.last r), mul_assoc]

end ArtinSoluble.X.Fr.LargeSieve₂.PoincareWhittakerCoefficient
