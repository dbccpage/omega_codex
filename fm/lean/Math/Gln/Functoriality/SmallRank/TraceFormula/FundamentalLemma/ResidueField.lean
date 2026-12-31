import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}

theorem mem_integers_iff_norm_le_one₁₈ (h : LF F q ϖ) {x : F} : x ∈ oF F ↔ ‖x‖ ≤ 1 := by
  haveI := h.ultra
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem x hx => exact hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    | neg x _ hx => simpa using hx
    | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  · exact fun hx => Subring.subset_closure hx

theorem npos (h : LF F q ϖ) : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne

theorem exists_val (h : LF F q ϖ) {x : F} (hx : x ≠ 0) : ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n := by
  have h0 := npos h
  have h1 := h.lt
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (x := ‖x‖⁻¹) (y := ‖ϖ‖⁻¹) (by simpa using hx) (by
    rw [one_lt_inv₀ h0]; exact h1)
  refine ⟨n + 1, ?_⟩
  by_contra hne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [inv_zpow] at hn1 hn2
  have e1 : ‖ϖ‖ ^ (n + 1) ≤ ‖x‖ := (inv_le_inv₀ hxpos (zpow_pos h0 _)).1 hn2
  have e2 : ‖x‖ < ‖ϖ‖ ^ n := (inv_lt_inv₀ (zpow_pos h0 _) hxpos).1 hn1
  have e1' : ‖ϖ‖ ^ (n + 1) < ‖x‖ := lt_of_le_of_ne e1 (Ne.symm hne)
  have hz : 0 < ‖ϖ‖ ^ n := zpow_pos h0 n
  have e3 : ‖x * ϖ ^ (-n)‖ < 1 := by
    rw [norm_mul, norm_zpow, zpow_neg, ← div_eq_mul_inv, div_lt_one hz]; exact e2
  have e4 := h.disc _ e3
  rw [norm_mul, norm_zpow, zpow_neg, ← div_eq_mul_inv, div_le_iff₀ hz] at e4
  rw [zpow_add_one₀ h0.ne'] at e1'
  linarith [e4, e1', mul_comm ‖ϖ‖ (‖ϖ‖ ^ n)]
  

def pi' (h : LF F q ϖ) : oF F := ⟨ϖ, (mem_integers_iff_norm_le_one₁₈ h).2 h.lt.le⟩

theorem unit_of_norm (h : LF F q ϖ) {x : oF F} (hx : ‖(x : F)‖ = 1) : IsUnit x := by
  have hne : (x : F) ≠ 0 := by intro e; simp [e] at hx
  refine IsUnit.of_mul_eq_one (⟨(x : F)⁻¹, (mem_integers_iff_norm_le_one₁₈ h).2 (by simp [hx])⟩ : oF F) ?_
  ext; simp [hne]

theorem dvd_of_norm (h : LF F q ϖ) {x y : oF F} (hy : y ≠ 0) (hn : ‖(x : F)‖ ≤ ‖(y : F)‖) : y ∣ x := by
  have hy' : (y : F) ≠ 0 := by simpa using hy
  refine ⟨⟨(x : F) / y, (mem_integers_iff_norm_le_one₁₈ h).2 ?_⟩, ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ hn (norm_nonneg _)
  · ext; simp; field_simp

theorem pi_irr (h : LF F q ϖ) : Irreducible (pi' h) := by
  have h0 := npos h
  have hnu : ¬ IsUnit (pi' h) := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have := congrArg (fun z : oF F => ‖(z : F)‖) hv
    simp only [Subring.coe_mul, norm_mul, Subring.coe_one, norm_one, pi'] at this
    have hv1 := (mem_integers_iff_norm_le_one₁₈ h).1 v.2
    nlinarith [h.lt, norm_nonneg (v : F)]
  refine ⟨hnu, ?_⟩
  intro x y hxy
  have e : ‖ϖ‖ = ‖(x : F)‖ * ‖(y : F)‖ := by
    have := congrArg (fun z : oF F => ‖(z : F)‖) hxy
    simpa [pi'] using this
  have hx1 := (mem_integers_iff_norm_le_one₁₈ h).1 x.2
  have hy1 := (mem_integers_iff_norm_le_one₁₈ h).1 y.2
  by_cases c1 : ‖(x : F)‖ = 1
  · exact Or.inl (unit_of_norm h c1)
  by_cases c2 : ‖(y : F)‖ = 1
  · exact Or.inr (unit_of_norm h c2)
  exfalso
  have l1 := h.disc _ (lt_of_le_of_ne hx1 c1)
  have l2 := h.disc _ (lt_of_le_of_ne hy1 c2)
  have : ‖ϖ‖ * ‖ϖ‖ ≥ ‖ϖ‖ := by
    calc ‖ϖ‖ = ‖(x : F)‖ * ‖(y : F)‖ := e
      _ ≤ ‖ϖ‖ * ‖ϖ‖ := mul_le_mul l1 l2 (norm_nonneg _) (norm_nonneg _)
  nlinarith [h.lt]

theorem integers_isDiscreteValuationRing₄ (h : LF F q ϖ) : IsDiscreteValuationRing (oF F) := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨pi' h, pi_irr h, ?_⟩
  intro x hx
  have hx' : (x : F) ≠ 0 := by simpa using hx
  obtain ⟨n, hn⟩ := exists_val h hx'
  have h0 := npos h
  have hn0 : 0 ≤ n := by
    by_contra hc
    push_neg at hc
    have : 1 < ‖ϖ‖ ^ n := one_lt_zpow_of_neg₀ h0 h.lt hc
    have := (mem_integers_iff_norm_le_one₁₈ h).1 x.2
    linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  have hp : (pi' h) ^ m ≠ 0 := pow_ne_zero _ (pi_irr h).ne_zero
  have hnn : ‖(((pi' h) ^ m : oF F) : F)‖ = ‖(x : F)‖ := by
    simp [pi', hn]
  exact ⟨m, associated_of_dvd_dvd (dvd_of_norm h hp hnn.ge) (dvd_of_norm h hx hnn.le)⟩

theorem frac (h : LF F q ϖ) : IsFractionRing (oF F) F := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨⟨z, (mem_integers_iff_norm_le_one₁₈ h).2 hz⟩, 1, by simp; rfl⟩
  · push_neg at hz
    have hz0 : z ≠ 0 := by intro e; simp [e] at hz; linarith
    refine ⟨1, ⟨z⁻¹, (mem_integers_iff_norm_le_one₁₈ h).2 ?_⟩, ?_⟩
    · simp only [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
    · simp only [map_one, one_div]; exact (inv_inv z).symm

section
variable {V : Type} [AddCommGroup V] [Module F V]

theorem smul_mem_lattice_of_norm_le_one (h : LF F q ϖ) {M : Submodule (oF F) V} {x : F} {m : V} (hm : m ∈ M) (hx : ‖x‖ ≤ 1) : x • m ∈ M :=
  M.smul_mem (⟨x, (mem_integers_iff_norm_le_one₁₈ h).2 hx⟩ : oF F) hm

theorem norm_uniformizer_pow_le_one (h : LF F q ϖ) (c : ℕ) : ‖ϖ ^ c‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.lt.le

theorem bdd_pt (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat (F := F) M) (v : V) : ∃ c : ℕ, ϖ ^ c • v ∈ M := by
  have hv : v ∈ Submodule.span F (M : Set V) := by rw [hM.2]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    rw [smul_add]
    refine M.add_mem ?_ ?_
    · rw [pow_add, mul_comm, mul_smul]; exact smul_mem_lattice_of_norm_le_one h hc (norm_uniformizer_pow_le_one h d)
    · rw [pow_add, mul_smul]; exact smul_mem_lattice_of_norm_le_one h hd (norm_uniformizer_pow_le_one h c)
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    obtain ⟨n, hn⟩ := exists_val h ha
    refine ⟨(-n).toNat + c, ?_⟩
    have : ϖ ^ ((-n).toNat + c) • a • x = (ϖ ^ (-n).toNat * a) • ϖ ^ c • x := by
      rw [pow_add, smul_smul, smul_smul]; congr 1; ring
    rw [this]
    refine smul_mem_lattice_of_norm_le_one h hc ?_
    rw [norm_mul, norm_pow, hn, ← zpow_natCast, ← zpow_add₀ (npos h).ne']
    calc _ ≤ ‖ϖ‖ ^ (0 : ℤ) := (zpow_le_zpow_iff_right_of_lt_one₀ (npos h) h.lt).2 (by omega)
      _ = 1 := zpow_zero _

theorem bdd (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : N.FG) :
    ∃ c : ℕ, ∀ y ∈ N, ϖ ^ c • y ∈ M := by
  obtain ⟨S, hS⟩ := hN
  choose f hf using bdd_pt h hM
  refine ⟨S.sup f, fun y hy => ?_⟩
  rw [← hS] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    have : f x ≤ S.sup f := Finset.le_sup hx
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
    rw [hd, add_comm, pow_add, mul_smul]
    exact smul_mem_lattice_of_norm_le_one h (hf x) (norm_uniformizer_pow_le_one h d)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact M.add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact M.smul_mem a hx

def box (h : LF F q ϖ) {ι : Type} (e : Module.Basis ι F V) (k : ι → ℤ) : Submodule (oF F) V where
  carrier := {y | ∀ i, ‖e.repr y i‖ ≤ ‖ϖ‖ ^ k i}
  add_mem' := by
    intro x y hx hy i
    haveI := h.ultra
    simp only [map_add, Finsupp.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) (hy i))
  zero_mem' := by intro i; simp; positivity [npos h]
  smul_mem' := by
    intro c x hx i
    have hc := (mem_integers_iff_norm_le_one₁₈ h).1 c.2
    rw [Subring.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hx i)

theorem mem_box (h : LF F q ϖ) {ι : Type} {e : Module.Basis ι F V} {k : ι → ℤ} {y : V} :
    y ∈ box h e k ↔ ∀ i, ‖e.repr y i‖ ≤ ‖ϖ‖ ^ k i := Iff.rfl

theorem norm_uniformizer_zpow_le_iff (h : LF F q ϖ) {k l : ℤ} : ‖ϖ‖ ^ l ≤ ‖ϖ‖ ^ k ↔ k ≤ l :=
  zpow_le_zpow_iff_right_of_lt_one₀ (npos h) h.lt

theorem box_le (h : LF F q ϖ) {ι : Type} {e : Module.Basis ι F V} {k l : ι → ℤ} (hkl : k ≤ l) : box h e l ≤ box h e k :=
  fun y hy i => (hy i).trans ((norm_uniformizer_zpow_le_iff h).2 (hkl i))

theorem span_eq_box (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) :
    Submodule.span (oF F) (Set.range e) = box h e 0 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩ i
    simp only [Module.Basis.repr_self, Pi.zero_apply, zpow_zero]
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  · intro y hy
    rw [← e.sum_repr y]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := hy i
    simp only [Pi.zero_apply, zpow_zero] at this
    have h2 : (⟨e.repr y i, (mem_integers_iff_norm_le_one₁₈ h).2 this⟩ : oF F) • e i ∈ Submodule.span (oF F) (Set.range e) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact h2

def toF (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat (F := F) M) {ι : Type} (b : Module.Basis ι (oF F) M) :
    Module.Basis ι F V :=
  haveI := integers_isDiscreteValuationRing₄ h
  haveI := frac h
  Module.Basis.mk (v := fun i => (b i : V))
    ((LinearIndependent.iff_fractionRing (oF F) F).1
      (b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)))
    (by
      rw [← hM.2]
      refine Submodule.span_le.2 fun x hx => ?_
      have : (⟨x, hx⟩ : M) ∈ Submodule.span (oF F) (Set.range b) := by rw [b.span_eq]; trivial
      have h3 : x ∈ (Submodule.span (oF F) (Set.range b)).map M.subtype := ⟨_, this, rfl⟩
      rw [Submodule.map_span] at h3
      have h4 : Submodule.span (oF F) (M.subtype '' Set.range b) ≤
          (Submodule.span F (Set.range fun i => (b i : V))).restrictScalars (oF F) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      exact h4 h3)

theorem toF_apply (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat (F := F) M) {ι : Type} (b : Module.Basis ι (oF F) M) (i : ι) :
    toF h hM b i = b i := by simp [toF]

theorem eq_box (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat (F := F) M) {ι : Type} [Fintype ι]
    (b : Module.Basis ι (oF F) M) : M = box h (toF h hM b) 0 := by
  rw [← span_eq_box]
  apply le_antisymm
  · intro x hx
    have : (⟨x, hx⟩ : M) ∈ Submodule.span (oF F) (Set.range b) := by rw [b.span_eq]; trivial
    have h3 : x ∈ (Submodule.span (oF F) (Set.range b)).map M.subtype := ⟨_, this, rfl⟩
    rw [Submodule.map_span] at h3
    refine (Submodule.span_le.2 ?_) h3
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨i, by simp [toF_apply]⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [toF_apply]; exact (b i).2

end

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

theorem exists_basis (h : LF F q ϖ) {M : Submodule (oF F) V} (hM : Lat (F := F) M) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (oF F) M), True := by
  haveI := integers_isDiscreteValuationRing₄ h
  haveI := frac h
  haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM.1
  haveI : Module.IsTorsionFree (oF F) V := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : (r : F) ≠ 0 := by
      intro e0
      have : r = 0 := Subtype.ext e0
      exact hr.ne_zero this
    exact smul_right_injective V hr0 hxy
  haveI : Module.Free (oF F) M := Module.free_of_finite_type_torsion_free'
  exact ⟨_, Module.finBasis (oF F) M, trivial⟩

theorem norm_unit_box (h : LF F q ϖ) {ι : Type} (e : Module.Basis ι F V) (w : ι → Fˣ) (k : ι → ℤ)
    (hk : ∀ i, ‖(w i : F)‖ = ‖ϖ‖ ^ k i) : box h (e.unitsSMul w) 0 = box h e k := by
  ext y
  simp only [mem_box, Module.Basis.repr_unitsSMul, Pi.zero_apply, zpow_zero]
  refine forall_congr' fun i => ?_
  have hw : (w i : F) ≠ 0 := (w i).ne_zero
  rw [Units.smul_def, smul_eq_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hk i, inv_mul_le_iff₀ (zpow_pos (npos h) _)]
  simp

theorem nf (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) F V) (k : Fin n → ℤ), M = box h e 0 ∧ N = box h e k := by
  haveI := integers_isDiscreteValuationRing₄ h
  haveI := frac h
  obtain ⟨n, b, -⟩ := exists_basis h hM
  obtain ⟨c, hc⟩ := bdd h hM hN.1
  obtain ⟨d, hd⟩ := bdd h hN hM.1
  have hϖc : (ϖ ^ c) ≠ 0 := pow_ne_zero _ h.ne
  let N₂ : Submodule (oF F) M :=
    { carrier := {y | (ϖ ^ c)⁻¹ • (y : V) ∈ N}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_setOf_eq, Submodule.coe_add, smul_add] at *
        exact N.add_mem hx hy
      zero_mem' := by simp
      smul_mem' := by
        intro a x hx
        simp only [Set.mem_setOf_eq, Submodule.coe_smul] at *
        rw [smul_comm]; exact N.smul_mem a hx }
  have hN₂ : ∀ y : M, y ∈ N₂ ↔ (ϖ ^ c)⁻¹ • (y : V) ∈ N := fun y => Iff.rfl
  haveI : Module.Finite (oF F) M := Module.Finite.of_basis b
  have hfr : Module.finrank (oF F) N₂ = Module.finrank (oF F) M := by
    apply le_antisymm
    · exact Submodule.finrank_le _
    ·
      let g : M →ₗ[oF F] N₂ :=
        { toFun := fun y => ⟨⟨ϖ ^ (c + d) • (y : V), by
              have := smul_mem_lattice_of_norm_le_one h y.2 (norm_uniformizer_pow_le_one h (c + d)); exact this⟩, by
              rw [hN₂]
              show (ϖ ^ c)⁻¹ • ϖ ^ (c + d) • (y : V) ∈ N
              rw [pow_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖc, one_mul]
              exact hd _ y.2⟩
          map_add' := by intro x y; ext; simp
          map_smul' := by intro a x; apply Subtype.ext; apply Subtype.ext; exact smul_comm _ _ _ }
      refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
      intro x y hxy
      have := congrArg (fun z : N₂ => ((z : M) : V)) hxy
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk] at this
      exact Subtype.ext (smul_right_injective V (pow_ne_zero _ h.ne) this)
  obtain ⟨bM, a, bN, snf⟩ := Submodule.exists_smith_normal_form_of_rank_eq b hfr
  let e := toF h hM bM
  have ha : ∀ i, ((a i : oF F) : F) ≠ 0 := by
    intro i hi
    have h0 : a i = 0 := Subtype.ext hi
    have := snf i
    rw [h0, zero_smul] at this
    exact bN.ne_zero i (Subtype.ext this)
  let w : Fin n → Fˣ := fun i => Units.mk0 _ (ha i)
  choose k hk using fun i => exists_val h (ha i)
  have hN₃ : box h (e.unitsSMul w) 0 = box h e k := norm_unit_box h e w k hk
  have he₂ : ∀ i, e.unitsSMul w i = (((bN i : N₂) : M) : V) := by
    intro i
    rw [Module.Basis.unitsSMul_apply, snf i]
    simp only [e, toF_apply, w]
    rfl
  have hspan : ∀ y : V, y ∈ box h e k ↔ ∃ z : N₂, ((z : M) : V) = y := by
    intro y
    rw [← hN₃, ← span_eq_box]
    constructor
    · intro hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact ⟨bN i, (he₂ i).symm⟩
      | zero => exact ⟨0, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨z, rfl⟩ := hx
        obtain ⟨z', rfl⟩ := hy
        exact ⟨z + z', rfl⟩
      | smul c x _ hx =>
        obtain ⟨z, rfl⟩ := hx
        exact ⟨c • z, rfl⟩
    · rintro ⟨z, rfl⟩
      have hz : z ∈ Submodule.span (oF F) (Set.range bN) := by rw [bN.span_eq]; trivial
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact Submodule.subset_span ⟨i, he₂ i⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx => exact Submodule.smul_mem _ c hx
  refine ⟨n, e, fun i => k i - c, eq_box h hM bM, ?_⟩
  ext y
  have key : y ∈ N ↔ ϖ ^ c • y ∈ box h e k := by
    rw [hspan]
    constructor
    · intro hy
      refine ⟨⟨⟨ϖ ^ c • y, hc y hy⟩, ?_⟩, rfl⟩
      rw [hN₂]
      show (ϖ ^ c)⁻¹ • ϖ ^ c • y ∈ N
      rwa [inv_smul_smul₀ hϖc]
    · rintro ⟨z, hz⟩
      have := (hN₂ z).1 z.2
      rw [hz, inv_smul_smul₀ hϖc] at this
      exact this
  rw [key, mem_box, mem_box]
  refine forall_congr' fun i => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_pow, ← zpow_natCast, zpow_sub₀ (npos h).ne',
    le_div_iff₀ (zpow_pos (npos h) _), mul_comm]

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

theorem card_res (h : LF F q ϖ) : Nat.card (oF F ⧸ Ideal.span {pi' h}) = q := by
  obtain ⟨s, hs, hi, hd, hc⟩ := h.card
  haveI := integers_isDiscreteValuationRing₄ h
  have hmem : ∀ x y : oF F, x - y ∈ Ideal.span {pi' h} ↔ ‖(x : F) - y‖ < 1 := by
    intro x y
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have := congrArg (fun z : oF F => ‖(z : F)‖) hc
      simp only [Subring.coe_mul, norm_mul, pi'] at this
      show ‖((x - y : oF F) : F)‖ < 1
      rw [this]
      have h1 := (mem_integers_iff_norm_le_one₁₈ h).1 c.2
      nlinarith [h.lt, norm_nonneg (c : F), npos h]
    · intro hlt
      refine dvd_of_norm h (pi_irr h).ne_zero ?_
      simpa [pi'] using h.disc _ hlt
  let f : s → oF F ⧸ Ideal.span {pi' h} := fun x => Ideal.Quotient.mk _ ⟨x.1, (mem_integers_iff_norm_le_one₁₈ h).2 (hi x.1 x.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have := (Ideal.Quotient.eq).1 hxy
      rw [hmem] at this
      exact Subtype.ext (hd _ x.2 _ y.2 this)
    · intro z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨y, hy, hlt⟩ := hc z ((mem_integers_iff_norm_le_one₁₈ h).1 z.2)
      refine ⟨⟨y, hy⟩, (Ideal.Quotient.eq).2 ?_⟩
      rw [hmem]
      have := norm_sub_rev (z : F) y
      simpa [this] using hlt
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [hs]

theorem one_lt_q (h : LF F q ϖ) : 1 < q := by
  obtain ⟨s, hs, hi, hd, hc⟩ := h.card
  obtain ⟨x, hx, h1⟩ := hc 0 (by simp)
  obtain ⟨y, hy, h2⟩ := hc 1 (by simp)
  haveI := h.ultra
  have hne : x ≠ y := by
    rintro rfl
    have : ‖(1 : F)‖ ≤ max ‖(1 : F) - x‖ ‖x - 0‖ := by
      have := IsUltrametricDist.norm_add_le_max ((1 : F) - x) (x - 0)
      simpa using this
    simp only [norm_one] at this
    rcases le_max_iff.1 this with h3 | h3 <;> [linarith; (rw [norm_sub_rev] at h1; linarith [norm_sub_rev x (0:F)])]
  rw [← hs]
  exact Finset.one_lt_card.2 ⟨x, hx, y, hy, hne⟩

theorem latticeIndex_eq_relIndex₃ (M N : Submodule (oF F) V) : ix M N = N.toAddSubgroup.relIndex M.toAddSubgroup := rfl

theorem latticeIndex_mul_latticeIndex {M N D : Submodule (oF F) V} (h1 : D ≤ N) (h2 : N ≤ M) : ix M N * ix N D = ix M D := by
  rw [latticeIndex_eq_relIndex₃, latticeIndex_eq_relIndex₃, latticeIndex_eq_relIndex₃, mul_comm]
  exact AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2

theorem latticeIndex_inf₂ (M N : Submodule (oF F) V) : ix M (M ⊓ N) = ix M N := by
  have : (M ⊓ N).comap M.subtype = N.comap M.subtype := by
    ext x; simp
  unfold ix; rw [this]

theorem latticeIndex_self₂ (M : Submodule (oF F) V) : ix M M = 1 := by
  rw [latticeIndex_eq_relIndex₃]; exact AddSubgroup.relIndex_self _

theorem ix_box_update_succ (h : LF F q ϖ) {ι : Type} (e : Module.Basis ι F V) (k : ι → ℤ) (i : ι) :
    ix (box h e k) (box h e (Function.update k i (k i + 1))) = q := by
  have h0 := npos h
  have hz : ϖ ^ (k i) ≠ 0 := zpow_ne_zero _ h.ne
  have hn : ∀ y : box h e k, ‖(ϖ ^ (k i))⁻¹ * e.repr y i‖ ≤ 1 := by
    intro y
    rw [norm_mul, norm_inv, norm_zpow, inv_mul_le_iff₀ (zpow_pos h0 _), mul_one]
    exact y.2 i
  let φ : box h e k →ₗ[oF F] (oF F ⧸ Ideal.span {pi' h}) :=
    (Ideal.Quotient.mkₐ (oF F) (Ideal.span {pi' h})).toLinearMap ∘ₗ
    { toFun := fun y => ⟨(ϖ ^ (k i))⁻¹ * e.repr y i, (mem_integers_iff_norm_le_one₁₈ h).2 (hn y)⟩
      map_add' := by intro x y; ext; simp [mul_add]
      map_smul' := by
        intro c x
        ext
        simp only [Submodule.coe_smul, RingHom.id_apply, Subring.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
          Subring.coe_mul]
        ring }
  have hφ : ∀ y, φ y = Ideal.Quotient.mk _ ⟨(ϖ ^ (k i))⁻¹ * e.repr y i, (mem_integers_iff_norm_le_one₁₈ h).2 (hn y)⟩ := fun y => rfl
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hz1 := (mem_integers_iff_norm_le_one₁₈ h).1 z.2
    refine ⟨⟨((z : F) * ϖ ^ (k i)) • e i, ?_⟩, ?_⟩
    · intro j
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij
        rw [smul_eq_mul, mul_one, norm_mul, norm_zpow]
        exact mul_le_of_le_one_left (zpow_pos h0 _).le hz1
      · simp; exact (zpow_pos h0 _).le
    · rw [hφ]
      congr 1
      ext
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      field_simp
  have hk : LinearMap.ker φ = (box h e (Function.update k i (k i + 1))).comap (box h e k).subtype := by
    ext y
    rw [LinearMap.mem_ker, hφ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Submodule.mem_comap]
    constructor
    · rintro ⟨c, hc⟩ j
      by_cases hj : j = i
      · subst hj
        have := congrArg (fun z : oF F => ‖(z : F)‖) hc
        simp only [Subring.coe_mul, norm_mul, pi', norm_inv, norm_zpow] at this
        rw [inv_mul_eq_iff_eq_mul₀ (zpow_pos h0 _).ne'] at this
        simp only [Submodule.subtype_apply, Function.update_self]
        rw [this, zpow_add_one₀ h0.ne']
        have h1 := (mem_integers_iff_norm_le_one₁₈ h).1 c.2
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h0.le h1) (zpow_pos h0 _).le
      · rw [Function.update_of_ne hj]; exact y.2 j
    · intro hy
      refine dvd_of_norm h (pi_irr h).ne_zero ?_
      have := hy i
      simp only [Submodule.subtype_apply, Function.update_self] at this
      simp only [pi', norm_mul, norm_inv, norm_zpow]
      rw [inv_mul_le_iff₀ (zpow_pos h0 _)]
      rwa [zpow_add_one₀ h0.ne'] at this
  unfold ix
  rw [← hk]
  exact (Nat.card_congr (φ.quotKerEquivOfSurjective hs).toEquiv).trans (card_res h)

theorem ix_box_eq_pow_of_le (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (t : ℕ) : ∀ (k l : ι → ℤ), k ≤ l →
    ∑ i, (l i - k i) = t → ix (box h e k) (box h e l) = q ^ t := by
  induction t with
  | zero =>
    intro k l hkl hs
    have : k = l := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hkl i))).1 (by simpa using hs)
      ext i
      have := this i (Finset.mem_univ _)
      omega
    subst this
    simp [latticeIndex_self₂]
  | succ t ih =>
    intro k l hkl hs
    have : ∃ i, k i < l i := by
      by_contra hc
      push_neg at hc
      have : ∑ i, (l i - k i) ≤ 0 := Finset.sum_nonpos fun i _ => by have := hc i; omega
      omega
    obtain ⟨i, hi⟩ := this
    have hm : Function.update k i (k i + 1) ≤ l := by
      intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · rw [Function.update_of_ne hj]; exact hkl j
    have hkm : k ≤ Function.update k i (k i + 1) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
    have hsum : ∑ j, (l j - Function.update k i (k i + 1) j) = t := by
      have : ∀ j, l j - Function.update k i (k i + 1) j = (l j - k j) - (if j = i then 1 else 0) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp; ring
        · simp [Function.update_of_ne hj, hj]
      simp only [this, Finset.sum_sub_distrib, hs]
      simp
    rw [← latticeIndex_mul_latticeIndex (box_le h hm) (box_le h hkm), ix_box_update_succ, ih _ _ hm hsum, pow_succ, mul_comm]

theorem box_inf (h : LF F q ϖ) {ι : Type} (e : Module.Basis ι F V) (k l : ι → ℤ) :
    box h e k ⊓ box h e l = box h e (k ⊔ l) := by
  ext y
  simp only [Submodule.mem_inf, mem_box, ← forall_and, Pi.sup_apply]
  refine forall_congr' fun i => ?_
  rw [← le_min_iff]
  rcases le_total (k i) (l i) with c | c
  · rw [sup_eq_right.2 c, min_eq_right ((norm_uniformizer_zpow_le_iff h).2 c)]
  · rw [sup_eq_left.2 c, min_eq_left ((norm_uniformizer_zpow_le_iff h).2 c)]

theorem ix_box_eq_pow_sum (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (k l : ι → ℤ) :
    ix (box h e k) (box h e l) = q ^ (∑ i, ((l i - k i) ⊔ 0)).toNat := by
  rw [← latticeIndex_inf₂, box_inf]
  refine ix_box_eq_pow_of_le h e _ _ _ le_sup_left ?_
  rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => le_sup_right)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sup_apply]
  omega

theorem chi_box (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (k l : ι → ℤ) :
    chi q (box h e k) (box h e l) = ∑ i, (l i - k i) := by
  have h1 := one_lt_q h
  unfold chi
  rw [ix_box_eq_pow_sum, ix_box_eq_pow_sum, Nat.log_pow h1, Nat.log_pow h1, Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => le_sup_right),
    Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ => le_sup_right), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  omega

theorem lat_box (h : LF F q ϖ) {ι : Type} [Fintype ι] (e : Module.Basis ι F V) (k : ι → ℤ) : Lat (F := F) (box h e k) := by
  let w : ι → Fˣ := fun i => Units.mk0 (ϖ ^ k i) (zpow_ne_zero _ h.ne)
  have hb : box h e k = Submodule.span (oF F) (Set.range (e.unitsSMul w)) := by
    rw [span_eq_box h, norm_unit_box h e w k (fun i => by simp [w])]
  refine ⟨?_, ?_⟩
  · rw [hb]; exact Submodule.fg_span (Set.finite_range _)
  · rw [eq_top_iff, ← (e.unitsSMul w).span_eq, hb]
    refine Submodule.span_mono ?_
    exact fun x hx => Submodule.subset_span hx

theorem lat_inf (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    Lat (F := F) (M ⊓ N) := by
  obtain ⟨n, e, k, rfl, rfl⟩ := nf h hM hN
  rw [box_inf]; exact lat_box h e _

theorem lat_sup {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    Lat (F := F) (M ⊔ N) := by
  refine ⟨hM.1.sup hN.1, ?_⟩
  rw [eq_top_iff, ← hM.2]
  exact Submodule.span_mono (fun x hx => (le_sup_left : M ≤ M ⊔ N) hx)

theorem latticeIndex_pow (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    ix M N = q ^ Nat.log q (ix M N) := by
  obtain ⟨n, e, k, rfl, rfl⟩ := nf h hM hN
  rw [ix_box_eq_pow_sum, Nat.log_pow (one_lt_q h)]

theorem latticeIndex_pos₃ (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) : 0 < ix M N := by
  rw [latticeIndex_pow h hM hN]; exact pow_pos (by have := one_lt_q h; omega) _

theorem log_mul (h : LF F q ϖ) {M N D : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hD : Lat (F := F) D)
    (h1 : D ≤ N) (h2 : N ≤ M) : Nat.log q (ix M D) = Nat.log q (ix M N) + Nat.log q (ix N D) := by
  rw [← latticeIndex_mul_latticeIndex h1 h2]
  conv_lhs => rw [latticeIndex_pow h hM hN, latticeIndex_pow h hN hD, ← pow_add, Nat.log_pow (one_lt_q h)]

theorem chi_sub (h : LF F q ϖ) {M N D : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hD : Lat (F := F) D)
    (h1 : D ≤ M) (h2 : D ≤ N) : chi q M N = (Nat.log q (ix M D) : ℤ) - Nat.log q (ix N D) := by
  have hI := lat_inf h hM hN
  have e1 := log_mul h hM hI hD (le_inf h1 h2) inf_le_left
  rw [latticeIndex_inf₂] at e1
  have e3 : ix N (M ⊓ N) = ix N M := by rw [inf_comm, latticeIndex_inf₂]
  have e4 := log_mul h hN hI hD (le_inf h1 h2) inf_le_right
  rw [e3] at e4
  unfold chi
  omega

theorem chi_add (h : LF F q ϖ) {M N P : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hP : Lat (F := F) P) :
    chi q M N + chi q N P = chi q M P := by
  have hD := lat_inf h (lat_inf h hM hN) hP
  rw [chi_sub h hM hN hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right),
    chi_sub h hN hP hD (inf_le_left.trans inf_le_right) inf_le_right, chi_sub h hM hP hD (inf_le_left.trans inf_le_left) inf_le_right]
  ring

theorem chi_self (M : Submodule (oF F) V) : chi q M M = 0 := by simp [chi]

theorem chi_le (h : LF F q ϖ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (hle : N ≤ M) :
    chi q M N = Nat.log q (ix M N) := by
  rw [chi_sub h hM hN hN hle le_rfl, latticeIndex_self₂]; simp

end UnitaryTraceFormula.IntegralClosureIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IntegralClosureIndex
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F}
variable {V : Type} [AddCommGroup V] [Module F V]

structure IsNondegenerateSymmetricForm (β : V → V → F) : Prop where
  fd : FiniteDimensional F V
  ex : ∃ B : LinearMap.BilinForm F V, (∀ x y, B x y = β x y) ∧ B.Nondegenerate ∧ ∀ x y, B x y = B y x

theorem sum_int (h : LF F q ϖ) {ι : Type} [Fintype ι] (f : ι → F) (hf : ∀ i, ‖f i‖ ≤ 1) : ‖∑ i, f i‖ ≤ 1 :=
  (mem_integers_iff_norm_le_one₁₈ h).1 (Subring.sum_mem _ fun i _ => (mem_integers_iff_norm_le_one₁₈ h).2 (hf i))

theorem key_box (h : LF F q ϖ) {ι : Type} [Fintype ι] {β : V → V → F} (B : LinearMap.BilinForm F V)
    (hB : ∀ x y, B x y = β x y) (e d : Module.Basis ι F V) (hed : ∀ i j, B (e i) (d j) = if i = j then 1 else 0)
    (k : ι → ℤ) (y : V) : (∀ x ∈ box h e k, ‖β x y‖ ≤ 1) ↔ y ∈ box h d (-k) := by
    have h0 := npos h
    have hy : ∀ i, B (e i) y = d.repr y i := by
      intro i
      have : B (e i) y = B (e i) (∑ j, d.repr y j • d j) := by rw [d.sum_repr]
      rw [this]
      simp only [map_sum, map_smul, hed, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    constructor
    · intro hx i
      have h1 : ϖ ^ k i • e i ∈ box h e k := by
        intro j
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
        split_ifs with hij
        · subst hij; simp
        · simp; exact (zpow_pos h0 _).le
      have := hx _ h1
      rw [← hB, map_smul, LinearMap.smul_apply, hy, smul_eq_mul, norm_mul, norm_zpow] at this
      simp only [Pi.neg_apply, zpow_neg]
      rw [← one_div, le_div_iff₀' (zpow_pos h0 _)]
      exact this
    · intro hy' x hx
      rw [← hB]
      have : B x y = ∑ i, e.repr x i * d.repr y i := by
        have h3 : B x = B (∑ i, e.repr x i • e i) := by rw [e.sum_repr]
        rw [h3]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hy, smul_eq_mul]
      rw [this]
      refine sum_int h _ fun i => ?_
      rw [norm_mul]
      calc _ ≤ ‖ϖ‖ ^ k i * ‖ϖ‖ ^ (-k) i := mul_le_mul (hx i) (hy' i) (norm_nonneg _) (zpow_pos h0 _).le
        _ = 1 := by simp [zpow_neg, (zpow_pos h0 (k i)).ne']

theorem perp_box_of (h : LF F q ϖ) {ι : Type} [Fintype ι] {β : V → V → F} (B : LinearMap.BilinForm F V)
    (hB : ∀ x y, B x y = β x y) (e d : Module.Basis ι F V) (hed : ∀ i j, B (e i) (d j) = if i = j then 1 else 0)
    (k : ι → ℤ) : perp β (box h e k) = box h d (-k) := by
  unfold perp
  have : {y | ∀ x ∈ box h e k, ‖β x y‖ ≤ 1} = (box h d (-k) : Set V) := by
    ext y; exact key_box h B hB e d hed k y
  rw [this, Submodule.span_eq]

theorem exists_dual {β' : V → V → F} (hβ : IsNondegenerateSymmetricForm β') {ι : Type} [Fintype ι] (e : Module.Basis ι F V) :
    ∃ (B : LinearMap.BilinForm F V) (d : Module.Basis ι F V), (∀ x y, B x y = β' x y) ∧ (∀ x y, B x y = B y x) ∧
      ∀ i j, B (e i) (d j) = if i = j then 1 else 0 := by
  obtain ⟨B, hB, hn, hs⟩ := hβ.ex
  haveI := hβ.fd
  refine ⟨B, B.dualBasis hn e, hB, hs, fun i j => ?_⟩
  rw [hs, LinearMap.BilinForm.apply_dualBasis_left]

theorem perp_box (h : LF F q ϖ) {ι : Type} [Fintype ι] {β : V → V → F} (hβ : IsNondegenerateSymmetricForm β) (e : Module.Basis ι F V) :
    ∃ d : Module.Basis ι F V, (∀ k, perp β (box h e k) = box h d (-k)) ∧ ∀ k, perp β (box h d k) = box h e (-k) := by
  obtain ⟨B, d, hB, hs, hd⟩ := exists_dual hβ e
  refine ⟨d, fun k => perp_box_of h B hB e d hd k, fun k => perp_box_of h B hB d e (fun i j => ?_) k⟩
  rw [hs, hd]; simp [eq_comm]

theorem lat_perp (h : LF F q ϖ) {β : V → V → F} (hβ : IsNondegenerateSymmetricForm β) {M : Submodule (oF F) V} (hM : Lat (F := F) M) :
    Lat (F := F) (perp β M) := by
  obtain ⟨n, e, k, rfl, -⟩ := nf h hM hM
  obtain ⟨d, h1, -⟩ := perp_box h hβ e
  rw [h1]; exact lat_box h d _

theorem perp_perp (h : LF F q ϖ) {β : V → V → F} (hβ : IsNondegenerateSymmetricForm β) {M : Submodule (oF F) V} (hM : Lat (F := F) M) :
    perp β (perp β M) = M := by
  obtain ⟨n, e, k, rfl, -⟩ := nf h hM hM
  obtain ⟨d, h1, h2⟩ := perp_box h hβ e
  rw [h1, h2]; simp

theorem mem_perp (h : LF F q ϖ) {β : V → V → F} (hβ : IsNondegenerateSymmetricForm β) {M : Submodule (oF F) V} (hM : Lat (F := F) M) {y : V} :
    y ∈ perp β M ↔ ∀ x ∈ M, ‖β x y‖ ≤ 1 := by
  obtain ⟨n, e, k, rfl, -⟩ := nf h hM hM
  obtain ⟨B, d, hB, hs, hd⟩ := exists_dual hβ e
  rw [perp_box_of h B hB e d hd, key_box h B hB e d hd]

theorem chi_perp (h : LF F q ϖ) {β : V → V → F} (hβ : IsNondegenerateSymmetricForm β) {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    chi q (perp β M) (perp β N) = chi q N M := by
  obtain ⟨n, e, k, rfl, rfl⟩ := nf h hM hN
  obtain ⟨d, h1, -⟩ := perp_box h hβ e
  rw [h1, h1, chi_box, chi_box]
  simp

end UnitaryTraceFormula.IntegralClosureIndex
end
end
