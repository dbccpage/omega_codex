import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.LastRowPivot

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaCompactSets
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem t2 (B : AdeleComponentProperties k) : T2Space (Ad k) :=
  T2Space.of_injective_continuous (f := fun x : Ad k => (pinf x, fun v : Pl k => pv v x))
    (fun x y h => B.ext x y (congrArg Prod.fst h) fun v => congrFun (congrArg Prod.snd h) v)
    (B.cont.1.prodMk (continuous_pi fun v => (B.cont.2.2 v).1))

def mkU {R : Type} [Ring R] (p : R × R) : Rˣ := if h : p.1 * p.2 = 1 ∧ p.2 * p.1 = 1 then ⟨p.1, p.2, h.1, h.2⟩ else 1

theorem mkUnit_val_inv {R : Type} [Ring R] (p : R × R) (h : p.1 * p.2 = 1 ∧ p.2 * p.1 = 1) : (mkU p).val = p.1 ∧ (mkU p).inv = p.2 := by
  unfold mkU; rw [dif_pos h]; exact ⟨rfl, rfl⟩

theorem cpt (B : AdeleComponentProperties k) (hb : St_box) {n : ℕ} (C : ℝ) : IsCompact (BoundedEntriesSet₂ C : Set (G k n)) := by
  have := t2 B
  let Bx : Set (Matrix (Fin n) (Fin n) (Ad k)) := Set.univ.pi fun _ => Set.univ.pi fun _ => box C
  have hBx : IsCompact Bx := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hb k C
  let K : Set (Matrix (Fin n) (Fin n) (Ad k) × Matrix (Fin n) (Fin n) (Ad k)) :=
    (Bx ×ˢ Bx) ∩ {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1}
  have hK : IsCompact K := ((hBx.prod hBx).inter_right (isClosed_eq (continuous_fst.matrix_mul continuous_snd)
    continuous_const)).inter_right (isClosed_eq (continuous_snd.matrix_mul continuous_fst) continuous_const)
  have hf : ContinuousOn mkU K := by
    rw [continuousOn_iff_continuous_domRestrict, Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have e : (Units.val ∘ K.domRestrict mkU) = fun x : K => x.1.1 :=
        funext fun x => (mkUnit_val_inv x.1 ⟨x.2.1.2, x.2.2⟩).1
      rw [e]; exact continuous_subtype_val.fst
    · have e : (fun x : K => ((K.domRestrict mkU x)⁻¹ : G k n).val) = fun x : K => x.1.2 :=
        funext fun x => (mkUnit_val_inv x.1 ⟨x.2.1.2, x.2.2⟩).2
      rw [e]; exact continuous_subtype_val.snd
  have e : (BoundedEntriesSet₂ C : Set (G k n)) = mkU '' K := by
    ext o; constructor
    · intro h
      exact ⟨(o.val, o.inv), ⟨⟨⟨fun a _ b _ => (h a b).1, fun a _ b _ => (h a b).2⟩, o.val_inv⟩, o.inv_val⟩,
        Units.ext (mkUnit_val_inv (o.val, o.inv) ⟨o.val_inv, o.inv_val⟩).1⟩
    · rintro ⟨p, ⟨⟨⟨h1, h2⟩, e1⟩, e2⟩, rfl⟩ a b
      have := mkUnit_val_inv p ⟨e1, e2⟩
      show (mkU p).val a b ∈ box C ∧ (mkU p).inv a b ∈ box C
      rw [this.1, this.2]
      exact ⟨h1 a (Set.mem_univ a) b (Set.mem_univ b), h2 a (Set.mem_univ a) b (Set.mem_univ b)⟩
  rw [e]; exact hK.image_of_continuousOn hf

theorem box_mul {x y : Ad k} {C C' : ℝ} (hx : x ∈ box C) (hy : y ∈ box C') : x * y ∈ box (C * C') :=
  ⟨by rw [map_mul]; exact (norm_mul_le _ _).trans (mul_le_mul hx.1 hy.1 (norm_nonneg _) ((norm_nonneg _).trans hx.1)),
    fun v => by rw [map_mul, norm_mul]; exact mul_le_one₀ (hx.2 v) (norm_nonneg _) (hy.2 v)⟩

theorem box_sum (B : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → Ad k) {c : ℝ} (h : ∀ i ∈ s, f i ∈ box c) :
    ∑ i ∈ s, f i ∈ box (s.card * c) := by
  refine ⟨?_, fun v => ?_⟩
  · rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun i hi => (h i hi).1).trans_eq (by rw [nsmul_eq_mul]))
  · rw [map_sum]
    have key : ∀ s : Finset ι, (∀ i ∈ s, ‖pv v (f i)‖ ≤ 1) → ‖∑ i ∈ s, pv v (f i)‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro h
        rw [Finset.sum_insert ha]
        exact ((B.nrm v _).2.2 _).2.trans (max_le (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    exact key s fun i hi => (h i hi).2 v

theorem inv_mem_and_mul_mem_boundedSet (B : AdeleComponentProperties k) {n : ℕ} (C C' : ℝ) :
    ∀ a ∈ (BoundedEntriesSet₂ C : Set (G k n)), a⁻¹ ∈ BoundedEntriesSet₂ C ∧ ∀ b ∈ BoundedEntriesSet₂ C', a * b ∈ BoundedEntriesSet₂ (n * C * C') := by
  intro a ha
  refine ⟨fun i j => ⟨(ha i j).2, (ha i j).1⟩, fun b hb i j => ⟨?_, ?_⟩⟩
  · show (a.val * b.val) i j ∈ box (n * C * C')
    rw [mul_apply]
    have := box_sum B Finset.univ _ (fun l _ => box_mul (ha i l).1 (hb l j).1)
    rwa [Finset.card_univ, Fintype.card_fin, ← mul_assoc] at this
  · show (b.inv * a.inv) i j ∈ box (n * C * C')
    rw [mul_apply]
    have := box_sum B Finset.univ _ (fun l _ => box_mul (hb i l).2 (ha l j).2)
    rwa [Finset.card_univ, Fintype.card_fin, mul_comm C' C, ← mul_assoc] at this

theorem boundedSet_mem_nhds_one (B : AdeleComponentProperties k) {n : ℕ} : (BoundedEntriesSet₂ 2 : Set (G k n)) ∈ 𝓝 1 := by
  have hb : ∀ x : Ad k, x = 0 ∨ x = 1 → box 2 ∈ 𝓝 x := by
    intro x hx
    have h1 : ‖pinf x‖ < 2 := by
      have : ‖pinf x‖ ≤ 1 := (norm_iff x zero_le_one).2
        ⟨fun w => by rcases hx with rfl | rfl <;> simp, fun w => by rcases hx with rfl | rfl <;> simp⟩
      linarith
    have h2 : IsIntegralAdele₂ x := fun v => by rcases hx with rfl | rfl <;> simp
    exact Filter.mem_of_superset (Filter.inter_mem ((isOpen_lt (continuous_norm.comp B.cont.1) continuous_const).mem_nhds h1)
      (B.opn.isOpen.mem_nhds h2)) fun y hy => ⟨le_of_lt hy.1, hy.2⟩
  have e : ∀ a b : Fin n, (1 : Matrix (Fin n) (Fin n) (Ad k)) a b = 0 ∨ (1 : Matrix (Fin n) (Fin n) (Ad k)) a b = 1 :=
    fun a b => by rw [one_apply]; split_ifs <;> simp
  have h0 : Continuous fun o : G k n => o.val := Units.continuous_val
  have h0' : Continuous fun o : G k n => o.inv := Units.continuous_coe_inv
  have cv : ∀ a b, Continuous fun o : G k n => o.val a b :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp h0)
  have ci : ∀ a b, Continuous fun o : G k n => o.inv a b :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp h0')
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (cv a b).continuousAt.preimage_mem_nhds (hb _ (e a b)),
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b =>
      (ci a b).continuousAt.preimage_mem_nhds (hb _ (e a b))] with o h1 h2
  exact fun a b => ⟨h1 a b, h2 a b⟩

theorem localComponent_mem_integralGL_of_boundedSet {n : ℕ} (Cm : AdelicGLComponentProperties k n) (C : ℝ) : ∀ a ∈ (BoundedEntriesSet₂ C : Set (G k n)), ∀ v, gv v a ∈ KO v n :=
  fun a h v => (Cm.ko v _).2 fun i j => ⟨(h i j).1.2 v, (h i j).2.2 v⟩

theorem lnd_continuous_map_mul_and_rat_eq_zero (L : IdeleLogNormProperties k) {n : ℕ} : Continuous (lnd : G k n → ℝ) ∧ (∀ g h : G k n, lnd (g * h) = lnd g + lnd h) ∧
    ∀ γ, lnd (rat γ : G k n) = 0 := by
  have hd : Continuous (GeneralLinearGroup.det : G k n → (Ad k)ˣ) :=
    Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩
  refine ⟨L.cont.comp hd, fun g h => ?_, fun γ => ?_⟩
  · unfold lnd; rw [map_mul, L.mul]
  · unfold lnd
    have : GeneralLinearGroup.det (rat γ : G k n) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) :=
      Units.ext (RingHom.map_det _ _).symm
    rw [this, L.rat]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → St_mat → ReductionTheoryDef3 := by
  intro hB hb hC hL _ k _ _ n
  exact ⟨fun C => cpt (hB k) hb C, fun C C' => inv_mem_and_mul_mem_boundedSet (hB k) C C', boundedSet_mem_nhds_one (hB k), fun C => localComponent_mem_integralGL_of_boundedSet (hC k n) C,
    lnd_continuous_map_mul_and_rat_eq_zero (hL k), exists_lastRow_eq_idele_smul_lastRow (hB k)⟩

end GeneralLinearForms.Proofs₂.IwasawaCompactSets
