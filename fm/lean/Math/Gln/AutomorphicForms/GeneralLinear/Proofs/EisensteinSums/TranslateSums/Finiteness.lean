import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.EntryBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastEntryBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec components_partAway)
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (map_up)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : GL (Fin n) R} (hg : Uni g) : Uni (GeneralLinearGroup.map f g) :=
  fun a b hab => by
    show f (g.val a b) = _
    rw [hg a b hab]; split_ifs <;> simp

theorem up_bd (hm : St_mat) (τ : GL (Fin m) (EE k)) {B : ℝ} (h1 : ‖τ.val‖ ≤ B) (h2 : ‖(1 : EE k)‖ ≤ B) (i j : Fin (m + 1)) :
    ‖(up m.le_succ τ).val i j‖ ≤ B := by
  rw [((hm (EE k) (m + 1)).up m m.le_succ τ).2.2.2.2 i j]
  split_ifs
  · exact (entry_le _ _ _).trans h1
  · exact h2
  · rw [norm_zero]; exact (norm_nonneg _).trans h2

theorem core (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hc' : AdelicGLComponentProperties k (m + 1)) (hm : St_mat) {c : k} {S : Finset (Pl k)} {r : ℕ} {ε : ℝ}
    {ν : Measure (GL (Fin (m + 1)) (EE k))} {β κ a} {M₀ : (Ad k)ˣ} {μ : G k (m + 1) →₀ ℂ} {M : (Ad k)ˣ} {U : Set (G k (m + 1))} (e2 : ε ≤ 1 / 2)
    (KD : ArchimedeanKernelData c r ε ν β κ a) (CD : UnipotentCutoffData c S M₀ 0 m μ M U) {x : G k (m + 1)} (hx : IsTrivialAtInfinityAndOn S x) {Md : (Ad k)ˣ} (iM : IsIntegralAdele₂ Md.val)
    (hM : ∀ j, IsIntegralAdele₂ (Md.val * x.val (Fin.last m) j)) (h : G k m) (hA : eA c S a U h ≠ 0) (hd : Dom (up m.le_succ (cO S h) * x)) :
    ∃ (u : G k (m + 1)) (t : Fin (m + 1) → (Ad k)ˣ) (o : G k (m + 1)), Uni u ∧
      o ∈ BoundedEntriesSet₂ (1 / 2 + 2 * ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + ‖(1 : EE k)‖) ∧
      (∀ i, IsIntegralAdele₂ (Md.val * (rt t i).val) ∧ ‖pinf (rt t i).val‖ ≤ 1 / 2 + 2 * ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ + ‖(1 : EE k)‖) ∧
      up m.le_succ h * x = u * dg t * o := by
  have M1 := hm (Ad k) (m + 1)
  have N0 : 0 ≤ ‖(1 : Matrix (Fin m) (Fin m) (EE k))‖ := norm_nonneg _
  have E0 : 0 ≤ ‖(1 : EE k)‖ := norm_nonneg _
  have hA' : a (glInfiniteComponent h) * aS c U (cS S h) ≠ 0 := hA
  obtain ⟨ui, σ, _, hu, hσ, ei, -, -⟩ := KD.loc (glInfiniteComponent h) (left_ne_zero_of_mul hA')
  have ex : ∃ b, ∃ η ∈ U, Uni b ∧ up m.le_succ (cS S h) = b * η := by
    by_contra e; exact right_ne_zero_of_mul hA' (by rw [aS, dif_neg e])
  obtain ⟨b, η, hη, ub, eb⟩ := ex
  obtain ⟨y', t', κ', uy, κ0, κK, t0, eq, it⟩ := hd
  have nη := (CD.near η hη).1
  obtain ⟨u, u0, u1⟩ := hc'.ex (up m.le_succ ui) (fun v => if v ∈ S then gv v b else gv v y')
    (((hc'.ae b).and (hc'.ae y')).mono fun v hv => by split_ifs; exacts [hv.1, hv.2])
  obtain ⟨o, o0, o1⟩ := hc'.ex (up m.le_succ σ) (fun v => if v ∈ S then gv v η else gv v κ')
    (Eventually.of_forall fun v => by split_ifs; exacts [(nη.2.2 v).1, κK v])
  have tx : ∀ i, ∃ t : (Ad k)ˣ, Units.map pinf.toMonoidHom t = 1 ∧
      ∀ v, Units.map (pv v).toMonoidHom t = if v ∈ S then 1 else Units.map (pv v).toMonoidHom (t' i) := fun i =>
    exists_idele_of_local_units hb _ (((hb.ae (t' i).val).and (hb.ae ((t' i)⁻¹).val)).mono fun v hv => by
      split_ifs
      · simp
      · exact ⟨hv.1, by rw [← map_inv]; exact hv.2⟩)
  choose t tp tv using tx
  have ko : ∀ v, gv v o ∈ KO v (m + 1) := fun v => by rw [o1]; split_ifs; exacts [(nη.2.2 v).1, κK v]
  have gd : ∀ v, gv v (dg t : G k (m + 1)) = dg fun i => Units.map (pv v).toMonoidHom (t i) := fun v => (M1.map _ (pv v)).2.2.1 t
  have gd' : ∀ v, gv v (dg t' : G k (m + 1)) = dg fun i => Units.map (pv v).toMonoidHom (t' i) := fun v => (M1.map _ (pv v)).2.2.1 t'
  have gi : glInfiniteComponent (dg t : G k (m + 1)) = 1 := by
    have : glInfiniteComponent (dg t : G k (m + 1)) = dg fun i => Units.map pinf.toMonoidHom (t i) := (M1.map _ pinf).2.2.1 t
    rw [this]; simp only [tp]; exact diagonal_one₂
  have gu : ∀ (v : Pl k) (z : G k m), gv v (up m.le_succ z) = up m.le_succ (gv v z) := fun v z => map_up _ _ _
  have gu' : ∀ z : G k m, glInfiniteComponent (up m.le_succ z) = up m.le_succ (glInfiniteComponent z) := fun z => map_up _ _ _
  refine ⟨u, t, o, fun i j hij => ?_, fun i j => ⟨⟨?_, fun v => ((hc'.ko v _).1 (ko v) i j).1⟩, ⟨?_, fun v => ((hc'.ko v _).1 (ko v) i j).2⟩⟩,
    fun i => ⟨fun v => ?_, ?_⟩, ?_⟩
  · refine hb.ext _ _ ?_ fun w => ?_
    · have : pinf (u.val i j) = (glInfiniteComponent u).val i j := rfl
      have U1 : Uni (up m.le_succ ui) := ((hm (EE k) (m + 1)).z0 _).2.1.2
        (((hm (EE k) (m + 1)).up m m.le_succ ui).2.2.1 0 (((hm (EE k) m).z0 ui).2.1.1 hu))
      rw [this, u0, U1 i j hij]
      split_ifs <;> simp
    · have : pv w (u.val i j) = (gv w u).val i j := rfl
      have U2 : Uni (gv w u) := by rw [u1]; split_ifs; exacts [uni_map _ ub, uni_map _ uy]
      rw [this, U2 i j hij]
      split_ifs <;> simp
  · have : pinf (o.val i j) = (glInfiniteComponent o).val i j := rfl
    rw [this, o0]
    exact up_bd hm σ (by have := val_bd σ (hσ.trans e2); linarith) (by linarith) i j
  · have : pinf (o.inv i j) = (glInfiniteComponent o⁻¹).val i j := rfl
    rw [this, map_inv, o0, ← map_inv]
    exact up_bd hm σ⁻¹ (by have := inv_bd σ (hσ.trans e2); linarith) (by linarith) i j
  · have e : pv v (Md.val * (rt t i).val) = pv v Md.val * (rt (fun j => Units.map (pv v).toMonoidHom (t j)) i).val := by
      rw [map_mul, ← map_root₃]; rfl
    rw [e]
    simp only [tv]
    by_cases hv : v ∈ S
    · simp only [if_pos hv, root_one₂, Units.val_one, mul_one]; exact iM v
    · simp only [if_neg hv]
      rw [← map_root₃]
      show ‖pv v Md.val * pv v (rt t' i).val‖ ≤ 1
      by_cases hi : i.val + 1 < m + 1
      · rw [norm_mul]; exact mul_le_one₀ (iM v) (norm_nonneg _) (it i hi v)
      · have il : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        have rl : rt t' i = t' (Fin.last m) := by rw [rt, dif_neg hi, inv_one, mul_one, il]
        rw [rl, last_entry (up m.le_succ (cO S h)) x y' κ' t' (fun j => by
          rw [(M1.up m m.le_succ _).2.2.2.2 (Fin.last m) j, dif_neg (by simp)]) uy eq, ← map_mul, Finset.mul_sum, map_sum]
        refine norm_sum_le_of_entry_bound hb v _ _ 1 zero_le_one fun j _ => ?_
        rw [← mul_assoc, map_mul, norm_mul]
        exact mul_le_one₀ (hM j v) (norm_nonneg _) ((hc'.ko v _).1 (κK v) j (Fin.last m)).2
  · have e : pinf (rt t i).val = (Units.map pinf.toMonoidHom (rt t i)).val := rfl
    rw [e, map_root₃]
    simp only [tp, root_one₂, Units.val_one]
    linarith
  · refine hc'.ext _ _ ?_ fun v => ?_
    · rw [map_mul, map_mul, map_mul, gu', hx.1, u0, o0, gi, ei, map_mul, mul_one, mul_one]
    · rw [map_mul, map_mul, map_mul, gu, u1, o1, gd]
      simp only [tv]
      by_cases hv : v ∈ S
      · simp only [if_pos hv]
        have := congrArg (gv v) eb
        rw [gu, (cS_spec hc S h).2, if_pos hv, map_mul] at this
        rw [hx.2 v hv, diagonal_one₂, mul_one, mul_one, this]
      · simp only [if_neg hv]
        have := congrArg (gv v) eq
        rw [map_mul, gu, (components_partAway hc S h).2, if_neg hv, map_mul, map_mul, gd'] at this
        exact this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → St_fin → CutoffVectorFiniteExpansion := by
  intro hb _ hc _ hm _ hfin k _ _ _ m c S r ε ν β κ a M₀ μ M U e2 KD CD x hx
  obtain ⟨Md, iM, hM⟩ := mod_ex (hb k) (fun j => x.val (Fin.last m) j)
  exact (hfin k m _ Md x).subset fun γ hγ => core (hb k) (hc k m) (hc k (m + 1)) hm e2 KD CD hx iM hM (rat γ.out) hγ.1 hγ.2

end GeneralLinearForms.Proofs₂.LastEntryBound
