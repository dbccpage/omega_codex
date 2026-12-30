import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.KroneckerProducts
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.GlobalBlocks
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InductionCyclicSection
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac AutomorphicComparison AutomorphicRepresentationsGL.Lc
open UnitaryLift.BlockParabolicSections (mu OppositeUnipotentRadical₂ mem_blockParabolic_of_leviComponent exists_leviComponent_of_mem_blockParabolic eq_one_of_mem_parabolic_inter fac leviBlock_mem_principalCongruenceSubgroup exists_conj generalLinearDatum_torus_eq levi_lev)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {ρ : ∀ i, Rp (GLv (β.B i) v)}

variable (ρ) in
abbrev BlockTensorSpace := ⨂[ℂ] i, (ρ i).Y
variable (β) in
abbrev LocalBlockLevi := ∀ i, GL (β.B i) (Fv F v)
variable (ρ) in
def Eqv (φ : GL (Fin n) (Fv F v) → BlockTensorSpace ρ) : Prop := ∀ l p g, β.HasLeviComponent l p → φ (p * g) = act β ρ 0 l (φ g)
variable (β) in
def Sup {X : Type} [Zero X] (φ : GL (Fin n) (Fv F v) → X) : Prop :=
  ∀ g, φ g ≠ 0 → ∃ l p u, β.HasLeviComponent l p ∧ u ∈ OppositeUnipotentRadical₂ β ∧ g = p * u
theorem eqv_of_mem {φ} (h : φ ∈ ParabolicInducedSpace β ρ 0) : Eqv ρ φ := (mem_I.1 h).2
theorem act_K {l : LocalBlockLevi (v := v) β} (h : ∀ i, l i ∈ IntegralGLSubgroup v (β.B i)) (y : BlockTensorSpace ρ) :
    act β ρ 0 l y = (PiTensorProduct.map fun i => (ρ i).π (l i)) y := by
  simp [AutomorphicRepresentationsGL.Lc.act, fun i => norm_det_integralGLSubgroup (h i)]
theorem uniq {φ} (he : Eqv ρ φ) (hs : Sup β φ) (h0 : ∀ u ∈ OppositeUnipotentRadical₂ β, φ u = 0) : φ = 0 := funext fun g => by
  by_contra h
  obtain ⟨l, p, u, hl, hu, rfl⟩ := hs g h
  exact h (by rw [he l p u hl, h0 u hu, map_zero]; rfl)
open Classical in
theorem resK {φ : GL (Fin n) (Fv F v) → BlockTensorSpace ρ} {m : ℕ} (hm : 0 < m) (he : Eqv ρ φ)
    (hK : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ)
    (hs : ∀ g, φ g ≠ 0 → ∃ l p j, β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j) :
    Sup β φ ∧ ∀ u ∈ OppositeUnipotentRadical₂ β, φ u = if u ∈ PrincipalCongruenceSubgroupGL v (Fin n) m then φ 1 else 0 := by
  classical
  refine ⟨fun g hg => ?_, fun u hu => ?_⟩
  · obtain ⟨l, p, j, hl, hj, rfl⟩ := hs g hg
    obtain ⟨l', p', u, hl', -, hu, -, rfl⟩ := fac (β := β) hm hj
    exact ⟨l * l', p * p', u, hl.mul hl', hu, by rw [mul_assoc]⟩
  · split_ifs with h
    · simpa [rt] using congrFun (hK u h) 1
    · by_contra h'
      obtain ⟨l, p, j, hl, hj, e⟩ := hs u h'
      obtain ⟨l', p', u', hl', -, hu', hu'', rfl⟩ := fac (β := β) hm hj
      have : p * p' = 1 := eq_one_of_mem_parabolic_inter (hl.mul hl') (by
        have : p * p' = u * u'⁻¹ := by rw [e]; group
        rw [this]; exact mul_mem hu (inv_mem hu'))
      exact h (by rw [e, ← mul_assoc, this, one_mul]; exact hu'')

variable (ρ) in
open Classical in
def f0 (m : ℕ) (w : BlockTensorSpace ρ) (g : GL (Fin n) (Fv F v)) : BlockTensorSpace ρ :=
  if h : ∃ l p j, β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j then act β ρ 0 h.choose w
  else 0
variable {m : ℕ} {w : BlockTensorSpace ρ}
theorem f0_key (hw : ∀ l : LocalBlockLevi (v := v) β, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (β.B i) m) → act β ρ 0 l w = w) {l q j}
    (hl : β.HasLeviComponent l q) (hj : j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) : f0 ρ m w (q * j) = act β ρ 0 l w := by
  have h : ∃ l p j', β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ q * j = p * j' := ⟨l, q, j, hl, hj, rfl⟩
  rw [f0, dif_pos h]
  obtain ⟨p', j', hl', hj', e⟩ := h.choose_spec
  have hk : q⁻¹ * p' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
    have : q⁻¹ * p' = j * j'⁻¹ := by
      rw [show p' = q * j * j'⁻¹ by rw [e, mul_inv_cancel_right]]; group
    rw [this]; exact mul_mem hj (inv_mem hj')
  have hK := leviBlock_mem_principalCongruenceSubgroup (hl.inv.mul hl') hk
  calc act β ρ 0 h.choose w
      = act β ρ 0 (l * (l⁻¹ * h.choose)) w := by rw [mul_inv_cancel_left]
    _ = _ := by rw [act_mul, hw _ hK]
theorem f0_one (hw : ∀ l : LocalBlockLevi (v := v) β, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (β.B i) m) → act β ρ 0 l w = w) :
    f0 ρ m w 1 = w := by
  have := f0_key hw (Blocks.HasLeviComponent.one (β := β)) (one_mem (PrincipalCongruenceSubgroupGL v (Fin n) m))
  rw [mul_one] at this
  rw [this]; exact act_one _ _ _ _
theorem f0_fix (hw : ∀ l : LocalBlockLevi β, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (β.B i) m) → act β ρ 0 l w = w) :
    ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j (f0 ρ m w) = f0 ρ m w := fun j hj => funext fun g => by
  show f0 _ m w (g * j) = _
  by_cases h : ∃ l p j', β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j'
  · obtain ⟨l, p, j', hl, hj', rfl⟩ := h
    rw [mul_assoc, f0_key hw hl (mul_mem hj' hj), f0_key hw hl hj']
  · have h' : ¬ ∃ l p j', β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g * j = p * j' :=
      fun ⟨l, p, j', hl, hj', e⟩ =>
        h ⟨l, p, j' * j⁻¹, hl, mul_mem hj' (inv_mem hj), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
    simp only [f0, dif_neg h, dif_neg h']
theorem f0_supp (g) (h : f0 ρ m w g ≠ 0) :
    ∃ l p j, β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j := by
  by_contra h'
  exact h (by simp only [f0, dif_neg h'])
theorem f0_mem (hw : ∀ l : LocalBlockLevi (v := v) β, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (β.B i) m) → act β ρ 0 l w = w) :
    f0 ρ m w ∈ ParabolicInducedSpace β ρ 0 := by
  refine mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open m, f0_fix hw⟩, fun l q g hq => ?_⟩
  by_cases h : ∃ l p j', β.HasLeviComponent l p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j'
  · obtain ⟨l', p, j', hl', hj', rfl⟩ := h
    rw [← mul_assoc, f0_key hw (hq.mul hl') hj', f0_key hw hl' hj', act_mul]
  · have h' : ¬ ∃ l' p j', β.HasLeviComponent l' p ∧ j' ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ q * g = p * j' :=
      fun ⟨l', p, j', hl', hj', e⟩ =>
        h ⟨l⁻¹ * l', q⁻¹ * p, j', hq.inv.mul hl', hj', by rw [mul_assoc, ← e, inv_mul_cancel_left]⟩
    simp only [f0, dif_neg h, dif_neg h', map_zero]
end InducedModule.InductionCyclicSection
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InductionCyclicSection
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac AutomorphicComparison AutomorphicRepresentationsGL.Lc
open UnitaryLift.BlockParabolicSections (mu OppositeUnipotentRadical₂ mem_blockParabolic_of_leviComponent exists_leviComponent_of_mem_blockParabolic eq_one_of_mem_parabolic_inter fac leviBlock_mem_principalCongruenceSubgroup exists_conj generalLinearDatum_torus_eq levi_lev)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {ρ : ∀ i, Rp (GLv (β.B i) v)}

variable (A : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ))
open Classical in
def P (y : BlockTensorSpace ρ) (E : GL (Fin n) (Fv F v) → Prop) : Prop :=
  ∃ φ ∈ A, Sup β φ ∧ ∀ u ∈ OppositeUnipotentRadical₂ β, φ u = if E u then y else 0
variable {A} {y y' : BlockTensorSpace ρ} {E E' : GL (Fin n) (Fv F v) → Prop}
theorem P_false : P A y fun _ => False := ⟨0, zero_mem _, fun g h => absurd rfl h, fun u _ => by simp⟩
theorem P_zero : P A 0 E := ⟨0, zero_mem _, fun g h => absurd rfl h, fun u _ => by simp⟩
theorem P_congr (he : ∀ u ∈ OppositeUnipotentRadical₂ β, E u ↔ E' u) (h : P A y E) : P A y E' := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  exact ⟨φ, hφ, hs, fun u hu => by rw [hr u hu]; simp only [he u hu]⟩
theorem Sup.add {φ φ' : GL (Fin n) (Fv F v) → BlockTensorSpace ρ} (h : Sup β φ) (h' : Sup β φ') : Sup β (φ + φ') :=
  fun g hg => by
    by_cases h1 : φ g = 0
    · exact h' g (by simpa [h1] using hg)
    · exact h g h1
theorem P_add (h : P A y E) (h' : P A y' E) : P A (y + y') E := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  obtain ⟨φ', hφ', hs', hr'⟩ := h'
  exact ⟨φ + φ', add_mem hφ hφ', hs.add hs', fun u hu => by
    rw [Pi.add_apply, hr u hu, hr' u hu]; split_ifs <;> simp⟩
theorem P_smul (c : ℂ) (h : P A y E) : P A (c • y) E := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  exact ⟨c • φ, A.smul_mem c hφ, fun g hg => hs g fun e => hg (by simp [e]), fun u hu => by
    rw [Pi.smul_apply, hr u hu]; split_ifs <;> simp⟩
theorem P_union (h : P A y E) (h' : P A y E') (hd : ∀ u ∈ OppositeUnipotentRadical₂ β, E u → ¬ E' u) :
    P A y fun u => E u ∨ E' u := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  obtain ⟨φ', hφ', hs', hr'⟩ := h'
  refine ⟨φ + φ', add_mem hφ hφ', hs.add hs', fun u hu => ?_⟩
  rw [Pi.add_apply, hr u hu, hr' u hu]
  by_cases e : E u
  · simp [e, hd u hu e]
  · by_cases e' : E' u <;> simp [e, e']
variable (hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A) (hAe : ∀ φ ∈ A, Eqv ρ φ)
include hA
theorem property_translate_unipotent (h : P A y E) {c} (hc : c ∈ OppositeUnipotentRadical₂ β) : P A y fun u => E (u * c) := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  refine ⟨rt c φ, hA c φ hφ, fun g hg => ?_, fun u hu => hr (u * c) (mul_mem hu hc)⟩
  obtain ⟨l, p, u, hl, hu, e⟩ := hs (g * c) hg
  exact ⟨l, p, u * c⁻¹, hl, mul_mem hu (inv_mem hc), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
include hAe in
theorem P_conj (h : P A y E) {l p} (hl : β.HasLeviComponent l p) (hp : p ∈ weightLeviGL v (mu β)) :
    P A (act β ρ 0 l y) fun u => E (p⁻¹ * u * p) := by
  classical
  obtain ⟨φ, hφ, hs, hr⟩ := h
  have hp1 : p ∈ weightParabolicGL v (mu β) := (Subgroup.mem_inf.1 hp).1
  refine ⟨rt p φ, hA p φ hφ, fun g hg => ?_, fun u hu => ?_⟩
  · obtain ⟨l', q, u, hl', hu, e⟩ := hs (g * p) hg
    exact ⟨l' * l⁻¹, q * p⁻¹, p * u * p⁻¹, hl'.mul hl.inv, par_norm hp1 hu, by
      rw [show g = g * p * p⁻¹ by group, e]; group⟩
  · have hu' : p⁻¹ * u * p ∈ OppositeUnipotentRadical₂ β := by simpa using par_norm (inv_mem hp1) hu
    show φ (u * p) = _
    rw [show u * p = p * (p⁻¹ * u * p) by group, hAe φ hφ l p _ hl, hr _ hu']
    split_ifs <;> simp
theorem P_cosets (H : Subgroup (GL (Fin n) (Fv F v))) (hH : ∀ u ∈ H, u ∈ OppositeUnipotentRadical₂ β) (h : P A y (· ∈ H))
    (S : Finset (GL (Fin n) (Fv F v))) (hS : ∀ c ∈ S, c ∈ OppositeUnipotentRadical₂ β) :
    P A y fun u => ∃ c ∈ S, u * c⁻¹ ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact P_congr (fun u _ => by simp) P_false
  | insert c S hc ih =>
    have ih := ih fun c' h' => hS c' (Finset.mem_insert_of_mem h')
    have hc' := property_translate_unipotent hA h (inv_mem (hS c (Finset.mem_insert_self c S)))
    by_cases e : ∃ c' ∈ S, c * c'⁻¹ ∈ H
    · obtain ⟨c', h1, h2⟩ := e
      refine P_congr (fun u _ => ⟨fun ⟨d, hd, hu⟩ => ⟨d, Finset.mem_insert_of_mem hd, hu⟩, ?_⟩) ih
      rintro ⟨d, hd, hu⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact ⟨c', h1, by simpa [mul_assoc] using mul_mem hu h2⟩
      · exact ⟨d, hd, hu⟩
    · refine P_congr (fun u _ => by simp only [Finset.mem_insert, exists_eq_or_imp]) (P_union hc' ih fun u _ hu ⟨d, hd, hu'⟩ =>
        e ⟨d, hd, by simpa [mul_assoc] using mul_mem (inv_mem hu) hu'⟩)
end InducedModule.InductionCyclicSection
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InductionCyclicSection
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac AutomorphicComparison AutomorphicRepresentationsGL.Lc
open UnitaryLift.BlockParabolicSections (mu OppositeUnipotentRadical₂ mem_blockParabolic_of_leviComponent exists_leviComponent_of_mem_blockParabolic eq_one_of_mem_parabolic_inter fac leviBlock_mem_principalCongruenceSubgroup exists_conj generalLinearDatum_torus_eq levi_lev)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {ρ : ∀ i, Rp (GLv (β.B i) v)}

theorem tens_span {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    (S : ∀ i, Set (Y i)) (hS : ∀ i, Submodule.span ℂ (S i) = ⊤) (W : Submodule ℂ (⨂[ℂ] i, Y i))
    (h : ∀ x : ∀ i, Y i, (∀ i, x i ∈ S i) → PiTensorProduct.tprod ℂ x ∈ W) : W = ⊤ := by
  have key : ∀ s : Finset ι, ∀ x : ∀ i, Y i, (∀ i, i ∉ s → x i ∈ S i) → PiTensorProduct.tprod ℂ x ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x hx => h x fun i => hx i (by simp)
    | insert a s ha ih =>
      intro x hx
      have : ∀ y ∈ Submodule.span ℂ (S a), PiTensorProduct.tprod ℂ (Function.update x a y) ∈ W := fun y hy => by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          refine ih _ fun i hi => ?_
          by_cases e : i = a
          · subst e; simpa using hy
          · rw [Function.update_of_ne e]; exact hx i (by simp [e, hi])
        | zero => rw [MultilinearMap.map_update_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [MultilinearMap.map_update_add]; exact add_mem hy hz
        | smul c y _ hy => rw [MultilinearMap.map_update_smul]; exact W.smul_mem c hy
      simpa using this (x a) (by rw [hS a]; trivial)
  refine eq_top_iff.2 ?_
  rw [← PiTensorProduct.span_tprod_eq_top (R := ℂ) (s := Y), Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact key Finset.univ x (by simp)
theorem map_scal {l : LocalBlockLevi (v := v) β} {c : Fin β.r → ℂ} (hc : ∀ i, (ρ i).π (l i) = c i • 1) (y : BlockTensorSpace ρ) :
    (PiTensorProduct.map fun i => (ρ i).π (l i)) y = (∏ i, c i) • y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, PiTensorProduct.map_tprod]
    simp only [hc, LinearMap.smul_apply, Module.End.one_apply]
    rw [MultilinearMap.map_smul_univ, smul_comm]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
theorem uniformizer_pow_acts_by_scalar (hg : ∀ i, (ρ i).Good) (k : ℕ) {l : LocalBlockLevi (v := v) β} (hl : β.HasLeviComponent l (tG v (k • mu β))) :
    ∃ c : ℂ, ∀ y : BlockTensorSpace ρ, act β ρ 0 l y = c • y := by
  have : ∀ i, ∃ c : ℂ, (ρ i).π (l i) = c • 1 := fun i => by
    have e : l i = tG v (fun a : β.B i => (k • mu β) a.1) := Units.ext (Matrix.ext fun a b => by
      rw [← hl.2 i a b]
      show (diagonal fun a => (unif v ^ (k • mu β) a).val) a.1 b.1 =
        (diagonal fun a : β.B i => (unif v ^ (k • mu β) a.1).val) a b
      simp only [diagonal_apply, Subtype.ext_iff])
    rw [e, ← generalLinearDatum_torus_eq]
    exact (glD v (β.B i)).cen_scalar (hg i).1 (hg i).2 _ (AddSubgroup.mem_top _)
      fun a b _ => by simp [mu, a.2, b.2]
  choose c hc using this
  exact ⟨_, fun y => by
    rw [AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply, map_scal hc, smul_smul]⟩
theorem act_ne (l : LocalBlockLevi (v := v) β) : (∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => norm_det_ne_zero _ h.1
theorem exists_cyc (hg : ∀ i, (ρ i).Good) : ∃ (w : BlockTensorSpace ρ) (M : ℕ), 0 < M ∧
    (∀ l : LocalBlockLevi (v := v) β, (∀ i, l i ∈ PrincipalCongruenceSubgroupGL v (β.B i) M) → act β ρ 0 l w = w) ∧
    ∀ y, y ∈ Submodule.span ℂ (Set.range fun l : LocalBlockLevi (v := v) β => act β ρ 0 l w) := by
  choose y hy using fun i => @exists_ne _ (hg i).2.1 0
  choose m hm using fun i => exists_principalCongruenceSubgroupGL (((hg i).1 (y i)).mem_nhds (by simp))
  refine ⟨PiTensorProduct.tprod ℂ y, Finset.univ.sup m + 1, by omega, fun l hl => ?_, fun x => ?_⟩
  · rw [act_K fun i => principalCongruenceSubgroupGL_le₄ _ (hl i), PiTensorProduct.map_tprod]
    congr 1; funext i
    refine hm i _ (principalCongruenceSubgroupGL_anti ?_ (hl i))
    have := Finset.le_sup (f := m) (Finset.mem_univ i); omega
  · have : Submodule.span ℂ (Set.range fun l : LocalBlockLevi (v := v) β => act β ρ 0 l (PiTensorProduct.tprod ℂ y)) = ⊤ := by
      refine tens_span (fun i => Set.range fun g => (ρ i).π g (y i)) (fun i => ?_) _ fun x hx => ?_
      · refine ((hg i).2.2 _ fun g x hx => ?_).resolve_left fun e => hy i ?_
        · induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨h, rfl⟩ := hx
            exact Submodule.subset_span ⟨g * h, by simp⟩
          | zero => simp
          | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
          | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
        · exact (Submodule.eq_bot_iff _).1 e _ (Submodule.subset_span ⟨1, by simp⟩)
      · choose l hl using hx
        have e : act β ρ 0 l (PiTensorProduct.tprod ℂ y) = (∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i)) • PiTensorProduct.tprod ℂ x := by
          rw [AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply, PiTensorProduct.map_tprod]
          simp only [hl]
        have := Submodule.smul_mem _ (∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i))⁻¹
          (Submodule.subset_span (s := Set.range fun l : LocalBlockLevi (v := v) β => act β ρ 0 l (PiTensorProduct.tprod ℂ y)) ⟨l, rfl⟩)
        beta_reduce at this
        rwa [e, inv_smul_smul₀ (act_ne l)] at this
    rw [this]; trivial
variable {A : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)}
  (hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A) (hAe : ∀ φ ∈ A, Eqv ρ φ)
include hA hAe
theorem P_small {M : ℕ} {w : BlockTensorSpace ρ} (hf : P A w (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) M))
    (hsc : ∀ (k : ℕ) l, β.HasLeviComponent l (tG v (k • mu β)) → ∃ c : ℂ, act β ρ 0 l w = c • w)
    {p} (hp : p ∈ weightLeviGL v (mu β)) (m : ℕ) :
    P A w fun u => p * u * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  classical
  have hp1 : p ∈ weightParabolicGL v (mu β) := (Subgroup.mem_inf.1 hp).1
  obtain ⟨m', hm'⟩ := exists_conj p m
  obtain ⟨k, hk⟩ := (glD v (Fin n)).shrink (μ := mu β) (m := max m' 1)
    (C := (PrincipalCongruenceSubgroupGL v (Fin n) M : Set (GL (Fin n) (Fv F v))) ∩ (OppositeUnipotentRadical₂ (F := F) (v := v) β : Set (GL (Fin n) (Fv F v))))
    ((principalCongruenceSubgroupGL_compact M).inter_right (isClosed_unipotentRadicalGL _)) (by intro u hu; exact hu.2) (by omega)
  have hk' := hk _ (AddSubgroup.mem_top _) ((glD v (Fin n)).gap_nsmul _ k)
  rw [generalLinearDatum_torus_eq] at hk'
  set t := tG v (k • mu β)
  have ht : t ∈ weightLeviGL v (mu β) := tG_mem_levGL
  have ht1 : t ∈ weightParabolicGL v (mu β) := (Subgroup.mem_inf.1 ht).1
  obtain ⟨lt, hlt⟩ := exists_leviComponent_of_mem_blockParabolic (β := β) (Subgroup.mem_inf.1 ht).2
  obtain ⟨c, hc⟩ := hsc k lt hlt
  have h1 : P A w fun u => t⁻¹ * u * t ∈ PrincipalCongruenceSubgroupGL v (Fin n) M := by
    have := P_conj hA hAe hf hlt ht
    rw [hc] at this
    by_cases c0 : c = 0
    · have w0 : w = 0 := by
        have e := act_mul β ρ 0 lt⁻¹ lt w
        rw [hc, c0, zero_smul, map_zero, inv_mul_cancel] at e
        exact (act_one β ρ 0 w).symm.trans e
      rw [w0]; exact P_zero
    · have := P_smul c⁻¹ this
      rwa [inv_smul_smul₀ c0] at this
  obtain ⟨m3, hm3⟩ := exists_conj t⁻¹ M
  let H : Subgroup (GL (Fin n) (Fv F v)) :=
    (PrincipalCongruenceSubgroupGL v (Fin n) M).comap (MulAut.conj t⁻¹).toMonoidHom ⊓ OppositeUnipotentRadical₂ β
  have hHm : ∀ u, u ∈ H ↔ t⁻¹ * u * t ∈ PrincipalCongruenceSubgroupGL v (Fin n) M ∧ u ∈ OppositeUnipotentRadical₂ β := fun u => by
    rw [Subgroup.mem_inf, Subgroup.mem_comap]; simp
  have hPH : P A w (· ∈ H) := P_congr (fun u hu => by rw [hHm]; exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩) h1
  have hHE : ∀ u ∈ H, p * u * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := fun u hu => by
    obtain ⟨h2, h3⟩ := (hHm u).1 hu
    have h4 : t⁻¹ * u * t ∈ OppositeUnipotentRadical₂ β := by simpa using par_norm (inv_mem ht1) h3
    have h5 : t * (t⁻¹ * u * t) * t⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m' 1) := hk' _ ⟨h2, h4⟩
    rw [show t * (t⁻¹ * u * t) * t⁻¹ = u by group] at h5
    exact hm' u (principalCongruenceSubgroupGL_anti (le_max_left _ _) h5)
  have hcpt : IsCompact ((fun u => p⁻¹ * u * p) '' (PrincipalCongruenceSubgroupGL v (Fin n) m : Set (GL (Fin n) (Fv F v)))) :=
    (principalCongruenceSubgroupGL_compact m).image ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨T, -, hT⟩ := cover_cosets (principalCongruenceSubgroupGL_open m3) hcpt
  have ex : ∀ s : GL (Fin n) (Fv F v), ∃ c, c ∈ OppositeUnipotentRadical₂ β ∧ p * c * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧
      ((∃ c', c' ∈ OppositeUnipotentRadical₂ β ∧ p * c' * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ c' * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3) →
        c * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3) := fun s => by
    by_cases e : ∃ c', c' ∈ OppositeUnipotentRadical₂ β ∧ p * c' * p⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ c' * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3
    · obtain ⟨c', h1, h2, h3⟩ := e
      exact ⟨c', h1, h2, fun _ => h3⟩
    · exact ⟨1, one_mem _, by simp [one_mem], fun h => absurd h e⟩
  choose cr hc1 hc2 hc3 using ex
  refine P_congr (fun u hu => ⟨fun hx => ?_, fun hu' => ?_⟩)
    (P_cosets hA H (fun u hu => ((hHm u).1 hu).2) hPH (T.image cr) (fun d hd => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hd; exact hc1 s))
  · obtain ⟨d, hd, hu'⟩ := hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hd
    have := mul_mem (hHE _ hu') (hc2 s)
    rwa [show p * (u * (cr s)⁻¹) * p⁻¹ * (p * cr s * p⁻¹) = p * u * p⁻¹ by group] at this
  · have hi : u⁻¹ ∈ (fun u => p⁻¹ * u * p) '' (PrincipalCongruenceSubgroupGL v (Fin n) m : Set (GL (Fin n) (Fv F v))) :=
      ⟨p * u⁻¹ * p⁻¹, by simpa [mul_assoc] using inv_mem hu', by group⟩
    obtain ⟨s, hs, hs'⟩ := hT _ hi
    have hus : u * s ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3 := by simpa using inv_mem hs'
    have hcs := hc3 s ⟨u, hu, hu', hus⟩
    have hm : u * (cr s)⁻¹ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m3 := by
      have := mul_mem hus (inv_mem hcs)
      rwa [show u * s * (cr s * s)⁻¹ = u * (cr s)⁻¹ by group] at this
    refine ⟨cr s, Finset.mem_image_of_mem _ hs, (hHm _).2 ⟨by simpa using hm3 _ hm, mul_mem hu (inv_mem (hc1 s))⟩⟩
end InducedModule.InductionCyclicSection
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InductionCyclicSection
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac AutomorphicComparison AutomorphicRepresentationsGL.Lc
open UnitaryLift.BlockParabolicSections (mu OppositeUnipotentRadical₂ mem_blockParabolic_of_leviComponent exists_leviComponent_of_mem_blockParabolic eq_one_of_mem_parabolic_inter fac leviBlock_mem_principalCongruenceSubgroup exists_conj generalLinearDatum_torus_eq levi_lev)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {ρ : ∀ i, Rp (GLv (β.B i) v)}
theorem cut {m : ℕ} (St : GL (Fin n) (Fv F v) → Prop) [DecidablePred St]
    (hQ : ∀ l q g, β.HasLeviComponent l q → (St (q * g) ↔ St g))
    (hK : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ g, (St (g * j) ↔ St g))
    {φ} (hφ : φ ∈ ParabolicInducedSpace β ρ 0) (hfix : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ) :
    (fun g => if St g then φ g else 0) ∈ ParabolicInducedSpace β ρ 0 ∧
      ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j (fun g => if St g then φ g else 0) = fun g => if St g then φ g else 0 := by
  have fix : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m,
      rt j (fun g => if St g then φ g else 0) = fun g => if St g then φ g else 0 := fun j hj => funext fun g => by
    show (if St (g * j) then φ (g * j) else 0) = _
    rw [show φ (g * j) = rt j φ g from rfl, hfix j hj]
    by_cases h : St g
    · rw [if_pos ((hK j hj g).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hK j hj g).1 h')), if_neg h]
  refine ⟨mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open m, fix⟩, fun l q g hq => ?_⟩, fix⟩
  show (if St (q * g) then φ (q * g) else 0) = act β ρ 0 l (if St g then φ g else 0)
  by_cases h : St g
  · rw [if_pos ((hQ l q g hq).2 h), if_pos h, eqv_of_mem hφ l q g hq]
  · rw [if_neg (fun h' => h ((hQ l q g hq).1 h')), if_neg h, map_zero]
section
variable {A : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)} (hA : ∀ g, ∀ φ ∈ A, rt g φ ∈ A)
  (hAe : ∀ φ ∈ A, φ ∈ ParabolicInducedSpace β ρ 0)
include hA hAe
theorem mem_of_P {m : ℕ} (hm : 0 < m) (hy : ∀ y, P A y (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) m)) {φ} (hφ : φ ∈ ParabolicInducedSpace β ρ 0)
    (hfix : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ)
    (hs : ∀ g, φ g ≠ 0 → ∃ l p j, β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j) : φ ∈ A := by
  classical
  obtain ⟨hS, hr⟩ := resK hm (eqv_of_mem hφ) hfix hs
  obtain ⟨ψ, hψ, hψs, hψr⟩ := hy (φ 1)
  have : φ - ψ = 0 := uniq (eqv_of_mem (sub_mem hφ (hAe ψ hψ))) (fun g hg => by
      by_cases h1 : φ g = 0
      · exact hψs g (by simpa [h1] using hg)
      · exact hS g h1)
    (fun u hu => by rw [Pi.sub_apply, hr u hu, hψr u hu, sub_self])
  rwa [sub_eq_zero.1 this]
theorem mem_of_cosets {m : ℕ} (hm : 0 < m) (hy : ∀ y, P A y (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) m))
    (T : Finset (GL (Fin n) (Fv F v))) (hT : ∀ t ∈ T, t ∈ IntegralGLSubgroup v (Fin n)) :
    ∀ φ ∈ ParabolicInducedSpace β ρ 0, (∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j φ = φ) →
    (∀ g, φ g ≠ 0 → ∃ l p t j, β.HasLeviComponent l p ∧ t ∈ T ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * t * j) → φ ∈ A := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro φ _ _ hs
    rw [show φ = 0 from funext fun g => by_contra fun h => by
      obtain ⟨_, _, _, _, _, h, _⟩ := hs g h; simp at h]
    exact zero_mem _
  | insert t T _ ih =>
    intro φ hφ hfix hs
    have htK := hT t (Finset.mem_insert_self t T)
    let St : GL (Fin n) (Fv F v) → Prop := fun g =>
      ∃ l p j, β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * t * j
    have hQ : ∀ l q g, β.HasLeviComponent l q → (St (q * g) ↔ St g) := fun l q g hq =>
      ⟨fun ⟨l', p, j, hl', hj, e⟩ => ⟨l⁻¹ * l', q⁻¹ * p, j, hq.inv.mul hl', hj, by
          rw [← inv_mul_cancel_left q g, e]; group⟩,
        fun ⟨l', p, j, hl', hj, e⟩ => ⟨l * l', q * p, j, hq.mul hl', hj, by rw [e]; group⟩⟩
    have hK : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∀ g, (St (g * j) ↔ St g) := fun j hj g =>
      ⟨fun ⟨l, p, j', hl, hj', e⟩ => ⟨l, p, j' * j⁻¹, hl, mul_mem hj' (inv_mem hj), by
          rw [← mul_inv_cancel_right g j, e]; group⟩,
        fun ⟨l, p, j', hl, hj', e⟩ => ⟨l, p, j' * j, hl, mul_mem hj' hj, by rw [e]; group⟩⟩
    obtain ⟨h1, f1⟩ := cut St hQ hK hφ hfix
    obtain ⟨h2, f2⟩ := cut (fun g => ¬ St g) (fun l q g hq => not_congr (hQ l q g hq))
      (fun j hj g => not_congr (hK j hj g)) hφ hfix
    have split : φ = (fun g => if St g then φ g else 0) + (fun g => if ¬ St g then φ g else 0) :=
      funext fun g => by by_cases h : St g <;> simp [h]
    rw [split]
    refine add_mem ?_ (ih (fun t' h => hT t' (Finset.mem_insert_of_mem h)) _ h2 f2 fun g hg => ?_)
    · have hfix' : ∀ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt j (rt t (fun g => if St g then φ g else 0)) =
          rt t (fun g => if St g then φ g else 0) := fun j hj => by
        have hc : t⁻¹ * j * t ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by simpa using principalCongruenceSubgroupGL_conj (inv_mem htK) hj
        rw [SymplecticTransfer.rightTranslate_rightTranslate, show j * t = t * (t⁻¹ * j * t) by group, ← SymplecticTransfer.rightTranslate_rightTranslate, f1 _ hc]
      have hs' : ∀ g, rt t (fun g => if St g then φ g else 0) g ≠ 0 →
          ∃ l p j, β.HasLeviComponent l p ∧ j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ g = p * j := fun g hg => by
        have hg' : St (g * t) := by
          by_contra h; exact hg (by simp only [rt]; rw [if_neg h])
        obtain ⟨l, p, j, hl, hj, e⟩ := hg'
        exact ⟨l, p, t * j * t⁻¹, hl, principalCongruenceSubgroupGL_conj htK hj, by rw [← mul_inv_cancel_right g t, e]; group⟩
      have hψ := mem_of_P hA hAe hm hy ((rightInvariant_parabolicInducedSpace β ρ 0) t _ h1) hfix' hs'
      simpa using hA t⁻¹ _ hψ
    · have hn : ¬ St g := fun h => hg (by simp [h])
      have hφg : φ g ≠ 0 := fun h => hg (by simp [h])
      obtain ⟨l, p, t', j, hl, ht', hj, e⟩ := hs g hφg
      rcases Finset.mem_insert.1 ht' with rfl | ht'
      · exact absurd ⟨l, p, j, hl, hj, e⟩ hn
      · exact ⟨l, p, t', j, hl, ht', hj, e⟩
end
theorem gen_one (hg : ∀ i, (ρ i).Good) : ∃ f ∈ ParabolicInducedSpace β ρ 0, ∀ A ≤ ParabolicInducedSpace β ρ 0, IsRightInvariantSpace A → f ∈ A → A = ParabolicInducedSpace β ρ 0 := by
  classical
  obtain ⟨w, M, hM, hw, hcyc⟩ := exists_cyc (ρ := ρ) hg
  have hf := f0_mem hw
  refine ⟨f0 ρ M w, hf, fun A hAe0 hA hfA => ?_⟩
  have hAe : ∀ φ ∈ A, φ ∈ ParabolicInducedSpace β ρ 0 := fun φ h => hAe0 h
  have hAe' : ∀ φ ∈ A, Eqv ρ φ := fun φ hφ => eqv_of_mem (hAe φ hφ)
  have hP0 : P A w (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) M) := by
    obtain ⟨hS, hr⟩ := resK hM (eqv_of_mem hf) (f0_fix hw) (fun g h => f0_supp g h)
    exact ⟨_, hfA, hS, fun u hu => by rw [hr u hu, f0_one hw]⟩
  have hsc : ∀ (k : ℕ) l, β.HasLeviComponent l (tG v (k • mu β)) → ∃ c : ℂ, act β ρ 0 l w = c • w :=
    fun k l hl => by obtain ⟨c, hc⟩ := uniformizer_pow_acts_by_scalar hg k hl; exact ⟨c, hc w⟩
  have hy : ∀ m y, P A y (· ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) := fun m y => by
    induction hcyc y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have h1 := P_conj hA hAe' (P_small hA hAe' hP0 hsc (levi_lev l) m) (Blocks.hasLeviComponent_levi l) (levi_lev l)
      exact P_congr (fun u _ => by simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]) h1
    | zero => exact P_zero
    | add x y _ _ hx hy => exact P_add hx hy
    | smul c x _ hx => exact P_smul c hx
  refine le_antisymm hAe0 fun ψ hψ => ?_
  obtain ⟨m, hm1, hmfix⟩ := LA.exists_principalCongruence_level_fixing (smooth_of_mem_parabolicInducedSpace _ hψ) 1
  obtain ⟨T, hT1, hT⟩ := cover_cosets (principalCongruenceSubgroupGL_open m) (integralGLSubgroup_compact (v := v) (ι := Fin n))
  refine mem_of_cosets hA hAe (by omega) (hy m) T hT1 ψ hψ hmfix fun g _ => ?_
  obtain ⟨p, k, hp, hk, rfl⟩ := iwasawa_parabolicGL (β.wt) g
  obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := β) (p := p) fun i j h => mem_weightParabolicGL.1 hp i j (by
    rw [Fin.lt_def] at h; simp only [Blocks.wt]; omega)
  obtain ⟨t, ht, htk⟩ := hT k hk
  exact ⟨l, p, t, t⁻¹ * k, hl, ht, htk, by group⟩
end InducedModule.InductionCyclicSection
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InductionCyclicSection
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac AutomorphicComparison AutomorphicRepresentationsGL.Lc
open UnitaryLift.BlockParabolicSections (mu OppositeUnipotentRadical₂ mem_blockParabolic_of_leviComponent exists_leviComponent_of_mem_blockParabolic eq_one_of_mem_parabolic_inter fac leviBlock_mem_principalCongruenceSubgroup exists_conj generalLinearDatum_torus_eq levi_lev)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {ρ : ∀ i, Rp (GLv (β.B i) v)}

variable {f₀ : GL (Fin n) (Fv F v) → BlockTensorSpace ρ}
theorem exists_max {I Q : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)} (hQ : Q ≤ I) (hR : IsRightInvariantSpace Q) (h0 : f₀ ∉ Q) :
    ∃ B, Q ≤ B ∧ B ≤ I ∧ IsRightInvariantSpace B ∧ f₀ ∉ B ∧ ∀ C ≤ I, IsRightInvariantSpace C → f₀ ∉ C → B ≤ C → C = B := by
  let s : Set (Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)) := {B | B ≤ I ∧ IsRightInvariantSpace B ∧ f₀ ∉ B}
  obtain ⟨B, h1, h2⟩ := zorn_le_nonempty₀ s (fun c hc ch y hy => by
    have dir : DirectedOn (· ≤ ·) c := ch.directedOn
    refine ⟨sSup c, ⟨sSup_le fun B hB => (hc hB).1, fun g f hf => ?_, fun hf => ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨B, hB, hf⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ dir).1 hf
      exact Submodule.mem_sSup_of_mem hB ((hc hB).2.1 g f hf)
    · obtain ⟨B, hB, hf⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ dir).1 hf
      exact (hc hB).2.2 hf) Q ⟨hQ, hR, h0⟩
  exact ⟨B, h1, h2.prop.1, h2.prop.2.1, h2.prop.2.2, fun C c1 c2 c3 c4 => le_antisymm (h2.le_of_ge ⟨c1, c2, c3⟩ c4) c4⟩
section
variable {I B : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)} (hI : IsRightInvariantSpace I) (hB : B ≤ I) (hR : IsRightInvariantSpace B)
abbrev WW (I B : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)) : Submodule ℂ I := B.comap I.subtype
include hR in
theorem invariant_submoduleWithin : Inv hI.rep (WW I B) := fun g x hx => hR g _ hx
abbrev qt : Rp (GLv (Fin n) v) := ⟨I ⧸ WW I B, quo hI.rep (WW I B) (invariant_submoduleWithin hI hR)⟩
theorem quo_qt : Quo I (qt hI hR) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective I.subtype (Submodule.ker_subtype I)
  have e : ∀ x : I, r x.1 = x := fun x => LinearMap.congr_fun hr x
  refine ⟨(WW I B).mkQ ∘ₗ r, Submodule.eq_top_iff'.2 fun y => ?_, fun g f hf => ?_⟩
  · obtain ⟨x, rfl⟩ := (WW I B).mkQ_surjective y
    exact ⟨x.1, x.2, by simp [e]⟩
  · have h1 := e ⟨f, hf⟩
    have h2 := e (hI.rep g ⟨f, hf⟩)
    simp only [LinearMap.comp_apply]
    erw [h2]
    simp only at h1
    rw [h1]; rfl
end
end InducedModule.InductionCyclicSection
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.InductionCyclicSection
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Jac AutomorphicComparison AutomorphicRepresentationsGL.Lc
open UnitaryLift.BlockParabolicSections (mu OppositeUnipotentRadical₂ mem_blockParabolic_of_leviComponent exists_leviComponent_of_mem_blockParabolic eq_one_of_mem_parabolic_inter fac leviBlock_mem_principalCongruenceSubgroup exists_conj generalLinearDatum_torus_eq levi_lev)
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n} {ρ : ∀ i, Rp (GLv (β.B i) v)}

section
variable {f₀ : GL (Fin n) (Fv F v) → BlockTensorSpace ρ} {I B : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ)}
  (hI : IsRightInvariantSpace I) (hR : IsRightInvariantSpace B)
include hI hR in
theorem smooth_qt_of_fSmooth (hs : ∀ f ∈ I, FSmooth f) : Smooth (qt hI hR).π := LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => by
  obtain ⟨x, rfl⟩ := (WW I B).mkQ_surjective y
  have h1 : ∀ᶠ g in 𝓝 (1 : GL (Fin n) (Fv F v)), rt g x.1 = x.1 :=
    (hs x.1 x.2).mem_nhds (show (1 : GL (Fin n) (Fv F v)) ∈ {h | rt h x.1 = x.1} by simp)
  refine h1.mono fun g hg => ?_
  show (WW I B).mkQ (hI.rep g x) = (WW I B).mkQ x
  exact congrArg _ (Subtype.ext hg)
theorem irred_qt_of_maximal (hf : f₀ ∈ I) (hB : B ≤ I) (h0 : f₀ ∉ B) (gen : ∀ A ≤ I, IsRightInvariantSpace A → f₀ ∈ A → A = I)
    (mx : ∀ C ≤ I, IsRightInvariantSpace C → f₀ ∉ C → B ≤ C → C = B) : Irred (qt hI hR).π := by
  refine ⟨⟨⟨(WW I B).mkQ ⟨f₀, hf⟩, 0, fun e => h0 ((Submodule.Quotient.mk_eq_zero (WW I B)).1 e)⟩⟩, fun W' hW => ?_⟩
  let C : Submodule ℂ (GL (Fin n) (Fv F v) → BlockTensorSpace ρ) := (W'.comap (WW I B).mkQ).map I.subtype
  have c1 : C ≤ I := Submodule.map_subtype_le _ _
  have c2 : IsRightInvariantSpace C := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨hI.rep g x, hW g _ hx, rfl⟩
  have c3 : B ≤ C := fun f hf' => ⟨⟨f, hB hf'⟩, by
    have : (WW I B).mkQ ⟨f, hB hf'⟩ = 0 := (Submodule.Quotient.mk_eq_zero (WW I B)).2 hf'
    show (WW I B).mkQ _ ∈ W'
    rw [this]; exact zero_mem _, rfl⟩
  by_cases e : f₀ ∈ C
  · refine Or.inr (Submodule.eq_top_iff'.2 fun y => ?_)
    obtain ⟨x, rfl⟩ := (WW I B).mkQ_surjective y
    have : x.1 ∈ C := by rw [gen C c1 c2 e]; exact x.2
    obtain ⟨x', hx', ex⟩ := this
    rwa [← Subtype.ext ex]
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
    obtain ⟨x, rfl⟩ := (WW I B).mkQ_surjective y
    have : x.1 ∈ C := ⟨x, hy, rfl⟩
    rw [mx C c1 c2 e c3] at this
    exact (Submodule.Quotient.mk_eq_zero (WW I B)).2 this
end
theorem translate_sum_quotient_translates {G X : Type} [Group G] [AddCommMonoid X] {K : Subgroup G} (H : Subgroup K) [Fintype (K ⧸ H)]
    {f : G → X} (hm : ∀ j ∈ H, rt j.1 f = f) (k : G) (hk : k ∈ K) :
    rt k (∑ q : K ⧸ H, rt (Quotient.out q : K).1 f) = ∑ q : K ⧸ H, rt (Quotient.out q : K).1 f := by
  let k' : K := ⟨k, hk⟩
  funext g
  simp only [rt, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (Equiv.sum_comp (MulAction.toPerm k' : Equiv.Perm (K ⧸ H)) fun q : K ⧸ H => f (g * (Quotient.out q : K).1))
  have e : (QuotientGroup.mk (k' * Quotient.out q) : K ⧸ H) = k' • q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have e2 : (QuotientGroup.mk (Quotient.out (k' • q)) : K ⧸ H) = QuotientGroup.mk (k' * Quotient.out q) := by
    rw [e]; exact QuotientGroup.out_eq' _
  have hj := QuotientGroup.eq.1 e2
  have h3 := congrFun (hm _ hj) (g * (Quotient.out (k' • q) : K).1)
  simp only [rt] at h3
  have e3 : g * k * (Quotient.out q : K).1 = g * (Quotient.out (k' • q) : K).1 * (((Quotient.out (k' • q))⁻¹ * (k' * Quotient.out q) : K)).1 := by
    simp [k', mul_assoc]
  rw [e3, h3]; rfl
theorem exists_sum_translates_fixed_by_integral {X : Type} {f : GL (Fin n) (Fv F v) → X} [AddCommMonoid X] (hf : FSmooth f) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (t : ι → GL (Fin n) (Fv F v)), (∀ i, t i ∈ IntegralGLSubgroup v (Fin n)) ∧
      ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (∑ i, rt (t i) f) = ∑ i, rt (t i) f := by
  obtain ⟨m, -, hm⟩ := LA.exists_principalCongruence_level_fixing hf 0
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
  have hO : IsOpen (((PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n)) : Subgroup (IntegralGLSubgroup v (Fin n))) : Set (IntegralGLSubgroup v (Fin n))) :=
    (principalCongruenceSubgroupGL_open m).preimage continuous_subtype_val
  have : Finite (IntegralGLSubgroup v (Fin n) ⧸ (PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n))) := Subgroup.quotient_finite_of_isOpen _ hO
  let _ := Fintype.ofFinite (IntegralGLSubgroup v (Fin n) ⧸ (PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n)))
  exact ⟨IntegralGLSubgroup v (Fin n) ⧸ (PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n)), inferInstance, inferInstance,
    fun q => (Quotient.out q : IntegralGLSubgroup v (Fin n)).1, fun q => (Quotient.out q : IntegralGLSubgroup v (Fin n)).2,
    translate_sum_quotient_translates ((PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (IntegralGLSubgroup v (Fin n))) fun j hj => hm j.1 hj⟩
theorem gen_K {f₀ : GL (Fin n) (Fv F v) → BlockTensorSpace ρ} (hg : ∀ i, (ρ i).Good) (hf : f₀ ∈ ParabolicInducedSpace β ρ 0)
    (gen : ∀ A ≤ ParabolicInducedSpace β ρ 0, IsRightInvariantSpace A → f₀ ∈ A → A = ParabolicInducedSpace β ρ 0)
    (hq : ∀ τ : Rp (GLv (Fin n) v), τ.Good → Quo (ParabolicInducedSpace β ρ 0) τ → τ.Sph) :
    InducedModule.GenBy (ParabolicInducedSpace β ρ 0) {F | F ∈ ParabolicInducedSpace β ρ 0 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k F = F} := by
  refine ⟨fun F h => h.1, fun Q hQ hR hS => by_contra fun hne => ?_⟩
  have h0 : f₀ ∉ Q := fun e => hne (gen Q hQ hR e)
  obtain ⟨B, hQB, hBI, hRB, hB0, mx⟩ := exists_max hQ hR h0
  have hI := rightInvariant_parabolicInducedSpace β ρ 0
  have good : (qt hI hRB).Good := ⟨smooth_qt_of_fSmooth hI hRB fun f h => smooth_of_mem_parabolicInducedSpace f h, irred_qt_of_maximal hI hRB hf hBI hB0 gen mx⟩
  obtain ⟨y, y0, hy⟩ := hq _ good (quo_qt hI hRB)
  obtain ⟨x, rfl⟩ := (WW (ParabolicInducedSpace β ρ 0) B).mkQ_surjective y
  obtain ⟨ι, _, _, t, ht, hk⟩ := exists_sum_translates_fixed_by_integral (smooth_of_mem_parabolicInducedSpace x.1 x.2)
  have mem : (∑ i, rt (t i) x.1) ∈ ParabolicInducedSpace β ρ 0 := sum_mem fun i _ => hI _ _ x.2
  have hB : (∑ i, rt (t i) x.1) ∈ B := hQB (hS ⟨mem, hk⟩)
  have e1 : (⟨_, mem⟩ : ParabolicInducedSpace β ρ 0) = ∑ i, hI.rep (t i) x := Subtype.ext (by
    rw [Submodule.coe_sum]; rfl)
  have e2 : (WW (ParabolicInducedSpace β ρ 0) B).mkQ (∑ i, hI.rep (t i) x) = 0 := by
    rw [← e1]; exact (Submodule.Quotient.mk_eq_zero (WW (ParabolicInducedSpace β ρ 0) B)).2 hB
  have e3 : ∀ i, (WW (ParabolicInducedSpace β ρ 0) B).mkQ (hI.rep (t i) x) = (WW (ParabolicInducedSpace β ρ 0) B).mkQ x := fun i => hy _ (ht i)
  rw [map_sum, Finset.sum_congr rfl (fun i _ => e3 i), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ] at e2
  exact y0 ((smul_eq_zero.1 e2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
end InducedModule.InductionCyclicSection
namespace InducedModule
theorem fgFin : InducedModule.FgFin := fun K _ _ v n β ρ hg => by
  obtain ⟨f, hf, gen⟩ := InductionCyclicSection.gen_one hg
  exact ⟨⟨{f}, Set.finite_singleton f, by simpa using hf, fun Q hQ hR hS => gen Q hQ hR (hS rfl)⟩,
    fun hq => InductionCyclicSection.gen_K hg hf gen hq⟩
end InducedModule
end
end
