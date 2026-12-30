import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.ShiftedIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ExactTransfers

variable {k : Type} [Field k] [NumberField k]

theorem multiset_map_sum_distrib {ι : Type} (s : Finset ι) (f : ℂ → ℂ) (A : ι → Multiset ℂ) : (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) A s

theorem multiset_bind_sum_distrib {ι : Type} (s : Finset ι) (F : ℂ → Multiset ℂ) (A : ι → Multiset ℂ) : (∑ i ∈ s, A i).bind F = ∑ i ∈ s, (A i).bind F := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.add_bind, ih]

theorem bsum' {ι : Type} (s : Finset ι) (F : ι → ℂ → Multiset ℂ) (A : Multiset ℂ) : (A.bind fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, A.bind (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [Multiset.bind_add, ih]

theorem bind_map_univ_eq_sum {ι β : Type} [Fintype ι] (F : ι → β) (g : β → Multiset ℂ) : (Finset.univ.val.map F).bind g = ∑ i, g (F i) := by
  rw [Multiset.bind_map]; rfl

theorem mem (Y : RealIsobaricSum k) (γ : Sys k) (h : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) : ∃ b : Fin Y.r → Sys k, ∀ᶠ v in cofinite, (∀ i, Sat v (Y.f i).φ (b i v)) ∧
    γ v = ∑ i, (b i v).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := by
  have : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, Y.HasIsobaricSatakeParameters v (γ v) → (∀ i, Sat v (Y.f i).φ (b i)) ∧ γ v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-Y.x i) : ℝ) := fun v => by
    by_cases e : Y.HasIsobaricSatakeParameters v (γ v)
    · exact e.imp fun b hb _ => hb
    · exact ⟨fun _ => 0, fun e' => absurd e' e⟩
  choose b hb using this
  exact ⟨fun i v => b v i, h.mono hb⟩

theorem dec {γ : Sys k} {L} (h : HasIsobaricInfinitesimalCharacter₂ γ L) : ∃ (r : ℕ) (f : Fin r → Form k) (b : Fin r → Sys k) (l : Fin r → (k →+* ℂ) → Multiset ℂ) (x : Fin r → ℝ),
    (∀ i, ∀ᶠ v in cofinite, Sat v (f i).φ (b i v)) ∧ (∀ i τ, HasInfinitesimalCharacter τ (f i).φ (l i τ)) ∧ (γ =ᶠ[cofinite] fun v => ∑ i, (b i v).map fun z : ℂ => z * (q v ^ (-x i) : ℝ)) ∧
    L = fun τ => ∑ i, (l i τ).map fun z : ℂ => z + x i := by
  obtain ⟨Y, h1, h2⟩ := h
  obtain ⟨b, hb⟩ := mem Y γ h1
  choose l l1 l2 using h2
  exact ⟨Y.r, Y.f, b, fun i τ => l τ i, Y.x, fun i => hb.mono fun v h => h.1 i, fun i τ => l1 τ i, hb.mono fun v h => h.2, funext l2⟩

def I1 (f : Form k) : RealIsobaricSum k := ⟨1, fun _ => f, fun _ => 0⟩

theorem I1_sat (f : Form k) (v a) (h : Sat v f.φ a) : (I1 f).HasIsobaricSatakeParameters v a := ⟨fun _ => a, fun _ => h, by
  show a = ∑ _ : Fin 1, a.map fun z : ℂ => z * (q v ^ (-(0 : ℝ)) : ℝ)
  simp⟩
theorem I1_inf (f : Form k) (τ l) (h : HasInfinitesimalCharacter τ f.φ l) : (I1 f).HasIsobaricInfinitesimalCharacter τ l := ⟨fun _ => l, fun _ => h, by
  show l = ∑ _ : Fin 1, l.map fun z : ℂ => z + (0 : ℝ)
  simp⟩

theorem one (f : Form k) {b : Sys k} {l} (h : ∀ᶠ v in cofinite, Sat v f.φ (b v)) (h' : ∀ τ, HasInfinitesimalCharacter τ f.φ (l τ)) : HasIsobaricInfinitesimalCharacter₂ b l :=
  ⟨I1 f, h.mono fun v => I1_sat f v _, fun τ => I1_inf f τ _ (h' τ)⟩

theorem uniq (same : GodementJacquet.St_same) (inU : ClassInfinitesimalCharacterUnique₂) (Y Y' : RealIsobaricSum k) (γ : Sys k) (h : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (γ v)) (h' : ∀ᶠ v in cofinite, Y'.HasIsobaricSatakeParameters v (γ v)) (τ l l')
    (i1 : Y.HasIsobaricInfinitesimalCharacter τ l) (i2 : Y'.HasIsobaricInfinitesimalCharacter τ l') : l = l' := by
  obtain ⟨b, hb⟩ := mem Y γ h
  obtain ⟨b', hb'⟩ := mem Y' γ h'
  obtain ⟨c, c1, rfl⟩ := i1
  obtain ⟨c', c2, rfl⟩ := i2
  have hf := hb.and hb'
  have fin := eventually_cofinite.1 hf
  have hS := fun v (hv : v ∉ fin.toFinset) => not_not.1 (fin.mem_toFinset.not.1 hv)
  have := same k (Finset.univ.val.map fun i => (-Y.x i, Y.f i, b i)) (Finset.univ.val.map fun i => (-Y'.x i, Y'.f i, b' i)) fin.toFinset (fun p hp => by
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exacts [fun v hv => (hS v hv).1.1 i, fun v hv => (hS v hv).2.1 i]) (hf.mono fun v h => by rw [bind_map_univ_eq_sum, bind_map_univ_eq_sum]; exact h.1.2.symm.trans h.2.2)
  rw [Multiset.rel_map] at this
  refine congrArg Multiset.sum (Multiset.rel_eq.1 (Multiset.rel_map.2 (this.mono fun i _ j _ h => ?_)))
  rw [inU k _ _ τ _ _ h.2 (c1 i) (c2 j), neg_inj.1 h.1]

theorem flat {ι : Type} [Fintype ι] (D : ι → RealIsobaricSum k) (x : ι → ℝ) : ∃ Y : RealIsobaricSum k, (∀ v (a : ι → Multiset ℂ), (∀ j, (D j).HasIsobaricSatakeParameters v (a j)) →
    Y.HasIsobaricSatakeParameters v (∑ j, (a j).map fun z : ℂ => z * (q v ^ (-x j) : ℝ))) ∧ ∀ τ (a : ι → Multiset ℂ), (∀ j, (D j).HasIsobaricInfinitesimalCharacter τ (a j)) → Y.HasIsobaricInfinitesimalCharacter τ (∑ j, (a j).map fun z : ℂ => z + x j) := by
  let e := Fintype.equivFin (Σ j, Fin (D j).r)
  refine ⟨⟨_, fun t => (D (e.symm t).1).f (e.symm t).2, fun t => (D (e.symm t).1).x (e.symm t).2 + x (e.symm t).1⟩, fun v a ha => ?_, fun τ a ha => ?_⟩
  · choose b hb1 hb2 using ha
    refine ⟨fun t => b (e.symm t).1 (e.symm t).2, fun t => hb1 _ _, Eq.trans ?_ (Equiv.sum_comp e.symm (fun p : (Σ j, Fin (D j).r) =>
      (b p.1 p.2).map fun z : ℂ => z * (q v ^ (-((D p.1).x p.2 + x p.1)) : ℝ))).symm⟩
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb2 j, multiset_map_sum_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [neg_add, Real.rpow_add (ShiftedIsobaricSums.q_pos v), Complex.ofReal_mul, mul_assoc]
  · choose b hb1 hb2 using ha
    refine ⟨fun t => b (e.symm t).1 (e.symm t).2, fun t => hb1 _ _, Eq.trans ?_ (Equiv.sum_comp e.symm (fun p : (Σ j, Fin (D j).r) =>
      (b p.1 p.2).map fun z : ℂ => z + ((D p.1).x p.2 + x p.1 : ℝ))).symm⟩
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb2 j, multiset_map_sum_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [Complex.ofReal_add, add_assoc]

end GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums
