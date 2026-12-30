import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Eigenbasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup

set_option autoImplicit false
open scoped TensorProduct Matrix
open PadicHodge
noncomputable section
namespace ArtinGaloisProofs.F8E_8a
variable {p : ℕ} [Fact p.Prime]

def HasHodgeTateWeight₂ (χ : Γ p → Qp p) (i : ℤ) : Prop :=
  ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ ∃ c : ℂ_[p], c ≠ 0 ∧
    ∀ g ∈ H, WeilDeligneTheory.S.io ((epsL g ^ i : (Qp p)ˣ) : Qp p) * WeilDeligneTheory.S.io (χ g) * σC g c = c

theorem HasHodgeTateWeight₂.one : HasHodgeTateWeight₂ (fun _ : Γ p => (1 : Qp p)) 0 :=
  ⟨⊤, isOpen_univ, 1, one_ne_zero, fun g _ => by simp⟩

theorem HasHodgeTateWeight₂.mul {χ χ' : Γ p → Qp p} {i i' : ℤ} (h : HasHodgeTateWeight₂ χ i) (h' : HasHodgeTateWeight₂ χ' i') :
    HasHodgeTateWeight₂ (fun g => χ g * χ' g) (i + i') := by
  obtain ⟨H, o, c, c0, hc⟩ := h
  obtain ⟨H', o', c', c0', hc'⟩ := h'
  refine ⟨H ⊓ H', o.inter o', c * c', mul_ne_zero c0 c0', fun g hg => ?_⟩
  have := congrArg₂ (· * ·) (hc g hg.1) (hc' g hg.2)
  simp only [zpow_add, Units.val_mul, map_mul] at this ⊢
  linear_combination this

theorem HasHodgeTateWeight₂.prod {ι : Type} (s : Finset ι) {χ : ι → Γ p → Qp p} {i : ι → ℤ} (h : ∀ a ∈ s, HasHodgeTateWeight₂ (χ a) (i a)) :
    HasHodgeTateWeight₂ (fun g => ∏ a ∈ s, χ a g) (∑ a ∈ s, i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasHodgeTateWeight₂.one
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha, Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem HasHodgeTateWeight₂.pow {χ : Γ p → Qp p} {i : ℤ} (h : HasHodgeTateWeight₂ χ i) (M : ℕ) : HasHodgeTateWeight₂ (fun g => χ g ^ M) (M * i) := by
  simpa [Finset.prod_const, Finset.sum_const] using HasHodgeTateWeight₂.prod (Finset.range M) (fun _ _ => h)

theorem HasHodgeTateWeight₂.unique {χ χ' : Γ p → Qp p} {i i' : ℤ} (h : HasHodgeTateWeight₂ χ i) (h' : HasHodgeTateWeight₂ χ' i') {U : Subgroup (Γ p)}
    (oU : IsOpen (U : Set (Γ p))) (e : ∀ g ∈ U, χ g = χ' g) (ne : ∀ g ∈ U, χ g ≠ 0) : i = i' := by
  obtain ⟨H, o, c, c0, hc⟩ := h
  obtain ⟨H', o', c', c0', hc'⟩ := h'
  by_contra hne
  have hT : PadicHodge.T.Tate p := PadicHodge.tate
  refine div_ne_zero c0' c0 ((hT (H ⊓ H' ⊓ U) ((o.inter o').inter oU) (c' / c)).2 (i - i')
    (sub_ne_zero.2 hne) fun g hg => ?_)
  have a := hc g hg.1.1
  have b := hc' g hg.1.2
  have x0 : ∀ j : ℤ, WeilDeligneTheory.S.io ((epsL g ^ j : (Qp p)ˣ) : Qp p) ≠ 0 :=
    fun j => (map_ne_zero _).2 (Units.ne_zero _)
  have z0 : WeilDeligneTheory.S.io (χ g) ≠ 0 := (map_ne_zero _).2 (ne g hg.2)
  rw [← e g hg.2] at b
  have s0 : σC g c ≠ 0 := (map_ne_zero _).2 c0
  change σC g (c' / c) = WeilDeligneTheory.S.io ((epsL g ^ (i - i') : (Qp p)ˣ) : Qp p) * (c' / c)
  rw [map_div₀, zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
  conv_rhs => rw [← a, ← b]
  field_simp [x0 i, x0 i', z0, s0]

theorem wt_of_ht {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : LRep p 1} {i : ℤ}
    (h : HasHT H ρ 1 {i}) : HasHodgeTateWeight₂ (fun g => (ρ g).val 0 0) i := by
  have hT : PadicHodge.T.Tate p := PadicHodge.tate
  obtain ⟨a, x, ha, hx, li⟩ := WeilDeligneTheory.S.ht_core hT ho h (by simp)
  have a0 : a 0 = i := by simpa [Fin.univ_succ] using ha
  obtain ⟨H', o', -, hg⟩ := WeilDeligneTheory.S.nu_eig ho a x hx
  refine ⟨H', o', _, fun e => li.ne_zero 0 (funext fun l => by rw [Subsingleton.elim l 0]; exact e), fun g hgm => ?_⟩
  have := congrFun (hg g hgm 0) 0
  simp [Matrix.mulVec, dotProduct, a0] at this
  simpa [mul_assoc] using this

end ArtinGaloisProofs.F8E_8a
