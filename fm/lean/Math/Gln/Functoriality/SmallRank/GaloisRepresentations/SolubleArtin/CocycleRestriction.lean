import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.M9
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section coc
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {X : Type} [MulAction Γ X]
theorem cocycle_one_eq_one₂ (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have := c.cocycle_mul₂ 1 1 x
  rw [mul_one, one_smul] at this
  exact (mul_eq_left.1 this.symm)
theorem kill_pow {c : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) (n : ℕ) : (c ^ n).Kill N := fun a ha x =>
  ⟨(h a ha x).1, by rw [Coc.pow_ap, (h a ha x).2, one_pow]⟩
theorem cocycle_character_eq_of_mem_kill {c : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) {a : Γ} (ha : a ∈ N) : c.ch a = c.ch 1 := by
  unfold Coc.ch
  refine finsum_congr fun x => ?_
  rw [if_pos (h a ha x).1, if_pos (one_smul _ x), (h a ha x).2, cocycle_one_eq_one₂]
theorem fix_of {c : Coc Γ X} {g : Γ} (h : c.ch g ≠ 0) : ∃ x : X, g • x = x := by
  by_contra n
  push Not at n
  exact h (by unfold Coc.ch; exact finsum_eq_zero_of_forall_eq_zero fun x => if_neg (n x))
theorem comp_pow (f : Γ' →* Γ) (c : Coc Γ X) (n : ℕ) :
    letI := MulAction.compHom X f; (c.comp f) ^ n = (c ^ n).comp f := by
  letI := MulAction.compHom X f
  exact Subtype.ext rfl
theorem cocycle_comp_character (f : Γ' →* Γ) (c : Coc Γ X) (g : Γ') :
    letI := MulAction.compHom X f; (c.comp f).ch g = c.ch (f g) := rfl
theorem comp_kill (f : Γ' →* Γ) {c : Coc Γ X} {N : Subgroup Γ} {N' : Subgroup Γ'} (h : c.Kill N) (e : N' ≤ N.comap f) :
    letI := MulAction.compHom X f; (c.comp f).Kill N' := fun a ha x => h (f a) (e ha) x
end coc
theorem gal_sup {F A B : Fld} (a : GalOver F A) (b : GalOver F B) : GalOver F (A ⊔ B) := by
  refine ⟨a.1.trans le_sup_left, fun g hg h hh => ?_⟩
  have e : Gal (A ⊔ B) = Gal A ⊓ Gal B := IntermediateField.fixingSubgroup_sup
  rw [e] at hh ⊢
  exact ⟨a.2 g hg h hh.1, b.2 g hg h hh.2⟩
theorem gal_step {F K : Fld} (a : GalOver F K) {F' : Fld} (h : F ≤ F') : GalOver F' (K ⊔ F') := by
  refine ⟨le_sup_right, fun g hg u hu => ?_⟩
  have e : Gal (K ⊔ F') = Gal K ⊓ Gal F' := IntermediateField.fixingSubgroup_sup
  rw [e] at hu ⊢
  exact ⟨a.2 g (IntermediateField.fixingSubgroup_le h hg) u hu.1, (Gal F').mul_mem ((Gal F').mul_mem hg hu.2) ((Gal F').inv_mem hg)⟩
theorem gal_sol {F M : Fld} (s : SolStep F M) : GalOver F M := by
  obtain ⟨l, -, n, -⟩ := s
  refine ⟨l, fun g hg h hh => ?_⟩
  have hk : h ∈ Gal F := IntermediateField.fixingSubgroup_le l hh
  have := n.conj_mem (⟨h, hk⟩ : Gal F) (Subgroup.mem_subgroupOf.2 hh) ⟨g, hg⟩
  exact Subgroup.mem_subgroupOf.1 this
theorem fd_sup {A B : Fld} (a : FiniteDimensional ℚ A) (b : FiniteDimensional ℚ B) : FiniteDimensional ℚ (A ⊔ B : Fld) :=
  IntermediateField.finiteDimensional_sup A B
theorem under_pointPlace_of_le {E K : Fld} [NumberField E] [NumberField K] (h : E ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) :
    und h (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt E P hP).v :=
  ((CMBaseChange.f1 E E ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩).2.2.2.1 E K h P hP).1
theorem sub_data {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ f : ℕ, 0 < f ∧ fd h (PolarisedDeformation.pt K P hP).v = f ∧
    WW K P = WW k P ⊓ Gal K ∧ ∀ g ∈ WW K P, deg k P g = f * deg K P g := by
  obtain ⟨e, f, f0, q, d, -⟩ := WeilDeligneTheory.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩
  refine ⟨f, f0, ?_, e, d⟩
  have p1 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P hP)).2.2
  have p2 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K P hP)).2.2
  rw [fd, under_pointPlace_of_le h P hP]
  exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [q]; exact Nat.log_pow p1.1 f)
theorem deg_pow {k : Fld} [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) {g : G} (hg : g ∈ WW k P) (n : ℕ) :
    g ^ n ∈ WW k P ∧ deg k P (g ^ n) = n * deg k P g := by
  have m := WeilDeligneTheory.weil.mul (PolarisedDeformation.pt k P hP)
  have d1 : deg k P 1 = 0 := by
    have := m 1 (one_mem (WW k P)) 1 (one_mem (WW k P))
    rw [mul_one] at this
    change deg k P 1 = deg k P 1 + deg k P 1 at this
    omega
  induction n with
  | zero => exact ⟨by simp, by simpa using d1⟩
  | succ n ih =>
    refine ⟨pow_mem hg _, ?_⟩
    rw [pow_succ]
    have := m (g ^ n) ih.1 g hg
    change deg k P (g ^ n * g) = deg k P (g ^ n) + deg k P g at this
    rw [this, ih.2]; push_cast; ring
theorem lift {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (w : PrimeWithFrobenius F) (κ : Gal F →* ℂˣ) (ζ : ℂˣ) (r : ℕ)
    (r0 : 0 < r) (o : orderOf ζ = r) (hκ : ∀ g : Gal F, (g : G) ∈ Gal F' ↔ κ g = 1)
    (hv : ∀ g : Gal F, (g : G) ∈ WW F w.P → κ g = ζ ^ (-deg F w.P g)) :
    ∃ w' : PrimeWithFrobenius F', w'.P = w.P ∧ (w'.g : G) = (w.g : G) ^ r ∧ fd h w'.v = r ∧ und h w'.v = w.v := by
  obtain ⟨f, f0, fe, e, d⟩ := sub_data h w.P w.hP
  have gF := IntermediateField.fixingSubgroup_le h
  have p1 := deg_pow (k := F) w.P w.hP w.mem r
  have k1 : κ (w.g ^ r) = 1 := by
    rw [map_pow, hv w.g w.mem, w.dg, neg_neg, zpow_one, ← o, pow_orderOf_eq_one]
  have m1 : ((w.g : G) ^ r) ∈ Gal F' := by
    have := (hκ (w.g ^ r)).2 k1
    simpa using this
  have m2 : ((w.g : G) ^ r) ∈ WW F' w.P := by rw [e]; exact ⟨p1.1, m1⟩
  have d2 := d _ m2
  rw [p1.2, w.dg] at d2
  obtain ⟨q1, q2, -⟩ := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt F' w.P w.hP)
  change Phi F' w.P ∈ WW F' w.P at q1
  change deg F' w.P (Phi F' w.P) = -1 at q2
  have q3 : Phi F' w.P ∈ WW F w.P ⊓ Gal F' := e ▸ q1
  have q4 := d _ q1
  rw [q2] at q4
  have k2 := (hκ ⟨_, gF q3.2⟩).1 q3.2
  rw [hv ⟨_, gF q3.2⟩ q3.1] at k2
  change ζ ^ (-deg F w.P (Phi F' w.P)) = 1 at k2
  rw [q4, show -((f : ℤ) * -1) = f by ring, zpow_natCast] at k2
  have a1 : r ∣ f := o ▸ orderOf_dvd_of_pow_eq_one k2
  have a2 : f ∣ r := by
    have : (f : ℤ) ∣ r := ⟨-deg F' w.P ((w.g : G) ^ r), by linarith⟩
    exact_mod_cast this
  have fr : f = r := Nat.dvd_antisymm a2 a1
  subst fr
  have dg : deg F' w.P ((w.g : G) ^ f) = -1 := by
    have : (f : ℤ) * (deg F' w.P ((w.g : G) ^ f) + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with z | z
    · exact absurd (by exact_mod_cast z) f0.ne'
    · linarith
  exact ⟨⟨w.P, w.hP, ⟨_, m1⟩, m2, dg⟩, rfl, rfl, fe, under_pointPlace_of_le h w.P w.hP⟩
end SolubleTowers.M9
