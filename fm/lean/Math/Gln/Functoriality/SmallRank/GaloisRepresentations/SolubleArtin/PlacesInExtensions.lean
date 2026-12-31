import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PointCharacters
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.PointCocycles
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem le_of_gal {a b : Fld} (l : Gal b ≤ Gal a) : a ≤ b := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (l hg) x hx
theorem isTotallyComplex_mono {a b : Fld} (h : a ≤ b) (t : IsTotallyComplex a) : IsTotallyComplex b := by
  let _ := (incl h).toAlgebra
  exact isTotallyComplex_of_algebra a b
theorem gal_sup (K N : Fld) : Gal (K ⊔ N) = Gal K ⊓ Gal N := IntermediateField.fixingSubgroup_sup
theorem under_pointPlace {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (P hP) : und h (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt k P hP).v :=
  ((CMBaseChange.f1 k k ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩).2.2.2.1 k K h P hP).1
theorem stab_field {F M : Fld} [FiniteDimensional ℚ M] (h : F ≤ M) {X : Type} [MulAction (Gal F) X] (x₁ : X)
    (fix : Fix X (RelativeGaloisSubgroup F M)) : ∃ K : Fld, FiniteDimensional ℚ K ∧ F ≤ K ∧ K ≤ M ∧ ∀ g : Gal F, (g : G) ∈ Gal K ↔ g • x₁ = x₁ := by
  obtain ⟨E, fd, e⟩ := fld_of_sub ((MulAction.stabilizer (Gal F) x₁).map (Gal F).subtype) (N := M) inferInstance
    fun g hg => ⟨⟨g, Gal_anti h hg⟩, fix ⟨g, Gal_anti h hg⟩ hg x₁, rfl⟩
  have hE : ∀ g : Gal F, (g : G) ∈ Gal E ↔ g • x₁ = x₁ := fun g => by simp [e]
  refine ⟨E, fd, le_of_gal (e.trans_le (Subgroup.map_subtype_le _)), le_of_gal fun g hg => ?_, hE⟩
  exact (hE ⟨g, Gal_anti h hg⟩).2 (fix ⟨g, Gal_anti h hg⟩ hg x₁)
theorem close_lvl {F N : Fld} [FiniteDimensional ℚ F] [FiniteDimensional ℚ N] :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ GalOver F L ∧ N ≤ L := by
  let L := IntermediateField.normalClosure ℚ (N ⊔ F : Fld) Qb
  have l : (N ⊔ F : Fld) ≤ L := IntermediateField.le_normalClosure _
  have nm : Normal ℚ L := normalClosure.normal ℚ (N ⊔ F : Fld) Qb
  refine ⟨L, inferInstance, ⟨le_sup_right.trans l, fun g hg h hh => mem_Gal.2 fun x hx => ?_⟩, le_sup_left.trans l⟩
  have m : g⁻¹ x ∈ L := (IntermediateField.normal_iff_forall_map_le.1 nm) (g⁻¹ : G).toAlgHom ⟨x, hx, rfl⟩
  show g (h (g⁻¹ x)) = x
  rw [mem_Gal.1 hh _ m]
  simp
theorem pow_fix {Γ X : Type} [Group Γ] [MulAction Γ X] [Finite X] (g : Γ) (x : X) :
    ∃ f, 0 < f ∧ f ≤ Nat.card X ∧ (g ^ f) • x = x := by
  have := Fintype.ofFinite X
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card X + 1) => (g ^ (i : ℕ)) • x) (by simp)
  have key : ∀ i j : Fin (Fintype.card X + 1), i < j → (g ^ (i : ℕ)) • x = (g ^ (j : ℕ)) • x →
      ∃ f, 0 < f ∧ f ≤ Nat.card X ∧ (g ^ f) • x = x := fun i j l e => by
    refine ⟨j - i, Nat.sub_pos_of_lt l, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]; have := j.2; omega
    · have h : (g ^ (j : ℕ)) = g ^ (i : ℕ) * g ^ ((j : ℕ) - i) := by rw [← pow_add]; congr 1; have : (i : ℕ) < j := l; omega
      rw [h, mul_smul] at e
      exact (smul_left_cancel _ e).symm
  rcases lt_or_gt_of_ne ne with l | l
  · exact key i j l e
  · exact key j i l e.symm
theorem prim_root {p : ℕ} (pp : p.Prime) (a : ℕ) : ∃ ζ : ℂˣ, ζ ^ (p ^ a) = 1 ∧ ∀ f, 0 < f → f ≤ a → ζ ^ f ≠ 1 := by
  have n0 : p ^ a ≠ 0 := (pow_pos pp.pos a).ne'
  have pr := Complex.isPrimitiveRoot_exp (p ^ a) n0
  have u : IsUnit (Complex.exp (2 * Real.pi * Complex.I / (p ^ a : ℕ))) := (Complex.exp_ne_zero _).isUnit
  obtain ⟨ζ, e⟩ := u
  rw [← e] at pr
  have pr' := IsPrimitiveRoot.coe_units_iff.1 pr
  refine ⟨ζ, pr'.pow_eq_one, fun f f0 fa h => ?_⟩
  have d := pr'.dvd_of_pow_eq_one f h
  have := Nat.le_of_dvd f0 d
  have := Nat.lt_pow_self (n := a) pp.one_lt
  omega
theorem dec_idx {F F' K : Fld} [NumberField F] [FiniteDimensional ℚ F'] (hK : F ≤ K) (κ : Gal F →* ℂˣ)
    (ker : ∀ g : Gal F, (g : G) ∈ Gal F' ↔ κ g = 1) (P : Ideal Zb) (hP : P.IsMaximal) {p a : ℕ} (pp : p.Prime) (ζ : ℂˣ)
    (hz : ζ ^ (p ^ a) = 1) (hv : ∀ g : Gal F, (g : G) ∈ WW F P → κ g = ζ ^ (-deg F P g)) (g₀ : Gal F) (mem : (g₀ : G) ∈ WW F P)
    (dg : deg F P g₀ = -1) {f : ℕ} (hf : ζ ^ f ≠ 1) (hgK : (g₀ : G) ^ f ∈ Gal K) :
    ∃ b, 0 < b ∧ (Dec P ⊓ Gal (K ⊔ F')).relIndex (Dec P ⊓ Gal K) = p ^ b := by
  have lH : Dec P ⊓ Gal K ≤ Gal F := inf_le_right.trans (Gal_anti hK)
  let κ' : (Dec P ⊓ Gal K : Subgroup G) →* ℂˣ := κ.comp (Subgroup.inclusion lH)
  have hW : WW F P ≤ Dec P ⊓ Gal F := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt F P hP)).2
  refine idx_pow κ' (fun g => ?_) pp (a := a) (fun g => ?_) ?_
  · rw [gal_sup]
    have := ker ⟨g, lH g.2⟩
    exact ⟨fun h => ⟨g.2.1, g.2.2, this.2 h⟩, fun h => this.1 h.2.2⟩
  · obtain ⟨w, hw, e⟩ := WeilDeligneTheory.weil.dense (PolarisedDeformation.pt F P hP) F' inferInstance g ⟨g.2.1, lH g.2⟩
    have wF : w ∈ Gal F := (hW hw).2
    have e1 : κ' g = κ ⟨w, wF⟩ * κ ⟨w⁻¹ * g, mul_mem (inv_mem wF) (lH g.2)⟩ := by
      rw [← map_mul]; exact congrArg κ (Subtype.ext (by simp))
    rw [e1, (ker ⟨w⁻¹ * g, mul_mem (inv_mem wF) (lH g.2)⟩).1 e, mul_one, hv ⟨w, wF⟩ hw, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
  · refine ⟨⟨(g₀ : G) ^ f, ?_, hgK⟩, ?_⟩
    · exact (Subgroup.pow_mem _ (hW mem).1 f)
    · have e1 : κ' ⟨(g₀ : G) ^ f, Subgroup.pow_mem _ (hW mem).1 f, hgK⟩ = κ (g₀ ^ f) := congrArg κ (Subtype.ext (by simp))
      rw [e1, map_pow, hv _ mem, dg]
      simpa using hf
theorem exists_place_above_degree_one {F F' : Fld} [NumberField F] [NumberField F'] (h : F ≤ F') (w : PrimeWithFrobenius F) (hm : (w.g : G) ∈ Gal F') :
    ∃ w' : PrimeWithFrobenius F', w'.P = w.P ∧ inc h w'.g = w.g ∧ und h w'.v = w.v ∧ fd h w'.v = 1 := by
  obtain ⟨e, f, f0, q, d, -⟩ := WeilDeligneTheory.weil.sub (PolarisedDeformation.pt F w.P w.hP) (PolarisedDeformation.pt F' w.P w.hP) ⟨h, rfl⟩
  have m' : (w.g : G) ∈ WW F' w.P := by
    have : WW F' w.P = WW F w.P ⊓ Gal F' := e
    rw [this]; exact ⟨w.mem, hm⟩
  have dd : deg F w.P w.g = f * deg F' w.P w.g := d _ m'
  rw [w.dg] at dd
  have hf : f = 1 ∧ deg F' w.P w.g = -1 := by
    have u := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (deg F' w.P w.g * -1 : ℤ) (a := (f : ℤ)) (by linarith))
    have f1 : f = 1 := by omega
    subst f1; exact ⟨rfl, by simpa using dd.symm⟩
  refine ⟨⟨w.P, w.hP, ⟨w.g, hm⟩, m', hf.2⟩, rfl, rfl, under_pointPlace h _ _, ?_⟩
  have p1 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt F w.P w.hP)).2.2
  have p2 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt F' w.P w.hP)).2.2
  show fd h (PolarisedDeformation.pt F' w.P w.hP).v = 1
  unfold AutomorphicTensorProduct.fd
  rw [under_pointPlace h w.P w.hP]
  refine (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans ?_
  rw [q, hf.1]; exact Nat.log_pow p1.1 1
end SolubleTowers.PointCocycles
