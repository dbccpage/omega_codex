import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.AdelesAndModules
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isAdelicFamily_mul₃ {k : ℕ} {g h : Fam ka K k} (a : IsAdelicFamily g) (b : IsAdelicFamily h) : IsAdelicFamily (g * h) :=
  (a.union b).subset fun V hV => not_and_or.1 fun e => hV (mul_mem e.1 e.2)

theorem moduleIndexDegree_of_constantExtension : E0 → E1 → ModuleIndexDegree := by
  intro h _ ka K _ _ _ X _ _ _ k hX _ T A A' δ D a b hT hA hA' ia ib hD hd hv
  have H := placesAboveFinite_of_nonempty h hX hT
  have := H.fin
  have hq : 2 ≤ Nat.card X.kb := Finite.one_lt_card
  have a1 : IsAdelicFamily (1 : ExtendedMatrixFamily X k) := B2.ad_of_forall_mem_Kx fun _ => one_mem _
  have m0 : M0 X T k = FamilyModule T 1 := by
    rw [(mo_iff_ad_and_eq_familyModule.1 (isModuleOfFamily_standardModule (k := k) H 1)).2.2]
    ext v
    exact forall₂_congr fun V hV => by simp [hV]
  rw [m0] at hA hA' ia ib
  have ex : ∀ (A : AffineRingSubmodule X T k) (a : ℕ), A ≤ FamilyModule T 1 → ix X T A (FamilyModule T 1) = Nat.card X.kb ^ a → ∃ g, IsAdelicFamily g ∧ (∀ V, liesOverSet X T V → g V = 1) ∧ A = FamilyModule T g ∧ IsDeg g a := fun A a hA ia => by
    obtain ⟨g, g1, g2, rfl⟩ := exists_eq_familyModule_of_index_ne_zero H a1 hA (by rw [ia]; positivity)
    obtain ⟨d, hd⟩ := exists_isDeg H.F g1
    obtain ⟨d0, e⟩ := ix_familyModule_eq_card_pow_deg H a1 g1 (fun V hV => (g2 V hV).symm) hA (d := d) (by simpa using hd)
    have := Nat.pow_right_injective hq (ia.symm.trans e)
    exact ⟨g, g1, g2, rfl, (show d = a by omega) ▸ hd⟩
  obtain ⟨g, g1, g2, rfl, g3⟩ := ex A a hA ia
  obtain ⟨g', g1', g2', rfl, g3'⟩ := ex A' b hA' ib
  let u : ExtendedMatrixFamily X k := fun V => if liesOverSet X T V then (1 : ExtendedMatrixFamily X k) V else (cst δ * g' : ExtendedMatrixFamily X k) V
  have u1 : IsAdelicFamily u := isAdelicFamily_ite H (isAdelicFamily_mul₃ (isAdelicFamily_const H.F δ) g1') 1
  have u2 : ∀ v, δ.val *ᵥ v ∈ FamilyModule T u ↔ v ∈ FamilyModule T g' := fun v => forall₂_congr fun V hV => by
    simp only [u, if_neg hV]; exact mulVec_mem_columnLattice_mul_iff (h := δ) (g := g' V)
  have u3 : FamilyModule T u ≤ FamilyModule T g := fun v q => by
    have e : δ.val *ᵥ (δ⁻¹.val *ᵥ v) = v := by rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [← e] at q ⊢
    exact hv _ ((u2 _).1 q)
  let c : ExtendedMatrixFamily X k := fun V => if liesOverSet X T V then δ else 1
  have c1 : IsDeg c D.deg := ⟨D, rfl, fun V t ht => by
    have := hD V t ht
    by_cases q : liesOverSet X T V
    · rw [if_pos (show ∃ x ∈ T, liesOverPlace₄ X x V from q)] at this; simp only [c, if_pos q]; exact this
    · rw [if_neg (show ¬ ∃ x ∈ T, liesOverPlace₄ X x V from q)] at this; simp [c, q, this]⟩
  obtain ⟨e, he⟩ := exists_isDeg H.F (isAdelicFamily_mul₃ (isAdelicFamily_inv₂ g1) u1)
  have d1 := isDeg_mul c1 (isDeg_mul g3 he)
  rw [mul_inv_cancel_left, show c * u = cst δ * g' from funext fun V => by
    by_cases q : liesOverSet X T V <;> simp [c, u, q, g2', cst]] at d1
  have d2 := isDeg_unique H.F d1 (isDeg_mul (isDeg_cst_zero H.F δ) g3')
  obtain rfl : e = 0 := by omega
  have := (ix_familyModule_eq_card_pow_deg H g1 u1 (fun V hV => by simp [u, hV, g2 V hV]) u3 he).2
  rw [Int.toNat_zero, pow_zero, ix, AddSubgroup.relIndex_eq_one] at this
  exact fun v => ⟨fun q => (u2 v).1 (this q), hv v⟩

end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
