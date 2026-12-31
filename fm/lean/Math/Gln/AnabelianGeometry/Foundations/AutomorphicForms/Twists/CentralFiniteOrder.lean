import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.FiniteDoubleCosets
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N : B.HDiv ka K} {φ : Fam ka K k → Om}

def InvariantSupportedFunctions (Γ J : Subgroup (Fam ka K k)) (T : Set (Fam ka K k)) : Submodule Om (Fam ka K k → Om) where
  carrier := {f | IsBiInvariant₂ Γ J f ∧ ∀ g, g ∉ T → f g = 0}
  zero_mem' := ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun a b => ⟨fun g x hx h hh => congrArg₂ (· + ·) (a.1 g x hx h hh) (b.1 g x hx h hh), fun g h => by simp [a.2 g h, b.2 g h]⟩
  smul_mem' := fun c _ a => ⟨fun g x hx h hh => congrArg (c * ·) (a.1 g x hx h hh), fun g h => by simp [a.2 g h]⟩

theorem isC0_comp_mul_left_of_mem_center (h : IsCuspFormWithoutCentralCharacter N φ) {y} (ay : IsAdelicFamily y) (hy : y ∈ Subgroup.center (Fam ka K k)) : IsCuspFormWithoutCentralCharacter N fun g => φ (y * g) := by
  have c : ∀ a b, y * (a * b) = a * (y * b) := fun a b => by rw [← mul_assoc, ← Subgroup.mem_center_iff.1 hy, mul_assoc]
  refine ⟨h.1, fun g hg γ => ?_, fun g x hg hx => ?_, fun j a b g hg => ?_⟩
  · simp only [c]; exact h.2.1 _ (adelic_mul ay hg) _
  · simp only [← mul_assoc]; exact h.2.2.1 _ _ (adelic_mul ay hg) hx
  · simp only [c]; exact h.2.2.2 j a b _ (adelic_mul ay hg)

theorem exists_central_pow_invariant (g0 : G0) (fs : CuspFormsFiniteSupport) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
    (h : IsCuspFormWithoutCentralCharacter N φ) {z : Fam ka K k} (az : IsAdelicFamily z) (cz : z ∈ Subgroup.center (Fam ka K k)) {e : ℕ} (he : 1 ≤ e) (dz : IsDeg z e)
    (hz : ∀ g, IsAdelicFamily g → φ (z * g) = φ g) : ∃ M, 1 ≤ M ∧ ∀ g w, IsAdelicFamily g → IsAdelicFamily w → w ∈ Subgroup.center (Fam ka K k) → φ (w ^ M * g) = φ g := by
  obtain ⟨g1, -, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, -, gI⟩ := gN N h.1
  have sp : ∀ g : Fam ka K k, IsAdelicFamily g → IsDeg g (dg g) := fun g hg => epsilon_spec (g1 g g hg hg).2.1.exists
  have un : ∀ g : Fam ka K k, IsAdelicFamily g → ∀ d, IsDeg g d → dg g = d := fun g hg d hd => (g1 g g hg hg).2.1.unique (sp g hg) hd
  let A := AdelicSubgroup ka K k
  let δ : A →* Multiplicative ℤ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (dg g.1)) fun a b =>
    un _ (a * b).2 _ (isDeg_mul_add₂ (sp _ a.2) (sp _ b.2))
  have dp : ∀ g d (m : ℤ), IsAdelicFamily g → IsDeg g d → IsDeg (g ^ m : Fam ka K k) (m * d) := fun g d m hg hd => by
    have a : dg (g ^ m) = m * dg g := map_zpow δ ⟨g, hg⟩ m
    rw [← un g hg d hd, ← a]; exact sp _ (zpow_mem (show g ∈ A from hg) m)
  have zm : ∀ m : ℤ, IsAdelicFamily (z ^ m) := zpow_mem (show z ∈ A from az)
  have hm : ∀ (m : ℤ) g, IsAdelicFamily g → φ (z ^ m * g) = φ g := fun m g hg => by
    have st : ∀ m : ℤ, φ (z ^ (m + 1) * g) = φ (z ^ m * g) := fun m => by
      rw [add_comm, zpow_one_add, mul_assoc, hz _ (adelic_mul (zm m) hg)]
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [st, ih]
    | pred i ih => rw [← st, sub_add_cancel, ih]
  let T : Set (Fam ka K k) := {g | ∃ d ∈ Set.Ico (0 : ℤ) e, IsAdelicFamily g ∧ IsDeg g d ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0}
  obtain ⟨M, hM, H⟩ := exists_central_pow_acts_trivially (InvariantSupportedFunctions (Om := Om) (cG ka ⊤) (AdelicCongruenceSubgroup k N) T) (fun f hf => hf.1)
    (((Set.finite_Ico (0 : ℤ) e).biUnion fun d _ => finite_doubleCosets_cuspForm_support_of_degree fs fr gJ d).subset fun c ⟨f, hf, hc⟩ => by
      obtain ⟨d, hd, a⟩ := not_not.1 (mt (hf.2 _) hc)
      exact Set.mem_biUnion hd a)
  have st : ∀ y, IsAdelicFamily y → y ∈ Subgroup.center (Fam ka K k) → IsDeg y⁻¹ 0 → ∀ f ∈ InvariantSupportedFunctions (Om := Om) (cG ka ⊤) (AdelicCongruenceSubgroup k N) T,
      (fun g => f (y * g)) ∈ InvariantSupportedFunctions (Om := Om) (cG ka ⊤) (AdelicCongruenceSubgroup k N) T := fun y ay cy dy f hf =>
    ⟨fun g x hx u hu => by
      show f _ = f _
      rw [← hf.1 (y * g) x hx u hu]; simp only [← mul_assoc, Subgroup.mem_center_iff.1 cy x],
    fun g hg => hf.2 _ fun ⟨d, hd, a, b, ψ, c, n⟩ => hg ⟨d, hd, (A.mul_mem_cancel_left ay).1 a,
      by simpa using isDeg_mul_add₂ dy b, _, isC0_comp_mul_left_of_mem_center c ay cy, n⟩⟩
  refine ⟨e * M, Nat.mul_pos he hM, fun g w ag aw cw => ?_⟩
  let y := z ^ (-dg w) * w ^ e
  have ay : IsAdelicFamily y := adelic_mul (zm _) (adelic_pow aw e)
  have cy : y ∈ Subgroup.center (Fam ka K k) := mul_mem (zpow_mem cz _) (pow_mem cw _)
  have dy : IsDeg y 0 := by
    have := isDeg_mul_add₂ (dp _ _ (-dg w) az dz) (dp _ _ e aw (sp w aw))
    rwa [zpow_natCast, neg_mul, mul_comm, neg_add_cancel] at this
  let g' := z ^ (-(dg g / e)) * g
  have ag' : IsAdelicFamily g' := adelic_mul (zm _) ag
  have dg' : IsDeg g' (dg g % e) := by
    have := isDeg_mul_add₂ (dp _ _ (-(dg g / e)) az dz) (sp g ag)
    rwa [show -(dg g / e) * e + dg g = dg g % e by rw [Int.emod_def]; ring] at this
  have := H y cy (fun f hf => ⟨st y ay cy (by simpa using dp y 0 (-1) ay dy) f hf, st y⁻¹ (A.inv_mem ay) (inv_mem cy) (by simpa using dy) f hf⟩)
    (cut (dg g % e) φ) ⟨(gI _ φ (isC0_au_top h)).1, fun x hx => by_contra fun n => by
      obtain ⟨a, b⟩ := ite_ne_right_iff.1 n
      exact hx ⟨_, ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, a.1, a.2, φ, h, b⟩⟩ g'
  rw [cut, cut, if_pos ⟨adelic_mul (adelic_pow ay M) ag', by simpa using isDeg_mul_add₂ (dp y 0 M ay dy) dg'⟩, if_pos ⟨ag', dg'⟩, hm _ g ag,
    Commute.mul_pow (Subgroup.mem_center_iff.1 (pow_mem cw e) _), ← pow_mul, ← zpow_natCast (z ^ _), ← zpow_mul, mul_assoc,
    hm _ _ (adelic_mul (adelic_pow aw _) ag'), ← mul_assoc, ← Subgroup.mem_center_iff.1 (pow_mem cw _), mul_assoc,
    hm _ _ (adelic_mul (adelic_pow aw _) ag)] at this
  exact this
end PadicSections.G.FunctionFieldLanglands.B2
