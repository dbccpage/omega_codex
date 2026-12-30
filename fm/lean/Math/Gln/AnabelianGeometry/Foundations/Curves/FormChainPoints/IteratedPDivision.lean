import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.FamilyStatements
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PrimeToPDescent
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PowersSeparablyClosed

noncomputable section

open Classical

namespace PadicSections.G.IteratedPDivision

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FrobeniusPowerFamilies

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem powerIntermediateField_le_of_le (p : ℕ) (L : Subfield k) {i₁ i₂ j : ℕ} (h₁ : i₁ ≤ j) (h₂ : i₂ ≤ j) (h : i₁ ≤ i₂) :
    PowerSubfieldExtension (Ω := Ω) p L i₂ j h₂ ≤ PowerSubfieldExtension p L i₁ j h₁ := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, powerSubfield_antitone p L h ha, rfl⟩

theorem le_k0 (p : ℕ) (L : Subfield k) {i j : ℕ} (h : i ≤ j) :
    PowerSubfieldExtension (Ω := Ω) p L i j h ≤ k0 (Lpw p j L) k Ω := by
  rintro _ ⟨a, -, rfl⟩
  exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩

theorem isSepClosed_powerIntermediateField {p : ℕ} (hp : p.Prime) [CharP k p] (L : Subfield k) [IsSepClosed L] {i j : ℕ} (h : i ≤ j) :
    IsSepClosed (PowerSubfieldExtension (Ω := Ω) p L i j h) := by
  have : IsSepClosed (Lpw p i L) := PadicSections.G.FrobeniusPowerSepClosed.isSepClosed_powerSubfield hp L _
  let φ : Lpw p i L →+* PowerSubfieldExtension (Ω := Ω) p L i j h :=
    { toFun := fun x => ⟨algebraMap k Ω x, ⟨x, x.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hsurj : Function.Surjective φ := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  exact PadicSections.G.FrobeniusPowerSepClosed.sepClosed_of_equiv (RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩)

theorem k0_rad {p : ℕ} (L : Subfield k) (hL : SL p L) {m j : ℕ} (h : m ≤ j) :
    ∀ a ∈ k0 (Lpw p j L) k Ω, ∃ e : ℕ, a ^ p ^ e ∈ PowerSubfieldExtension (Ω := Ω) p L m j h := by
  intro a ha
  obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 ha
  obtain ⟨e, he⟩ := hL.2 c
  refine ⟨e + m, ⟨c ^ p ^ (e + m), ?_, ?_⟩⟩
  · rw [pow_add, pow_mul]
    exact Subfield.subset_closure ⟨_, he, rfl⟩
  · show algebraMap k Ω (c ^ p ^ (e + m)) = (algebraMap k Ω c) ^ p ^ (e + m)
    rw [map_pow]

theorem rad_of_fg {p : ℕ} (hp : p.Prime) [CharP Ω p] {K : Type} [Field K] [Algebra K Ω]
    (M E : IntermediateField K Ω) (hfg : E.FG) (h : ∀ a ∈ E, ∃ e : ℕ, a ^ p ^ e ∈ M) :
    ∃ e : ℕ, ∀ a ∈ E, a ^ p ^ e ∈ M := by
  have : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar Ω p := ExpChar.prime hp
  obtain ⟨S, hS⟩ := hfg
  have hS' : ∀ s ∈ S, ∃ e : ℕ, s ^ p ^ e ∈ M := fun s hs =>
    h s (hS ▸ IntermediateField.subset_adjoin K _ hs)
  choose! f hf using hS'
  refine ⟨S.sup f, ?_⟩
  let Me : IntermediateField K Ω :=
    (M.toSubfield.comap (iterateFrobenius Ω p (S.sup f))).toIntermediateField (fun c => by
      show iterateFrobenius Ω p (S.sup f) (algebraMap K Ω c) ∈ M
      rw [iterateFrobenius_def, ← map_pow]
      exact M.algebraMap_mem _)
  have hMe : ∀ a : Ω, a ∈ Me ↔ a ^ p ^ (S.sup f) ∈ M := fun a => by
    show iterateFrobenius Ω p (S.sup f) a ∈ M ↔ _
    rw [iterateFrobenius_def]
  have hle : E ≤ Me := by
    rw [← hS]
    refine IntermediateField.adjoin_le_iff.2 fun s hs => ?_
    rw [SetLike.mem_coe, hMe]
    have h1 : f s ≤ S.sup f := Finset.le_sup hs
    have h2 : p ^ S.sup f = p ^ f s * p ^ (S.sup f - f s) := by
      rw [← pow_add, Nat.add_sub_cancel' h1]
    rw [h2, pow_mul]
    exact pow_mem (hf s hs) _
  intro a ha
  exact (hMe a).1 (hle ha)

variable {p : ℕ} (L : Subfield k)

theorem divisorFieldOfDefinition_le_of_prime_nsmul_le (hRP : PadicSections.G.FamilyStatements.PDivisionFieldPowerBound) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (hL : SL p L) {j : ℕ}
    (hUj : IsUniversalDomain p (Lpw p j L) k Ω) (C' : Cv (Lpw p j L) Ω) (hC' : C'.IsCurveModel) (i : ℕ) (h1 : i + (C'.g + 1) ≤ j)
    (Y : C'.Dv) (hY : Y ∈ B.DegreeZeroDivisors Ω C'.F) (hYk : C'.fl Y ≤ k0 (Lpw p j L) k Ω)
    (hpY : C'.fl (p • Y) ≤ PowerSubfieldExtension p L (i + (C'.g + 1)) j h1) : C'.fl Y ≤ PowerSubfieldExtension p L i j (by omega) := by
  have : Fact p.Prime := ⟨hp⟩
  haveI hk : CharP k p := hU.1
  haveI : ExpChar k p := ExpChar.prime hp
  haveI : IsSepClosed L := hL.1
  have hr := hRP p (Lpw p j L) k Ω hp hUj C' hC' (PowerSubfieldExtension p L (i + (C'.g + 1)) j h1) (isSepClosed_powerIntermediateField hp L h1)
    (le_k0 p L h1) (k0_rad L hL h1) Y hY hYk hpY
  intro z hz
  obtain ⟨c, rfl⟩ := AlgHom.mem_fieldRange.1 (hYk hz)
  obtain ⟨a, ha, hae⟩ := hr _ hz
  have hac : a = c ^ p ^ (C'.g + 1) := by
    apply (algebraMap k Ω).injective
    rw [hae, map_pow]
    rfl
  obtain ⟨e, heL, rfl⟩ := PadicSections.G.FrobeniusPowerSeparableRoot.exists_root_of_mem_powerSubfield hp L (i + (C'.g + 1)) ha
  have hce : c = e ^ p ^ i := by
    apply (iterateFrobenius k p (C'.g + 1)).injective
    rw [iterateFrobenius_def, iterateFrobenius_def, ← hac, ← pow_mul, ← pow_add]
  refine ⟨e ^ p ^ i, Subfield.subset_closure ⟨e, heL, rfl⟩, ?_⟩
  rw [← hce]
  rfl

theorem fl_le_Eo_of_fl_pow_smul_le (hRP : PadicSections.G.FamilyStatements.PDivisionFieldPowerBound) (hJ5 : J5) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (hL : SL p L) {j : ℕ}
    (hUj : IsUniversalDomain p (Lpw p j L) k Ω) (C' : Cv (Lpw p j L) Ω) (hC' : C'.IsCurveModel) :
    ∀ (b i : ℕ) (h : i + b * (C'.g + 1) ≤ j) (Y : C'.Dv), Y ∈ B.DegreeZeroDivisors Ω C'.F → C'.fl Y ≤ k0 (Lpw p j L) k Ω →
      C'.fl ((p ^ b : ℕ) • Y) ≤ PowerSubfieldExtension p L (i + b * (C'.g + 1)) j h → C'.fl Y ≤ PowerSubfieldExtension p L i j (by omega) := by
  intro b
  induction b with
  | zero =>
    intro i h Y _ _ hY
    simpa using hY
  | succ b ih =>
    intro i h Y hY hYk hpY
    have hb : (b + 1) * (C'.g + 1) = b * (C'.g + 1) + (C'.g + 1) := by ring
    have h1 : i + (C'.g + 1) ≤ j := by omega
    have h2 : i + (C'.g + 1) + b * (C'.g + 1) ≤ j := by omega
    have hpYk : C'.fl (p • Y) ≤ k0 (Lpw p j L) k Ω := by
      refine le_trans ?_ hYk
      have := PadicSections.G.DivisorFieldPrimeToPDescent.divisorFieldOfDefinition_zsmul_le hJ5 hp hUj C' hC' hY (p : ℤ)
      rwa [natCast_zsmul] at this
    have hpY' : C'.fl ((p ^ b : ℕ) • (p • Y)) ≤ PowerSubfieldExtension p L (i + (C'.g + 1) + b * (C'.g + 1)) j h2 := by
      rw [smul_smul, ← pow_succ]
      refine le_trans hpY (powerIntermediateField_le_of_le p L _ _ ?_)
      omega
    have h3 := ih (i + (C'.g + 1)) h2 (p • Y) ((B.DegreeZeroDivisors Ω C'.F).nsmul_mem hY _) hpYk hpY'
    exact divisorFieldOfDefinition_le_of_prime_nsmul_le L hRP hp hU hL hUj C' hC' i h1 Y hY hYk h3

end PadicSections.G.IteratedPDivision
