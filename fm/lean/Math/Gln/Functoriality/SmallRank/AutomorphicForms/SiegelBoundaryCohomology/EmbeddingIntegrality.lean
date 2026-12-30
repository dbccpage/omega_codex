import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
theorem integral_of_mem_integralGL {w : Pl F} {g : GL (Fin 4) (Fv w)} (h : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) :
    EntriesInSubring₂ (localIntegerSubring₂ w) g.val ∧ EntriesInSubring₂ (localIntegerSubring₂ w) (g⁻¹).val := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 h
  exact ⟨fun i j => mem_localIntegerSubring₂.2 (Valued.toNormedField.norm_le_one_iff.1 (h1 i j)),
    fun i j => mem_localIntegerSubring₂.2 (Valued.toNormedField.norm_le_one_iff.1 (h2 i j))⟩
theorem mem_maximalCompact_of_integral {w : Pl F} {g : GL (Fin 4) (Fv w)} (h : EntriesInSubring₂ (localIntegerSubring₂ w) g.val) (h' : EntriesInSubring₂ (localIntegerSubring₂ w) (g⁻¹).val) :
    g ∈ TameTaylorWilesSystems.Kx w 4 :=
  Subgroup.subset_closure ⟨fun i j => ⟨mem_localIntegerSubring₂.1 (h i j), mem_localIntegerSubring₂.1 (h' i j)⟩, fun i j h => absurd h (lt_irrefl 0)⟩
theorem integral_of_mem_maximalCompact {w : Pl F} {g : GL (Fin 4) (Fv w)} (h : g ∈ TameTaylorWilesSystems.Kx w 4) :
    EntriesInSubring₂ (localIntegerSubring₂ w) g.val ∧ EntriesInSubring₂ (localIntegerSubring₂ w) (g⁻¹).val := integral_of_mem_integralGL (TameTaylorWilesSystems.S1.maximalCompact_le_integralGL h)
theorem siegel_block {A : Type} [CommRing A] [StarRing A] (Sd : SiegelLeviProjection₃ A) (k : siegel A) :
    (UnitaryLift.mat k.1).toBlocks₂₂ = ((Sd.pr k)⁻¹).valᴴ := by
  have h : UnitaryLift.mat k.1 * UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat k.1)ᴴ = UnitaryLift.EvenFormMatrix 2 A := k.1.2
  have hk : (UnitaryLift.mat k.1).toBlocks₂₁ = 0 := k.2
  have ha := Sd.projectionVal k
  set a := (UnitaryLift.mat k.1).toBlocks₁₁ with ha'
  set b := (UnitaryLift.mat k.1).toBlocks₁₂
  set D := (UnitaryLift.mat k.1).toBlocks₂₂ with hD
  have e : UnitaryLift.mat k.1 = fromBlocks a b 0 D := by
    rw [← hk]; exact (fromBlocks_toBlocks _).symm
  rw [e] at h
  have h2 := congrArg toBlocks₂₁ h
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₂₁] at h2
  simp at h2
  have h3 : ((Sd.pr k)⁻¹).val * a = 1 := by rw [← ha]; exact (Sd.pr k).inv_mul
  have h4 : aᴴ * ((Sd.pr k)⁻¹).valᴴ = 1 := by
    rw [← conjTranspose_mul, h3, conjTranspose_one]
  calc D = D * (aᴴ * ((Sd.pr k)⁻¹).valᴴ) := by rw [h4, Matrix.mul_one]
    _ = ((Sd.pr k)⁻¹).valᴴ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
variable [IsCMField F]
theorem cmp_val (w : Pl F) (g : UUa F) (i j : Fin 4) :
    (unitaryComponent w g).val i j = AutomorphicRepresentationsGL.ev w (g.1.val (ix4.symm i) (ix4.symm j)) := rfl
theorem upperLeftBlock_unitaryComponent (w : Pl F) (g : UUa F) (a b : Fin 2) :
    ulB (unitaryComponent w g).val a b = AutomorphicRepresentationsGL.ev w (g.1.val (.inl a) (.inl b)) := by
  fin_cases a <;> fin_cases b <;> rfl
theorem upperRightBlock_unitaryComponent (w : Pl F) (g : UUa F) (a b : Fin 2) :
    upperRightBlock₂ (unitaryComponent w g).val a b = AutomorphicRepresentationsGL.ev w (g.1.val (.inl a) (.inr b.rev)) := by
  fin_cases a <;> fin_cases b <;> rfl
theorem lowerLeftBlock_unitaryComponent (w : Pl F) (g : UUa F) (a b : Fin 2) :
    lowerLeftBlock (unitaryComponent w g).val a b = AutomorphicRepresentationsGL.ev w (g.1.val (.inr a.rev) (.inl b)) := by
  fin_cases a <;> fin_cases b <;> rfl
theorem lowerRightBlock_unitaryComponent (w : Pl F) (g : UUa F) (a b : Fin 2) :
    lowerRightBlock₂ (unitaryComponent w g).val a b = AutomorphicRepresentationsGL.ev w (g.1.val (.inr a.rev) (.inr b.rev)) := by
  fin_cases a <;> fin_cases b <;> rfl
theorem lowerLeftBlock_unitaryComponent_siegel (w : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : lowerLeftBlock (unitaryComponent w k.1).val = 0 := by
  ext a b
  rw [lowerLeftBlock_unitaryComponent]
  have : k.1.1.val (.inr a.rev) (.inl b) = 0 := congrFun (congrFun k.2 a.rev) b
  rw [this, map_zero]; rfl
theorem unitaryComponent_siegel_mem_integralParabolic (w : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (h : EntriesInSubring₂ (localIntegerSubring₂ w) (unitaryComponent w k.1).val)
    (h' : EntriesInSubring₂ (localIntegerSubring₂ w) ((unitaryComponent w k.1)⁻¹).val) : unitaryComponent w k.1 ∈ Qb (localIntegerSubring₂ w) := by
  refine ⟨lowerLeftBlock_unitaryComponent_siegel w k, ?_, h, h'⟩
  have := lowerLeftBlock_unitaryComponent_siegel w k⁻¹
  simpa using this
theorem upperLeftBlock_section_projection (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ulB (unitaryComponent w (Sa.sec (Sa.pr k)).1).val = ulB (unitaryComponent w k.1).val := by
  ext a b
  rw [upperLeftBlock_unitaryComponent, upperLeftBlock_unitaryComponent, Sa.sec_val]
  have : (UnitaryLift.mH (Sa.pr k)).1.val (.inl a) (.inl b) = (Sa.pr k).val a b := rfl
  rw [this, Sa.projectionVal]; rfl
theorem lowerRightBlock_section_projection (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w : Pl F) (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    lowerRightBlock₂ (unitaryComponent w (Sa.sec (Sa.pr k)).1).val = lowerRightBlock₂ (unitaryComponent w k.1).val := by
  ext a b
  rw [lowerRightBlock_unitaryComponent, lowerRightBlock_unitaryComponent, Sa.sec_val]
  have : (UnitaryLift.mH (Sa.pr k)).1.val (.inr a.rev) (.inr b.rev) = ((Sa.pr k)⁻¹).valᴴ a.rev b.rev := rfl
  rw [this, ← siegel_block Sa k]; rfl
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
theorem transversal {X : Type} (S : Finset X) (c : X → X) (hc : ∀ x ∈ S, c x ∈ S) (hi : ∀ x ∈ S, c (c x) = x)
    (hf : ∀ x ∈ S, c x ≠ x) (x₀ : X) (h₀ : x₀ ∈ S) :
    ∃ (k : ℕ) (wl : Fin (k + 1) → X), wl 0 = x₀ ∧ Function.Injective wl ∧ (∀ i, wl i ∈ S) ∧
      (∀ x ∈ S, ∃ i, x = wl i ∨ x = c (wl i)) ∧ ∀ i j, wl i ≠ c (wl j) := by
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let P : X → Prop := fun x => x = x₀ ∨ (x ≠ c x₀ ∧ x < c x)
  have A : ∀ x ∈ S, P x ∨ P (c x) := by
    intro x hx
    by_cases h1 : x = x₀
    · exact Or.inl (Or.inl h1)
    by_cases h2 : x = c x₀
    · right; left; rw [h2]; exact hi _ h₀
    rcases lt_trichotomy x (c x) with h | h | h
    · exact Or.inl (Or.inr ⟨h2, h⟩)
    · exact absurd h.symm (hf x hx)
    · right; right
      refine ⟨fun e => h1 ?_, by rwa [hi x hx]⟩
      have := congrArg c e
      rwa [hi x hx, hi x₀ h₀] at this
  have Bn : ∀ x ∈ S, ¬ (P x ∧ P (c x)) := by
    rintro x hx ⟨h1 | ⟨h1, h1'⟩, h2 | ⟨h2, h2'⟩⟩
    · subst h1; exact hf _ hx h2
    · subst h1; exact h2 rfl
    · apply h1; rw [← h2, hi x hx]
    · rw [hi x hx] at h2'; exact lt_asymm h1' h2'
  let T := S.filter P
  let T' := T.erase x₀
  have hT' : ∀ x ∈ T', x ∈ S ∧ P x ∧ x ≠ x₀ := fun x hx => by
    have := Finset.mem_erase.1 hx
    exact ⟨(Finset.mem_filter.1 this.2).1, (Finset.mem_filter.1 this.2).2, this.1⟩
  let e := T'.equivFin.symm
  let wl : Fin (T'.card + 1) → X := Fin.cons x₀ fun i => (e i).1
  have hw0 : wl 0 = x₀ := rfl
  have hws : ∀ i : Fin T'.card, wl i.succ = (e i).1 := fun i => rfl
  have hS : ∀ i, wl i ∈ S ∧ P (wl i) := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨h₀, Or.inl rfl⟩
    · rw [hws]; exact ⟨(hT' _ (e j).2).1, (hT' _ (e j).2).2.1⟩
  refine ⟨T'.card, wl, hw0, ?_, fun i => (hS i).1, ?_, ?_⟩
  · intro a b hab
    refine Fin.cases (motive := fun a => wl a = wl b → a = b) ?_ (fun a' => ?_) a hab
    · refine Fin.cases (motive := fun b => wl 0 = wl b → 0 = b) (fun _ => rfl) (fun b' h => ?_) b
      rw [hws, hw0] at h
      exact absurd h.symm (hT' _ (e b').2).2.2
    · refine Fin.cases (motive := fun b => wl a'.succ = wl b → a'.succ = b) (fun h => ?_) (fun b' h => ?_) b
      · rw [hws, hw0] at h
        exact absurd h (hT' _ (e a').2).2.2
      · rw [hws, hws] at h
        rw [e.injective (Subtype.ext h)]
  · have key : ∀ x ∈ S, P x → ∃ i, x = wl i := by
      intro x hx hP
      by_cases h : x = x₀
      · exact ⟨0, h⟩
      · have hm : x ∈ T' := Finset.mem_erase.2 ⟨h, Finset.mem_filter.2 ⟨hx, hP⟩⟩
        refine ⟨(T'.equivFin ⟨x, hm⟩).succ, ?_⟩
        rw [hws]; simp [e]
    intro x hx
    rcases A x hx with h | h
    · obtain ⟨i, hi'⟩ := key x hx h
      exact ⟨i, Or.inl hi'⟩
    · obtain ⟨i, hi'⟩ := key (c x) (hc x hx) h
      refine ⟨i, Or.inr ?_⟩
      rw [← hi', hi x hx]
  · intro i j h
    apply Bn _ (hS j).1
    refine ⟨(hS j).2, ?_⟩
    rw [← h]; exact (hS i).2
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem natCast_mem_conjugatePlace₂ {l : ℕ} {w : Pl F} (h : (l : 𝓞 F) ∈ w.asIdeal) : (l : 𝓞 F) ∈ (cP (E := F) w).asIdeal := by
  have e : w.valuation F (l : F) = (cP (E := F) w).valuation F (l : F) := by
    have := AutomorphyLiftingStatement.val_cPl w (l : F)
    rwa [map_natCast] at this
  have a : ∀ u : Pl F, u.valuation F (l : F) = u.intValuation (l : 𝓞 F) := fun u => by
    have := u.valuation_of_algebraMap (K := F) (l : 𝓞 F)
    simpa using this
  rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem] at h ⊢
  rw [← a] at h ⊢
  rwa [← e]
theorem finite_over {l : ℕ} (hl : l ≠ 0) : {w : Pl F | (l : 𝓞 F) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(l : 𝓞 F)} ≠ 0 := by
    simpa using hl
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_span_singleton]
  exact hw
theorem ext_blocks {A : Type} {g h : Matrix (Fin 4) (Fin 4) A} (h1 : ulB g = ulB h) (h2 : upperRightBlock₂ g = upperRightBlock₂ h)
    (h3 : lowerLeftBlock g = lowerLeftBlock h) (h4 : lowerRightBlock₂ g = lowerRightBlock₂ h) : g = h := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun (congrFun h1 0) 0
  · exact congrFun (congrFun h1 0) 1
  · exact congrFun (congrFun h2 0) 0
  · exact congrFun (congrFun h2 0) 1
  · exact congrFun (congrFun h1 1) 0
  · exact congrFun (congrFun h1 1) 1
  · exact congrFun (congrFun h2 1) 0
  · exact congrFun (congrFun h2 1) 1
  · exact congrFun (congrFun h3 0) 0
  · exact congrFun (congrFun h3 0) 1
  · exact congrFun (congrFun h4 0) 0
  · exact congrFun (congrFun h4 0) 1
  · exact congrFun (congrFun h3 1) 0
  · exact congrFun (congrFun h3 1) 1
  · exact congrFun (congrFun h4 1) 0
  · exact congrFun (congrFun h4 1) 1
def tw {A : Type} (B : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) A := B.submatrix id Fin.rev
theorem tw_tw {A : Type} (B : Matrix (Fin 2) (Fin 2) A) : tw (tw B) = B := by
  ext i j; simp [tw]
theorem tw_add {A : Type} [Add A] (B B' : Matrix (Fin 2) (Fin 2) A) : tw (B + B') = tw B + tw B' := rfl
theorem tw_smul {A : Type} [Mul A] (a : A) (B : Matrix (Fin 2) (Fin 2) A) : tw (a • B) = a • tw B := rfl
theorem unitaryComponent_unipotent (w : Pl F) (T : UnitaryLift.Skew 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    unitaryComponent w (UnitaryLift.nH T) = blockUnipotent (tw (T.1.map (AutomorphicRepresentationsGL.ev w))) := by
  apply Units.ext
  refine ext_blocks ?_ ?_ ?_ ?_
  · rw [upperLeftBlock_blockUnipotent]; refine Matrix.ext fun a b => ?_; rw [upperLeftBlock_unitaryComponent]
    show AutomorphicRepresentationsGL.ev w ((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) a b) = _
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  · rw [upperRightBlock_blockUnipotent]; refine Matrix.ext fun a b => ?_; rw [upperRightBlock_unitaryComponent]; rfl
  · rw [lowerLeftBlock_blockUnipotent]; refine Matrix.ext fun a b => ?_; rw [lowerLeftBlock_unitaryComponent]
    show AutomorphicRepresentationsGL.ev w 0 = _
    simp
  · rw [lowerRightBlock_blockUnipotent]; refine Matrix.ext fun a b => ?_; rw [lowerRightBlock_unitaryComponent]
    show AutomorphicRepresentationsGL.ev w ((1 : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) a.rev b.rev) = _
    by_cases h : a = b
    · subst h; simp
    · have : a.rev ≠ b.rev := fun e => h (Fin.rev_injective e)
      simp [h, this]
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
theorem latt_of_coordinates (habs : LatticeBasisLift) {Γ Λ V G : Type} [Group Γ] [CommRing Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup G]
    (N : Subgroup Γ) (x : Γ → V) (r n : ℕ) (B₀ : Module.Basis (Fin r) Λ V) (κ : G →+ (Fin r → ZMod n))
    (ψ : Multiplicative G ≃* N) (hn : 1 < n) (hΛ : (n : Λ) = 0) (hfg : AddGroup.FG G)
    (htf : ∀ (a : ℕ) (g : G), 0 < a → a • g = 0 → g = 0) (hs : Function.Surjective κ)
    (hk : ∀ g, κ g = 0 ↔ ∃ h, g = n • h)
    (hx : ∀ g : G, x (ψ (Multiplicative.ofAdd g)) = ∑ j, ((κ g j).val : Λ) • B₀ j) : IsLatticeSubgroup Λ N x := by
  obtain ⟨e, B, hB⟩ := habs Λ G V r n κ B₀ hn hΛ hfg htf hs hk
  refine ⟨r, (AddEquiv.toMultiplicative e).trans ψ, B, fun i => ?_⟩
  rw [hB i]
  exact (hx _).symm
section basis
variable {Λ : Type} [CommRing Λ] {k r : ℕ} (e : Fin r ≃ Fin (k + 1) × Fin 2 × Fin 2)
def vEquiv : (Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ) ≃ₗ[Λ] (Fin r → Λ) where
  toFun v j := v (e j).1 (e j).2.1 (e j).2.2.rev
  invFun z i := Matrix.of fun a b => z (e.symm (i, a, b.rev))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext i
    refine Matrix.ext fun a b => ?_
    simp
  right_inv z := by
    funext j
    simp
def vBasis : Module.Basis (Fin r) Λ (Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ) :=
  (Pi.basisFun Λ (Fin r)).map (vEquiv e).symm
theorem sum_vBasis (z : Fin r → Λ) (i : Fin (k + 1)) (a b : Fin 2) :
    (∑ j, z j • vBasis e j) i a b = z (e.symm (i, a, b.rev)) := by
  have h : ∑ j, z j • vBasis (Λ := Λ) e j = (vEquiv e).symm z := by
    have : z = ∑ j, z j • Pi.basisFun Λ (Fin r) j := ((Pi.basisFun Λ (Fin r)).sum_repr z).symm.trans (by simp)
    conv_rhs => rw [this]
    rw [map_sum]
    simp [vBasis]
  rw [h]
  rfl
end basis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem blockUnipotent_zero₂ {A : Type} [CommRing A] : blockUnipotent (0 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockUnipotent, upperBlockNilpotent]
theorem blockUnipotent_neg {A : Type} [CommRing A] (B : Matrix (Fin 2) (Fin 2) A) : blockUnipotent (-B) = (blockUnipotent B)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← blockUnipotent_add, neg_add_cancel, blockUnipotent_zero₂]
def uZero {w : Pl F} (J : Subgroup (TameTaylorWilesSystems.Gv w 4)) : AddSubgroup (Matrix (Fin 2) (Fin 2) (Fv w)) where
  carrier := {B | blockUnipotent (tw B) ∈ J}
  add_mem' {a b} ha hb := by
    show blockUnipotent (tw (a + b)) ∈ J
    rw [tw_add, blockUnipotent_add]; exact J.mul_mem ha hb
  zero_mem' := by
    show blockUnipotent (tw 0) ∈ J
    have : tw (0 : Matrix (Fin 2) (Fin 2) (Fv w)) = 0 := rfl
    rw [this, blockUnipotent_zero₂]; exact J.one_mem
  neg_mem' {a} ha := by
    show blockUnipotent (tw (-a)) ∈ J
    have : tw (-a) = -tw a := rfl
    rw [this, blockUnipotent_neg]; exact J.inv_mem ha
def idx (a b : Fin 2) : Fin 4 := ![![0, 1], ![2, 3]] a b
def unipotentCoordinateMatrix {w : Pl F} {N : ℕ} (c : Fin 4 → TameTaylorWilesSystems.Gv w 4 → ZMod N) (B : Matrix (Fin 2) (Fin 2) (Fv w)) :
    Matrix (Fin 2) (Fin 2) (ZMod N) := Matrix.of fun a b => c (idx a b.rev) (blockUnipotent (tw B))
theorem localCoordinateData_of_level {w : Pl F} {l m : ℕ} {J : Subgroup (TameTaylorWilesSystems.Gv w 4)} (hJ : J ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 4))
    {c : Fin 4 → TameTaylorWilesSystems.Gv w 4 → ZMod (l ^ m)}
    (h2 : ∀ j k k', k ∈ J → k' ∈ J → lowerLeftBlock k.val = 0 → lowerLeftBlock k'.val = 0 → c j (k * k') = c j k + c j k')
    (h3 : ∀ t : Fin 4 → ZMod (l ^ m), ∃ B, blockUnipotent B ∈ J ∧ ∀ j, c j (blockUnipotent B) = t j)
    (h4 : ∀ B, blockUnipotent B ∈ J → ((∀ j, c j (blockUnipotent B) = 0) ↔ blockUnipotent (((l : Fv w) ^ m)⁻¹ • B) ∈ J))
    (h5 : ∀ B, (∀ i j, Valued.v (B i j) ≤ WithZero.exp (-(2 * m + 1 : ℤ))) → blockUnipotent B ∈ J ∧ ∀ j, c j (blockUnipotent B) = 0) :
    LocalCoordinateData w l m (uZero J) (unipotentCoordinateMatrix c) := by
  refine ⟨fun B hB i j => ?_, fun B hB B' hB' => ?_, fun t => ?_, fun B hB => ?_, fun B hB => ?_⟩
  · have h := (integral_of_mem_integralGL (hJ hB)).1
    have e : B i j = upperRightBlock₂ (blockUnipotent (tw B)).val i j.rev := by rw [upperRightBlock_blockUnipotent]; simp [tw]
    rw [e]
    exact mem_localIntegerSubring₂.1 (h _ _)
  · refine Matrix.ext fun a b => ?_
    show c _ (blockUnipotent (tw (B + B'))) = c _ (blockUnipotent (tw B)) + c _ (blockUnipotent (tw B'))
    rw [tw_add, blockUnipotent_add]
    exact h2 _ _ _ hB hB' (lowerLeftBlock_blockUnipotent _) (lowerLeftBlock_blockUnipotent _)
  · obtain ⟨B, hB, ht⟩ := h3 ![t 0 1, t 0 0, t 1 1, t 1 0]
    refine ⟨tw B, ?_, ?_⟩
    · show blockUnipotent (tw (tw B)) ∈ J
      rwa [tw_tw]
    · refine Matrix.ext fun a b => ?_
      show c _ (blockUnipotent (tw (tw B))) = _
      rw [tw_tw, ht]
      fin_cases a <;> fin_cases b <;> rfl
  · have e : (∀ j, c j (blockUnipotent (tw B)) = 0) ↔ unipotentCoordinateMatrix c B = 0 := by
      constructor
      · intro h
        refine Matrix.ext fun a b => ?_
        exact h _
      · intro h j
        have e0 := fun a b => congrFun (congrFun h a) b
        fin_cases j
        · exact e0 0 1
        · exact e0 0 0
        · exact e0 1 1
        · exact e0 1 0
    rw [← e, h4 _ hB]
    rfl
  · have := h5 (tw B) (fun i j => hB _ _)
    refine ⟨this.1, Matrix.ext fun a b => this.2 _⟩
theorem star_map (c : Matrix (Fin 2) (Fin 2) F) :
    (c.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ = (cᴴ).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
  (conjTranspose_map _ (alg_star F)).symm
theorem inverseCongruenceMatrix_mem_skew (M : GLa F 2) {c : Matrix (Fin 2) (Fin 2) F} (hc : cᴴ = -c) :
    inverseCongruenceMatrix M c ∈ UnitaryLift.Skew 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
  unfold inverseCongruenceMatrix
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, star_map, hc,
    Matrix.map_neg _ (map_neg _)]
  simp [Matrix.mul_assoc]
theorem skew_of {c : Matrix (Fin 2) (Fin 2) F} (hc : cᴴ = -c) : c ∈ UnitaryLift.Skew 2 F := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hc
theorem mH_val_eq_fromBlocks {A : Type} [CommRing A] [StarRing A] (a : GL (Fin 2) A) :
    (UnitaryLift.mH a).1.val = fromBlocks a.val 0 0 (a⁻¹).valᴴ := rfl
theorem nH_val_eq_fromBlocks {A : Type} [CommRing A] [StarRing A] (b : UnitaryLift.Skew 2 A) :
    (UnitaryLift.nH b).1.val = fromBlocks 1 b.1 0 1 := rfl
theorem rat_val (g : UUq F) : (unitaryRationalToAdelic F g).1.val = g.1.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
theorem levi_conj_unipotent (M : GLa F 2) {c : Matrix (Fin 2) (Fin 2) F} (hc : cᴴ = -c) :
    (UnitaryLift.mH M)⁻¹ * unitaryRationalToAdelic F (UnitaryLift.nH ⟨c, skew_of hc⟩) * UnitaryLift.mH M = UnitaryLift.nH ⟨inverseCongruenceMatrix M c, inverseCongruenceMatrix_mem_skew M hc⟩ := by
  apply Subtype.ext
  apply Units.ext
  rw [← map_inv]
  show (UnitaryLift.mH M⁻¹).1.val * (unitaryRationalToAdelic F (UnitaryLift.nH ⟨c, skew_of hc⟩)).1.val * (UnitaryLift.mH M).1.val = _
  rw [mH_val_eq_fromBlocks, mH_val_eq_fromBlocks, rat_val, nH_val_eq_fromBlocks, nH_val_eq_fromBlocks, fromBlocks_map]
  have h1 : (M⁻¹).val * M.val = 1 := M.inv_mul
  have h2 : (M⁻¹⁻¹).valᴴ * (M⁻¹).valᴴ = 1 := by
    rw [inv_inv, ← conjTranspose_mul, h1, conjTranspose_one]
  simp [fromBlocks_multiply, h1, h2, inverseCongruenceMatrix]
  rw [← conjTranspose_mul, ← Matrix.coe_units_inv, h1, conjTranspose_one]
theorem siegelUnipotent_add₄ {A : Type} [CommRing A] [StarRing A] (a b : UnitaryLift.Skew 2 A) :
    UnitaryLift.nH (a + b) = UnitaryLift.nH a * UnitaryLift.nH b := by
  apply Subtype.ext
  apply Units.ext
  show (UnitaryLift.nH (a + b)).1.val = (UnitaryLift.nH a).1.val * (UnitaryLift.nH b).1.val
  rw [nH_val_eq_fromBlocks, nH_val_eq_fromBlocks, nH_val_eq_fromBlocks]
  simp [fromBlocks_multiply, add_comm]
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def nF (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) : siegel F := ⟨UnitaryLift.nH ⟨c, skew_of hc⟩, by
  show (UnitaryLift.mat (UnitaryLift.nH _)).toBlocks₂₁ = 0
  rw [UnitaryLift.mat, nH_val_eq_fromBlocks]; exact toBlocks_fromBlocks₂₁ _ _ _ _⟩
variable (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Sq : SiegelLeviProjection₃ F) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  (hι : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) (M : GLa F 2)
def kc (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  (Sa.sec M)⁻¹ * ιP (nF c hc) * Sa.sec M
include hι in
theorem conjUnipotent_val₂ (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) :
    (kc Sa ιP M c hc).1 = UnitaryLift.nH ⟨inverseCongruenceMatrix M c, inverseCongruenceMatrix_mem_skew M hc⟩ := by
  rw [← levi_conj_unipotent M hc]
  unfold kc
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Sa.sec_val, hι]
  rfl
include hι in
theorem pr_kc_eq_one (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) : Sa.pr (kc Sa ιP M c hc) = 1 := by
  apply Units.ext
  rw [Sa.projectionVal, conjUnipotent_val₂ Sa ιP hι, UnitaryLift.mat, nH_val_eq_fromBlocks]
  exact toBlocks_fromBlocks₁₁ _ _ _ _
theorem stab_iff (K : Subgroup (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) :
    nF c hc ∈ stabAt ιP K (Sa.sec M) ↔ kc Sa ιP M c hc ∈ K := by
  constructor <;> intro h <;> simpa [stabAt, kc, MulAut.conj_apply, Subgroup.mem_comap] using h
variable {k : ℕ} (wl : Fin (k + 1) → Pl F) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (K : Subgroup (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
  (hK : ∀ g, g ∈ K ↔ ∀ w, unitaryComponent w g.1 ∈ J w)
  (hJw : ∀ w, w ≠ wl 0 → ∀ B, blockUnipotent B ∈ J w ↔ ∀ i j, Valued.v (B i j) ≤ 1)
  (hJ0 : ∀ B ∈ uZero (J (wl 0)), ∀ i j, Valued.v (B i j) ≤ 1)
include hι in
theorem unitaryComponent_conjUnipotent (w : Pl F) (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) :
    unitaryComponent w (kc Sa ιP M c hc).1 = blockUnipotent (tw (localTMatrix w M c)) := by
  rw [conjUnipotent_val₂ Sa ιP hι, unitaryComponent_unipotent]; rfl
include hι hK hJw hJ0 in
theorem mem_G (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) :
    c ∈ skewLatticeGroup wl M (uZero (J (wl 0))) ↔ kc Sa ιP M c hc ∈ K := by
  rw [hK]
  have hv := fun w => unitaryComponent_conjUnipotent Sa ιP hι M w c hc
  constructor
  · rintro ⟨_, h1, h2⟩ w
    rw [hv]
    rcases eq_or_ne w (wl 0) with rfl | h
    · exact h2
    · exact (hJw w h _).2 fun i j => h1 w i j.rev
  · intro h
    refine ⟨hc, fun w i j => ?_, ?_⟩
    · rcases eq_or_ne w (wl 0) with rfl | hw
      · exact hJ0 _ (by have := h (wl 0); rw [hv] at this; exact this) i j
      · have := (hJw w hw _).1 (by have := h w; rwa [hv] at this) i j.rev
        simpa [tw] using this
    · have := h (wl 0); rw [hv] at this; exact this
abbrev stabilizerLeviKernel : Subgroup (stabAt ιP K (Sa.sec M)) := (Sq.pr.comp (stabAt ιP K (Sa.sec M)).subtype).ker
include hι hK hJw hJ0 in
theorem skewLatticeUnipotent_mem_stabilizer (c : skewLatticeGroup wl M (uZero (J (wl 0)))) : nF c.1 c.2.1 ∈ stabAt ιP K (Sa.sec M) :=
  (stab_iff Sa ιP M K c.1 c.2.1).2 ((mem_G Sa ιP hι M wl J K hK hJw hJ0 c.1 c.2.1).1 c.2)
theorem pr_nF_eq_one (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) : Sq.pr (nF c hc) = 1 := by
  apply Units.ext
  rw [Sq.projectionVal]
  show (UnitaryLift.mat (UnitaryLift.nH _)).toBlocks₁₁ = 1
  rw [UnitaryLift.mat, nH_val_eq_fromBlocks]
  exact toBlocks_fromBlocks₁₁ _ _ _ _
def nHom : Multiplicative (skewLatticeGroup wl M (uZero (J (wl 0)))) →* stabilizerLeviKernel Sa Sq ιP M K := MonoidHom.mk'
  (fun c => ⟨⟨nF (Multiplicative.toAdd c).1 (Multiplicative.toAdd c).2.1,
      skewLatticeUnipotent_mem_stabilizer Sa ιP hι M wl J K hK hJw hJ0 _⟩,
    MonoidHom.mem_ker.2 (pr_nF_eq_one Sq (Multiplicative.toAdd c).1 (Multiplicative.toAdd c).2.1)⟩) fun a b => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact siegelUnipotent_add₄ (A := F) ⟨(Multiplicative.toAdd a).1, skew_of (Multiplicative.toAdd a).2.1⟩
      ⟨(Multiplicative.toAdd b).1, skew_of (Multiplicative.toAdd b).2.1⟩
theorem nHom_bij : Function.Bijective (nHom Sa Sq ιP hι M wl J K hK hJw hJ0) := by
  constructor
  · intro a b h
    have h1 : (nF (Multiplicative.toAdd a).1 (Multiplicative.toAdd a).2.1).1.1.val =
        (nF (Multiplicative.toAdd b).1 (Multiplicative.toAdd b).2.1).1.1.val :=
      congrArg (fun x : stabilizerLeviKernel Sa Sq ιP M K => x.1.1.1.1.val) h
    have h2 : (Multiplicative.toAdd a).1 = (Multiplicative.toAdd b).1 := by
      refine Matrix.ext fun i j => ?_
      exact congrFun (congrFun h1 (.inl i)) (.inr j)
    exact Multiplicative.toAdd.injective (Subtype.ext h2)
  · rintro ⟨⟨γ, hγ⟩, hN⟩
    have hp : Sq.pr γ = 1 := hN
    have h11 : (UnitaryLift.mat γ.1).toBlocks₁₁ = 1 := by rw [← Sq.projectionVal, hp]; rfl
    have h22 : (UnitaryLift.mat γ.1).toBlocks₂₂ = 1 := by rw [siegel_block Sq γ, hp]; simp
    have h21 : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0 := γ.2
    set b := (UnitaryLift.mat γ.1).toBlocks₁₂ with hb
    have e : UnitaryLift.mat γ.1 = fromBlocks 1 b 0 1 := by
      conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat γ.1)]
      rw [h11, h21, h22]
    have h : UnitaryLift.mat γ.1 * UnitaryLift.EvenFormMatrix 2 F * (UnitaryLift.mat γ.1)ᴴ = UnitaryLift.EvenFormMatrix 2 F := γ.1.2
    rw [e] at h
    have h2 := congrArg toBlocks₁₁ h
    simp only [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁] at h2
    simp at h2
    have hc : bᴴ = -b := eq_neg_of_add_eq_zero_right h2
    have hγ' : γ = nF b hc := by
      apply Subtype.ext; apply Subtype.ext; apply Units.ext
      exact e
    have hγ2 : nF b hc ∈ stabAt ιP K (Sa.sec M) := hγ' ▸ hγ
    have hm : b ∈ skewLatticeGroup wl M (uZero (J (wl 0))) :=
      (mem_G Sa ιP hι M wl J K hK hJw hJ0 b hc).2 ((stab_iff Sa ιP M K b hc).1 hγ2)
    exact ⟨Multiplicative.ofAdd ⟨b, hm⟩, Subtype.ext (Subtype.ext hγ'.symm)⟩
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def cmS (w : Pl F) : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GL (Fin 4) (Fv w) := (unitaryComponent w).comp (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype
variable {l m : ℕ} [NeZero (l ^ m)] {Λ : Type} [CommRing Λ] (hΛ : ((l ^ m : ℕ) : Λ) = 0) {k : ℕ}
  {wl : Fin (k + 1) → Pl F} (hr : ∀ i, ResidueIntegerCongruence (wl i) l m)
  (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Sq : SiegelLeviProjection₃ F) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  (hι : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) (M : GLa F 2) (cc : Fin 4 → TameTaylorWilesSystems.Gv (wl 0) 4 → ZMod (l ^ m))
abbrev xS (g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ :=
  xU hΛ hr (fun i => cmS (wl i)) cc g
include hι in
theorem xS_kc_eq_zc (c : Matrix (Fin 2) (Fin 2) F) (hc : cᴴ = -c) (hint : ∀ w i j, Valued.v (localTMatrix w M c i j) ≤ 1)
    (i : Fin (k + 1)) (a b : Fin 2) : xS hΛ hr cc (kc Sa ιP M c hc) i a b =
      zc hΛ (coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c i a b.rev) := by
  have e : ∀ i, cmS (wl i) (kc Sa ιP M c hc) = blockUnipotent (tw (localTMatrix (wl i) M c)) := fun i =>
    unitaryComponent_conjUnipotent Sa ιP hι M (wl i) c hc
  by_cases h : i = 0
  · subst h
    simp only [xS, xU, coordinateReductionTuple, if_true, e]
    fin_cases a <;> fin_cases b <;> rfl
  · simp only [xS, xU, coordinateReductionTuple, if_neg h, e]
    have hT : EntriesInSubring₂ (localIntegerSubring₂ (wl i)) (localTMatrix (wl i) M c) := fun p q => mem_localIntegerSubring₂.2 (hint _ p q)
    have hT' : EntriesInSubring₂ (localIntegerSubring₂ (wl i)) (tw (localTMatrix (wl i) M c)) := fun p q => hT p q.rev
    unfold xf
    rw [upperRightBlock_blockUnipotent, lowerRightBlock_blockUnipotent_inv, Matrix.mul_one, reduceMatrix_apply _ hT', reduceMatrix_apply _ hT]
    rfl
variable (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (K : Subgroup (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
  (hK : ∀ g, g ∈ K ↔ ∀ w, unitaryComponent w g.1 ∈ J w)
  (hJw : ∀ w, w ≠ wl 0 → ∀ B, blockUnipotent B ∈ J w ↔ ∀ i j, Valued.v (B i j) ≤ 1)
  (hJ0 : ∀ B ∈ uZero (J (wl 0)), ∀ i j, Valued.v (B i j) ≤ 1)
  (ρK : K →* Module.End Λ (Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ))
def piL (wl : Fin (k + 1) → Pl F) : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* ∀ i, GL (Fin 4) (Fv (wl i)) :=
  Pi.monoidHom fun i => cmS (wl i)
include hι hK hJw hJ0 in
theorem latt_xS (habs : LatticeBasisLift) (hl1 : 1 < l ^ m)
    (hL : AddGroup.FG (skewLatticeGroup wl M (uZero (J (wl 0)))) ∧
      (∀ t, ∃ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c = t) ∧
      (∀ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), ∀ c' ∈ skewLatticeGroup wl M (uZero (J (wl 0))),
        coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M (c + c') =
          coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c + coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c') ∧
      ∀ c ∈ skewLatticeGroup wl M (uZero (J (wl 0))), coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c = 0 ↔
        ∃ h ∈ skewLatticeGroup wl M (uZero (J (wl 0))), c = (l ^ m : ℕ) • h)
    (hx : ∀ a b : K, xS hΛ hr cc (a * b) = xS hΛ hr cc a + ρK a (xS hΛ hr cc b))
    (hd : ∀ a b : K, piL wl a = piL wl b → xS hΛ hr cc a = xS hΛ hr cc b)
    (hρ : ∀ a : K, Sa.pr a = 1 → ρK a = 1) :
    IsLatticeSubgroup Λ (stabilizerLeviKernel Sa Sq ιP M K) (fun γ => cocycleAtBetaInverse K (piL wl) (xS hΛ hr cc) ((ιP γ.1)⁻¹ * Sa.sec M) -
      cocycleAtBetaInverse K (piL wl) (xS hΛ hr cc) (Sa.sec M)) := by
  obtain ⟨hFG, hsu, hadd, hker⟩ := hL
  let e := (Fintype.equivFin (Fin (k + 1) × Fin 2 × Fin 2)).symm
  let κf : skewLatticeGroup wl M (uZero (J (wl 0))) → (Fin (Fintype.card (Fin (k + 1) × Fin 2 × Fin 2)) → ZMod (l ^ m)) :=
    fun c j => coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c.1 (e j).1 (e j).2.1 (e j).2.2
  have hκ : ∀ a b, κf (a + b) = κf a + κf b := fun a b => by
    funext j
    show coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M (a.1 + b.1) _ _ _ = _
    rw [hadd a.1 a.2 b.1 b.2]; rfl
  refine latt_of_coordinates habs _ _ _ (l ^ m) (vBasis e) (AddMonoidHom.mk' κf hκ)
    (MulEquiv.ofBijective (nHom Sa Sq ιP hι M wl J K hK hJw hJ0) (nHom_bij Sa Sq ιP hι M wl J K hK hJw hJ0))
    hl1 hΛ hFG ?_ ?_ ?_ ?_
  · intro n g hn h
    apply Subtype.ext
    have h1 : n • g.1 = 0 := congrArg Subtype.val h
    refine Matrix.ext fun i j => ?_
    have h2 : n • g.1 i j = 0 := congrFun (congrFun h1 i) j
    rw [nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hn.ne')
  · intro t
    obtain ⟨c, hc, h⟩ := hsu (fun i => Matrix.of fun a b => t (e.symm (i, a, b)))
    refine ⟨⟨c, hc⟩, ?_⟩
    funext j
    show coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M c (e j).1 (e j).2.1 (e j).2.2 = _
    rw [h]
    simp
  · intro g
    constructor
    · intro h
      have h0 : coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M g.1 = 0 := by
        funext i
        refine Matrix.ext fun a b => ?_
        have := congrFun h (e.symm (i, a, b))
        simpa [κf] using this
      obtain ⟨h1, h2, h3⟩ := (hker g.1 g.2).1 h0
      exact ⟨⟨h1, h2⟩, Subtype.ext h3⟩
    · rintro ⟨h, rfl⟩
      have h0 := (hker _ ((l ^ m) • h).2).2 ⟨h.1, h.2, rfl⟩
      funext j
      show coordinateReductionTuple wl (fun i => localIntegerReduction (hr i)) (unipotentCoordinateMatrix cc) M ((l ^ m) • h).1 (e j).1 (e j).2.1 (e j).2.2 = 0
      rw [h0]; rfl
  · intro g
    have hc := g.2.1
    have hmem : kc Sa ιP M g.1 hc ∈ K := (mem_G Sa ιP hι M wl J K hK hJw hJ0 g.1 hc).1 g.2
    let kk : K := ⟨(kc Sa ιP M g.1 hc)⁻¹, K.inv_mem hmem⟩
    have e1 : (ιP (nF g.1 hc))⁻¹ * Sa.sec M = Sa.sec M * kk.1 := by
      simp [kk, kc, mul_assoc]
    have hk : ρK kk⁻¹ = 1 := hρ _ (by
      have := pr_kc_eq_one Sa ιP hι M g.1 hc
      simpa [kk] using this)
    have e2 := yfun_mul_sub_of_act_inv_eq_one K (piL wl) ρK (xS hΛ hr cc) hx hd (Sa.sec M) kk hk
    have e3 : (ιP (nF g.1 hc))⁻¹ * Sa.sec M = Sa.sec M * kk.1 := e1
    show cocycleAtBetaInverse K (piL wl) (xS hΛ hr cc) ((ιP (nF g.1 hc))⁻¹ * Sa.sec M) - _ = _
    rw [e3, e2]
    have e4 : ((kk⁻¹ : K) : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = kc Sa ιP M g.1 hc := by simp [kk]
    rw [e4]
    funext i
    refine Matrix.ext fun a b => ?_
    rw [xS_kc_eq_zc hΛ hr Sa ιP hι M cc g.1 hc g.2.2.1, sum_vBasis, zc_apply_eq_natCast_val]
    simp [κf, e]
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
theorem det_reduceMatrix {A Λ : Type} [CommRing A] [CommRing Λ] {O : Subring A} (φ : O →+* Λ)
    {X : Matrix (Fin 2) (Fin 2) A} (hX : EntriesInSubring₂ O X) (hd : X.det ∈ O) : (rM O φ X).det = φ ⟨X.det, hd⟩ := by
  rw [det_fin_two, reduceMatrix_apply φ hX, reduceMatrix_apply φ hX, reduceMatrix_apply φ hX, reduceMatrix_apply φ hX, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg φ (Subtype.ext (by simp [det_fin_two]))
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem cong_star {w : Pl F} {m : ℕ} {d : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {n : ℤ} (h : CongruentIntModPow (cP (E := F) w) m (AutomorphicRepresentationsGL.ev (cP (E := F) w) d) n) :
    CongruentIntModPow w m (AutomorphicRepresentationsGL.ev w (star d)) n := by
  unfold CongruentIntModPow at *
  have h1 := (UnitaryLift.cA F).val (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (cP (E := F) w)
  have h2 : Valued.v (AutomorphicRepresentationsGL.ev (cP (E := F) (cP (E := F) w)) (star (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) =
      Valued.v (AutomorphicRepresentationsGL.ev w (star (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) :=
    congrArg (fun u : Pl F => Valued.v (AutomorphicRepresentationsGL.ev u (star (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F))))) (AutomorphyLiftingStatement.cPl_cPl w)
  have h3 : Valued.v (AutomorphicRepresentationsGL.ev (cP (E := F) (cP (E := F) w)) (star (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) =
      Valued.v (AutomorphicRepresentationsGL.ev (cP (E := F) w) (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := h1
  have h4 : AutomorphicRepresentationsGL.ev w (star (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F))) = AutomorphicRepresentationsGL.ev w (star d) - (n : Fv w) := by
    rw [star_sub, star_intCast, map_sub, map_intCast]
  have h5 : AutomorphicRepresentationsGL.ev (cP (E := F) w) (d - (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = AutomorphicRepresentationsGL.ev (cP (E := F) w) d - (n : Fv (cP (E := F) w)) := by
    rw [map_sub, map_intCast]
  rw [← h4, ← h2, h3, h5]
  exact h
variable {l m : ℕ} [NeZero (l ^ m)] {Λ : Type} [CommRing Λ] (hΛ : ((l ^ m : ℕ) : Λ) = 0) {k : ℕ}
  {wl : Fin (k + 1) → Pl F} (hr : ∀ i, ResidueIntegerCongruence (wl i) l m)
theorem phi_cong (i : Fin (k + 1)) (x : localIntegerSubring₂ (wl i)) {n : ℤ} (h : CongruentIntModPow (wl i) m x.1 n) : phi hΛ hr i x = (n : Λ) := by
  show zc hΛ (localIntegerReduction (hr i) x) = _
  rw [localIntegerReduction_eq (hr i) x h, zc_intCast]
theorem upperLeftBlock_component_section (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w : Pl F) (g : GLa F 2) :
    ulB (cmS w (Sa.sec g)).val = (localComponentGL w g).val := by
  refine Matrix.ext fun a b => ?_
  show ulB (unitaryComponent w (Sa.sec g).1).val a b = _
  rw [upperLeftBlock_unitaryComponent, Sa.sec_val]
  rfl
theorem lowerRightBlock_component_section_inv (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w : Pl F) (g : GLa F 2) (a b : Fin 2) :
    lowerRightBlock₂ ((cmS w (Sa.sec g))⁻¹).val a b = AutomorphicRepresentationsGL.ev w (star (g.val b.rev a.rev)) := by
  rw [← map_inv, ← map_inv]
  show lowerRightBlock₂ (unitaryComponent w (Sa.sec g⁻¹).1).val a b = _
  rw [lowerRightBlock_unitaryComponent, Sa.sec_val]
  have : (UnitaryLift.mH g⁻¹).1.val (.inr a.rev) (.inr b.rev) = ((g⁻¹)⁻¹).valᴴ a.rev b.rev := rfl
  rw [this, inv_inv]
  rfl
theorem det_lowerRightBlock_component_section_inv (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w : Pl F) (g : GLa F 2) :
    (lowerRightBlock₂ ((cmS w (Sa.sec g))⁻¹).val).det = AutomorphicRepresentationsGL.ev w (star g.val.det) := by
  rw [det_fin_two, det_fin_two, lowerRightBlock_component_section_inv, lowerRightBlock_component_section_inv, lowerRightBlock_component_section_inv, lowerRightBlock_component_section_inv]
  have r0 : (0 : Fin 2).rev = 1 := rfl
  have r1 : (1 : Fin 2).rev = 0 := rfl
  rw [r0, r1, star_sub, star_mul', star_mul', map_sub, map_mul, map_mul]
  ring
theorem exists_half_of_conjStable_places (Js : Finset (Pl F)) (hw : ∀ w ∈ Js, (l : 𝓞 F) ∈ w.asIdeal ∧ cP (E := F) w ∈ Js)
    (hinj : Function.Injective wl) (hc : ∀ i j, wl i ≠ cP (E := F) (wl j))
    (hall : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (E := F) (wl i))
    (f : Pl F → Λ) :
    Js.card = 2 * (Finset.univ.filter fun i => wl i ∈ Js).card ∧
    ∏ w ∈ Js, f w = ∏ i ∈ Finset.univ.filter (fun i => wl i ∈ Js), (f (wl i) * f (cP (E := F) (wl i))) := by
  set T := Finset.univ.filter fun i => wl i ∈ Js with hT
  have hcinj : Function.Injective fun i => cP (E := F) (wl i) := fun a b h =>
    hinj ((Function.LeftInverse.injective AutomorphyLiftingStatement.cPl_cPl) h)
  have e : Js = T.image wl ∪ T.image fun i => cP (E := F) (wl i) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_image, hT, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i, rfl | rfl⟩ := hall w (hw w h).1
      · exact Or.inl ⟨i, h, rfl⟩
      · refine Or.inr ⟨i, ?_, rfl⟩
        have := (hw _ h).2
        have e' : cP (E := F) (cP (E := F) (wl i)) = wl i := AutomorphyLiftingStatement.cPl_cPl _
        rwa [e'] at this
    · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩)
      · exact h
      · exact (hw _ h).2
  have hd : Disjoint (T.image wl) (T.image fun i => cP (E := F) (wl i)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, _, h⟩ := Finset.mem_image.1 h2
    exact hc i j h.symm
  constructor
  · conv_lhs => rw [e]
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ hcinj]
    ring
  · conv_lhs => rw [e]
    rw [Finset.prod_union hd, Finset.prod_image (fun a _ b _ h => hinj h),
      Finset.prod_image (fun a _ b _ h => hcinj h), Finset.prod_mul_distrib]
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
variable {F : Type} [Field F] [NumberField F]
theorem integral_blockUnipotent {w : Pl F} {B : Matrix (Fin 2) (Fin 2) (Fv w)} (hB : ∀ i j, Valued.v (B i j) ≤ 1) :
    EntriesInSubring₂ (localIntegerSubring₂ w) (blockUnipotent B).val := by
  intro i j
  refine (localIntegerSubring₂ w).add_mem ?_ ?_
  · rw [Matrix.one_apply]; split_ifs
    · exact (localIntegerSubring₂ w).one_mem
    · exact (localIntegerSubring₂ w).zero_mem
  · fin_cases i <;> fin_cases j <;> first | exact (localIntegerSubring₂ w).zero_mem | exact mem_localIntegerSubring₂.2 (hB _ _)
theorem integral_blockUnipotent_inv {w : Pl F} {B : Matrix (Fin 2) (Fin 2) (Fv w)} (hB : ∀ i j, Valued.v (B i j) ≤ 1) :
    EntriesInSubring₂ (localIntegerSubring₂ w) ((blockUnipotent B)⁻¹).val := by
  rw [← blockUnipotent_neg]
  exact integral_blockUnipotent fun i j => by simpa using hB i j
theorem entry_unip {w : Pl F} {B : Matrix (Fin 2) (Fin 2) (Fv w)} (h : EntriesInSubring₂ (localIntegerSubring₂ w) (blockUnipotent B).val) (i j : Fin 2) :
    Valued.v (B i j) ≤ 1 := by
  have e : B i j = upperRightBlock₂ (blockUnipotent B).val i j := by rw [upperRightBlock_blockUnipotent]
  rw [e]
  exact mem_localIntegerSubring₂.1 (h _ _)
theorem six_unit {Λ : Type} [CommRing Λ] {l m : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    IsUnit (6 : Λ) := by
  have hnd : ¬ l ∣ 6 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases l <;> revert h hl <;> decide
  have hc : Nat.Coprime 6 (l ^ m) := Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hnd).symm
  have hi : IsCoprime ((6 : ℕ) : ℤ) ((l ^ m : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  obtain ⟨a, b, h⟩ := hi
  have h2 := congrArg (fun z : ℤ => (z : Λ)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hΛ, mul_zero, add_zero, Int.cast_one] at h2
  have h3 : ((a : Λ)) * 6 = 1 := by simpa using h2
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h3)
theorem root_sum {S₀ Λ : Type} [CommRing S₀] [CommRing Λ] (n : ℕ) [Algebra (GeometricSumRing S₀ n) Λ]
    (hroot : algebraMap (GeometricSumRing S₀ n) Λ (AdjoinRoot.root _) = 1) : (n : Λ) = 0 := by
  have h0 : ∑ i ∈ Finset.range n, (AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S₀)) ^ i = 0 := by
    have := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S₀)
    simpa [Polynomial.eval₂_finsetSum] using this
  have := congrArg (algebraMap (GeometricSumRing S₀ n) Λ) h0
  simpa [map_sum, hroot] using this
variable [IsCMField F]
theorem siegel_projection_section {A : Type} [CommRing A] [StarRing A] (Sd : SiegelLeviProjection₃ A) (g : GL (Fin 2) A) : Sd.pr (Sd.sec g) = g := by
  apply Units.ext
  rw [Sd.projectionVal, Sd.sec_val, UnitaryLift.mat, mH_val_eq_fromBlocks]
  exact toBlocks_fromBlocks₁₁ _ _ _ _
theorem mH_ratGL_eq_ratUU_mH (g : GLq F 2) : UnitaryLift.mH (rationalToAdelicGL₅ F 2 g) = unitaryRationalToAdelic F (UnitaryLift.mH g) := by
  apply Subtype.ext
  apply Units.ext
  show (UnitaryLift.mH (rationalToAdelicGL₅ F 2 g)).1.val = (unitaryRationalToAdelic F (UnitaryLift.mH g)).1.val
  rw [mH_val_eq_fromBlocks, rat_val, mH_val_eq_fromBlocks, fromBlocks_map, ← map_inv]
  have e1 : (rationalToAdelicGL₅ F 2 g).val = g.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  have e2 : (rationalToAdelicGL₅ F 2 g⁻¹).val = (g⁻¹).val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  rw [e1, e2, star_map]
  simp
theorem siegel_projection_rational_embedding (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Sq : SiegelLeviProjection₃ F) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hι : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) (γ : siegel F) : Sa.pr (ιP γ) = rationalToAdelicGL₅ F 2 (Sq.pr γ) := by
  apply Units.ext
  rw [Sa.projectionVal, hι]
  have e1 : (rationalToAdelicGL₅ F 2 (Sq.pr γ)).val = (Sq.pr γ).val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  rw [e1, Sq.projectionVal]
  rfl
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SiegelIntegralityBlocks
set_option maxHeartbeats 1000000 in
theorem siegelStratumEmbedding_of_components (h1 : Emb) (h3 : SiegEx) (hRes : ResMap) (hBk : BocksteinDataExists) (hAbs : LatticeBasisLift) (hW : ParabolicLocalCoordinates) (hBl : BlocksU)
    (hLat : SkewLatticeProperties) : SiegelStratumEmbedding₂ := by
  intro F _ _ _ l m S₀ Λ T _ _ _ _ _ J J' L LM Sa ιP w₀ lam χ₀ Js aP aM b q hl h5 hm hall hroot honto hι hLev hLK hLMK
    hw₀ hFSX hJm hJmc hJl hprK hsecK hunip hchi hJs hχ hop hsup hb
  have : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hl1 : 1 < l ^ m := Nat.one_lt_pow hm.ne' hl.one_lt
  have hΛ : ((l ^ m : ℕ) : Λ) = 0 := root_sum (S₀ := S₀) (l ^ m) hroot
  obtain ⟨k, wl, hw0, hinj, hSw, hcov, hcc⟩ := transversal (finite_over (F := F) hl.ne_zero).toFinset
    (fun w => cP (E := F) w) (fun w hw => by simpa using natCast_mem_conjugatePlace₂ (by simpa using hw))
    (fun w _ => AutomorphyLiftingStatement.cPl_cPl w) (fun w hw => (hall w (by simpa using hw)).2) w₀ (by simpa using hw₀)
  subst hw0
  have hover : ∀ i, (l : 𝓞 F) ∈ (wl i).asIdeal := fun i => by simpa using hSw i
  have hcov' : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → ∃ i, w = wl i ∨ w = cP (E := F) (wl i) := fun w hw =>
    hcov w (by simpa using hw)
  have hr : ∀ i, ResidueIntegerCongruence (wl i) l m := fun i => hRes F (wl i) l m hl (hall _ (hover i)).1
  obtain ⟨cc, c1, c2, c3, c4, c5⟩ := hW F (wl 0) l m (J (wl 0)) lam hl h5 hm (hall _ hw₀).1 hFSX
  let Sq : SiegelLeviProjection₃ F := (h3 F).some
  let LP := L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype
  have hK : ∀ g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), g ∈ LP.K ↔ ∀ w, unitaryComponent w g.1 ∈ J w := fun g => by
    show g.1 ∈ L.K ↔ _
    rw [hLK]
    simp [unitaryProductLevel₃, Subgroup.mem_iInf]
  have hJJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w => (hLev.1 w).2
  have hJw : ∀ w, w ≠ wl 0 → ∀ B, blockUnipotent B ∈ J w ↔ ∀ i j, Valued.v (B i j) ≤ 1 := fun w hw B =>
    ⟨fun h i j => entry_unip (integral_of_mem_integralGL (hJJ w h)).1 i j,
      fun h => hunip w hw _ (mem_maximalCompact_of_integral (integral_blockUnipotent h) (integral_blockUnipotent_inv h)) (upperLeftBlock_blockUnipotent B) (lowerRightBlock_blockUnipotent B) (lowerLeftBlock_blockUnipotent B)⟩
  have hLev0 : LocalCoordinateData (wl 0) l m (uZero (J (wl 0))) (unipotentCoordinateMatrix cc) := localCoordinateData_of_level (hJJ _) c2 c3 c4 c5
  have hJ0 := hLev0.int
  have hLatM := fun M : GLa F 2 => hLat F l m k wl M (uZero (J (wl 0))) (unipotentCoordinateMatrix cc) (fun i => localIntegerReduction (hr i)) hl h5 hm hall
    hover hcov' hinj hcc (fun i x => localIntegerReduction_eq_zero_iff (hr i) (hall _ (hover i)).1.2.2 x) hLev0
  let s : LM.K →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Sa.sec.comp LM.K.subtype
  have hne : ∀ i, i ≠ 0 → J (wl i) = TameTaylorWilesSystems.Kx (wl i) 4 := fun i h =>
    (hJl (wl i) (hover i) (fun e => h (hinj e))).1
  have hqb : ∀ i, i ≠ 0 → ∀ g : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), g ∈ LP.K → cmS (wl i) g ∈ Qb (localIntegerSubring₂ (wl i)) := fun i h g hg => by
    have h2 := (hK g).1 hg (wl i)
    rw [hne i h] at h2
    exact unitaryComponent_siegel_mem_integralParabolic (wl i) g (integral_of_mem_maximalCompact h2).1 (integral_of_mem_maximalCompact h2).2
  have hs : ∀ i, i ≠ 0 → ∀ r, cmS (wl i) (s r) ∈ Qb (localIntegerSubring₂ (wl i)) := fun i h r =>
    hqb i h _ (hsecK r.1 r.2)
  let prK : LP.K →* LM.K := (Sa.pr.comp LP.K.subtype).codRestrict LM.K fun g => hprK g.1 g.2
  let cm := fun i => cmS (wl i)
  let A := upperLeftReductionTuple hΛ hr s cm hs
  let D := lowerRightReductionTuple hΛ hr s cm hs
  let Js' := Finset.univ.filter fun i => wl i ∈ Js
  have hJs' : ∀ w ∈ Js, (l : 𝓞 F) ∈ w.asIdeal ∧ cP (E := F) w ∈ Js := fun w hw => ⟨(hJs w hw).1, (hJs w hw).2.1⟩
  have hcard : Js.card = 2 * Js'.card := (exists_half_of_conjStable_places (Λ := Λ) Js hJs' hinj hcc hcov' fun _ => 1).1
  obtain ⟨B, B', hρ, hρ', hξ', hξ, hφ⟩ := hBl Λ LM.K k b (2 * Js.card + b) A D Js' (six_unit hl h5 hΛ) hb
    (by simpa [Js'] using fun h => (hJs _ h).2.2 rfl)
    (fun r => ⟨upperLeftReductionTuple_zero hΛ hr s cm hs r, lowerRightReductionTuple_zero hΛ hr s cm hs r⟩) (by omega)
  let ρK : LP.K →* Module.End Λ (Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ) := B.ρ.comp prK
  have hxc : ∀ a b' : LP.K, xS hΛ hr cc (a * b') = xS hΛ hr cc a + ρK a (xS hΛ hr cc b') := fun a b' => by
    funext i
    have := tupleCocycle_mul hΛ hr LP.K prK s cm cc hs (fun i h g => hqb i h g.1 g.2)
      (fun i _ g => ⟨upperLeftBlock_section_projection Sa (wl i) g.1, lowerRightBlock_section_projection Sa (wl i) g.1⟩)
      (fun j x y => c2 j _ _ ((hK x.1).1 x.2 _) ((hK y.1).1 y.2 _) (lowerLeftBlock_unitaryComponent_siegel _ x.1) (lowerLeftBlock_unitaryComponent_siegel _ y.1)) a b' i
    rw [Pi.add_apply]
    show _ = _ + B.ρ (prK a) _ i
    rw [hρ]
    exact this
  have hxd : ∀ a b' : LP.K, piL wl a = piL wl b' → xS hΛ hr cc a = xS hΛ hr cc b' := fun a b' h =>
    xU_congr hΛ hr cm cc fun i => congrFun h i
  let lamK : LP.K →* Multiplicative (ZMod (l ^ m)) :=
    lam.comp (((cmS (wl 0)).comp LP.K.subtype).codRestrict (J (wl 0)) fun g => (hK g.1).1 g.2 _)
  have hlk : ∀ a b' : LP.K, piL wl a = piL wl b' → lamK a = lamK b' := fun a b' h =>
    congrArg lam (Subtype.ext (congrFun h 0))
  let ell := ellOfBeta LP.K (piL wl) lamK
  let lv : (Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ) →ₗ[Λ] Λ :=
    { toFun := fun v => -(v 0 0 0)
      map_add' := fun a b' => by
        show -(a 0 0 0 + b' 0 0 0) = _
        ring
      map_smul' := fun c v => by
        show -(c * v 0 0 0) = c * -(v 0 0 0)
        ring }
  have hlv : ∀ g : LP.K, lv (xS hΛ hr cc g) = -((Multiplicative.toAdd (lamK g)).val : Λ) := fun g => by
    show -(xS hΛ hr cc g 0 0 0) = _
    have h2 : xS hΛ hr cc g 0 0 0 = zc hΛ (cc 0 (cmS (wl 0) g)) := by
      simp only [xS, xU, if_true]; rfl
    have h4 := c1 (cmS (wl 0) g.1) ((hK g.1).1 g.2 _) (lowerLeftBlock_unitaryComponent_siegel _ g.1)
    rw [h2, h4, zc_apply_eq_natCast_val]
    rfl
  have h3n : 3 ≤ l ^ m := by
    have := Nat.le_self_pow hm.ne' l
    omega
  have hodd : Odd (l ^ m) := (hl.odd_of_ne_two (by omega)).pow
  let χ' : LP.K →* S₀ˣ := χ₀.comp prK
  have hfac : ∀ g, (LP.χ g : GeometricSumRing S₀ (l ^ m)) = AdjoinRoot.of _ (χ' g : S₀) * AdjoinRoot.root _ ^
      (Multiplicative.toAdd (lamK g)).val := fun g => by
    have h2 := hchi g.1 ((hK g.1).1 g.2 _) (hprK g.1 g.2) g.2
    have gK : g.1.1 ∈ L.K := g.2
    rw [Level.chi, dif_pos gK] at h2
    exact h2
  obtain ⟨Z, hZ⟩ := hBk (l ^ m) S₀ Λ (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) LP lamK χ' ell h3n hodd hroot honto hfac
    (fun g k' => ellOfBeta_mul LP.K (piL wl) lamK hlk g k')
  have idet : ∀ {w : Pl F} {X : Matrix (Fin 2) (Fin 2) (Fv w)}, EntriesInSubring₂ (localIntegerSubring₂ w) X → X.det ∈ localIntegerSubring₂ w := fun {w X} h => by
    rw [det_fin_two]
    exact (localIntegerSubring₂ w).sub_mem ((localIntegerSubring₂ w).mul_mem (h _ _) (h _ _)) ((localIntegerSubring₂ w).mul_mem (h _ _) (h _ _))
  have hchr : ∀ g : LP.K, algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (LP.χ g : GeometricSumRing S₀ (l ^ m)) * (B.ξ (prK g) : Λ) =
      algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (LM.χ (prK g) : GeometricSumRing S₀ (l ^ m)) := fun g => by
    have hn : ∀ w ∈ Js, ∃ n : ℤ, CongruentIntModPow w m (localComponentGL w (prK g).1).val.det n := fun w hw => by
      obtain ⟨hlw, _, hne0⟩ := hJs w hw
      have h2 := (hK _).1 (hsecK (prK g).1 (prK g).2) w
      rw [(hJl w hlw hne0).1] at h2
      have hi : EntriesInSubring₂ (localIntegerSubring₂ w) (ulB (cmS w (Sa.sec (prK g).1)).val) := fun a b' => (integral_of_mem_maximalCompact h2).1 _ _
      rw [upperLeftBlock_component_section] at hi
      exact (hRes F w l m hl (hall w hlw).1).1 _ (mem_localIntegerSubring₂.1 (idet hi))
    choose! n hnn using hn
    have hξv : (B.ξ (prK g) : Λ) = ∏ w ∈ Js, (n w : Λ) ^ 2 := by
      rw [hξ, (exists_half_of_conjStable_places Js hJs' hinj hcc hcov' fun w => (n w : Λ) ^ 2).2]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiJ : wl i ∈ Js := (Finset.mem_filter.1 hi).2
      have hi0 : i ≠ 0 := fun h => (hJs _ hiJ).2.2 (by rw [h])
      have dA : (A (prK g) i).val.det = (n (wl i) : Λ) := by
        show (upperLeftReductionTuple hΛ hr s cm hs (prK g) i).val.det = _
        rw [upperLeftReductionTuple_val_of_ne hΛ hr s cm hs hi0]
        have hX := intU (hs i hi0 (prK g))
        rw [det_reduceMatrix _ hX (idet hX)]
        refine phi_cong hΛ hr i _ ?_
        show CongruentIntModPow _ _ (ulB (cmS (wl i) (Sa.sec (prK g).1)).val).det _
        rw [upperLeftBlock_component_section]
        exact hnn _ hiJ
      have dD : (((D (prK g) i)⁻¹ : GL (Fin 2) Λ)).val.det = (n (cP (E := F) (wl i)) : Λ) := by
        show (((lowerRightReductionTuple hΛ hr s cm hs (prK g) i)⁻¹ : GL (Fin 2) Λ)).val.det = _
        rw [lowerRightReductionTuple_inv_val_of_ne hΛ hr s cm hs hi0]
        have hX := entriesInSubring_lowerRightBlock (Subgroup.inv_mem _ (hs i hi0 (prK g)))
        rw [det_reduceMatrix _ hX (idet hX)]
        refine phi_cong hΛ hr i _ ?_
        show CongruentIntModPow _ _ (lowerRightBlock₂ ((cmS (wl i) (Sa.sec (prK g).1))⁻¹).val).det _
        rw [det_lowerRightBlock_component_section_inv]
        apply cong_star
        have h2 := hnn (cP (E := F) (wl i)) (hJs _ hiJ).2.1
        have e : (localComponentGL (cP (E := F) (wl i)) (prK g).1).val.det = AutomorphicRepresentationsGL.ev (cP (E := F) (wl i)) (prK g).1.val.det :=
          ((AutomorphicRepresentationsGL.ev (cP (E := F) (wl i))).map_det (prK g).1.val).symm
        rwa [e] at h2
      rw [dA, dD, mul_pow]
    rw [hχ (prK g) n hnn, hfac g, map_mul, map_pow, hroot, one_pow, mul_one, hξv]
    rfl
  let X : Strat ιP (rationalToAdelicGL₅ F 2) LP LM B :=
    { pr := Sa.pr
      sec := Sa.sec
      prq := Sq.pr
      leviSection := Sq.sec
      projectionSection := siegel_projection_section Sa
      proj_leviSection := siegel_projection_section Sq
      stratumProjectionRational := siegel_projection_rational_embedding Sa Sq ιP hι
      sec_rat := fun γ => Subtype.ext (by rw [Sa.sec_val, hι, Sq.sec_val, mH_ratGL_eq_ratUU_mH])
      prK := fun g hg => hprK g hg
      secK := fun g hg => hsecK g hg
      chr := hchr
      y := cocycleAtBetaInverse LP.K (piL wl) (xS hΛ hr cc)
      yK := fun g g' k' => act_yfun_mul_sub_yfun_mul LP.K (piL wl) ρK _ hxc hxd g g' k'
      lat := fun M => latt_xS hΛ hr Sa Sq ιP hι M cc J LP.K hK hJw hJ0 ρK hAbs hl1 (hLatM M) hxc hxd (fun a h => by
        have e : prK a = 1 := Subtype.ext h
        show B.ρ (prK a) = 1
        rw [e, map_one]) }
  exact h1 (GeometricSumRing S₀ (l ^ m)) Λ _ (siegel F) (GLq F 2) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (GLa F 2) T ιP (rationalToAdelicGL₅ F 2) LP LM
    (2 * Js.card + b) B B' X aP aM q (l ^ m) Z lv hρ' hξ' (fun v => hφ v)
    (fun g g' => by
      rw [hZ]
      exact lv_yfun_sub_eq_ellOfBeta_sub LP.K (piL wl) (xS hΛ hr cc) lamK hΛ lv hlv g g') hop
    (fun t h hh g => yfun_mul_of_proj_eq_one LP.K (piL wl) _ hxd g h (funext fun i => hsup t h hh (wl i) (hover i)))
end SiegelIntegralityBlocks
end ArithmeticGroupCohomology
end
end
