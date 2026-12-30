import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.FiniteDoubleCosets
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.ElementaryDivisors
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem ms_comp_involution {G : Type} [Group G] {Γ J : Subgroup G} (α : G →* G) (hα : ∀ x, α (α x) = x) (hΓ : ∀ x ∈ Γ, α x ∈ Γ)
    (hJ : ∀ x ∈ J, α x ∈ J) {f : G → Om} (hf : IsBiInvariant₂ Γ J f) : ms Γ J (fun g => f (α g)) = ms Γ J f := by
  have c1 : ∀ g, Nat.card (DoubleCosetStabilizer Γ J (α g)) = Nat.card (DoubleCosetStabilizer Γ J g) := fun g => Nat.card_congr
    ⟨fun x => ⟨⟨α x.1, hΓ _ x.1.2⟩, by simpa [hα] using hJ _ x.2⟩, fun x => ⟨⟨α x.1, hΓ _ x.1.2⟩, by simpa using hJ _ x.2⟩,
      fun x => Subtype.ext (Subtype.ext (hα _)), fun x => Subtype.ext (Subtype.ext (hα _))⟩
  have c2 : ∀ g, ∀ γ ∈ Γ, ∀ h ∈ J, Nat.card (DoubleCosetStabilizer Γ J (γ * g * h)) = Nat.card (DoubleCosetStabilizer Γ J g) := fun g γ hγ h hh =>
    (Nat.card_congr ((MulAut.conj (⟨γ, hγ⟩ : Γ)).toEquiv.subtypeEquiv fun x => by
      have : (γ * g * h)⁻¹ * (γ * x * γ⁻¹) * (γ * g * h) = h⁻¹ * ((g⁻¹ * x * g) * h) := by group
      change _ ↔ (γ * g * h)⁻¹ * (γ * x * γ⁻¹) * (γ * g * h) ∈ J
      rw [this, mul_mem_cancel_left (inv_mem hh), mul_mem_cancel_right hh])).symm
  let F : DoubleCosetQuotient₃ Γ J → Om := Quot.lift (fun g => f g / (Nat.card (DoubleCosetStabilizer Γ J g) : Om)) (by
    rintro g _ ⟨γ, hγ, h, hh, rfl⟩; simp only [hf g γ hγ h hh, c2 g γ hγ h hh])
  let m : DoubleCosetQuotient₃ Γ J → DoubleCosetQuotient₃ Γ J := Quot.map α (by
    rintro g _ ⟨γ, hγ, h, hh, rfl⟩; exact ⟨_, hΓ _ hγ, _, hJ _ hh, by simp only [map_mul]⟩)
  have hm : Function.Involutive m := by
    rintro ⟨g⟩; exact congrArg (Quot.mk _) (hα g)
  refine finsum_eq_of_bijective m hm.bijective fun c => ?_
  have e1 : F (m (Quot.mk _ c.out)) = F (Quot.mk _ (m c).out) := by rw [Quot.out_eq, Quot.out_eq]
  rw [← c1]; exact e1

def DualInvolutionHom : Fam ka K k →* Fam ka K k := MonoidHom.mk' dv fun a b => by
  funext V; simp only [dv_apply_eq_inverseTransposeHom, Pi.mul_apply, map_mul]

theorem dv_mul₃ (a b : Fam ka K k) : dv (a * b) = dv a * dv b := DualInvolutionHom.map_mul a b
theorem dv_dv₂ (a : Fam ka K k) : dv (dv a) = a := by
  funext V; simp only [dv_apply_eq_inverseTransposeHom, inverseTransposeHom_inverseTransposeHom]
theorem dualInvolution_const (γ) : dv (cst γ : Fam ka K k) = cst (InverseTransposeHom γ) := by
  funext V; rw [dv_apply_eq_inverseTransposeHom]; rfl
theorem dualInvolution_mem_level {N} {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel N h) : IsInPrincipalCongruenceLevel N (dv h) := fun V => by
  rw [dv_apply_eq_inverseTransposeHom]
  refine ⟨(inverseTransposeHom_mem_Kg_iff (O := V.1) _).2 (hh V).1, fun t ht i j => ?_⟩
  have := (cong_inv₂ (hh V)).2 t ht j i
  rw [Matrix.sub_apply, ← Matrix.transpose_one] at this
  exact this
theorem dualInvolution_degree {d} {g : Fam ka K k} (hg : IsDeg g d) : IsDeg (dv g) (-d) := by
  obtain ⟨D, h1, h2⟩ := isDeg_inv hg
  refine ⟨D, h1, fun V t ht => ?_⟩
  rw [dv_apply_eq_inverseTransposeHom, ← h2 V t ht]
  exact congrArg _ (Matrix.det_transpose _)
omit [Field Om] in
theorem au_top_comp_dv {N} {φ : Fam ka K k → Om} (h : IsLeftRightInvariantOfLevel ⊤ N φ) : IsLeftRightInvariantOfLevel ⊤ N fun g => φ (dv g) := ⟨h.1, fun g hg γ _ x hx => by
  simp only [dv_mul₃, dualInvolution_const]
  exact h.2 _ (adelic_dual hg) _ trivial _ (dualInvolution_mem_level hx)⟩

def BlockSignMatrix (K : Type) [Field K] (k j : ℕ) : Matrix (Fin k) (Fin k) K := Matrix.diagonal fun a => if (a : ℕ) < j then 1 else -1

theorem blockSignMatrix_mul_self (j) : BlockSignMatrix K k j * BlockSignMatrix K k j = 1 := by
  rw [BlockSignMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext a; split_ifs <;> simp

def ReversedBlockSignElement (K : Type) [Field K] (k j : ℕ) : GL (Fin k) K :=
  ⟨(BlockSignMatrix K k j).submatrix Fin.revPerm (Equiv.refl _), (BlockSignMatrix K k j).submatrix (Equiv.refl _) Fin.revPerm,
    by rw [Matrix.submatrix_mul_equiv, blockSignMatrix_mul_self, Matrix.submatrix_one_equiv],
    by rw [Matrix.submatrix_mul_equiv, blockSignMatrix_mul_self, Matrix.submatrix_one_equiv]⟩

theorem conj_transposeInverse_unipotent {j : ℕ} {n : GL (Fin k) K} {u : Fin k → Fin k → K}
    (hn : ∀ a b, n.val a b = if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then u a b else 0) :
    (ReversedBlockSignElement K k j * InverseTransposeHom n * (ReversedBlockSignElement K k j)⁻¹).val = n.val.transpose.submatrix Fin.rev Fin.rev ∧
      ∀ V : P ka K, (∀ a b, u a b ∈ V.1) → n ∈ Kx k V := by
  let U : Matrix (Fin k) (Fin k) K := Matrix.of fun a b => if (a : ℕ) < j ∧ j ≤ b then u a b else 0
  have e : n.val = 1 + U := by
    ext a b
    rw [hn, Matrix.add_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h
      have : ¬ ((a : ℕ) < j ∧ j ≤ a) := by omega
      simp only [U, Matrix.of_apply, if_neg this, if_true, add_zero]
    · simp only [U, Matrix.of_apply, if_neg h, zero_add]
  have u2 : U * U = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [U, Matrix.of_apply]
    split_ifs with h1 h2
    · omega
    all_goals simp
  have su : BlockSignMatrix K k j * U.transpose * BlockSignMatrix K k j = -U.transpose := by
    ext a b
    simp only [BlockSignMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, U, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> first | omega | simp
  have i : (n⁻¹).val = 1 - U := Units.inv_eq_of_mul_eq_one_right (by
    rw [e, add_mul, mul_sub, mul_sub, u2]; simp)
  refine ⟨?_, fun V hu => ?_⟩
  swap
  · have hU : ∀ a b, U a b ∈ V.1 := fun a b => by
      simp only [U, Matrix.of_apply]; split_ifs; exacts [hu a b, zero_mem _]
    refine mem_Kx_of_sub_one_mem (fun a b => ?_) fun a b => ?_
    · rw [e, add_sub_cancel_left]; exact hU a b
    · rw [i, sub_sub_cancel_left]; exact neg_mem (hU a b)
  change (BlockSignMatrix K k j).submatrix Fin.revPerm (Equiv.refl _) * (n⁻¹).val.transpose.submatrix (Equiv.refl _) (Equiv.refl _) *
    (BlockSignMatrix K k j).submatrix (Equiv.refl _) Fin.revPerm = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, i, e, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
    mul_sub, sub_mul, mul_one, su, blockSignMatrix_mul_self, sub_neg_eq_add]
  rfl

theorem isAdelicFamily_of_unipotent_entries (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {j : ℕ} {u : Fin k × Fin k → P ka K → K} {n : Fam ka K k} (h : IsParabolicUnipotentBlock j u n) (hu : AdV u) : IsAdelicFamily n :=
  (Set.finite_iUnion fun p => finite_nonintegral_places_of_adele hB (hu p)).subset fun V hV => by_contra fun H => hV
    ((conj_transposeInverse_unipotent (u := fun a b => u (a, b) V) (h V)).2 V fun a b => by_contra fun e => H (Set.mem_iUnion.2 ⟨(a, b), e⟩))

theorem dual_involution_holds : CuspFormDualInvolution := by
  intro ka K Om _ _ _ _ gen K0 om ψ k hF N d φ
  have := hF.1
  have hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K := FunctionFieldLFunctionRoots.base_holds ka K hF.2.1
  obtain ⟨-, g2, g3⟩ := adelic_group_properties_holds ka K Om gen K0 om ψ k hF
  refine ⟨fun h => ⟨h.1, fun g hg γ => ?_, fun g x hg hx => ?_, fun j j0 jk g hg => ?_⟩, fun h => ?_⟩
  · simp only [dv_mul₃, dualInvolution_const]; exact h.2.1 _ (adelic_dual hg) _
  · simp only [dv_mul₃]; exact h.2.2.1 _ _ (adelic_dual hg) (dualInvolution_mem_level hx)
  · obtain ⟨D₀, hD⟩ := h.2.2.2 (k - j) (by omega) (by omega) _ (adelic_mul (g2 (ReversedBlockSignElement K k j)).1 (adelic_dual hg))
    refine ⟨D₀, fun D hle R hR nu hnu => ?_⟩
    let σ : (Fin k × Fin k → R) → (Fin k × Fin k → R) := fun u ab => u (ab.2.rev, ab.1.rev)
    have hσ : Function.Involutive σ := fun u => by funext ab; simp [σ]
    rw [← hD D hle R hR (fun u => cst (ReversedBlockSignElement K k j) * dv (nu (σ u)) * (cst (ReversedBlockSignElement K k j))⁻¹) fun u V a b => ?_]
    · refine (Fintype.sum_bijective σ hσ.bijective _ _ fun u => ?_).symm
      rw [mul_assoc, inv_mul_cancel_left, mul_assoc, ← dv_mul₃]
      exact h.2.1 _ (adelic_dual (adelic_mul (isAdelicFamily_of_unipotent_entries hB (hnu _) fun p => hR.1 _ (σ u p).2) hg)) _
    · have := (conj_transposeInverse_unipotent (ka := ka) (u := fun a b => (σ u (a, b)).1 V) (hnu (σ u) V)).1
      rw [← dv_apply_eq_inverseTransposeHom] at this
      refine (congrFun (congrFun this a) b).trans ((hnu (σ u) V _ _).trans ?_)
      have e1 : b.rev = a.rev ↔ a = b := Fin.rev_inj.trans eq_comm
      have e2 : ((b.rev : ℕ) < j ∧ j ≤ a.rev) ↔ ((a : ℕ) < k - j ∧ k - j ≤ b) := by
        have := a.2; have := b.2; simp only [Fin.val_rev]; omega
      simp only [e1, e2, σ, Fin.rev_rev]
  · obtain ⟨-, -, -, g4⟩ := g3 N h.1
    rw [(g4 _ _ (au_top_comp_dv h)).2, (g4 _ _ h).2, ← ms_comp_involution DualInvolutionHom dv_dv₂ ?_ ?_ (g4 d _ h).1]
    · congr 1; funext g
      refine if_congr ⟨fun e => ⟨adelic_dual e.1, ?_⟩, fun e => ?_⟩ rfl rfl
      · have := dualInvolution_degree e.2; rwa [neg_neg] at this
      · rw [← dv_dv₂ g]; exact ⟨adelic_dual e.1, dualInvolution_degree e.2⟩
    · intro x hx
      obtain ⟨γ, rfl⟩ := (mem_constantFamilies_iff x).1 hx
      exact (mem_constantFamilies_iff _).2 ⟨_, (dualInvolution_const γ).symm⟩
    · exact fun x hx => (mem_congruenceSubgroup_iff_level _ _).2 (dualInvolution_mem_level ((mem_congruenceSubgroup_iff_level _ _).1 hx))
end PadicSections.G.FunctionFieldLanglands.B2
