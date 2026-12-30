import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.TensorFactorization
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Semisimplicity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.ExtendRepresentation
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open CompactMatrixGroups
variable {E G : Type} [Field E] [Group G] {d e : ℕ} {H : Subgroup G} {σ : H →* Matrix (Fin e) (Fin e) E} (hσ : Submodule.span E (Set.range σ) = ⊤)
include hσ
theorem eq_zero_of_intertwiner_mulVec_eq_zero {P : Matrix (Fin d) (Fin e) E} (h0 : P ≠ 0) (A : H → Matrix (Fin d) (Fin d) E) (h : ∀ x, A x * P = P * σ x) (v) (hv : P *ᵥ v = 0) : v = 0 := by
  have := (eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hσ (B := replicateCol Unit v) (by
    rintro _ ⟨x, rfl⟩
    rw [← h, Matrix.mul_assoc, ← replicateCol_mulVec, hv]; simp)).resolve_left h0
  simpa using this
variable [H.Normal] {ρ : G →* Matrix (Fin d) (Fin d) E} {P : Matrix (Fin d) (Fin e) E}
theorem exists_leftInverse_intertwiner [CharZero E] (hρ : Submodule.span E (Set.range ρ) = ⊤) (h0 : P ≠ 0) (h : ∀ x : H, ρ x * P = P * σ x) :
    ∃ P' : Matrix (Fin e) (Fin d) E, P' * P = 1 ∧ ∀ x : H, P' * ρ x = σ x * P' := by
  obtain ⟨W, hW, s⟩ := semisimpleOfExactInvariants_holds E G H (Fin d → E) (toLinAlgEquiv'.toMonoidHom.comp ρ) (fun W hW => by
    rcases eq_or_ne W ⊥ with rfl | n
    · exact ⟨⊤, isCompl_bot_top, fun _ _ _ _ => trivial⟩
    obtain ⟨v, hv, v0⟩ := W.exists_mem_ne_zero_of_ne_bot n
    obtain rfl : W = ⊤ := eq_top_iff.2 fun w _ => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
      have := linearMap_apply_eq_zero_of_span_eq_top hρ (W.mkQ.comp ((mulVecBilin E E).flip v)) (by
        rintro _ ⟨g, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (hW g v hv)) (vecMulVec w (Pi.single i (v i)⁻¹))
      convert (Submodule.Quotient.mk_eq_zero _).1 this
      simp [vecMulVec_mulVec, inv_mul_cancel₀ hi]
    exact ⟨⊥, isCompl_top_bot, fun _ _ _ h => by simp_all⟩) (LinearMap.range (toLin' P)) (by
      rintro g hg _ ⟨v, rfl⟩
      exact ⟨σ ⟨g, hg⟩ *ᵥ v, by simp [← h]⟩)
  have i : Function.Injective (toLin' P) := (injective_iff_map_eq_zero _).2 (eq_zero_of_intertwiner_mulVec_eq_zero hσ h0 _ h)
  let f := LinearMap.linearProjOfIsCompl W _ i hW
  have f1 : ∀ v, f (P *ᵥ v) = v := LinearMap.linearProjOfIsCompl_apply_left W _ i hW
  have f2 : ∀ v ∈ W, f v = 0 := fun v hv => LinearMap.linearProjOfIsCompl_apply_right W _ i hW ⟨v, hv⟩
  refine ⟨LinearMap.toMatrix' f, toLin'.injective (LinearMap.ext fun v => by simp [toLin'_mul, f1]), fun x => toLin'.injective (LinearMap.ext fun v => ?_)⟩
  obtain ⟨_, ⟨a, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := v)))
  have : f (ρ x *ᵥ w) = 0 := f2 _ (s x x.2 w hw)
  simp only [toLin'_mul, toLin'_toMatrix', LinearMap.comp_apply, map_add, toLin'_apply, f1, f2 w hw, this, mulVec_mulVec, h]
  simp [← mulVec_mulVec, f1]
theorem exists_intertwiner_stable_sup_zpowers [IsAlgClosed E] (h0 : P ≠ 0) (h : ∀ x : H, ρ x * P = P * σ x) (g : G) (hg : ∀ x, (σ (MulAut.conjNormal g x)).trace = (σ x).trace) :
    ∃ P : Matrix (Fin d) (Fin e) E, P ≠ 0 ∧ (∀ x : H, ρ x * P = P * σ x) ∧ ∀ k ∈ H ⊔ Subgroup.zpowers g, ∃ τ : Matrix (Fin e) (Fin e) E, ρ k * P = P * τ := by
  let c := MulAut.conjNormal (H := H) g
  obtain ⟨Q, hQ⟩ := SystemDescentConjugation.sn σ.toHomUnits (σ.toHomUnits.comp c.toMonoidHom) hσ (by rw [← hσ]; congr 1; exact c.surjective.range_comp σ) hg
  have hQ' : ∀ x, σ (c x) = Q * σ x * Q⁻¹.val := fun x => congrArg Units.val (hQ x)
  let U : Submodule E (Matrix (Fin d) (Fin e) E) := ⟨⟨⟨{u | ∀ x : H, ρ x * u = u * σ x}, fun a b x => by
    rw [Matrix.mul_add, Matrix.add_mul, a x, b x]⟩, by simp⟩, fun r _ a x => by simp [a x]⟩
  let T : Module.End E U := ⟨⟨fun v => ⟨ρ g * v.1 * Q⁻¹.val, fun y => by
      obtain ⟨x, rfl⟩ := c.surjective y
      rw [hQ', Matrix.mul_assoc _ Q⁻¹.val, mul_assoc, Units.inv_mul_cancel_left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul,
        Matrix.mul_assoc (ρ g), ← v.2, ← Matrix.mul_assoc, ← map_mul]
      simp [c]⟩, fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])⟩, fun _ _ => Subtype.ext (by simp)⟩
  have : Nontrivial U := ⟨⟨P, h⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩
  obtain ⟨l, hl⟩ := T.exists_eigenvalue
  obtain ⟨⟨u, hu⟩, hv⟩ := hl.exists_hasEigenvector
  have u0 : u ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have e1 : ρ g * u * Q⁻¹.val = l • u := congrArg Subtype.val hv.apply_eq_smul
  have e2 : ρ g * u = u * (l • Q.val) := by rw [Matrix.mul_smul, ← Matrix.smul_mul, ← e1, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have e3 : u = ρ g⁻¹ * u * (l • Q.val) := by rw [Matrix.mul_assoc, ← e2, ← Matrix.mul_assoc, ← map_mul]; simp
  have l0 : l ≠ 0 := by rintro rfl; exact u0 (by simpa using e3)
  have m : ∀ a b, (∃ τ : Matrix (Fin e) (Fin e) E, ρ a * u = u * τ) → (∃ τ : Matrix (Fin e) (Fin e) E, ρ b * u = u * τ) → ∃ τ : Matrix (Fin e) (Fin e) E, ρ (a * b) * u = u * τ := fun a b ⟨s, hs⟩ ⟨t, ht⟩ =>
    ⟨s * t, by rw [map_mul, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]⟩
  let K : Subgroup G := ⟨⟨⟨{k | (∃ τ : Matrix (Fin e) (Fin e) E, ρ k * u = u * τ) ∧ ∃ τ : Matrix (Fin e) (Fin e) E, ρ k⁻¹ * u = u * τ}, fun a b => ⟨m _ _ a.1 b.1, by rw [_root_.mul_inv_rev]; exact m _ _ b.2 a.2⟩⟩,
    ⟨1, by simp⟩, 1, by simp⟩, fun a => ⟨a.2, by simpa using a.1⟩⟩
  have : H ⊔ Subgroup.zpowers g ≤ K := sup_le (fun x hx => ⟨⟨_, hu ⟨x, hx⟩⟩, _, hu ⟨x, hx⟩⁻¹⟩) (Subgroup.zpowers_le.2 ⟨⟨_, e2⟩, l⁻¹ • Q⁻¹.val, by
    conv_rhs => rw [e3, Matrix.mul_assoc, smul_mul_smul_comm, Units.mul_inv, mul_inv_cancel₀ l0]
    simp⟩)
  exact ⟨u, u0, hu, fun k hk => (this hk).1⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
