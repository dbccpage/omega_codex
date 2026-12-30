import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeDiagramCells
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.GammaSpaceModel.IntegralLifts.CellRecursion
open Ch ArtinAllFields.SphereSpectrum
open FreeDiagramCells (exists_fix)
variable {p : ℕ} {J : Type} [SmallCategory J]

section Basis
variable [NeZero p] {P : Cx p J} {B : Type} {o : B → J} {x : ∀ b, P.M (o b)} (h : P.IsBasis o x)
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)]
include h

theorem exists_deg (b : B) : ∃ n : ℕ, x b ∈ DifferentialGrading.X (n : ℤ) := by
  obtain ⟨n | n, m⟩ := h.deg b
  · exact ⟨n, m⟩
  · rw [(P.isDG _).neg _ (Int.negSucc_lt_zero n), AddSubgroup.mem_bot] at m
    exact ⟨0, m ▸ zero_mem _⟩

theorem induct {j} {Q : P.M j → Prop} (zero : Q 0) (add : ∀ y z, Q y → Q z → Q (y + z)) (of : ∀ b φ, Q (P.map φ (x b))) : ∀ y, Q y := by
  refine (h.basis j).2.forall.2 fun c => ?_
  induction c using Finsupp.induction_linear with
  | zero => simpa
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | single s r =>
    rw [Finsupp.linearCombination_single, ← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
    exact AddSubmonoid.nsmul_mem ⟨⟨{y | Q y}, add _ _⟩, zero⟩ (of _ _) _

theorem induct_deg {n : B → ℕ} (hn : ∀ b, x b ∈ DifferentialGrading.X (n b : ℤ)) {j} {m : ℤ} {Q : P.M j → Prop} (zero : Q 0)
    (add : ∀ y z, Q y → Q z → Q (y + z)) (of : ∀ b φ, n b = m → Q (P.map φ (x b))) : ∀ y ∈ DifferentialGrading.X m, Q y := by
  have : ∀ y, Q ((P.isDG j).part m y) := induct h (by simpa) (fun y z => by simpa using add _ _) fun b φ => by
    rw [(P.isDG j).part_apply _ ((P.isHom φ).deg (hn b))]
    split_ifs with e; exacts [of b φ (by omega), zero]
  exact fun y hy => (P.isDG j).part_self hy ▸ this y

theorem extend (N : Dg A) (y : ∀ b, A (o b)) : ∃ H : ∀ j, P.M j →ₗ[ZMod p] A j,
    (∀ i j (φ : i ⟶ j) z, H j (P.map φ z) = N.map φ (H i z)) ∧ ∀ b, H _ (x b) = y b := by
  have (j : J) : ∃ H : P.M j →ₗ[ZMod p] A j, ∀ b φ, H (P.map φ (x b)) = N.map φ (y b) := by
    let e := LinearEquiv.ofBijective _ (h.basis j)
    refine ⟨Finsupp.linearCombination _ (fun s : Σ b, o b ⟶ j => N.map s.2 (y s.1)) ∘ₗ e.symm.toLinearMap, fun b φ => ?_⟩
    rw [show P.map φ (x b) = e (.single ⟨b, φ⟩ 1) by simp [e]]; simp
  choose H hH using this
  exact ⟨H, fun i j φ => induct h (by simp) (by simp +contextual) fun b ψ => by rw [← P.map_comp, hH, hH, N.map_comp],
    fun b => by simpa [P.map_id, N.map_id] using hH _ b (𝟙 _)⟩

omit h in
theorem recurse (fr : P.Free) (N : Dg A) (S : ∀ j, ℤ → P.M j → A j → A j → Prop) (zero : ∀ j n, S j n 0 0 0)
    (add : ∀ j n y a a' z b b', S j n y a a' → S j n z b b' → S j n (y + z) (a + b) (a' + b'))
    (nat : ∀ i j (φ : i ⟶ j) n y a a', S i n y a a' → S j n (P.map φ y) (N.map φ a) (N.map φ a'))
    (step : ∀ j n, ∀ y ∈ DifferentialGrading.X n, ∀ a', S j (n - 1) (d y) a' 0 → ∃ a, S j n y a a') :
    ∃ H : ∀ j, P.M j →ₗ[ZMod p] A j, (∀ i j (φ : i ⟶ j) y, H j (P.map φ y) = N.map φ (H i y)) ∧
      ∀ j n, ∀ y ∈ DifferentialGrading.X n, S j n y (H j y) (H j (d y)) := by
  obtain ⟨B, o, x, h⟩ := fr
  choose n hn using exists_deg h
  choose H h₁ h₂ using extend h N
  choose! s hs using fun b => step _ _ _ (hn b)
  obtain ⟨y, hy⟩ := exists_fix n (fun y b => s b (H y _ (d (x b)))) fun y z b e => congrArg _ <|
    induct_deg h hn (Q := fun w => H y _ w = H z _ w) (by simp) (by simp +contextual)
      (fun c φ hc => by simp only [h₁, h₂, e c (by omega)]) _ ((P.isDG _).d_mem (hn b))
  have key j (m : ℤ) (k : ∀ b, n b = m → S _ m (x b) (y b) (H y _ (d (x b)))) : ∀ z ∈ DifferentialGrading.X m, S j m z (H y j z) (H y j (d z)) :=
    induct_deg h hn (by simpa using zero j m) (fun _ _ => by simpa using add _ _ _ _ _ _ _ _) fun b φ e => by
      simpa only [P.d_map, h₁, h₂] using nat _ _ φ _ _ _ _ (k b e)
  have all b : S _ (n b) (x b) (y b) (H y _ (d (x b))) := by
    induction b using (measure n).wf.induction with
    | _ b ih => exact hy b ▸ hs b _ (by
        simpa [(P.isDG _).dd] using key _ _ (fun c e => e ▸ ih c (show n c < n b by omega)) _ ((P.isDG _).d_mem (hn b)))
  exact ⟨H y, h₁ y, fun j m => key j m fun b e => e ▸ all b⟩
end Basis

end ArtinAllFields.GammaSpaceModel.IntegralLifts.CellRecursion
