import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.MatrixRow
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Tower
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open CategoryTheory Sh Sh.PatchedBaseChange IsLocalRing
open ArtinAllFields.Cx (Af Pl Side)
open scoped Matrix
variable {p N r : ℕ} [Fact p.Prime] {k O K : Type} [Field k] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Field K] [NumberField K]
  {R : ℕ → Type} [∀ j, CommRing (R j)] {ϖ : O} {q : ∀ j, O →+* R j} {φ : ∀ j, R (j + 1) →+* R j} {d : ℤ} {x : StageRingProduct R →+* k}

section
variable {𝒪 : ℕ → Type 1} [∀ j, Ring (𝒪 j)] {Y : ∀ j, ArtinAllFields.OperatorCalculus.Cx (R j)}

variable (q d) in
structure Model (ρ : ∀ j, 𝒪 j → (Y j ⟶ Y j)) (C : Submonoid (∀ j, 𝒪 j)) (M : ∀ j, 𝒪 j →+ Matrix (Fin r) (Fin r) (R j)) (μ : C →* Matrix (Fin r) (Fin r) O) : Prop where
  null : ∀ j T, ArtinAllFields.OperatorCalculus.Htpy (ρ j T) 0 → M j T = 0
  vec : ∀ j ℓ v, ℓ ⬝ᵥ v = 1 → ∃ y : RankInduction₂.Vec (Y j) d, ∀ T, y.val (ρ j T) = ℓ ᵥ* M j T ⬝ᵥ v
  eq : ∀ (T : C) j, M j (T.1 j) = (μ T).map (q j)

theorem Model.exists_val {ρ : ∀ j, 𝒪 j → (Y j ⟶ Y j)} {C M μ} (m : Model (r := r) q d ρ C M μ) {ℓ v : Fin r → O} (one : ℓ ⬝ᵥ v = 1) (j) : ∃ l : 𝒪 j →+ R j,
    (∀ T, ArtinAllFields.OperatorCalculus.Htpy (ρ j T) 0 → l T = 0) ∧ (∀ T : C, l (T.1 j) = q j (ℓ ᵥ* μ T ⬝ᵥ v)) ∧ ∃ y : RankInduction₂.Vec (Y j) d, ∀ T, y.val (ρ j T) = l T :=
  ⟨.mk' (fun T => q j ∘ ℓ ᵥ* M j T ⬝ᵥ q j ∘ v) (by simp [Matrix.vecMul_add]), fun T h => by simp [m.null j T h], by simp [m.eq, dotProduct, Matrix.vecMul],
    m.vec j _ _ (by rw [← RingHom.map_dotProduct, one, map_one])⟩

theorem Tow.exists_model (t : Tow ϖ q φ) {ρ : ∀ j, 𝒪 j → (Y j ⟶ Y j)} (hom : ∀ j, ρ j 1 = 𝟙 _ ∧ ∀ a b, ρ j (a * b) = ρ j b ≫ ρ j a ∧ ρ j (a + b) = ρ j a + ρ j b)
    (P : ∀ j, 𝒪 (j + 1) → 𝒪 j) (ov : ∀ j, IsOver (φ j) 0 (Y (j + 1)) (Y j) (ρ _) fun T => ρ j (P j T)) (C : Submonoid (∀ j, 𝒪 j))
    (hC : ∀ T ∈ C, ∀ j, ArtinAllFields.OperatorCalculus.Htpy (ρ j (P j (T _) - T j)) 0) (be : ∃ r, Betti (ultra R 1) ((patchingFunctor (ultra R)).obj fun i => Y i.1) r)
    (inj : ∀ c, (x fun i => q i.1 c) = 0 → c = 0) {A B} (h : Last A B (fun T : ∀ i : StageIndex₂, 𝒪 i.1 => (patchingFunctor x).map (X := fun i => Y i.1) (Y := fun i => Y i.1) fun i => ρ i.1 (T i)) d) :
    ∃ r M μ, Model (r := r) q d ρ C M μ ∧ Row A B fun T => .of fun a b => x fun i => M i.1 (T i) a b := by
  obtain ⟨r, w, ne, β, cmp⟩ := t.exists_bas ov (fun n => by
    obtain ⟨_, be⟩ := be
    obtain ⟨ι, _, e, h⟩ := exists_rk (Y := fun i : StageIndex₂ => Y i.1) (top := 0) ((Pat.eventually_le 1).mono fun ⟨j + 1, _⟩ _ => (ov j).1) be (sub_add_cancel n 1) rfl
    obtain ⟨i, h⟩ := h.exists
    exact ⟨ι, ‹_›, i.1, by simpa using h⟩) d
  obtain ⟨M, hM⟩ : ∃ M : ∀ j, 𝒪 j →+ _, ∀ j T, M j T = (β j).mat (ρ j T) := ⟨fun j => .mk' (fun T => (β j).mat (ρ j T)) (by simp [hom]), fun _ _ => rfl⟩
  have null (j T h) := (hM j T).trans ((β j).mat_null h)
  have ex (T : C) : ∃ m : Matrix _ _ O, ∀ j, M j (T.1 j) = m.map (q j) := by
    choose m e using fun a b => t.isLim.ex (fun j => M j (T.1 j) a b) fun j => by
      have := null _ _ (hC _ T.2 j)
      rw [map_sub, sub_eq_zero, hM, cmp, ← hM] at this; exact congr($this a b)
    exact ⟨.of m, fun j => Matrix.ext fun a b => (e a b j).symm⟩
  have ext {m m' : Matrix (Fin r) (Fin r) O} (h : ∀ j, q j w • m.map (q j) = q j w • m'.map (q j)) : m = m' :=
    Matrix.ext fun a b => mul_left_cancel₀ ne (t.isLim.ext fun j => by simpa using congr($(h j) a b))
  choose μ e using ex
  refine ⟨r, M, ⟨⟨μ, ext fun j => ?_⟩, fun a b => ext fun j => ?_⟩, ⟨null, fun j ℓ v h => ((β j).exists_vec h).imp fun _ h T => by rw [hM, h], e⟩, ?_⟩
  · simp [← e, hM, hom, Bas.mat_id]
  · simp [← e, hM, hom, Bas.mat_comp]
  obtain ⟨m, u, sq⟩ := exists_tens x (ArtinAllFields.OperatorCalculus.pi fun i : StageIndex₂ => Y i.1)
  obtain ⟨γ, o⟩ := (Bas.pi fun i : StageIndex₂ => β i.1).exists_over u
  simp only [hM]
  exact (congrArg (Row A B) (funext fun T => o.mat (sq (ArtinAllFields.OperatorCalculus.piMap fun i => ρ i.1 (T i))))).mp (h.row γ (mt (inj w) ne))
end

variable {X : Side p K} {L : Set (Pl K)}

theorem on_hom {A : Type} [CommRing A] (π : Submodule A (ArtinAllFields.Cx.GA K N → A)) : (1 : Oper N A X L).on π ∅ = 𝟙 _ ∧
    ∀ a b : Oper N A X L, (a * b).on π ∅ = b.on π ∅ ≫ a.on π ∅ ∧ (a + b).on π ∅ = a.on π ∅ + b.on π ∅ := by
  simp only [Oper.on, dif_pos (isSupp_of X (S := L) (.inl rfl))]; exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem on_null {A : Type} [CommRing A] (π : Submodule A (ArtinAllFields.Cx.GA K N → A)) {T : Oper N A X L} (h : T.Null) : ArtinAllFields.OperatorCalculus.Htpy (T.on π ∅) 0 := by
  have s := isSupp_of X (S := L) (.inl rfl)
  rw [Oper.on, dif_pos s]; exact ⟨h.choose ⟨A, π, ∅, s⟩⟩

variable (N φ X L) in
def compat : Submonoid (∀ j, Oper N (R j) X L) where
  carrier := {T | ∀ j, (Oper.pushHom (φ j) le_rfl (T (j + 1)) - T j).Null}
  one_mem' j := by simp only [Pi.one_apply, RingHom.map_one, sub_self, Oper.null_zero]
  mul_mem' {T U} a b j := by
    simpa only [one_mul, mul_one, mul_sub, sub_mul, sub_add_sub_cancel, Pi.mul_apply, RingHom.map_mul] using
      ((a j).sandwich 1 (Oper.pushHom (φ j) le_rfl (U (j + 1)))).add ((b j).sandwich (T j) 1)

variable [∀ j, Algebra ℤ_[p] (R j)] [∀ j, IsSt p (R j)]

attribute [local irreducible] patchingFunctor in
theorem Tow.model_functionChainComplex_flagged (t : Tow ϖ q φ) (ae : FactorsThroughGerm x) {χ : ∀ j, Fin N → (Af K)ˣ →* (R j)ˣ} (c : ∀ j i a, χ j i a = φ j (χ (j + 1) i a)) (L' : ℕ → Set (Pl K))
    (χ' : ∀ i : StageIndex₂, Fin N → (Af K)ˣ →* (R i.1)ˣ) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos K)) (hL : L' = fun _ => L) (hχ : χ' = fun i : StageIndex₂ => χ i.1) (h𝒜 : 𝒜 = fun _ => ∅) (ch : ∀ i, ArtinAllFields.Cx.IsChar p (L' i.2) (χ' i))
    (be : ∃ r, Betti (ultra R 1) ((patchingFunctor (ultra R)).obj fun i => functionChainComplex X (L' i.2) (X.principalSeriesAt (R i.1) (L' i.2) (χ' i)) (𝒜 i.2)) r) (inj : ∀ c, (x fun i => q i.1 c) = 0 → c = 0) {A B}
    (h : Last (X := (patchingFunctor x).obj fun i => functionChainComplex X (L' i.2) (X.principalSeriesAt (R i.1) (L' i.2) (χ' i)) (𝒜 i.2)) A B (fun T : ∀ i : StageIndex₂, Oper N (R i.1) X (L' i.2) => (patchingFunctor x).map fun i => (T i).on _ _) d) :
    ∃ r M μ M', Model (r := r) q d (fun j T => Oper.on T (X.principalSeriesAt (R j) L (χ j)) ∅) (compat N φ X L) M μ ∧ Row A B M' ∧
      ∀ (T' : ∀ i : StageIndex₂, Oper N (R i.1) X (L' i.2)) (T : ∀ (i : StageIndex₂) L, Oper N (R i.1) X L) (c : StageIndex₂ → compat N φ X L), (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (T' i - T i _).Null ∧ (c i).1 i.1 = T i L) →
        M' T' = .of fun a b => x fun i => q i.1 (μ (c i) a b) := by
  subst hL hχ h𝒜
  obtain ⟨r, M, μ, a, b⟩ := t.exists_model (𝒪 := fun j => Oper N (R j) X L) (ρ := fun j T => T.on (X.principalSeriesAt (R j) L (χ j)) ∅) (fun j => on_hom _) (fun j T => T.push (φ j) L)
    (fun j => isOver_ps X (.inl rfl) (δ := χ (j + 1)) (ch (j + 1, 0)) fun _ _ => c ..) (compat N φ X L) (fun T m j => on_null _ (m j)) be inj h
  refine ⟨r, M, μ, _, a, b, fun T' T c e => Matrix.ext fun u v => (RingHom.sub_mem_ker_iff x).1 (ae _ (e.mono fun i e => ?_))⟩
  have := a.null i.1 _ (on_null _ e.1)
  rw [AddMonoidHom.map_sub, ← e.2, a.eq] at this; exact congr($this u v)

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
