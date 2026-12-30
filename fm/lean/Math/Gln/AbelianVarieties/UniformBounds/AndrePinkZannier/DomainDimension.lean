import Gln.AbelianVarieties.UniformBounds.Markings.BlockSum
import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P.PairDomainDimension
open SiegelZilberPink Matrix Module AbelianUniformBounds.P.MarkedBlockSum
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem rank {A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [Module ℝ A] [Module ℝ B] [Module ℝ M] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (u : (A × B) →ₗ[ℝ] M) (i : Function.Injective u) {V : Submodule ℝ M} (le : V ≤ LinearMap.range u) {K : Submodule ℝ A} {I : Submodule ℝ B}
    (hK : ∀ a, a ∈ K ↔ u (a, 0) ∈ V) (hI : ∀ b, b ∈ I ↔ ∃ a, u (a, b) ∈ V) : finrank ℝ I + finrank ℝ K = finrank ℝ V := by
  have h := ((LinearMap.snd ℝ A B).domRestrict (V.comap u)).finrank_range_add_finrank_ker
  have e1 : (V.comap u).map (LinearMap.snd ℝ A B) = I := Submodule.ext fun b => ⟨fun ⟨x, m, e⟩ => (hI b).2 ⟨x.1, e ▸ m⟩, fun m => let ⟨a, h⟩ := (hI b).1 m; ⟨(a, b), h, rfl⟩⟩
  have e2 : V.comap u ⊓ LinearMap.ker (LinearMap.snd ℝ A B) = K.map (LinearMap.inl ℝ A B) := Submodule.ext fun ⟨a, b⟩ => by
    constructor
    · rintro ⟨m, rfl : b = 0⟩
      exact ⟨a, (hK a).2 m, rfl⟩
    · rintro ⟨c, m, e⟩
      rw [← e]
      exact ⟨(hK c).1 m, rfl⟩
  rwa [LinearMap.range_domRestrict, e1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, e2,
    ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective K).finrank_eq, (Submodule.equivMapOfInjective u i _).finrank_eq, Submodule.map_comap_eq_self le] at h

theorem sym {R : Type} [Ring R] {J : R} (h : J * J = -1) (Y : R) : J * (Y + J * Y * J) + (Y + J * Y * J) * J = 0 := by
  rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ J J, h]
  simp

variable {g h G : ℕ} (ε : Fin g ⊕ Fin h ≃ Fin G)
def u (R : Type) [CommRing R] : (Mat g R × Mat h R) →ₐ[R] Mat G R := .ofLinearMap
  { toFun := fun A => bl (ee ε) (ee ε) A.1 A.2
    map_add' := fun _ _ => (blockSum_add _ _ _ _ _ _).symm
    map_smul' := fun _ _ => (smul_blockSum _ _ _ _ _).symm } (blockSum_one _) fun _ _ => (blockSum_mul _ _ _ _ _ _ _).symm
def pr {R : Type} (Y : Mat G R) : Mat g R × Mat h R := ((Y.submatrix (ee ε) (ee ε)).toBlocks₁₁, (Y.submatrix (ee ε) (ee ε)).toBlocks₂₂)
theorem proj_blockSum_pair {R : Type} [CommRing R] (A : Mat g R × Mat h R) : pr ε (u ε R A) = A := by
  have : (u ε R A).submatrix (ee ε) (ee ε) = fromBlocks A.1 0 0 A.2 := by
    show (bl _ _ A.1 A.2).submatrix _ _ = _
    simp [bl]
  rw [pr, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
theorem inj {R : Type} [CommRing R] : Function.Injective (u ε R) := Function.LeftInverse.injective (proj_blockSum_pair ε)
theorem um (A : Mat g ℝ × Mat h ℝ) (l : ℝ →ₗ[ℚ] ℚ) : (u ε ℝ A).map l = u ε ℚ (A.1.map l, A.2.map l) := blockSum_map _ _ _ _ (map_zero l)
theorem sp {A : Mat g ℚ} (a : IsSymplecticLie (u ε ℚ (A, 0))) : IsSymplecticLie A := by
  have e1 : (u ε ℚ (A, 0))ᵀ = u ε ℚ (Aᵀ, 0) := blockSum_transpose _ _ _ _
  have e2 : J (Fin G) ℚ = u ε ℚ (J (Fin g) ℚ, J (Fin h) ℚ) := J_eq_blockSum ε ℚ
  rw [IsSymplecticLie, e1, e2, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (inj ε)] at a
  exact congrArg Prod.fst a

theorem main (l1 : L1) (l4 : L4) (l5 : L5) (l7 : L7) (l11 : SpecialDomainsAdmissible) (mr : ∀ g (𝔥 : Lie g) Y, Y ∈ rs 𝔥 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔥) {𝔩 : Lie g} {p : Pt g} {s : Pt h}
    (hs : s ∈ siegel h) (n : Nor 𝔩 p) (hl : ∀ A, A ∈ 𝔩 ↔ IsSymplecticLie A ∧ u ε ℚ (A, 0) ∈ SiegelZilberPink.mt (bl ε ε p s)) : md 𝔩 p + sd s = sd (bl ε ε p s) := by
  have nm : ∀ g, ∀ τ ∈ siegel g, Nor (SiegelZilberPink.mt τ) τ := fun g τ m => ((l11 g τ).2.1 _ ((l4 g).2.2.2.2 τ m).1).1
  have cm : ∀ g, ∀ τ ∈ siegel g, cx τ ∈ rs (SiegelZilberPink.mt τ) := fun g τ m => ((l4 g).2.2.2.2 τ m).1.2.2
  have hq := sg ε n.1 hs
  have cq : cx (bl ε ε p s) = u ε ℝ (cx p, cx s) := cxb ε n.1 hs
  generalize bl ε ε p s = q at hq cq hl
  obtain ⟨𝔫, h𝔫⟩ : ∃ 𝔫 : Lie G, ∀ X, X ∈ 𝔫 ↔ ∃ A : Mat g ℚ × Mat h ℚ, A.2 ∈ SiegelZilberPink.mt s ∧ u ε ℚ A = X :=
    ⟨{ ((SiegelZilberPink.mt s).toSubmodule.comap (LinearMap.snd ℚ _ _)).map (u ε ℚ).toLinearMap with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        exact ⟨A * B - B * A, (SiegelZilberPink.mt s).lie_mem a b, (map_sub (u ε ℚ) _ _).trans (by rw [map_mul, map_mul]; rfl)⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨𝔨, h𝔨⟩ : ∃ 𝔨 : Lie h, ∀ X, X ∈ 𝔨 ↔ ∃ A : Mat g ℚ × Mat h ℚ, u ε ℚ A ∈ SiegelZilberPink.mt q ∧ A.2 = X :=
    ⟨{ ((SiegelZilberPink.mt q).toSubmodule.comap (u ε ℚ).toLinearMap).map (LinearMap.snd ℚ _ _) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨A * B - B * A, ?_, rfl⟩
        show u ε ℚ (A * B - B * A) ∈ SiegelZilberPink.mt q
        rw [map_sub, map_mul, map_mul]
        exact (SiegelZilberPink.mt q).lie_mem a b }, fun _ => Iff.rfl⟩
  have a1 : SiegelZilberPink.mt q ≤ 𝔫 := sInf_le ((mr _ _ _).2 fun l => (h𝔫 _).2 ⟨_, (mr _ _ _).1 (cm h s hs) l, by rw [cq, um]⟩)
  have a2 : SiegelZilberPink.mt s ≤ 𝔨 := sInf_le ((mr _ _ _).2 fun l => (h𝔨 _).2 ⟨((cx p).map l, (cx s).map l), by
    have := (mr _ _ _).1 (cm G q hq) l
    rwa [cq, um] at this, rfl⟩)
  have an : ∀ A, u ε ℝ A ∈ anti q ↔ A.1 ∈ anti p ∧ A.2 ∈ anti s := fun A => by
    show cx q * u ε ℝ A + u ε ℝ A * cx q = 0 ↔ _
    rw [cq, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (inj ε)]
    exact Prod.ext_iff
  have lift : rs (SiegelZilberPink.mt s) ≤ ((rs (SiegelZilberPink.mt q)).comap (u ε ℝ).toLinearMap).map (LinearMap.snd ℝ _ _) := Submodule.span_le.2 (by
    rintro _ ⟨B, b, rfl⟩
    obtain ⟨A, a, rfl⟩ := (h𝔨 B).1 (a2 b)
    exact ⟨(toR A.1, toR A.2), Submodule.subset_span ⟨_, a, blockSum_map _ _ _ _ Rat.cast_zero⟩, rfl⟩)
  have key := rank (u ε ℝ).toLinearMap (inj ε) (V := rs (SiegelZilberPink.mt q) ⊓ anti q) (K := rs 𝔩 ⊓ anti p) (I := rs (SiegelZilberPink.mt s) ⊓ anti s) (inf_le_left.trans (Submodule.span_le.2 (by
      rintro _ ⟨X, x, rfl⟩
      obtain ⟨A, -, rfl⟩ := (h𝔫 X).1 (a1 x)
      exact ⟨(toR A.1, toR A.2), (blockSum_map _ _ _ _ Rat.cast_zero).symm⟩)))
    (fun Y => and_congr (by
      show Y ∈ rs 𝔩 ↔ u ε ℝ (Y, 0) ∈ rs (SiegelZilberPink.mt q)
      rw [mr, mr]
      refine forall_congr' fun l => ?_
      rw [hl, um, Matrix.map_zero _ (map_zero l)]
      exact and_iff_right_of_imp fun m => sp ε ((nm G q hq).2.1 _ m)) ((an (Y, 0)).trans (and_iff_left (zero_mem _))).symm)
    fun Y => by
      refine ⟨fun ⟨m, a⟩ => ?_, fun ⟨X, m, a⟩ => ⟨(mr _ _ _).2 fun l => ?_, ((an (X, Y)).1 a).2⟩⟩
      · obtain ⟨A, x, e⟩ := lift (Submodule.smul_mem _ (1 / 2 : ℝ) m)
        replace x : u ε ℝ A ∈ rs (SiegelZilberPink.mt q) := x
        have e1 : A + (cx p, cx s) * A * (cx p, cx s) = (A.1 + cx p * A.1 * cx p, Y) := Prod.ext rfl (by
          show A.2 + cx s * A.2 * cx s = Y
          rw [show A.2 = (1 / 2 : ℝ) • Y from e, mul_smul_comm, eq_neg_of_add_eq_zero_left (show cx s * Y + Y * cx s = 0 from a), smul_mul_assoc, neg_mul, mul_assoc,
            ((l1 h).1 s hs).1, mul_neg_one, neg_neg, ← add_smul, add_halves, one_smul])
        have := add_mem x ((l5 G _ q (nm G q hq)).1 _ x)
        rw [cq, ← map_mul, ← map_mul, ← map_add, e1] at this
        exact ⟨_, this, (an _).2 ⟨sym ((l1 g).1 p n.1).1 A.1, a⟩⟩
      · have := (mr _ _ _).1 (show u ε ℝ (X, Y) ∈ rs (SiegelZilberPink.mt q) from m) l
        rw [um] at this
        obtain ⟨A, a, e⟩ := (h𝔫 _).1 (a1 this)
        rwa [inj ε e] at a
  rw [((l7 h s hs).2.2.2 _ (nm h s hs)).2.2.2, ((l7 g p n.1).2.2.2 _ n).2.2.2, ((l7 G q hq).2.2.2 _ (nm G q hq)).2.2.2] at key
  unfold sd
  omega

end AndrePinkZannierTheory.P.PairDomainDimension
