import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PreimageOrder
import Gln.Functoriality.SmallRank.LinearAlgebra.SemilinearMaps.FixedBasis
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.BaseChangeDivisibility
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InvariantDerivations
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ProductPairingsIsogenyAdjoint
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FiniteSubgroupQuotient
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Functoriality.SmallRank.Lattices.LatticeTypes.Main
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace ReductionSubspaceTransport
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord)
open _root_.UnitaryShimuraModels.AbS DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility TorsionPointCardinality
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem localGL4_val_mul_inv_val (δ : LocalGL4 u) : δ.val * δ⁻¹.val = 1 := δ.mul_inv
theorem gl_im (δ : LocalGL4 u) : δ⁻¹.val * δ.val = 1 := δ.inv_mul

theorem perp_comap {M M' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} (h : M * M' = 1) (C : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)) :
    perp (C.comap M.mulVecLin) = (perp C).comap M'ᵀ.mulVecLin := by
  have h2 : M' * M = 1 := mul_eq_one_comm.1 h
  ext y
  constructor
  · intro hy c hc
    have e := hy (M' *ᵥ c) (by
      show M *ᵥ (M' *ᵥ c) ∈ C
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]; exact hc)
    rw [dot_mulVec] at e
    exact e
  · intro hy z hz
    have e := hy (M *ᵥ z) hz
    have e2 : y ⬝ᵥ z = y ⬝ᵥ (M' *ᵥ (M *ᵥ z)) := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    rw [e2, dot_mulVec]
    exact e

theorem perp_anti {U U' : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} (h : U ≤ U') : perp U' ≤ perp U :=
  fun _ hy z hz => hy z (h hz)

variable {l : ℕ}

theorem pow_inv_smul (hd : DegOne u l) (r : ℕ) (z : VLf u) : (l ^ r : ℕ) • (((l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • z) = z := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  exact mul_inv_cancel_left₀ (pow_ne_zero _ (l_ne hd)) _

theorem conn_comap {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (hd : DegOne u l) (s : VLf u →+ A) (s' : VLf u →+ A')
    (M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)) (f : A →+ A') {r q : ℕ} (h : ∀ y, f (s (M *ᵥ y)) = l ^ r • s' y)
    (hk : ∀ x, f x = 0 → l ^ q • x = 0) : conn s' = (conn s).comap M.mulVecLin := by
  ext y
  constructor
  · intro hy a
    have h1 : f (s (M *ᵥ ((((l : DefiniteUnitaryGroup.Ew E u) ^ q)⁻¹ * a) • y))) = 0 := by
      rw [h, show s' ((((l : DefiniteUnitaryGroup.Ew E u) ^ q)⁻¹ * a) • y) = 0 from hy _, smul_zero]
    have h2 := hk _ h1
    rw [← map_nsmul, Matrix.mulVec_smul, mul_smul, pow_inv_smul hd] at h2
    exact h2
  · intro hy a
    have hy' : ∀ b : DefiniteUnitaryGroup.Ew E u, s (b • (M *ᵥ y)) = 0 := hy
    have h1 : l ^ r • s' ((((l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ * a) • y) = 0 := by
      rw [← h, Matrix.mulVec_smul, hy', map_zero]
    rw [← map_nsmul, mul_smul, pow_inv_smul hd] at h1
    exact h1

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem specialisationMap_ker_divisible_mod_integral (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction₂ O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimarySpecialisationMap L w X s) (y : VLf u)
    (hy : s y = 0) : ∃ y', s y' = 0 ∧ ∃ z, IsIntegralVector₄ z ∧ y = L.l • y' + z := by
  have e := pow_inv_smul hd 1 y
  have hx : L.l ^ 1 • s (((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • y) = 0 := by rw [← map_nsmul, e, hy]
  obtain ⟨y₂, h2, h3⟩ := h.surj 1 _ (h.pr _) hx
  refine ⟨((L.l : DefiniteUnitaryGroup.Ew E u) ^ 1)⁻¹ • y - y₂, by rw [map_sub, h3, sub_self], L.l ^ 1 • y₂, h2, ?_⟩
  simp only [pow_one] at e ⊢
  rw [smul_sub, e, sub_add_cancel]

theorem specialisationMap_eq_zero_iff (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction₂ O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimarySpecialisationMap L w X s) (y : VLf u) :
    s y = 0 ↔ ∃ a ∈ conn s, IsIntegralVector₄ (y - a) :=
  ker_eq hd L.prime s h.int (specialisationMap_ker_divisible_mod_integral L hd h) y

theorem card_torsionAt_of_adapted_basis (hd : DegOne u L.l) {w : W} {X : AbelianSchemeWithAction₂ O κ g} {s : VLf u →+ X.X.P κ} (h : IsPrimarySpecialisationMap L w X s)
    {B B' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin 4)} (ha : Adapted (conn s) B B' I) :
    Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X 1) κ x} = L.l ^ Iᶜ.card :=
  tor_card hd L.prime ha h.int (specialisationMap_eq_zero_iff L hd h)
    (fun y hy => ⟨by rw [Hom.app_nsmul_id, ← map_nsmul, h.int _ hy], h.pr y⟩)
    (fun x hx => h.surj 1 x hx.2 (by rw [← Hom.app_nsmul_id]; exact hx.1))

theorem rho_rel (hd : DegOne u L.l) {X Y : AbelianSchemeWithAction₂ O κ g} {s : VLf u →+ X.X.P κ} {s' : VLf u →+ Y.X.P κ}
    {M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} {φ : Hom X.X Y.X} {ρ : Hom Y.X X.X} {r : ℕ} {b : O}
    (h : ∀ y, Hom.app φ _ (s (M *ᵥ y)) = L.l ^ r • s' y)
    (e : Hom.comp (L.mul X r) (End.h (X.i b)) = Hom.comp ρ φ) (y : VLf u) :
    Hom.app ρ _ (s' y) = orderActionOnPoints X.i b (s (M *ᵥ y)) := by
  have e1 := pow_inv_smul hd r y
  have h1 : s' y = L.l ^ r • s' (((L.l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • y) := by rw [← map_nsmul, e1]
  rw [h1, ← h, ← Hom.comp_app, ← e, Hom.comp_app, Hom.app_nsmul_id]
  show L.l ^ r • orderActionOnPoints X.i b _ = _
  simp only [orderActionOnPoints]
  rw [← map_nsmul, ← map_nsmul, ← Matrix.mulVec_smul, e1]

variable {w : W} {t : ℕ} {L}

theorem act_sub (lat : HeckeTypeLattices) (hd : DegOne u L.l) (S : ReductionSystem₂ κ g L w u t) (p : S.P) (δ : LocalGL4 u) :
    S.W₁ (S.act p δ) = (S.W₁ p).comap δ.val.mulVecLin ∧ S.W₂ (S.act p δ) = (S.W₂ p).comap δ.val.mulVecLin := by
  obtain ⟨r, hr⟩ := (lat E u L.l hd).1 δ
  obtain ⟨φ, hR⟩ := S.isog p δ r (hr r le_rfl)
  obtain ⟨ψ, hψ⟩ := hR.atPlace₃.qi
  have hk : ∀ x : (S.ob p).X.P κ, Hom.app φ (spm (algebraMap κ κ)) x = 0 → L.l ^ (2 * r) • x = 0 := fun x hx => by
    have := congrArg (fun q => Hom.app q (spm (algebraMap κ κ)) x) hψ
    simp only [Hom.comp_app, hx, map_zero, SplitPlaceIdempotents₂.mul, Hom.app_nsmul_id] at this
    exact this.symm
  have c1 := conn_comap hd (S.s₁ p) (S.s₁ (S.act p δ)) δ.val (Hom.app φ (spm (algebraMap κ κ))) hR.h₁ hk
  have c2 := conn_comap hd (S.s₂ p) (S.s₂ (S.act p δ)) (δ⁻¹.val)ᵀ (Hom.app φ (spm (algebraMap κ κ))) hR.h₂ hk
  have e : (δ⁻¹.val)ᵀ * δ.valᵀ = 1 := by rw [← Matrix.transpose_mul, localGL4_val_mul_inv_val, Matrix.transpose_one]
  refine ⟨?_, c1⟩
  show perp (conn (S.s₂ (S.act p δ))) = (perp (conn (S.s₂ p))).comap δ.val.mulVecLin
  rw [c2, perp_comap e, Matrix.transpose_transpose]

variable {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin 4)}

theorem gl_comap (hd : DegOne u l) (h : Adapted U B B' I) (n : ℕ) : U.comap (glDiag hd h.m1 I n).val.mulVecLin = U := by
  ext y
  rw [Submodule.mem_comap, h.mem, h.mem]
  refine forall₂_congr fun i hi => ?_
  rw [Matrix.mulVecLin_apply, gl_apply hd h I n y i]
  simp only [diagOneOrPrimePow, hi, if_false, mul_eq_zero]
  simp [pow_ne_zero _ (l_ne hd), l_ne hd]

theorem gl_tr (hd : DegOne u l) (h : Adapted U B B' I) (n : ℕ) {y : VLf u} (hy : y ∈ perp U) :
    ((glDiag hd h.m1 I n)⁻¹.val)ᵀ *ᵥ y = ((l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y := by
  have hne : (l : DefiniteUnitaryGroup.Ew E u) ^ n ≠ 0 := pow_ne_zero _ (l_ne hd)
  have hT : (glDiag hd h.m1 I n).valᵀ *ᵥ y = ((l : DefiniteUnitaryGroup.Ew E u) ^ n) • y := by
    have h1 : Matrix.diagonal (diagOneOrPrimePow (u := u) l I n) *ᵥ (Bᵀ *ᵥ y) = ((l : DefiniteUnitaryGroup.Ew E u) ^ n) • (Bᵀ *ᵥ y) := by
      funext i
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ I
      · rw [(h.perp.mem y).1 hy i (by simpa using hi)]; simp
      · simp [diagOneOrPrimePow, hi]
    rw [gl_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h.m1,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [eq_inv_smul_iff₀ hne, ← Matrix.mulVec_smul, ← hT, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, localGL4_val_mul_inv_val,
    Matrix.transpose_one, Matrix.one_mulVec]

end ReductionSubspaceTransport
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace ReductionSubspaceInclusion
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord)
open _root_.UnitaryShimuraModels.AbS DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility TorsionPointCardinality ReductionSubspaceTransport PlacesAboveResidueChar OrderActionQuasiInverse IsogenyDegreeFrobenius
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents₂ O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W} {t : ℕ}

theorem int_vc {l n : ℕ} (hd : DegOne u l) {U : Submodule (DefiniteUnitaryGroup.Ew E u) (VLf u)} {B B' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)}
    {I : Finset (Fin 4)} (h : Adapted U B B' I) (a : (Iᶜ : Finset (Fin 4)) → Fin (l ^ n)) :
    IsIntegralVector₄ ((glDiag hd h.m1 I n).val *ᵥ (B *ᵥ fractionVectorOffIndices l n I a)) := by
  rw [← mulVec_cancel h ((glDiag hd h.m1 I n).val *ᵥ (B *ᵥ fractionVectorOffIndices l n I a))]
  refine int_mulVec h.ib fun i => ?_
  rw [gl_apply hd h I n, mulVec_cancel' h]
  by_cases hi : i ∈ I
  · rw [vc_not a (by simpa using hi)]; simp
  · have hI : i ∈ Iᶜ := by simpa using hi
    have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ^ n ≠ 0 := pow_ne_zero _ (l_ne hd)
    rw [vc_mem a hI, mul_comm]
    simp only [diagOneOrPrimePow, hi, if_false]
    rw [div_mul_cancel₀ _ hl0]
    exact v_le_one_nat _

theorem key_perp (K : LocalIsogenyCalculus₂) (lat : HeckeTypeLattices) (rkc : RkCalc) (hl : (L.l : κ) = 0) (hd : DegOne u L.l)
    (S : ReductionSystem₂ κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) {B B' : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} {I : Finset (Fin 4)}
    (h : Adapted (S.W₂ p) B B' I) (n : ℕ) {y : VLf u} (hy : y ∈ perp (S.W₂ p)) (hi : IsIntegralVector₄ y) :
    S.s₂ p (((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y) = 0 := by
  obtain ⟨φ, hR⟩ := S.isog p (glDiag hd h.m1 I n) n (isBoundedDenominator_glDiag hd h I n)
  obtain ⟨b, ρ, hb, e⟩ := hR.dv (gl_int hd h I n)
  have hφ : IsLinearWithQuasiInverse φ := IsogenyAtPlaceCancellation.quasiInverse_of_isogenyAtPlace hR.atPlace₃
  have hρ : IsLinearWithQuasiInverse ρ := q_cancel hφ (by rw [← e]; exact q_comp (q_act _ (ne_zero_of_unitAt₂ L w hb)) (q_mul L _ n))
  have rel₁ := rho_rel L hd hR.h₁ e
  have hc4 : Iᶜ.card ≤ 4 := by simpa using Finset.card_le_univ Iᶜ
  have hle : n * Iᶜ.card ≤ 4 * n := by rw [mul_comm]; exact Nat.mul_le_mul_right n hc4
  have hval : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * n) * (glDiag hd h.m1 I n)⁻¹.val.det) =
      WithZero.exp (-((4 * n - n * Iᶜ.card : ℕ) : ℤ)) := by
    rw [gl_inv_det hd h I n, ← pow_sub₀ _ (l_ne hd) hle, v_pow_l hd]
  have hdg := (hR.dg _ hval).1
  obtain ⟨d₀, hd₀⟩ := exists_degreeAt_field L K w ρ hρ
  obtain ⟨X₃, ⟨τ₃⟩⟩ := (K.tw O W L g κ hl).1 n (S.ob p)
  have hm := (((rkc O W L g κ hl (S.ob p)).2 (S.rk p)).2.2 w n X₃ τ₃).2.2
  have hsq := degreeAt_add_eq_of_comm_square L K w hφ hρ (q_act _ (ne_zero_of_unitAt₂ L w hb)) (q_mul L _ n) e.symm hdg hd₀
    (IsogenyDegreeAtPlace.degreeAt_action_of_unitAt L w _ hb) hm
  have hd₁ : d₀ = n * Iᶜ.card := by omega
  subst hd₁
  have hW : S.W₂ (S.act p (glDiag hd h.m1 I n)) = S.W₂ p := by
    rw [(act_sub lat hd S p _).2]; exact gl_comap hd h n
  have h' : Adapted (conn (S.s₁ (S.act p (glDiag hd h.m1 I n)))) B B' I := by
    have := h
    rw [← hW] at this
    exact this
  obtain ⟨dd⟩ := (UnitaryShimuraModels.lieEx_holds κ g (S.ob (S.act p (glDiag hd h.m1 I n))).X).1
  have fin := (K.fs κ g _ dd (L.KernelAtPlace₂ w ρ) _ hd₀).2.1
  let f : ((Iᶜ : Finset (Fin 4)) → Fin (L.l ^ n)) → {x // L.KernelAtPlace₂ w ρ κ x} := fun a =>
    ⟨S.s₁ _ (B *ᵥ fractionVectorOffIndices L.l n I a), by
      refine ⟨?_, (S.sp₁ _).pr _⟩
      rw [rel₁, (S.sp₁ p).int _ (int_vc hd h a)]
      exact map_zero _⟩
  have hf : Function.Injective f := fun a b e =>
    cnt_inj hd L.prime h' (specialisationMap_eq_zero_iff L hd (S.sp₁ _)) n (congrArg Subtype.val e)
  have hcard : L.l ^ (n * Iᶜ.card) ≤ Nat.card {x // L.KernelAtPlace₂ w ρ κ x} := by
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_fintype_card (α := _ → _), Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul] at this
  have hkill : ∀ x, L.KernelAtPlace₂ w ρ κ x → L.l ^ n • x = 0 := fun x hx => by
    obtain ⟨N, hN, -⟩ := id hx.2
    obtain ⟨y', -, rfl⟩ := (S.sp₁ _).surj N x hx.2 hN
    have h0 := hx.1
    rw [rel₁] at h0
    have h1 := EtaleTwistKernel.unitAt_injective_on_primary L hb ((S.sp₁ p).pr _) h0
    rw [← hR.h₁, h1, map_zero]
  have hy₁ : ((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y ∈ perp (S.W₂ p) := (perp _).smul_mem _ hy
  have e₁ := gl_tr hd h n hy₁
  have hφ0 : Hom.app φ _ (S.s₂ p (((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • (((L.l : DefiniteUnitaryGroup.Ew E u) ^ n)⁻¹ • y))) = 0 := by
    rw [← e₁, hR.h₂, ← map_nsmul, pow_inv_smul hd n y]
    exact (S.sp₂ _).int y hi
  have := EtaleTwistKernel.pow_smul_eq_zero_of_kernel_conj_place L K hl ht (S.pol p) hR.atPlace₃ hb e hd₀ hcard hkill ((S.sp₂ p).pr _) hφ0
  rw [← map_nsmul, pow_inv_smul hd n] at this
  exact this

theorem inv_pow_smul {l : ℕ} (hd : DegOne u l) (r : ℕ) (z : VLf u) : ((l : DefiniteUnitaryGroup.Ew E u) ^ r)⁻¹ • ((l ^ r : ℕ) • z) = z := by
  funext i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  exact inv_mul_cancel_left₀ (pow_ne_zero _ (l_ne hd)) _

theorem w_le (K : LocalIsogenyCalculus₂) (lat : HeckeTypeLattices) (rkc : RkCalc) (hl : (L.l : κ) = 0) (hd : DegOne u L.l)
    (S : ReductionSystem₂ κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) : S.W₁ p ≤ S.W₂ p := by
  obtain ⟨B, B', I, h⟩ := exists_adapted (S.W₂ p)
  have h1 : perp (S.W₂ p) ≤ conn (S.s₂ p) := fun y hy a => by
    obtain ⟨N, hN⟩ := clear hd (a • y)
    have hm : (L.l ^ N : ℕ) • (a • y) ∈ perp (S.W₂ p) := nsmul_mem ((perp _).smul_mem _ hy) _
    have := key_perp K lat rkc hl hd S ht p h N hm hN
    rwa [inv_pow_smul hd] at this
  have h2 := perp_anti h1
  rwa [perp_perp] at h2

theorem ord_two (K : LocalIsogenyCalculus₂) (rkc : RkCalc) (nil : NilCalc) (hl : (L.l : κ) = 0) (hd : DegOne u L.l)
    (S : ReductionSystem₂ κ g L w u t) (ht : ¬ L.l ∣ t) (p : S.P) (ho : L.IsOrdinaryAt₂ w (S.ob p)) :
    2 ≤ Module.finrank (DefiniteUnitaryGroup.Ew E u) (S.W₁ p) := by
  obtain ⟨B, B', I, h⟩ := exists_adapted (S.W₁ p)
  rw [h.finrank]
  obtain ⟨φ, hR⟩ := S.isog p (glDiag hd h.m1 Iᶜ 1)⁻¹ 1 (isBoundedDenominator_inv (isBoundedDenominator_glDiag hd h Iᶜ 1))
  have hGi : ((glDiag hd h.m1 Iᶜ 1)⁻¹)⁻¹ = glDiag hd h.m1 Iᶜ 1 := inv_inv _
  obtain ⟨b, ρ, hb, e⟩ := hR.divisorCondition (by rw [hGi]; exact gl_int hd h Iᶜ 1)
  have hval : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (4 * 1) * ((glDiag hd h.m1 Iᶜ 1)⁻¹)⁻¹.val.det) =
      WithZero.exp (-((4 * 1 + I.card : ℕ) : ℤ)) := by
    rw [hGi, gl_det hd h Iᶜ 1, compl_compl, one_mul, ← pow_add, v_pow_l hd]
  refine KernelTangentVectors.two_le L K hl rkc nil ht (S.pol p) (S.pol _) (S.rk p) (S.rk _) hR.atPlace₃ hb e (hR.dg _ hval).1 ?_ ho
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (S.sp₂ _).surj 1 x hx.2 (by rw [← Hom.app_nsmul_id]; exact hx.1)
  rw [rho_rel L hd hR.h₂ e]
  suffices hs : S.s₂ p ((((glDiag hd h.m1 Iᶜ 1)⁻¹)⁻¹.val)ᵀ *ᵥ y) = 0 by rw [hs]; exact map_zero _
  rw [hGi]
  let v : VLf u := Bᵀ *ᵥ y
  let w₁ : VLf u := fun i => if i ∈ I then diagOneOrPrimePow L.l Iᶜ 1 i * v i else 0
  let w₂ : VLf u := fun i => if i ∈ I then 0 else diagOneOrPrimePow L.l Iᶜ 1 i * v i
  have hw : Matrix.diagonal (diagOneOrPrimePow (u := u) L.l Iᶜ 1) *ᵥ v = w₁ + w₂ := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ I <;> simp [w₁, w₂, hi]
  have hG : (glDiag hd h.m1 Iᶜ 1).valᵀ *ᵥ y = B'ᵀ *ᵥ w₁ + B'ᵀ *ᵥ w₂ := by
    rw [gl_val, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_add]
  have h1 : IsIntegralVector₄ (B'ᵀ *ᵥ w₁) := int_mulVec h.perp.ib fun i => by
    by_cases hi : i ∈ I
    · have hi' : i ∉ Iᶜ := by simpa using hi
      have e₂ : w₁ i = (Bᵀ *ᵥ ((L.l ^ 1 : ℕ) • y)) i := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, nsmul_eq_mul]
        simp [w₁, hi, diagOneOrPrimePow, v]
      rw [e₂]
      exact int_mulVec h.perp.ib' hy i
    · simp [w₁, hi]
  have h2 : B'ᵀ *ᵥ w₂ ∈ conn (S.s₂ p) := by
    have e₂ : perp (S.W₁ p) = conn (S.s₂ p) := perp_perp _
    rw [← e₂, h.perp.mem]
    intro i hi
    rw [mulVec_cancel' h.perp]
    have hi' : i ∈ I := by simpa using hi
    simp [w₂, hi']
  rw [hG, map_add, (S.sp₂ p).int _ h1, zero_add]
  simpa using h2 1

end ReductionSubspaceInclusion
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace DualReductionSystem
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord)
open _root_.UnitaryShimuraModels.AbS DegreeOnePlaceValuation AdaptedIntegralMatrices DiagonalLatticeDivisibility TorsionPointCardinality ReductionSubspaceTransport ReductionSubspaceInclusion
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

def inverseTranspose₉ (δ : LocalGL4 u) : LocalGL4 u where
  val := (δ⁻¹.val)ᵀ
  inv := δ.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, localGL4_val_mul_inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, gl_im, Matrix.transpose_one]

theorem inverseTranspose_one₅ : inverseTranspose₉ (1 : LocalGL4 u) = 1 := Units.ext (by simp [inverseTranspose₉])

theorem inverseTranspose_mul₄ (a b : LocalGL4 u) : inverseTranspose₉ (a * b) = inverseTranspose₉ a * inverseTranspose₉ b := Units.ext (by
  show (((a * b)⁻¹).val)ᵀ = (a⁻¹.val)ᵀ * (b⁻¹.val)ᵀ
  rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

theorem int_det {A : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E u)} (hA : IsIntegralMatrix₇ A) : Valued.v A.det ≤ 1 := by
  let A' : Matrix (Fin 4) (Fin 4) (u.adicCompletionIntegers E) := fun i j => ⟨A i j, hA i j⟩
  have e : A = (u.adicCompletionIntegers E).subtype.mapMatrix A' := by ext i j; rfl
  rw [e, ← RingHom.map_det]
  exact v_coe _

theorem valuation_det_complementary_degree {l r a : ℕ} (hd : DegOne u l) {δ : LocalGL4 u} (hB : IsBoundedDenominator₂ l r δ)
    (ha : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ⁻¹.val.det) = WithZero.exp (-(a : ℤ))) :
    a ≤ 8 * r ∧ Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ.val.det) = WithZero.exp (-((8 * r - a : ℕ) : ℤ)) := by
  have hdet : δ⁻¹.val.det * δ.val.det = 1 := by rw [← Matrix.det_mul, gl_im, Matrix.det_one]
  have hp : ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ⁻¹.val.det) * ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ.val.det) =
      (l : DefiniteUnitaryGroup.Ew E u) ^ (8 * r) := by
    rw [mul_mul_mul_comm, hdet, mul_one, ← pow_add]; congr 1; ring
  have hv := congrArg Valued.v hp
  rw [map_mul, ha, v_pow_l hd] at hv
  have h1 : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ.val.det) ≤ 1 := by
    have e : (l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ.val.det = (((l : DefiniteUnitaryGroup.Ew E u) ^ r) • δ.val).det := by
      rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm r]
    rw [e]
    exact int_det fun i j => hB.1 i j
  have h0 : Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (4 * r) * δ.val.det) ≠ 0 := fun h => by
    rw [h, mul_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have e2 := WithZero.exp_log h0
  rw [← e2, ← WithZero.exp_add, WithZero.exp_inj] at hv
  rw [← e2, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  have hle : a ≤ 8 * r := by push_cast at hv; omega
  refine ⟨hle, ?_⟩
  rw [← e2]
  congr 1
  push_cast [Nat.cast_sub hle] at hv ⊢
  omega

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents₂ O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W} {t : ℕ}

def symSys (hd : DegOne u L.l) (S : ReductionSystem₂ κ g L w u t) : ReductionSystem₂ κ g L (L.c w) u t where
  P := S.P
  act := fun p δ => S.act p (inverseTranspose₉ δ)
  act_one := fun p => by rw [inverseTranspose_one₅, S.act_one]
  act_mul := fun p a b => by rw [inverseTranspose_mul₄, S.act_mul]
  ob := S.ob
  c := S.c
  pol := S.pol
  rk := S.rk
  s₁ := S.s₂
  s₂ := S.s₁
  sp₁ := S.sp₂
  sp₂ := fun p => by rw [L.cc]; exact S.sp₁ p
  isog := fun p δ r hB => by
    obtain ⟨φ, h⟩ := S.isog p (inverseTranspose₉ δ) r ⟨fun i j => hB.2 j i, fun i j => hB.1 j i⟩
    refine ⟨φ, ⟨IsogenyAtPlaceCancellation.atPlace_conj h.atPlace₃, fun y => ?_, h.h₁, fun hi => h.divisorCondition fun i j => hi j i,
      fun hi => by rw [L.cc]; exact h.dv fun i j => hi j i, fun a ha => ?_⟩⟩
    · have := h.h₂ y
      have e : ((inverseTranspose₉ δ)⁻¹.val)ᵀ = δ.val := Matrix.transpose_transpose _
      rwa [e] at this
    · obtain ⟨hle, hv⟩ := valuation_det_complementary_degree hd hB ha
      have e : ((inverseTranspose₉ δ)⁻¹.val).det = δ.val.det := Matrix.det_transpose _
      rw [← e] at hv
      have H := h.dg _ hv
      have H2 := H.2
      rw [Nat.sub_sub_self hle] at H2
      refine ⟨H2, ?_⟩
      rw [L.cc]
      exact H.1

end DualReductionSystem

open AdaptedIntegralMatrices ReductionSubspaceTransport ReductionSubspaceInclusion DualReductionSystem in
theorem reductionSystemAtPlace_of_calculus (K : LocalIsogenyCalculus₂) (rkc : RkCalc) (nil : NilCalc) (lat : HeckeTypeLattices) : ReductionSystemSubspaces₂ := by
  intro O _ _ _ _ _ W _ L g κ _ _ E _ _ u w t S hl hd ht p
  obtain ⟨B, B', I, h⟩ := exists_adapted (S.W₂ p)
  obtain ⟨C, C', J, h'⟩ := exists_adapted (S.W₁ p)
  have c₁ := card_torsionAt_of_adapted_basis L hd (S.sp₁ p) h
  have hp2 : perp (S.W₁ p) = conn (S.s₂ p) := perp_perp _
  have h'' : Adapted (conn (S.s₂ p)) C'ᵀ Cᵀ Jᶜ := hp2 ▸ h'.perp
  have c₂ := card_torsionAt_of_adapted_basis L hd (S.sp₂ p) h''
  rw [compl_compl] at c₂
  have inj := Nat.pow_right_injective L.prime.two_le
  have n₁ : Iᶜ.card ≤ 2 := by
    obtain ⟨e, he, h3⟩ := (nil O W L g κ hl w (S.ob p) (S.rk p)).2.2.1
    rw [c₁] at h3
    rw [inj h3]; exact he
  have n₂ : J.card ≤ 2 := by
    obtain ⟨e, he, h3⟩ := (nil O W L g κ hl (L.c w) (S.ob p) (S.rk p)).2.2.1
    rw [c₂] at h3
    rw [inj h3]; exact he
  have f₁ := h.finrank
  have f₂ := h'.finrank
  have hI : I.card + Iᶜ.card = 4 := by simpa using Finset.card_add_card_compl I
  have o₁ : L.IsOrdinaryAt₂ w (S.ob p) ↔ Iᶜ.card = 2 := by
    unfold SplitPlaceIdempotents₂.IsOrdinaryAt₂
    rw [c₁]
    exact ⟨fun e => inj e, fun e => by rw [e]⟩
  have o₂ : L.IsOrdinaryAt₂ (L.c w) (S.ob p) ↔ J.card = 2 := by
    unfold SplitPlaceIdempotents₂.IsOrdinaryAt₂
    rw [c₂]
    exact ⟨fun e => inj e, fun e => by rw [e]⟩
  have hA : L.IsOrdinaryAt₂ w (S.ob p) → L.IsOrdinaryAt₂ (L.c w) (S.ob p) := fun ho => by
    have := ord_two K rkc nil hl hd S ht p ho
    rw [f₂] at this
    exact o₂.2 (by omega)
  have hB : L.IsOrdinaryAt₂ (L.c w) (S.ob p) → L.IsOrdinaryAt₂ w (S.ob p) := fun ho => by
    have := ord_two K rkc nil hl hd (symSys hd S) ht p ho
    have e : Module.finrank (DefiniteUnitaryGroup.Ew E u) ((symSys hd S).W₁ p) = Iᶜ.card := h.perp.finrank
    rw [e] at this
    exact o₁.2 (by omega)
  have hle := w_le K lat rkc hl hd S ht p
  refine ⟨fun δ => act_sub lat hd S p δ, fun y => specialisationMap_eq_zero_iff L hd (S.sp₁ p) y, fun y => specialisationMap_eq_zero_iff L hd (S.sp₂ p) y,
    ⟨hA, hB⟩, fun ho => ?_, fun ho => ⟨hle, ?_, ?_⟩⟩
  · have a1 := o₁.1 ho
    have a2 := o₂.1 (hA ho)
    exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by omega), by omega⟩
  · have a2 : J.card ≠ 2 := fun e => ho (hB (o₂.2 e))
    omega
  · have a1 : Iᶜ.card ≠ 2 := fun e => ho (o₁.2 e)
    omega

end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.TwistFrobeniusVerschiebung
open MiddleDegreeVanishing _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
def NN (w : W) (X : AbelianSchemeWithAction₂ O κ g) (k : ℕ) : Prop := ∃ X', ∃ τ : L.FrobeniusTwist₂ k X X', L.DividesAtPlace₂ w (L.mul X' 1) τ.V
theorem pow_one_mul {X Y : AbelianSchemeWithAction₂ O κ g} (ρ : Hom X.X Y.X) : Hom.comp ρ (L.mul X 1) = L.l • ρ := by
  unfold SplitPlaceIdempotents₂.mul; rw [Hom.comp_nsmul_id, pow_one]
variable (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
variable {n m : ℕ} {X X' X'' Y Y' Z : AbelianSchemeWithAction₂ O κ g}
theorem twist_verschiebung_linear₂ (τ : L.FrobeniusTwist₂ n X X') : IsOrderLinearHom X'.i X.i τ.V := (isLinearWithQuasiInverse_verschiebung L K hl τ).1
theorem twist_frobenius_linear₂ (τ : L.FrobeniusTwist₂ n X X') : IsOrderLinearHom X.i X'.i τ.F := (isLinearWithQuasiInverse_frobenius L K hl τ).1
theorem tw_cmp (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ m X' X'') : ∃ τ'' : L.FrobeniusTwist₂ (n + m) X X'', τ''.gA = τ'.gA ≫ τ.gA ∧
    τ''.F = Hom.comp τ'.F τ.F ∧ τ''.V = Hom.comp τ.V τ'.V :=
  ((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.1 m X'' τ'
theorem tw_ex (n : ℕ) (X : AbelianSchemeWithAction₂ O κ g) : ∃ X', Nonempty (L.FrobeniusTwist₂ n X X') := (K.tw O W L g κ hl).1 n X
theorem nn_all {w : W} {k : ℕ} (h : NN L w X k) (X'' : AbelianSchemeWithAction₂ O κ g) (τ' : L.FrobeniusTwist₂ k X X'') : L.DividesAtPlace₂ w (L.mul X'' 1) τ'.V := by
  obtain ⟨X', τ, b, ρ, hU, he⟩ := h
  obtain ⟨θ, -, lθ, -, -, e⟩ := ((K.tw O W L g κ hl).2.2 k X X'' τ').2.2.2.2.1 X' τ
  refine ⟨b, Hom.comp ρ θ, hU, ?_⟩
  rw [← e, Hom.comp_assoc, lθ b, ← Hom.comp_assoc, he, Hom.comp_assoc, Hom.comp_assoc, mul_left]
theorem nn_up {w : W} (h : NN L w X m) : NN L w X (m + 1) := by
  obtain ⟨X', τ, b, ρ, hU, he⟩ := h
  obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_ex L K hl 1 X'
  obtain ⟨τ'', -, -, hV⟩ := tw_cmp L K hl τ τ₁
  refine ⟨X₁, τ'', b, Hom.comp ρ τ₁.V, hU, ?_⟩
  rw [hV, Hom.comp_assoc, twist_verschiebung_linear₂ L K hl τ₁ b, ← Hom.comp_assoc, he, Hom.comp_assoc, Hom.comp_assoc, mul_left]
theorem dv_F_iff_dv_V {w : W} {a r : ℕ} (τ : L.FrobeniusTwist₂ (a + r) X X') : L.DividesAtPlace₂ w τ.F (L.mul X a) ↔ L.DividesAtPlace₂ w (L.mul X' r) τ.V := by
  constructor
  · rintro ⟨b, ρ, hU, e⟩
    refine ⟨b, ρ, hU, cancel (q_mul L X' a).2 ?_⟩
    rw [← mul_left, twist_verschiebung_linear₂ L K hl τ b, ← Hom.comp_assoc, e, Hom.comp_assoc, Hom.comp_assoc, mul_comp,
      (K.tw O W L g κ hl).2.2 _ X X' τ |>.2.2.1]
  · rintro ⟨b, ρ, hU, e⟩
    refine ⟨b, ρ, hU, cancel (q_mul L X r).2 ?_⟩
    rw [Hom.comp_assoc, Hom.comp_assoc, ← mul_left L τ.F r, ← Hom.comp_assoc ρ, ← e, ← mul_left L (End.h (X.i b)) r,
      ← Hom.comp_assoc, mul_comp, Hom.comp_assoc, ← twist_frobenius_linear₂ L K hl τ b, ← Hom.comp_assoc, τ.VF, add_comm]
theorem dividesAt_frobenius_verschiebung_iff_succ {w : W} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ 1 X' X'') (τ'' : L.FrobeniusTwist₂ (n + 1) X X'') (hF : τ''.F = Hom.comp τ'.F τ.F) :
    L.DividesAtPlace₂ w τ'.F τ.V ↔ L.DividesAtPlace₂ w τ''.F (L.mul X n) := by
  have key : ∀ (b : O) (ρ : Hom X''.X X.X), Hom.comp (Hom.comp τ.V (End.h (X'.i b))) τ.F = Hom.comp (L.mul X n) (End.h (X.i b)) := fun b ρ => by
    rw [Hom.comp_assoc, ← twist_frobenius_linear₂ L K hl τ b, ← Hom.comp_assoc, τ.VF]
  constructor
  · rintro ⟨b, ρ, hU, e⟩
    exact ⟨b, ρ, hU, by rw [← key b ρ, e, hF, Hom.comp_assoc]⟩
  · rintro ⟨b, ρ, hU, e⟩
    refine ⟨b, ρ, hU, cancel (isLinearWithQuasiInverse_frobenius L K hl τ).2 ?_⟩
    rw [key b ρ, e, hF, Hom.comp_assoc]
theorem nn_F {w : W} (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ 1 X' X'') : L.DividesAtPlace₂ w τ'.F τ.V ↔ NN L w X (n + 1) := by
  obtain ⟨τ'', -, hF, -⟩ := tw_cmp L K hl τ τ'
  rw [dividesAt_frobenius_verschiebung_iff_succ L K hl τ τ' τ'' hF, dv_F_iff_dv_V L K hl τ'']
  exact ⟨fun h => ⟨X'', τ'', h⟩, fun h => nn_all L K hl h X'' τ''⟩
theorem superspecial_iff_NN_two {w : W} (hR : L.HasHeightFourDimensionTwo X) : L.SSp w X ↔ NN L w X 2 := by
  have dF : ∀ X' (τ : L.FrobeniusTwist₂ 2 X X'), L.HasDegreeAtPlace w τ.F 4 := fun X' τ => degreeAt_frobenius₂ L K hl w 2 X X' τ hR
  constructor
  · rintro ⟨X', τ, h⟩
    exact ⟨X', τ, (dv_F_iff_dv_V L K hl (a := 1) (r := 1) τ).1
      (dividesAt_symm_of_degreeAt_eq L K w (q_mul L X 1) (isLinearWithQuasiInverse_frobenius L K hl τ) (hR w).1 (dF X' τ) h)⟩
  · rintro ⟨X', τ, h⟩
    exact ⟨X', τ, dividesAt_symm_of_degreeAt_eq L K w (isLinearWithQuasiInverse_frobenius L K hl τ) (q_mul L X 1) (dF X' τ) (hR w).1
      ((dv_F_iff_dv_V L K hl (a := 1) (r := 1) τ).2 h)⟩
theorem twist_sigma_faithfullyFlat (τ : L.FrobeniusTwist₂ m X X') : τ.σ.FaithfullyFlat := by
  refine RingHom.FaithfullyFlat.of_bijective ⟨τ.σ.injective, fun y => ?_⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos L.prime.pos m)
  exact ⟨x, by rw [τ.hσ, hx]⟩
theorem tw_N {w : W} {r : ℕ} {Xm Xn : AbelianSchemeWithAction₂ O κ g} (τm : L.FrobeniusTwist₂ m X Xm) (τn : L.FrobeniusTwist₂ n X Xn) (τc : L.FrobeniusTwist₂ n Xm Z) :
    L.DividesAtPlace₂ w (L.mul Xn r) τn.V ↔ L.DividesAtPlace₂ w (L.mul Z r) τc.V := by
  have oa := twist_isActionBaseChange L K τm τm.σ τm.hσ
  obtain ⟨e', oe, -, -, hV⟩ := BaseChangeTwist.exists_baseChange_frobenius_twist K.dv L hl oa τn τc
  have H := ((K.bc O W L g κ κ τm.σ).2 Xn Xn X Z Z Xm e' e' τm.gA oe oe oa).2.2 (L.mul Xn r) (L.mul Z r)
    (DivisibilityAtPlaceDescent.mul_comm_actionBaseChange L oe r) |>.2.2.2.2.2 w τn.V τc.V hV
  exact ⟨H.1, H.2 (twist_sigma_faithfullyFlat L K hl τm) (q_mul L Xn r) (twist_verschiebung_linear₂ L K hl τn)⟩
theorem nn_tw {w : W} {k : ℕ} (τ : L.FrobeniusTwist₂ m X X') : NN L w X k ↔ NN L w X' k := by
  obtain ⟨Z₁, ⟨τn⟩⟩ := tw_ex L K hl k X
  obtain ⟨Z, ⟨τc⟩⟩ := tw_ex L K hl k X'
  exact ⟨fun h => ⟨Z, τc, (tw_N L K hl τ τn τc).1 (nn_all L K hl h Z₁ τn)⟩,
    fun h => ⟨Z₁, τn, (tw_N L K hl τ τn τc).2 (nn_all L K hl h Z τc)⟩⟩
theorem adjoint_frobenius_verschiebung (c : Cl.Pic X.X.A) (τ : L.FrobeniusTwist₂ n X X') : Adj c (Cl.pbc τ.gA c) τ.F τ.V ∧ Adj (Cl.pbc τ.gA c) c τ.V τ.F := by
  have h := (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.1 c)
  have hp : 0 < L.l ^ n := pow_pos L.prime.pos n
  have h1 := (K.adj κ g X.X X'.X c (Cl.pbc τ.gA c)).1 τ.F τ.V (L.l ^ n) hp h.1 τ.VF
  exact ⟨h.2, ((K.adj κ g X'.X X.X (Cl.pbc τ.gA c) c).1 τ.V τ.F (L.l ^ n) hp h1.2 ((K.tw O W L g κ hl).2.2 n X X' τ).2.2.1).1⟩
theorem dividesAt_frobenius_iff_conj_verschiebung {u : W} {c : Cl.Pic X.X.A} {t : ℕ} (ht : ¬ L.l ∣ t) (hP : IsPol X c t) (τ : L.FrobeniusTwist₂ n X X') :
    L.DividesAtPlace₂ u (L.mul X 1) τ.F ↔ L.DividesAtPlace₂ (L.c u) (L.mul X' 1) τ.V := by
  have o := twist_isActionBaseChange L K τ τ.σ τ.hσ
  have hP' : IsPol X' (Cl.pbc τ.gA c) t := ((K.bc O W L g κ κ τ.σ).2 X X X X' X' X' _ _ _ o o o).1 c t hP
  have cop : Nat.Coprime t L.l := ((Nat.Prime.coprime_iff_not_dvd L.prime).2 ht).symm
  obtain ⟨a₁, a₂⟩ := adjoint_frobenius_verschiebung L K hl c τ
  constructor
  · rintro ⟨b, ρ, hU, e⟩
    obtain ⟨k, hk⟩ := (K.adj κ g X'.X X.X (Cl.pbc τ.gA c) c).2.2.2 O X.i t L.l (Hom.comp (End.h (X.i (star b))) τ.V)
      (Hom.comp τ.F (End.h (X.i b))) ρ hP L.prime.pos cop (fun T s y x => by
        rw [Hom.comp_app, Hom.comp_app, ← a₂ T s y]
        have := hP.ros (star b) T s (Hom.app τ.V s y) x
        rwa [star_star] at this) (by rw [e, pow_one_mul L ρ])
    refine ⟨star b, k, (unitAt_iff_conj_star L u b).1 hU, ?_⟩
    rw [twist_verschiebung_linear₂ L K hl τ, hk, pow_one_mul L k]
  · rintro ⟨b, ρ, hU, e⟩
    obtain ⟨k, hk⟩ := (K.adj κ g X.X X'.X c (Cl.pbc τ.gA c)).2.2.2 O X'.i t L.l (Hom.comp τ.F (End.h (X.i (star b))))
      (Hom.comp τ.V (End.h (X'.i b))) ρ hP' L.prime.pos cop (fun T s x y => by
        rw [Hom.comp_app, Hom.comp_app, a₁ T s]
        have := hP.ros (star b) T s x (Hom.app τ.V s y)
        rw [star_star] at this
        exact this.trans (congrArg _ (IsogenyPointLifting.isOrderLinearHom_app (twist_verschiebung_linear₂ L K hl τ) b y).symm)) (by rw [e, pow_one_mul L ρ])
    have hU' : L.IsUnitAtPlace₂ u (star b) := by simpa [L.cc] using (unitAt_iff_conj_star L (L.c u) b).1 hU
    exact ⟨star b, k, hU', by rw [hk, pow_one_mul L k]⟩
def VerschiebungPowerDivisible (w : W) (X : AbelianSchemeWithAction₂ O κ g) (k : ℕ) : Prop := ∃ n X', ∃ τ : L.FrobeniusTwist₂ n X X', L.DividesAtPlace₂ w (L.mul X' k) τ.V
omit hl in
theorem property_at_zero (hl : (L.l : κ) = 0) (w : W) (X : AbelianSchemeWithAction₂ O κ g) : VerschiebungPowerDivisible L w X 0 := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex L K hl 1 X
  refine ⟨1, X', τ, 1, τ.V, unitAt_one₃ L w, ?_⟩
  rw [act_one]; unfold SplitPlaceIdempotents₂.mul; rw [pow_zero, one_smul]
theorem nilpotentKernel_succ {w : W} {k : ℕ} (hN : ∃ n, NN L w X n) (h : VerschiebungPowerDivisible L w X k) : VerschiebungPowerDivisible L w X (k + 1) := by
  obtain ⟨n, Xn, τn, hn⟩ := hN
  obtain ⟨m, Xm, τm, b, ρ, U, e⟩ := h
  obtain ⟨Z, ⟨τc⟩⟩ := tw_ex L K hl n Xm
  obtain ⟨c, ρ', U', e'⟩ := (tw_N L K hl τm τn τc).1 hn
  obtain ⟨τ'', -, -, hV⟩ := tw_cmp L K hl τm τc
  refine ⟨m + n, Z, τ'', b * c, Hom.comp ρ ρ', unitAt_mul₃ L w U U', ?_⟩
  rw [hV, act_mul, Hom.comp_assoc, ← Hom.comp_assoc τc.V, twist_verschiebung_linear₂ L K hl τc b, Hom.comp_assoc, e', ← Hom.comp_assoc, e,
    Hom.comp_assoc, ← Hom.comp_assoc _ ρ', mul_left, Hom.comp_assoc, ← Hom.comp_assoc ρ, mul_comp, add_comm]
theorem nilpotentKernel_all {w : W} (hN : ∃ n, NN L w X n) (k : ℕ) : VerschiebungPowerDivisible L w X k := by
  induction k with
  | zero => exact property_at_zero L K hl w X
  | succ k ih => exact nilpotentKernel_succ L K hl hN ih
theorem nil_q {w : W} {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) (hN : ∃ n, NN L w X n) : ∃ n, NN L w Y n := by
  obtain ⟨ψ, N, hN0, e⟩ := hq.2
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0.ne' L.l L.prime.ne_one
  obtain ⟨n, Xn, τ, b, ρ, U, ee⟩ := nilpotentKernel_all L K hl hN (a + 1)
  obtain ⟨Yn, ⟨τy⟩⟩ := tw_ex L K hl n Y
  obtain ⟨f', hf⟩ := ex_up L K hl τ τy f
  obtain ⟨ψ', hψ⟩ := ex_up L K hl τy τ ψ
  have fψ := (q_flip hN0 hq.1 e).2
  have hff : Hom.comp f' ψ' = N • Hom.id Yn.X := by
    refine cancel (isLinearWithQuasiInverse_frobenius L K hl τy).2 ?_
    rw [Hom.comp_assoc, ← sq_F L K hl hψ, ← Hom.comp_assoc, ← sq_F L K hl hf, Hom.comp_assoc, fψ, Hom.comp_nsmul_id,
      Hom.nsmul_id_comp]
  have lf : IsOrderLinearHom Xn.i Yn.i f' := lin_cancel (isLinearWithQuasiInverse_frobenius L K hl τ) (by
    rw [← sq_F L K hl hf]; exact (q_comp hq (isLinearWithQuasiInverse_frobenius L K hl τy)).1)
  have hact : Hom.comp (End.h (Yn.i (m : O))) (L.mul Yn a) = Hom.comp f' ψ' := by
    rw [hff, act_nat, hNm]; unfold SplitPlaceIdempotents₂.mul
    rw [Hom.nsmul_id_comp, smul_smul, mul_comm]
  refine ⟨n, Yn, τy, b * m, Hom.comp f (Hom.comp ρ ψ'), unitAt_mul₃ L w U (unitAt_natCast_of_not_dvd₂ L w hm), cancel (q_mul L Yn a).2 ?_⟩
  rw [act_mul, Hom.comp_assoc, Hom.comp_assoc, hact, ← Hom.comp_assoc _ f', ← lf b, Hom.comp_assoc, ← Hom.comp_assoc τy.V,
    ← sq_V L K hl hf, Hom.comp_assoc, ← Hom.comp_assoc τ.V, ee, Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc,
    Hom.comp_assoc, mul_comp, mul_left, add_comm]
theorem superspecial_of_unit_isogeny {w : W} {f : Hom X.X Y.X} {ρ : Hom Y.X X.X} (hρ : IsOrderLinearHom Y.i X.i ρ) {b : O} (U : L.IsUnitAtPlace₂ w b)
    (e2 : Hom.comp f ρ = End.h (Y.i b)) (h : L.SSp w X) : L.SSp w Y := by
  obtain ⟨X₂, τ, c, ρ₂, U', e⟩ := h
  obtain ⟨Y₂, ⟨τy⟩⟩ := tw_ex L K hl 2 Y
  obtain ⟨f₂, hf⟩ := ex_up L K hl τ τy f
  refine ⟨Y₂, τy, b * c, Hom.comp f₂ (Hom.comp ρ₂ ρ), unitAt_mul₃ L w U U', ?_⟩
  rw [act_mul, ← e2, Hom.comp_assoc f, hρ c, ← Hom.comp_assoc, ← Hom.comp_assoc, sq_F L K hl hf, Hom.comp_assoc,
    Hom.comp_assoc, ← Hom.comp_assoc τ.F, e, Hom.comp_assoc, Hom.comp_assoc, mul_left, Hom.comp_assoc]
end DerivedPatching.TwistFrobeniusVerschiebung
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.OrdinaryEtalePointCount
open MiddleDegreeVanishing _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy DerivedPatching.TwistFrobeniusVerschiebung MiddleDegreeVanishing.DerivationCotangentSquare MiddleDegreeVanishing.FrobeniusKernelRepresentation
theorem cnt {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) (P : G → Prop) (h0 : P 0)
    (hs : ∀ x y, P x → P y → P (x - y)) [Finite {x // P x}] : ∃ r, Nat.card {x // P x} = Nat.card {x // P x ∧ φ x = 0} * r ∧
    ∀ (Q : H → Prop) [Finite {y // Q y}], (∀ x, P x → Q (φ x)) → r ≤ Nat.card {y // Q y} ∧
      ((∀ y, Q y → ∃ x, P x ∧ φ x = y) → r = Nat.card {y // Q y}) := by
  let S : AddSubgroup G := AddSubgroup.ofSub {x | P x} ⟨0, h0⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact hs x y hx hy)
  have : Finite S := (inferInstance : Finite {x // P x})
  let ψ : S →+ H := φ.comp S.subtype
  refine ⟨Nat.card ψ.range, ?_, fun Q _ hQ => ?_⟩
  · have e1 : Nat.card {x // P x ∧ φ x = 0} = Nat.card ψ.ker :=
      Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => φ x = 0)).symm
    rw [e1, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]; rfl
  · let ι : ψ.range → {y // Q y} := fun y => ⟨y.1, by obtain ⟨x, hx⟩ := y.2; rw [← hx]; exact hQ _ x.2⟩
    have hi : Function.Injective ι := fun a b h => Subtype.ext (congrArg (fun z : {y // Q y} => z.1) h)
    refine ⟨Nat.card_le_card_of_injective ι hi, fun hS => Nat.card_congr (Equiv.ofBijective ι ⟨hi, fun y => ?_⟩)⟩
    obtain ⟨x, hx, e⟩ := hS y.1 y.2
    exact ⟨⟨φ x, ⟨⟨x, hx⟩, rfl⟩⟩, Subtype.ext e⟩
section et
variable {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} {X : AbS κ g}
theorem et_pt {S : MiddleDegreeVanishing.PointSubfunctor₂ X} {n : ℕ} (ho : Ord X S n) (hc : Nat.card {x : X.P κ // S κ x} = n) (T : Type) [CommRing T]
    [Algebra κ T] [IsLocalRing T] (x : X.P T) (hx : S T x) (ρ : T →ₐ[κ] κ) (h0 : P.map X ρ x = 0) : x = 0 := by
  obtain ⟨A, _, _, x₀, hf, _, hn, hr₀⟩ := ho
  have hr : RepBy S x₀ := hr₀
  have hred := red_of_card (κ := κ) (A := A) (by rw [Nat.card_congr (ptsEquiv hr), hc, hn])
  obtain ⟨u, rfl⟩ := ((hr T x).1).1 hx
  have : IsReduced A := ⟨fun y hy => hred y hy⟩
  have : IsArtinianRing A := isArtinian_of_tower κ inferInstance
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  have ht : P.map X (ρ.comp u) x₀ = 0 := by rw [← pmap_comp]; exact h0
  set t : A →ₐ[κ] κ := ρ.comp u
  obtain ⟨J, hJ⟩ := exists_isCompl (RingHom.ker t : Ideal A)
  have h1 : (1 : A) ∈ RingHom.ker t ⊔ J := by rw [hJ.sup_eq_top]; trivial
  obtain ⟨a, ha, ε, hε, hae⟩ := Submodule.mem_sup.1 h1
  have ρε : ρ (u ε) = 1 := by
    have : t (a + ε) = 1 := by rw [show a + ε = 1 from hae, map_one]
    rw [map_add, show t a = 0 from ha, zero_add] at this
    exact this
  have hu : IsUnit (u ε) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (u ε) with h | h
    · exact h
    · have := h.map ρ
      rw [map_sub, map_one, ρε, sub_self] at this
      exact absurd this not_isUnit_zero
  have hk : ∀ y, t y = 0 → u y = 0 := fun y hy => by
    have hz : y * ε = 0 := by
      have m1 : y * ε ∈ RingHom.ker t := Ideal.mul_mem_right _ _ hy
      have m2 : y * ε ∈ J := Ideal.mul_mem_left _ _ hε
      have := hJ.inf_eq_bot ▸ (Submodule.mem_inf.2 ⟨m1, m2⟩)
      exact this
    have := congrArg u hz
    rw [_root_.map_mul, map_zero] at this
    exact (hu.mul_left_eq_zero).1 this
  have hu0 : u = (Algebra.ofId κ T).comp t := AlgHom.ext fun y => by
    have := hk (y - algebraMap κ A (t y)) (by simp)
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at this
    exact this
  rw [hu0, ← pmap_comp, ht, map_zero]
end et
section pts
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem kernelAt_isGrp₂ (w : W) {X : AbelianSchemeWithAction₂ O κ g} {Y : AbS κ g} (h : Hom X.X Y) : (L.KernelAtPlace₂ w h).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, primary_point_zero L X w⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_zero], primary_sub_of_primary L hx.2 hy.2⟩⟩
variable (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
variable {n m : ℕ} {X X' X'' Y Y' Z : AbelianSchemeWithAction₂ O κ g}
theorem card_F (τ : L.FrobeniusTwist₂ 1 X X') (S : X.X.P κ → Prop) (S' : X'.X.P κ → Prop) (h : ∀ x, S x ↔ S' (Hom.app τ.F _ x)) :
    Nat.card {x // S x} = Nat.card {y // S' y} := by
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨Hom.app τ.F _ x.1, (h _).1 x.2⟩) ⟨fun x y e => ?_, fun y => ?_⟩)
  · have e' := congrArg (fun z : {y // S' y} => z.1) e
    exact Subtype.ext (sub_eq_zero.1 (frob_inj L K hl τ _ (by rw [map_sub]; exact sub_eq_zero.2 e')))
  · obtain ⟨x, hx⟩ := pt_surj τ.F (isLinearWithQuasiInverse_frobenius L K hl τ).2 y.1
    exact ⟨⟨x, (h x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
theorem primary_frobenius_iff₂ (τ : L.FrobeniusTwist₂ 1 X X') {w : W} (x : X.X.P κ) : L.IsPrimaryPoint₂ X' w (Hom.app τ.F _ x) ↔ L.IsPrimaryPoint₂ X w x := by
  refine ⟨?_, primary_app_of_primary L (twist_frobenius_linear₂ L K hl τ)⟩
  rintro ⟨n, a, b⟩
  refine ⟨n, frob_inj L K hl τ _ (by rw [map_nsmul, a]), frob_inj L K hl τ _ ?_⟩
  rw [IsogenyPointLifting.isOrderLinearHom_app (twist_frobenius_linear₂ L K hl τ), b]
theorem card_V (τ : L.FrobeniusTwist₂ 1 X X') {w : W} :
    Nat.card {x // L.KernelAtPlace₂ w (L.mul X 1) κ x} = Nat.card {y // L.KernelAtPlace₂ w τ.V κ y} :=
  card_F L K hl τ _ _ fun x => by
    unfold SplitPlaceIdempotents₂.KernelAtPlace₂
    rw [primary_frobenius_iff₂ L K hl τ, ← Hom.comp_app, τ.VF]
theorem card_tw (τ : L.FrobeniusTwist₂ 1 X X') {w : W} :
    Nat.card {x // L.KernelAtPlace₂ w (L.mul X 1) κ x} = Nat.card {y // L.KernelAtPlace₂ w (L.mul X' 1) κ y} :=
  card_F L K hl τ _ _ fun x => by
    unfold SplitPlaceIdempotents₂.KernelAtPlace₂
    rw [primary_frobenius_iff₂ L K hl τ, ← Hom.comp_app, mul_left, Hom.comp_app]
    exact and_congr_left fun _ => ⟨fun h => by rw [h, map_zero], fun h => frob_inj L K hl τ _ h⟩
theorem ordinary_twist_iff₂ (τ : L.FrobeniusTwist₂ 1 X X') {w : W} : L.IsOrdinaryAt₂ w X ↔ L.IsOrdinaryAt₂ w X' := by
  unfold SplitPlaceIdempotents₂.IsOrdinaryAt₂; rw [card_tw L K hl τ]
theorem degreeAt_verschiebung₂ (hR : L.HasHeightFourDimensionTwo X) (w : W) (τ : L.FrobeniusTwist₂ n X X') : L.HasDegreeAtPlace w τ.V (2 * n) :=
  (((rankCalculus_of_localIsogenyCalculus K O W L g κ hl X).2 hR).2.2 w n X' τ).2.1
theorem tan_bot (hR : L.HasHeightFourDimensionTwo X) {w : W} (τ : L.FrobeniusTwist₂ 1 X X') (d : X'.X.Lie) : L.IsOrdinaryAt₂ w X ↔ L.TangentKernelAtPlace₂ w X' d τ.V = ⊥ := by
  have H := (K.fs κ g X'.X d (L.KernelAtPlace₂ w τ.V) (L.l ^ 2) (degreeAt_verschiebung₂ L K hl hR w τ)).2.2.2.1 (kernelAt_isGrp₂ L w τ.V)
  unfold SplitPlaceIdempotents₂.IsOrdinaryAt₂
  rw [card_V L K hl τ, H, Submodule.eq_bot_iff]
  exact forall_congr' fun v => by rw [DifferentialTangentAction.mem_tangentKernel_iff_tanIn L hl X' d τ.V w v]
theorem ord_F (hR : L.HasHeightFourDimensionTwo X) {w : W} (τ : L.FrobeniusTwist₂ 1 X X') (ho : L.IsOrdinaryAt₂ w X) (T : Type) [CommRing T] [Algebra κ T] [IsLocalRing T]
    (x : X.X.P T) (ρ : T →ₐ[κ] κ) (hx : L.KernelAtPlace₂ w (L.mul X 1) T x) (h0 : P.map X.X ρ x = 0) : Hom.app τ.F _ x = 0 := by
  refine et_pt (S := L.KernelAtPlace₂ w τ.V) (degreeAt_verschiebung₂ L K hl hR w τ) ((card_V L K hl τ).symm.trans ho) T _ ⟨?_, ?_⟩ ρ ?_
  · rw [← Hom.comp_app, τ.VF]; exact hx.1
  · exact primary_app_of_primary L (twist_frobenius_linear₂ L K hl τ) hx.2
  · rw [← FrobeniusKernelRepresentation.app_map, h0, map_zero]
theorem card_pow (hR : L.HasHeightFourDimensionTwo X) (w : W) : ∃ e ≤ 2, Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X 1) κ x} = L.l ^ e := by
  obtain ⟨X', ⟨τ⟩⟩ := tw_ex L K hl 1 X
  have H := K.fs κ g X'.X (Classical.choice (lie_ex X'.X)) (L.KernelAtPlace₂ w τ.V) (L.l ^ 2) (degreeAt_verschiebung₂ L K hl hR w τ)
  have hle := H.2.2.1
  rw [← card_V L K hl τ] at hle
  have : Fact L.l.Prime := ⟨L.prime⟩
  have H1 := K.fs κ g X.X (Classical.choice (lie_ex X.X)) (L.KernelAtPlace₂ w (L.mul X 1)) (L.l ^ 4) (hR w).1
  have fin := H1.2.1
  let S : AddSubgroup (X.X.P κ) := AddSubgroup.ofSub {x | L.KernelAtPlace₂ w (L.mul X 1) κ x} ⟨0, ((kernelAt_isGrp₂ L w _) κ).1⟩ (fun x hx y hy => by
    rw [← sub_eq_add_neg]; exact ((kernelAt_isGrp₂ L w _) κ).2 x y hx hy)
  have : Finite S := fin
  have tor : ∀ x : S, L.l • x = 0 := fun x => Subtype.ext (by
    have := x.2.1
    rw [show L.mul X 1 = L.l • Hom.id X.X by unfold SplitPlaceIdempotents₂.mul; rw [pow_one], ← pow_one L.l, app_nsmul_id₂] at this
    simpa using this)
  letI m₀ : Module (ZMod L.l) S := AddCommGroup.zmodModule tor
  have mf : Module.Finite (ZMod L.l) S := Module.Finite.of_finite
  have hc : Nat.card S = L.l ^ Module.finrank (ZMod L.l) S := by
    have := @Module.natCard_eq_pow_finrank (ZMod L.l) S _ _ m₀ mf
    rwa [Nat.card_zmod] at this
  refine ⟨Module.finrank (ZMod L.l) S, ?_, hc⟩
  have h2 : Nat.card S ≤ L.l ^ 2 := hle
  rw [hc] at h2
  exact (Nat.pow_le_pow_iff_right L.prime.one_lt).1 h2
end pts
end DerivedPatching.OrdinaryEtalePointCount
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.VerschiebungNilpotence
open MiddleDegreeVanishing _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteAlgebraDimension MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy DerivedPatching.TwistFrobeniusVerschiebung DerivedPatching.OrdinaryEtalePointCount MiddleDegreeVanishing.DifferentialTangentAction
theorem la {κ V₂ V₁ V₀ : Type} [Field κ] [AddCommGroup V₂] [Module κ V₂] [AddCommGroup V₁] [Module κ V₁] [AddCommGroup V₀]
    [Module κ V₀] (P : Submodule κ V₂) (hP : Module.finrank κ P = 2) (D₁ : V₂ →ₗ[κ] V₁) (D₀ : V₁ →ₗ[κ] V₀) {k₀ u : V₂}
    (hk : k₀ ∈ P) (hk0 : k₀ ≠ 0) (hu : u ∈ P) (h1 : D₁ k₀ = 0) (h2 : D₁ u ≠ 0) (h3 : D₀ (D₁ u) = 0) :
    ∀ p ∈ P, D₀ (D₁ p) = 0 := by
  have : Module.Finite κ P := Module.finite_of_finrank_pos (by omega)
  have li : LinearIndependent κ ![k₀, u] := by
    rw [LinearIndependent.pair_iff]
    intro a c e
    have := congrArg D₁ e
    simp only [map_add, map_smul, h1, smul_zero, zero_add, map_zero, smul_eq_zero, h2, or_false] at this
    subst this
    simpa [hk0] using e
  have hs : Submodule.span κ (Set.range ![k₀, u]) ≤ P := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [hk, hu]
  have he := Submodule.eq_of_le_of_finrank_eq hs (by rw [finrank_span_eq_card li, hP]; simp)
  intro p hp
  rw [← he, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at hp
  obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.1 hp
  simp [h1, h3]
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem mem_tan {X : AbelianSchemeWithAction₂ O κ g} {Y : AbS κ g} {d : X.X.Lie} {d' : Y.Lie} {h : Hom X.X Y} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' h D) (w : W) (v : d.V) : v ∈ L.TangentKernelAtPlace₂ w X d h ↔ v ∈ L.LieAtPlace w X d ∧ D v = 0 := by
  simp only [SplitPlaceIdempotents₂.TangentKernelAtPlace₂, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun ⟨a, b⟩ => ⟨a, b d' D hD⟩, fun ⟨a, b⟩ => ⟨a, fun d'' E hE => tangentVector_injective d'' ?_⟩⟩
  rw [← app_tv_eq_tv_of_isD hE, app_tv_eq_tv_of_isD hD, b, map_zero, map_zero]
theorem lie_map (hl : (L.l : κ) = 0) {X Y : AbelianSchemeWithAction₂ O κ g} {d : X.X.Lie} {d' : Y.X.Lie} {h : Hom X.X Y.X} {D : d.V →ₗ[κ] d'.V}
    (hD : Lie.IsDifferentialOf d d' h D) (hq : IsOrderLinearHom X.i Y.i h) (w : W) {v : d.V} (hv : v ∈ L.LieAtPlace w X d) : D v ∈ L.LieAtPlace w Y d' := by
  rw [mem_lieAtPlace_iff L hl X d w _ (isDifferential_actionDifferential₂ X.i d)] at hv
  rw [mem_lieAtPlace_iff L hl Y d' w _ (isDifferential_actionDifferential₂ Y.i d')]
  have e := isDifferential_unique₄ (isDifferential_comp₆ (isDifferential_actionDifferential₂ X.i d (L.e w)) hD) (hq (L.e w) ▸ isDifferential_comp₆ hD (isDifferential_actionDifferential₂ Y.i d' (L.e w)))
  have := LinearMap.congr_fun e v
  simp only [LinearMap.comp_apply] at this
  rw [← this, hv]
variable (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
variable {n m : ℕ} {X X' X'' Y Y' Z : AbelianSchemeWithAction₂ O κ g}
theorem rk_tw (hR : L.HasHeightFourDimensionTwo X) (τ : L.FrobeniusTwist₂ n X X') : L.HasHeightFourDimensionTwo X' := (rk_iff L K hl τ.F (isLinearWithQuasiInverse_frobenius L K hl τ)).1 hR
theorem fr2 (hR : L.HasHeightFourDimensionTwo X) (w : W) (d : X.X.Lie) : Module.finrank κ (L.LieAtPlace w X d) = 2 :=
  ((rankCalculus_of_localIsogenyCalculus K O W L g κ hl X).1 d fun u => (hR u).1).2 hR w
theorem tan_nn {w : W} (τ : L.FrobeniusTwist₂ n X X') (d : X'.X.Lie) : L.TangentKernelAtPlace₂ w X' d τ.V = L.LieAtPlace w X' d ↔ NN L w X (n + 1) := by
  obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_ex L K hl 1 X'
  rw [← nn_F L K hl τ τ₁]
  exact (((K.dz O W L g κ hl w X' X₁ τ₁ d).2.1 X τ.V (twist_verschiebung_linear₂ L K hl τ)).2).symm
theorem step {w : W} {k : ℕ} (hR : L.HasHeightFourDimensionTwo Y) (hO : ¬ L.IsOrdinaryAt₂ w Y) (h : NN L w Y (1 + (1 + k) + 1)) :
    NN L w Y (1 + k + 1) ∨ NN L w Y 3 := by
  obtain ⟨X₁, ⟨τa⟩⟩ := tw_ex L K hl 1 Y
  obtain ⟨X₂, ⟨τb⟩⟩ := tw_ex L K hl 1 X₁
  obtain ⟨Z, ⟨τc⟩⟩ := tw_ex L K hl k X₂
  obtain ⟨τbc, -, -, hbc⟩ := tw_cmp L K hl τb τc
  obtain ⟨τ, -, -, hV⟩ := tw_cmp L K hl τa τbc
  obtain ⟨τab, -, -, hab⟩ := tw_cmp L K hl τa τb
  obtain ⟨dZ⟩ := lie_ex Z.X
  obtain ⟨d₂⟩ := lie_ex X₂.X
  obtain ⟨d₁⟩ := lie_ex X₁.X
  obtain ⟨d₀⟩ := lie_ex Y.X
  obtain ⟨Dc, hDc⟩ := exists_isDifferential₃ dZ d₂ τc.V
  obtain ⟨Db, hDb⟩ := exists_isDifferential₃ d₂ d₁ τb.V
  obtain ⟨Da, hDa⟩ := exists_isDifferential₃ d₁ d₀ τa.V
  have hR₁ := rk_tw L K hl hR τa
  by_cases H : NN L w X₁ (1 + k + 1)
  · exact Or.inl ((nn_tw L K hl τa).2 H)
  refine Or.inr ((tan_nn L K hl τab d₂).1 (le_antisymm inf_le_left fun p hp => ?_))
  have hbcD : Lie.IsDifferentialOf dZ d₁ τbc.V (Db ∘ₗ Dc) := hbc ▸ isDifferential_comp₆ hDc hDb
  have hD : Lie.IsDifferentialOf dZ d₀ τ.V (Da ∘ₗ (Db ∘ₗ Dc)) := hV ▸ isDifferential_comp₆ hbcD hDa
  have hT := (tan_nn L K hl τ dZ).2 h
  rw [← tan_nn L K hl τbc dZ] at H
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ L.LieAtPlace w Z dZ, v ∉ L.TangentKernelAtPlace₂ w Z dZ τbc.V := by
    by_contra hh
    push Not at hh
    exact H (le_antisymm inf_le_left hh)
  have e1 : Db (Dc v) ≠ 0 := fun e => hv' ((mem_tan L hbcD w v).2 ⟨hv, e⟩)
  have e2 : Da (Db (Dc v)) = 0 := ((mem_tan L hD w v).1 (hT ▸ hv)).2
  have e3 := lie_map L hl hDc (twist_verschiebung_linear₂ L K hl τc) w hv
  have hne : L.TangentKernelAtPlace₂ w X₂ d₂ τb.V ≠ ⊥ := fun e => hO ((ordinary_twist_iff₂ L K hl τa).2 ((tan_bot L K hl hR₁ τb d₂).2 e))
  obtain ⟨k₀, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hk1, hk2⟩ := (mem_tan L hDb w k₀).1 hk
  have hfin := la _ (fr2 L K hl (rk_tw L K hl hR₁ τb) w d₂) Db Da hk1 hk0 e3 hk2 e1 e2 p hp
  exact (mem_tan L (hab ▸ isDifferential_comp₆ hDb hDa) w p).2 ⟨hp, hfin⟩
theorem down {w : W} (hR : L.HasHeightFourDimensionTwo Y) (hO : ¬ L.IsOrdinaryAt₂ w Y) (k : ℕ) (h : NN L w Y (k + 3)) : NN L w Y 3 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases step L K hl (k := k + 1) hR hO (by convert h using 1; omega) with h' | h'
    · exact ih (by convert h' using 1; omega)
    · exact h'
theorem ord_tan {w : W} (k : ℕ) : ∀ (X : AbelianSchemeWithAction₂ O κ g), L.HasHeightFourDimensionTwo X → L.IsOrdinaryAt₂ w X → ∃ m, m = k + 1 ∧ ∃ (Z : AbelianSchemeWithAction₂ O κ g) (τ : L.FrobeniusTwist₂ m X Z)
    (d : Z.X.Lie), L.TangentKernelAtPlace₂ w Z d τ.V = ⊥ := by
  induction k with
  | zero =>
    intro X hR hO
    obtain ⟨X₁, ⟨τ⟩⟩ := tw_ex L K hl 1 X
    obtain ⟨d⟩ := lie_ex X₁.X
    exact ⟨1, rfl, X₁, τ, d, (tan_bot L K hl hR τ d).1 hO⟩
  | succ k ih =>
    intro X hR hO
    obtain ⟨X₁, ⟨τ₁⟩⟩ := tw_ex L K hl 1 X
    obtain ⟨m, rfl, Z, τ, d, ht⟩ := ih X₁ (rk_tw L K hl hR τ₁) ((ordinary_twist_iff₂ L K hl τ₁).1 hO)
    obtain ⟨τ'', -, -, hV⟩ := tw_cmp L K hl τ₁ τ
    obtain ⟨d₁⟩ := lie_ex X₁.X
    obtain ⟨d₀⟩ := lie_ex X.X
    obtain ⟨D, hD⟩ := exists_isDifferential₃ d d₁ τ.V
    obtain ⟨D₁, hD₁⟩ := exists_isDifferential₃ d₁ d₀ τ₁.V
    refine ⟨_, by omega, Z, τ'', d, (Submodule.eq_bot_iff _).2 fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := (mem_tan L (hV ▸ isDifferential_comp₆ hD hD₁) w v).1 hv
    have h3 : D v ∈ L.TangentKernelAtPlace₂ w X₁ d₁ τ₁.V := (mem_tan L hD₁ w (D v)).2 ⟨lie_map L hl hD (twist_verschiebung_linear₂ L K hl τ) w h1, h2⟩
    rw [(tan_bot L K hl hR τ₁ d₁).1 hO] at h3
    have h4 : v ∈ L.TangentKernelAtPlace₂ w Z d τ.V := (mem_tan L hD w v).2 ⟨h1, h3⟩
    rwa [ht] at h4
theorem ord_no {w : W} {k : ℕ} (hR : L.HasHeightFourDimensionTwo X) (hO : L.IsOrdinaryAt₂ w X) : ¬ NN L w X (k + 2) := fun h => by
  obtain ⟨m, rfl, Z, τ, d, ht⟩ := ord_tan L K hl k X hR hO
  have h1 := (tan_nn L K hl τ d).2 h
  have f := fr2 L K hl (rk_tw L K hl hR τ) w d
  rw [← h1, ht, finrank_bot] at f
  omega
theorem nil_not (hR : L.HasHeightFourDimensionTwo X) {w : W} (h : L.Nil w X) : ¬ L.IsOrdinaryAt₂ w X := fun hO => by
  obtain ⟨n, X', τ, hv⟩ := h
  exact ord_no L K hl (k := n) hR hO (nn_up L K hl (nn_up L K hl ⟨X', τ, hv⟩))
theorem nil_iff (hR : L.HasHeightFourDimensionTwo X) {w : W} : L.Nil w X ↔ NN L w X 3 := by
  refine ⟨fun h => ?_, fun ⟨X', τ, hv⟩ => ⟨3, X', τ, hv⟩⟩
  have hO := nil_not L K hl hR h
  obtain ⟨n, X', τ, hv⟩ := h
  exact down L K hl hR hO n (nn_up L K hl (nn_up L K hl (nn_up L K hl ⟨X', τ, hv⟩)))
end DerivedPatching.VerschiebungNilpotence
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.OrdinarityUnderIsogeny
open MiddleDegreeVanishing _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy DerivedPatching.TwistFrobeniusVerschiebung DerivedPatching.OrdinaryEtalePointCount DerivedPatching.VerschiebungNilpotence
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem app_mul (X : AbelianSchemeWithAction₂ O κ g) (r : ℕ) (x : X.X.P κ) : Hom.app (L.mul X r) _ x = L.l ^ r • x := app_nsmul_id₂ _ x
variable (K : LocalIsogenyCalculus₂)
include K
variable {X Y : AbelianSchemeWithAction₂ O κ g}
theorem finite_kernelAt_points₂ {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) (w : W) : Finite {x // L.KernelAtPlace₂ w f κ x} := by
  obtain ⟨d, hd⟩ := exists_degreeAt_field L K w f hq
  exact (K.fs κ g X.X (Classical.choice (lie_ex X.X)) _ _ hd).2.1
theorem lift_pt {w : W} {m : ℕ} {y : X.X.P κ} (hy : L.KernelAtPlace₂ w (L.mul X m) κ y) :
    ∃ z, L.KernelAtPlace₂ w (L.mul X (m + 1)) κ z ∧ Hom.app (L.mul X 1) _ z = y := by
  obtain ⟨z₀, hz⟩ := pt_surj (L.mul X 1) (q_mul L X 1).2 y
  rw [app_mul, pow_one] at hz
  have hy1 : L.l ^ m • y = 0 := by rw [← app_mul]; exact hy.1
  obtain ⟨M, a, b⟩ := hy.2
  obtain ⟨a', b'⟩ := primary_annihilator_exponent_mono L (show M ≤ M + m + 1 by omega) a b
  set n := M + m + 1 with hn
  have t0 : L.l ^ n • z₀ = 0 := by
    rw [hn, pow_succ, mul_smul, hz, pow_add, mul_smul, hy1, smul_zero]
  obtain ⟨c, hc⟩ := idem_dvd L w
  have p1 : L.IsPrimaryPoint₂ X w (orderActionOnPoints X.i (L.e w ^ n) z₀) := by
    refine ⟨n, by rw [IsogenyPointLifting.orderActionOnPoints_eq_actHom, ← map_nsmul, t0, map_zero], ?_⟩
    rw [← pt_mul, show (1 - L.e w) ^ n * L.e w ^ n = c ^ n * ((L.l ^ n : ℕ) : O) by
      rw [← mul_pow, mul_comm (1 - L.e w), hc, mul_pow]; push_cast; ring]
    exact pt_kill X.i _ _ _ t0
  obtain ⟨b₁, a₁, c₁, he⟩ := exists_inv_mod_pow_of_unitAt L (unitAt_pow₂ L w (unitAt_idempotent₂ L w) n) n
  have hact : orderActionOnPoints X.i (L.e w ^ n * b₁) y = y := by
    have h1 : orderActionOnPoints X.i ((L.l : O) ^ n * a₁) y = 0 := by
      have := pt_kill X.i a₁ (L.l ^ n) y a'
      rwa [show a₁ * ((L.l ^ n : ℕ) : O) = (L.l : O) ^ n * a₁ by push_cast; ring] at this
    have h2 : orderActionOnPoints X.i ((1 - L.e w) ^ n * c₁) y = 0 := by
      rw [mul_comm, pt_mul, b']; exact map_zero _
    rw [he, pt_add, pt_add, pt_one, h1, h2, add_zero, add_zero]
  have hcomm : ∀ (N : ℕ) (c : O) (x : X.X.P κ), N • orderActionOnPoints X.i c x = orderActionOnPoints X.i c (N • x) := fun N c x => by
    simp only [IsogenyPointLifting.orderActionOnPoints_eq_actHom, map_nsmul]
  have e1 : L.l • orderActionOnPoints X.i b₁ (orderActionOnPoints X.i (L.e w ^ n) z₀) = y := by
    rw [hcomm, hcomm, hz, ← pt_mul, mul_comm, hact]
  refine ⟨orderActionOnPoints X.i b₁ (orderActionOnPoints X.i (L.e w ^ n) z₀), ⟨?_, primary_action_stable L p1 b₁⟩, ?_⟩
  · rw [app_mul, pow_succ, mul_smul, e1, hy1]
  · rw [app_mul, pow_one, e1]
theorem card_succ (hR : L.HasHeightFourDimensionTwo X) (w : W) (m : ℕ) : Nat.card {x // L.KernelAtPlace₂ w (L.mul X (m + 1)) κ x} =
    Nat.card {x // L.KernelAtPlace₂ w (L.mul X 1) κ x} * Nat.card {x // L.KernelAtPlace₂ w (L.mul X m) κ x} := by
  have f1 := finite_kernelAt_points₂ L K (q_mul L X (m + 1)) w
  have f2 := finite_kernelAt_points₂ L K (q_mul L X m) w
  obtain ⟨r, h1, h2⟩ := cnt (Hom.app (L.mul X 1) (spm (algebraMap κ κ))) (L.KernelAtPlace₂ w (L.mul X (m + 1)) κ) ((kernelAt_isGrp₂ L w _) κ).1
    ((kernelAt_isGrp₂ L w _) κ).2
  have hp : ∀ x, L.KernelAtPlace₂ w (L.mul X (m + 1)) κ x → L.KernelAtPlace₂ w (L.mul X m) κ (Hom.app (L.mul X 1) _ x) := fun x hx =>
    ⟨by rw [app_mul, app_mul, pow_one, ← mul_smul, ← pow_succ, ← app_mul]; exact hx.1, primary_app_of_primary L (lin_mul L X 1) hx.2⟩
  rw [h1, (h2 _ hp).2 fun y hy => lift_pt L K hy]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩)
  have h' := h.1
  rw [app_mul, pow_one] at h'
  rw [app_mul, pow_succ, mul_smul, h', smul_zero]
theorem card_kernelAt_mul_succ_eq_pow (hR : L.HasHeightFourDimensionTwo X) (w : W) (m : ℕ) : Nat.card {x // L.KernelAtPlace₂ w (L.mul X (m + 1)) κ x} =
    Nat.card {x // L.KernelAtPlace₂ w (L.mul X 1) κ x} ^ (m + 1) := by
  induction m with
  | zero => rw [zero_add, pow_one]
  | succ m ih => rw [card_succ L K hR w, ih, pow_succ' _ (m + 1)]
theorem card_q {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) (w : W) (m : ℕ) : Nat.card {x // L.KernelAtPlace₂ w (L.mul X m) κ x} ≤
    Nat.card {x // L.KernelAtPlace₂ w f κ x} * Nat.card {x // L.KernelAtPlace₂ w (L.mul Y m) κ x} := by
  have f1 := finite_kernelAt_points₂ L K (q_mul L X m) w
  have f2 := finite_kernelAt_points₂ L K (q_mul L Y m) w
  have f3 := finite_kernelAt_points₂ L K hq w
  obtain ⟨r, h1, h2⟩ := cnt (Hom.app f (spm (algebraMap κ κ))) (L.KernelAtPlace₂ w (L.mul X m) κ) ((kernelAt_isGrp₂ L w _) κ).1 ((kernelAt_isGrp₂ L w _) κ).2
  have hp : ∀ x, L.KernelAtPlace₂ w (L.mul X m) κ x → L.KernelAtPlace₂ w (L.mul Y m) κ (Hom.app f _ x) := fun x hx =>
    ⟨by rw [← Hom.comp_app, mul_left, Hom.comp_app, hx.1, map_zero], primary_app_of_primary L hq.1 hx.2⟩
  rw [h1]
  refine Nat.mul_le_mul (Nat.card_le_card_of_injective (fun x => ⟨x.1, x.2.2, x.2.1.2⟩) fun a b e => ?_) (h2 _ hp).1
  exact Subtype.ext (congrArg (fun z : {x // L.KernelAtPlace₂ w f κ x} => z.1) e)
variable (hl : (L.l : κ) = 0)
include hl
theorem ordinary_of_isogeny (hR : L.HasHeightFourDimensionTwo X) {w : W} {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) (hO : L.IsOrdinaryAt₂ w X) : L.IsOrdinaryAt₂ w Y := by
  have hRY := (rk_iff L K hl f hq).1 hR
  obtain ⟨e, he, hc⟩ := card_pow L K hl hRY w
  by_contra hn
  have he1 : e ≤ 1 := by
    by_contra h
    exact hn (by unfold SplitPlaceIdempotents₂.IsOrdinaryAt₂; rw [hc, show e = 2 by omega])
  set c := Nat.card {x // L.KernelAtPlace₂ w f κ x}
  have h := card_q L K hq w (c + 1)
  rw [card_kernelAt_mul_succ_eq_pow L K hR w c, card_kernelAt_mul_succ_eq_pow L K hRY w c, hc, show Nat.card {x // L.KernelAtPlace₂ w (L.mul X 1) κ x} = L.l ^ 2 from hO] at h
  have lp := L.prime.pos
  have h2 : (L.l ^ 2) ^ (c + 1) ≤ c * L.l ^ (c + 1) := h.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((Nat.pow_le_pow_right lp he1).trans_eq (pow_one _)) _))
  have h3 : L.l ^ (c + 1) ≤ c := by
    have : (L.l ^ 2) ^ (c + 1) = L.l ^ (c + 1) * L.l ^ (c + 1) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [this] at h2
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos lp _)
  have := Nat.lt_pow_self L.prime.one_lt (n := c + 1)
  omega
theorem ordinary_isogeny_iff (hR : L.HasHeightFourDimensionTwo X) {w : W} {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) : L.IsOrdinaryAt₂ w X ↔ L.IsOrdinaryAt₂ w Y := by
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  exact ⟨ordinary_of_isogeny L K hl hR hq, ordinary_of_isogeny L K hl ((rk_iff L K hl f hq).1 hR) (q_flip hN hq.1 e).1⟩
end DerivedPatching.OrdinarityUnderIsogeny
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.SuperspecialConjugatePlace
open MiddleDegreeVanishing _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.PlacesAboveResidueChar MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.PointsAtPlaceDichotomy DerivedPatching.TwistFrobeniusVerschiebung DerivedPatching.OrdinaryEtalePointCount DerivedPatching.VerschiebungNilpotence DerivedPatching.OrdinarityUnderIsogeny
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
variable {X X' Y : AbelianSchemeWithAction₂ O κ g}
theorem frob_n {n : ℕ} (τ : L.FrobeniusTwist₂ n X X') (x : X.X.P κ) (h : Hom.app τ.F _ x = 0) : x = 0 := by
  have e1 := τ.frob κ τ.σ x τ.hσ
  have e0 := τ.frob κ τ.σ (0 : X.X.P κ) τ.hσ
  rw [h] at e1
  rw [map_zero] at e0
  have hb : Function.Bijective τ.σ := ⟨τ.σ.injective, fun y => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos L.prime.pos n)
    exact ⟨x, by rw [τ.hσ, hx]⟩⟩
  have : IsIso (CommRingCat.ofHom τ.σ) := (RingEquiv.ofBijective τ.σ hb).toCommRingCatIso.isIso_hom
  exact Subtype.ext ((cancel_epi (spm τ.σ)).1 (e1.symm.trans e0))
theorem superspecial_twist_iff (hR : L.HasHeightFourDimensionTwo X) {w : W} (τ : L.FrobeniusTwist₂ 1 X X') : L.SSp w X ↔ L.SSp w X' := by
  rw [superspecial_iff_NN_two L K hl hR, superspecial_iff_NN_two L K hl (rk_tw L K hl hR τ)]
  exact nn_tw L K hl τ
theorem superspecial_iff_tangentKernel_verschiebung_eq_lie (hR : L.HasHeightFourDimensionTwo X) {w : W} (τ : L.FrobeniusTwist₂ 1 X X') (d : X'.X.Lie) : L.SSp w X ↔ L.TangentKernelAtPlace₂ w X' d τ.V = L.LieAtPlace w X' d := by
  rw [superspecial_iff_NN_two L K hl hR, tan_nn L K hl τ d]
theorem nil_tan (hR : L.HasHeightFourDimensionTwo X) {w : W} (τ : L.FrobeniusTwist₂ 2 X X') (d : X'.X.Lie) : L.Nil w X ↔ L.TangentKernelAtPlace₂ w X' d τ.V = L.LieAtPlace w X' d := by
  rw [nil_iff L K hl hR, tan_nn L K hl τ d]
theorem nil_of_superspecial (hR : L.HasHeightFourDimensionTwo X) {w : W} (h : L.SSp w X) : L.Nil w X := by
  obtain ⟨X', τ, hv⟩ := (superspecial_iff_NN_two L K hl hR).1 h
  exact ⟨2, X', τ, hv⟩
theorem nil_iso (hR : L.HasHeightFourDimensionTwo X) {w : W} {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) : L.Nil w X ↔ L.Nil w Y := by
  obtain ⟨ψ, N, hN, e⟩ := hq.2
  have conv : ∀ {A : AbelianSchemeWithAction₂ O κ g}, L.Nil w A ↔ ∃ n, NN L w A n :=
    ⟨fun ⟨n, X', τ, hv⟩ => ⟨n, X', τ, hv⟩, fun ⟨n, X', τ, hv⟩ => ⟨n, X', τ, hv⟩⟩
  rw [conv, conv]
  exact ⟨nil_q L K hl hq, nil_q L K hl (q_flip hN hq.1 e).1⟩
theorem superspecial_iff_of_dividesAt_id {w : W} {f : Hom X.X Y.X} (hq : IsLinearWithQuasiInverse f) (hd : L.DividesAtPlace₂ w f (Hom.id X.X)) : L.SSp w X ↔ L.SSp w Y := by
  obtain ⟨b, ρ, U, e⟩ := hd
  rw [Hom.id_comp] at e
  have hb := q_act X (ne_zero_of_unitAt₂ L w U)
  have hρ : IsLinearWithQuasiInverse ρ := q_cancel hq (e ▸ hb)
  have e2 : Hom.comp f ρ = End.h (Y.i b) := cancel hq.2 (by rw [Hom.comp_assoc, ← e, hq.1 b])
  exact ⟨superspecial_of_unit_isogeny L K hl hρ.1 U e2, superspecial_of_unit_isogeny L K hl hq.1 U e.symm⟩
theorem tan_le (hR : L.HasHeightFourDimensionTwo X) {w : W} {n : ℕ} (τ : L.FrobeniusTwist₂ n X X') (hN : ¬ L.Nil w X) (d : X'.X.Lie) :
    Module.finrank κ (L.TangentKernelAtPlace₂ w X' d τ.V) ≤ 1 := by
  have f := fr2 L K hl (rk_tw L K hl hR τ) w d
  have : Module.Finite κ (L.LieAtPlace w X' d) := Module.finite_of_finrank_pos (by omega)
  have hlt : L.TangentKernelAtPlace₂ w X' d τ.V < L.LieAtPlace w X' d := lt_of_le_of_ne inf_le_left fun e => by
    obtain ⟨X₁, τ₁, hv⟩ := (tan_nn L K hl τ d).1 e
    exact hN ⟨_, X₁, τ₁, hv⟩
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega
theorem superspecial_conj_of_polarization (hR : L.HasHeightFourDimensionTwo X) {w : W} {c : Cl.Pic X.X.A} {t : ℕ} (ht : ¬ L.l ∣ t) (hP : IsPol X c t) (h : L.SSp w X) :
    L.SSp (L.c w) X := by
  obtain ⟨X', τ, hv⟩ := h
  exact (superspecial_iff_NN_two L K hl hR).2 ⟨X', τ, (dividesAt_frobenius_iff_conj_verschiebung L K hl ht hP τ).1 hv⟩
theorem nil_c (hR : L.HasHeightFourDimensionTwo X) {w : W} {c : Cl.Pic X.X.A} {t : ℕ} (ht : ¬ L.l ∣ t) (hP : IsPol X c t) :
    L.Nil (L.c w) X ↔ ∀ x : X.X.P κ, L.IsPrimaryPoint₂ X w x → x = 0 := by
  constructor
  · rintro ⟨n, X', τ, hv⟩ x hx
    have hd := (dividesAt_frobenius_iff_conj_verschiebung L K hl ht hP τ).2 hv
    obtain ⟨k, hk, -⟩ := id hx
    have key : ∀ (k : ℕ) (x : X.X.P κ), L.IsPrimaryPoint₂ X w x → L.l ^ k • x = 0 → x = 0 := fun k => by
      induction k with
      | zero => intro x _ h0; rwa [pow_zero, one_smul] at h0
      | succ k ih =>
        intro x hx h0
        refine ih x hx (frob_n L K hl τ _ (kernelAt_le_of_dividesAt₂ L (twist_frobenius_linear₂ L K hl τ) hd κ _ ⟨?_, ?_⟩).1)
        · rw [app_mul, pow_one, ← mul_smul, ← pow_succ']; exact h0
        · rw [← app_mul]; exact primary_app_of_primary L (lin_mul L X k) hx
    exact key k x hx hk
  · intro h
    obtain ⟨X₄, ⟨τ⟩⟩ := tw_ex L K hl 4 X
    obtain ⟨d⟩ := lie_ex X.X
    have H := (K.fs κ g X.X d _ _ (hR w).1).2.2.2.2.1 ⟨map_zero _, primary_point_zero L X w⟩ fun x hx => h x hx.2
    have H2 := (H.2 L.l 4 τ.σ X₄.X τ.gA τ.F L.prime hl τ.hσ τ.bc τ.frob).1 le_rfl
    have dv := dividesAt_of_kernelAt_le₂ L (q_mul L X 1) fun T _ _ x hx => ⟨(H2 T x hx).2, (H2 T x hx).1.2⟩
    exact ⟨4, X₄, τ, (dividesAt_frobenius_iff_conj_verschiebung L K hl ht hP τ).1 dv⟩
end DerivedPatching.SuperspecialConjugatePlace
namespace DerivedPatching
open MiddleDegreeVanishing _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS DerivedPatching.TwistFrobeniusVerschiebung DerivedPatching.OrdinaryEtalePointCount DerivedPatching.VerschiebungNilpotence DerivedPatching.OrdinarityUnderIsogeny DerivedPatching.SuperspecialConjugatePlace MiddleDegreeVanishing.PointsAtPlaceDichotomy
theorem nilCalc_of_localIsogenyCalculus (K : MiddleDegreeVanishing.LocalIsogenyCalculus₂) : MiddleDegreeVanishing.NilCalc := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w X hR
  refine ⟨fun X' τ d => nil_tan L K hl hR τ d, fun X' τ d => ⟨superspecial_iff_tangentKernel_verschiebung_eq_lie L K hl hR τ d, tan_bot L K hl hR τ d, superspecial_twist_iff L K hl hR τ,
    fun hO T _ _ _ _ x ρ hx h0 => ord_F L K hl hR τ hO T x ρ hx h0⟩, ?_, nil_of_superspecial L K hl hR, nil_not L K hl hR,
    fun Y f hq => ⟨nil_iso L K hl hR hq, ordinary_isogeny_iff L K hl hR hq, superspecial_iff_of_dividesAt_id L K hl hq⟩,
    fun n X' τ hN d _ => tan_le L K hl hR τ hN d, fun c t ht hP => ⟨⟨superspecial_conj_of_polarization L K hl hR ht hP, fun h => ?_⟩, nil_c L K hl hR ht hP⟩⟩
  · obtain ⟨e, he, hc⟩ := card_pow L K hl hR w
    exact ⟨e, he, hc⟩
  · have := superspecial_conj_of_polarization L K hl hR (w := L.c w) ht hP h
    rwa [L.cc] at this
end DerivedPatching
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.OrderActionQuasiInverse
theorem pt_surj {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} {X Y : AbS κ g} {φ : Hom X Y} (h : HasQuasiInverse φ) (y : Y.P κ) :
    ∃ x : X.P κ, Hom.app φ _ x = y := by
  obtain ⟨ψ, n, hn, e⟩ := h
  obtain ⟨hf, -, hs⟩ := (isogOf_holds κ g X Y φ ψ n hn e).1
  have hp := (IsPullback.of_hasPullback (Hom.m φ) y.1)
  have h1 : IsFinite (pullback.snd (Hom.m φ) y.1) := MorphismProperty.of_isPullback hp hf
  have h2 : Surjective (pullback.snd (Hom.m φ) y.1) := MorphismProperty.of_isPullback hp hs
  have h3 : IsAffine (pullback (Hom.m φ) y.1) := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) y.1)
  obtain ⟨_, hq⟩ := MiddleDegreeVanishing.AbelianVarietyQuotientPoints.alg_of (κ := κ) (A := Γ(pullback (Hom.m φ) y.1, ⊤))
    ((pullback (Hom.m φ) y.1).isoSpec.inv ≫ pullback.snd (Hom.m φ) y.1)
  have h4 : IsFinite (spm (algebraMap κ Γ(pullback (Hom.m φ) y.1, ⊤))) := by
    rw [hq]; infer_instance
  have h5 : Module.Finite κ Γ(pullback (Hom.m φ) y.1, ⊤) := by
    exact RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1 h4)
  have h6 : Nontrivial Γ(pullback (Hom.m φ) y.1, ⊤) := by
    obtain ⟨p, -⟩ := h2.surj (IsLocalRing.closedPoint κ)
    exact PrimeSpectrum.nontrivial ((pullback (Hom.m φ) y.1).isoSpec.hom p)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal Γ(pullback (Hom.m φ) y.1, ⊤)
  obtain ⟨t, -⟩ := MiddleDegreeVanishing.DerivationCotangentSquare.max_pt (κ := κ) M
  have hz : (spm t.toRingHom ≫ (pullback (Hom.m φ) y.1).isoSpec.inv) ≫ pullback.snd (Hom.m φ) y.1 = 𝟙 _ := by
    rw [Category.assoc, ← hq, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap κ Γ(pullback (Hom.m φ) y.1, ⊤)) ≫ CommRingCat.ofHom t.toRingHom = 𝟙 _ := by
      ext a; exact t.commutes a
    exact (congrArg Spec.map this).trans (Spec.map_id _)
  have hw : (spm t.toRingHom ≫ (pullback (Hom.m φ) y.1).isoSpec.inv) ≫ pullback.fst (Hom.m φ) y.1 ≫ Hom.m φ = y.1 := by
    rw [pullback.condition, ← Category.assoc, hz, Category.id_comp]
  refine ⟨⟨(spm t.toRingHom ≫ (pullback (Hom.m φ) y.1).isoSpec.inv) ≫ pullback.fst (Hom.m φ) y.1, ?_⟩, Subtype.ext hw⟩
  have := y.2
  rw [← hw] at this
  simpa [Hom.over] using this
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R] {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g}
  {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
  {g₁ : Hom Y₁.X X.X} {g₂ : Hom Y₂.X X.X}
theorem dividesAt_conj_nsmul_of_multiplier₂ (ad : AdjCalc) {w : W} {m n t : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : Nat.Coprime t m)
    (p₁ : IsPol Y₁ c₁ t) (pX : IsPol X c t)
    (e₁ : Hom.comp g₁ f₁ = m • Hom.id X.X)
    (e₂ : Hom.comp g₂ f₂ = (m * n) • Hom.id X.X) (m₁ : Mult c c₁ f₁ m) (m₂ : Mult c c₂ f₂ (m * n))
    (h : L.DividesAtPlace₂ w f₁ f₂) : L.DividesAtPlace₂ (L.c w) f₂ (n • f₁) := by
  obtain ⟨b, ρ, hb, hρ⟩ := h
  have A₁ : Adj c c₁ f₁ g₁ := ((ad R g X.X Y₁.X c c₁).1 f₁ g₁ _ hm m₁ e₁).1
  have A₂ : Adj c c₂ f₂ g₂ := ((ad R g X.X Y₂.X c c₂).1 f₂ g₂ _ (Nat.mul_pos hm hn) m₂ e₂).1
  have k₁ : Hom.comp f₁ g₁ = m • Hom.id Y₁.X := (isogOf_holds R g X.X Y₁.X f₁ g₁ m hm e₁).2
  have hh : m • ρ = Hom.comp f₂ (Hom.comp (End.h (X.i b)) g₁) := by
    rw [← Hom.comp_nsmul_id ρ, ← k₁, ← Hom.comp_assoc, ← hρ, Hom.comp_assoc]
  have A : Adj c₂ c₁ (Hom.comp f₁ (Hom.comp (End.h (X.i (star b))) g₂)) (m • ρ) := by
    intro T s y₂ y₁
    rw [hh]
    simp only [Hom.comp_app]
    have h1 := A₁ T s (Hom.app (End.h (X.i (star b))) s (Hom.app g₂ s y₂)) y₁
    have h2 := pX.ros b T s (Hom.app g₁ s y₁) (Hom.app g₂ s y₂)
    have h3 := A₂ T s (Hom.app (End.h (X.i b)) s (Hom.app g₁ s y₁)) y₂
    rw [h1, Cl.bil_comm c₂, Cl.bil_comm c]
    exact (h3.trans h2).symm
  obtain ⟨ρ', hρ'⟩ := (ad R g Y₂.X Y₁.X c₂ c₁).2.2.2 O Y₁.i t m _ _ ρ p₁ hm hco A rfl
  refine ⟨star b, ρ', (MiddleDegreeVanishing.PlacesAboveResidueChar.unitAt_iff_conj_star L w b).1 hb, tors_free hm ?_⟩
  rw [← Hom.nsmul_comp _ ρ' f₂, ← hρ', Hom.comp_assoc, Hom.comp_assoc, e₂, Hom.comp_nsmul_id, Hom.comp_nsmul,
    Hom.nsmul_comp, smul_smul]
end DerivedPatching.IsogenyQuotientAtPlace
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X Y₁ Y₂ Z : AbelianSchemeWithAction₂ O κ g}
theorem primary_actP₂ {u : W} {S : SmallScheme₄} {t : S ⟶ Sp κ} {x : X.X.Pt t} (b : O) (h : L.IsPrimaryPoint₂ X u x) : L.IsPrimaryPoint₂ X u (orderActionOnPoints X.i b x) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, ?_, ?_⟩
  · simp only [orderActionOnPoints] at *
    rw [← map_nsmul, h1, map_zero]
  · rw [← pt_mul, mul_comm, pt_mul, h2]; simp only [orderActionOnPoints]; exact map_zero _
theorem primary_of_primary_app_of_ker {u : W} {π : Hom X.X Z.X} (hl : IsOrderLinearHom X.i Z.i π) (hk : ∀ y : X.X.P κ, Hom.app π _ y = 0 → L.IsPrimaryPoint₂ X u y)
    {y : X.X.P κ} (h : L.IsPrimaryPoint₂ Z u (Hom.app π _ y)) : L.IsPrimaryPoint₂ X u y := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨m, a1, -⟩ := hk (L.l ^ n • y) (by rw [map_nsmul, h1])
  obtain ⟨m', -, b2⟩ := hk (orderActionOnPoints X.i ((1 - L.e u) ^ n) y) (by rw [app_act hl, h2])
  refine ⟨(m' + n) + (m + n), ?_, ?_⟩
  · rw [pow_add _ (m' + n), mul_smul, pow_add _ m n, mul_smul, a1, smul_zero]
  · rw [add_comm, pow_add _ (m + n), pow_add _ m' n, pt_mul, pt_mul, b2]; simp only [orderActionOnPoints]; exact map_zero _
theorem dividesAtPlace_iff_kernel_le (K : LocalIsogenyCalculus₂) {u : W} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (q : IsLinearWithQuasiInverse f₁) (l : IsOrderLinearHom X.i Y₂.i f₂) :
    L.DividesAtPlace₂ u f₁ f₂ ↔ (L.KernelAtPlace₂ u f₁).le (L.KernelAtPlace₂ u f₂) := ((K.dv O W L g κ).2.2.2.2.2 u X Y₁ Y₂ f₁ f₂ q l).1
theorem linear_hom_id₂ (X : AbelianSchemeWithAction₂ O κ g) : IsOrderLinearHom X.i X.i (Hom.id X.X) := fun _ => by rw [Hom.comp_id, Hom.id_comp]
theorem triv_of (K : LocalIsogenyCalculus₂) {u : W} {f : Hom X.X Y₁.X} (q : IsLinearWithQuasiInverse f) (h : L.HasDegreeAtPlace u f 0) {T : Type} [CommRing T] [Algebra κ T]
    {x : X.X.P T} (hx : L.KernelAtPlace₂ u f T x) : x = 0 := by
  have d := ((K.dg O W L g κ u X Y₁ X f q).2.2.2.2.1).1 h
  have := (dividesAtPlace_iff_kernel_le L K q (linear_hom_id₂ X)).1 d T x hx
  simpa [Hom.app_id] using this.1
theorem eq_zero_of_unitAt_actP_primary (K : LocalIsogenyCalculus₂) {u : W} {b : O} (hb : L.IsUnitAtPlace₂ u b) {x : X.X.P κ} (h : L.IsPrimaryPoint₂ X u x)
    (h0 : orderActionOnPoints X.i b x = 0) : x = 0 := by
  have q := q_act X (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u hb)
  exact triv_of L K q ((K.dg O W L g κ u X X X _ q).2.2.2.2.2 b hb) ⟨h0, h⟩
theorem act_sub' {A : AbS κ g} (i : O →+* End A) (b : O) {S : SmallScheme₄} {t : S ⟶ Sp κ} (x y : A.Pt t) :
    orderActionOnPoints i b (x - y) = orderActionOnPoints i b x - orderActionOnPoints i b y := by simp only [orderActionOnPoints]; exact map_sub _ _ _
theorem quot_int (K : LocalIsogenyCalculus₂) (u : W) {h₁ : Hom X.X Y₁.X} {h₂ : Hom X.X Y₂.X} (q₁ : IsLinearWithQuasiInverse h₁) (l₂ : IsOrderLinearHom X.i Y₂.i h₂) :
    ∃ (Z : AbelianSchemeWithAction₂ O κ g) (π : Hom X.X Z.X), IsLinearWithQuasiInverse π ∧ ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T),
      Hom.app π _ x = 0 ↔ L.KernelAtPlace₂ u h₁ T x ∧ Hom.app h₂ _ x = 0 := by
  obtain ⟨ψ, N, hN, e⟩ := q₁.2
  obtain ⟨c, hc⟩ := exists_proj L u hN
  have key := kernelAt_iff_projector_fixed L hc (ker_kill e)
  obtain ⟨d₀⟩ := (lieEx_holds κ g X.X).1
  obtain ⟨d, hd⟩ := exists_degreeAt_field L K u h₁ q₁
  obtain ⟨n', -, ho⟩ := (K.fs κ g X.X d₀ _ _ hd).1 g Y₂.X h₂
  have gp : ((L.KernelAtPlace₂ u h₁).ker h₂).IsGrp := fun T _ _ => ⟨⟨MiddleDegreeVanishing.IsogenyDegreeAtPlace.kernelAt_zero₂ L u h₁ T, map_zero _⟩, fun x y hx hy => by
    obtain ⟨a₁, a₂⟩ := (key T x).1 hx.1
    obtain ⟨b₁, b₂⟩ := (key T y).1 hy.1
    exact ⟨(key T _).2 ⟨by rw [map_sub, a₁, b₁, sub_zero], by rw [act_sub', a₂, b₂]⟩, by rw [map_sub, hx.2, hy.2, sub_zero]⟩⟩
  obtain ⟨Z, π, π', hl, he, hk⟩ := K.qt O g κ X _ n' N gp ho hN (fun T _ _ x hx => ⟨ker_kill e T x hx.1.1, fun b => by
    obtain ⟨a₁, a₂⟩ := (key T x).1 hx.1
    exact ⟨(key T _).2 ⟨by rw [app_act q₁.1, a₁]; simp only [orderActionOnPoints]; exact map_zero _,
      by rw [← pt_mul, mul_comm, pt_mul, a₂]⟩, by rw [app_act l₂, hx.2]; simp only [orderActionOnPoints]; exact map_zero _⟩⟩)
  exact ⟨Z, π, ⟨hl, π', N, hN, he⟩, hk⟩
variable {Z' : AbelianSchemeWithAction₂ O κ g}
theorem int_triv (K : LocalIsogenyCalculus₂) {u : W} {h₁ : Hom X.X Y₁.X} {h₂ : Hom X.X Y₂.X} {π : Hom X.X Z.X} {a₁ : Hom Z.X Y₁.X}
    {a₂ : Hom Z.X Y₂.X} {β₁ β₂ : O} (q₁ : IsLinearWithQuasiInverse h₁) (q₂ : IsLinearWithQuasiInverse h₂) (qπ : IsLinearWithQuasiInverse π)
    (hk : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace₂ u h₁ T x ∧ Hom.app h₂ _ x = 0)
    (u₁ : L.IsUnitAtPlace₂ u β₁) (u₂ : L.IsUnitAtPlace₂ u β₂) (e₁ : Hom.comp h₁ (End.h (X.i β₁)) = Hom.comp a₁ π)
    (e₂ : Hom.comp h₂ (End.h (X.i β₂)) = Hom.comp a₂ π) {T : Type} [CommRing T] [Algebra κ T] {x : Z.X.P T}
    (hx : L.KernelAtPlace₂ u a₁ T x) (hy : Hom.app a₂ _ x = 0) : x = 0 := by
  have qa₁ : IsLinearWithQuasiInverse a₁ := q_cancel qπ (e₁ ▸ q_comp (q_act X (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u u₁)) q₁)
  have la₂ : IsOrderLinearHom Z.i Y₂.i a₂ := lin_cancel qπ (e₂ ▸ (q_comp (q_act X (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u u₂)) q₂).1)
  obtain ⟨Z', π₃, q₃, k₃⟩ := quot_int L K u qa₁ la₂
  have D₁ : L.DividesAtPlace₂ u π₃ a₁ := (dividesAtPlace_iff_kernel_le L K q₃ qa₁.1).2 fun T _ _ y hy => ⟨((k₃ T y).1 hy.1).1.1, hy.2⟩
  have D₂ : L.DividesAtPlace₂ u π₃ a₂ := (dividesAtPlace_iff_kernel_le L K q₃ la₂).2 fun T _ _ y hy => ⟨((k₃ T y).1 hy.1).2, hy.2⟩
  have E₁ : L.DividesAtPlace₂ u (Hom.comp π₃ π) h₁ :=
    dividesAt_trans₃ L (e₁ ▸ dividesAt_comp_right₂ L qπ.1 D₁) ⟨β₁, Hom.id _, u₁, (Hom.id_comp _).symm⟩
  have E₂ : L.DividesAtPlace₂ u (Hom.comp π₃ π) h₂ :=
    dividesAt_trans₃ L (e₂ ▸ dividesAt_comp_right₂ L qπ.1 D₂) ⟨β₂, Hom.id _, u₂, (Hom.id_comp _).symm⟩
  have q₃π := q_comp qπ q₃
  have E : L.DividesAtPlace₂ u (Hom.comp π₃ π) π := (dividesAtPlace_iff_kernel_le L K q₃π qπ.1).2 fun T _ _ y hy =>
    ⟨(hk T y).2 ⟨(dividesAtPlace_iff_kernel_le L K q₃π q₁.1).1 E₁ T y hy, ((dividesAtPlace_iff_kernel_le L K q₃π q₂.1).1 E₂ T y hy).1⟩, hy.2⟩
  obtain ⟨d, hd⟩ := exists_degreeAt_field L K u π qπ
  obtain ⟨d', hd'⟩ := exists_degreeAt_field L K u π₃ q₃
  have le := ((K.dg O W L g κ u X Z' Z _ q₃π).2.2.2.1 π _ _ qπ (degreeAt_comp_field L K u qπ q₃ hd hd') hd E).1
  have d0 : d' = 0 := by omega
  exact triv_of L K q₃ (d0 ▸ hd') ⟨(k₃ T x).2 ⟨hx, hy⟩, hx.2⟩
theorem no_pts (K : LocalIsogenyCalculus₂) {u : W} {h₁ : Hom X.X Y₁.X} {h₂ : Hom X.X Y₂.X} {π : Hom X.X Z.X} {a₁ : Hom Z.X Y₁.X}
    {β₁ : O} (qπ : IsLinearWithQuasiInverse π)
    (hk : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace₂ u h₁ T x ∧ Hom.app h₂ _ x = 0)
    (u₁ : L.IsUnitAtPlace₂ u β₁) (e₁ : Hom.comp h₁ (End.h (X.i β₁)) = Hom.comp a₁ π)
    (H : ∀ y : X.X.P κ, L.IsPrimaryPoint₂ X u y → Hom.app h₁ _ y = 0 → Hom.app h₂ _ y = 0) {x : Z.X.P κ}
    (hx : L.KernelAtPlace₂ u a₁ κ x) : x = 0 := by
  obtain ⟨y, rfl⟩ := pt_surj qπ.2 x
  have py := primary_of_primary_app_of_ker L qπ.1 (fun y h => ((hk κ y).1 h).1.2) hx.2
  have e : Hom.app h₁ _ (orderActionOnPoints X.i β₁ y) = 0 := by
    have := congrArg (fun f => Hom.app f _ y) e₁
    simp only [Hom.comp_app] at this
    exact this.trans hx.1
  have p1 := primary_actP₂ L β₁ py
  exact eq_zero_of_unitAt_actP_primary L K u₁ hx.2 (by rw [← app_act qπ.1]; exact (hk κ _).2 ⟨⟨e, p1⟩, H _ p1 e⟩)
end DerivedPatching.IsogenyQuotientAtPlace
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X X' Y Y' : AbelianSchemeWithAction₂ O κ g} {n : ℕ}
theorem fr_inj (τ : L.FrobeniusTwist₂ n X X') {x : X.X.P κ} (h : Hom.app τ.F _ x = 0) : x = 0 :=
  by
  have hb : Function.Bijective τ.σ := ⟨τ.σ.injective, fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos L.prime.pos n)
    exact ⟨z, by rw [τ.hσ, hz]⟩⟩
  have e1 := τ.frob κ τ.σ x τ.hσ
  have e2 := τ.frob κ τ.σ (0 : X.X.P κ) τ.hσ
  rw [h] at e1
  rw [map_zero] at e2
  have h3 : spm τ.σ ≫ x.1 = spm τ.σ ≫ (0 : X.X.P κ).1 := e1.symm.trans e2
  have : IsIso (CommRingCat.ofHom τ.σ) := (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom τ.σ)).2 hb
  have : IsIso (spm τ.σ) := inferInstance
  exact Subtype.ext ((cancel_epi _).1 h3)
variable (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
theorem tq (τ : L.FrobeniusTwist₂ n X X') : IsLinearWithQuasiInverse τ.F := ((K.tw O W L g κ hl).2.2 n X X' τ).1
theorem tv (τ : L.FrobeniusTwist₂ n X X') : IsLinearWithQuasiInverse τ.V := ((K.tw O W L g κ hl).2.2 n X X' τ).2.1
theorem tm (τ : L.FrobeniusTwist₂ n X X') (c : Cl.Pic X.X.A) : Mult c (Cl.pbc τ.gA c) τ.F (L.l ^ n) :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.1 c).1
theorem existenceProperty (τ : L.FrobeniusTwist₂ n X X') (τ' : L.FrobeniusTwist₂ n Y Y') (f : Hom X.X Y.X) : ∃ f', τ.Map τ' f f' :=
  (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').1 f
theorem twist_frobenius_verschiebung_comm {τ : L.FrobeniusTwist₂ n X X'} {τ' : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X} (hm : τ.Map τ' f f') :
    Hom.comp τ'.F f = Hom.comp f' τ.F ∧ Hom.comp f τ.V = Hom.comp τ'.V f' := by
  obtain ⟨a, b, -⟩ := (((K.tw O W L g κ hl).2.2 n X X' τ).2.2.2.2.2.2.2 Y Y' τ').2.2 f f' hm
  exact ⟨a, b⟩
theorem tw_desc {Z Z' : AbelianSchemeWithAction₂ O κ g} {τ : L.FrobeniusTwist₂ n X X'} {τ₁ : L.FrobeniusTwist₂ n Y Y'} {τ₂ : L.FrobeniusTwist₂ n Z Z'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    {h : Hom X.X Z.X} {h' : Hom X'.X Z'.X} (hf : τ.Map τ₁ f f') (hh : τ.Map τ₂ h h') (qf : IsLinearWithQuasiInverse f) (lh : IsOrderLinearHom X.i Z.i h)
    {u : W} (d : L.DividesAtPlace₂ u f' h') : L.DividesAtPlace₂ u f h := by
  have bj : Function.Bijective τ.σ := ⟨τ.σ.injective, fun y => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos L.prime.pos n)
    exact ⟨z, by rw [τ.hσ, hz]⟩⟩
  exact (((K.bc O W L g κ κ τ.σ).2 X Y Z X' Y' Z' τ.gA τ₁.gA τ₂.gA ⟨τ.bc, τ.lin⟩ (twist_isActionBaseChange L K τ₁ τ.σ τ.hσ)
    (twist_isActionBaseChange L K τ₂ τ.σ τ.hσ)).2.2 f f' hf).2.2.2.2.2 u h h' hh |>.2 (RingHom.FaithfullyFlat.of_bijective bj) qf lh d
variable {Y₁ Y₂ Y₂' : AbelianSchemeWithAction₂ O κ g} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
  {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} {f₂' : Hom X'.X Y₂'.X}
theorem twist_dividesAt_comp_verschiebung {u : W} {r M t d : ℕ} (τ : L.FrobeniusTwist₂ M X X') (τ₂ : L.FrobeniusTwist₂ M Y₂ Y₂') (ht : ¬ L.l ∣ t) (pX : IsPol X c t)
    (p₁ : IsPol Y₁ c₁ t) (a₁ : L.AtW u r c c₁ f₁) (a₂ : L.AtW u r c c₂ f₂) (hm : τ.Map τ₂ f₂ f₂')
    (hd : L.HasDegreeAtPlace (L.c u) f₁ d) (hdM : d ≤ M)
    (H : ∀ x : X.X.P κ, L.IsPrimaryPoint₂ X (L.c u) x → Hom.app f₁ _ x = 0 → Hom.app f₂ _ x = 0) :
    L.DividesAtPlace₂ u f₂' (Hom.comp f₁ τ.V) := by
  obtain ⟨g₁, e₁⟩ := a₁.qi
  obtain ⟨g₂, e₂⟩ := a₂.qi
  have q₁ : IsLinearWithQuasiInverse f₁ := ((K.atPlace₃ O W L g κ u X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearWithQuasiInverse f₂ := ((K.atPlace₃ O W L g κ u X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  obtain ⟨d₀⟩ := (lieEx_holds κ g X.X).1
  have hle : L.l ^ d ≤ L.l ^ M := Nat.pow_le_pow_right L.prime.pos hdM
  have hS := (K.fs κ g X.X d₀ _ _ hd).2.2.2.2.2 L.l M τ₂.σ g Y₂.X Y₂'.X τ₂.gA τ₂.F f₂ L.prime hl τ₂.hσ τ₂.bc τ₂.frob hle
    (fun x hx => H x hx.2 hx.1)
  have D0 : L.DividesAtPlace₂ (L.c u) f₁ (Hom.comp τ₂.F f₂) :=
    (dividesAtPlace_iff_kernel_le L K q₁ (q_comp q₂ (tq L K hl τ₂)).1).2 fun T _ _ x hx => ⟨(hS T x hx).2, hx.2⟩
  have M₂ : Mult c (Cl.pbc τ₂.gA c₂) (Hom.comp τ₂.F f₂) (L.l ^ (2 * r) * L.l ^ M) := by
    have := MiddleDegreeVanishing.IsogenyAtPlaceCancellation.mult_comp a₂.mult (tm L K hl τ₂ c₂)
    rwa [mul_comm] at this
  have E₂ : Hom.comp (Hom.comp g₂ τ₂.V) (Hom.comp τ₂.F f₂) = (L.l ^ (2 * r) * L.l ^ M) • Hom.id X.X := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc τ₂.V τ₂.F f₂, τ₂.VF, mul_left L, ← Hom.comp_assoc, e₂, mul_comp L]
    show L.l ^ (M + 2 * r) • _ = _
    rw [pow_add, mul_comm]
  have D1 := dividesAt_conj_nsmul_of_multiplier₂ L K.adj (w := L.c u) (pow_pos L.prime.pos _) (pow_pos L.prime.pos M) (MiddleDegreeVanishing.IsogenyAtPlaceCancellation.cop_pow ht _) p₁ pX
    e₁ E₂ a₁.mult M₂ D0
  rw [L.cc, (twist_frobenius_verschiebung_comm L K hl hm).1, show L.l ^ M • f₁ = Hom.comp (Hom.comp f₁ τ.V) τ.F by
    rw [Hom.comp_assoc, τ.VF]; exact (Hom.comp_nsmul_id _ _).symm] at D1
  exact (dividesAt_comp_right_iff₂ L (tq L K hl τ)).1 D1
theorem ind_no {V : Type} [AddCommGroup V] [Module κ V] [Module.Finite κ V] {U : Submodule κ V} (h : Module.finrank κ U ≤ 1)
    {v v' : V} (hv : v ∈ U) (hv' : v' ∈ U) : ¬ LinearIndependent κ ![v, v'] := fun hi => by
  have h1 := finrank_span_eq_card hi
  have h2 : Submodule.span κ (Set.range ![v, v']) ≤ U := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hv
    · exact hv')
  have := Submodule.finrank_mono h2
  simp at h1
  omega
theorem fr_kill {u : W} {A B Y₁ : AbelianSchemeWithAction₂ O κ g} {a : Hom A.X Y₁.X} {e m : ℕ} (ρ : L.FrobeniusTwist₂ m A B) (d₀ : A.X.Lie) (hd : L.HasDegreeAtPlace u a e)
    (he : e ≤ m) (z : ∀ x, L.KernelAtPlace₂ u a κ x → x = 0) : (L.KernelAtPlace₂ u a).le ((L.KernelAtPlace₂ u a).ker ρ.F) :=
  (((K.fs κ g A.X d₀ _ _ hd).2.2.2.2.1 (MiddleDegreeVanishing.IsogenyDegreeAtPlace.kernelAt_zero₂ L u a κ) z).2 L.l m ρ.σ B.X ρ.gA ρ.F L.prime hl ρ.hσ ρ.bc
    ρ.frob).1 (Nat.pow_le_pow_right L.prime.pos he)
theorem chain_end (nc : NilCalc) {u : W} {M : ℕ} {A A' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ M A A') {a₁ : Hom A'.X Y₁.X}
    {a₂ : Hom A'.X Y₂.X} (q₁ : IsLinearWithQuasiInverse a₁) (q₂ : IsLinearWithQuasiInverse a₂) (hM : 2 ≤ M) (hR : L.HasHeightFourDimensionTwo A) (hN : ¬ L.Nil u A)
    (k₁ : (L.KernelAtPlace₂ u a₁).le (L.KernelAtPlace₂ u τ.V)) (k₂ : (L.KernelAtPlace₂ u a₂).le (L.KernelAtPlace₂ u τ.V)) (z₁ : ∀ x, L.KernelAtPlace₂ u a₁ κ x → x = 0)
    (z₂ : ∀ x, L.KernelAtPlace₂ u a₂ κ x → x = 0) : (L.KernelAtPlace₂ u a₁).le (L.KernelAtPlace₂ u a₂) ∨ (L.KernelAtPlace₂ u a₂).le (L.KernelAtPlace₂ u a₁) := by
  obtain ⟨d₀⟩ := (lieEx_holds κ g A'.X).1
  obtain ⟨e₁, h₁⟩ := exists_degreeAt_field L K u a₁ q₁
  obtain ⟨e₂, h₂⟩ := exists_degreeAt_field L K u a₂ q₂
  obtain ⟨e, he⟩ := exists_degreeAt_field L K u τ.V (tv L K hl τ)
  obtain ⟨B, ⟨ρ⟩⟩ := (K.tw O W L g κ hl).1 (e₁ + e₂) A'
  obtain ⟨B₁, ⟨ρ₁⟩⟩ := (K.tw O W L g κ hl).1 1 A'
  obtain ⟨n', -, ho⟩ := (K.fs κ g A'.X d₀ _ _ he).1 g B.X ρ.F
  have hf : Module.finrank κ (L.TangentKernelAtPlace₂ u A' d₀ τ.V) ≤ 1 :=
    (nc O W L g κ hl u A hR).2.2.2.2.2.2.1 M A' τ hN d₀ hM
  have mem : ∀ v, TanIn d₀ ((L.KernelAtPlace₂ u τ.V).ker ρ.F) v → v ∈ L.TangentKernelAtPlace₂ u A' d₀ τ.V := fun v hv =>
    (((K.dz O W L g κ hl u A' B₁ ρ₁ d₀).2.1 A τ.V (tv L K hl τ).1).1 v).2 fun h => (hv h).1
  exact ((K.fs κ g A'.X d₀ _ _ ho).2.2.2.2.1 ⟨MiddleDegreeVanishing.IsogenyDegreeAtPlace.kernelAt_zero₂ L u _ κ, map_zero _⟩
    (fun x hx => fr_inj L ρ hx.2)).1 (fun v v' hv hv' => ind_no L K hl hf (mem v hv) (mem v' hv')) _ _ _ _ h₁ h₂
    (fun T _ _ x hx => ⟨k₁ T x hx, (fr_kill L K hl ρ d₀ h₁ (Nat.le_add_right _ _) z₁ T x hx).2⟩)
    (fun T _ _ x hx => ⟨k₂ T x hx, (fr_kill L K hl ρ d₀ h₂ (Nat.le_add_left _ _) z₂ T x hx).2⟩)
end DerivedPatching.IsogenyQuotientAtPlace
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.IsogenyQuotientAtPlace
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius MiddleDegreeVanishing.KernelSplittingProjector
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {X X' A A' Y Y' Y₁ Y₂ Y₁' Y₂' : AbelianSchemeWithAction₂ O κ g} {n : ℕ} {u : W}
theorem dvR {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) (b : O) : L.DividesAtPlace₂ u f (Hom.comp f (End.h (X.i b))) :=
  ⟨1, End.h (Y.i b), MiddleDegreeVanishing.PlacesAboveResidueChar.unitAt_one₃ L u, by rw [act_one, Hom.comp_id, hf b]⟩
theorem dvL {f : Hom X.X Y.X} {b : O} (hb : L.IsUnitAtPlace₂ u b) : L.DividesAtPlace₂ u (Hom.comp f (End.h (X.i b))) f :=
  ⟨b, Hom.id _, hb, (Hom.id_comp _).symm⟩
theorem primary_app_of_linear₂ {f : Hom X.X Y.X} (hf : IsOrderLinearHom X.i Y.i f) {S : SmallScheme₄} {t : S ⟶ Sp κ} {x : X.X.Pt t} (h : L.IsPrimaryPoint₂ X u x) :
    L.IsPrimaryPoint₂ Y u (Hom.app f _ x) := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, by rw [← map_nsmul, h1, map_zero], by rw [← app_act hf, h2, map_zero]⟩
variable (K : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0)
include K hl
theorem tw_fac {τ : L.FrobeniusTwist₂ n X X'} {τA : L.FrobeniusTwist₂ n A A'} {τ₁ : L.FrobeniusTwist₂ n Y Y'} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
    {π : Hom X.X A.X} {π' : Hom X'.X A'.X} {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X} {β : O} (m : τ.Map τ₁ f f')
    (mπ : τ.Map τA π π') (mb : τA.Map τ₁ b b') (e : Hom.comp f (End.h (X.i β)) = Hom.comp b π) :
    Hom.comp f' (End.h (X'.i β)) = Hom.comp b' π' := by
  refine cancel (tq L K hl τ).2 ?_
  rw [Hom.comp_assoc, ← (tq L K hl τ).1 β, ← Hom.comp_assoc, ← (twist_frobenius_verschiebung_comm L K hl m).1, Hom.comp_assoc, e, ← Hom.comp_assoc,
    (twist_frobenius_verschiebung_comm L K hl mb).1, Hom.comp_assoc, (twist_frobenius_verschiebung_comm L K hl mπ).1, Hom.comp_assoc]
theorem tw_kill {τ : L.FrobeniusTwist₂ n X X'} {τA : L.FrobeniusTwist₂ n A A'} {f₁ : Hom X.X Y₁.X} {f₂' : Hom X'.X Y₂'.X} {π : Hom X.X A.X}
    {π' : Hom X'.X A'.X} {b₁ : Hom A.X Y₁.X} {b₂' : Hom A'.X Y₂'.X} {β₁ β₂ : O} (mπ : τ.Map τA π π') (qπ' : IsLinearWithQuasiInverse π')
    (q₁ : IsLinearWithQuasiInverse f₁) (u₂ : L.IsUnitAtPlace₂ u β₂) (e₁ : Hom.comp f₁ (End.h (X.i β₁)) = Hom.comp b₁ π)
    (E₂ : Hom.comp f₂' (End.h (X'.i β₂)) = Hom.comp b₂' π') (D : L.DividesAtPlace₂ u f₂' (Hom.comp f₁ τ.V)) :
    L.DividesAtPlace₂ u b₂' (Hom.comp b₁ τA.V) := by
  refine (dividesAt_comp_right_iff₂ L qπ').1 ?_
  have h : Hom.comp (Hom.comp b₁ τA.V) π' = Hom.comp (Hom.comp f₁ τ.V) (End.h (X'.i β₁)) := by
    rw [Hom.comp_assoc, ← (twist_frobenius_verschiebung_comm L K hl mπ).2, ← Hom.comp_assoc, ← e₁, Hom.comp_assoc, Hom.comp_assoc,
      (tv L K hl τ).1 β₁]
  rw [h, ← E₂]
  have l : IsOrderLinearHom X'.i Y₁.i (Hom.comp f₁ τ.V) := (q_comp (tv L K hl τ) q₁).1
  exact dividesAt_trans₃ L (dvL L u₂) (dividesAt_trans₃ L D (dvR L l β₁))
theorem tw_pts {τA : L.FrobeniusTwist₂ n A A'} {τ₁ : L.FrobeniusTwist₂ n Y Y'} {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X} (mb : τA.Map τ₁ b b')
    (z : ∀ x, L.KernelAtPlace₂ u b κ x → x = 0) {x : A'.X.P κ} (hx : L.KernelAtPlace₂ u b' κ x) : x = 0 := by
  obtain ⟨y, rfl⟩ := pt_surj (tq L K hl τA).2 x
  have e : Hom.app τ₁.F _ (Hom.app b _ y) = 0 := by
    have := congrArg (fun f => Hom.app f _ y) (twist_frobenius_verschiebung_comm L K hl mb).1
    simp only [Hom.comp_app] at this
    exact this.trans hx.1
  have py := primary_of_primary_app_of_ker L (tq L K hl τA).1 (fun y h => by
    rw [fr_inj L τA h]; exact (MiddleDegreeVanishing.IsogenyDegreeAtPlace.kernelAt_zero₂ L u b κ).2) hx.2
  rw [z y ⟨fr_inj L τ₁ e, py⟩, map_zero]
theorem core (rk : RkCalc) (nc : NilCalc) {r t : ℕ} {c : Cl.Pic X.X.A} {c₁ : Cl.Pic Y₁.X.A} {c₂ : Cl.Pic Y₂.X.A}
    {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X} (ht : ¬ L.l ∣ t) (hR : L.HasHeightFourDimensionTwo X) (pX : IsPol X c t) (p₁ : IsPol Y₁ c₁ t)
    (p₂ : IsPol Y₂ c₂ t) (a₁ : L.AtW u r c c₁ f₁) (a₂ : L.AtW u r c c₂ f₂) (hN : ¬ L.Nil u X)
    (H : ∀ x : X.X.P κ, L.IsPrimaryPoint₂ X u x ∨ L.IsPrimaryPoint₂ X (L.c u) x → (Hom.app f₁ _ x = 0 ↔ Hom.app f₂ _ x = 0)) :
    L.DividesAtPlace₂ u f₁ f₂ ∨ L.DividesAtPlace₂ u f₂ f₁ := by
  have q₁ : IsLinearWithQuasiInverse f₁ := ((K.atPlace₃ O W L g κ u X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearWithQuasiInverse f₂ := ((K.atPlace₃ O W L g κ u X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  obtain ⟨d₁, h₁⟩ := exists_degreeAt_field L K (L.c u) f₁ q₁
  obtain ⟨d₂, h₂⟩ := exists_degreeAt_field L K (L.c u) f₂ q₂
  obtain ⟨M, hM⟩ : ∃ M, M = d₁ + d₂ + 2 := ⟨_, rfl⟩
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw O W L g κ hl).1 M X
  obtain ⟨Y₁', ⟨τ₁⟩⟩ := (K.tw O W L g κ hl).1 M Y₁
  obtain ⟨Y₂', ⟨τ₂⟩⟩ := (K.tw O W L g κ hl).1 M Y₂
  obtain ⟨f₁', m₁⟩ := existenceProperty L K hl τ τ₁ f₁
  obtain ⟨f₂', m₂⟩ := existenceProperty L K hl τ τ₂ f₂
  have D₁ := twist_dividesAt_comp_verschiebung L K hl τ τ₂ ht pX p₁ a₁ a₂ m₂ h₁ (by omega) fun x hx h => (H x (Or.inr hx)).1 h
  have D₂ := twist_dividesAt_comp_verschiebung L K hl τ τ₁ ht pX p₂ a₂ a₁ m₁ h₂ (by omega) fun x hx h => (H x (Or.inr hx)).2 h
  obtain ⟨A, π, qπ, hk⟩ := quot_int L K u q₁ q₂.1
  obtain ⟨β₁, b₁, u₁, e₁⟩ : L.DividesAtPlace₂ u π f₁ := (dividesAtPlace_iff_kernel_le L K qπ q₁.1).2 fun T _ _ y hy => ((hk T y).1 hy.1).1
  obtain ⟨β₂, b₂, u₂, e₂⟩ : L.DividesAtPlace₂ u π f₂ := (dividesAtPlace_iff_kernel_le L K qπ q₂.1).2 fun T _ _ y hy => ⟨((hk T y).1 hy.1).2, hy.2⟩
  obtain ⟨A', ⟨τA⟩⟩ := (K.tw O W L g κ hl).1 M A
  obtain ⟨π', mπ⟩ := existenceProperty L K hl τ τA π
  obtain ⟨b₁', n₁⟩ := existenceProperty L K hl τA τ₁ b₁
  obtain ⟨b₂', n₂⟩ := existenceProperty L K hl τA τ₂ b₂
  have E₁ := tw_fac L K hl m₁ mπ n₁ e₁
  have E₂ := tw_fac L K hl m₂ mπ n₂ e₂
  have qπ' : IsLinearWithQuasiInverse π' := q_cancel (tq L K hl τ) ((twist_frobenius_verschiebung_comm L K hl mπ).1 ▸ q_comp qπ (tq L K hl τA))
  have qf₁ : IsLinearWithQuasiInverse f₁' := q_cancel (tq L K hl τ) ((twist_frobenius_verschiebung_comm L K hl m₁).1 ▸ q_comp q₁ (tq L K hl τ₁))
  have qf₂ : IsLinearWithQuasiInverse f₂' := q_cancel (tq L K hl τ) ((twist_frobenius_verschiebung_comm L K hl m₂).1 ▸ q_comp q₂ (tq L K hl τ₂))
  have qb₁ : IsLinearWithQuasiInverse b₁' := q_cancel qπ' (E₁ ▸ q_comp (q_act X' (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u u₁)) qf₁)
  have qb₂ : IsLinearWithQuasiInverse b₂' := q_cancel qπ' (E₂ ▸ q_comp (q_act X' (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u u₂)) qf₂)
  have lV := (tv L K hl τA).1
  have K₁ := tw_kill L K hl mπ qπ' q₁ u₂ e₁ E₂ D₁
  have K₂ := tw_kill L K hl mπ qπ' q₂ u₁ e₂ E₁ D₂
  have lb₁ : IsOrderLinearHom A'.i Y₁.i (Hom.comp b₁ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₁ ▸ q_comp (q_act X (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u u₁)) q₁))).1
  have lb₂ : IsOrderLinearHom A'.i Y₂.i (Hom.comp b₂ τA.V) := (q_comp (tv L K hl τA) (q_cancel qπ (e₂ ▸ q_comp (q_act X (MiddleDegreeVanishing.PlacesAboveResidueChar.ne_zero_of_unitAt₂ L u u₂)) q₂))).1
  have kV : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), L.IsPrimaryPoint₂ A' u x → Hom.app (Hom.comp b₁ τA.V) _ x = 0 →
      Hom.app (Hom.comp b₂ τA.V) _ x = 0 → Hom.app τA.V _ x = 0 := fun T _ _ x hp h₁ h₂ =>
    int_triv L K q₁ q₂ qπ hk u₁ u₂ e₁ e₂ ⟨h₁, primary_app_of_linear₂ L lV hp⟩ h₂
  have app0 : ∀ {Y Y' : AbelianSchemeWithAction₂ O κ g} (τ' : L.FrobeniusTwist₂ M Y Y') {b : Hom A.X Y.X} {b' : Hom A'.X Y'.X}, τA.Map τ' b b' →
      ∀ (T : Type) [CommRing T] [Algebra κ T] (x : A'.X.P T), Hom.app b' _ x = 0 → Hom.app (Hom.comp b τA.V) _ x = 0 :=
    fun τ' _ _ hm T _ _ x h => by rw [(twist_frobenius_verschiebung_comm L K hl hm).2, Hom.comp_app, h, map_zero]
  have k₁ : (L.KernelAtPlace₂ u b₁').le (L.KernelAtPlace₂ u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 (app0 τ₁ n₁ T x hx.1) ((dividesAtPlace_iff_kernel_le L K qb₁ lb₂).1 K₂ T x hx).1, hx.2⟩
  have k₂ : (L.KernelAtPlace₂ u b₂').le (L.KernelAtPlace₂ u τA.V) := fun T _ _ x hx =>
    ⟨kV T x hx.2 ((dividesAtPlace_iff_kernel_le L K qb₂ lb₁).1 K₁ T x hx).1 (app0 τ₂ n₂ T x hx.1), hx.2⟩
  have hk' : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.X.P T), Hom.app π _ x = 0 ↔ L.KernelAtPlace₂ u f₂ T x ∧ Hom.app f₁ _ x = 0 :=
    fun T _ _ x => (hk T x).trans ⟨fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.1.1⟩⟩
  have z₁ : ∀ x, L.KernelAtPlace₂ u b₁' κ x → x = 0 := fun x hx => tw_pts L K hl n₁
    (fun y hy => no_pts L K qπ hk u₁ e₁ (fun y p h => (H y (Or.inl p)).1 h) hy) hx
  have z₂ : ∀ x, L.KernelAtPlace₂ u b₂' κ x → x = 0 := fun x hx => tw_pts L K hl n₂
    (fun y hy => no_pts L K qπ hk' u₂ e₂ (fun y p h => (H y (Or.inl p)).2 h) hy) hx
  have hRA : L.HasHeightFourDimensionTwo A := ((rk O W L g κ hl X).2 hR).1 A π qπ
  have hNA : ¬ L.Nil u A := fun h => hN (((nc O W L g κ hl u X hR).2.2.2.2.2.1 A π qπ).1.2 h)
  rcases chain_end L K hl nc τA qb₁ qb₂ (by omega) hRA hNA k₁ k₂ z₁ z₂ with h | h
  · left
    have d := dividesAt_comp_right₂ L qπ'.1 ((dividesAtPlace_iff_kernel_le L K qb₁ qb₂.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₁ m₂ q₁ q₂.1 (dividesAt_trans₃ L (dvR L qf₁.1 β₁) (dividesAt_trans₃ L d (dvL L u₂)))
  · right
    have d := dividesAt_comp_right₂ L qπ'.1 ((dividesAtPlace_iff_kernel_le L K qb₂ qb₁.1).2 h)
    rw [← E₁, ← E₂] at d
    exact tw_desc L K hl m₂ m₁ q₂ q₁.1 (dividesAt_trans₃ L (dvR L qf₂.1 β₂) (dividesAt_trans₃ L d (dvL L u₁)))
end DerivedPatching.IsogenyQuotientAtPlace
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.OrderActionQuasiInverse MiddleDegreeVanishing.IsogenyDegreeFrobenius DerivedPatching.IsogenyQuotientAtPlace
theorem isogenyDeterminedByKernelPoints_of_calculus (K : LocalIsogenyCalculus₂) (rk : RkCalc) (nc : NilCalc) : IsogenyDeterminedByKernelPoints := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ d ht hR pX p₁ p₂ a₁ a₂ hB h₁ h₂ H
  have q₁ : IsLinearWithQuasiInverse f₁ := ((K.atPlace₃ O W L g κ w X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).1
  have q₂ : IsLinearWithQuasiInverse f₂ := ((K.atPlace₃ O W L g κ w X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).1
  have fw := (K.fw O W L g κ w r t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).2 a₁ a₂
  have fin : L.DividesAtPlace₂ w f₁ f₂ ∨ L.DividesAtPlace₂ w f₂ f₁ → IsoBy c₁ c₂ f₁ f₂ := by
    rintro (h | h)
    · exact fw (Or.inl ⟨h, ((K.dg O W L g κ w X Y₁ Y₂ f₁ q₁).2.2.2.1 f₂ d d q₂ h₁ h₂ h).2 rfl⟩)
    · exact fw (Or.inl ⟨((K.dg O W L g κ w X Y₂ Y₁ f₂ q₂).2.2.2.1 f₁ d d q₁ h₂ h₁ h).2 rfl, h⟩)
  by_cases hN : L.Nil w X
  · have hN' : ¬ L.Nil (L.c w) X := fun h => hB ⟨hN, h⟩
    obtain ⟨g₁, e₁⟩ := a₁.qi
    obtain ⟨g₂, e₂⟩ := a₂.qi
    have D₁ := ((K.fw O W L g κ w (2 * r) t X Y₁ Y₂ c c₁ c₂ f₁ f₂ ht p₁ p₂).1 g₁ g₂ a₁.lin a₂.lin e₁ e₂ a₁.mult a₂.mult).1
    have D₂ := ((K.fw O W L g κ w (2 * r) t X Y₂ Y₁ c c₂ c₁ f₂ f₁ ht p₂ p₁).1 g₂ g₁ a₂.lin a₁.lin e₂ e₁ a₂.mult a₁.mult).1
    have b₁ := ((K.atPlace₃ O W L g κ w X Y₁ Y₁ c c₁ c₁).2 r f₁ a₁).2.1
    have b₂ := ((K.atPlace₃ O W L g κ w X Y₂ Y₂ c c₂ c₂).2 r f₂ a₂).2.1
    refine fin ((core L K hl rk nc ht hR pX p₁ p₂ b₁ b₂ hN' fun x hx => H x ?_).elim (fun h => Or.inr (D₂.2 h)) fun h => Or.inl (D₁.2 h))
    rw [L.cc] at hx
    exact hx.symm
  · exact fin (core L K hl rk nc ht hR pX p₁ p₂ a₁ a₂ hN H)
theorem finiteIsogenyType_of_calculus (K : LocalIsogenyCalculus₂) (rk : RkCalc) (nc : NilCalc) : FiniteIsogenyType := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w r t X c ht hR pX hB
  obtain ⟨d₀⟩ := (lieEx_holds κ g X.X).1
  have hm : ∀ u, L.HasDegreeAtPlace u (L.mul X (2 * r)) (4 * (2 * r)) := fun u => degreeAt_mul_eq_four_mul L K u X (hR u).1 (2 * r)
  let T := {x : X.X.P κ // L.KernelAtPlace₂ w (L.mul X (2 * r)) κ x ∨ L.KernelAtPlace₂ (L.c w) (L.mul X (2 * r)) κ x}
  have fT : Finite T := by
    have a := (K.fs κ g X.X d₀ _ _ (hm w)).2.1
    have b := (K.fs κ g X.X d₀ _ _ (hm (L.c w))).2.1
    exact Set.Finite.to_subtype ((@Set.toFinite _ {x | L.KernelAtPlace₂ w (L.mul X (2 * r)) κ x} a).union
      (@Set.toFinite _ {x | L.KernelAtPlace₂ (L.c w) (L.mul X (2 * r)) κ x} b))
  have bd : ∀ y : Tgt X t, L.AtW w r c y.c y.f → ∃ d : Fin (8 * r + 1), L.HasDegreeAtPlace w y.f d := fun y hy => by
    have q : IsLinearWithQuasiInverse y.f := ((K.atPlace₃ O W L g κ w X y.Y y.Y c y.c y.c).2 r y.f hy).1
    obtain ⟨f', e⟩ := hy.qi
    obtain ⟨d, hd⟩ := exists_degreeAt_field L K w y.f q
    have D : L.DividesAtPlace₂ w y.f (L.mul X (2 * r)) := ⟨1, f', MiddleDegreeVanishing.PlacesAboveResidueChar.unitAt_one₃ L w, by rw [act_one, Hom.comp_id, e]⟩
    have := ((K.dg O W L g κ w X y.Y X y.f q).2.2.2.1 _ d _ (q_mul L X (2 * r)) hd (hm w) D).1
    exact ⟨⟨d, by omega⟩, hd⟩
  classical
  refine ⟨Fin (8 * r + 1) × Set T, inferInstance, fun y => (if h : ∃ d : Fin (8 * r + 1), L.HasDegreeAtPlace w y.f d then h.choose else 0,
    {x | Hom.app y.f _ x.1 = 0}), fun y y' hy hy' e => ?_⟩
  have sp : ∀ y : Tgt X t, L.AtW w r c y.c y.f →
      L.HasDegreeAtPlace w y.f (if h : ∃ d : Fin (8 * r + 1), L.HasDegreeAtPlace w y.f d then h.choose else 0 : Fin (8 * r + 1)) := fun y hy => by
    rw [dif_pos (bd y hy)]; exact (bd y hy).choose_spec
  have mem : ∀ (y : Tgt X t) (x : X.X.P κ), L.AtW w r c y.c y.f → L.IsPrimaryPoint₂ X w x ∨ L.IsPrimaryPoint₂ X (L.c w) x → Hom.app y.f _ x = 0 →
      L.KernelAtPlace₂ w (L.mul X (2 * r)) κ x ∨ L.KernelAtPlace₂ (L.c w) (L.mul X (2 * r)) κ x := fun y x hy hx h => by
    obtain ⟨f', e⟩ := hy.qi
    have k : Hom.app (L.mul X (2 * r)) _ x = 0 := by rw [← e, Hom.comp_app, h, map_zero]
    exact hx.imp (fun p => ⟨k, p⟩) fun p => ⟨k, p⟩
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only at e₁ e₂
  refine isogenyDeterminedByKernelPoints_of_calculus K rk nc O W L g κ hl w r t X y.Y y'.Y c y.c y'.c y.f y'.f _ ht hR pX y.pol y'.pol hy hy' hB (sp y hy)
    (e₁ ▸ sp y' hy') fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · have : (⟨x, mem y x hy hx h⟩ : T) ∈ {x : T | Hom.app y.f _ x.1 = 0} := h
    rw [e₂] at this
    exact this
  · have : (⟨x, mem y' x hy' hx h⟩ : T) ∈ {x : T | Hom.app y'.f _ x.1 = 0} := h
    rw [← e₂] at this
    exact this
end DerivedPatching
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace ModularityOverCMFields.LieEigenspaceSpecialisation
open MiddleDegreeVanishing MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq Nrm Ros)
open _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem isPol_ob_cl {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : IsPol x.ob x.cl t where
  ros b S s p q := by
    have h := (_root_.UnitaryShimuraModels.Md.rosati_iff_isRosatiFamily x.i x.inv).1 x.ros (star b) S s p q
    rw [star_star] at h
    exact h.symm
  ker T' _ _ p h := (x.ker T' p).1 ((_root_.UnitaryShimuraModels.Cl.inK_iff_pairing_eq_zero x.inv p).2 fun T'' ψ y => by
    rw [_root_.UnitaryShimuraModels.Cl.bil_comm]; exact h T'' ψ y)

theorem mult_iff {t : ℕ} {T : Type} [CommRing T] (x y : PObj D t T) (φ : Hom x.X y.X) (m : ℕ) :
    Mult x.cl y.cl φ m ↔ SameCl x.X (pb (Hom.m φ) y.L) (tp x.L m) := by
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower x.inv m)]
  refine forall_congr' fun S => forall_congr' fun s => forall_congr' fun p => forall_congr' fun q => ?_
  rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ y.inv, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app, _root_.UnitaryShimuraModels.Cl.cl_tensorPower x.inv, _root_.UnitaryShimuraModels.Cl.bil_nsmul]

theorem lineBundleIso_of_multiplier_one {t : ℕ} {T : Type} [CommRing T] [IsNoetherianRing T] (x y : PObj D t T) (θ : Hom x.X y.X)
    (hl : IsOrderLinearHom x.i y.i θ) (hm : Mult x.cl y.cl θ 1) : LocallyIsomorphicOnBase x.X (pb (Hom.m θ) y.L) x.L := by
  have hs : SameCl x.X (pb (Hom.m θ) y.L) x.L := by
    rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) x.inv]
    intro S s p q
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ y.inv, _root_.UnitaryShimuraModels.Cl.bil_picPullback_eq_bil_app]
    exact (hm S s p q).trans (one_smul _ _)
  exact ((_root_.UnitaryShimuraModels.Done.rosCalc T D.g x.X D.O x.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _
    (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ y.inv) x.inv hs (_root_.UnitaryShimuraModels.Hf.nrm_hom θ hl _ y.inv y.nrm) x.nrm

section lin
variable (L : SplitPlaceIdempotents₂ D.O D.I) {κ : Type} [Field κ] (s : 𝓞 k →+* κ) {V : Type} [AddCommGroup V] [Module κ V]
  (E : D.O →+* Module.End κ V)

theorem E_int (n : ℤ) (v : V) : E (n : D.O) v = (n : κ) • v := by
  rw [map_intCast, Module.End.intCast_apply, Int.cast_smul_eq_zsmul]

theorem E_nat (n : ℕ) (v : V) : E (n : D.O) v = (n : κ) • v := by
  rw [map_natCast, Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]

theorem l_zero (h : OvL L s) : (L.l : κ) = 0 := by
  simpa [maximalIdeal_eq_bot] using h.1

theorem s_e (h : OvL L s) (j : D.I) : s (D.τ j (L.e j)) = 1 := by
  have := h.2.2 j j
  simpa [maximalIdeal_eq_bot, sub_eq_zero] using this

theorem eig_e (h : OvL L s) (j : D.I) (v : V) :
    E D.α (E (L.e j) v) = s (D.τ j D.α) • E (L.e j) v := by
  obtain ⟨n, b, hb⟩ := L.split j D.α
  have hl := l_zero L s h
  have h1 : s (D.τ j D.α) = (n : κ) := by
    have := congrArg (fun z => s (D.τ j z)) hb
    simpa [s_e L s h j, hl] using this
  have h2 := congrArg (fun z => E z v) hb
  simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply] at h2
  rw [h1, h2, E_int (κ := κ), E_nat (κ := κ), hl, zero_smul, add_zero]

theorem e_sum (h : OvL L s) (v : V) : ∑ j, E (L.e j) v = v := by
  obtain ⟨b, hb⟩ := L.e_sum
  have h2 := congrArg (fun z => E z v) hb
  simp only [map_sum, map_add, map_mul, map_one, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply, Module.End.one_apply] at h2
  rw [h2, E_nat (κ := κ), l_zero L s h, zero_smul, add_zero]

theorem sep_s (h : IsUnit (s D.dis)) : Function.Injective fun j => s (D.τ j D.α) := by
  intro j j' e
  by_contra hne
  apply h.ne_zero
  rw [Dat.dis, map_mul, map_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ j'⟩) ?_
  rw [map_sub, sub_eq_zero]
  exact e

theorem eig (h : OvL L s) (hd : Function.Injective fun j => s (D.τ j D.α)) (j : D.I) (v : V) :
    E (L.e j) v = v ↔ E D.α v = s (D.τ j D.α) • v := by
  constructor
  · intro hv
    have := eig_e L s E h j v
    rwa [hv] at this
  · intro hv
    have off : ∀ j', j' ≠ j → E (L.e j') v = 0 := fun j' hj => by
      have h1 := eig_e L s E h j' v
      have h2 : E D.α (E (L.e j') v) = E (L.e j') (E D.α v) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
      rw [h2, hv, map_smul] at h1
      have h3 : (s (D.τ j D.α) - s (D.τ j' D.α)) • E (L.e j') v = 0 := by
        rw [sub_smul, h1, sub_self]
      exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => hj (hd e.symm))
    have := e_sum L s E h v
    rwa [Finset.sum_eq_single j (fun j' _ hj => off j' hj) (fun hj => (hj (Finset.mem_univ j)).elim)] at this
end lin

theorem lieAtPlace_eq_ker_eigenspace (K : MiddleDegreeVanishing.LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ D.O D.I) {κ : Type} [Field κ] [IsAlgClosed κ] (s : 𝓞 k →+* κ)
    (h : OvL L s) (hd : Function.Injective fun j => s (D.τ j D.α)) (X : AbelianSchemeWithAction₂ D.O κ D.g) (j : D.I) (d : X.X.Lie)
    (Dα : Module.End κ d.V) (hα : Lie.IsDifferentialOf d d (End.h (X.i D.α)) Dα) :
    L.LieAtPlace j X d = LinearMap.ker (Dα - s (D.τ j D.α) • (1 : Module.End κ d.V)) := by
  let E : D.O →+* Module.End κ d.V := (_root_.UnitaryShimuraModels.Adm.LieDifferentialRingHom d _root_.UnitaryShimuraModels.lieD_holds).comp X.i
  have hE : ∀ b, Lie.IsDifferentialOf d d (End.h (X.i b)) (E b) := fun b => _root_.UnitaryShimuraModels.Adm.isD_Dv d _root_.UnitaryShimuraModels.lieD_holds _
  have hl := l_zero L s h
  obtain ⟨X', ⟨τ⟩⟩ := (K.tw D.O D.I L D.g κ hl).1 1 X
  have hz := ((K.dz D.O D.I L D.g κ hl j X X' τ d).2.2 E hE).2
  have e : Dα = E D.α := _root_.UnitaryShimuraModels.Adm.eq_Dv_of_isD d _root_.UnitaryShimuraModels.lieD_holds _ _ hα
  ext v
  rw [hz, LinearMap.mem_ker, eig L s E h hd, e]
  simp [sub_eq_zero]

end ModularityOverCMFields.LieEigenspaceSpecialisation

theorem MiddleDegreeVanishing.SG.polOf_of_calculus (K : MiddleDegreeVanishing.LocalIsogenyCalculus₂) (hH : MiddleDegreeVanishing.Height) (hR : MiddleDegreeVanishing.RkCalc) : MiddleDegreeVanishing.SG.PolOf := by
  intro k _ _ D t T _ _
  refine ⟨ModularityOverCMFields.LieEigenspaceSpecialisation.isPol_ob_cl, ModularityOverCMFields.LieEigenspaceSpecialisation.mult_iff, fun x y θ hi hl hm => ⟨hi, hl, ModularityOverCMFields.LieEigenspaceSpecialisation.lineBundleIso_of_multiplier_one x y θ hl hm⟩, ?_⟩
  intro L κ _ _ s X hs hu hk
  have hd := ModularityOverCMFields.LieEigenspaceSpecialisation.sep_s s hu
  have hl := ModularityOverCMFields.LieEigenspaceSpecialisation.l_zero L s hs
  have hW := fun j d Dα h => ModularityOverCMFields.LieEigenspaceSpecialisation.lieAtPlace_eq_ker_eigenspace K L s hs hd X j d Dα h
  obtain ⟨d, Dv, hD, hr⟩ := hk
  refine ⟨((hR D.O D.I L D.g κ hl X).1 d fun w => (hH D.O D.I L D.g κ w X D.g_pos D.rk)).1 fun w => ?_, hW⟩
  rw [hW w d _ (hD _)]
  have := hr w (IsLocalRing.closedPoint κ)
  rwa [Module.rankAtStalk_eq_finrank_of_free] at this

end
end
section
namespace MiddleDegreeVanishing.LocDone
theorem localIsogenyCalculus_holds : LocalIsogenyCalculus₂ :=
  have tw := twistCalculus_of_calculus divisibilityAtPlaceCalculus_holds₂ adjointCalculus_holds₂
  ⟨adjointCalculus_holds₂, divisibilityAtPlaceCalculus_holds₂, isogenyDeterminedByKernelAtPlace_of_calculus divisibilityAtPlaceCalculus_holds₂ adjointCalculus_holds₂, isogenyAtCalculus_of_adjointCalculus adjointCalculus_holds₂, degreeAtPlaceCalculus_holds₂, baseChangeCalculus_of_divisibilityCalculus divisibilityAtPlaceCalculus_holds₂, tw, quotient_existence_holds,
    finSub_holds₂, differentialZero_of_placeCalculus divisibilityAtPlaceCalculus_holds₂ degreeAtPlaceCalculus_holds₂ tw finSub_holds₂⟩
theorem height : Height := height_holds₃
theorem rkCalc : RkCalc := rankCalculus_of_localIsogenyCalculus localIsogenyCalculus_holds
theorem nilCalc : NilCalc := DerivedPatching.nilCalc_of_localIsogenyCalculus localIsogenyCalculus_holds
theorem isogenyDeterminedByKernelPoints_holds : IsogenyDeterminedByKernelPoints := DerivedPatching.isogenyDeterminedByKernelPoints_of_calculus localIsogenyCalculus_holds rkCalc nilCalc
theorem finTyp : FiniteIsogenyType := DerivedPatching.finiteIsogenyType_of_calculus localIsogenyCalculus_holds rkCalc nilCalc
theorem superspecialFinite_holds : SuperspecialFinite := superspecialFinite_of_calculus localIsogenyCalculus_holds nilCalc
theorem smallSub : SmallSub := smallSub_of_calculus localIsogenyCalculus_holds nilCalc
theorem nonSuperspecialNeighbour_holds : NonSuperspecialNeighbour := nonSuperspecialNeighbour_of_calculus localIsogenyCalculus_holds nilCalc
theorem frobenius_twist_calculus : FrobeniusAtPlaceCalculus := frobeniusAtPlaceCalculus_of_calculus localIsogenyCalculus_holds
theorem allPhi : AllPhi := allPhi_of_calculus localIsogenyCalculus_holds
theorem frobenius_twist_over_field : FrobeniusAtPlaceRecognition := frobeniusAtPlaceRecognition_of_calculus localIsogenyCalculus_holds nilCalc
theorem lines : Lines := lines_of_calculus localIsogenyCalculus_holds nilCalc
theorem latT : HeckeTypeLattices := latticeTypes_holds
theorem reductionSystemAtPlace_holds : ReductionSystemSubspaces₂ := reductionSystemAtPlace_of_calculus localIsogenyCalculus_holds rkCalc nilCalc latT
theorem rSysEq : RSysEq := reductionSystemEq_of_heckeTypeLattices reductionSystemAtPlace_holds isogenyDeterminedByKernelPoints_holds frobenius_twist_over_field latT
theorem polOf : SG.PolOf := SG.polOf_of_calculus localIsogenyCalculus_holds height rkCalc
end MiddleDegreeVanishing.LocDone
end
