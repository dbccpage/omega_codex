import Gln.ForMathlib.Probability.Shear
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.HomotheticSplittings
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Orbit.Scalars
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Function Discrete RealFiltration CatZeroCone EuclideanCone LocalComparison WittJet ValuedModule
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily WittVector DigitProfile Matrix DigitHeight

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
  {S : SpectralMeasure W p} {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
  {E : SampleSpace → B ⊕ B → ZMod (p ^ n)}

variable (S) in
theorem smul_filtration_onAllDigits {γ : Profile} (q : ℝ≥0) (D : SampleSpace → ZMod (p ^ n)) :
    q • S.filtration n (onAllDigits γ) D = S.filtration n (onAllDigits (q • γ)) D := by
  rw [← CenteredFamily.nnreal_smul_apply, ← filtration_smul]
  rfl

section Grading

variable (γ : Profile) (q : ℕ) (hE : Uniform E) {β : B} {c : B → ZMod (p ^ n)}

variable (S β c) in
def blockSplitting : Splitting (W.M.Sub Unit) :=
  S.splitting γ (Pi.single (.inr β) q) (hE.comp_linearEquiv (shear c))

local notation "L" => S.blockSplitting γ q hE

theorem blockSplitting_up : (L β c).up = S.filtration n (onAllDigits (q • γ)) (E · (.inr β)) := by
  refine .trans (congrArg (S.piFiltration n · _) ?_)
    (S.piFiltration_single (.inr β) _ (hE.comp_linearEquiv (shear c)))
  exact funext (Pi.apply_single (fun _ (k : ℕ) => onAllDigits (k • γ)) (fun _ => by ext; simp) _ _)

end Grading

section Lines

variable {γ : Profile} {φ : WittVector p K →+* (S.characters n γ).End}
  {Z : (S.characters n γ).Sub (B ⊕ B)} {β : B} {d : ℕ} {χ : WittVector p K}

variable (φ Z χ) in
def slopeLine : (S.characters n γ).Sub (B ⊕ B) := Z.image φ (fromBlocks 1 0 (diagonal fun _ => χ) 1)

local notation "ℓ" => slopeLine φ Z

theorem family_slopeLine_eq_family_shear (hE : Uniform E) (z : ℕ) :
    (ℓ χ).family E = (ℓ (χ - z)).family (shear z ∘ E) := by
  let M : Matrix (B ⊕ B) (B ⊕ B) ℤ := fromBlocks 1 0 (diagonal fun _ => z) 1
  have moved : ℓ χ = (ℓ (χ - z)).map (M.map Int.cast) := by
    rw [Sub.map_eq_image (φ := φ), slopeLine, slopeLine, Sub.image_image]
    simp [M, fromBlocks_map, fromBlocks_multiply]
  have same : ⇑(M.map Int.cast).vecMulLinear.toAddMonoidHom = shear (z : B → ZMod (p ^ n)) := by
    simp [M, fromBlocks_map, vecMul_fromBlocks, funext_iff, mul_comm]
  have balanced := same ▸ IsBalanced.of_bijective (shear (z : B → ZMod (p ^ n))).bijective
  rw [moved]
  simp only [family_map_eq_comap balanced, comap_apply _ _ _ hE, same]

variable (hZ : Z.family = S.piFiltration n (Pi.single (.inl β) (onLowDigits d γ)))
include hZ

theorem family_slopeLine_natCast (hE : Uniform E) (z : ℕ) : (ℓ z).family E =
    S.filtration n (onLowDigits d γ) fun ω => E ω (.inl β) + z * E ω (.inr β) := by
  rw [family_slopeLine_eq_family_shear hE z, sub_self]
  simpa [slopeLine, Sub.image_one, hZ] using
    S.piFiltration_single (.inl β) _ (hE.comp_linearEquiv (shear z))

variable (h : IsTeichmullerAction φ)
include h

theorem IsTeichmullerAction.image_eq_of_dvd {G G' : Matrix (B ⊕ B) (B ⊕ B) (WittVector p K)}
    (dvd : ∀ j, (p : WittVector p K) ^ d ∣ G j (.inl β) - G' j (.inl β)) :
    Z.image φ G = Z.image φ G' := by
  have killed : Z.image φ (G - G') ≤ ⊥ := by
    refine h.image_le hZ (family_bot.trans S.piFiltration_zero.symm) fun j i _ => ?_
    obtain rfl | ne := eq_or_ne i (.inl β)
    · exact ⟨d, dvd j, by simp⟩
    · exact ⟨0, by simp, by simp [ne]⟩
  have same (u) (mem : u ∈ Z) (j) : ∑ i, φ (G j i) • u i = ∑ i, φ (G' j i) • u i := by
    have zero := Sub.mem_bot.1 (Sub.le_def.1 killed _ (Sub.mem_image.2 ⟨u, mem, rfl⟩))
    simpa [sub_smul, sub_eq_zero] using congrFun zero j
  exact Sub.ext fun _ => by simp +contextual only [Sub.mem_image, ← exists_prop, same]

theorem IsTeichmullerAction.slopeLine_eq_of_dvd {χ'} (dvd : (p : WittVector p K) ^ d ∣ χ - χ') :
    ℓ χ = ℓ χ' := by
  refine h.image_eq_of_dvd hZ ?_
  rintro (α | α) <;> by_cases α = β <;> simp [*]

theorem IsTeichmullerAction.orbitMap_family_slopeLine (hE : Uniform E) {a : ℕ} (le : n ≤ a) (β' : B)
    (z : ℕ) (s : Kˣ) : (S.blockSplitting γ (p ^ a) hE β' z).orbitMap s ((ℓ χ).family E) =
      (ℓ (z + (if β = β' then teichmuller p (s : K) ^ p ^ (a - n) else 1) * (χ - z))).family E := by
  obtain ⟨k, rfl⟩ := exists_add_of_le le
  have scaled (χ) : orbitMap (Pi.single (.inr β') (p ^ (n + k))) s (ℓ χ) =
      ℓ ((if β = β' then teichmuller p (s : K) ^ p ^ k else 1) * χ) := by
    rw [pow_add, ← smul_eq_mul, Pi.single_smul, h.orbitMap_eq, slopeLine, Sub.image_image]
    refine h.image_eq_of_dvd hZ ?_
    rintro (α | α) <;> by_cases α = β <;> simp [Pi.single_apply, *]
  simp only [family_slopeLine_eq_family_shear hE z, blockSplitting, ← family_orbitMap_apply, scaled,
    add_sub_cancel_left, add_tsub_cancel_left]

end Lines

variable (S) in
theorem exists_distributionModel {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {P : Margins} {E : SampleSpace → WittIndex dep ⊕ WittIndex dep → ZMod (p ^ P.n)}
    (hE : Uniform E) {γ : Profile} (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = S.scale * μ)
    (isAdmissible : P.IsAdmissible p) (card_le : Fintype.card (WittIndex dep) ≤ P.b)
    (depth_le : ∀ β, blockDepth dep β ≤ P.n) :
    let δ := (p ^ P.a : ℝ≥0) • γ
    ∃ X : DistributionModel p dep W.M P,
      (∀ β z, X.x β (ofPadicInt p K z) = S.filtration P.n (onLowDigits (blockDepth dep β) δ)
        fun ω => E ω (.inl β) + PadicInt.toZModPow _ z * E ω (.inr β)) ∧
      ∀ β, X.y β = S.filtration _ (onAllDigits δ) (E · (.inr β)) := by
  intro δ
  have : NeZero P.n := ⟨isAdmissible.n_pos.ne'⟩
  obtain ⟨φ, h⟩ :=
    exists_isTeichmullerAction (n := P.n) (hasOrbit_line (S.saturates_filtration_self full))
  let d := blockDepth dep
  have below (β) :
      S.piFiltration P.n (Pi.single (.inl β : _ ⊕ WittIndex dep) (onLowDigits (d β) γ)) ≤
        .pi fun _ => S.filtration P.n (onAllDigits γ) :=
    S.piFiltration_mono fun α i _ μ => by by_cases α = .inl β <;> by_cases i < d β <;> simp [*]
  choose Z hZ using fun β => exists_family_eq (below β)
  let ℓ (β χ) := (slopeLine φ (Z β) χ).family E
  let L (β) (z : ℕ) := S.blockSplitting γ (p ^ P.a) hE β z
  have moved (β) (z : ℕ) (s β' χ) : (L β z).orbitMap s (ℓ β' χ) =
      ℓ β' (z + (if β' = β then teichmuller p (s : K) ^ p ^ (P.a - P.n) else 1) * (χ - z)) :=
    h.orbitMap_family_slopeLine (hZ β') hE isAdmissible.n_le ..
  let F (β : WittIndex dep) := map (p := p) (iterateFrobenius K p (dep β.1 - 1 + (P.a - P.n)))
  let x (β χ) := (p ^ P.a : ℝ≥0) • ℓ β (F β χ)
  let y (β) := S.filtration _ (onAllDigits δ) (E · (.inr β))
  have x_eq (β) (z : ℕ) : x β z =
      S.filtration P.n (onLowDigits (d β) δ) fun ω => E ω (.inl β) + z * E ω (.inr β) := by
    have weights : onLowDigits (d β) δ = (p ^ P.a : ℝ≥0) • onLowDigits (d β) γ := by
      ext
      simp [δ, apply_ite]
    simp only [x, ℓ, map_natCast, family_slopeLine_natCast (hZ β) hE, weights, filtration_smul,
      nnreal_smul_apply]
  have up_eq (β z) : (L β z).up = y β := by
    simp [L, y, δ, blockSplitting_up, ← Nat.cast_smul_eq_nsmul ℝ≥0]
  have splits_x (β) (z : ℕ) (β') (χ : WittVector p K) (fixed : β' = β → χ = z) :
      (L β z).Splits (x β' χ) := by
    refine (Splitting.splits_of_forall_orbitMap_eq fun s => ?_).smul _
    by_cases eq : β' = β <;> simp [moved, eq, fixed]
  have splits_y (β) (z : ℕ) (β') : (L β z).Splits (y β') := up_eq β' z ▸ splits_piFiltration ..
  have coneAdd_eq (β) (z : ℕ) : x β z ∔ y β = x β 0 ∔ y β := by
    rw [← Nat.cast_zero]
    simp only [x_eq, y, S.filtration_add_mul_coneAdd δ (hE.blocks.apply β)]
  have periodic (β) {χ χ'} (dvd : (p : WittVector p K) ^ d β ∣ χ - χ') : x β χ = x β χ' := by
    have dvd' : (p : WittVector p K) ^ d β ∣ F β χ - F β χ' := by simpa using map_dvd (F β) dvd
    simp only [x, ℓ, h.slopeLine_eq_of_dvd (hZ β) dvd']
  have orbitMap_eq (β) (z : ℕ) (t : Kˣ) (χ) :
      (L β z).orbitMap (t ^ p ^ (dep β.1 - 1)) ((p ^ P.a : ℝ≥0)⁻¹ • x β χ) =
        (p ^ P.a : ℝ≥0)⁻¹ • x β (z + teichmuller p (t : K) * (χ - z)) := by
    have unscaledFamily (χ) : (p ^ P.a : ℝ≥0)⁻¹ • x β χ = ℓ β (F β χ) := by simp [x, NeZero.ne p]
    have ratio : (teichmuller p (t : K) ^ p ^ (dep β.1 - 1)) ^ p ^ (P.a - P.n) =
        F β (teichmuller p (t : K)) := by
      simp [F, iterateFrobenius_def, pow_add, pow_mul]
    rw [unscaledFamily, unscaledFamily]
    calc (L β z).orbitMap (t ^ p ^ (dep β.1 - 1)) (ℓ β (F β χ))
      _ = ℓ β (z + F β (teichmuller p (t : K)) * (F β χ - z)) := by simp [moved, ratio]
      _ = ℓ β (F β (z + teichmuller p (t : K) * (χ - z))) := by
          rw [map_add (F β), map_mul (F β), map_sub (F β), map_natCast (F β)]
  let X : DistributionModel p dep W.M P :=
    { isAdmissible, card_le, depth_le, x, y, splitting := L, up_eq, splits_y, splits_x, coneAdd_eq,
      periodic, orbitMap_eq }
  exact ⟨X, fun β z => (X.x_ofPadicInt z).trans (x_eq β _), fun _ => rfl⟩

end ModP.SpectralMeasure
