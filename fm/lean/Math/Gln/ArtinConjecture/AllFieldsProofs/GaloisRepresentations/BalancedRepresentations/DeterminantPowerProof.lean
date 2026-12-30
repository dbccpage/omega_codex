import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeCharacterStatements
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.CompactCharacterNorm
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.IntegralModel
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
set_option autoImplicit false
open Filter Matrix
noncomputable section
namespace ArtinAllFieldsLemmas.CharacterPowerDeterminant
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.Top DworkFamily.St

theorem det_mem {p n : ℕ} [Fact p.Prime] {F : LocalLiftingRing.Cf p} {M : Matrix (Fin n) (Fin n) (Ql p)}
    (h : ∀ s t, M s t ∈ F) : M.det ∈ F := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem coefficientIntegers_mono₂ {p : ℕ} [Fact p.Prime] {F F' : LocalLiftingRing.Cf p} (h : F ≤ F') {x : Ql p} (hx : x ∈ LocalLiftingRing.OE F) :
    x ∈ LocalLiftingRing.OE F' := by
  rw [LocalLiftingRing.OE, Subring.mem_inf] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

theorem main (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N) (hr : IsRep K r)
    (hirr : RegularReciprocity.St.Irr K r) (a : ℕ) (ψ : AbsGaloisRat → (Ql p)ˣ) (hψ : IsGaloisCharacter K ψ)
    (hE : ∀ g ∈ Gal K, EigProdK r ψ a g) :
    ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
      (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m) := by
  have hcl : IsClosed (Gal K : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isClosed K
  have : CompactSpace (Gal K) := isCompact_iff_compactSpace.mp hcl.isCompact
  have r1 : r 1 = 1 := by
    have := hr.1 1 (Gal K).one_mem 1 (Gal K).one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have ψ1 : ψ 1 = 1 := by
    have := hψ.1 1 (Gal K).one_mem 1 (Gal K).one_mem
    rw [mul_one] at this
    exact Units.ext (mul_eq_left₀ (Units.ne_zero _) |>.1 (by rw [← Units.val_mul, ← this]))
  have rinv : ∀ g ∈ Gal K, (r g⁻¹).val * (r g).val = 1 := by
    intro g hg
    rw [← Units.val_mul, ← hr.1 _ ((Gal K).inv_mem hg) _ hg, inv_mul_cancel, r1, Units.val_one]
  have dinv : ∀ g ∈ Gal K, (r g⁻¹).val.det * (r g).val.det = 1 := by
    intro g hg
    rw [← Matrix.det_mul, rinv g hg, Matrix.det_one]
  let ρH : Gal K →* Matrix (Fin N) (Fin N) (Ql p) :=
    { toFun := fun g => (r g).val
      map_one' := by
        show (r ((1 : Gal K) : AbsGaloisRat)).val = 1
        rw [Subgroup.coe_one, r1, Units.val_one]
      map_mul' := fun x y => by
        show (r ((x * y : Gal K) : AbsGaloisRat)).val = (r x).val * (r y).val
        rw [Subgroup.coe_mul, hr.1 x x.2 y y.2, Units.val_mul] }
  let χ : Gal K →* Ql p :=
    { toFun := fun g => (ψ g : Ql p) ^ N * (r ((g⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a
      map_one' := by
        show (ψ ((1 : Gal K) : AbsGaloisRat) : Ql p) ^ N * (r (((1 : Gal K)⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a = 1
        rw [inv_one, Subgroup.coe_one, ψ1, r1, Units.val_one, Units.val_one, Matrix.det_one, one_pow,
          one_pow, one_mul]
      map_mul' := fun x y => by
        show (ψ ((x * y : Gal K) : AbsGaloisRat) : Ql p) ^ N * (r (((x * y)⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a =
          ((ψ x : Ql p) ^ N * (r ((x⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a) *
          ((ψ y : Ql p) ^ N * (r ((y⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a)
        rw [_root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_mul, hψ.1 x x.2 y y.2,
          hr.1 _ (y⁻¹).2 _ (x⁻¹).2, Units.val_mul, Units.val_mul, Matrix.det_mul]
        ring }
  have hψc : Continuous fun g : Gal K => (ψ g : Ql p) := hψ.2.restrict
  have hrc : Continuous fun g : Gal K => (r g).val := hr.2.restrict
  have hρc : Continuous ρH := hrc
  have hχc : Continuous χ := by
    show Continuous fun g : Gal K => (ψ g : Ql p) ^ N * (r ((g⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a
    exact (hψc.pow N).mul (((hrc.comp continuous_inv).matrix_det).pow a)
  obtain ⟨Er, hEr, hmr⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := K) (ρ := r) ⟨hr.1, hr.2⟩
  let ψr : AutomorphyLiftingStatement.Rep 1 (Ql p) := fun g =>
    Units.map (Matrix.scalar (Fin 1) : Ql p →+* Matrix (Fin 1) (Fin 1) (Ql p)).toMonoidHom (ψ g)
  have hψr : ∀ g, (ψr g).val 0 0 = ψ g := fun g => by simp [ψr, Matrix.scalar_apply]
  have hscc : Continuous fun c : Ql p => (Matrix.scalar (Fin 1) : Ql p →+* Matrix (Fin 1) (Fin 1) (Ql p)) c := by
    simp only [Matrix.scalar_apply]
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal
  obtain ⟨Eψ, hEψ, hmψ⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := K) (ρ := ψr) ⟨fun x hx y hy => by
      show Units.map _ (ψ (x * y)) = Units.map _ (ψ x) * Units.map _ (ψ y)
      rw [hψ.1 x hx y hy, map_mul], hscc.comp_continuousOn hψ.2⟩
  obtain ⟨E', G, G', hE', hle, h1, h2, hint⟩ := integ ρH hρc Er hEr (fun g s t => hmr g g.2 s t)
  have := hE'
  have := hEψ
  let Ef : LocalLiftingRing.Cf p := E' ⊔ Eψ
  let ρ' : Gal K →* Matrix (Fin N) (Fin N) (Ql p) :=
    { toFun := fun g => G' * ρH g * G
      map_one' := by
        show G' * ρH 1 * G = 1
        rw [map_one, Matrix.mul_one, h2]
      map_mul' := fun x y => by
        show G' * ρH (x * y) * G = G' * ρH x * G * (G' * ρH y * G)
        rw [map_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc G G', h1, Matrix.one_mul] }
  have hρ'c : Continuous ρ' := by
    show Continuous fun g => G' * ρH g * G
    exact (continuous_const.mul hρc).mul continuous_const
  have hsp0 : Submodule.span (Ql p) (Set.range ρH) = ⊤ := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · exact eq_top_iff.2 fun x _ => by
        have : x = 0 := by
          ext i j
          exact absurd i.2 (by omega)
        rw [this]
        exact zero_mem _
    · have hb := AutomorphyLiftingStatement.burnside (r := r) (H := CharactersWithLocalConditions.Gal K) hN hr.1 (fun V hV => hirr V hV)
      have : Set.range ρH = (fun g => (r g).val) '' (CharactersWithLocalConditions.Gal K : Set CharactersWithLocalConditions.G) :=
        Set.ext fun x => ⟨fun ⟨g, hg⟩ => ⟨g, g.2, hg⟩, fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, e⟩⟩
      rw [this]
      exact hb
  have hsp : Submodule.span (Ql p) (Set.range ρ') = ⊤ := by
    let L : Matrix (Fin N) (Fin N) (Ql p) →ₗ[Ql p] Matrix (Fin N) (Fin N) (Ql p) :=
      { toFun := fun M => G' * M * G
        map_add' := fun M M' => by
          show G' * (M + M') * G = G' * M * G + G' * M' * G
          rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by
          show G' * (c • M) * G = c • (G' * M * G)
          rw [Matrix.mul_smul, Matrix.smul_mul] }
    have hL : Set.range ρ' = L '' Set.range ρH := by
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨ρH g, ⟨g, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, rfl⟩
    rw [hL, Submodule.span_image, hsp0, Submodule.map_top, LinearMap.range_eq_top]
    intro M
    refine ⟨G * M * G', ?_⟩
    show G' * (G * M * G') * G = M
    simp only [← Matrix.mul_assoc]
    rw [h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  have hsc : ∀ g : Gal K, (∃ z : Ql p, ρ' g = z • 1) → χ g = 1 := by
    rintro g ⟨z, hz⟩
    have hrz : (r g).val = z • 1 := by
      have e2 : G * ρ' g * G' = G * (z • 1) * G' := by rw [hz]
      have e1 : G * ρ' g * G' = (r g).val := by
        show G * (G' * (r g).val * G) * G' = (r g).val
        simp only [← Matrix.mul_assoc]
        rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [e1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1] at e2
      exact e2
    obtain ⟨B, hB, hBc, hBp⟩ := hE g g.2
    have hcp : (z • (1 : Matrix (Fin N) (Fin N) (Ql p))).charpoly = (Polynomial.X - Polynomial.C z) ^ N := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hBz : ∀ b ∈ B, b = z := fun b hb => by
      have hm := Multiset.mem_of_le hB hb
      rw [hrz, hcp, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton] at hm
      exact Multiset.eq_of_mem_replicate hm
    have hψz : (ψ g : Ql p) = z ^ a := by
      rw [← hBp, Multiset.eq_replicate_of_mem hBz, Multiset.prod_replicate, hBc]
    have hdz : (r ((g⁻¹ : Gal K) : AbsGaloisRat)).val.det * z ^ N = 1 := by
      have := dinv g g.2
      rw [hrz, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
      rw [Subgroup.coe_inv]
      exact this
    show (ψ g : Ql p) ^ N * (r ((g⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a = 1
    rw [hψz, ← pow_mul, mul_comm a N, pow_mul, ← mul_pow, mul_comm (z ^ N), hdz, one_pow]
  have hχE : ∀ g, χ g ∈ LocalLiftingRing.OE Ef := by
    intro g
    rw [LocalLiftingRing.OE, Subring.mem_inf]
    refine ⟨?_, (mem_padicIntegers_iff_norm_le_one₅ _).2 (norm_le_one χ hχc g)⟩
    show (ψ g : Ql p) ^ N * (r ((g⁻¹ : Gal K) : AbsGaloisRat)).val.det ^ a ∈ Ef
    refine mul_mem (pow_mem ?_ N) (pow_mem ?_ a)
    · have hm := hmψ g g.2 0 0
      rw [hψr] at hm
      exact (le_sup_right : Eψ ≤ Ef) hm
    · exact (le_sup_left : E' ≤ Ef) (hle (det_mem fun s t => hmr _ (g⁻¹).2 s t))
  obtain ⟨k, hk, hχk⟩ := exists_pow_eq_one_of_trivial_on_scalars Ef ρ' χ inferInstance hρ'c
    (fun g s t => coefficientIntegers_mono₂ (le_sup_left : E' ≤ Ef) (hint g s t)) hsp hχc hχE hsc
  refine ⟨k, hk, fun g hg => ?_⟩
  have e0 : ((ψ g : Ql p) ^ N * (r g⁻¹).val.det ^ a) ^ k = 1 := hχk ⟨g, hg⟩
  have e1 : (ψ g : Ql p) ^ (N * k) * ((r g⁻¹).val.det * (r g).val.det) ^ (a * k) =
      ((ψ g : Ql p) ^ N * (r g⁻¹).val.det ^ a) ^ k * (r g).val.det ^ (a * k) := by ring
  rw [dinv g hg, one_pow, mul_one, e0, one_mul] at e1
  exact e1

end ArtinAllFieldsLemmas.CharacterPowerDeterminant
