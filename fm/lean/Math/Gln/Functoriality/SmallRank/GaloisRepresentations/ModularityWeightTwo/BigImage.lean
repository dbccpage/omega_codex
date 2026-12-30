import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise nonZeroDivisors
open EllipticTateModule EllipticTateModule.ResidualFullImage
noncomputable section
namespace TotallyRealModularity.ResidualImagePowerSums
variable {l : ℕ} [Fact l.Prime]

theorem ex_lam {M : Fld} (hM : FiniteDimensional ℚ M) (hs : SplC l M) : Nonempty (M →+* ℚ_[l]) := by
  have : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := hM }
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  let x := WeilDeligneTheory.ptP M inferInstance P hP
  obtain ⟨τ, -⟩ := InertiaCyclotomicReciprocity.ex_at hs ((WeilDeligneTheory.R.mem_over (l := l) x.ov).1 hl)
  exact ⟨τ⟩

variable {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
theorem full_of (mb : LatticeSystemMember k M a B lam ρ) {Z : GL (Fin 2) (ZMod l)}
    (h : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, Z * md ρ g * Z⁻¹ = s) : Full k ρ := by
  intro s hs
  obtain ⟨g, hg, e1⟩ := h (Z * s * Z⁻¹) (by rw [det_conj_zmod, hs])
  have e2 : md ρ g = s := mul_right_cancel (mul_left_cancel (a := Z) (by
    rw [← mul_assoc, ← mul_assoc]; exact e1) : md ρ g * Z⁻¹ = s * Z⁻¹)
  refine ⟨g, ⟨hg, mem_Gal_cyc.2 fun z hz => ?_⟩, e2⟩
  have d : (modCyclotomicCharacter l g : ZMod l) = 1 := by
    have := det_md₂ ρ g
    rw [e2, hs, mb.det g hg] at this
    exact this.symm
  rw [modCyclotomicCharacter_spec₂ g hz, d, ZMod.val_one, pow_one]

theorem ex_P (hk : FiniteDimensional ℚ k) (mb : LatticeSystemMember k M a B lam ρ) (hs : SplC l k) {m : ℕ} (hm : 0 < m) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ps (a P) (normOfPlaceUnder k P) m ^ 2 ≠ 4 * (normOfPlaceUnder k P : M) ^ m := by
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  have c : Continuous fun g : Gal k => (ρ (g⁻¹ : Gal k)).val := mb.cont.domRestrict.comp continuous_inv
  have hZ : IsClosed {g : Gal k | ps (ρ (g⁻¹ : Gal k)).val.trace (ρ (g⁻¹ : Gal k)).val.det m ^ 2 =
      4 * (ρ (g⁻¹ : Gal k)).val.det ^ m} :=
    isClosed_eq ((ps_cont c.matrix_trace c.matrix_det m).pow 2) (continuous_const.mul (c.matrix_det.pow m))
  have all := ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (insert l (B.filter Nat.Prime))
    (by simp +contextual [(Fact.out : l.Prime)]) hZ fun P hP off φ hφ => by
      have ho : Off B P := fun p h h' => off p (by simp [h, h'])
      have lP := off l (by simp)
      have e := congrArg lam (hn P hP ho)
      simp only [Set.mem_ofPred_eq, inv_inv]
      rw [mb.det φ hφ.1, ez_eq_qP_of_isFrob hk hP lP hφ]
      refine (show Function.Injective (PadicInt.Coe.ringHom (p := l)) from Subtype.val_injective) ?_
      rw [map_pow, ps_map, map_mul, map_pow, map_natCast, ← (mb.frob P hP ho lP).2 φ hφ, map_ofNat] at e
      rw [map_pow, ps_map, map_mul, map_pow, map_natCast, map_ofNat]
      exact e
  obtain ⟨P, hP, hl⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  have hu : IsUnit ((l + 1 : ℕ) : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hg, e⟩ := EllipticTateModule.ine.2.1 l P hP hl hu.unit
  have gk : g ∈ Gal k := (Ine_le_Dec P).trans (hs P hP hl) hg
  have := all (⟨g, gk⟩ : Gal k)⁻¹
  simp only [Set.mem_ofPred_eq, inv_inv] at this
  rw [trace_eq_det_add_one_of_mem_inertia mb hP hl ⟨hg, gk⟩, mb.det g gk, e, IsUnit.unit_spec] at this
  generalize hx : ((l + 1 : ℕ) : ℤ_[l]) = x at this
  have e1 := ps_eq x 1 m
  rw [mul_one, one_pow] at e1
  rw [e1] at this
  have e2 : x ^ m - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination this)
  rw [sub_eq_zero, ← hx] at e2
  have e3 : (l + 1) ^ m = 1 := by exact_mod_cast e2
  have := (Fact.out : l.Prime).pos
  rw [Nat.pow_eq_one] at e3
  omega
end TotallyRealModularity.ResidualImagePowerSums

namespace TotallyRealModularity
open ResidualImagePowerSums
theorem bigS : BigImageForLargePrime := by
  intro k M N a B b hTR hM hN hint hpure hnD hex
  have hI := EllipticTateModule.ine
  have hfd := hTR.1
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  obtain ⟨h, h0, hprin⟩ := principal' k hfd
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)).1 (N ⊔ (k ⊔ M)) B (fd_sup hN (fd_sup hfd hM))
  have spl : ∀ l, SplC l (N ⊔ (k ⊔ M)) → SplC l N ∧ SplC l k ∧ SplC l M := fun l s =>
    ⟨fun P a b => (s P a b).trans (Gal_anti le_sup_left),
      fun P a b => (s P a b).trans (Gal_anti (le_sup_left.trans le_sup_right)),
      fun P a b => (s P a b).trans (Gal_anti (le_sup_right.trans le_sup_right))⟩
  obtain ⟨n, n0, hMB⟩ := bound k hfd B c
  have hm0 : 0 < 2 * n * h := by positivity
  obtain ⟨P₀, hP₀, off₀, hne₀⟩ : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧
      ps (a P) (normOfPlaceUnder k P) (2 * n * h) ^ 2 ≠ 4 * (normOfPlaceUnder k P : M) ^ (2 * n * h) := by
    obtain ⟨l, hl, hlb, hsp, -⟩ := hc b
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨s1, s2, s3⟩ := spl l hsp
    obtain ⟨lam⟩ := ex_lam hM s3
    obtain ⟨ρ, mb⟩ := hex l lam hlb s1
    exact ex_P hfd mb s2 hm0
  obtain ⟨π, hspan⟩ := hprin (P₀.under (𝓞 k)) (by
    have := (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).ov
    exact this ▸ (WeilDeligneTheory.ptP k inferInstance P₀ hP₀).v.ne_bot)
  obtain ⟨ba, hba⟩ := ResidualImagePowerSums.avoid k M hTR hM π (2 * n) (normOfPlaceUnder k P₀) (2 * n * h) (a P₀) (hint _) (hpure P₀ hP₀ off₀) hne₀
  obtain ⟨C, hC⟩ := EllipticTateModule.dck
  obtain ⟨NK, hNK, hher⟩ := WeilDeligneTheory.hermite k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, IsQuadraticExtensionFld k K →
      ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (r : G → GL (Fin 2) (ZMod l)), b' < l →
      ResidualImagePowerSums.ResidualRepBasisData k B (fun P => lam (a P)) r → (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : IsQuadraticExtensionFld k K
    · obtain ⟨b', hb'⟩ := ResidualImagePowerSums.exists_bound_not_antidiagonal_off_subgroup hI hfd hM hint h.fd fun x => hnD ⟨K, h, B, x⟩
      exact ⟨b', fun _ => hb'⟩
    · exact ⟨0, fun a1 => (h a1).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  obtain ⟨b0, hb0⟩ := nat_bound hP₀
  obtain ⟨l, hl, hlb, hsp, hcl⟩ := hc (b + 5 + ba + C + bm + b0)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨hspN, hspk, s3⟩ := spl l hsp
  obtain ⟨lam⟩ := ex_lam hM s3
  refine ⟨l, ‹_›, lam, by omega, hspN, hspk, fun ρ mb => ?_⟩
  obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over hl
  obtain ⟨X, x1, x2⟩ := mb.ord P hP hlP
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := ResidualImagePowerSums.residualRepBasisData_of_member hfd mb Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact ResidualImagePowerSums.full_of mb (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩
  exfalso
  have pk' := ResidualImagePowerSums.residualRepBasisData_of_member hfd mb (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  have nB : ¬ ∀ g ∈ Gal k, (r' g).val 1 0 = 0 :=
    ResidualImagePowerSums.noB pk' hI EllipticTateModule.rec hfd hspk rfl hP₀ off₀ (hb0 l hl (by omega)) hspan (hba l (by omega) lam) hMB
      (fun p' h1 h2 => hcl p' h1 h2)
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, qK, h2, hun, had⟩ := ResidualImagePowerSums.exK pk' hfd hspk (by omega) hcy hda hne
    have hKN : K ≤ NK := hher K qK.fd qK.le h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K qK l lam r' (by omega) pk' hun had
end TotallyRealModularity
