import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.PolarisingTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.MackeyFormula
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.LiftingTheorems
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.T.CliffordIndexTwo

variable {p n : ℕ} [Fact p.Prime]

theorem gen_mul {K : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom K r) {a b : G} (ha : a ∈ K) (hb : b ∈ K) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, hr a ha b hb, map_mul]

theorem conj_mem_sub {H K : Subgroup G} (hHK : H ≤ K) (two : ∀ g ∈ K, ∀ h ∈ K, g ∉ H → h ∉ H → g * h ∈ H)
    {s h : G} (hs : s ∈ K) (hh : h ∈ H) : s * h * s⁻¹ ∈ H := by
  by_cases sH : s ∈ H
  · exact mul_mem (mul_mem sH hh) (inv_mem sH)
  · have h1 : s * h ∉ H := fun e => sH (by simpa using mul_mem e (inv_mem hh))
    have h2 : s⁻¹ ∉ H := fun e => sH (by simpa using inv_mem e)
    exact two _ (mul_mem hs (hHK hh)) _ (inv_mem hs) h1 h2

theorem gen_inv {K : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom K r) {a : G} (ha : a ∈ K) :
    gen r a⁻¹ = (gen r a)⁻¹ := by
  have e1 : gen r 1 = 1 := by
    have := gen_mul hr (one_mem K) (one_mem K)
    rw [one_mul] at this
    exact left_eq_mul.1 this
  have := gen_mul hr (inv_mem ha) ha
  rw [inv_mul_cancel, e1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem scal {H K : Subgroup G} (hHK : H ≤ K) (two : ∀ g ∈ K, ∀ h ∈ K, g ∉ H → h ∉ H → g * h ∈ H) (hn : 0 < n)
    {r r₀ : Rep n (Ol p)} (hr : IsHom K r) (hr₀ : IsHom K r₀) (irr : Irr H (gen r))
    (X : GL (Fin n) (Ql p)) (hX : ∀ h ∈ H, gen r₀ h = X * gen r h * X⁻¹) {s : G} (hs : s ∈ K) :
    ∃ μ : Ql p, (gen r₀ s).val = μ • (X * gen r s * X⁻¹).val := by
  set A := gen r₀ s * X
  set C := X * gen r s
  set M := C⁻¹ * A
  have comm : ∀ h ∈ H, M.val * (gen r h).val = (gen r h).val * M.val := fun h hh => by
    have m := conj_mem_sub hHK two hs hh
    have E : A * gen r h * A⁻¹ = C * gen r h * C⁻¹ := by
      have e1 := hX _ m
      rw [gen_mul hr₀ (mul_mem hs (hHK hh)) (inv_mem hs), gen_mul hr₀ hs (hHK hh), gen_inv hr₀ hs, hX h hh,
        gen_mul hr (mul_mem hs (hHK hh)) (inv_mem hs), gen_mul hr hs (hHK hh), gen_inv hr hs] at e1
      simp only [A, C, mul_inv_rev]
      calc gen r₀ s * X * gen r h * (X⁻¹ * (gen r₀ s)⁻¹) = gen r₀ s * (X * gen r h * X⁻¹) * (gen r₀ s)⁻¹ := by group
        _ = X * (gen r s * gen r h * (gen r s)⁻¹) * X⁻¹ := e1
        _ = X * gen r s * gen r h * ((gen r s)⁻¹ * X⁻¹) := by group
    have : M * gen r h = gen r h * M := by
      calc M * gen r h = C⁻¹ * (A * gen r h * A⁻¹) * A := by simp only [M]; group
        _ = C⁻¹ * (C * gen r h * C⁻¹) * A := by rw [E]
        _ = gen r h * M := by simp only [M]; group
    rw [← Units.val_mul, this, Units.val_mul]
  obtain ⟨μ, hμ⟩ := DworkFamily.BrauerCharacterPairing.schur hn irr M.val comm
  refine ⟨μ, ?_⟩
  have e : gen r₀ s = C * M * X⁻¹ := by simp only [M, A]; group
  rw [e, Units.val_mul, Units.val_mul, hμ]
  simp only [C, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

theorem cliff2 {H K : Subgroup G} (hHK : H ≤ K) (two : ∀ g ∈ K, ∀ h ∈ K, g ∉ H → h ∉ H → g * h ∈ H) (hn : 0 < n)
    {r r₀ : Rep n (Ol p)} (hr : IsHom K r) (hr₀ : IsHom K r₀) (irr : Irr H (gen r)) (iso : Iso H (gen r) (gen r₀))
    {c : G} (hc : c ∈ K) (hcH : c ∉ H) (θ : G → (Ol p)ˣ) (hθ1 : ∀ g ∈ H, θ g = 1) (hθ2 : ∀ g ∈ K, g ∉ H → θ g = -1) :
    Iso K (gen r₀) (gen r) ∨ Iso K (gen (TensorProductLifting.tw r₀ θ)) (gen r) := by
  obtain ⟨X, hX⟩ := iso
  obtain ⟨μ, hμ⟩ := scal hHK two hn hr hr₀ irr X hX hc
  have key : ∀ g ∈ K, g ∉ H → (gen r₀ g).val = μ • (X * gen r g * X⁻¹).val := fun g hg hgH => by
    have m : c⁻¹ * g ∈ H := two _ (inv_mem hc) _ hg (fun e => hcH (by simpa using inv_mem e)) hgH
    have e0 := gen_mul hr₀ hc (hHK m)
    have e1 := gen_mul hr hc (hHK m)
    rw [show c * (c⁻¹ * g) = g by group] at e0 e1
    rw [e0, Units.val_mul, hμ, hX _ m, Matrix.smul_mul, ← Units.val_mul, e1]
    congr 2
    group
  have sq : μ * μ = 1 := by
    have m : c * c ∈ H := two _ hc _ hc hcH hcH
    have e0 := gen_mul hr₀ hc hc
    have e1 := gen_mul hr hc hc
    set Z := X * gen r (c * c) * X⁻¹
    have hZ : Z.val = (μ * μ) • Z.val := by
      have : (gen r₀ (c * c)).val = (μ * μ) • Z.val := by
        rw [e0, Units.val_mul, hμ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul]
        simp only [Z, e1]
        congr 2
        group
      rw [← this, hX _ m]
    have h1 : (1 : Matrix (Fin n) (Fin n) (Ql p)) = (μ * μ) • 1 := by
      have := congrArg (· * (Z⁻¹).val) hZ
      simp only [Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at this
      exact this
    have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
    simpa using this.symm
  have all : ∀ g ∈ K, (gen r₀ g).val = (if g ∈ H then 1 else μ) • (X * gen r g * X⁻¹).val := fun g hg => by
    by_cases gH : g ∈ H
    · rw [if_pos gH, one_smul, hX g gH]
    · rw [if_neg gH, key g hg gH]
  have inv : ∀ (A B : GL (Fin n) (Ql p)), A = X * B * X⁻¹ → B = X⁻¹ * A * X⁻¹⁻¹ := fun A B e => by
    rw [e]; group
  rcases mul_self_eq_one_iff.1 sq with h | h
  · left
    refine ⟨X⁻¹, fun g hg => inv _ _ (Units.ext ?_)⟩
    rw [all g hg, h]
    split_ifs <;> simp
  · right
    refine ⟨X⁻¹, fun g hg => inv _ _ (Units.ext ?_)⟩
    rw [DworkFamily.BrauerCharacterPairing.gen_tw_val, all g hg, h, smul_smul]
    by_cases gH : g ∈ H
    · rw [if_pos gH, hθ1 g gH]
      simp
    · rw [if_neg gH, hθ2 g hg gH]
      simp

end DworkFamily.X.T.CliffordIndexTwo
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.T.RegularAlgebraicTwist₂
open DworkFamily.X.T

theorem regularAlgebraic_twist_finiteOrder {n : ℕ} {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin n)} (h : π.IsRegularAlgebraic) {η : AutomorphicRepresentationsGL.Hecke F}
    {N : ℕ} (hN : 0 < N) (e : ∀ x, η.χ x ^ N = 1) : (π.tw η).IsRegularAlgebraic := by
  have W := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [(W F n _).2.2.2.1] at h ⊢
  intro τ
  rw [((W F n _).1 τ).1, (W F n π).2.2.2.2 η N hN e, ← ((W F n π).1 _).1]
  exact h _

theorem hf_two {n : ℕ} (h : Odd n) : AutomorphyLifting.E.hf n = 2 * PolarisedDeformation.hf n := by
  obtain ⟨k, rfl⟩ := h
  unfold AutomorphyLifting.E.hf PolarisedDeformation.hf
  rw [show 2 * k + 1 - 1 = 2 * k by omega, Nat.mul_div_cancel_left k two_pos]
  push_cast
  ring

theorem idx_two {F F' : Fld} [NumberField F'] [IsCMField F'] (hkp : PolarisedDeformation.kp F' = F) :
    (∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F') ∧ ∃ c ∈ Gal F, c ∉ Gal F' := by
  have i2 : (Gal F').relIndex (Gal F) = 2 := by
    have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two F'
    rwa [PolarisedDeformation.kb.maximalReal_eq_maximalReal F', hkp] at this
  refine ⟨fun g hg h hh gn hn =>
    (Subgroup.mul_mem_iff_of_index_two (H := (Gal F').subgroupOf (Gal F)) i2 (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2
      (iff_of_false gn hn), ?_⟩
  have : ¬ (Gal F ≤ Gal F') := fun hle => by
    rw [Subgroup.relIndex, Subgroup.subgroupOf_eq_top.2 hle, Subgroup.index_top] at i2
    exact absurd i2 (by norm_num)
  obtain ⟨c, hc, hc'⟩ := SetLike.not_le_iff_exists.1 this
  exact ⟨c, hc, hc'⟩

end DworkFamily.X.T.RegularAlgebraicTwist₂

namespace DworkFamily.X.T

theorem quadDesc (ds : QuadDescent) (sg : QuadSign) : QuadDesc := by
  intro n hn hn2 p _ F F' _ _ _ ι r π' hTR hle hkp hr _ hirr hcsd hra hatt
  have : IsTotallyReal F := hTR.2
  have hn0 : 0 < n := hn.pos
  obtain ⟨π, hu, hπ, hd, hbc⟩ := ds n hn hn2 p F F' ι r π' hTR hle hkp hr hcsd hra hatt
  obtain ⟨r₀, a₀, -⟩ := AutomorphyLifting.X.AttachedRepRestriction.exists_att_semisimple_of_selfDual UnitaryTraceFormula.Top.galoisTotallyRealSelfDual_holds₇ ι hn0 π hπ hd
  obtain ⟨hbcA, htw, -, -, hiso, -⟩ := (AutomorphyLifting.E.at' p n F ι π (AutomorphyLifting.E.hf n) r₀).2 hn0 hu a₀
  have a₀' : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) r₀ := (hbcA F' π' hle).1 hbc
  have a' : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) r :=
    ((AutomorphyLifting.E.at' p n F' ι π' (AutomorphyLifting.E.hf n) r).1 (PolarisedDeformation.hf n) (RegularAlgebraicTwist₂.hf_two (hn.odd_of_ne_two hn2))).2 hatt
  obtain ⟨-, -, -, h5, -⟩ := (AutomorphyLifting.E.at' p n F' ι π' (AutomorphyLifting.E.hf n) r).2 hn0 hcsd.1 a'
  have iso' : Iso (Gal F') (gen r) (gen r₀) := (h5 r₀ a₀').2.1 hirr
  obtain ⟨two, c, hc, hcH⟩ := RegularAlgebraicTwist₂.idx_two hkp
  rcases CliffordIndexTwo.cliff2 (Gal_anti hle) two hn0 hr.1 a₀.1.1 hirr iso' hc hcH (quadSgn p F')
    (fun g hg => if_pos hg) (fun g _ hg => if_neg hg) with h | h
  · exact ⟨π, AutomorphyLifting.E.hf n, hu, hπ, hiso r hr h⟩
  · obtain ⟨η, e', hηu, hη2, hηa⟩ := sg p F F' ι hTR hle hkp
    have a1 := htw η e' _ hηa
    have u1 : (π.tw η).Unitary := hu.tw hηu
    obtain ⟨-, -, -, -, hiso1, -⟩ := (AutomorphyLifting.E.at' p n F ι (π.tw η) _ _).2 hn0 u1 a1
    exact ⟨π.tw η, _, u1, RegularAlgebraicTwist₂.regularAlgebraic_twist_finiteOrder hπ two_pos hη2, hiso1 r hr h⟩

end DworkFamily.X.T

end
end
