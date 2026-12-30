import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.LocalCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)
variable {K : Type} [Field K] [NumberField K]

@[simp] theorem uFh_apply (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) : localIdeleHom v x = uF v x := rfl

theorem rig1 (hT : HeckeCharTrivialOfAlmostAll) {χ : RamanujanSelberg.G K 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) (hs : Sph χ) {c : (RamanujanSelberg.Ad K)ˣ →* Circle}
    (hk : IsUnitaryHeckeCharacter₆ c) (hc : Cen χ c) : ∀ ψ ∈ SatakeSpan χ, Cen ψ c := by
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨-, hψc, hae⟩ := hψ
    obtain ⟨c2, hk2, hc2⟩ := cen_exists hψc
    suffices e : c2 = c by rw [← e]; exact hc2
    have hμ : IsUnitaryHeckeCharacter₆ (c2 * c⁻¹) := ⟨hk2.1.mul hk.1.inv, fun y => by
      show c2 _ * (c _)⁻¹ = 1
      rw [hk2.2 y, hk.2 y, inv_one, mul_one]⟩
    refine mul_inv_eq_one.1 (hT K (c2 * c⁻¹) hμ ?_)
    filter_upwards [hs, hae] with v hav hv
    obtain ⟨a, ha⟩ := hav
    have hb := hv a ha
    intro x
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.HeckeCharacterApproximation₂.unifEx v
    obtain ⟨m, hm⟩ := exists_val x
    have key := char_val ((c2 * c⁻¹).comp (localIdeleHom v)) (fun k => by
      have e1 : c2 (uF v (Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k)) = 1 :=
        cen_unit hc2 hψc.ne v hb.2.1 k
      have e2 : c (uF v (Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k)) = 1 :=
        cen_unit hc hχ.ne v ha.2.1 k
      show c2 _ * (c _)⁻¹ = 1
      rw [uFh_apply, e1, e2, inv_one, mul_one]) hϖ x m hm
    have hp : c2 (uF v ϖ) = c (uF v ϖ) :=
      Circle.ext ((cen_unif hc2 hψc.ne hb ϖ hϖ).trans (cen_unif hc hχ.ne ha ϖ hϖ).symm)
    simpa [hp] using key
  | zero => intro z g; simp
  | add x y _ _ hx hy => intro z g; simp only [Pi.add_apply]; rw [hx z g, hy z g]; ring
  | smul a x _ hx => intro z g; simp only [Pi.smul_apply, smul_eq_mul]; rw [hx z g]; ring

theorem exists_centralCharacter_gl_one {χ : RamanujanSelberg.G K 1 → ℂ} (hχ : RamanujanSelberg.IsCuspForm χ) : ∃ c, IsUnitaryHeckeCharacter₆ c ∧ Cen χ c := cen_exists hχ

theorem complexParameter_eq_singleton {w : InfinitePlace K} {hw : w.IsComplex} {φ : RamanujanSelberg.G K 1 → ℂ} {Q : Multiset (ℤ × ℂ)}
    (h : HasComplexLocalParameter w hw φ Q) : ∃ q, Q = {q} := by
  obtain ⟨a, -, rfl, -⟩ := h
  exact ⟨a 0, by simp⟩

theorem weilDeligne_rank_one_monodromy_eq_zero {x : LocalCorrespondence.LF} (V : LocalCorrespondence.WD x 1) : V.N = 0 := by
  have h' := (Matrix.isNilpotent_trace_of_isNilpotent V.nil).eq_zero
  ext i j; fin_cases i; fin_cases j
  simpa [Matrix.trace] using h'

theorem matrix_fin_one_eq_of_det_eq {A B : Matrix (Fin 1) (Fin 1) ℂ} (h : A.det = B.det) : A = B := by
  ext i j; fin_cases i; fin_cases j
  simpa [Matrix.det_fin_one] using h

theorem det_conj {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : A * X.val = X.val * B) :
    A.det = B.det := by
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (X.val.det)] at e
  exact mul_right_cancel₀ (X.isUnit.map (Matrix.detMonoidHom)).ne_zero e

theorem val_intUnit {v : RamanujanSelberg.Pl K} (k : (v.adicCompletionIntegers K)ˣ) :
    Valued.v ((Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k : (v.adicCompletion K)ˣ) :
      v.adicCompletion K) = 1 := by
  have h1 : Valued.v ((k : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (k : v.adicCompletionIntegers K).2
  have h2 : Valued.v (((k⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (k⁻¹ : (v.adicCompletionIntegers K)ˣ).1.2
  have hm : ((k : v.adicCompletionIntegers K) : v.adicCompletion K) *
      (((k⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have hprod := congrArg Valued.v hm
  rw [map_mul, map_one] at hprod
  show Valued.v ((k : v.adicCompletionIntegers K) : v.adicCompletion K) = 1
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  exact (mul_lt_one_of_lt_of_le hlt h2).ne hprod
end ArtinGaloisProofs.F8B_hk2
