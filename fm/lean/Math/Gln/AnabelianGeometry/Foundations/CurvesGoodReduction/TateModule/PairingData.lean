import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.AlternatingPairingForm
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.Basis
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.WeilPairingDefs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace V

open B Matrix

theorem curvePairingData_of_pairing_perfect (K F' : Type) [Field K] [IsAlgClosed K] [Field F'] [Algebra K F'] (g p : ℕ)
    [hp : Fact p.Prime] (hpK : (p : K) ≠ 0) (hdiv : ∀ x : PicardZero K F', ∃ y : PicardZero K F', p • y = x)
    (htors : ∀ n : ℕ, 1 ≤ n → Nonempty (Pic0Tors K F' (p ^ n) ≃+ (Fin (2 * g) → ZMod (p ^ n))))
    (hpair : ∀ n : ℕ, ∃ e : PicardZero K F' → PicardZero K F' → K, IsWeilPairingOfLevel (p ^ n) e ∧ WeilPairingProperties₂ (p ^ n) e)
    (hlev : ∀ (n : ℕ) (e e₁ : PicardZero K F' → PicardZero K F' → K), IsWeilPairingOfLevel (p ^ n) e →
      IsWeilPairingOfLevel (p ^ (n + 1)) e₁ → ∀ x y : PicardZero K F', (p ^ n) • x = 0 →
        (p ^ (n + 1)) • y = 0 → e₁ x y = e x (p • y))
    (hperf : ∀ e : PicardZero K F' → PicardZero K F' → K, IsWeilPairingOfLevel p e → ∀ x : PicardZero K F', p • x = 0 →
      x ≠ 0 → ∃ y : PicardZero K F', p • y = 0 ∧ e x y ≠ 1)
    (Γ : Type) [Group Γ] (act : Γ → ConstantPreservingAut₃ K F') (δ : ConstantPreservingAut₃ K F')
    (hmul : ∀ (γ γ' : Γ) (f : F'), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f))
    (hone : ∀ f : F', (act 1).σ f = f) (hδ : ∀ z : K, δ.σ (algebraMap K F' z) = algebraMap K F' z) :
    ∃ (φ : TateMod K F' p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : Γ →* ℤ_[p]ˣ)
      (Bz : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (ζ : ℕ → K)
      (e : ℕ → PicardZero K F' → PicardZero K F' → K),
      IsTateBasis p φ ∧ (∀ γ, ActsBy p φ (act γ) (ρ γ)) ∧ ActsBy p φ δ Dt ∧
      (∀ (γ : Γ) (n : ℕ) (z : K), z ^ (p ^ n) = 1 → ∃ c : ℕ,
        ((c : ℤ_[p]) - (χ γ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        (act γ).σ (algebraMap K F' z) = algebraMap K F' (z ^ c)) ∧
      (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ (∀ n, ζ (n + 1) ^ p = ζ n) ∧
      (∀ n, IsWeilPairingOfLevel (p ^ n) (e n) ∧ WeilPairingProperties₂ (p ^ n) (e n)) ∧
      (∀ (x y : TateMod K F' p) (n : ℕ), ∃ c : ℕ,
        ((c : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        e n (x.1 n) (y.1 n) = ζ n ^ c) ∧
      IsUnit Bz.det ∧ (∀ v, v ⬝ᵥ (Bz *ᵥ v) = 0) ∧
      (∀ γ v w, (ρ γ *ᵥ v) ⬝ᵥ (Bz *ᵥ (ρ γ *ᵥ w)) = (χ γ : ℤ_[p]) * (v ⬝ᵥ (Bz *ᵥ w))) ∧
      ∀ v w, (Dt *ᵥ v) ⬝ᵥ (Bz *ᵥ (Dt *ᵥ w)) = v ⬝ᵥ (Bz *ᵥ w) := by
  let eι : (Fin g × Bool) ≃ Fin (2 * g) := Fintype.equivOfCardEq (by simp [mul_comm])
  let E1 : Pic0Tors K F' (p ^ 1) ≃+ (Fin g × Bool → ZMod (p ^ 1)) :=
    (htors 1 le_rfl).some.trans (LinearEquiv.funCongrLeft ℤ (ZMod (p ^ 1)) eι).toAddEquiv
  obtain ⟨L, hLa, hLb, hLc⟩ := exists_compatible_primePowTorsionBasis p E1 hdiv
  obtain ⟨φ, hφ, hsurj⟩ := exists_isTateBasis_and_torsion_lift p hLa hLb hLc
  obtain ⟨ζ, hζ, hζc⟩ := exists_compatible_primitiveRoots_prime_pow₂ hpK
  choose e he using hpair
  have hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n) := fun n => (he n).2
  have hL : ∀ n (x y : PicardZero K F'), (p ^ n) • x = 0 → (p ^ (n + 1)) • y = 0 →
      e (n + 1) x y = e n x (p • y) := fun n x y hx hy =>
    hlev n (e n) (e (n + 1)) (he n).1 (he (n + 1)).1 x y hx hy
  obtain ⟨Bz, hR⟩ := exists_pairing_matrix_tate_basis φ hφ ζ hζ hζc e hP hL
  have lev : ∀ (s : ConstantPreservingAut₃ K F') (x : TateMod K F' p) (n : ℕ), x.1 n = 0 →
      (TateMod.push p s x).1 n = 0 := fun s => tate_lev p s
  let ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p] :=
    { toFun := fun γ => TateEndMatrix φ (TateMod.push p (act γ))
      map_one' := tateEndMatrix_id φ _ (tate_id p _ hone)
      map_mul' := fun γ γ' => tateEndMatrix_comp φ hφ _ _ _ (lev _) (lev _)
        (tateMod_push_comp p _ _ _ (hmul γ γ')) }
  have hρ : ∀ γ, ActsBy p φ (act γ) (ρ γ) := fun γ x =>
    tateEndMatrix_spec φ hφ _ (lev _) x
  have hDt : ActsBy p φ δ (TateEndMatrix φ (TateMod.push p δ)) := fun x =>
    tateEndMatrix_spec φ hφ _ (lev _) x
  refine ⟨φ, ρ, TateEndMatrix φ (TateMod.push p δ), ActionCyclotomicCharacter p act hmul hone, Bz, ζ, e, hφ,
    hρ, hDt, ?_, hζ, hζc, he, hR, ?_, pairingMatrix_alternating φ ζ hζ e hP hL Bz hR, ?_, ?_⟩
  · intro γ n z hz
    obtain ⟨c, hc, hτ⟩ := actionCyclotomicCharacter_tau p hpK act hmul hone γ n z hz
    exact ⟨c, hc, by rw [constantsAut_spec, hτ]⟩
  · refine isUnit_det_pairingMatrix φ hφ ζ hζ e hP Bz hR (hsurj 1) fun x hx hx0 => ?_
    obtain ⟨y, hy, hne⟩ := hperf (e 1) (by simpa using (he 1).1) x (by simpa using hx) hx0
    exact ⟨y, by simpa using hy, hne⟩
  · intro γ v w
    exact pairingMatrix_mulVec_similitude φ ζ hζ e hP Bz hR (act γ) (ρ γ) (hρ γ) (ConstantsAut (act γ))
      (restricts_to_constantsAut _) _ (fun n => actionCyclotomicCharacter_tau p hpK act hmul hone γ n (ζ n)
        (hζ n).pow_eq_one) v w
  · intro v w
    have h := pairingMatrix_mulVec_similitude φ ζ hζ e hP Bz hR δ _ hDt (RingEquiv.refl K) (fun c => hδ c) 1
      (fun n => ⟨1, by simp, by simp⟩) v w
    rwa [one_mul] at h

theorem curve_pairing_data_in_tate_basis : TateModuleWeilPairingDataOfTorsion := by
  intro _hB hT hD hPr hLv hPf k F K F' _ _ _ _ _ _ _ _ _ _ _ _ _ hsm hF hF' hext g hg p _ hpk Γ _
    act δ hmul hone hδ _hcomm
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpK : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K) p]
    exact (map_ne_zero _).2 hpk
  have hpkn : ∀ n : ℕ, ((p ^ n : ℕ) : k) ≠ 0 := fun n => by
    push_cast
    exact pow_ne_zero _ hpk
  have hpKn : ∀ n : ℕ, ((p ^ n : ℕ) : K) ≠ 0 := fun n => by
    push_cast
    exact pow_ne_zero _ hpK
  have h1n : ∀ n : ℕ, 1 ≤ p ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  refine curvePairingData_of_pairing_perfect K F' g p hpK (hD K F' hF' p hp1 hpK)
    (fun n _ => hT k F K F' hsm hF hF' hext g hg (p ^ n) (h1n n) (hpkn n))
    (fun n => hPr K F' hF' (p ^ n) (h1n n) (hpKn n)) ?_
    (fun e he x hx hx0 => hPf k F K F' hsm hF hF' hext p hp1 hpk e he x hx hx0) Γ act δ hmul hone hδ
  intro n e e₁ h1 h2 x y hx hy
  refine hLv K F' hF' (p ^ n) p (h1n n) hp1 (by rw [← pow_succ]; exact hpKn (n + 1)) e e₁ h1
    (by rw [← pow_succ]; exact h2) x y hx (by rw [← pow_succ]; exact hy)

theorem curvePairingDataOfTorsionStructure_holds : CurvePairingDataOfTorsionStructure := by
  intro _hB hT hD hPr hLv hPf k F K F' _ _ _ _ _ _ _ _ _ _ _ _ _ hsc hsm hF hF' hext g hg p _ hpk
    Γ _ act δ hmul hone hδ _hcomm
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hpK : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K) p]
    exact (map_ne_zero _).2 hpk
  have hpkn : ∀ n : ℕ, ((p ^ n : ℕ) : k) ≠ 0 := fun n => by
    push_cast
    exact pow_ne_zero _ hpk
  have hpKn : ∀ n : ℕ, ((p ^ n : ℕ) : K) ≠ 0 := fun n => by
    push_cast
    exact pow_ne_zero _ hpK
  have h1n : ∀ n : ℕ, 1 ≤ p ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  refine curvePairingData_of_pairing_perfect K F' g p hpK (hD K F' hsc hF' p hp1 hpK)
    (fun n _ => hT k F K F' hsm hF hF' hext g hg (p ^ n) (h1n n) (hpkn n))
    (fun n => hPr K F' hF' (p ^ n) (h1n n) (hpKn n)) ?_
    (fun e he x hx hx0 => hPf K F' hsc hF' p hp1 hpK e he x hx hx0) Γ act δ hmul hone hδ
  intro n e e₁ h1 h2 x y hx hy
  refine hLv K F' hF' (p ^ n) p (h1n n) hp1 (by rw [← pow_succ]; exact hpKn (n + 1)) e e₁ h1
    (by rw [← pow_succ]; exact h2) x y hx (by rw [← pow_succ]; exact hy)

end V
end PadicSections
