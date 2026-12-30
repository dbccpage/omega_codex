import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnipotentTwist.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ActionOnCover
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.TorsionBasis
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.Part02
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.LiftUniqueness
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.MatrixRingMap
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem exists_sign_conj_zpow_eq {G : Type} [Group G] (a z : G) (h : a * z = z * a ∨ z * a * z = a) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ n : ℤ, a * z ^ n * a⁻¹ = z ^ (e * n) := by
  have key : ∀ e : ℤ, a * z * a⁻¹ = z ^ e → ∀ n : ℤ, a * z ^ n * a⁻¹ = z ^ (e * n) := by
    intro e he n
    have h1 : a * z ^ n * a⁻¹ = (MulAut.conj a) (z ^ n) := rfl
    rw [h1, map_zpow, show (MulAut.conj a) z = a * z * a⁻¹ from rfl, he, ← _root_.zpow_mul]
  rcases h with h | h
  · refine ⟨1, Or.inl rfl, key 1 ?_⟩
    rw [h, zpow_one, mul_inv_cancel_right]
  · refine ⟨-1, Or.inr rfl, key (-1) ?_⟩
    have : a * z = z⁻¹ * a := by
      calc a * z = z⁻¹ * (z * a * z) := by group
        _ = z⁻¹ * a := by rw [h]
    rw [this, mul_inv_cancel_right, _root_.zpow_neg, zpow_one]

theorem commute_commutator_of_conj_eq_or_inv {G : Type} [Group G] (a b z : G) (ha : a * z = z * a ∨ z * a * z = a)
    (hb : b * z = z * b ∨ z * b * z = b) : Commute (a * b * a⁻¹ * b⁻¹) z := by
  obtain ⟨e, he, hA⟩ := exists_sign_conj_zpow_eq a z ha
  obtain ⟨f, hf, hB⟩ := exists_sign_conj_zpow_eq b z hb
  have ee : e * e = 1 := by rcases he with rfl | rfl <;> rfl
  have ff : f * f = 1 := by rcases hf with rfl | rfl <;> rfl
  have hA' : ∀ n : ℤ, a⁻¹ * z ^ n * a = z ^ (e * n) := by
    intro n
    have := hA (e * n)
    rw [← mul_assoc, ee, one_mul] at this
    calc a⁻¹ * z ^ n * a = a⁻¹ * (a * z ^ (e * n) * a⁻¹) * a := by rw [this]
      _ = z ^ (e * n) := by group
  have hB' : ∀ n : ℤ, b⁻¹ * z ^ n * b = z ^ (f * n) := by
    intro n
    have := hB (f * n)
    rw [← mul_assoc, ff, one_mul] at this
    calc b⁻¹ * z ^ n * b = b⁻¹ * (b * z ^ (f * n) * b⁻¹) * b := by rw [this]
      _ = z ^ (f * n) := by group
  have step : a * b * a⁻¹ * b⁻¹ * z * (a * b * a⁻¹ * b⁻¹)⁻¹ = z := by
    have e1 : a * b * a⁻¹ * b⁻¹ * z * (a * b * a⁻¹ * b⁻¹)⁻¹
        = a * (b * (a⁻¹ * (b⁻¹ * z ^ (1 : ℤ) * b) * a) * b⁻¹) * a⁻¹ := by group
    rw [e1, hB', hA', hB, hA]
    have : e * (f * (e * (f * 1))) = 1 := by
      calc e * (f * (e * (f * 1))) = (e * e) * (f * f) := by ring
        _ = 1 := by rw [ee, ff, one_mul]
    rw [this, zpow_one]
  calc a * b * a⁻¹ * b⁻¹ * z = (a * b * a⁻¹ * b⁻¹ * z * (a * b * a⁻¹ * b⁻¹)⁻¹) * (a * b * a⁻¹ * b⁻¹) := by group
    _ = z * (a * b * a⁻¹ * b⁻¹) := by rw [step]

theorem galoisSubgroup_inv_closed {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ := by
  have e : ∀ z, σ (σ⁻¹ z) = z := fun z => by
    show (σ * σ⁻¹) z = z
    rw [mul_inv_cancel]; rfl
  refine ⟨fun z => ?_, fun c hc => ?_⟩
  · have := h.1 (σ⁻¹ z); rw [e] at this; exact this.symm
  · have := h.2 c hc
    calc σ⁻¹ c = σ⁻¹ (σ c) := by rw [this]
      _ = c := by show (σ⁻¹ * σ) c = c; rw [inv_mul_cancel]; rfl

theorem commute_action_commutator_automorphism {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : Ω →+* ℂ_[l])
    (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hA : Ac j k₀ τ) (ζ : ConstantPreservingAut₃ Ω F)
    (h0 : ∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ ∨ ζ.σ * (τ σ).σ * ζ.σ = (τ σ).σ)
    (σ σ' : Au l) (hσ : IsIsometryFixingField k₀ σ) (hσ' : IsIsometryFixingField k₀ σ') :
    Commute (τ (σ * σ' * σ⁻¹ * σ'⁻¹)).σ ζ.σ := by
  have hi : IsIsometryFixingField k₀ σ⁻¹ := galoisSubgroup_inv_closed hσ
  have hi' : IsIsometryFixingField k₀ σ'⁻¹ := galoisSubgroup_inv_closed hσ'
  have h1 : IsIsometryFixingField k₀ (1 : Au l) := ⟨fun z => rfl, fun c _ => rfl⟩
  have hone : (τ 1).σ = 1 := by
    have := hA.mul 1 1 h1 h1
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hinv : ∀ s, IsIsometryFixingField k₀ s → (τ s⁻¹).σ = ((τ s).σ)⁻¹ := by
    intro s hs
    have := hA.mul s s⁻¹ hs (galoisSubgroup_inv_closed hs)
    rw [mul_inv_cancel, hone] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)
  have e : (τ (σ * σ' * σ⁻¹ * σ'⁻¹)).σ = (τ σ).σ * (τ σ').σ * ((τ σ).σ)⁻¹ * ((τ σ').σ)⁻¹ := by
    rw [hA.mul _ _ (Gk_mul₂ (Gk_mul₂ hσ hσ') hi) hi', hA.mul _ _ (Gk_mul₂ hσ hσ') hi,
      hA.mul _ _ hσ hσ', hinv σ hσ, hinv σ' hσ']
  rw [e]
  exact commute_commutator_of_conj_eq_or_inv _ _ _ (h0 σ hσ) (h0 σ' hσ')

section L
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}

theorem sequence_lift_matrix_push (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (t : ConstantPreservingAut₃ Ω F) (t' : Module.End ℚ_[l] S.Z)
    (ht : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push t ∘ y) (t' x)) (u : Fin T.w → ℚ_[l]) (x : S.Z)
    (h : X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) x) :
    X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • mq T (Pic.push t) u)) (t' x) := by
  have h1 := ht _ _ h
  have e : (Pic.push t ∘ fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) =
      fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • mq T (Pic.push t) u) :=
    funext fun n => by rw [Function.comp_apply, PadicSections.G.EquivariantMatrixRingMap.spec T (Pic.push t), map_smul]
  rwa [e] at h1

theorem sequence_lift_matrix_push_pow (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (t : ConstantPreservingAut₃ Ω F) (t' : Module.End ℚ_[l] S.Z)
    (ht : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push t ∘ y) (t' x)) (i : ℕ) : ∀ (u : Fin T.w → ℚ_[l]) (x : S.Z),
    X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) x →
    X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (mq T (Pic.push t) ^ i) u)) ((t' ^ i) x) := by
  induction i with
  | zero => intro u x h; simpa using h
  | succ i ih =>
    intro u x h
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    exact sequence_lift_matrix_push X T t t' ht _ _ (ih u x h)

theorem sequence_lift_aeval_X_pow_sub_one (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (t t2 : ConstantPreservingAut₃ Ω F) (t' : Module.End ℚ_[l] S.Z)
    (ht : ∀ y x, X.PicardSequenceMapsTo y x → X.PicardSequenceMapsTo (Pic.push t ∘ y) (t' x)) (n : ℕ) (h2 : t2.σ = t.σ ^ n)
    (u : Fin T.w → ℚ_[l]) (x : S.Z) (h : X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) x) :
    X.PicardSequenceMapsTo (fun i => T.b (((l : ℚ_[l]) ^ i)⁻¹ • (mq T (Pic.push t2) - 1) u))
      (Polynomial.aeval t' ((Polynomial.X : Polynomial ℤ) ^ n - 1) x) := by
  have hA : mq T (Pic.push t2) = mq T (Pic.push t) ^ n := PadicSections.G.EquivariantMatrixRingMap.push_pow T t t2 n h2
  have h3 := sequence_lift_sub X (sequence_lift_matrix_push_pow X T t t' ht n u x h) h
  have ew : Polynomial.aeval t' ((Polynomial.X : Polynomial ℤ) ^ n - 1) = t' ^ n - 1 := by simp
  have eb : (fun i => T.b (((l : ℚ_[l]) ^ i)⁻¹ • (mq T (Pic.push t2) - 1) u)) =
      fun i => T.b (((l : ℚ_[l]) ^ i)⁻¹ • (mq T (Pic.push t) ^ n) u) - T.b (((l : ℚ_[l]) ^ i)⁻¹ • u) :=
    funext fun i => by rw [hA, LinearMap.sub_apply, Module.End.one_apply, smul_sub, map_sub]
  rw [ew, eb, LinearMap.sub_apply, Module.End.one_apply]; exact h3

theorem matrix_push_sub_one_apply_mem (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (t2 : ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l])
    (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l]))
    (hV0 : ∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses)
    (hRa : Vp T φ θ = LinearMap.range (mq T (Pic.push t2) - 1)) (hPf : ∀ x ∈ M.SameDiscClasses, Pic.push t2 x ∈ M.SameDiscClasses)
    (u : Fin T.w → ℚ_[l]) (x : S.Z) (h : X.PicardSequenceMapsTo (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • u)) x) :
    (mq T (Pic.push t2) - 1) u ∈ V0 := by
  refine (hV0 _).2 ⟨?_, fun n => ?_⟩
  · rw [hRa]; exact ⟨u, rfl⟩
  · rw [← map_smul, LinearMap.sub_apply, Module.End.one_apply, map_sub, ← PadicSections.G.EquivariantMatrixRingMap.spec T (Pic.push t2)]
    obtain ⟨h1, -⟩ := h n
    exact M.SameDiscClasses.sub_mem (hPf _ h1) h1
end L

theorem matrix_push_mul_comm_of_comm {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F)
    (t t2 : ConstantPreservingAut₃ Ω F) (h : t2.σ * t.σ = t.σ * t2.σ) :
    mq T (Pic.push t2) * mq T (Pic.push t) = mq T (Pic.push t) * mq T (Pic.push t2) := by
  have e1 := PadicSections.G.ArtinSchreierPicard.pic_push_of_eq_mul t2 t (PadicSections.G.ArtinSchreierPicard.constAutMul t2 t) rfl
  have e2 := PadicSections.G.ArtinSchreierPicard.pic_push_of_eq_mul t t2 (PadicSections.G.ArtinSchreierPicard.constAutMul t t2) rfl
  have e3 := PadicSections.G.EquivariantMatrixRingMap.push_eq (PadicSections.G.ArtinSchreierPicard.constAutMul t t2) (PadicSections.G.ArtinSchreierPicard.constAutMul t2 t) h
  rw [← PadicSections.G.EquivariantMatrixRingMap.comp, ← PadicSections.G.EquivariantMatrixRingMap.comp, ← e1, ← e2, e3]

theorem unipotence_identity_apply {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (gE : (Module.End K W)ˣ) (j : V →ₗ[K] W) (G : Module.End K V) (v : V)
    (h : (gE⁻¹).1 ∘ₗ ((gE⁻¹).1 ∘ₗ j ∘ₗ G) ∘ₗ G - 2 • ((gE⁻¹).1 ∘ₗ j ∘ₗ G) + j = 0) :
    j (G (G v)) - 2 • gE.1 (j (G v)) + gE.1 (gE.1 (j v)) = 0 := by
  have e := LinearMap.congr_fun h v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.zero_apply] at e
  have hcu : ∀ t, gE.1 ((gE⁻¹).1 t) = t := fun t => by
    rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
  have e2 := congrArg gE.1 (congrArg gE.1 e)
  simp only [map_add, map_sub, map_nsmul, map_zero, hcu] at e2
  exact e2

end PadicSections.G.LocalCurveModels
