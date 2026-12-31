import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.UnramifiedMultiplicities
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.CharacterBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.TrivialBaseChange
set_option autoImplicit false
open Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_s3
open LocalCorrespondence LocalCorrespondence.LF

section weil
variable {x y : LocalCorrespondence.LF}

theorem exists_frob (a : LocalCorrespondence.ArtinMapFamily) (ha : LocalCorrespondence.IsArt a) (x : LocalCorrespondence.LF) : ∃ Φ : x.W, deg Φ = 1 := by
  by_contra hno
  push Not at hno
  have hS : {w : Gal(x.Kb/x.K) × Multiplicative ℤ | w.2 = Multiplicative.ofAdd 1 ∧
      ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → w.1 ζ = ζ ^ x.q} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hs
    exact hno ⟨s, Subgroup.subset_closure hs⟩ (by simp [deg, hs.1])
  have hW : ∀ w : x.W, w = 1 := by
    intro w
    have := w.2
    simp only [LocalCorrespondence.LF.W, hS, Subgroup.closure_empty, Subgroup.mem_bot] at this
    exact Subtype.ext this
  obtain ⟨ϖ, hϖ⟩ := exists_unif' x.v
  obtain ⟨w, hw⟩ := (ha x).1 ϖ
  rw [hW w, map_one] at hw
  have h1 : Valued.v ((ϖ : x.K)) = 1 := by rw [← hw]; simp
  have h2 : Valued.v ((ϖ : x.K)) = WithZero.exp (-1 : ℤ) := hϖ
  rw [h1] at h2
  exact absurd h2 (by decide)

def galoisConjugation (e : Ext x y) (hs : Function.Surjective e.f) (σ : Gal(x.Kb/x.K)) : Gal(y.Kb/y.K) :=
  AlgEquiv.ofRingEquiv (f := e.b.symm.trans (σ.toRingEquiv.trans e.b)) (fun a => by
    obtain ⟨z, rfl⟩ := hs a
    simp only [RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [← e.comm z, RingEquiv.symm_apply_apply]
    simp)

theorem galoisConjugation_apply (e : Ext x y) (hs : Function.Surjective e.f) (σ : Gal(x.Kb/x.K)) (z : y.Kb) :
    galoisConjugation e hs σ z = e.b (σ (e.b.symm z)) := rfl

def weilAmbientConjugation (e : Ext x y) (hs : Function.Surjective e.f) :
    (Gal(x.Kb/x.K) × Multiplicative ℤ) →* (Gal(y.Kb/y.K) × Multiplicative ℤ) where
  toFun p := (galoisConjugation e hs p.1, p.2)
  map_one' := by
    ext z
    · simp [galoisConjugation_apply]
    · rfl
  map_mul' p q := by
    ext z
    · simp [galoisConjugation_apply]
    · rfl

theorem weilAmbientConjugation_mem (e : Ext x y) (hs : Function.Surjective e.f) (hq : y.q = x.q) (u : x.W) :
    weilAmbientConjugation e hs u.1 ∈ y.W := by
  have : x.W ≤ (y.W).comap (weilAmbientConjugation e hs) := by
    rw [LocalCorrespondence.LF.W, Subgroup.closure_le]
    intro s hs'
    apply Subgroup.subset_closure
    refine ⟨hs'.1, fun ζ m hm hζ => ?_⟩
    show galoisConjugation e hs s.1 ζ = ζ ^ y.q
    rw [galoisConjugation_apply]
    have h1 : (e.b.symm ζ) ^ x.q ^ m = e.b.symm ζ := by rw [← map_pow, ← hq, hζ]
    rw [hs'.2 _ m hm h1, map_pow, RingEquiv.apply_symm_apply, hq]
  exact this u.2

theorem lift_inertia (e : Ext x y) (hd : e.deg = 1) (hq : y.q = x.q) (u : x.W) (hu : deg u = 0) :
    ∃ u' : y.W, deg u' = 0 ∧ e.Im u' u := by
  have hs : Function.Surjective e.f := fun a => by
    obtain ⟨z, hz, -⟩ := deg_one e hd a; exact ⟨z, hz⟩
  refine ⟨⟨weilAmbientConjugation e hs u.1, weilAmbientConjugation_mem e hs hq u⟩, hu, fun z => ?_⟩
  show e.b (u.1.1 z) = galoisConjugation e hs u.1.1 (e.b z)
  rw [galoisConjugation_apply, RingEquiv.symm_apply_apply]

theorem nrm_ne_zero (w : x.W) : LocalCorrespondence.LF.nrm 1 w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm
  have hq : (x.q : ℂ) ≠ 0 := by
    have : 0 < x.q := Nat.pos_of_ne_zero fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast this.ne'
  exact Complex.cpow_ne_zero_iff.2 (Or.inl hq)

theorem mat_eq_zero_of {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : ∀ v, M *ᵥ v = 0) : M = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem ind_unr {ι : Type} [Fintype ι] {yy : ι → LocalCorrespondence.LF} (e : ∀ i, Ext x (yy i)) {m n : ℕ}
    (U : ∀ i, WD (yy i) m) (V : WD x n) (hI : WD.IsInd e U V) (hU : ∀ i, (U i).Unr)
    (hlift : ∀ i (u : x.W), deg u = 0 → ∃ u' : (yy i).W, deg u' = 0 ∧ (e i).Im u' u) : V.Unr := by
  obtain ⟨-, j, hspan, hj⟩ := hI
  have key : ∀ P : Submodule ℂ (Fin n → ℂ), (∀ i w a, (V.ρ w * j i) *ᵥ a ∈ P) → P = ⊤ := by
    intro P hP
    refine eq_top_iff.2 (hspan ▸ iSup_le fun i => iSup_le fun w => ?_)
    rintro _ ⟨a, rfl⟩
    exact hP i w a
  have hN : V.N = 0 := by
    have hk := key (LinearMap.ker V.N.mulVecLin) (fun i w a => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      have hrel := V.rel w
      have hc := nrm_ne_zero w
      have e1 : V.N * V.ρ w = (LocalCorrespondence.LF.nrm 1 w)⁻¹ • (V.ρ w * V.N) := by
        rw [hrel, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [← Matrix.mul_assoc, e1, Matrix.smul_mul, Matrix.mul_assoc, (hj i).1, (hU i).1, Matrix.mul_zero,
        Matrix.mul_zero, smul_zero, Matrix.zero_mulVec])
    exact mat_eq_zero_of _ fun v => by
      have : v ∈ LinearMap.ker V.N.mulVecLin := by rw [hk]; trivial
      simpa using this
  refine ⟨hN, eq_top_iff.2 fun v _ => ?_⟩
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker]
  intro u hu
  have hk := key (LinearMap.ker (V.ρ u - 1).mulVecLin) (fun i w a => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    set u₁ := w⁻¹ * u * w
    have hu₁ : deg u₁ = 0 := by simp only [u₁, deg_mul', deg_inv', hu]; ring
    obtain ⟨u', hu', hIm⟩ := hlift i u₁ hu₁
    have hw : u * w = w * u₁ := by simp [u₁, mul_assoc]
    have e2 : V.ρ u * (V.ρ w * j i) = V.ρ w * (j i * (U i).ρ u') := by
      rw [← Matrix.mul_assoc, ← map_mul, hw, map_mul, Matrix.mul_assoc, (hj i).2 u' u₁ hIm]
    rw [Matrix.mulVec_mulVec, e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      rho_fix_of_inv (U i) (hU i).2 u' hu', Matrix.mulVec_mulVec])
  have : v ∈ LinearMap.ker (V.ρ u - 1).mulVecLin := by rw [hk]; trivial
  exact this

theorem unr_of_mult_cast (h21 : ArtinGalois.E.SmallIsoOfTraceEq) {m n : ℕ} (hmn : m = n) (S : WD x n) (T : WD x m) (hT : T.Unr)
    (Φ : x.W) (hΦ : deg Φ = 1) (hSs : ArtinGalois.Par.SmallF S) (hTs : ArtinGalois.Par.SmallF T)
    (hm : ∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → ArtinGalois.Par.mult T μ = ArtinGalois.Par.mult S μ) : S.Unr := by
  subst hmn
  exact unr_of_mult h21 S T hT Φ hΦ hSs hTs hm

end weil
end ArtinGaloisProofs.e_s3
