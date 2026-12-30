import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ConjugationFamily.Conjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineConjugationSeries
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem small {𝒦 : PField p} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p} (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat n X)
    (h : IsComp 𝒦 m X ρ) {V W : 𝒦.fixingSubgroup → Mat n (PadicAlgCl p)} {γ : Mat n (PadicAlgCl p)}
    (hγ : ∀ i k, ‖(γ - 1) i k‖ < 1) (e : ∀ s, W s * γ = γ * V s) (hV : ∃ x : X.Pt, pt ρ x = V) : ∃ x : X.Pt, pt ρ x = W := by
  classical
  obtain ⟨x, rfl⟩ := hV
  obtain ⟨S, i, T, loc, lin, hT, ev⟩ := exists_series X (Fin (n + 1) × Fin (n + 1))
  let Γ : Mat n S := 1 + Matrix.of fun a b => T (a, b)
  have rΓ : IsResiduallyTrivial Γ := fun a b => by simpa [Γ] using hT (a, b)
  have iv : Γ * Γ⁻¹ = 1 :=
    Γ.mul_nonsing_inv (.of_map (residue S) _ (by rw [RingHom.map_det, RingHom.mapMatrix_apply, DomainFamilyAlgebra.res_iff.1 rΓ, Matrix.det_one]; exact isUnit_one))
  have iv' : Γ⁻¹ * Γ = 1 := mul_eq_one_comm.1 iv
  let ρ' : 𝒦.fixingSubgroup → Mat n S := fun s => Γ * (ρ s).map i * Γ⁻¹
  have l := h.lift.map i loc
  have k (x : Mat n S) : IsCont S fun _ : 𝒦.fixingSubgroup => x := DomainFamilyAlgebra.isCont_mat.2 fun _ _ => isCont_self_iff.2 (by simp)
  have hl : IsLift ρ' :=
    ⟨fun _ _ => by simp only [ρ', l.mul, mul_assoc, ← mul_assoc Γ⁻¹ Γ, iv', one_mul], ((k _).mul l.cont).mul (k _),
      fun s => by
        simp only [ρ', DomainFamilyAlgebra.res_iff, Matrix.map_mul, DomainFamilyAlgebra.res_iff.1 (l.res s), mul_one]
        rw [← Matrix.map_mul, iv, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  have unit (c : S.Pt) : IsUnit (Γ.map c.f) := IsUnit.map c.f.mapMatrix ⟨⟨Γ, Γ⁻¹, iv, iv'⟩, rfl⟩
  have conj (c : S.Pt) (b : X.Pt) (hb : c.f.comp i = b.f) (s) : pt ρ' c s * Γ.map c.f = Γ.map c.f * pt ρ b s := by
    simp only [pt, ρ', ← Matrix.map_mul, mul_assoc, iv', mul_one]
    rw [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, hb]
  have hc (c : S.Pt) : IsCrys 𝒦 m (toL (pt ρ' c)) := by
    obtain ⟨b, hb⟩ := X.exists_pt (c.f.comp i) fun a => (congrArg c.f (lin a)).trans (c.lin a)
    exact crys_conjugate (unit c) (conj c b hb.symm) (h.crys b)
  obtain ⟨c₀, hc₀, ht₀⟩ := ev x (fun _ => 0) fun _ => by simp
  have meet : ∃ (b : S.Pt) (y : X.Pt), pt ρ' b = pt ρ y := by
    refine ⟨c₀, x, funext fun s => ?_⟩
    have z : Γ.map c₀.f = 1 := by ext a b; simp [Γ, Matrix.one_apply, ht₀, apply_ite c₀.f]
    simpa [z] using conj c₀ x hc₀ s
  obtain ⟨c, hcx, ht⟩ := ev x (fun a => (γ - 1) a.1 a.2) fun a => hγ a.1 a.2
  obtain ⟨y, hy⟩ := h.max E le_rfl S ρ' hl hc meet c
  refine ⟨y, hy.symm.trans (funext fun s => (unit c).mul_right_cancel ?_)⟩
  have z : Γ.map c.f = γ := by ext a b; simp [Γ, Matrix.one_apply, ht, apply_ite c.f]
  rw [conj c x hcx s, z, e s]

end ArtinAllFieldsProofs.CrystallineConjugationSeries
