import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Links
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.HodgeTate
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.StableLines

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Matrix Family ProP.Count Comparison.Fontaine Comparison.Fontaine.Parts

variable {g r p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (Ω : Mat g ℂ) (τ : ℂ ≃+* ℂ) (e : ℕ) (f : ℕ → Mat (g + g) ℂ)

def HasSemilinearPeriods : Prop :=
  ∀ N ∈ decomposition ι, ∀ S : Finset (Mat (g + g) ℤ), (∀ φ ∈ S, IsHom Ω Ω φ) →
    ∃ (H : Subgroup (ℂ ≃+* ℂ)) (B : Type) (_ : CommRing B) (_ : Algebra ℂ_[p] B)
      (P : PeriodAlgebra p H τ B) (W : Submodule ℂ_[p] (Fin (g + g) → ℂ_[p])) (M : Mat (g + g) B),
      (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι ∧ (H : Set (ℂ ≃+* ℂ)) ⊆ N ∧ IsSemilinear ι P ∧
        IsPeriodMatrixOn ι Ω e f P S W M

def ComparesEndomorphisms : Prop :=
  ∀ (r : ℕ) (R W : Summand Ω r) (i j : ℕ) (π : Mat r ℂ_[p]), ¬HasLineOrHyperplane (decomposition ι) (R.rep ι) →
    ¬HasLineOrHyperplane (decomposition ι) (W.rep ι) →
    IsLinked (decomposition ι) (shift τ i (R.rep ι)) (shift τ j (W.rep ι)) →
    (∀ k, ∀ w ≤ 1, HasHodgeTateWeight ι (shift τ k (W.rep ι)) w) → (∀ᶠ σ in decomposition ι, Commute π (W.rep ι σ)) →
    (∀ c : ℂ_[p], π ≠ c • 1) → ∃ Z : Mat r ℂ, (∀ c : ℂ, Z ≠ c • 1) ∧
      ∀ k, i + k ≤ e → j + k ≤ e → R.Keeps (f (i + k)) Z ∧ ∃ X, ¬R.Keeps (f (i + k)) X

variable {ι Ω τ e f} {B : Type} [CommRing B] [Algebra ℂ_[p] B] {H : Subgroup (ℂ ≃+* ℂ)} {P : PeriodAlgebra p H τ B}

theorem exists_keeps_of_commute {ρ : (ℂ ≃+* ℂ) → Mat r ℂ_[p]} {ω : ℕ → Matrix (Fin g) (Fin r) ℂ_[p]} {I : Set ℕ}
    {A A' : Mat r B} (h : ArePeriods P ρ ω I A A') {π : Mat r ℂ_[p]} (comm : ∀ σ ∈ H, Commute π (ρ σ))
    (hπ : ∀ c : ℂ_[p], π ≠ c • 1) :
    ∃ Z : Mat r ℂ_[p], (∀ c : ℂ_[p], Z ≠ c • 1) ∧ ∀ k ∈ I, ∀ v, ω k *ᵥ v = 0 → (ω k * Z) *ᵥ v = 0 := by
  have : Nontrivial B := P.θ.toRingHom.domain_nontrivial
  obtain ⟨Z, hZ⟩ : ∃ Z : Mat r ℂ_[p], A * const B π * A' = P.t • const B Z := by
    have key (σ) (hσ : σ ∈ H) : (A * const B π * A').map (P.gal σ) = (P.χ σ : ℂ_[p]) • (A * const B π * A') := by
      conv_rhs => rw [← mul_nonsing_inv_cancel_right _ π (h.isUnit σ hσ), (comm σ hσ).eq]
      simp only [map_product, Parts.map_const, h.gal σ hσ, h.gal_adjoint hσ, mul_smul_comm, mul_assoc, const_mul]
    generalize A * const B π * A' = Y at key
    choose Z hZ using fun a b => P.eq_smul_sq (P.t * Y a b) fun σ hσ => by
      rw [_root_.map_mul, P.gal_t σ (P.mem_of_mem σ hσ), sq, ← smul_mul_smul_comm]
      exact congrArg _ (congrFun₂ (key σ hσ) a b)
    refine ⟨of Z, Matrix.ext fun a b => P.isRegular_t.left ((hZ a b).trans ?_)⟩
    rw [Algebra.smul_def, mul_comm, sq, mul_assoc]
    rfl
  refine ⟨Z, fun c hc => hπ c ?_, fun k hk v hv => ?_⟩
  · have legendre : A * A' = P.t • 1 := h.isRegular.1.left (by simp [← mul_assoc, h.legendre])
    refine const_injective (h.isRegular.2.left (h.isRegular.1.right (hZ.trans ?_)))
    simp [hc, const_one, legendre, smul_comm c]
  refine (smul_eq_zero_iff_right (P.χ (τ ^ k)).ne_zero).1 <|
    eq_zero_of_mulVec_eq P (X := const B (ω k) * (A * const B π).map (P.gal (τ ^ k))) ?_ (h.hodge_adjoint k hk v hv) ?_
  · simp only [map_product, Parts.map_const, const_self, ← Matrix.mul_assoc, h.hodge k hk, Matrix.zero_mul]
  · rw [Matrix.mul_assoc, ← map_product, hZ, map_multiple, Parts.map_const, Matrix.mul_smul, ← const_mul, smul_mulVec,
      const_mulVec, P.gal_t _ (P.G.pow_mem P.mem k)]
    ext a
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, _root_.map_mul, Algebra.smul_def _ P.t]
    ring

variable (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) (hf : ∀ k ≤ e, ∃ c : ℂ_[p], c ≠ 0 ∧
  ((f k).map ι)ᵀ * riemannForm ℂ_[p] g * (f k).map ι = c • riemannForm ℂ_[p] g)
include hp hΩ hf

theorem exists_arePeriods_of_not_hasLineOrHyperplane {R : Summand Ω r} {S : Finset (Mat (g + g) ℤ)}
    {W : Submodule ℂ_[p] (Fin (g + g) → ℂ_[p])} {M : Mat (g + g) B} (h : IsPeriodMatrixOn ι Ω e f P S W M)
    (hH : (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι) (hR : ¬HasLineOrHyperplane (decomposition ι) (R.rep ι))
    (hS : R.incl * R.proj ∈ Submodule.span ℂ ((Matrix.map · (Int.cast : ℤ → ℂ)) '' (S : Set _))) :
    ∃ A A', ArePeriods P (R.rep ι) (fun k => (firstKind (f k)).map ι * R.incl.map ι) (Set.Iic e) A A' := by
  have unit (σ) (hσ : σ ∈ H) := isUnit_rep ι R hp hΩ (h.isConjugate σ hσ)
  have incl_mem : ∀ v, R.incl.map ι *ᵥ v ∈ W := mulVec_mem_of_not_hasEventuallyStableLine (mt .inr hR) hH h.action_mem
    h.commutator_mem fun σ hσ => ⟨1, by rw [one_smul, incl_mul_rep ι R hp hΩ (h.isConjugate σ hσ)]⟩
  have dual_mem : ∀ v, dual ι R *ᵥ v ∈ W := mulVec_mem_of_not_hasEventuallyStableLine (ρ := fun σ => (R.rep ι σ)⁻¹ᵀ)
    (fun h => hR (.inl (h.of_mul_eq_one (Filter.mem_of_superset hH fun σ hσ => mul_nonsing_inv _ (unit σ hσ))))) hH
    h.action_mem h.commutator_mem fun σ hσ => dual_mul_contragredient ι R hp hΩ (h.isConjugate σ hσ)
  have col {D : Matrix (Fin (g + g)) (Fin r) ℂ_[p]} (hD : ∀ v, D *ᵥ v ∈ W) (a) : D.col a ∈ W :=
    mulVec_single_one D a ▸ hD _
  have restrict {X Y : Mat (g + g) B} (hX : ∀ v ∈ W, (X - Y) *ᵥ algebraMap ℂ_[p] B ∘ v = 0) :
      X * const B (R.incl.map ι) = Y * const B (R.incl.map ι) := by
    rw [← sub_eq_zero, ← Matrix.sub_mul]
    exact Matrix.ext fun a b => congrFun (hX _ (col incl_mem b)) a
  set A := const B (R.proj.map ι) * (M * const B (R.incl.map ι)) with hA
  have stable : const B (R.incl.map ι) * A = M * const B (R.incl.map ι) := by
    have := commute_of_mem_span ((algebraMap ℂ_[p] B).comp (ι : ℂ →+* ℂ_[p]))
      (fun φ hφ => restrict (h.natural φ hφ)) hS
    rw [show (R.incl * R.proj).map ((algebraMap ℂ_[p] B).comp (ι : ℂ →+* ℂ_[p])) =
      const B (R.incl.map ι) * const B (R.proj.map ι) from Matrix.map_mul] at this
    simpa only [Matrix.mul_assoc, ← const_mul (R.proj.map ι), R.map_proj_mul_map_incl, const_one,
      Matrix.mul_one] using this.symm
  obtain ⟨c, hc, legendre⟩ := h.legendre
  refine ⟨A, c⁻¹ • (const B (dual ι R)ᵀ * Mᵀ * const B (riemannForm ℂ_[p] g) * const B (R.incl.map ι)),
    ?_, unit, fun σ hσ => ?_, fun k hk => ?_, fun k hk v hv => ?_⟩
  · have : const B (dual ι R)ᵀ *
        ((Mᵀ * riemannForm B g * M - (c • P.t) • riemannForm B g) * const B (R.incl.map ι)) = 0 :=
      Matrix.ext fun a b => legendre _ (col dual_mem a) _ (col incl_mem b)
    rw [← map_riemannForm (algebraMap ℂ_[p] B), ← const_eq, Matrix.sub_mul, Matrix.mul_sub, sub_eq_zero,
      Matrix.smul_mul, Matrix.mul_smul, ← const_mul, ← const_mul, ← Matrix.mul_assoc (dual ι R)ᵀ,
      dual_pairing, const_one, smul_assoc] at this
    rw [smul_mul_assoc, inv_smul_eq_iff₀ hc, ← this]
    simp only [Matrix.mul_assoc, stable]
  · simp only [hA, map_product, Parts.map_const, restrict (h.gal σ hσ), ← const_eq, Matrix.mul_assoc,
      ← const_mul, incl_mul_rep ι R hp hΩ (h.isConjugate σ hσ)]
  · have := congrArg (fun X => (Matrix.map X (P.gal (τ ^ k))).map P.θ) stable
    simp only [map_product, Parts.map_const, const_self] at this
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc]
    exact Matrix.ext fun a b => congrFun (h.hodge k hk _ (col incl_mem b)) a
  · obtain ⟨d, hd, symplectic⟩ := hf k hk
    simp only [map_const_smul, map_product, Parts.map_const, const_self, transpose_map]
    rw [smul_mulVec, ← transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    refine smul_eq_zero_of_right _ (funext fun a => ?_)
    have ha := h.hodge k hk _ (col dual_mem a)
    rw [← mulVec_mulVec, firstKind, ← submatrix_map] at ha hv
    exact (lagrangian hd symplectic ha hv :)

theorem HasSemilinearPeriods.comparesEndomorphisms (h : HasSemilinearPeriods ι Ω τ e f)
    (tate : AnabelianReciprocityLaw.DeRham.AxSenTate p) : ComparesEndomorphisms ι Ω τ e f := by
  intro r R W i j π hR hW link weights comm hπ
  obtain ⟨F', hF'⟩ := link.symm
  obtain ⟨F, hF⟩ := link
  obtain ⟨S, hS, span⟩ := exists_finset R
  obtain ⟨S', hS', span'⟩ := exists_finset W
  have fixed : ∀ᶠ σ in decomposition ι, W.conj σ = W := by
    refine Filter.Eventually.filter_mono (decomposition_le_numberGalois ι) ?_
    simp only [Summand.ext_iff, ← Matrix.ext_iff, Filter.eventually_and, Filter.eventually_all]
    exact ⟨fun a b => eventually_fixes (W.isAlgebraic_incl a b), fun a b => eventually_fixes (W.isAlgebraic_proj a b)⟩
  obtain ⟨H, B, _, _, P, _, M, hH, hN, hP, hM⟩ :=
    h _ ((hF.and hF').and (comm.and fixed)) (S ∪ S') (Finset.forall_mem_union.2 ⟨hS, hS'⟩)
  obtain ⟨_, _, periodsR⟩ := exists_arePeriods_of_not_hasLineOrHyperplane hp hΩ hf hM hH hR
    (Submodule.span_mono (Set.image_mono (by simp)) span)
  obtain ⟨_, _, periodsW⟩ := exists_arePeriods_of_not_hasLineOrHyperplane hp hΩ hf hM hH hW
    (Submodule.span_mono (Set.image_mono (by simp)) span')
  obtain ⟨_, _, hA⟩ := periodsR.conjugate i
  obtain ⟨_, _, hA'⟩ := periodsW.conjugate j
  obtain ⟨u, hu⟩ := hA.exists_keeps hA' (f := F) fun σ hσ => (hN hσ).1.1
  obtain ⟨u', hu'⟩ := hA'.exists_keeps hA (f := F') fun σ hσ => (hN hσ).1.2
  obtain ⟨Z, hZ, keeps⟩ := exists_keeps_of_commute periodsW (fun σ hσ => (hN hσ).2.1) hπ
  obtain ⟨Y, mem, hY⟩ : ∃ Y, (Y = 1 ∨ Y = Z) ∧ ∀ c : ℂ_[p], u' Y ≠ c • 1 := by
    by_contra! scalar
    obtain ⟨c, hc⟩ := scalar 1 (.inl rfl)
    obtain ⟨d, hd⟩ := scalar Z (.inr rfl)
    have : Nontrivial (Mat r ℂ_[p]) := ⟨_, _, hZ 0⟩
    have ne : c ≠ 0 := fun e => by simp [e] at hc
    exact hZ (d / c) (u'.injective (by simp [hd, hc, smul_smul, ne]))
  have cancel (X : Mat r ℂ_[p]) : (X.map ι.symm).map ι = X := Matrix.ext fun _ _ => ι.apply_symm_apply _
  refine ⟨(u' Y).map ι.symm, fun c hc => hY (ι c) ?_, fun k hi hj => ⟨?_, ?_⟩⟩
  · rw [← cancel (u' Y), hc]
    simp [Matrix.map_smul']
  · rw [keeps_iff ι, cancel]
    refine hu' k hj hi Y ?_
    obtain rfl | rfl := mem
    exacts [by simp, keeps _ hj]
  · obtain ⟨_, _, periods⟩ := periodsW.conjugate (j + k)
    obtain ⟨X, hX⟩ := u.surjective.exists.1 <| exists_not_keeps_hodgeFiltration_of_weights tate periods hP hH (fun σ σ' hσ' => by
      have := W.rep_conj_eq_map ι fun x => ι.eq_symm_apply.2 ((hP.isLocal σ' hσ').commutes x)
      rw [(hN hσ').2.2] at this
      exact (congrFun this _).symm) (weights _) hj
    refine ⟨X.map ι.symm, ?_⟩
    rw [keeps_iff ι, cancel]
    exact mt (hu k hi hj X) hX

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
