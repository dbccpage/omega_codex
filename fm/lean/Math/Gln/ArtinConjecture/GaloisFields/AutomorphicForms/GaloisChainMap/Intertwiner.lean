import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.CoordinatePermutation
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section dens
variable {B : Base} (D : Datum B)

abbrev Idx : Type := (D.K →+* ℂ) × Fin D.N × Fin D.N

theorem d0 (P : MvPolynomial (Idx D) ℂ)
    (hP : ∀ γ : Matrix (Fin D.N) (Fin D.N) D.K, MvPolynomial.eval (fun x : Idx D => x.1 (γ x.2.1 x.2.2)) P = 0)
    (z : Idx D → ℂ) : MvPolynomial.eval z P = 0 := by
  let bL := NumberField.canonicalEmbedding.latticeBasis D.K
  let bK := NumberField.integralBasis D.K
  let L : Idx D → MvPolynomial (Module.Free.ChooseBasisIndex ℤ (𝓞 D.K) × Fin D.N × Fin D.N) ℂ :=
    fun x => ∑ i, MvPolynomial.X (i, x.2.1, x.2.2) * MvPolynomial.C (x.1 (bK i))
  let P' := MvPolynomial.bind₁ L P
  have key : ∀ y, MvPolynomial.eval y P' =
      MvPolynomial.eval (fun x : Idx D => ∑ i, y (i, x.2.1, x.2.2) * x.1 (bK i)) P := by
    intro y
    show MvPolynomial.eval₂Hom (RingHom.id ℂ) y (MvPolynomial.bind₁ L P) = _
    rw [MvPolynomial.eval₂Hom_bind₁]
    have hf : (fun i => MvPolynomial.eval₂Hom (RingHom.id ℂ) y (L i)) =
        (fun x : Idx D => ∑ i, y (i, x.2.1, x.2.2) * x.1 (bK i)) := funext fun x => by simp [L]
    rw [hf]; rfl
  have hP' : P' = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P'
      (fun _ => (Finset.range (P'.totalDegree + 1)).image (Nat.cast : ℕ → ℂ))
    · intro i
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree P' i)
    · intro x hx
      choose n hn using fun i => Finset.mem_image.1 (hx i)
      rw [key]
      have := hP (fun a b => ∑ i, ((n (i, a, b) : ℕ) : D.K) * bK i)
      have hf : (fun y : Idx D => ∑ i, x (i, y.2.1, y.2.2) * y.1 (bK i)) =
          (fun y : Idx D => y.1 (∑ i, ((n (i, y.2.1, y.2.2) : ℕ) : D.K) * bK i)) := by
        funext y
        simp only [map_sum, map_mul, map_natCast]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hn _).2]
      rw [hf]; exact this
  have hz : z = fun x : Idx D => ∑ i, (bL.repr (fun ι => z (ι, x.2.1, x.2.2)) i) * x.1 (bK i) := by
    funext x
    have := congrFun (bL.sum_repr (fun ι => z (ι, x.2.1, x.2.2))) x.1
    rw [← this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [NumberField.canonicalEmbedding.latticeBasis_apply]
    rfl
  rw [hz]
  have := key (fun y => bL.repr (fun ι => z (ι, y.2.1, y.2.2)) y.1)
  simp only at this
  rw [← this, hP', map_zero]

end dens
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section israt
variable {B : Base} (D : Datum B)

def matrixEntryCoordinates (m : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : Idx D → ℂ := fun x => (m x.1).val x.2.1 x.2.2

def IsRat (f : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ) : Prop :=
  ∃ (P : MvPolynomial (Idx D) ℂ) (e : ℕ), ∀ m, f m * (∏ ι, (m ι).val.det) ^ e = MvPolynomial.eval (matrixEntryCoordinates D m) P

def genericDetAtEmbedding (ι : D.K →+* ℂ) : MvPolynomial (Idx D) ℂ := (Matrix.of fun a b => MvPolynomial.X (ι, a, b)).det

theorem eval_detPolynomial_eq_det₂ (ι : D.K →+* ℂ) (z : Idx D → ℂ) :
    MvPolynomial.eval z (genericDetAtEmbedding D ι) = (Matrix.of fun a b => z (ι, a, b)).det := by
  unfold genericDetAtEmbedding
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp

def DeterminantProductPolynomial₂ : MvPolynomial (Idx D) ℂ := ∏ ι, genericDetAtEmbedding D ι

theorem eval_determinantProductPolynomial (m : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    MvPolynomial.eval (matrixEntryCoordinates D m) (DeterminantProductPolynomial₂ D) = ∏ ι, (m ι).val.det := by
  simp only [DeterminantProductPolynomial₂, map_prod, eval_detPolynomial_eq_det₂]
  rfl

variable {D}

theorem isRat_const (c : ℂ) : IsRat D (fun _ => c) := ⟨MvPolynomial.C c, 0, fun m => by simp⟩

theorem isRat_entry (ι : D.K →+* ℂ) (a b : Fin D.N) : IsRat D (fun m => (m ι).val a b) :=
  ⟨MvPolynomial.X (ι, a, b), 0, fun m => by simp [matrixEntryCoordinates]⟩

theorem isRat_add {f g : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ} (hf : IsRat D f) (hg : IsRat D g) :
    IsRat D (fun m => f m + g m) := by
  obtain ⟨P, e, hP⟩ := hf
  obtain ⟨Q, e', hQ⟩ := hg
  refine ⟨P * DeterminantProductPolynomial₂ D ^ e' + Q * DeterminantProductPolynomial₂ D ^ e, e + e', fun m => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, eval_determinantProductPolynomial, ← hP, ← hQ]
  ring

theorem isRat_mul {f g : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ} (hf : IsRat D f) (hg : IsRat D g) :
    IsRat D (fun m => f m * g m) := by
  obtain ⟨P, e, hP⟩ := hf
  obtain ⟨Q, e', hQ⟩ := hg
  refine ⟨P * Q, e + e', fun m => ?_⟩
  rw [map_mul, ← hP, ← hQ]
  ring

theorem isRat_sum {α : Type} (s : Finset α) (f : α → ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ)
    (h : ∀ i ∈ s, IsRat D (f i)) : IsRat D (fun m => ∑ i ∈ s, f i m) := by
  induction s using Finset.induction_on with
  | empty => simpa using isRat_const (D := D) 0
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact isRat_add (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isRat_prod {α : Type} (s : Finset α) (f : α → ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ)
    (h : ∀ i ∈ s, IsRat D (f i)) : IsRat D (fun m => ∏ i ∈ s, f i m) := by
  induction s using Finset.induction_on with
  | empty => simpa using isRat_const (D := D) 1
  | insert x s hx ih =>
    simp only [Finset.prod_insert hx]
    exact isRat_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isRat_pow {f : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ} (hf : IsRat D f) (n : ℕ) :
    IsRat D (fun m => f m ^ n) := by
  simpa using isRat_prod (Finset.range n) (fun _ => f) (fun _ _ => hf)

theorem isRat_inv_entry (ι : D.K →+* ℂ) (a b : Fin D.N) : IsRat D (fun m => ((m ι)⁻¹).val a b) := by
  refine ⟨(Matrix.of fun a b => (MvPolynomial.X (ι, a, b) : MvPolynomial (Idx D) ℂ)).adjugate a b *
    ∏ ι' ∈ Finset.univ.erase ι, genericDetAtEmbedding D ι', 1, fun m => ?_⟩
  rw [map_mul, map_prod, pow_one, ← Finset.mul_prod_erase Finset.univ (fun ι' => (m ι').val.det) (Finset.mem_univ ι)]
  have hM : (MvPolynomial.eval (matrixEntryCoordinates D m)).mapMatrix (Matrix.of fun a b => (MvPolynomial.X (ι, a, b) : MvPolynomial (Idx D) ℂ)) =
      (m ι).val := by
    ext a b; simp [matrixEntryCoordinates]
  have hadj : MvPolynomial.eval (matrixEntryCoordinates D m) ((Matrix.of fun a b => (MvPolynomial.X (ι, a, b) : MvPolynomial (Idx D) ℂ)).adjugate a b) =
      (m ι).val.adjugate a b := by
    have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval (matrixEntryCoordinates D m))
      (Matrix.of fun a b => (MvPolynomial.X (ι, a, b) : MvPolynomial (Idx D) ℂ))) a) b
    rw [hM] at this
    exact this
  have hprod : ∏ ι' ∈ Finset.univ.erase ι, MvPolynomial.eval (matrixEntryCoordinates D m) (genericDetAtEmbedding D ι') =
      ∏ ι' ∈ Finset.univ.erase ι, (m ι').val.det := by
    refine Finset.prod_congr rfl fun ι' _ => ?_
    rw [eval_detPolynomial_eq_det₂]; rfl
  beta_reduce
  rw [hadj, hprod, Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [mul_comm, ← mul_assoc, Ring.mul_inverse_cancel _ (Matrix.isUnits_det_units (m ι)), one_mul]

theorem isRat_det (M : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ)
    (h : ∀ a b, IsRat D (fun m => M m a b)) : IsRat D (fun m => (M m).det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact isRat_sum _ _ fun σ _ => isRat_mul (isRat_const _) (isRat_prod _ _ fun i _ => h _ _)

theorem isRat_eval (c : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → Idx D → ℂ) (hc : ∀ x, IsRat D (fun m => c m x))
    (P : MvPolynomial (Idx D) ℂ) : IsRat D (fun m => MvPolynomial.eval (c m) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isRat_const (D := D) a
  | add p q hp hq => simpa using isRat_add hp hq
  | mul_X p x hp => simpa using isRat_mul hp (hc x)

theorem isRat_zero {f : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ℂ} (hf : IsRat D f)
    (h0 : ∀ γ : GL (Fin D.N) D.K, f (fun ι => Matrix.GeneralLinearGroup.map ι γ) = 0)
    (m : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : f m = 0 := by
  obtain ⟨P, e, hP⟩ := hf
  have hd : ∀ m' : (D.K →+* ℂ) → GL (Fin D.N) ℂ, (∏ ι, (m' ι).val.det) ≠ 0 :=
    fun m' => Finset.prod_ne_zero_iff.2 fun ι _ => (Matrix.isUnits_det_units (m' ι)).ne_zero
  have hQ := d0 D (P * DeterminantProductPolynomial₂ D) (fun γ' => ?_) (matrixEntryCoordinates D m)
  · rw [map_mul, eval_determinantProductPolynomial, ← hP] at hQ
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hQ).resolve_right (hd m))).resolve_right (pow_ne_zero _ (hd m))
  by_cases hdet : γ'.det = 0
  · obtain ⟨ι0⟩ : Nonempty (D.K →+* ℂ) := by
      rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]; exact Module.finrank_pos
    rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    unfold DeterminantProductPolynomial₂
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ι0) ?_
    rw [eval_detPolynomial_eq_det₂]
    have : (Matrix.of fun a b => ι0 (γ' a b)) = ι0.mapMatrix γ' := by ext; rfl
    rw [this, ← RingHom.map_det, hdet, map_zero]
  · let γ : GL (Fin D.N) D.K := Matrix.nonsingInvUnit γ' (isUnit_iff_ne_zero.2 hdet)
    have hc : (fun x : Idx D => x.1 (γ' x.2.1 x.2.2)) = matrixEntryCoordinates D (fun ι => Matrix.GeneralLinearGroup.map ι γ) := rfl
    rw [map_mul, hc, ← hP, h0 γ, zero_mul, zero_mul]

theorem det_inv_gl (k : GL (Fin D.N) ℂ) : ((k⁻¹).val.det) = (k.val.det)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]

theorem isRat_rho {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (hext : ∀ v : V, ∀ ℓ : Module.Dual ℂ V, ∃ P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ, ∃ m : ℕ,
      ∀ k, ℓ (ρi k v) = MvPolynomial.eval (fun x => ((k x.1 : Matrix (Fin D.N) (Fin D.N) ℂ) x.2.1 x.2.2)) P /
        ∏ ι, ((k ι : Matrix (Fin D.N) (Fin D.N) ℂ).det) ^ m)
    (s : ((D.K →+* ℂ) → GL (Fin D.N) ℂ) → ((D.K →+* ℂ) → GL (Fin D.N) ℂ))
    (hs1 : ∀ ι a b, IsRat D (fun m => (s m ι).val a b)) (hs2 : ∀ ι a b, IsRat D (fun m => ((s m ι)⁻¹).val a b))
    (v : V) (ℓ : Module.Dual ℂ V) : IsRat D (fun m => ℓ (ρi (s m) v)) := by
  obtain ⟨P, e, hP⟩ := hext v ℓ
  have : (fun m => ℓ (ρi (s m) v)) = fun m => MvPolynomial.eval (fun x : Idx D => (s m x.1).val x.2.1 x.2.2) P *
      ∏ ι, ((s m ι)⁻¹).val.det ^ e := by
    funext m
    rw [hP (s m), div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun ι _ => ?_
    rw [det_inv_gl, inv_pow]
  rw [this]
  exact isRat_mul (isRat_eval _ (fun x => hs1 x.1 x.2.1 x.2.2) P)
    (isRat_prod _ _ fun ι _ => isRat_pow (isRat_det _ fun a b => hs2 ι a b) e)

end israt
end ArtinGaloisProofs.GaloisConjugateCochains


namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section jrho
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ)

def inverseTransposeOffCMType (m : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ :=
  fun ι => if Phi D j ι then m ι else inverseTransposeHom₄ (m ι)

theorem inverseTransposeOffCMType_involutive (m : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : inverseTransposeOffCMType j (inverseTransposeOffCMType j m) = m := by
  funext ι; unfold inverseTransposeOffCMType; split_ifs
  · rfl
  · exact invTransposeGL_invTransposeGL _

theorem isRat_tau_entry (π : (D.K →+* ℂ) → (D.K →+* ℂ)) (ι : D.K →+* ℂ) (a b : Fin D.N) :
    IsRat D (fun m => (inverseTransposeOffCMType j m (π ι)).val a b) := by
  unfold inverseTransposeOffCMType
  by_cases h : Phi D j (π ι)
  · simp only [h, if_true]; exact isRat_entry _ _ _
  · simp only [h, if_false, invTransposeGL_val]; exact isRat_inv_entry _ _ _

theorem isRat_tau_inv (π : (D.K →+* ℂ) → (D.K →+* ℂ)) (ι : D.K →+* ℂ) (a b : Fin D.N) :
    IsRat D (fun m => ((inverseTransposeOffCMType j m (π ι))⁻¹).val a b) := by
  unfold inverseTransposeOffCMType
  by_cases h : Phi D j (π ι)
  · simp only [h, if_true]; exact isRat_inv_entry _ _ _
  · simp only [h, if_false, ← map_inv, invTransposeGL_val, inv_inv]; exact isRat_entry _ _ _

variable {U : Subgroup (FiniteAdelicGL₁₁ D)} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {g : DworkFamily.St.AbsGaloisRat} {α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K}
  {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D} {J : V →ₗ[ℂ] V} {ψ : Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
  {gK : D.K →+* D.K}

theorem alpha_eq (hdat : IsGamDat D U σ g α Ah J ψ) (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb))
    (γ : GL (Fin D.N) D.K) :
    α γ = if g ∈ DworkFamily.St.Gal B.E then Matrix.GeneralLinearGroup.map gK γ
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map gK γ) := by
  have hα := hdat.1.2
  by_cases hg : g ∈ DworkFamily.St.Gal B.E
  · rw [if_pos hg]
    refine Units.ext (Matrix.ext fun p q => Subtype.ext ?_)
    have := hα γ p q
    rw [if_pos hg] at this
    rw [this]
    exact (hgK _).symm
  · rw [if_neg hg]
    have h2 : inverseTransposeHom₄ (α γ) = Matrix.GeneralLinearGroup.map gK γ := by
      refine Units.ext (Matrix.ext fun p q => Subtype.ext ?_)
      have := hα γ p q
      rw [if_neg hg] at this
      rw [invTransposeGL_val]
      exact this.trans (hgK _).symm
    rw [← h2, invTransposeGL_invTransposeGL]

theorem map_map_gl (ι : D.K →+* ℂ) (γ : GL (Fin D.N) D.K) :
    Matrix.GeneralLinearGroup.map ι (Matrix.GeneralLinearGroup.map gK γ) =
      Matrix.GeneralLinearGroup.map (ι.comp gK) γ := Units.ext rfl

theorem sig_alpha {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hext : IsArchimedeanExtension D j σ ρi)
    (hdat : IsGamDat D U σ g α Ah J ψ) (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb))
    (γ : GL (Fin D.N) D.K) :
    σ (α γ) = ρi (fun ι => inverseTransposeOffCMType j (fun ι' => Matrix.GeneralLinearGroup.map ι' γ) (ι.comp gK)) := by
  rw [hext.1 (α γ), alpha_eq hdat hgK]
  congr 1
  funext ι
  have hφ := cmType_comp_galois_iff D j g gK hgK ι
  unfold inverseTransposeOffCMType
  by_cases hg : g ∈ DworkFamily.St.Gal B.E
  · simp only [if_pos hg, map_map_gl]
    by_cases hi : Phi D j ι
    · rw [if_pos hi, if_pos (hφ.2 (iff_of_true hi hg))]
    · rw [if_neg hi, if_neg (fun h' => hi ((hφ.1 h').2 hg))]
  · simp only [if_neg hg, ← invTransposeGL_map, map_map_gl]
    by_cases hi : Phi D j ι
    · rw [if_pos hi, if_neg (fun h' => hg ((hφ.1 h').1 hi))]
    · rw [if_neg hi, if_pos (hφ.2 (iff_of_false hi hg)), invTransposeGL_invTransposeGL]

theorem J_rho {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hext : IsArchimedeanExtension D j σ ρi)
    (hdat : IsGamDat D U σ g α Ah J ψ) (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb))
    (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (w : V) :
    J (ρi (fun ι => k (ι.comp gK)) w) = ρi k (J w) := by
  have key : ∀ m, J (ρi (fun ι => inverseTransposeOffCMType j m (ι.comp gK)) w) = ρi (inverseTransposeOffCMType j m) (J w) := by
    intro m
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun ℓ => ?_)
    rw [map_sub]
    have hr : IsRat D (fun m => (ℓ.comp J) (ρi (fun ι => inverseTransposeOffCMType j m (ι.comp gK)) w) +
        (-1) * ℓ (ρi (inverseTransposeOffCMType j m) (J w))) :=
      isRat_add (isRat_rho ρi hext.2 (fun m ι => inverseTransposeOffCMType j m (ι.comp gK))
          (fun ι a b => isRat_tau_entry j (fun ι => ι.comp gK) ι a b)
          (fun ι a b => isRat_tau_inv j (fun ι => ι.comp gK) ι a b) w (ℓ.comp J))
        (isRat_mul (isRat_const (-1)) (isRat_rho ρi hext.2 (fun m ι => inverseTransposeOffCMType j m ι)
          (fun ι a b => isRat_tau_entry j id ι a b) (fun ι a b => isRat_tau_inv j id ι a b) (J w) ℓ))
    have := isRat_zero hr (fun γ => ?_) m
    · simp only [LinearMap.comp_apply] at this
      linear_combination this
    · simp only [LinearMap.comp_apply]
      rw [← sig_alpha j hext hdat hgK, hdat.2.2.2.2.2.1]
      have h1 : σ γ = ρi (inverseTransposeOffCMType j (fun ι' => Matrix.GeneralLinearGroup.map ι' γ)) := hext.1 γ
      rw [h1]; ring
  have := key (inverseTransposeOffCMType j k)
  rwa [inverseTransposeOffCMType_involutive] at this

end jrho
end ArtinGaloisProofs.GaloisConjugateCochains
