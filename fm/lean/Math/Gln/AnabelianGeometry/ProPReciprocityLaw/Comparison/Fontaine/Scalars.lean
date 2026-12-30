import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.PeriodSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Germs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open TensorProduct ProP.Count

section general
variable {K C B : Type} [Field K] [Field C] [Algebra K C] [CommRing B] [Algebra K B]

def extendPoint (θ : B →ₐ[K] C) : C ⊗[K] B →ₐ[C] C :=
  Algebra.TensorProduct.lift (AlgHom.id C C) θ fun _ _ => .all _ _

@[simp] theorem extendPoint_tmul (θ : B →ₐ[K] C) (c : C) (b : B) :
    extendPoint θ (c ⊗ₜ b) = c * θ b := rfl

theorem mem_ker_pow_of_tmul [CharZero K] {θ : B →ₐ[K] C} (hθ : Function.Surjective θ) {m : ℕ} {b : B}
    (h : 1 ⊗ₜ b ∈ RingHom.ker (extendPoint θ) ^ (m + 1)) : b ∈ RingHom.ker θ ^ (m + 1) := by
  have : Algebra.FormallySmooth K C := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K C
    have := hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  set I := RingHom.ker θ ^ (m + 1)
  let q : B ⧸ I →ₐ[K] C := Ideal.Quotient.liftₐ I θ fun _ ha => Ideal.pow_le_self m.succ_ne_zero ha
  have hq : Function.Surjective q := fun c => let ⟨b, hb⟩ := hθ c; ⟨Ideal.Quotient.mk I b, hb⟩
  have nil : RingHom.ker q ^ (m + 1) = ⊥ := by
    have : RingHom.ker q ≤ (RingHom.ker θ).map (Ideal.Quotient.mk I) := fun x hx => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ hx
    refine le_bot_iff.1 ((Ideal.pow_right_mono this _).trans ?_)
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
  obtain ⟨s, hs⟩ : ∃ s : C →ₐ[K] B ⧸ I, ∀ c, q (s c) = c :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (.id K C) q hq ⟨_, nil⟩⟩
  let φ := Algebra.TensorProduct.productMap s (Ideal.Quotient.mkₐ K I)
  have hφ (x) : q (φ x) = extendPoint θ x := by
    induction x with
    | tmul c b => exact (map_mul q _ _).trans (congrArg (· * θ b) (hs c))
    | add x y hx hy => simp [hx, hy]
  have le : (RingHom.ker (extendPoint θ)).map φ ≤ RingHom.ker q :=
    Ideal.map_le_iff_le_comap.2 fun x hx => (hφ x).trans hx
  have := Ideal.pow_right_mono le (m + 1) (Ideal.map_pow φ _ _ ▸ Ideal.mem_map_of_mem φ h)
  simpa [nil, φ, Ideal.Quotient.eq_zero_iff_mem] using this

theorem exists_eq_smul_tmul {J : Type} {s : Set J} {φ : J → B →ₐ[K] B} {χ : J → K} {t : B}
    (h : ∀ b, (∀ j ∈ s, φ j b = χ j • b) → ∃ c : K, b = c • t) {x : C ⊗[K] B}
    (hx : ∀ j ∈ s, Algebra.TensorProduct.map (.id C C) (φ j) x = χ j • x) :
    ∃ c : C, x = c • 1 ⊗ₜ t := by
  classical
  let v := Module.Basis.ofVectorSpace K C
  let e := equivFinsuppOfBasisLeft (N := B) v
  have key (j i x) : e (Algebra.TensorProduct.map (.id C C) (φ j) x) i = φ j (e x i) := by
    induction x with
    | tmul c b => simp [e]
    | add x y hx hy => simp [hx, hy]
  choose c hc using fun i => h (e x i) fun j hj => by rw [← key, hx j hj, map_smul]; rfl
  refine ⟨∑ i ∈ (e x).support, c i • v i, (e.symm_apply_apply x).symm.trans ?_⟩
  rw [equivFinsuppOfBasisLeft_symm_apply, smul_tmul', smul_eq_mul, mul_one, sum_tmul]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i, smul_tmul]

theorem isRegular_one_tmul {t : B} (h : IsRegular t) : IsRegular ((1 : C) ⊗ₜ[K] t) := by
  have key (x : C ⊗[K] B) : (LinearMap.mulLeft K t).lTensor C x = 1 ⊗ₜ t * x := by
    induction x with
    | tmul c b => simp
    | add x y hx hy => simp [hx, hy, mul_add]
  refine isLeftRegular_iff_isRegular.1 fun x y e => ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft K t) h.1
    (by rwa [key, key])

end general

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (K : IntermediateField ℚ_[p] ℂ_[p])

def transfer : (ℂ ≃+* ℂ) →* (ℂ_[p] ≃+* ℂ_[p]) :=
  .mk' (fun σ => ι.symm.trans (σ.trans ι)) fun _ _ => by ext; simp

theorem transfer_apply (σ : ℂ ≃+* ℂ) (x : ℂ_[p]) : transfer ι σ x = ι (σ (ι.symm x)) := rfl

theorem transfer_surjective : Function.Surjective (transfer ι) := fun σ =>
  ⟨ι.trans (σ.trans ι.symm), by ext; simp [transfer_apply]⟩

def galoisGroup : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | IsLocal ι σ ∧ ∀ x, ι x ∈ K → σ x = x}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' h k := ⟨h.1.mul k.1, fun x hx => by simp [h.2 x hx, k.2 x hx]⟩
  inv_mem' {σ} h := ⟨h.1.inv, fun x hx => σ.symm_apply_eq.2 (h.2 x hx).symm⟩

def residueMonoid : Submonoid (ℂ_[p] ≃+* ℂ_[p]) where
  carrier := {σ | FixesResidues K σ}
  one_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  mul_mem' {σ τ} h k := ⟨fun x => (h.1 _).trans (k.1 x), fun x hx => by
    rw [show (σ * τ) x - x = σ (τ x - x) + (σ x - x) by simp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((h.1 _).trans_lt (k.2 x hx)) (h.2 x hx))⟩

variable {ι K} {σ τ : ℂ ≃+* ℂ}

theorem fixes_transfer : Fixes K (transfer ι σ) ↔ σ ∈ galoisGroup ι K :=
  and_congr (by rw [ι.surjective.forall]; simp [transfer_apply, IsLocal])
    (by rw [ι.surjective.forall]; simp [transfer_apply])

theorem fixesResidues_transfer (h : IsInertial ι τ) : FixesResidues K (transfer ι τ) :=
  ⟨fun x => by simpa [transfer_apply] using h.1 (ι.symm x), fun x hx => by
    simpa [transfer_apply] using h.2 (ι.symm x) (by simpa using hx.2)⟩

theorem apply_mem_of_isLocal [Normal ℚ_[p] K] (h : IsLocal ι τ) {x : ℂ} (hx : ι x ∈ K) :
    ι (τ x) ∈ K := by
  let φ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] := ⟨(transfer ι τ).toRingHom, h.commutes⟩
  have e : (φ.restrictNormal K ⟨_, hx⟩ : ℂ_[p]) = ι (τ (ι.symm (ι x))) :=
    φ.restrictNormal_commutes K ⟨_, hx⟩
  rw [ι.symm_apply_apply] at e
  exact e ▸ Subtype.property _

theorem conj_mem_galoisGroup [Normal ℚ_[p] K] (h : IsLocal ι τ) (hσ : σ ∈ galoisGroup ι K) (i : ℕ) :
    (τ ^ i)⁻¹ * σ * τ ^ i ∈ galoisGroup ι K := by
  have hi : IsLocal ι (τ ^ i) := by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact pow_succ τ i ▸ ih.mul h
  exact ⟨(hi.inv.mul hσ.1).mul hi, fun x hx =>
    (τ ^ i).symm_apply_eq.2 (hσ.2 _ (apply_mem_of_isLocal hi hx))⟩

theorem galoisGroup_mem_decomposition [FiniteDimensional ℚ_[p] K] :
    (galoisGroup ι K : Set (ℂ ≃+* ℂ)) ∈ decomposition ι := by
  let v := Module.finBasis ℚ_[p] K
  have : ∀ᶠ σ in fixing {c | IsAlgebraic ℚ_[p] (ι c)}, ∀ i, σ (ι.symm (v i)) = ι.symm (v i) :=
    Filter.eventually_all.2 fun i => eventually_fixes <| by
      simpa using (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) (v i)).algHom K.val
  refine Filter.mem_inf_of_inter (Filter.mem_principal_self _) this fun σ ⟨h, hv⟩ => ⟨h, fun x hx => ?_⟩
  let φ : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] := ⟨(transfer ι σ).toRingHom, IsLocal.commutes h⟩
  have e : (φ.comp K.val).toLinearMap = K.val.toLinearMap :=
    v.ext fun i => (congrArg ι (hv i)).trans (ι.apply_symm_apply _)
  have e : ι (σ (ι.symm (ι x))) = ι x := congr($e ⟨_, hx⟩)
  simpa using e

theorem exists_galoisGroup_subset {N : Set (ℂ ≃+* ℂ)} (h : N ∈ decomposition ι) :
    ∃ L : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] L ∧
      ∀ K ≥ L, (galoisGroup ι K : Set (ℂ ≃+* ℂ)) ⊆ N := by
  rw [decomposition, inf_comm, Filter.mem_inf_principal, fixing] at h
  obtain ⟨T, fin, alg, hT⟩ := Filter.mem_biInf_principal.1 h
  have := (fin.image ι).to_subtype
  refine ⟨.adjoin ℚ_[p] (ι '' T), IntermediateField.finiteDimensional_adjoin ?_, fun K le σ hσ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (alg x hx).isIntegral
  · exact hT (Set.mem_iInter₂.2 fun x hx =>
      hσ.2 x (le (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩))) hσ.1

variable {ε : ℕ → ℂ_[p]} (P : PeriodRing K ε)

theorem θ_surjective : Function.Surjective P.θ := fun x => by
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖x‖
  have pos := (norm_nonneg x).trans_lt hc
  obtain ⟨a, -, ha⟩ := P.exists_lift (c⁻¹ • x) (by rw [norm_smul, norm_inv, inv_mul_le_one₀ pos]; exact hc.le)
  exact ⟨algebraMap ℚ_[p] K c • a, by
    rw [map_smul, ha, algebraMap_smul, smul_inv_smul₀ (norm_pos_iff.1 pos)]⟩

def periodAlgebra [Normal ℚ_[p] K] (h : IsInertial ι τ) :
    PeriodAlgebra p (galoisGroup ι K) τ (ℂ_[p] ⊗[K] P.B) where
  θ := extendPoint P.θ
  gal σ := Algebra.TensorProduct.map (.id ℂ_[p] ℂ_[p]) (P.gal (transfer ι σ))
  t := 1 ⊗ₜ P.t
  χ := (Units.map ((algebraMap K ℂ_[p]).comp (ofInt K)).toMonoidHom).comp
    ((cyclotomicCharacter ℂ_[p] p).comp (transfer ι))
  G := (residueMonoid K).comap (transfer ι)
  mem := fixesResidues_transfer h
  mem_of_mem σ hσ := ⟨(fixes_transfer.2 hσ).1, fun x hx => by simp [(fixes_transfer.2 hσ).2 x hx.1]⟩
  conj_mem _ := conj_mem_galoisGroup h.1
  gal_mul σ hσ σ' hσ' x := by
    induction x with
    | tmul c b => simp [P.gal_mul _ _ hσ hσ']
    | add x y hx hy => simp only [map_add, hx, hy]
  gal_t σ hσ := by
    rw [Algebra.TensorProduct.map_tmul, P.gal_t _ hσ, tmul_smul]
    exact (algebraMap_smul ℂ_[p] _ _).symm
  isRegular_t := isRegular_one_tmul P.isRegular_t
  sq_notMem k := P.pow_notMem 2 (mem_ker_pow_of_tmul (θ_surjective P) (by simpa using k))
  eq_smul_sq x hx := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    refine exists_eq_smul_tmul (s := {σ | Fixes K σ}) (P.eq_smul_pow 2) fun σ hσ => ?_
    obtain ⟨σ, rfl⟩ := transfer_surjective ι σ
    exact hx σ (fixes_transfer.1 hσ)

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
