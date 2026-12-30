import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}
variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem tr_map_mul {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M N : Mat n R) :
    ((M.map φ) * (N.map φ)).trace = φ ((M * N).trace) := by
  rw [show M.map φ * N.map φ = (M * N).map φ from (Matrix.map_mul (f := φ)).symm, Matrix.trace, Matrix.trace, map_sum]
  rfl

theorem res1_det {R : Type} [CommRing R] [IsLocalRing R] {M : Mat n R} (h : IsResiduallyTrivial M) : IsUnit M.det := by
  have h0 : (residue R).mapMatrix (M - 1) = 0 := by
    ext i k
    simpa using (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 (h i k))
  have hm : (residue R).mapMatrix M = 1 := by
    rw [map_sub, map_one] at h0
    exact sub_eq_zero.1 h0
  have h1 : residue R M.det = 1 := by
    rw [RingHom.map_det, hm, Matrix.det_one]
  by_contra hu
  have : residue R M.det = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu)
  rw [h1] at this
  exact one_ne_zero this

theorem trace_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M A B : Mat n R) (h : IsUnit (A * B).det) :
    ((M.map φ) * ((A.map φ) * (B.map φ))⁻¹).trace = φ ((M * (A * B)⁻¹).trace) := by
  have hN : ((A.map φ) * (B.map φ))⁻¹ = ((A * B)⁻¹).map φ := by
    rw [show A.map φ * B.map φ = (A * B).map φ from (Matrix.map_mul (f := φ)).symm]
    apply Matrix.inv_eq_left_inv
    rw [show ((A * B)⁻¹).map φ * (A * B).map φ = ((A * B)⁻¹ * (A * B)).map φ from (Matrix.map_mul (f := φ)).symm,
      Matrix.nonsing_inv_mul _ h, Matrix.map_one _ (map_zero φ) (map_one φ)]
  rw [hN, show M.map φ * ((A * B)⁻¹).map φ = (M * (A * B)⁻¹).map φ from (Matrix.map_mul (f := φ)).symm,
    Matrix.trace, Matrix.trace, map_sum]
  rfl

theorem maximalIdeal_quot {R : Type} [CommRing R] [IsLocalRing R] {I : Ideal R} (hI : I ≠ ⊤) [IsLocalRing (R ⧸ I)] :
    maximalIdeal (R ⧸ I) = Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) := by
  have hloc : IsLocalHom (Ideal.Quotient.mk I) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  ext z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff (Ideal.Quotient.mk I) x, ← mem_nonunits_iff, ← mem_maximalIdeal]
  constructor
  · intro hx; exact Ideal.mem_map_of_mem _ hx
  · intro hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    have h1 : x - y ∈ I := Ideal.Quotient.eq.1 hyx.symm
    have h2 := add_mem (le_maximalIdeal hI h1) hy
    rwa [sub_add_cancel] at h2

theorem killed_of_subsingleton {R : Type} [CommRing R] [Subsingleton R] (S : F.Lev) (b : Base F n R) (u : R)
    (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) : Killed S b u f w e :=
  ⟨0, ⟨⊥, Submodule.fg_bot, fun _ => Submodule.zero_mem _, fun _ _ => Filter.Eventually.of_forall fun _ => by
      simp only [Pi.zero_apply, sub_self]; exact Submodule.zero_mem _⟩,
    fun _ _ _ => rfl, fun _ _ => Subsingleton.elim _ _, fun _ => ⟨0, fun _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem isCont_map {R R' T : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] [TopologicalSpace T]
    (φ : R →+* R') [IsLocalHom φ] (hφ : Function.Surjective φ) {h : T → Mat n R} (hh : IsCont R h) :
    IsCont R' fun t => (h t).map φ := by
  obtain ⟨N, hN, hmem, hcl⟩ := hh
  have : RingHomSurjective φ := ⟨hφ⟩
  let Φ : Mat n R →ₛₗ[φ] Mat n R' :=
    { toFun := fun M => M.map φ
      map_add' := fun M M' => Matrix.map_add _ (map_add φ) M M'
      map_smul' := fun r M => by ext i k; simp }
  have hJ1 : ∀ r ∈ Ring.jacobson R, φ r ∈ Ring.jacobson R' := fun r hr => by
    rw [ringJacobson_eq_maximalIdeal] at hr ⊢
    exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hr (isUnit_of_map_unit φ r hu)
  have hJ : ∀ k : ℕ, ∀ r ∈ Ring.jacobson R ^ k, φ r ∈ Ring.jacobson R' ^ k := fun k r hr => by
    have h1 : Ideal.map φ (Ring.jacobson R) ≤ Ring.jacobson R' := Ideal.map_le_iff_le_comap.2 hJ1
    have h2 : φ r ∈ Ideal.map φ (Ring.jacobson R ^ k) := Ideal.mem_map_of_mem _ hr
    rw [Ideal.map_pow] at h2
    exact Ideal.pow_right_mono h1 k h2
  refine ⟨N.map Φ, hN.map Φ, fun t => Submodule.mem_map_of_mem (hmem t), fun k t => (hcl k t).mono fun t' ht' => ?_⟩
  have key : Φ (h t' - h t) ∈ Ring.jacobson R' ^ k • N.map Φ := by
    refine Submodule.smul_induction_on ht' (fun r hr x hx => ?_) (fun a b ha hb => ?_)
    · rw [Φ.map_smulₛₗ]; exact Submodule.smul_mem_smul (hJ k r hr) (Submodule.mem_map_of_mem hx)
    · rw [map_add]; exact add_mem ha hb
  rw [map_sub] at key
  exact key

theorem res1_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Mat n R} (h : IsResiduallyTrivial M) :
    IsResiduallyTrivial (M.map φ) := fun i k hu => by
  apply h i k
  apply isUnit_of_map_unit φ
  simpa [Matrix.sub_apply, Matrix.one_apply, apply_ite φ] using hu

theorem isSol_map {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] (S : F.Lev) {P : Sol F n R}
    (hP : IsSol S P) (φ : R →+* R') [IsLocalHom φ] (hφ : Function.Surjective φ) : IsSol S (P.map φ) := by
  have lift_map : ∀ {G : Type} [Group G] [TopologicalSpace G] {x : G → Mat n R}, IsLift x → IsLift fun g => (x g).map φ :=
    fun {G} _ _ {x} hx => ⟨fun g h => by rw [hx.mul, Matrix.map_mul], isCont_map φ hφ hx.cont, fun g => res1_map φ (hx.res g)⟩
  refine ⟨lift_map hP.rep, fun v => lift_map (hP.comp v), fun g hg => ?_, fun v => ?_, fun v i => ?_, fun v hv => ?_,
    fun v => res1_map φ (hP.j_res v), fun v g => ?_⟩
  · simp only [Sol.map_x, hP.unr g hg, Matrix.map_one _ (map_zero φ) (map_one φ)]
  · have h1 := congrArg φ.mapMatrix (hP.chart v)
    rw [map_add, map_one, map_sum] at h1
    have e : ∀ i : Fin (n + 1), φ.mapMatrix (P.η v i • (P.x (frob v.1) - 1) ^ i.1) =
        φ (P.η v i) • ((P.x (frob v.1)).map φ - 1) ^ i.1 := fun i => by
      rw [show φ.mapMatrix (P.η v i • (P.x (frob v.1) - 1) ^ i.1) =
          φ (P.η v i) • φ.mapMatrix ((P.x (frob v.1) - 1) ^ i.1) by ext; simp, map_pow, map_sub, map_one]
      rfl
    simp only [e] at h1
    exact h1
  · exact fun hu => hP.η_res v i (isUnit_of_map_unit φ _ hu)
  · funext i; simp [Sol.map_η, hP.η_zero v hv]
  · simp only [Sol.map_x, Sol.map_j, Sol.map_c]
    rw [← Matrix.map_mul, ← Matrix.map_mul, hP.frame v g]

theorem finite_residue {E' : PField p} (L : Dom E') {U' : Type} [CommRing U'] [Algebra L U'] [IsLocalRing U']
    (hres : ∀ x : U', ∃ a, ¬ IsUnit (x - algebraMap L U' a)) {I : Ideal U'} (hI : I ≠ ⊤) [IsLocalRing (U' ⧸ I)] :
    Finite (ResidueField (U' ⧸ I)) := by
  have hloc : IsLocalHom (Ideal.Quotient.mk I) := Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  let g : L →+* ResidueField (U' ⧸ I) := (residue (U' ⧸ I)).comp ((Ideal.Quotient.mk I).comp (algebraMap L U'))
  have hg : Function.Surjective g := fun z => by
    obtain ⟨y, rfl⟩ := residue_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hres x
    refine ⟨a, ?_⟩
    show residue _ (Ideal.Quotient.mk I (algebraMap L U' a)) = residue _ (Ideal.Quotient.mk I x)
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
      isUnit_map_iff]
    exact ha
  have hker : maximalIdeal L ≤ RingHom.ker g := by
    have : (RingHom.ker g).IsMaximal := RingHom.ker_isMaximal_of_surjective g hg
    exact le_of_eq (eq_maximalIdeal this).symm
  have : Finite (L ⧸ maximalIdeal L) := L.fin
  exact Finite.of_surjective (Ideal.Quotient.lift (maximalIdeal L) g hker) fun z => by
    obtain ⟨a, rfl⟩ := hg z
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

theorem finite_quot {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] [Finite (ResidueField R)] (N : ℕ) :
    Finite (R ⧸ maximalIdeal R ^ N) := by
  induction N with
  | zero =>
    have : Subsingleton (R ⧸ maximalIdeal R ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; exact Ideal.Quotient.subsingleton_iff.2 rfl
    exact Finite.of_subsingleton
  | succ N ih =>
    let ψ : R ⧸ maximalIdeal R ^ (N + 1) →+* R ⧸ maximalIdeal R ^ N :=
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ N))
    let H : AddSubgroup (R ⧸ maximalIdeal R ^ (N + 1)) := ψ.toAddMonoidHom.ker
    have : Finite ((R ⧸ maximalIdeal R ^ (N + 1)) ⧸ H) :=
      Finite.of_injective (QuotientAddGroup.kerLift ψ.toAddMonoidHom) (QuotientAddGroup.kerLift_injective _)
    obtain ⟨s, hs⟩ : (maximalIdeal R ^ N).FG := IsNoetherian.noetherian _
    have hsm : ∀ x ∈ s, x ∈ maximalIdeal R ^ N := fun x hx => hs ▸ Submodule.subset_span hx
    have hsurj : Function.Surjective (Ideal.Quotient.mk (maximalIdeal R)) := Ideal.Quotient.mk_surjective
    let σ := Function.surjInv hsurj
    have hσ : ∀ c, Ideal.Quotient.mk (maximalIdeal R) (σ c) = c := Function.surjInv_eq hsurj
    have memH : ∀ c : s → R ⧸ maximalIdeal R,
        (∑ x : s, Ideal.Quotient.mk (maximalIdeal R ^ (N + 1)) (σ (c x) * x)) ∈ H := fun c => by
      show ψ _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      show Ideal.Quotient.mk _ (σ (c x) * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (hsm x x.2)
    let Φ : (s → R ⧸ maximalIdeal R) → H := fun c => ⟨_, memH c⟩
    have hΦ : Function.Surjective Φ := by
      rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy : y ∈ maximalIdeal R ^ N := by
        have : ψ (Ideal.Quotient.mk _ y) = 0 := hz
        exact Ideal.Quotient.eq_zero_iff_mem.1 this
      rw [← hs] at hy
      obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hy
      refine ⟨fun x => Ideal.Quotient.mk _ (f x), Subtype.ext ?_⟩
      show ∑ x : s, Ideal.Quotient.mk (maximalIdeal R ^ (N + 1)) (σ (Ideal.Quotient.mk _ (f x)) * x) =
        Ideal.Quotient.mk _ y
      rw [← hf, map_sum, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_eq_mul, Ideal.Quotient.eq, ← sub_mul, pow_succ']
      refine Ideal.mul_mem_mul ?_ (hsm x x.2)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hσ, sub_self]
    have : Finite (R ⧸ maximalIdeal R) := ‹Finite (ResidueField R)›
    have : Finite H := Finite.of_surjective Φ hΦ
    exact Finite.of_addSubgroup_quotient H

end ArtinAllFieldsProofs.SquareZeroLiftDefects
