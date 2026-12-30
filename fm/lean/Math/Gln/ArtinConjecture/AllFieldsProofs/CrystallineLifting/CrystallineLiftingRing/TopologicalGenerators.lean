import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.FiniteQuotients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

section Gen
variable {E : PField p} [FiniteDimensional ℚ_[p] E]

def finiteLocalCNLOfIntegers (A : Type) [CommRing A] [IsLocalRing A] [Finite A] [Algebra (LocalLiftingRing.OE E) A]
    (lam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A)
    (res : ∀ a : A, ∃ o : LocalLiftingRing.OE E, a - algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  let f : IntegerSubring₂ E →+* A := (algebraMap (LocalLiftingRing.OE E) A).comp (integersRingEquiv₂ E).toRingHom
  have hf : f.Finite := by
    letI := f.toAlgebra
    exact (Module.Finite.of_finite : Module.Finite (IntegerSubring₂ E) A)
  have h : CA.IsCNL A := CA.isCNL_of_finite_of_isLocalRing f hf
  @LocalLiftingRing.CompleteNoetherianLocalAlgebra.mk p _ E A _ _ h.isNoetherianRing _ h.isAdicComplete lam res

theorem gen_resFin (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : Finite (IsLocalRing.ResidueField R.R) := by
  let f : IntegerSubring₂ E →+* R.R := (algebraMap (LocalLiftingRing.OE E) R.R).comp (integersRingEquiv₂ E).toRingHom
  haveI : IsLocalHom f := ⟨fun a ha => by
    by_contra h
    have hl : ‖(a : PadicAlgCl p)‖ < 1 := IntegerSubring₂.not_isUnit.1 h
    have hm : algebraMap (LocalLiftingRing.OE E) R.R (integersRingEquiv₂ E a) ∈ IsLocalRing.maximalIdeal R.R := R.lam _ (by simpa using hl)
    exact (IsLocalRing.mem_maximalIdeal _).1 hm ha⟩
  refine Finite.of_surjective (IsLocalRing.ResidueField.map f) fun y => ?_
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨o, ho⟩ := R.res r
  refine ⟨IsLocalRing.residue _ ((integersRingEquiv₂ E).symm o), ?_⟩
  rw [IsLocalRing.ResidueField.map_residue]
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq]
  have : f ((integersRingEquiv₂ E).symm o) = algebraMap (LocalLiftingRing.OE E) R.R o := by
    simp [f]
  rw [this, ← neg_mem_iff, neg_sub]
  exact ho
theorem gen_univ {n : ℕ} {H : Subgroup CharactersWithLocalConditions.G} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep n R.R}
    (hu : LocalLiftingRing.IsUniv E H (fun _ => 1) R ρ) (A : Type) [CommRing A] [IsLocalRing A] [Finite A] [Algebra (LocalLiftingRing.OE E) A]
    (lam : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A)
    (res : ∀ a : A, ∃ o : LocalLiftingRing.OE E, a - algebraMap (LocalLiftingRing.OE E) A o ∈ IsLocalRing.maximalIdeal A)
    (σ : AutomorphyLiftingStatement.Rep n A) (hσ : LocalLiftingRing.IsLift E H (fun _ => 1) (IsLocalRing.maximalIdeal A) σ) :
    ∃! f : R.R →ₐ[LocalLiftingRing.OE E] A, ∀ g ∈ H, LocalLiftingRing.push (f : R.R →+* A) ρ g = σ g :=
  hu.2 (finiteLocalCNLOfIntegers A lam res) σ hσ
end Gen

theorem gen_R {E : PField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {H : Subgroup CharactersWithLocalConditions.G} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}
    {ρ : AutomorphyLiftingStatement.Rep n R.R} (hu : LocalLiftingRing.IsUniv E H (fun _ => 1) R ρ) (r : R.R) (m : ℕ) :
    ∃ q ∈ Algebra.adjoin (LocalLiftingRing.OE E) {c : R.R | ∃ g ∈ H, ∃ i l, c = (ρ g : Matrix (Fin n) (Fin n) R.R) i l},
      r - q ∈ IsLocalRing.maximalIdeal R.R ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, zero_mem _, by simp⟩
  have hMmax := IsLocalRing.maximalIdeal.isMaximal R.R
  have hMt : IsLocalRing.maximalIdeal R.R ^ m ≠ ⊤ := fun e =>
    hMmax.ne_top (top_le_iff.1 (e ▸ Ideal.pow_le_self hm.ne'))
  haveI : Nontrivial (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := Ideal.Quotient.nontrivial_iff.2 hMt
  haveI : IsLocalRing (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI : Finite (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := by
    haveI := gen_resFin R; exact quot_finite R.R m
  let π : R.R →+* (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := Ideal.Quotient.mk _
  have hπM : ∀ x ∈ IsLocalRing.maximalIdeal R.R,
      π x ∈ IsLocalRing.maximalIdeal (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := fun x hx => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)
    have h1 : π (x * y) = π 1 := by
      rw [map_mul, map_one]; show π x * Ideal.Quotient.mk _ y = 1; rw [hy, ← hu]; exact u.mul_inv
    have h2 : x * y - 1 ∈ IsLocalRing.maximalIdeal R.R := Ideal.pow_le_self hm.ne' (Ideal.Quotient.eq.1 h1)
    have h3 : (1 : R.R) ∈ IsLocalRing.maximalIdeal R.R := by
      have := sub_mem (Ideal.mul_mem_right y _ hx) h2
      simpa using this
    exact hMmax.ne_top ((Ideal.eq_top_iff_one _).2 h3)
  have lamA : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) o ∈
      IsLocalRing.maximalIdeal (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := fun o ho => hπM _ (R.lam o ho)
  have resA : ∀ a : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m, ∃ o : LocalLiftingRing.OE E,
      a - algebraMap (LocalLiftingRing.OE E) (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) o ∈
        IsLocalRing.maximalIdeal (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := fun a => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨o, ho⟩ := R.res r
    exact ⟨o, by have := hπM _ ho; rwa [map_sub] at this⟩
  let X : Set R.R := {c | ∃ g ∈ H, ∃ i l, c = (ρ g : Matrix (Fin n) (Fin n) R.R) i l}
  let S : Subalgebra (LocalLiftingRing.OE E) (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) :=
    (Algebra.adjoin (LocalLiftingRing.OE E) X).map (Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) (IsLocalRing.maximalIdeal R.R ^ m))
  have memS : ∀ x ∈ Algebra.adjoin (LocalLiftingRing.OE E) X, π x ∈ S := fun x hx => Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have unitS : ∀ s : S, IsUnit (s : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) → IsUnit s := fun s hs => by
    have hinj : Function.Injective (fun t : S => s * t) := fun t t' h => by
      have : (s : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) * t = s * t' := congrArg Subtype.val h
      exact Subtype.ext (hs.mul_left_cancel this)
    obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 hinj 1
    exact ⟨⟨s, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  haveI : Nontrivial S := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  haveI : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun s => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (s : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) with h | h
    · exact .inl (unitS s h)
    · exact .inr (unitS (1 - s) (by simpa using h))
  have nonS : ∀ s : S, (s : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) ∈
      IsLocalRing.maximalIdeal (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) → s ∈ IsLocalRing.maximalIdeal S :=
    fun s hs => (IsLocalRing.mem_maximalIdeal _).2 fun hu' =>
      (IsLocalRing.mem_maximalIdeal _).1 hs (hu'.map S.val)
  have lamS : ∀ o : LocalLiftingRing.OE E, ‖(o : PadicAlgCl p)‖ < 1 → algebraMap (LocalLiftingRing.OE E) S o ∈ IsLocalRing.maximalIdeal S :=
    fun o ho => nonS _ (lamA o ho)
  have resS : ∀ s : S, ∃ o : LocalLiftingRing.OE E, s - algebraMap (LocalLiftingRing.OE E) S o ∈ IsLocalRing.maximalIdeal S := fun s => by
    obtain ⟨o, ho⟩ := resA s
    exact ⟨o, nonS _ ho⟩
  have hρ1 : ρ 1 = 1 := by
    have h := hu.1.hom 1 H.one_mem 1 H.one_mem
    rw [mul_one] at h
    have := congrArg (· * (ρ 1)⁻¹) h
    simpa using this.symm
  let σA : AutomorphyLiftingStatement.Rep n (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := LocalLiftingRing.push π ρ
  have σA_apply : ∀ g i l, (σA g : Matrix (Fin n) (Fin n) (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) i l =
      π ((ρ g : Matrix (Fin n) (Fin n) R.R) i l) := fun g i l => rfl
  have one_map : ∀ i l : Fin n, (1 : Matrix (Fin n) (Fin n) (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) i l =
      π ((1 : Matrix (Fin n) (Fin n) R.R) i l) := fun i l => by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have subA : ∀ g, ∀ i l, ((σA g : Matrix (Fin n) (Fin n) (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) - 1) i l =
      π (((ρ g : Matrix (Fin n) (Fin n) R.R) - 1) i l) := fun g i l => by
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, σA_apply, one_map]
  have hA : LocalLiftingRing.IsLift E H (fun _ => 1) (IsLocalRing.maximalIdeal (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) σA :=
    { hom := fun a ha b hb => by simp only [σA, LocalLiftingRing.push]; rw [hu.1.hom a ha b hb, map_mul]
      cont := fun N => by
        obtain ⟨U, hU, hUc⟩ := hu.1.cont m
        refine ⟨U, hU, fun g hg hgH i l => ?_⟩
        rw [subA, Ideal.Quotient.eq_zero_iff_mem.2 (hUc g hg hgH i l)]
        exact zero_mem _
      red := fun g hg i l => by
        obtain ⟨o, ho, hrs⟩ := hu.1.red g hg i l
        refine ⟨o, ?_, hrs⟩
        have := hπM _ ho
        rw [map_sub] at this
        rwa [σA_apply] }
  let valS : S →+* (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := S.val.toRingHom
  have hinj : Function.Injective (fun M : Matrix (Fin n) (Fin n) S => M.map valS) :=
    Matrix.map_injective (f := ⇑valS) Subtype.val_injective
  let ent : ∀ g ∈ H, Matrix (Fin n) (Fin n) S := fun g hg i l =>
    ⟨π ((ρ g : Matrix (Fin n) (Fin n) R.R) i l), memS _ (Algebra.subset_adjoin ⟨g, hg, i, l, rfl⟩)⟩
  have ent_map : ∀ g (hg : g ∈ H), (ent g hg).map valS = (ρ g : Matrix (Fin n) (Fin n) R.R).map π :=
    fun g hg => rfl
  have entmul : ∀ g (hg : g ∈ H) g' (hg' : g' ∈ H), ent g hg * ent g' hg' = ent (g * g') (mul_mem hg hg') :=
    fun g hg g' hg' => hinj (by
      show (ent g hg * ent g' hg').map valS = (ent (g * g') (mul_mem hg hg')).map valS
      rw [Matrix.map_mul, ent_map g hg, ent_map g' hg', ent_map _ (mul_mem hg hg'), ← Matrix.map_mul, ← Units.val_mul,
        hu.1.hom g hg g' hg'])
  have entone : ∀ g (hg : g ∈ H), g = 1 → ent g hg = 1 := by
    rintro g hg rfl
    refine hinj ?_
    show (ent 1 hg).map valS = (1 : Matrix (Fin n) (Fin n) S).map valS
    rw [ent_map 1 hg, hρ1, Units.val_one, Matrix.map_one _ (map_zero π) (map_one π),
      Matrix.map_one _ (map_zero valS) (map_one valS)]
  let σS : AutomorphyLiftingStatement.Rep n S := fun g => if hg : g ∈ H then
    ⟨ent g hg, ent g⁻¹ (inv_mem hg), (entmul g hg g⁻¹ (inv_mem hg)).trans (entone _ (mul_mem hg (inv_mem hg)) (mul_inv_cancel g)),
      (entmul g⁻¹ (inv_mem hg) g hg).trans (entone _ (mul_mem (inv_mem hg) hg) (inv_mul_cancel g))⟩ else 1
  have σS_coe : ∀ g (hg : g ∈ H), (σS g : Matrix (Fin n) (Fin n) S) = ent g hg := fun g hg => by
    simp only [σS, dif_pos hg]
  have σS_val : ∀ g (hg : g ∈ H) i l, (((σS g : Matrix (Fin n) (Fin n) S) i l : S) :
      R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) = π ((ρ g : Matrix (Fin n) (Fin n) R.R) i l) := fun g hg i l => by
    rw [σS_coe g hg]
  have hS : LocalLiftingRing.IsLift E H (fun _ => 1) (IsLocalRing.maximalIdeal S) σS :=
    { hom := fun a ha b hb => Units.ext (by
        rw [Units.val_mul, σS_coe _ ha, σS_coe _ hb, σS_coe _ (mul_mem ha hb), entmul a ha b hb])
      cont := fun N => by
        obtain ⟨U, hU, hUc⟩ := hu.1.cont m
        refine ⟨U, hU, fun g hg hgH i l => ?_⟩
        have h0 : ((σS g : Matrix (Fin n) (Fin n) S) - 1) i l = 0 := Subtype.ext (by
          have h0 := subA g i l
          rw [Ideal.Quotient.eq_zero_iff_mem.2 (hUc g hg hgH i l), Matrix.sub_apply, σA_apply] at h0
          rw [Matrix.sub_apply, AddSubgroupClass.coe_sub, σS_val g hgH, ZeroMemClass.coe_zero, ← h0]
          congr 1
          rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp)
        rw [h0]; exact zero_mem _
      red := fun g hg i l => by
        obtain ⟨o, ho, hrs⟩ := hu.1.red g hg i l
        refine ⟨o, nonS _ ?_, hrs⟩
        have := hπM _ ho
        rw [map_sub] at this
        rw [AddSubgroupClass.coe_sub, σS_val g hg]
        exact this }
  obtain ⟨fA, -, hun⟩ := gen_univ hu _ lamA resA σA hA
  obtain ⟨fS, hfS, -⟩ := gen_univ hu S lamS resS σS hS
  let f₁ : R.R →ₐ[LocalLiftingRing.OE E] (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := S.val.comp fS
  have h₁ : ∀ g ∈ H, LocalLiftingRing.push (f₁ : R.R →+* (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) ρ g = σA g := fun g hg => by
    refine Units.ext (Matrix.ext fun i l => ?_)
    have := congrArg (fun M : GL (Fin n) S => (((M : Matrix (Fin n) (Fin n) S) i l : S) :
      R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) (hfS g hg)
    simp only [σS_val g hg] at this
    rw [σA_apply, ← this]
    rfl
  let f₂ : R.R →ₐ[LocalLiftingRing.OE E] (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) :=
    Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) (IsLocalRing.maximalIdeal R.R ^ m)
  have h₂ : ∀ g ∈ H, LocalLiftingRing.push (f₂ : R.R →+* (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m)) ρ g = σA g :=
    fun g hg => rfl
  have e : f₁ = f₂ := (hun f₁ h₁).trans (hun f₂ h₂).symm
  have hr : π r ∈ S := by
    have h := congrArg (fun F : R.R →ₐ[LocalLiftingRing.OE E] (R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) => F r) e
    have h' : π r = ((fS r : S) : R.R ⧸ IsLocalRing.maximalIdeal R.R ^ m) := h.symm
    rw [h']
    exact (fS r).2
  obtain ⟨q, hq, hqr⟩ := Subalgebra.mem_map.1 hr
  refine ⟨q, hq, ?_⟩
  rw [Ideal.Quotient.mkₐ_eq_mk] at hqr
  exact Ideal.Quotient.eq.1 hqr.symm

end ArtinAllFieldsProofs.CrystallineLiftingRing
