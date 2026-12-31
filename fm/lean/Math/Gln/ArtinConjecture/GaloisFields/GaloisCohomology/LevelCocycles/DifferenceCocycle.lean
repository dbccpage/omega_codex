import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.TwistedCocycleIdentity
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.LevelSmooth
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.CrystallineConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.LimitExtension
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LevelCocycles
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix Classical
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BNodes33 Filter
noncomputable section
namespace ArtinGaloisProofs.TwistedCocycleResidueSpan

variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]

theorem p_norm_lt : ‖(p : Ql p)‖ < 1 := ArtinGaloisProofs.SquareZeroLineRigidity.norm_p'

theorem p_norm_eq : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have : (p : Ql p) = ((p : ℚ_[p]) : Ql p) := by simp
  rw [this, PadicAlgCl.norm_extends, Padic.norm_p]

theorem p_not_unit : (p : OE E) ∈ maximalIdeal (OE E) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h := congrArg (fun o : OE E => ‖(o : Ql p)‖) (Units.mul_inv u)
  push_cast at h
  rw [hu, norm_mul, norm_one] at h
  have h1 := ArtinGaloisProofs.SquareZeroLineRigidity.norm_coe_integer_le_one₁₁ ((u⁻¹ : (OE E)ˣ) : OE E)
  have h2 := p_norm_lt (p := p)
  push_cast at h
  nlinarith [norm_nonneg (p : Ql p), norm_nonneg (((u⁻¹ : (OE E)ˣ) : OE E) : Ql p)]

theorem red_gl {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {r0 : Rep p (OE E)} {d : ι → A}
    {ρ : (ℕ → G) → GL (Fin p) A} (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) (res : A →+* E)
    (hres : ∀ a, a - algebraMap E A (res a) ∈ maximalIdeal A) {g : ℕ → G} (hg : g ∈ EventuallyGaloisSequences F) :
    ∃ u : GL (Fin p) (OE E), Matrix.GeneralLinearGroup.map (oE E) u = Matrix.GeneralLinearGroup.map res (ρ g) ∧
      ∀ N : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N})) u =
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N})) (r0 (g n)) := by
  obtain ⟨n₀, hn₀⟩ := (h.red g hg 1).exists
  choose o ho1 ho2 using hn₀
  let M : Matrix (Fin p) (Fin p) (OE E) := o
  have hM : ∀ a b, res ((ρ g).val a b) = oE E (M a b) := fun a b =>
    ArtinGaloisProofs.SquareZeroLineRigidity.res_unique (hres _) (ho2 a b)
  have hall : ∀ N, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), M.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N})) =
      (r0 (g n)).val.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N})) := fun N =>
    (h.red g hg N).mono fun n hn => Matrix.ext fun a b => by
      obtain ⟨o', h1, h2⟩ := hn a b
      have e : o' = M a b := ArtinGaloisProofs.SquareZeroLineRigidity.integersToField_injective₅ E
        ((ArtinGaloisProofs.SquareZeroLineRigidity.res_unique (hres _) h2).symm.trans (hM a b))
      simp only [Matrix.map_apply, Ideal.Quotient.eq]
      exact e ▸ h1
  have hdet : IsUnit M.det := by
    obtain ⟨n, hn⟩ := (hall 1).exists
    have he := congrArg Matrix.det hn
    change ((Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ 1})).mapMatrix M).det =
      ((Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ 1})).mapMatrix (r0 (g n)).val).det at he
    rw [← RingHom.map_det, ← RingHom.map_det, Ideal.Quotient.eq] at he
    have hmem : M.det - (r0 (g n)).val.det ∈ maximalIdeal (OE E) := by
      refine (Ideal.span_le.2 ?_) he
      simpa using p_not_unit (E := E)
    by_contra hne
    have h2 := sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hne) hmem
    rw [sub_sub_cancel] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 h2 (Matrix.isUnits_det_units (r0 (g n)))
  refine ⟨Matrix.nonsingInvUnit M hdet, Units.ext (Matrix.ext fun a b => (hM a b).symm), fun N => ?_⟩
  exact (hall N).mono fun n hn => Units.ext hn

theorem gl_sep {x y : GL (Fin p) (OE E)}
    (h : ∀ N : ℕ, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N})) x =
          Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ N})) y) : x = y :=
  Units.ext (Matrix.ext fun a b => sub_eq_zero.1 (ArtinGaloisProofs.SquareZeroLineRigidity.integers_padically_separated fun N =>
    Ideal.Quotient.eq.1 (congrArg
      (fun z : GL (Fin p) (OE E ⧸ Ideal.span {(p : OE E) ^ N}) => z.val a b) (h N))))

theorem mul_mem_galSequences {F : Fld} {g h : ℕ → G} (hg : g ∈ EventuallyGaloisSequences F) (hh : h ∈ EventuallyGaloisSequences F) : g * h ∈ EventuallyGaloisSequences F :=
  (Filter.Eventually.and hg hh).mono fun _ hn => mul_mem hn.1 hn.2

theorem type_hom {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {r0 : Rep p (OE E)} {d : ι → A}
    {ρ : (ℕ → G) → GL (Fin p) A} (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) {a b : ℕ → G} (ha : a ∈ EventuallyGaloisSequences F) (hb : b ∈ EventuallyGaloisSequences F) :
    ρ (a * b) = ρ a * th (ultralimitQuadraticCharacter δ a) (ρ b) := by
  obtain ⟨A₀, f, ρ₀, -, -, hlim, heq, -⟩ := h.model
  rw [heq _ (mul_mem_galSequences ha hb), heq _ ha, heq _ hb, hlim.hom a ha b hb, map_mul, ArtinGaloisProofs.SquareZeroLineRigidity.map_th]

theorem twisted_cocycle_identity_diff {δ : Qb} (hδ : ∃ q : ℚ, δ ^ 2 = algebraMap ℚ Qb q) {η : A} (hη0 : η ≠ 0) (hηm : η ∈ maximalIdeal A)
    (hηk : ∀ m ∈ maximalIdeal A, η * m = 0) (res : A →+* E)
    (hres : ∀ a, a - algebraMap E A (res a) ∈ maximalIdeal A) {Y : GL (Fin p) A} {ρ ρ' : (ℕ → G) → GL (Fin p) A}
    {w : (ℕ → G) → Matrix (Fin p) (Fin p) E} {a b : ℕ → G}
    (ha : ρ (a * b) = ρ a * th (ultralimitQuadraticCharacter δ a) (ρ b)) (ha' : ρ' (a * b) = ρ' a * th (ultralimitQuadraticCharacter δ a) (ρ' b))
    (hw : ∀ g ∈ [a, b, a * b], (ρ' g).val =
      (Y * ρ g * th (ultralimitQuadraticCharacter δ g) Y⁻¹).val + ArtinGaloisProofs.SquareZeroLineRigidity.K (ArtinGaloisProofs.SquareZeroLineRigidity.lineEta η hη0 hηm hηk) (w g)) :
    Cid (ultralimitQuadraticCharacter δ a) (Matrix.GeneralLinearGroup.map res (ρ' a)) (Matrix.GeneralLinearGroup.map res (ρ' b))
      (w a) (w b) (w (a * b)) := by
  let L := ArtinGaloisProofs.SquareZeroLineRigidity.lineEta (E := E) η hη0 hηm hηk
  let R : (ℕ → G) → GL (Fin p) A := fun g => Y * ρ g * th (ultralimitQuadraticCharacter δ g) Y⁻¹
  have hresη : res η = 0 := ArtinGaloisProofs.SquareZeroLineRigidity.res_unique (hres η) (by simpa using hηm)
  have hR : ∀ g ∈ [a, b, a * b], Matrix.GeneralLinearGroup.map res (R g) = Matrix.GeneralLinearGroup.map res (ρ' g) :=
    fun g hg => Units.ext (Matrix.ext fun i j => by
      show res ((R g).val i j) = res ((ρ' g).val i j)
      rw [hw g hg, Matrix.add_apply, ArtinGaloisProofs.SquareZeroLineRigidity.K_apply, ArtinGaloisProofs.SquareZeroLineRigidity.lineEta_k, map_add, map_mul, hresη,
        zero_mul, add_zero])
  have hMd : ∀ Z : GL (Fin p) A, ArtinGaloisProofs.SquareZeroLineRigidity.CongruentOnLine L Z.val (Matrix.GeneralLinearGroup.map res Z).val := fun Z =>
    ArtinGaloisProofs.SquareZeroLineRigidity.Md_lineEta_of_sub_mem_maximalIdeal η hη0 hηm hηk fun i j => hres _
  have hom : R (a * b) = R a * th (ultralimitQuadraticCharacter δ a) (R b) := by
    simp only [R]
    rw [ha, ArtinGaloisProofs.PolarizedExtensionReduction.ultralimitSign_mul_of_sq_rat hδ, ArtinGaloisProofs.SquareZeroLineRigidity.th_mul', ArtinGaloisProofs.SquareZeroLineRigidity.th_mul',
      ArtinGaloisProofs.SquareZeroLineRigidity.th_th, ArtinGaloisProofs.SquareZeroLineRigidity.th_inv (ultralimitQuadraticCharacter δ a) Y]
    simp only [mul_assoc, inv_mul_cancel_left]
  have e := ArtinGaloisProofs.SquareZeroLineRigidity.cocyc L hom (hMd (R a)) (hMd (R b)) (hMd (R b)⁻¹)
    (rb := (Matrix.GeneralLinearGroup.map res (R b)).val) (rbi := (Matrix.GeneralLinearGroup.map res (R b)⁻¹).val)
    (by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one])
    (hw a (by simp)) (hw b (by simp)) (hw (a * b) (by simp))
  rw [ha', sub_self] at e
  have e2 := ArtinGaloisProofs.SquareZeroLineRigidity.K_inj L ((ArtinGaloisProofs.SquareZeroLineRigidity.K_zero L).trans e)
  unfold Cid
  rw [← hR a (by simp), ← hR b (by simp)]
  unfold ArtinGaloisProofs.SquareZeroLineRigidity.Coc at e2
  rw [← map_inv, ArtinGaloisProofs.SquareZeroLineRigidity.th_val]
  rw [eq_comm, sub_sub, sub_eq_zero] at e2
  rw [e2]
  rfl

theorem span_cong {δ : Qb} {η : A} {F : Fld} {X Y : GL (Fin p) A} {ρ ρ' : (ℕ → G) → GL (Fin p) A}
    (hX : ∀ g ∈ EventuallyGaloisSequences F, ∀ a b, (ρ' g).val a b - (X * ρ g * th (ultralimitQuadraticCharacter δ g) X⁻¹).val a b ∈ Ideal.span {η})
    (hY : ∀ a b, Y.val a b - X.val a b ∈ Ideal.span {η}) {g : ℕ → G} (hg : g ∈ EventuallyGaloisSequences F) (a b : Fin p) :
    (ρ' g).val a b - (Y * ρ g * th (ultralimitQuadraticCharacter δ g) Y⁻¹).val a b ∈ Ideal.span {η} := by
  let φ := Matrix.GeneralLinearGroup.map (n := Fin p) (Ideal.Quotient.mk (Ideal.span {η}))
  have hYX : φ Y = φ X := Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.2 (hY i j))
  have e : φ (Y * ρ g * th (ultralimitQuadraticCharacter δ g) Y⁻¹) = φ (X * ρ g * th (ultralimitQuadraticCharacter δ g) X⁻¹) := by
    simp only [φ, map_mul, ArtinGaloisProofs.SquareZeroLineRigidity.map_th, map_inv] at hYX ⊢
    rw [hYX]
  have e2 : (Y * ρ g * th (ultralimitQuadraticCharacter δ g) Y⁻¹).val a b - (X * ρ g * th (ultralimitQuadraticCharacter δ g) X⁻¹).val a b ∈ Ideal.span {η} :=
    Ideal.Quotient.eq.1 (congrArg (fun z : GL (Fin p) (A ⧸ Ideal.span {η}) => z.val a b) e)
  have := sub_mem (hX g hg a b) e2
  rwa [sub_sub_sub_cancel_right] at this

end ArtinGaloisProofs.TwistedCocycleResidueSpan
