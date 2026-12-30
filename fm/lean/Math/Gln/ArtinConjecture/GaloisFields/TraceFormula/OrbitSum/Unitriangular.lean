import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.IdentityOrbit
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut

def IsUpperUnitriangular₇ {R : Type} [CommRing R] {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Prop := A.BlockTriangular id ∧ ∀ i, A i i = 1

lemma diag_mul {R : Type} [CommRing R] {N : ℕ} {A B : Matrix (Fin N) (Fin N) R} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin N) : (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

lemma isUpperUnitriangular_mul {R : Type} [CommRing R] {N : ℕ} {A B : Matrix (Fin N) (Fin N) R} (hA : IsUpperUnitriangular₇ A) (hB : IsUpperUnitriangular₇ B) : IsUpperUnitriangular₇ (A * B) :=
  ⟨hA.1.mul hB.1, fun i => by rw [diag_mul hA.1 hB.1, hA.2, hB.2, one_mul]⟩

lemma isUpperUnitriangular_inv {R : Type} [CommRing R] {N : ℕ} (u : GL (Fin N) R) (h : IsUpperUnitriangular₇ u.val) : IsUpperUnitriangular₇ (u⁻¹).val := by
  let _ : Invertible u.val := Units.invertible u
  have hb : (u⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h.1
  refine ⟨hb, fun i => ?_⟩
  have h1 : (u.val * (u⁻¹).val) i i = 1 := by rw [Units.mul_inv]; simp
  rwa [diag_mul h.1 hb, h.2, one_mul] at h1

lemma isUpperUnitriangular_one {R : Type} [CommRing R] {N : ℕ} : IsUpperUnitriangular₇ (1 : Matrix (Fin N) (Fin N) R) :=
  ⟨blockTriangular_one, fun i => by simp⟩

def UTs (R : Type) [CommRing R] (N : ℕ) : Subgroup (GL (Fin N) R) where
  carrier := {x | IsUpperUnitriangular₇ x.val}
  mul_mem' := fun ha hb => by simpa using isUpperUnitriangular_mul ha hb
  one_mem' := by simpa using (isUpperUnitriangular_one : IsUpperUnitriangular₇ (1 : Matrix (Fin N) (Fin N) R))
  inv_mem' := fun {x} hx => isUpperUnitriangular_inv x hx

variable {k : Fld} [NumberField k] [IsCMField k]

lemma adelicUnipotent_eq_unitriangularSubgroup (N : ℕ) : AdelicUpperUnipotent k N = UTs (RamanujanSelberg.Ad k) N := by
  unfold AdelicUpperUnipotent
  exact Subgroup.closure_eq (UTs (RamanujanSelberg.Ad k) N)

lemma mem_adelicUnipotent_iff_isUpperUnitriangular {N : ℕ} (x : RamanujanSelberg.G k N) : x ∈ AdelicUpperUnipotent k N ↔ IsUpperUnitriangular₇ x.val := by
  rw [adelicUnipotent_eq_unitriangularSubgroup]; rfl

abbrev ι (k : Fld) [NumberField k] (N : ℕ) : GL (Fin N) k →* RamanujanSelberg.G k N :=
  Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))

abbrev cj (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) : GL (Fin N) k →* GL (Fin N) k :=
  Matrix.GeneralLinearGroup.map (IsCMField.complexConj k).toRingEquiv.toRingHom

lemma bar_ι (g : GlobalChoices k) {N : ℕ} (x : GL (Fin N) k) : g.bar (ι k N x) = ι k N (cj k N x) := by
  ext i j
  simp [GlobalChoices.bar, g.hc.2]

lemma am_inj : Function.Injective (algebraMap k (RamanujanSelberg.Ad k)) :=
  NumberField.AdeleRing.algebraMap_injective (𝓞 k) k

instance ad_nontriv : Nontrivial (RamanujanSelberg.Ad k) := am_inj.nontrivial

lemma ι_inj (N : ℕ) : Function.Injective (ι k N) := by
  intro x y h
  ext i j
  have := congrArg (fun z : RamanujanSelberg.G k N => z.val i j) h
  simpa using this

variable {k : Fld} [NumberField k] [IsCMField k]

lemma conjMatrix_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) k) : conjMatrix₂ (A * B) = conjMatrix₂ A * conjMatrix₂ B := by
  ext i j; simp [conjMatrix₂, mul_apply, map_sum, map_mul]

def RationalRepresentative (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) : GL (Fin N) k := (MonoidHom.mem_range.mp s.out.1.2).choose

lemma map_rationalRepresentative_eq_out (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) : ι k N (RationalRepresentative g s) = s.out.1.1 :=
  (MonoidHom.mem_range.mp s.out.1.2).choose_spec

lemma rationalMatrix_eq_rationalRepresentative (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) : representativeRationalMatrix g s = (RationalRepresentative g s).val := rfl

lemma iota_dia_eq_dia_map {N : ℕ} (z : kˣ) : ι k N (RamanujanSelberg.blockScalarDiagonal N z) = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, diagonal_apply]; split_ifs <;> simp

lemma scalar_mul_comm_ring {A : Type} [CommRing A] {N : ℕ} (t : Aˣ) (y : GL (Fin N) A) : RamanujanSelberg.blockScalarDiagonal N t * y = y * RamanujanSelberg.blockScalarDiagonal N t := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, diagonal_mul, mul_diagonal, mul_comm]

lemma act_mul (g : GlobalChoices k) {N : ℕ} (t x y : RamanujanSelberg.G k N) : g.act t (x * y) = g.act (g.act t x) y := by
  simp only [GlobalChoices.act, GlobalChoices.bar, map_mul, _root_.mul_inv_rev, mul_assoc]

lemma act_central_mul (g : GlobalChoices k) {N : ℕ} (d t x : RamanujanSelberg.G k N) (hd : ∀ y, d * y = y * d) : g.act (d * t) x = d * g.act t x := by
  simp only [GlobalChoices.act, ← mul_assoc, ← hd x⁻¹]

lemma act_one_ι (g : GlobalChoices k) {N : ℕ} (γ : GL (Fin N) k) : g.act 1 (ι k N γ) = ι k N (γ⁻¹ * cj k N γ) := by
  simp only [GlobalChoices.act, mul_one, bar_ι, map_mul, map_inv]

lemma part0_rep (g : GlobalChoices k) {N : ℕ} (s : g.RationalSymmetricSpaceModCenter N) (hs : s ∈ part0 g N) : ∃ (γ : GL (Fin N) k) (z : kˣ),
    IsUpperUnitriangular₇ γ.val ∧ z.val * IsCMField.complexConj k z.val = 1 ∧
    s.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * g.act 1 (ι k N γ) := by
  obtain ⟨u, v, z, hu, hvu, hz, h⟩ := hs
  have huv : u * v = 1 := mul_eq_one_comm.mp hvu
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let γ : GL (Fin N) k := ⟨v, u, hvu, huv⟩
  have hγi : IsUpperUnitriangular₇ (γ⁻¹).val := by
    show IsUpperUnitriangular₇ (γ⁻¹ : GL (Fin N) k).val
    have : (γ⁻¹ : GL (Fin N) k).val = u := rfl
    rw [this]; exact ⟨fun i j hij => hu.2 i j hij, hu.1⟩
  have hγ : IsUpperUnitriangular₇ γ.val := by simpa using isUpperUnitriangular_inv γ⁻¹ hγi
  refine ⟨γ, Units.mk0 z hz0, hγ, hz, ?_⟩
  rw [← map_rationalRepresentative_eq_out, ← iota_dia_eq_dia_map, act_one_ι, ← map_mul]
  congr 1
  apply Units.ext
  have hM : representativeRationalMatrix g s = z • (u * conjMatrix₂ v) := by
    have e1 : u * (v * representativeRationalMatrix g s * conjMatrix₂ u) * conjMatrix₂ v = representativeRationalMatrix g s := by
      rw [show u * (v * representativeRationalMatrix g s * conjMatrix₂ u) * conjMatrix₂ v = (u * v) * representativeRationalMatrix g s * (conjMatrix₂ u * conjMatrix₂ v) by simp only [mul_assoc],
        huv, ← conjMatrix_mul, huv]
      simp [conjMatrix₂]
    rw [← e1, h]; simp
  rw [← rationalMatrix_eq_rationalRepresentative, hM]
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, γ, conjMatrix₂, mul_apply, diagonal_apply, ite_mul]

lemma bar_bar (g : GlobalChoices k) (hc : IsConjInvolutive g) {N : ℕ} (w : RamanujanSelberg.G k N) : g.bar (g.bar w) = w := by
  ext i j; simp [GlobalChoices.bar]; exact hc _

lemma bar_inv (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.G k N) : g.bar w⁻¹ = (g.bar w)⁻¹ := by
  simp [GlobalChoices.bar]

lemma act_one_mem_symmetricSpace (g : GlobalChoices k) (hc : IsConjInvolutive g) {N : ℕ} (w : RamanujanSelberg.G k N) : g.InAdelicSymmetricSpace (g.act 1 w) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act
  rw [mul_one, show g.bar (w⁻¹ * g.bar w) = g.bar w⁻¹ * g.bar (g.bar w) by simp [GlobalChoices.bar], bar_bar g hc, bar_inv]
  group

lemma orbit_val (g : GlobalChoices k) (hc : IsConjInvolutive g) {N : ℕ} {Φ : RamanujanSelberg.G k N → ℂ} (hZ : IsNormOneCentreInvariant g Φ) (s : g.RationalSymmetricSpaceModCenter N) (hs : s ∈ part0 g N) :
    ∃ γ : GL (Fin N) k, IsUpperUnitriangular₇ γ.val ∧ ∀ x, Φ (g.act s.out.1.1 x) = Φ (g.act 1 (ι k N γ * x)) := by
  obtain ⟨γ, z, hγ, hz, he⟩ := part0_rep g s hs
  refine ⟨γ, hγ, fun x => ?_⟩
  rw [he, act_central_mul g _ _ _ (fun y => scalar_mul_comm_ring _ y), act_mul]
  exact hZ _ z (by rw [← act_mul]; exact act_one_mem_symmetricSpace g hc _) hz

lemma mul_superdiagonal_eq_add {R : Type} [CommRing R] {N : ℕ} {A B : Matrix (Fin N) (Fin N) R} (hA : IsUpperUnitriangular₇ A) (hB : IsUpperUnitriangular₇ B)
    (i j : Fin N) (h : i.val + 1 = j.val) : (A * B) i j = A i j + B i j := by
  have hij : i ≠ j := by intro e; rw [e] at h; omega
  rw [mul_apply, Finset.sum_eq_add i j hij]
  · rw [hA.2, hB.2, one_mul, mul_one, add_comm]
  · intro l _ hl
    rcases lt_trichotomy l i with h1 | h1 | h1
    · rw [hA.1 h1, zero_mul]
    · exact absurd h1 hl.1
    · have : j < l := by
        have : j.val < l.val := by
          have h2 : l ≠ j := hl.2
          have h3 : i.val < l.val := h1
          have h4 : l.val ≠ j.val := fun e => h2 (Fin.ext e)
          omega
        exact this
      rw [hB.1 this, mul_zero]
  · simp
  · simp

lemma chi_left (g : GlobalChoices k) {N : ℕ} (γ : GL (Fin N) k) (hγ : IsUpperUnitriangular₇ γ.val) (x : RamanujanSelberg.G k N) (hx : IsUpperUnitriangular₇ x.val) :
    (g.Z N).χ (ι k N γ * x) = (g.Z N).χ x := by
  have hγ' : IsUpperUnitriangular₇ (ι k N γ).val := ⟨fun i j hij => by simp [hγ.1 hij], fun i => by simp [hγ.2 i]⟩
  unfold Fix.χ
  have hs : (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then (ι k N γ * x).val i j else 0) =
      algebraMap k (RamanujanSelberg.Ad k) (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then γ.val i j else 0) +
      ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then x.val i j else 0 := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Units.val_mul, mul_superdiagonal_eq_add hγ' hx i j h]; simp
    · simp
  rw [hs, AddChar.map_add_eq_mul, (g.Z N).triv, one_mul]

lemma of_ι {N : ℕ} (γ : GL (Fin N) k) (h : IsUpperUnitriangular₇ (ι k N γ).val) : IsUpperUnitriangular₇ γ.val := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have := h.1 hij
    simp only [ι, Matrix.GeneralLinearGroup.map_apply] at this
    exact am_inj (by simpa using this)
  · have := h.2 i
    simp only [ι, Matrix.GeneralLinearGroup.map_apply] at this
    exact am_inj (by simpa using this)

lemma fOne_inv (g : GlobalChoices k) {N : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (φ : AdelicUpperUnipotent k N) (hφ : φ.1 ∈ ConjFixedRationalUnipotent g N) (x : AdelicUpperUnipotent k N) :
    fOne g Φ (φ * x) = fOne g Φ x := by
  obtain ⟨⟨hU, hQ⟩, hE⟩ := hφ
  have hb : g.bar φ.1 = φ.1 := hE
  obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.mp hQ
  have hγu : IsUpperUnitriangular₇ γ.val := of_ι γ (by rw [hγ]; exact (mem_adelicUnipotent_iff_isUpperUnitriangular _).mp hU)
  unfold fOne
  have h1 : g.act 1 (φ * x).1 = g.act 1 x.1 := by
    rw [Subgroup.coe_mul, act_mul]
    congr 1
    simp [GlobalChoices.act, hb]
  have h2 : (g.Z N).χ (φ * x).1 = (g.Z N).χ x.1 := by
    rw [Subgroup.coe_mul, ← hγ]
    exact chi_left g γ hγu x.1 ((mem_adelicUnipotent_iff_isUpperUnitriangular _).mp x.2)
  rw [h1, h2]

lemma chi_norm' {N : ℕ} (Z : Fix k N) (u : RamanujanSelberg.G k N) : ‖(Z.χ u)⁻¹‖ = 1 := by
  simp [Fix.χ, Circle.norm_coe]

theorem identityOrbitUnfolding_of_parametrisation (h1 : IdentityOrbitParametrisation) (h2 : UnipotentCosetSumUnfolding) : IdentityOrbitUnfolding := by
  intro k _ _ g N Φ hc hZ hC DF hDF
  obtain ⟨ρ, hR, hρ⟩ := h1 k g N Φ hc hZ
  have key : partI g Φ (part0 g N) = ∫ u in (g.Z N).DU, ∑' s : part0 g N, fOne g Φ (ρ s * u) ∂(g.Z N).μU := by
    unfold partI
    congr 1
    funext u
    rw [← tsum_mul_right]
    exact tsum_congr fun s => hρ s u
  have hn : ∀ s u, ‖fOne g Φ (ρ s * u)‖ = ‖Φ (g.act s.1.out.1.1 u.1)‖ := by
    intro s u; rw [← hρ s u, norm_mul, chi_norm', mul_one]
  obtain ⟨hI, hE⟩ := h2 k g N ρ (fOne g Φ) hR (fOne_inv g Φ)
    (fun s => (hC.2.2 {s.1}).congr (ae_of_all _ fun u => by
      simp only [tsum_singleton (f := fun t : g.RationalSymmetricSpaceModCenter N => Φ (g.act t.out.1.1 u.1))]; exact hρ s u))
    (fun u hu => by simp only [hn]; exact (hC.1 u hu).subtype (part0 g N))
    ⟨_, hC.2.1, fun u hu => by
      simp only [hn]
      exact (hC.1 u hu).tsum_subtype_le _ (part0 g N) fun _ => norm_nonneg _⟩ DF hDF
  exact ⟨hI, key.trans hE⟩

lemma scalarGL_map_mul {A : Type} [CommRing A] {N : ℕ} (a b : Aˣ) : RamanujanSelberg.blockScalarDiagonal N (a * b) = (RamanujanSelberg.blockScalarDiagonal N a * RamanujanSelberg.blockScalarDiagonal N b : GL (Fin N) A) := by
  apply Units.ext
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, diagonal_mul_diagonal]
  congr 1; funext c; split_ifs <;> simp

lemma scalarGL_map_one {A : Type} [CommRing A] {N : ℕ} : RamanujanSelberg.blockScalarDiagonal N (1 : Aˣ) = (1 : GL (Fin N) A) := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, diagonal_apply, one_apply]

lemma sq_rel (g : GlobalChoices k) {N : ℕ} (a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) (h : Quot.mk _ a = (Quot.mk _ b : g.RationalSymmetricSpaceModCenter N)) :
    ∃ z : kˣ, b.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * a.1.1 := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel x y hr => exact hr
  | refl x => exact ⟨1, by rw [map_one, scalarGL_map_one, one_mul]⟩
  | symm x y _ ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z⁻¹, ?_⟩
    rw [hz, ← mul_assoc, ← scalarGL_map_mul, ← map_mul, inv_mul_cancel, map_one, scalarGL_map_one, one_mul]
  | trans x y w _ _ ih1 ih2 =>
    obtain ⟨z1, h1⟩ := ih1
    obtain ⟨z2, h2⟩ := ih2
    exact ⟨z2 * z1, by rw [h2, h1, ← mul_assoc, ← scalarGL_map_mul, ← map_mul]⟩

lemma eq_one_of_scalar_mul_unitriangular {N : ℕ} (hN : 0 < N) (z : kˣ) (A B : GL (Fin N) k) (hA : IsUpperUnitriangular₇ A.val) (hB : IsUpperUnitriangular₇ B.val)
    (h : A = RamanujanSelberg.blockScalarDiagonal N z * B) : z = 1 := by
  have := congrArg (fun x : GL (Fin N) k => x.val ⟨0, hN⟩ ⟨0, hN⟩) h
  simp only [RamanujanSelberg.blockScalarDiagonal, Units.val_mul, diagonal_mul, hA.2, hB.2] at this
  have h2 : 0 < N → z = 1 := by simpa using this.symm
  exact h2 hN

lemma isUpperUnitriangular_map_adele {N : ℕ} (γ : GL (Fin N) k) (h : IsUpperUnitriangular₇ γ.val) : IsUpperUnitriangular₇ (ι k N γ).val :=
  ⟨fun i j hij => by simp [h.1 hij], fun i => by simp [h.2 i]⟩

lemma val_conjGL₂ {N : ℕ} (x : GL (Fin N) k) : (cj k N x).val = conjMatrix₂ x.val := by
  ext i j; simp [conjMatrix₂]

lemma conjMatrix_one₂ {N : ℕ} : conjMatrix₂ (1 : Matrix (Fin N) (Fin N) k) = 1 := by
  ext i j; simp [conjMatrix₂, one_apply]

lemma scalar_mul_val_eq_smul {A : Type} [CommRing A] {N : ℕ} (t : Aˣ) (M : GL (Fin N) A) :
    (RamanujanSelberg.blockScalarDiagonal N t * M).val = (t : A) • M.val := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, diagonal_mul]

lemma conj_adelicScalar_eq (g : GlobalChoices k) {N : ℕ} (t : (RamanujanSelberg.Ad k)ˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N t : RamanujanSelberg.G k N) = (RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom t) : RamanujanSelberg.G k N) := by
  ext i j; simp [GlobalChoices.bar, RamanujanSelberg.blockScalarDiagonal, diagonal_apply]; split_ifs <;> simp

lemma normOne_of_scalar_mul_mem_symmetricSpace (g : GlobalChoices k) {N : ℕ} (hN : 0 < N) (z : kˣ) (x : RamanujanSelberg.G k N) (hx : g.InAdelicSymmetricSpace x)
    (h : g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * x)) :
    z.val * IsCMField.complexConj k z.val = 1 := by
  unfold GlobalChoices.InAdelicSymmetricSpace at h hx
  have e : RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * x *
      g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * x) =
      RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) *
        g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z)) * (x * g.bar x) := by
    rw [show g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * x) =
      g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z)) * g.bar x by simp [GlobalChoices.bar]]
    rw [conj_adelicScalar_eq]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← scalar_mul_comm_ring, mul_assoc]
  rw [e, hx, mul_one, conj_adelicScalar_eq] at h
  have := congrArg (fun y : RamanujanSelberg.G k N => y.val ⟨0, hN⟩ ⟨0, hN⟩) h
  simp [RamanujanSelberg.blockScalarDiagonal, hN, g.hc.2] at this
  apply am_inj
  simpa using this

lemma inOne_zero (M : Matrix (Fin 0) (Fin 0) k) : InOne M :=
  ⟨1, 1, 1, ⟨fun i => i.elim0, fun i => i.elim0⟩, by ext i; exact i.elim0, by simp, by ext i; exact i.elim0⟩

def mkS (g : GlobalChoices k) {N : ℕ} (a : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) : g.RationalSymmetricSpaceModCenter N := Quot.mk _ a

lemma part0_of (g : GlobalChoices k) (hc : IsConjInvolutive g) {N : ℕ} (γ₀ : GL (Fin N) k) (hγ : IsUpperUnitriangular₇ γ₀.val)
    (a : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) (ha : a.1.1 = g.act 1 (ι k N γ₀)) : mkS g a ∈ part0 g N := by
  show InOne (representativeRationalMatrix g (mkS g a))
  obtain ⟨z, hz⟩ := sq_rel g a (mkS g a).out (by exact (Quot.out_eq (mkS g a)).symm)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact inOne_zero _
  have hzz := normOne_of_scalar_mul_mem_symmetricSpace g hN z a.1.1 a.2 (by rw [← hz]; exact (mkS g a).out.2)
  have hY : RationalRepresentative g (mkS g a) = RamanujanSelberg.blockScalarDiagonal N z * (γ₀⁻¹ * cj k N γ₀) :=
    ι_inj N (by rw [map_rationalRepresentative_eq_out, hz, ha, act_one_ι, map_mul (ι k N) (RamanujanSelberg.blockScalarDiagonal N z), iota_dia_eq_dia_map])
  have hi := isUpperUnitriangular_inv γ₀ hγ
  refine ⟨(γ₀⁻¹).val, γ₀.val, z, ⟨hi.2, fun i j h => hi.1 h⟩, Units.mul_inv γ₀, hzz, ?_⟩
  rw [rationalMatrix_eq_rationalRepresentative, hY, scalar_mul_val_eq_smul, Units.val_mul, val_conjGL₂]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, Units.mul_inv, one_mul, ← conjMatrix_mul, Units.mul_inv, conjMatrix_one₂]

end ArtinGaloisProofs.OrbitalDecomposition
