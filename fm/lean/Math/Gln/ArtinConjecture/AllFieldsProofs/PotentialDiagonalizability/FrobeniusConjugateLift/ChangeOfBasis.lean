import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusConjugateLift.BreuilKisinRing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusConjugateBasisChange
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

def fz (A : Type) [CommRing A] [Algebra ℤ_[p] A] : AinfWithCoefficients p A →+* BmaxPlusWithCoefficients p A :=
  (rB p A).comp ((mφ p A).R.comp (mπ p A).R)

theorem smooth_changeOfBasis_entry (δ : Dat lam o) (c0 : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (s0 : ∀ i j, Smooth (fun g => (mσ A g).B) (c0.val i j)) (i j : Fin n) :
    Smooth (fun g => (mσ A g).B)
      ((c0⁻¹ * δ.A0 * Matrix.GeneralLinearGroup.map (mφ p A).B c0).val i j) := by
  let G := fun {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') =>
    Matrix.GeneralLinearGroup.map (n := Fin n) f
  obtain ⟨U, u1, u2⟩ := smoothM _ _ s0
  obtain ⟨V, v1, v2⟩ := smoothM _ _ δ.sm
  refine ⟨U ⊓ V, u1.inter v1, fun g hg => ?_⟩
  have e0 : G (mσ _ g).B c0 = c0 := Units.ext (u2 g hg.1)
  have e1 : G (mσ _ g).B δ.A0 = δ.A0 := Units.ext (v2 g hg.2)
  have e2 : G (mσ _ g).B (G (mφ p A).B c0) = G (mφ p A).B (G (mσ _ g).B c0) :=
    Units.ext (Matrix.ext fun i j => σB_φB g _)
  have : G (mσ _ g).B (c0⁻¹ * δ.A0 * G (mφ p A).B c0) = c0⁻¹ * δ.A0 * G (mφ p A).B c0 := by
    rw [map_mul, map_mul, map_inv, e2, e0, e1]
  exact congrArg (fun Y : GL (Fin n) _ => Y.val i j) this

def chg (hD : T.DeRhamRingEmbedding p A) (δ : Dat lam o) (c0 : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (s0 : ∀ i j, Smooth (fun g => (mσ A g).B) (c0.val i j)) : Dat lam o where
  P := δ.P * c0.val
  Q := c0⁻¹.val * δ.Q
  c := δ.c
  PQ := by rw [Matrix.mul_assoc, Units.mul_inv_cancel_left, δ.PQ]
  A0 := c0⁻¹ * δ.A0 * Matrix.GeneralLinearGroup.map (mφ p A).B c0
  phi := by
    rw [Matrix.map_mul, δ.phi, mul_assoc c0⁻¹, Units.val_mul c0⁻¹, Matrix.mul_assoc δ.P c0.val,
      Units.mul_inv_cancel_left, Matrix.mul_assoc]; rfl
  sm := smooth_changeOfBasis_entry δ c0 s0
  γ := (Matrix.GeneralLinearGroup.map (ιH hD) c0)⁻¹ * δ.γ
  M := δ.M
  lat := by
    rw [← δ.lat, ← ιH_eq hD, Matrix.map_mul, Units.val_mul, Matrix.mul_assoc]
    exact congrArg _ (Units.mul_inv_cancel_left (Matrix.GeneralLinearGroup.map (ιH hD) c0) _)

theorem s0_of {c : GL (Fin n) (AinfWithCoefficients p A)} (hc : ∀ i j, IsNiceWithCoefficients (c.val i j)) (i j : Fin n) :
    Smooth (fun g => (mσ A g).B) ((Matrix.GeneralLinearGroup.map (fz A) c).val i j) := by
  obtain ⟨U, h1, h2⟩ := (hc i j).2
  refine ⟨U, h1, fun g hg => ?_⟩
  change (mσ _ g).B (rB p _ ((mφ p _).R ((mπ p _).R _))) = rB p _ ((mφ p _).R ((mπ p _).R _))
  rw [Mor.morphism_map_toBmax, σR_φR]
  exact congrArg _ (congrArg _ (h2 g hg))

theorem conjDat (hD : T.DeRhamRingEmbedding p A) {𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} (c : GL (Fin n) (AinfWithCoefficients p A))
    (hc : ∀ i j, IsNiceWithCoefficients (c.val i j)) {δ : Dat lam o} (d : IsDatOf 𝒜 δ) :
    IsDatOf (c⁻¹.val * 𝒜 * c.val.map (mφ p A).R)
      (chg hD δ (Matrix.GeneralLinearGroup.map (fz A) c) (s0_of hc)) := by
  obtain ⟨X, H, ⟨⟨y, y1, y2⟩, a1⟩, a2, a3⟩ := d
  let f0 := (rB p A).comp ((mφ p A).R.comp (mπ p A).R)
  let f1 := (rB p A).comp (mφ p A).R
  let G := fun {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') =>
    Matrix.GeneralLinearGroup.map (n := Fin n) f
  let c0 := G f0 c
  let c1 := G f1 c
  let φ := (mφ p A).B
  let ι := ιH hD
  have hι : ∀ Y : GL (Fin n) (BmaxPlusWithCoefficients p A), Y.val.map (iota p _) = (G ι Y).val := fun Y => by
    rw [← ιH_eq hD]; rfl
  have k0 : (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R).map f0 = c0⁻¹.val * 𝒜.map f0 * (G φ c0).val := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1; ext i j; simp [f0, G, c0, φ, Mor.morphism_map_toBmax, Mv.πR_φR ai]
  have k1 : (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R).map f1 = c1⁻¹.val * 𝒜.map f1 * (G φ c1).val := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1; ext i j; simp [f1, G, c1, φ, Mor.morphism_map_toBmax]
  have k2 : (c⁻¹.val * 𝒜 * c.val.map (mφ p _).R).map (coeffAinfToBdRPlus p _) =
      (G (coeffAinfToBdRPlus p _) c)⁻¹.val * 𝒜.map (coeffAinfToBdRPlus p _) * (G ι c1).val := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1; ext i j; simp [f1, G, c1, ι, deRhamEmbedding_toBmax]
  refine ⟨c1⁻¹ * X * c0, (G (coeffAinfToBdRPlus p _) c)⁻¹ * H, ⟨?_, ?_⟩, ?_, ?_⟩
  · choose x hx1 hx2 using fun ij : Fin n × Fin n => (hc ij.1 ij.2).1
    obtain ⟨z, z1, z2⟩ := exists_common_divisor_nF_lt_one fl1 x hx1
    obtain ⟨w, w1, w2⟩ := exists_common_divisor_nF_lt_one fl1 ![y, z] (by simp [Fin.forall_fin_two, y1, z1])
    have t1 : ∀ k, tx A w ∣ tx A (![y, z] k) := fun k =>
      map_dvd _ (map_dvd _ (map_dvd (WittVector.teichmuller p) (w2 k)))
    have hab : ∀ i j, tx A z ∣ (c1.val - c0.val) i j := fun i j => by
      have := map_dvd f1
        ((map_dvd (iR p _) (map_dvd (WittVector.teichmuller p) (z2 (i, j)))).trans (hx2 (i, j)))
      rw [RingHom.comp_apply, ← Mor.morphism_map_toBmax, map_sub] at this
      exact (frobenius_teichmuller_bmax (A := A) z ▸ dvd_pow_self _ (Fact.out : p.Prime).ne_zero).trans this
    refine ⟨w, w1, fun i j => ?_⟩
    have : (c1⁻¹ * X * c0).val - 1 = c1⁻¹.val * ((X.val - 1) * c0.val - (c1.val - c0.val)) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_left ?_ _
    rw [Matrix.sub_apply, Matrix.mul_apply]
    exact dvd_sub (Finset.dvd_sum fun l _ => ((t1 0).trans (y2 k l)).mul_right _) ((t1 1).trans (hab k j))
  · change _ * Matrix.map _ f0 = Matrix.map _ f1 * (G φ _).val
    change _ * Matrix.map _ f0 = Matrix.map _ f1 * (G φ _).val at a1
    rw [k0, k1, map_mul, map_mul, map_inv]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_assoc X.val, a1, Matrix.mul_assoc]
  · change _ = Matrix.map _ f0
    rw [k0, ← a2]; rfl
  · rw [k2, hι, map_mul, map_mul, map_inv, Units.val_mul _ H, Matrix.mul_assoc _ H.val, ← a3, hι]
    have e : (G ι c0 : GL (Fin n) (BdRPlusWithCoefficients p A)) =
        Matrix.GeneralLinearGroup.map (ιH hD) (Matrix.GeneralLinearGroup.map (fz A) c) := rfl
    simp only [chg, Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [e]
    simp only [Units.mul_inv_cancel_left]

theorem deRhamSmall_zero {κ m : ℕ} : IsSmallInDeRham p A κ m 0 := ⟨0, 0, by simp⟩

theorem deRhamSmall_add₂ {κ m : ℕ} {y y' : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) (h' : IsSmallInDeRham p A κ m y') :
    IsSmallInDeRham p A κ m (y + y') := by
  obtain ⟨r, d, e⟩ := h
  obtain ⟨r', d', e'⟩ := h'
  exact ⟨r + r', d + d', by rw [e, e', map_add]; ring⟩

theorem deRhamSmall_map_mul {κ m : ℕ} (z : AinfWithCoefficients p A) {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) :
    IsSmallInDeRham p A κ m (coeffAinfToBdRPlus p A z * y) := by
  obtain ⟨r, d, e⟩ := h
  exact ⟨z * r, coeffAinfToBdRPlus p A z * d, by rw [e, map_mul]; ring⟩

theorem deRhamSmall_sum {κ m : ℕ} {ι : Type} (s : Finset ι) (f : ι → BdRPlusWithCoefficients p A) (h : ∀ i ∈ s, IsSmallInDeRham p A κ m (f i)) :
    IsSmallInDeRham p A κ m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsSmallInDeRham p A κ m) (fun _ _ => deRhamSmall_add₂) deRhamSmall_zero h

def IsGaloisFixedMatrix (𝒦 : PadicCoeffField p) (c0 : GL (Fin n) (BmaxPlusWithCoefficients p A)) : Prop :=
  ∀ g ∈ 𝒦.fixingSubgroup, Matrix.GeneralLinearGroup.map (mσ A g).B c0 = c0

theorem chg_fixγ (hD : T.DeRhamRingEmbedding p A) {c0 : GL (Fin n) (BmaxPlusWithCoefficients p A)} {g : Γ p}
    (hg : Matrix.GeneralLinearGroup.map (mσ A g).B c0 = c0) {γ : GL (Fin n) (BdRPlusWithCoefficients p A)}
    (hγ : γ.val.map (gD A g) = γ.val) :
    ((Matrix.GeneralLinearGroup.map (ιH hD) c0)⁻¹ * γ).val.map (gD A g) =
      ((Matrix.GeneralLinearGroup.map (ιH hD) c0)⁻¹ * γ).val := by
  let G := fun {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') =>
    Matrix.GeneralLinearGroup.map (n := Fin n) f
  have e : G (gD A g) (G (ιH hD) c0) = G (ιH hD) c0 := Units.ext (Matrix.ext fun i j => by
    change gD A g (ιH hD (c0.val i j)) = ιH hD (c0.val i j)
    rw [ιH_eq hD, ← hD.iota_σ]
    exact congrArg _ (congrArg (fun Y : GL (Fin n) (BmaxPlusWithCoefficients p A) => Y.val i j) hg))
  have eγ : G (gD A g) γ = γ := Units.ext hγ
  have : G (gD A g) ((G (ιH hD) c0)⁻¹ * γ) = (G (ιH hD) c0)⁻¹ * γ := by
    rw [map_mul, map_inv, e, eγ]
  exact congrArg Units.val this

theorem chg_inv {P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {c0 : GL (Fin n) (BmaxPlusWithCoefficients p A)} {g : Γ p}
    (hg : Matrix.GeneralLinearGroup.map (mσ A g).B c0 = c0) {r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : r * P.map (mσ A g).B = P) : r * (P * c0.val).map (mσ A g).B = P * c0.val := by
  have e : c0.val.map (mσ A g).B = c0.val := congrArg Units.val hg
  rw [Matrix.map_mul, e, ← Matrix.mul_assoc, h]

section att
variable {E' : PadicCoeffField p} {o' : OE E →ₐ[ℤ_[p]] OE E'} {lam' : Sg E → Fin n → ℕ} {𝒦 M : PadicCoeffField p} {ϖ : OE E}

theorem galOnK_chg (hD : T.DeRhamRingEmbedding p A) {δ : Dat lam o} {c0 : GL (Fin n) (BmaxPlusWithCoefficients p A)}
    (s0 : ∀ i j, Smooth (fun g => (mσ A g).B) (c0.val i j)) {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) A} (g1 : GalOnK 𝒦 ϖ δ H ρ) (hfix : IsGaloisFixedMatrix 𝒦 c0) :
    GalOnK 𝒦 ϖ (chg hD δ c0 s0) H ρ where
  op := g1.op
  le := g1.le
  hom := g1.hom
  one := g1.one
  cont := g1.cont
  inv := fun g hg => chg_inv (hfix g (g1.le hg)) (g1.inv g hg)
  fixγ := fun g hg => chg_fixγ hD (hfix g (g1.le hg)) (g1.fixγ g hg)

theorem rational_chg (hD : T.DeRhamRingEmbedding p A) {δ : Dat lam o} {c0 : GL (Fin n) (BmaxPlusWithCoefficients p A)}
    (s0 : ∀ i j, Smooth (fun g => (mσ A g).B) (c0.val i j)) {H : Subgroup (Γ p)}
    (hR : Rational 𝒦 M ϖ δ H) (hfix : IsGaloisFixedMatrix 𝒦 c0) : Rational 𝒦 M ϖ (chg hD δ c0 s0) H where
  geM := hR.geM
  le := hR.le
  fixA0 := fun g hg => by
    let G := fun {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') =>
      Matrix.GeneralLinearGroup.map (n := Fin n) f
    have e0 : G (mσ _ g).B c0 = c0 := hfix g hg
    have e1 : G (mσ _ g).B δ.A0 = δ.A0 := Units.ext (hR.fixA0 g hg)
    have e2 : G (mσ _ g).B (G (mφ p A).B c0) = G (mφ p A).B (G (mσ _ g).B c0) :=
      Units.ext (Matrix.ext fun i j => σB_φB g _)
    have : G (mσ _ g).B (c0⁻¹ * δ.A0 * G (mφ p A).B c0) = c0⁻¹ * δ.A0 * G (mφ p A).B c0 := by
      rw [map_mul, map_mul, map_inv, e2, e0, e1]
    exact congrArg Units.val this
  fixγ := fun g hg => chg_fixγ hD (hfix g (hR.le hg)) (hR.fixγ g hg)
  res := fun g hg => by
    obtain ⟨r, r1, r2⟩ := hR.res g hg
    exact ⟨r, r1, chg_inv (hfix g (hR.le hg)) r2⟩

theorem isAttachedWithin_chg (hD : T.DeRhamRingEmbedding p (OE E')) {δ : Dat lam' o'} {c0 : GL (Fin n) (BmaxPlusWithCoefficients p (OE E'))}
    (s0 : ∀ i j, Smooth (fun g => (mσ (OE E') g).B) (c0.val i j)) (hfix : IsGaloisFixedMatrix 𝒦 c0)
    (hrng : ∀ i j, ∃ z, (c0⁻¹).val i j = rB p (OE E') z) {ρ : LRep p n}
    (a : IsAttachedWithin 𝒦 M ϖ δ ρ) : IsAttachedWithin 𝒦 M ϖ (chg hD δ c0 s0) ρ := by
  intro κ m
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, o1, r1⟩ := a κ m
  refine ⟨chg hD δ₁ c0 s0, H₁, ρ₁, ?_, fun i j => ?_, galOnK_chg hD s0 g1 hfix, o1, r1⟩
  · change c0⁻¹ * δ₁.A0 * _ = c0⁻¹ * δ.A0 * _
    rw [a1]
  · change IsSmallInDeRham p _ κ m ((((Matrix.GeneralLinearGroup.map (ιH hD) c0)⁻¹ * δ₁.γ).val -
      ((Matrix.GeneralLinearGroup.map (ιH hD) c0)⁻¹ * δ.γ).val) i j)
    rw [Units.val_mul, Units.val_mul, ← Matrix.mul_sub, Matrix.mul_apply]
    refine deRhamSmall_sum _ _ fun k _ => ?_
    obtain ⟨z, hz⟩ := hrng i k
    have : ((Matrix.GeneralLinearGroup.map (ιH hD) c0)⁻¹).val i k = coeffAinfToBdRPlus p _ z := by
      rw [← map_inv, ← deRhamEmbedding_toBmax hD, ← hz]; rfl
    rw [this]
    exact deRhamSmall_map_mul z (n1 k j)
end att

set_option maxHeartbeats 1600000 in
theorem conj_map_eq (o : OE E →ₐ[ℤ_[p]] A) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (C : GL (Fin n) (IntegersTensorAinf E)) :
    (C⁻¹.val * 𝒜 * C.val.map (coeffTensorMap _ φA)).map (toR o) =
      (Matrix.GeneralLinearGroup.map (toR o) C)⁻¹.val * 𝒜.map (toR o) *
        (Matrix.GeneralLinearGroup.map (toR o) C).val.map (mφ p A).R := by
  rw [Matrix.map_mul, Matrix.map_mul]
  have e1 : C⁻¹.val.map (toR o) = (Matrix.GeneralLinearGroup.map (toR o) C)⁻¹.val := by
    rw [← map_inv]; rfl
  have e2 : (C.val.map (coeffTensorMap _ φA)).map (toR o) =
      (Matrix.GeneralLinearGroup.map (toR o) C).val.map (mφ p A).R :=
    Matrix.ext fun i j => (tensorAinfMap_frobenius o (C.val i j)).symm
  rw [e1, e2]

theorem isGaloisFixedMatrix_of_mem_breuilKisin {𝒦 : PadicCoeffField p} {u : Fl p} (hu1 : nF u < 1) (o : OE E →ₐ[ℤ_[p]] A) (C : GL (Fin n) (IntegersTensorAinf E))
    (hC : ∀ i j, C.val i j ∈ BreuilKisinCoeffSubmodule 𝒦 E u) :
    IsGaloisFixedMatrix 𝒦 (Matrix.GeneralLinearGroup.map (fz A) (Matrix.GeneralLinearGroup.map (toR o) C)) :=
  fun g hg => Units.ext (Matrix.ext fun i j => by
    change (mσ A g).B (fz A (toR o (C.val i j))) = fz A (toR o (C.val i j))
    exact c0_fix hu1 o (hC i j) hg)

theorem rng_of (c : GL (Fin n) (AinfWithCoefficients p A)) (i j : Fin n) :
    ∃ z, ((Matrix.GeneralLinearGroup.map (fz A) c)⁻¹).val i j = rB p A z := by
  refine ⟨((mφ p A).R.comp (mπ p A).R) (c⁻¹.val i j), ?_⟩
  rw [← map_inv]
  rfl

theorem niceR_of {𝒦 : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] {u : Fl p} (hu1 : nF u < 1)
    (o : OE E →ₐ[ℤ_[p]] A) (C : GL (Fin n) (IntegersTensorAinf E)) (hC : ∀ i j, C.val i j ∈ BreuilKisinCoeffSubmodule 𝒦 E u) (i j : Fin n) :
    IsNiceWithCoefficients ((Matrix.GeneralLinearGroup.map (toR o) C).val i j) :=
  O.niceR_toR_of_mem_NT o (O.mem_niceTensor_iff_nice.2 (nice_Sfr fl1 (coeffAinfFacts_holds p) inferInstance inferInstance hu1 (hC i j)))

set_option maxHeartbeats 800000 in
theorem datConj (𝒦 M : PadicCoeffField p) [FiniteDimensional ℚ_[p] 𝒦] {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E']
    (hE : E ≤ E') {lam' : Sg E → Fin n → ℕ} (ϖ : OE E) {u : Fl p} (hu1 : nF u < 1)
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (C : GL (Fin n) (IntegersTensorAinf E)) (hC : ∀ i j, C.val i j ∈ BreuilKisinCoeffSubmodule 𝒦 E u)
    (δ : Dat lam' (inc hE)) (H : Subgroup (Γ p)) (ρ : LRep p n)
    (d : IsDatOf (𝒜.map (toR (inc hE))) δ) (hR : Rational 𝒦 M ϖ δ H) (a : IsAttachedWithin 𝒦 M ϖ δ ρ) :
    ∃ δ' : Dat lam' (inc hE),
      IsDatOf ((C⁻¹.val * 𝒜 * C.val.map (coeffTensorMap _ φA)).map (toR (inc hE))) δ' ∧
      Rational 𝒦 M ϖ δ' H ∧ IsAttachedWithin 𝒦 M ϖ δ' ρ := by
  have hA : Coef p (OE E') := (PadicHodge.nat.fin E' inferInstance).1
  have hD : T.DeRhamRingEmbedding p (OE E') := PadicHodge.drs _ hA
  have hc := niceR_of hu1 (inc hE) C hC
  have hfix := isGaloisFixedMatrix_of_mem_breuilKisin hu1 (inc hE) C hC
  refine ⟨chg hD δ _ (s0_of hc), ?_, rational_chg hD _ hR hfix,
    isAttachedWithin_chg hD _ hfix (rng_of _) a⟩
  rw [conj_map_eq]
  exact conjDat hD _ hc d

end ArtinAllFieldsProofs.FrobeniusConjugateBasisChange
