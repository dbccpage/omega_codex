import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.ResidualPotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ du md)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.PrimeFieldRepresentation
variable {l : ℕ} [Fact l.Prime]
def it {A : Type} [CommRing A] (s : GL (Fin 2) A) : GL (Fin 2) A :=
  ⟨(s⁻¹.val)ᵀ, s.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

theorem invTranspose_mul₃ {A : Type} [CommRing A] (a b : GL (Fin 2) A) : it (a * b) = it a * it b :=
  Units.ext (by simp [it, mul_inv_rev, Matrix.transpose_mul])

theorem invTranspose_one {A : Type} [CommRing A] : it (1 : GL (Fin 2) A) = 1 := Units.ext (by simp [it])

theorem invTranspose_invTranspose₄ {A : Type} [CommRing A] (a : GL (Fin 2) A) : it (it a) = a := Units.ext (by
  show (((it a)⁻¹).val)ᵀ = a.val
  show (a.valᵀ)ᵀ = a.val
  simp)

theorem eq_of_invTranspose_eq {A : Type} [CommRing A] {a b : GL (Fin 2) A} (h : it a = it b) : a = b := by
  rw [← invTranspose_invTranspose₄ a, h, invTranspose_invTranspose₄]

theorem det_invTranspose_mul_det {A : Type} [CommRing A] (a : GL (Fin 2) A) : (it a).val.det * a.val.det = 1 := by
  show ((a⁻¹.val)ᵀ).det * a.val.det = 1
  rw [Matrix.det_transpose, ← Matrix.det_mul, ← Units.val_mul]; simp

abbrev io (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := EllipticTateModule.InertiaUnipotent.io l
abbrev mp (l : ℕ) [Fact l.Prime] : GL (Fin 2) (ZMod l) →* GL (Fin 2) (kl l) := Matrix.GeneralLinearGroup.map (io l)

theorem mp_inj {a b : GL (Fin 2) (ZMod l)} (h : mp l a = mp l b) : a = b := Units.ext (by
  ext i j
  exact (io l).injective (congrArg (fun s : GL (Fin 2) (kl l) => s.val i j) h))

theorem mp_invTranspose (a : GL (Fin 2) (ZMod l)) : mp l (it a) = it (mp l a) := Units.ext (by
  ext i j
  show io l ((a⁻¹).val j i) = ((mp l a)⁻¹).val j i
  rw [← map_inv]; rfl)

theorem lift_ex (s : GL (Fin 2) (kl l)) (h : entriesInPrimeField l s) : ∃ t, mp l t = s := by
  have e : ∀ i j, ∃ y : ZMod l, io l y = s.val i j := fun i j =>
    (bot_le : (⊥ : Subfield (kl l)) ≤ (io l).fieldRange) (h i j)
  choose f hf using e
  have hm : (Matrix.of f).map (io l) = s.val := by ext i j; exact hf i j
  have d : (Matrix.of f).det ≠ 0 := fun z => by
    have : (s.val).det = 0 := by rw [← hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]
    exact (Matrix.isUnits_det_units s).ne_zero this
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ d, Units.ext hm⟩

theorem io_eb_eq_ek (g : G) : io l (eb l g) = ek l g := by
  rw [ek, ← map_natCast (io l), ZMod.natCast_zmod_val]

theorem ex_r {F : Fld} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)} (rs : LargeResidualData entriesInPrimeField F ρb k₀ Y)
    (dt : ∀ g ∈ Gal F, ek l g * (ρb g).val.det = 1) : ∃ r : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) r ∧
      (∀ g ∈ Gal F, (r g).val.det = eb l g) ∧ ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹ := by
  have ex : ∀ g : G, ∃ t, g ∈ Gal F → mp l t = Y⁻¹ * ρb g * Y := fun g => by
    by_cases h : g ∈ Gal F
    · obtain ⟨t, ht⟩ := lift_ex _ (rs.cnd g h)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun c => (h c).elim⟩
  choose t ht using ex
  have hm := rs.fz.1
  have tm : ∀ a ∈ Gal F, ∀ b ∈ Gal F, t (a * b) = t a * t b := fun a ha b hb => mp_inj (by
    rw [map_mul, ht a ha, ht b hb, ht _ (mul_mem ha hb), hm a ha b hb]; group)
  obtain ⟨N, fN, kN⟩ := rs.fz.2
  refine ⟨fun g => it (t g), ⟨fun a ha b hb => by simp only [tm a ha b hb, invTranspose_mul₃], N, fN, fun g hg => ?_⟩,
    fun g hg => ?_, fun g hg => ?_⟩
  · have : t g = 1 := mp_inj (by rw [ht g hg.1, kN g hg, map_one]; group)
    simp [this, invTranspose_one]
  · apply (io l).injective
    have a := det_invTranspose_mul_det (t g)
    have b := dt g hg
    have c : (ρb g).val.det = io l (t g).val.det := by
      have : (mp l (t g)).val.det = io l (t g).val.det := (RingHom.map_det (io l) _).symm
      rw [← this, ht g hg]
      have y : (Y.val).det ≠ 0 := (Matrix.isUnits_det_units Y).ne_zero
      simp [Matrix.det_mul, mul_comm, y]
    have a' := congrArg (io l) a
    rw [map_mul, map_one] at a'
    rw [io_eb_eq_ek]
    rw [c] at b
    have u : io l (t g).val.det ≠ 0 := fun z => by simp [z] at b
    exact mul_right_cancel₀ u (a'.trans b.symm)
  · rw [invTranspose_invTranspose₄, ht g hg]; group

theorem red_dual_eq_mp_invTranspose (ρ : Rep 2 ℤ_[l]) (g : G) : red (du ρ) g = mp l (it (md ρ g)) := Units.ext (by
  ext i j
  show residue (Ol l) (EllipticTateModule.zO l (((ρ g)⁻¹).val j i)) = io l (((md ρ g)⁻¹).val j i)
  rw [EllipticTateModule.InertiaUnipotent.res]; rfl)

theorem iso_red {H : Subgroup G} {ρb : Rep 2 (kl l)} {Y : GL (Fin 2) (kl l)} {r : Rep 2 (ZMod l)} {ρ : Rep 2 ℤ_[l]}
    (h : ∀ g ∈ H, ρb g = Y * mp l (it (r g)) * Y⁻¹) (i : Iso H (md ρ) r) : Iso H ρb (red (du ρ)) := by
  obtain ⟨Z, hZ⟩ := i
  refine ⟨(mp l (it Z))⁻¹ * Y⁻¹, fun g hg => ?_⟩
  have e : it (Z⁻¹) = (it Z)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← invTranspose_mul₃]; simp [invTranspose_one]
  rw [h g hg, hZ g hg, red_dual_eq_mp_invTranspose, invTranspose_mul₃, invTranspose_mul₃, e, map_mul, map_mul, map_inv]
  group
theorem exists_galois_field_split_quadratic_compositum {F K' : Fld} {S : Finset (Ideal Zb)} (tK : TR K') (gF : GalOver F K')
    (hS : ∀ P ∈ S, P.IsMaximal ∧ Dec P ≤ Gal K') :
    ∃ K E₀ : Fld, GalOver F K ∧ K' ≤ K ∧ IsAdmissibleBasePair K E₀ ∧ ∀ P ∈ S, Dec P ≤ Gal (K ⊔ E₀) := by
  have ex : ∀ P : S, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P.1 := fun P => by
    have := (hS P.1 P.2).1
    obtain ⟨p, hp, h⟩ := exists_prime_under P.1
    exact ⟨p, hp, h⟩
  choose p hp hP using ex
  let Bp : Finset ℕ := Finset.univ.image p
  obtain ⟨d, δ, dp, -, d7, dδ, spE, inE⟩ := SmoothingRotationAverages.exD Bp 1
  obtain ⟨d₁, δ₁, d1p, dd, -, dδ₁, spE₁, inE₁⟩ := SmoothingRotationAverages.exD Bp d
  set E₀ := IntermediateField.adjoin ℚ {δ} with hE₀
  set x := δ * δ₁ with hx
  have x2 : x ^ 2 = ((d * d₁ : ℕ) : Qb) := by rw [hx, mul_pow, dδ, dδ₁]; push_cast; ring
  have dpos : 0 < d * d₁ := Nat.mul_pos dp.pos d1p.pos
  have δ₁0 : δ₁ ≠ 0 := fun z => by
    rw [z] at dδ₁
    have : (d₁ : Qb) = 0 := by simpa using dδ₁.symm
    exact d1p.ne_zero (by exact_mod_cast this)
  have t₀ : TR (K' ⊔ IntermediateField.adjoin ℚ {x}) := (EllipticTateModule.InertPlaceTraceZero.quadratic_adjoin_sqrt_imaginary_or_real K' (d * d₁) x tK dpos).2 x2
  refine ⟨K' ⊔ IntermediateField.adjoin ℚ {x}, E₀, ⟨gF.1.trans le_sup_left, fun g hg k hk => ?_⟩, le_sup_left,
    EllipticTateModule.SolubleExtensionBadPlaces.bs t₀ ⟨d, δ, d7, dδ, rfl⟩ (fun P hP g hg => ?_) ⟨d * d₁, x, SmoothingRotationAverages.not_sq dp d1p dd.ne, ?_, x2⟩,
    fun P hS' g hg => ?_⟩
  · obtain ⟨k1, k2⟩ := mem_Gal_sup.1 hk
    exact mem_Gal_sup.2 ⟨gF.2 g hg k k1, mem_Gal_adjoin.2 (SmoothingRotationAverages.conj_x x2 g k (mem_Gal_adjoin.1 k2))⟩
  · by_cases hd : (d : Zb) ∈ P
    · have h1 : (d₁ : Zb) ∉ P := fun c => SmoothingRotationAverages.two_primes hP dp d1p dd.ne hd c
      have e1 : g δ₁ = δ₁ := mem_Gal_adjoin.1 (inE₁ P hP h1 hg.1)
      have e2 : g x = x := mem_Gal_adjoin.1 (mem_Gal_sup.1 hg.2).2
      rw [hx, map_mul, e1] at e2
      exact mem_Gal_adjoin.2 (mul_right_cancel₀ δ₁0 e2)
    · exact inE P hP hd hg.1
  · exact (le_sup_right : _ ≤ K' ⊔ IntermediateField.adjoin ℚ {x}) (IntermediateField.mem_adjoin_simple_self ℚ x)
  · have m : p ⟨P, hS'⟩ ∈ Bp := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have a := spE _ m (hp _) P (hS P hS').1 (hP ⟨P, hS'⟩) hg
    have b := spE₁ _ m (hp _) P (hS P hS').1 (hP ⟨P, hS'⟩) hg
    exact mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨(hS P hS').2 hg, mem_Gal_adjoin.2 (by
      rw [hx, map_mul, mem_Gal_adjoin.1 a, mem_Gal_adjoin.1 b])⟩, a⟩

theorem not_scalar {F : Fld} {ρb : Rep 2 (kl l)} (l2 : l ≠ 2) (hm : IsHom (Gal F) ρb) {c : G} (hc : IsComplexConjugation₄ c) (cF : c ∈ Gal F)
    (d : ek l c * (ρb c).val.det = 1) (z : kl l) : (ρb c).val ≠ z • 1 := fun e => by
  have e1 : ek l c = -1 := by rw [← io_eb_eq_ek, SmoothingRotationAverages.eb_eq_neg_one_of_Cc hc, map_neg, map_one]
  have e2 : ρb c * ρb c = 1 := by
    rw [← hm c cF c cF, SmoothingRotationAverages.cc_sq hc]; exact SmoothingRotationAverages.hom_one hm
  have e3 : z * z = 1 := by
    have := congrArg (fun s : GL (Fin 2) (kl l) => s.val 0 0) e2
    simpa [e, Matrix.mul_apply, Fin.sum_univ_two] using this
  have e4 : (ρb c).val.det = z * z := by rw [e, Matrix.det_fin_two]; simp
  rw [e1, e4, e3] at d
  have two : (io l) 2 = 0 := by rw [map_ofNat]; linear_combination -d
  have z2 : (2 : ZMod l) = 0 := (io l).injective (by rw [two, map_zero])
  have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast z2
  exact l2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 l).1 this))
end TotallyRealModularity.PrimeFieldRepresentation
