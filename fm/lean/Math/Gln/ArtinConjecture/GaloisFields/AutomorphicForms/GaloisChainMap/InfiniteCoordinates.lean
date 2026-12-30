import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section phi
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def resE (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ resE D ι = j.comp (B.E.val : B.E →+* DworkFamily.St.Qb) := by
  constructor
  · intro h
    ext y
    exact h (IntermediateField.inclusion D.hEK y) y.2
  · intro h x hx
    have := RingHom.congr_fun h ⟨x, hx⟩
    exact this

theorem two_emb (a b c : B.E →+* ℂ) (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra hc
  simp only [not_or] at hc
  have hcard : Fintype.card (B.E →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card]; exact B.dE
  have : ({a, b, c} : Finset (B.E →+* ℂ)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hc.2)]
    simp [hab, Ne.symm hc.1]
  have := Finset.card_le_univ ({a, b, c} : Finset (B.E →+* ℂ))
  omega

theorem restrict_conjEmbedding_ne (ι : D.K →+* ℂ) : resE D (cj D ι) ≠ resE D ι := by
  intro h
  have hc : (InfinitePlace.mk (resE D ι)).IsComplex := IsTotallyComplex.isComplex _
  rw [InfinitePlace.isComplex_mk_iff] at hc
  apply hc
  rw [NumberField.ComplexEmbedding.isReal_iff]
  exact h

theorem cmType_conjEmbedding_iff₂ (ι : D.K →+* ℂ) : Phi D j (cj D ι) ↔ ¬ Phi D j ι := by
  rw [phi_iff, phi_iff]
  constructor
  · intro h1 h2
    exact restrict_conjEmbedding_ne D ι (h1.trans h2.symm)
  · intro h
    rcases two_emb (j.comp (B.E.val : B.E →+* DworkFamily.St.Qb)) (resE D ι) (resE D (cj D ι)) (Ne.symm h) with h' | h'
    · exact h'
    · exact absurd h' (restrict_conjEmbedding_ne D ι)

theorem conjEmbedding_conjEmbedding₂ (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by
  ext x; simp [cj]

theorem conjEmbedding_comp (ι : D.K →+* ℂ) (gK : D.K →+* D.K) : (cj D ι).comp gK = cj D (ι.comp gK) := rfl

end phi
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section phig
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem cmType_comp_galois_iff (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (hgK : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb))
    (ι : D.K →+* ℂ) : Phi D j (ι.comp gK) ↔ (Phi D j ι ↔ g ∈ DworkFamily.St.Gal B.E) := by
  by_cases hg : g ∈ DworkFamily.St.Gal B.E
  · have : resE D (ι.comp gK) = resE D ι := by
      ext y
      have hy : gK (IntermediateField.inclusion D.hEK y) = IntermediateField.inclusion D.hEK y := by
        apply Subtype.ext
        rw [hgK]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ y.2
      simp only [resE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact congrArg ι hy
    rw [phi_iff, phi_iff, this]; simp [hg]
  · have hne : resE D (ι.comp gK) ≠ resE D ι := by
      intro h
      apply hg
      rw [DworkFamily.St.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := RingHom.congr_fun h ⟨x, hx⟩
      simp only [resE, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      have h2 := ι.injective this
      have h3 := congrArg (fun z : D.K => (z : DworkFamily.St.Qb)) h2
      rw [hgK] at h3
      exact h3
    simp only [hg, iff_false]
    rw [phi_iff, phi_iff]
    constructor
    · intro h1 h2; exact hne (h1.trans h2.symm)
    · intro h
      rcases two_emb (j.comp (B.E.val : B.E →+* DworkFamily.St.Qb)) (resE D ι) (resE D (ι.comp gK)) (Ne.symm h) with h' | h'
      · exact h'
      · exact absurd h' hne

end phig

section adele
variable {B : Base} (D : Datum B)

theorem ext_cont (ι : D.K →+* ℂ) : Continuous (ext D ι) := by
  unfold ext; split_ifs
  · exact (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous
  · exact Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous

theorem ext_coe (ι : D.K →+* ℂ) (q : D.K) :
    ext D ι (algebraMap D.K (InfiniteAdeleRing D.K) q (InfinitePlace.mk ι)) = ι q := by
  have h0 : InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk ι)
      (algebraMap D.K (InfiniteAdeleRing D.K) q (InfinitePlace.mk ι)) = (InfinitePlace.mk ι).embedding q :=
    InfinitePlace.Completion.extensionEmbedding_coe _ _
  unfold ext; split_ifs with h
  · rw [h0, h]
  · rcases InfinitePlace.embedding_mk_eq ι with h' | h'
    · exact absurd h' h
    · simp only [RingHom.comp_apply, h0, h']
      simp [NumberField.ComplexEmbedding.conjugate_coe_eq]

def mkP {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S]
    (A : GL n R) (C : GL n S) : GL n (R × S) where
  val := Matrix.of fun a b => (A.val a b, C.val a b)
  inv := Matrix.of fun a b => ((A⁻¹).val a b, (C⁻¹).val a b)
  val_inv := by
    refine Matrix.ext fun a b => Prod.ext ?_ ?_
    · have := congrFun (congrFun A.mul_inv a) b
      simp only [Matrix.mul_apply, Matrix.of_apply, Prod.fst_sum, Prod.fst_mul] at this ⊢
      rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
    · have := congrFun (congrFun C.mul_inv a) b
      simp only [Matrix.mul_apply, Matrix.of_apply, Prod.snd_sum, Prod.snd_mul] at this ⊢
      rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
  inv_val := by
    refine Matrix.ext fun a b => Prod.ext ?_ ?_
    · have := congrFun (congrFun A.inv_mul a) b
      simp only [Matrix.mul_apply, Matrix.of_apply, Prod.fst_sum, Prod.fst_mul] at this ⊢
      rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
    · have := congrFun (congrFun C.inv_mul a) b
      simp only [Matrix.mul_apply, Matrix.of_apply, Prod.snd_sum, Prod.snd_mul] at this ⊢
      rw [this, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

theorem prodGL_val {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S]
    (A : GL n R) (C : GL n S) (a b : n) : (mkP A C).val a b = (A.val a b, C.val a b) := rfl

theorem map_val {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (X : GL n R) (a b : n) : (Matrix.GeneralLinearGroup.map f X).val a b = f (X.val a b) := rfl

theorem invTransposeGL_val {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (X : GL n R) (a b : n) : (inverseTransposeHom₄ X).val a b = (X⁻¹).val b a := rfl

theorem invTransposeGL_invTransposeGL {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (X : GL n R) :
    inverseTransposeHom₄ (inverseTransposeHom₄ X) = X := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [invTransposeGL_val, ← map_inv, invTransposeGL_val, inv_inv]

end adele
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section auto
variable {B : Base} (D : Datum B)

theorem invTransposeGL_map {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (X : GL n R) : inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map f X) = Matrix.GeneralLinearGroup.map f (inverseTransposeHom₄ X) := by
  refine Units.ext (Matrix.ext fun p q => ?_)
  rw [invTransposeGL_val, ← map_inv]; rfl

theorem gl_empty {n : Type} [Fintype n] [DecidableEq n] [IsEmpty n] {R : Type} [CommRing R] (X Y : GL n R) :
    X = Y := Units.ext (Matrix.ext fun p => isEmptyElim p)

def pr (y : InfiniteAdeleRing D.K) (z : FiniteAdeleRing (𝓞 D.K) D.K) : AdeleRing (𝓞 D.K) D.K := (y, z)

def fs : AdeleRing (𝓞 D.K) D.K →+* InfiniteAdeleRing D.K := RingHom.fst _ _
def sn : AdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _
theorem infinitePart_adeleMk (y : InfiniteAdeleRing D.K) (z : FiniteAdeleRing (𝓞 D.K) D.K) : fs D (pr D y z) = y := rfl
theorem sn_pr_eq_finite_part (y : InfiniteAdeleRing D.K) (z : FiniteAdeleRing (𝓞 D.K) D.K) : sn D (pr D y z) = z := rfl
theorem eq_pr_fs_sn (x : AdeleRing (𝓞 D.K) D.K) : x = pr D (fs D x) (sn D x) := rfl

theorem adeleMk_mul (y y' : InfiniteAdeleRing D.K) (z z' : FiniteAdeleRing (𝓞 D.K) D.K) :
    pr D y z * pr D y' z' = pr D (y * y') (z * z') := rfl
theorem adeleMk_add (y y' : InfiniteAdeleRing D.K) (z z' : FiniteAdeleRing (𝓞 D.K) D.K) :
    pr D y z + pr D y' z' = pr D (y + y') (z + z') := rfl
theorem adeleMk_sub (y y' : InfiniteAdeleRing D.K) (z z' : FiniteAdeleRing (𝓞 D.K) D.K) :
    pr D y z - pr D y' z' = pr D (y - y') (z - z') := rfl
theorem one_eq_adeleMk : (1 : AdeleRing (𝓞 D.K) D.K) = pr D 1 1 := rfl
theorem adeleMk_eta (x : AdeleRing (𝓞 D.K) D.K) : x = pr D x.1 x.2 := rfl
theorem adeleMk_fst (y : InfiniteAdeleRing D.K) (z : FiniteAdeleRing (𝓞 D.K) D.K) : (pr D y z).1 = y := rfl
theorem adeleMk_snd (y : InfiniteAdeleRing D.K) (z : FiniteAdeleRing (𝓞 D.K) D.K) : (pr D y z).2 = z := rfl
theorem two_eq_adeleMk : (2 : AdeleRing (𝓞 D.K) D.K) = pr D 2 2 := by
  rw [show (2 : AdeleRing (𝓞 D.K) D.K) = 1 + 1 by norm_num, one_eq_adeleMk, adeleMk_add]; congr 1 <;> norm_num
theorem algebraMap_eq_adeleMk (q : D.K) : algebraMap D.K (AdeleRing (𝓞 D.K) D.K) q =
    pr D (algebraMap D.K (InfiniteAdeleRing D.K) q) (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) q) := rfl
theorem adeleMk_congr {y y' : InfiniteAdeleRing D.K} {z z' : FiniteAdeleRing (𝓞 D.K) D.K} (h1 : y = y') (h2 : z = z') :
    pr D y z = pr D y' z' := by rw [h1, h2]

theorem two_unit_fin : (2 : FiniteAdeleRing (𝓞 D.K) D.K) * algebraMap D.K _ (2⁻¹) = 1 := by
  rw [← map_ofNat (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

theorem ae_of (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
    (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K)
    (a' : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
    (hAh : ∀ u, Ah u = if g ∈ DworkFamily.St.Gal B.E then Matrix.GeneralLinearGroup.map (a' : _ →+* _) u
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (a' : _ →+* _) u))
    (hA : IsGamA D g gK Ah a) (hN : 0 < D.N) :
    a (pr D 1 0) = pr D 1 0 := by
  set i0 : Fin D.N := ⟨0, hN⟩
  have hc : (2 : FiniteAdeleRing (𝓞 D.K) D.K) * algebraMap D.K _ (2⁻¹) = 1 := two_unit_fin D
  let t2 : (FiniteAdeleRing (𝓞 D.K) D.K)ˣ := ⟨2, algebraMap D.K _ (2⁻¹), hc, by rw [mul_comm]; exact hc⟩
  let ut : (AdeleRing (𝓞 D.K) D.K)ˣ := ⟨pr D 1 2, pr D 1 (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) (2⁻¹)),
    by rw [adeleMk_mul, one_eq_adeleMk, mul_one, hc], by rw [adeleMk_mul, one_eq_adeleMk, mul_one, mul_comm, hc]⟩
  let sF : FiniteAdeleRing (𝓞 D.K) D.K →* Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) :=
    (Matrix.scalar (Fin D.N)).toMonoidHom
  let sA : AdeleRing (𝓞 D.K) D.K →* Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K) :=
    (Matrix.scalar (Fin D.N)).toMonoidHom
  let u : FiniteAdelicGL₁₁ D := Units.map sF t2
  let h : RamanujanSelberg.G D.K D.N := Units.map sA ut
  have hv : ∀ p q, h.val p q = if p = q then pr D 1 2 else 0 := fun p q => by
    show Matrix.scalar (Fin D.N) (pr D 1 2) p q = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hvi : ∀ p q, (h⁻¹).val p q = if p = q then pr D 1 (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) (2⁻¹))
      else 0 := fun p q => by
    rw [← map_inv]
    show Matrix.scalar (Fin D.N) (pr D 1 (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) (2⁻¹))) p q = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  have uv : ∀ p q, u.val p q = if p = q then (2 : FiniteAdeleRing (𝓞 D.K) D.K) else 0 := fun p q => by
    show Matrix.scalar (Fin D.N) (2 : FiniteAdeleRing (𝓞 D.K) D.K) p q = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  have uvi : ∀ p q, (u⁻¹).val p q = if p = q then algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) (2⁻¹) else 0 :=
    fun p q => by
    rw [← map_inv]
    show Matrix.scalar (Fin D.N) (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K) (2⁻¹)) p q = _
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hf1 : IsFinPartA D u h := fun p q => by
    rw [hv, uv]; split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hf2 : IsFinPartA D u⁻¹ h⁻¹ := fun p q => by
    rw [hvi, uvi]; split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have key : a (pr D 1 2) = pr D 1 2 := by
    by_cases hg : g ∈ DworkFamily.St.Gal B.E
    · have := hA.2.2.2 u h hf1 i0 i0
      rw [hAh u, if_pos hg] at this
      unfold AhA at this; rw [if_pos hg] at this
      rw [map_val, map_val, hv, uv] at this
      simp only [if_true, map_ofNat] at this
      rw [eq_pr_fs_sn D (a (pr D 1 2)), show fs D (a (pr D 1 2)) = 1 from this.1,
        show sn D (a (pr D 1 2)) = 2 from this.2]
    · have := hA.2.2.2 u⁻¹ h⁻¹ hf2 i0 i0
      rw [hAh u⁻¹, if_neg hg] at this
      unfold AhA at this; rw [if_neg hg, MonoidHom.comp_apply] at this
      have e1 : (Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) h⁻¹)⁻¹ =
          Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) h := by
        rw [← map_inv, inv_inv]
      have e2 : (Matrix.GeneralLinearGroup.map (a' : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) u⁻¹)⁻¹ =
          Matrix.GeneralLinearGroup.map (a' : FiniteAdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K) u := by
        rw [← map_inv, inv_inv]
      rw [invTransposeGL_val, invTransposeGL_val, e1, e2, map_val, map_val, hv, uv] at this
      simp only [if_true, map_ofNat] at this
      rw [eq_pr_fs_sn D (a (pr D 1 2)), show fs D (a (pr D 1 2)) = 1 from this.1,
        show sn D (a (pr D 1 2)) = 2 from this.2]
  have h12 : pr D 1 0 = 2 - pr D 1 2 := by
    rw [two_eq_adeleMk, adeleMk_sub]; congr 1 <;> norm_num
  rw [h12, map_sub, key, map_ofNat]

variable {D}

theorem infinitePart_map_finiteAdele_eq_zero {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K} (he : a (pr D 1 0) = pr D 1 0)
    (z : FiniteAdeleRing (𝓞 D.K) D.K) : fs D (a (pr D 0 z)) = 0 := by
  have h1 : pr D 0 z = (1 - pr D 1 0) * pr D 0 z := by
    rw [one_eq_adeleMk, adeleMk_sub, adeleMk_mul]; congr 1 <;> simp
  rw [h1, map_mul, map_sub, map_one, he, map_mul (fs D), map_sub (fs D), map_one, infinitePart_adeleMk, sub_self, zero_mul]

theorem finitePart_map_infiniteAdele_eq_zero {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K} (he : a (pr D 1 0) = pr D 1 0)
    (y : InfiniteAdeleRing D.K) : sn D (a (pr D y 0)) = 0 := by
  have h1 : pr D y 0 = pr D 1 0 * pr D y 0 := by
    rw [adeleMk_mul]; congr 1 <;> simp
  rw [h1, map_mul, he, map_mul (sn D), sn_pr_eq_finite_part, zero_mul]

theorem a_fst {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K} (he : a (pr D 1 0) = pr D 1 0)
    (x : AdeleRing (𝓞 D.K) D.K) : fs D (a x) = fs D (a (pr D (fs D x) 0)) := by
  have h1 : x = pr D (fs D x) 0 + pr D 0 (sn D x) := by
    rw [adeleMk_add, add_zero, zero_add]; rfl
  conv_lhs => rw [h1]
  rw [map_add, map_add (fs D), infinitePart_map_finiteAdele_eq_zero he, add_zero]

theorem a_snd {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K} (he : a (pr D 1 0) = pr D 1 0)
    (x : AdeleRing (𝓞 D.K) D.K) : sn D (a x) = sn D (a (pr D 0 (sn D x))) := by
  have h1 : x = pr D (fs D x) 0 + pr D 0 (sn D x) := by
    rw [adeleMk_add, add_zero, zero_add]; rfl
  conv_lhs => rw [h1]
  rw [map_add, map_add (sn D), finitePart_map_infiniteAdele_eq_zero he, zero_add]

theorem a_coord {g : DworkFamily.St.AbsGaloisRat} {gK : D.K →+* D.K} {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D}
    {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K} (hA : IsGamA D g gK Ah a)
    (he : a (pr D 1 0) = pr D 1 0) (ι : D.K →+* ℂ) (y : InfiniteAdeleRing D.K) :
    ext D ι (fs D (a (pr D y 0)) (InfinitePlace.mk ι)) =
      ext D (ι.comp gK) (y (InfinitePlace.mk (ι.comp gK))) := by
  have hd := InfiniteAdeleRing.denseRange_algebraMap D.K
  have hc1 : Continuous fun y : InfiniteAdeleRing D.K => ext D ι (fs D (a (pr D y 0))
      (InfinitePlace.mk ι)) :=
    (ext_cont D ι).comp ((continuous_apply _).comp (continuous_fst.comp
      (hA.2.1.comp (Continuous.prodMk continuous_id continuous_const))))
  have hc2 : Continuous fun y : InfiniteAdeleRing D.K => ext D (ι.comp gK) (y (InfinitePlace.mk (ι.comp gK))) :=
    (ext_cont D _).comp (continuous_apply _)
  have := hd.equalizer hc1 hc2 (funext fun q => ?_)
  · exact congrFun this y
  have h1 : pr D (algebraMap D.K (InfiniteAdeleRing D.K) q) 0 = pr D 1 0 * algebraMap D.K (AdeleRing (𝓞 D.K) D.K) q := by
    rw [algebraMap_eq_adeleMk, adeleMk_mul, one_mul, zero_mul]
  simp only [Function.comp_apply]
  rw [h1, map_mul, he, hA.2.2.1 q, algebraMap_eq_adeleMk, adeleMk_mul, infinitePart_adeleMk, one_mul]
  rw [ext_coe, ext_coe]
  rfl

end auto
end ArtinGaloisProofs.GaloisConjugateCochains
