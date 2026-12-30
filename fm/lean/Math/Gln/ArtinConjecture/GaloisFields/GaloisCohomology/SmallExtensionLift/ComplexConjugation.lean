import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.ArchimedeanCocycle
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint
section
variable {A : Type} [CommRing A] {J : Ideal A} {n : ℕ}

def actAddMonoidHom (δ s : Qb) (g : G) : Matrix (Fin n) (Fin n) J →+ Matrix (Fin n) (Fin n) J :=
  ⟨⟨act δ s g, act_zero δ s g⟩, act_add δ s g⟩

def actFn (u : ℤˣ) (b : Bool) (x : Matrix (Fin n) (Fin n) J) : Matrix (Fin n) (Fin n) J :=
  fun i j => (eps n u i * eps n u j) • (if b then x i j else -x j i)

lemma actFn_add (u : ℤˣ) (b : Bool) (x y : Matrix (Fin n) (Fin n) J) :
    actFn u b (x + y) = actFn u b x + actFn u b y := by
  ext1 i j; cases b
  · simp only [actFn, Bool.false_eq_true, if_false, Matrix.add_apply, neg_add, smul_add]
  · simp only [actFn, if_true, Matrix.add_apply, smul_add]

def actF (u : ℤˣ) (b : Bool) : Matrix (Fin n) (Fin n) J →+ Matrix (Fin n) (Fin n) J :=
  ⟨⟨actFn u b, by ext1 i j; simp [actFn]⟩, actFn_add u b⟩

lemma actAddMonoidHom_eq (δ s : Qb) (g : G) : actAddMonoidHom (J := J) (n := n) δ s g = actF (chi s g) (decide (g δ = δ)) := by
  refine AddMonoidHom.ext fun x => ?_
  show act δ s g x = actFn (chi s g) (decide (g δ = δ)) x
  ext1 i j
  by_cases h : g δ = δ <;> simp [act, actFn, h]

lemma act_Act (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Matrix (Fin n) (Fin n) J)] (hp7 : 7 ≤ p)
    {δ s : Qb} (hδ : ∃ q : ℚ, δ ^ 2 = (q : Qb)) (hδ0 : δ ≠ 0) (hs : ∃ q : ℚ, s ^ 2 = (q : Qb)) (hs0 : s ≠ 0)
    {F : Fld} (hF : FiniteDimensional ℚ F) : Act p (actAddMonoidHom (J := J) (n := n) δ s) F := by
  refine ⟨hF, fun g _ h _ x => act_mul hδ hδ0 hs hs0 g h x, ⟨IntermediateField.adjoin ℚ {δ} ⊔ IntermediateField.adjoin ℚ {s},
    fd_sup (fd_adjoin δ) (fd_adjoin s), fun h hh x => ?_⟩, ⟨(({1, -1} : Finset ℤˣ) ×ˢ ({true, false} : Finset Bool)).image
      fun ub => actF ub.1 ub.2, ?_, fun g _ => ?_⟩⟩
  · have h1 := (mem_Gal_sup (k := IntermediateField.adjoin ℚ {δ}) (k' := IntermediateField.adjoin ℚ {s})).1 hh.1
    exact act_triv (mem_Gal_adjoin.1 h1.1) (mem_Gal_adjoin.1 h1.2) x
  · calc _ ≤ (({1, -1} : Finset ℤˣ) ×ˢ ({true, false} : Finset Bool)).card := Finset.card_image_le
      _ ≤ 2 * 2 := by rw [Finset.card_product]; exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
      _ < p := by omega
  · rw [actAddMonoidHom_eq]
    refine Finset.mem_image.2 ⟨(chi s g, decide (g δ = δ)), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · unfold chi; split_ifs <;> simp
    · cases decide (g δ = δ) <;> simp

lemma cong_of_over (hJ : J ≤ Ring.jacobson A) {δ s : Qb} {F : Fld} {r : Rep n (A ⧸ J)} (hr : IsLift δ s F r)
    {σ : Rep n A} {g : G} (hg : g ∈ Gal F) (ho : push (Ideal.Quotient.mk J) σ g = r g) :
    Cong (Ring.jacobson A) (σ g).val (sg n A (chi s g)) := by
  intro i j
  rw [← mk_mem_jac J hJ]
  have := hr.red g hg i j
  rw [← ho] at this
  convert this using 1
  simp only [push, Matrix.GeneralLinearGroup.map, map_sub, sg, Matrix.diagonal_apply]
  simp only [RingHom.mapMatrix_apply, Units.coe_map, MonoidHom.coe_coe, Matrix.map_apply]
  congr 1; split_ifs <;> simp

lemma adjointAction_eq_actAddMonoidHom (hm : Ring.jacobson A * J = ⊥) (hJ : J ≤ Ring.jacobson A) {δ s : Qb} {F : Fld}
    {r : Rep n (A ⧸ J)} (hr : IsLift δ s F r) {σ : Rep n A} {g : G} (hg : g ∈ Gal F)
    (ho : push (Ideal.Quotient.mk J) σ g = r g) (x : Matrix (Fin n) (Fin n) J) :
    adM δ σ g x = actAddMonoidHom δ s g x := adjointAction_eq_act_of_cong hm (cong_of_over hJ hr hg ho) x
end

lemma cc_spec (φ : Qb →+* ℂ) : ∀ z, φ (ccOf φ z) = (starRingEnd ℂ) (φ z) :=
  Classical.epsilon_spec (p := fun c : G => ∀ z, φ (c z) = (starRingEnd ℂ) (φ z)) (exists_conj φ)

lemma cc_sq (φ : Qb →+* ℂ) : ccOf φ * ccOf φ = 1 := by
  ext z; exact φ.injective (by simp [AlgEquiv.mul_apply, cc_spec])

lemma cc_tr {F : Fld} (hF : TR F) (φ : Qb →+* ℂ) : ccOf φ ∈ Gal F := by
  have := hF.2
  exact mem_Gal.2 fun x hx => φ.injective ((cc_spec φ x).trans (RingHom.congr_fun (NumberField.InfinitePlace.isReal_mk_iff.1
    (NumberField.IsTotallyReal.isReal (.mk (φ.comp (algebraMap F Qb))))) ⟨x, hx⟩))

lemma cc_moves {δ : Qb} (hδ : ∃ d : ℚ, 0 < d ∧ δ ^ 2 = -(d : Qb)) (φ : Qb →+* ℂ) : ccOf φ δ ≠ δ := by
  obtain ⟨d, hd, e⟩ := hδ
  intro h
  have h1 : (starRingEnd ℂ) (φ δ) = φ δ := by rw [← cc_spec, h]
  have h2 : (φ δ) ^ 2 = -(d : ℂ) := by rw [← map_pow, e]; simp
  have h3 : (φ δ).im = 0 := by
    have := congrArg Complex.im h1; simp at this; linarith
  have h4 : ((φ δ) ^ 2).re = (φ δ).re ^ 2 := by simp [pow_two, h3]
  rw [h2] at h4; simp at h4
  nlinarith [sq_nonneg (φ δ).re, (show (0 : ℝ) < d by exact_mod_cast hd)]

lemma exists_emb : ∃ φ : Qb →+* ℂ, True := by
  obtain ⟨φ, -⟩ := exists_ext ⊥ ((algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ Qb).toRingHom)
  exact ⟨φ, trivial⟩

lemma exists_c {δ s : Qb} {F : Fld} (hok : Ok δ s F) : ∃ c ∈ Gal F, c δ ≠ δ ∧ c * c = 1 := by
  obtain ⟨φ, -⟩ := exists_emb
  exact ⟨ccOf φ, cc_tr hok.tr φ, cc_moves hok.im φ, cc_sq φ⟩
end ArtinGaloisProofs.QuadraticCharacterAdjoint
