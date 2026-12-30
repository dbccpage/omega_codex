import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
namespace ArtinSoluble.R.Moduli
open Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {S Q Q' Z : Set (Place p)}

structure Fresh (Z Q : Set (Place p)) : Prop where
  primeSet : IsPrimeSet D.K Q
  mem : ∀ w ∈ Q, D.Good w ∧ w.IsDeep D.K ∧ ∀ g : 𝔾 p, g • w ∉ Z

def HoldsForLargeModuli (P : Set (Place p) → Prop) : Prop :=
  ∀ Z, (Place.char '' Z).Finite → ∃ Q, Fresh D Z Q ∧ ∀ S, D.IsGoodModulus S → Q ⊆ S → P S

variable {D}

theorem Fresh.union (h : Fresh D Z Q) (h' : Fresh D Z Q') : Fresh D Z (Q ∪ Q') :=
  ⟨h.1.union h'.1, fun w hw => hw.elim (h.2 w) (h'.2 w)⟩

theorem Fresh.anti (h : Fresh D Z Q) (hS : S ⊆ Z) : Fresh D S Q :=
  ⟨h.1, fun w hw => ⟨(h.2 w hw).1, (h.2 w hw).2.1, fun g e => (h.2 w hw).2.2 g (hS e)⟩⟩

theorem Fresh.notMem (h : Fresh D Z Q) {w} (hw : w ∈ Q) : w ∉ Z := by simpa using (h.2 w hw).2.2 1

theorem Fresh.isGoodModulus (h : Fresh D Z Q) (hS : D.IsGoodModulus S) : D.IsGoodModulus (S ∪ Q) :=
  ⟨⟨hS.toIsLevel.union h.1, hS.R_subset.trans Set.subset_union_left⟩,
    fun w hw hp => hw.elim (hS.good w · hp) fun e => (h.2 w e).1,
    fun w hw hp => hw.elim (hS.deep w · hp) fun e => (h.2 w e).2.1⟩

theorem Fresh.exists_cStable (h : Fresh D Z Q) : ∃ Q', Q ⊆ Q' ∧ Fresh D Z Q' ∧ D.CStable Q' := by
  have hP := isPrimeSet_primesOf D.Kc.toSubgroup h.1.finite
  refine ⟨primesOf D.Kc Q, fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩, ⟨hP.mono D.setting_le_conjugationFixedField, ?_⟩,
    hP.stable _ D.conjugation_mem_conjugationFixedField⟩
  rintro _ ⟨w, hw, g, hg, rfl⟩
  have hF := D.basicData_Kc_le_F hg
  refine ⟨(D.good_smul hF).2 (h.2 w hw).1, (h.2 w hw).2.1.conj fun x => ⟨fun e => ?_, D.conj_mem_K hF⟩,
    fun g' => mul_smul g' g w ▸ (h.2 w hw).2.2 _⟩
  simpa [mul_assoc] using D.conj_mem_K (inv_mem hF) e

theorem _root_.ArtinSoluble.R.Setting.IsGoodModulus.exists_cStable (hS : D.IsGoodModulus S) :
    ∃ S', S ⊆ S' ∧ D.IsGoodModulus S' ∧ D.CStable S' := by
  obtain ⟨Q, h1, h2, h3⟩ := Fresh.exists_cStable (D := D) (Z := ∅) ⟨hS.toIsPrimeSet.diff (isLevel_pPlaces _).stable,
    fun w hw => ⟨hS.good w hw.1 hw.2, hS.deep w hw.1 hw.2, fun _ => id⟩⟩
  refine ⟨_, Set.subset_union_left, h2.isGoodModulus hS, fun w hw => ?_⟩
  by_cases hp : w ∈ pPlaces p
  · exact .inl (hS.pPlaces_subset (by simpa))
  · exact .inr (h3 w (hw.elim (fun e => h1 ⟨e, hp⟩) id))

theorem HoldsForLargeModuli.and {P P' : Set (Place p) → Prop} (h : HoldsForLargeModuli D P) (h' : HoldsForLargeModuli D P') : HoldsForLargeModuli D fun S => P S ∧ P' S := fun Z hZ => by
  obtain ⟨Q, hQ, a⟩ := h Z hZ
  obtain ⟨Q', hQ', a'⟩ := h' Z hZ
  exact ⟨_, hQ.union hQ', fun S hS e => ⟨a S hS (Set.subset_union_left.trans e), a' S hS (Set.subset_union_right.trans e)⟩⟩

theorem finite_union (h : (Place.char '' Z).Finite) (h' : (Place.char '' Q).Finite) : (Place.char '' (Z ∪ Q)).Finite :=
  Set.image_union _ _ _ ▸ h.union h'

variable (D)

theorem rich_isNontrivialInGamma : Aux.Rich D.K.toSubgroup {g | D.IsNontrivialInGamma g} := by
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨g, -, hg, rfl⟩ := D.exists_toΓ_eq t
  refine (Aux.Generates.compl (M := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _)) fun h => ?_).mono
    fun x hx hK => ⟨hK.1, fun e => hx ⟨⟨x, hK.1⟩, e, rfl⟩⟩
  obtain ⟨x, hx, e⟩ := h ⟨g.2, hg⟩
  exact ht (Subtype.ext e ▸ hx)

theorem exists_fresh (hZ : (Place.char '' Z).Finite) : ∃ Q, Fresh D Z Q ∧ ∀ q : Marked p, q.IsDeep D.K → q.w ∉ Q →
    ∃ F : Cl D.K (Q ∪ q.w.prime D.K) →ₜ* Multiplicative ℤ_[p], F (cl D.K _ q.τ) = .ofAdd 1 := by
  obtain ⟨Q, hQ, hd, h⟩ := Aux.exists_uniform D.p_ne_two D.K_complex
    ((isLevel_pPlaces _).union (isPrimeSet_primesOf _ hZ)) (rich_isNontrivialInGamma D)
  refine ⟨Q, ⟨hQ.primeSet, fun w hw => ⟨?_, hd w hw, fun g e => hQ.avoid w hw g (.inr ⟨_, e, 1, one_mem _, one_smul _ _⟩)⟩⟩, h⟩
  obtain ⟨q, -, ⟨g, hg, rfl⟩, hq, -, -, e⟩ := hQ.frob w hw
  exact (D.good_smul (D.K_le_F hg)).2 ⟨hq.moving.not_mem_pPlaces, _, hq.isFrob.mem_D, e D.isOpen_goodElt⟩

theorem exists_fresh_nonempty (hZ : (Place.char '' Z).Finite) : ∃ Q, Fresh D Z Q ∧ Q.Nonempty := by
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨g, -, hg, rfl⟩ := D.exists_toΓ_eq t
  have hT := (isLevel_pPlaces D.K.toSubgroup).union (isPrimeSet_primesOf _ hZ)
  obtain ⟨q, hq, -, -, hav, hr, he, -⟩ := chebotarev hT.toIsPrimeSet g.2 Set.countable_empty
  have hp := hq.moving.not_mem_pPlaces
  have h1 := congrArg (D.clToΓ hT.pPlaces_subset) ((cl_coe (g⁻¹ * ⟨q.φ, hq.isFrob.1⟩)).symm.trans (cl_eq_one_of_mem_ramKer hr))
  rw [clToΓ_toCl, map_one, map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨_, ⟨Place.isPrimeSet_prime _ q.w, ?_⟩, _, Place.mem_prime_self _ _⟩
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨(D.good_smul (D.K_le_F hk)).2 ⟨hp, _, hq.isFrob.mem_D, hq.isFrob.1, h1 ▸ ht⟩,
    ((hq.isFrob.isDeep_iff hp).2 (he.trans hg)).smul hk,
    fun x e => hav (x * k) (.inr ⟨_, e, 1, one_mem _, by simp [mul_smul]⟩)⟩

theorem ev_L1 : HoldsForLargeModuli D fun S => ∀ q : Marked p, q.IsDeep D.K → q.w ∈ S → ∀ w ∉ q.w.prime D.K,
    ∃ F : Cl (D.K : Subgroup (𝔾 p)) S →ₜ* Multiplicative ℤ_[p],
      F (cl _ S q.τ) = .ofAdd 1 ∧ ∀ x ∈ w.I, F (cl _ S x) = 1 := by
  intro Z hZ
  obtain ⟨Q₁, f₁, h₁⟩ := exists_fresh D hZ
  obtain ⟨Q₂, f₂, h₂⟩ := exists_fresh D (finite_union hZ f₁.1.finite)
  obtain ⟨Q₃, f₃, h₃⟩ := exists_fresh D (finite_union (finite_union hZ f₁.1.finite) f₂.1.finite)
  refine ⟨_, f₁.union ((f₂.union (f₃.anti Set.subset_union_left)).anti Set.subset_union_left),
    fun S hS hQ q hq hqS w hw => ?_⟩
  simp only [Set.union_subset_iff] at hQ
  obtain ⟨Q, hQS, hwQ, F, hF⟩ : ∃ Q : Set (Place p), Q ⊆ S ∧ w ∉ Q ∧
      ∃ F : Cl D.K.toSubgroup (Q ∪ q.w.prime D.K) →ₜ* Multiplicative ℤ_[p], F (cl D.K.toSubgroup _ q.τ) = .ofAdd 1 := by
    have a := @f₂.notMem
    have b := @f₃.notMem
    obtain h | h | h : (w ∉ Q₁ ∧ q.w ∉ Q₁) ∨ (w ∉ Q₂ ∧ q.w ∉ Q₂) ∨ (w ∉ Q₃ ∧ q.w ∉ Q₃) := by clear * - a b; grind
    exacts [⟨_, hQ.1, h.1, h₁ q hq h.2⟩, ⟨_, hQ.2.1, h.1, h₂ q hq h.2⟩, ⟨_, hQ.2.2, h.1, h₃ q hq h.2⟩]
  have hs : Q ∪ q.w.prime D.K ⊆ S := Set.union_subset hQS (by rintro _ ⟨g, hg, rfl⟩; exact hS.stable g hg _ hqS)
  have e : ∀ x, Cl.map le_rfl hs (cl D.K S x) = cl D.K _ x := fun x => by
    by_cases hx : x ∈ D.K.toSubgroup
    · exact Cl.map_cl _ _ hx
    · simp only [cl, dif_neg hx, map_one]
  refine ⟨F.comp (Cl.map le_rfl hs), (congrArg F (e _)).trans hF, fun x hx => (congrArg F (e _)).trans ?_⟩
  rw [cl_eq_one_of_mem_I (fun h => Or.elim h hwQ hw) hx, map_one]

end ArtinSoluble.R.Moduli
