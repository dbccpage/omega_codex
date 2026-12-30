import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.UnramifiedAbelianExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzArtinCharacters
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

theorem allChars {H I : Type} [Group H] [Fintype I] (H₁ : Subgroup H) [H₁.FiniteIndex]
    (χ : I → H →* ℂ_[p]ˣ) (hcard : Fintype.card I = H₁.index) (hinj : Function.Injective χ)
    (htriv : ∀ i, H₁ ≤ (χ i).ker) :
    (∀ a, (∀ i, χ i a = 1) → a ∈ H₁) ∧ ∀ ψ : H →* ℂ_[p]ˣ, H₁ ≤ ψ.ker → ∃ i, χ i = ψ := by
  let φ : H →* (I → ℂ_[p]ˣ) := MonoidHom.pi χ
  have hle : H₁ ≤ φ.ker := fun a ha => MonoidHom.mem_ker.2 (funext fun i => htriv i ha)
  let R := φ.range
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have hR : Nat.card R = φ.ker.index := (Subgroup.index_ker φ).symm
  have : Finite R := Nat.finite_of_card_ne_zero (hR.trans_ne Subgroup.FiniteIndex.index_ne_zero)
  have : NeZero (Monoid.exponent R) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hd : Nat.card (R →* ℂ_[p]ˣ) = Nat.card R :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity R ℂ_[p]
  let f : I → (R →* ℂ_[p]ˣ) := fun i => (Pi.evalMonoidHom _ i).comp R.subtype
  have hf : ∀ i, (f i).comp φ.rangeRestrict = χ i := fun i => MonoidHom.ext fun a => rfl
  have fin : Function.Injective f := fun i j e => hinj (by rw [← hf i, ← hf j, e])
  have : Finite (R →* ℂ_[p]ˣ) :=
    Nat.finite_of_card_ne_zero (hd.trans_ne (Nat.card_pos (α := R)).ne')
  have l1 : Nat.card I ≤ φ.ker.index := hR ▸ hd ▸ Nat.card_le_card_of_injective f fin
  rw [Nat.card_eq_fintype_card, hcard] at l1
  have heq : H₁ = φ.ker := by
    by_contra hne
    exact absurd l1 (not_le.2 (Subgroup.index_strictAnti (lt_of_le_of_ne hle hne)))
  refine ⟨fun a ha => heq.symm ▸ MonoidHom.mem_ker.2 (funext ha), fun ψ hψ => ?_⟩
  have hb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
    ⟨fin, by rw [hd, hR, Nat.card_eq_fintype_card, hcard, heq]⟩
  let ψ' : R →* ℂ_[p]ˣ := (QuotientGroup.lift φ.ker ψ (heq ▸ hψ)).comp
    (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
  obtain ⟨i, hi⟩ := hb.2 ψ'
  refine ⟨i, MonoidHom.ext fun a => ?_⟩
  rw [← hf i, hi]
  have : (QuotientGroup.quotientKerEquivRange φ).symm (φ.rangeRestrict a) = QuotientGroup.mk a :=
    (MulEquiv.symm_apply_eq _).2 rfl
  simp [ψ', this]

theorem readChars {H G G₁ U I : Type} [Group H] [Group G] [CommGroup U] (k : Subgroup H) [k.Normal]
    (rec : G ≃* H ⧸ k) (H₁ : Subgroup H) (N : G₁ → G) (χ : I → H →* U) (hk : ∀ i, k ≤ (χ i).ker)
    (hinj : Function.Injective χ) (htriv : ∀ i, H₁ ≤ (χ i).ker)
    (hall : ∀ ψ : H →* U, H₁ ≤ ψ.ker → ∃ i, χ i = ψ)
    (hto : ∀ g, ∃ x ∈ H₁, rec (N g) = QuotientGroup.mk x)
    (honto : ∀ x ∈ H₁, ∃ g, rec (N g) = QuotientGroup.mk x) :
    ∃ e : I ≃ {β : G →* U // ∀ g, β (N g) = 1}, ∀ i g, (e i).1 g = χ i (rec g).out := by
  let F : I → G →* U := fun i => (QuotientGroup.lift k (χ i) (hk i)).comp rec.toMonoidHom
  have hF : ∀ i g x, rec g = QuotientGroup.mk x → F i g = χ i x := fun i g x e =>
    (congrArg (QuotientGroup.lift k (χ i) (hk i)) e).trans rfl
  have hFN : ∀ i g, F i (N g) = 1 := fun i g => by
    obtain ⟨x, hx, e⟩ := hto g
    rw [hF i _ x e]
    exact htriv i hx
  refine ⟨Equiv.ofBijective (fun i => (⟨F i, hFN i⟩ : {β : G →* U // ∀ g, β (N g) = 1}))
    ⟨fun i j e => hinj (MonoidHom.ext fun x => ?_), fun ⟨β, hβ⟩ => ?_⟩,
    fun i g => hF i g _ (QuotientGroup.out_eq' _).symm⟩
  · have := DFunLike.congr_fun (congrArg Subtype.val e) (rec.symm (QuotientGroup.mk x))
    rwa [hF i _ x (rec.apply_symm_apply _), hF j _ x (rec.apply_symm_apply _)] at this
  · let ψ : H →* U := (β.comp rec.symm.toMonoidHom).comp (QuotientGroup.mk' k)
    have hψ : H₁ ≤ ψ.ker := fun x hx => by
      obtain ⟨g, e⟩ := honto x hx
      show β (rec.symm (QuotientGroup.mk x)) = 1
      rw [← e, rec.symm_apply_apply]
      exact hβ g
    obtain ⟨i, hi⟩ := hall ψ hψ
    refine ⟨i, Subtype.ext (MonoidHom.ext fun g => ?_)⟩
    obtain ⟨x, e⟩ := QuotientGroup.mk_surjective (rec g)
    show F i g = β g
    rw [hF i g x e.symm, hi]
    show β (rec.symm (QuotientGroup.mk x)) = β g
    rw [e, rec.symm_apply_apply]

theorem comm_mem {H I : Type} [Group H] (H₁ : Subgroup H) (χ : I → H →* ℂ_[p]ˣ)
    (hA : ∀ a, (∀ i, χ i a = 1) → a ∈ H₁) (a b : H) : a * b * a⁻¹ * b⁻¹ ∈ H₁ := hA _ fun i => by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ i a) (χ i b), mul_inv_cancel_right, mul_inv_cancel]

open ArtinAllFieldsLemmas.KatzUniqueness ArtinAllFieldsProofs.Z.G in
theorem core (K K₁ : IntermediateField ℚ Qb) [NumberField K] [NumberField K₁] (S : Set QPlace)
    (I : Type) [Fintype I] (α : I → GQ → ℂ_[p])
    (hcard : Fintype.card I = K₁.fixingSubgroup.relIndex K.fixingSubgroup)
    (hα : ∀ i, IsChar K.fixingSubgroup S (α i) ∧ ∀ g ∈ K₁.fixingSubgroup, α i g = 1)
    (hdist : ∀ i j, i ≠ j → ∃ g ∈ K.fixingSubgroup, α i g ≠ α j g) :
    (∀ a ∈ K.fixingSubgroup, ∀ b ∈ K.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ K₁.fixingSubgroup) ∧
    (∀ v ∉ S, ∀ g ∈ K.fixingSubgroup, g ∈ v.I → g ∈ K₁.fixingSubgroup) ∧
    ∀ (G G₁ : Type) [Group G] (N : G₁ → G) (rec : G ≃* K.fixingSubgroup ⧸ galKer K (levelOf K S)),
      (∀ g, ∃ x ∈ K₁.fixingSubgroup.subgroupOf K.fixingSubgroup, rec (N g) = QuotientGroup.mk x) →
      (∀ x ∈ K₁.fixingSubgroup.subgroupOf K.fixingSubgroup, ∃ g, rec (N g) = QuotientGroup.mk x) →
      ∃ e : I ≃ {β : G →* ℂ_[p]ˣ // ∀ g, β (N g) = 1}, ∀ i g, ((e i).1 g : ℂ_[p]) = α i ((rec g).out : GQ) := by
  have := finiteIndex (K := K) (K₁ := K₁)
  let H₁ := K₁.fixingSubgroup.subgroupOf K.fixingSubgroup
  let χ : I → K.fixingSubgroup →* ℂ_[p]ˣ := fun i => unitsHom K (hα i).1
  have hv : ∀ i (a : K.fixingSubgroup), (χ i a : ℂ_[p]) = α i a := fun i a => unitsHom_coe K (hα i).1 a
  have hinj : Function.Injective χ := fun i j e => by
    by_contra hne
    obtain ⟨g, hg, hne⟩ := hdist i j hne
    exact hne (by rw [← hv i ⟨g, hg⟩, e, hv j ⟨g, hg⟩])
  have htriv : ∀ i, H₁ ≤ (χ i).ker := fun i a ha =>
    MonoidHom.mem_ker.2 (Units.ext ((hv i a).trans ((hα i).2 a ha)))
  obtain ⟨hA, hB⟩ := allChars H₁ χ hcard hinj htriv
  refine ⟨fun a ha b hb => ?_, fun v hvS g hg hgI => ?_, ?_⟩
  · have h' := Subgroup.mem_subgroupOf.1 (comm_mem H₁ χ hA (⟨a, ha⟩ : K.fixingSubgroup) ⟨b, hb⟩)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h'
  · refine Subgroup.mem_subgroupOf.1 (hA (⟨g, hg⟩ : K.fixingSubgroup) fun i => Units.ext ?_)
    rw [Units.val_one, hv i]
    exact (hα i).1.unr v hvS g hg hgI
  intro G G₁ _ N rec hto honto
  obtain ⟨e, he⟩ := readChars (galKer K (levelOf K S)) rec H₁ N χ (fun i => galKer_le_ker K (hα i).1)
    hinj htriv hB hto honto
  exact ⟨e, fun i g => (congrArg Units.val (he i g)).trans (hv i _)⟩

end ArtinAllFieldsLemmas.KatzArtinCharacters

namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsLemmas.KatzArtinCharacters

theorem headArtinCharsAll_holds : ArtinAllFieldsProofs.Z.G.HeadArtinCharsAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadArtinCharsAll ArtinAllFieldsProofs.Z.G.HeadArtinChars
  intro p _ K K₁ _ _ h S _ rec rec₁ _ _ N hN I _ α hcard hα hdist
  obtain ⟨hc, hu, hr⟩ := core K K₁ S I α hcard hα hdist
  refine ⟨isAbelian h hc, unram h S hu, hr _ _ N rec (fun g => ?_) (fun x hx => ?_)⟩
  · obtain ⟨⟨x, hx⟩, e⟩ := QuotientGroup.mk_surjective (rec₁ g)
    exact ⟨⟨x, IntermediateField.fixingSubgroup_le h hx⟩, hx, hN g x hx _ e.symm⟩
  · exact ⟨rec₁.symm (QuotientGroup.mk ⟨x.1, hx⟩), hN _ x.1 hx x.2 (rec₁.apply_symm_apply _)⟩

end ArtinAllFieldsProofs.Z.G
