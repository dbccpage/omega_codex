import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.PermutationModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.ChartTensorSplitting
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx

section General
variable {R G : Type} [CommRing R] [Group G]

def isoOf (V W : Rep.{0} R G) (e : V ≃ₗ[R] W) (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) : V ≅ W where
  hom := Rep.ofHom ⟨e.toLinearMap, fun g => LinearMap.ext fun v => he g v⟩
  inv := Rep.ofHom ⟨e.symm.toLinearMap, fun g => LinearMap.ext fun v => e.injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (by rw [he, e.apply_symm_apply] : _ = _).symm⟩
  hom_inv_id := by ext v; exact e.symm_apply_apply v
  inv_hom_id := by ext v; exact e.apply_symm_apply v

@[simp] theorem isoOf_hom_apply (V W : Rep.{0} R G) (e : V ≃ₗ[R] W) (he : ∀ g v, e (V.ρ g v) = W.ρ g (e v)) (v : V) :
    (isoOf V W e he).hom.hom v = e v := rfl

theorem lin_hecke_hom_apply (J : Subgroup G) (g : G) (x : perm R J) :
    (lin (perm R J) (perm R J) (ArtinAllFields.Loc.hk R J J g)).hom x = ArtinAllFields.Loc.hk R J J g x := by
  have e : ∃ φ : perm R J ⟶ perm R J, ⇑φ.hom = ⇑(ArtinAllFields.Loc.hk R J J g) :=
    ⟨Rep.ofHom ⟨ArtinAllFields.Loc.hk R J J g, fun a => LinearMap.ext fun v => ArtinAllFields.Loc.hecke_mapDomain_smul J J g a v⟩, rfl⟩
  rw [lin, dif_pos e]
  exact congrFun e.choose_spec x

structure Cut (J J₁ J₂ : Subgroup G) : Prop where
  meet : J = J₁ ⊓ J₂
  surj : ∀ a b : G, ∃ x : G, (x : G ⧸ J₁) = a ∧ (x : G ⧸ J₂) = b
  left : ∀ g ∈ J₂, ∀ a ∈ J₁, ∃ b ∈ J, ((b * g : G) : G ⧸ J₁) = (a * g : G)
  right : ∀ g ∈ J₁, ∀ a ∈ J₂, ∃ b ∈ J, ((b * g : G) : G ⧸ J₂) = (a * g : G)

theorem Cut.of {J J₁ J₂ N₁ N₂ : Subgroup G} (i₁ : N₁.Normal) (i₂ : N₂.Normal) (meet : J = J₁ ⊓ J₂) (h₁ : N₁ ≤ J₁) (h₂ : N₂ ≤ J₂)
    (gen : ∀ x : G, ∃ a ∈ N₁, ∃ b ∈ N₂, x = a * b) : Cut J J₁ J₂ := by
  have gen' : ∀ x : G, ∃ a ∈ N₁, ∃ b ∈ N₂, x = b * a := fun x => by
    obtain ⟨a, ha, b, hb, e⟩ := gen x
    exact ⟨b⁻¹ * a * b, by simpa [mul_assoc] using i₁.conj_mem a ha b⁻¹, b, hb, by rw [e]; group⟩
  have k : ∀ {M : Subgroup G} {P : Subgroup G}, M.Normal → M ≤ P → ∀ m ∈ M, ∀ x : G, ((m * x : G) : G ⧸ P) = x := by
    intro M P iM hM m hm x
    refine QuotientGroup.eq.2 (hM ?_)
    have := iM.conj_mem m⁻¹ (inv_mem hm) x⁻¹
    simpa [mul_assoc] using this
  refine ⟨meet, fun a b => ?_, fun g hg a ha => ?_, fun g hg a ha => ?_⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := gen a
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := gen' b
    refine ⟨b₁ * a₂, ?_, ?_⟩
    · rw [k i₁ h₁ b₁ hb₁, k i₁ h₁ a₁ ha₁]
    · rw [k i₂ h₂ b₂ hb₂, QuotientGroup.mk_mul_of_mem _ (h₂ ha₂)]
  · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := gen a
    refine ⟨a₂, meet ▸ ⟨?_, h₂ ha₂⟩, ?_⟩
    · simpa using J₁.mul_mem (J₁.inv_mem (h₁ ha₁)) ha
    · rw [mul_assoc a₁, k i₁ h₁ a₁ ha₁]
  · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := gen' a
    refine ⟨a₁, meet ▸ ⟨h₁ ha₁, ?_⟩, ?_⟩
    · simpa using J₂.mul_mem (J₂.inv_mem (h₂ ha₂)) ha
    · rw [mul_assoc a₂, k i₂ h₂ a₂ ha₂]

variable {J J₁ J₂ : Subgroup G}

theorem Cut.le₁ (c : Cut J J₁ J₂) : J ≤ J₁ := c.meet.le.trans inf_le_left
theorem Cut.le₂ (c : Cut J J₁ J₂) : J ≤ J₂ := c.meet.le.trans inf_le_right

def Cut.fst (c : Cut J J₁ J₂) : G ⧸ J → G ⧸ J₁ := Quotient.map' id fun a b h =>
  QuotientGroup.leftRel_apply.2 (c.le₁ (QuotientGroup.leftRel_apply.1 h))
def Cut.snd (c : Cut J J₁ J₂) : G ⧸ J → G ⧸ J₂ := Quotient.map' id fun a b h =>
  QuotientGroup.leftRel_apply.2 (c.le₂ (QuotientGroup.leftRel_apply.1 h))

theorem Cut.fst_smul (c : Cut J J₁ J₂) (x : G) (q : G ⧸ J) : c.fst (x • q) = x • c.fst q :=
  QuotientGroup.induction_on q fun _ => rfl
theorem Cut.snd_smul (c : Cut J J₁ J₂) (x : G) (q : G ⧸ J) : c.snd (x • q) = x • c.snd q :=
  QuotientGroup.induction_on q fun _ => rfl

def Cut.equiv (c : Cut J J₁ J₂) : G ⧸ J ≃ (G ⧸ J₁) × (G ⧸ J₂) := Equiv.ofBijective (fun q => (c.fst q, c.snd q))
  ⟨fun q q' => QuotientGroup.induction_on q fun a => QuotientGroup.induction_on q' fun b h =>
    QuotientGroup.eq.2 (c.meet ▸ ⟨QuotientGroup.eq.1 (congrArg Prod.fst h), QuotientGroup.eq.1 (congrArg Prod.snd h)⟩),
  fun ⟨q, q'⟩ => QuotientGroup.induction_on q fun a => QuotientGroup.induction_on q' fun b => by
    obtain ⟨x, h₁, h₂⟩ := c.surj a b
    exact ⟨x, Prod.ext h₁ h₂⟩⟩

variable (R) in
def Cut.lequiv (c : Cut J J₁ J₂) : (G ⧸ J →₀ R) ≃ₗ[R] (G ⧸ J₁ →₀ R) ⊗[R] (G ⧸ J₂ →₀ R) :=
  Finsupp.domLCongr c.equiv ≪≫ₗ (finsuppTensorFinsupp' R (G ⧸ J₁) (G ⧸ J₂)).symm

theorem Cut.lequiv_single (c : Cut J J₁ J₂) (q : G ⧸ J) :
    c.lequiv R (Finsupp.single q 1) = Finsupp.single (c.fst q) 1 ⊗ₜ[R] Finsupp.single (c.snd q) 1 := by
  simp only [Cut.lequiv, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact finsuppTensorFinsupp'_symm_single_eq_single_one_tmul ..

variable (R) in
def Cut.iso (c : Cut J J₁ J₂) : perm R J ≅ perm R J₁ ⊗ perm R J₂ := isoOf _ _ (c.lequiv R) fun g v => by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single q r =>
    rw [← Finsupp.smul_single_one q r, map_smul, map_smul, map_smul, map_smul]
    congr 1
    change c.lequiv R ((Finsupp.single q 1).mapDomain (g • ·)) = _
    rw [Finsupp.mapDomain_single, c.lequiv_single, c.lequiv_single, c.fst_smul, c.snd_smul]
    change _ = ((Finsupp.single (c.fst q) (1 : R)).mapDomain (g • ·)) ⊗ₜ[R] ((Finsupp.single (c.snd q) (1 : R)).mapDomain (g • ·))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]

theorem Cut.iso_hom_apply (c : Cut J J₁ J₂) (v : perm R J) : (c.iso R).hom.hom v = c.lequiv R v := rfl

theorem Cut.lequiv_hecke_eq_rTensor (c : Cut J J₁ J₂) {g : G} (hg : g ∈ J₂) (v : G ⧸ J →₀ R) :
    c.lequiv R (ArtinAllFields.Loc.hk R J J g v) = (ArtinAllFields.Loc.hk R J₁ J₁ g).rTensor _ (c.lequiv R v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single q r =>
    rw [← Finsupp.smul_single_one q r]
    simp only [map_smul]
    congr 1
    induction q using QuotientGroup.induction_on with | H x => ?_
    rw [c.lequiv_single, LinearMap.rTensor_tmul]
    change _ = ArtinAllFields.Loc.hk R J₁ J₁ g (Finsupp.single (x : G ⧸ J₁) 1) ⊗ₜ[R] Finsupp.single (x : G ⧸ J₂) 1
    rw [ArtinAllFields.Loc.hecke_single₂, ArtinAllFields.Loc.hecke_single₂]
    let φ : (G ⧸ J₁ →₀ R) →+ (G ⧸ J₁ →₀ R) ⊗[R] (G ⧸ J₂ →₀ R) :=
      ((TensorProduct.mk R _ _).flip (Finsupp.single (x : G ⧸ J₂) (1 : R))).toAddMonoidHom
    have hφ : Function.Injective φ := by
      refine Function.LeftInverse.injective (g := fun m => TensorProduct.rid R _ ((Finsupp.lapply (x : G ⧸ J₂)).lTensor _ m)) fun m => ?_
      simp [φ]
    let E : (G ⧸ J →₀ R) →+ (G ⧸ J₁ →₀ R) ⊗[R] (G ⧸ J₂ →₀ R) := (c.lequiv R).toLinearMap.toAddMonoidHom
    have hE : Function.Injective E := (c.lequiv R).injective
    change E _ = φ _
    simp only [E.map_finsum_of_injective hE, φ.map_finsum_of_injective hφ]
    have orb : ∀ y ∈ MulAction.orbit J (g : G ⧸ J), c.snd y = ((1 : G) : G ⧸ J₂) := by
      rintro _ ⟨a, rfl⟩
      exact QuotientGroup.eq.2 (J₂.mul_mem (J₂.inv_mem (J₂.mul_mem (c.le₂ a.2) hg)) J₂.one_mem)
    refine finsum_mem_eq_of_bijOn c.fst ⟨?_, ?_, ?_⟩ fun y hy => ?_
    · rintro _ ⟨a, rfl⟩; exact ⟨⟨a, c.le₁ a.2⟩, rfl⟩
    · intro y hy y' hy' h
      exact c.equiv.injective (Prod.ext h ((orb y hy).trans (orb y' hy').symm))
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb, e⟩ := c.left g hg a a.2
      exact ⟨((b * g : G) : G ⧸ J), ⟨⟨b, hb⟩, rfl⟩, e⟩
    · change c.lequiv R (Finsupp.single (x • y) 1) = Finsupp.single (x • c.fst y) 1 ⊗ₜ[R] Finsupp.single (x : G ⧸ J₂) 1
      rw [c.lequiv_single, c.fst_smul, c.snd_smul, orb y hy, MulAction.Quotient.smul_mk]
      simp

theorem Cut.lequiv_hecke_eq_lTensor (c : Cut J J₁ J₂) {g : G} (hg : g ∈ J₁) (v : G ⧸ J →₀ R) :
    c.lequiv R (ArtinAllFields.Loc.hk R J J g v) = (ArtinAllFields.Loc.hk R J₂ J₂ g).lTensor _ (c.lequiv R v) := by
  have c' : Cut J J₂ J₁ := ⟨c.meet.trans (inf_comm _ _), fun a b => (c.surj b a).imp fun _ h => ⟨h.2, h.1⟩, c.right, c.left⟩
  have comm : ∀ w, c.lequiv R w = TensorProduct.comm R _ _ (c'.lequiv R w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single q r =>
      rw [← Finsupp.smul_single_one q r, map_smul, map_smul, map_smul, c.lequiv_single, c'.lequiv_single]
      rfl
  rw [comm, comm, c'.lequiv_hecke_eq_rTensor hg]
  generalize c'.lequiv R v = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem gen_ranges {α : Type} (V : Rep.{0} R G) (T : α → End V) :
    gen V (⋃ k, Set.range (T k).hom) = ⨆ k, LinearMap.range (T k).hom.toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun k => ?_)
  · intro z hz
    obtain ⟨g, _, hy, rfl⟩ := Set.mem_iUnion.1 hz
    obtain ⟨k, x, rfl⟩ := Set.mem_iUnion.1 hy
    exact Submodule.mem_iSup_of_mem k ⟨V.ρ g x, Rep.hom_comm_apply (T k) g x⟩
  · rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨1, _, Set.mem_iUnion.2 ⟨k, x, rfl⟩, by rw [map_one]; rfl⟩)

theorem quo_tensor {α α₁ α₂ : Type} {V V₁ V₂ : Rep.{0} R G} (e : V ≅ V₁ ⊗ V₂) (T : α → End V) (T₁ : α₁ → End V₁)
    (T₂ : α₂ → End V₂) (A : Set V) (A₁ : Set V₁) (A₂ : Set V₂) (hA : A = ⋃ k, Set.range (T k).hom)
    (hA₁ : A₁ = ⋃ k, Set.range (T₁ k).hom) (hA₂ : A₂ = ⋃ k, Set.range (T₂ k).hom) (l : α₁ → α) (r : α₂ → α)
    (cov : ∀ k, k ∈ Set.range l ∨ k ∈ Set.range r) (hl : ∀ k, T (l k) ≫ e.hom = e.hom ≫ (T₁ k ▷ V₂))
    (hr : ∀ k, T (r k) ≫ e.hom = e.hom ≫ (V₁ ◁ T₂ k)) :
    ∃ q : quo V A ≅ quo V₁ A₁ ⊗ quo V₂ A₂, ∀ x : V, q.hom.hom (Submodule.Quotient.mk x) =
      TensorProduct.map (gen V₁ A₁).mkQ (gen V₂ A₂).mkQ (e.hom.hom x) := by
  subst hA hA₁ hA₂
  let E : V ≃ₗ[R] TensorProduct R V₁ V₂ := LinearEquiv.ofLinearMap e.hom.hom.toLinearMap e.inv.hom.toLinearMap
    (LinearMap.ext fun x => Iso.inv_hom_id_apply e x) (LinearMap.ext fun x => Iso.hom_inv_id_apply e x)
  have hE : (gen V (⋃ k, Set.range (T k).hom)).map E.toLinearMap =
      LinearMap.range (TensorProduct.map (gen V₁ (⋃ k, Set.range (T₁ k).hom)).subtype LinearMap.id) ⊔
      LinearMap.range (TensorProduct.map LinearMap.id (gen V₂ (⋃ k, Set.range (T₂ k).hom)).subtype) := by
    rw [gen_ranges, Submodule.map_iSup]
    have el : ∀ k x, E ((T (l k)).hom x) = (T₁ k).hom.toLinearMap.rTensor _ (E x) := fun k x => ConcreteCategory.congr_hom (hl k) x
    have er : ∀ k x, E ((T (r k)).hom x) = (T₂ k).hom.toLinearMap.lTensor _ (E x) := fun k x => ConcreteCategory.congr_hom (hr k) x
    refine le_antisymm (iSup_le fun k => ?_) (sup_le ?_ ?_)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rcases cov k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine Submodule.mem_sup_left (el k x ▸ ?_)
        generalize E x = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact ⟨⟨_, (gen_ranges V₁ T₁).symm ▸ Submodule.mem_iSup_of_mem k ⟨a, rfl⟩⟩ ⊗ₜ b, rfl⟩
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
      · refine Submodule.mem_sup_right (er k x ▸ ?_)
        generalize E x = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact ⟨a ⊗ₜ ⟨_, (gen_ranges V₂ T₂).symm ▸ Submodule.mem_iSup_of_mem k ⟨b, rfl⟩⟩, rfl⟩
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul a b =>
        obtain ⟨a, ha⟩ := a
        rw [TensorProduct.map_tmul]
        change a ⊗ₜ[R] b ∈ _
        rw [gen_ranges] at ha
        induction ha using Submodule.iSup_induction' with
        | mem k a ha =>
          obtain ⟨a, rfl⟩ := ha
          exact Submodule.mem_iSup_of_mem (l k) ⟨_, ⟨E.symm (a ⊗ₜ b), rfl⟩, (el k _).trans (by rw [E.apply_symm_apply]; rfl)⟩
        | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
        | add a a' _ _ ha ha' => rw [TensorProduct.add_tmul]; exact add_mem ha ha'
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul a b =>
        obtain ⟨b, hb⟩ := b
        rw [TensorProduct.map_tmul]
        change a ⊗ₜ[R] b ∈ _
        rw [gen_ranges] at hb
        induction hb using Submodule.iSup_induction' with
        | mem k b hb =>
          obtain ⟨b, rfl⟩ := hb
          exact Submodule.mem_iSup_of_mem (r k) ⟨_, ⟨E.symm (a ⊗ₜ b), rfl⟩, (er k _).trans (by rw [E.apply_symm_apply]; rfl)⟩
        | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
        | add b b' _ _ hb hb' => rw [TensorProduct.tmul_add]; exact add_mem hb hb'
  let Q := Submodule.Quotient.equiv _ _ E hE ≪≫ₗ (TensorProduct.quotientTensorQuotientEquiv
      (gen V₁ (⋃ k, Set.range (T₁ k).hom)) (gen V₂ (⋃ k, Set.range (T₂ k).hom))).symm
  have hQ : ∀ x : V, Q (Submodule.Quotient.mk x) = TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _) (E x) := fun x => rfl
  refine ⟨isoOf _ _ Q fun g v => ?_, hQ⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change Q (Submodule.Quotient.mk (V.ρ g x)) = _
  rw [hQ, hQ, show E (V.ρ g x) = (V₁ ⊗ V₂).ρ g (E x) from Rep.hom_comm_apply e.hom g x]
  generalize E x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

theorem desc_left {V V₁ V₂ : Rep.{0} R G} {A : Set V} {A₁ : Set V₁} {A₂ : Set V₂} (e : V ≅ V₁ ⊗ V₂)
    (q : quo V A ≅ quo V₁ A₁ ⊗ quo V₂ A₂)
    (hq : ∀ x : V, q.hom.hom (Submodule.Quotient.mk x) = TensorProduct.map (gen V₁ A₁).mkQ (gen V₂ A₂).mkQ (e.hom.hom x))
    (a : End (quo V A)) (U : End V) (a₁ : End (quo V₁ A₁)) (U₁ : End V₁)
    (ha : ∀ x, a.hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U.hom x))
    (ha₁ : ∀ x, a₁.hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U₁.hom x))
    (hU : U ≫ e.hom = e.hom ≫ (U₁ ▷ V₂)) : a ≫ q.hom = q.hom ≫ (a₁ ▷ _) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change q.hom.hom (a.hom (Submodule.Quotient.mk x)) = a₁.hom.toLinearMap.rTensor _ (q.hom.hom (Submodule.Quotient.mk x))
  rw [ha, hq, hq, show e.hom.hom (U.hom x) = U₁.hom.toLinearMap.rTensor _ (e.hom.hom x) from ConcreteCategory.congr_hom hU x]
  generalize e.hom.hom x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => exact congrArg (· ⊗ₜ[R] _) (ha₁ b).symm
  | add b c hb hc => simp only [map_add, hb, hc]

theorem desc_right {V V₁ V₂ : Rep.{0} R G} {A : Set V} {A₁ : Set V₁} {A₂ : Set V₂} (e : V ≅ V₁ ⊗ V₂)
    (q : quo V A ≅ quo V₁ A₁ ⊗ quo V₂ A₂)
    (hq : ∀ x : V, q.hom.hom (Submodule.Quotient.mk x) = TensorProduct.map (gen V₁ A₁).mkQ (gen V₂ A₂).mkQ (e.hom.hom x))
    (a : End (quo V A)) (U : End V) (a₂ : End (quo V₂ A₂)) (U₂ : End V₂)
    (ha : ∀ x, a.hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U.hom x))
    (ha₂ : ∀ x, a₂.hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (U₂.hom x))
    (hU : U ≫ e.hom = e.hom ≫ (V₁ ◁ U₂)) : a ≫ q.hom = q.hom ≫ (_ ◁ a₂) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change q.hom.hom (a.hom (Submodule.Quotient.mk x)) = a₂.hom.toLinearMap.lTensor _ (q.hom.hom (Submodule.Quotient.mk x))
  rw [ha, hq, hq, show e.hom.hom (U.hom x) = U₂.hom.toLinearMap.lTensor _ (e.hom.hom x) from ConcreteCategory.congr_hom hU x]
  generalize e.hom.hom x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => exact congrArg (_ ⊗ₜ[R] ·) (ha₂ c).symm
  | add b c hb hc => simp only [map_add, hb, hc]

def onLeft {V V₁ V₂ : Rep.{0} R G} (e : V ≅ V₁ ⊗ V₂) : End V₁ →ₐ[R] End V :=
  AlgHom.ofLinearMap
    { toFun := fun a => e.hom ≫ (a ▷ V₂) ≫ e.inv
      map_add' := fun a b => by rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r a => by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]; rfl }
    (by simp [End.one_def]) (fun a b => by simp [End.mul_def])

def onRight {V V₁ V₂ : Rep.{0} R G} (e : V ≅ V₁ ⊗ V₂) : End V₂ →ₐ[R] End V :=
  AlgHom.ofLinearMap
    { toFun := fun a => e.hom ≫ (V₁ ◁ a) ≫ e.inv
      map_add' := fun a b => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r a => by rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]; rfl }
    (by simp [End.one_def]) (fun a b => by simp [End.mul_def])

theorem onLeft_iff {V V₁ V₂ : Rep.{0} R G} (e : V ≅ V₁ ⊗ V₂) {T : End V} {T₁ : End V₁} :
    T = onLeft e T₁ ↔ T ≫ e.hom = e.hom ≫ (T₁ ▷ V₂) := by
  change T = e.hom ≫ (T₁ ▷ V₂) ≫ e.inv ↔ _
  constructor
  · rintro rfl; simp
  · intro h; rw [← Category.assoc, ← h]; simp

theorem onRight_iff {V V₁ V₂ : Rep.{0} R G} (e : V ≅ V₁ ⊗ V₂) {T : End V} {T₂ : End V₂} :
    T = onRight e T₂ ↔ T ≫ e.hom = e.hom ≫ (V₁ ◁ T₂) := by
  change T = e.hom ≫ (V₁ ◁ T₂) ≫ e.inv ↔ _
  constructor
  · rintro rfl; simp
  · intro h; rw [← Category.assoc, ← h]; simp

end General

section Chart
variable {p N : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R]

theorem atPlace_part_eq_ite (v : Pl K) (T : Set (Pl K)) (x : GA K N) : atPlace₂ v (part T x) = if v ∈ T then atPlace₂ v x else 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change ev v ((part T x).val i j) = _
  by_cases h : v ∈ T
  · simp only [if_pos h]
    change _ = ev v (x.val i j)
    simp [part, val_mix, ArtinSoluble.Z.K.Ad.ev_idem, h]
  · simp only [if_neg h]
    by_cases e : i = j <;> simp [part, val_mix, ArtinSoluble.Z.K.Ad.ev_idem, h, e]

theorem localComponent_eq_one_of_part_eq {v : Pl K} {T : Set (Pl K)} {x : GA K N} (hx : part T x = x) (hv : v ∉ T) : atPlace₂ v x = 1 := by
  rw [← hx, atPlace_part_eq_ite, if_neg hv]

theorem ev_of_part {v : Pl K} {T : Set (Pl K)} {a : (Af K)ˣ} (ha : part T a = a) (hv : v ∉ T) : ev v a.val = 1 := by
  rw [← ha]
  simp [part, val_mix, ArtinSoluble.Z.K.Ad.ev_idem, hv]

theorem atPlace_diag_eq_one {v : Pl K} {t : Fin N → (Af K)ˣ} (ht : ∀ k, ev v (t k).val = 1) : atPlace₂ v (diag t) = 1 := by
  refine Units.ext ?_
  change (Matrix.diagonal fun k => (t k).val).map (ev v) = 1
  rw [Matrix.diagonal_map (map_zero (ev v))]
  simp [ht]

theorem hecke_eq_onLeft_of_mem {J J₁ J₂ : Subgroup (GA K N)} (c : Cut J J₁ J₂) {x : GA K N} (hx : x ∈ J₂) :
    hk N R J x = onLeft (c.iso R) (hk N R J₁ x) := by
  rw [onLeft_iff]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  change (c.iso R).hom.hom ((hk N R J x).hom v) = (hk N R J₁ x).hom.toLinearMap.rTensor _ ((c.iso R).hom.hom v)
  rw [show (hk N R J₁ x).hom.toLinearMap = ArtinAllFields.Loc.hk R J₁ J₁ x from LinearMap.ext (lin_hecke_hom_apply J₁ x)]
  rw [hk, lin_hecke_hom_apply]
  exact c.lequiv_hecke_eq_rTensor hx v

theorem hecke_eq_onRight_of_mem {J J₁ J₂ : Subgroup (GA K N)} (c : Cut J J₁ J₂) {x : GA K N} (hx : x ∈ J₁) :
    hk N R J x = onRight (c.iso R) (hk N R J₂ x) := by
  rw [onRight_iff]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  change (c.iso R).hom.hom ((hk N R J x).hom v) = (hk N R J₂ x).hom.toLinearMap.lTensor _ ((c.iso R).hom.hom v)
  rw [show (hk N R J₂ x).hom.toLinearMap = ArtinAllFields.Loc.hk R J₂ J₂ x from LinearMap.ext (lin_hecke_hom_apply J₂ x)]
  rw [hk, lin_hecke_hom_apply]
  exact c.lequiv_hecke_eq_lTensor hx v

variable {ι : Type} (g : ι → Gen K) (η : ι → Polynomial R)

variable (p N) in
abbrev RelIdx : Type := ι × (Fin N ⊕ {s : GA K N // ∃ σ : Equiv.Perm (Fin N), s.val = σ.permMatrix _})

variable (p N) in
def rel : RelIdx N (K := K) (ι := ι) → End (perm R (iwQ p N g))
  | (j, .inl i) => iwQDiagHeckeOperator p N R g i (g j).τ - 1 - Polynomial.aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)
  | (j, .inr s) => hk N R (iwQ p N g) (part {(g j).w} s.1) - 1

theorem rel_range : chartRel p N g η ∪ weylRel p N g = ⋃ k, Set.range (rel p N g η k).hom := by
  ext z
  simp only [chartRel, weylRel, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (⟨j, i, h⟩ | ⟨j, s, hs, h⟩)
    · exact ⟨(j, .inl i), h⟩
    · exact ⟨(j, .inr ⟨s, hs⟩), h⟩
  · rintro ⟨⟨j, i | ⟨s, hs⟩⟩, h⟩
    · exact .inl ⟨j, i, h⟩
    · exact .inr ⟨j, s, hs, h⟩

theorem mem_iwahoriLevel_of_atPlace_eq_one {x : GA K N} (hx : ∀ j, atPlace₂ (g j).w x = 1) : x ∈ iwQ p N g := by
  rw [iwQ, Subgroup.mem_iInf]
  exact fun j => Subgroup.mem_comap.2 (by rw [hx j]; exact one_mem _)

theorem cut {κ κ' : Type} (f : κ → ι) (f' : κ' → ι) (cov : ∀ j, j ∈ Set.range f ∨ j ∈ Set.range f')
    (dis : ∀ k k', (g (f k)).w ≠ (g (f' k')).w) : Cut (iwQ p N g) (iwQ p N (g ∘ f)) (iwQ p N (g ∘ f')) := by
  refine Cut.of (N₁ := ⨅ k, (atPlace₂ (g (f k)).w).ker) (N₂ := ⨅ k, (atPlace₂ (g (f' k)).w).ker) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Subgroup.normal_iInf_normal fun _ => inferInstance
  · exact Subgroup.normal_iInf_normal fun _ => inferInstance
  · refine le_antisymm (le_inf (le_iInf fun k => iInf_le _ (f k)) (le_iInf fun k => iInf_le _ (f' k))) (le_iInf fun j => ?_)
    rcases cov j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [inf_le_left.trans (iInf_le _ k), inf_le_right.trans (iInf_le _ k)]
  · exact fun x hx => mem_iwahoriLevel_of_atPlace_eq_one _ fun k => MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hx k)
  · exact fun x hx => mem_iwahoriLevel_of_atPlace_eq_one _ fun k => MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hx k)
  · intro x
    let Q : Set (Pl K) := Set.range fun k => (g (f k)).w
    refine ⟨x * (part Q x)⁻¹, Subgroup.mem_iInf.2 fun k => ?_, part Q x, Subgroup.mem_iInf.2 fun k => ?_, by group⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, atPlace_part_eq_ite, if_pos ⟨k, rfl⟩, mul_inv_cancel]
    · rw [MonoidHom.mem_ker, atPlace_part_eq_ite, if_neg]
      exact fun ⟨k', e⟩ => dis k' k e

def symmetricHeckeSum (p : ℕ) (j : ι) (i : Fin N) : End (perm R (iwQ p N g)) :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)

theorem symmetricHeckeSum_apply (p : ℕ) (j : ι) (i : Fin N) (x : perm R (iwQ p N g)) : (symmetricHeckeSum (R := R) g p j i).hom x =
    ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)).hom x := by
  simp only [symmetricHeckeSum]
  induction (Finset.univ : Finset (Fin N)).powersetCard (i + 1) using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl

variable {g η}

def SatisfiesChartTorusFormula (p : ℕ) (g : ι → Gen K) (η : ι → Polynomial R) : Prop :=
  ∀ (j : ι) (i : Fin N) (x : perm R (iwQ p N g)), (chartT p N g η j i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk
    (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)).hom x)

theorem split {κ κ' : Type} (f : κ → ι) (f' : κ' → ι) (cov : ∀ j, j ∈ Set.range f ∨ j ∈ Set.range f')
    (dis : ∀ k k', (g (f k)).w ≠ (g (f' k')).w) (valid : ∀ j, (g j).Valid p)
    (ht : SatisfiesChartTorusFormula (N := N) p g η) (ht₁ : SatisfiesChartTorusFormula (N := N) p (g ∘ f) (η ∘ f)) (ht₂ : SatisfiesChartTorusFormula (N := N) p (g ∘ f') (η ∘ f')) :
    ∃ q : chart p N g η ≅ chart p N (g ∘ f) (η ∘ f) ⊗ chart p N (g ∘ f') (η ∘ f'),
      (∀ k i, chartT p N g η (f k) i ≫ q.hom = q.hom ≫ (chartT p N (g ∘ f) (η ∘ f) k i ▷ _)) ∧
      ∀ k i, chartT p N g η (f' k) i ≫ q.hom = q.hom ≫ (_ ◁ chartT p N (g ∘ f') (η ∘ f') k i) := by
  have c := cut (p := p) (N := N) g f f' cov dis
  have dl : ∀ k k', (g (f' k')).w ∉ ({(g (f k)).w} : Set (Pl K)) := fun k k' h => dis k k' h.symm
  have dr : ∀ k' k, (g (f k)).w ∉ ({(g (f' k')).w} : Set (Pl K)) := fun k' k h => dis k k' h
  have ml : ∀ k (t : Fin N → (Af K)ˣ), (∀ m, part {(g (f k)).w} (t m) = t m) → diag t ∈ iwQ p N (g ∘ f') :=
    fun k t ht => mem_iwahoriLevel_of_atPlace_eq_one _ fun k' => atPlace_diag_eq_one fun m => ev_of_part (ht m) (dl k k')
  have mr : ∀ k (t : Fin N → (Af K)ˣ), (∀ m, part {(g (f' k)).w} (t m) = t m) → diag t ∈ iwQ p N (g ∘ f) :=
    fun k t ht => mem_iwahoriLevel_of_atPlace_eq_one _ fun k' => atPlace_diag_eq_one fun m => ev_of_part (ht m) (dr k k')
  have single : ∀ (w : Pl K) (i : Fin N) (a : (Af K)ˣ), part {w} a = a → ∀ m, part {w} ((Pi.mulSingle i a : Fin N → (Af K)ˣ) m) = (Pi.mulSingle i a : Fin N → (Af K)ˣ) m := by
    intro w i a ha m
    rcases eq_or_ne m i with rfl | h
    · rw [Pi.mulSingle_eq_same, ha]
    · rw [Pi.mulSingle_eq_of_ne h, map_one]
  have onSet : ∀ (w : Pl K) (s : Finset (Fin N)) (a : (Af K)ˣ), part {w} a = a → ∀ m, part {w} (if m ∈ s then a else 1) = if m ∈ s then a else 1 := by
    intro w s a ha m
    split_ifs
    exacts [ha, map_one _]
  obtain ⟨q, hq⟩ := quo_tensor (c.iso R) (rel p N g η) (rel p N (g ∘ f) (η ∘ f)) (rel p N (g ∘ f') (η ∘ f')) _ _ _
    (rel_range g η) (rel_range _ _) (rel_range _ _) (fun k => (f k.1, k.2)) (fun k => (f' k.1, k.2))
    (fun k => (cov k.1).imp (fun ⟨j, h⟩ => ⟨(j, k.2), Prod.ext h rfl⟩) fun ⟨j, h⟩ => ⟨(j, k.2), Prod.ext h rfl⟩)
    (by
      rintro ⟨k, i | s⟩ <;> refine (onLeft_iff _).1 ?_
      · simp only [rel, Function.comp_apply, iwQDiagHeckeOperator,
          hecke_eq_onLeft_of_mem (R := R) c (ml k _ (single _ i _ (valid (f k)).τ_at)), hecke_eq_onLeft_of_mem (R := R) c (ml k _ (single _ i _ (valid (f k)).ϖ_at))]
        rw [map_sub, map_sub, map_one, ← Polynomial.aeval_algHom_apply, map_sub, map_one]
      · simp only [rel, Function.comp_apply]
        rw [hecke_eq_onLeft_of_mem (R := R) c (mem_iwahoriLevel_of_atPlace_eq_one _ fun k' => by exact (atPlace_part_eq_ite ..).trans (if_neg (dl k k'))), map_sub, map_one])
    (by
      rintro ⟨k, i | s⟩ <;> refine (onRight_iff _).1 ?_
      · simp only [rel, Function.comp_apply, iwQDiagHeckeOperator,
          hecke_eq_onRight_of_mem (R := R) c (mr k _ (single _ i _ (valid (f' k)).τ_at)), hecke_eq_onRight_of_mem (R := R) c (mr k _ (single _ i _ (valid (f' k)).ϖ_at))]
        rw [map_sub, map_sub, map_one, ← Polynomial.aeval_algHom_apply, map_sub, map_one]
      · simp only [rel, Function.comp_apply]
        rw [hecke_eq_onRight_of_mem (R := R) c (mem_iwahoriLevel_of_atPlace_eq_one _ fun k' => by exact (atPlace_part_eq_ite ..).trans (if_neg (dr k k'))), map_sub, map_one])
  refine ⟨q, fun k i => ?_, fun k i => ?_⟩
  · refine desc_left (c.iso R) q hq _ (symmetricHeckeSum g p (f k) i) _ (symmetricHeckeSum (g ∘ f) p k i) (fun x => ?_) (fun x => ?_) ((onLeft_iff _).1 ?_)
    · rw [symmetricHeckeSum_apply]; exact ht (f k) i x
    · rw [symmetricHeckeSum_apply]; exact ht₁ k i x
    · simp only [symmetricHeckeSum, Function.comp_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => hecke_eq_onLeft_of_mem c (ml k _ (onSet _ s _ (valid (f k)).ϖ_at))
  · refine desc_right (c.iso R) q hq _ (symmetricHeckeSum g p (f' k) i) _ (symmetricHeckeSum (g ∘ f') p k i) (fun x => ?_) (fun x => ?_) ((onRight_iff _).1 ?_)
    · rw [symmetricHeckeSum_apply]; exact ht (f' k) i x
    · rw [symmetricHeckeSum_apply]; exact ht₂ k i x
    · simp only [symmetricHeckeSum, Function.comp_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => hecke_eq_onRight_of_mem c (mr k _ (onSet _ s _ (valid (f' k)).ϖ_at))

end Chart

end ArtinAllFieldsProofs.ChartTensorSplitting
