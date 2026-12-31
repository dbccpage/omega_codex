import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Presentation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Cusps.Wreath
open Function Subgroup RegularWreathProduct
open AnabelianReciprocityLaw (surfaceWord)
open AnabelianReciprocityLaw.Layers.Cusps (map_surfaceWord)
open Forms.Rigidity (exists_factor_of_ker_le isLocallyConstant_mk)

variable {p g n : ℕ} {G Q D D' : Type} [Group G] [Group Q] [CommGroup D] [CommGroup D']

theorem mk_le_mul_ker (φ : G →* Q) : Cardinal.mk G ≤ Cardinal.mk Q * Cardinal.mk φ.ker :=
  Cardinal.mk_le_of_injective <|
    ((QuotientGroup.kerLift_injective φ).prodMap injective_id).comp groupEquivQuotientProdSubgroup.injective

def mapLeft (φ : D →* D') : D ≀ᵣ Q →* D' ≀ᵣ Q :=
  .mk' (fun w => ⟨φ ∘ w.left, w.right⟩) fun _ _ => by ext <;> simp

variable (D) in
theorem exists_foxMap (a b : Fin g → Q) (c : Fin n → Q) : ∃ L : (Fin g ⊕ Fin g ⊕ Fin n → Q → D) →* Q → D, ∀ u,
    surfaceWord (G := D ≀ᵣ Q) (fun i => ⟨u (.inl i), a i⟩) (fun i => ⟨u (.inr (.inl i)), b i⟩)
      (fun i => ⟨u (.inr (.inr i)), c i⟩) = ⟨L u, surfaceWord a b c⟩ := by
  let v (i) (s : Q) : (Fin g ⊕ Fin g ⊕ Fin n → Q → D) →* D := .mk' (· i s) fun _ _ => rfl
  let w : _ ≀ᵣ Q := surfaceWord (fun i => ⟨v (.inl i), a i⟩) (fun i => ⟨v (.inr (.inl i)), b i⟩)
    fun i => ⟨v (.inr (.inr i)), c i⟩
  refine ⟨.mk' (fun u s => w.left s u) fun _ _ => funext fun _ => map_mul .., fun u => ?_⟩
  have : mapLeft (MonoidHom.eval u) w = _ := map_surfaceWord _
  exact RegularWreathProduct.ext (congrArg left this.symm :) (map_surfaceWord rightHom)

theorem exists_cusps (U : Subgroup G) [hU : U.Normal] (c : G) : ∃ s : (G ⧸ U) ⧸ zpowers (c : G ⧸ U) → U,
    ∀ (t : G) (x : U), x.1 ∈ zpowers (t * c * t⁻¹) → ∃ (j : _) (l : ℤ) (u : U), x = u * s j ^ l * u⁻¹ := by
  choose r hr using (QuotientGroup.mk_surjective (s := zpowers (c : G ⧸ U))).comp QuotientGroup.mk_surjective
  refine ⟨fun j => ⟨r j * c ^ orderOf (c : G ⧸ U) * (r j)⁻¹,
    hU.conj_mem _ ((QuotientGroup.eq_one_iff _).1 (pow_orderOf_eq_one (c : G ⧸ U))) _⟩, ?_⟩
  rintro t ⟨x, hx⟩ h
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, (t * c * t⁻¹) ^ k = x := h
  obtain ⟨l, rfl⟩ : (orderOf (c : G ⧸ U) : ℤ) ∣ k :=
    orderOf_dvd_iff_zpow_eq_one.2 (by simpa using (QuotientGroup.eq_one_iff _).2 hx)
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (QuotientGroup.eq.1 (hr (t : G ⧸ U)).symm)
  refine ⟨(t : G ⧸ U), l, ⟨t * c ^ m * (r (t : G ⧸ U))⁻¹, (QuotientGroup.eq_one_iff _).1 (by simp [hm])⟩, Subtype.ext ?_⟩
  simp only [coe_mul, coe_inv, coe_zpow, conj_zpow]
  group

variable [TopologicalSpace G]

variable (G D) in
def characters : Subgroup (G →* D) where
  carrier := {χ | IsLocallyConstant χ}
  one_mem' := .const 1
  mul_mem' h h' := IsLocallyConstant.mul h h'
  inv_mem' h := IsLocallyConstant.inv h

variable (D) in
def lifts (U : Subgroup G) [U.Normal] : Set (G →* D ≀ᵣ (G ⧸ U)) := {f | IsLocallyConstant f ∧ ∀ x, (f x).right = x}

variable (D) in
theorem mk_lifts_le (U : Subgroup G) [U.Normal] :
    Cardinal.mk (lifts D U) ≤ Cardinal.mk (G ⧸ U → D) * Cardinal.mk (characters U D) := by
  have mul (f : lifts D U) (x y : G) : (f.1 (x * y)).left 1 = (f.1 x).left 1 * (f.1 y).left (x : G ⧸ U)⁻¹ := by
    simp [f.2.2]
  have coe_mul (f : lifts D U) (x : U) (y : G) : (f.1 (x * y)).left 1 = (f.1 x).left 1 * (f.1 y).left 1 := by
    rw [mul, (QuotientGroup.eq_one_iff _).2 x.2, inv_one]
  let χ (f : lifts D U) : characters U D := ⟨.mk' (fun x => (f.1 x).left 1) fun x y => coe_mul f x y,
    (f.2.1.comp_continuous continuous_subtype_val).comp (left · 1)⟩
  refine Cardinal.mk_le_of_injective (f := fun f => (fun s : G ⧸ U => (f.1 s.out).left 1, χ f)) fun f f' e => ?_
  have eq (x : G) : (f.1 x).left 1 = (f'.1 x).left 1 := by
    obtain ⟨u, hu⟩ : ∃ u : U, u * (x : G ⧸ U).out = x :=
      ⟨⟨_, (QuotientGroup.eq_one_iff _).1 (by simp)⟩, inv_mul_cancel_right ..⟩
    rw [← hu, coe_mul, coe_mul]
    exact congrArg (fun v : (G ⧸ U → D) × characters U D => v.2.1 u * v.1 x) e
  ext y s
  · obtain ⟨x, rfl⟩ := inv_surjective.comp QuotientGroup.mk_surjective s
    have := eq (x * y)
    rwa [mul, mul, eq x, mul_right_inj] at this
  · rw [f.2.2, f'.2.2]

variable (D) in
def unramifiedCharacters (U : Subgroup G) (c : Fin n → G) : Set (U →* D) :=
  {χ | IsLocallyConstant χ ∧ ∀ (i : Fin n) (t : G) (x : U), x.1 ∈ zpowers (t * c i * t⁻¹) → χ x = 1}

variable (D) in
theorem mk_characters_le (U : Subgroup G) [U.Normal] (c : Fin n → G) : Cardinal.mk (characters U D) ≤
    Cardinal.mk (∀ i, (G ⧸ U) ⧸ zpowers (c i : G ⧸ U) → D) * Cardinal.mk (unramifiedCharacters D U c) := by
  choose s hs using fun i => exists_cusps U (c i)
  refine (mk_le_mul_ker (.mk' (fun (χ : characters U D) i j => χ.1 (s i j)) fun _ _ => rfl)).trans ?_
  gcongr
  refine Cardinal.mk_le_of_injective (f := fun χ => ⟨χ.1, χ.1.2, fun i t x hx => ?_⟩) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  obtain ⟨j, l, u, rfl⟩ := hs i t x hx
  have : χ.1.1 (s i j) = 1 := congrFun₂ (MonoidHom.mem_ker.1 χ.2) i j
  simp [this]

variable [CompactSpace G]

theorem mk_le_of_factors [Finite D] (hD : IsPGroup p D) {P : Type} [Group P] [TopologicalSpace P] [T2Space P]
    (hP : IsProSurfaceGroup p g P) {q : G →ₜ* P} (hq : Surjective q) {S : Set (G →* D)}
    (hS : ∀ χ ∈ S, IsLocallyConstant χ ∧ ∀ x, q x = 1 → χ x = 1) :
    Cardinal.mk S ≤ Cardinal.mk ((Fin g → D) × (Fin g → D)) := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨-, a, b, -, h⟩ := hP
  choose f hf using fun χ : S => exists_factor_of_ker_le hq ⟨χ.1, (hS _ χ.2).1.continuous⟩ (hS _ χ.2).2
  have const (χ : S) : IsLocallyConstant (f χ) := (IsLocallyConstant.iff_continuous _).2 (map_continuous _)
  refine Cardinal.mk_le_of_injective (f := fun χ => (f χ ∘ a, f χ ∘ b)) fun χ χ' e => ?_
  have : (f χ).toMonoidHom = (f χ').toMonoidHom := (h D (f χ' ∘ a) (f χ' ∘ b) hD (by simp [surfaceWord])).unique
    ⟨const χ, Prod.ext_iff.1 e⟩ ⟨const χ', rfl, rfl⟩
  ext x
  exact (DFunLike.congr_fun (hf χ) x).symm.trans ((DFunLike.congr_fun this (q x)).trans (DFunLike.congr_fun (hf χ') x))

variable [IsTopologicalGroup G] [Fact p.Prime] {a b : Fin g → G} {c : Fin n → G}

theorem le_mk_lifts [Finite D] (hD : IsPGroup p D) (h : IsProSurfacePresentation p a b c) (U : OpenNormalSubgroup G) :
    Cardinal.mk (Fin g ⊕ Fin g ⊕ Fin n → G ⧸ U.toSubgroup → D) ≤
      Cardinal.mk (G ⧸ U.toSubgroup → D) * Cardinal.mk (lifts D U.toSubgroup) := by
  let π := QuotientGroup.mk' U.toSubgroup
  obtain ⟨L, hL⟩ := exists_foxMap D (π ∘ a) (π ∘ b) (π ∘ c)
  choose f const right ha hb hc using fun u : L.ker => h.exists_lift_along (isPGroup hD (h.1 U)) (h.1 U) rightHom
    (isLocallyConstant_mk U) ((hL u).trans (RegularWreathProduct.ext u.2 (h.surfaceWord_comp π))) rfl rfl rfl
  have values (u : L.ker) : Sum.elim (left ∘ f u ∘ a) (Sum.elim (left ∘ f u ∘ b) (left ∘ f u ∘ c)) = u.1 := by
    rw [ha, hb, hc]
    ext (i | i | i) <;> rfl
  refine (mk_le_mul_ker L).trans ?_
  gcongr
  refine Cardinal.mk_le_of_injective (f := fun u => ⟨f u, const u, right u⟩) fun u v e => Subtype.ext ?_
  rw [← values, ← values, show f u = f v from congrArg Subtype.val e]

theorem riemannHurwitz_le (h : IsProSurfacePresentation p a b c) (U : OpenNormalSubgroup G) {γ : ℕ} {P : Type} [Group P]
    [TopologicalSpace P] [T2Space P] (hP : IsProSurfaceGroup p γ P) {q : U.toSubgroup →ₜ* P} (hq : Surjective q)
    (ker : ∀ χ ∈ unramifiedCharacters (Multiplicative (ZMod p)) U.toSubgroup c, ∀ x, q x = 1 → χ x = 1) :
    U.index * (2 * g + n) ≤ 2 * U.index + ∑ i, (zpowers (c i : G ⧸ U.toSubgroup)).index + 2 * γ := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have card : Nat.card (Multiplicative (ZMod p)) = p := by simp
  have hD : IsPGroup p (Multiplicative (ZMod p)) := .of_card (n := 1) (by simp)
  have := le_mk_lifts hD h U
  grw [mk_lifts_le, mk_characters_le _ _ c, mk_le_of_factors hD hP hq fun χ hχ => ⟨hχ.1, ker χ hχ⟩] at this
  simp only [← Nat.cast_card, ← Nat.cast_mul, Nat.cast_le] at this
  rw [Nat.card_pi (α := Fin n)] at this
  simp only [Nat.card_fun, Nat.card_prod, Nat.card_sum, Nat.card_fin, card, Finset.prod_pow_eq_pow_sum, ← pow_mul,
    ← pow_add, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at this
  simp only [Subgroup.index]
  linarith

end MainClauses.AnabelianReciprocity.ProP.Cusps.Wreath
