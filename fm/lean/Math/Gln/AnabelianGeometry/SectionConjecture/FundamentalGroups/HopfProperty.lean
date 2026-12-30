import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups
import Mathlib.GroupTheory.RegularWreathProduct

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.HopfProperty
open scoped Classical Topology

theorem lc_iff {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (t : G →* P) :
    IsLocallyConstant t ↔ IsOpen (t.ker : Set G) := by
  refine ⟨fun h => h {1}, fun h => (IsLocallyConstant.iff_exists_open _).2 fun x => ?_⟩
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (t.ker : Set G), h.preimage (by fun_prop), by simp, fun y hy => ?_⟩
  have : t (x⁻¹ * y) = 1 := hy
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

theorem map_rel {G P : Type} [Group G] [Group P] {g r : ℕ} (t : G →* P) (a b : Fin g → G) (c : Fin r → G) :
    rel (t ∘ a) (t ∘ b) (t ∘ c) = t (rel a b c) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

abbrev Sol (g r : ℕ) (P : Type) [Group P] := {s : (Fin g → P) × (Fin g → P) × (Fin r → P) // rel s.1 s.2.1 s.2.2 = 1}

theorem hom_equiv {G : Type} [Group G] [TopologicalSpace G] {g r : ℕ} {a b : Fin g → G} {c : Fin r → G} (h : IsType a b c)
    (P : Type) [Group P] [Finite P] : Nonempty ({t : G →* P // IsLocallyConstant t} ≃ Sol g r P) := by
  refine ⟨Equiv.ofBijective (fun t => ⟨(t.1 ∘ a, t.1 ∘ b, t.1 ∘ c), by rw [map_rel, h.1, map_one]⟩) ⟨fun t t' e => ?_, fun s => ?_⟩⟩
  · have e' := congrArg Subtype.val e
    simp only [Prod.mk.injEq] at e'
    exact Subtype.ext ((h.2 P (t'.1 ∘ a) (t'.1 ∘ b) (t'.1 ∘ c) (by rw [map_rel, h.1, map_one])).unique
      ⟨t.2, e'⟩ ⟨t'.2, rfl, rfl, rfl⟩)
  · obtain ⟨t, ht, h1, h2, h3⟩ := (h.2 P _ _ _ s.2).exists
    exact ⟨⟨t, ht⟩, Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))⟩

theorem hom_finite {G : Type} [Group G] [TopologicalSpace G] {g r : ℕ} {a b : Fin g → G} {c : Fin r → G} (h : IsType a b c)
    (P : Type) [Group P] [Finite P] : Finite {t : G →* P // IsLocallyConstant t} :=
  Finite.of_equiv _ (hom_equiv h P).some.symm

theorem hopf (G H : Type) [Group G] [TopologicalSpace G] [Pf G] [Group H] [TopologicalSpace H] (g r : ℕ) (a b : Fin g → G) (c : Fin r → G)
    (a' b' : Fin g → H) (c' : Fin r → H) (f : G →* H) (h : IsType a b c) (h' : IsType a' b' c') (hf : Continuous f)
    (hs : Function.Surjective f) : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G) (U := {x}ᶜ) isOpen_compl_singleton
    (fun e => hne (Set.mem_singleton_iff.1 e).symm)
  have : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := hom_finite h' (G ⧸ N.toSubgroup)
  let φ : {t : H →* G ⧸ N.toSubgroup // IsLocallyConstant t} → {t : G →* G ⧸ N.toSubgroup // IsLocallyConstant t} :=
    fun t => ⟨t.1.comp f, t.2.comp_continuous hf⟩
  have hi : Function.Injective φ := fun t t' e =>
    Subtype.ext ((MonoidHom.cancel_right hs).1 (congrArg Subtype.val e))
  have hsu : Function.Surjective φ :=
    (Finite.injective_iff_surjective_of_equiv ((hom_equiv h' _).some.trans (hom_equiv h _).some.symm)).1 hi
  obtain ⟨t, ht⟩ := hsu ⟨QuotientGroup.mk' _, (lc_iff _).2 (by rw [QuotientGroup.ker_mk']; exact N.isOpen)⟩
  have e : t.1 (f x) = QuotientGroup.mk' N.toSubgroup x := DFunLike.congr_fun (congrArg Subtype.val ht) x
  rw [hx, map_one] at e
  exact hN ((QuotientGroup.eq_one_iff x).1 e.symm) rfl

theorem exists_nonabelian (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup ℓ P ∧ ∃ x y : P, x * y ≠ y * x := by
  have := Fact.mk hℓ
  refine ⟨Multiplicative (ZMod ℓ) ≀ᵣ Multiplicative (ZMod ℓ), inferInstance, inferInstance, IsPGroup.of_card (n := ℓ + 1) ?_,
    ⟨id, 1⟩, ⟨1, Multiplicative.ofAdd 1⟩, fun e => ?_⟩
  · rw [RegularWreathProduct.card]; simp [pow_succ]
  · have := congrFun (congrArg RegularWreathProduct.left e) 1
    simp at this

theorem nonAb (G : Type) [Group G] [TopologicalSpace G] (g r ℓ : ℕ) (a b : Fin g → G) (c : Fin r → G) (h : IsType a b c) (hg : 2 ≤ g)
    (hℓ : ℓ.Prime) : ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : G →* P),
      IsPGroup ℓ P ∧ IsLocallyConstant t ∧ ∃ x y, t (x * y) ≠ t (y * x) := by
  obtain ⟨P, _, _, hP, x, y, hxy⟩ := exists_nonabelian ℓ hℓ
  obtain ⟨t, ht, h1, -, -⟩ := (h.2 P (fun i => if i.1 = 0 then x else y) (fun _ => 1) (fun _ => 1) (by simp [rel])).exists
  refine ⟨P, _, inferInstance, t, hP, ht, a ⟨0, by omega⟩, a ⟨1, by omega⟩, ?_⟩
  have e0 : t (a ⟨0, by omega⟩) = x := congrFun h1 _
  have e1 : t (a ⟨1, by omega⟩) = y := congrFun h1 _
  rwa [map_mul, map_mul, e0, e1]

theorem isOpen_normalCore {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G) [K.FiniteIndex]
    (hK : IsOpen (K : Set G)) : IsOpen (K.normalCore : Set G) :=
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ (K.normalCore_isClosed (K.isClosed_of_isOpen hK))

theorem bounded_index {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {g r : ℕ} {a b : Fin g → G} {c : Fin r → G}
    (h : IsType a b c) (m : ℕ) : ∃ O : Set G, IsOpen O ∧ 1 ∈ O ∧
      ∀ K : Subgroup G, IsOpen (K : Set G) → K.FiniteIndex → K.index ≤ m → O ⊆ K := by
  have (k : ℕ) := hom_finite h (Equiv.Perm (Fin k))
  refine ⟨⋂ k : Fin (m + 1), ⋂ t : {t : G →* Equiv.Perm (Fin k) // IsLocallyConstant t}, (t.1.ker : Set G),
    isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun t => (lc_iff _).1 t.2, by simp, fun K hK hfin hm x hx => ?_⟩
  let e : G ⧸ K ≃ Fin K.index := Finite.equivFin _
  let t : G →* Equiv.Perm (Fin K.index) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ K))
  have hker : t.ker = K.normalCore := by
    rw [Subgroup.normalCore_eq_ker]; ext z; simp [t, MonoidHom.mem_ker]
  have hx' : x ∈ t.ker := Set.mem_iInter.1 (Set.mem_iInter.1 hx ⟨K.index, by omega⟩)
    ⟨t, (lc_iff _).2 (hker ▸ isOpen_normalCore K hK)⟩
  exact K.normalCore_le (hker ▸ hx')

section unram
variable {E : Type} [Group E] {Δ U : Subgroup E} {A : Type} [CommGroup A]

def kerIn (χ : ↥(U ⊓ Δ) →* A) : Subgroup Δ := χ.ker.map (Subgroup.inclusion inf_le_right)

theorem mem_kerIn (χ : ↥(U ⊓ Δ) →* A) (z : Δ) : z ∈ kerIn χ ↔ ∃ h : z.1 ∈ U, χ ⟨z.1, h, z.2⟩ = 1 := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.2.1, hw⟩
  · rintro ⟨h, hw⟩; exact ⟨_, hw, rfl⟩

theorem index_kerIn [Finite A] (χ : ↥(U ⊓ Δ) →* A) : (kerIn χ).index ≤ Nat.card A * (U.subgroupOf Δ).index := by
  rw [kerIn, Subgroup.index_map_of_injective _ (Subgroup.inclusion_injective _), Subgroup.inclusion_range,
    Subgroup.inf_subgroupOf_right, Subgroup.index_ker]
  exact Nat.mul_le_mul_right _ (Finite.card_subtype_le _)

theorem isOpen_kerIn [TopologicalSpace E] (hU : IsOpen (U : Set E)) (χ : ↥(U ⊓ Δ) →* A) (hχ : IsLocallyConstant χ) :
    IsOpen (kerIn χ : Set Δ) := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (hχ {1})
  refine isOpen_induced_iff.2 ⟨O ∩ U, hO.inter hU, Set.ext fun z => ?_⟩
  rw [SetLike.mem_coe, mem_kerIn]
  exact ⟨fun hz => ⟨hz.2, (Set.ext_iff.1 e ⟨z.1, hz.2, z.2⟩).1 hz.1⟩, fun ⟨h, hz⟩ => ⟨(Set.ext_iff.1 e ⟨z.1, h, z.2⟩).2 hz, h⟩⟩

def Keeps (χ : ↥(U ⊓ Δ) →* A) (γ : E) : Prop := ∀ x y : ↥(U ⊓ Δ), y.1 = γ * x.1 * γ⁻¹ → χ y = χ x

theorem Keeps.mul {χ : ↥(U ⊓ Δ) →* A} {γ : E} (h : Keeps χ γ) (v : ↥(U ⊓ Δ)) : Keeps χ (γ * v) := fun x y e => by
  rw [h (v * x * v⁻¹) y (by rw [e]; simp [mul_assoc])]
  simp

theorem keeps_iff [Δ.Normal] (χ : ↥(U ⊓ Δ) →* A) {γ : E} (hγ : γ ∈ U) (δ : Δ)
    (h : ∀ x y : Δ, y.1 = γ * x.1 * γ⁻¹ → y⁻¹ * (δ * x * δ⁻¹) ∈ kerIn χ) : Keeps χ γ ↔ Keeps χ δ := by
  have key (x : ↥(U ⊓ Δ)) : ∃ y y' : ↥(U ⊓ Δ), y.1 = γ * x.1 * γ⁻¹ ∧ y'.1 = δ.1 * x.1 * δ.1⁻¹ ∧ χ y' = χ y := by
    let y : ↥(U ⊓ Δ) := ⟨γ * x.1 * γ⁻¹, U.mul_mem (U.mul_mem hγ x.2.1) (U.inv_mem hγ), Subgroup.Normal.conj_mem ‹_› _ x.2.2 γ⟩
    obtain ⟨w, hw, e⟩ := h ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ rfl
    have e' : w.1 = y.1⁻¹ * (δ.1 * x.1 * δ.1⁻¹) := congrArg Subtype.val e
    refine ⟨y, y * w, rfl, by rw [Subgroup.coe_mul, e', mul_inv_cancel_left], ?_⟩
    rw [map_mul, show χ w = 1 from hw, mul_one]
  constructor
  · intro hk x z e
    obtain ⟨y, y', h1, h2, h3⟩ := key x
    rw [show z = y' from Subtype.ext (e.trans h2.symm), h3, hk x y h1]
  · intro hk x z e
    obtain ⟨y, y', h1, h2, h3⟩ := key x
    rw [show z = y from Subtype.ext (e.trans h1.symm), ← h3, hk x y' h2]

theorem prime_dvd (χ : ↥(U ⊓ Δ) →* A) [(kerIn χ).FiniteIndex] {p : ℕ} (hp : p.Prime) (h : p ∣ (kerIn χ).normalCore.index) :
    p ∣ (U.subgroupOf Δ).normalCore.index * Nat.card A := by
  have := Fact.mk hp
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := Δ ⧸ (kerIn χ).normalCore) p h
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← hq, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_mul]
  intro u
  have hz : u * z ^ (U.subgroupOf Δ).normalCore.index * u⁻¹ ∈ U.subgroupOf Δ := (U.subgroupOf Δ).normalCore.pow_index_mem z u
  rw [← conj_pow]
  generalize u * z ^ (U.subgroupOf Δ).normalCore.index * u⁻¹ = w at hz
  exact ⟨⟨w.1, hz, w.2⟩ ^ Nat.card A, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, pow_card_eq_one'], by rw [map_pow]; rfl⟩

end unram

theorem unram (E : Type) [Group E] [TopologicalSpace E] [Pf E] (Δ : Subgroup E) [Δ.Normal] (g r ℓ : ℕ) (a b : Fin g → Δ) (c : Fin r → Δ)
    (U : Subgroup E) (hΔ : IsClosed (Δ : Set E)) (h : IsType a b c) (hℓ : ℓ.Prime) (hU : IsOpen (U : Set E)) :
    ∃ (U₀ : Subgroup E) (n : ℕ), IsOpen (U₀ : Set E) ∧ Δ ≤ U₀ ∧
      ∀ p > n, p.Prime → ∀ γ ∈ U ⊓ U₀, InnerOff p Δ γ → TrivialOn ℓ Δ U γ := by
  have : CompactSpace Δ := isCompact_iff_compactSpace.1 hΔ.isCompact
  have fin (K : Subgroup Δ) (hK : IsOpen (K : Set Δ)) : K.FiniteIndex :=
    have := K.quotient_finite_of_isOpen hK
    Subgroup.finiteIndex_of_finite_quotient
  have hV : (U.subgroupOf Δ).FiniteIndex := fin _ (hU.preimage continuous_subtype_val)
  have nz (j : ℕ) : NeZero (ℓ ^ j) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have card (j : ℕ) : Nat.card (Multiplicative (ZMod (ℓ ^ j))) = ℓ ^ j := by simp
  let T (j : ℕ) (γ : E) : Prop := ∀ χ : ↥(U ⊓ Δ) →* Multiplicative (ZMod (ℓ ^ j)), IsLocallyConstant χ → Keeps χ γ
  have lev (δ : Δ) : ∃ j, T j δ → ∀ i, T i δ := by
    by_cases hδ : ∀ i, T i δ
    · exact ⟨0, fun _ => hδ⟩
    · obtain ⟨j, hj⟩ := not_forall.1 hδ
      exact ⟨j, fun e => (hj e).elim⟩
  choose lev hlev using lev
  obtain ⟨j₀, hj₀⟩ := (Set.finite_range fun q : Δ ⧸ U.subgroupOf Δ => lev q.out).bddAbove
  have all (δ : Δ) (hδ : ∀ j ≤ j₀, T j δ) (i : ℕ) : T i δ := by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf Δ) δ
    have h1 := hj₀ ⟨(δ : Δ ⧸ U.subgroupOf Δ), rfl⟩
    simp only [hv] at h1
    have h2 := hlev (δ * v) (fun χ hχ => (hδ _ h1 χ hχ).mul ⟨v.1.1, v.2, v.1.2⟩) i
    intro χ hχ
    simpa using (h2 χ hχ).mul ⟨v.1.1, v.2, v.1.2⟩⁻¹
  obtain ⟨O, hO, h1, hOK⟩ := bounded_index h (ℓ ^ j₀ * (U.subgroupOf Δ).index)
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) (hO'.inter hU) ⟨h1, U.one_mem⟩
  have hWT (w : E) (hw : w ∈ W.toSubgroup) (j : ℕ) (hj : j ≤ j₀) : T j w := by
    intro χ hχ x y e
    have hK := isOpen_kerIn hU χ hχ
    have hm : (y * x⁻¹).1 ∈ W.toSubgroup := by
      have := W.toSubgroup.mul_mem hw (Subgroup.Normal.conj_mem inferInstance _ (W.toSubgroup.inv_mem hw) x.1)
      simpa [e, mul_assoc] using this
    have := hOK _ hK (fin _ hK) ((index_kerIn χ).trans (Nat.mul_le_mul_right _
      (by rw [card]; exact Nat.pow_le_pow_right hℓ.pos hj))) (a := ⟨(y * x⁻¹).1, (y * x⁻¹).2.2⟩) (hW hm).1
    obtain ⟨_, h3⟩ := (mem_kerIn χ _).1 this
    have h4 : χ (y * x⁻¹) = 1 := h3
    rwa [map_mul, map_inv, mul_inv_eq_one] at h4
  refine ⟨W.toSubgroup ⊔ Δ, max (U.subgroupOf Δ).normalCore.index ℓ, Subgroup.isOpen_mono le_sup_left W.isOpen, le_sup_right, ?_⟩
  rintro p hpn hp γ ⟨hγ, hγ'⟩ ⟨δ, hδ⟩
  have iff (j : ℕ) (χ : ↥(U ⊓ Δ) →* Multiplicative (ZMod (ℓ ^ j))) (hχ : IsLocallyConstant χ) : Keeps χ γ ↔ Keeps χ δ := by
    have hK := isOpen_kerIn hU χ hχ
    have := fin _ hK
    refine keeps_iff χ hγ δ fun x y e => (kerIn χ).normalCore_le
      (hδ _ inferInstance (isOpen_normalCore _ hK) (fun hd => ?_) x y e)
    rcases hp.dvd_mul.1 (prime_dvd χ hp hd) with hd | hd
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hd) (by omega)
    · rw [card] at hd
      exact absurd (Nat.le_of_dvd hℓ.pos (hp.dvd_of_dvd_pow hd)) (by omega)
  obtain ⟨w, hw, d, hd, e⟩ := (Set.ext_iff.1 (Subgroup.mul_normal W.toSubgroup Δ) γ).1 hγ'
  have e : w * d = γ := e
  have hdU : d ∈ U := by
    have := U.mul_mem (U.inv_mem (hW hw).2) hγ
    rwa [← e, inv_mul_cancel_left] at this
  intro j χ hχ
  refine (iff j χ hχ).2 (all δ (fun i hi ψ hψ => (iff i ψ hψ).1 ?_) j χ hχ)
  exact e ▸ (hWT w hw i hi ψ hψ).mul ⟨d, hdU, hd⟩

end SectionsAndComplements.FunctionField₂.HopfProperty

theorem SectionsAndComplements.FunctionField₂.profinite_surface_group_properties : SectionsAndComplements.FunctionField₂.Q where
  hopf G H _ _ _ _ _ _ := SectionsAndComplements.FunctionField₂.HopfProperty.hopf G H
  nonAb := SectionsAndComplements.FunctionField₂.HopfProperty.nonAb
  unram := SectionsAndComplements.FunctionField₂.HopfProperty.unram
