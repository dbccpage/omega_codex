import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Loc
variable {Λ : Type} [CommRing Λ] {G : Type} [Group G]

theorem hecke_single₂ (J J' : Subgroup G) (g x : G) : hk Λ J J' g (Finsupp.single (x : G ⧸ J) 1) =
    ∑ᶠ y ∈ MulAction.orbit J (g : G ⧸ J'), Finsupp.single (x • y) 1 := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J x
  rw [hk, Finsupp.linearCombination_single, one_smul, hj]
  refine finsum_mem_eq_of_bijOn (j • ·) ⟨fun y hy => MulAction.mem_orbit_of_mem_orbit j hy,
    (MulAction.injective j).injOn, fun y hy => ⟨j⁻¹ • y, MulAction.mem_orbit_of_mem_orbit _ hy, by simp⟩⟩ fun y _ => ?_
  rw [mul_smul]; rfl

theorem hecke_mapDomain_smul (J J' : Subgroup G) (g x : G) (f : G ⧸ J →₀ Λ) :
    hk Λ J J' g (f.mapDomain (x • ·)) = (hk Λ J J' g f).mapDomain (x • ·) := by
  suffices h : hk Λ J J' g ∘ₗ Finsupp.lmapDomain Λ Λ (x • ·) = Finsupp.lmapDomain Λ Λ (x • ·) ∘ₗ hk Λ J J' g from
    LinearMap.congr_fun h f
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H z =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    MulAction.Quotient.smul_mk, hecke_single₂]
  let φ : (G ⧸ J' →₀ Λ) →+ G ⧸ J' →₀ Λ := Finsupp.mapDomain.addMonoidHom (x • ·)
  have hφ : Function.Injective φ := Finsupp.mapDomain_injective (MulAction.injective x)
  change _ = φ _
  simp only [φ.map_finsum_of_injective hφ]
  simp [φ, mul_smul]

theorem hecke_single_one_apply {J J' : Subgroup G} {g : G} (fin : (MulAction.orbit J (g : G ⧸ J')).Finite) (x z : G) :
    hk Λ J J' g (Finsupp.single (x : G ⧸ J) 1) z = if ∃ a ∈ J, ∃ b ∈ J', x⁻¹ * z = a * g * b then 1 else 0 := by
  rw [hecke_single₂, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_apply']
  simp only [Finsupp.single_apply, smul_eq_iff_eq_inv_smul, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨a, ha⟩
    exact ⟨a, a.2, (a * g)⁻¹ * (x⁻¹ * z), QuotientGroup.eq.1 ha, by group⟩
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    change ((a * g : G) : G ⧸ J') = (x⁻¹ * z : G)
    rw [h, QuotientGroup.mk_mul_of_mem _ hb]

theorem hecke_single_of_le_of_mem {J J' : Subgroup G} {g : G} (h : J ≤ J') (hg : g ∈ J') (x : G) (c : Λ) :
    hk Λ J J' g (Finsupp.single (x : G ⧸ J) c) = Finsupp.single (x : G ⧸ J') c := by
  have : MulAction.orbit J (g : G ⧸ J') = {(g : G ⧸ J')} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact QuotientGroup.eq.2 (mul_mem (inv_mem (mul_mem (h a.2) hg)) hg)
  rw [← Finsupp.smul_single_one, map_smul, hecke_single₂, this, finsum_mem_singleton]
  simp [QuotientGroup.mk_mul_of_mem _ hg]

namespace ApartmentLocalization
variable {J J' J'' : Subgroup G}

def Eqv (T : (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J' →₀ Λ) : Prop := ∀ (x : G) (f : G ⧸ J →₀ Λ), T (f.mapDomain (x • ·)) = (T f).mapDomain (x • ·)

theorem hecke_equivariant (J J' : Subgroup G) (g : G) : Eqv (hk Λ J J' g) := hecke_mapDomain_smul J J' g

theorem Eqv.comp {T : (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J' →₀ Λ} {T' : (G ⧸ J' →₀ Λ) →ₗ[Λ] G ⧸ J'' →₀ Λ} (h' : Eqv T') (h : Eqv T) :
    Eqv (T' ∘ₗ T) := fun x f => by simp only [LinearMap.comp_apply, h x, h' x]

theorem Eqv.sum {α : Type} (s : Finset α) {T : α → (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J' →₀ Λ} (h : ∀ a, Eqv (T a)) :
    Eqv (∑ a ∈ s, T a) := fun x f => by
  simp only [LinearMap.sum_apply, h _ x]
  exact (map_sum (Finsupp.lmapDomain Λ Λ (x • ·)) _ _).symm

theorem mapDomain_apply (x : G) (f : G ⧸ J →₀ Λ) (y : G ⧸ J) : f.mapDomain (x • ·) (x • y) = f y :=
  Finsupp.mapDomain_apply_of_injective (MulAction.injective x) f y

theorem Eqv.single {T : (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J' →₀ Λ} (h : Eqv T) (x : G) (y : G ⧸ J) (z : G ⧸ J') :
    T (Finsupp.single (x • y) 1) (x • z) = T (Finsupp.single y 1) z := by
  rw [← mapDomain_apply x (T (Finsupp.single y 1)) z, ← h, Finsupp.mapDomain_single]

theorem Eqv.inv {T : (G ⧸ J →₀ Λ) →ₗ[Λ] G ⧸ J' →₀ Λ} (h : Eqv T) {x : G} {f : G ⧸ J →₀ Λ} (hf : ∀ y, f (x • y) = f y)
    (z : G ⧸ J') : T f (x • z) = T f z := by
  have : f.mapDomain (x • ·) = f := by
    ext y
    obtain ⟨y, rfl⟩ := MulAction.surjective x y
    exact (mapDomain_apply x f y).trans (hf y).symm
  rw [← mapDomain_apply x (T f) z, ← h, this]

theorem sum_eq_zero_of_free {H X : Type} [Group H] [Finite H] [MulAction G X] (φ : H →* G) (hH : (Nat.card H : Λ) = 0)
    (s : Finset X) (f : X → Λ) (st : ∀ h, ∀ x ∈ s, φ h • x ∈ s) (free : ∀ h, ∀ x ∈ s, φ h • x = x → h = 1)
    (inv : ∀ h x, f (φ h • x) = f x) : ∑ x ∈ s, f x = 0 := by
  let _ : MulAction H X := MulAction.compHom X φ
  have := Fintype.ofFinite H
  refine Finset.sum_cancels_of_partition_cancels (MulAction.orbitRel H X) fun x hx => ?_
  have : ∑ _h : H, f x = 0 := by simp [← Nat.card_eq_fintype_card, hH]
  rw [← this]
  symm
  refine Finset.sum_bij (fun h _ => φ h • x) (fun h _ => Finset.mem_filter.2 ⟨st h x hx, h, rfl⟩) (fun a _ b _ e => ?_)
    (fun y hy => ?_) fun h _ => (inv h x).symm
  · refine inv_mul_eq_one.1 (free _ x hx ?_)
    rw [map_mul, mul_smul, ← e, map_inv, inv_smul_smul]
  · obtain ⟨h, e⟩ := (Finset.mem_filter.1 hy).2
    exact ⟨h, Finset.mem_univ _, e⟩
end ApartmentLocalization
end ArtinAllFields.Loc
