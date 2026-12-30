import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Edge
open Iwasawa
variable {p : ℕ} [Fact p.Prime] {α G Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] (E : Edge p G)

variable (Λ) in
theorem extends_ofD : Bdry.Extends (E.ofD Λ) (push Λ E.incl).toRingHom :=
  ⟨by simp, fun a ha => by simpa using E.isHom_incl.I_le (.id Λ) ha⟩

structure TameBasis where
  ι : Type
  r : C(G, E.D)
  w : ι → LocallyConstant G ℤ
  r_mul : ∀ (k : E.D) g, r (k * g) = k * r g
  w_mul : ∀ i (k : E.D) g, w i (k * g) = w i g
  e : ∀ (A : Type) [CommRing A], Iwasawa A G ≃+ (ι → Iwasawa A E.D)
  e_mul : ∀ (A : Type) [CommRing A] a x i, e A (push A E.incl a * x) i = a * e A x i
  integral_e : ∀ (A : Type) [CommRing A] x i ψ, integral (e A x i) ψ = integral x (w i * ψ.comap r)

instance nonempty_tameBasis : Nonempty E.TameBasis := by
  choose ι r w a b e c d using exists_slices (p := p) E.incl Subtype.val_injective
  exact ⟨ι, r, w, a, b, e, c, d⟩

namespace TameBasis
variable {E} (B : E.TameBasis) (i : B.ι) {x : E.𝔸 Λ}

theorem mem_iff {k : ℕ} {a : Iwasawa Λ G} : a ∈ E.I Λ ^ k ↔ ∀ i, B.e Λ a i ∈ E.units.I Λ ^ k := by
  rw [E.I_eq_map_units Λ, ← Ideal.map_pow, Bdry.mem_map_iff_of_pi (push Λ E.incl).toRingHom (B.e Λ) (B.e_mul Λ)]

theorem e_mapCoeff (f : Λ →+* Λ') (a) : B.e Λ' (mapCoeff G f a) i = mapCoeff _ f (B.e Λ a i) :=
  integral_bijective.1 <| AddMonoidHom.ext fun ψ => by
    rw [B.integral_e Λ', integral_map f.toAddMonoidHom (x := a) (y := mapCoeff G f a) (by simp),
      integral_map f.toAddMonoidHom (x := B.e Λ a i) (y := mapCoeff _ f (B.e Λ a i)) (by simp), B.integral_e Λ]

variable (Λ) in
theorem exists_coeff : ∃ L : E.𝔸 Λ →+ E.units.𝔸 Λ, (∀ (a : Iwasawa Λ G) (n : ℕ), L (algebraMap _ _ a * Bdry.inv _ _ ^ n) =
    algebraMap _ _ (B.e Λ a i) * Bdry.inv _ _ ^ n) ∧ ∀ k, ∀ x ∈ E.𝕀 Λ ^ k, L x ∈ E.units.𝕀 Λ ^ k := by
  refine Bdry.exists_addHom (I := E.I Λ) (T := E.T Λ) (E.units.𝕀 Λ) (fun n => .mk' (fun a => algebraMap _ (E.units.𝔸 Λ) (B.e Λ a i) * Bdry.inv _ _ ^ n)
    (by simp [add_mul])) (fun n a => ?_) fun n k a h => Bdry.term_mem_iff.2 (B.mem_iff.1 h i)
  rw [AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, ← Bdry.term_eq _ (Nat.le_add_right n 1), ← E.push_T Λ, B.e_mul Λ,
    Nat.add_sub_cancel_left, pow_one]

variable (Λ) in
def coeff : E.𝔸 Λ →+ E.units.𝔸 Λ := (B.exists_coeff Λ i).choose

theorem coeff_term (a : Iwasawa Λ G) (n : ℕ) :
    B.coeff Λ i (algebraMap _ _ a * Bdry.inv _ _ ^ n) = algebraMap _ _ (B.e Λ a i) * Bdry.inv _ _ ^ n :=
  (B.exists_coeff Λ i).choose_spec.1 a n

theorem coeff_mem {k : ℕ} (h : x ∈ E.𝕀 Λ ^ k) : B.coeff Λ i x ∈ E.units.𝕀 Λ ^ k := (B.exists_coeff Λ i).choose_spec.2 k x h

theorem mem_of_coeff {k : ℕ} (h : ∀ i, B.coeff Λ i x ∈ E.units.𝕀 Λ ^ k) : x ∈ E.𝕀 Λ ^ k := by
  obtain ⟨a, n, ha⟩ := Bdry.approx x k
  refine (Submodule.sub_mem_iff_left _ (Bdry.term_mem_iff.2 (B.mem_iff.2 fun i => ?_))).1 ha
  have := sub_mem (h i) (B.coeff_mem i ha)
  rwa [map_sub, sub_sub_cancel, coeff_term, Bdry.term_mem_iff] at this

theorem ext {y : E.𝔸 Λ} (h : ∀ i, B.coeff Λ i x = B.coeff Λ i y) : x = y :=
  sub_eq_zero.1 (Adic.eq_zero (E.𝕀 Λ) fun _ => B.mem_of_coeff (by simp [h]))

theorem exists_isUnit (h : x ∉ E.𝕀 Λ) : ∃ i, IsUnit (B.coeff Λ i x) := by
  contrapose! h
  simpa using B.mem_of_coeff (x := x) (k := 1) (by simpa [E.units.isUnit_iff rfl] using h)

theorem hasExp {c m b} (h : x.HasExp c m b) : (B.coeff Λ i x).HasExp c m fun k => B.e Λ (b k) i :=
  ⟨fun k => B.mem_iff.1 (h.mem k) i, fun K => by simpa only [map_sub, map_sum, coeff_term] using B.coeff_mem i (h.sub_mem K)⟩

theorem isOver (h : x.IsOver) : (B.coeff Λ i x).IsOver := by obtain ⟨c, m, b, h⟩ := h; exact ⟨c, m, _, B.hasExp i h⟩

theorem coeff_ofD_mul (b : E.units.𝔸 Λ) (x) : B.coeff Λ i (E.ofD Λ b * x) = b * B.coeff Λ i x := by
  refine Bdry.eq_of_terms (E.units.𝕀 Λ) (fun b => B.coeff Λ i (E.ofD Λ b * x)) (· * B.coeff Λ i x) (fun k a b h => ?_)
    (fun k a b h => by rw [← sub_mul]; exact Ideal.mul_mem_right _ _ h) (fun a n => ?_) b
  · simpa only [map_sub, sub_mul] using B.coeff_mem i (Ideal.mul_mem_right x _ ((E.extends_ofD Λ).mem_pow h))
  generalize e : algebraMap _ (E.units.𝔸 Λ) a * Bdry.inv _ _ ^ n = b
  refine Bdry.eq_of_terms (E.units.𝕀 Λ) (fun x => B.coeff Λ i (E.ofD Λ b * x)) (b * B.coeff Λ i ·) (fun k x y h => ?_)
    (fun k x y h => ?_) (fun c m => ?_) x
  · simpa only [map_sub, mul_sub] using B.coeff_mem i (Ideal.mul_mem_left _ (E.ofD Λ b) h)
  · simpa only [map_sub, mul_sub] using Ideal.mul_mem_left _ b (B.coeff_mem i h)
  rw [← e, (E.extends_ofD Λ).term (E.push_T Λ), mul_mul_mul_comm, ← RingHom.map_mul, ← pow_add, coeff_term, coeff_term,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, B.e_mul Λ, RingHom.map_mul]
  ring

theorem coeff_spec (f : Λ →+* Λ') [IsLocalHom f] (x) : B.coeff Λ' i (E.spec f x) = E.units.spec f (B.coeff Λ i x) :=
  Bdry.eq_of_terms (E.units.𝕀 Λ') (fun x => B.coeff Λ' i (E.spec f x)) (fun x => E.units.spec f (B.coeff Λ i x))
    (fun k x y h => by simpa only [map_sub] using B.coeff_mem i ((E.extends_spec f).mem_pow h))
    (fun k x y h => by simpa only [map_sub] using (E.units.extends_spec f).mem_pow (B.coeff_mem i h))
    (fun a n => by rw [spec_term, coeff_term, coeff_term, spec_term, e_mapCoeff]) x

end TameBasis

theorem ofD_injective : Function.Injective (E.ofD Λ) := fun a b h => by
  obtain ⟨B⟩ := E.nonempty_tameBasis
  obtain ⟨i, hi⟩ := B.exists_isUnit (x := (1 : E.𝔸 Λ)) fun h => E.primitive_of_isUnit isUnit_one (Ideal.le_radical h)
  exact hi.mul_right_cancel (by rw [← B.coeff_ofD_mul, h, B.coeff_ofD_mul])

theorem algebraMap_injective : Function.Injective (algebraMap (Iwasawa Λ G) (E.𝔸 Λ)) :=
  (injective_iff_map_eq_zero _).2 fun a h => Adic.eq_zero (maximalIdeal (Iwasawa Λ G)) fun k =>
    Ideal.pow_right_mono (le_maximalIdeal (E.isPrimary_I Λ).ne_top) k ((Bdry.algebraMap_mem_iff (T := E.T Λ)).1 (h ▸ zero_mem _))

theorem exists_top : ∃ E' : Edge p G, E'.D = ⊤ ∧ E.IsHom E' (.id G) :=
  ⟨.of E.ℓ ⊤ (.subgroup ⊤ isClosed_univ) ⟨E.γ, trivial, E.ℓ_γ⟩, rfl, fun _ _ => trivial, fun _ _ => .rfl⟩

variable [IsAdicComplete (maximalIdeal Λ) Λ]

theorem mapCoeff_coeff {E' : Edge p G} (hD : E'.D = ⊤) (k : E.IsHom E' (.id G)) (f : Λ →+* Λ') [IsLocalHom f] {x : E.𝔸 Λ}
    {b : Iwasawa Λ' G} (h : E.spec f x = algebraMap _ _ b) (n : ℤ) :
    mapCoeff _ f ((E'.coord Λ hD).coeff n (map k (.id Λ) x)) = (E'.coord Λ' hD).co n b :=
  (E'.coord Λ hD).map_coeff_eq _ (E'.extends_spec f) _ (E'.mapCoeff_T f) (fun s => by simp [push_mapCoeff])
    (by rw [spec_map, h]; simp) n

section
variable {Λi : α → Type} [∀ i, CommRing (Λi i)] [∀ i, IsLocalRing (Λi i)] [∀ i, IsNoetherianRing (Λi i)]
  [∀ i, PComplete p (Λi i)] (f : ∀ i, Λ →+* Λi i) [∀ i, IsLocalHom (f i)] (hf : ∀ a, (∀ i, f i a = 0) → a = 0)
include hf

omit E [Fact p.Prime] [IsFiniteZpModule p G] in
theorem eq_zero_of_mapCoeff {a : Iwasawa Λ G} (h : ∀ i, mapCoeff G (f i) a = 0) : a = 0 := by
  refine Iwasawa.ext fun U => ?_
  ext g
  simpa using hf ((proj U a).coeff g) fun i => by simpa using congrArg (fun x => (proj U x).coeff g) (h i)

theorem eq_zero_of_spec {x : E.𝔸 Λ} (h : ∀ i, E.spec (f i) x = 0) : x = 0 := by
  obtain ⟨E', hD, k⟩ := E.exists_top
  refine (map_eq_zero_iff _ (map_id_injective Λ k)).1 ((E'.coord Λ hD).eq_zero fun n => eq_zero_of_mapCoeff f hf fun i => ?_)
  rw [E.mapCoeff_coeff hD k (f i) (b := 0) (by rw [h, map_zero]), map_zero]

theorem exists_measure_of_spec {x : E.𝔸 Λ} (h : ∀ i, ∃ a : Iwasawa (Λi i) G, E.spec (f i) x = algebraMap _ _ a) :
    ∃ a : Iwasawa Λ G, x = algebraMap _ _ a := by
  obtain ⟨E', hD, k⟩ := E.exists_top
  refine ((E'.coord Λ hD).exists_eq_algebraMap (x := map k (.id Λ) x) fun n hn => eq_zero_of_mapCoeff f hf fun i => ?_).imp
    fun a ha => map_id_injective Λ k (by simp [ha])
  rw [E.mapCoeff_coeff hD k (f i) (h i).choose_spec, Bdry.Coord.co_neg _ hn]

theorem exists_eq_ofD_mul_of_spec {x y : E.𝔸 Λ} (hx : x.Primitive) (b : ∀ i, E.units.𝔸 (Λi i))
    (h : ∀ i, E.spec (f i) y = E.ofD _ (b i) * E.spec (f i) x) :
    ∃ b₀ : E.units.𝔸 Λ, y = E.ofD Λ b₀ * x ∧ ∀ i, E.units.spec (f i) b₀ = b i := by
  obtain ⟨B⟩ := E.nonempty_tameBasis
  obtain ⟨j, hj⟩ := B.exists_isUnit fun h => hx (Ideal.le_radical h)
  obtain ⟨b₀, e⟩ := hj.dvd (a := B.coeff Λ j y)
  have k i : E.units.spec (f i) b₀ = b i := (hj.map (E.units.spec (f i))).mul_left_cancel <| by
    rw [← map_mul, ← e, ← B.coeff_spec, h, B.coeff_ofD_mul, B.coeff_spec, mul_comm]
  exact ⟨b₀, sub_eq_zero.1 (E.eq_zero_of_spec f hf fun i => by rw [map_sub, map_mul, spec_map, k, h, sub_self]), k⟩
end

variable (p) in
theorem exists_image {B : Type} [CommRing B] [Nontrivial B] (f : Λ →+* B) : ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
    (_ : IsNoetherianRing S) (_ : PComplete p S) (_ : IsAdicComplete (maximalIdeal S) S) (π : Λ →+* S) (_ : IsLocalHom π)
    (g : S →+* B), Function.Surjective π ∧ Function.Injective g ∧ f = g.comp π := by
  have := f.kerLift.domain_nontrivial
  have hs := Ideal.Quotient.mk_surjective (I := RingHom.ker f)
  have := IsLocalRing.of_surjective' _ hs
  have hc : IsAdicComplete (maximalIdeal (Λ ⧸ RingHom.ker f)) (Λ ⧸ RingHom.ker f) := by
    rw [← map_maximalIdeal_of_surjective _ hs]
    exact (IsAdicComplete.map_algebraMap_iff _ _).2 (CA.isAdicComplete_of_finite _)
  refine ⟨Λ ⧸ RingHom.ker f, inferInstance, this, inferInstance, ?_, hc, _, .of_surjective _ hs, f.kerLift, hs,
    f.kerLift_injective, rfl⟩
  have : IsAdicComplete (Ideal.span {(p : Λ)}) Λ := (‹PComplete p Λ›).1
  have := (IsAdicComplete.map_algebraMap_iff (S := Λ ⧸ RingHom.ker f) (Ideal.span {(p : Λ)}) (Λ ⧸ RingHom.ker f)).2
    (CA.isAdicComplete_of_finite _)
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at this
  exact ⟨this⟩

theorem ker_spec (f : Λ →+* Λ') [IsLocalHom f] : RingHom.ker (E.spec f) = (RingHom.ker f).map (algebraMap Λ _) := by
  obtain ⟨S, _, _, _, _, _, π, _, g, hπ, hg, rfl⟩ := exists_image p f
  have : IsLocalHom g := ⟨hπ.forall.2 fun a h => (IsUnit.of_map (g.comp π) a h).map π⟩
  rw [RingHom.ker_comp_of_injective π hg, ← E.ker_spec_of_surjective π hπ]
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, ← show E.spec g (E.spec π x) = E.spec (g.comp π) x from map_map π _ _ g E.isHom_id x]
  exact ⟨fun h => E.eq_zero_of_spec (fun _ : Unit => g) (fun a h => (map_eq_zero_iff g hg).1 (h ())) fun _ => h,
    fun h => by rw [h, map_zero]⟩

end ArtinSoluble.L.Edge
