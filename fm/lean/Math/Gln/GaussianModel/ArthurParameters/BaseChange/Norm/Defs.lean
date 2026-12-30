import Gln.GaussianModel.ArthurParameters.BaseChange.Defs
import Gln.GaussianModel.ArthurParameters.BaseChange.Norm.Hilbert90
import Mathlib.NumberTheory.RamificationInertia.Galois

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place arch withArch)
open GaussianFoundations.Ideles renaming ev → evAt
open mixedEmbedding (mixedSpace)
open scoped AdeleRing Pointwise
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F]

theorem adeleMap_archIdele (f : E →+* F) (x) : adeleMap f (withArch x 1) = withArch (archMap f x) 1 :=
  GaussianFoundations.Ideles.Adele.ext (by simp [arch_adeleMap]) fun w => by simp [ev_adeleMap rfl]

theorem adeleMap_dilate (f : E →+* F) (t) : adeleMap f (Arithmetic.dilate E t) = Arithmetic.dilate F t :=
  GaussianFoundations.Ideles.Adele.ext (by simp [-Prod.algebraMap_apply, arch_adeleMap, Arithmetic.dilate, finrank_pos.ne']) fun w => by simp [ev_adeleMap rfl, Arithmetic.dilate]

namespace Norms
variable {R S : Type} [CommRing R] [CommRing S] {G}

theorem ext_entries {g h : G.points R} (e : ∀ a b, g.1 a b = h.1 a b) : g = h := Subtype.ext (Units.ext (Matrix.ext e))

theorem mapPoints_injective {f : R →+* S} (inj : Function.Injective f) : Function.Injective (G.mapPoints f) :=
  fun _ _ e => ext_entries fun a b => inj congr($(e).1 a b)

theorem exists_mapPoints [G.Generates R] {f : R →+* S} (inj : Function.Injective f) {g : G.points S} (h : ∀ a b, ∃ x, f x = g.1 a b) : ∃ k, G.mapPoints f k = g :=
  let ⟨k, m, e⟩ := (G.mem_map_points f inj g.2).2 h; ⟨⟨k, m⟩, Subtype.ext e⟩

theorem iterate_mapPoints (f : R →+* R) (k) (g : G.points R) (a b) : ((G.mapPoints f)^[k] g).1 a b = f^[k] (g.1 a b) :=
  Function.Semiconj.iterate_right (f := fun g : G.points R => g.1 a b) (fun _ => rfl) k g

variable (G) in
theorem exists_of_zeros [G.Generates R] (X : Matrix n n R) (h : ∀ P ∈ G.ideal, ev X P = 0) : ∃ g : G.points R, ∀ a b, g.1 a b = X a b :=
  have : X.det = 1 := by simpa [RingHom.map_det, sub_eq_zero] using h _ G.det_mem_ideal
  ⟨⟨Matrix.SpecialLinearGroup.toGL ⟨X, this⟩, (Generates.eq (G := G)).le (G.mem_scheme.2 h)⟩, fun _ _ => rfl⟩

theorem map_ev_eq_zero {X : Matrix n n R} {f : R →+* S} (g : G.points S) (e : ∀ a b, f (X a b) = g.1 a b) {P} (m : P ∈ G.ideal) : f (ev X P) = f 0 := by
  rw [map_ev, show X.map f = g.1.1 from Matrix.ext e, map_zero]
  exact G.mem_scheme.1 (G.points_le_scheme g.2) P m

instance : G.Generates (mixedSpace E) := ⟨G.points_le_scheme.antisymm' fun g m => by
  obtain ⟨d, α, word : ∀ (R : Type) [CommRing R] [IsLocalRing R], ∀ g ∈ G.scheme R, ∃ c, G.rootWord α c = g⟩ := G.exists_covering_word
  obtain ⟨y, rfl⟩ := G.exists_rootWord α (word ℝ) (word ℂ) m
  exact list_prod_mem (by simp [G.x_mem])⟩

theorem continuous_points [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [G.Generates R] {X : Type} [TopologicalSpace X] {f : X → G.points R}
    (h : ∀ a b, Continuous fun x => (f x).1 a b) : Continuous f := G.isClosedEmbedding_points.continuous_iff.2 (continuous_matrix h)

theorem continuous_entry [TopologicalSpace R] (a b) : Continuous fun g : G.points R => g.1 a b :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem a b

theorem continuous_mapPoints [TopologicalSpace R] [TopologicalSpace S] {f : R →+* S} (c : Continuous f) : Continuous (G.mapPoints f) :=
  continuous_induced_rng.2 ((Continuous.units_map (f.mapMatrix (m := n)).toMonoidHom (continuous_id.matrix_map c)).comp continuous_subtype_val)

end Norms
open Norms

variable (E) in
abbrev RealGroup := G.points (mixedSpace E)

variable (E) in
def toReal : G.points 𝔸[E] →* RealGroup G E := G.mapPoints arch

variable {G} in
theorem Norms.ext_points {g h : G.points 𝔸[E]} (p : toReal G E g = toReal G E h) (q : ∀ v, G.component v g = G.component v h) : g = h :=
  Subtype.ext (Arithmetic.ext_adeles congr($(p).1) fun v => congr($(q v).1))

theorem Norms.exists_point (r : RealGroup G E) (x : ∀ v : Place E, G.points (v.adicCompletion E)) (h : ∀ᶠ v in cofinite, ∀ a b, ‖(x v).1 a b‖ ≤ 1) :
    ∃ g, toReal G E g = r ∧ ∀ v, G.component v g = x v := by
  obtain ⟨g, e⟩ := exists_of_zeros G (of fun a b => Arithmetic.adele (r.1 a b) (fun v => (x v).1 a b) (h.mono fun _ h => GaussianFoundations.Ideles.mem_integers.2 (h a b)))
    fun P m => GaussianFoundations.Ideles.Adele.ext (map_ev_eq_zero r (by simp) m) fun v => map_ev_eq_zero (x v) (by simp) m
  exact ⟨g, ext_entries fun a b => congr(arch $(e a b)).trans (by simp), fun v => ext_entries fun a b => congr(evAt v $(e a b))⟩

theorem Norms.exists_real (r : RealGroup G E) : ∃ g, toReal G E g = r ∧ ∀ v, G.component v g = 1 :=
  exists_point G r 1 (.of_forall fun v a b => by by_cases h : a = b <;> simp [h])

variable (E) in
def ofReal : RealGroup G E →* G.points 𝔸[E] := .mk' (fun r => (exists_real G r).choose) fun _ _ =>
  ext_points (by simp [(exists_real G _).choose_spec.1]) (by simp [(exists_real G _).choose_spec.2])

@[simp] theorem toReal_ofReal (r) : toReal G E (ofReal G E r) = r := (exists_real G r).choose_spec.1
@[simp] theorem component_ofReal (v r) : G.component v (ofReal G E r) = 1 := (exists_real G r).choose_spec.2 v
@[fun_prop] theorem continuous_toReal : Continuous (toReal G E) := continuous_mapPoints GaussianFoundations.Ideles.continuous_arch

theorem ofReal_apply (r a b) : (ofReal G E r).1 a b = withArch (r.1 a b) ((1 : Matrix n n _) a b) :=
  GaussianFoundations.Ideles.Adele.ext (congr($(toReal_ofReal G r).1 a b).trans (by simp)) fun v => congr($((component_ofReal G v r).trans (G.component v).map_one.symm).1 a b)

@[fun_prop] theorem continuous_ofReal : Continuous (ofReal G E) := continuous_points fun a b => by
  simp only [ofReal_apply]; exact GaussianFoundations.Ideles.continuous_withArch (continuous_entry a b) continuous_const

theorem Norms.toReal_map (f : E →+* F) (g) : toReal G F (G.mapPoints (adeleMap f) g) = G.mapPoints (archMap f).toRingHom (toReal G E g) :=
  ext_entries fun _ _ => arch_adeleMap f _

theorem Norms.component_map {f : E →+* F} {v w} (h : below f w = v) (g) : G.component w (G.mapPoints (adeleMap f) g) = G.mapPoints (localMap f h) (G.component v g) :=
  ext_entries fun _ _ => ev_adeleMap h _

theorem Norms.map_mem_rational (f : E →+* F) {g} : G.mapPoints (adeleMap f) g ∈ G.rational F ↔ g ∈ G.rational E := by
  rw [mem_rational, mem_rational]; exact forall₂_congr fun _ _ => adeleMap_mem_range f

variable [Algebra E F] (θ : Gal(F/E))

variable (E F) in
def extend : G.points 𝔸[E] →* G.points 𝔸[F] := G.mapPoints (adeleMap (algebraMap E F))

def twist : G.points 𝔸[F] →* G.points 𝔸[F] := G.mapPoints (adeleMap (θ : F →+* F))

theorem isClosedEmbedding_extend : IsClosedEmbedding (extend G E F) :=
  G.isClosedEmbedding_points.of_comp_iff.1 ((isClosedEmbedding_adeleMap (algebraMap E F)).matrix_map.comp G.isClosedEmbedding_points)

theorem twist_twist (σ : Gal(F/E)) (g) : twist G θ (twist G σ g) = twist G (θ * σ) g := ext_entries fun _ _ => adeleMap_comp ..
@[simp] theorem twist_one (g) : twist G (1 : Gal(F/E)) g = g := ext_entries fun _ _ => adeleMap_id _
theorem extend_mem_rational {g} : extend G E F g ∈ G.rational F ↔ g ∈ G.rational E := map_mem_rational G _

theorem isHomeomorph_twist : IsHomeomorph (twist G θ) := isHomeomorph_iff_exists_inverse.2 ⟨continuous_mapPoints (continuous_adeleMap _), twist G θ⁻¹,
  fun _ => by simp [twist_twist], fun _ => by simp [twist_twist], continuous_mapPoints (continuous_adeleMap _)⟩

theorem twist_mem_rational {g} : twist G θ g ∈ G.rational F ↔ g ∈ G.rational F := map_mem_rational G _

@[simp] theorem twist_extend (g) : twist G θ (extend G E F g) = extend G E F g :=
  ext_entries fun _ _ => (adeleMap_comp ..).trans congr(adeleMap $(RingHom.ext θ.commutes) _)

def spin : G.Space F → G.Space F := Quotient.map' (twist G θ) fun a b h => by
  rw [QuotientGroup.leftRel_apply] at h ⊢
  rwa [← map_inv, ← map_mul, twist_mem_rational]

@[simp] theorem spin_mk (g : G.points 𝔸[F]) : spin G θ g = twist G θ g := rfl
theorem spin_smul (g ω) : spin G θ (g • ω) = twist G θ g • spin G θ ω := by induction ω using QuotientGroup.induction_on; simp

theorem Norms.orderOf_coe {E F : Type} [Field E] [Field F] [Algebra E F] (θ : Gal(F/E)) : orderOf (θ : F →+* F) = orderOf θ :=
  orderOf_injective (⟨⟨fun θ : Gal(F/E) => (θ : F →+* F), rfl⟩, fun _ _ => rfl⟩ : _ →* _) (fun _ _ e => AlgEquiv.ext fun x => congr($e x)) θ

theorem Norms.generates {E F : Type} [Field E] [Field F] [Algebra E F] {θ : Gal(F/E)} (prime : (finrank E F).Prime) (ne : θ ≠ 1) :
    orderOf θ = finrank E F ∧ IsGalois E F ∧ ∀ σ, ∃ k : ℕ, θ ^ k = σ := by
  have := finite_of_finrank_pos prime.pos
  have o : orderOf θ = finrank E F := (prime.eq_one_or_self_of_dvd _ (by
    rw [← Nat.card_zpowers, ← IntermediateField.finrank_fixedField_eq_card]; exact Dvd.intro_left _ (finrank_mul_finrank ..))).resolve_left (by simpa)
  have top := (Subgroup.zpowers θ).eq_top_of_le_card (by rw [Nat.card_zpowers, o, Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
  exact ⟨o, .of_card_aut_eq_finrank _ _ (by rw [← o, ← Nat.card_zpowers, top, Subgroup.card_top]), fun σ => mem_powers_iff_mem_zpowers.2 (top.ge trivial)⟩

theorem Norms.descend [IsGalois E F] {g} (e : ∀ σ : Gal(F/E), twist G σ g = g) : ∃ h, extend G E F h = g :=
  exists_mapPoints (isClosedEmbedding_adeleMap _).injective fun a b => exists_adeleMap fun σ => congr($(e σ).1 a b)

theorem exists_extend (prime : (finrank E F).Prime) (ne : θ ≠ 1) {g} (e : twist G θ g = g) : ∃ h, extend G E F h = g := by
  obtain ⟨-, _, h⟩ := generates prime ne
  refine descend G fun σ => ?_
  obtain ⟨k, rfl⟩ := h σ
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← twist_twist, e, ih]

structure Splitting (m : ℕ) where
  degree : finrank E F = m + 1
  toMulEquiv : RealGroup G F ≃ₜ* (Fin (m + 1) → RealGroup G E)
  extend (g k) : toMulEquiv (toReal G F (extend G E F g)) k = toReal G E g
  twist (g k) : toMulEquiv (toReal G F (twist G θ g)) k = toMulEquiv (toReal G F g) (k + 1)
  ofReal (r) : Change.extend G E F (ofReal G E r) = ofReal G F (toMulEquiv.symm fun _ => r)
  ring : ∃ ρ : mixedSpace F ≃+* (Fin (m + 1) → mixedSpace E), ∀ g k a b, (toMulEquiv g k).1 a b = ρ (g.1 a b) k

theorem Norms.exists_factors {m} (d : finrank E F = m + 1) (prime : (finrank E F).Prime) (odd : 2 < finrank E F) (ne : θ ≠ 1) :
    ∃ ρ : mixedSpace F ≃ₐ[ℝ] (Fin (m + 1) → mixedSpace E), (∀ x, ρ (archMap (algebraMap E F) x) = fun _ => x) ∧
      ∀ x, ρ (archMap (θ : F →+* F) x) = fun k => ρ x (k + 1) := by
  classical
  have o := (orderOf_coe θ).trans (generates prime ne).1
  obtain ⟨e, orth, sum, turn⟩ : ∃ e : Fin (m + 1) → mixedSpace F, (∀ j k, e j * e k = if j = k then e k else 0) ∧ ∑ k, e k = 1 ∧
      ∀ k, archMap (θ : F →+* F) (e (k + 1)) = e k := by
    obtain ⟨κ, h⟩ : ∃ κ : Spot F → Fin (m + 1), ∀ w, κ (Spot.under (θ : F →+* F) (.inl w)) = κ (.inl w) + 1 :=
      (Spot.exists_index (l := m + 1) (d ▸ prime) (d ▸ o ▸ pow_orderOf_eq_one _)).imp fun κ h w => h _ (Spot.under_inl_ne (o ▸ odd) w) 1
    choose e he using fun k => Spot.exists_adele (fun p => if κ p = k then 1 else 0) (.of_forall fun v => by split_ifs <;> simp)
    refine ⟨fun k => arch (e k), fun j k => ?_, ?_, fun k => ?_⟩
    · rw [← map_mul, ← arch.map_zero, ← apply_ite]
      exact congrArg _ (Spot.ext fun p => by rw [apply_ite p.eval, map_mul, he, he, map_zero]; grind)
    · rw [← map_sum, ← arch.map_one]; exact congrArg _ (Spot.ext (by simp [he]))
    · rw [← arch_adeleMap]
      refine congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace F) (funext fun w => ?_)
      refine (Spot.map_congr _ (p := .inl w) (y := if κ (.inl w) = k then 1 else 0) ?_).trans (.trans ?_ (he k (.inl w)).symm) <;> simp [he, h]
  let J := archMap (algebraMap E F)
  have fix : ∀ x, archMap (θ : F →+* F) (J x) = J x := arch_surjective.forall.2 fun x => by
    simp only [J, ← arch_adeleMap, adeleMap_comp]; exact congr(arch (adeleMap $(RingHom.ext θ.commutes) x))
  obtain ⟨Ξ, h⟩ : ∃ Ξ : (Fin (m + 1) → mixedSpace E) →ₐ[ℝ] mixedSpace F, ∀ y, Ξ y = ∑ k, e k * J (y k) :=
    ⟨{ toFun y := ∑ k, e k * J (y k), map_one' := by simp [sum], map_zero' := by simp, map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
       map_mul' _ _ := by simp [Finset.sum_mul_sum, mul_mul_mul_comm (e _), orth], commutes' _ := by simp [-Prod.algebraMap_apply, ← Finset.sum_mul, sum] }, fun _ => rfl⟩
  have const (x : mixedSpace E) : (Ξ fun _ => x) = J x := by rw [h, ← Finset.sum_mul, sum, one_mul]
  have inj : Function.Injective Ξ := (injective_iff_map_eq_zero _).2 fun y z => funext fun k => by
    have (j : Fin (m + 1)) : e (k - j) * J (y k) = 0 := by
      induction j using Fin.induction with
      | zero => simpa [h, Finset.mul_sum, ← mul_assoc, orth] using congr(e k * $z)
      | succ j ih => rw [← turn, ← fix, ← map_mul, ← Fin.coeSucc_eq_succ, ← sub_sub, sub_add_cancel, ih, map_zero]
    refine (map_eq_zero_iff J (archMap_injective _)).1 ?_
    rw [← const, h]
    exact Finset.sum_eq_zero fun j _ => by simpa using this (k - j)
  let ρ := AlgEquiv.ofBijective Ξ ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ξ.toLinearMap) (by
    simp only [finrank_pi_fintype, mixedEmbedding.finrank, ← finrank_mul_finrank ℚ E F, d]; simp [mul_comm])).1 inj⟩
  refine ⟨ρ.symm, fun x => ρ.symm_apply_eq.2 (const x).symm, ρ.surjective.forall.2 fun y => ρ.symm_apply_eq.2 ?_⟩
  rw [ρ.symm_apply_apply]
  change archMap _ (Ξ y) = Ξ _
  rw [h, h, ← Equiv.sum_comp (.addRight 1)]
  simp only [map_sum, map_mul, Equiv.coe_addRight, turn, fix]

theorem exists_splitting (prime : (finrank E F).Prime) (odd : 2 < finrank E F) (ne : θ ≠ 1) : ∃ m, Nonempty (Splitting G θ m) := by
  obtain ⟨m, d⟩ := Nat.exists_eq_add_one.2 prime.pos
  obtain ⟨ρ, const, turn⟩ := exists_factors θ d prime odd ne
  have cont : Continuous ρ ∧ Continuous ρ.symm := by classical exact ⟨ρ.toLinearMap.continuous_of_finiteDimensional, ρ.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let π (k) : mixedSpace F →+* mixedSpace E := (Pi.evalRingHom _ k).comp ρ.toRingEquiv.toRingHom
  choose s hs using fun y : Fin (m + 1) → RealGroup G E => exists_of_zeros G (of fun a b => ρ.symm fun k => (y k).1 a b) fun P m =>
    ρ.injective (funext fun k => map_ev_eq_zero (f := π k) (y k) (fun a b => congrFun (ρ.apply_symm_apply _) k) m)
  let S : RealGroup G F ≃ₜ* (Fin (m + 1) → RealGroup G E) :=
    { __ := MonoidHom.pi fun k => G.mapPoints (π k)
      invFun := s
      left_inv g := ext_entries fun a b => (hs ..).trans (ρ.symm_apply_apply _)
      right_inv y := funext fun k => ext_entries fun a b => congrFun (ρ.eq_symm_apply.1 (hs y a b)) k
      continuous_toFun := continuous_pi fun k => continuous_mapPoints (f := π k) ((continuous_apply k).comp cont.1)
      continuous_invFun := continuous_points fun a b => by
        simp only [hs]; exact cont.2.comp (continuous_pi fun k => (continuous_entry a b).comp (continuous_apply k)) }
  have ext (g) : S (toReal G F (extend G E F g)) = fun _ => toReal G E g := by
    rw [extend, toReal_map]; exact funext fun k => ext_entries fun a b => congrFun (const _) k
  refine ⟨m, d, S, fun g => congrFun (ext g), fun g k => ?_, fun r => ext_points (S.injective (by simp [ext])) fun w => ?_, ρ.toRingEquiv, fun _ _ _ _ => rfl⟩
  · rw [twist, toReal_map]; exact ext_entries fun a b => congrFun (turn _) k
  · simp [extend, component_map G rfl]

variable {v : Place E} {w : Place F}

namespace Convenient
variable (c : Convenient v w)
include c

theorem below_eq : below (algebraMap E F) w = v := IsDedekindDomain.HeightOneSpectrum.ext c.liesOver.1.symm

theorem below_aut : below (θ : F →+* F) w = w :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => show θ • x ∈ w.asIdeal ↔ _ by nth_rw 1 [← c.fixed θ]; exact Ideal.smul_mem_pointwise_smul_iff)

theorem exists_below {x} (h : ∀ σ : Gal(F/E), localMap _ (c.below_aut σ) x = x) : ∃ y, localMap _ c.below_eq y = x := by
  have := c.galois
  have := congr(evAt w $(adeleMap_trace E (adeleAt w x)))
  simp only [map_sum, ev_adeleMap (c.below_aut _), ev_adeleMap c.below_eq, Arithmetic.ev_adeleAt, h] at this
  exact ⟨_ / Fintype.card Gal(F/E), by rw [map_div₀, this]; simp⟩

theorem aut_aut (σ : Gal(F/E)) (x) : localMap _ (c.below_aut θ) (localMap _ (c.below_aut σ) x) = localMap _ (c.below_aut (θ * σ)) x := by
  rw [← Arithmetic.ev_adeleAt x, ← ev_adeleMap, ← ev_adeleMap, ← ev_adeleMap, adeleMap_comp]; rfl

theorem exists_norm : ∃ N : w.adicCompletion F →* v.adicCompletion E, ∀ x, localMap _ c.below_eq (N x) = ∏ σ : Gal(F/E), localMap _ (c.below_aut σ) x := by
  choose N h using fun x => c.exists_below (x := ∏ σ : Gal(F/E), localMap _ (c.below_aut σ) x) fun θ => by
    simp only [map_prod, c.aut_aut]; exact Fintype.prod_equiv (.mulLeft θ) _ _ fun _ => rfl
  have inj := (localMap _ c.below_eq).injective
  exact ⟨⟨⟨N, inj (by simp [h])⟩, fun _ _ => inj (by simp [h, Finset.prod_mul_distrib])⟩, h⟩

def norm : (w.adicCompletion F)ˣ →* (v.adicCompletion E)ˣ := Units.map c.exists_norm.choose

theorem map_norm (x) : localMap _ c.below_eq (c.norm x) = ∏ σ : Gal(F/E), localMap _ (c.below_aut σ) x := c.exists_norm.choose_spec x

theorem degree_eq : w.asIdeal.ramificationIdx (𝓞 E) * w.asIdeal.inertiaDeg (𝓞 E) = Fintype.card Gal(F/E) := by
  have := c.galois
  have := c.liesOver
  have one : v.asIdeal.primesOver (𝓞 F) = {w.asIdeal} := Set.eq_singleton_iff_unique_mem.2 ⟨⟨w.isPrime, this⟩, fun P ⟨_, _⟩ =>
    let ⟨σ, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal P Gal(F/E); e.symm.trans (c.fixed σ)⟩
  simpa [one, Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(F/E), Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(F/E)] using
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 F) Gal(F/E)

theorem val_norm (x) : Valued.v (c.norm x).1 = Valued.v x.1 ^ w.asIdeal.inertiaDeg (𝓞 E) := by
  have := c.liesOver
  have e := norm_localMap c.below_eq (c.norm x)
  rw [localDegree, toAlgebra_algebraMap, norm_eq_pow_iff] at e
  have (σ : Gal(F/E)) : Valued.v (localMap _ (c.below_aut σ) x) = Valued.v x.1 :=
    le_antisymm (Valued.toNormedField.norm_le_iff.1 (norm_localMap_self ..).le) (Valued.toNormedField.norm_le_iff.1 (norm_localMap_self ..).ge)
  rw [← pow_left_inj₀ zero_le zero_le (w.asIdeal.ramificationIdx_pos (𝓞 E)).ne', ← e, ← pow_mul', c.degree_eq, map_norm]
  simp [this]

theorem norm_sub_one {x} (h : Valued.v (x.1 - 1) < 1) : Valued.v ((c.norm x).1 - 1) < 1 := by
  rw [← Valued.toNormedField.norm_lt_one_iff] at h ⊢
  rw [← localMap_lt_one c.below_eq, map_sub, map_one, map_norm]
  refine Finset.prod_induction _ (fun x => ‖x - 1‖ < 1) (fun a b p q => ?_) (by simp) fun σ _ => by rwa [← norm_localMap_self (c.below_aut σ), map_sub, map_one] at h
  rw [show a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ((norm_mul ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) q.le).trans_lt p))
    ((IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt p q)))

end Convenient

variable (v) in
structure IsLevel (L : Subgroup (G.points 𝔸[E])) : Prop where
  isOpen : IsOpen (L : Set (G.points 𝔸[E]))
  real (r) : ofReal G E r ∈ L
  integral : ∀ g ∈ L, ∀ u, G.component u g ∈ G.integral u
  component : ∀ g ∈ L, G.component v g ∈ radical G v
  place : ∀ x ∈ radical G v, G.place v x ∈ L

def SameFlat (h : G.points 𝔸[F]) (ω ω' : G.Space F) : Prop :=
  h • ω = ω ∧ ∃ t : G.points 𝔸[F], t • ω = ω' ∧ t.1.1 ∈ Algebra.adjoin 𝔸[F] {h.1.1} ∧ ∃ Z, IsCompact Z ∧ ∀ k : ℤ, t ^ k • ω ∈ Z

end ArthurParameters.Change
