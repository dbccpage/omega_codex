import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.PadicPowers
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.CarryCocycle
import Gln.ArtinConjecture.AllFields.Lifts.TameInertia.Inertia
import Gln.ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble Gal Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {φ τ g : Dec v}

scoped instance compact_dec : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact

variable (v) in
def emb : Dec v →* 𝔾 p := F.G.subtype.comp (Dec v).subtype
variable (v) in
theorem emb_closed : IsClosedEmbedding (emb v) :=
  (continuous_subtype_val.comp continuous_subtype_val).isClosedEmbedding (Subtype.val_injective.comp Subtype.val_injective)
variable (v) in
def toD : Dec v →ₜ* v.D := ⟨(emb v).codRestrict _ fun g => ⟨g.2, g.1.2⟩, (emb_closed v).continuous.subtype_mk _⟩
variable (v) in
def InertiaInDecomposition₂ : Subgroup (Dec v) := v.place.I.comap (emb v)
def ep (g : Dec v) : ℤ_[p] := eps p (emb v g)
def tm (g : Dec v) : ℤ_[p] := v.place.tame (emb v g)
variable (v) in
abbrev decompositionFrobenius : Dec v := ⟨frob v, frob_mem v⟩
abbrev decompositionTameGenerator (w : ¬ Wild v) : Dec v := ⟨tau v, tau_mem w⟩

@[fun_prop] theorem continuous_decompositionChar : Continuous (ep (v := v)) := Units.continuous_val.comp ((map_continuous (eps p)).comp (emb_closed v).continuous)
@[fun_prop] theorem continuous_tameCocycle : Continuous (tm (v := v)) := v.place.continuous_tame.comp (emb_closed v).continuous
@[simp] theorem decompositionChar_one : ep (1 : Dec v) = 1 := by simp [ep]
theorem decompositionChar_mul (g h : Dec v) : ep (g * h) = ep g * ep h := by simp [ep]
theorem tameCocycle_mul (g h : Dec v) : tm (g * h) = tm g + ep g * tm h := v.place.tame_mul (emb v g) (emb v h)
@[simp] theorem tameCocycle_one : tm (1 : Dec v) = 0 := by simpa using tameCocycle_mul (v := v) 1 1
theorem conj_in (h : g ∈ InertiaInDecomposition₂ v) (φ : Dec v) : φ * g * φ⁻¹ ∈ InertiaInDecomposition₂ v := Place.conj_mem_I φ.2 h

theorem gen_frob (fr : v.place.IsFrob F.G φ.1) : Gen (insert φ (InertiaInDecomposition₂ v : Set (Dec v))) := .of_subgroup fun H c l g =>
  (Subgroup.mem_map_iff_mem (emb_closed v).injective).1 <| fr.D_le (K := F.K) (H := H.map (emb v)) ((emb_closed v).isClosedMap _ c)
    (fun x m => ⟨⟨⟨x, m.2⟩, v.place.I_le_D m.1⟩, l (.inr m.1), rfl⟩) ⟨φ, l (.inl rfl), rfl⟩ ⟨g.2, g.1.2⟩

structure IsBasis {m : ℕ} (N : Set (Dec v)) (g : Fin m → Dec v) : Prop where
  gen : Gen (N ∪ .range g)
  dual : ∀ i, ∃ l : Dec v →ₜ* Multiplicative ℤ_[p], (∀ x ∈ N, l x = 1) ∧ ∀ j, l (g j) = .ofAdd (if i = j then 1 else 0)

theorem basis_frob (fr : v.place.IsFrob F.G φ.1) : IsBasis (InertiaInDecomposition₂ v) fun _ : Fin 1 => φ := by
  obtain ⟨u, a, b⟩ := Place.exists_unramChar F.K v.place
  exact ⟨by simpa using gen_frob fr, fun i => ⟨u.comp (toD v), fun x => a (toD v x), fun j => by rw [if_pos (Subsingleton.elim ..)]; exact b (toD v φ) fr⟩⟩

variable (v) in
theorem exists_torus : ∃ (m : ℕ) (q : Dec v →ₜ* Multiplicative (Fin m → ℤ_[p])), Function.Surjective q ∧ ∀ g : Dec v, g.1 ∈ Tors v ↔ q g = 1 := by
  obtain ⟨m, q, s, qs, k⟩ := IsFiniteZpModule.exists_torus (p := p) (G := v.H)
  refine ⟨m, q.comp ((toCl v.D .univ).comp (toD v)), fun x => ?_, fun g => (and_iff_right g.2).trans ?_⟩
  · obtain ⟨g, e⟩ : ∃ g, toCl v.D .univ g = s x := QuotientGroup.mk_surjective _
    exact ⟨⟨⟨g, g.2.2⟩, g.2.1⟩, (congrArg q e).trans (qs x)⟩
  · change IsOfFinOrder (cl v.D .univ (toD v g).1) ↔ _
    rw [cl_coe]; exact k _

variable (v) in
theorem basis_tors : ∃ (m : ℕ) (g : Fin m → Dec v), IsBasis {g | g.1 ∈ Tors v} g := by
  obtain ⟨m, q, su, k⟩ := exists_torus v
  choose g e using fun i : Fin m => su (.ofAdd (Pi.single i 1))
  refine ⟨m, g, .of_subgroup fun H c l x => ?_, fun i => ⟨⟨.mk' (fun x => .ofAdd ((q x).toAdd i)) (by simp),
    (continuous_apply i).comp (continuous_toAdd.comp q.continuous)⟩, fun x t => congrArg (fun y => Multiplicative.ofAdd (y.toAdd i)) ((k x).1 t), fun j => ?_⟩⟩
  · refine (Subgroup.comap_map_eq_self (f := q.toMonoidHom) (H := H) fun x z => l (.inl ((k x).2 z))).le ?_
    refine (DenseRange.piMap fun _ : Fin m => PadicInt.denseRange_natCast (p := p)).induction_on (p := fun y => Multiplicative.ofAdd y ∈ H.map q.toMonoidHom)
      (q x).toAdd ((q.continuous.isClosedMap _ c).preimage continuous_ofAdd) fun a => ?_
    rw [← Finset.univ_sum_single (Pi.map _ a), ofAdd_sum]
    refine prod_mem fun i _ => ⟨g i ^ a i, H.pow_mem (l (.inr ⟨i, rfl⟩)) _, (map_pow q ..).trans ?_⟩
    rw [e, ← ofAdd_nsmul, ← Pi.single_smul]; simp
  · change Multiplicative.ofAdd ((q (g j)).toAdd i) = _
    simp [e, Pi.single_apply]

section
variable (w : ¬ Wild v)
include w
theorem ep_eq_one_of_mem_In (h : g ∈ InertiaInDecomposition₂ v) : ep g = 1 := congrArg Units.val (Cheb.eps_I w h)
theorem tameCocycle_pow_of_mem_inertia (h : g ∈ InertiaInDecomposition₂ v) (k : ℕ) : tm (g ^ k) = k * tm g := Cheb.tame_pow _ (Cheb.eps_I w h) k
theorem tm_conj_eq_ep_mul (h : g ∈ InertiaInDecomposition₂ v) (φ : Dec v) : tm (φ * g * φ⁻¹) = ep φ * tm g := v.place.tame_conj (emb v φ) (Cheb.eps_I w h)
theorem tau_in : decompositionTameGenerator w ∈ InertiaInDecomposition₂ v := (isTau_tau w).1.1.1

theorem exists_conj (h : g ∈ InertiaInDecomposition₂ v) (φ : Dec v) (k : ℕ) : ∃ ν ∈ InertiaInDecomposition₂ v, φ * g = g ^ k * ν * φ ∧ tm ν = (ep φ - k) * tm g := by
  obtain ⟨ν, e⟩ : ∃ ν, g ^ k * ν = φ * g * φ⁻¹ := mul_left_surjective _ _
  refine ⟨ν, (mul_mem_cancel_left (pow_mem h k)).1 (e ▸ conj_in h φ), by simp [e], ?_⟩
  have := congrArg tm e
  rw [tm_conj_eq_ep_mul w h, tameCocycle_mul, tameCocycle_pow_of_mem_inertia w h, ep_eq_one_of_mem_In w (pow_mem h k)] at this
  linear_combination this

theorem mem_of_open (h : g ∈ InertiaInDecomposition₂ v) (z : tm g = 0) (H : Subgroup (Dec v)) (o : IsOpen (H : Set (Dec v))) {a : ℕ} (k : g ^ p ^ a ∈ H) : g ∈ H := by
  obtain ⟨U, o, e⟩ := (emb_closed v).isOpen_iff.1 o
  obtain ⟨m, n, l⟩ := TamePlaces.TameInertia₂.pow_mem_of_tame (x := emb v g) w h z (o.mem_nhds (e.ge H.one_mem))
  obtain ⟨x, y, c⟩ := ((((Fact.out : p.Prime).coprime_iff_not_dvd).2 n).pow_left a).isCoprime
  rw [← zpow_one g, ← c, zpow_add, zpow_mul', zpow_mul', zpow_natCast, zpow_natCast]
  exact mul_mem (zpow_mem k _) (H.zpow_mem (e.le l) _)

theorem mem_of_dvd (H : Subgroup (Dec v)) (c : IsClosed (H : Set (Dec v))) (z : ∀ g ∈ InertiaInDecomposition₂ v, tm g = 0 → g ∈ H) (i : τ ∈ InertiaInDecomposition₂ v) (m : τ ∈ H) (h : g ∈ InertiaInDecomposition₂ v)
    (d : tm τ ∣ tm g) : g ∈ H := by
  obtain ⟨a, d⟩ := d
  obtain ⟨_, ⟨x, k, rfl⟩, e⟩ := Cheb.exists_tame_eq_mul v.place (Cheb.eps_I w i) (H := (H ⊓ InertiaInDecomposition₂ v).map (emb v))
    ((emb_closed v).isClosedMap _ (c.inter (v.place.isClosed_I.preimage (emb_closed v).continuous))) ⟨τ, ⟨m, i⟩, rfl⟩ a
  obtain ⟨y, rfl⟩ : ∃ y, x * y = g := mul_left_surjective _ _
  refine H.mul_mem k.1 (z _ (((InertiaInDecomposition₂ v).mul_mem_cancel_left k.2).1 h) ?_)
  rw [tameCocycle_mul, ep_eq_one_of_mem_In w k.2, show tm x = a * tm τ from e] at d
  linear_combination d

theorem tau_dvd (h : g ∈ InertiaInDecomposition₂ v) : tm (decompositionTameGenerator w) ∣ tm g := (isTau_tau w).1.2 _ ⟨h, g.1.2⟩

theorem gen_tame (fr : v.place.IsFrob F.G φ.1) : Gen (insert φ (insert (decompositionTameGenerator w) {g | g ∈ InertiaInDecomposition₂ v ∧ tm g = 0})) := .of_subgroup fun H c l =>
  gen_frob fr _ c H.one_mem (fun _ _ => H.mul_mem) <| Set.forall_mem_insert.2 ⟨l (.inl rfl), fun _ h =>
    mem_of_dvd w H c (fun _ a b => l (.inr (.inr ⟨a, b⟩))) (tau_in w) (l (.inr (.inl rfl))) h (tau_dvd w h)⟩

variable (d : ¬ Deep v)
include d
theorem decompositionChar_frobenius_sub_one_ne_zero : ep (decompositionFrobenius v) - 1 ≠ 0 := fun e => d (((isFrob_frob v).isDeep_iff (K := F.K) w).2 (Units.ext (sub_eq_zero.1 e)))

theorem in_tors (h : g ∈ InertiaInDecomposition₂ v) : g.1 ∈ Tors v := by
  let q : Dec v →ₜ* v.H := (toCl v.D .univ).comp (toD v)
  refine ⟨g.2, show IsOfFinOrder (cl v.D .univ (toD v g).1) from ?_⟩
  rw [cl_coe]
  obtain ⟨ν, i, e, t⟩ := exists_conj w h (decompositionFrobenius v) 1
  obtain ⟨k, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (decompositionChar_frobenius_sub_one_ne_zero w d) PadicInt.irreducible_p
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos _, (map_pow q g _).symm.trans ?_⟩
  refine mem_of_dvd w q.toMonoidHom.ker (isClosed_eq q.continuous continuous_const) (fun x i z => by_contra fun n => ?_) i ?_ (pow_mem h _) ?_
  · obtain ⟨U, l⟩ := IsFiniteZpModule.exists_openSubgroup (compl_singleton_mem_nhds (Ne.symm n : 1 ≠ q x))
    obtain ⟨a, k⟩ := IsFiniteZpModule.exists_pow_mem U
    exact l (mem_of_open w i z (U.toSubgroup.comap q.toMonoidHom) (U.isOpen.preimage q.continuous) (a := a) (by rw [Subgroup.mem_comap, map_pow]; exact k _)) rfl
  · have := congrArg q e
    rw [pow_one, map_mul, map_mul, map_mul, mul_comm] at this
    exact left_eq_mul.1 (mul_right_cancel this)
  · rw [t, tameCocycle_pow_of_mem_inertia w h]; push_cast; exact mul_dvd_mul_right a.dvd _

omit w in
theorem Δ_dvd (g : Dec v) : (Δ v : ℤ_[p]) ∣ ep g - 1 := by
  obtain ⟨z, o, e, k, h⟩ := LocalTorusTorsion.gen_prime (v := v) d
  obtain ⟨c, q, l⟩ : ∃ c, F.q = p ^ c ∧ c ≤ o := ⟨_, rfl, csSup_le' fun m a => (h m).2 fun g _ => a _ g.2⟩
  rw [Δ, ← e, Nat.card_zpowers, k, q, Nat.pow_div l (Fact.out : p.Prime).pos, Nat.cast_pow]
  exact (h _).1 (Nat.sub_le ..) g.1 g.2

theorem Δ_ne : (Δ v : ℤ_[p]) ≠ 0 := ne_zero_of_dvd_ne_zero (decompositionChar_frobenius_sub_one_ne_zero w d) (Δ_dvd d _)

theorem exists_coords (fr : v.place.IsFrob F.G φ.1) : ∃ e a u : Dec v → ℤ_[p], Coords (Δ v) φ e a u ∧ ep φ - 1 = Δ v * e φ ∧ a (decompositionFrobenius v) = 0 ∧
    ∀ g ∈ InertiaInDecomposition₂ v, u g = 0 ∧ ∀ x, tm g = x * tm (decompositionTameGenerator w) → a g = x := by
  have n := Δ_ne w d
  have n' : (ep (decompositionFrobenius v) - 1) * tm (decompositionTameGenerator w) ≠ 0 := mul_ne_zero (decompositionChar_frobenius_sub_one_ne_zero w d) ((isTau_tau w).1.tame_ne_zero (K := F.K) w)
  obtain ⟨e, ce, he⟩ := exists_div n (by fun_prop) (Δ_dvd d)
  let y (g : Dec v) := (ep (decompositionFrobenius v) - 1) * tm g - (ep g - 1) * tm (decompositionFrobenius v)
  have cy : Continuous y := by fun_prop
  have my (g h) : y (g * h) = y g + ep g * y h := by simp only [y, tameCocycle_mul, decompositionChar_mul]; ring
  have yi {g} (h : g ∈ InertiaInDecomposition₂ v) : y g = (ep (decompositionFrobenius v) - 1) * tm g := by simp [y, ep_eq_one_of_mem_In w h]
  have yf : y (decompositionFrobenius v) = 0 := sub_self _
  obtain ⟨a, ca, ha⟩ := exists_div n' cy <| gen_frob (φ := decompositionFrobenius v) (isFrob_frob v) _ (isClosed_dvd _ cy) (by simp [y])
    (fun g h a b => my g h ▸ a.add (b.mul_left _)) (Set.forall_mem_insert.2 ⟨yf ▸ dvd_zero _, fun g h => yi h ▸ mul_dvd_mul_left _ (tau_dvd w h)⟩)
  obtain ⟨u, ui, uf⟩ := (basis_frob fr).dual 0
  have ei {g} (h : g ∈ InertiaInDecomposition₂ v) : e g = 0 := mul_left_cancel₀ n (by rw [← he, ep_eq_one_of_mem_In w h]; ring)
  have he' (g) := sub_eq_iff_eq_add'.1 (he g)
  refine ⟨e, a, fun g => (u g).toAdd, ⟨ce, ca, continuous_toAdd.comp u.continuous, ei (one_mem _), fun g h => mul_left_cancel₀ n ?_, fun g h => mul_left_cancel₀ n' ?_, by simp,
    by simp [uf 0], (gen_frob fr).mono fun g m => .inr (m.imp_right fun h => ⟨ei h, by simp [ui g h]⟩)⟩, he _, mul_left_cancel₀ n' ?_,
    fun g h => ⟨by simp [ui g h], fun x k => mul_left_cancel₀ n' ?_⟩⟩
  · rw [← he, decompositionChar_mul, he', he']; ring
  · rw [← ha, my, ha, ha, ← he']; ring
  · rw [← ha, yf, mul_zero]
  · rw [← ha, yi h, k]; ring
end

theorem basis_deep (d : Deep v) : IsBasis ∅ ![decompositionTameGenerator d.not_wild, decompositionFrobenius v] := by
  obtain ⟨B, -, a, b⟩ := Pres.exists_deepBasis d
  have e : B.g = ![decompositionTameGenerator d.not_wild, decompositionFrobenius v] := funext (Fin.forall_fin_two.2 ⟨Subtype.ext a, Subtype.ext b⟩)
  refine ⟨(gen_tame (φ := decompositionFrobenius v) d.not_wild (isFrob_frob v)).mono ?_, fun i => ⟨B.l i, by simp, e ▸ B.dual i⟩⟩
  rintro g (rfl | rfl | h)
  exacts [.inr (.inr ⟨1, rfl⟩), .inr (.inr ⟨0, rfl⟩), .inl ((emb_closed v).injective (Cheb.eq_one_of_tame d.1 h.1 h.2))]

theorem comm_deep (d : Deep v) (g h : Dec v) : Commute g h := by
  have k (g : Dec v) (c : Commute g (decompositionFrobenius v)) : ∀ h, Commute g h := by
    refine gen_frob (φ := decompositionFrobenius v) (isFrob_frob v) _ (isClosed_eq (continuous_const_mul g) (continuous_mul_const g)) (.one_right _)
      (fun _ _ => .mul_right) (Set.forall_mem_insert.2 ⟨c, fun h i => mul_inv_eq_iff_eq_mul.1 ((emb_closed v).injective ?_)⟩)
    refine d.1.tame_injOn (conj_in i g) i ((tm_conj_eq_ep_mul d.not_wild i g).trans ?_)
    rw [ep, show eps p (emb v g) = 1 from d.2 ⟨g.2, g.1.2⟩]; exact one_mul _
  exact k g (k _ (.refl _) g).symm h

end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
