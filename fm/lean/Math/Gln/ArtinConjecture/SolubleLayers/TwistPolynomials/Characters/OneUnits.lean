import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinSoluble.G.Char
open IsLocalRing Iwasawa
variable {p d : ℕ} [hp : Fact p.Prime] {A : R.SliceRing p d} {V : Values A} {R R' : Subalgebra A.Λ V.O} {T T' G : Type}

theorem map_nonunit (h : V.Small R) {B : Type} [CommRing B] [IsLocalRing B] [Algebra A.Λ B] (f : B →ₐ[A.Λ] R) {x : B}
    (hx : ¬ IsUnit x) : ¬ IsUnit (f x) := by
  have := V.cnl h
  have := V.isLocalHom h
  obtain ⟨a, ha⟩ := V.residue h (f x)
  have h1 : x - algebraMap _ B a ∈ maximalIdeal B := fun e => ha (by simpa using e.map f)
  have h2 : algebraMap _ R a ∈ maximalIdeal R := fun e =>
    (Submodule.sub_mem_iff_right (maximalIdeal B) hx).1 h1 ((IsUnit.of_map _ a e).map _)
  exact (Submodule.sub_mem_iff_left (maximalIdeal R) h2).1 ha

theorem p_nonunit (h : V.Small R) : ¬ IsUnit (p : R) := by
  simpa using map_nonunit h (Algebra.ofId A.Λ R) A.p_mem_maximalIdeal

def ones (h : V.Small R) : Subgroup V.Oˣ where
  carrier := {u | ∃ x : R, ¬ IsUnit x ∧ (u : V.O) = 1 + x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    have := V.cnl h
    rintro u v ⟨x, hx, e⟩ ⟨y, hy, e'⟩
    exact ⟨x + (1 + x) * y, (maximalIdeal R).add_mem hx ((maximalIdeal R).mul_mem_left _ hy), by push_cast [e, e']; ring⟩
  inv_mem' := by
    have := V.cnl h
    rintro u ⟨x, hx, e⟩
    obtain ⟨y, hy⟩ := (isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal R).neg_mem hx)).exists_right_inv
    refine ⟨-y * x, (maximalIdeal R).mul_mem_left _ hx, Units.inv_eq_of_mul_eq_one_right ?_⟩
    have := congrArg Subtype.val hy
    push_cast [e] at this ⊢
    linear_combination (-x : V.O) * this

theorem ones_mono (h : V.Small R) (h' : V.Small R') (le : R ≤ R') : ones h ≤ ones h' := fun _ ⟨_, hx, e⟩ =>
  have := V.cnl h
  ⟨_, map_nonunit h' (Subalgebra.inclusion le) hx, e⟩

def HasSmallOneUnitValues (u : T → V.Oˣ) : Prop := ∃ R, ∃ h : V.Small R, ∀ t, u t ∈ ones h

namespace HasSmallOneUnitValues
variable {u v : T → V.Oˣ}
theorem one : HasSmallOneUnitValues fun _ : T => (1 : V.Oˣ) := (V.integral 0 isIntegral_zero).imp fun _ h => ⟨h.1, fun _ => one_mem _⟩
theorem comp (h : HasSmallOneUnitValues u) (f : T' → T) : HasSmallOneUnitValues fun t => u (f t) := h.imp fun _ h => h.imp fun _ h _ => h _
theorem mul (h : HasSmallOneUnitValues u) (h' : HasSmallOneUnitValues v) : HasSmallOneUnitValues fun t => u t * v t := by
  obtain ⟨R, a, h⟩ := h
  obtain ⟨R', b, h'⟩ := h'
  obtain ⟨R'', c, l, l'⟩ := V.directed a b
  exact ⟨_, c, fun t => mul_mem (ones_mono a c l (h t)) (ones_mono b c l' (h' t))⟩
theorem zpow (h : HasSmallOneUnitValues u) (n : ℤ) : HasSmallOneUnitValues fun t => u t ^ n := h.imp fun _ h => h.imp fun _ h _ => zpow_mem (h _) n
theorem prod {u : T' → T → V.Oˣ} (h : ∀ i, HasSmallOneUnitValues (u i)) (s : Finset T') : HasSmallOneUnitValues fun t => ∏ i ∈ s, u i t := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s _ ih => simpa only [Finset.prod_cons] using (h i).mul ih
theorem oneUnit (h : HasSmallOneUnitValues u) (t) : V.OneUnit (u t) := h.imp fun _ ⟨a, h⟩ => ⟨a, h t⟩
theorem of_finite [Finite T] (h : ∀ t, V.OneUnit (u t)) : HasSmallOneUnitValues u := by
  classical
  have := Fintype.ofFinite T
  simpa using prod (u := fun i t => if i = t then u i else 1)
    (fun i => (h i).imp fun _ e => ⟨e.1, fun t => by beta_reduce; split_ifs; exacts [e.2, one_mem _]⟩) .univ
end HasSmallOneUnitValues

theorem oneUnit_of_pow {u : V.O} {k : ℕ} (h : u ^ p ^ k = 1) : V.OneUnit u := by
  obtain ⟨R, hR, hu⟩ := V.integral u (.of_pow (pow_pos hp.out.pos k) (h ▸ isIntegral_one))
  have := V.cnl hR
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    simpa using (residue_eq_zero_iff _).2 (p_nonunit hR))
  refine ⟨R, hR, ⟨u, hu⟩ - 1, (residue_eq_zero_iff _).1 (eq_zero_of_pow_eq_zero (n := p ^ k) ?_), by simp⟩
  rw [map_sub, sub_pow_char_pow, ← map_pow, show (⟨u, hu⟩ : R) ^ p ^ k = 1 from Subtype.ext h]; simp

theorem HasSmallOneUnitValues.of_pow {u : T → V.Oˣ} {k : ℕ} (h : ∀ t, u t ^ p ^ k = 1) : HasSmallOneUnitValues u :=
  (HasSmallOneUnitValues.of_finite (u := fun x : rootsOfUnity (p ^ k) V.O => x.1) fun x =>
    oneUnit_of_pow ((mem_rootsOfUnity' _ _).1 x.2)).comp fun t => ⟨u t, h t⟩

def onesIn {B : Type} [CommRing B] (π : V.O →+* B) (h : V.Small R) : Submonoid B :=
  (ones h).toSubmonoid.map (π.toMonoidHom.comp (Units.coeHom _))

theorem eq_one_of_pow {h : V.Small R} {n : ℕ} (hn : n ≠ 0) {x : V.κ} (hx : x ∈ onesIn V.red h) (e : x ^ n = 1) : x = 1 := by
  have := V.cnl h
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    simpa using (residue_eq_zero_iff _).2 (p_nonunit h))
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff] at e
  obtain ⟨u, ⟨y, hy, hu⟩, hx : V.red u = x⟩ := hx
  have h1 : IsUnit (∑ i ∈ Finset.range m, (1 + y) ^ i) := (residue_ne_zero_iff_isUnit _).1 (by
    simpa [-residue_eq_zero_iff, (residue_eq_zero_iff y).2 hy, CharP.cast_eq_zero_iff _ p] using hm)
  have h2 : IsUnit (∑ i ∈ Finset.range m, x ^ i) := by simpa [← hx, hu] using (h1.map R.val).map V.red
  exact sub_eq_zero.1 (h2.mul_right_eq_zero.1 (by rw [geom_sum_mul, e, sub_self]))

theorem eq_one_of_sq (h2 : p ≠ 2) {u : V.Oˣ} (h : V.OneUnit u) (e : u * u = 1) : u = 1 := by
  refine Units.ext ((mul_self_eq_one_iff.1 (congrArg Units.val e)).resolve_right fun e => ?_)
  obtain ⟨R, hR, h⟩ := h
  exact Ring.neg_one_ne_one_of_char_ne_two (R := V.κ) (by rwa [ringChar.eq V.κ p])
    (eq_one_of_pow (h := hR) two_ne_zero ⟨u, h, by simp [e]⟩ (by simp))

theorem bar_mem (h : V.Small R) {a : A.Λbar} (ha : ¬ IsUnit (a - 1)) : V.bar a ∈ onesIn V.red h := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : ¬ IsUnit (a - 1) := fun e => ha (e.map (Ideal.Quotient.mk _))
  have h2 : IsUnit a := isUnit_of_mem_nonunits_one_sub_self _ fun e => h1 (by simpa using e.neg)
  exact ⟨(h2.map (algebraMap _ V.O)).unit, ⟨_, map_nonunit h (Algebra.ofId _ _) h1, by simp⟩, rfl⟩

variable [CommGroup G]

theorem exists_lift (h : V.Small R) {B B' : Type} [CommRing B] [CommRing B'] (π : V.O →+* B) (q : R →+* B') [IsLocalHom q]
    (i : B' →+* B) (hi : Function.Injective i) (e : ∀ x, i (q x) = π x) (φ : G →* B) (hφ : ∀ g, φ g ∈ onesIn π h) :
    ∃ ψ : G →* B'ˣ, (∀ g, ¬ IsUnit ((ψ g : B') - 1)) ∧ ∀ g, i (ψ g) = φ g := by
  have : ∀ g, ∃ b : B', ¬ IsUnit (b - 1) ∧ i b = φ g := fun g => by
    obtain ⟨u, ⟨y, hy, hu⟩, hx : π u = _⟩ := hφ g
    exact ⟨1 + q y, by simpa using hy, by simp [e, ← hx, hu]⟩
  choose b h1 h2 using this
  exact ⟨MonoidHom.toHomUnits ⟨⟨b, hi (by simp [h2])⟩, fun x y => hi (by simp [h2])⟩, h1, h2⟩

variable [TopologicalSpace G] [IsFiniteZpModule p G] {ψ : G →* V.Oˣ}

theorem isClosed_ker (h : V.Small R) {B : Type} [CommRing B] (π : V.O →+* B) (φ : G →* B) (hφ : ∀ g, φ g ∈ onesIn π h) :
    IsClosed {g | φ g = 1} := by
  rcases subsingleton_or_nontrivial B with _ | _
  · simp [eq_iff_true_of_subsingleton]
  have := V.cnl h
  let f := π.comp R.val.toRingHom
  have := IsLocalRing.of_surjective' _ f.rangeRestrict_surjective
  have := IsLocalHom.of_surjective _ f.rangeRestrict_surjective
  obtain ⟨ψ, h1, h2⟩ := exists_lift h π f.rangeRestrict f.range.subtype Subtype.val_injective (fun _ => rfl) φ hφ
  have hc := AdicCont.of_sub_one_mem (p := p) (J := maximalIdeal f.range)
    (map_natCast f.rangeRestrict p ▸ _root_.map_nonunit f.rangeRestrict _ (p_nonunit h)) h1
  have := (isCont_char_iff.2 fun n => (hc n).elim fun U hU => Filter.mem_of_superset U.mem_nhds_one hU).isOpen_ne 1
  simpa [← h2, Set.compl_setOf] using this.isClosed_compl

theorem HasSmallOneUnitValues.isClosed (h : HasSmallOneUnitValues ψ) (I : Ideal V.O) : IsClosed {g | Ideal.Quotient.mk I (ψ g) = 1} :=
  h.elim fun _ ⟨hR, h⟩ => isClosed_ker hR (Ideal.Quotient.mk I)
    ((Ideal.Quotient.mk I).toMonoidHom.comp ((Units.coeHom _).comp ψ)) fun g => ⟨_, h g, rfl⟩

theorem HasSmallOneUnitValues.isClosed_ker (h : HasSmallOneUnitValues ψ) : IsClosed {g | ψ g = 1} := by
  simpa [Ideal.Quotient.mk_eq_one_iff_sub_mem, sub_eq_zero] using h.isClosed ⊥

theorem HasSmallOneUnitValues.exists_algHom (h : HasSmallOneUnitValues ψ) :
    ∃ f : Iwasawa A.Λ G →ₐ[A.Λ] V.O, (∃ R, V.Small R ∧ ∀ x, f x ∈ R) ∧ ∀ g, f (of _ g) = ψ g := by
  obtain ⟨R, hR, h⟩ := h
  have := V.cnl hR
  obtain ⟨φ, h1, h2⟩ := exists_lift hR (.id _) (.id R) R.val.toRingHom Subtype.val_injective (fun _ => rfl)
    ((Units.coeHom _).comp ψ) fun g => ⟨_, h g, rfl⟩
  exact ⟨R.val.comp ⟨eval (algebraMap _ R) (maximalIdeal R) φ (.of_sub_one_mem (p := p) (p_nonunit hR) h1), by simp⟩,
    ⟨R, hR, fun _ => Subtype.prop _⟩, fun g => by simpa using h2 g⟩

theorem of_sub_one (h : V.Small R) (f : Iwasawa A.Λ G →ₐ[A.Λ] R) (g : G) : ¬ IsUnit (f (of _ g) - 1) := by
  have := PComplete.of_mem _ A.p_mem_maximalIdeal
  have : ¬ IsUnit (f.toRingHom (of _ g - 1)) := map_nonunit h f fun e => by simpa using e.map (aug _ _)
  rwa [RingHom.map_sub, RingHom.map_one] at this

theorem HasSmallOneUnitValues.of_algHom {f : Iwasawa A.Λ G →ₐ[A.Λ] V.O} (h : ∃ R, V.Small R ∧ ∀ x, f x ∈ R) :
    HasSmallOneUnitValues ((Units.map f.toMonoidHom).comp (univChar _ G)) :=
  h.imp fun R h => ⟨h.1, fun g => ⟨_, of_sub_one h.1 (f.codRestrict R h.2) g, by simp⟩⟩

theorem algHom_ext {f f' : Iwasawa A.Λ G →ₐ[A.Λ] V.O} (h : ∃ R, V.Small R ∧ ∀ x, f x ∈ R) (h' : ∃ R, V.Small R ∧ ∀ x, f' x ∈ R)
    (e : ∀ g, f (of _ g) = f' (of _ g)) : f = f' := by
  obtain ⟨_, a, h⟩ := h
  obtain ⟨_, b, h'⟩ := h'
  obtain ⟨R, c, l, l'⟩ := V.directed a b
  have := V.cnl c
  have := PComplete.of_mem _ A.p_mem_maximalIdeal
  have := ringHom_ext' (p := p) (maximalIdeal R) (F := (f.codRestrict R fun x => l (h x)).toRingHom)
    (F' := (f'.codRestrict R fun x => l' (h' x)).toRingHom) (p_nonunit c) (of_sub_one c _) (by simp) fun g => Subtype.ext (e g)
  exact AlgHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun this x)

theorem exists_pow {u : V.Oˣ} (h : V.OneUnit u) : ∃ ψ : Multiplicative ℤ_[p] →* V.Oˣ, HasSmallOneUnitValues ψ ∧ ψ (.ofAdd 1) = u := by
  obtain ⟨R, hR, x, hx, e⟩ := h
  have := V.cnl hR
  obtain ⟨φ, h1, h2⟩ := exists_char_padicInt (maximalIdeal R) (p_nonunit hR) (b := 1 + x) (by simpa using hx)
  exact ⟨(Units.map R.val.toMonoidHom).comp φ, ⟨R, hR, fun t => ⟨_, h1 t, by simp⟩⟩, Units.ext (by simp [h2, e])⟩

theorem HasSmallOneUnitValues.mk_eq_one {ψ : Multiplicative ℤ_[p] →* V.Oˣ} (h : HasSmallOneUnitValues ψ) {I : Ideal V.O} (e : Ideal.Quotient.mk I (ψ (.ofAdd 1)) = 1)
    (t : ℤ_[p]) : Ideal.Quotient.mk I (ψ (.ofAdd t)) = 1 :=
  PadicInt.denseRange_natCast.induction_on t ((h.isClosed I).preimage continuous_ofAdd) fun n => by
    rw [← nsmul_one n, ofAdd_nsmul]; simp [e]

theorem HasSmallOneUnitValues.pow_ext {ψ ψ' : Multiplicative ℤ_[p] →* V.Oˣ} (h : HasSmallOneUnitValues ψ) (h' : HasSmallOneUnitValues ψ') (n : ℤ) (e : ψ (.ofAdd 1) = ψ' (.ofAdd 1) ^ n)
    (t : ℤ_[p]) : ψ (.ofAdd t) = ψ' (.ofAdd t) ^ n := by
  have := HasSmallOneUnitValues.mk_eq_one (ψ := ψ * ψ' ^ (-n)) (h.mul (h'.zpow (-n))) (I := ⊥)
  simp only [Ideal.Quotient.mk_eq_one_iff_sub_mem, Ideal.mem_bot, sub_eq_zero, Units.val_eq_one, MonoidHom.mul_apply, zpow_neg,
    MonoidHom.inv_apply, mul_inv_eq_one] at this
  exact this e t

end ArtinSoluble.G.Char
