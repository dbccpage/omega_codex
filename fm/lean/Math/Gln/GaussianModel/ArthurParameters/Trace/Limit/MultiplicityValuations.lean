import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FFinite

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Limit
open Module Function IsLocalRing Polynomial

section
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem length_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) (i : Injective g) :
    length R (P ⧸ (g ∘ₗ f).range) = length R (N ⧸ f.range) + length R (P ⧸ g.range) := by
  refine length_eq_add_of_exact (Submodule.mapQ _ _ g (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩)) (Submodule.factor (LinearMap.range_comp_le_range f g))
    ((injective_iff_map_eq_zero _).2 ?_) (Submodule.factor_surjective _) ?_
  · simp [(Submodule.Quotient.mk_surjective _).forall, i.eq_iff]
  refine (Submodule.Quotient.mk_surjective _).forall.2 fun x => ⟨fun h => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · rintro ⟨⟨y⟩, e⟩; rw [← e]; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩

theorem length_pi_smul (ι : Type) [Fintype ι] (c : R) : length R ((ι → R) ⧸ (LinearMap.lsmul R (ι → R) c).range) = Fintype.card ι * Ring.ord R c := by
  classical
  have : (LinearMap.lsmul R (ι → R) c).range = .pi .univ fun _ => Ideal.span {c} := by
    ext; simp [Ideal.mem_span_singleton', funext_iff, Classical.skolem, mul_comm]
  rw [this, (Submodule.quotientPi _).length_eq]; simp [Ring.ord]

theorem length_smul [IsDomain R] [Module.Finite R N] [IsTorsionFree R N] (fin : ∀ c ≠ 0, Ring.ord R c ≠ ⊤) {τ : R} (ne : τ ≠ 0) :
    length R (N ⧸ (LinearMap.lsmul R N τ).range) = finrank R N * Ring.ord R τ := by
  obtain ⟨b, li⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank R N))
  let f := Fintype.linearCombination R b
  have i : Injective f := li.fintypeLinearCombination_injective
  have : length R (N ⧸ f.range) ≠ ⊤ := by
    have tor : IsTorsion R (N ⧸ f.range) := finrank_eq_zero_iff_isTorsion.1 (by simp [Submodule.finrank_quotient, LinearMap.finrank_range_of_inj i])
    obtain ⟨c, h, nz⟩ := Submodule.annihilator_top_inter_nonZeroDivisors tor
    obtain ⟨n, g, s⟩ := Module.Finite.exists_fin' R (N ⧸ f.range)
    refine ne_top_of_le_ne_top ?_ (length_le_of_surjective ((LinearMap.lsmul R _ c).range.liftQ g ?_) (.of_comp (g := Submodule.mkQ _) s))
    · rw [length_pi_smul]; exact WithTop.mul_ne_top (ENat.natCast_ne_top _) (fin c (nonZeroDivisors.ne_zero nz))
    · rintro _ ⟨x, rfl⟩; simpa using Submodule.mem_annihilator.1 h (g x) trivial
  have e := length_comp f (LinearMap.lsmul R N τ) (smul_right_injective N ne)
  rw [show LinearMap.lsmul R N τ ∘ₗ f = f ∘ₗ LinearMap.lsmul R _ τ from LinearMap.ext (by simp), length_comp _ _ i, length_pi_smul, add_comm] at e
  simpa using (ENat.add_right_injective_of_ne_top this e).symm

end

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem finite_closure (A F : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Algebra F K] [Algebra A K] [IsScalarTower A F K] [FiniteDimensional F K] (p : ℕ) [Fact p.Prime] [CharP A p]
    (fin : ∀ n, (iterateFrobenius A p n).Finite) : Module.Finite A (integralClosure A K) := by
  let S := separableClosure F K
  have : IsScalarTower A S K := .of_algebraMap_eq fun _ => rfl
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective A F) p
  have : Module.Finite A (integralClosure A S) := IsIntegralClosure.finite A F S _
  let ι := IsPurelyInseparable.iterateFrobenius S K p le_rfl
  have e (x) : (ι x : K) = x ^ p ^ _ := IsPurelyInseparable.algebraMap_iterateFrobenius S p le_rfl x
  let j : integralClosure A K →+* integralClosure A S := (ι.comp (algebraMap _ K)).codRestrict _ fun x =>
    (isIntegral_algebraMap_iff (A := S) (B := K)).1 (show IsIntegral A (ι x : K) from e x ▸ IsIntegral.pow x.2 _)
  have f : (j.comp (algebraMap A _)).Finite := by
    convert (RingHom.finite_algebraMap.2 this).comp (fin (IsPurelyInseparable.exponent S K))
    ext a; exact (e _).trans (map_pow (algebraMap A K) a _).symm
  have key {B C : Type} [CommRing B] [CommRing C] [Algebra A B] (j : B →+* C) (i : Injective j) (f : (j.comp (algebraMap A B)).Finite) : Module.Finite A B :=
    letI := (j.comp (algebraMap A B)).toAlgebra; haveI : Module.Finite A C := f; .of_injective (AlgHom.toLinearMap (R := A) ⟨j, fun _ => rfl⟩) i
  exact key j (fun _ _ h => Subtype.ext (ι.injective congr(($h).1))) f

def order (V : ValuationSubring K) (τ : K) : ℕ := (length V (V ⧸ Ideal.span {x : V | x = τ})).toNat

def residues (V : ValuationSubring K) (R : Set K) : Subfield (ResidueField V) := .closure (residue V '' {x | x.1 ∈ R})

def places (R : Set K) (τ : K) : Set (ValuationSubring K) := {V | R ⊆ V ∧ V.valuation τ < 1}

theorem remainders (N : Subring K) (τ : N) (ne : τ ≠ 0) [IsArtinianRing (N ⧸ Ideal.span {τ})]
    (pr : ∀ (m : Ideal N) [m.IsPrime] (x : K), ∃ a b : N, x * b = a ∧ (a ∉ m ∨ b ∉ m)) :
    (places N τ.1).Finite ∧ (∀ x : N, (∀ V ∈ places N τ.1, x.1 / τ ∈ V) → τ ∣ x) ∧
      ∀ V ∈ places N τ.1, ∀ x ∈ V, ∃ y : N, (y - x) / τ ∈ V ∧ ∀ W ∈ places N τ.1, W ≠ V → y.1 / τ ∈ W := by
  classical
  have nz : τ.1 ≠ 0 := by simpa using ne
  let m (V : places N τ.1) : Ideal N := (maximalIdeal V.1).comap (Subring.inclusion (T := V.1.toSubring) V.2.1)
  have hm (V a) : a ∈ m V ↔ V.1.valuation a < 1 := V.1.valuation_lt_one_iff _
  have le (V : places N τ.1) (a : N) : V.1.valuation a ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a.2)
  have one (V a) (h : a ∉ m V) : V.1.valuation a = 1 := (le V a).eq_of_not_lt (mt (hm V a).2 h)
  have mem (V : places N τ.1) (x) : x ∈ V.1 ↔ ∃ a b : N, x * b = a ∧ b ∉ m V := by
    rw [← V.1.valuation_le_one_iff]
    refine ⟨fun h => ?_, fun ⟨a, b, e, n⟩ => by simpa [← e, one V b n] using le V a⟩
    obtain ⟨a, b, e, n⟩ := pr (m V) x
    exact ⟨a, b, e, fun l => n.elim (· (by rw [hm, ← e, map_mul]; exact (mul_le_of_le_one_left' h).trans_lt ((hm V b).1 l))) (· l)⟩
  have inj : Injective m := fun V W e => Subtype.ext (SetLike.ext fun x => by rw [mem, mem, e])
  have onto (V) : ∃ P : MaximalSpectrum (N ⧸ Ideal.span {τ}), P.1.comap (Ideal.Quotient.mk _) = m V := by
    have l : Ideal.span {τ} ≤ m V := (Ideal.span_singleton_le_iff_mem _).2 ((hm V τ).2 V.2.2)
    have := Ideal.isPrime_map_quotientMk_of_isPrime l
    exact ⟨⟨(m V).map (Ideal.Quotient.mk _), inferInstance⟩, Ideal.comap_map_mk l⟩
  choose P hP using onto
  have fin : Finite (places N τ.1) := .of_injective P fun V W e => inj (by rw [← hP, e, hP])
  have max (V) : (m V).IsMaximal := hP V ▸ Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨fin, fun x h => by_contra fun no => ?_, fun V hV x h => ?_⟩
  · obtain ⟨V, l, s⟩ := Ideal.image_subset_nonunits_valuationSubring ((Ideal.span {τ}).colon {x}) (by simpa [Ideal.mem_span_singleton] using no)
    have lt (b : N) (d : τ ∣ b * x) : V.valuation b < 1 := V.mem_nonunits_iff.1 (s ⟨b, by simpa [Ideal.mem_span_singleton] using d, rfl⟩)
    have hV : V ∈ places N τ.1 := ⟨l, lt τ (dvd_mul_right ..)⟩
    obtain ⟨a, b, e, n⟩ := (mem ⟨V, hV⟩ _).1 (h V hV)
    exact n ((hm _ _).2 (lt b ⟨a, Subtype.ext (by push_cast; rw [← e]; field_simp)⟩))
  lift V to places N τ.1 using hV
  obtain ⟨a, b, e, n⟩ := (mem V x).1 h
  have := Fintype.ofFinite (places N τ.1)
  obtain ⟨s, hs, ns⟩ := SetLike.not_le_iff_exists.1 fun l : (Finset.univ.erase V).inf m ≤ m V =>
    have ⟨W, h, l⟩ := (max V).isPrime.inf_le'.1 l; Finset.ne_of_mem_erase h (inj ((max W).eq_of_le (max V).ne_top l))
  obtain ⟨j, c, f⟩ := IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk (.span {τ}) (b * s)) (1 : N ⧸ Ideal.span {τ})
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨r, f⟩ : τ ∣ (b * s) ^ j * (b * s * c - 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]; simp at f ⊢; linear_combination f
  have key (W : places N τ.1) : W.1.valuation (b * s : N) ^ j * W.1.valuation (b * s * c - 1 : N) ≤ W.1.valuation τ := by
    rw [← map_pow, ← map_mul, ← N.coe_pow, ← N.coe_mul, f, N.coe_mul, map_mul]; exact mul_le_of_le_one_right' (le W r)
  have dvd (W : places N τ.1) {u : K} (z : N) (l : W.1.valuation z ≤ W.1.valuation τ) (h : u ∈ W.1) : u * z / τ ∈ W.1 :=
    mul_div_assoc u _ _ ▸ mul_mem h ((W.1.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ l zero_le))
  refine ⟨a * s * c * (b * s * c) ^ j, ?_, fun W hW ne => ?_⟩
  · obtain ⟨u, g⟩ := sub_one_dvd_pow_sub_one (b * s * c) (j + 1)
    have l := key V
    rw [one V _ ((max V).isPrime.mul_notMem n ns), one_pow, one_mul] at l
    convert dvd V _ l (mul_mem h (V.2.1 u.2)) using 2
    have := congr(($g).1); push_cast at this ⊢; rw [← e]; linear_combination x * this
  · lift W to places N τ.1 using hW
    have l := key W
    have : b * s * c ∈ m W := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Finset.inf_le (f := m) (by simpa [Subtype.ext_iff] using ne) hs))
    rw [one W (_ - 1) fun h => (m W).one_notMem (by simpa using sub_mem this h), mul_one, ← map_pow] at l
    convert dvd W ((b * s) ^ j) l (W.2.1 (a * s * c * c ^ j).2) using 2
    push_cast; ring

theorem length_place (R : Subring K) [IsLocalRing R] (τ : R) [IsArtinianRing (R ⧸ Ideal.span {τ})] {V} (h : V ∈ places R τ.1) :
    letI : Algebra R V := (Subring.inclusion (T := V.toSubring) h.1).toAlgebra
    IsLocalHom (algebraMap R V) ∧ (length R (V ⧸ Ideal.span {algebraMap R V τ})).toNat = order V τ * finrank (residues V R) (ResidueField V) := by
  let : Algebra R V := (Subring.inclusion (T := V.toSubring) h.1).toAlgebra
  have loc : IsLocalHom (algebraMap R V) := by
    have l : Ideal.span {τ} ≤ (maximalIdeal V).comap (algebraMap R V) := (Ideal.span_singleton_le_iff_mem _).2 ((V.valuation_lt_one_iff _).2 h.2)
    have := Ideal.isPrime_map_quotientMk_of_isPrime l
    have e := eq_maximalIdeal (Ideal.comap_map_mk l ▸ Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    exact ⟨fun a u => by_contra fun n => e.ge n u⟩
  refine ⟨loc, ?_⟩
  have e : residues V R = (algebraMap (ResidueField R) (ResidueField V)).fieldRange := by
    refine le_antisymm (Subfield.closure_le.2 ?_) ?_
    · rintro _ ⟨x, m, rfl⟩; exact ⟨residue R ⟨x, m⟩, rfl⟩
    · rintro _ ⟨⟨x⟩, rfl⟩; exact Subfield.subset_closure ⟨algebraMap R V x, x.2, rfl⟩
  rw [length_restrictScalars R V, ENat.toNat_mul, e, order, length_eq_rank (ResidueField R), Cardinal.toNat_toENat,
    show {x : V | x = τ.1} = {algebraMap R V τ} from Set.ext fun x => (Subtype.ext_iff (a2 := algebraMap R V τ)).symm]
  exact congrArg _ (Algebra.finrank_eq_of_equiv_equiv (RingHom.rangeRestrictFieldEquiv _) (.refl _) rfl)

theorem sum_places (R : Subring K) [IsLocalRing R] (τ : R) (ne : τ ≠ 0) [IsArtinianRing (R ⧸ Ideal.span {τ})] (fin : ∀ c ≠ 0, Ring.ord R c ≠ ⊤)
    (N : Subalgebra R K) [Module.Finite R N] (pr : ∀ (m : Ideal N) [m.IsPrime] (x : K), ∃ a b : N, x * b = a ∧ (a ∉ m ∨ b ∉ m)) :
    (places R τ.1).Finite ∧ finrank R N * (Ring.ord R τ).toNat = ∑ᶠ V ∈ places R τ.1, order V τ * finrank (residues V R) (ResidueField V) := by
  classical
  have nz : τ.1 ≠ 0 := by simpa using ne
  have len := length_smul (N := N) fin ne
  have rg : (LinearMap.lsmul R N τ).range = (Ideal.span {algebraMap R N τ}).restrictScalars R := by
    ext; simp [Ideal.mem_span_singleton', Algebra.smul_def, mul_comm]
  have : IsArtinian R (N ⧸ Ideal.span {algebraMap R N τ}) := (isFiniteLength_iff_isNoetherian_isArtinian.1 (length_ne_top_iff.1 (by
    rw [← (Submodule.Quotient.restrictScalarsEquiv R _).length_eq, ← rg, len]; exact WithTop.mul_ne_top (ENat.natCast_ne_top _) (fin τ ne)))).2
  have art : IsArtinianRing (N ⧸ Ideal.span {algebraMap R N τ}) := isArtinian_of_tower R this
  have same : places N τ.1 = places R τ.1 := Set.ext fun V => and_congr_left' ⟨fun h x m => h (N.algebraMap_mem ⟨x, m⟩), fun h x m => by
    let : Algebra R V := (Subring.inclusion (T := V.toSubring) h).toAlgebra
    have : IsScalarTower R V K := .of_algebraMap_eq fun _ => rfl
    exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring (((IsIntegral.of_finite R (⟨x, m⟩ : N)).map N.val).tower_top (A := V))⟩
  obtain ⟨f, inj, surj⟩ := @remainders K _ N.toSubring (algebraMap R N τ) (fun h => nz congr(($h).1)) art pr
  rw [← same]
  refine ⟨f, ?_⟩
  have : Fintype (places N τ.1) := f.fintype
  let (V : places N τ.1) : Algebra R V.1 := (Subring.inclusion (T := V.1.toSubring) (same.le V.2).1).toAlgebra
  let i (V : places N τ.1) : N →ₐ[R] V.1 := ⟨Subring.inclusion (S := N.toSubring) (T := V.1.toSubring) V.2.1, fun _ => rfl⟩
  let φ := LinearMap.pi fun V => ((Ideal.Quotient.mkₐ R (.span {algebraMap R V.1 τ})).comp (i V)).toLinearMap
  have mem (V : places N τ.1) (x : V.1) : x ∈ Ideal.span {algebraMap R V.1 τ} ↔ x.1 / τ ∈ V.1 := Ideal.mem_span_singleton'.trans
    ⟨fun ⟨a, e⟩ => Set.mem_of_eq_of_mem (div_eq_of_eq_mul nz (congrArg Subtype.val e).symm) a.2, fun h => ⟨⟨_, h⟩, Subtype.ext (div_mul_cancel₀ _ nz)⟩⟩
  have onto : Surjective φ := fun x => by
    suffices ∀ V x, Pi.single V x ∈ φ.range from Finset.univ_sum_single x ▸ φ.range.sum_mem fun V _ => this V _
    rintro V ⟨x⟩
    obtain ⟨y, a, b⟩ := surj V V.2 x x.2
    refine ⟨y, funext fun W => ?_⟩
    obtain rfl | ne := eq_or_ne W V
    · rw [Pi.single_eq_same]; exact Ideal.Quotient.eq.2 ((mem W _).2 a)
    · rw [Pi.single_eq_of_ne ne]; exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem W _).2 (b W W.2 (mt Subtype.ext ne)))
  have ker : (LinearMap.lsmul R N τ).range = φ.ker := by
    refine rg.trans (SetLike.ext fun x => Ideal.mem_span_singleton.trans ⟨fun h => funext fun V => ?_, fun h => inj x fun V m => ?_⟩)
    · exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (map_dvd (i V) h)
    · exact (mem ⟨V, m⟩ _).1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h ⟨V, m⟩))
  rw [ker, (φ.quotKerEquivOfSurjective onto).length_eq, length_pi_of_fintype] at len
  have := congr(($len).toNat)
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_sum (WithTop.sum_ne_top.1 (len.trans_ne (WithTop.mul_ne_top (ENat.natCast_ne_top _) (fin τ ne))))] at this
  rw [← this, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun V _ => (length_place R τ (same.le V.2)).2

end ArthurParameters.Limit
