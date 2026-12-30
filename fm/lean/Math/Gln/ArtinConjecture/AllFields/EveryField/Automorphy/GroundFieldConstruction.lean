import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.GroundFieldCharacters
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GroundFieldCharacters
open ArtinSoluble Cheb NumberField Function
variable {p : ℕ} [hp : Fact p.Prime]

theorem iota (B : ArtinSoluble.L.Base p) : ∃ ι : PadicAlgCl p ≃+* ℂ, ∀ a, B.ι (ι a) = a := by
  choose g e using fun a => B.range_ι.ge ⟨a, rfl⟩
  have inj := B.ι.injective
  let f : PadicAlgCl p →+* ℂ := .mk' ⟨⟨g, inj (by simp only [e, map_one])⟩, fun _ _ => inj (by simp only [e, map_mul])⟩
    fun a b => inj (show B.ι (g _) = B.ι (g a + g b) by simp only [e, map_add])
  exact ⟨.ofBijective f ⟨f.injective, fun z => (B.range_ι.le ⟨z, rfl⟩).imp fun a h => inj ((e a).trans h)⟩, e⟩

open Cardinal in
variable (p) in
theorem exists_iso : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have le : #ℚ_[p] ≤ 𝔠 := by
    choose s a b using fun x => mem_closure_iff_seq_limit.1 (Padic.denseRange_ratCast p x)
    choose d e using a
    exact (mk_le_of_injective (f := d) fun x y c => tendsto_nhds_unique (b x) ((b y).congr fun n => by rw [← e, ← e, c])).trans (by simp)
  have : #(PadicAlgCl p) = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le le aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] _).injective))
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by rw [this, mk_complex]))

theorem abelian {K Ω A : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [CommGroup A] (φ : (Ω ≃ₐ[K] Ω) →* A) (k : IntermediateField K Ω)
    (e : k.fixingSubgroup = φ.ker) : IsAbelianGalois K k ∧ Module.finrank K k ∣ Nat.card A := by
  have := (InfiniteGalois.normal_iff_isGalois k).1 (e ▸ inferInstance)
  refine ⟨{ is_comm := ⟨(AlgEquiv.restrictNormalHom_surjective Ω).forall₂.2 fun a b => ?_⟩ }, ?_⟩
  · rw [← map_mul, ← map_mul, MonoidHom.eq_iff, k.restrictNormalHom_ker, e, ← MonoidHom.eq_iff, map_mul, map_mul, mul_comm]
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, e, Subgroup.index_ker]; exact Subgroup.card_subgroup_dvd_card _

theorem exists_field {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] (φ : GQ →* A) (c : Continuous φ) :
    ∃ (k : DworkFamily.St.Fld) (_ : NumberField k), (∀ g, g ∈ k.fixingSubgroup ↔ φ g = 1) ∧ IsAbelianGalois ℚ k ∧ Module.finrank ℚ k ∣ Nat.card A := by
  obtain ⟨k, fin, e⟩ := GQ.exists_field (U := φ.ker) ((isOpen_discrete {1}).preimage c)
  exact ⟨k, { to_finiteDimensional := fin }, SetLike.ext_iff.1 e, abelian φ k e⟩

section
variable {k : DworkFamily.St.Fld} {d q : ℕ}

theorem sqrtNeg_mem_of_quadraticChar_eq_one (h : ∀ g ∈ k.fixingSubgroup, ch d g = 1) : rt d ∈ k :=
  (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => quadraticChar_eq_one_iff.1 (h g g.2)

variable (pos : 0 < d) (m : rt d ∈ k)
include pos m

theorem complex : IsTotallyComplex k := ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
  have := sq_nonneg (r.embedding ⟨_, m⟩)
  rw [← map_pow, show (⟨_, m⟩ : k) ^ 2 = -d from Subtype.ext (sqrtNeg_sq₂ d)] at this
  simp [pos.ne'] at this⟩

variable [NumberField k] [IsCMField k]

omit pos m in
theorem coe_conj (a : k) : (IsCMField.complexConj k a).1 = Qb.conj a :=
  Qb.toC.injective ((IsCMField.complexEmbedding_complexConj k (Qb.toC.comp (algebraMap k Qb)) a).trans (Qb.toComplex_conj _).symm)

theorem exists_of_norm (x y : ℕ) : ∃ a : 𝓞 k, (a : k) * IsCMField.complexConj k a = (x ^ 2 + d * y ^ 2 : ℕ) := by
  obtain ⟨r, sq, c⟩ : ∃ r : k, r ^ 2 = -d ∧ IsCMField.complexConj k r = -r :=
    ⟨⟨_, m⟩, Subtype.ext (sqrtNeg_sq₂ d), Subtype.ext ((coe_conj _).trans (map_sqrtNeg_eq_neg (conj_sqrtNeg_ne pos)))⟩
  obtain ⟨a, e⟩ : ∃ a : 𝓞 k, algebraMap _ k a = r := ⟨⟨r, .of_pow two_pos (sq ▸ (-d : 𝓞 k).2)⟩, rfl⟩
  refine ⟨x + y * a, ?_⟩
  simp only [map_add, map_mul, map_natCast, e, c]; push_cast
  linear_combination -(y : k) ^ 2 * sq

theorem isBase (e : 8 ∣ d + 1) (pr : q.Prime) (lt : d < q) (e' : 8 ∣ q + 1) (m' : rt q ∈ k) : AutomorphicTensorProduct.Base k := by
  refine ⟨(AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.isUnramifiedCMField_iff_inertia_le k).2 fun P hP g ⟨i, h⟩ => by_contra fun n => ?_, _, ⟨d, rt d, mod_cast pos, mod_cast sqrtNeg_sq₂ d, rfl⟩, IntermediateField.adjoin_simple_le_iff.2 m,
    ⟨q * d, _, fun ⟨r, h⟩ => ?_, mul_mem m' m, by simp [mul_pow, sqrtNeg_sq₂]⟩, d, rt d, by omega, IntermediateField.mem_adjoin_simple_self _ _, sqrtNeg_sq₂ d⟩
  · have ne {d} (pos : 0 < d) (m : rt d ∈ k) : ch d g ≠ 1 := mt quadraticChar_eq_one_iff.1 (((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq k h n ⟨_, m⟩).trans (coe_conj _)).trans_ne (conj_sqrtNeg_ne pos))
    exact ne pos m (ch_eq_one_of_coprime (v := ⟨P, hP⟩) (by omega) (by omega) (Nat.coprime_of_lt_prime pos.ne' lt pr) i (ne pr.pos m'))
  · obtain ⟨s, rfl⟩ := (pr.dvd_mul.1 ⟨d, h.symm⟩).elim id id
    exact Nat.not_dvd_of_pos_of_lt pos lt ⟨s * s, mul_left_cancel₀ pr.ne_zero (h.trans (by ring))⟩

end

theorem exists_v (B : ArtinSoluble.L.Base p) (g) : ∃ v : QPlace, v.char = p ∧ (∀ s, toAbsoluteGalois p (B.dec g s) ∈ v.D) ∧ ∀ x ∈ v.D, ∃ s, toAbsoluteGalois p (B.dec g s) = x := by
  obtain ⟨v, hv, -, hD, -⟩ := Place.IsFixed.exists_qPlace (w := B.place g) ⟨p, B.place_mem g⟩
  refine ⟨v, Filter.Germ.const_inj.1 (hv.symm.trans (B.place_mem g)), fun s => hD.mapsTo (B.mem_D.2 ⟨s, rfl⟩), fun x m => ?_⟩
  obtain ⟨y, k, rfl⟩ := hD.surjOn m
  exact (B.mem_D.1 k).imp fun _ => congrArg _

theorem on_dec (B : ArtinSoluble.L.Base p) {N : ℕ} {Q : GQ → Prop} (h : ∀ v : QPlace, v.char ∣ N * p → ∀ g ∈ v.D, Q g) (g s) : Q (toAbsoluteGalois p (B.dec g s)) :=
  let ⟨v, e, m, _⟩ := exists_v B g; h v (e.dvd.mul_left _) _ (m s)

theorem exists_const {N d q : ℕ} (seven : 7 ≤ p) (pos : 0 < d) (sp : ∀ v : QPlace, v.char ∣ N * p → ∀ g ∈ v.D, ch d g = 1) (pr : q.Prime) (e : 8 ∣ q + 1)
    (inert : ¬ IsSquare (-(q : ZMod p))) {s : GQ →* (Fin 3 → ℤˣ)} (su : Surjective s) (ss : ∀ v : QPlace, v.char ∣ N * p → ∀ g ∈ v.D, s g = 1) :
    ∃ C : Const p, C.a = 1 ∧ ∀ g, (g ∈ C.B.LimitFieldOfE ↔ ch d (toAbsoluteGalois p g) = 1) ∧ (g ∈ C.B.E₀ ↔ ch q (toAbsoluteGalois p g) = 1) ∧ C.sgn g = s (toAbsoluteGalois p g) := by
  obtain ⟨j⟩ := exists_iso p
  let B : ArtinSoluble.L.Base p := ⟨⟨by omega, (algebraMap (PadicAlgCl p) _).comp j.toRingHom, ⟨(ch d).ker, (isOpen_discrete {1}).preimage (continuous_quadraticChar d)⟩, index_ker_ch_eq_two pos,
    mt quadraticChar_eq_one_iff.1 (conj_sqrtNeg_ne pos), fun v e => sp v (e.dvd.mul_left _), 1, one_ne_zero⟩, seven, j.toRingHom.comp Qb.toC, fun _ => rfl,
    j.surjective.range_comp (algebraMap (PadicAlgCl p) ℂ_[p]), q, pr.squarefree, by omega, rt q, sqrtNeg_sq₂ q, sqrtNeg_im_pos pr.pos, inert⟩
  have onto : Surjective (toAbsoluteGalois p) := fun g => ⟨ofAbsGaloisRat p g, by simp⟩
  exact ⟨{
    B, E_eq := rfl, v_eq := rfl, b := 2, two_le := le_rfl, prime := Nat.prime_five, κ := 2 * (p ^ 2 - 1), dvd_κ := dvd_rfl, a := 1, a_pos := one_pos
    E := ⟨B.LimitFieldOfE, fun g h => (congrArg (ch d) h).trans (map_one _), (Subgroup.index_comap_of_surjective _ (f := (toAbsoluteGalois p).toMonoidHom) onto).trans (index_ker_ch_eq_two pos),
      fun g => show ch d (toAbsoluteGalois p _) ≠ 1 by simp [complexConjugation, quadraticChar_conj pos], B.place 1, B.place_mem 1, fun x m => (B.mem_D.1 m).elim fun _ e => e ▸ B.auxElement_mem_limitFieldOfE⟩
    κ_pos := by have := Nat.pow_le_pow_left seven 2; omega
    sgn := s.comp (toAbsoluteGalois p).toMonoidHom, sgn_onto := su.comp onto, sgn_dec := on_dec B ss }, rfl, fun g => ⟨.rfl, B.mem_E₀.trans quadraticChar_eq_one_iff.symm, rfl⟩⟩

theorem mem_of (k : DworkFamily.St.Fld) [NumberField k] (g) : g ∈ LimitField.ofField p k ↔ toAbsoluteGalois p g ∈ k.fixingSubgroup := .rfl

theorem ground (M : DworkFamily.St.Fld) [NumberField M] (hM : Normal ℚ M) : ∃ p₀, ∀ p ≥ p₀, ∀ [Fact (Nat.Prime p)] (Z : Finset ℕ), p ∉ Z →
    ∃ (C : Const p) (k k' : DworkFamily.St.Fld) (_ : NumberField k) (_ : IsCMField k) (_ : NumberField k'), IsGround C k ∧ Suits p M k k' ∧
      k ≤ k' ∧ IsAbelianGalois ℚ k' ∧ ∀ l ∈ Z, l.Prime → ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (l : AlgebraicIntegers₃) ∈ P →
        ∀ g ∈ DworkFamily.St.DecompositionGroupAt P, (∀ ζ : Qb, ζ ^ p = 1 → g ζ = ζ) → g ∈ k'.fixingSubgroup := by
  obtain ⟨R, hR⟩ := QPlace.exists_ram_bound M.fixingSubgroup_isOpen
  refine ⟨R + Module.finrank ℚ M + 33, fun p big hp Z hZ => ?_⟩
  have odd : p ≠ 2 := by omega
  obtain ⟨N, pN, ZN⟩ : ∃ N, ¬ p ∣ 8 * N ∧ ∀ l ∈ Z, l.Prime → l ∣ N := ⟨∏ l ∈ Z with l.Prime, l,
    hp.out.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (hp.out.prime.not_dvd_finset_prod fun l m h => by
      rw [Finset.mem_filter] at m; exact hZ ((Nat.prime_dvd_prime_iff_eq hp.out m.2).1 h ▸ m.1)),
    fun l m pr => Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨m, pr⟩)⟩
  have N0 : N * p ≠ 0 := mul_ne_zero (by rintro rfl; simp at pN) hp.out.ne_zero
  obtain ⟨d, x, y, j, hd, nm⟩ := exists_norm odd pN
  obtain ⟨q, lt, pr, hq, inert⟩ := exists_inert odd pN d
  rw [mul_assoc] at hd
  have d8 := dvd_of_mul_right_dvd hd
  have q8 := dvd_of_mul_right_dvd hq
  have pos : 0 < d := by omega
  have sp {N d} (h : 8 * N ∣ d + 1) (v : QPlace) (k : v.char ∣ N) (g) : g ∈ v.D → ch d g = 1 := quadraticChar_eq_one_of_split ((mul_dvd_mul (by decide) k).trans h)
  obtain ⟨s, cs, su, real, ss⟩ := exists_sgn N0
  obtain ⟨C, a, hC⟩ := exists_const (by omega) pos (sp hd) pr q8 inert su ss
  let ψ := (ch d).prod ((ch q).prod s)
  have cψ : Continuous ψ := (continuous_quadraticChar d).prodMk ((continuous_quadraticChar q).prodMk cs)
  obtain ⟨ν, cν, sν, oν⟩ := exists_nu p N0 (V := M.fixingSubgroup ⊓ ψ.ker) (M.fixingSubgroup_isOpen.inter ((isOpen_discrete {1}).preimage cψ))
  have c : Continuous (ψ.prod (om p / ν)) := cψ.prodMk ((continuous_modCyclotomicChar p).div' cν)
  obtain ⟨k, _, hk, ab, deg⟩ := exists_field _ c
  obtain ⟨k', _, hk', ab', -⟩ := exists_field ((ψ.prod (om p / ν)).prod (om p)) (c.prodMk (continuous_modCyclotomicChar p))
  replace hk' (g) : g ∈ k'.fixingSubgroup ↔ g ∈ k.fixingSubgroup ∧ om p g = 1 := by rw [hk', hk]; exact Prod.mk_eq_one
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker, ψ, MonoidHom.prod_apply, Prod.mk_eq_one, MonoidHom.div_apply, div_eq_one] at hk oν
  have md : rt d ∈ k := sqrtNeg_mem_of_quadraticChar_eq_one fun g m => ((hk g).1 m).1.1
  have := complex pos md
  have cm : IsCMField k := .of_isAbelianGalois k
  have d₁ := on_dec C.B (sp hd); have d₂ := on_dec C.B ss; have d₃ := on_dec C.B sν
  refine ⟨C, k, k', ‹_›, cm, ‹_›, ⟨a, isBase pos md d8 pr lt q8 (sqrtNeg_mem_of_quadraticChar_eq_one fun g m => ((hk g).1 m).1.2.1), ab, fun h => ?_, fun g m => ?_, ?_, fun g m e => ?_, fun g t => ?_,
    (exists_of_norm pos md x y).imp fun a e => ⟨j, by rw [e, nm, Nat.cast_pow]⟩⟩,
    ⟨hM, by omega, fun w hw g m => ?_, fun u => ?_, fun g => (hk' _).trans (and_congr_right' (modCyclotomicChar_eq_one_iff₂ p))⟩,
    fun x m => (InfiniteGalois.fixedField_fixingSubgroup k').le fun g => ((hk' _).1 g.2).1 ⟨x, m⟩, ab', fun l m pl P hP lP g hg fix => ?_⟩
  · refine hp.out.not_dvd_mul (m := 32) (n := p - 1) ?_ ?_ (by simpa [Nat.totient_prime hp.out] using h.trans deg) <;> apply Nat.not_dvd_of_pos_of_lt <;> omega
  · simp only [hC]; exact ((hk _).1 m).1
  · simpa [hC, complexConjugation] using real
  · simp only [hC] at m e
    obtain ⟨t, ht⟩ : ∃ t, ch q (toAbsoluteGalois p (C.B.dec 1 t * g)) = 1 := by
      obtain h | h := Int.units_eq_one_or (ch q (toAbsoluteGalois p g)); exact ⟨1, by simpa⟩
      obtain ⟨t, n⟩ := L.BaseAux.exists_moves (r := C.B.j C.B.root) (c := -C.B.d₀) (by simp [← map_pow, C.B.root_sq]) (by simpa using C.B.inert)
      rw [Ne, ← C.B.dec₀_mem_E₀, (hC _).2.1] at n
      exact ⟨t, by simp [h, (Int.units_eq_one_or _).resolve_left n]⟩
    obtain ⟨v, hv, -, all⟩ := exists_v C.B 1
    obtain ⟨i, hi, o⟩ := exists_inertia_om_eq p hv (ν (toAbsoluteGalois p g) / om p (toAbsoluteGalois p (C.B.dec 1 t * g)))
    have un : ch q i = 1 := by_contra fun n => inert (by simp [(ZMod.natCast_eq_zero_iff q p).2 (hv ▸ char_dvd_of_quadraticChar_ramified (by omega) hi n)])
    obtain ⟨r, rfl⟩ := all i (v.I_le_D hi)
    refine ⟨r * t, ?_⟩
    simp only [map_mul] at ht o
    simp only [mem_of, hk, ← C.B.dec_one, map_mul, d₁, d₂, d₃, un, one_mul, m, e, ht, mul_assoc, o, div_mul_cancel, and_self]
  · simp only [mem_of, hk, d₁, d₂, d₃, true_and, and_true]
    rw [← (hC _).2.1, ← C.B.dec₀_mem_E₀, ← C.B.dec_one, C.B.dec_mem_E₀, C.B.dec_mem_E₀, modCyclotomicChar_eq_one_iff₂, show padicCyclotomicCharacter₂ p (toAbsoluteGalois p (C.B.dec g t)) = epsL t from C.B.eps_dec]
  · obtain ⟨v, hv, -, -, hI, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
    have := Filter.Germ.const_inj.1 (hv.symm.trans hw)
    exact hR v (by omega) (hI.mapsTo m)
  · obtain ⟨v, hv, -, all⟩ := exists_v C.B 1
    obtain ⟨i, hi, rfl⟩ := padicCyclotomicCharacter_surjOn_inertia hv u
    have un : ch q i = 1 := by_contra fun n => inert (by simp [(ZMod.natCast_eq_zero_iff q p).2 (hv ▸ char_dvd_of_quadraticChar_ramified (by omega) hi n)])
    obtain ⟨g, ⟨m, e⟩, ε, n⟩ := oν (om p i)
    have o : om p g = 1 := by simp [modCyclotomicChar_eq_one_iff₂, ε]
    obtain ⟨z, hz⟩ : ∃ z, toAbsoluteGalois p z = g * i := ⟨ofAbsGaloisRat p (g * i), by simp⟩
    refine ⟨z, by rw [mem_of, hz]; exact mul_mem m (hR v (by omega) hi), ?_, show padicCyclotomicCharacter₂ p (toAbsoluteGalois p z) = _ by rw [hz, map_mul, ε, one_mul]⟩
    obtain ⟨r, rfl⟩ := all i (v.I_le_D hi)
    simp only [mem_of, hz, hk, map_mul, d₁, d₂, d₃, un, e, o, n, one_mul, mul_one, and_self]
  · have dv : (QPlace.mk P hP).char ∣ N := (QPlace.char_eq_of_mem pl lP).dvd.trans (ZN l m pl)
    replace hg := (QPlace.mk P hP).D_eq.ge hg
    have o : om p g = 1 := by
      obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ 1)
      rw [modCyclotomicChar_eq_one_iff₂, ← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff,
        toZModPow_padicCyclotomicCharacter hz ((fix z (by simpa using hz.pow_eq_one)).trans (pow_one z).symm), map_one, Nat.cast_one]
    simp only [hk', hk, o, sp hq _ dv g hg, sp hd _ (dv.mul_right p) g hg, ss _ (dv.mul_right p) g hg, sν _ (dv.mul_right p) g hg, and_self]

end ArtinAllFields.EF.EveryFieldAutomorphy.GroundFieldCharacters
