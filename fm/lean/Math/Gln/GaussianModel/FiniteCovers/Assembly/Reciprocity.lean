import Gln.GaussianModel.FiniteCovers.Assembly.Motives
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory FiniteCoverTheory.Statement Polynomial GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives (Qbar GalQ)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {F : Type} [Field F] [NumberField F] {α β : Ideles.Place F → Multiset ℂ} {a d d' : ℕ}

theorem monic_polynomial (v) : (polynomial α a v).Monic := monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_polynomial (v) : (polynomial α a v).natDegree = (α v).card := by
  rw [← IsAlgClosed.card_roots_eq_natDegree, roots_polynomial, Multiset.card_map]

theorem mem_conjugates (σ : ℂ →+* ℂ) {z : ℂ} (i : IsIntegral ℤ z) : σ z ∈ (minpoly ℚ z).aroots ℂ :=
  mem_aroots.2 ⟨minpoly.ne_zero i.tower_top, minpoly.aeval_algHom ℚ σ.toRatAlgHom z⟩

theorem isWeil_map {σ : ℂ →+* ℂ} (e : ∀ v, polynomial β a v = (polynomial α a v).map σ) : IsWeil α a → IsWeil β a := by
  refine fun ⟨E, _, h⟩ => ⟨E.map σ, .of_ringEquiv E _ (E.toSubring.equivMapOfInjective σ σ.injective), h.mono fun v h => ?_⟩
  rw [e, (IsAlgClosed.splits _).roots_map, Multiset.forall_mem_map_iff]
  refine ⟨fun i => ⟨_, h.1 i, (coeff_map ..).symm⟩, fun z m => (h.2 z m).imp (·.map σ.toIntAlgHom) ?_⟩
  rw [show minpoly ℚ (σ z) = _ from minpoly.algHom_eq σ.toRatAlgHom σ.injective z]; exact id

theorem isCompatible_map {σ : ℂ →+* ℂ} (e : ∀ v, polynomial β a v = (polynomial α a v).map σ) : IsCompatible α d a → IsCompatible β d a := by
  rintro ⟨E, P, _, h, k⟩
  let f : E ≃+* E.map σ := E.toSubring.equivMapOfInjective σ σ.injective
  exact ⟨E.map σ, fun v => (P v).map f, .of_ringEquiv E _ f, h.mono fun v h => by rw [e, ← h, Polynomial.map_map, Polynomial.map_map]; rfl,
    fun ℓ _ μ => by simpa only [Polynomial.map_map] using k ℓ (μ.comp f)⟩

theorem exists_matches {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* F) {ℓ : ℕ} [Fact ℓ.Prime] (w : IsWeil α a) (c : IsAdic ℓ α d a) :
    (∀ᶠ v in cofinite, (α v).card = d) ∧ ∃ (j : ℚ_[ℓ] →+* ℂ) (x : _), Matches e α a x ∧ IsChar k.fixingSubgroup x ∧
      ∀ u ∈ pieces k.fixingSubgroup x, IsMotive j k.fixingSubgroup u := by
  obtain ⟨E, P, _, poly, c⟩ := c
  choose r has using c
  obtain ⟨g, i⟩ := exists_identifies e
  have card : ∀ᶠ v in cofinite, (α v).card = d := ((has (Classical.arbitrary _)).and poly).mono fun v ⟨h, poly⟩ => by
    obtain ⟨𝔓, p, l, f⟩ := (i v (g.symm (frobAt (under e v))) _).2 (by rw [g.apply_symm_apply]; exact Ideals.isFrobAt_frobAt _)
    have := congrArg natDegree ((h 𝔓 p l _).2 (normOf_under e v ▸ f))
    rwa [natDegree_map, ← natDegree_map E.subtype (p := P v), poly, natDegree_polynomial, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, eq_comm] at this
  let copy : SteinbergRankThree.Full.Copy F := ⟨k, (e.toAddEquiv.toLinearEquiv (map_rat_smul e)).finrank_eq, under e, normOf_under e, g.symm,
    fun {v σ} h => (i v (g.symm σ) _).2 (by rwa [g.apply_symm_apply, Weights.Statement.ResidueFieldSize, ← normOf_under e]),
    fun {v σ} h => by simpa using! (i v (g.symm σ) 1).2 (by simpa using! h)⟩
  let ρ : Weights.Statement.Reps ℓ F E d := fun μ => Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp (r μ).1)
  have val μ σ : ρ μ σ = (r μ σ).1.toLin' := rfl
  suffices h : Weights.Statement.IsSystem P ρ by
    obtain ⟨j, x, char, -, motives, eigen⟩ := SteinbergRankThree.Full.exists_motives copy h E.subtype
    exact ⟨card, j, x, (eigen.and poly).mono fun v h σ f => by rw [← roots_polynomial, ← h.2]; exact h.1 σ f, char, motives⟩
  refine ⟨fun μ => ⟨fun x l => ?_, (has μ).mono fun v h σ ⟨𝔓, p, l, f⟩ => ?_⟩, fun μ => (has μ).mono fun v h σ ⟨𝔓, p, l, f⟩ => ?_, a * d + d, ?_⟩
  · exact (LinearMap.continuous_on_pi l).comp ((Units.continuous_val.comp (r μ).continuous).matrix_mulVec continuous_const)
  · rw [val, (h 𝔓 p l σ).1 f]; exact Matrix.toLin'_one
  · rw [val, Matrix.charpoly_toLin', (h 𝔓 p l σ).2 f]
  filter_upwards [w.choose_spec.2, poly, card] with v ⟨_, pure⟩ poly card n
  have eq : ((P v).coeff n : ℂ) = (polynomial α a v).coeff n := by rw [← poly, coeff_map]; rfl
  refine ⟨(isIntegral_algHom_iff E.subtype.toIntAlgHom E.subtype.injective).1 ?_, fun φ => ?_⟩
  · exact (congrArg (IsIntegral ℤ) eq).mpr (isIntegral_coeff_of_factors _ ((monic_polynomial v).symm ▸ isIntegral_one) (IsAlgClosed.splits _)
      (fun z r => (pure z ((mem_roots (monic_polynomial v).ne_zero).2 r)).1) n)
  obtain ⟨τ, ext⟩ := SlidingFunctions.Relations.exists_automorphism φ
  have two : (2 : ℝ) ≤ v.asIdeal.absNorm := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have one := one_le_two.trans two
  have le := coeff_bdd_of_roots_le (B := (v.asIdeal.absNorm : ℝ) ^ a) τ.toRingHom (monic_polynomial (α := α) (a := a) v) (IsAlgClosed.splits _)
    ((natDegree_polynomial v).trans card).le (by
      rw [(IsAlgClosed.splits _).roots_map, Multiset.forall_mem_map_iff]
      intro z m
      rw [(pure z m).2 _ (mem_conjugates _ (pure z m).1)]
      gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩) n
  rw [coeff_map, max_eq_left (one_le_pow₀ one)] at le
  rw [← ext, eq, pow_add, pow_mul]
  exact le.trans (mul_le_mul_of_nonneg_left (.trans (b := 2 ^ d) (mod_cast Nat.choose_le_two_pow ..) (pow_le_pow_left₀ two_pos.le two d)) (by positivity))

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {Λ : Labels N F} {ρ : Unitary Λ.group d}
  {ρ' : Unitary Λ.group d'}

theorem card_eigenvalues (h : HasEigenvalues Λ ρ α) : ∀ᶠ v in cofinite, (α v).card = d :=
  (Λ.eventually_exists.and h).mono fun _ ⟨⟨u, f⟩, h⟩ => by simp [← h u f, IsAlgClosed.card_roots_eq_natDegree]

theorem dimension_eq (h : HasEigenvalues Λ ρ α) (k : ∀ᶠ v in cofinite, (α v).card = d') : d = d' :=
  have ⟨_, a, b⟩ := ((card_eigenvalues h).and k).exists; a.symm.trans b

theorem mem_of_frobs {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (π : Λ.group →ₜ* G) {C : Set G} (c : IsClosed C)
    (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → π u ∈ C) (x) : π x ∈ C := by
  by_contra ne
  obtain ⟨A, a, B, b, mul⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (π x, 1) _ (mul_one _) (c.isOpen_compl.mem_nhds ne))
  have dense := dense_in_subgroup (N := N) (Q := (π · ∈ C)) Λ.isOpen (by
    filter_upwards [Λ.eventually_prime, eventually_primesAbove.2 h] with p prime h y f
    obtain ⟨v, m, dvd, u, pow, frob⟩ := prime y f
    obtain rfl : u = y := Subtype.ext (by rw [pow, Nat.dvd_one.1 ((dvd 1).1 (by simp)), pow_one])
    exact h v m u frob) (π.continuous.tendsto x a)
  obtain ⟨n, near, y, m, e⟩ := (((mapClusterPt_one_atTop_pow (π ⟨_, RayClassTheory.real_mem Λ.isOpen 1⟩)).frequently b).and_eventually dense).exists
  rw [map_mul, map_pow] at e
  exact mul (Set.mk_mem_prod m near) e

theorem trace_eq (h : HasEigenvalues Λ ρ α) (k : HasEigenvalues Λ ρ' α) (x) : (ρ x).1.trace = (ρ' x).1.trace := by
  have := mem_of_frobs (ρ.prod ρ') (C := {y | y.1.1.trace = y.2.1.trace})
    (isClosed_eq continuous_fst.subtype_val.matrix_trace continuous_snd.subtype_val.matrix_trace)
  simp only [Set.mem_ofPred_eq, ContinuousMonoidHom.prod_toFun] at this
  exact this ((h.and k).mono fun v h u f => by
    rw [Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_eq_sum_roots_charpoly, h.1 u f, h.2 u f]) x

theorem isWeil_of_int (e : HasEigenvalues Λ ρ α) (h : ∀ᶠ v in cofinite, ∃ P : ℤ[X], P.map (Int.castRingHom ℂ) = polynomial α a v) : IsWeil α a := by
  refine ⟨(Rat.castHom ℂ).fieldRange, .of_ringEquiv ℚ _ (Rat.castHom ℂ).rangeRestrictFieldEquiv, ?_⟩
  filter_upwards [e, h, Λ.eventually_exists] with v e ⟨P, h⟩ ⟨u, f⟩
  have monic : P.Monic := monic_of_injective Int.cast_injective (h.symm ▸ monic_polynomial v : (P.map (Int.castRingHom ℂ)).Monic)
  have root z : z ∈ (polynomial α a v).roots ↔ aeval z P = 0 := by rw [← h]; exact (mem_aroots (S := ℂ)).trans (and_iff_right monic.ne_zero)
  refine ⟨fun i => by rw [← h, coeff_map]; exact intCast_mem _ _, fun z m => ⟨⟨P, monic, (root z).1 m⟩, fun y k => ?_⟩⟩
  obtain ⟨τ, rfl⟩ := SlidingFunctions.Relations.exists_automorphism_root k
  have := (root (τ z)).2 ((aeval_algHom_apply τ.toRingHom.toIntAlgHom z P).trans (by rw [(root z).1 m, map_zero]))
  rw [roots_polynomial, ← e u f, Multiset.mem_map] at this
  obtain ⟨x, i, eq⟩ := this
  simp [← eq, scale, norm_unitary_root i, abs_of_nonneg]

variable [FiniteCoverConverse.Converse]

theorem onePrime : Covers.OnePrime := fun _ _ _ _ _ _ _ h abs i F _ _ Λ d a ℓ _ α w c => by
  obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
  obtain ⟨_, _, _, _, _, S, Λ', n, i', m, -⟩ := exists_moved h abs i Λ e
  obtain ⟨card, j, x, matched, char, motives⟩ := exists_matches e w c
  obtain ⟨_, ρ, s, eigen⟩ := matched.carried n char motives w
  obtain rfl := dimension_eq eigen card
  obtain ⟨g, c, onto, eq, same⟩ := exists_relabel m Λ' Λ
  exact ⟨_, hasWeight_comp onto eq ((isAlgebraic_toRep i _ s).1 (FiniteCoverConverse.Converse.out i' (weilOn_of_isWeil s eigen w))), same eigen⟩

variable [FiniteCoverConverse.NoLegs] [FiniteCoverConverse.PureIntegers] [FiniteCoverConverse.HasCompanions]

theorem reciprocity : Covers.Reciprocity := fun _ _ _ _ _ _ _ h abs i F _ _ Λ d a α =>
  ⟨fun ⟨ρ, w, e⟩ => ⟨weil h abs i F Λ d a ρ α w e, compatible h abs i F Λ d a ρ α w e⟩,
    fun ⟨w, E, P, n, e, c⟩ => onePrime h abs i F Λ d a 2 α w ⟨E, P, n, e, c 2⟩⟩

theorem integral : Covers.Integral := fun _ _ _ _ _ _ ι h abs i F _ _ Λ d a ρ α eigen still pure => by
  suffices w : HasWeight ι ρ a from ⟨w, compatible h abs i F Λ d a ρ α w eigen⟩
  obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
  obtain ⟨_, _, _, _, _, S, Λ', -, i', m, -⟩ := exists_moved h abs i Λ e
  obtain ⟨g, c, -, eq, same⟩ := exists_relabel (symm_id m) Λ Λ'
  obtain ⟨g', c', onto, eq', back⟩ := exists_relabel m Λ' Λ
  have s : Still (ρ.comp c) := fun t x e => still t _ (by rw [eq, e, ← Flow.real_comm, mul_inv_cancel_right] : (c x).1 = _)
  have := hasWeight_comp onto eq' ((isAlgebraic_toRep i _ s).1 (FiniteCoverConverse.Converse.out i' (weilOn_of_isWeil s (same eigen) (pure.elim id (isWeil_of_int eigen)))))
  simpa only [HasWeight, trace_eq eigen (back (same eigen))] using this

theorem conjugates : Covers.Conjugates := fun _ _ _ _ _ _ _ h abs i F _ _ Λ d a ρ α σ w e => by
  let β v := (α v).map fun z => σ (scale a v * z) / scale a v
  have eq v : polynomial β a v = (polynomial α a v).map σ := by
    simp only [polynomial, β, ← scale.eq_1, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, mul_div_cancel₀ _ scale_ne_zero,
      Polynomial.map_sub, map_X, map_C]
  obtain ⟨ρ', w, e⟩ := (reciprocity h abs i F Λ d a β).2 (((reciprocity h abs i F Λ d a α).1 ⟨ρ, w, e⟩).imp (isWeil_map eq) (isCompatible_map eq))
  exact ⟨ρ', β, w, e, .of_forall eq⟩

theorem motivic : Covers.Motivic := fun _ _ _ _ _ _ _ h abs i F _ _ Λ d a ρ α ℓ _ j eigen irr => by
  constructor
  · intro w
    obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
    obtain ⟨_, _, _, _, _, S, Λ', n, i', -, c, onto, weight, same⟩ := exists_moved h abs i Λ e
    have s : Still (ρ.comp c) := noFlow h abs i _ _ _ _ Λ'.isOpen (weight w)
    obtain ⟨V, U, pure, tr⟩ := FiniteCoverConverse.HasCompanions.motive j
      (FiniteCoverConverse.PureIntegers.out i' ((isAlgebraic_toRep i Λ'.isOpen s).2 (weight w))) n.mem_iff ⟨irr.1, fun W k => irr.2 W (onto.forall.2 k)⟩
    refine ⟨k, ‹_›, e, V, U, pure, ((matches_iff (e := e) (α := α) (a := a) U).1 (eventually_primesAbove.1 ?_)).mono fun v h 𝔭 σ eq => ?_⟩
    · filter_upwards [tr, eventually_eigen U n, eventually_primesAbove.2 (same eigen)] with p tr h eigen v m σ frob
      obtain ⟨z, u, cls, pow, f, all⟩ := h v m
      rw [all σ frob, ← roots_polynomial, ← charpoly_frob s a f (eigen v m u f)]
      refine Motives.Arithmetic.eq_of_power_sums fun r => .trans ?_ (tr_pow (toRep Λ'.isOpen s a) u.2 r)
      rw [← Motives.Induction.trace_pow, ← map_pow, pow, ← pow_mul]
      exact (tr z cls _ _ (by rw [pow_mul, ← pow, map_pow]; rfl)).symm
    · obtain rfl : 𝔭 = under e v := IsDedekindDomain.HeightOneSpectrum.ext eq
      exact h σ
  · rintro ⟨k, _, e, V, U, weight, roots⟩
    obtain ⟨_, _, _, _, _, S, Λ', n, i', m, -⟩ := exists_moved h abs i Λ e
    obtain ⟨b, pure, β, matched, d', ρ', s, has⟩ := exists_carried U n
    obtain rfl : b = a := Int.natCast_inj.1 <| weight_unique (e := e) pure <| (eventually_goodAt e V).mono fun v good σ f => by
      rw [eigen_char, ← normOf_under e]; exact weight _ σ good f
    obtain ⟨g, c, onto, eq, same⟩ := exists_relabel m Λ' Λ
    have w := hasWeight_comp onto eq ((isAlgebraic_toRep i _ s).1 (FiniteCoverConverse.Converse.out i' (weilOn_of_isWeil s has (matched.isWeil pure))))
    replace has : HasEigenvalues Λ (ρ'.comp c) α :=
      ((same has).and (matched.unique ((matches_iff U).2 (roots.mono fun _ h σ => h _ σ rfl)))).mono fun _ h => h.2 ▸ h.1
    obtain rfl := dimension_eq eigen (card_eigenvalues has)
    simpa only [HasWeight, trace_eq eigen has] using w

end FiniteCoverTheory.Join
