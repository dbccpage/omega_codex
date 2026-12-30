import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RankOneTorus.Main
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.IdeleTopClass
noncomputable section
open scoped Classical TensorProduct DualNumber Pointwise
namespace ArtinAllFields.EF.Rat.CompressionRigidity.EisensteinClass
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta Filter Topology
variable {p n N q : ℕ} [Fact p.Prime] {K R W M P : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] (X : Side p K) {S : Set (Pl K)}
open ZetaThetaLift ZetaThetaLift.RankOneTorus
open ArtinSoluble.Z.K (prism)
open scoped RankOneChains.LatticeCoefficients

section
variable {I ι : Type} (t : ι → I → R) (u : ι → I → I)

def word : List ι → List I → R
  | [], s => if s.length = 1 then 1 else 0
  | a :: l, x :: y :: s => (t a x - t a y) * word l (y :: s)
  | _, _ => 0

def cube (Φ : List I → M) : List ι → List I → M
  | [] => Φ
  | a :: l => prism id (u a) (cube Φ l)

theorem prism_hom (f : M →+ P) {g : I → I} {A : I → Prop} {c c'} {s : List I} (h : ∀ x ∈ s, A x ∧ A (g x))
    (e : ∀ x ∈ s, ∀ r, (∀ y ∈ x :: r, A y) → c' (x :: r) = f (c (x :: r))) : prism id g c' s = f (prism id g c s) := by
  induction s generalizing c c' with
  | nil => simp [prism]
  | cons x s ih =>
    rw [prism, prism, map_sub]
    exact congrArg₂ _ (e x (by simp) _ (by grind)) (ih (by grind) fun y _ r k => e x (by simp) _ (by grind))

theorem map_prism (f : M →+ P) {g : I → I} (c s) : f (prism id g c s) = prism id g (fun s => f (c s)) s := (prism_hom f (A := fun _ => True) (by simp) fun _ _ _ _ => rfl).symm

theorem map_cube (f : M →+ P) (Φ l s) : f (cube u Φ l s) = cube u (fun s => f (Φ s)) l s := by induction l generalizing s <;> simp only [cube, map_prism, *]

theorem cube_cycle [DifferentialGrading M] {Φ : List I → M} (cm : ∀ a b x, u a (u b x) = u b (u a x)) (inv : ∀ a s, Φ (List.map (u a) s) = Φ s) (deg : ∀ s, Φ s ∈ DifferentialGrading.X (s.length - 1))
    (cl : ∀ s, d (Φ s) = cob Φ s) (l) : (∀ a s, cube u Φ l (List.map (u a) s) = cube u Φ l s) ∧ (∀ s, cube u Φ l s ∈ DifferentialGrading.X (s.length - 1 + l.length)) ∧
      ∃ f : M →+ M, ∀ s, d (cube u Φ l s) = f (cob (cube u Φ l) s) := by
  induction l with
  | nil => exact ⟨inv, by simpa, .id _, cl⟩
  | cons b l ih =>
    obtain ⟨inv, deg, f, cl⟩ := ih
    refine ⟨fun a s => ?_, fun s => ArtinSoluble.Z.K.prism_mem fun t _ e => by convert deg t using 2; simp [e], -f, fun s => ?_⟩
    · have (c : _ → M) : prism id (u b) c (s.map (u a)) = prism id (u b) (fun s => c (s.map (u a))) s := by
        induction s generalizing c with
        | nil => rfl
        | cons x s ih => simp [prism, ih, Function.comp_def, cm a b]
      simp only [cube, this, inv]
    · simp [cube, ArtinSoluble.Z.K.cob_prism, inv, map_prism, cl]

theorem cube_word [DecidableEq ι] {m : R} (h : ∀ a b x, t a (u b x) = t a x + if a = b then m else 0) (x₀ : I) {l} (nd : l.Nodup) (k s) (hs : ∀ x ∈ s, ∀ a ∈ l, t a x = t a x₀) :
    cube u (word t (l.reverseAux k)) l s = (-m) ^ l.length * word t k s := by
  have inv b k s : word t k (List.map (u b) s) = word t k s := by
    induction k generalizing s with
    | nil => simp [word]
    | cons a k ih => obtain _ | ⟨x, _ | ⟨y, s⟩⟩ := s; rfl; rfl; simp [word, h, ← ih (y :: s)]
  induction l generalizing k s with
  | nil => simp [cube]
  | cons b l ih =>
    rw [List.nodup_cons] at nd
    rw [cube, List.reverseAux, prism_hom (.mulLeft ((-m) ^ l.length)) (A := fun x => ∀ a ∈ l, t a x = t a x₀) (c := word t (b :: k))
      (fun x m => ⟨fun a k => hs x m a (.tail _ k), fun a k => by simp [h, ne_of_mem_of_not_mem k nd.1, hs x m a (.tail _ k)]⟩) fun x _ r => ih nd.2 _ _,
      List.length_cons, pow_succ, mul_assoc]
    refine congrArg (fun x : R => (-m) ^ l.length * x) ?_
    obtain _ | ⟨x, s⟩ := s; · cases k <;> simp [prism, word]
    rw [prism, prism_hom (0 : R →+ R) (A := fun _ => True) (c := 0) (by simp) fun y m r _ => by simp [word, hs x (.head _) b (.head _), hs y (.tail _ m) b (.head _)]]
    simp [word, h, ← inv b k (x :: s)]
end

variable {O : Subgroup (GA K 1)} (t : Kron.IsTest .univ (O : Set (GA K 1)))
include t

theorem finite_ray : Finite (GA K 1 ⧸ X.emb.range ⊔ O) := by
  obtain ⟨T, h⟩ := X.finite_classes t.isOpen
  refine .of_surjective (fun a : T => QuotientGroup.mk a.1) (QuotientGroup.mk_surjective.forall.2 fun a => ?_)
  obtain ⟨γ, u, m, k⟩ := h a
  exact ⟨⟨_, k⟩, by dsimp only; rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_sup_right m), mul_comm, QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_sup_left (X.emb.mem_range.2 ⟨γ, rfl⟩))]⟩

set_option maxHeartbeats 800000 in
variable (R S) in
theorem exists_top (gd : ∀ a : GA K 1, a • (O : Set (GA K 1)) ∈ X.good) : ∃ F, (one X S O).IsLift (· * ·) (deg K - 1) F ∧ ∀ L : (RankOneFibre R X S O).Ch →ₗ[R] R, (∀ x, L (d x) = 0) →
    (∀ g x, L (shift R X S O g x) = L x) → ∀ z ∈ DifferentialGrading.X (deg K - 1), d z = 0 → L (forgetBaseVertices R X S O (F [1])) ∣ (X.emb.range ⊔ O).index * L z := by
  have := X.totallyComplex
  obtain ⟨f, hf : (one X S O).𝔉.IsFund _ (one X S O).lat X.good f⟩ := exists_fund_tits (X.latAct (N := 1))
  have v : (one X S O).Valid := by apply valid_one
  have fin := X.finite_classes t.isOpen
  obtain ⟨F, l, c⟩ := v.exists_lift (RankOneTorus.valid_base (R := R)) hf (U := O) le_rfl t gd fin 1
  have s := (one X S O).soft (R := R) (V := O) le_rfl t.isOpen gd
  rw [show (deg K - 1 : ℤ) = (dimX K 1 - 1 : ℕ) by simp [dimX, Nat.cast_sub Fintype.card_pos]]
  refine ⟨F, l, fun L bd sh z m cy => ?_⟩
  let cl (u : GA K 1 → R) : (RankOneFibre R X S O).Ch := (one X S O).𝔉.cls f (· • (O : Set (GA K 1))) (Sys.of _) u
  have eq {x y : (RankOneFibre R X S O).Ch} : (∃ z, x = y + d z) → L x = L y := fun ⟨z, e⟩ => by rw [e, map_add, bd, add_zero]
  have key {u} (hu : IsSection (one X S O).lat (permutationRep R (one X S O).mv) (sc R O) (· • (O : Set (GA K 1))) u) {ι : Type} [Fintype ι] (g : ι → GA K 1) (r : R) :
      L (cl fun y => ∑ i, r * u (y * g i)) = Nat.card ι * (r * L (cl u)) := by
    obtain ⟨T, hT⟩ : ∃ T : Module.End R (GA K 1 → R), ∀ h, T h = ∑ i, r • fun y => h (y * g i) := ⟨∑ i, r • .funLeft R R (· * g i), fun _ => LinearMap.sum_apply ..⟩
    have mem h (m : h ∈ sc R O) : T h ∈ sc R O := hT h ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (sc_shift _ m)
    have eqv γ h : T (permutationRep R (one X S O).mv γ h) = permutationRep R (one X S O).mv γ (T h) := by ext; simp [hT, mul_assoc]
    have M : (RankOneFibre R X S O).IsMap (RankOneFibre R X S O) id id T := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ h _ => eqv γ h, fun _ _ _ m => to_sub (mem _ (of_sub m)),
      fun _ _ _ _ m => by rw [eq_zero_of_mem_fibre_null m, map_zero]; exact zero_mem _⟩
    have k := (hf.toIsFam.cls_map s s hu (T := T) ⟨by simp, by simp⟩ mem fun γ h _ => eqv γ h).2
    have e y : ∑ᶠ a, T ({y : GA K 1 | y • (O : Set (GA K 1)) = a}.indicator u) y = ∑ i, r * u (y * g i) := by
      simp only [hT, Finset.sum_apply, Pi.smul_apply]
      rw [finsum_sum_comm _ _ fun i _ => (Set.finite_singleton ((y * g i) • (O : Set (GA K 1)))).subset (Function.support_subset_iff'.2 fun a n => by simp [Ne.symm n])]
      exact Finset.sum_congr rfl fun i _ => by rw [finsum_eq_single _ ((y * g i) • (O : Set (GA K 1))) fun a ne => by simp [ne.symm]]; simp
    have e' : (RankOneFibre R X S O).map (RankOneFibre R X S O) id T (cl u) = _ := hf.toIsFam.desc_cls s hu (M.isCo (Sys.isCo_of _))
    simp only [e, List.map_id] at k e'
    refine (eq k).trans ((congrArg L e'.symm).trans ?_)
    rw [show Sys.map _ _ id T = ∑ i, r • shift R X S O (g i) from fibre_chains_hom_ext fun t h m => ?_]
    · simp [sh]
    let o : sc R O →ₗ[R] (RankOneFibre R X S O).Ch := ⟨⟨(Sys.of _ t ·.1), fun a b => (of_lin t).add _ a.2 _ b.2⟩, fun r a => (of_lin t).smul r _ a.2⟩
    simp only [M.map_of (to_sub m), List.map_id, LinearMap.sum_apply, LinearMap.smul_apply, shift_of m]
    exact (congrArg o (show ⟨_, mem h m⟩ = ∑ i, r • (⟨_, sc_shift (g i) m⟩ : sc R O) from Subtype.ext (by simp [hT]))).trans (by simp only [map_sum, map_smul]; rfl)
  obtain ⟨u, ⟨hu, e⟩, -⟩ := hf.top s m cy
  have := finite_ray X t
  have _ := Fintype.ofFinite (GA K 1 ⧸ X.emb.range ⊔ O)
  have out (y : GA K 1) : u (y : GA K 1 ⧸ X.emb.range ⊔ O).out = u y := by
    obtain ⟨⟨x, m⟩, e⟩ := QuotientGroup.mk_out_eq_mul (X.emb.range ⊔ O) y
    obtain ⟨_, ⟨γ, rfl⟩, o, k, rfl⟩ := Subgroup.mem_sup.1 m
    have a : u (X.emb γ * (y * o)) = u (y * o) := by simpa using congrFun (hu.inv γ⁻¹) (y * o)
    rw [e, mul_left_comm, a]
    simpa [Set.indicator, mul_smul, smul_coe_set k] using (hu.cut (y • (O : Set (GA K 1)))).2.2 o k y
  have sum y : ∑ i : GA K 1 ⧸ X.emb.range ⊔ O, u (y * i.out) = ∑ i : GA K 1 ⧸ X.emb.range ⊔ O, u i.out := Fintype.sum_equiv (.mulLeft ↑y) _ _ fun i => by rw [← out (y * _)]; simp
  generalize ∑ i : GA K 1 ⧸ X.emb.range ⊔ O, u i.out = r at sum
  have a := key hu (fun i : GA K 1 ⧸ X.emb.range ⊔ O => i.out) 1
  have b := key (CorrespondenceFibre₃.isSection (C := one X S O) (V := O) le_rfl t fin (1 : R)) (fun _ : Unit => 1) r
  simp only [one_mul, mul_one, sum, Fintype.sum_unique, Nat.card_unique, Nat.cast_one] at a b
  rw [eq (y := cl u) e, eq (x := forgetBaseVertices R X S O (F [1])) (y := cl fun _ => 1) (c 1), Subgroup.index, ← a, b]
  exact dvd_mul_left ..

omit t in
theorem exists_cube [Algebra ℤ_[p] R] (sm : IsLastVectorLevel X S (1 : (Af K)ˣ →* Rˣ) O) (ok : RankOneChains.Ok p S (1 : (Af K)ˣ →* Rˣ)) {u : Fin n → GeneralLinearOver K 1} (mem : ∀ a, X.emb (u a) ∈ O) {t} {m : R}
    (h : ∀ a b (x : SubspaceFlagVertex K 1), t a (u b • x) = t a x + if a = b then m else 0) (L : _ →ₗ[R] R) (hL : ∀ ℓ s, L (RankOneChains.gen X S (1 : (Af K)ˣ →* Rˣ) ℓ s) = word t (List.finRange n).reverse s) :
    ∃ z : (RankOneFibre R X S O).Ch, z ∈ DifferentialGrading.X n ∧ d z = 0 ∧ L (Sys.map _ _ id (av X S 1 O) z) = (-m) ^ n := by
  have c := coset_mem sm 1
  obtain ⟨-, deg, f, cl⟩ := cube_cycle (fun a (x : SubspaceFlagVertex K 1) => u a • x) (Φ := ((RankOneFibre R X S O).of · (onCoset O 1 1))) (fun a b x => by rw [smul_smul, smul_smul, mul_comm])
    (fun a s => .trans (congrArg _ (funext fun y => by simp [onCoset, O.mul_mem_cancel_left (inv_mem (mem a))])) (of_move c (u a)))
    (fun s => AddSubgroup.subset_closure ⟨s, _, to_sub c, by simp, rfl⟩) (fun s => rankOneFibre_valid.d_of (to_sub c)) (List.finRange n)
  refine ⟨_, by simpa using deg [default], (cl [default]).trans ?_, ?_⟩
  · cases List.finRange n <;> simp [ArtinSoluble.Z.K.cob, cube, prism, (Sys.isCo_of (RankOneFibre R X S O)).nil]
  have e : av X S (1 : (Af K)ˣ →* Rˣ) O (onCoset O 1 1) = RankOneChains.delta X S 1 1 := funext fun y => by
    simp only [av, avg, coset_out sm ok]
    rw [finsum_eq_single _ (QuotientGroup.mk (1⁻¹ * y)⁻¹) fun x ne => by rw [if_neg (ne ·.1), smul_zero]]; simp [ZetaThetaLift.chr, RankOneChains.delta]
  refine (map_cube _ (L ∘ₗ (RankOneFibre R X S O).map _ id (av X S 1 O)).toAddMonoidHom ..).trans ?_
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, (isMap_average sm ok).map_of (to_sub c), List.map_id, e, show ∀ s, L (Sys.of _ s _) = _ from hL 1]
  exact (cube_word t _ h default (List.nodup_finRange n) [] _ (by simp)).trans (by simp [word])

omit t

theorem baer [NeZero q] : Module.Baer (ZMod q) (ZMod q) := fun I => by
  obtain ⟨x, rfl : I = .span {x}⟩ := (IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective).1 I
  obtain ⟨a, ⟨b, e⟩, u, un, rfl⟩ := ZMod.eq_unit_mul_divisor x
  rw [Ideal.span_singleton_mul_left_unit un]
  intro g
  have sm r m : g ⟨r * a, m⟩ = r * g ⟨a, Ideal.mem_span_singleton_self _⟩ := g.map_smul r ⟨a, _⟩
  obtain ⟨y, hy⟩ := ZMod.natCast_zmod_surjective (g ⟨a, Ideal.mem_span_singleton_self _⟩)
  obtain ⟨z, rfl⟩ : a ∣ y := by
    rw [← Nat.mul_dvd_mul_iff_left (right_ne_zero_of_mul (e ▸ NeZero.ne q)).bot_lt, mul_comm, ← e, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, hy, ← sm _ (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩), ← g.map_zero]
    exact congrArg g (Subtype.ext (show (b * a : ZMod q) = 0 by rw [mul_comm, ← Nat.cast_mul, ← e, ZMod.natCast_self]))
  refine ⟨.mulRight _ (z : ZMod q), fun x m => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 m
  simp [sm, ← hy, mul_assoc]

theorem exists_dual {G : Type} [CommGroup G] [NeZero q] (u : Fin n → G) (h : ∀ e : Fin n → ℤ, (∃ y, y ^ q = ∏ i, u i ^ e i) → ∀ i, (q : ℤ) ∣ e i) (a) :
    ∃ τ : G →* Multiplicative (ZMod q), ∀ b, (τ (u b)).toAdd = if a = b then 1 else 0 := by
  obtain ⟨A, _, _, f, ker⟩ : ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (ZMod q) A) (f : G →* Multiplicative A), ∀ x, (f x).toAdd = 0 → ∃ y, y ^ q = x :=
    ⟨Additive (G ⧸ (powMonoidHom q : G →* G).range), inferInstance, AddCommGroup.zmodModule (by rintro ⟨x⟩; exact (QuotientGroup.eq_one_iff (x ^ q)).2 ⟨x, rfl⟩), QuotientGroup.mk' _,
      fun x => (QuotientGroup.eq_one_iff x).1⟩
  have li : LinearIndependent (ZMod q) fun i => (f (u i)).toAdd := Fintype.linearIndependent_iff.2 <| ZMod.intCast_surjective.comp_left.forall.2 fun e z i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (h e (ker _ (by simpa [Int.cast_smul_eq_zsmul] using z)) i)
  obtain ⟨g, e⟩ := baer.extension_property _ li (Finsupp.lapply a)
  exact ⟨g.toAddMonoidHom.toMultiplicative.comp f, fun b => by simpa [Finsupp.single_apply, eq_comm] using LinearMap.congr_fun e (.single b 1)⟩

open NumberField in
variable (K) in
theorem exists_units : ∃ u : Fin (Units.rank K) → Kˣ, (∀ e : _ → ℤ, IsSUnit ∅ (princ (∏ i, u i ^ e i))) ∧ ∀ (q : ℕ) [NeZero q] (e : _ → ℤ), (∃ y, y ^ q = ∏ i, u i ^ e i) → ∀ i, (q : ℤ) ∣ e i := by
  let f : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  refine ⟨fun i => f (Units.fundSystem K i), ?_⟩
  simp only [← map_zpow, ← map_prod]
  refine ⟨fun e v _ => ?_, fun q _ e ⟨y, h⟩ i => ?_⟩
  · generalize ∏ i, Units.fundSystem K i ^ e i = x
    exact (v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 K) K x)).trans ((v.valuation_eq_one_iff_notMem (K := K)).2 (Ideal.notMem_of_isUnit _ x.isUnit))
  obtain ⟨z, k⟩ : ∃ z, z ^ q = RankOneMeasure.powers K (.ofAdd e) := by
    have h : y.1 ^ q = algebraMap (𝓞 K) K (RankOneMeasure.powers K (.ofAdd e)) := congrArg Units.val h
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := 𝓞 K) (NeZero.pos q) (h ▸ isIntegral_algebraMap)
    rw [← hz, ← map_pow, RingOfIntegers.coe_injective.eq_iff] at h
    exact ⟨((isUnit_pow_iff (NeZero.ne q)).1 (h ▸ Units.isUnit _) : IsUnit z).unit, Units.ext h⟩
  obtain ⟨x, rfl⟩ := (RankOneMeasure.powers_bij K).2 z
  have := @(RankOneMeasure.powers_bij K).1 (x ^ q) (1, .ofAdd e) (by simpa [mul_pow] using k)
  exact ⟨x.2.toAdd i, by simpa using congrArg (·.2.toAdd i) this.symm⟩

end ArtinAllFields.EF.Rat.CompressionRigidity.EisensteinClass
