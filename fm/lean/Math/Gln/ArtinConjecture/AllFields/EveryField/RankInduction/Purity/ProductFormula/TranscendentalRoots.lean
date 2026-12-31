import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GenericSummands
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
open IsLocalRing Filter Polynomial Gal Ideal.Quotient
variable {k R : Type} [Field k] [CharZero k] [CommRing R]

theorem exists_section {B : Type} [CommRing B] [IsDomain R] (σ : R →+* B) (π : B →+* k) (su : Function.Surjective π) (nil : IsNilpotent (RingHom.ker π))
    (un : ∀ r : nonZeroDivisors R, IsUnit (σ r)) : ∃ τ : k →+* B, (∀ x, π (τ x) = x) ∧ ∀ r, τ (π (σ r)) = σ r := by
  obtain ⟨F, _, j, e⟩ : ∃ (F : Type) (_ : Field F) (j : F →+* B), ∀ r, ∃ x, j x = σ r := ⟨FractionRing R, inferInstance, IsLocalization.lift un, fun r => ⟨_, IsLocalization.lift_eq un r⟩⟩
  let := j.toAlgebra
  let := (π.comp j).toAlgebra
  have := (π.comp j).charZero
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F k
  have := hs.isAlgebraic_field
  have := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  let π' : B →ₐ[F] k := ⟨π, fun _ => rfl⟩
  refine ⟨Algebra.FormallySmooth.liftOfSurjective (.id F k) π' su nil, Algebra.FormallySmooth.liftOfSurjective_apply (.id F k) π' su nil, fun r => ?_⟩
  obtain ⟨x, e⟩ := e r
  rw [← e]; exact AlgHom.commutes _ x

theorem exists_deriv (s : R →+* k) (d : R →+ k) (mul : ∀ a b, d (a * b) = s a * d b + s b * d a) (z : ∀ r, s r = 0 → d r = 0) :
    ∃ δ : Derivation ℤ k k, ∀ r, δ (s r) = d r := by
  have := RingHom.ker_isPrime s
  let σ : R →+* TrivSqZeroExt k k := .mk' ⟨⟨fun r => .inl (s r) + .inr (d r), by simp [show d 1 = 0 by simpa using mul 1 1]⟩, fun a b => by ext <;> simp [mul, mul_comm]⟩ fun a b => by ext <;> simp
  have e (r) : (σ r).fst = s r ∧ (σ r).snd = d r := ⟨add_zero _, zero_add _⟩
  obtain ⟨τ, a, b⟩ := exists_section (lift (RingHom.ker s) σ fun r m => TrivSqZeroExt.ext ((e r).1.trans m) ((e r).2.trans (z r m))) (TrivSqZeroExt.fstHom k k k).toRingHom
    (fun x => ⟨.inl x, rfl⟩) ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩ fun ⟨r, h⟩ => by
      obtain ⟨r, rfl⟩ := mk_surjective r
      simpa [TrivSqZeroExt.isUnit_iff_isUnit_fst, e, eq_zero_iff_mem] using nonZeroDivisors.ne_zero h
  replace a (x) : (τ x).fst = x := a x
  exact ⟨.mk' (AddMonoidHom.mk' (fun x => (τ x).snd) (by simp)).toIntLinearMap (by simp [a, mul_comm]), fun r => by simpa [e] using congrArg TrivSqZeroExt.snd (b (mk _ r))⟩

open Differential in
theorem root_moves (δ : Derivation ℤ k k) {j : R →+* k} (z : ∀ r, δ (j r) = 0) {x} (int : j.IsIntegralElem x) {Q : k[X]} (ne : Q ≠ 0) {c : k} {N : ℕ} (hc : c * (1 + x) ≠ 0)
    (h : ∀ i, δ (Q.coeff i) = c * (N • Q - (1 + X) * derivative Q).coeff i) : Q.eval x ≠ 0 := fun rt => by
  let : Differential k := ⟨δ⟩
  have cx : x′ = 0 := by
    by_contra no
    obtain ⟨P, mo, e⟩ := int
    have all (m : ℕ) : (derivative^[m] (P.map j)).eval x = 0 := by
      induction m with
      | zero => exact (eval_map ..).trans e
      | succ m ih =>
        have z : mapCoeffs (derivative^[m] (P.map j)) = 0 := Polynomial.ext fun i => by rw [coeff_mapCoeffs, iterate_derivative_map, coeff_map]; exact z _
        rw [Function.iterate_succ_apply']
        generalize derivative^[m] (P.map j) = H at *
        simpa [ih, z, no] using deriv_aeval_eq x H
    exact lt_irrefl _ (lt_rootMultiplicity_of_isRoot_iterate_derivative (mo.map j).ne_zero fun m _ => all m)
  have e : mapCoeffs Q = C c * (N • Q - (1 + X) * derivative Q) := Polynomial.ext fun i => (h i).trans (coeff_C_mul _).symm
  obtain ⟨m, H, rfl, nd⟩ : ∃ (m : ℕ) (H : _), Q = (X - C x) ^ m * H ∧ ¬ X - C x ∣ H := ⟨_, exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q ne x⟩
  rw [dvd_iff_isRoot, IsRoot] at nd
  cases m with
  | zero => simp [nd] at rt
  | succ m =>
    have z : mapCoeffs (X - C x) = 0 := by simp [cx]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, z, smul_eq_mul, nsmul_eq_mul, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
    have : C c * (1 + X) * C ((m + 1 : ℕ) : k) * H = (X - C x) * (C c * ((N : k[X]) * H - (1 + X) * derivative H) - mapCoeffs H) :=
      mul_left_cancel₀ (pow_ne_zero m (X_sub_C_ne_zero x)) (by linear_combination e)
    exact mul_ne_zero (mul_ne_zero hc m.cast_add_one_ne_zero) nd (by simpa using congrArg (eval x) this)

variable {p n : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔶 : Ideal (𝒰 O D.K n)} (C : Cut n)

theorem other_eq (s : 𝒰 O D.K n →+* R) (w : s (uS O D.K n).w = 0) (r) : s (C.other O _ r) = s (subMap O _ n C.c' C.k' r) := by
  simpa [w, sub_eq_zero] using _root_.map_dvd s (C.other_sub r)
theorem flip_c : C.flip.c = C.c' ∧ C.flip.c' = C.c ∧ C.flip.edge = C.edge := by rcases C with ⟨_, _, _ | _, _⟩ <;> exact ⟨rfl, rfl, rfl⟩
theorem w_mem (𝔠 : Cond D.K) (S) : (uS O D.K n).w ∈ 𝔠.all O n S := Ideal.mem_sup_right (Ideal.subset_span .w)
theorem tIdeal_le {𝔠 : Cond D.K} {j} (m : j ∈ 𝔠.zero) (S) : tIdeal O D n {j} ≤ 𝔠.all O n S := Ideal.span_le.2 <| by
  rintro _ ⟨i, rfl, rfl⟩; exact Ideal.mem_sup_right (Ideal.subset_span (.zero i m))

variable (O n A) in
theorem far_twist (v : TamePrime D.K) : ∃ ψ : D.K.G → ℤ_[p], ψ (frob v.1) ≠ 0 ∧ ∀ᶠ S in far A, ∃ d ∈ Tan (.id O (𝒰 O D.K n)) ∅,
    (uS O _ n).map d = (uS O _ n).tw (algebraMap O _ ∘ padicIntHom p O ∘ ψ) ∧ (∀ r ∈ sols O n S, d r ∈ sols O n S) ∧ ∀ r, d (toLoc O _ n r) = 0 := by
  obtain ⟨l, g, eg, ne, un⟩ := StableLevel.exists_local (D := D) (.tame v 0 0) trivial
  let L := Function.update (β := fun u : D.K.Prime => Dec u →ₜ* Multiplicative ℤ_[p]) 1 v.1 l
  have Lv : L v.1 = l := Function.update_self ..
  have Lu {u} (h : u ≠ v.1) : L u = 1 := Function.update_of_ne h ..
  obtain ⟨ψ, e, h⟩ := far_hom (A := A) (insert v.1 (wildLev D.K).primes) (fun u => L u.1) fun ⟨u, _⟩ => by
    obtain rfl | h := eq_or_ne u v.1
    · dsimp only; rw [Lv]; exact un.imp_right .inr
    · exact .inr (.inr fun g _ => congr($(Lu h) g))
  have z (u : WildPrime D.K) (g : Dec u.1) : ψ g = 0 := (e ⟨u.1, Finset.mem_insert_of_mem ((wildLev _).mem_primes.2 ((wildLev _).isLevel.2 u.2))⟩ g).trans
    congr(($(Lu (u := u.1) fun h => v.2 (h ▸ u.2)) g).toAdd)
  refine ⟨ψ, ?_, h.mono fun S m => ?_⟩
  · rw [show frob v.1 = g.1 by simp [eg, Mark.el]]
    exact ((e ⟨v.1, Finset.mem_insert_self ..⟩ g).trans congr(($Lv g).toAdd)).trans_ne ne
  obtain ⟨d, t, tw, so, -⟩ := exists_twist (n := n) (S := S) (ψ := padicIntHom p O ∘ ψ) ⟨by simp [m.1], fun g h => by simp [m.2 g h]⟩
  have d1 : d 1 = 0 := by simpa using SerAux.tan_const t 1
  refine ⟨d, t, tw, so, Ser.tan_mem (I := ⊥) _ (SerAux.tan_comp t (toLoc O _ n)) fun a => ?_⟩
  refine (congrArg d (Ser.ev_X (a := (uS O D.K n).toLoc.co) (fun a => Summands₂.universalSolution_coord_mem (.loc a)) a)).trans ?_
  rcases a with (_ | ⟨u, g, i⟩) | j | ⟨u, g, ⟨i, j⟩ | j⟩
  · exact congr(($tw).w)
  · simpa [Loc.co, Par.co, d1, Sol.tw, Par.tw, z] using congr(($tw).δ u g i)
  · exact congr(($tw).t j)
  · have : d (((uS O D.K n).c u g).y i j) = _ := congr((($tw).c u g).y i j)
    simpa [Loc.co, ElementCoordinate.val, d1, Sol.tw, scalarTwistElement, z, Matrix.one_apply, apply_ite d] using this
  · exact Eq.trans congr((($tw).c u g).e j) (by simp [Sol.tw, scalarTwistElement, z])

theorem tan_locus {S} {𝔠 : Cond D.K} (U : IsUnobstructed₃ 𝔶 S) (a : 𝔠.At 𝔶) {d} (t : d ∈ Tan (mkₐ O (𝔠.locus 𝔶 S)) (sols O n S ∪ Set.range (toLoc O D.K n))) :
    ∀ r ∈ 𝔠.locus 𝔶 S, d r = 0 := fun r m => by
  have N := U.nice a
  have := N.prime
  let I : Ideal (𝒰 O D.K n) := ⟨⟨⟨{r | r ∈ 𝔠.locus 𝔶 S ∧ d r = 0}, fun a b => ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩⟩, by simp⟩,
    fun c r h => ⟨Ideal.mul_mem_left _ _ h.1, by simp [t.1, h.2, eq_zero_iff_mem.2 h.1]⟩⟩
  have e := 𝔠.map_ideal (uL O D.K n) (toLoc O D.K n)
  rw [map_toLoc] at e
  have le : 𝔠.all O n S ≤ I := sup_le (fun r m => ⟨N.ge (Ideal.mem_sup_left m), t.2 r (.inl m)⟩) <| e.ge.trans <| Ideal.map_le_iff_le_comap.2 fun r m =>
    ⟨N.ge (Ideal.mem_sup_right (e.le (Ideal.mem_map_of_mem _ m))), t.2 _ (.inr ⟨r, rfl⟩)⟩
  obtain ⟨u, no, h⟩ := (LocalRingUniversalProperty.sat_iff N.prime).1 ((U.sat_eq a { N with ge := le_rfl }).ge m)
  simpa [t.1, eq_zero_iff_mem.2 m, eq_zero_iff_mem, no] using (le h).2

theorem far_deriv (y : IsBase A 𝔶) (v : TamePrime D.K) : ∀ᶠ S in far A, ∀ 𝔠 : Cond D.K, 𝔠.At 𝔶 → C.edge ∈ 𝔠.zero → ∀ (k : Type) [Field k] [CharZero k] (s : 𝒰 O D.K n →+* k),
    RingHom.ker s = 𝔠.locus 𝔶 S → ∃ δ : Derivation ℤ k k, ∃ c ≠ 0, (∀ r, δ (s (C.constituentSubMap O _ r)) = 0) ∧
      let P := (uS O D.K C.k').dat.map fun r => s (C.other O _ r)
      ∀ i, δ (P.a v i) = (P.tw fun _ => c).a v i := by
  obtain ⟨ψ₀, ne, h⟩ := far_twist C.k' O A v
  filter_upwards [h, y.eventually_isUnobstructed, y.link C {v.1}] with S ⟨d₀, t₀, tw, so, lo⟩ U link 𝔠 a z k _ _ s ke
  have N := U.nice a
  have tl {d} := tan_locus (d := d) U a
  generalize 𝔠.locus 𝔶 S = 𝔦 at *
  obtain ⟨φ, hφ⟩ : ∃ φ : _ →+* k, ∀ r, φ (mkₐ O 𝔦 r) = s r := ⟨lift 𝔦 s fun _ m => ke.ge m, fun _ => rfl⟩
  let F := (mkₐ O 𝔦).comp (C.other O D.K)
  have t₂ : F.toLinearMap ∘ₗ d₀ ∈ Tan F (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')) := by
    refine ⟨fun a b => by simp [t₀.1], ?_⟩
    rintro r (m | ⟨r, rfl⟩); swap; simp [lo]
    have ⟨l, e⟩ : C.c' + C.k' ≤ n ∧ ∀ j < n, j ∈ ends C.c' C.k' → j = C.edge := by
      have := C.sum
      cases h : C.first <;> simp only [Cut.c', Cut.edge, ends, h, cond, Set.mem_setOf_eq] <;> refine ⟨?_, ?_⟩ <;> omega
    exact (other_eq C (mk 𝔦) (eq_zero_iff_mem.2 (N.ge (w_mem _ _))) _).trans (eq_zero_iff_mem.2 (N.ge
      (Cond.all_le_summand l (fun j a b => e j a b ▸ z) (Ideal.mem_sup_left (so r m)))))
  obtain ⟨u, nu, d, t, ψ, -, _, zψ, fix, mv⟩ := link 𝔦 N.prime ((sup_le le_sup_left (tIdeal_le z S)).trans N.ge) N.le 0 (zero_mem _) _ t₂
  obtain ⟨δ, hδ⟩ := exists_deriv s (.mk' (fun r => φ (d r)) (by simp)) (fun a b => by simp only [AddMonoidHom.mk'_apply, t.1, map_add, map_mul, hφ])
    fun r m => by simp [tl t r (ke.le m)]
  let j := (s.comp (algebraMap O _)).comp (padicIntHom p O)
  refine ⟨δ, s u * j (ψ₀ (frob v.1)), mul_ne_zero (fun m => nu (N.le (ke.le m))) ((map_ne_zero_iff j (StableLevel.padicInt_ringHom_injective₃ j)).2 ne), fun r => by simp [hδ, fix], fun i => ?_⟩
  have t₃ := (Tan F ∅).sub_mem (SerAux.tan_comp t (C.other O _)) ((Tan F ∅).smul_mem (mkₐ O 𝔦 u) (x := F.toLinearMap ∘ₗ d₀) ⟨t₂.1, nofun⟩)
  have gen {B : Type} [CommRing B] (δ : Summands₂.DerivationAlong (𝒰 O D.K C.k') B) (P : Sol D.K C.k' _) {ψ j} (h : P.map δ.d = { (P.map δ.f).tw ψ with j := j }) :
      P.dat.map δ.d = (P.dat.map δ.f).tw ψ := Summands₂.IsTwistDerivation.dat (δ := δ) (P := { P with j := fun _ => ⟨0, 0⟩ }) <|
    Eq.trans (by simp [Sol.map, El.map]) (congrArg (fun P : Sol D.K C.k' B => { P with j := fun _ => ⟨0, 0⟩ }) h)
  have e : d (C.other O _ ((uS O D.K _).dat.a v i)) - mkₐ O 𝔦 u * F (d₀ ((uS O D.K _).dat.a v i)) = ψ (frob v.1) * _ := congr($(gen (Summands₂.dv t₃) _ mv).a v i)
  rw [zψ v.1 (.inr (by simp)) _ (frob_mem v.1), zero_mul, sub_eq_zero, show d₀ ((uS O D.K _).dat.a v i) = ((uS O D.K _).dat.tw _).a v i from congr($(dat_tw t₀ tw).a v i)] at e
  refine (hδ _).trans ((congrArg φ e).trans ?_)
  let G := s.comp (C.other O D.K).toRingHom
  rw [φ.map_mul, hφ, show ∀ r, φ (F r) = G r from fun _ => hφ _]
  change _ = (((uS O D.K C.k').dat.map G).tw _).a v i
  simp only [Dat.tw, G.map_mul, Summands₂.Q_map, ← coeff_map, mul_assoc]
  congr 2
  · simp [G, j]
  · congr 1; simp

theorem far_root (y : IsBase A 𝔶) (v : TamePrime D.K) : ∀ᶠ S in far A, ∀ 𝔠 : Cond D.K, 𝔠.At 𝔶 → C.edge ∈ 𝔠.zero → ∀ (k : Type) [Field k] [CharZero k] (s : 𝒰 O D.K n →+* k),
    RingHom.ker s = 𝔠.locus 𝔶 S → ∀ x, (s.comp (C.other O _).toRingHom).IsIntegralElem x →
      (((uT O D.K C.k).map ((s.comp (C.constituentSubMap O _).toRingHom).comp (data O _ _).toRingHom)).Q v).eval x ≠ 0 := by
  filter_upwards [far_deriv C.flip y v, y.eventually_isUnobstructed] with S h U 𝔠 a z k _ _ s ke x int
  obtain ⟨δ, c, ne, fix, mv⟩ := h 𝔠 a ((flip_c C).2.2 ▸ z) k s ke
  have w : s (uS O D.K n).w = 0 := ke.ge ((U.nice a).ge (w_mem _ _))
  by_cases hx : 1 + x = 0
  · obtain rfl := eq_neg_of_add_eq_zero_right hx
    have r (i) : residue _ ((uT O D.K C.k).a v i) = 0 := (residue_eq_zero_iff _).2 (Ser.X_mem _)
    have un : IsUnit (((uT O D.K C.k).Q v).eval (-1)) := .of_map (residue _) _ (Ne.isUnit (by simp [Dat.Q, poly, eval_finset_sum, r]))
    generalize (s.comp (C.constituentSubMap O _).toRingHom).comp _ = g
    rw [Summands₂.Q_map, ← g.map_one, ← g.map_neg, eval_map_apply]; exact (un.map g).ne_zero
  rw [show (uS O D.K C.flip.k').dat.map (fun r => s (C.flip.other O _ r)) = (uT O D.K C.k).map ((s.comp (C.constituentSubMap O _).toRingHom).comp (data O _ _).toRingHom) by
    rw [funext (other_eq C.flip s w), (flip_c C).2.1, ← map_data]; rfl] at mv
  generalize (uT O D.K C.k).map _ = P at mv ⊢
  refine root_moves (N := C.k + 1) δ (fun r => ?_) int (monic_X_pow_add (degree_sum_fin_lt _)).ne_zero (mul_ne_zero ne hx) (Q := P.Q v) fun i => ?_
  · have := fix r
    rwa [Cut.constituentSubMap, (flip_c C).1, ← other_eq C s w] at this
  by_cases! l : i < C.k + 1
  · exact .trans (by simp [Dat.Q, l.ne, Summands₂.coeff_poly _ ⟨i, l⟩]) (mv ⟨i, l⟩)
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have q (j) (h : C.k ≤ j) : (P.Q v).coeff (j + 1) = if j = C.k then 1 else 0 := by simp [Dat.Q, Summands₂.coeff_poly_of_lt _ (Nat.lt_succ_of_le h)]
  simp only [coeff_sub, coeff_smul, add_mul, one_mul, coeff_add, coeff_X_mul, coeff_derivative, q i (by omega), q (i + 1) (by omega), if_neg (show i + 1 ≠ C.k by omega)]
  split_ifs with h <;> simp [h]

end ArtinAllFields.EF.RankInduction₂.Purity₃.ProductFormula₂
