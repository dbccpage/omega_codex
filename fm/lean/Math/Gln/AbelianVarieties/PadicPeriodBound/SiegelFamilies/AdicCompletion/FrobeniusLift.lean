import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.CompletedRing

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime]

theorem add_pow_q {T : Type} [CommRing T] (x y : T) : ∃ c, (x + y) ^ q = x ^ q + y ^ q + q * c := by
  obtain ⟨c, hc⟩ := exists_add_pow_prime_eq (Fact.out : q.Prime) x y
  exact ⟨_, by rw [hc]; simp only [mul_assoc]; rfl⟩

def fr {T : Type} [CommRing T] (hq : (q : T) = 0) : T →+* T where
  toFun x := x ^ q
  map_one' := one_pow _
  map_mul' x y := mul_pow x y q
  map_zero' := zero_pow (Fact.out : q.Prime).ne_zero
  map_add' x y := by
    obtain ⟨c, hc⟩ := add_pow_q (q := q) x y
    rw [hc, hq, zero_mul, add_zero]

theorem loc_ext {A M : Type} [CommRing A] [CommRing M] {S S' : Subring A} (h : S ≤ S') (f : S →+* M)
    (hs : ∀ T : Subring A, S ≤ T → (∀ (t : S) (x : S'), IsUnit (f t) → x.1 * t = 1 → x.1 ∈ T) → S' ≤ T) :
    ∃ F : S' →+* M, ∀ x : S, F ⟨x, h x.2⟩ = f x := by
  letI : Algebra S S' := (Subring.inclusion h).toAlgebra
  let W : Submonoid S := (IsUnit.submonoid M).comap f ⊓ (IsUnit.submonoid S').comap (Subring.inclusion h)
  let T : Subring A :=
    { carrier := {x | ∃ t ∈ W, x * t.1 ∈ S}
      zero_mem' := ⟨1, one_mem _, by simp⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      neg_mem' := fun ⟨t, ht, hx⟩ => ⟨t, ht, by rw [neg_mul]; exact neg_mem hx⟩
      add_mem' := fun ⟨t, ht, hx⟩ ⟨t', ht', hy⟩ => ⟨t * t', mul_mem ht ht', by
        convert add_mem (mul_mem hx t'.2) (mul_mem hy t.2) using 1
        rw [Subring.coe_mul]; ring⟩
      mul_mem' := fun ⟨t, ht, hx⟩ ⟨t', ht', hy⟩ => ⟨t * t', mul_mem ht ht', by
        convert mul_mem hx hy using 1
        rw [Subring.coe_mul]; ring⟩ }
  have h1 := hs T (fun x hx => ⟨1, one_mem _, by simpa using hx⟩) fun t x ht hx =>
    ⟨t, ⟨ht, isUnit_iff_exists_inv'.2 ⟨x, Subtype.ext hx⟩⟩, hx ▸ one_mem _⟩
  haveI : IsLocalization W S' := (isLocalization_iff W S').2 ⟨fun t => t.2.2, fun z => by
    obtain ⟨t, ht, hz⟩ := h1 z.2
    exact ⟨(⟨_, hz⟩, ⟨t, ht⟩), rfl⟩, fun {x y} e => ⟨1, by rw [Subring.inclusion_injective h e]⟩⟩
  exact ⟨IsLocalization.lift (M := W) (g := f) fun t => t.2.1, fun x => IsLocalization.lift_eq (S := S') _ x⟩

def tors (A : Type) [CommRing A] : Ideal A where
  carrier := {x | ∃ N : ℕ, N ≠ 0 ∧ N • x = 0}
  zero_mem' := ⟨1, one_ne_zero, smul_zero _⟩
  add_mem' := fun ⟨N, h, hx⟩ ⟨N', h', hy⟩ => ⟨N * N', mul_ne_zero h h', by
    rw [smul_add, mul_smul N N' _, smul_comm, hx, mul_smul, hy]; simp⟩
  smul_mem' c x := fun ⟨N, h, hx⟩ => ⟨N, h, by rw [smul_comm, hx, smul_zero]⟩

variable {n g : ℕ} {κ A : Type} [CommRing A] {X : Dat A n g κ}
theorem poly_ext (hG : X.Gen) (hR : X.Rules) (i : κ) {M : Type} [CommRing M] (hM : ∀ N : ℕ, N ≠ 0 → ∀ x : M, N • x = 0 → x = 0)
    (f : X.B Set.univ →+* M) : ∃ F : A →+* M, (∀ x : X.B Set.univ, F x = f x) ∧ ∀ k, F (X.ph i k) = 0 := by
  obtain ⟨F, hF⟩ := lift_surj (ev (X.B Set.univ) (X.ph i)) (fun x => (ex_poly le_rfl _ (gtop hG hR i x)).imp fun _ h => h.2)
    (f.comp MvPolynomial.constantCoeff) fun P hP => by
    obtain ⟨N, h1, h2⟩ := coef_mem (d := fun k => X.d (wi k)) (fun k x hx => gw hG hR _ hx k) (fun k l => (hR.dph i k l).1) (tors A)
      (fun k x ⟨N, h1, h2⟩ => ⟨N, h1, by rw [← map_nsmul, h2, map_zero]⟩)
      (fun N' x ⟨N, h1, h2⟩ => ⟨N * (N' + 1), mul_ne_zero h1 N'.succ_ne_zero, by rw [← h2, mul_smul]; simp⟩) P (hP ▸ zero_mem _) 0
    have h3 : N • P.coeff 0 = 0 := Subtype.ext h2
    exact hM N h1 (f (P.coeff 0)) (by rw [← map_nsmul, h3, map_zero])
  exact ⟨F, fun x => by rw [← ev_C _ (X.ph i), hF]; simp, fun k => by rw [← ev_X (X.B Set.univ) (X.ph i), hF]; simp⟩

variable {E : Type} [NormedCommRing E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E]
def cg {T : Type} [CommRing T] (hq : q ≠ 2) (S : Subring T) (f r : T →+* E) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) (hr : ∀ x ∈ S, ‖r x‖ ≤ 1) : Subring T where
  carrier := {x | x ∈ S ∧ ‖f x - r x ^ q‖ < 1}
  zero_mem' := ⟨zero_mem _, by simp [(Fact.out : q.Prime).ne_zero]⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' hx := ⟨neg_mem hx.1, by
    rw [map_neg, map_neg, ((Fact.out : q.Prime).odd_of_ne_two hq).neg_pow, neg_sub_neg, norm_sub_rev]; exact hx.2⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by
    obtain ⟨c, hc⟩ := add_pow_q (q := q) (⟨x, hx.1⟩ : S) ⟨y, hy.1⟩
    have h1 : r (x + y) ^ q = r x ^ q + r y ^ q + q * r c := by simpa using congrArg (r.comp S.subtype) hc
    convert ultrametric_norm_sub_lt₇ (ultrametric_norm_add_lt₉ hx.2 hy.2) (norm_prime_mul_lt_one (q := q) (hr c c.2)) using 2
    rw [h1, map_add]; ring⟩
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    convert ultrametric_norm_add_lt₉ (mul_lt1 hx.2 (hf y hy.1)) (mul_lt1 hy.2 (hr _ (pow_mem hx.1 q))) using 2
    simp only [map_mul, map_pow]; ring⟩

theorem lift_alg [CompleteSpace E] [Fintype κ] (hq : q ≠ 2) (hG : X.Gen) (hR : X.Rules) (hS : X.Smo) (hd : Dis q E) (π : A →+* E) (hπ : ∀ x, ‖π x‖ ≤ 1)
    (i : κ) (B : Subring E) (hB : Sat q B) (h1 : ∀ x ∈ X.B {i}, π x ∈ B) (s : X.L →+* B) (hs : ∀ x : X.L, ‖(s x : E) - π x ^ q‖ < 1) :
    ∃ f : A →+* E, (∀ x, ‖f x‖ ≤ 1) ∧ (∀ x : X.L, f x = s x) ∧ (∀ x ∈ X.B {i}, f x ∈ B) ∧ (∀ k, f (X.ph i k) = 0) ∧
      ∀ x ∈ X.B Set.univ, ‖f x - π x ^ q‖ < 1 := by
  have o : ‖(1 : E)‖ ≤ 1 := by simpa using hπ 1
  letI : Algebra X.L (X.B {i}) := (Subring.inclusion (baseRing_le_chartRing_of_gen hG _)).toAlgebra
  letI : Algebra X.L B := s.toAlgebra
  haveI : Algebra.Smooth X.L (X.B {i}) := hS.2 i _
  haveI := hB.isAdicComplete_of_saturated hd
  let r : X.B {i} →+* B := (π.comp (X.B {i}).subtype).codRestrict B fun x => h1 x x.2
  have hq0 : ((q : ℕ) : B ⧸ Ideal.span {(q : B)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  let φ : X.B {i} →ₐ[X.L] B ⧸ Ideal.span {(q : B)} :=
    { (fr hq0).comp ((Ideal.Quotient.mk _).comp r) with
      commutes' := fun x => by
        refine (map_pow (Ideal.Quotient.mk (Ideal.span {(q : B)})) _ q).symm.trans (Eq.symm (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)))
        rw [← pow_one (q : B)]
        exact hB.divp hd 1 _ (by rw [pow_one]; exact hd _ (hs x)) }
  obtain ⟨F0, hF0⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete φ
  have c0 : ∀ x, ‖(F0 x : E) - π x ^ q‖ < 1 := fun x => by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
      ((DFunLike.congr_fun hF0 x).trans (map_pow (Ideal.Quotient.mk (Ideal.span {(q : B)})) (r x) q).symm))
    have h2 : (F0 x : E) - π x ^ q = q * z := congrArg Subtype.val hz
    rw [h2]; exact norm_prime_mul_lt_one (hB.2.1 _ z.2)
  have mu := fun j => transition_mem_chartRing hG (Set.mem_singleton i) j
  have le := chartRing_mono₂ hG (Set.subset_univ {i})
  obtain ⟨F1, hF1⟩ := loc_ext (M := ball o) le ((Subring.inclusion (S := B) (T := ball o) hB.2.1).comp F0.toRingHom) fun T h2 h3 => by
    rw [(hG.1 _).1]
    refine chartSubring_le ((baseRing_le_chartRing_of_gen hG _).trans h2) fun j _ k => ?_
    rw [← hR.coc.2.2 j i k]
    refine mul_mem (h3 ⟨_, mu j⟩ ⟨_, transition_mem_chartRing hG (Set.mem_univ j) i⟩ ?_ (uu hR j i)) (h2 (mu k))
    obtain ⟨w, hw, h4⟩ := unit_near o (hπ (X.u j i ^ q)) (by rw [← map_pow, ← map_mul, ← mul_pow, uu hR, one_pow, map_one]) (c0 ⟨_, mu j⟩)
    exact isUnit_iff_exists_inv'.2 ⟨⟨w, hw⟩, Subtype.ext h4⟩
  obtain ⟨F2, h2, h3⟩ := poly_ext hG hR i (fun N hN (x : ball o) hx => Subtype.ext (eq_zero_of_natCast_mul_eq_zero q hN (by
    rw [← nsmul_eq_mul]; exact congrArg Subtype.val hx))) F1
  have h4 : ∀ x : X.B {i}, (ball o).subtype.comp F2 x = F0 x := fun x => congrArg Subtype.val ((h2 ⟨x, le x.2⟩).trans (hF1 x))
  have h5 : ∀ x, ‖(ball o).subtype.comp F2 x‖ ≤ 1 := fun x => (F2 x).2
  refine ⟨(ball o).subtype.comp F2, h5, fun x => (h4 (algebraMap _ _ x)).trans (congrArg _ (F0.commutes x)),
    fun x hx => h4 ⟨x, hx⟩ ▸ (F0 _).2, fun k => congrArg Subtype.val (h3 k), fun x hx => ?_⟩
  generalize (ball o).subtype.comp F2 = f at h4 h5
  have h6 : X.B {i} ≤ cg hq ⊤ f π (fun x _ => h5 x) fun x _ => hπ x := fun x hx => ⟨trivial, h4 ⟨x, hx⟩ ▸ c0 ⟨x, hx⟩⟩
  rw [(hG.1 _).1] at hx
  refine (chartSubring_le ((baseRing_le_chartRing_of_gen hG _).trans h6) (fun j _ k => ?_) hx).2
  rw [← hR.coc.2.2 j i k]
  refine mul_mem ⟨trivial, ?_⟩ (h6 (mu k))
  have h7 : f (X.u i j) * f (X.u j i) = 1 := by rw [← map_mul, uu hR, map_one]
  have h8 : π (X.u i j) ^ q * π (X.u j i) ^ q = 1 := by rw [← mul_pow, ← map_mul, uu hR, map_one, one_pow]
  rw [norm_sub_rev]
  convert mul_lt1 (h6 (mu j)).2 (mul_le1 (h5 (X.u j i)) (hπ (X.u j i ^ q))) using 2
  rw [map_pow]
  linear_combination f (X.u j i) * h8 - π (X.u j i) ^ q * h7

end MumfordTateTateForms.LG.LevelRing.M

namespace MumfordTateTateForms.LG.LevelRing
open M
theorem liftRow_of : LiftRow := by
  intro q _ n g κ A Λ _ _ _ X H ρ hq hG hR hS _ hH _ _ _ _ Y π e σ hY hσ
  obtain ⟨m1, m2, m3, -, ⟨v, hv, hv'⟩, -⟩ := hY.map
  have ok := hY.ok
  have o := ok.odd.2.1.le
  have hd : Dis q Y.A := ok.odd.2.2
  have lB : ∀ s, chB Y.X.L Y.X.u s ≤ Y.X.B s := fun s => by rw [(ok.gen s).1]; exact Subring.le_topologicalClosure _
  have lG : ∀ s, chG (Y.X.B s) Y.X.ph s ≤ Y.X.G s := fun s => by rw [(ok.gen s).2]; exact Subring.le_topologicalClosure _
  have mB : ∀ s, ∀ x ∈ X.B s, π x ∈ Y.X.B s := fun s x hx => lB s (by
    have := mapB (π := π) hG (L := Y.X.L) (fun y hy => m1 ⟨y, hy⟩ ▸ (e _).2) hx
    simpa only [m2] using this)
  have un : (Set.univ : Set κ).Nonempty := ⟨hR.coc.1.some, trivial⟩
  have hπ : ∀ x, ‖π x‖ ≤ 1 := fun x => (ok.sat.2 _ un).2.1.2.1 _ (chG_le (B := X.B Set.univ) (ph := X.ph) (s := Set.univ) (S := (Y.X.G Set.univ).comap π)
    (fun y hy => lG _ (B_le _ _ _ (mB _ y hy))) (fun i hi k => lG _ (m3 i k ▸ phi_mem_extendedChart _ _ hi k)) (by rw [← (hG.1 _).2, hG.2]; trivial))
  have hs : ∀ x, ‖(e (σ x) : Y.A) - (e x : Y.A) ^ q‖ < 1 := fun x => by
    obtain ⟨c, hc⟩ := hσ x
    have h1 : (e (σ x) : Y.A) - (e x : Y.A) ^ q = q * e c := by simpa using congrArg (fun z => (e z : Y.A)) hc
    rw [h1]; exact norm_prime_mul_lt_one (ok.sat.1.2.1 _ (e c).2)
  have key : ∀ i, ∃ F : Amb.Hm Y Y, (∀ x, ‖F x‖ ≤ ‖x‖) ∧ (∀ x, F (e x) = e (σ x)) ∧ (∀ k, F (Y.X.ph i k) = 0) ∧
      (∀ x ∈ Y.X.G {i}, F x ∈ Y.X.B {i}) ∧ ∀ x ∈ Y.X.B Set.univ, ‖F x - x ^ q‖ < 1 := by
    intro i
    have sB := (ok.sat.2 _ (Set.singleton_nonempty i)).1
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := lift_alg hq hG hR hS hd π hπ i _ sB (mB _)
      ((Subring.inclusion ((L_le _ _ _).trans (lB _))).comp (e.toRingHom.comp (σ.comp ρ))) fun x => by rw [m1]; exact hs _
    obtain ⟨F, h6, h7, h8⟩ := hY.univ n Y f (Y.X.L.subtype.comp (e.toRingHom.comp σ)) h1 (fun x => ok.sat.1.2.1 _ (e _).2) h2
      (unit_near o (pow_mem (S := ball o) hv q) (by rw [← mul_pow, hv', one_pow]) (h5 H hH))
    have h9 : ∀ x, F (π x) = f x := DFunLike.congr_fun h7
    have hc := cont F h6
    have h10 : ∀ k, F (Y.X.ph i k) = 0 := fun k => by rw [← m3, h9, h4]
    have hL : ∀ {P : Y.A → Prop}, (∀ x, P (e x)) → ∀ x ∈ Y.X.L, P x := fun {P} h x hx => by
      simpa using h (e.symm ⟨x, hx⟩)
    refine ⟨F, h6, h8, h10, fun x hx => ?_, fun x hx => ?_⟩
    · have cl : IsClosed ((Y.X.B {i}).comap F : Set Y.A) := sB.1.preimage hc
      rw [(ok.gen _).2] at hx
      refine Subring.topologicalClosure_minimal _ (chG_le ((ok.gen _).1.le.trans (Subring.topologicalClosure_minimal _
        (chartSubring_le (hL fun y => ?_) ?_) cl)) ?_) cl hx
      · rw [Subring.mem_comap, h8]; exact lB _ (L_le _ _ _ (e _).2)
      · rintro _ rfl j
        rw [Subring.mem_comap, ← m2, h9]; exact h3 _ (transition_mem_chartRing hG (Set.mem_singleton _) j)
      · rintro _ rfl k
        rw [Subring.mem_comap, h10]; exact zero_mem _
    · rw [(ok.gen _).1] at hx
      refine (Subring.topologicalClosure_minimal _ (t := cg hq (ball o) F (RingHom.id _) (fun x hx => (h6 x).trans hx) fun x hx => hx)
        (chartSubring_le (hL fun y => ⟨ok.sat.1.2.1 _ (e _).2, ?_⟩) fun a _ b => ?_) ?_ hx).2
      · rw [h8]; exact hs y
      · rw [← m2]
        exact ⟨hπ _, by rw [h9]; exact h5 _ (transition_mem_chartRing hG (Set.mem_univ _) b)⟩
      · have : IsClosed ({x : Y.A | ‖x‖ ≤ 1} ∩ {x | ‖F x - x ^ q‖ ≤ (q : ℝ)⁻¹}) :=
          (isClosed_le continuous_norm continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
        convert this using 1
        exact Set.ext fun x => and_congr Iff.rfl ⟨hd _, fun h => lt_of_le_of_lt h qi1⟩
  choose F h1 h2 h3 h4 h5 using key
  have hL : ∀ x ∈ Y.X.L, ∃ y, x = e y := fun x hx => ⟨e.symm ⟨x, hx⟩, by simp⟩
  refine ⟨F, ⟨fun i => ⟨⟨h1 i, fun x hx => ?_⟩, fun x hx => lG _ (B_le _ _ _ (h4 i x hx)), fun j => ⟨fun x hx => ?_, fun a b => ?_⟩⟩,
    fun i => ⟨h3 i, fun x hx => h4 i x (lG _ (B_le _ _ _ hx)), h5 i⟩⟩, h2⟩
  · obtain ⟨y, rfl⟩ := hL x hx
    rw [h2]; exact (e _).2
  · obtain ⟨y, rfl⟩ := hL x hx
    rw [h2, h2]
  · have hu := lB _ (u_mem Y.X.L Y.X.u (Set.mem_univ a) b)
    simpa using ultrametric_norm_sub_lt₇ (h5 i _ hu) (h5 j _ hu)
end MumfordTateTateForms.LG.LevelRing
