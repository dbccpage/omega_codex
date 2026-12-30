import Gln.GaussianModel.ArthurParameters.BottSamelson.Weight

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety
open scoped MatrixGroups
variable {k R S P : Type} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [AddCommGroup P] {T : Tower k P} {d : ℕ} {e : ℕ → Bool} {m m' : Gal R}

variable (d e) in
def IsNormal (m : Gal R) : Prop := ∀ j < d, m j (if e j then 1 else 0) 1 = 0

theorem isNormal_chart (c : ℕ → R) : IsNormal d e (chart e c) := fun j _ => by cases h : e j <;> simp [chart, h]
theorem IsNormal.map (h : IsNormal d e m) (f : R →+* S) : IsNormal d e (m.map f) := fun j l => by simp [h j l]
theorem IsNormal.scale (h : IsNormal d e m) (γ : ℕ → Fin 2 → P) (χ) : IsNormal d e (scale γ χ m) := fun j l => by
  have := h j l; split_ifs at * <;> simp [Word.scale, this]

theorem IsNormal.eq (p : IsNormal d e m) (q : IsNormal d e m') (h : T.Same d m m') (j) : j < d → m j = m' j := by
  induction j using Nat.strong_induction_on with | _ j ih
  intro l
  have h := h j l
  rw [T.coef_eq_zero fun i k => ih i k (k.trans l)] at h
  have p := p j l; have q := q j l; have := SL2.det_eq (m j); have := SL2.det_eq (m' j)
  split_ifs at p q <;> apply SL2.ext <;> grind only

theorem Tower.Same.exists_normal (φ : R →ₐ[k] S) (loc : ∀ a, IsUnit (φ a) → IsUnit a) {n : Gal S} (h : T.Same d (m.map (φ : R →+* S)) n) (p : IsNormal d e n) :
    ∃ m', T.Same d m m' ∧ IsNormal d e m' := by
  induction d with
  | zero => exact ⟨m, fun _ => nofun, fun _ => nofun⟩
  | succ d ih =>
    rw [IsNormal, Nat.forall_lt_succ_right] at p
    obtain ⟨m', same, q⟩ := ih (h.mono d.le_succ) p.1
    have s := (same.map φ).symm.trans (h.mono d.le_succ)
    have c : φ (T.coef d m m') = T.coef d (m.map φ) n := by rw [T.cocycle (same.map φ) s, T.coef_eq_zero ((q.map _).eq p.1 s), add_zero, T.map_coef]
    set a := SL2.upper (-T.coef d m m') * m d
    obtain ⟨z, f⟩ := loc (a (if e d then 1 else 0) 0) <| by
      have := SL2.det_eq (n d); have p := p.2
      split_ifs at p ⊢ <;> simp only [a, SL2.mul_apply] <;> have h := h d d.lt_succ_self <;> simp only [Gal.map_apply, RingHom.coe_coe] at h
      exacts [.of_mul_eq_one (-n d 0 1) (by simp; grind only), .of_mul_eq_one (n d 1 1) (by simp; grind only)]
    let l := Function.update m' d (a * SL2.upper (-(z⁻¹ * a (if e d then 1 else 0) 1)))
    have eq (i) (k : i < d) : m' i = l i := by simp [l, k.ne]
    refine ⟨l, Nat.forall_lt_succ_right.2 ⟨same.trans (.of_eq eq), ?_⟩, Nat.forall_lt_succ_right.2 ⟨fun i k => eq i k ▸ q i k, ?_⟩⟩
    · rw [T.cocycle same (Same.of_eq eq), T.coef_eq_zero eq]
      simp only [l, a, Function.update_self, SL2.mul_apply]; simp
    · simp only [l, Function.update_self]; rw [SL2.mul_apply, ← f]; simp

theorem Frame.exists_part {Γ : Type} [AddCommGroup Γ] {γ : ℕ → Fin 2 → Γ} (M : Frame k γ) (m : Gal R) (g) (f : M.A) :
    ∃ p : M.A, p.1 ∈ forms k γ g ∧ (value (orbit γ m) f.1).coeff g = value m p.1 := by
  refine M.induction (fun g' f h => ?_) (fun _ _ ⟨p, a, e⟩ ⟨q, b, f⟩ => ⟨p + q, add_mem a b, by simp [e, f]⟩) f
  obtain rfl | ne := eq_or_ne g' g
  exacts [⟨f, h, by simp [value_orbit h]⟩, ⟨0, zero_mem _, by simp [value_orbit h, ne]⟩]

theorem Tower.weight_eq_zero (T : Tower k P) (e) {f g} (inv : f ∈ T.invariants d) (h : f ∈ forms k T.γ g) (ne : value (chart e (0 : ℕ → k)) f ≠ 0) :
    T.weight e d g = 0 := by_contra fun no => ne <| by
  have p := T.value_chart e inv h (genericChar k P) 0
  have q := map_value (Algebra.ofId k (AddMonoidAlgebra k P)) (chart e 0) f
  simp only [map_chart, Pi.zero_apply, map_zero, mul_zero, ← Pi.zero_def] at p q
  simpa [← q, genericChar, AddMonoidAlgebra.single_mul_single, no] using congr(($p).coeff 0)

theorem le_of_forms {X : Variety k} {x y : X.Point} (h : ∀ g, ∀ f ∈ X.deg g, f ∈ x.ideal → f ∈ y.ideal) : x ≤ y := fun _ m =>
  (y.homog.out.mem_iff _).2 fun g => h g _ (Subtype.prop _) (x.homog.out g m)

namespace Tower.Model
variable (M : T.Model d) [UniqueSums P] (e) (c : ℕ → k)

def onChart : M.A →ₐ[k] MvPolynomial ℕ k := (value (chart e .X)).comp M.A.val

theorem aeval_onChart (c : ℕ → R) (f) : (M.onChart e f).aeval c = value (chart e c) f.1 := by simp [onChart, map_value, map_chart]

omit [UniqueSums P] in
theorem exists_normal (u : M.A →ₐ[k] R) (φ : R →ₐ[k] S) [IsLocalRing S] (loc : ∀ a, IsUnit (φ a) → IsUnit a) {n : Gal S} (normal : IsNormal d e n)
    (h : ∀ f, φ (u f) = value n f.1) : ∃ m : Gal R, ∀ j < d, m.map (φ : R →+* S) j = n j := by
  obtain ⟨m, val⟩ := M.lift u <| by_contra fun no => (IsLocalRing.maximalIdeal.isMaximal S).ne_top <| M.eq_top n fun s m =>
    Ideal.le_radical fun unit => no (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ m) (loc _ (h s ▸ unit)))
  have same : T.Same d (m.map (φ : R →+* S)) n := M.same fun f => by rw [← map_value, val, h]
  exact (same.exists_normal φ loc normal).imp fun _ ⟨s, q⟩ => (q.map _).eq normal ((s.map φ).symm.trans same)

omit [UniqueSums P] in
theorem exists_fraction [IsDomain R] (q : Ideal R) [q.IsPrime] {n : Gal R} (normal : IsNormal d e n) {j} (l : j < d) (a b) :
    ∃ f s : M.A, value n s.1 ∉ q ∧ n j a b * value n s.1 = value n f.1 := by
  have key {A : Type} [CommRing A] [Algebra k A] (v : A →ₐ[k] R) : ∃ (O : Type) (_ : CommRing O) (_ : Algebra k O) (u : A →ₐ[k] O) (φ : O →ₐ[k] Localization.AtPrime q),
      (∀ a, IsUnit (φ a) → IsUnit a) ∧ (∀ f, φ (u f) = algebraMap R _ (v f)) ∧ ∀ x, ∃ f s, v s ∉ q ∧ x * u s = u f :=
    ⟨Localization.AtPrime (q.comap v), inferInstance, inferInstance, IsScalarTower.toAlgHom .., Localization.localAlgHom _ _ v rfl,
      (Localization.isLocalHom_localRingHom (q.comap v) q v.toRingHom rfl).1, Localization.localRingHom_to_map (q.comap v) q v.toRingHom rfl,
      fun x => have ⟨⟨f, s⟩, r⟩ := IsLocalization.surj (q.comap v).primeCompl x; ⟨f, s, s.2, r⟩⟩
  obtain ⟨O, _, _, u, φ, loc, alg, surj⟩ := key ((value n).comp M.A.val)
  obtain ⟨m, eq⟩ := M.exists_normal e u φ loc (normal.map (algebraMap R _)) fun f => (alg f).trans (map_value (IsScalarTower.toAlgHom k R _) n f.1)
  obtain ⟨f, s, no, r⟩ := surj (m j a b)
  refine ⟨f, s, no, FaithfulSMul.algebraMap_injective R (Localization.AtPrime q) ?_⟩
  simpa [alg, show φ (m j a b) = _ from congr($(eq j l) a b)] using congr(φ $r)

theorem exists_ratio {j} (l : j < d) {a b g} (h : univ k j a b ∈ forms k T.γ g) : ∃ (l : _) (f s : M.A), f.1 ∈ forms k T.γ (g + l) ∧ s.1 ∈ forms k T.γ l ∧
    value (chart e c) s.1 ≠ 0 ∧ M.onChart e f = chart e MvPolynomial.X j a b * M.onChart e s := by
  let D := AddMonoidAlgebra (MvPolynomial ℕ k) ((ℕ → ℤ) × P)
  let n : Gal D := orbit T.γ (chart e .X)
  let ε : D →ₐ[k] k := AddMonoidAlgebra.liftNCAlgHom (MvPolynomial.aeval c) 1 fun _ _ => .all _ _
  have := RingHom.ker_isPrime ε
  obtain ⟨f, s, no, r⟩ := M.exists_fraction e (RingHom.ker ε) (n := n) (((isNormal_chart _).map _).scale _ _) l a b
  rw [← value_entry (k := k) n, value_orbit h, value_entry] at r
  obtain ⟨l, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ l ∈ (value n s.1).coeff.support, ((value n s.1).coeff l).aeval c * 1 ≠ 0 from no)
  obtain ⟨⟨f', p, e₁⟩, s', q, e₂⟩ := And.intro (M.exists_part (chart e (MvPolynomial.X (R := k))) (g + l) f) (M.exists_part (chart e (MvPolynomial.X (R := k))) l s)
  refine ⟨l, f', s', p, q, fun z => ne ?_, e₁.symm.trans (congr(($r).coeff (g + l)).symm.trans ((AddMonoidAlgebra.coeff_single_mul_add ..).trans (congrArg _ e₂)))⟩
  rw [e₂, mul_one, ← z]; exact M.aeval_onChart e c s'

theorem exists_ratio_poly (Q : MvPolynomial ℕ k) (g) : ∃ (l : _) (f s : M.A), f ∈ M.X.deg (g + l) ∧ s ∈ M.X.deg l ∧ value (chart e c) s.1 ≠ 0 ∧
    M.onChart e f = Q.aeval (fun j => if j < d then MvPolynomial.X j else 0) * M.onChart e s := by
  let Good (Q : MvPolynomial ℕ k) (g : M.X.G) := ∃ (l : _) (f s : M.A), f ∈ M.X.deg (g + l) ∧ s ∈ M.X.deg l ∧ value (chart e c) s.1 ≠ 0 ∧ M.onChart e f = Q * M.onChart e s
  have mul {Q Q' g g'} : Good Q g → Good Q' g' → Good (Q * Q') (g + g') := fun ⟨_, f, s, a, b, n, e⟩ ⟨_, f', s', a', b', n', e'⟩ =>
    ⟨_, f * f', s * s', M.X.mul_mem a a' (add_add_add_comm ..), M.X.mul_mem b b' rfl, by simp [n, n'], by simp only [map_mul, e, e']; ring⟩
  have const (x : k) : Good (.C x) 0 := ⟨0, algebraMap k _ x, 1, (add_zero (0 : M.X.G)).symm ▸ SetLike.algebraMap_mem_graded M.X.deg x, M.X.one_mem, by simp, by simp⟩
  have entry {j} (l : j < d) (a) : Good (chart e MvPolynomial.X j a 0) (plain P d (T.γ j a)) :=
    have ⟨_, f, s, p, q, r⟩ := M.exists_ratio e c l (entry_mem T.γ j a); ⟨_, f, s, forms_comp (plain P d) p, forms_comp (plain P d) q, r⟩
  let H : AddSubgroup M.X.G :=
    { carrier := {g | Good 1 g}
      zero_mem' := const 1
      add_mem' := fun p q => by simpa using mul p q
      neg_mem' := fun {g} ⟨l, f, s, a, b, n, q⟩ => ⟨_, s, f, by rwa [neg_add_cancel_left], a, by rwa [← M.aeval_onChart, q, one_mul, M.aeval_onChart], by simp [q]⟩ }
  have all (j) (l : j ≤ d) (g : Fin d → ℤ) (z : ∀ i : Fin d, j ≤ i → g i = 0) : g ∈ H := by
    induction j generalizing g with
    | zero => exact Set.mem_of_eq_of_mem (funext fun i => z i i.1.zero_le) H.zero_mem
    | succ j ih =>
      have : plain P d (T.γ j (if e j then 1 else 0)) ∈ H := by
        change Good 1 _
        cases f : e j; exacts [by simpa [chart, f, H] using entry l 0, by simpa [chart, f, H] using mul (const (-1)) (entry l 1)]
      refine Set.mem_of_eq_of_mem (sub_add_cancel g _).symm (H.add_mem (ih (by omega) _ fun i p => ?_) (H.zsmul_mem this (g ⟨j, l⟩)))
      change g i - g ⟨j, l⟩ * (T.γ j _).1 i = 0
      obtain rfl | q := p.eq_or_lt <;> split_ifs <;> simp [degrees, T.slope_eq_zero p]
      all_goals simp [z i q, q.ne']
  have any {Q g} (h : Good Q g) (g') : Good Q g' := by simpa using mul h (all d le_rfl (g' - g : M.X.G) fun i l => (l.not_gt i.2).elim)
  change Good _ g
  induction Q using MvPolynomial.induction_on with
  | C x => simpa using any (const x) g
  | add _ _ p q =>
    obtain ⟨⟨_, f, s, a, b, n, e⟩, _, f', s', a', b', n', e'⟩ := And.intro p q
    exact ⟨_, f * s' + s * f', s * s', add_mem (M.X.mul_mem a b' (add_assoc ..)) (M.X.mul_mem b a' (add_left_comm ..)), M.X.mul_mem b b' rfl,
      by simp [n, n'], by simp only [map_mul, map_add, e, e']; ring⟩
  | mul_X _ j p =>
    rw [map_mul, MvPolynomial.aeval_X]
    split_ifs with l
    · cases f : e j; exacts [by simpa [chart, f] using any (mul p (entry l 1)) g, by simpa [chart, f] using any (mul p (entry l 0)) g]
    · simpa using any (const 0) g

variable (k) in
def general (J : Finset ℕ) (j : ℕ) : MvPolynomial ℕ k := if j ∈ J then .X j else 0

variable (J : Finset ℕ) {f : M.A} {g : Fin d → ℤ}

def face : M.X.Point := (M.coords (chart e fun j => algebraMap _ (FractionRing (MvPolynomial ℕ k)) (general k J j))).pt

theorem mem_face (h : f ∈ M.X.deg g) : f ∈ (M.face e J).ideal ↔ value (chart e (general k J)) f.1 = 0 := by
  rw [face, Coords.mem_pt _ h, ← IsFractionRing.to_map_eq_zero_iff (K := FractionRing (MvPolynomial ℕ k)) (x := value _ _), ← IsScalarTower.toAlgHom_apply k,
    map_value, map_chart]; rfl

theorem face_le {K : Type} [Field K] [Algebra k K] {c : ℕ → K} (z : ∀ j ∉ J, c j = 0) : M.face e J ≤ (M.coords (chart e c)).pt :=
  le_of_forms fun g f h m => (Coords.mem_pt _ h).2 <| by
    have := congr(MvPolynomial.aeval c $((M.mem_face e J h).1 m))
    rw [map_value, map_chart, map_zero] at this
    refine .trans (congrArg (fun c => value (chart e c) f.1) (funext fun j => ?_)) this
    by_cases m : j ∈ J <;> simp [general, m, z]

theorem face_anti : Antitone (M.face e) := fun _ _ h => M.face_le e _ fun j m => by simp [general, mt (@h j) m]

theorem face_empty : M.face e ∅ = (M.coords (chart e (0 : ℕ → k))).pt := (M.face_le e ∅ (by simp)).antisymm <| le_of_forms fun g f h m => by
  have := congr(Algebra.ofId k (MvPolynomial ℕ k) $(show value (chart e (0 : ℕ → k)) f.1 = 0 from (Coords.mem_pt _ h).1 m))
  exact (M.mem_face e ∅ h).2 (by unfold general; simpa [map_value, map_chart, -Algebra.ofId_apply] using this)

theorem exists_cut {j} (l : j < d) (m : j ∈ J) (sub : ∀ i ∈ J, i < d) : ∃ (g : _) (a : M.A), a.1 ∈ forms k T.γ g ∧ T.weight e d g = T.weight e d (chartDeg e T.γ j) ∧
    a ∉ (M.face e J).ideal ∧ a ∈ (M.face e (J.erase j)).ideal ∧
    ∀ g, ∀ f ∈ M.X.deg g, f ∈ (M.face e (J.erase j)).ideal → ∃ u ∉ (M.face e ∅).ideal, ∃ b : M.X.A, u * f - b * (show M.X.A from a) ∈ (M.face e J).ideal := by
  obtain ⟨g, a, s, p, q, ne, eq⟩ := M.exists_ratio e 0 l (entry_mem T.γ j (if e j then 0 else 1))
  rw [show chart e (MvPolynomial.X (R := k)) j (if e j then 0 else 1) 0 = .X j by cases f : e j <;> simp [chart, f]] at eq
  have val (J) : value (chart e (general k J)) a.1 = general k J j * value (chart e (general k J)) s.1 := by simp [← M.aeval_onChart, eq]
  have unit {g s} (h : s ∈ M.X.deg g) : s ∉ (M.face e ∅).ideal ↔ value (chart e (0 : ℕ → k)) s.1 ≠ 0 := by rw [face_empty, Coords.mem_pt _ h]; rfl
  have p' : a ∈ M.X.deg _ := forms_comp (plain P d) p
  have q' : s ∈ M.X.deg _ := forms_comp (plain P d) q
  refine ⟨_, a, p, by rw [map_add, T.weight_eq_zero e (M.le s.2) q ne, add_zero]; rfl, ?_, by rw [M.mem_face e _ p', val]; simp [general], fun g' (f : M.A) h z => ?_⟩
  · rw [M.mem_face e _ p', val]
    exact mul_ne_zero (by simp [general, m]) (mt (M.mem_face e J q').2 (mt (M.face_anti e J.empty_subset ·) ((unit q').2 ne)))
  obtain ⟨Q, div⟩ : MvPolynomial.X j ∣ value (chart e (general k J)) f.1 - value (chart e (general k (J.erase j))) f.1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk k, map_value, map_value, map_chart, map_chart]
    congr 3; funext i; by_cases e : i = j <;> simp [general, e, m]
  rw [(M.mem_face e _ h).1 z, sub_zero] at div
  obtain ⟨l', b, t, hb, ht, ne', eq'⟩ := M.exists_ratio_poly e 0 Q (g' - plain P d (chartDeg e T.γ j))
  have idem (i) : (general k J i).aeval (general k J) = general k J i := by by_cases m : i ∈ J <;> simp [general, m]
  replace div := congr(MvPolynomial.aeval (general k J) $div)
  replace eq' := congr(MvPolynomial.aeval (general k J) $eq')
  rw [map_mul, M.aeval_onChart, M.aeval_onChart, MvPolynomial.comp_aeval_apply, show (fun i => MvPolynomial.aeval (R := k) (general k J) (if i < d then .X i else 0)) = general k J from
    funext fun i => by by_cases l : i < d; exacts [by simp [l], by simp [l, general, mt (sub i) l]]] at eq'
  simp only [map_value, map_chart, RingHom.coe_coe, idem, map_mul, MvPolynomial.aeval_X] at div
  refine ⟨s * t, (M.face e ∅).isPrime.mul_notMem ((unit q').2 ne) ((unit ht).2 ne'), b, (M.mem_face e J (sub_mem (M.X.mul_mem (M.X.mul_mem q' ht rfl) h rfl)
    (M.X.mul_mem hb p' (by rw [map_add]; unfold chartDeg; abel)))).2 ?_⟩
  change value _ (s.1 * t.1 * f.1 - b.1 * a.1) = 0
  simp only [map_sub, map_mul, val, div, eq']; ring

end Tower.Model
end ArthurParameters.Word
