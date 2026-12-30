import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorForms.Pluecker
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorForms.InducedDerivation

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

def plus {S : Type} [Zero S] (R : Mat S n) (a : S) : Mat S (n + 1) :=
  of fun i j => Fin.lastCases (Fin.lastCases a (fun _ => 0) j)
    (fun i => Fin.lastCases 0 (fun j => R i j) j) i

noncomputable def pw {S : Type} [CommRing S] {δ : ℕ} (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    MvPolynomial (Fin n × Fin n) S :=
  ∑ c, ev (fun i => MvPolynomial.C (w c i)) (plus (of fun a b => MvPolynomial.X (a, b)) 1) c

section
variable {S S' : Type}
@[simp] theorem plus_cc [Zero S] (R : Mat S n) (a : S) (i j : Fin n) :
    plus R a i.castSucc j.castSucc = R i j := by simp [plus]
@[simp] theorem plus_cl [Zero S] (R : Mat S n) (a : S) (i : Fin n) :
    plus R a i.castSucc (Fin.last n) = 0 := by simp [plus]
@[simp] theorem plus_lc [Zero S] (R : Mat S n) (a : S) (i : Fin n) :
    plus R a (Fin.last n) i.castSucc = 0 := by simp [plus]
@[simp] theorem plus_last_last [Zero S] (R : Mat S n) (a : S) :
    plus R a (Fin.last n) (Fin.last n) = a := by simp [plus]

variable [CommRing S] [CommRing S'] {δ : ℕ}
theorem plus_mul (A B : Mat S n) (a b : S) : plus A a * plus B b = plus (A * B) (a * b) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mul_apply, Fin.sum_univ_castSucc]
theorem plus_map (f : S →+* S') (A : Mat S n) (a : S) :
    (plus A a).map f = plus (A.map f) (f a) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
theorem plus_one : plus (1 : Mat S n) 1 = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
theorem plus_add (A B : Mat S n) (a b : S) : plus (A + B) (a + b) = plus A a + plus B b := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
theorem plus_smul (t : S) (A : Mat S n) (a : S) : plus (t • A) (t * a) = t • plus A a := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

theorem ringHom_tensorPolynomial (φ : MvPolynomial (Fin n × Fin n) S →+* S')
    (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    φ (pw w) = ∑ c, ev (fun i => φ (MvPolynomial.C (w c i)))
      (plus (of fun a b => φ (MvPolynomial.X (a, b))) 1) c := by
  rw [pw, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (congrFun (ev_map φ _ _) c).trans ?_
  rw [plus_map, map_one]
  rfl

theorem eval_tensorPolynomial (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) (R : Mat S n) :
    MvPolynomial.eval (fun s => R s.1 s.2) (pw w) = ∑ c, ev (w c) (plus R 1) c := by
  rw [ringHom_tensorPolynomial]
  simp only [MvPolynomial.eval_C, MvPolynomial.eval_X]
  rfl

theorem map_tensorPolynomial (f : S →+* S') (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    MvPolynomial.map f (pw w) = pw fun c i => f (w c i) := by
  rw [ringHom_tensorPolynomial]
  simp only [MvPolynomial.map_C, MvPolynomial.map_X]
  rfl

theorem tensorPolynomial_add (w w' : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    pw (w + w') = pw w + pw w' := by
  simp [pw, ev, add_mul, Finset.sum_add_distrib]

theorem tensorPolynomial_smul (t : S) (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    pw (t • w) = MvPolynomial.C t * pw w := by
  simp [pw, ev, Finset.mul_sum, mul_assoc]

theorem tensorPolynomial_zero : pw (0 : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) = 0 := by
  simp [pw, ev]

theorem exists_prod_plus_eq_monomial (δ : ℕ) : ∀ m : Fin n × Fin n →₀ ℕ, (m.sum fun _ e => e) ≤ δ →
    ∃ i c : Fin δ → Fin (n + 1), ∏ s, plus (of fun a b => MvPolynomial.X (a, b)) 1 (i s) (c s)
      = MvPolynomial.monomial m (1 : S) := by
  induction δ with
  | zero =>
    intro m h
    have : m = 0 := by
      ext a
      by_contra ha
      have := Finset.single_le_sum (f := fun a => m a) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 ha)
      exact ha (Nat.le_zero.1 (this.trans h))
    exact ⟨Fin.elim0, Fin.elim0, by simp [this]⟩
  | succ δ ih =>
    intro m h
    by_cases h0 : m = 0
    · exact ⟨fun _ => Fin.last n, fun _ => Fin.last n, by simp [h0]⟩
    obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
      by_contra k
      exact h0 (Finsupp.ext fun a => not_not.1 fun e => k ⟨a, e⟩)
    obtain ⟨m', rfl⟩ : ∃ m', m = Finsupp.single a 1 + m' :=
      exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h
    obtain ⟨i, c, e⟩ := ih m' (by omega)
    refine ⟨Fin.cons a.1.castSucc i, Fin.cons a.2.castSucc c, ?_⟩
    rw [Fin.prod_univ_succ, MvPolynomial.monomial_single_add, ← e]
    simp
end

variable {S : Type} [Field S] {δ : ℕ}

theorem exists_tensorPolynomial_eq {p : MvPolynomial (Fin n × Fin n) S} (h : p.totalDegree ≤ δ) :
    ∃ w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1), pw w = p := by
  rw [p.as_sum]
  refine Finset.sum_induction _ (fun x => ∃ w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1),
    pw w = x) ?_ ⟨0, tensorPolynomial_zero⟩ fun m hm => ?_
  · rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨_, tensorPolynomial_add _ _⟩
  · obtain ⟨i, c, e⟩ := exists_prod_plus_eq_monomial (S := S) δ m ((MvPolynomial.le_totalDegree hm).trans h)
    refine ⟨Pi.single c (Pi.single i (p.coeff m)), ?_⟩
    rw [pw, Finset.sum_eq_single c, ev, Finset.sum_eq_single i, e]
    · simp [MvPolynomial.C_mul_monomial]
    · intro x _ hx
      simp [hx]
    · simp
    · intro x _ hx
      simp [hx, ev]
    · simp

theorem eval_tensorPolynomial_mul (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) (A R : Mat S n) :
    MvPolynomial.eval (fun s => R s.1 s.2) (pw fun c => ev (w c) (plus A 1))
      = MvPolynomial.eval (fun s => (A * R) s.1 s.2) (pw w) := by
  simp only [eval_tensorPolynomial, ev_mul, plus_mul, mul_one]

theorem exists_line (L : Submodule S ((Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1))) :
    ∃ (T : Type) (_ : Fintype T) (d : T → ℕ) (e : ∀ t, Ten S (Fin (d t)) n), (∃ t, e t ≠ 0) ∧
      ∀ (S' : Type) [Field S'] (f : S →+* S'),
        let L' := Submodule.span S' ((fun (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1))
          c i => f (w c i)) '' L)
        let e' : ∀ t, Ten S' (Fin (d t)) n := fun t i => f (e t i)
        (∀ R : Mat S' n, (∀ w ∈ L', (fun c => ev (w c) (plus R 1)) ∈ L') →
          ∃ c : S', ∀ t, ev (e' t) R = c • e' t) ∧
        (∀ (R : Mat S' n) (c : S'), c ≠ 0 → (∀ t, ev (e' t) R = c • e' t) →
          ∀ w ∈ L', (fun c => ev (w c) (plus R 1)) ∈ L') ∧
        ∀ (X : Mat S' n) (c : S'), (∀ t, der X (e' t) = c • e' t) →
          ∀ w ∈ L', (fun c => der (plus X 0) (w c)) ∈ L' := by
  classical
  let q := (Fintype.equivFin ((Fin δ → Fin (n + 1)) × (Fin δ → Fin (n + 1)))).symm
  let b := Module.finBasis S L
  let r := Module.finrank S L
  let Φ := fun (F : Type) [Field F] =>
    (LinearEquiv.curry F F (Fin δ → Fin (n + 1)) (Fin δ → Fin (n + 1))).symm.trans
      (LinearEquiv.funCongrLeft F F q)
  have hΦ : ∀ (F : Type) [Field F] w, Φ F w = fun a => w (q a).1 (q a).2 := fun _ _ _ => rfl
  let p : Fin r → Fin _ → S := fun a => Φ S (b a)
  have hp : LinearIndependent S p :=
    (b.linearIndependent.map' L.subtype L.ker_subtype).map' (Φ S).toLinearMap (Φ S).ker
  let D : Ten S (Fin r) _ := fun i => (of fun a c => p a (i c)).det
  obtain ⟨K₀, hK₀⟩ : ∃ K, D K ≠ 0 := Function.ne_iff.1 (pluecker p hp).1
  let κ := fun u : Fin r × Fin δ → Bool => (Fintype.equivFin {x // u x = true}).symm
  have sur : ∀ K : Fin r → Fin _, ∃ c u i, productMultiIndex q c (extendedMultiIndex u (κ u) i) = K := fun K => by
    obtain ⟨i, hi⟩ := exists_extendedMultiIndex_eq (fun x => decide ((q (K x.1)).2 x.2 ≠ Fin.last n)) (κ _)
      (fun x => (q (K x.1)).2 x.2) (by simp)
    exact ⟨_, _, i, by rw [hi]; exact productMultiIndex_of_equiv_components q K⟩
  refine ⟨(Fin r → Fin δ → Fin (n + 1)) × (Fin r × Fin δ → Bool), inferInstance,
    fun t => Fintype.card {x // t.2 x = true},
    fun t i => D (productMultiIndex q t.1 (extendedMultiIndex t.2 (κ t.2) i)), ?_, fun S' _ f => ?_⟩
  · obtain ⟨c, u, i, e⟩ := sur K₀
    exact ⟨(c, u), fun h => hK₀ (e ▸ congrFun h i)⟩
  intro L' e'
  let p' : Fin r → Fin _ → S' := fun a x => f (p a x)
  let D' : Ten S' (Fin r) _ := fun i => (of fun a c => p' a (i c)).det
  have hD : ∀ K, f (D K) = D' K := fun K => RingHom.map_det f _
  have hp' : LinearIndependent S' p' := by
    have : D' K₀ ≠ 0 := hD K₀ ▸ (map_ne_zero f).2 hK₀
    exact LinearIndependent.of_comp (LinearMap.funLeft S' S' K₀)
      (linearIndependent_rows_of_det_ne_zero this)
  have he : ∀ t, e' t = fun i => D' (productMultiIndex q t.1 (extendedMultiIndex t.2 (κ t.2) i)) := fun t =>
    funext fun i => hD _
  have hL : L' = (Submodule.span S' (Set.range p')).comap (Φ S').toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      have e : w = ∑ a, b.repr ⟨w, hw⟩ a • (b a).1 := by
        exact (congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)).symm.trans (Submodule.coe_sum _ _ _)
      have : Φ S' (fun c i => f (w c i)) = ∑ a, f (b.repr ⟨w, hw⟩ a) • p' a := by
        funext x
        have e2 := congrFun (congrFun e (q x).1) (q x).2
        show f (w (q x).1 (q x).2) = _
        rw [e2]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
        rfl
      show Φ S' _ ∈ Submodule.span S' (Set.range p')
      rw [this]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · have : Submodule.span S' (Set.range p') ≤ L'.map (Φ S').toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨_, (b a).2, rfl⟩, rfl⟩
      intro w hw
      obtain ⟨w', h1, h2⟩ := this hw
      exact (Φ S').injective h2 ▸ h1
  have mem : ∀ w, w ∈ L' ↔ (fun a => w (q a).1 (q a).2) ∈ Submodule.span S' (Set.range p') :=
    fun w => by rw [hL]; rfl
  obtain ⟨-, k1, k2, k3⟩ := pluecker p' hp'
  refine ⟨fun R h => ?_, fun R c hc h w hw => ?_, fun X c h w hw => ?_⟩
  · obtain ⟨B, b1, b2⟩ := exists_matrix_ev_productMultiIndex (r := r) q (plus R 1)
    obtain ⟨c, hc⟩ := k1 B fun v hv => by
      obtain ⟨w, rfl⟩ := (Φ S').surjective v
      rw [hΦ, b1]
      exact (mem _).1 (h w ((mem _).2 hv))
    refine ⟨c, fun t => funext fun i => ?_⟩
    rw [he]
    exact (ev_comp_extendedMultiIndex t.2 (κ t.2) (plus R 1) R (by simp) (by simp) (by simp) (by simp)
      (fun I => D' (productMultiIndex q t.1 I)) i).trans ((b2 D' _ _).trans (congrFun hc _))
  · obtain ⟨B, b1, b2⟩ := exists_matrix_ev_productMultiIndex (r := r) q (plus R 1)
    rw [mem, ← b1]
    refine k2 B c hc (funext fun K => ?_) _ ((mem _).1 hw)
    obtain ⟨a, u, i, rfl⟩ := sur K
    have := congrFun (h (a, u)) i
    rw [he] at this
    exact ((ev_comp_extendedMultiIndex u (κ u) (plus R 1) R (by simp) (by simp) (by simp) (by simp)
      (fun I => D' (productMultiIndex q a I)) i).trans (b2 D' _ _)).symm.trans this
  · obtain ⟨B, b1, b2⟩ := exists_matrix_der_productMultiIndex (r := r) q (plus X 0)
    rw [mem, ← b1]
    refine k3 B c (funext fun K => ?_) _ ((mem _).1 hw)
    obtain ⟨a, u, i, rfl⟩ := sur K
    have := congrFun (h (a, u)) i
    rw [he] at this
    exact ((der_comp_extendedMultiIndex u (κ u) (plus X 0) X (by simp)
      (fun a => by induction a using Fin.lastCases <;> simp) (by simp)
      (fun I => D' (productMultiIndex q a I)) i).trans (b2 D' _ _)).symm.trans this

end MumfordTateTateForms
