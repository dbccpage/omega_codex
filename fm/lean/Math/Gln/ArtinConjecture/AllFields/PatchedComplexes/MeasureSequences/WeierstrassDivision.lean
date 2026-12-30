import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.WeierstrassPreparation.Polynomial
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences.WeierstrassDivision₂
open ArtinSoluble Iwasawa IsLocalRing Polynomial EisensteinLadder.WeierstrassPreparation₂
variable {A B R Ω Q : Type} [CommRing A] [CommRing B] [CommRing R] [CommRing Ω] [CommGroup Q] [Fintype Q] {k : ℕ}

structure Div (ev : B[X] →+* Ω) (W : B[X]) : Prop where
  monic : W.Monic
  ex : ∀ a, ∃ P q, ev P + q * ev W = a
  zero : ∀ (P : B[X]) q, P.degree < W.natDegree → ev P + q * ev W = 0 → P = 0 ∧ q = 0

theorem div_series [CA.IsCNL B] (e : PowerSeries B ≃+* Ω) {f : B[X]} (h : f.IsDistinguishedAt (maximalIdeal B)) {ev : B[X] →+* Ω}
    (he : ∀ P, ev P = e (Polynomial.taylor 1 P : B[X])) : Div ev (f.comp (X - C 1)) := by
  have k (P : B[X]) : ev (P.comp (X - C 1)) = e P := by simp [he, taylor_apply, comp_assoc]
  refine ⟨h.monic.comp_X_sub_C 1, e.surjective.forall.2 fun a => ?_, fun P q lt z => ?_⟩
  · obtain ⟨P, q, rfl⟩ := series_div h a
    exact ⟨P.comp (X - C 1), e q, by rw [k, k, map_add, map_mul]⟩
  rw [k, he] at z
  rw [sub_eq_add_neg, ← C_neg, ← taylor_apply, natDegree_taylor] at lt
  simpa [and_comm] using h.isWeierstrassDivisorAt'.eq_zero_of_mul_eq (q := -e.symm q) (r := Polynomial.taylor 1 P)
    (by rw [← h.coe_natDegree_eq_order_map f 1 (by simp) (by simp)]; simpa) (e.injective (by
      rw [map_mul, map_neg, e.apply_symm_apply]; linear_combination -z))

theorem ev_mod (ev : B[X] →+* Ω) (P W q) : ev (P %ₘ W) + (ev (P /ₘ W) + q) * ev W = ev P + q * ev W := by
  rw [← congrArg ev (modByMonic_add_div P W), map_add, map_mul]; ring

theorem Div.lift [Nontrivial B] {ev : B[X] →+* Ω} {W} (h : Div ev W) (g : B[X] →+* R) (z : g W = 0) : ∃ Φ : Ω →+* R, ∀ P, Φ (ev P) = g P := by
  let π := Ideal.Quotient.mk (.span {ev W})
  have su : Function.Surjective (π.comp ev) := Ideal.Quotient.mk_surjective.forall.2 fun a => by obtain ⟨P, q, rfl⟩ := h.ex a; exact ⟨P, by simp [π]⟩
  have le : RingHom.ker (π.comp ev) ≤ RingHom.ker g := fun P k => by
    obtain ⟨q, e⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ (ev P)).1 k
    have := (h.zero _ _ ((degree_modByMonic_lt P h.monic).trans_le degree_le_natDegree) ((ev_mod ev P W (-q)).trans (by rw [e]; ring))).1
    rw [← modByMonic_add_div P W]; simp [this, z]
  exact ⟨((π.comp ev).liftOfSurjective su ⟨g, le⟩).comp π, (π.comp ev).liftOfSurjective_comp_apply su ⟨g, le⟩⟩

open Classical in
theorem coeff_coeff_monomial_single (i j : Q × Fin k) (a : A) : ((monomial j.2 (MonoidAlgebra.single j.1 a)).coeff i.2).coeff i.1 = if j = i then a else 0 := by
  by_cases h : j.2 = i.2 <;> simp [coeff_monomial, Fin.val_inj, Prod.ext_iff, h, Finsupp.single_apply]

section
variable [Nontrivial A] [Algebra A Ω] {ev : (MonoidAlgebra A Q)[X] →+* Ω} {W : (MonoidAlgebra A Q)[X]} {mn : Q → ℕ → Ω}
  (mon : ∀ j q a, ev (monomial j (.single q a)) = a • mn q j) (h : Div ev W)
include mon h

theorem Div.equiv (deg : W.natDegree = k) : ∃ e : ((Q × Fin k → A) × Ω) ≃ₗ[A] Ω, ∀ z, e z = ∑ i, z.1 i • mn i.1 i.2 + z.2 * ev W := by
  let pol (z : Q × Fin k → A) := ∑ i, monomial i.2 (MonoidAlgebra.single i.1 (z i))
  have lt (z) : (pol z).degree < k := mem_degreeLT.1 (sum_mem fun i _ => monomial_coe_mem_degreeLT i.2 _)
  have cf (z) (i : Q × Fin k) : ((pol z).coeff i.2).coeff i.1 = z i := by simp [pol, coeff_coeff_monomial_single]
  let L := (Fintype.linearCombination A fun i : Q × Fin k => mn i.1 i.2).coprod (LinearMap.mulRight A (ev W))
  have e (z) : L z = ev (pol z.1) + z.2 * ev W := by simp only [pol, map_sum, mon]; rfl
  refine ⟨.ofBijective L ⟨(injective_iff_map_eq_zero L).2 fun z k => ?_, fun a => ?_⟩, fun _ => rfl⟩
  · have := h.zero _ _ (by rw [deg]; exact lt _) ((e z).symm.trans k)
    exact Prod.ext (funext fun i => by rw [← cf z.1, this.1]; rfl) this.2
  obtain ⟨P, q, rfl⟩ := h.ex a
  have l := (degree_modByMonic_lt P h.monic).trans_le degree_le_natDegree
  refine ⟨(fun i => ((P %ₘ W).coeff i.2).coeff i.1, ev (P /ₘ W) + q), (e _).trans (.trans (congrArg (ev · + _) (Polynomial.ext fun j => ?_)) (ev_mod ev P W q))⟩
  obtain c | c := lt_or_ge j k
  · ext a; exact cf _ (a, ⟨j, c⟩)
  · rw [(degree_lt_iff_coeff_zero _ _).1 (lt _) j c, (degree_lt_iff_coeff_zero _ _).1 l j (deg ▸ c)]

theorem Div.bij (deg : W.natDegree = k) {t} (as : Associated (ev W) t) :
    Function.Bijective fun z : (Q × Fin k → A) × Ω => ∑ i, z.1 i • mn i.1 i.2 + z.2 * t := by
  obtain ⟨u, rfl⟩ := as
  obtain ⟨e, he⟩ := h.equiv mon deg
  convert e.bijective.comp (Function.bijective_id.prodMap u.mulRight_bijective) using 1
  funext z; simp [he]; ring

theorem Div.form [Nontrivial R] (x : A →+* R) {w : (MonoidAlgebra R Q)[X]} (m : w.Monic) (deg : w.natDegree = k) (dvd : w ∣ W.map (MonoidAlgebra.mapRingHom Q x))
    (rat : ∀ (P : (MonoidAlgebra A Q)[X]) j q, ∃ s a, IsUnit (x s) ∧ x a = x s * ((P.map (MonoidAlgebra.mapRingHom Q x) %ₘ w).coeff j).coeff q) (i : Q × Fin k) :
    ∃ (D : Type) (_ : CommRing D) (g : MonoidAlgebra R Q →+* D) (Φ : Ω →+* D), (∀ b, Φ (ev (C b)) = g (MonoidAlgebra.mapRingHom Q x b)) ∧ w.eval₂ g (Φ (ev X)) = 0 ∧
      ∃ (u : Rˣ) (Λ : Ω →ₗ[A] A), u * x (Λ (mn i.1 i.2)) = 1 ∧ (∀ j ≠ i, x (Λ (mn j.1 j.2)) = 0) ∧ u * x (Λ (mn 1 k)) = -(w.coeff i.2).coeff i.1 ∧
        ∀ a, Φ a = 0 → x (Λ a) = 0 := by
  classical
  obtain ⟨Φ, hΦ⟩ := h.lift ((AdjoinRoot.mk w).comp (mapRingHom (MonoidAlgebra.mapRingHom Q x))) (AdjoinRoot.mk_eq_zero.2 dvd)
  refine ⟨_, _, AdjoinRoot.of w, Φ, by simp [hΦ], by simp [hΦ], ?_⟩
  obtain ⟨φ, v, z⟩ : ∃ φ : Ω →+ R, (∀ P, φ (ev P) = ((P.map (MonoidAlgebra.mapRingHom Q x) %ₘ w).coeff i.2).coeff i.1) ∧ ∀ a, Φ a = 0 → φ a = 0 :=
    ⟨.mk' (fun a => ((AdjoinRoot.modByMonicHom m (Φ a)).coeff i.2).coeff i.1) (by simp), by simp [hΦ], fun a z => by simp [z]⟩
  have sm (a : A) (q j) : φ (a • mn q j) = x a * ((monomial j (.single q 1) %ₘ w).coeff i.2).coeff i.1 := by
    rw [← mon, v, show (monomial j (.single q a)).map (MonoidAlgebra.mapRingHom Q x) = MonoidAlgebra.single (1 : Q) (x a) • monomial j (.single q 1) by
      simp [smul_monomial], smul_modByMonic]; simp
  have one := sm 1
  simp only [one_smul, map_one, one_mul] at one
  obtain ⟨u, Λ, key⟩ : ∃ (u : Rˣ) (Λ : Ω →ₗ[A] A), ∀ a, x (Λ a) = u * φ a := by
    obtain ⟨e, he⟩ := h.equiv mon rfl
    choose s a u eq using fun j : Q × Fin W.natDegree => rat (monomial j.2 (.single j.1 1)) i.2 i.1
    refine ⟨∏ j, (u j).unit, (Fintype.linearCombination A fun j => (∏ l ∈ {j}ᶜ, s l) * a j) ∘ₗ .fst .. ∘ₗ e.symm.toLinearMap, e.surjective.forall.2 fun c => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, Fintype.linearCombination_apply]
    rw [he, map_add, z (c.2 * _) (by rw [map_mul, (hΦ W).trans (AdjoinRoot.mk_eq_zero.2 dvd), mul_zero]), add_zero, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sm, Fintype.prod_eq_prod_compl_mul j]; simp [eq]; ring
  have dw : w.degree = k := by rw [degree_eq_natDegree m.ne_zero, deg]
  have low (j : Q × Fin k) := one j.1 j.2
  simp only [fun (j : Fin k) a => (modByMonic_eq_self_iff m).2 ((degree_monomial_le j a).trans_lt (dw ▸ Nat.cast_lt.2 j.2)), coeff_coeff_monomial_single] at low
  refine ⟨u⁻¹, Λ, by simp [key, low], fun j ne => by simp [key, low, ne], ?_, fun a e => by simp [key, z a e]⟩
  rw [key, one, ← MonoidAlgebra.one_def, monomial_one_right_eq_X_pow, (div_modByMonic_unique (f := X ^ k) 1 (X ^ k - w) m
    ⟨by ring, (degree_sub_lt (by simp [dw]) (monic_X_pow k).ne_zero (by simp [m])).trans_eq (by simp [dw])⟩).2]
  simp [i.2.2.ne]
end

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

variable (A G p) in
theorem exists_coord [PComplete p A] : ∃ e : PowerSeries (Iwasawa A G) ≃+* Iwasawa A (G × Multiplicative ℤ_[p]),
    (∀ a, e (.C a) = push A (.inl _ _) a) ∧ e (.X + 1) = of A (1, .ofAdd 1) := by
  obtain ⟨c, hc⟩ : ∃ c : Multiplicative ℤ_[p] ≃ₜ* Multiplicative (Unit → ℤ_[p]), c.symm (.ofAdd (Pi.single () 1)) = .ofAdd 1 :=
    ⟨⟨(AddEquiv.funUnique Unit ℤ_[p]).symm.toMultiplicative, (Homeomorph.funUnique Unit ℤ_[p]).symm.continuous, (Homeomorph.funUnique Unit ℤ_[p]).continuous⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : PowerSeries (Iwasawa A G) ≃+* _, ∀ a, e.symm a = coords _ c (prodEquiv A G _ a) :=
    ⟨((prodEquiv A G _).toRingEquiv.trans (coords _ c).toRingEquiv).symm, fun _ => rfl⟩
  refine ⟨e, fun a => e.eq_symm_apply.1 ((he _).trans ?_).symm, e.eq_symm_apply.1 ((he _).trans ?_).symm⟩
  · exact (congrArg _ (prodEquiv_push_inl a)).trans (AlgEquiv.commutes _ a)
  · simp [← hc, PowerSeries.X, add_comm]

def qt (U : OpenSubgroup G) : G →ₜ* G ⧸ U.toSubgroup := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

variable (A p) in
theorem exists_ev [PComplete p A] [CA.IsCNL A] (U : OpenSubgroup G) : ∃ ev : (MonoidAlgebra A (G ⧸ U.toSubgroup))[X] →+* Iwasawa A ((G ⧸ U.toSubgroup) × Multiplicative ℤ_[p]),
    (∀ a, ev (C (proj U a)) = push A (.comp (.inl _ _) (qt U)) a) ∧ ev X = of A (1, .ofAdd 1) ∧
    (∀ j q a, ev (monomial j (.single q a)) = a • of A (q, Multiplicative.ofAdd (j : ℤ_[p]))) ∧
    ∀ {B : Type} [CommRing B] [CA.IsCNL B] (g : B →+* MonoidAlgebra A (G ⧸ U.toSubgroup)) {f : B[X]}, Function.Surjective g → f.IsDistinguishedAt (maximalIdeal B) → ∀ N, Div ev ((f.comp (X - C 1)).map g ^ (N + 1)) := by
  have : IsClosed (U.toSubgroup : Set G) := U.isClosed
  obtain ⟨j, bij, hj⟩ : ∃ j : MonoidAlgebra A (G ⧸ U.toSubgroup) →+* _, Function.Bijective j ∧ ∀ a, j (proj U a) = push A (qt U) a := by
    have k : RingHom.ker (proj (A := A) U) = RingHom.ker (push A (qt U)) := by
      rw [ker_proj, ker_push]; exact congrArg _ (Set.ext fun _ => (QuotientGroup.eq_one_iff _).symm)
    have h := (proj (A := A) U).toRingHom.liftOfSurjective_comp_apply (proj_surjective U) ⟨(push A (qt U)).toRingHom, k.le⟩
    exact ⟨_, ⟨(injective_iff_map_eq_zero _).2 ((proj_surjective U).forall.2 fun a z => k.ge ((h a).symm.trans z)),
      (push_surjective (φ := qt U) QuotientGroup.mk_surjective).forall.2 fun a => ⟨_, h a⟩⟩, h⟩
  obtain ⟨e, c, x⟩ := exists_coord A p (G ⧸ U.toSubgroup)
  obtain ⟨ev, he⟩ : ∃ ev : _ →+* _, ∀ P, ev P = e (PowerSeries.map j (Polynomial.taylor 1 P : (MonoidAlgebra A _)[X])) :=
    ⟨e.toRingHom.comp ((PowerSeries.map j).comp (coeToPowerSeries.ringHom.comp (compRingHom (X + C 1)))), fun _ => rfl⟩
  have eC (a) : ev (C (proj U a)) = push A (.comp (.inl _ _) (qt U)) a := by simp [he, c, hj, push_push]
  have eX : ev X = of A (1, .ofAdd 1) := by simp [he, ← x]
  refine ⟨ev, eC, eX, fun i => QuotientGroup.mk_surjective.forall.2 fun q a => ?_, fun g f su h N => ?_⟩
  · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eX, show MonoidAlgebra.single (q : G ⧸ U.toSubgroup) a = proj U (a • of A q) by simp, eC, map_smul, push_of,
      smul_mul_assoc, ← map_pow, ← map_mul]
    exact congrArg (a • of A ·) (by simp [← ofAdd_nsmul]; rfl)
  have := CA.isCNL_of_surjective_of_nontrivial g su
  have := IsLocalHom.of_surjective g su
  have d : (f.map g).IsDistinguishedAt (maximalIdeal _) := ⟨⟨fun l => by rw [coeff_map]; exact map_nonunit g _ (h.mem (l.trans_le natDegree_map_le))⟩, h.monic.map _⟩
  simpa [map_comp] using div_series (.trans (.ofBijective (PowerSeries.map j) ⟨PowerSeries.map_injective j bij.1, PowerSeries.map_surjective j bij.2⟩) e) (f := f.map g ^ (N + 1))
    (by induction N with | zero => simpa | succ k ih => rw [pow_succ]; exact ih.mul d) he

theorem ev_map {ev : B[X] →+* Ω} {g : A →+* B} {f u} (a : f = (ev.comp C).comp g) (b : u = ev X) (P : A[X]) : ev (P.map g) = P.eval₂ f u := by
  rw [a, b, ← eval₂_map, ← hom_eval₂, eval₂_C_X]

theorem exists_univ (O Γ : Type) [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (U : OpenSubgroup G) (γ : G →ₜ* Multiplicative ℤ_[p])
    (t : G →ₜ* (G ⧸ U.toSubgroup) × Multiplicative ℤ_[p]) (ht : ∀ g, t g = (qt U g, γ g)) :
    ∃ (ev : (MonoidAlgebra (Iwasawa O Γ) (G ⧸ U.toSubgroup))[X] →+* Iwasawa (Iwasawa O Γ) ((G ⧸ U.toSubgroup) × Multiplicative ℤ_[p])) (Z : Pt O ((Γ × G) × Multiplicative ℤ_[p]) _),
      (∀ j q a, ev (monomial j (.single q a)) = a • of (Iwasawa O Γ) (q, Multiplicative.ofAdd (j : ℤ_[p]))) ∧ Z.fst = (ev.comp C).comp ((Pt.univ O Γ).fin U) ∧ uu Z = ev X ∧
      Z.along γ = ((Pt.univ O Γ).germ G).map (push _ t).toRingHom ∧ ∀ {W : (Iwasawa O (Γ × G))[X]}, EisensteinLadder.WeierstrassPreparation₂.Dist W → ∀ N, Div ev (W.map ((Pt.univ O Γ).fin U) ^ (N + 1)) := by
  have : IsClosed (U.toSubgroup : Set G) := U.isClosed
  have : CA.IsCNL (Iwasawa O Γ) := {}
  have : CA.IsCNL (Iwasawa O (Γ × G)) := {}
  obtain ⟨ev, c, x, mon, dv⟩ := exists_ev (Iwasawa O Γ) p U
  refine ⟨ev, ((Pt.univ O Γ).germ _).pull (.prod (.comp (.fst Γ G) (.fst _ _)) (.prodMap ((qt U).comp (.snd Γ G)) (.id _))), mon, ?_, ?_, ?_, ?_⟩
  · trans ((Pt.univ O Γ).germ G).map (push _ (.comp (.inl _ _) (qt U))).toRingHom
    · rw [Pt.germ_push, Pt.fst, Pt.pull_pull]; rfl
    · exact RingHom.ext fun _ => (c _).symm
  · simp [uu, Pt.pull_apply, Pt.germ_of, x]
  · rw [Pt.germ_push, Pt.along, Pt.pull_pull]; exact congrArg _ (ContinuousMonoidHom.ext fun _ => Prod.ext rfl (ht _).symm)
  rintro _ ⟨f, h, rfl⟩
  exact dv ((Pt.univ O Γ).fin U) ((proj_surjective U).forall.2 fun a => ⟨(prodEquiv O Γ G).symm a, by simp [Pt.fin, Pt.map_apply, Pt.germ_apply, Pt.univ]⟩) h
end ArtinAllFields.CyclicPatchedModules.MeasureSequences.WeierstrassDivision₂
