import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.RootsPrimeToP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Leaf

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Matrix Module Filter PowerSeries
section
variable {Λ K G : Type} [CommRing Λ] [Field K] [Group G] {r : ℕ}
theorem exists_monoidHom_map_eq_smul {a : G → Matrix (Fin r) (Fin r) Λ} {d : Λ} (am : ∀ g g', a g * a g' = d • a (g * g')) (a1 : a 1 = d • 1) (φ : Λ →+* K) (n : φ d ≠ 0) :
    ∃ ρ : G →* Matrix (Fin r) (Fin r) K, ∀ g, (a g).map φ = φ d • ρ g :=
  ⟨⟨⟨fun g => (φ d)⁻¹ • (a g).map φ, by simp [a1, matrix_map_smul_ringHom, n]⟩, fun g g' => by
    show (φ d)⁻¹ • (a (g * g')).map φ = (φ d)⁻¹ • (a g).map φ * (φ d)⁻¹ • (a g').map φ
    rw [smul_mul_smul_comm, ← Matrix.map_mul, am, matrix_map_smul_ringHom, smul_smul, inv_mul_cancel_right₀ n]⟩, fun g => (smul_inv_smul₀ n _).symm⟩
theorem span_kroneckerAdjugate_mul_closed (ρ : G →* Matrix (Fin r) (Fin r) K) {b : G → Matrix (Fin r) (Fin r) K} {c : K} (n : c ≠ 0) (h : ∀ g, b g = c • ρ g) {A} (e : A = Submodule.span K (Set.range fun g => beA (b g))) :
    (∀ g, beA (ρ g) ∈ A) ∧ 1 ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
  have k : ∀ g, beA (ρ g) ∈ A := fun g => (A.smul_mem_iff (mul_ne_zero n (pow_ne_zero (r - 1) n))).1 (by rw [← kroneckerAdjugate_smul, ← h, e]; exact Submodule.subset_span ⟨g, rfl⟩)
  refine ⟨k, by simpa [kroneckerAdjugate_one] using k 1, fun x u y v => (?_ : A * A ≤ A) (Submodule.mul_mem_mul u v)⟩
  conv_lhs => rw [e, Submodule.span_mul_span]
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
  simp only [← kroneckerAdjugate_mul, h, smul_mul_smul_comm, ← map_mul, kroneckerAdjugate_smul]
  exact A.smul_mem _ (k _)
end
variable {C G : Type} [Field C] [CharZero C] [Group G] {r m : ℕ} (K : DichotomyData C r)
theorem stable_lie_eq_top_of_not_scalar_on_leaf (b2 : B2) (o : Fin r) {a : G → Matrix (Fin r) (Fin r) K.Λ} {d : K.Λ} (am : ∀ g g', a g * a g' = d • a (g * g')) (a1 : a 1 = d • 1)
    (pm : ∀ (f : G →* Equiv.Perm (Fin r)) g, f g ^ m = 1) (L : Submodule K.F (Matrix (Fin r) (Fin r) K.F)) (sa : K.IsEventuallyStableMatrixSpace L) (l1 : 1 ∈ L) (lb : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (lc : ∀ g, ∀ x ∈ L, (a g).map (algebraMap _ K.F) * x * (a g⁻¹).map (algebraMap _ K.F) ∈ L) {ζ γ P z} (le : K.IsLineWithRows ζ γ P z) (d0 : K.ev ζ d ≠ 0)
    (so : Submodule.span C (Set.range fun g : Subgroup.closure (Set.range fun g : G => g ^ m) => (a g).map (K.ev ζ)) = ⊤)
    {b : Matrix (Fin r) (Fin r) K.Λ} (hb : b.map (algebraMap _ K.F) ∈ L) {k l} (nb : K.ev ζ ((b - b o o • 1) k l) ≠ 0) : L = ⊤ := by
  obtain ⟨E, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : Algebra C⟦X⟧ E), IsFractionRing C⟦X⟧ E := ⟨FractionRing C⟦X⟧, _, _, inferInstance⟩
  let ι := algebraMap C⟦X⟧ E
  have inj := IsFractionRing.injective C⟦X⟧ E
  have : CharZero E := charZero_of_injective_ringHom (ι.comp (algebraMap C _)).injective
  let φ : K.Λ →+* E := ι.comp γ.toRingHom
  have nz : ∀ f, K.ev ζ f ≠ 0 → φ f ≠ 0 := fun f h e => h (by rw [← le.at0.1, show γ f = 0 from (map_eq_zero_iff _ inj).1 e, map_zero])
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_map_eq_smul am a1 φ (nz d d0)
  have D0 : (ι.mapMatrix P).det ≠ 0 := by rw [← ι.map_det]; exact (map_ne_zero_iff _ inj).2 le.det
  obtain ⟨U, hU⟩ := (isUnit_iff_isUnit_det _).2 D0.isUnit
  let T := MulSemiringAction.toAlgEquiv E (Matrix (Fin r) (Fin r) E) (ConjAct.toConjAct U)
  have hT : ∀ x : Matrix _ _ K.Λ, (P * x.map γ * P.adjugate).map ι = U.1.det • T (x.map φ) := fun x => by
    show ι.mapMatrix _ = _ • (U.1 * _ * U⁻¹.1)
    rw [map_mul, map_mul, ι.map_adjugate, ← hU, ← mul_smul_comm, ← U.mul_inv_cancel_right (adjugate _), adjugate_mul, smul_mul_assoc, one_mul]
    rfl
  rw [← hU] at D0
  clear_value T
  let I := {x : Matrix (Fin r) (Fin r) K.Λ // x.map (algebraMap _ K.F) ∈ L}
  let M := Submodule.span E (Set.range fun x : I => T (x.1.map φ))
  have gen : ∀ x : Matrix _ _ K.Λ, x.map (algebraMap _ K.F) ∈ L → T (x.map φ) ∈ M := fun x h => Submodule.subset_span ⟨⟨x, h⟩, rfl⟩
  have ind : ∀ f : Matrix _ _ E →ₗ[E] Matrix _ _ E, (∀ x : I, f (T (x.1.map φ)) ∈ M) → ∀ y ∈ M, f y ∈ M := fun f h =>
    (Submodule.span_le (p := M.comap f)).2 (Set.range_subset_iff.2 h)
  have up : ∀ {J : Type} (v : J → Matrix _ _ E), Submodule.span E (Set.range fun j => T (v j)) = ⊤ ↔ Submodule.span E (Set.range v) = ⊤ := fun v => by
    rw [← Submodule.map_eq_top_iff (e := T.toLinearEquiv) (p := Submodule.span E (Set.range v)), Submodule.map_span, ← Set.range_comp]
    rfl
  have c1 : ∀ x ∈ M, ∀ y ∈ M, x * y - y * x ∈ M := fun x u => ind (LinearMap.mulLeft E x - LinearMap.mulRight E x) fun y =>
    ind (LinearMap.mulRight E (T (y.1.map φ)) - LinearMap.mulLeft E (T (y.1.map φ))) (fun x => by
      simpa [Matrix.map_sub, Matrix.map_mul] using gen (x.1 * y.1 - y.1 * x.1) (by simpa [Matrix.map_sub, Matrix.map_mul] using lb _ x.2 _ y.2)) x u
  have c2 : ∀ g, ∀ x ∈ M, T (ρ g) * x * T (ρ g⁻¹) ∈ M := fun g => ind ((LinearMap.mulRight E (T (ρ g⁻¹))).comp (LinearMap.mulLeft E (T (ρ g)))) fun x => by
    have := gen (a g * x.1 * a g⁻¹) (by simpa [Matrix.map_mul] using lc g _ x.2)
    simpa [Matrix.map_mul, hρ, M.smul_mem_iff (nz d d0)] using this
  have c3 : ∀ i j, i ≠ j → ∀ x ∈ M, single i j (x i j) ∈ M := fun i j n => ind ((singleLinearMap E i j).comp (entryLinearMap E E i j)) fun x => by
    obtain ⟨c, c0, h⟩ := le.sa L sa _ rfl _ ⟨x.1, x.2, rfl⟩ i j n
    have := Submodule.span_induction (p := fun w _ => w.map ι ∈ M) (by rintro _ ⟨w, e, rfl⟩; rw [hT]; exact M.smul_mem _ (gen w e)) (by simp)
      (fun u v _ _ s t => by rw [Matrix.map_add _ (map_add _)]; exact add_mem s t) (fun t u _ s => by rw [matrix_map_smul_ringHom]; exact M.smul_mem _ s) h
    rw [map_single, map_mul, show ι ((P * x.1.map γ * P.adjugate) i j) = _ from congrFun (congrFun (hT x.1) i) j, Matrix.smul_apply, ← smul_eq_mul, ← smul_single, ← smul_single,
      M.smul_mem_iff ((map_ne_zero_iff _ inj).2 c0), M.smul_mem_iff D0] at this
    exact this
  obtain ⟨ρ', q⟩ : ∃ ρ' : G →* Matrix (Fin r) (Fin r) E, ∀ g, T (ρ g) = ρ' g := ⟨T.toMonoidHom.comp ρ, fun _ => rfl⟩
  simp only [q] at c2
  have c4 : Submodule.span E (ρ' '' Subgroup.closure (Set.range fun g : G => g ^ m)) = ⊤ := by
    have := span_generic_eq_top_of_span_specialization_eq_top E (constantCoeff (R := C)) (fun g : Subgroup.closure (Set.range fun g : G => g ^ m) => (a g).map γ) (by
      convert so using 4
      ext; exact (coeff_zero_eq_constantCoeff_apply _).symm.trans (le.at0.1 _))
    refine eq_top_iff.2 (((up _).2 this).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨g, rfl⟩
    show T ((a g).map φ) ∈ _
    rw [hρ, map_smul, q]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, g.2, rfl⟩)
  rcases b2 E G r m ρ' M (fun x u => ⟨c1 x u, fun g => c2 g x u, fun i j n => c3 i j n x u⟩) pm c4 with h | h
  · obtain ⟨c, e⟩ := h _ (gen b hb)
    replace e : b.map φ = c • 1 := T.injective (by rw [e, map_smul, map_one])
    refine (nz _ nb ?_).elim
    have := fun i j => show φ (b i j) = c * (1 : Matrix _ _ E) i j from congrFun (congrFun e i) j
    simp [this, Matrix.one_apply, apply_ite φ]
  · have m1 : 1 ∈ M := by simpa using gen 1 (by simpa using l1)
    have : M = ⊤ := eq_top_iff.2 fun x _ => by
      simpa using add_mem (h (x - (x.trace / r) • 1) (by simp [o.pos.ne'])) (M.smul_mem (x.trace / r) m1)
    exact eq_top_iff.2 ((span_generic_eq_top_of_span_specialization_eq_top K.F φ (fun x : I => x.1) ((up _).1 this)).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => x.2)))
theorem conjugation_dichotomy (b2 : B2) (ok : K.Ok) (o : Fin r) {a : G → Matrix (Fin r) (Fin r) K.Λ} {d : K.Λ} (d0 : d ≠ 0) (am : ∀ g g', a g * a g' = d • a (g * g')) (a1 : a 1 = d • 1)
    (pm : ∀ (f : G →* Equiv.Perm (Fin r)) g, f g ^ m = 1)
    (st : ∀ᶠ e in K.𝓔, ∀ g, ∃ (g' : G) (c : K.F), (K.m e).1 * ((a g).map (algebraMap _ K.F)).map (K.σ e) * (K.m e)⁻¹.1 = c • (a g').map (algebraMap _ K.F))
    {δ : K.Λ} (δ0 : δ ≠ 0) (so : ∀ ζ, K.ev ζ δ ≠ 0 → Submodule.span C (Set.range fun g : Subgroup.closure (Set.range fun g : G => g ^ m) => (a g).map (K.ev ζ)) = ⊤) :
    ∃ δ ≠ 0, ∀ φ : K.Λ →+* C, φ δ ≠ 0 → (∀ x, bracketKroneckerMap C r x ∈ Submodule.span C (Set.range fun g => beA ((a g).map φ))) ∨
      ∀ i j, ∃ c : Matrix _ _ C, (∀ x, trace (c * bracketKroneckerMap C r x) = (x - x o o • 1) i j) ∧ ∀ g, trace (c * beA ((a g).map φ)) = 0 := by
  have inj := IsFractionRing.injective K.Λ K.F
  have d1 := (map_ne_zero_iff _ inj).2 d0
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_map_eq_smul am a1 _ d1
  obtain ⟨A, hA⟩ : ∃ A, A = Submodule.span K.F (Set.range fun g => beA ((a g).map (algebraMap _ K.F))) := ⟨_, rfl⟩
  obtain ⟨A1, -, A2⟩ := span_kroneckerAdjugate_mul_closed ρ d1 hρ hA
  by_cases sc : ∀ x, bracketKroneckerMap K.F r x ∈ A → x = x o o • 1
  · obtain ⟨δ, n, h⟩ := exists_trace_form_separating_off_hypersurface (F := K.F) (K := C) o (fun g => beA (a g)) (by simpa only [kroneckerAdjugate_map, ← hA] using sc)
    exact ⟨δ, n, fun φ k => .inr (by simpa only [kroneckerAdjugate_map] using h φ k)⟩
  obtain ⟨x, hx, nx⟩ : ∃ x, bracketKroneckerMap K.F r x ∈ A ∧ x ≠ x o o • 1 := by simpa using sc
  obtain ⟨s, b, s0, eb⟩ := c1_clear (Λ := K.Λ) x
  obtain ⟨k, l, nb⟩ : ∃ k l, (b - b o o • 1) k l ≠ 0 := by
    by_contra! n
    refine nx (smul_right_injective _ s0 ?_)
    have := congrArg (Matrix.map · (algebraMap _ K.F)) (sub_eq_zero.1 (Matrix.ext n : b - b o o • 1 = 0))
    simpa [matrix_map_smul_ringHom, eb, smul_smul, show algebraMap _ K.F (b o o) = _ from congrFun (congrFun eb o) o] using this
  obtain ⟨ε, ε0, hε⟩ := ok.le
  obtain ⟨ζ, hζ⟩ := not_forall.1 (mt (ok.inj _) (mul_ne_zero (mul_ne_zero (mul_ne_zero ε0 δ0) d0) nb))
  simp only [map_mul, mul_eq_zero, not_or] at hζ
  obtain ⟨γ, P, z, le, -⟩ := (hε ζ hζ.1.1.1).2 _ univ_mem
  have tp := stable_lie_eq_top_of_not_scalar_on_leaf K b2 o am a1 pm (A.comap (bracketKroneckerMap K.F r)) (st.mono fun e h x u => by
      have : ∀ y ∈ A, beA (K.m e).1 * y.map (K.σ e) * beA (K.m e)⁻¹.1 ∈ A := fun y v => by
        rw [hA] at v
        induction v using Submodule.span_induction with
        | zero => simp
        | add b c _ _ k l => rw [Matrix.map_add _ (map_add _), mul_add, add_mul]; exact add_mem k l
        | smul f b _ k =>
          rw [show (f • b).map (K.σ e) = _ from matrix_map_smul_ringHom (K.σ e).toRingHom f b, mul_smul_comm, smul_mul_assoc]
          exact A.smul_mem _ k
        | mem b k =>
          obtain ⟨g, rfl⟩ := k
          obtain ⟨g', c, k⟩ := h g
          rw [show (beA _).map (K.σ e) = beA (Matrix.map _ (K.σ e)) from kroneckerAdjugate_map (K.σ e).toRingHom _, ← kroneckerAdjugate_mul, ← kroneckerAdjugate_mul, k, hρ, kroneckerAdjugate_smul, kroneckerAdjugate_smul]
          exact A.smul_mem _ (A.smul_mem _ (A1 _))
      rw [Submodule.mem_comap, bracketKroneckerMap_conj (K.m e).mul_inv, show bracketKroneckerMap K.F r (x.map (K.σ e)) = _ from (bracketKroneckerMap_map (K.σ e).toRingHom x).symm]
      exact this _ u) (by simp [bracketKroneckerMap_apply]) (fun x u y v => by rw [Submodule.mem_comap, bracketKroneckerMap_commutator]; exact sub_mem (A2 _ u _ v) (A2 _ v _ u)) (fun g x u => by
      rw [hρ, hρ, smul_mul_assoc, smul_mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      rw [Submodule.mem_comap, bracketKroneckerMap_conj (by rw [← map_mul, mul_inv_cancel, map_one])]
      exact A2 _ (A2 _ (A1 _) _ u) _ (A1 _)) le hζ.1.2 (so ζ hζ.1.1.2) (eb ▸ Submodule.smul_mem _ s hx) hζ.2
  choose t t0 ht using fun q : Fin r × Fin r => exists_ne_zero_map_mem_span_specialization (F := K.F) (K := C) (fun g => beA (a g)) (bracketKroneckerMap K.Λ r (single q.1 q.2 1)) (by
    simp only [kroneckerAdjugate_map, bracketKroneckerMap_map, ← hA]; exact tp.ge trivial)
  refine ⟨∏ q, t q, Finset.prod_ne_zero_iff.2 fun q _ => t0 q, fun φ n => .inl fun y => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at n
  refine y.induction_on' (by simp) (fun u v a b => by rw [map_add]; exact add_mem a b) fun i j c => ?_
  rw [show single i j c = c • (single i j 1).map φ by simp, map_smul]
  exact Submodule.smul_mem _ _ (by simpa only [kroneckerAdjugate_map, bracketKroneckerMap_map] using ht (i, j) φ (n _ (Finset.mem_univ _)))
end ProPGrothendieck.HyperbolicCurves
