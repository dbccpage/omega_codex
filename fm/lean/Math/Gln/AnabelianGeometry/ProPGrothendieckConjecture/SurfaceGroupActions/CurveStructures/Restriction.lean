import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ArithmeticGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open Filter MvPolynomial AbsoluteGrothendieck IntermediateField Classical ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SenTheoryCharts
theorem curveRestriction_I1 : I1 := fun p _ Y T T' _ _ G _ _ r h ω ω' ρ F hh hL hL' e e' => by
  have z1 := (allTowerFirstProperty_holds _ _ T G r h ω ρ F hh hL).1
  have z2 := (allTowerFirstProperty_holds _ _ T' G r h ω' ρ F hh hL').1
  obtain ⟨φ, h1, s1⟩ := is1_gen e
  obtain ⟨ψ, h2, s2⟩ := is1_gen e'
  obtain ⟨θ, hθ⟩ := is1_frac φ ψ (fun p => by
    rw [Subtype.ext_iff, Subtype.ext_iff, h1, h2]
    refine (is1_rel (placesConstantsAndValues_of_allTower T allTowerSecondProperty_holds) hh hL.1 p).trans (Iff.trans ?_ (is1_rel (placesConstantsAndValues_of_allTower T' allTowerSecondProperty_holds) hh hL'.1 _).symm)
    exact forall_congr' fun y => imp_congr ((Set.ext_iff.1 z1 y).symm.trans (Set.ext_iff.1 z2 _)) Iff.rfl) s1 s2
  have hθ' : ∀ p, (θ (φ p)).1 = aeval (fun x => ω' x.1 / ω' x.2) p := fun p => by rw [hθ, h2]
  let Rl : T.KK → T'.KK → Prop := fun x x' => ∃ z : fx (Qb p) T.af r.ker, z.1 = x ∧ (θ z).1 = x'
  have rc : ∀ c, Rl (algebraMap (Qb p) _ c) (algebraMap (Qb p) _ c) := fun c => ⟨φ (C c), by simp [h1], by simp [hθ']⟩
  have rx : ∀ i j, Rl (ω i / ω j) (ω' i / ω' j) := fun i j => ⟨φ (X (i, j)), by simp [h1], by simp [hθ']⟩
  have ra : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (a + b) (a' + b') := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a + b, rfl, by rw [map_add]; rfl⟩
  have rm : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (a * b) (a' * b') := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, by rw [map_mul]; rfl⟩
  have rd : ∀ {a a' b b'}, Rl a a' → Rl b b' → Rl (a / b) (a' / b') := by
    rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a / b, rfl, by rw [map_div₀]; rfl⟩
  have ru : ∀ {a a'} (z : fx (Qb p) T.af r.ker), Rl a a' → z.1 = a → (θ z).1 = a' := by
    rintro _ _ z ⟨a, rfl, rfl⟩ h3; rw [Subtype.ext h3]
  refine ⟨{ θ with commutes' := fun c => Subtype.ext (ru _ (rc c) rfl) }, fun q y z hz => ru z ?_ hz⟩
  show Rl _ (T'.af q (θ y))
  have r1 : ∀ i j, Rl (T.af q (ω i) / ω j) (T'.af q (ω' i) / ω' j) := fun i j => by
    rw [hL.2.1, hL'.2.1, Finset.sum_div, Finset.sum_div]
    induction (Finset.univ : Finset (Fin h)) using Finset.induction_on with
    | empty => simpa using rc 0
    | insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl, Algebra.smul_def, Algebra.smul_def, mul_div_assoc, mul_div_assoc]
      exact ra (rm (rc _) (rx l j)) ih
  have r2 : ∀ p, Rl (T.af q (φ p)) (T'.af q (θ (φ p))) := fun p => by
    rw [h1, hθ']
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C, aeval_C, T.lin.1, T'.lin.1]; exact rc c
    | add p p' hp hp' => simp only [map_add]; exact ra hp hp'
    | mul_X p x hp =>
      simp only [map_mul, aeval_X, map_div₀]
      have := rd (r1 x.1 x.1) (r1 x.2 x.1)
      rw [div_div_div_cancel_right₀ (hL.1.ne_zero _), div_div_div_cancel_right₀ (hL'.1.ne_zero _)] at this
      exact rm hp this
  obtain ⟨a, b, rfl⟩ := s1 y
  have := rd (r2 a) (r2 b)
  rw [← map_div₀, ← map_div₀] at this
  rw [map_div₀ θ]
  exact this
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {T T' : BranchedGaloisCover k Q}
theorem fixedField_equivariance_symm {M : Subgroup Q} {θ} (h : L2 T T' M θ) (hM : M.Normal) : L2 T' T M θ.symm := fun q y z e => by
  have := h q (θ.symm y) ⟨_, af_apply_mem_fx_of_normal T hM q (θ.symm y).2⟩ rfl
  rw [θ.apply_symm_apply, ← e] at this
  exact (congrArg Subtype.val (θ.symm_apply_eq.2 (Subtype.ext this).symm) :)
theorem equivariant_map_mem_fixedField {M V : Subgroup Q} {θ} (h : L2 T T' M θ) (w : fx k T.af M) (m : w.1 ∈ fx k T.af V) : (θ w).1 ∈ fx k T'.af V :=
  (tower_mem_fixedField_iff T' V _).2 fun d hd => (h d w w ((tower_mem_fixedField_iff T V _).1 m d hd).symm).symm
theorem fixedField_algEquiv_const {M : Subgroup Q} (θ : fx k T.af M ≃ₐ[k] fx k T'.af M) (c : k) (z : fx k T.af M) (e : z.1 = algebraMap k _ c) : (θ z).1 = algebraMap k _ c := by
  rw [show z = algebraMap k _ c from Subtype.ext e, θ.commutes]; rfl
theorem exists_ringEquiv_restrict_subfield {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] {A B : IntermediateField k L} {A' B' : IntermediateField k L'} (hi : A ≤ B) (hi' : A' ≤ B')
    (θ : B ≃ₐ[k] B') (h : ∀ w, (θ w).1 ∈ A' ↔ w.1 ∈ A) : ∃ η : A ≃+* A', ∀ z : A, (η z).1 = (θ ⟨z.1, hi z.2⟩).1 := by
  let ψ : A →+* A' := ((B'.val.toRingHom.comp θ.toRingEquiv.toRingHom).comp (inclusion hi).toRingHom).codRestrict A' fun z => (h ⟨z.1, hi z.2⟩).2 z.2
  have hψ : ∀ z, (ψ z).1 = (θ ⟨z.1, hi z.2⟩).1 := fun _ => rfl
  have hs : Function.Surjective ψ := fun y => by
    obtain ⟨w, hw⟩ := θ.surjective ⟨y.1, hi' y.2⟩
    exact ⟨⟨w.1, (h w).1 (by rw [hw]; exact y.2)⟩, Subtype.ext (by rw [hψ, hw])⟩
  exact ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hs⟩, hψ⟩
theorem equivariant_map_mem_fixedField_iff {M V : Subgroup Q} {θ} (h : L2 T T' M θ) (hM : M.Normal) (w : fx k T.af M) : (θ w).1 ∈ fx k T'.af V ↔ w.1 ∈ fx k T.af V :=
  ⟨fun m => θ.symm_apply_apply w ▸ equivariant_map_mem_fixedField (fixedField_equivariance_symm h hM) (θ w) m, equivariant_map_mem_fixedField h w⟩
theorem exists_ringEquiv_restrict_fixedField {M V : Subgroup Q} {θ} (h : L2 T T' M θ) (hM : M.Normal) (hl : M ≤ V) :
    ∃ η : fx k T.af V ≃+* fx k T'.af V, ∀ z : fx k T.af V, (η z).1 = (θ ⟨z.1, one_le T hl z.2⟩).1 := exists_ringEquiv_restrict_subfield (one_le T hl) (one_le T' hl) θ (equivariant_map_mem_fixedField_iff h hM)
end
theorem curveRestriction_I2 : I2 := by
  intro p _ Y T T' hT _ G _ r hr hθ
  have hS : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  let W : ℕ → OpenSubgroup Y.Q := fun l => ⟨(r l).ker, (hr.1 l).2⟩
  obtain ⟨l₀, h₀⟩ := eventually_atTop.1 hθ
  choose θ h1 using fun l => h₀ (l + l₀) (Nat.le_add_left _ _)
  have cf : ∀ N : OpenSubgroup Y.Q, ∀ᶠ l in atTop, (r (l + l₀)).ker ≤ N := fun N => (tendsto_add_atTop_nat l₀).eventually (hr.2 N)
  have h2 : ∀ N : OpenSubgroup Y.Q, ∀ᶠ l in atTop, ∀ᶠ m in atTop, ∀ (z : fx _ T.af (r (l + l₀)).ker) (y : fx _ T.af (r (m + l₀)).ker),
      z.1 ∈ fx _ T.af N → y.1 = z.1 → (θ m y).1 = (θ l z).1 := fun N => by
    obtain ⟨N', hN⟩ := allTowerLevelOne_holds p _ Y.Q _ _ hS ⟨RingHom.id _⟩ T hT N
    filter_upwards [cf N'] with l e2
    filter_upwards [cf (W (l + l₀))] with m e4 z y hz hy
    obtain ⟨η, hη'⟩ := exists_ringEquiv_restrict_fixedField (h1 m) inferInstance e4
    have := hN ⟨W (l + l₀), (inferInstance : (r _).ker.Normal)⟩ e2 (η.trans (θ l).symm.toRingEquiv)
      ⟨fun c => (θ l).symm_apply_eq.2 (Subtype.ext ((hη' _).trans ((fixedField_algEquiv_const (θ m) c _ rfl).trans (fixedField_algEquiv_const (θ l) c _ rfl).symm))),
        fun q u v e => fixedField_equivariance_symm (h1 l) inferInstance q (η u) (η v) (by rw [hη', hη']; exact h1 m q _ _ e)⟩ z hz
    have e5 : η z = θ l z := ((θ l).symm_apply_eq).1 this
    rw [← e5, hη']
    exact congrArg (fun w => (θ m w).1) (Subtype.ext hy)
  have h3 : ∀ (T : BranchedGaloisCover (Qb p) Y.Q) z, ∀ᶠ m in atTop, z ∈ fx _ T.af (r (m + l₀)).ker := fun T z => by
    obtain ⟨N, hN⟩ := one_lev T z
    exact (cf N).mono fun m h => one_le T h hN
  have h4 : ∀ z, ∃ w, ∀ᶠ m in atTop, ∀ h, (θ m ⟨z, h⟩).1 = w := fun z => by
    obtain ⟨N, hN⟩ := one_lev T z
    obtain ⟨l, e1, e2⟩ := ((h2 N).and (h3 T z)).exists
    exact ⟨_, e1.mono fun m e h => e ⟨z, e2⟩ ⟨z, h⟩ hN rfl⟩
  choose t ht using h4
  have h5 : ∀ x y z, ∃ m hx hy, (θ m ⟨x, hx⟩).1 = t x ∧ (θ m ⟨y, hy⟩).1 = t y ∧ ∀ h, (θ m ⟨z, h⟩).1 = t z := fun x y z => by
    obtain ⟨m, e2, e3, e4, e5, e6⟩ := ((h3 T x).and ((h3 T y).and ((ht x).and ((ht y).and (ht z))))).exists
    exact ⟨m, e2, e3, e4 _, e5 _, e6⟩
  have hc : ∀ c, t (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ c := fun c => by
    obtain ⟨m, hx, -, e1, -⟩ := h5 (algebraMap (Qb p) _ c) 0 0
    exact e1.symm.trans (congrArg Subtype.val ((θ m).commutes c))
  let τ : T.KK →ₐ[Qb p] T'.KK :=
    { toFun := t
      map_one' := by simpa using hc 1
      map_zero' := by simpa using hc 0
      map_mul' := fun x y => by
        obtain ⟨m, hx, hy, e1, e2, e3⟩ := h5 x y (x * y)
        rw [← e1, ← e2, ← e3 (mul_mem hx hy)]
        exact congrArg Subtype.val (map_mul (θ m) ⟨x, hx⟩ ⟨y, hy⟩)
      map_add' := fun x y => by
        obtain ⟨m, hx, hy, e1, e2, e3⟩ := h5 x y (x + y)
        rw [← e1, ← e2, ← e3 (add_mem hx hy)]
        exact congrArg Subtype.val (map_add (θ m) ⟨x, hx⟩ ⟨y, hy⟩)
      commutes' := hc }
  have hs : Function.Surjective τ := fun y => by
    obtain ⟨l0, h0⟩ := (h3 T' y).exists
    obtain ⟨l, e2, e3⟩ := ((h2 (W (l0 + l₀))).and (h3 T' y)).exists
    obtain ⟨m, e4, e5, e6⟩ := (e2.and ((h3 T ((θ l).symm ⟨y, e3⟩).1).and (ht ((θ l).symm ⟨y, e3⟩).1))).exists
    exact ⟨_, (e6 e5).symm.trans ((e4 _ ⟨_, e5⟩ (equivariant_map_mem_fixedField (fixedField_equivariance_symm (h1 l) inferInstance) ⟨y, e3⟩ h0) rfl).trans (congrArg Subtype.val ((θ l).apply_symm_apply _)))⟩
  refine ⟨AlgEquiv.ofBijective τ ⟨τ.injective, hs⟩, fun d z => ?_⟩
  obtain ⟨m, hx, hy, e1, e2, -⟩ := h5 z (T.af d z) 0
  show t _ = T'.af _ (t z)
  rw [← e1, ← e2]
  exact h1 m d _ _ rfl
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
