import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PairingWithVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.BasePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem two_le_finrank_riemannRoch_of_ord_ne_zero {D : FunctionFieldAdelesRiemannRoch.Dv k F} (h : 0 ≤ D) {u : F} (hu : ∀ P, -D P ≤ ord P u) (P : Place k F) (n : ord P u ≠ 0) : 2 ≤ dm k (LL D) := by
  have := riemannRochSpace_finiteDimensional D
  have l : RiemannRochSubspace₄ (0 : FunctionFieldAdelesRiemannRoch.Dv k F) < RiemannRochSubspace₄ D := (riemannRochSpace_mono₁₁ h).lt_of_ne fun e => by
    have := (mem_riemannRochSpace_iff₆ _ _).1 (e.ge ((mem_riemannRochSpace_iff₆ D u).2 (.inr hu)))
    rcases this with rfl | o
    · exact n (ord_zero P)
    · obtain ⟨c, rfl⟩ := const_of_regular (k := k) (f := u) (by simpa using o)
      exact n (ord_const P c)
  have := Submodule.finrank_lt_finrank_of_lt l
  rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at this
  omega

theorem exists_effective_of_finrank_riemannRoch_pos {D : FunctionFieldAdelesRiemannRoch.Dv k F} (h : 0 < dm k (LL D)) : ∃ f : F, f ≠ 0 ∧ 0 ≤ D + dv k f :=
  ((dim_riemannRoch_pos_iff D).1 h).imp fun f o => ⟨o.1, fun P => by
    have := o.2 P
    simp only [Finsupp.add_apply, principal_divisor_apply_eq_ord, Finsupp.zero_apply]
    omega⟩

theorem exists_eq_single_of_effective_degree_one {D : FunctionFieldAdelesRiemannRoch.Dv k F} (h : 0 ≤ D) (d : deg D = 1) : ∃ P, D = Finsupp.single P 1 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, D P ≠ 0 := by
    by_contra! o
    rw [show D = 0 from Finsupp.ext o, deg_zero] at d
    omega
  refine ⟨P, (eq_of_le_of_deg (fun R => ?_) (by rw [deg_single, d])).symm⟩
  have : 0 ≤ D R := h R
  rw [Finsupp.single_apply]
  split_ifs with c
  · subst c
    omega
  · exact this

theorem differentials_anti {D E : FunctionFieldAdelesRiemannRoch.Dv k F} (h : D ≤ E) : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor E ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D := fun _ m =>
  (mem_formSubspaceOfDivisor_iff _ _).2 (((mem_formSubspaceOfDivisor_iff _ _).1 m).imp_right fun o P => (h P).trans (o P))

theorem differentials_le_of_finrank_sub_degree_le {D E : FunctionFieldAdelesRiemannRoch.Dv k F} (h : D ≤ E) (l : (dm k (LL D) : ℤ) - deg D ≤ dm k (LL E) - deg E) : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor E := by
  have := finiteDimensional_WS D
  have a := riemann_roch₂ D
  have b := riemann_roch₂ E
  rw [dm_WW_eq_finrank_WS] at a b
  exact (Submodule.eq_of_le_of_finrank_le (differentials_anti h) (by omega)).ge

theorem zero_le_single_place (P : Place k F) : (0 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ Finsupp.single P 1 := Finsupp.single_nonneg.2 zero_le_one

section
variable {T : Set (Place k F)} (hT : T.Finite)
  (nh : ∀ P ∉ T, ∀ Q ∉ T, FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single Q 1) → P = Q)
include hT nh

theorem finrank_riemannRoch_le_one_of_degree_one {E : FunctionFieldAdelesRiemannRoch.Dv k F} (d : deg E = 1) : dm k (LL E) ≤ 1 := by
  by_contra! o
  have := infinite_places (k := k) (F := F)
  obtain ⟨P, hP, Q, hQ, n⟩ := hT.infinite_compl.nontrivial
  have a := dim_riemannRoch_add_single_le (E - Finsupp.single Q 1) Q
  rw [sub_add_cancel] at a
  obtain ⟨f, f0, l⟩ := exists_effective_of_finrank_riemannRoch_pos (D := E - Finsupp.single Q 1) (by omega)
  have e := eq_of_le_of_deg l (by rw [deg_add, deg_sub, deg_principal_divisor_eq_zero₂, deg_single, deg_zero]; omega)
  have b := dim_riemannRoch_add_principal E f0
  rw [show E + dv k f = Finsupp.single Q 1 by rw [← sub_eq_zero, e]; abel] at b
  exact n (nh P hP Q hQ ((differentials_anti (zero_le_single_place P)).trans (differentials_le_of_finrank_sub_degree_le (zero_le_single_place Q) (by rw [dim_riemannRoch_zero, deg_zero, deg_single]; omega))))

theorem finrank_riemannRoch_le_one_of_degree_two {E : FunctionFieldAdelesRiemannRoch.Dv k F} (d : deg E = 2) : dm k (LL E) ≤ 1 := by
  classical
  by_contra! o
  have := infinite_places (k := k) (F := F)
  obtain ⟨f, f0, l⟩ := exists_effective_of_finrank_riemannRoch_pos (D := E) (by omega)
  rw [← dim_riemannRoch_add_principal E f0] at o
  replace d : deg (E + dv k f) = 2 := by rw [deg_add, deg_principal_divisor_eq_zero₂, d, add_zero]
  generalize E + dv k f = E at *
  obtain ⟨u, u1, u2⟩ := SetLike.not_le_iff_exists.1 fun e : RiemannRochSubspace₄ E ≤ RiemannRochSubspace₄ (0 : FunctionFieldAdelesRiemannRoch.Dv k F) => by
    have := riemannRochSpace_finiteDimensional (0 : FunctionFieldAdelesRiemannRoch.Dv k F)
    have := Submodule.finrank_mono e
    rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at this
    omega
  have cm : ∀ c, algebraMap k F c ∈ RiemannRochSubspace₄ (0 : FunctionFieldAdelesRiemannRoch.Dv k F) := fun c => (mem_riemannRochSpace_iff₆ _ _).2 (.inr fun P => by simp [ord_const])
  have nc : ∀ c, u - algebraMap k F c ≠ 0 := fun c e => u2 (sub_eq_zero.1 e ▸ cm c)
  have : ∀ R : Place k F, ∃ a, ∀ c, 0 < ord R (u - algebraMap k F c) → c = a := fun R => by
    by_cases h : ∃ a, 0 < ord R (u - algebraMap k F a)
    · refine h.imp fun a h c h' => ?_
      have := ord_add_ge R (f := u - algebraMap k F a) (g := -(u - algebraMap k F c)) (n := 1) (.inr h) (.inr (by rwa [ord_neg]))
      rw [show u - algebraMap k F a + -(u - algebraMap k F c) = algebraMap k F (c - a) by rw [map_sub]; ring, ord_const] at this
      simpa [sub_eq_zero] using this
    · exact ⟨0, fun c o => (h ⟨c, o⟩).elim⟩
  choose a ha using this
  obtain ⟨P, hP⟩ := (((hT.biUnion fun R _ => ord_finite (k := k) (u - algebraMap k F (a R))).union (finite_support_ordw (dx k F u))).union
    E.support.finite_toSet).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_exists, not_not] at hP
  obtain ⟨⟨p1, p2⟩, p3⟩ := hP
  obtain ⟨c, hc⟩ := ord_value P (f := u) one_ne_zero (ord_one P) (((mem_riemannRochSpace_iff₆ _ _).1 u1).imp_right fun o => by simpa [p3] using o P)
  rw [← Algebra.algebraMap_eq_smul_one] at hc
  replace hc : 0 < ord P (u - algebraMap k F c) := by have := hc.resolve_left (nc c); omega
  have nT : ∀ R, 0 < ord R (u - algebraMap k F c) → R ∉ T := fun R o m => by
    rw [ha R c o, p1 R m] at hc
    omega
  have w := (ordw_dx_eq_ord_sub_one P hc.ne').2
  have v1 := ((mem_riemannRochSpace_iff₆ _ _).1 (sub_mem u1 (riemannRochSpace_mono₁₁ l (cm c)))).resolve_left (nc c)
  have v0 := nc c
  rw [show dx k F (u - algebraMap k F c) = dx k F u by simp, p2] at w
  generalize u - algebraMap k F c = v at *
  obtain ⟨Q, hQ⟩ := exists_eq_single_of_effective_degree_one (D := E + dv k v - Finsupp.single P 1) (fun R => by
    have := v1 R
    simp only [Finsupp.sub_apply, Finsupp.add_apply, principal_divisor_apply_eq_ord, Finsupp.zero_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega) (by rw [deg_sub, deg_add, deg_principal_divisor_eq_zero₂, deg_single, d]; rfl)
  have q := fun R => DFunLike.congr_fun hQ R
  simp only [Finsupp.sub_apply, Finsupp.add_apply, principal_divisor_apply_eq_ord] at q
  have one := finrank_riemannRoch_le_one_of_degree_one hT nh (deg_single P 1)
  by_cases z : 0 < ord Q v
  · rw [← dim_riemannRoch_add_principal E v0, sub_eq_iff_eq_add.1 hQ] at o
    obtain rfl := nh P (nT P hc) Q (nT Q z) ((differentials_le_of_finrank_sub_degree_le (le_add_of_nonneg_left (zero_le_single_place Q)) (by
      rw [deg_add, deg_single, deg_single]; omega)).trans (differentials_anti (le_add_of_nonneg_right (zero_le_single_place P))))
    have := q P
    rw [Finsupp.single_eq_same] at this
    omega
  · have := two_le_finrank_riemannRoch_of_ord_ne_zero (zero_le_single_place P) (u := v⁻¹) (fun R => by
      have a : 0 ≤ E R := l R
      have b : 0 ≤ Finsupp.single P (1 : ℤ) R := zero_le_single_place P R
      have := q R
      rw [ord_inv]
      by_cases e : R = Q
      · subst e
        omega
      · rw [Finsupp.single_eq_of_ne e] at this
        omega) P (by rw [ord_inv]; omega)
    omega

theorem exists_add_single_eq_of_base_point {D A : FunctionFieldAdelesRiemannRoch.Dv k F} (d : deg D = 0) (a : deg A = 0) (l : dm k (LL D) = 0) (h : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor A) :
    D = A ∨ ∃ (P P' Q : Place k F) (f : F), f ≠ 0 ∧ D + Finsupp.single P 1 = A + Finsupp.single P' 1 ∧ D + Finsupp.single P 1 + dv k f = Finsupp.single Q 1 := by
  have e : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (D ⊔ A) := fun ω m => (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun n P => by
    rw [Finsupp.sup_apply]
    exact sup_le (((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left n P) (((mem_formSubspaceOfDivisor_iff _ _).1 (h m)).resolve_left n P))
  have := finiteDimensional_WS (D ⊔ A)
  have e := Submodule.finrank_mono e
  have r1 := riemann_roch₂ D
  have r2 := riemann_roch₂ (D ⊔ A)
  rw [dm_WW_eq_finrank_WS] at r1 r2
  have l1 : D ≤ D ⊔ A := le_sup_left
  have l2 : A ≤ D ⊔ A := le_sup_right
  generalize D ⊔ A = E at *
  rcases lt_trichotomy (deg E) 1 with c | c | c
  · exact .inl ((eq_of_le_of_deg l1 (by omega)).trans (eq_of_le_of_deg l2 (by omega)).symm)
  · obtain ⟨P, hP⟩ := exists_eq_single_of_effective_degree_one (sub_nonneg.2 l1) (by rw [deg_sub]; omega)
    obtain ⟨P', hP'⟩ := exists_eq_single_of_effective_degree_one (sub_nonneg.2 l2) (by rw [deg_sub]; omega)
    obtain ⟨f, f0, o⟩ := exists_effective_of_finrank_riemannRoch_pos (D := E) (by omega)
    obtain ⟨Q, hQ⟩ := exists_eq_single_of_effective_degree_one o (by rw [deg_add, deg_principal_divisor_eq_zero₂]; omega)
    exact .inr ⟨P, P', Q, f, f0, by rw [← hP, ← hP']; abel, by rw [← hP, ← hQ]; abel⟩
  · obtain ⟨P⟩ := exists_place (k := k) (F := F)
    have g : deg (E - Finsupp.single P (deg E - 2)) = 2 := by rw [deg_sub, deg_single]; omega
    have := finrank_riemannRoch_le_one_of_degree_two hT nh g
    have := dim_riemannRoch_sub_le_deg_sub (sub_le_self E (Finsupp.single_nonneg.2 (by omega) : 0 ≤ Finsupp.single P (deg E - 2)))
    omega

theorem divisor_eq_zero_of_effective_degree_two {E : FunctionFieldAdelesRiemannRoch.Dv k F} (d : deg E = 2) (l : 0 ≤ E) {f : F} (h : 0 ≤ E + dv k f) : dv k f = 0 := Finsupp.ext fun P => by_contra fun n => by
  have := two_le_finrank_riemannRoch_of_ord_ne_zero l (u := f) (fun R => by
    have := h R
    simp only [Finsupp.add_apply, principal_divisor_apply_eq_ord, Finsupp.zero_apply] at this
    omega) P n
  have := finrank_riemannRoch_le_one_of_degree_two hT nh d
  omega

theorem finrank_riemannRoch_sub_pos_of_twisted_canonical {D D' : FunctionFieldAdelesRiemannRoch.Dv k F} (d : deg D = 0) (d' : deg D' = 0) (l : dm k (LL D) = 0) (m : dm k (LL (-D)) = 0) (l' : dm k (LL D') = 0)
    {φ ψ : F} (φ0 : φ ≠ 0) (ψ0 : ψ ≠ 0) (h : ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D, φ * ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D') (h' : ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (-D), ψ * ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (-D')) :
    0 < dm k (LL (D - D')) := by
  classical
  have t : ∀ {D D' : FunctionFieldAdelesRiemannRoch.Dv k F} {φ : F}, φ ≠ 0 → (∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D, φ * ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D') → FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (D' - dv k φ) := fun φ0 h ω o =>
    (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun n P => by
      have := ((mem_formSubspaceOfDivisor_iff _ _).1 (h ω o)).resolve_left (mul_ne_zero φ0 n) P
      rw [ordw_mul_eq_ord_add_ordw P φ0 n] at this
      rw [Finsupp.sub_apply, principal_divisor_apply_eq_ord]
      omega)
  have mu : ∀ {f g : F}, f ≠ 0 → g ≠ 0 → dv k (f * g) = dv k f + dv k g := fun a b => Finsupp.ext fun P => ord_mul P a b
  have iv : ∀ f : F, dv k f⁻¹ = -dv k f := fun f => Finsupp.ext fun P => ord_inv P f
  have z : ∀ {E : FunctionFieldAdelesRiemannRoch.Dv k F} {f : F}, f ≠ 0 → E + dv k f = 0 → 0 < dm k (LL E) := fun f0 e => by
    rw [← dim_riemannRoch_add_principal _ f0, e, dim_riemannRoch_zero]
    omega
  rcases exists_add_single_eq_of_base_point hT nh d (by rw [deg_sub, deg_principal_divisor_eq_zero₂]; omega) l (t φ0 h) with e | ⟨P, P', Q, f, f0, e1, e2⟩
  · exact z φ0 (by rw [e]; abel)
  rcases exists_add_single_eq_of_base_point hT nh (by rw [deg_neg]; omega) (by rw [deg_sub, deg_principal_divisor_eq_zero₂, deg_neg]; omega) m (t ψ0 h') with e | ⟨R, R', S, g, g0, e3, e4⟩
  · exact z (inv_ne_zero ψ0) (by rw [iv]; linear_combination (norm := abel) -e)
  have dd : deg (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F) = 2 := by rw [deg_add, deg_single, deg_single]; rfl
  have a1 : Finsupp.single P 1 + Finsupp.single R 1 + dv k (f * g) = Finsupp.single Q 1 + Finsupp.single S 1 := by
    rw [mu f0 g0]; linear_combination (norm := abel) e2 + e4
  have a2 : Finsupp.single P 1 + Finsupp.single R 1 + dv k (φ * ψ) = Finsupp.single P' 1 + Finsupp.single R' 1 := by
    rw [mu φ0 ψ0]; linear_combination (norm := abel) e1 + e3
  rw [divisor_eq_zero_of_effective_degree_two hT nh dd (add_nonneg (zero_le_single_place _) (zero_le_single_place _)) (a1 ▸ add_nonneg (zero_le_single_place _) (zero_le_single_place _)), add_zero] at a1
  rw [divisor_eq_zero_of_effective_degree_two hT nh dd (add_nonneg (zero_le_single_place _) (zero_le_single_place _)) (a2 ▸ add_nonneg (zero_le_single_place _) (zero_le_single_place _)), add_zero, a1] at a2
  have s : ∀ {P R : Place k F}, (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F) = Finsupp.single Q 1 + Finsupp.single S 1 → P ≠ Q → P = S :=
    fun {P R} e n => by_contra fun n' => by
      have := DFunLike.congr_fun e P
      have b : 0 ≤ Finsupp.single R (1 : ℤ) P := zero_le_single_place R P
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne n, Finsupp.single_eq_of_ne n'] at this
      omega
  obtain rfl := s a1 (by
    rintro rfl
    have := z (E := D) f0 (by linear_combination (norm := abel) e2)
    omega)
  obtain rfl := s a2.symm (by
    rintro rfl
    have := z (E := D') (mul_ne_zero f0 (inv_ne_zero φ0)) (by rw [mu f0 (inv_ne_zero φ0), iv]; linear_combination (norm := abel) e2 - e1)
    omega)
  exact z φ0 (by linear_combination (norm := abel) e1)
end
end ProPGrothendieck.HyperbolicCurves
