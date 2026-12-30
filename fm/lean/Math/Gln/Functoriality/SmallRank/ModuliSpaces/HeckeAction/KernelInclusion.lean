import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SymmetricBaseChange
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IsogenyPointLifting
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
variable {R : Type} [CommRing R] {X : AbS R D.g} {Y₁ Y₂ : AbS R D.g}

abbrev zi {T : Type} [CommRing T] {X : AbS T D.g} (ι : D.O →+* End X) : D.Z →+* End X :=
  ι.comp (Subring.center D.O).subtype

section calc'
variable {S : SmallScheme₄} {t : S ⟶ Sp R} (ι : D.O →+* End X)
theorem act_eq_zero_of_nsmul_eq_zero (c c' : D.Z) (W : ℕ) (h : c = c' * W) {x : X.Pt t} (hx : W • x = 0) : orderActionOnPoints (zi ι) c x = 0 := by
  rw [h, orderActionOnPoints_mul, orderActionOnPoints_natCast, hx, orderActionOnPoints_zero_right]
theorem nsmul_act (m : ℕ) (c : D.Z) (x : X.Pt t) : m • orderActionOnPoints (zi ι) c x = orderActionOnPoints (zi ι) ((m : D.Z) * c) x := by
  rw [orderActionOnPoints_mul, orderActionOnPoints_natCast]
theorem zsmul_act (m : ℤ) (c : D.Z) (x : X.Pt t) : m • orderActionOnPoints (zi ι) c x = orderActionOnPoints (zi ι) ((m : D.Z) * c) x := by
  rw [orderActionOnPoints_mul, orderActionOnPoints_intCast]
theorem oLin_zi_of_oLin {ι₁ : D.O →+* End Y₁} {φ : Hom X Y₁} (h : IsOrderLinearHom ι ι₁ φ) : IsOrderLinearHom (zi ι) (zi ι₁) φ := fun b => h _
theorem hasTrivialConjComponent_of (l : Loc D w) (m n : ℕ) (hm : ¬ l.p ∣ m) {x : X.Pt t}
    (h : orderActionOnPoints (zi ι) (l.π ^ n) (m • x) = 0) : Loc.HasTrivialConjComponent l ι x := by
  refine ⟨m, n, hm, ?_⟩
  have e : ((l.π ^ n : D.Z) : D.O) = (l.π : D.O) ^ n := SubmonoidClass.coe_pow _ _
  rw [← e]; exact h
end calc'

theorem app_map {Y : AbS R D.g} (φ : Hom X Y) {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (h : T →ₐ[R] T') (x : X.P T) : Hom.app φ _ (P.map X h x) = P.map Y h (Hom.app φ _ x) :=
  Hom.app_res φ _ _ x

theorem exists_pow_mul_pow_eq_mul_prime_pow {Z : Type} [CommRing Z] (a b : Z) (n : ℤ) (p j K : ℕ) (hn : a * b = n) (hp : (p : ℤ) ∣ n)
    (hj : j ≤ K) : ∃ q : ℤ, a ^ K * b ^ K = (q : Z) * ((p ^ j : ℕ) : Z) := by
  obtain ⟨c, rfl⟩ := hp
  refine ⟨p ^ (K - j) * c ^ K, ?_⟩
  rw [← mul_pow, hn]
  have : ((p : ℤ) * c) ^ K = p ^ (K - j) * c ^ K * ((p ^ j : ℕ) : ℤ) := by
    push_cast
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hj]
  exact_mod_cast congrArg (Int.cast : ℤ → Z) this

theorem bil_E [IsNoetherianRing R] (rc : RosatiCalculus) {ι : D.O →+* End X} {L : X.A.Modules} (hL : Inv L) (hR : Ros X ι L)
    (c : D.O) (N : ℕ) (h : star c * c = N) {S : SmallScheme₄} (t : S ⟶ Sp R) (x y : X.Pt t) :
    bil (cl L hL) (orderActionOnPoints ι c x) (orderActionOnPoints ι c y) = N • bil (cl L hL) x y := by
  have := (rc R D.g X D.O ι).2.2.2.1 L c N hL hR h
  rw [sameCl_iff (invertible_pullback _ hL) (invertible_tensorPower hL N), cl_pullback₂ _ hL, cl_tensorPower hL] at this
  simpa only [bil_picPullback_eq_bil_app, bil_nsmul] using this _ t x y

theorem cl_chi [IsNoetherianRing R] (cc : ClCalc) {φ₁ : Hom X Y₁} {φ₂ : Hom X Y₂} {ψ₂ : Hom Y₂ X} {n₂ : ℕ}
    {L : X.A.Modules} {L₁ : Y₁.A.Modules} {L₂ : Y₂.A.Modules} (hL : Inv L) (hL₁ : Inv L₁) (hL₂ : Inv L₂) {c c' N : ℕ}
    (hc' : 0 < c') (hn₂ : 0 < n₂) (e₂ : Hom.comp φ₂ ψ₂ = n₂ • Hom.id Y₂)
    (s₁ : SameCl X (tp (pb (Hom.m φ₁) L₁) c') (tp L c)) (s₂ : SameCl X (tp (pb (Hom.m φ₂) L₂) c') (tp L c))
    (E : Hom X X) (hE : ∀ (S : SmallScheme₄) (t : S ⟶ Sp R) (x y : X.Pt t),
      bil (cl L hL) (Hom.app E t x) (Hom.app E t y) = N • bil (cl L hL) x y)
    (χ : Hom Y₂ Y₁) (hχ : Hom.comp χ φ₂ = Hom.comp φ₁ E) : SameCl Y₂ (pb (Hom.m χ) L₁) (tp L₂ N) := by
  rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ₁ hL₁ hL] at s₁
  rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ₂ hL₂ hL] at s₂
  refine sameCl_of_nsmul cc (invertible_pullback _ hL₁) (invertible_tensorPower hL₂ N) (c' * n₂ ^ 2) (by positivity) fun S t a b => ?_
  rw [cl_pullback₂ _ hL₁, cl_tensorPower hL₂, bil_picPullback_eq_bil_app, bil_nsmul]
  have ha : ∀ a : Y₂.Pt t, Hom.app φ₂ t (Hom.app ψ₂ t a) = n₂ • a := fun a => by
    rw [← Hom.comp_app, e₂, Hom.app_nsmul_id]
  have hχa : ∀ x : X.Pt t, Hom.app χ t (Hom.app φ₂ t x) = Hom.app φ₁ t (Hom.app E t x) := fun x => by
    rw [← Hom.comp_app, hχ, Hom.comp_app]
  have l1 : (c' * n₂ ^ 2) • bil (cl L₁ hL₁) (Hom.app χ t a) (Hom.app χ t b) =
      c' • bil (cl L₁ hL₁) (Hom.app χ t (n₂ • a)) (Hom.app χ t (n₂ • b)) := by
    rw [map_nsmul, map_nsmul, bil_nsmul_left, bil_nsmul_right, ← mul_smul, ← mul_smul, sq, mul_assoc]
  have l2 : (c' * n₂ ^ 2) • N • bil (cl L₂ hL₂) a b = N • c' • bil (cl L₂ hL₂) (n₂ • a) (n₂ • b) := by
    rw [bil_nsmul_left, bil_nsmul_right, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, sq]
    congr 1; ring
  rw [l1, l2, ← ha a, ← ha b, hχa, hχa, s₁, hE, s₂, smul_comm]

theorem isog_chi [IsNoetherianRing R] (fa : Factor) (io : IsogOf) {φ₁ : Hom X Y₁} {φ₂ : Hom X Y₂} (i₂ : IsIsog φ₂)
    {ψ₁ : Hom Y₁ X} {n₁ N' : ℕ} (hn₁ : 0 < n₁) (hN' : 0 < N') (e₁ : Hom.comp ψ₁ φ₁ = n₁ • Hom.id X)
    (E E' : Hom X X) (hE : Hom.comp E' E = N' • Hom.id X) (χ : Hom Y₂ Y₁) (hχ : Hom.comp χ φ₂ = Hom.comp φ₁ E) :
    IsIsog χ := by
  let ξ : Hom Y₁ Y₂ := Hom.comp φ₂ (Hom.comp E' ψ₁)
  have h1 : Hom.comp (Hom.comp ξ χ) φ₂ = (n₁ * N') • φ₂ := by
    calc Hom.comp (Hom.comp ξ χ) φ₂ = Hom.comp φ₂ (Hom.comp E' (Hom.comp (Hom.comp ψ₁ φ₁) E)) := by
          simp only [ξ, Hom.comp_assoc, hχ]
      _ = (n₁ * N') • φ₂ := by
          rw [e₁, Hom.nsmul_id_comp, Hom.comp_nsmul, hE, Hom.comp_nsmul, Hom.comp_nsmul, Hom.comp_id, mul_smul]
  have h2 : Hom.comp ((n₁ * N') • Hom.id Y₂) φ₂ = (n₁ * N') • φ₂ := Hom.nsmul_id_comp _ _
  have h3 : Hom.comp ξ χ = (n₁ * N') • Hom.id Y₂ :=
    (fa R _ _ _ X Y₂ Y₂ φ₂ ((n₁ * N') • φ₂) i₂ (fun T _ _ x hx => by rw [Hom.app_nsmul, hx, smul_zero])).unique h1 h2
  exact (io R _ Y₂ Y₁ χ ξ (n₁ * N') (by positivity) h3).1

end UnitaryShimuraModels.IsogenyPointLifting
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IsogenyPointLifting
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
variable {R : Type} [CommRing R] {X : AbS R D.g} {Y₁ Y₂ : AbS R D.g}

theorem zsmul_comp {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''} (n : ℤ) (χ : Hom Y Z) (φ : Hom X Y) :
    Hom.comp (n • χ) φ = n • Hom.comp χ φ := by
  apply Subtype.ext; show Hom.app (n • χ) X.f φ.1 = ((n • Hom.comp χ φ : Hom X Z) : Z.Pt X.f)
  rw [Hom.coe_zsmul, Hom.app_zsmul]; rfl

theorem kill_ker (l : Loc D w) {ι : D.O →+* End X} {ι₁ : D.O →+* End Y₁} {ι₂ : D.O →+* End Y₂}
    {φ₁ : Hom X Y₁} {φ₂ : Hom X Y₂} (o₁ : IsOrderLinearHom ι ι₁ φ₁) (o₂ : IsOrderLinearHom ι ι₂ φ₂)
    (vis : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X.P T), Loc.HasTrivialConjComponent l ι x → Hom.app φ₁ _ x = 0 →
      Hom.app φ₂ _ x = 0)
    (i₂ : IsIsog φ₂) {ψ₂ : Hom Y₂ X} {n₂ : ℕ} (hn₂ : 0 < n₂) (e₂ : Hom.comp ψ₂ φ₂ = n₂ • Hom.id X)
    {n m' : ℤ} (hn : (l.π * l.π' : D.Z) = n) (hs : (l.π + l.π' : D.Z) = m') (hpn : (l.p : ℤ) ∣ n)
    (hpm : ¬ (l.p : ℤ) ∣ m') {K N tt : ℕ} (hN : 0 < N) (hNz : (l.π ^ K * l.π' ^ K : D.Z) = (N : D.Z))
    (ht : ¬ l.p ∣ tt) (χ : Hom Y₂ Y₁) (hχ : Hom.comp χ φ₂ = Hom.comp φ₁ (End.h (zi ι (l.π' ^ K))))
    (hker : ∀ (T : Type) [CommRing T] [Algebra R T] (y : Y₂.P T), Hom.app χ _ y = 0 → (tt * N) • y = 0) :
    ∃ Mz : ℤ, ¬ (l.p : ℤ) ∣ Mz ∧ ∀ (T : Type) [CommRing T] [Algebra R T] (y : Y₂.P T), Hom.app χ _ y = 0 →
      Mz • orderActionOnPoints (zi ι₂) (l.π' ^ K) y = 0 := by
  have hp := l.prime
  have htt : 0 < tt := Nat.pos_of_ne_zero (by rintro rfl; exact ht (dvd_zero _))
  have hW : n₂ * (tt * N) ≠ 0 := by positivity
  obtain ⟨a, m₃, hm₃, hWe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hW l.p hp.ne_one
  obtain ⟨A, B, hAB⟩ := bez l.π l.π' K a
  obtain ⟨q, hq⟩ := exists_pow_mul_pow_eq_mul_prime_pow l.π l.π' n l.p a a hn hpn le_rfl
  refine ⟨(tt : ℤ) * m₃ * m' ^ (K + a), ?_, fun T _ _ y hy => ?_⟩
  · have pp := Nat.prime_iff_prime_int.1 hp
    intro h
    rcases pp.dvd_or_dvd h with h | h
    · rcases pp.dvd_or_dvd h with h | h
      · exact ht (Int.natCast_dvd_natCast.1 h)
      · exact hm₃ (Int.natCast_dvd_natCast.1 h)
    · exact hpm (pp.dvd_of_dvd_pow h)
  obtain ⟨B', _, _, h, x, hinj, hx⟩ := lift φ₂ i₂ y
  have hW0 : (n₂ * (tt * N)) • x = 0 := by
    have e1 : Hom.app φ₂ _ ((tt * N) • x) = 0 := by
      rw [map_nsmul, hx, ← map_nsmul, hker T y hy, map_zero]
    have e2 : Hom.app (Hom.comp ψ₂ φ₂) _ ((tt * N) • x) = n₂ • (tt * N) • x := by rw [e₂, Hom.app_nsmul_id]
    rw [Hom.comp_app, e1, map_zero] at e2
    rw [mul_smul]; exact e2.symm
  have h2 : Hom.app φ₁ _ (orderActionOnPoints (zi ι) (l.π' ^ K) x) = 0 := by
    have e := congrArg (fun f => Hom.app f _ x) hχ
    simp only [Hom.comp_app] at e
    rw [← e, hx, app_map, hy, map_zero]
  have hV : Loc.HasTrivialConjComponent l ι (orderActionOnPoints (zi ι) (l.π' ^ a * m₃) (orderActionOnPoints (zi ι) (l.π' ^ K) x)) := by
    refine hasTrivialConjComponent_of ι l 1 a (fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)) ?_
    rw [one_smul, ← orderActionOnPoints_mul, ← orderActionOnPoints_mul]
    refine act_eq_zero_of_nsmul_eq_zero ι _ (q * l.π' ^ K) _ ?_ hW0
    rw [hWe]; push_cast at hq ⊢
    linear_combination ((m₃ : D.Z) * l.π' ^ K) * hq
  have hz2 := vis _ _ hV (by rw [isOrderLinearHom_app (oLin_zi_of_oLin ι o₁), h2, orderActionOnPoints_zero_right])
  have hz3 : orderActionOnPoints (zi ι₂) (l.π' ^ a * m₃ * l.π' ^ K) y = 0 := by
    apply hinj
    rw [map_zero]
    refine (app_map (End.h (zi ι₂ (l.π' ^ a * m₃ * l.π' ^ K))) h y).symm.trans ?_
    rw [isOrderLinearHom_app (oLin_zi_of_oLin ι o₂), isOrderLinearHom_app (oLin_zi_of_oLin ι o₂), hx, ← orderActionOnPoints_mul] at hz2
    exact hz2
  have e1 := hker T y hy
  rw [zsmul_act]
  have e : (((tt : ℤ) * m₃ * m' ^ (K + a) : ℤ) : D.Z) * l.π' ^ K =
      ((m₃ : D.Z) * A) * ((tt * N : ℕ) : D.Z) + ((tt : D.Z) * B) * (l.π' ^ a * m₃ * l.π' ^ K) := by
    push_cast
    rw [← hs, hAB]
    linear_combination ((tt : D.Z) * m₃ * A) * hNz
  rw [e, orderActionOnPoints_add, orderActionOnPoints_mul, orderActionOnPoints_mul _ ((tt : D.Z) * B), hz3, orderActionOnPoints_zero_right, add_zero, orderActionOnPoints_natCast, e1,
    orderActionOnPoints_zero_right]

end UnitaryShimuraModels.IsogenyPointLifting
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IsogenyPointLifting
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}
variable {R : Type} [CommRing R] [IsNoetherianRing R]

theorem ker_sub (fa : Factor) (io : IsogOf) (cc : ClCalc) (rc : RosatiCalculus) (la : LocAlg) (l : Loc D w) {t : ℕ}
    (u u₁ u₂ : PObj D t R) (φ₁ : Hom u.X u₁.X) (φ₂ : Hom u.X u₂.X) {c c' : ℕ} (ht : ¬ l.p ∣ t) (hc' : 0 < c')
    (o₁ : IsOrderLinearHom u.i u₁.i φ₁) (o₂ : IsOrderLinearHom u.i u₂.i φ₂) (q₁ : HasQuasiInverse φ₁) (q₂ : HasQuasiInverse φ₂)
    (s₁ : SameCl u.X (tp (pb (Hom.m φ₁) u₁.L) c') (tp u.L c)) (s₂ : SameCl u.X (tp (pb (Hom.m φ₂) u₂.L) c') (tp u.L c))
    (vis : ∀ (T : Type) [CommRing T] [Algebra R T] (x : u.X.P T), Loc.HasTrivialConjComponent l u.i x →
      (Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0))
    (T : Type) [CommRing T] [Algebra R T] (x : u.X.P T) (hx : Hom.app φ₁ _ x = 0) : Hom.app φ₂ _ x = 0 := by
  obtain ⟨n, m', hn, hs, hn0, hpn, hpm, hst⟩ := (la k D w l).2.2.2.2.2.2.2.2
  have hp := l.prime
  obtain ⟨ψ₁, n₁, hn₁, e₁⟩ := q₁
  obtain ⟨ψ₂, n₂, hn₂, e₂⟩ := q₂
  obtain ⟨i₂, f₂⟩ := io R _ _ _ φ₂ ψ₂ n₂ hn₂ e₂
  obtain ⟨j, m₂, hm₂, hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₂.ne' l.p hp.ne_one
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 * j := ⟨_, rfl⟩
  have hK : Even K := hKdef ▸ even_two_mul j
  obtain ⟨N, hNdef⟩ : ∃ N, N = n.natAbs ^ K := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ pow_pos (Int.natAbs_pos.2 hn0) _
  have hNz : (l.π ^ K * l.π' ^ K : D.Z) = (N : D.Z) := by
    rw [← mul_pow, hn]
    have e : (n ^ K : ℤ) = (N : ℤ) := by
      rw [hNdef]; push_cast; rw [hK.pow_abs]
    exact_mod_cast congrArg (Int.cast : ℤ → D.Z) e
  obtain ⟨q, hq⟩ := exists_pow_mul_pow_eq_mul_prime_pow l.π l.π' n l.p j K hn hpn (by omega)
  let E : Hom u.X u.X := End.h (zi u.i (l.π' ^ K))
  let E' : Hom u.X u.X := End.h (zi u.i (l.π ^ K))
  have hEE : Hom.comp E' E = N • Hom.id u.X := by
    have e : (zi u.i (l.π ^ K) * zi u.i (l.π' ^ K) : End u.X) = (N : End u.X) := by
      rw [← map_mul, hNz, map_natCast]
    have e2 : ((N : ℕ) : End u.X) = N • (1 : End u.X) := (nsmul_one N).symm
    exact e.trans e2
  have hfac : ∀ (T : Type) [CommRing T] [Algebra R T] (x : u.X.P T), Hom.app φ₂ _ x = 0 →
      Hom.app (Hom.comp φ₁ E) _ x = 0 := by
    intro T _ _ x hx
    have hnx : n₂ • x = 0 := by
      have e2 : Hom.app (Hom.comp ψ₂ φ₂) _ x = n₂ • x := by rw [e₂, Hom.app_nsmul_id]
      rw [Hom.comp_app, hx, map_zero] at e2
      exact e2.symm
    rw [Hom.comp_app]
    refine (vis T _ (hasTrivialConjComponent_of u.i l m₂ K hm₂ ?_)).2 ?_
    · rw [nsmul_act, ← orderActionOnPoints_mul]
      refine act_eq_zero_of_nsmul_eq_zero u.i _ q n₂ ?_ hnx
      rw [hj]; push_cast at hq ⊢
      linear_combination (m₂ : D.Z) * hq
    · show Hom.app φ₂ _ (orderActionOnPoints (zi u.i) _ x) = 0
      rw [isOrderLinearHom_app (oLin_zi_of_oLin u.i o₂), hx, orderActionOnPoints_zero_right]
  obtain ⟨χ, hχ, -⟩ := fa R _ _ _ u.X u₂.X u₁.X φ₂ (Hom.comp φ₁ E) i₂ hfac
  have hstar : star (((l.π' ^ K : D.Z)) : D.O) * ((l.π' ^ K : D.Z) : D.O) = (N : D.O) := by
    have hs' : star (l.π' : D.O) = l.π := by rw [← hst, star_star]
    have e : star (((l.π' ^ K : D.Z)) : D.O) = ((l.π ^ K : D.Z) : D.O) := by
      rw [SubmonoidClass.coe_pow, star_pow, hs']; exact (SubmonoidClass.coe_pow _ _).symm
    rw [e, ← Subring.coe_mul, hNz]; simp
  have sc : SameCl u₂.X (pb (Hom.m χ) u₁.L) (tp u₂.L N) :=
    cl_chi cc u.inv u₁.inv u₂.inv hc' hn₂ f₂ s₁ s₂ E
      (fun S t x y => bil_E rc u.inv u.ros _ N hstar t x y) χ hχ
  have sc' : SameCl u₂.X (tp (pb (Hom.m χ) u₁.L) 1) (tp u₂.L N) := by
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff χ u₁.inv u₂.inv]
    rw [sameCl_iff (invertible_pullback _ u₁.inv) (invertible_tensorPower u₂.inv N), cl_pullback₂ _ u₁.inv, cl_tensorPower u₂.inv] at sc
    intro S t x y
    have := sc S t x y
    rw [bil_picPullback_eq_bil_app, bil_nsmul] at this
    rw [one_smul, this]
  have hker : ∀ (T : Type) [CommRing T] [Algebra R T] (y : u₂.X.P T), Hom.app χ _ y = 0 → (t * N) • y = 0 :=
    fun T _ _ y hy => HeckeRelationCalculus.ker_of_sameCl χ u₂.inv u₁.inv t N 1 u₂.ker sc' T y hy
  have i₃ : IsIsog χ := isog_chi fa io i₂ hn₁ hN e₁ E E' hEE χ hχ
  obtain ⟨Mz, hMz, hkill⟩ := kill_ker l o₁ o₂ (fun T _ _ x hv h => (vis T x hv).1 h) i₂ hn₂ e₂ hn hs hpn hpm hN
    hNz ht χ hχ hker
  obtain ⟨θ₀, hθ, -⟩ := fa R _ _ _ u₂.X u₁.X u₂.X χ (Mz • End.h (zi u₂.i (l.π' ^ K))) i₃
    (fun T _ _ y hy => by rw [Hom.app_zsmul]; exact hkill T y hy)
  have iE : IsIsog E := (io R _ u.X u.X E E' N hN hEE).1
  have h1 : Hom.comp (Mz • φ₂) E = Hom.comp (Hom.comp θ₀ φ₁) E := by
    have e3 : Hom.comp φ₂ E = Hom.comp (End.h (zi u₂.i (l.π' ^ K))) φ₂ := o₂ _
    rw [zsmul_comp, e3, ← zsmul_comp, ← hθ, Hom.comp_assoc, hχ, Hom.comp_assoc]
  have h2 : Hom.comp θ₀ φ₁ = Mz • φ₂ :=
    (fa R _ _ _ u.X u.X u₂.X E (Hom.comp (Hom.comp θ₀ φ₁) E) iE
      (fun T _ _ x hx => by rw [Hom.comp_app, hx, map_zero])).unique rfl h1
  have a1 : Mz • Hom.app φ₂ _ x = 0 := by
    rw [← Hom.app_zsmul, ← h2, Hom.comp_app, hx, map_zero]
  obtain ⟨j₁, m₁, hm₁, hj₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₁.ne' l.p hp.ne_one
  have hnx : n₁ • x = 0 := by
    have e2 : Hom.app (Hom.comp ψ₁ φ₁) _ x = n₁ • x := by rw [e₁, Hom.app_nsmul_id]
    rw [Hom.comp_app, hx, map_zero] at e2
    exact e2.symm
  have v : Hom.app φ₂ _ (l.p ^ j₁ • x) = 0 := by
    refine (vis T _ (hasTrivialConjComponent_of u.i l m₁ 0 hm₁ ?_)).1 (by rw [map_nsmul, hx, smul_zero])
    rw [smul_smul, mul_comm, ← hj₁, hnx, orderActionOnPoints_zero_right]
  have a2 : ((l.p : ℤ) ^ j₁) • Hom.app φ₂ _ x = 0 := by
    have e : ((l.p : ℤ) ^ j₁) = ((l.p ^ j₁ : ℕ) : ℤ) := by push_cast; rfl
    rw [e, natCast_zsmul, ← map_nsmul, v]
  obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hMz).pow_left (m := j₁)
  have e : Hom.app φ₂ _ x = (a * (l.p : ℤ) ^ j₁ + b * Mz) • Hom.app φ₂ _ x := by rw [hab, one_smul]
  rw [e, add_smul, mul_smul, mul_smul, a1, a2, smul_zero, smul_zero, add_zero]

end UnitaryShimuraModels.IsogenyPointLifting
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IsogenyPointLifting
open AbS Cl
variable {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g}

theorem isBaseChange_id_of_isIso₂ (θ : Hom X Y) [IsIso (Hom.m θ)] : IsBC (RingHom.id R) Y X (Hom.m θ) where
  pb := by
    rw [specMap_id₁₀]; exact IsPullback.of_horiz_isIso ⟨by rw [Hom.over θ, Category.comp_id]⟩
  add := fun t' x y => (congrArg Subtype.val (map_add (Hom.app θ t') x y)).trans
    (mul_congr_val Y (by rw [specMap_id₁₀, Category.comp_id]) _ _ _ _ rfl rfl)

theorem nrm_iso {O : Type} [Ring O] [StarRing O] {ι : O →+* End Y} {ι' : O →+* End X} (θ : Hom X Y) [IsIso (Hom.m θ)]
    (hι : ∀ b, Hom.m (End.h (ι' b)) ≫ Hom.m θ = Hom.m θ ≫ Hom.m (End.h (ι b))) (a : O) {L : Y.A.Modules} (hL : Inv L)
    (h : Nrm Y ι a L) : Nrm X ι' a (pb (Hom.m θ) L) := by
  have hb := isBaseChange_id_of_isIso₂ θ
  refine ⟨Polarisation.IsSymmetric.pullback_of_isPullback _ hb.pb Y.L X.L hb.add L h.1, ?_⟩
  have h2 : _ ∈ Cl.Loc Y.f := (locIso_iff _ (invertible_pullback _ hL) (invertible_pullback _ hL)).1 h.2
  rw [cl_pullback₂ _ hL, cl_pullback₂ _ hL] at h2
  have h3 := picPullback_mem_loc_of_mem_loc X.f (Hom.m θ) (spm (RingHom.id R)) hb.pb.w h2
  rw [map_sub] at h3
  refine (locIso_iff _ (invertible_pullback _ (invertible_pullback _ hL)) (invertible_pullback _ (invertible_pullback _ hL))).2 ?_
  rw [cl_pullback₂ _ (invertible_pullback _ hL), cl_pullback₂ _ (invertible_pullback _ hL), cl_pullback₂ _ hL, picPullback_comp, picPullback_comp, hι, hι, ← picPullback_comp,
    ← picPullback_comp]
  exact h3

theorem cl_theta [IsNoetherianRing R] (cc : ClCalc) {W Y₁ Y₂ : AbS R g} {φ₁ : Hom W Y₁} {φ₂ : Hom W Y₂} {ψ₁ : Hom Y₁ W}
    {n₁ : ℕ} {L : W.A.Modules} {L₁ : Y₁.A.Modules} {L₂ : Y₂.A.Modules} (hL : Inv L) (hL₁ : Inv L₁) (hL₂ : Inv L₂)
    {c c' : ℕ} (hc' : 0 < c') (hn₁ : 0 < n₁) (e₁ : Hom.comp φ₁ ψ₁ = n₁ • Hom.id Y₁)
    (s₁ : SameCl W (tp (pb (Hom.m φ₁) L₁) c') (tp L c)) (s₂ : SameCl W (tp (pb (Hom.m φ₂) L₂) c') (tp L c))
    (θ : Hom Y₁ Y₂) (hθ : Hom.comp θ φ₁ = φ₂) : SameCl Y₁ (pb (Hom.m θ) L₂) L₁ := by
  rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ₁ hL₁ hL] at s₁
  rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ₂ hL₂ hL] at s₂
  refine sameCl_of_nsmul cc (invertible_pullback _ hL₂) hL₁ (c' * n₁ ^ 2) (by positivity) fun S t a b => ?_
  rw [cl_pullback₂ _ hL₂, bil_picPullback_eq_bil_app]
  have ha : ∀ a : Y₁.Pt t, Hom.app φ₁ t (Hom.app ψ₁ t a) = n₁ • a := fun a => by
    rw [← Hom.comp_app, e₁, Hom.app_nsmul_id]
  have hθa : ∀ x : W.Pt t, Hom.app θ t (Hom.app φ₁ t x) = Hom.app φ₂ t x := fun x => by
    rw [← Hom.comp_app, hθ]
  have l1 : (c' * n₁ ^ 2) • bil (cl L₂ hL₂) (Hom.app θ t a) (Hom.app θ t b) =
      c' • bil (cl L₂ hL₂) (Hom.app θ t (n₁ • a)) (Hom.app θ t (n₁ • b)) := by
    rw [map_nsmul, map_nsmul, bil_nsmul_left, bil_nsmul_right, ← mul_smul, ← mul_smul, sq, mul_assoc]
  have l2 : (c' * n₁ ^ 2) • bil (cl L₁ hL₁) a b = c' • bil (cl L₁ hL₁) (n₁ • a) (n₁ • b) := by
    rw [bil_nsmul_left, bil_nsmul_right, ← mul_smul, ← mul_smul, sq, mul_assoc]
  rw [l1, l2, ← ha a, ← ha b, hθa, hθa, s₁, s₂]

end UnitaryShimuraModels.IsogenyPointLifting
namespace UnitaryShimuraModels
open AbS Cl IsogenyPointLifting

theorem fact0_of_factor_of_isogOf (fa : Factor) (io : IsogOf) (cc : ClCalc) (rc : RosatiCalculus) (la : LocAlg) : IsogenyDeterminedByVisibleKernel := by
  intro k _ _ D w l t R _ _ u u₁ u₂ φ₁ φ₂ c c' ht hc hc' o₁ o₂ q₁ q₂ s₁ s₂ vis
  have k12 := ker_sub fa io cc rc la l u u₁ u₂ φ₁ φ₂ ht hc' o₁ o₂ q₁ q₂ s₁ s₂ vis
  have k21 := ker_sub fa io cc rc la l u u₂ u₁ φ₂ φ₁ ht hc' o₂ o₁ q₂ q₁ s₂ s₁
    (fun T _ _ x hx => (vis T x hx).symm)
  obtain ⟨ψ₁, n₁, hn₁, e₁⟩ := id q₁
  obtain ⟨ψ₂, n₂, hn₂, e₂⟩ := id q₂
  obtain ⟨i₁, f₁⟩ := io R _ _ _ φ₁ ψ₁ n₁ hn₁ e₁
  obtain ⟨i₂, f₂⟩ := io R _ _ _ φ₂ ψ₂ n₂ hn₂ e₂
  obtain ⟨θ, hθ, -⟩ := fa R _ _ _ u.X u₁.X u₂.X φ₁ φ₂ i₁ k12
  obtain ⟨θ', hθ', -⟩ := fa R _ _ _ u.X u₂.X u₁.X φ₂ φ₁ i₂ k21
  have c1 : Hom.comp θ' θ = Hom.id u₁.X :=
    (fa R _ _ _ u.X u₁.X u₁.X φ₁ φ₁ i₁ (fun _ _ _ _ h => h)).unique
      (by rw [Hom.comp_assoc, hθ, hθ']) (Hom.id_comp _)
  have c2 : Hom.comp θ θ' = Hom.id u₂.X :=
    (fa R _ _ _ u.X u₂.X u₂.X φ₂ φ₂ i₂ (fun _ _ _ _ h => h)).unique
      (by rw [Hom.comp_assoc, hθ', hθ]) (Hom.id_comp _)
  have iso : IsIso (Hom.m θ) := ⟨Hom.m θ', congrArg Hom.m c1, congrArg Hom.m c2⟩
  have ol : IsOrderLinearHom u₁.i u₂.i θ := fun b => by
    refine (fa R _ _ _ u.X u₁.X u₂.X φ₁ (Hom.comp φ₂ (End.h (u.i b))) i₁ ?_).unique ?_ ?_
    · intro T _ _ x hx
      rw [Hom.comp_app]
      exact k12 T _ (by rw [isOrderLinearHom_app o₁, hx, orderActionOnPoints_zero_right])
    · rw [Hom.comp_assoc, ← o₁ b, ← Hom.comp_assoc, hθ]
    · rw [Hom.comp_assoc, hθ, o₂ b]
  refine ⟨θ, ⟨iso, ol, ?_⟩, hθ⟩
  refine ((rc R D.g u₁.X D.O u₁.i).2.2.2.2 (D.a : D.O) D.t₀ D.a.2 D.odd D.a_tr).1 _ _ (invertible_pullback _ u₂.inv) u₁.inv
    (cl_theta cc u.inv u₁.inv u₂.inv hc' hn₁ f₁ s₁ s₂ θ hθ)
    (nrm_iso θ (fun b => (congrArg Hom.m (ol b))) _ u₂.inv u₂.nrm) u₁.nrm

end UnitaryShimuraModels
end
end
