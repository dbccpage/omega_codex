import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.RootSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.TotalComplexes
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.NerveCorepresentable
section

open CategoryTheory Ideal PadicHodge WittVector

namespace PerfectRingCohomology.L
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] {T : Fin d → R}
theorem eq_prod (a : Multiplicative (Fin d → NatAwayP p)) {k : ℕ} {m : Fin d → ℕ}
    (h : ∀ j, (a.toAdd j : ℚ) * p ^ k = m j) : a = ∏ j, ej j k ^ m j := by
  have : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  refine Multiplicative.toAdd.injective (funext fun i => Subtype.ext ?_)
  rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single i (fun j _ e => by simp [e.symm]) (by simp)]
  simp [iv, ← h, this]
theorem ej_add_eq (j : Fin d) (n k : ℕ) : ej (p := p) j (k + n) ^ p ^ n = ej j k := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ← add_assoc, ej_succ_eq, ih]
theorem θ_X (n : ℕ) (a) : TiltedToricTower.θ ι T n (teichmuller p ((TiltedToricTower ι T).mono (TiltedToricTower.TiltedCoordinate ι T) a)) =
    Ideal.Quotient.mk _ (ToricTowerRing.X ι T a) := by
  obtain ⟨k, m, e⟩ := NatAwayP.den a
  rw [Pf.mono_eq _ _ _ e, eq_prod a e]
  simp only [map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => congrArg (· ^ m j) ?_
  refine (theta_teichmuller_of_tiltCoeff n _ _ (tiltCoeff_root k n (TiltedToricTower.TiltedCoordinate ι T j))).trans ?_
  rw [← map_pow, add_comm, ej_add_eq]
theorem eval_tiltCoordinate (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) (j) : (TiltedToricTower.e c τ).f (TiltedToricTower.TiltedCoordinate ι T j) = τ.1 j :=
  c.1.eq_of_sh fun n => mk_eq.1 ((tilt.to_spec c.1 _ (ToricTowerRing.ev_o c τ) (TiltedToricTower.TiltedCoordinate ι T j) n).trans
    (congrArg (Ideal.Quotient.mk _) ((ToricTowerRing.ev_X c τ _).trans (congrArg c.1.sh (c.1.mono_single _ _ _)))))
theorem act_tiltCoordinate (γ j) : (TiltedToricTower.σ ι T γ).f (TiltedToricTower.TiltedCoordinate ι T j) = (TiltedToricTower ι T).s (eps (γ j)) * TiltedToricTower.TiltedCoordinate ι T j :=
  tiltCoeff_ext (o := ToricTowerRing.o ι T) fun n => by
    refine Eq.trans ?_ ((map_mul (cf (ToricTowerRing.o ι T) n) _ _).trans (congrArg (· * _) (tiltCoeff_structureMap n _))).symm
    rw [untilt_tiltRoot_eps, ← chi_single]
    exact (congrArg (Ideal.Quotient.mk _) (ToricTowerRing.act_X ι T γ _)).trans (map_mul _ _ _)
theorem ev_r (c : TestObjectOver ι R) (τ : (compatibleRootsFunctor ι T).obj c) (x) : ToricTowerRing.ev c τ (ToricTowerRing.r ι T x) = c.2.1 x :=
  (ToricTowerRing.ev_alg c τ _).trans (c.ro_apply_r x)
theorem θ_e (n c τ w) :
    RelativeTestRingModPow.mk ι c n (c.1.θ (WittVector.map (TiltedToricTower.e c τ).f w)) = ToricTowerModPow.ev n c τ (TiltedToricTower.θ ι T n w) :=
  θ_to c.1 _ (ToricTowerRing.ev_o c τ) n (by simp [span_le]) w
section
variable (h : IntegralPerfectoid p (ToricTowerRing.o ι T (w p 1)))
include h
theorem crp : ∃ r : CorepresentationOver (compatibleRootsFunctor ι T) (TiltedToricTower ι T), r.e = TiltedToricTower.e := by
  refine ⟨⟨TiltedToricTower.e, fun a y => TiltedToricTower.e_nat a y, fun c => ⟨?_, fun f => ?_⟩⟩, rfl⟩
  · rintro ⟨y, τ⟩ ⟨y', τ'⟩ e
    have k := h.to_inj c e
    obtain rfl : y = y' := Subtype.ext (RingHom.ext fun x =>
      (ev_r (Functor.elementsMk _ c y) τ x).symm.trans ((RingHom.congr_fun k _).trans (ev_r (Functor.elementsMk _ c y') τ' x)))
    obtain rfl : τ = τ' := Subtype.ext (funext fun j => (eval_tiltCoordinate (Functor.elementsMk _ c y) τ j).symm.trans
      ((congrArg (fun u : TiltedToricTower ι T ⟶ c.toPf => u.f (TiltedToricTower.TiltedCoordinate ι T j)) e).trans (eval_tiltCoordinate (Functor.elementsMk _ c y) τ' j)))
    rfl
  · obtain ⟨g, e, rfl⟩ := h.to_surj c f
    let f : TiltedToricTower ι T ⟶ c.toPf := tilt.to c g e
    have k : ∀ a, c.sh (c.mono (fun j => f.f (TiltedToricTower.TiltedCoordinate ι T j)) a) = g (ToricTowerRing.X ι T a) := fun a =>
      sub_eq_zero.1 (c.haus _ fun n => by
        have := θ_to' c g e n _ _ (θ_X n a)
        rw [← Pf.map_mono, c.sh_def, ← map_teichmuller]; exact this)
    let y : (ptR ι R).obj c := ⟨g.comp (ToricTowerRing.r ι T), by
      rw [← e, ToricTowerRing.r, ToricTowerRing.o, RingHom.comp_assoc, RingHom.comp_assoc, IntegralBaseChange.ro]; rfl⟩
    let τ : (compatibleRootsFunctor ι T).obj (Functor.elementsMk _ c y) := ⟨fun j => f.f (TiltedToricTower.TiltedCoordinate ι T j), fun j =>
      (congrArg c.sh (c.mono_single _ j 0).symm).trans ((k _).trans (congrArg g (ToricTowerRing.toricTowerRing_X_basis_zero ι T j)))⟩
    have : ToricTowerRing.ev (Functor.elementsMk _ c y) τ = g := toricTowerRing_hom_ext
      (fun a => (RingHom.congr_fun (ToricTowerRing.ev_o (Functor.elementsMk _ c y) τ) a).trans (RingHom.congr_fun e a).symm)
      (ev_r (Functor.elementsMk _ c y) τ) fun a => (ToricTowerRing.ev_X (Functor.elementsMk _ c y) τ a).trans (k a)
    refine ⟨⟨y, τ⟩, ?_⟩
    have a : ∀ g' e', g' = g → tilt.to c g' e' = tilt.to c g e := by rintro _ _ rfl; rfl
    exact a _ _ this
theorem cont (x : (TiltedToricTower ι T).T) (N : ℕ) : ∃ k,
    (∀ γ : Gam p d, (∀ j, (p : ℤ_[p]) ^ k ∣ γ j) → (TiltedToricTower ι T).t ^ N ∣ (TiltedToricTower.σ ι T γ).f x - x) ∧
    ∀ c τ τ', compatibleRootsFunctor.Cl k τ τ' → c.1.t ^ N ∣ (TiltedToricTower.e c τ).f x - (TiltedToricTower.e c τ').f x := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (cf (ToricTowerRing.o ι T) N x)
  obtain ⟨k, a⟩ := ToricTowerRing.act_cont s
  obtain ⟨k', b⟩ := ToricTowerRing.ev_cont s
  refine ⟨max k k', fun γ e => (pow_dvd_pow _ (self_le_prime_pow (p := p) N)).trans ((h.kern N _).1 ?_),
    fun c τ τ' e => (pow_dvd_pow _ (self_le_prime_pow (p := p) N)).trans ?_⟩
  · refine (map_sub (cf (ToricTowerRing.o ι T) N) _ _).trans (sub_eq_zero.2 ?_)
    refine (congrArg (QuotientModP.map (ToricTowerRing.act ι T γ).toRingHom) hs.symm).trans (Eq.trans ?_ hs)
    exact congrArg (Ideal.Quotient.mk _) (a γ fun j => (pow_dvd_pow _ (le_max_left _ _)).trans (e j))
  · have k : ∀ τ, c.1.ρ (c.1.rt N ((TiltedToricTower.e c τ).f x)) = Ideal.Quotient.mk _ (ToricTowerRing.ev c τ s) := fun τ =>
      (tilt.to_spec c.1 _ (ToricTowerRing.ev_o c τ) x N).trans (congrArg (QuotientModP.map (ToricTowerRing.ev c τ)) hs.symm)
    have := c.1.p_dvd_sh.1 (mk_eq.1 ((k τ).trans ((congrArg _
      (b c τ τ' (e.mono (le_max_right _ _)))).trans (k τ').symm)))
    have := pow_dvd_pow_of_dvd this (p ^ N)
    rwa [← map_sub, Pf.iterateRoot_pow_self] at this
theorem A_of : A ι T where
  tf := h.tilt_torsionFree
  cpl := h.tilt_isAdicComplete
  crp := crp h
  evalTiltedCoordinate := eval_tiltCoordinate
  actionTiltedCoordinate := act_tiltCoordinate
  cont := cont h
  ct S _ F hF x := by
    obtain ⟨s, N, e⟩ := hF.fin (TiltedToricTower ι T) h.tilt_torsionFree x
    choose k a b using fun x => cont h x N
    refine ⟨s.sup k, fun γ hγ => ?_, fun c τ τ' hc => e _ c.1.tp.td.1 _ _ fun x hx =>
      b x c τ τ' (hc.mono (Finset.le_sup hx))⟩
    rw [e (TiltedToricTower ι T) h.tilt_torsionFree _ (𝟙 _) fun x hx => a x γ fun j => (pow_dvd_pow _ (Finset.le_sup hx)).trans (hγ j),
      F.map_id]; rfl
  okP S _ _ F _ g f := ⟨{
    S' := S, F' := F, good := g, finitary₂ := f, α := fun _ _ => AddEquiv.refl _, α_nat := fun _ _ _ => rfl
    α_lin := fun _ _ _ _ => rfl, β := AddEquiv.refl _, β_lin := fun _ _ => rfl
    ev_eq := fun _ _ _ => rfl }⟩
end
def fl (a : NatAwayP p) : ℕ := ⌊(a : ℚ)⌋₊
omit hp in
theorem Np_nonneg_or_eq_zero (a : NatAwayP p) : 0 ≤ (a : ℚ) ∨ p = 0 := by
  obtain ⟨n, m, h⟩ := a.2
  refine or_iff_not_imp_right.2 fun e => ?_
  have : (0 : ℚ) < p ^ n := by positivity
  exact (mul_nonneg_iff_of_pos_right this).1 (h ▸ Nat.cast_nonneg m)
theorem nn (a : NatAwayP p) : 0 ≤ (a : ℚ) := (Np_nonneg_or_eq_zero a).resolve_right hp.out.ne_zero
def fr (a : NatAwayP p) : FractionalExponent p := ⟨⟨a - fl a, by
  obtain ⟨n, m, h⟩ := a.2
  have : fl a * p ^ n ≤ m := by
    have : (fl a : ℚ) * p ^ n ≤ m := h ▸ mul_le_mul_of_nonneg_right (Nat.floor_le (nn a)) (by positivity)
    exact_mod_cast this
  exact ⟨n, m - fl a * p ^ n, by push_cast [this]; rw [← h]; ring⟩⟩,
  sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)⟩
theorem natAwayP_floor_add_one (a : NatAwayP p) : fl (iv p 0 + a) = fl a + 1 := by
  simp [fl, iv, add_comm, Nat.floor_add_one (nn a)]
theorem fr_add (a : NatAwayP p) : fr (iv p 0 + a) = fr a := Subtype.ext (Subtype.ext (by
  change ((iv p 0 + a : NatAwayP p) : ℚ) - fl _ = a - fl a
  rw [natAwayP_floor_add_one]; simp [iv]; ring))
omit hp in
theorem fl_eq_zero_of_Ip (a : FractionalExponent p) : fl a.1 = 0 := Nat.floor_eq_zero.2 a.2
theorem fract_fractionalExponent (a : FractionalExponent p) : fr a.1 = a := Subtype.ext (Subtype.ext (by
  change (a.1 : ℚ) - fl _ = _
  rw [fl_eq_zero_of_Ip]; simp))
theorem X_split (a : Fin d → NatAwayP p) : ToricTowerRing.X ι T (.ofAdd a) =
    (∏ j, IntegralBaseChange.r ι (T j) ^ fl (a j)) • ToricTowerRing.X ι T (FractionalExponent.m fun j => fr (a j)) := by
  have : Multiplicative.ofAdd a = (∏ j, ej j 0 ^ fl (a j)) * FractionalExponent.m fun j => fr (a j) := by
    refine Multiplicative.toAdd.injective (funext fun i => Subtype.ext ?_)
    rw [toAdd_mul, toAdd_prod, Pi.add_apply, Finset.sum_apply,
      Finset.sum_eq_single i (fun j _ e => by simp [e.symm]) (by simp)]
    simp [iv, fr]
  rw [this, map_mul, Algebra.smul_def]
  simp only [map_prod, map_pow, ToricTowerRing.toricTowerRing_X_basis_zero]; rfl
open AddMonoidAlgebra in
theorem bas : ∃ b : Module.Basis (Fin d → FractionalExponent p) (IntegralBaseChange ι R) (ToricTowerRing ι T), ∀ a, b a = ToricTowerRing.X ι T (FractionalExponent.m a) := by
  classical
  let v : (Fin d → NatAwayP p) → (Fin d → FractionalExponent p) →₀ IntegralBaseChange ι R := fun a =>
    Finsupp.single (fun j => fr (a j)) (∏ j, IntegralBaseChange.r ι (T j) ^ fl (a j))
  let L : AddMonoidAlgebra (IntegralBaseChange ι R) (Fin d → NatAwayP p) →ₗ[IntegralBaseChange ι R] (Fin d → FractionalExponent p) →₀ IntegralBaseChange ι R :=
    Finsupp.linearCombination _ v ∘ₗ (coeffLinearEquiv _).toLinearMap
  have Ls : ∀ a r, L (single a r) = r • v a := fun a r => Finsupp.linearCombination_single _ _ _
  have hv : ∀ j a, v (Pi.single j (iv p 0) + a) = IntegralBaseChange.r ι (T j) • v a := fun j a => by
    simp only [v, Finsupp.smul_single, smul_eq_mul]
    congr 1
    · funext i
      by_cases e : i = j
      · subst e; simp [fr_add]
      · simp [e]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun j => _ ^ fl (a j)) (Finset.mem_univ j), ← mul_assoc, ← pow_succ']
      congr 1
      · simp [natAwayP_floor_add_one]
      · exact Finset.prod_congr rfl fun i e => by simp [Finset.ne_of_mem_erase e]
  have k : ∀ x ∈ ToricTowerRing.I ι T, ∀ y, L (x * y) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ a b => intro y; rw [add_mul, map_add, a, b, add_zero]
    | smul a x _ b => intro y; rw [smul_eq_mul, mul_comm a, mul_assoc, b]
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro y
      induction y using induction_linear with
      | zero => simp
      | add y y' a b => rw [mul_add, map_add, a, b, add_zero]
      | single a r =>
        rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, of_apply, single_mul_single, Ls, Ls,
          toAdd_ofAdd, hv, one_mul, smul_comm, sub_self]
  let L' : ToricTowerRing ι T →ₗ[IntegralBaseChange ι R] (Fin d → FractionalExponent p) →₀ IntegralBaseChange ι R :=
    ((ToricTowerRing.I ι T).restrictScalars (IntegralBaseChange ι R)).liftQ L (fun x hx => by simpa using k x hx 1) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv (IntegralBaseChange ι R) (ToricTowerRing.I ι T)).symm.toLinearMap
  have LX : ∀ a, L' (ToricTowerRing.X ι T (FractionalExponent.m a)) = Finsupp.single a 1 := fun a =>
    (Ls _ 1).trans (by simp [v, fl_eq_zero_of_Ip, fract_fractionalExponent])
  refine ⟨Module.Basis.mk (v := fun a => ToricTowerRing.X ι T (FractionalExponent.m a))
    (LinearIndependent.of_comp L' ?_) fun x _ => ?_, fun a => Module.Basis.mk_apply _ _ _⟩
  · convert (Finsupp.basisSingleOne (R := IntegralBaseChange ι R) (ι := Fin d → FractionalExponent p)).linearIndependent using 1
    funext a; simp [LX]
  · induction x using ToricTowerRing.ind with
    | h0 => exact zero_mem _
    | ha x y a b => exact add_mem (a trivial) (b trivial)
    | h r a =>
      rw [← Algebra.smul_def, show ToricTowerRing.X ι T a = _ from X_split a.toAdd]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
theorem C_of (h : IntegralPerfectoid p (ToricTowerRing.o ι T (w p 1))) : C ι T where
  bas := bas
  tf := h.tf
  tfR x e := by
    obtain ⟨b, -⟩ := bas (ι := ι) (T := T)
    let a : Fin d → FractionalExponent p := fun _ => fr 0
    have := h.tf (x • b a) (by
      rw [← map_natCast (algebraMap (IntegralBaseChange ι R) _), ← Algebra.smul_def, smul_smul, e, zero_smul])
    simpa using congrArg (fun y => b.repr y a) this
  surj := h.θ_surj
  ker := h.θ_ker
  ker1 := Ideal.ext fun x => (h.tiltCoeff_zero_eq_zero_iff x).trans mem_span_singleton.symm
  surj1 := h.surj0
  θ_s := θ_s
  θ_X := θ_X
  θ_σ n γ w := θ_map (ToricTowerRing.act ι T γ).toRingHom (RingHom.ext (ToricTowerRing.act_o ι T γ)) n (by simp [span_le]) w
  θ_e := θ_e
theorem chgAll : ChgAll p := fun {R₀ _} ι {d R R' _ _ _ _} T {T'} φ h => by
  have act : ∀ γ x, ToricTowerRing.map ι φ h (ToricTowerRing.act ι T γ x) = ToricTowerRing.act ι T' γ (ToricTowerRing.map ι φ h x) := fun γ =>
    RingHom.congr_fun (ToricTowerRing.ext (f := (ToricTowerRing.map ι φ h).comp (ToricTowerRing.act ι T γ).toRingHom)
      (g := (ToricTowerRing.act ι T' γ).toRingHom.comp (ToricTowerRing.map ι φ h)) (fun a => by simp [ToricTowerRing.map_alg]) fun a => by
        have := RingHom.congr_fun (ToricTowerRing.map_o ι φ h) (chi γ a)
        simpa [ToricTowerRing.map_X, ToricTowerRing.act_X] using congrArg (· * ToricTowerRing.X ι T' a) this)
  have ev : ∀ c τ x, ToricTowerRing.ev c τ (ToricTowerRing.map ι φ h x) = ToricTowerRing.ev _ (compatibleRootsFunctor.G φ h τ) x := fun c τ =>
    RingHom.congr_fun (toricTowerRing_hom_ext (f := (ToricTowerRing.ev c τ).comp (ToricTowerRing.map ι φ h)) (fun a => by
      rw [RingHom.comp_apply, ← RingHom.comp_apply (ToricTowerRing.map ι φ h), ToricTowerRing.map_o, ← RingHom.comp_apply, ToricTowerRing.ev_o]
      exact (RingHom.congr_fun (ToricTowerRing.ev_o _ (compatibleRootsFunctor.G φ h τ)) a).symm) (fun a =>
      (congrArg (ToricTowerRing.ev c τ) ((ToricTowerRing.map_alg ι φ h _).trans (congrArg _ (IntegralBaseChange.map_r ι φ a)))).trans
        ((ev_r c τ _).trans (ev_r _ (compatibleRootsFunctor.G φ h τ) a).symm)) fun a =>
      (congrArg (ToricTowerRing.ev c τ) (ToricTowerRing.map_X ι φ h a)).trans
        ((ToricTowerRing.ev_X c τ a).trans (ToricTowerRing.ev_X _ (compatibleRootsFunctor.G φ h τ) a).symm))
  refine ⟨act, ev, fun γ => ?_, fun c τ => (tilt.map_to c.1 _ _ _ _ _ _ fun x => (ev c τ x).symm).symm,
    fun n w x e => (θ_map _ (ToricTowerRing.map_o ι φ h) n (by simp [span_le]) w).trans ?_⟩
  · exact (tilt.map_comp _ _ ((ToricTowerRing.map ι φ h).comp (ToricTowerRing.act ι T γ).toRingHom) _ _
      ((congrArg (ToricTowerRing.map ι φ h).comp (RingHom.ext (f := (ToricTowerRing.act ι T γ).toRingHom.comp (ToricTowerRing.o ι T))
        (ToricTowerRing.act_o ι T γ))).trans (ToricTowerRing.map_o ι φ h))
      fun _ => rfl).symm.trans (tilt.map_comp _ _ _ _ _ _ (act γ))
  · exact congrArg (Ideal.quotientMap _ _ _) e
end
end PerfectRingCohomology.L
end
section

open CategoryTheory Ideal PadicHodge WittVector

namespace PerfectRingCohomology.L
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R'] {T : Fin d → R}
theorem quot (B : Pf p) (a b : Ainf p) {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    (σ : Ainf p →+* S) (π : WittVector p B.T →+* A) (hs : Function.Surjective π)
    (hk : RingHom.ker π = span {WittVector.map B.s a, WittVector.map B.s b})
    (hσ : ∀ x, π (WittVector.map B.s x) = algebraMap S A (σ x)) :
    ∃ u : (WittVectorFunctor p ⋙ qf (span {a, b})).obj B →ₛₗ[σ] A, Function.Bijective u ∧
      ∀ w : B.W, u (Submodule.Quotient.mk w) = π w := by
  let l : B.W →ₛₗ[σ] A := ⟨⟨π, map_add π⟩, fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def, ← hσ]; exact map_mul π _ _⟩
  have k : LinearMap.ker l = (span {a, b} : Ideal (Ainf p)) • (⊤ : Submodule (Ainf p) B.W) := by
    rw [smul_top_eq_map, map_span, Set.image_pair]
    exact Submodule.ext fun x => SetLike.ext_iff.1 hk x
  refine ⟨Submodule.liftQ _ l k.ge, ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ k.le),
    fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨Submodule.Quotient.mk x, rfl⟩
theorem ker_theta_mod_p_pow (c : PerfectTestObject p) (n : ℕ) : RingHom.ker ((Ideal.Quotient.mk (span {(p : c.A) ^ n})).comp c.θ) =
    span {WittVector.map c.s ((p : Ainf p) ^ n), WittVector.map c.s (xi p)} := by
  rw [← RingHom.comap_ker, mk_ker, ← map_natCast c.θ, ← map_pow, ← Set.image_singleton, ← map_span,
    comap_map_of_surjective _ c.surj, ← RingHom.ker_eq_comap_bot, c.ker, map_pow, map_natCast,
    span_insert]
theorem exA (c : TestObjectOver ι R) (n : ℕ) (a b : Ainf p)
    (h : span {WittVector.map c.1.s ((p : Ainf p) ^ n), WittVector.map c.1.s (xi p)} =
      span {WittVector.map c.1.s a, WittVector.map c.1.s b}) :
    ∃ u : (WittVectorFunctor p ⋙ qf (span {a, b})).obj c.1.toPf →ₛₗ[algebraMap (Ainf p) (IntegralBaseChange ι R)] RelativeTestRingModPow ι c n,
      Function.Bijective u ∧ ∀ w : c.1.W, u (Submodule.Quotient.mk w) = RelativeTestRingModPow.mk ι c n (c.1.θ w) :=
  quot c.1.toPf a b _ ((RelativeTestRingModPow.mk ι c n).comp c.1.θ) (Ideal.Quotient.mk_surjective.comp c.1.surj)
    ((ker_theta_mod_p_pow c.1 n).trans h) fun x => congrArg (RelativeTestRingModPow.mk ι c n)
      ((RingHom.congr_fun c.1.ho x).symm.trans (c.ro_apply_o _).symm)
theorem pair_sub {A : Type} [CommRing A] (a b : A) : span {a, a - b} = span {a, b} :=
  Ideal.ext fun x => by
    simp only [mem_span_pair]
    exact ⟨fun ⟨u, v, h⟩ => ⟨u + v, -v, by linear_combination h⟩,
      fun ⟨u, v, h⟩ => ⟨u + v, -v, by linear_combination h⟩⟩
theorem mod_pow_coefficient_comparison_all : ModPowCoefficientComparisonAll p := fun {R₀ _} ι R _ _ => by
  refine ⟨fun n => ?_, ?_⟩
  · choose a h1 h2 using fun c : TestObjectOver ι R => exA c n _ _ rfl
    refine ⟨a, h1, h2, fun {c c'} u x => ?_⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (h2 c' _).trans ((congrArg (RelativeTestRingModPow.mk ι c' n) (RingHom.congr_fun u.1.hθ w).symm).trans
      (congrArg ((RelativeModPowFunctor ι R n).map u) (h2 c w).symm))
  · choose a h1 h2 using fun c : TestObjectOver ι R => exA c 1 p (tm (pb p)) (by
      rw [pow_one, xi, map_sub]; exact pair_sub _ _)
    refine ⟨a, h1, h2, fun {c c'} u x => ?_⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (h2 c' _).trans ((congrArg (RelativeTestRingModPow.mk ι c' 1) (RingHom.congr_fun u.1.hθ w).symm).trans
      (congrArg ((RelativeModPowFunctor ι R 1).map u) (h2 c w).symm))
theorem exists_bijective_An_Bp_Sq (h : C ι T) (n : ℕ) :
    ∃ u : (UntiltModPowFunctor p n).obj (TiltedToricTower ι T) →ₛₗ[algebraMap (Ainf p) (IntegralBaseChange ι R)] ToricTowerModPow ι T n, Function.Bijective u ∧
      ∀ w : (TiltedToricTower ι T).W, u (Submodule.Quotient.mk w) = TiltedToricTower.θ ι T n w :=
  quot (TiltedToricTower ι T) _ _ _ (TiltedToricTower.θ ι T n) (h.surj n) ((h.ker n).trans (by rw [map_pow, map_natCast])) (h.θ_s n)
theorem okA (h : C ι T) (n : ℕ) (g : Good (UntiltModPowFunctor p n)) (f : IsFinitaryFunctor (UntiltModPowFunctor p n)) : (toricTowerModPowData ι T n).Ok := by
  obtain ⟨a, h1, h2, h3⟩ := (mod_pow_coefficient_comparison_all ι R).an n
  obtain ⟨b, k1, k2⟩ := exists_bijective_An_Bp_Sq h n
  let β := (AddEquiv.ofBijective b.toAddMonoidHom k1).symm
  have e : ∀ x, b (β x) = x := (AddEquiv.ofBijective b.toAddMonoidHom k1).apply_symm_apply
  refine ⟨{
    S' := Ainf p, F' := UntiltModPowFunctor p n, good := g, finitary₂ := f
    α := fun c _ => AddEquiv.ofBijective (a c).toAddMonoidHom (h1 c)
    α_nat := fun u _ x => h3 u x
    α_lin := fun c _ r x => (a c).map_smulₛₗ r x
    β := β
    β_lin := fun r x => k1.1 ((e _).trans (Eq.trans
      (congrArg (fun y : ToricTowerModPow ι T n => algebraMap (Ainf p) (IntegralBaseChange ι R) r • y) (e x).symm) (b.map_smulₛₗ r (β x)).symm))
    ev_eq := fun c τ x => ?_ }⟩
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (β x)
  have : x = TiltedToricTower.θ ι T n w := (e x).symm.trans ((congrArg b hw.symm).trans (k2 w))
  exact (congrArg (ToricTowerModPow.ev n c τ) this).trans ((h.θ_e n c τ w).symm.trans ((h2 c _).symm.trans
    (congrArg (fun y => a c ((UntiltModPowFunctor p n).map (TiltedToricTower.e c τ) y)) hw)))
theorem ac : ChartCohomologyComparison p := fun ι _ _ _ _ T h =>
  have k := integralPerfectoid_toricTowerRing ι T h.2
  ⟨A_of k, C_of k, okA (C_of k)⟩
theorem RO_map_id_apply (x : IntegralBaseChange ι R) : IntegralBaseChange.map ι (AlgHom.id R₀ R) x = x :=
  RingHom.congr_fun (IntegralBaseChange.ext (g := RingHom.id _) (IntegralBaseChange.map_o ι _) (IntegralBaseChange.map_r ι _)) x
theorem RO_map_comp_apply {R'' : Type} [CommRing R''] [Algebra R₀ R''] (φ : R →ₐ[R₀] R') (ψ : R' →ₐ[R₀] R'')
    (x : IntegralBaseChange ι R) : IntegralBaseChange.map ι (ψ.comp φ) x = IntegralBaseChange.map ι ψ (IntegralBaseChange.map ι φ x) :=
  RingHom.congr_fun (IntegralBaseChange.ext (g := (IntegralBaseChange.map ι ψ).comp (IntegralBaseChange.map ι φ))
    (fun a => by simp [IntegralBaseChange.map_o]) fun a => by simp [IntegralBaseChange.map_r]) x
theorem Sr_map_id (h) (x : ToricTowerRing ι T) : ToricTowerRing.map ι (AlgHom.id R₀ R) h x = x :=
  RingHom.congr_fun (ToricTowerRing.ext (g := RingHom.id _)
    (fun a => by simp [ToricTowerRing.map_alg, RO_map_id_apply]) (ToricTowerRing.map_X ι _ h)) x
theorem Sr_map_comp {R'' : Type} [CommRing R''] [Algebra R₀ R''] {T' : Fin d → R'} {T'' : Fin d → R''}
    (φ : R →ₐ[R₀] R') (ψ : R' →ₐ[R₀] R'') (h : ∀ j, φ (T j) = T' j) (h' : ∀ j, ψ (T' j) = T'' j) (h'')
    (x : ToricTowerRing ι T) : ToricTowerRing.map ι (ψ.comp φ) h'' x = ToricTowerRing.map ι ψ h' (ToricTowerRing.map ι φ h x) :=
  RingHom.congr_fun (ToricTowerRing.ext (g := (ToricTowerRing.map ι ψ h').comp (ToricTowerRing.map ι φ h))
    (fun a => by simp [ToricTowerRing.map_alg, RO_map_comp_apply]) fun a => by simp [ToricTowerRing.map_X]) x
end
end PerfectRingCohomology.L
end
section

open CategoryTheory Ideal PadicHodge WittVector Polynomial

namespace PerfectRingCohomology.L
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
theorem pow_dvd_tm_sub_tm {C : Pf p} {A : Type} [CommRing A] (π : WittVector p C.T →+* A) (n N : ℕ)
    (h : π (C.tm C.t) ^ N = 0) {a b : C.T} (e : C.t ^ (N * p ^ n) ∣ a - b) :
    (p : A) ^ n ∣ π (C.tm a) - π (C.tm b) := by
  have := map_dvd (C.rt n) e
  rw [pow_mul, C.iterateRoot_of_pow, map_sub] at this
  obtain ⟨z, hz⟩ := this
  have k := map_dvd π (C.prime_dvd_teichmuller_add_sub (C.rt n b) (C.t ^ N * z))
  rw [← hz, add_sub_cancel, hz] at k
  simp only [map_natCast, map_sub, map_add, map_mul, map_pow, h, zero_mul, add_zero] at k
  have := dvd_sub_pow_of_dvd_sub k n
  rw [← map_pow π, ← map_pow π, ← map_pow C.tm, ← map_pow C.tm, C.iterateRoot_pow_self, C.iterateRoot_pow_self] at this
  exact (pow_dvd_pow _ n.le_succ).trans this
theorem W_fin (B : Pf p) (N M n : ℕ) (hn : n ≤ M) : ∀ w : WittVector p B.T, ∃ s : Finset B.T,
    ∀ (C : Pf p) (f g : B ⟶ C), (∀ x ∈ s, C.t ^ (N * p ^ M) ∣ f.f x - g.f x) →
    ∀ (A : Type) [CommRing A] (π : WittVector p C.T →+* A), π (C.tm C.t) ^ N = 0 →
    (p : A) ^ n ∣ π (WittVector.map f.f w) - π (WittVector.map g.f w) := by
  classical
  induction n with
  | zero => exact fun w => ⟨∅, by simp⟩
  | succ n ih =>
    intro w
    obtain ⟨y, hy⟩ := B.W_split w
    obtain ⟨s, hs⟩ := ih (by omega) y
    refine ⟨insert (B.c0 w) s, fun C f g e A _ π h => ?_⟩
    have a := (pow_dvd_pow _ hn).trans (pow_dvd_tm_sub_tm π M N h (e _ (Finset.mem_insert_self _ _)))
    have b := mul_dvd_mul_left (p : A) (hs C f g (fun x hx => e x (Finset.mem_insert_of_mem hx)) A π h)
    rw [← pow_succ'] at b
    rw [hy]
    simp only [map_add, map_mul, map_natCast, map_teichmuller]
    convert dvd_add a b using 1; ring
theorem W_prod {J : Type} {B : Pf p} {C : J → Pf p} (f : ∀ j, B ⟶ C j)
    (h : Function.Bijective fun x j => (f j).f x) :
    Function.Bijective fun (x : WittVector p B.T) j => WittVector.map (f j).f x := by
  refine ⟨fun x y e => WittVector.ext fun n => h.1 (funext fun j =>
    congrArg (fun w => w.coeff n) (congrFun e j)), fun y => ?_⟩
  choose x hx using fun n => h.2 fun j => (y j).coeff n
  exact ⟨WittVector.mk p x, funext fun j => WittVector.ext fun n => congrFun (hx n) j⟩
theorem q_prod {S J : Type} [CommRing S] [Finite J] (I : Ideal S) {M : ModuleCat.{0} S}
    {N : J → ModuleCat.{0} S} (f : ∀ j, M ⟶ N j) (h : Function.Bijective fun x j => f j x) :
    Function.Bijective fun x j => (qf I).map (f j) x := by
  classical
  have := Fintype.ofFinite J
  let e := LinearEquiv.ofBijective (LinearMap.pi fun j => (f j).hom) h
  refine ⟨fun x y k => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (Submodule.Quotient.eq _).2 ?_
    rw [← e.symm_apply_apply (x - y), ← Finset.univ_sum_single (e (x - y)), map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have : e (x - y) j ∈ I • (⊤ : Submodule S (N j)) := by
      rw [map_sub]; exact (Submodule.Quotient.eq _).1 (congrFun k j)
    exact Submodule.smul_top_le_comap_smul_top I (e.symm.toLinearMap ∘ₗ LinearMap.single S _ j) this
  · choose z hz using fun j => Submodule.Quotient.mk_surjective _ (y j)
    obtain ⟨x, hx⟩ := h.2 z
    exact ⟨Submodule.Quotient.mk x, funext fun j =>
      (congrArg Submodule.Quotient.mk (congrFun hx j)).trans (hz j)⟩
theorem isFinitaryFunctor_wittVector_quotient (I : Ideal (Ainf p)) (n : ℕ) (h1 : (p : Ainf p) ^ n ∈ I) (h2 : tm (pb p) ^ n ∈ I) :
    IsFinitaryFunctor (WittVectorFunctor p ⋙ qf I) where
  fin B _ b := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨s, hs⟩ := W_fin B n n n le_rfl w
    refine ⟨s, n * p ^ n, fun C _ f g e => (Submodule.Quotient.eq _).2 ?_⟩
    have k : ∀ a ∈ I, Ideal.Quotient.mk (I.map (WittVector.map C.s)) (WittVector.map C.s a) = 0 :=
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (mem_map_of_mem _ ha)
    have := hs C f g e _ (Ideal.Quotient.mk (I.map (WittVector.map C.s))) (by
      simpa [map_teichmuller] using k _ h2)
    rw [show (p : _ ⧸ I.map (WittVector.map C.s)) ^ n = 0 by simpa using k _ h1, zero_dvd_iff,
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at this
    exact (smul_top_eq_map (S := C.W) I).ge this
  prod J _ B C f _ h := q_prod I (fun j => (WittVectorFunctor p).map (f j)) (W_prod f h)
theorem isFinitaryFunctor_comp_finsupp (S : Type) [CommRing S] (F : Pf p ⥤ ModuleCat.{0} S) (J : Type) (h : IsFinitaryFunctor F) :
    IsFinitaryFunctor (F ⋙ sf S J) where
  fin B hB (b : J →₀ F.obj B) := by
    classical
    choose s N e using h.fin B hB
    refine ⟨b.support.biUnion fun j => s (b j), b.support.sup fun j => N (b j), fun C hC f g k =>
      Finsupp.ext fun j => ?_⟩
    change F.map f (b j) = F.map g (b j)
    by_cases hj : j ∈ b.support
    · exact e _ C hC f g fun x hx => (pow_dvd_pow _ (Finset.le_sup (f := fun j => N (b j)) hj)).trans
        (k x (Finset.mem_biUnion.2 ⟨j, hj, hx⟩))
    · rw [Finsupp.notMem_support_iff.1 hj, map_zero, map_zero]
  prod K _ B C f hC e := by
    classical
    have := Fintype.ofFinite K
    have k := h.prod K B C f hC e
    refine ⟨fun x y a => Finsupp.ext fun j => k.1 (funext fun i =>
      congrArg (fun z : J →₀ F.obj (C i) => z j) (congrFun a i)), fun (y : ∀ i, J →₀ F.obj (C i)) => ?_⟩
    choose x hx using fun j => k.2 fun i => y i j
    refine ⟨Finsupp.onFinset (Finset.univ.biUnion fun i => (y i).support) x fun j hj => ?_,
      funext fun i => Finsupp.ext fun j => congrFun (hx j) i⟩
    by_contra hn
    refine hj (k.1 ((hx j).trans (funext fun i => ?_)))
    refine Eq.trans ?_ (map_zero (F.map (f i)).hom).symm
    exact Finsupp.notMem_support_iff.1 fun a => hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, a⟩)
def E (B : Pf p) (n : ℕ) : (WittVector p B.T)[X] →+* B.AmaxModPow n :=
  (B.mq n).toRingHom.comp ((G.ι B).comp B.ev.toRingHom)
theorem E_surj (B : Pf p) (n : ℕ) : Function.Surjective (E B n) := fun z => by
  have : ∀ k (m : B.M), ∃ y, (p : B.M) ^ k ∣ G.ι B y - m := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro m
      obtain ⟨y, c, h⟩ : ∃ y, ∃ c : B.M, m - G.ι B y = p * c := G.near B m
      obtain ⟨y', d, h'⟩ := ih c
      exact ⟨y + p * y', d, by
        rw [map_add, map_mul, map_natCast]; linear_combination (p : B.M) * h' - h⟩
  obtain ⟨m, rfl⟩ := B.amaxQuotientMk_surjective n z
  obtain ⟨y, h⟩ := this n m
  obtain ⟨P, rfl⟩ := G.ev_surj B y
  exact ⟨P, (G.amaxModPow_mk_eq_iff B n _ _).2 h⟩
theorem E_zero (B : Pf p) (n : ℕ) (P) : E B n P = 0 ↔ (p : B.M0) ^ n ∣ B.ev P := by
  refine (G.amaxModPow_mk_eq_zero_iff B n _).trans ⟨?_, fun h => by simpa using map_dvd (G.ι B) h⟩
  change _ ∣ G.ι B (B.ev P) → _
  generalize B.ev P = y
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rintro ⟨m, h⟩
    obtain ⟨y, rfl⟩ := G.ι_dvd B y (((p : B.M) ^ n * m : B.M)) (h.trans (by rw [pow_succ', mul_assoc]; rfl))
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih y ⟨m, sub_eq_zero.1 (G.amax_eq_zero_of_p_mul_eq_zero B _ ?_)⟩)
    rw [map_mul, map_natCast] at h
    linear_combination h
theorem mP_alg {B C : Pf p} (f : B.T →+* C.T) (r) :
    Pf.mP f (algebraMap (WittVector p B.T) B.WittAwayP r) = algebraMap _ C.WittAwayP (WittVector.map f r) := IsLocalization.map_eq _ _
theorem mP_ev {B C : Pf p} (f : B ⟶ C) (P) :
    Pf.mP f.f (B.ev P : B.M0) = (C.ev (P.map (WittVector.map f.f)) : C.M0) := by
  have u : Pf.mP f.f B.u = C.u := (G.p_unit C).mul_left_cancel (by
    rw [G.pu, ← map_natCast (Pf.mP f.f), ← map_mul, G.pu, mP_alg, map_teichmuller]
    exact congrArg _ (congrArg _ f.map_t))
  rw [G.ev_val, G.ev_val, hom_eval₂, eval₂_map, u]
  exact congrArg (fun φ => P.eval₂ φ C.u) (RingHom.ext (mP_alg f.f))
theorem E_map {B C : Pf p} (f : B ⟶ C) (n : ℕ) (P) :
    Pf.Mqm f n (E B n P) = E C n (P.map (WittVector.map f.f)) :=
  (Pf.amaxQuotientMap_mk f n _).trans (congrArg (C.mq n) ((compMap_of _ _ _ _ _).trans
    (congrArg (G.ι C) (Subtype.ext (mP_ev f P)))))
theorem E_p (B : Pf p) (n : ℕ) : (p : B.AmaxModPow n) ^ n = 0 := by
  simpa using (E_zero B n (p ^ n)).2 (by simp)
theorem E_t (B : Pf p) (n : ℕ) : E B n (Polynomial.C (B.tm B.t)) ^ n = 0 := by
  have : B.ev (Polynomial.C (B.tm B.t)) = p * B.u0 := Subtype.ext (by
    rw [G.ev_C]; exact (G.pu B).symm.trans (by simp [Pf.u0]))
  rw [← map_pow, E_zero, map_pow, this, mul_pow]
  exact dvd_mul_right _ _
theorem poly_pi {J A : Type} [Finite J] [CommRing A] {A' : J → Type} [∀ j, CommRing (A' j)]
    (f : ∀ j, A →+* A' j) (h : Function.Bijective fun x j => f j x) (Q : ∀ j, (A' j)[X]) :
    ∃ P : A[X], ∀ j, P.map (f j) = Q j := by
  have := Fintype.ofFinite J
  choose a ha using fun n => h.2 fun j => (Q j).coeff n
  let D := Finset.univ.sup fun j => (Q j).natDegree
  refine ⟨∑ n ∈ Finset.range (D + 1), monomial n (a n), fun j => ?_⟩
  rw [(Q j).as_sum_range' (D + 1) (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (Q j).natDegree)
    (Finset.mem_univ j))), Polynomial.map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_monomial]; exact congrArg _ (congrFun (ha n) j)
theorem isFinitaryFunctor_amaxModPow (n : ℕ) : IsFinitaryFunctor (AmaxModPowFunctor p n) where
  fin B _ b := by
    classical
    obtain ⟨P, rfl⟩ := E_surj B n b
    choose s hs using W_fin B n n n le_rfl
    refine ⟨P.support.biUnion fun i => s (P.coeff i), n * p ^ n, fun C _ f g e => ?_⟩
    refine (E_map f n P).trans (Eq.trans ?_ (E_map g n P).symm)
    rw [P.as_sum_support_C_mul_X_pow]
    simp only [Polynomial.map_sum, map_sum, Polynomial.map_mul, map_mul, map_C, Polynomial.map_pow, map_X]
    refine Finset.sum_congr rfl fun i hi => congrArg (· * _) ?_
    have := hs (P.coeff i) C f g (fun x hx => e x (Finset.mem_biUnion.2 ⟨i, hi, hx⟩)) _
      ((E C n).comp Polynomial.C) (E_t C n)
    rwa [E_p, zero_dvd_iff, sub_eq_zero] at this
  prod J _ B C f _ h := by
    have k := W_prod f h
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · have e : ∀ j, Pf.Mqm (f j) n (show B.AmaxModPow n from x - y) = 0 := fun j =>
        (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun e j))
      refine sub_eq_zero.1 ?_
      generalize x - y = x at e
      obtain ⟨P, rfl⟩ := E_surj B n x
      choose z hz using fun j => (E_zero _ n _).1 ((E_map (f j) n P).symm.trans (e j))
      choose Q hQ using fun j => G.ev_surj _ (z j)
      obtain ⟨Q', hQ'⟩ := poly_pi _ k Q
      refine (E_zero B n P).2 ⟨B.ev Q', sub_eq_zero.1 (Subtype.ext ?_)⟩
      have : ∀ j, Pf.mP (f j).f (B.ev (P - p ^ n * Q') : B.M0) = 0 := fun j => by
        rw [mP_ev]
        simp [hz, hQ', hQ]
      simp only [map_sub, map_mul, map_pow, map_natCast] at this
      generalize ((B.ev P - p ^ n * B.ev Q' : B.M0) : B.WittAwayP) = v at this
      obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (p : WittVector p B.T)) v
      have : a = 0 := k.1 (funext fun j => G.wp_inj (C j) (by
        rw [← mP_alg, ← ha, map_mul, this, zero_mul]; simp))
      rw [this, map_zero] at ha
      exact (IsLocalization.map_units B.WittAwayP s).mul_left_eq_zero.1 ha
    · choose Q hQ using fun j => E_surj (C j) n (y j)
      obtain ⟨P, hP⟩ := poly_pi _ k Q
      exact ⟨E B n P, funext fun j => (E_map (f j) n P).trans (by rw [hP, hQ])⟩
theorem fntAll : FinitaryCoefficientFunctors p where
  ft := isFinitaryFunctor_wittVector_quotient _ 1 (subset_span (by simp)) (subset_span (by simp))
  an n := isFinitaryFunctor_wittVector_quotient _ n (subset_span (by simp)) (by
    obtain ⟨c, h⟩ := sub_dvd_pow_sub_pow (p : Ainf p) (tm (pb p)) n
    exact mem_span_pair.2 ⟨1, -c, by rw [xi]; linear_combination h⟩)
  mn := isFinitaryFunctor_amaxModPow
  sum := isFinitaryFunctor_comp_finsupp
end
end PerfectRingCohomology.L
end
section

open CategoryTheory Function Ideal PadicHodge WittVector
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R : Type} [CommRing R] [Algebra R₀ R] {S : Type} [CommRing S] {T : Fin d → R}
namespace LC
theorem two (c : PerfectTestObject p) {e : c.T} (he : IsIdempotentElem e) : ∃ (c' : Bool → PerfectTestObject p) (a : ∀ j, c ⟶ c' j),
    (a true).f.f e = 1 ∧ (a false).f.f e = 0 ∧ Bijective fun x j => (a j).f.f x := by
  obtain ⟨c₁, a₁, s₁, k₁, -⟩ := piece.ob c e he
  obtain ⟨c₂, a₂, s₂, k₂, -⟩ := piece.ob c (1 - e) he.one_sub
  rw [sub_sub_cancel] at k₂
  have h₁ : a₁.f.f e = 1 := by
    have : a₁.f.f (1 - e) = 0 := by rw [← RingHom.mem_ker, k₁]; exact mem_span_singleton_self _
    rw [map_sub, map_one] at this
    exact (sub_eq_zero.1 this).symm
  have h₂ : a₂.f.f e = 0 := by rw [← RingHom.mem_ker, k₂]; exact mem_span_singleton_self _
  refine ⟨fun j => Bool.rec c₂ c₁ j, fun j => Bool.rec a₂ a₁ j, h₁, h₂, fun x y k => ?_, fun v => ?_⟩
  · have e₁ : x - y ∈ span {1 - e} := by
      rw [← k₁, RingHom.mem_ker, map_sub]; exact sub_eq_zero.2 (congrFun k true)
    have e₂ : x - y ∈ span {e} := by
      rw [← k₂, RingHom.mem_ker, map_sub]; exact sub_eq_zero.2 (congrFun k false)
    obtain ⟨u, hu⟩ := mem_span_singleton'.1 e₁
    obtain ⟨v, hv⟩ := mem_span_singleton'.1 e₂
    linear_combination -e * hu - (1 - e) * hv + (-u - v) * he.eq
  · obtain ⟨x, hx⟩ := s₁ (v true)
    obtain ⟨y, hy⟩ := s₂ (v false)
    refine ⟨e * x + (1 - e) * y, funext fun j => ?_⟩
    cases j
    · change a₂.f.f _ = _
      simp [h₂, hy]
    · change a₁.f.f _ = _
      simp [h₁, hx]
theorem sep {F : Pf p ⥤ ModuleCat.{0} S} (hF : IsFinitaryFunctor F) (c : PerfectTestObject p) (y : F.obj c.toPf)
    (h : ∀ q, ∃ e ∈ (c.ult q).U, ∀ (c' : PerfectTestObject p) (a : c ⟶ c'), a.f.f e = 1 → F.map a.f y = 0) :
    y = 0 := by
  have := c.ind (fun e => ∀ (c' : PerfectTestObject p) (a : c ⟶ c'), a.f.f e = 1 → F.map a.f y = 0)
    (fun c' a e => ?_) (fun e e' he _ g g' c' a k => ?_) h c (𝟙 c) (map_one _)
  · exact (F.map_id_apply _ y).symm.trans this
  · have : Subsingleton c'.T := subsingleton_of_zero_eq_one ((map_zero _).symm.trans e)
    exact (hF.prod Empty c'.toPf (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, funext fun j => j.elim⟩⟩).1
      (funext fun j => j.elim)
  · obtain ⟨c'', b, h₁, h₂, hb⟩ := two c' (he.map a.f.f)
    refine (hF.prod Bool c'.toPf (fun j => (c'' j).toPf) (fun j => (b j).f)
      (fun j => (c'' j).tp.td.1) hb).1 (funext fun j => ?_)
    refine (F.map_comp_apply _ _ y).symm.trans (Eq.trans ?_ (map_zero _).symm)
    cases j
    · refine g' _ (a ≫ b false) ?_
      have := congrArg (b false).f.f k
      simp only [map_add, map_mul, map_sub, map_one, h₂, sub_zero, one_mul, zero_add] at this
      exact this
    · exact g _ (a ≫ b true) h₁
theorem sharp_root_act_eq_zeta_pow_mul {c : TestObjectOver ι R} (γ : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) (k j) :
    c.1.sh (c.1.rt k ((compatibleRootsFunctor.act γ τ).1 j)) =
      c.1.o (zeta p k) ^ (PadicInt.toZModPow k (γ j)).val * c.1.sh (c.1.rt k (τ.1 j)) := by
  change c.1.sh (c.1.rt k (c.1.s _ * _)) = _
  rw [map_mul, map_mul, ← c.1.structureMap_tiltRoot, (basic c.1).sh_s, untilt_tiltRoot_eps, map_pow]
theorem act_act {c : TestObjectOver ι R} (γ γ' : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) :
    compatibleRootsFunctor.act γ (compatibleRootsFunctor.act γ' τ) = compatibleRootsFunctor.act (γ + γ') τ := Subtype.ext (funext fun j => by
  change c.1.s _ * (c.1.s _ * _) = c.1.s (eps (γ j + γ' j)) * _
  rw [eps_add, map_mul, mul_assoc])
theorem act_map {c c' : TestObjectOver ι R} (a : c ⟶ c') (γ : Gam p d) (τ : (compatibleRootsFunctor ι T).obj c) :
    (compatibleRootsFunctor ι T).map a (compatibleRootsFunctor.act γ τ) = compatibleRootsFunctor.act γ ((compatibleRootsFunctor ι T).map a τ) := Subtype.ext (funext fun j => by
  change a.1.f.f (c.1.s _ * _) = c'.1.s _ * _
  rw [map_mul, ← a.1.f.hs]; rfl)
theorem near_eq (c : PerfectTestObject p) {k : ℕ} (hζ : IsPrimitiveRoot (zeta p k) (p ^ k)) {u : c.A} (hu : IsUnit u)
    {q} {a b : ZMod (p ^ k)}
    (h : c.Near c.θ q (c.o (zeta p k) ^ a.val * u) (c.o (zeta p k) ^ b.val * u)) : a = b := by
  obtain ⟨e, he, hq, h⟩ := h
  have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  by_contra ne
  obtain ⟨N, hN⟩ := U.fin_dvd (fun i : Fin (p ^ k) => zeta p k ^ i.1) fun i j h =>
    Fin.ext (hζ.pow_inj i.2 j.2 h)
  obtain ⟨y, hy⟩ : c.o (zeta p k) ^ a.val - c.o (zeta p k) ^ b.val ∣ (p : c.A) ^ N := by
    simpa using map_dvd c.o (hN ⟨_, a.val_lt⟩ ⟨_, b.val_lt⟩ fun k =>
      ne (ZMod.val_injective _ (Fin.mk.inj k)))
  rw [← mul_assoc, ← mul_assoc] at h
  have h := hu.mul_right_cancel h
  refine hq (Eq.symm (mem_nonZeroDivisors_iff_left.1 (pow_mem (mem_nonZeroDivisors_iff_left.2 c.nzd) N)
    (c.sh e) (by rw [hy, c.sh_def]; linear_combination y * h)) ▸ zero_mem _)
theorem rel_cong (hT : ∀ j, IsUnit (T j)) (prim : ∀ k, IsPrimitiveRoot (zeta p k) (p ^ k))
    {c : TestObjectOver ι R} {z₀ z τ : (compatibleRootsFunctor ι T).obj c} {γ₀ γ : Gam p d} {k : ℕ} {g}
    (h₀ : compatibleRootsFunctor.Cl k z₀ (compatibleRootsFunctor.act γ₀ τ)) (h : compatibleRootsFunctor.Cl k z (compatibleRootsFunctor.act γ τ)) (r : compatibleRootsFunctor.Rel ι z₀ z g) (q j) :
    PadicInt.toZModPow k (g q j) = PadicInt.toZModPow k ((γ - γ₀) j) := by
  have hu : IsUnit (c.1.sh (c.1.rt k (τ.1 j))) := by
    refine (isUnit_pow_iff (pow_pos hp.out.pos k).ne').1 ?_
    rw [← map_pow, c.1.iterateRoot_pow_self, τ.2]; exact (hT j).map _
  have := r q k j
  rw [h j, sharp_root_act_eq_zeta_pow_mul (g q), h₀ j, ← sharp_root_act_eq_zeta_pow_mul (g q), act_act, sharp_root_act_eq_zeta_pow_mul, sharp_root_act_eq_zeta_pow_mul] at this
  have := near_eq c.1 (prim k) hu this
  rw [Pi.sub_apply, map_sub, this, Pi.add_apply, map_add, add_sub_cancel_right]
theorem unif {a : ℕ} {Y : Type} (φ : LocallyConstant (Fin a → Gam p d) Y) : ∃ k, ∀ g g',
    (∀ i j, PadicInt.toZModPow k (g i j) = PadicInt.toZModPow k (g' i j)) → φ g = φ g' := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) (c := fun y : Y => φ ⁻¹' {y})
    isCompact_univ (fun y => φ.isLocallyConstant _) fun g _ => Set.mem_iUnion.2 ⟨φ g, rfl⟩
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hδ
  refine ⟨k, fun g g' e => ?_⟩
  obtain ⟨y, hy⟩ := h g trivial
  refine (hy (Metric.mem_ball_self hδ)).trans (hy (Metric.mem_ball.2 ?_)).symm
  refine (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => lt_of_le_of_lt ?_ hk
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, e, sub_self]
theorem ult_exists_forall_of_finite {c : PerfectTestObject p} {q} {J : Type} [Finite J] (P : J → c.T → Prop)
    (m : ∀ j e e', P j e → P j (e' * e)) (h : ∀ j, ∃ e ∈ (c.ult q).U, P j e) :
    ∃ e ∈ (c.ult q).U, ∀ j, P j e := by
  have := Fintype.ofFinite J
  classical
  have : ∀ s : Finset J, ∃ e ∈ (c.ult q).U, ∀ j ∈ s, P j e := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨1, (c.ult q).one, by simp⟩
    | insert j s _ ih =>
      obtain ⟨e, he, g⟩ := ih
      obtain ⟨e', he', g'⟩ := h j
      refine ⟨e' * e, (c.ult q).mul _ he' _ he, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mul_comm]; exact m _ _ _ g'
      · exact m _ _ _ (g i hi)
  exact (this Finset.univ).imp fun e h => ⟨h.1, fun j => h.2 j (Finset.mem_univ j)⟩
theorem loc (tor : L.Tor ι T) {c : TestObjectOver ι R} {a : ℕ} (z : Fin (a + 1) → (compatibleRootsFunctor ι T).obj c) (k : ℕ) (q) :
    ∃ e ∈ (c.1.ult q).U, ∃ γ : Fin (a + 1) → Gam p d, ∀ (c' : TestObjectOver ι R) (b : c ⟶ c'),
      b.1.f.f e = 1 → ∀ i, compatibleRootsFunctor.Cl k ((compatibleRootsFunctor ι T).map b (z i)) (compatibleRootsFunctor.act (γ i) ((compatibleRootsFunctor ι T).map b (z 0))) := by
  choose g hg using fun i => (tor.ex c (z 0) (z i)).exists
  obtain ⟨e, he, h⟩ := ult_exists_forall_of_finite (q := q) (fun (x : Fin (a + 1) × Fin d) e =>
      c.1.sh e * c.1.sh (c.1.rt k ((z x.1).1 x.2)) =
        c.1.sh e * c.1.sh (c.1.rt k ((compatibleRootsFunctor.act (g x.1 q) (z 0)).1 x.2)))
    (fun _ e e' h => by rw [map_mul, mul_assoc, h, mul_assoc]) fun x => by
      obtain ⟨e, h₁, h₂, h₃⟩ := hg x.1 q k x.2
      exact ⟨e, ⟨h₁, h₂⟩, h₃⟩
  refine ⟨e, he, fun i => g i q, fun c' b hb i j => ?_⟩
  have := congrArg b.1.g (h (i, j))
  simp only [map_mul b.1.g, (basic c.1).hom_sh, hb, map_one, one_mul, c.1.map_iterateRoot] at this
  rw [← act_map]; exact this
end LC
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian Function Ideal PadicHodge WittVector
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R : Type} [CommRing R] [Algebra R₀ R] {S : Type} [CommRing S] {T : Fin d → R}
namespace LC
variable (ι T) in
abbrev hN (a : ℕ) : TestObjectOver ι R ⥤ Type := cechNerveTuples (compatibleRootsFunctor.u ι T) a
variable {F : TestObjectOver ι R ⥤ ModuleCat.{0} S} (D : Dat T F)
abbrev evN {a : ℕ} (c : TestObjectOver ι R) (z : (hN ι T a).obj c) : FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F 0 →ₗ[S] F.obj c :=
  FunctorExtGroup.ev (h := hN ι T a ⋙ uliftFunctor.{1}) (F := F) c ⟨z⟩
abbrev Cl {a : ℕ} (k : ℕ) {c : TestObjectOver ι R} (z : (hN ι T a).obj c) (τ : (compatibleRootsFunctor ι T).obj c)
    (γ : Fin (a + 1) → Gam p d) : Prop := ∀ i, compatibleRootsFunctor.Cl k (z.1 i) (compatibleRootsFunctor.act (γ i) τ)
def Spec {a : ℕ} (x : D.N.HomogeneousLocallyConstantCochains a) (w : FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F 0) : Prop :=
  ∃ k, ∀ c z τ γ, Cl k z τ γ → evN c z w = D.ev c τ (x.1 γ)
variable {D}
theorem Spec.add {a : ℕ} {x x' : D.N.HomogeneousLocallyConstantCochains a} {w w'} (h : Spec D x w) (h' : Spec D x' w') :
    Spec D (x + x') (w + w') := by
  obtain ⟨k, h⟩ := h
  obtain ⟨k', h'⟩ := h'
  refine ⟨max k k', fun c z τ γ e => ?_⟩
  rw [map_add, h c z τ γ fun i => (e i).mono (le_max_left _ _),
    h' c z τ γ fun i => (e i).mono (le_max_right _ _), ← map_add]; rfl
theorem Spec.smul {a : ℕ} {x : D.N.HomogeneousLocallyConstantCochains a} {w} (s : S) (h : Spec D x w) : Spec D (s • x) (s • w) :=
  h.imp fun k h c z τ γ e => by rw [map_smul, h c z τ γ e, ← map_smul]; rfl
theorem Spec.face {a : ℕ} {x : D.N.HomogeneousLocallyConstantCochains a} {w} (i : Fin (a + 2)) (h : Spec D x w) :
    Spec D (D.N.F a i x) (FunctorExtGroup.pb (FreeAbelianFunctor.map ((nv (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T)).f a i)) w) :=
  h.imp fun _ h c z τ γ e => (FunctorExtGroup.functorExtGroup_eval_pullback (h := hN ι T a ⋙ uliftFunctor.{1})
    (h' := hN ι T (a + 1) ⋙ uliftFunctor.{1}) (Functor.whiskerRight
      ((nv (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T)).f a i) uliftFunctor.{1}) c ⟨z⟩ w).trans
    (h c _ τ (γ ∘ i.succAbove) fun _ => e _)
variable [Algebra (Ainf p) S]
theorem uniq (tor : L.Tor ι T) (M : D.Mod) {a : ℕ} {w w' : FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F 0} (k : ℕ)
    (h : ∀ c z τ γ, Cl k z τ γ → evN c z w = evN c z w') : w = w' := by
  let := M.cr; let := M.al
  refine FunctorExtGroup.ev_ext (h := hN ι T a ⋙ uliftFunctor.{1}) fun c ⟨z⟩ => sub_eq_zero.1 ?_
  obtain ⟨y, hy⟩ := (M.α c (z.1 0)).surjective (evN c z w - evN c z w')
  refine hy.symm.trans ((congrArg _ (sep M.finitary₂ c.1 y fun q => ?_)).trans (map_zero _))
  obtain ⟨e, he, γ, H⟩ := loc tor z.1 k q
  refine ⟨e, he, fun c' b hb => ?_⟩
  let b' : c ⟶ (ptR ι R).elementsMk c' ((ptR ι R).map b c.2) := ⟨b, rfl⟩
  refine (M.α _ ((compatibleRootsFunctor ι T).map b' (z.1 0))).injective ((M.α_nat b' _ y).trans ?_)
  rw [hy, map_sub, map_zero, sub_eq_zero]
  exact (FunctorExtGroup.ev_nat (h := hN ι T a ⋙ uliftFunctor.{1}) b' ⟨z⟩ w).symm.trans
    ((h _ ((hN ι T a).map b' z) _ γ (H _ b' hb)).trans
      (FunctorExtGroup.ev_nat (h := hN ι T a ⋙ uliftFunctor.{1}) b' ⟨z⟩ w'))
theorem Spec.uniq (tor : L.Tor ι T) (M : D.Mod) {a : ℕ} {x : D.N.HomogeneousLocallyConstantCochains a} {w w'} (h : Spec D x w)
    (h' : Spec D x w') : w = w' := by
  obtain ⟨k, h⟩ := h
  obtain ⟨k', h'⟩ := h'
  exact LC.uniq tor M (max k k') fun c z τ γ e => (h c z τ γ fun i => (e i).mono
    (le_max_left _ _)).trans (h' c z τ γ fun i => (e i).mono (le_max_right _ _)).symm
omit [Algebra (Ainf p) S] in
theorem cont_fin {a : ℕ} (x : D.N.HomogeneousLocallyConstantCochains a) :
    ∃ k, ∀ γ c τ τ', compatibleRootsFunctor.Cl k τ τ' → D.ev c τ (x.1 γ) = D.ev c τ' (x.1 γ) := by
  choose k hk using D.cont
  obtain ⟨K, hK⟩ := (x.1.range_finite.image k).bddAbove
  exact ⟨K, fun γ c τ τ' e => hk _ c τ τ' (e.mono (hK ⟨_, ⟨γ, rfl⟩, rfl⟩))⟩
theorem term (hA : L.A ι T) (tor : L.Tor ι T) (hT : Chart R₀ T) (hN' : L.RootNerveCorepresented p) (hL : L.LcF p)
    (M : D.Mod) (a : ℕ) : (∀ q, IsAlmostZero p S (FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F (q + 1))) ∧
    ∃ j : D.N.HomogeneousLocallyConstantCochains a → FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F 0, (∀ x, Spec D x (j x)) ∧ ∀ t : Fl p, nF t < 1 →
      (∀ x, j x = 0 → algebraMap (Ainf p) S (tm t) • x = 0) ∧
      ∀ w, ∃ x, j x = algebraMap (Ainf p) S (tm t) • w := by
  let := M.cr; let := M.al
  obtain ⟨r, hr⟩ := hN' ι T hT a
  obtain ⟨tf, inj, sur⟩ := hL M.S' M.F' M.finitary₂ (TiltedToricTower ι T) hA.tf (Fin a → Gam p d)
  obtain ⟨az, J, hJ, iso⟩ := M.good (ptR ι R) (hN ι T a) _ r tf
  obtain ⟨Ψ, hΨ, evΨ⟩ := transfer (F₁ := onE (ptR ι R) M.F') (F₂ := F) (hN ι T a)
    (fun c z => M.α c (z.1 0)) fun b z x => M.α_nat b (z.1 0) x
  have hΨ' := fun q (t : Ainf p) => hΨ q _ _ fun c z x => M.α_lin c (z.1 0) t x
  obtain ⟨ε, hε⟩ := contInh S p d D.N a
  refine ⟨fun q t ht w => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := (Ψ _).surjective w
    rw [← hΨ', az q t ht, map_zero]
  choose lam hlam using fun x : D.N.HomogeneousLocallyConstantCochains a =>
    (sur fun g => M.β (ε x g)).1 ((ε x).isLocallyConstant.comp M.β)
  refine ⟨fun x => Ψ 0 (J (lam x)), fun x => ?_, fun t ht => ⟨fun x hx => ?_, fun w => ?_⟩⟩
  · obtain ⟨k₁, h₁⟩ := cont_fin x
    obtain ⟨s, N, hs⟩ := M.finitary₂.fin _ tf (lam x)
    choose k₂ h₂ using fun φ : LocallyConstant (Fin a → Gam p d) (TiltedToricTower ι T).T => unif φ
    refine ⟨max k₁ (s.sup k₂), fun c z τ γ e => ?_⟩
    let g₀ : Fin a → Gam p d := fun i => γ i.succ - γ 0
    choose g hg using fun i : Fin a => (tor.ex c (z.1 0) (z.1 i.succ)).exists
    have e₁ : M.F'.map (r.e c z) (lam x) =
        M.F'.map ((TiltedToricTower ι T).lcEv g₀ ≫ TiltedToricTower.e c (z.1 0)) (lam x) := by
      refine hs _ c.1.tp.td.1 _ _ fun (φ : LocallyConstant (Fin a → Gam p d) (TiltedToricTower ι T).T) hφ => ?_
      rw [hr c z (ContinuousMap.pi g) hg φ, PerfectTestObject.lc_eq (x := (TiltedToricTower.e c (z.1 0)).f (φ g₀)) fun q => ?_]
      · exact ⟨0, (sub_self ((TiltedToricTower.e c (z.1 0)).f (φ g₀))).trans (mul_zero _).symm⟩
      · have le : k₂ φ ≤ max k₁ (s.sup k₂) := (Finset.le_sup hφ).trans (le_max_right _ _)
        have := h₂ φ (fun i => g i q) g₀ fun i j =>
          rel_cong hT.1 tor.prim ((e 0).mono le) ((e i.succ).mono le) (hg i) q j
        exact this ▸ PerfectTestObject.Near.refl _
    have e₂ : x.1 γ = D.N.ρ (.ofAdd (γ 0)) (ε x g₀) := by
      rw [hε, ← x.2]
      refine congrArg x.1 (funext fun i => ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [g₀]
    refine (evΨ c z _).trans ?_
    rw [e₂, ← D.act, hε, ← h₁ _ c _ _ ((e 0).mono (le_max_left _ _)), ← hε, M.ev_eq, ← hlam]
    exact congrArg _ ((congrArg ULift.down (hJ (lam x) c z)).trans
      (e₁.trans (M.F'.map_comp_apply _ _ _)))
  · have := (iso t ht).1 _ ((map_eq_zero_iff _ (Ψ 0).injective).1 hx)
    refine ε.injective (LocallyConstant.ext fun g => M.β.injective ?_)
    rw [map_smul, map_zero, LocallyConstant.smul_apply, M.β_lin, ← hlam, ← map_smul, this, map_zero]
    exact (map_zero _).symm
  · obtain ⟨w, rfl⟩ := (Ψ 0).surjective w
    obtain ⟨b, hb⟩ := (iso t ht).2 w
    let φ : LocallyConstant (Fin a → Gam p d) D.N.N :=
      ⟨_, ((sur _).2 ⟨b, fun _ => rfl⟩).comp M.β.symm⟩
    have : lam (ε.symm φ) = b := inj (funext fun g => (hlam _ g).trans (by
      rw [ε.apply_symm_apply]; exact M.β.apply_symm_apply _))
    exact ⟨ε.symm φ, by dsimp only; rw [this, hb, hΨ']⟩
theorem main (hA : L.A ι T) (tor : L.Tor ι T) (hT : Chart R₀ T) (hN' : L.RootNerveCorepresented p) (hL : L.LcF p)
    (M : D.Mod) : D.IsEvaluationCochainMap D.j ∧ (∀ a, IsAlmostIso p (D.j.f a)) ∧
    (∀ q a, IsAlmostZero p S (FunctorExtGroup ((compatibleRootsFunctor.nv ι T).X a) F (q + 1))) ∧ ∀ q, IsAlmostIso p (D.cmp q) := by
  have H := term hA tor hT hN' hL M
  choose j hj iso using fun a => (H a).2
  let u : ∀ a, D.N.HomogeneousLocallyConstantCochains a →ₗ[S] FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F 0 := fun a =>
    { toFun := j a
      map_add' x y := (hj a _).uniq tor M ((hj a x).add (hj a y))
      map_smul' s x := (hj a _).uniq tor M ((hj a x).smul s) }
  have ex : ∃ j, D.IsEvaluationCochainMap j := ⟨(nv (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T)).rowOf Φ₀ F D.N.ff 0 u
    fun a i x => (hj _ _).uniq tor M ((hj a x).face i), hj⟩
  have h₁ : D.IsEvaluationCochainMap D.j := by rw [Dat.j, dif_pos ex]; exact ex.choose_spec
  have h₂ : ∀ a, IsAlmostIso p (D.j.f a) := fun a => by
    have : D.j.f a = u a := LinearMap.ext fun x => Spec.uniq tor M (h₁ a x) (hj a x)
    rw [this]; exact iso a
  refine ⟨h₁, h₂, fun q a => (H a).1 q, fun q => IsAlmostIso.comp ?_
    (((compatibleRootsFunctor.nv ι T).resolutionCouple F).edge_aIso_of_az (fun q a => (H a).1 q) q)⟩
  exact IsAlmostIso.of_pow 2 fun t ht => D.j.H_iso (fun a => h₂ a t ht) q
end LC
variable (p) in
theorem L.cmp (hAC : L.ChartCohomologyComparison p) (hT : L.TorAll p) (hN : L.RootNerveCorepresented p) (hL : L.LcF p) : L.Cmp p :=
  fun ι _ _ _ _ T h _ _ _ _ _ ok => ok.elim fun M => LC.main (hAC ι T h).1 (hT ι T h.1) h hN hL M
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian Function Ideal PadicHodge WittVector
namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
  {S S' : Type} [CommRing S] [CommRing S'] {T : Fin d → R} {T' : Fin d → R'} {σ : S →+* S'}
namespace LC
variable (ι) (φ : R →ₐ[R₀] R') (h : ∀ j, φ (T j) = T' j)
def gx : compatibleRootsFunctor ι T' ⟶ TestObjectOver.G ι φ ⋙ compatibleRootsFunctor ι T where
  app _ := TypeCat.ofHom (compatibleRootsFunctor.G φ h)
  naturality _ _ _ := rfl
def gt : ptF (TestObjectOver ι R') ⟶ TestObjectOver.G ι φ ⋙ ptF (TestObjectOver ι R) := 𝟙 _
theorem ge : compatibleRootsFunctor.u ι T' ≫ gt ι φ = gx ι φ h ≫ (TestObjectOver.G ι φ).whiskerLeft (compatibleRootsFunctor.u ι T) := rfl
def gψ (F : TestObjectOver ι R ⥤ ModuleCat.{0} S) : Couple.Hom (RingHom.id S) ((compatibleRootsFunctor.nv ι T).resolutionCouple F)
    ((compatibleRootsFunctor.nv ι T').resolutionCouple (TestObjectOver.G ι φ ⋙ F)) :=
  ((compatibleRootsFunctor.nv ι T).resolutionCoupleRestrict (TestObjectOver.G ι φ) F).comp ((nerveResolutionHom Φ₀ (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.hu ι T) (compatibleRootsFunctor.u ι T')
    (compatibleRootsFunctor.hu ι T') (TestObjectOver.G ι φ) (gx ι φ h) (gt ι φ) (ge ι φ h)).resolutionCouplePullback (TestObjectOver.G ι φ ⋙ F))
theorem gψ_e (F : TestObjectOver ι R ⥤ ModuleCat.{0} S) (q : ℕ) (x : FunctorExtGroup (ZZ (TestObjectOver ι R)) F q) :
    (gψ ι φ h F).e q 0 x = FunctorExtGroup.res (TestObjectOver.G ι φ) x :=
  (congrArg (fun u => FunctorExtGroup.pb (P := ZZ (TestObjectOver ι R')) (F := TestObjectOver.G ι φ ⋙ F) u (FunctorExtGroup.res (TestObjectOver.G ι φ) x))
    (FreeAbelianFunctor.map_id (ptF (TestObjectOver ι R')))).trans (FunctorExtGroup.pullback_id₂ _)
theorem gψ_ev (F : TestObjectOver ι R ⥤ ModuleCat.{0} S) (a : ℕ) (w : FunctorExtGroup (FreeAbelianFunctor.obj (hN ι T a)) F 0) (c)
    (z : (hN ι T' a).obj c) : evN (F := TestObjectOver.G ι φ ⋙ F) c z ((gψ ι φ h F).f 0 a w) =
      evN (F := F) ((TestObjectOver.G ι φ).obj c) ⟨fun i => compatibleRootsFunctor.G φ h (z.1 i), fun _ _ => rfl⟩ w :=
  (FunctorExtGroup.functorExtGroup_eval_pullback (h := (TestObjectOver.G ι φ ⋙ hN ι T a) ⋙ uliftFunctor.{1}) (h' := hN ι T' a ⋙ uliftFunctor.{1})
    (F := TestObjectOver.G ι φ ⋙ F) (Functor.whiskerRight (cechNerveMap (compatibleRootsFunctor.u ι T) (compatibleRootsFunctor.u ι T') (TestObjectOver.G ι φ)
      (gx ι φ h) (gt ι φ) (ge ι φ h) a) uliftFunctor.{1}) c ⟨z⟩ (FunctorExtGroup.res (TestObjectOver.G ι φ) w)).trans
    (FunctorExtGroup.ev_res (h := hN ι T a ⋙ uliftFunctor.{1}) (TestObjectOver.G ι φ) c _ w)
end LC
open LC
variable (p) in
theorem L.nat (hAC : L.ChartCohomologyComparison p) (hT : L.TorAll p) (hV : L.RootNerveCorepresented p) (hL : L.LcF p) : L.Nat p := by
  intro R₀ _ ι d R R' _ _ _ _ T T' hc hc' φ h S S' _ _ _ _ σ F F' D D' ok ok' u f e hu q x
  have h₁ := (L.cmp p hAC hT hV hL ι T hc D ok).1
  have h₂ := (L.cmp p hAC hT hV hL ι T' hc' D' ok').1
  obtain ⟨M⟩ := ok'
  obtain ⟨z, rfl⟩ := Cx.cl_surj _ q x
  have key : D'.j.f q ((Sm.contMap f e).f q z.1) = functorExtPostcomp (F₁ := TestObjectOver.G ι φ ⋙ F)
      (P := FreeAbelianFunctor.obj (hN ι T' q)) u ((gψ ι φ h F).f 0 q (D.j.f q z.1)) := by
    refine Spec.uniq (hT ι T' hc'.1) M (h₂ q _) ((h₁ q z.1).imp fun k H c y τ γ cl => ?_)
    refine (eval_postcomp (h := hN ι T' q ⋙ uliftFunctor.{1}) (F₁ := TestObjectOver.G ι φ ⋙ F) u c ⟨y⟩ _).trans ?_
    refine Eq.trans (congrArg (fun t => (u.app c ⟨t⟩).down) ((gψ_ev ι φ h F q _ c y).trans
      (H _ _ (compatibleRootsFunctor.G φ h τ) γ cl))) ?_
    exact congrArg ULift.down (hu c τ _)
  refine Eq.trans ?_ (edge_postcomp (F₁ := TestObjectOver.G ι φ ⋙ F) (compatibleRootsFunctor.nv ι T') u q
    (((gψ ι φ h F).row 0).z q (D.j.z q z)) (D'.j.z q ((Sm.contMap f e).z q z)) key).symm
  exact congrArg (functorExtPostcomp (F₁ := TestObjectOver.G ι φ ⋙ F) (P := ZZ (TestObjectOver ι R')) u)
    ((gψ_e ι φ h F q _).symm.trans ((gψ ι φ h F).edge q (Cx.cl _ q (D.j.z q z))))
variable (p) in
theorem L.chartComparisonNaturality_of (hAC : L.ChartCohomologyComparison p) (hT : L.TorAll p) (hV : L.RootNerveCorepresented p) (hL : L.LcF p) : L.ChartComparisonNaturality p := by
  intro R₀ _ ι d R _ _ T hc S S' _ _ _ _ σ F F' D D' ok ok' u _ f e hu q x
  have h₁ := (L.cmp p hAC hT hV hL ι T hc D ok).1
  have h₂ := (L.cmp p hAC hT hV hL ι T hc D' ok').1
  obtain ⟨M⟩ := ok'
  obtain ⟨z, rfl⟩ := Cx.cl_surj _ q x
  have key : D'.j.f q ((Sm.contMap f e).f q z.1) =
      functorExtPostcomp (P := FreeAbelianFunctor.obj (hN ι T q)) u (D.j.f q z.1) := by
    refine Spec.uniq (hT ι T hc.1) M (h₂ q _) ((h₁ q z.1).imp fun k H c y τ γ cl => ?_)
    refine (eval_postcomp (h := hN ι T q ⋙ uliftFunctor.{1}) u c ⟨y⟩ _).trans ?_
    exact (congrArg (fun t => (u.app c ⟨t⟩).down) (H _ _ τ γ cl)).trans
      (congrArg ULift.down (hu c τ _))
  exact (edge_postcomp (compatibleRootsFunctor.nv ι T) u q (D.j.z q z) (D'.j.z q ((Sm.contMap f e).z q z)) key).symm
end
end PerfectRingCohomology
end
section

namespace PerfectRingCohomology.L
variable {p : ℕ} [Fact p.Prime]
theorem nvRep' : RootNerveCorepresented p := nvRep ac
theorem cmp' : Cmp p := cmp p ac torAll nvRep' lcF
theorem nat' : Nat p := nat p ac torAll nvRep' lcF
theorem chartComparisonNaturality_holds : ChartComparisonNaturality p := chartComparisonNaturality_of p ac torAll nvRep' lcF
end PerfectRingCohomology.L
end
