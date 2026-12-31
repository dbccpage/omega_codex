import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.Localization
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
namespace ArtinAllFields.OperatorCalculus.OperatorSummand
open CategoryTheory Polynomial IsLocalRing

variable {A R K M N W : Type} [CommRing A] [CommRing R] [Field K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup W] [Module A M]
  [Module A N] [Module A W] {x : A →+* R} {Y : Cx A} {i : ℤ} {r : ℕ}

theorem mem_of {I : Ideal A} {a : M} (h : a ∈ I • (⊤ : Submodule A M)) (f : M →ₗ[A] N) {b} (e : f a = b) : b ∈ I • (⊤ : Submodule A N) :=
  e ▸ Submodule.smul_top_le_comap_smul_top I f h

theorem dd (j k) (y : Y.X i) : (Y.d j k).hom ((Y.d i j).hom y) = 0 := (cls_d Y j y).d k

variable (i) in
def deg : End Y →ₐ[A] Module.End A (Y.X i) where
  toFun f := (f.f i).hom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem d_deg (f : End Y) (j) (y) : (Y.d i j).hom (deg i f y) = deg j f ((Y.d i j).hom y) := comm_apply f j y

variable (x Y i) in
def triv : Submodule A (Module.End A (Y.X i)) where
  carrier := {F | ∃ (a : Y.X i →ₗ[A] Y.X (i - 1)) (b : Y.X (i + 1) →ₗ[A] Y.X i),
    F - (Y.d _ _).hom ∘ₗ a - b ∘ₗ (Y.d _ _).hom ∈ RingHom.ker x • (⊤ : Submodule A (Module.End A (Y.X i)))}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨a, b, h⟩ ⟨a', b', h'⟩ => ⟨a + a', b + b', mem_of (add_mem h h') .id (by ext; simp; abel)⟩
  smul_mem' c _ := fun ⟨a, b, h⟩ => ⟨c • a, c • b, mem_of h (c • .id) (by ext; simp [smul_sub])⟩

section
variable {F G T : Module.End A (Y.X i)} {f g : End Y}

theorem comp_d_triv (b : Y.X (i + 1) →ₗ[A] Y.X i) : b ∘ₗ (Y.d _ _).hom ∈ triv x Y i := ⟨0, b, by simp⟩

theorem triv_mul (t : T ∈ triv x Y i) (h : deg i f - F ∈ triv x Y i) : T * F ∈ triv x Y i := by
  obtain ⟨a, b, t⟩ := t
  obtain ⟨a', b', h⟩ := h
  refine ⟨a ∘ₗ F, b ∘ₗ (deg _ f - (Y.d _ _).hom ∘ₗ b'), mem_of (sub_mem (mem_of t (.mulRight A F) rfl)
    (mem_of h (.mulLeft A (b ∘ₗ (Y.d i _).hom)) rfl)) .id ?_⟩
  ext y
  simp [dd, d_deg]
  abel

theorem key (h : deg i f - F ∈ triv x Y i) (k : deg i g - G ∈ triv x Y i) : deg i (f * g) - F * G ∈ triv x Y i := by
  rw [map_mul, show deg i f * deg i g - F * G = (deg i f - F) * G + deg i f * (deg i g - G) by noncomm_ring]
  refine add_mem (triv_mul h k) ?_
  obtain ⟨a, b, k⟩ := k
  exact ⟨deg _ f ∘ₗ a, deg _ f ∘ₗ b, mem_of k (.mulLeft A (deg i f)) (by ext; simp [d_deg])⟩

theorem key_aeval (h : deg i f - F ∈ triv x Y i) (p : A[X]) : deg i (aeval f p) - aeval F p ∈ triv x Y i := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
  | monomial n a k =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval f), map_mul (aeval F), aeval_X, aeval_X]
    exact key k h

theorem rankAt_iff_triv : RankAt x f i r ↔ ∃ h, IsUnit (x h) ∧ ∃ (s : Fin r → Y.X i →ₗ[A] A) (t : Fin r → Y.X i),
    deg i (h • f) - ∑ k, (s k).smulRight (t k) ∈ triv x Y i := by
  refine exists_congr fun h => and_congr_right fun _ => ⟨fun ⟨a, b, s, t, e⟩ => ?_, fun ⟨s, t, a, b, e⟩ => ?_⟩
  · refine ⟨fun k => .proj k ∘ₗ s.hom, fun k => t.hom fun l => if k = l then 1 else 0, a.hom, b.hom,
      mem_of e (ModuleCat.homLinearEquiv (S := A)).toLinearMap (LinearMap.ext fun y => ?_)⟩
    change deg i (h • f) y - (Y.d _ _).hom (a.hom y) - b.hom ((Y.d _ _).hom y) - t.hom (s.hom y) = _
    rw [LinearMap.pi_apply_eq_sum_univ t.hom]
    simp
    abel
  · refine ⟨ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.ofHom (.pi s), ModuleCat.ofHom (Fintype.linearCombination A t),
      mem_of e (ModuleCat.homLinearEquiv (S := A)).symm.toLinearMap (ModuleCat.hom_ext (LinearMap.ext fun y => ?_))⟩
    change (_ - _ : Module.End A (Y.X i)) y = deg i (h • f) y - (Y.d _ _).hom (a y) - b ((Y.d _ _).hom y) - ∑ k, s k y • t k
    simp
    abel

end

theorem shorten (β : M →ₗ[A] N →ₗ[A] W) (T : Submodule A W) {w : W} {s : Fin r → M} {t : Fin r → N} (h : w - ∑ l, β (s l) (t l) ∈ T)
    (u : Fin r → A) (k : Fin r) (e : β (s k) (∑ l, u l • t l) ∈ T) :
    ∃ r' < r, ∃ (s : Fin r' → M) (t : Fin r' → N), u k • w - ∑ l, β (s l) (t l) ∈ T := by
  obtain _ | r := r
  · exact k.elim0
  refine ⟨r, r.lt_succ_self, fun l => u k • s (k.succAbove l) - u (k.succAbove l) • s k, fun l => t (k.succAbove l), ?_⟩
  convert add_mem (T.smul_mem (u k) h) e using 1
  simp [Fin.sum_univ_succAbove _ k, smul_sub, Finset.smul_sum]
  abel

theorem exists_form_domain [IsDomain A] (x : A →+* K) (inj : Function.Injective x) (y : M) (h : ∀ a : A, a • y = 0 → a = 0) :
    ∃ φ : M →ₛₗ[x] K, φ y ≠ 0 := by
  let l := LocalizedModule.mkLinearMap (nonZeroDivisors A) M
  have n : l y ≠ 0 := fun e =>
    let ⟨⟨a, ha⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors _) l).1 e
    nonZeroDivisors.ne_zero ha (h a e)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (FractionRing A) n
  let j : FractionRing A →+* K := IsFractionRing.lift inj
  refine ⟨⟨⟨fun y => j (φ (l y)), by simp only [map_add, implies_true]⟩, fun a y => ?_⟩, (_root_.map_ne_zero j).2 hφ⟩
  dsimp only
  rw [l.map_smul, φ.map_smul_of_tower, Algebra.smul_def, map_mul, IsFractionRing.lift_algebraMap]; rfl

theorem exists_form (x : A →+* K) (B : Submodule A M) (le : RingHom.ker x • ⊤ ≤ B) (y : M) (h : ∀ a, a • y ∈ B → x a = 0) :
    ∃ φ : M →ₛₗ[x] K, φ y ≠ 0 ∧ ∀ b ∈ B, φ b = 0 := by
  have := RingHom.ker_isPrime x
  have t : Module.IsTorsionBySet A (M ⧸ B) (RingHom.ker x) :=
    (Module.isTorsionBySet_quotient_iff _ _).2 fun _ _ e => le (Submodule.smul_mem_smul e trivial)
  let _ := t.module
  obtain ⟨φ, hφ⟩ := exists_form_domain x.kerLift x.kerLift_injective (B.mkQ y) (Ideal.Quotient.mk_surjective.forall.2 fun a e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (h a ((Submodule.Quotient.mk_eq_zero B).1 e)))
  exact ⟨⟨φ.toAddHom.comp B.mkQ.toAddHom, fun a y => φ.map_smulₛₗ (Ideal.Quotient.mk _ a) (B.mkQ y)⟩, hφ,
    fun b e => (congrArg φ ((Submodule.Quotient.mk_eq_zero B).2 e)).trans φ.map_zero⟩

theorem exists_cycles {x : A →+* K} {z : End Y} (hz : Riesz x z) (i : ℤ) : ∃ r, (∃ n : ℕ, RankAt x (z ^ n : End Y) i r) ∧ ∃ y : Fin r → Y.X i,
    (∀ k, (Y.d i (i + 1)).hom (y k) ∈ RingHom.ker x • (⊤ : Submodule A _)) ∧ ∀ (n : ℕ) (u : Fin r → A),
      ∑ k, u k • deg i (z ^ n) (y k) ∈ LinearMap.range (Y.d (i - 1) i).hom ⊔ RingHom.ker x • ⊤ → ∀ k, x (u k) = 0 := by
  classical
  obtain ⟨r, ⟨n, hn⟩, min⟩ := Nat.findX (p := fun r => ∃ n : ℕ, RankAt x (z ^ n : End Y) i r) (let ⟨n, ⟨r, h⟩, _⟩ := hz i; ⟨r, n, h⟩)
  refine ⟨r, ⟨n, hn⟩, ?_⟩
  have min' {r'} (l : r' < r) {a h} (u : IsUnit (x h)) {n : ℕ} (s : Fin r' → Y.X i →ₗ[A] A) (t : Fin r' → Y.X i)
      (e : a • deg i (h • z ^ n) - ∑ k, (s k).smulRight (t k) ∈ triv x Y i) : x a = 0 := by
    by_contra ne
    exact min r' l ⟨n, rankAt_iff_triv.2 ⟨a * h, by rw [map_mul]; exact (Ne.isUnit ne).mul u, s, t, by rwa [mul_smul, map_smul]⟩⟩
  obtain ⟨h, u, s, t, e⟩ := rankAt_iff_triv.1 hn
  have rad (φ : Y.X (i + 1) →ₗ[A] A) (k) : x (φ ((Y.d i _).hom (t k))) = 0 := by
    obtain ⟨r', l, t', s', e'⟩ := shorten (LinearMap.smulRightₗ (R := A) (M := Y.X i) (M₂ := Y.X i)).flip (triv x Y i) (s := t) (t := s) e (fun k => φ ((Y.d i _).hom (t k))) k (by
      convert triv_mul (comp_d_triv (φ.smulRight (t k))) e using 1
      ext y
      simp [smul_smul, mul_comm])
    exact min' l u s' t' e'
  obtain ⟨n', ⟨r', hn'⟩, -⟩ := hz (i + 1)
  obtain ⟨h', u', s', t', e'⟩ := rankAt_iff_triv.1 hn'
  change ∃ _, _ at e'
  rw [add_sub_cancel_right] at e'
  obtain ⟨a, b, e'⟩ := e'
  obtain ⟨G, hG⟩ : ∃ G : Module.End A (Y.X i), G = deg i (h' • z ^ n') - a ∘ₗ (Y.d i _).hom := ⟨_, rfl⟩
  have eG : deg i (h' • z ^ n') - G ∈ triv x Y i := by rw [hG, sub_sub_cancel]; exact comp_d_triv a
  refine ⟨fun k => G (t k), fun k => ?_, fun m c hc k => ?_⟩
  · refine mem_of (add_mem (mem_of e' (LinearMap.applyₗ ((Y.d i _).hom (t k))) rfl)
      (sum_mem fun l (_ : l ∈ Finset.univ) => Submodule.smul_mem_smul (I := RingHom.ker x) (n := t' l) (rad (s' l) k) trivial)) .id ?_
    rw [hG]
    generalize h' • z ^ n' = w
    simp [dd, d_deg]
    abel
  · have e₂ : deg i ((h' * h) • z ^ (m + (n' + n))) - ∑ k, (s k).smulRight (deg i (z ^ m) (G (t k))) ∈ triv x Y i := by
      convert key (f := z ^ m) (F := deg i (z ^ m)) (by simp) (key eG e) using 2
      · rw [smul_mul_smul_comm, mul_smul_comm, pow_add, pow_add]
      · ext y
        simp
    obtain ⟨r', l, s', t', e'⟩ := shorten (LinearMap.smulRightₗ (R := A) (M := Y.X i) (M₂ := Y.X i)) (triv x Y i) (s := s)
        (t := fun k => deg i (z ^ m) (G (t k))) e₂ c k (by
      obtain ⟨_, ⟨p, rfl⟩, q, hq, e⟩ := Submodule.mem_sup.1 hc
      rw [← e]
      exact ⟨(s k).smulRight p, 0, mem_of hq (LinearMap.smulRightₗ (s k)) (by ext; simp)⟩)
    exact min' l (by rw [map_mul]; exact u'.mul u) s' t' e'

theorem exists_classes {x : A →+* K} {z : End Y} (hz : Riesz x z) (D : Coeff x) (i : ℤ) : ∃ r, (∃ n : ℕ, RankAt x (z ^ n : End Y) i r) ∧
    ∃ c : (Fin r → K) →ₗ[K] (D.cx.obj Y).homology i, ∀ (n : ℕ) u, (CoefficientHomologyMap D i z ^ n) (c u) = 0 → u = 0 := by
  let _ := x.toAlgebra
  obtain ⟨T⟩ := nonempty_cmp D
  obtain ⟨r, hr, y, d, ind⟩ := exists_cycles hz i
  choose c hc using fun k => cls_of_d (Z := (tens x).cx.obj Y) (i := i) (y := (1 : K) ⊗ₜ[A] y k)
    (Submodule.smul_induction_on (p := fun v => (1 : K) ⊗ₜ[A] v = 0) (d k)
      (fun a e v _ => by rw [← TensorProduct.smul_tmul, Algebra.smul_def, show algebraMap A K a = 0 from e]; simp)
      fun _ _ a b => by rw [TensorProduct.tmul_add, a, b, add_zero])
  refine ⟨r, hr, H (T.app Y) i ∘ₗ Fintype.linearCombination K c, fun n u e => funext fun k => ?_⟩
  obtain ⟨n, e⟩ := (T.loc hz i).nil e
  rw [← HC_pow] at e
  have := (Cls.sum fun k => (hc k).smul (u k)).map ((tens x).cx.map (z ^ n : End Y))
  rw [show H _ i (∑ k, u k • c k) = 0 from e] at this
  obtain ⟨b, hb⟩ : ∃ b, (Y.d (i - 1) i).hom.baseChange K b = (deg i (z ^ n)).baseChange K (∑ k, u k • (1 : K) ⊗ₜ[A] y k) :=
    this.exists_d (sub_add_cancel i 1)
  specialize ind n
  generalize deg i (z ^ n) = w at ind hb
  obtain ⟨φ, ne, hφ⟩ := exists_form x ((LinearMap.range (Y.d (i - 1) i).hom ⊔ RingHom.ker x • ⊤) ⊔
      (LinearMap.ker (LinearMap.proj k)).map (Fintype.linearCombination A fun l => w (y l))) (le_sup_right.trans le_sup_left) (w (y k)) fun a h => by
    obtain ⟨p, hp, _, ⟨v, hv : v k = 0, rfl⟩, e⟩ := Submodule.mem_sup.1 h
    have := ind (fun l => (if l = k then a else 0) - v l) (by simpa [sub_smul, ← e, Fintype.linearCombination_apply] using hp) k
    rwa [if_pos rfl, hv, sub_zero] at this
  let ψ := LinearMap.liftBaseChange K (⟨φ.toAddHom, φ.map_smulₛₗ⟩ : Y.X i →ₗ[A] K)
  have hψ (a v) : ψ (a ⊗ₜ v) = a * φ v := rfl
  have z (b) : ψ ((Y.d (i - 1) i).hom.baseChange K b) = 0 := by
    induction b with
    | zero => simp
    | tmul a v => rw [LinearMap.baseChange_tmul, hψ, hφ _ (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v, rfl⟩)), mul_zero]
    | add _ _ a b => simp only [map_add, a, b, add_zero]
  specialize z b
  simp only [hb, map_sum, map_smul, LinearMap.baseChange_tmul, hψ, one_mul] at z
  rw [Fintype.sum_eq_single k fun l h => by
    rw [hφ _ (Submodule.mem_sup_right ⟨Pi.single l 1, by simp [h], by simp⟩), smul_zero]] at z
  exact (mul_eq_zero.1 z).resolve_right ne

theorem exists_poly {y : A →+* K} {u : End Y} {n : ℕ} (h : RankAt x u i r) (k : RankAt y (u ^ n : End Y) i 0) :
    ∃ p : A[X], RankAt x (aeval u p : End Y) i 0 ∧ ∀ a, y a ≠ 0 → (∀ h, IsUnit (x h) → y h ≠ 0) → y (p.eval a) ≠ 0 := by
  obtain ⟨h, uh, s, t, e⟩ := rankAt_iff_triv.1 h
  obtain ⟨k, uk, _, _, a, b, e'⟩ := rankAt_iff_triv.1 k
  obtain ⟨G, hG, eG⟩ : ∃ G ∈ RingHom.ker y • (⊤ : Submodule A (Module.End A (Y.X i))), deg i (k • u ^ n) - G ∈ triv x Y i :=
    ⟨_, e', a, b, mem_of (zero_mem _) .id (by simp; abel)⟩
  let V := Submodule.span A (Set.range t)
  have : Module.Finite A V := .span_of_finite A (Set.finite_range t)
  have mem (v) : ((∑ k, (s k).smulRight (t k)) * G) v ∈ RingHom.ker y • V :=
    Submodule.smul_induction_on (p := fun v => (∑ k, (s k).smulRight (t k)) v ∈ RingHom.ker y • V) (mem_of hG (LinearMap.applyₗ v) rfl)
      (fun a ha v _ => by
        rw [map_smul, LinearMap.sum_apply]
        exact Submodule.smul_mem_smul ha (sum_mem fun l _ => V.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)))
      fun _ _ a b => by rw [map_add]; exact add_mem a b
  have E := key e eG
  generalize (∑ k, (s k).smulRight (t k)) * G = F at mem E
  have mV (v) : F v ∈ V := Submodule.smul_le_right (mem v)
  obtain ⟨p, mo, -, co, hp⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A
    (F.restrict (p := V) fun v _ => mV v) (RingHom.ker y) (by rintro _ ⟨v, rfl⟩; exact (Submodule.mem_smul_top_iff _ _ _).2 (mem v))
  have F0 : aeval F (p * X) = 0 := by
    ext v
    have := congr(V.subtype ($hp ⟨_, mV v⟩))
    rw [map_mul, aeval_X, Module.End.mul_apply]
    rw [aeval_endomorphism, sum_def] at this ⊢
    simp only [map_sum, map_smul, pow_comm (f := V.subtype) (z := F.restrict (p := V) fun v _ => mV v) (z' := F) fun _ => rfl] at this
    exact this
  refine ⟨(p * X).comp (h • X * k • X ^ n), rankAt_iff_triv.2 ⟨1, by simp, 0, 0, ?_⟩, fun a ha hu => ?_⟩
  · have := key_aeval E (p * X)
    rw [F0] at this
    rwa [one_smul, Fin.sum_univ_zero, aeval_comp, map_mul (aeval u), map_smul, map_smul, aeval_X, aeval_X_pow]
  · have (b : A) : y (p.eval b) = y b ^ p.natDegree := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, map_add, map_sum, Finset.sum_eq_zero fun l hl => by
        rw [map_mul, RingHom.mem_ker.1 (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hl)) (co l)), zero_mul]]
      simp [mo.leadingCoeff]
    have ne : y (Polynomial.eval a (h • X * k • X ^ n)) ≠ 0 := by
      rw [eval_mul, eval_smul, eval_smul, eval_pow, eval_X, smul_eq_mul, smul_eq_mul, y.map_mul, y.map_mul, y.map_mul, y.map_pow]
      exact mul_ne_zero (mul_ne_zero (hu h uh) ha) (mul_ne_zero uk.ne_zero (pow_ne_zero _ ha))
    rw [eval_comp, eval_mul_X, y.map_mul, this]
    exact mul_ne_zero (pow_ne_zero _ ne) ne

end ArtinAllFields.OperatorCalculus.OperatorSummand
