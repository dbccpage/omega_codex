import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients.Basic
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz
namespace ArtinAllFields.OperatorCalculus.RankOneValues
open CategoryTheory Polynomial

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S] {x : A →+* R} {y : A →+* S}

section
variable {E : Type} [Ring E] [Algebra A E] {N : Submodule A E} {P F G : E} {c d : A}

def Eig (N : Submodule A E) (P F : E) (c : A) : Prop := (∀ n ∈ N, n * F ∈ N) ∧ P * F - c • P ∈ N

theorem Eig.add (h : Eig N P F c) (k : Eig N P G d) : Eig N P (F + G) (c + d) :=
  ⟨fun n hn => by rw [mul_add]; exact add_mem (h.1 n hn) (k.1 n hn), by convert add_mem h.2 k.2 using 1; rw [mul_add]; module⟩

theorem Eig.mul (h : Eig N P F c) (k : Eig N P G d) : Eig N P (F * G) (c * d) :=
  ⟨fun n hn => by rw [← mul_assoc]; exact k.1 _ (h.1 n hn), by
    convert add_mem (k.1 _ h.2) (N.smul_mem c k.2) using 1; rw [sub_mul, mul_assoc, smul_mul_assoc]; module⟩

theorem Eig.const (c : A) : Eig N P (algebraMap A E c) c := by
  simpa [Eig, Algebra.algebraMap_eq_smul_one] using fun n => N.smul_mem (x := n) c

theorem Eig.smul (h : Eig N P F c) (d : A) : Eig N P (d • F) (d * c) := by
  rw [Algebra.smul_def]; exact (Eig.const d).mul h

theorem Eig.of_sub (h : Eig N P F c) (k : Eig N P (d • F - G) 0) : Eig N P G (d * c) := by
  simpa using (h.smul d).add (k.smul (-1))

theorem Eig.aeval (h : Eig N P F c) (p : A[X]) : Eig N P (aeval F p) (p.eval c) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using Eig.const a
  | add p q a b => simpa using a.add b
  | monomial n a k => simpa [pow_succ, mul_assoc] using k.mul h

end

theorem Eig.kill {M : Type} [AddCommGroup M] [Module A M] {N : Submodule A (Module.End A M)} {P ε : Module.End A M} {m : ℕ}
    {s : M →ₗ[A] Fin m → A} {t : (Fin m → A) →ₗ[A] M} {c : A} {I : Ideal A} (jac : ∀ c, IsUnit (y c) → ∀ a ∈ I, IsUnit (y (c + a)))
    (u : IsUnit (y c)) (hε : ε ∈ I • (⊤ : Submodule A (Module.End A M))) (h : Eig N P (t ∘ₗ s * ε) c) : ∃ c, IsUnit (y c) ∧ c • P ∈ N := by
  obtain ⟨p, mo, -, co, e⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A (s ∘ₗ ε ∘ₗ t) I (by
    rintro _ ⟨v, rfl⟩
    exact CoefficientChange.map_mem (s ∘ₗ LinearMap.applyₗ (t v)) (fun _ h => h) hε)
  have k (p : A[X]) : ∀ v, Polynomial.aeval (t ∘ₗ s * ε) p (t v) = t (Polynomial.aeval (s ∘ₗ ε ∘ₗ t) p v) := by
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p q a b => simp [a, b]
    | monomial n a k => intro v; simpa [pow_succ] using k (s (ε (t v)))
  have z : Polynomial.aeval (t ∘ₗ s * ε) p * (t ∘ₗ s * ε) = 0 := by ext v; simp [k, e]
  refine ⟨p.eval c * c, ?_, by simpa [z] using ((h.aeval p).mul h).2⟩
  rw [map_mul, eval_eq_sum_range, Finset.sum_range_succ_comm, mo.coeff_natDegree]
  exact (jac _ (by simpa using u.pow _) _ (sum_mem fun i hi => I.mul_mem_right _
    (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)) (co i)))).mul u

variable {Y : Cx A} {i : ℤ} {r : ℕ} {F G : Module.End A (Y.X i)}

variable (Y i y) in
def rt : Submodule A (Module.End A (Y.X i)) :=
  LinearMap.range (LinearMap.compRight (M := Y.X i) A (Y.d (i - 1) i).hom) ⊔ RingHom.ker y • ⊤

variable (Y i) in
def lt : Submodule A (Module.End A (Y.X i)) := LinearMap.range (LinearMap.lcomp A (Y.X i) (Y.d i (i + 1)).hom)

theorem rightIdeal_mul_mem (h : F ∈ rt y Y i) (G) : F * G ∈ rt y Y i := by
  obtain ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 h
  rw [add_mul]
  exact Submodule.add_mem_sup ⟨a ∘ₗ G, rfl⟩ (CoefficientChange.map_mem (LinearMap.mulRight A G) (fun _ h => h) hk)

theorem mul_mem_rightIdeal_of_comm_d (h : F ∈ rt y Y i) (G' : Module.End A (Y.X (i - 1))) (e : G ∘ₗ (Y.d (i - 1) i).hom = (Y.d (i - 1) i).hom ∘ₗ G') :
    G * F ∈ rt y Y i := by
  obtain ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 h
  rw [mul_add]
  exact Submodule.add_mem_sup ⟨G' ∘ₗ a, congr($e ∘ₗ a).symm⟩ (CoefficientChange.map_mem (LinearMap.mulLeft A G) (fun _ h => h) hk)

theorem hom_f_mul_mem_rightIdeal (h : F ∈ rt y Y i) (f : Y ⟶ Y) : (f.f i).hom * F ∈ rt y Y i :=
  mul_mem_rightIdeal_of_comm_d h (f.f _).hom (congrArg ModuleCat.Hom.hom (f.comm (i - 1) i).symm)

theorem mul_mem_rightIdeal_of_mem_left (k : G ∈ lt Y i) (h : F ∈ rt y Y i) : G * F ∈ rt y Y i := by
  obtain ⟨b, rfl⟩ := k
  refine mul_mem_rightIdeal_of_comm_d h 0 (LinearMap.ext fun v => ?_)
  have : (Y.d i (i + 1)).hom ((Y.d (i - 1) i).hom v) = 0 := congr($(Y.d_comp_d (i - 1) i (i + 1)).hom v)
  simp [this]

theorem mul_lt (k : G ∈ lt Y i) (F) : F * G ∈ lt Y i := by
  obtain ⟨b, rfl⟩ := k; exact ⟨F ∘ₗ b, rfl⟩

theorem lt_f (k : G ∈ lt Y i) (f : Y ⟶ Y) : G * (f.f i).hom ∈ lt Y i := by
  obtain ⟨b, rfl⟩ := k; exact ⟨b ∘ₗ (f.f _).hom, congr(b ∘ₗ $(f.comm i (i + 1)).hom).symm⟩

theorem rankAt_iff {f : Y ⟶ Y} : RankAt y f i r ↔ ∃ h, IsUnit (y h) ∧ ∃ (s : Y.X i →ₗ[A] Fin r → A) (t : (Fin r → A) →ₗ[A] Y.X i),
    h • (f.f i).hom - t ∘ₗ s ∈ rt y Y i ⊔ lt Y i := by
  constructor
  · rintro ⟨h, u, a, b, s, t, k⟩
    have := CoefficientChange.map_mem (ModuleCat.homLinearEquiv (S := A)).toLinearMap (J := RingHom.ker y) (fun _ h => h) k
    refine ⟨h, u, s.hom, t.hom, Submodule.mem_sup.2 ⟨_, Submodule.add_mem_sup ⟨a.hom, rfl⟩ this, _, ⟨b.hom, rfl⟩, ?_⟩⟩
    ext v; simp; abel
  · rintro ⟨h, u, s, t, k⟩
    obtain ⟨_, l, _, ⟨b, rfl⟩, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 l
    refine ⟨h, u, ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.ofHom s, ModuleCat.ofHom t, Set.mem_of_eq_of_mem ?_
      (CoefficientChange.map_mem (ModuleCat.homLinearEquiv (S := A)).symm.toLinearMap (J := RingHom.ker y) (fun _ h => h) hk)⟩
    ext v
    have : (Y.d _ _).hom (a v) + k v + b ((Y.d _ _).hom v) = h • (f.f i).hom v - t (s v) := congr($e v)
    change h • (f.f i).hom v - (Y.d _ _).hom (a v) - b ((Y.d _ _).hom v) - t (s v) = k v
    linear_combination (norm := module) -this

theorem rankAt_idx {Y' : Cx A} {f : Y ⟶ Y'} (k : RankAt y f i r) (p q : ℤ) (hp : p = i - 1) (hq : q = i + 1) :
    ∃ h : A, IsUnit (y h) ∧ ∃ (a : Y.X i ⟶ Y'.X p) (b : Y.X q ⟶ Y'.X i) (s : Y.X i ⟶ .of A (Fin r → A)) (t : _),
    h • f.f i - a ≫ Y'.d _ _ - Y.d _ _ ≫ b - s ≫ t ∈ RingHom.ker y • (⊤ : Submodule A (Y.X i ⟶ Y'.X i)) := by
  subst hp hq; exact k

theorem exists_toCycles {f : Y ⟶ Y} (k : RankAt y f (i + 1) 0) :
    ∃ h π, IsUnit (y h) ∧ h • (f.f i).hom - π ∈ lt Y i ∧ ∀ G ∈ lt Y i, G * π ∈ rt y Y i := by
  obtain ⟨h, u, a, b, s, t, k⟩ := rankAt_idx k i _ (by simp) rfl
  refine ⟨h, (h • f.f i - Y.d _ _ ≫ a).hom, u, ⟨a.hom, by ext; simp⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  obtain rfl : s = 0 := by ext _ k; exact k.elim0
  have : (h • f.f i - Y.d _ _ ≫ a) ≫ Y.d i (i + 1) ∈ RingHom.ker y • (⊤ : Submodule A _) := by
    simpa using CoefficientChange.map_mem (Linear.leftComp A _ (Y.d i (i + 1))) (J := RingHom.ker y) (fun _ h => h) k
  exact Submodule.mem_sup_right (CoefficientChange.map_mem (LinearMap.compRight (M := Y.X i) A g ∘ₗ (ModuleCat.homLinearEquiv (S := A)).toLinearMap)
    (fun _ h => h) this)

theorem nakayama_idem (jac : ∀ c, IsUnit (y c) → ∀ a ∈ RingHom.ker x, IsUnit (y (c + a))) (hu : ∀ a, IsUnit (x a) → IsUnit (y a))
    {f : Y ⟶ Y} {c : A} {m : ℕ} (uc : IsUnit (y c)) (idem : (f.f i).hom * (f.f i).hom - c • (f.f i).hom ∈ rt y Y i ⊔ lt Y i)
    (fin : RankAt y f i m) (hx : RankAt x f i r) (top : r = 0 ∨ RankAt y f (i + 1) 0) : RankAt y f i r := by
  rw [rankAt_iff] at fin hx ⊢
  obtain ⟨h₁, u₁, s, t, k₁⟩ := fin
  obtain ⟨h₂, u₂, s₀, t₀, k₂⟩ := hx
  replace u₂ := hu _ u₂
  set e := (f.f i).hom
  set N := rt y Y i ⊔ lt Y i
  obtain ⟨n, hn, ε, hε, eq⟩ := Submodule.mem_sup.1 ((show rt x Y i ⊔ lt Y i ≤ N ⊔ RingHom.ker x • ⊤ from
    sup_le (sup_le_sup_right (le_sup_of_le_left le_sup_left) _) (le_sup_of_le_left le_sup_right)) k₂)
  replace eq : h₂ • e - ε = n + t₀ ∘ₗ s₀ := by linear_combination (norm := module) -eq
  have Ee : Eig N e e c := ⟨fun n hn => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    rw [add_mul]; exact Submodule.add_mem_sup (rightIdeal_mul_mem ha _) (lt_f hb f), idem⟩
  have EN {n} (hn : n ∈ N) : Eig N e n 0 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    simp only [Eig, zero_smul, sub_zero, mul_add]
    refine ⟨fun n hn => Submodule.add_mem_sup ?_ (mul_lt hb _), Submodule.add_mem_sup (hom_f_mul_mem_rightIdeal ha f) (mul_lt hb _)⟩
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hn
    rw [add_mul]; exact add_mem (rightIdeal_mul_mem ha' _) (mul_mem_rightIdeal_of_mem_left hb' ha)
  rcases top with rfl | top
  · obtain rfl : s₀ = 0 := Subsingleton.elim _ _
    obtain ⟨d, u, k⟩ := ((Ee.of_sub (EN k₁)).mul (Ee.of_sub (d := h₂) (G := ε) (EN (by simpa [eq] using hn)))).kill jac
      (by simp [uc, u₁, u₂]) hε
    exact ⟨d, u, 0, 0, by simpa using k⟩
  obtain ⟨h₃, π, u₃, p₁, p₂⟩ := exists_toCycles top
  have Eπ : Eig N e π (h₃ * c) := Ee.of_sub (EN (Submodule.mem_sup_right p₁))
  have Nπ {n} (hn : n ∈ N) : n * π ∈ rt y Y i := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hn
    rw [add_mul]; exact add_mem (rightIdeal_mul_mem ha _) (p₂ _ hb)
  let N' := rt y Y i ⊔ LinearMap.range (LinearMap.compRight (M := Y.X i) A ((e * π) ∘ₗ t₀))
  have st (F) : ∀ n ∈ N', n * F ∈ N' := fun n hn => by
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hn
    rw [add_mul]; exact Submodule.add_mem_sup (rightIdeal_mul_mem ha _) ⟨b ∘ₗ F, rfl⟩
  have Ee' : Eig N' (e * π) (e * π) (h₃ * c * c) := ⟨st _, Submodule.mem_sup_left (Nπ (Eπ.mul Ee).2)⟩
  have EN' {n} (hn : n ∈ N) : Eig N' (e * π) (n * π) 0 := by
    refine ⟨st _, Submodule.mem_sup_left ?_⟩
    rw [zero_smul, sub_zero, mul_assoc]
    refine hom_f_mul_mem_rightIdeal ?_ f
    simpa [sub_mul] using sub_mem (Submodule.smul_mem _ h₃ (hom_f_mul_mem_rightIdeal (Nπ hn) f)) (mul_mem_rightIdeal_of_mem_left p₁ (Nπ hn))
  have E₀ : Eig N' (e * π) (t₀ ∘ₗ s₀ * π) 0 := ⟨st _, Submodule.mem_sup_right ⟨s₀ ∘ₗ π, by rw [zero_smul, sub_zero]; rfl⟩⟩
  have E₁ := Ee'.of_sub (d := h₁) (G := t ∘ₗ s ∘ₗ π) (EN' k₁)
  have E₂ := Ee'.of_sub (d := h₂) (G := ε * π) (by
    rw [← smul_mul_assoc, ← sub_mul, eq, add_mul]; simpa using (EN' hn).add E₀)
  obtain ⟨d, u, k⟩ := (E₁.mul E₂).kill jac (by simp [uc, u₁, u₂, u₃]) (CoefficientChange.map_mem (LinearMap.mulRight A π) (fun _ h => h) hε)
  obtain ⟨a, ha, _, ⟨b, rfl⟩, k⟩ := Submodule.mem_sup.1 k
  change a + ((e * π) ∘ₗ t₀) ∘ₗ b = _ at k
  refine ⟨d * (h₃ * c), by simp [u, uc, u₃], b, (e * π) ∘ₗ t₀, ?_⟩
  convert sub_mem (Submodule.mem_sup_left ha : a ∈ N) (N.smul_mem d Eπ.2) using 1
  linear_combination (norm := module) -k

theorem rank_dvd {f g : End Y} (h : RankAt y f i r) (k : f ∣ g) : RankAt y g i r := by
  obtain ⟨u, rfl⟩ := k; exact h.precomp u

theorem rank_congr {Y' : Cx A} {f g : Y ⟶ Y'} (h : RankAt y f i r) (k : RankAt y (f - g) i 0) : RankAt y g i r := by
  simpa using h.add (k.smul (-1))

theorem nakayama (jac : ∀ c, IsUnit (y c) → ∀ a ∈ RingHom.ker x, IsUnit (y (c + a))) (hu : ∀ a, IsUnit (x a) → IsUnit (y a))
    {z : End Y} {n : ℕ} (sp : SplitAt y z i n) (hx : RankAt x (z ^ n : End Y) i r) (top : r = 0 ∨ RankAt y (z ^ n : End Y) (i + 1) 0) :
    RankAt y (z ^ n : End Y) i r := by
  obtain ⟨⟨m, fin⟩, Q, u, k⟩ := sp
  obtain ⟨e, c, uc, dv, idem, back⟩ : ∃ (e : End Y) (c : A), IsUnit (y c) ∧ z ^ n ∣ e ∧ RankAt y (e * e - c • e : End Y) i 0 ∧
      RankAt y (z ^ n * e - c • z ^ n : End Y) i 0 := by
    obtain ⟨P, c, uc, d₁, d₂⟩ : ∃ (P : A[X]) (c : A), IsUnit (y c) ∧ X ^ n ∣ P ∧ Q ∣ P - C c :=
      ⟨(C (Q.coeff 0) - Q) ^ n, Q.coeff 0 ^ n, by simpa using u.pow n, pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp)) n,
        by simpa using sub_dvd_pow_sub_pow (C (Q.coeff 0) - Q) (C (Q.coeff 0)) n⟩
    refine ⟨aeval z P, c, uc, ?_, rank_dvd k ?_, rank_dvd k ?_⟩
    · simpa only [map_pow, aeval_X] using _root_.map_dvd (aeval z) d₁
    · simpa only [map_pow, aeval_X, map_mul, map_sub, aeval_C, mul_sub, Algebra.smul_def, Algebra.commutes] using
        _root_.map_dvd (aeval z) (mul_dvd_mul d₁ d₂)
    · simpa only [map_pow, aeval_X, map_mul, map_sub, aeval_C, mul_sub, Algebra.smul_def, Algebra.commutes] using
        _root_.map_dvd (aeval z) (mul_dvd_mul_left (X ^ n) d₂)
  obtain ⟨h, uh, s, t, idem⟩ := rankAt_iff.1 idem
  rw [Subsingleton.elim s 0, LinearMap.comp_zero, sub_zero] at idem
  have := nakayama_idem jac hu (c := h * c) (by simp [uh, uc]) (by
    change (h • (e.f i).hom) * (h • (e.f i).hom) - (h * c) • h • (e.f i).hom ∈ _
    change h • ((e.f i).hom * (e.f i).hom - c • (e.f i).hom) ∈ _ at idem
    convert Submodule.smul_mem _ h idem using 1
    rw [smul_mul_smul_comm]; module) ((rank_dvd fin dv).smul h) ((rank_dvd hx dv).smul h) (top.imp_right fun k => (rank_dvd k dv).smul h)
  exact RankAt.of_smul (rank_congr ((this.of_smul uh).postcomp (z ^ n : End Y)) back) uc

theorem cuts_of_jac (jac : ∀ c, IsUnit (y c) → ∀ a ∈ RingHom.ker x, IsUnit (y (c + a))) (hu : ∀ a, IsUnit (x a) → IsUnit (y a))
    {z : End Y} {j : ℤ} (h : Cuts x z j) (k : Riesz y z) : Cuts y z j := by
  have ab (i) (hi : i > j) : ∃ n : ℕ, RankAt y (z ^ n : End Y) i 0 := by
    obtain ⟨n, hn⟩ := h.above i hi
    obtain ⟨m, hm⟩ := k i
    exact ⟨n + m, nakayama jac hu (hm.mono (by omega)) (rank_dvd hn (pow_dvd_pow _ (by omega))) (.inl rfl)⟩
  obtain ⟨n, hn⟩ := h.one
  obtain ⟨m, hm⟩ := k j
  obtain ⟨l, hl⟩ := ab (j + 1) (by omega)
  exact ⟨k, ab, n + m + l, nakayama jac hu (hm.mono (by omega)) (rank_dvd hn (pow_dvd_pow _ (by omega)))
    (.inr (rank_dvd hl (pow_dvd_pow _ (by omega))))⟩

end ArtinAllFields.OperatorCalculus.RankOneValues
