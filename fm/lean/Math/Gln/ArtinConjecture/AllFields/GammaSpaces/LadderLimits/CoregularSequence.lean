import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.CofreeModules
import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.FilteredModuleDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TruncatedHomology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open Tr

variable {A W R ι : Type} [CommRing A] {Y : Set A} {y : List A} {E N : ModuleCat.{0} A}

def LocNil (Y : Set A) (E : ModuleCat.{0} A) : Prop := ∀ s ∈ Y, ∀ v : E, ∃ n : ℕ, s ^ n • v = 0

theorem LocNil.sub (h : LocNil Y E) (u : N →ₗ[A] E) (hu : Function.Injective u) : LocNil Y N := fun s hs v =>
  (h s hs (u v)).imp fun n hn => hu (by rw [u.map_smul, hn, u.map_zero])

theorem coreg_ker (h : Coregular y E N) : ∃ u : N →ₗ[A] E, ∀ v : E, (∀ i < y.length, y.getD i 0 • v = 0) → ∃ w, u w = v ∧ ∀ a : A, a • v = 0 → a • w = 0 := by
  induction y generalizing E with
  | nil => exact h.elim fun e => ⟨e.symm.toLinearMap, fun v _ => ⟨e v, e.symm_apply_apply v, fun a h => by rw [← e.map_smul, h, e.map_zero]⟩⟩
  | cons f y ih =>
    obtain ⟨-, E₁, u, hu, ex, h⟩ := h
    obtain ⟨u', h'⟩ := ih h
    refine ⟨u ∘ₗ u', fun v hv => ?_⟩
    obtain ⟨v, rfl⟩ := (ex v).1 (hv 0 (Nat.succ_pos _))
    simp only [← u.map_smul, u.map_eq_zero_iff hu, LinearMap.comp_apply, hu.eq_iff] at hv ⊢
    exact h' v fun i hi => hv (i + 1) (Nat.succ_lt_succ hi)

theorem coreg_cofree [Fintype ι] {a b : ι → A} (ab : ∀ i, a i * b i = 0) (h : Coregular y E N) (hy : ∀ s ∈ y, s ∈ Y) (nil : LocNil Y E)
    (hN : Cofree a b (⊤ : Submodule A N)) : Cofree a b (⊤ : Submodule A E) ∧ ∀ i < y.length, ∀ v : E, (∀ l, a l • v = 0) → (∀ k < i, y.getD k 0 • v = 0) →
      ∃ w : E, (∀ l, a l • w = 0) ∧ (∀ k < i, y.getD k 0 • w = 0) ∧ y.getD i 0 • w = v := by
  induction y generalizing E with
  | nil => exact ⟨hN.equiv h.some.symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | cons f y ih =>
    obtain ⟨su, E₁, u, hu, ex, h⟩ := h
    rw [List.forall_mem_cons] at hy
    obtain ⟨c, ih⟩ := ih h hy.2 (nil.sub u hu)
    have c : Cofree a b (⊤ : Submodule A E) := .of_ker ab (algebraMap A _ f) su (by simp only [← map_pow]; exact nil f hy.1)
      (by rwa [Function.Exact.linearMap_ker_eq (g := algebraMap A (Module.End A E) f) ex, cofree_range u hu])
    refine ⟨c, ?_⟩
    rintro (_ | i) hi v k hv
    · obtain ⟨v, -, rfl⟩ := c.norm .univ v trivial fun l _ => k l
      obtain ⟨v, rfl⟩ := su v
      exact ⟨_, fun l => smul_norm ab v l (Finset.mem_univ l), fun _ h => absurd h (Nat.not_lt_zero _), smul_comm ..⟩
    · obtain ⟨v, rfl⟩ := (ex v).1 (hv 0 (Nat.succ_pos _))
      simp only [← u.map_smul, u.map_eq_zero_iff hu] at hv k
      obtain ⟨w, h₁, h₂, rfl⟩ := ih i (Nat.lt_of_succ_lt_succ hi) v k fun k hk => hv (k + 1) (Nat.succ_lt_succ hk)
      exact ⟨u w, fun l => by rw [← u.map_smul, h₁, u.map_zero], Nat.forall_lt_succ_left.2 ⟨ex.apply_apply_eq_zero w,
        fun k hk => by rw [← u.map_smul, List.getD_cons_succ, h₂ k hk, u.map_zero]⟩, (u.map_smul ..).symm⟩

variable [CommRing W] [CommRing R] [Algebra W A] (φ : W →+* R)

variable (A) in
def Semi {E : Type} [AddCommGroup E] [Module A E] (ℓ : E →+ R) : Prop := ∀ w v, ℓ (algebraMap W A w • v) = φ w * ℓ v

def IsDual (𝔞 : Ideal A) (Y : Set A) (E : ModuleCat.{0} A) : Prop := ∃ ℓ : E →+ R, Semi A φ ℓ ∧ (∀ v, (∀ a : A, ℓ (a • v) = 0) → v = 0) ∧
  ∀ f : A →+ R, Semi A φ f → (∀ a ∈ 𝔞, f a = 0) → (∀ s ∈ Y, ∃ n : ℕ, ∀ a, f (a * s ^ n) = 0) → ∃ v, ∀ a, ℓ (a • v) = f a

variable {φ} {π : W} {j : ℕ} {𝔞 : Ideal A}

theorem trunc_zero (hφ : IsTrunc φ π j) (w) : φ w = 0 ↔ π ^ j ∣ w := by rw [← RingHom.mem_ker, hφ.ker, Ideal.mem_span_singleton]

theorem IsDual.matrix (H : IsDual φ 𝔞 Y E) (hφ : IsTrunc φ π j) {C : Type} [CommRing C] [Algebra R C] {r : ℕ} (β : Module.Basis (Fin r) R C) (q : A →+* C)
    (lin : ∀ w, q (algebraMap _ _ w) = algebraMap R C (φ w)) (su : Function.Surjective q) (le : 𝔞 ≤ RingHom.ker q) (nil : ∀ s ∈ Y, ∃ n : ℕ, q (s ^ n) = 0) (h : A) :
    ∃ (v : Fin r → E) (a : Fin r → Fin r → W), φ (∑ i, a i i) = Algebra.trace R C (q h) ∧ (∀ i, ∀ s ∈ RingHom.ker q, s • v i = 0) ∧
      (∀ i, h • v i = ∑ k, algebraMap W A (a i k) • v k) ∧ (∀ w : Fin r → W, ∑ k, algebraMap W A (w k) • v k = 0 → ∀ i, π ^ j ∣ w i) ∧
      ∀ x, (∀ s ∈ RingHom.ker q, s • x = 0) → ∃ w : Fin r → W, x = ∑ k, algebraMap W A (w k) • v k := by
  obtain ⟨ℓ, sℓ, inj, ex⟩ := H
  choose v hv using fun i => ex ((β.coord i).toAddMonoidHom.comp q.toAddMonoidHom) (fun w a => by
    show β.coord i (q (_ * a)) = _
    rw [q.map_mul, lin, ← Algebra.smul_def, map_smul]; rfl) (fun a h => by simp [show q a = 0 from le h])
    fun s hs => (nil s hs).imp fun n hn a => by simp [-map_pow, hn]
  replace hv (i) (a : A) : ℓ (a • v i) = β.repr (q a) i := hv i a
  choose σ hσ using hφ.surjective
  choose b hb using fun i => su (β i)
  have sum (w : Fin r → W) (a : A) : ℓ (a • ∑ k, algebraMap W A (w k) • v k) = ∑ k, φ (w k) * β.repr (q a) k := by
    simp only [Finset.smul_sum, map_sum, smul_comm a (algebraMap W A _), sℓ _ _, hv]
  have kill (i s) (hs : q s = 0) : s • v i = 0 := inj _ fun a => by simp [smul_smul, hv, hs]
  have gen (x) (hx : ∀ s ∈ RingHom.ker q, s • x = 0) : x = ∑ k, algebraMap W A (σ (ℓ (b k • x))) • v k := sub_eq_zero.1 (inj _ fun a => by
    have := hx (a - ∑ k, algebraMap W A (σ (β.repr (q a) k)) * b k) (by
      simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, lin, hσ, hb]; simp only [← Algebra.smul_def, β.sum_repr, sub_self])
    rw [sub_smul, sub_eq_zero] at this
    rw [smul_sub, map_sub, sum, this, sub_eq_zero]
    simp only [Finset.sum_smul, map_sum, mul_smul, sℓ _ _, hσ]
    simp only [mul_comm])
  refine ⟨v, fun i k => σ (ℓ (b k • h • v i)), ?_, kill, fun i => gen _ fun s hs => by rw [smul_comm, kill i s hs, smul_zero], fun w hw i => ?_, fun x hx => ⟨_, gen x hx⟩⟩
  · simp [Algebra.trace_eq_matrix_trace β, Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, hσ, smul_smul, hv, hb, mul_comm]
  · have := (sum w (b i)).symm
    rw [hw] at this
    exact (trunc_zero hφ _).1 (by simpa [hb, Finsupp.single_apply] using this)

variable [IsDomain W] [IsPrincipalIdealRing W]

theorem trunc_baer (hφ : IsTrunc φ π j) : Module.Baer R R := fun I g => by
  obtain ⟨x, hx⟩ : ∃ x, ∀ w, φ w ∈ I ↔ x ∣ w := ⟨_, fun w => Submodule.IsPrincipal.mem_iff_generator_dvd (I.comap φ)⟩
  have z := (trunc_zero hφ _).2 dvd_rfl
  obtain ⟨x', e⟩ := (hx (π ^ j)).1 (z ▸ I.zero_mem)
  obtain ⟨u, hu⟩ := hφ.surjective (g ⟨φ x, (hx _).2 dvd_rfl⟩)
  have key (c) (s : I) (h : s.1 = φ (x * c)) : g s = φ (u * c) := by
    rw [mul_comm, map_mul] at h ⊢
    rw [hu, ← smul_eq_mul, ← g.map_smul]; exact congrArg g (Subtype.ext h)
  obtain ⟨u, rfl⟩ : x ∣ u := by
    rw [← mul_dvd_mul_iff_right (right_ne_zero_of_mul (e ▸ pow_ne_zero j hφ.irreducible.ne_zero)), ← e, ← trunc_zero hφ, ← key x' 0 (e ▸ z.symm), g.map_zero]
  refine ⟨.mulRight R (φ u), fun s hs => ?_⟩
  obtain ⟨s, rfl⟩ := hφ.surjective s
  obtain ⟨c, rfl⟩ := (hx _).1 hs
  rw [key c _ rfl, mul_right_comm, φ.map_mul _ u]; rfl

theorem Semi.extend (hφ : IsTrunc φ π j) (kill : ∀ v : E, algebraMap W A (π ^ j) • v = 0) (u : N →ₗ[A] E) (hu : Function.Injective u) {ℓ : N →+ R} (h : Semi A φ ℓ) :
    ∃ ℓ' : E →+ R, Semi A φ ℓ' ∧ ∀ v, ℓ' (u v) = ℓ v := by
  have (E : ModuleCat.{0} A) (kill : ∀ v : E, algebraMap W A (π ^ j) • v = 0) : ∃ _ : Module R E, ∀ w (v : E), φ w • v = algebraMap W A w • v := by
    choose σ hσ using hφ.surjective
    let _ := Module.compHom E (algebraMap W A)
    let _ : SMul R E := ⟨fun r v => σ r • v⟩
    have (w) (v : E) : σ (φ w) • v = w • v := by
      obtain ⟨c, hc⟩ := (trunc_zero hφ (σ (φ w) - w)).1 (by simp [hσ])
      rw [← sub_eq_zero, ← sub_smul, hc, mul_smul]; exact kill _
    exact ⟨hφ.surjective.moduleLeft φ this, this⟩
  obtain ⟨_, hE⟩ := this E kill
  obtain ⟨_, hN⟩ := this N fun v => hu (by rw [u.map_smul, kill, u.map_zero])
  obtain ⟨f, hf⟩ := (trunc_baer hφ).extension_property (M := N) (N := E) ⟨u.toAddHom, hφ.surjective.forall.2 fun w v => by rw [hN, RingHom.id_apply, hE]; exact u.map_smul ..⟩ hu
    ⟨ℓ.toAddHom, hφ.surjective.forall.2 fun w v => by rw [hN]; exact h w v⟩
  exact ⟨f.toAddMonoidHom, fun w v => by rw [← hE]; exact f.map_smul .., LinearMap.congr_fun hf⟩

theorem coreg_dual (hφ : IsTrunc φ π j) (h : Coregular y E N) (hy : ∀ s ∈ y, s ∈ Y) (nil : LocNil Y E) (mem : algebraMap W A (π ^ j) ∈ 𝔞)
    (kill : ∀ a ∈ 𝔞, ∀ v : E, a • v = 0) (hN : IsDual φ (𝔞 ⊔ .ofList y) Y N) : IsDual φ 𝔞 Y E := by
  induction y generalizing E 𝔞 with
  | nil =>
    obtain ⟨e⟩ := h
    rw [Ideal.ofList_nil, sup_bot_eq] at hN
    obtain ⟨ℓ, s, inj, ex⟩ := hN
    have (a : A) (v) : ℓ (e (a • v)) = ℓ (a • e v) := by rw [e.map_smul]
    exact ⟨ℓ.comp e.toAddMonoidHom, fun w v => (this ..).trans (s ..), fun v h => e.map_eq_zero_iff.1 (inj _ fun a => (this ..).symm.trans (h a)),
      fun f a b c => (e.surjective.exists.1 (ex f a b c)).imp fun v h a => (this ..).trans (h a)⟩
  | cons x y ih =>
    obtain ⟨su, E₁, u, hu, ex, h⟩ := h
    rw [List.forall_mem_cons] at hy
    rw [Ideal.ofList_cons, ← sup_assoc, sup_comm 𝔞] at hN
    obtain ⟨ℓ₁, s₁, inj, onto⟩ := ih h hy.2 (nil.sub u hu) (Ideal.mem_sup_right mem) (fun a ha v => hu (by
      obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 ha
      rw [u.map_smul, add_smul, kill b hb, mul_smul, show x • u v = 0 from ex.apply_apply_eq_zero v, smul_zero, add_zero, u.map_zero])) hN
    obtain ⟨ℓ, sℓ, e⟩ := s₁.extend hφ (kill _ mem) u hu
    simp only [← e, u.map_smul] at inj onto
    refine ⟨ℓ, sℓ, fun v hv => ?_, fun f sf kf nf => ?_⟩
    · obtain ⟨n, hn⟩ := nil x hy.1 v
      induction n generalizing v with
      | zero => rwa [pow_zero, one_smul] at hn
      | succ n ih =>
        obtain ⟨v, rfl⟩ := (ex v).1 (ih (x • v) (fun a => by rw [smul_smul, hv]) (by rwa [smul_smul, ← pow_succ]))
        rw [inj v hv, u.map_zero]
    · obtain ⟨n, hn⟩ := nf x hy.1
      induction n generalizing f with
      | zero => exact ⟨0, fun a => by simpa using (hn a).symm⟩
      | succ n ih =>
        obtain ⟨v, hv⟩ := su.exists.1 (ih (f.comp (.mulRight x)) (fun w a => (congrArg f (mul_assoc ..)).trans (sf w _)) (fun a ha => kf _ (𝔞.mul_mem_right _ ha))
          (fun s hs => (nf s hs).imp fun n hn a => (congrArg f (mul_right_comm ..)).trans (hn _)) fun a => by simpa [pow_succ, mul_assoc] using hn a)
        replace hv (a : A) : ℓ (a • x • v) = f (a * x) := hv a
        obtain ⟨g, hg⟩ : ∃ g : A →+ R, ∀ a, g a = f a - ℓ (a • v) := ⟨f - ℓ.comp ((smulAddHom A E).flip v), fun _ => rfl⟩
        obtain ⟨w, hw⟩ := onto g (fun w a => by rw [hg, hg, sf, smul_assoc, sℓ, mul_sub]) (fun a ha => by
          obtain ⟨c, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 ha
          rw [g.map_add, hg, hg, mul_smul, hv, kill b hb, kf b hb]; simp) fun s hs => by
          obtain ⟨n, hn⟩ := nf s hs
          obtain ⟨m, hm⟩ := nil s hs v
          exact ⟨m + n, fun a => by rw [hg, pow_add, ← mul_assoc, hn, mul_right_comm, mul_smul, hm, smul_zero, ℓ.map_zero, sub_zero]⟩
        exact ⟨u w + v, fun a => by rw [smul_add, ℓ.map_add, hw, hg, sub_add_cancel]⟩

end ArtinAllFields.GammaSpaceModel.Lim
