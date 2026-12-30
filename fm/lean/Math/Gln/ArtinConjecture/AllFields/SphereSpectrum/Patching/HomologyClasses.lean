import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.TateDefs
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Tate
variable {R M N P T : Type} [CommRing R] [AddCommGroup M] [DifferentialGrading M] [AddCommGroup N] [DifferentialGrading N] [AddCommGroup P] [DifferentialGrading P] [AddCommGroup T] [DifferentialGrading T]

theorem toZ [Module R M] (h : IsDifferentialGraded R M) : IsDifferentialGraded ℤ M := ⟨fun r x => map_zsmul d r x, fun r _ _ m => zsmul_mem m r, h.dd, h.d_mem, h.internal, h.neg⟩

theorem mem_cast {x : M} {m n : ℤ} (h : x ∈ DifferentialGrading.X m) (e : m = n := by omega) : x ∈ DifferentialGrading.X n := e ▸ h

structure IsAdditiveChainMap (f : M → N) : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  mem : ∀ {n x}, x ∈ DifferentialGrading.X n → f x ∈ DifferentialGrading.X n
  comm : ∀ x, d (f x) = f (d x)

def cl : M →+ M ⧸ (d : M →+ M).range := QuotientAddGroup.mk' _

theorem cl_zero {x : M} : cl x = 0 ↔ ∃ y, d y = x := QuotientAddGroup.eq_zero_iff x

@[simp] theorem cl_d (x : M) : cl (d x) = 0 := cl_zero.2 ⟨x, rfl⟩

theorem cl_eq {x y : M} : cl x = cl y ↔ ∃ w, x = y + d w := by
  rw [← sub_eq_zero, ← map_sub, cl_zero]
  exact exists_congr fun w => eq_comm.trans sub_eq_iff_eq_add'

namespace IsAdditiveChainMap
variable {f f' : M → N} {g : N → P} {z : M → M} {x y : M}

theorem of [Module R M] [Module R N] {f : M →ₗ[R] N} (h : IsHom 0 f) : IsAdditiveChainMap f := ⟨f.map_add, fun m => mem_cast (h.deg m), h.comm⟩

def hom (h : IsAdditiveChainMap f) : M →+ N := .mk' f h.add

theorem zero (h : IsAdditiveChainMap f) : f 0 = 0 := h.hom.map_zero
theorem sub (h : IsAdditiveChainMap f) (x y) : f (x - y) = f x - f y := h.hom.map_sub x y
theorem zsmul (h : IsAdditiveChainMap f) (n : ℤ) (x) : f (n • x) = n • f x := map_zsmul h.hom n x
theorem cyc (h : IsAdditiveChainMap f) (c : d x = 0) : d (f x) = 0 := by rw [h.comm, c, h.zero]

protected theorem id : IsAdditiveChainMap fun x : M => x := ⟨fun _ _ => rfl, id, fun _ => rfl⟩

theorem comp (k : IsAdditiveChainMap g) (h : IsAdditiveChainMap f) : IsAdditiveChainMap fun x => g (f x) := ⟨by simp [h.add, k.add], fun m => k.mem (h.mem m), by simp [h.comm, k.comm]⟩

theorem iterate (h : IsAdditiveChainMap z) : ∀ k, IsAdditiveChainMap z^[k]
  | 0 => .id
  | k + 1 => (h.iterate k).comp h

theorem minus (h : IsAdditiveChainMap f) (k : IsAdditiveChainMap f') : IsAdditiveChainMap fun x => f x - f' x :=
  ⟨fun x y => by rw [h.add, k.add]; abel, fun m => sub_mem (h.mem m) (k.mem m), by simp [h.comm, k.comm]⟩

theorem sum {f : ℕ → M → N} (h : ∀ k, IsAdditiveChainMap (f k)) (s : Finset ℕ) : IsAdditiveChainMap fun x => ∑ k ∈ s, f k x :=
  ⟨by simp [fun k => (h k).add, Finset.sum_add_distrib], fun m => sum_mem fun k _ => (h k).mem m, by simp [fun k => (h k).comm]⟩

theorem congr (h : IsAdditiveChainMap f) (e : cl x = cl y) : cl (f x) = cl (f y) := by
  obtain ⟨w, rfl⟩ := cl_eq.1 e
  simp [h.add, ← h.comm]

theorem bd (h : IsAdditiveChainMap f) (e : cl x = 0) : cl (f x) = 0 := by rw [h.congr (y := 0) e, h.zero, map_zero]

theorem inj₀ (h : IsAdditiveChainMap f) (q : IsQuasiIsomorphism f) (c : d x = 0) : cl (f x) = 0 ↔ cl x = 0 :=
  ⟨fun e => cl_zero.2 ((cl_zero.1 e).elim fun w => q.inj x w c), h.bd⟩

theorem inj (h : IsAdditiveChainMap f) (q : IsQuasiIsomorphism f) (c : d x = 0) (c' : d y = 0) (e : cl (f x) = cl (f y)) : cl x = cl y := by
  rw [← sub_eq_zero, ← map_sub, ← h.inj₀ q (by simp [c, c']), h.sub, map_sub, e, sub_self]

variable (h : IsAdditiveChainMap f) (hM : IsDifferentialGraded ℤ M) (hN : IsDifferentialGraded ℤ N)
include h hM hN

theorem part (n x) : f (hM.part n x) = hN.part n (f x) := by
  have := Deg.map_part (f := h.hom) (e := 0) (fun _ _ m => mem_cast (h.mem m)) hM hN n x
  rwa [add_zero] at this

theorem surj (q : IsQuasiIsomorphism f) {n} {y : N} (m : y ∈ DifferentialGrading.X n) (c : d y = 0) : ∃ x ∈ DifferentialGrading.X n, d x = 0 ∧ cl (f x) = cl y := by
  obtain ⟨x, w, a, b⟩ := q.surj y c
  refine ⟨hM.part n x, hM.part_mem _ _, by rw [hM.d_part, a, map_zero], cl_eq.2 ⟨hN.part (n + 1) w, ?_⟩⟩
  rw [h.part hM hN, b, map_add, hN.part_self m, hN.d_part, add_sub_cancel_right]

theorem cone (q : IsQuasiIsomorphism f) (a : ℕ) {n} {y : N} (mx : x ∈ DifferentialGrading.X n) (my : y ∈ DifferentialGrading.X (n + 1)) (c : (-1 : ℤ) ^ a • d x = 0) (e : (-1 : ℤ) ^ a • d y = f x) :
    ∃ x' ∈ DifferentialGrading.X (n + 1), ∃ y' ∈ DifferentialGrading.X (n + 1 + 1), (-1 : ℤ) ^ a • d x' = x ∧ f x' = y + (-1 : ℤ) ^ a • d y' := by
  have ss : (-1 : ℤ) ^ a * (-1) ^ a = 1 := by simp [← mul_pow]
  generalize (-1 : ℤ) ^ a = s at *
  obtain ⟨u, mu, rfl⟩ := hM.exists_homog mx (q.inj x (s • y) ((IsUnit.of_mul_eq_one _ ss).smul_eq_zero.1 c) (by rwa [map_zsmul]))
  have m : y - s • f u ∈ DifferentialGrading.X (n + 1) := sub_mem my (zsmul_mem (h.mem mu) s)
  obtain ⟨v, mv, cv, k⟩ := h.surj hM hN q m (by rw [map_sub, map_zsmul, h.comm, ← e, smul_smul, ss, one_smul, sub_self])
  obtain ⟨w, mw, k⟩ := hN.exists_homog (sub_mem (h.mem mv) m) (cl_zero.1 (by rw [map_sub, k, sub_self]))
  refine ⟨s • u + v, add_mem (zsmul_mem mu s) mv, s • w, zsmul_mem mw s, ?_, ?_⟩
  · rw [map_add, cv, add_zero, map_zsmul, smul_smul, ss, one_smul]
  · rw [map_zsmul, smul_smul, ss, one_smul, k, h.add, h.zsmul]; abel

omit h hN in
theorem of_parts {Q : M → Prop} (x : M) (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x + y)) (H : ∀ n, Q (hM.part n x)) : Q x := by
  have (x : M) : ∀ᶠ s : Finset ℤ in Filter.atTop, ∑ n ∈ s, hM.part n x = x := by
    refine hM.induct (p := fun x => ∀ᶠ s : Finset ℤ in Filter.atTop, ∑ n ∈ s, hM.part n x = x) (fun n x m => ?_) (fun x y a b => ?_) x
    · exact (Filter.eventually_ge_atTop {n}).mono fun s l => by simp [hM.part_apply _ m, Finset.singleton_subset_iff.1 l]
    · exact (a.and b).mono fun s l => by simp [Finset.sum_add_distrib, l.1, l.2]
  obtain ⟨s, e⟩ := (this x).exists
  exact e ▸ Finset.sum_induction _ Q add zero fun n _ => H n

theorem qis (inj : ∀ n, ∀ x ∈ DifferentialGrading.X n, d x = 0 → cl (f x) = 0 → cl x = 0) (surj : ∀ n, ∀ y ∈ DifferentialGrading.X n, d y = 0 → ∃ x, d x = 0 ∧ cl (f x) = cl y) : IsQuasiIsomorphism f := by
  refine ⟨fun x y c e => cl_zero.1 ?_, fun y c => ?_⟩
  · refine of_parts hM (Q := (cl · = 0)) x (map_zero _) (fun x y a b => by simp [a, b]) fun n =>
      inj n _ (hM.part_mem _ _) (by rw [hM.d_part, c, map_zero]) (cl_zero.2 ⟨hN.part (n + 1) y, ?_⟩)
    rw [hN.d_part, e, h.part hM hN, add_sub_cancel_right]
  · obtain ⟨x, a, b⟩ := of_parts hN (Q := fun y => ∃ x, d x = 0 ∧ cl (f x) = cl y) y ⟨0, by simp [h.zero]⟩
      (fun _ _ ⟨x, a, b⟩ ⟨y, c, e⟩ => ⟨x + y, by simp [h.add, a, b, c, e]⟩) fun n => surj n _ (hN.part_mem _ _) (by rw [hN.d_part, c, map_zero])
    exact ⟨x, (cl_eq.1 b).imp fun _ e => ⟨a, e⟩⟩

end IsAdditiveChainMap

structure Sect (z : M → M) (σ : T → M) : Prop where
  inj : ∀ k t, d t = 0 → cl (z^[k] (σ t)) = 0 → cl t = 0
  surj : ∀ k n, ∀ x ∈ DifferentialGrading.X n, d x = 0 → ∃ m, ∃ t ∈ DifferentialGrading.X n, d t = 0 ∧ cl (z^[m] (z^[k] (σ t))) = cl (z^[m] x)

structure Conj (z : M → M) (z' : N → N) (ε : M → N) : Prop where
  dgM : IsDifferentialGraded ℤ M
  dgN : IsDifferentialGraded ℤ N
  left : IsAdditiveChainMap z
  right : IsAdditiveChainMap z'
  cm : IsAdditiveChainMap ε
  qis : IsQuasiIsomorphism ε
  eq : ∀ x, d x = 0 → cl (ε (z x)) = cl (z' (ε x))

variable {z : M → M} {z' : N → N} {ε : M → N} {σ : T → M}

theorem Conj.iterate (h : Conj z z' ε) (k) {x} (c : d x = 0) : cl (ε (z^[k] x)) = cl (z'^[k] (ε x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (ih (h.left.cyc c)).trans ((h.right.iterate k).congr (h.eq x c))

theorem Conj.bd (h : Conj z z' ε) (k) {x} (c : d x = 0) : cl (z'^[k] (ε x)) = 0 ↔ cl (z^[k] x) = 0 := by
  rw [← h.iterate k c, h.cm.inj₀ h.qis ((h.left.iterate k).cyc c)]

theorem Conj.fitting (h : Conj z z' ε) (f : Fitting z') : Fitting z := fun n => (f n).imp fun k f x m c => by
  obtain ⟨⟨y, my, cy, e⟩, i⟩ := f _ (h.cm.mem m) (h.cm.cyc c)
  obtain ⟨v, mv, cv, e'⟩ := h.cm.surj h.dgM h.dgN h.qis my cy
  refine ⟨⟨v, mv, cv, cl_eq.1 (h.cm.inj h.qis ((h.left.iterate _).cyc c) ((h.left.iterate _).cyc cv) ?_)⟩, by simpa only [← cl_zero, h.bd _ c] using i⟩
  rw [h.iterate _ c, h.iterate _ cv, cl_eq.2 e, (h.right.iterate _).congr e']

theorem Conj.sect (h : Conj z z' ε) (hσ : IsAdditiveChainMap σ) (s : Sect z σ) : Sect z' fun t => ε (σ t) := by
  refine ⟨fun k t c e => s.inj k t c ((h.bd k (hσ.cyc c)).1 e), fun k n y my cy => ?_⟩
  obtain ⟨x, mx, cx, e⟩ := h.cm.surj h.dgM h.dgN h.qis my cy
  obtain ⟨m, t, mt, ct, e'⟩ := s.surj k n x mx cx
  refine ⟨m, t, mt, ct, ?_⟩
  rw [← Function.iterate_add_apply] at e' ⊢
  rw [← h.iterate _ (hσ.cyc ct), h.cm.congr e', h.iterate _ cx, (h.right.iterate _).congr e]

theorem Sect.qis (s : Sect z σ) (hz : IsAdditiveChainMap z) (hσ : IsAdditiveChainMap σ) (hε : IsAdditiveChainMap ε) (hT : IsDifferentialGraded ℤ T) (hN : IsDifferentialGraded ℤ N) (l : Localises z ε) : IsQuasiIsomorphism fun t => ε (σ t) := by
  refine (hε.comp hσ).qis hT hN (fun n t m c e => ?_) fun n y m c => ?_
  · obtain ⟨k, e⟩ := (l.ker n _ (hσ.mem m) (hσ.cyc c)).1 (cl_zero.1 e)
    exact s.inj k t c (cl_zero.2 e)
  · obtain ⟨x, mx, cx, e⟩ := l.surj n y m c
    obtain ⟨k, t, mt, ct, e'⟩ := s.surj 0 n x mx cx
    refine ⟨t, ct, ?_⟩
    rw [← cl_eq.2 e, ← sub_eq_zero, ← map_sub, ← hε.sub, cl_zero, l.ker n _ (sub_mem (hσ.mem mt) mx) (by simp [hσ.cyc ct, cx])]
    exact ⟨k, cl_zero.1 (by rw [(hz.iterate k).sub, map_sub]; exact sub_eq_zero.2 e')⟩

theorem Sect.smul [Module R M] (hM : IsDifferentialGraded R M) {z : Module.End R M} (s : Sect z σ) {u : R} (hu : IsUnit u) : Sect ⇑(u • z) σ := by
  obtain ⟨v, e⟩ := hu.exists_left_inv
  have cm (r : R) : IsAdditiveChainMap fun x : M => r • x := ⟨smul_add r, hM.smul_mem r, hM.d_smul r⟩
  have it (k x) : (⇑(u • z))^[k] x = u ^ k • z^[k] x := by simp only [← Module.End.pow_apply, smul_pow, LinearMap.smul_apply]
  have lin (k x) (r : R) : z^[k] (r • x) = r • z^[k] x := by simp only [← Module.End.pow_apply, map_smul]
  have can (k : ℕ) (x : M) : v ^ k • u ^ k • x = x := by rw [smul_smul, ← mul_pow, e, one_pow, one_smul]
  refine ⟨fun k t c h => s.inj k t c (by simpa only [it, can] using (cm (v ^ k)).bd h), fun k n x mx cx => ?_⟩
  obtain ⟨m, t, mt, ct, h⟩ := s.surj k n _ ((cm (v ^ k)).mem mx) ((cm _).cyc cx)
  refine ⟨m, t, mt, ct, ?_⟩
  rw [it m, it m, it, lin]
  exact (cm _).congr (by rw [(cm (u ^ k)).congr h, lin, smul_comm, can])

structure IsTelescopeColimit {A B : Type} [AddCommGroup A] [AddCommGroup B] (z : A →+ A) (π : ℕ → A →+ B) : Prop where
  step : ∀ k x, π (k + 1) (z x) = π k x
  surj : ∀ y, ∃ k x, π k x = y
  ker : ∀ k x, π k x = 0 → ∃ m, z^[m] x = 0

theorem IsTelescopeColimit.steps {A B : Type} [AddCommGroup A] [AddCommGroup B] {z : A →+ A} {π : ℕ → A →+ B} (h : IsTelescopeColimit z π) (k m x) : π (k + m) (z^[m] x) = π k x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← add_assoc, h.step, ih]

theorem IsTelescopeColimit.steps₀ {A B : Type} [AddCommGroup A] [AddCommGroup B] {z : A →+ A} {π : ℕ → A →+ B} (h : IsTelescopeColimit z π) (m x) : π m (z^[m] x) = π 0 x := by
  rw [← h.steps 0 m, zero_add]

theorem IsTelescopeColimit.sect {z : M →+ M} {π : ℕ → M →+ N} (h : IsTelescopeColimit z π) (hz : IsAdditiveChainMap z) (hπ : ∀ k, IsAdditiveChainMap (π k)) (hσ : IsAdditiveChainMap σ) (hT : IsDifferentialGraded ℤ T) (hN : IsDifferentialGraded ℤ N)
    (q : IsQuasiIsomorphism fun t => π 0 (σ t)) : Sect z σ := by
  have cm := (hπ 0).comp hσ
  refine ⟨fun k t c e => (cm.inj₀ q c).1 (by simpa only [h.steps₀] using (hπ k).bd e), fun k n x m c => ?_⟩
  obtain ⟨t, mt, ct, e⟩ := cm.surj hT hN q ((hπ k).mem m) ((hπ k).cyc c)
  obtain ⟨w, e⟩ := cl_eq.1 e
  obtain ⟨l, w, rfl⟩ := h.surj w
  obtain ⟨a, e⟩ := h.ker (k + l) (z^[l] (z^[k] (σ t)) - (z^[l] x + d (z^[k] w)))
    (by rw [map_sub, map_add, h.steps, h.steps, h.steps₀, ← (hπ _).comm, add_comm k l, h.steps, e, sub_self])
  rw [(hz.iterate a).sub, sub_eq_zero] at e
  refine ⟨a + l, t, mt, ct, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, e]
  exact (hz.iterate a).congr (by simp)

end Tate

end ArtinAllFields.SphereSpectrum.Pat
