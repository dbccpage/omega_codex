import Mathlib
namespace ArtinAllFields.EF.Sh.CompletedFamilies
open IsLocalRing TensorProduct
variable {I W A B : Type} [CommRing W] [CommRing A] [CommRing B] [IsNoetherianRing A] (a : W →+* A)

theorem exists_sum {M : Type} [AddCommGroup M] [Module W M] [IsNoetherian W M] {N : Submodule W M} {z : I → M} (h : ∀ i, z i ∈ N) :
    ∃ (r : ℕ) (s : Fin r → M) (c : Fin r → I → W), (∀ k, s k ∈ N) ∧ ∀ i, z i = ∑ k, c k i • s k := by
  obtain ⟨r, s, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian N)
  choose c e using fun i => (Submodule.mem_span_range_iff_exists_fun W).1 (h i)
  exact ⟨r, s, fun k i => c i k, fun k => Submodule.subset_span ⟨k, rfl⟩, fun i => (e i).symm⟩

theorem map_mem {h : (I → A) →+* B} {f : A →+* B} (hf : ∀ z, (h fun _ => z) = f z) {J : Ideal A} {z : I → A} (m : ∀ i, z i ∈ J) : h z ∈ J.map f := by
  obtain ⟨r, s, c, m, e⟩ := exists_sum m
  rw [show z = ∑ k, c k * fun _ => s k by ext; simp [e], map_sum]
  exact sum_mem fun k _ => by rw [map_mul, hf]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (m k))

def Ext (f : A →+* B) (g : (I → W) →+* B) (h : (I → A) →+* B) : Prop := (∀ z, (h fun _ => z) = f z) ∧ ∀ w, h (a ∘ w) = g w

variable {a} [IsLocalRing A] (res : Function.Surjective ((residue A).comp a)) {f : A →+* B} {g : (I → W) →+* B}
include res

theorem dense (S : Subring (I → A)) (hA : ∀ z, (fun _ => z) ∈ S) (hW : ∀ w, a ∘ w ∈ S) (z : I → A) (n : ℕ) :
    ∃ y ∈ S, ∀ i, z i - y i ∈ maximalIdeal A ^ n := by
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, m⟩ := ih
    obtain ⟨r, s, c, m, e⟩ := exists_sum m
    choose w hw using fun k i => res (residue A (c k i))
    refine ⟨y + ∑ k, a ∘ w k * fun _ => s k, add_mem hy (sum_mem fun k _ => mul_mem (hW _) (hA _)), fun i => ?_⟩
    rw [Pi.add_apply, ← sub_sub, e, Finset.sum_apply, ← Finset.sum_sub_distrib, pow_succ']
    exact sum_mem fun k _ => by simpa [sub_mul] using Ideal.mul_mem_mul (Ideal.Quotient.eq.1 (hw k i).symm) (m k)

theorem Ext.sub_mem {h h'} (k : Ext a f g h) (k' : Ext a f g h') (z) (n : ℕ) : h z - h' z ∈ (maximalIdeal A ^ n).map f := by
  obtain ⟨y, e : h y = h' y, m⟩ := dense res (h.eqLocus h') (fun z => (k.1 z).trans (k'.1 z).symm) (fun z => (k.2 z).trans (k'.2 z).symm) z n
  simpa [e] using Ideal.sub_mem _ (map_mem k.1 (z := z - y) m) (map_mem k'.1 (z := z - y) m)

variable [IsNoetherianRing W]

theorem exists_nil (e : ∀ w, (g fun _ => w) = f (a w)) {n : ℕ} (nil : maximalIdeal A ^ n ≤ RingHom.ker f) : ∃ h, Ext a f g h := by
  algebraize [a, f.comp a]
  obtain ⟨φ, hφ⟩ : ∃ φ : (I → W) ⊗[W] A →+* I → A, ∀ w z, φ (w ⊗ₜ z) = fun i => a (w i) * z :=
    ⟨(Algebra.TensorProduct.productMap ((Algebra.ofId W A).compLeft I) (Pi.constAlgHom W I A)).toRingHom, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (I → W) ⊗[W] A →+* B, ∀ w z, ψ (w ⊗ₜ z) = g w * f z :=
    ⟨(Algebra.TensorProduct.productMap (⟨g, e⟩ : (I → W) →ₐ[W] B) ⟨f, fun _ => rfl⟩).toRingHom, fun _ _ => rfl⟩
  have φA (z) : φ (1 ⊗ₜ z) = fun _ => z := by simp [hφ]
  have φW (w) : φ (w ⊗ₜ 1) = a ∘ w := by ext; simp [hφ]
  let q := (Ideal.Quotient.mk (maximalIdeal A ^ n)).compLeft I
  have su : Function.Surjective (q.comp φ) := Ideal.Quotient.mk_surjective.comp_left.forall.2 fun z => by
    obtain ⟨_, ⟨t, rfl⟩, m⟩ := dense res φ.range (fun z => ⟨_, φA z⟩) (fun w => ⟨_, φW w⟩) z n
    exact ⟨t, funext fun i => (Ideal.Quotient.eq.2 (m i)).symm⟩
  have le : RingHom.ker (q.comp φ) ≤ RingHom.ker ψ := fun t m => by
    replace m (i) : φ t i ∈ maximalIdeal A ^ n := Ideal.Quotient.eq_zero_iff_mem.1 (congrFun m i)
    obtain ⟨r, w, z, rfl⟩ := exists_sum_tmul_eq t
    obtain ⟨r', s, c, ms, k⟩ := exists_sum (N := ((maximalIdeal A ^ n).restrictScalars W).comap (Fintype.linearCombination W z))
      (z := fun i k => w k i) fun i => show ∑ k, a (w k i) * z k ∈ maximalIdeal A ^ n by simpa [hφ] using m i
    have hw (j) : w j = ∑ k, c k * fun _ => s k j := funext fun i => by simpa using congrFun (k i) j
    replace ms (k) : ∑ j, f (a (s k j)) * f (z j) = 0 := by simpa using @nil (∑ j, a (s k j) * z j) (ms k)
    simp only [RingHom.mem_ker, map_sum, hψ, hw, map_mul, e, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, ms]
  obtain ⟨h, k⟩ : ∃ h : _ →+* B, ∀ t, h (q (φ t)) = ψ t := ⟨_, (q.comp φ).liftOfSurjective_comp_apply su ⟨ψ, le⟩⟩
  exact ⟨h.comp q, fun z => by rw [← φA]; simp [k, hψ], fun w => by rw [← φW]; simp [k, hψ]⟩

theorem exists_ext (J : Ideal B) [IsAdicComplete J B] (le : ∀ n, (maximalIdeal A ^ n).map f ≤ J ^ n) (e : ∀ w, (g fun _ => w) = f (a w)) :
    ∃ h, Ext a f g h := by
  have nil (n : ℕ) : maximalIdeal A ^ n ≤ RingHom.ker ((Ideal.Quotient.mk (J ^ n)).comp f) := fun _ m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (le n (Ideal.mem_map_of_mem _ m))
  choose h k using fun n => exists_nil res (g := (Ideal.Quotient.mk (J ^ n)).comp g) (by simp [e]) (nil n)
  obtain ⟨H, hH⟩ : ∃ H : (I → A) →+* B, ∀ n z, Ideal.Quotient.mk _ (H z) = h n z :=
    ⟨IsAdicComplete.liftRingHom J h fun {m n} l => RingHom.ext fun z => sub_eq_zero.1 (((Ideal.map_eq_bot_iff_le_ker _).2 (nil m)).le
      (Ext.sub_mem res ⟨fun z => by simp [(k n).1], fun w => by simp [(k n).2]⟩ (k m) z m)), by simp⟩
  have ex {u v : B} (e : ∀ n : ℕ, Ideal.Quotient.mk (J ^ n) u = Ideal.Quotient.mk _ v) : u = v :=
    (IsHausdorff.eq_iff_smodEq (I := J)).2 fun n => by simpa [SModEq.sub_mem] using Ideal.Quotient.eq.1 (e n)
  exact ⟨H, fun z => ex fun n => (hH n _).trans ((k n).1 z), fun z => ex fun n => (hH n _).trans ((k n).2 z)⟩

end ArtinAllFields.EF.Sh.CompletedFamilies
