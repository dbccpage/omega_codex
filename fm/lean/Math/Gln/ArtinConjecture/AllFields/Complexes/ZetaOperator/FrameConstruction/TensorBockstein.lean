import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.GradedSplitting
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch
variable {R M N L E C : Type} [CommRing R] {q k : ℕ} {e : ℤ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc R q) M] [AddCommGroup N] [DifferentialGrading N] [Module (Cyc R q) N]
  [AddCommGroup L] [DifferentialGrading L] [Module (Cyc R q) L] [AddCommGroup E] [DifferentialGrading E] [Module R E] [AddCommGroup C] [DifferentialGrading C] [Module R C]

theorem isIteratedBockstein_tensorProduct {a : M →ₛₗ[(Cyc.aug R q).toRingHom] E} {b : N →ₛₗ[(Cyc.aug R q).toRingHom] C} (ha : IsRed R q a) (hb : IsRed R q b)
    {s : E →ₛₗ[algebraMap R (Cyc R q)] M} (hs : IsHom 0 s) (sa : ∀ x, a (s x) = x) {κ : Module.End R C} (bo : IsIteratedBockstein R q b k κ) :
    IsRed R q (TensorProduct.map a b) ∧ IsIteratedBockstein R q (TensorProduct.map a b) k (κ.lTensor E) := by
  obtain ⟨σ, dσ, s0, sk, hσ⟩ := bo
  have := ha.proj
  have := hb.proj
  have rs {i} {f : Module.End R C} (e : ∀ x, b (σ i x) = f x) (z) : TensorProduct.map a b (TensorProduct.map s (σ i) z) = f.lTensor E z := by
    induction z with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | tmul x y => simp only [TensorProduct.map_tmul, sa, e, LinearMap.lTensor_tmul]
  have r0 (z) := (rs (f := .id) (congrFun s0) z).trans (LinearMap.lTensor_id_apply _ _ _)
  have ke (z) : ∃ y, z = per R q 0 • y + TensorProduct.map s (σ 0) (TensorProduct.map a b z) := by
    induction z with
    | zero => exact ⟨0, by simp only [map_zero, smul_zero, add_zero]⟩
    | add _ _ a b => obtain ⟨⟨x, a⟩, y, b⟩ := And.intro a b; exact ⟨x + y, by rw [map_add, map_add, smul_add, add_add_add_comm, ← a, ← b]⟩
    | tmul x y =>
      obtain ⟨u, hu⟩ := ha.ker (x - s (a x)) (by rw [map_sub, sa, sub_self])
      obtain ⟨v, hv⟩ := hb.ker (y - σ 0 (b y)) (by rw [map_sub, sub_eq_zero]; exact (congrFun s0 _).symm)
      refine ⟨u ⊗ₜ y + s (a x) ⊗ₜ v, ?_⟩
      rw [smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← hu, ← hv]
      simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.map_tmul]; abel
  refine ⟨⟨ha.up.tensor hb.up, ha.down.tensor hb.down, inferInstance, map_add _, (TensorProduct.map a b).2, hom_map ha.up hb.up ha.down hb.down ha.hom hb.hom,
    fun z => ⟨_, r0 z⟩, fun z e => by simpa only [e, map_zero, add_zero] using ke z⟩, fun i => TensorProduct.map s (σ i), fun l n x m => ?_,
    funext r0, funext (rs (congrFun sk)), fun l n z m => ?_⟩
  · exact KunnethModels.X_le ha.down hb.down ((DifferentialGrading.X (n + -l)).comap (TensorProduct.map s (σ l)).toAddMonoidHom)
      (fun i j h x a y b => KunnethModels.tmul_mem (hs.deg a) (dσ l b) (by omega)) m
  · let F (l) := (TensorProduct.map s (σ l)).toAddMonoidHom
    refine KunnethModels.X_le ha.down hb.down ((DifferentialGrading.d.comp (F l) - (F l).comp DifferentialGrading.d).eqLocus ((-1 : ℤ) ^ n • per R q l • F (l + 1))) (fun i j h x a y b => ?_) m
    obtain rfl : i + j = n := by omega
    change d (s x ⊗ₜ σ l y) - TensorProduct.map s (σ l) (d (x ⊗ₜ y)) = (-1 : ℤ) ^ (i + j) • per R q l • s x ⊗ₜ[Cyc R q] σ (l + 1) y
    simp only [d_tmul ha.down hb.down a, d_tmul ha.up hb.up (n := i) (hs.deg a), map_add, map_zsmul, TensorProduct.map_tmul, hs.comm,
      eq_add_of_sub_eq (hσ l j y b), TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_add, pow_add, mul_smul]
    abel

def each (f : ℕ → M →ₗ[Cyc R q] N) : Fix R q M →ₗ[R] Fix R q N where
  toFun y k := f k (y k)
  map_add' _ _ := funext fun k => (f k).map_add _ _
  map_smul' a y := funext fun k => (f k).map_smul (algebraMap R (Cyc R q) a) (y k)

theorem each_at (f : ℕ → M →ₗ[Cyc R q] N) (y k) : each f y k = f k (y k) := rfl

theorem sim_fix (F G : M →ₗ[Cyc R q] N) (h : Sim (Cyc R q) F G) : Sim R (Fix.map F) (Fix.map G) := by
  obtain ⟨h, e⟩ := h
  have add (x y : Fix R q N) (k) : (x + y) k = x k + y k := rfl
  refine ⟨each fun k => (-1 : ℤ) ^ k • h, fun y => funext fun k => (e (y k)).trans ?_⟩
  rcases k with _ | k
  · simp [add, each_at, Fix.d_zero]
  · rcases neg_one_pow_eq_or ℤ k with s | s <;> simp [add, each_at, Fix.d_succ, pow_succ, s] <;> abel

theorem htpy_of_sim (hM : IsDifferentialGraded (Cyc R q) M) (hE : IsDifferentialGraded R E) {f g : E →ₗ[R] Fix R q M} (hf : Deg e f) (hg : Deg e g) (h : Sim R f g) : Htpy R e f g := by
  obtain ⟨h, eq⟩ := h
  obtain ⟨P, mem, self, dP⟩ : ∃ P : ℤ → Module.End R (Fix R q M), (∀ n y, P n y ∈ DifferentialGrading.X n) ∧ (∀ n, ∀ y ∈ DifferentialGrading.X n, P n y = y) ∧ ∀ n y, d (P (n + 1) y) = P n (d y) := by
    refine ⟨fun n => each fun k => hM.part (n + k), fun n y => Fix.mem_iff.2 fun k => hM.part_mem _ _,
      fun n y m => funext fun k => hM.part_self (Fix.mem_iff.1 m k), fun n y => funext fun k => ?_⟩
    rcases k with _ | k
    · simp [each_at, Fix.d_zero, hM.d_part]
    · simp only [each_at, Fix.d_succ, hM.d_part, map_add, map_zsmul, map_smul]
      rw [show n + 1 + (k + 1 : ℕ) - 1 = n + (k + 1 : ℕ) by omega, show n + 1 + k = n + (k + 1 : ℕ) by omega]
  obtain ⟨G, hG⟩ := hE.exists_glue fun n => P (n + e + 1) ∘ₗ h
  refine ⟨G, fun n x m => by rw [hG n x m, ← add_assoc]; exact mem _ _, hE.induct (fun n x m => ?_) fun x y a b => ?_⟩
  · rw [← self _ _ (sub_mem (hf m) (hg m)), eq, hG n x m, hG _ _ (hE.d_mem m), map_add, ← dP, show n - 1 + e + 1 = n + e by omega]; rfl
  · simp only [map_add]; rw [add_sub_add_comm, a, b]; abel

theorem fix_lift (c : IsCyc R q) (hM : IsDifferentialGraded (Cyc R q) M) (hN : IsDifferentialGraded (Cyc R q) N) (hL : IsDifferentialGraded (Cyc R q) L) (hE : IsDifferentialGraded R E) (pr : Module.Projective (Cyc R q) L)
    {i : M →ₗ[Cyc R q] N} {π : N →ₗ[Cyc R q] L} (ses : IsHom 0 i ∧ IsHom 0 π ∧ Function.Injective i ∧ Function.Exact i π ∧ Function.Surjective π)
    {f : E →ₗ[R] Fix R q N} (hf : IsHom 0 f) (z : Sim R (fun x => Fix.map π (f x)) fun _ => 0) :
    ∃ g : E →ₗ[R] Fix R q M, IsHom 0 g ∧ Sim R f fun x => Fix.map i (g x) := by
  obtain ⟨hi, hπ, inj, ex, su⟩ := ses
  obtain ⟨r, s, dr, ds, e₁, e₂, e₃⟩ := exists_split hM hN hL hi.deg hπ.deg inj ex su
  obtain ⟨h, dh, eq⟩ := htpy_of_sim hL hE (g := 0) (hom_comp (e := 0) (Fix.isHom_map hπ) hf).deg (fun _ _ _ => zero_mem _) z
  let D : Module.End R (Fix R q N) := ⟨(DifferentialGrading.d (M := Fix R q N)).toAddHom, Fix.d_smul hN⟩
  obtain ⟨F, hF⟩ : ∃ F : E →ₗ[R] Fix R q N, ∀ x, F x = f x - (d (Fix.map s (h x)) + Fix.map s (h (d x))) :=
    ⟨f - (D ∘ₗ Fix.map s ∘ₗ h + Fix.map s ∘ₗ h ∘ₗ ⟨(DifferentialGrading.d (M := E)).toAddHom, hE.d_smul⟩), fun _ => rfl⟩
  have ps (y) : Fix.map π (Fix.map s y) = y := funext fun k => e₂ _
  have ir (x) : Fix.map i (Fix.map r (F x)) = F x := by
    have z : Fix.map π (F x) = 0 := by rw [hF, map_sub, map_add, ← (Fix.isHom_map hπ).comm, ps, ps, ← eq]; simp
    have : Fix.map i (Fix.map r (F x)) + Fix.map s (Fix.map π (F x)) = F x := funext fun k => e₃ _
    rwa [z, map_zero, add_zero] at this
  have sh {n x} (m : x ∈ DifferentialGrading.X n) : Fix.map s (h x) ∈ DifferentialGrading.X (n + 1) := Fix.mem_iff.2 fun k => add_zero (n + 1 + k) ▸ ds (Fix.mem_iff.1 (dh m) k)
  have ij : Function.Injective (Fix.map i) := fun x y e => funext fun k => inj (congrFun e k)
  refine ⟨Fix.map r ∘ₗ F, ⟨fun n x m => ?_, fun x => ij ?_⟩, Fix.map s ∘ₗ h, fun x => ?_⟩
  · have : F x ∈ DifferentialGrading.X (n + 0) := by
      rw [hF]; exact sub_mem (hf.deg m) (add_mem (by simpa using Fix.d_mem hN (sh m)) (by simpa using sh (hE.d_mem m)))
    exact Fix.mem_iff.2 fun k => add_zero (n + 0 + k) ▸ dr (Fix.mem_iff.1 this k)
  · rw [← (Fix.isHom_map hi).comm, LinearMap.comp_apply, LinearMap.comp_apply, ir, ir]
    simp [hF, hf.comm, hE.dd, Fix.dd hN c]
  · simp only [LinearMap.comp_apply, ir]; rw [hF, sub_sub_cancel]

end ArtinAllFields.Zeta.FrameConstruction
