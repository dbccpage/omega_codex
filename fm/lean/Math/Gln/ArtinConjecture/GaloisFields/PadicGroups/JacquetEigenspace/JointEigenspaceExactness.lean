import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenPartAdditive
open Module
variable {ι : Type} {E1 E2 E3 : Type} [AddCommGroup E1] [Module ℂ E1] [AddCommGroup E2] [Module ℂ E2]
  [AddCommGroup E3] [Module ℂ E3]

def gs (f : ι → End ℂ E1) (c : ι → ℂ) (s : Finset ι) : Submodule ℂ E1 :=
  ⨅ j ∈ s, End.maxGenEigenspace (f j) (c j)

theorem mem_jointGenEigenspace_iff {f : ι → End ℂ E1} {c : ι → ℂ} {s : Finset ι} {y : E1} :
    y ∈ gs f c s ↔ ∀ j ∈ s, ∃ m : ℕ, ((f j - c j • 1) ^ m) y = 0 := by
  simp only [gs, Submodule.mem_iInf, End.mem_maxGenEigenspace]

theorem pow_semiconj {f : End ℂ E1} {g : End ℂ E2} {p : E1 →ₗ[ℂ] E2} (h : ∀ z, p (f z) = g (p z)) (m : ℕ) (z : E1) :
    p ((f ^ m) z) = (g ^ m) (p z) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ih, h]

theorem lift_one [FiniteDimensional ℂ E2] [FiniteDimensional ℂ E3] {f : End ℂ E2} {g : End ℂ E3}
    {p : E2 →ₗ[ℂ] E3} (h : ∀ z, p (f z) = g (p z)) (z : E2) (hz : ∃ m : ℕ, (g ^ m) (p z) = 0) :
    ∃ z0 w : E2, ∃ N : ℕ, (f ^ N) z0 = 0 ∧ p z0 = p z ∧ z = z0 + (f ^ N) w := by
  obtain ⟨N, ⟨h1, h2⟩, hN⟩ := (((LinearMap.eventually_isCompl_ker_pow_range_pow f).and
    (LinearMap.eventually_isCompl_ker_pow_range_pow g)).and (Filter.eventually_ge_atTop (finrank ℂ E3))).exists
  obtain ⟨a, ha, b, ⟨w, rfl⟩, hab⟩ := Submodule.mem_sup.1 (h1.sup_eq_top.ge (Submodule.mem_top (x := z)))
  obtain ⟨m, hm⟩ := hz
  refine ⟨a, w, N, LinearMap.mem_ker.1 ha, ?_, hab.symm⟩
  have e : p ((f ^ N) w) = 0 := by
    have hk : (g ^ (m + N)) (p ((f ^ N) w)) = 0 := by
      have e0 : p ((f ^ N) w) = p z - p a := by rw [← hab, map_add, add_sub_cancel_left]
      rw [e0, map_sub, add_comm, pow_add, End.mul_apply, End.mul_apply, hm, map_zero, ← End.mul_apply,
        ← pow_add, add_comm, pow_add, End.mul_apply, ← pow_semiconj h, LinearMap.mem_ker.1 ha, map_zero, map_zero,
        sub_zero]
    rw [pow_semiconj h] at hk ⊢
    refine Submodule.disjoint_def.1 h2.disjoint _ ?_ ⟨_, rfl⟩
    rw [End.ker_pow_eq_ker_pow_finrank_of_le hN]
    exact End.ker_pow_le_ker_pow_finrank g _ (LinearMap.mem_ker.2 hk)
  rw [← hab, map_add, e, add_zero]

theorem jointGenEigenspace_stable_sub_smul {f : ι → End ℂ E1} {c : ι → ℂ} (hc : ∀ j k z, f j (f k z) = f k (f j z)) (s : Finset ι) (a : ι) :
    ∀ z ∈ gs f c s, (f a - c a • 1) z ∈ gs f c s := by
  intro z hz
  rw [mem_jointGenEigenspace_iff] at hz ⊢
  intro j hj
  obtain ⟨m, hm⟩ := hz j hj
  refine ⟨m, ?_⟩
  have : ∀ w, (f a - c a • 1) ((f j - c j • 1) w) = (f j - c j • 1) ((f a - c a • 1) w) := fun w => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, hc a j w, smul_sub,
      smul_comm (c a) (c j) w]
    abel
  rw [← pow_semiconj this, hm, map_zero]

theorem exists_lift_mem_jointGenEigenspace [FiniteDimensional ℂ E2] [FiniteDimensional ℂ E3] {f : ι → End ℂ E2} {g : ι → End ℂ E3}
    {c : ι → ℂ} {p : E2 →ₗ[ℂ] E3} (hp : Function.Surjective p) (h : ∀ j z, p (f j z) = g j (p z))
    (hc : ∀ j k z, f j (f k z) = f k (f j z)) (s : Finset ι) :
    ∀ y ∈ gs g c s, ∃ z ∈ gs f c s, p z = y := by
  induction s using Finset.induction_on with
  | empty => exact fun y _ => (hp y).imp fun z hz => ⟨mem_jointGenEigenspace_iff.2 (by simp), hz⟩
  | insert a s ha ih =>
    intro y hy
    rw [mem_jointGenEigenspace_iff] at hy
    obtain ⟨z, hz, rfl⟩ := ih y (mem_jointGenEigenspace_iff.2 fun j hj => hy j (Finset.mem_insert_of_mem hj))
    let F : End ℂ (gs f c s) := (f a - c a • 1).restrict (jointGenEigenspace_stable_sub_smul hc s a)
    have hF : ∀ u : gs f c s, (p ∘ₗ (gs f c s).subtype) (F u) = (g a - c a • 1) ((p ∘ₗ (gs f c s).subtype) u) :=
      fun u => by simp [F, h]
    obtain ⟨z0, w, N, h0, h1, -⟩ := lift_one hF ⟨z, hz⟩ (hy a (Finset.mem_insert_self a s))
    refine ⟨z0.1, mem_jointGenEigenspace_iff.2 fun j hj => ?_, h1⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · refine ⟨N, ?_⟩
      have e := pow_semiconj (p := (gs f c s).subtype) (f := F) (g := f j - c j • 1) (fun u => rfl) N z0
      rw [h0, map_zero] at e
      exact e.symm
    · exact mem_jointGenEigenspace_iff.1 z0.2 j hj

theorem finrank_jointGenEigenspace_add [FiniteDimensional ℂ E1] [FiniteDimensional ℂ E2] [FiniteDimensional ℂ E3] {e : ι → End ℂ E1}
    {f : ι → End ℂ E2} {g : ι → End ℂ E3} {c : ι → ℂ} {i : E1 →ₗ[ℂ] E2} {p : E2 →ₗ[ℂ] E3}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hx : Function.Exact i p)
    (h' : ∀ j z, i (e j z) = f j (i z)) (h : ∀ j z, p (f j z) = g j (p z))
    (hc : ∀ j k z, f j (f k z) = f k (f j z)) (s : Finset ι) :
    finrank ℂ (gs f c s) = finrank ℂ (gs e c s) + finrank ℂ (gs g c s) := by
  have h1 : ∀ j z, p ((f j - c j • 1) z) = (g j - c j • 1) (p z) := fun j z => by simp [h]
  have h2 : ∀ j z, i ((e j - c j • 1) z) = (f j - c j • 1) (i z) := fun j z => by simp [h']
  let P : gs f c s →ₗ[ℂ] gs g c s := p.restrict fun z hz => mem_jointGenEigenspace_iff.2 fun j hj => by
    obtain ⟨m, hm⟩ := mem_jointGenEigenspace_iff.1 hz j hj
    exact ⟨m, by rw [← pow_semiconj (h1 j), hm, map_zero]⟩
  let I : gs e c s →ₗ[ℂ] gs f c s := i.restrict fun z hz => mem_jointGenEigenspace_iff.2 fun j hj => by
    obtain ⟨m, hm⟩ := mem_jointGenEigenspace_iff.1 hz j hj
    exact ⟨m, by rw [← pow_semiconj (h2 j), hm, map_zero]⟩
  have hI : Function.Injective I := fun a b hab => Subtype.ext (hi (congrArg Subtype.val hab))
  have hP : Function.Surjective P := fun y => by
    obtain ⟨z, hz, e'⟩ := exists_lift_mem_jointGenEigenspace hp h hc s y.1 y.2
    exact ⟨⟨z, hz⟩, Subtype.ext e'⟩
  have hker : LinearMap.ker P = LinearMap.range I := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw⟩ := (hx z.1).1 (congrArg Subtype.val hz)
      refine ⟨⟨w, mem_jointGenEigenspace_iff.2 fun j hj => ?_⟩, Subtype.ext hw⟩
      obtain ⟨m, hm⟩ := mem_jointGenEigenspace_iff.1 z.2 j hj
      exact ⟨m, hi (by rw [pow_semiconj (h2 j), hw, hm, map_zero])⟩
    · rintro ⟨w, rfl⟩
      exact Subtype.ext (hx.apply_apply_eq_zero w.1)
  rw [← LinearMap.finrank_range_add_finrank_ker P, LinearMap.range_eq_top.2 hP, hker,
    LinearMap.finrank_range_of_inj hI, finrank_top, add_comm]

end ArtinGaloisProofs.GenEigenPartAdditive
