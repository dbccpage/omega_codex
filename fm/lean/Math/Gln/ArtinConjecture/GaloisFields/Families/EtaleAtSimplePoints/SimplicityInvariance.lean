import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.CohomologyAtPoint
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open Matrix

variable {L L' : Type} [Field L] [Field L'] {T H : Type} {rk : ℕ → ℕ}
variable {ι : L →+* L'} (C : FieldExtensionCoordinates ι) (D : Dat L T H rk)

theorem sum_mulVec' {α : Type} {m n : ℕ} {R : Type} [CommRing R] (s : Finset α) (M : α → Matrix (Fin m) (Fin n) R)
    (x : Fin n → R) : (∑ a ∈ s, M a) *ᵥ x = ∑ a ∈ s, M a *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem coordinateVector_mulVec_map (j : C.J) {m n : ℕ} (M : Matrix (Fin m) (Fin n) L') (x : Fin n → L) :
    C.cv j (M *ᵥ fun a => ι (x a)) = M.map (C.φ j) *ᵥ x := by
  funext a
  simp only [FieldExtensionCoordinates.cv, mulVec, dotProduct, Matrix.map_apply]
  rw [C.sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, C.smul, mul_comm]

theorem mat_rec {m n : ℕ} (M : Matrix (Fin m) (Fin n) L') :
    ∃ S : Finset C.J, ∀ a b, M a b = ∑ j ∈ S, ι (C.φ j (M a b)) * C.b j := by
  classical
  obtain ⟨S, hS⟩ := C.rc (Finset.univ.image fun p : Fin m × Fin n => M p.1 p.2)
  exact ⟨S, fun a b => hS _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))⟩

theorem mulVec_rec {m n : ℕ} (M : Matrix (Fin m) (Fin n) L') (S : Finset C.J)
    (hS : ∀ a b, M a b = ∑ j ∈ S, ι (C.φ j (M a b)) * C.b j) (x : Fin n → L) :
    M *ᵥ (fun a => ι (x a)) = ∑ j ∈ S, C.b j • (fun a => ι ((M.map (C.φ j) *ᵥ x) a)) := by
  funext a
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Matrix.map_apply]
  calc ∑ k, M a k * ι (x k) = ∑ k, ∑ j ∈ S, ι (C.φ j (M a k)) * C.b j * ι (x k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, ← hS a k]
    _ = ∑ j ∈ S, ∑ k, ι (C.φ j (M a k)) * C.b j * ι (x k) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem span_map {β : ℕ} {m : Matrix (Fin (rk β)) (Fin (rk β)) L}
    (hm : m ∈ Submodule.span L (Set.range fun h : H => D.hY h β)) :
    m.map ι ∈ Submodule.span L' (Set.range fun h : H => (D.map ι).hY h β) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact Submodule.subset_span ⟨h, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add ι)]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (c • x).map ι = ι c • x.map ι := by ext a b; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem map_coordinate_mem_span {β : ℕ} {m : Matrix (Fin (rk β)) (Fin (rk β)) L'}
    (hm : m ∈ Submodule.span L' (Set.range fun h : H => (D.map ι).hY h β)) (j : C.J) :
    m.map (C.φ j) ∈ Submodule.span L (Set.range fun h : H => D.hY h β) := by
  suffices ∀ c : L', (c • m).map (C.φ j) ∈ Submodule.span L (Set.range fun h : H => D.hY h β) by
    simpa using this 1
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    intro c
    have : (c • (D.map ι).hY h β).map (C.φ j) = C.φ j c • D.hY h β := by
      ext a b
      simp only [Dat.map, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, C.smul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  | zero =>
    intro c
    have : (c • (0 : Matrix (Fin (rk β)) (Fin (rk β)) L')).map (C.φ j) = 0 := by ext a b; simp [C.zero]
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro c
    have : (c • (x + y)).map (C.φ j) = (c • x).map (C.φ j) + (c • y).map (C.φ j) := by
      ext a b; simp [C.add]
    rw [this]; exact Submodule.add_mem _ (hx c) (hy c)
  | smul c' x _ hx =>
    intro c
    rw [smul_smul]; exact hx _

include C in
theorem simple_map (β : ℕ) (h : D.Simple β) : (D.map ι).Simple β := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi o => h1 i hi ((occurs_map_iff_occurs C D i).1 o), (occurs_map_iff_occurs C D β).2 h2, ?_⟩
  intro f' hfG hfB
  have hf' : ∀ x, f' x = LinearMap.toMatrix' f' *ᵥ x := fun x => (LinearMap.toMatrix'_mulVec f' x).symm
  obtain ⟨S, hS⟩ := mat_rec C (LinearMap.toMatrix' f')
  have key : ∀ j, ∃ m ∈ Submodule.span L (Set.range fun h : H => D.hY h β), ∀ x ∈ D.GeneralizedEigenvectorCycles β,
      m *ᵥ x - (LinearMap.toMatrix' f').map (C.φ j) *ᵥ x ∈ D.B β := by
    intro j
    have hG : ∀ x ∈ D.GeneralizedEigenvectorCycles β, Matrix.toLin' ((LinearMap.toMatrix' f').map (C.φ j)) x ∈ D.GeneralizedEigenvectorCycles β := by
      intro x hx
      rw [Matrix.toLin'_apply, ← coordinateVector_mulVec_map, ← hf']; exact coordinateVector_mem_genEigenvectors C D (hfG _ (GE_map C D hx)) j
    have hB : ∀ x ∈ D.B β, Matrix.toLin' ((LinearMap.toMatrix' f').map (C.φ j)) x ∈ D.B β := by
      intro x hx
      rw [Matrix.toLin'_apply, ← coordinateVector_mulVec_map, ← hf']; exact (B_iff C D β _).1 (hfB _ ((B_map_iff C D β x).2 hx)) j
    obtain ⟨m, hm, hmx⟩ := h3 _ hG hB
    exact ⟨m, hm, fun x hx => by simpa [Matrix.toLin'_apply] using hmx x hx⟩
  choose m hmS hm using key
  refine ⟨∑ j ∈ S, C.b j • (m j).map ι, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (span_map D (hmS j)),
    fun x' hx' => ?_⟩
  obtain ⟨S', hS'⟩ := C.rec_vec x'
  rw [hf', hS', Matrix.mulVec_sum, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [mulVec_rec C _ S hS, sum_mulVec', ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Matrix.smul_mulVec, ← map_mulVec', ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e : (fun a => ι ((m j *ᵥ C.cv k x') a)) - (fun a => ι (((LinearMap.toMatrix' f').map (C.φ j) *ᵥ C.cv k x') a)) =
      fun a => ι ((m j *ᵥ C.cv k x' - (LinearMap.toMatrix' f').map (C.φ j) *ᵥ C.cv k x') a) := by
    funext a; simp
  rw [e]
  exact (B_map_iff C D β _).2 (hm j _ (coordinateVector_mem_genEigenvectors C D hx' k))

include C in
theorem simple_of_map (β : ℕ) (hp : D.Pres β) (h : (D.map ι).Simple β) : D.Simple β := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi o => h1 i hi ((occurs_map_iff_occurs C D i).2 o), (occurs_map_iff_occurs C D β).1 h2, ?_⟩
  intro f hfG hfB
  have hf : ∀ x, f x = LinearMap.toMatrix' f *ᵥ x := fun x => (LinearMap.toMatrix'_mulVec f x).symm
  have cvf : ∀ j (x : Fin (rk β) → L'), C.cv j (Matrix.toLin' ((LinearMap.toMatrix' f).map ι) x) = f (C.cv j x) := by
    intro j x; rw [Matrix.toLin'_apply, C.coordinateVector_map_mulVec, hf]
  obtain ⟨m', hm', hm⟩ := h3 (Matrix.toLin' ((LinearMap.toMatrix' f).map ι))
    (fun x hx => mem_genEigenvectors_of_coordinateVector C D hp fun j => by rw [cvf]; exact hfG _ (coordinateVector_mem_genEigenvectors C D hx j))
    (fun x hx => (B_iff C D β _).2 fun j => by rw [cvf]; exact hfB _ ((B_iff C D β x).1 hx j))
  obtain ⟨j0, hj0⟩ := C.one
  refine ⟨(C.φ j0 1)⁻¹ • m'.map (C.φ j0), Submodule.smul_mem _ _ (map_coordinate_mem_span C D hm' j0), fun x hx => ?_⟩
  have := (B_iff C D β _).1 (hm _ (GE_map C D hx)) j0
  rw [C.coordinateVector_sub, coordinateVector_mulVec_map, cvf, C.coordinateVector_map, map_smul] at this
  have := Submodule.smul_mem _ (C.φ j0 1)⁻¹ this
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hj0, one_smul, ← Matrix.smul_mulVec] at this

end ArtinGaloisProofs.f6_63v
