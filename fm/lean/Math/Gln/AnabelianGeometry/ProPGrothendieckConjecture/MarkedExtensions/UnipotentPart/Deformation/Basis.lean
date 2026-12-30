import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule
section
variable {A V I M : Type} [CommRing A] [AddCommGroup V] [Module A V] [Fintype I]
def isBasisWithExtraVector (Z : Submodule A V) (b : I → V) (β : V) : Prop := (∀ z, z ∈ Z ↔ ∃ (c : I → A) (t : A), z = ∑ a, c a • b a + t • β) ∧
  ∀ (c : I → A) (t : A), ∑ a, c a • b a + t • β = 0 → c = 0 ∧ t = 0
variable {Z : Submodule A V} {b : I → V} {β : V}
theorem s5_b (F : isBasisWithExtraVector Z b β) (a) : b a ∈ Z := by
  classical
  exact (F.1 _).2 ⟨Pi.single a 1, 0, by simp [Pi.single_apply]⟩
theorem s5_le (F : ∀ z ∈ Z, ∃ (c : I → A) (t : A), z = ∑ a, c a • b a + t • β) {P : Submodule A V} (h : ∀ a, b a ∈ P) (h' : β ∈ P) : Z ≤ P := fun z m => by
  obtain ⟨c, t, rfl⟩ := F z m
  exact add_mem (sum_mem fun a _ => smul_mem _ _ (h a)) (smul_mem _ _ h')
theorem coeff_unique_of_isBasisWithExtraVector (F : isBasisWithExtraVector Z b β) {c c' : I → A} {t t' : A} (h : ∑ a, c a • b a + t • β = ∑ a, c' a • b a + t' • β) : c = c' ∧ t = t' := by
  have := F.2 (c - c') (t - t') (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; rw [← sub_eq_zero.2 h]; abel)
  rwa [sub_eq_zero, sub_eq_zero] at this
theorem s5_mul {J L : Type} [Fintype J] (r : Matrix L J A) (s : Matrix J I A) (a) : ∑ c, (r * s) a c • b c = ∑ e, r a e • ∑ c, s e c • b c := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem s5_rep [DecidableEq I] [Monoid M] (F : isBasisWithExtraVector Z b β) (k : M → V →ₗ[A] V) (k1 : ∀ z, k 1 z = z) (km : ∀ u v z, k (u * v) z = k v (k u z)) (kz : ∀ u, ∀ z ∈ Z, k u z ∈ Z) (kb : ∀ u, k u β = β) :
    ∃ (r : M →* Matrix I I A) (t : M → I → A), ∀ u a, k u (b a) = ∑ c, r u a c • b c + t u a • β := by
  choose r t h using fun u a => (F.1 _).1 (kz u _ (s5_b F a))
  refine ⟨⟨⟨fun u => .of (r u), funext fun a => (coeff_unique_of_isBasisWithExtraVector F (t' := 0) ((h 1 a).symm.trans ?_)).1⟩, fun u v => funext fun a =>
    (coeff_unique_of_isBasisWithExtraVector F (t' := ∑ e, r u a e * t v e + t u a) ((h _ a).symm.trans ?_)).1⟩, t, h⟩
  · simp [k1, Matrix.one_apply]
  · rw [km, h, s5_mul]
    simp [h, kb, Finset.sum_add_distrib, add_smul, Finset.sum_smul, mul_smul, add_assoc]
end
section
variable {K V I M : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype I] {Z : Submodule K V} {b : I → V} {β : V}
theorem s5_ext (F : isBasisWithExtraVector Z b β) (v : I → V) (w : V) : ∃ σ : Module.End K V, (∀ a, σ (b a) = v a) ∧ σ β = w := by
  classical
  let L := fun (b : I → V) (β : V) => (Fintype.linearCombination K b).coprod (LinearMap.toSpanSingleton K V β)
  obtain ⟨g, hg⟩ := (L b β).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x h => Prod.ext (F.2 _ _ h).1 (F.2 _ _ h).2)
  have h : ∀ (c : I → K) (t : K), (L v w ∘ₗ g) (∑ a, c a • b a + t • β) = ∑ a, c a • v a + t • w := fun c t => congrArg (L v w) (LinearMap.congr_fun hg (c, t))
  exact ⟨L v w ∘ₗ g, fun a => by simpa [Pi.single_apply] using h (Pi.single a 1) 0, by simpa using h 0 1⟩
theorem s5_fr {n : ℕ} (h : Module.finrank K Z = n + 1) (m : β ∈ Z) (z : β ≠ 0) : ∃ b : Fin n → V, isBasisWithExtraVector Z b β := by
  have : Module.Finite K Z := Module.finite_of_finrank_eq_succ h
  obtain ⟨C, hC⟩ := (span K {(⟨β, m⟩ : Z)}).exists_isCompl
  have e := finrank_add_eq_of_isCompl hC
  rw [finrank_span_singleton (by simpa using z), h, add_comm, add_left_inj] at e
  let g := Module.finBasisOfFinrankEq K C e
  have s : ∀ c : Fin n → K, ∑ a, c a • ((g a).1.1 : V) = (g.equivFun.symm c).1.1 := by simp
  refine ⟨fun a => (g a).1.1, fun y => ⟨fun o => ?_, ?_⟩, fun c t o => ?_⟩
  · obtain ⟨_, u, v, w, x⟩ := mem_sup.1 (hC.sup_eq_top.ge (mem_top (x := (⟨y, o⟩ : Z))))
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 u
    exact ⟨g.equivFun ⟨v, w⟩, t, by rw [s, g.equivFun.symm_apply_apply, add_comm]; exact (congrArg Subtype.val x).symm⟩
  · rintro ⟨c, t, rfl⟩
    exact add_mem (sum_mem fun a _ => smul_mem _ _ (g a).1.2) (smul_mem _ _ m)
  · rw [s] at o
    have : (g.equivFun.symm c).1 = 0 := disjoint_def.1 hC.disjoint _ (mem_span_singleton.2 ⟨-t, Subtype.ext (by rw [eq_neg_of_add_eq_zero_left o]; simp)⟩) (g.equivFun.symm c).2
    rw [this] at o
    exact ⟨g.equivFun.symm.injective (Subtype.ext (by simpa using this)), by simpa [z] using o⟩
variable {k : M → V →ₗ[K] V} {r r' : M → Matrix I I K} {t t' : M → I → K} {b' : I → V} {β' : V}
theorem s5_eq (F : isBasisWithExtraVector Z b β) (h : ∀ u a, k u (b a) = ∑ c, r u a c • b c + t u a • β) (h' : ∀ u a, k u (b' a) = ∑ c, r' u a c • b' c + t' u a • β') (kb : ∀ u, k u β = β)
    (c : I → V) (μ : V) (km : ∀ u, k u μ = μ) (s : Matrix I I K) (e : ∀ u a, k u (c a) - ∑ d, r u a d • c d - t u a • μ - ∑ d, (s * r' u - r u * s) a d • b' d ∈ span K {β'}) :
    ∃ σ : Module.End K V, (∀ a, σ (b a) = c a - ∑ d, s a d • b' d) ∧ σ β = μ ∧ ∀ z ∈ Z, ∀ u, σ (k u z) - k u (σ z) ∈ span K {β'} := by
  obtain ⟨σ, s1, s2⟩ := s5_ext F (fun a => c a - ∑ d, s a d • b' d) μ
  refine ⟨σ, s1, s2, fun z m u => s5_le (fun z => (F.1 z).1) (P := (span K {β'}).comap (σ ∘ₗ k u - k u ∘ₗ σ)) (fun a => ?_) (by simp [kb, s2, km]) m⟩
  have := add_mem (neg_mem (e u a)) (smul_mem _ (∑ d, s a d * t' u d) (mem_span_singleton_self β'))
  rw [mem_comap]
  convert this using 1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h, map_add, map_sum, map_smul, s1, s2, map_sub, h', Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, s5_mul, smul_sub, smul_add,
    Finset.sum_add_distrib, Finset.sum_smul, mul_smul]
  abel
theorem sum_smul_apply_basis_eq (h : ∀ u a, k u (b a) = ∑ c, r u a c • b c + t u a • β) (c : M →₀ K) (a) :
    c.sum (fun u x => x • k u (b a)) = ∑ d, (c.sum fun u x => x • r u) a d • b d + (c.sum fun u x => x * t u a) • β := by
  simp only [Finsupp.sum, h, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
theorem span_range_eq_top_of_exists_sub_sum_mem_span (F : isBasisWithExtraVector Z b β) (h : ∀ u a, k u (b a) = ∑ c, r u a c • b c + t u a • β) (S : ∀ f : Module.End K V, (∀ z ∈ Z, f z ∈ Z) → (∀ z ∈ span K {β}, f z ∈ span K {β}) →
    ∃ c : M →₀ K, ∀ z ∈ Z, f z - c.sum (fun u x => x • k u z) ∈ span K {β}) : span K (Set.range r) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  obtain ⟨σ, s1, s2⟩ := s5_ext F (fun a => ∑ d, φ a d • b d) 0
  obtain ⟨c, hc⟩ := S σ (s5_le (fun z => (F.1 z).1) (P := Z.comap σ) (fun a => (F.1 _).2 ⟨φ a, 0, by simp [s1]⟩) (by simp [s2]))
    fun z m => (span_singleton_le_iff_mem β (comap σ (span K {β}))).2 (by simp [s2]) m
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, funext fun a => ?_⟩
  obtain ⟨x, e⟩ := mem_span_singleton.1 (hc _ (s5_b F a))
  rw [sum_smul_apply_basis_eq h, s1, eq_sub_iff_add_eq, add_left_comm, ← add_smul, ← add_zero (∑ d, φ a d • b d), ← zero_smul K β] at e
  exact (coeff_unique_of_isBasisWithExtraVector F e).1
theorem exists_finsupp_sub_sum_mem_span_singleton (F : ∀ z ∈ Z, ∃ (c : I → K) (t : K), z = ∑ a, c a • b a + t • β) (bz : ∀ a, b a ∈ Z) (h : ∀ u a, k u (b a) = ∑ c, r u a c • b c + t u a • β) (kb : ∀ u, k u β = β)
    (S : span K (Set.range r) = ⊤) (f : Module.End K V) (f1 : ∀ z ∈ Z, f z ∈ Z) (f2 : ∀ z ∈ span K {β}, f z ∈ span K {β}) :
    ∃ c : M →₀ K, ∀ z ∈ Z, f z - c.sum (fun u x => x • k u z) ∈ span K {β} := by
  choose φ x e using fun a => F _ (f1 _ (bz a))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (S.ge (mem_top (x := Matrix.of φ)))
  have g : ∀ z, (f - c.sum fun u x => x • k u) z = f z - c.sum (fun u x => x • k u z) := fun z => by simp [Finsupp.sum]
  refine ⟨c, fun z m => g z ▸ s5_le F (P := (span K {β}).comap _) (fun a => ?_) ?_ m⟩
  · rw [mem_comap, g, sum_smul_apply_basis_eq h, hc, e]
    exact mem_span_singleton.2 ⟨_, by rw [add_sub_add_comm, ← sub_smul]; simp; rfl⟩
  · rw [mem_comap, g]
    exact sub_mem (f2 _ (mem_span_singleton_self β)) (sum_mem fun u _ => smul_mem _ _ (by rw [kb]; exact mem_span_singleton_self β))
end
end ProPGrothendieck.MarkedExtensions₂.B
