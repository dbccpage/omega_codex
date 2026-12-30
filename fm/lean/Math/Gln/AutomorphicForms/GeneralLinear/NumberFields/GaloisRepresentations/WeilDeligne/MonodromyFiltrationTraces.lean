import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.SemisimpleTraces

open Module LinearMap Submodule
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection.ClassesLc
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
  {U W C : Submodule ℂ V} {U' W' : Submodule ℂ V'} {N : End ℂ V} {N' : End ℂ V'} {χ : G → ℂ}

def lay (N : End ℂ V) (k : ℕ) : Submodule ℂ V := ker N ⊓ range (N ^ k)
theorem range_succ (k : ℕ) : range (N ^ (k + 1)) = (range (N ^ k)).map N := by rw [pow_succ', End.mul_eq_comp, range_comp]
theorem range_le (k : ℕ) : range (N ^ (k + 1)) ≤ range (N ^ k) := by rw [pow_succ]; exact range_comp_le_range _ _
theorem lay_eq_bot_of_pow_eq_zero {m k : ℕ} (h : N ^ m = 0) (le : m ≤ k) : lay N k = ⊥ := by simp [lay, pow_eq_zero_of_le le h]
theorem Hom.pow (H : Hom ρ ρ χ N) (k : ℕ) : Hom ρ ρ (χ ^ k) (N ^ k) := fun g x => by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ', H g, ih, mul_smul]
theorem Hom.range (H : Hom ρ ρ χ N) (k : ℕ) : Inv ρ (range (N ^ k)) := range_eq_map (N ^ k) ▸ Inv.top.map (H.pow k)
theorem Hom.ker (H : Hom ρ ρ χ N) (c0 : ∀ g, χ g ≠ 0) : Inv ρ (ker N) := Inv.bot.comap H c0
theorem Hom.lay (H : Hom ρ ρ χ N) (c0 : ∀ g, χ g ≠ 0) (k : ℕ) : Inv ρ (lay N k) := (H.ker c0).inf (H.range k)
theorem lay_map_of_intertwine (e : V ≃ₗ[ℂ] V') (h : ∀ x, N' (e x) = e (N x)) (k : ℕ) : (lay N k).map e.toLinearMap = lay N' k := by
  have p x : (N' ^ k) (e x) = e ((N ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pow_succ', ih, h]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [lay, h, e.surjective.exists, p]
theorem IsSemisimpleSubspace.section (h : IsSemisimpleSubspace ρ ⊤) (H : Hom ρ ρ χ N) (c0 : ∀ g, χ g ≠ 0) (i : Inv ρ W) : ∃ s : End ℂ V, Hom ρ ρ χ⁻¹ s ∧ (∀ y, s y ∈ W) ∧ ∀ y ∈ W.map N, N (s y) = y := by
  obtain ⟨B, a, b, d, e⟩ := h.mono i le_top _ (H.ker c0)
  obtain ⟨P, HP, p, q, -⟩ := h.proj (i.map H) .bot disjoint_bot_right
  have m : W.map N ≤ B.map N := (map_mono e).trans (by rw [Submodule.map_sup]; exact sup_le (by rintro _ ⟨x, z, rfl⟩; exact z ▸ zero_mem _) le_rfl)
  obtain ⟨s, hs⟩ := (N.submoduleMap B).exists_rightInverse_of_surjective (range_eq_top.2 (N.submoduleMap_surjective B))
  let s' := s ∘ₗ P.codRestrict _ fun x => m (p x)
  have k y : N (s' y) = P y := congrArg Subtype.val (LinearMap.congr_fun hs _)
  refine ⟨B.subtype ∘ₗ s', fun g y => sub_eq_zero.1 (disjoint_def.1 d _ ?_ (sub_mem (a g _ (s' y).2) (smul_mem _ _ (s' _).2))), fun y => b (s' y).2, fun y r => (k y).trans (q y r)⟩
  have := H g (s' y)
  rw [k, hom_one.1 HP, ← k] at this
  simp [this, c0]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
theorem trace_lay_eq_of_equiv (H : Hom ρ ρ χ N) (c0 : ∀ g, χ g ≠ 0) (e : V ≃ₗ[ℂ] V') (He : Hom ρ ρ' 1 e.toLinearMap) (h : ∀ x, N' (e x) = e (N x)) (k g) : tr (ρ' g) (lay N' k) = tr (ρ g) (lay N k) := by
  rw [← lay_map_of_intertwine e h, tr_inj _ one_ne_zero (He g) (H.lay c0 k g) (by simp), one_mul]
omit [FiniteDimensional ℂ V'] in
theorem Hom.nil (H : Hom ρ ρ χ N) (w : G) (h : Function.Injective fun k : ℕ => χ w ^ k) : N ^ finrank ℂ V = 0 := by
  have : IsNilpotent N := by
    by_contra c
    refine Set.infinite_of_injective_forall_mem h (fun k => ?_) (End.finite_hasEigenvalue (mulLeftRight ℂ (ρ w, ρ w⁻¹)))
    refine End.hasEigenvalue_of_hasEigenvector (x := N ^ k) ⟨End.mem_eigenspace_iff.2 (LinearMap.ext fun x => ?_), fun e => c ⟨k, e⟩⟩
    simpa using H.pow k w (ρ w⁻¹ x)
  simpa [(isNilpotent_iff_charpoly N).1 this] using N.aeval_self_charpoly
omit [FiniteDimensional ℂ V'] in
theorem Hom.trace (H : Hom ρ ρ χ N) (c0 : ∀ g, χ g ≠ 0) {m : ℕ} (h : N ^ m = 0) (g : G) : trace ℂ V (ρ g) = ∑ j ∈ Finset.range m, (χ g)⁻¹ ^ j * tr (ρ g) (ClassesLc.lay N j) := by
  have (k : ℕ) : LinearMap.trace ℂ V (ρ g) = ∑ j ∈ Finset.range k, (χ g)⁻¹ ^ j * tr (ρ g) (ClassesLc.lay N j) + (χ g)⁻¹ ^ k * tr (ρ g) (LinearMap.range (N ^ k)) := by
    induction k with
    | zero => simp [End.one_eq_id, tr_top]
    | succ k ih => rw [ih, tr_map N (c0 g) (H g) (H.range k g), Finset.sum_range_succ, range_succ, ClassesLc.lay]; ring
  simpa [h, tr_bot] using this m

variable (ρ ρ' N N' W W') in
def Same : Prop := ∃ f : V →ₗ[ℂ] V', Hom ρ ρ' 1 f ∧ (∀ x ∈ W, f x = 0 → x = 0) ∧ W.map f = W' ∧ ∀ x ∈ W, N' (f x) = f (N x)
variable (h : IsSemisimpleSubspace ρ ⊤) (h' : IsSemisimpleSubspace ρ' ⊤) (H : Hom ρ ρ χ N) (H' : Hom ρ' ρ' χ N') (c0 : ∀ g, χ g ≠ 0)
include h h' H H' c0
theorem step (i : Inv ρ W) (i' : Inv ρ' W') (le : W.map N ≤ W) (le' : W'.map N' ≤ W') (e₀ : ∀ g, tr (ρ g) (ker N ⊓ W) = tr (ρ' g) (ker N' ⊓ W'))
    (e₁ : ∀ g, tr (ρ g) (ker N ⊓ W.map N) = tr (ρ' g) (ker N' ⊓ W'.map N')) : Same ρ ρ' (W.map N) (W'.map N') N N' → Same ρ ρ' W W' N N' := by
  rintro ⟨e, He, inj, sur, com⟩
  obtain ⟨C, a, d, s, t⟩ := h.compl ((H.ker c0).inf (i.map H)) ((H.ker c0).inf i) (inf_le_inf_left _ le)
  obtain ⟨C', a', d', s', t'⟩ := h'.compl ((H'.ker c0).inf (i'.map H')) ((H'.ker c0).inf i') (inf_le_inf_left _ le')
  obtain ⟨u, Hu, iu, rfl⟩ := exists_hom h h' a a' fun g => by rw [t, t', e₀, e₁]
  obtain ⟨r, Hr, r₁, r₂⟩ := h'.section H' c0 i'
  have b x (p : x ∈ C) := s.le (mem_sup_right p)
  have b' x (p : x ∈ C) := s'.le (mem_sup_right (mem_map_of_mem p))
  have D : Disjoint (W.map N) C := disjoint_def.2 fun x p q => disjoint_def.1 d x ⟨(b x q).1, p⟩ q
  obtain ⟨P, HP, p₁, p₂, p₃⟩ := h.proj (i.map H) a D
  obtain ⟨Q, HQ, q₁, q₂, q₃⟩ := h.proj a (i.map H) D.symm
  have me x (p : x ∈ W.map N) : e x ∈ W'.map N' := sur.le (mem_map_of_mem p)
  rw [hom_one] at He Hu HP HQ
  obtain ⟨f, F⟩ : ∃ f : V →ₗ[ℂ] V', ∀ x, f x = r (e (N (x - P x))) + e (P x) + u (Q x) := ⟨r ∘ₗ e ∘ₗ N ∘ₗ (1 - P) + e ∘ₗ P + u ∘ₗ Q, fun _ => rfl⟩
  have f₁ x (p : x ∈ W.map N) : f x = e x := by simp [F, p₂ x p, q₃ x p]
  have f₂ x (p : x ∈ C) : f x = u x := by simp [F, p₃ x p, q₂ x p, mem_ker.1 (b x p).1]
  have f₃ x (p : x ∈ W) : N' (f x) = e (N x) := by
    rw [F, map_add, map_add, r₂ _ (me _ (mem_map_of_mem (sub_mem p (le (p₁ x))))), com _ (p₁ x), mem_ker.1 (b' _ (q₁ x)).1]; simp
  have f₄ x : f x ∈ W' := F x ▸ add_mem (add_mem (r₁ _) (le' (me _ (p₁ x)))) (b' _ (q₁ x)).2
  refine ⟨f, hom_one.2 fun g x => ?_, fun x p q => ?_, le_antisymm (map_le_iff_le_comap.2 fun x _ => f₄ x) fun y p => ?_, fun x p => by rw [f₃ x p, f₁ _ (mem_map_of_mem p)]⟩
  · simp [F, Hr g, He, H g, HP, HQ, Hu, c0]
  · obtain ⟨y, m, z, m', rfl⟩ := mem_sup.1 (s.ge ⟨inj _ (mem_map_of_mem p) (by rw [← f₃ x p, q, map_zero]), p⟩)
    rw [map_add, f₁ y m.2, f₂ z m', add_eq_zero_iff_eq_neg] at q
    have o : e y = 0 := disjoint_def.1 d' _ ⟨(com y m.2).trans (by rw [mem_ker.1 m.1, map_zero]), me y m.2⟩ (q ▸ neg_mem (mem_map_of_mem m'))
    rw [inj y m.2 o, iu z m' (neg_eq_zero.1 (q.symm.trans o)), add_zero]
  · obtain ⟨_, ⟨x, m, rfl⟩, q⟩ := sur.ge (mem_map_of_mem p)
    obtain ⟨l, ⟨-, m₀⟩, _, ⟨z, m₂, rfl⟩, o⟩ := mem_sup.1 (s'.ge (x := y - f x) ⟨by simp [f₃ x m, q], sub_mem p (f₄ x)⟩)
    obtain ⟨l, m₁, rfl⟩ := sur.ge m₀
    exact ⟨l + z + x, add_mem (add_mem (le m₁) (b z m₂).2) m, by rw [map_add, map_add, f₁ l m₁, f₂ z m₂, o, sub_add_cancel]⟩
theorem iso {m : ℕ} (z : N ^ m = 0) (z' : N' ^ m = 0) (e : ∀ k g, tr (ρ g) (lay N k) = tr (ρ' g) (lay N' k)) : ∃ f : V ≃ₗ[ℂ] V', (∀ g x, ρ' g (f x) = f (ρ g x)) ∧ ∀ x, N' (f x) = f (N x) := by
  have : Same ρ ρ' (range (N ^ 0)) (range (N' ^ 0)) N N' := by
    refine Nat.decreasingInduction (motive := fun k _ => Same ρ ρ' (range (N ^ k)) (range (N' ^ k)) N N') (fun k _ ih => ?_) ⟨0, fun _ _ => by simp, by simp [z], by simp [z'], by simp⟩ m.zero_le
    refine step h h' H H' c0 (H.range k) (H'.range k) ?_ ?_ (e k) ?_ ?_ <;> simp only [← range_succ]
    exacts [range_le k, range_le k, e (k + 1), ih]
  obtain ⟨f, Hf, a, b, c⟩ := this
  simp only [pow_zero, End.one_eq_id, range_id, mem_top, forall_const, Submodule.map_top] at a b c
  exact ⟨.ofBijective f ⟨(injective_iff_map_eq_zero f).2 a, range_eq_top.1 b⟩, hom_one.1 Hf, c⟩

end GeneralLinearForms.LocalBijection.ClassesLc
