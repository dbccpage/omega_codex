import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.EF.VerticalConstants
open IsLocalRing ArtinSoluble.CA Function Submodule TensorProduct
variable {Λ A M : Type} [CommRing Λ] [CommRing A] [Algebra Λ A] [AddCommGroup M] [Module Λ M]

theorem flat_of_colon (h : ∀ (J : Ideal Λ) (a : Λ) (x : M), a • x ∈ J • (⊤ : Submodule Λ M) → x ∈ J.colon {a} • (⊤ : Submodule Λ M)) : Module.Flat Λ M := by
  refine Module.Flat.iff_forall_isTrivialRelation.2 fun {l f x} z => ?_
  let N {l} (f : Fin l → Λ) : Submodule Λ (Fin l → M) := span Λ {x | ∃ (c : Fin l → Λ) (y : M), ∑ i, f i * c i = 0 ∧ ∀ i, x i = c i • y}
  suffices x ∈ N f by
    obtain ⟨k, a, g, rfl⟩ := mem_span_set'.1 this
    choose c y z e using fun j => (g j).2
    exact ⟨k, fun i j => c j i, fun j => a j • y j, fun i => by simp [e, smul_comm (a _)], z⟩
  induction l with
  | zero => rw [Subsingleton.elim x 0]; exact zero_mem _
  | succ l ih =>
  obtain ⟨y, m, e, r⟩ : ∃ y ∈ N f, y 0 = x 0 ∧ ∑ i, f i • y i = 0 := by
    rw [Fin.sum_univ_succ, ← eq_neg_iff_add_eq_zero] at z
    refine smul_induction_on (h (.span (.range fun i : Fin l => f i.succ)) (f 0) (x 0)
      (z ▸ neg_mem (sum_mem fun i _ => smul_mem_smul (subset_span ⟨i, rfl⟩) trivial))) (fun a m y _ => ?_) ?_
    · obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (mem_colon_singleton.1 m)
      have r : ∑ i, f i * Matrix.vecCons a (-c) i = 0 := by simp [Fin.sum_univ_succ, mul_comm (f _), e]
      exact ⟨_, subset_span ⟨_, y, r, fun _ => rfl⟩, rfl, by simp only [smul_smul, ← Finset.sum_smul, r, zero_smul]⟩
    · rintro _ _ ⟨y, m, rfl, r⟩ ⟨y', m', rfl, r'⟩
      exact ⟨y + y', add_mem m m', rfl, by simp [Finset.sum_add_distrib, r, r']⟩
  have le : N (fun i : Fin l => f i.succ) ≤ (N f).comap (LinearMap.vecCons 0 .id) := span_le.2 fun x ⟨c, y, a, b⟩ =>
    subset_span ⟨Matrix.vecCons 0 c, y, by simpa [Fin.sum_univ_succ], by simpa [Fin.forall_fin_succ]⟩
  convert add_mem m (le (ih (x := fun i => x i.succ - y i.succ) (by simpa [Fin.sum_univ_succ, e, smul_sub, sub_eq_zero] using z.trans r.symm)))
  exact funext (Fin.cases (by simp [e, Matrix.vecHead]) (by simp [Matrix.vecTail]))

def Ind [IsLocalRing Λ] (F : Submodule Λ M) {ι : Type} [Fintype ι] (x : ι → M) : Prop :=
  ∀ c : ι → Λ, ∑ i, c i • x i ∈ F ⊔ maximalIdeal Λ • ⊤ → ∀ i, c i ∈ maximalIdeal Λ

section
variable [IsCNL Λ] {F : Submodule Λ M}
def Closed (F : Submodule Λ M) : Prop := ∀ x, (∀ n : ℕ, x ∈ F ⊔ maximalIdeal Λ ^ n • ⊤) → x ∈ F

theorem Closed.sup (h : Closed F) {N : Submodule Λ M} (fg : N.FG) : Closed (N ⊔ F) := by
  induction N, fg using fg_induction generalizing F with
  | sup _ _ _ _ a b => rw [sup_assoc]; exact a (b h)
  | singleton y =>
  intro x m
  let G (n : ℕ) := F ⊔ maximalIdeal Λ ^ n • ⊤
  have an : Antitone G := fun _ _ l => sup_le_sup_left (smul_mono_left (Ideal.pow_le_pow_right l)) _
  have ex (n) : ∃ r : Λ, x - r • y ∈ G n := by
    obtain ⟨_, a, z, b, rfl⟩ := mem_sup.1 ((sup_assoc _ F _).le (m n))
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 a
    exact ⟨r, by simpa⟩
  choose r hr using ex
  obtain ⟨s, -, hs⟩ := exists_mem_cosets (fun n => (G n).comap (LinearMap.toSpanSingleton Λ M y))
    (Antitone.directed_ge fun _ _ l => comap_mono (an l)) r (fun i j => (le_total i j).elim
      (fun l => mem_sup_left (by simpa [sub_smul] using sub_mem (an l (hr j)) (hr i)))
      fun l => mem_sup_right (by simpa [sub_smul] using sub_mem (hr j) (an l (hr i)))) 0 0 (by simp)
  exact mem_sup.2 ⟨s • y, mem_span_singleton.2 ⟨s, rfl⟩, x - s • y, h _ fun n => by simpa [sub_smul] using sub_mem (hr n) (mem_comap.1 (hs n)), add_sub_cancel ..⟩

theorem exists_content (h : ∀ J : Ideal Λ, Closed (F ⊔ J • ⊤)) (x : M) : ∃ J, Minimal (fun J : Ideal Λ => x ∈ F ⊔ J • ⊤) J := by
  have key (s : Set (Ideal Λ)) (m : ∀ J ∈ s, x ∈ F ⊔ J • ⊤) (c : IsChain (· ≥ ·) s) (_ : Nonempty s) : x ∈ F ⊔ sInf s • ⊤ := h _ x fun n => by
    obtain ⟨J, l⟩ := exists_least_sup_pow (Subtype.val : s → _) c.directedOn.directed_val n
    rw [sup_assoc, ← sup_smul]
    refine sup_le_sup_left (smul_mono_left fun r hr => ?_) F (m J J.2)
    obtain ⟨y, a, b⟩ := exists_mem_cosets (Subtype.val : s → _) c.directedOn.directed_val 0 (by simp) n r fun i => by simpa using l i hr
    rw [← sub_sub_cancel y r]
    exact sub_mem_sup (by simpa using b) a
  obtain ⟨J, -, m⟩ := zorn_le_nonempty₀ {J : (Ideal Λ)ᵒᵈ | x ∈ F ⊔ OrderDual.ofDual J • ⊤}
    (fun s m c J hJ => ⟨sSup s, key s m c ⟨J, hJ⟩, fun _ => le_sSup⟩) ⊥ (mem_sup_right ((top_smul _).ge trivial))
  exact ⟨J, m⟩

theorem exists_ind (h : ∀ J : Ideal Λ, Closed (F ⊔ J • ⊤)) (x : M) : ∃ (k : ℕ) (y : Fin k → M), Ind F y ∧ x ∈ F ⊔ span Λ (.range y) := by
  obtain ⟨J, m, min⟩ := exists_content h x
  obtain ⟨k, a, e⟩ := fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  induction k with
  | zero => exact ⟨0, 0, fun _ _ i => i.elim0, mem_sup_left (by simpa [← e, Set.range_eq_empty] using m)⟩
  | succ k ih =>
  have ha (i) : a i ∈ J := e.le (subset_span ⟨i, rfl⟩)
  obtain ⟨f, hf, z, hz, rfl⟩ := mem_sup.1 m
  obtain ⟨y, rfl⟩ : ∃ y : Fin (k + 1) → M, z = ∑ i, a i • y i := by
    refine smul_induction_on hz (fun r m y _ => ?_) ?_
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.ge m)
      exact ⟨fun i => c i • y, by simp only [Finset.sum_smul, smul_smul, mul_comm]⟩
    · rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', by simp [Finset.sum_add_distrib]⟩
  by_cases ind : Ind F y
  · exact ⟨_, y, ind, add_mem_sup hf ((mem_span_range_iff_exists_fun Λ).2 ⟨a, rfl⟩)⟩
  simp only [Ind, not_forall] at ind
  obtain ⟨c, r, i, u⟩ := ind
  replace u : IsUnit (c i) := not_not.1 u
  obtain ⟨t, ht⟩ := u.dvd (a := a i)
  have tJ : t ∈ J := (J.unit_mul_mem_iff_mem u).1 (ht ▸ ha i)
  have le : span Λ (.range fun j => a (i.succAbove j) - c (i.succAbove j) * t) ≤ J :=
    span_le.2 (Set.range_subset_iff.2 fun j => J.sub_mem (ha _) (J.mul_mem_left _ tJ))
  refine ih _ (le.antisymm (le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian J) (maximalIdeal_le_jacobson _) (min ?_ (sup_le le smul_le_right))))
  obtain ⟨g, hg, w, hw, q⟩ := mem_sup.1 r
  have : ∑ j, a j • y j = ∑ j, (a j - c j * t) • y j + t • (g + w) := by rw [q]; simp [sub_smul, Finset.smul_sum, smul_smul, mul_comm t]
  rw [this, smul_add]
  refine add_mem (mem_sup_left hf) (add_mem (mem_sup_right (sum_mem fun j _ => smul_mem_smul (mem_sup_left ?_) trivial))
    (add_mem (mem_sup_left (F.smul_mem t hg)) (mem_sup_right (smul_mono_left le_sup_right ?_))))
  · induction j using i.succAboveCases
    · simp [ht]
    · exact subset_span ⟨_, rfl⟩
  · rw [smul_eq_mul, mul_comm, mul_smul]; exact smul_mem_smul tJ hw

theorem exists_pair [IsNoetherianRing A] [IsLocalRing A] (ne : (maximalIdeal Λ).map (algebraMap Λ A) ≠ ⊤) (a b : A) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → A) (α β : ι → Λ), Ind (⊥ : Submodule Λ A) x ∧ ∑ i, α i • x i = a ∧ ∑ i, β i • x i = b := by
  have cl (J : Ideal Λ) : Closed (J • ⊤ : Submodule Λ A) := fun x m => by
    simp only [← sup_smul] at m
    simp only [Ideal.smul_top_eq_map, restrictScalars_mem, Ideal.map_sup, Ideal.map_pow] at m ⊢
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := A ⧸ J.map (algebraMap Λ A)) _ ne).le ((mem_iInf _).2 fun n => ?_))
    rw [Ideal.smul_top_eq_map]
    exact Ideal.mem_quotient_iff_mem_sup.2 (by rw [sup_comm]; exact m n)
  obtain ⟨k, x, hx, ma⟩ := exists_ind (fun J => (cl J).sup fg_bot) a
  obtain ⟨l, y, hy, mb⟩ := exists_ind (fun J => (cl J).sup (fg_span (Set.finite_range x))) b
  replace ma : a ∈ span Λ (.range x) ⊔ span Λ (.range y) := mem_sup_left (by simpa using ma)
  rw [← span_union, ← Set.Sum.elim_range, mem_span_range_iff_exists_fun] at ma mb
  refine ⟨_, _, _, _, _, fun c m => ?_, ma.choose_spec, mb.choose_spec⟩
  rw [bot_sup_eq, Fintype.sum_sum_type] at m
  have r := hy (c ∘ .inr) ((Submodule.add_mem_iff_right _ (mem_sup_left ((mem_span_range_iff_exists_fun Λ).2 ⟨c ∘ .inl, rfl⟩))).1 (mem_sup_right m))
  exact Sum.rec (hx (c ∘ .inl) (mem_sup_right ((Submodule.add_mem_iff_left _ (sum_mem fun i _ => smul_mem_smul (r i) (mem_top (x := y i)))).1 m))) r
end

theorem exists_generic [IsLocalRing Λ] [Module.Flat Λ A] [q : ((maximalIdeal Λ).map (algebraMap Λ A)).IsPrime] (V K : Type) [CommRing V] [IsDomain V]
    [ValuationRing V] [Algebra Λ V] [IsLocalHom (algebraMap Λ V)] (s : Surjective ((residue V).comp (algebraMap Λ V))) [Field K] [Algebra V K] [IsFractionRing V K] :
    ∃ (Ω : Type) (_ : Field Ω) (α : K →+* Ω) (φ : A →+* Ω), (∀ a, φ (algebraMap Λ A a) = α (algebraMap V K (algebraMap Λ V a))) ∧
      ∀ (ι : Type) [Fintype ι] (x : ι → A) (c : ι → K), Ind (⊥ : Submodule Λ A) x → ∑ i, α (c i) * φ (x i) = 0 → ∀ i, c i = 0 := by
  set 𝔫 := (maximalIdeal Λ).map (algebraMap Λ A) with h𝔫
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V →ₐ[Λ] A ⧸ 𝔫, ∀ v, ∃ a, ρ v = algebraMap Λ _ a := by
    let g : {g : Λ →+* A ⧸ 𝔫 // RingHom.ker ((residue V).comp (algebraMap Λ V)) ≤ RingHom.ker g} := ⟨algebraMap _ _, fun a m =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ fun u => (u.map ((residue V).comp (algebraMap Λ V))).ne_zero m)⟩
    have e := RingHom.liftOfSurjective_comp_apply _ s g
    exact ⟨⟨(RingHom.liftOfSurjective _ s g).comp (residue V), e⟩, fun v => (s (residue V v)).imp fun a h => (congrArg (RingHom.liftOfSurjective _ s g) h.symm).trans (e a)⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : V ⊗[Λ] A →ₐ[Λ] A ⧸ 𝔫, ∀ v a, θ (v ⊗ₜ a) = ρ v * Ideal.Quotient.mkₐ Λ 𝔫 a :=
    ⟨Algebra.TensorProduct.productMap ρ (Ideal.Quotient.mkₐ Λ 𝔫), fun _ _ => rfl⟩
  let S : Submonoid (V ⊗[Λ] A) := ⟨⟨{z | ∃ v : V, v ≠ 0 ∧ ∃ t, θ t ≠ 0 ∧ v • t = z}, fun ⟨v, a, t, b, e⟩ ⟨v', a', t', b', e'⟩ =>
    ⟨v * v', mul_ne_zero a a', t * t', by rw [map_mul]; exact mul_ne_zero b b', by rw [← e, ← e', smul_mul_smul_comm]⟩⟩, 1, one_ne_zero, 1, by simp, one_smul ..⟩
  obtain ⟨Ω, _, ψ, hψ⟩ : ∃ (Ω : Type) (_ : Field Ω) (ψ : V ⊗[Λ] A →+* Ω), ∀ z ∈ S, ψ z ≠ 0 := by
    obtain ⟨P, _, -, d⟩ := Ideal.exists_le_prime_disjoint ⊥ S (Set.disjoint_singleton_left.2 fun ⟨v, a, t, b, e⟩ => b (by
      rw [(smul_eq_zero.1 e).resolve_left a, map_zero]))
    exact ⟨P.ResidueField, inferInstance, algebraMap _ _, fun z m e => Set.disjoint_left.1 d (Ideal.algebraMap_residueField_eq_zero.1 e) m⟩
  have inj : Injective (ψ.comp (algebraMap V _)) := (injective_iff_map_eq_zero _).2 fun v e => by_contra fun a =>
    hψ _ ⟨v, a, 1, by simp, (Algebra.algebraMap_eq_smul_one v).symm⟩ e
  refine ⟨Ω, ‹_›, IsFractionRing.lift inj, ψ.comp Algebra.TensorProduct.includeRight.toRingHom, fun a => by simp, fun ι _ x c ind z i => ?_⟩
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, max⟩ := Finite.exists_max fun i => ValuationRing.valuation V K (c i)
  choose v hv using fun i => (max i : ∃ v : V, v • c j = c i)
  suffices c j = 0 by rw [← hv i, this, smul_zero]
  by_contra ne
  have one : v j = 1 := smul_left_injective V ne ((hv j).trans (one_smul ..).symm)
  choose a ha using fun i => hρ (v i)
  refine hψ (∑ i, v i ⊗ₜ x i) ⟨1, one_ne_zero, _, fun e => ?_, one_smul ..⟩ (mul_right_cancel₀ ((map_ne_zero (IsFractionRing.lift inj)).2 ne) ?_)
  · have := ind a (mem_sup_right (by
      rw [Ideal.smul_top_eq_map, restrictScalars_mem, ← h𝔫, ← Ideal.Quotient.eq_zero_iff_mem, ← e]; simp [hθ, ha, Algebra.smul_def])) j
    simpa [one] using (ha j).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ this))
  · rw [zero_mul, ← z, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hv i, Algebra.smul_def, map_mul, mul_right_comm]
    simp [← map_mul]

end ArtinAllFields.EF.VerticalConstants
