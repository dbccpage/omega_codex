import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
open scoped Matrix
open Module WeilDeligneTheory
namespace BaseChangeAndInduction.T

theorem common_eig {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (f : ι → End ℂ V) (hc : ∀ a b, Commute (f a) (f b)) :
    ∃ (v : V) (Θ : ι → ℂ), v ≠ 0 ∧ ∀ a, f a v = Θ a • v := by
  classical
  have hex : ∃ n, ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ (∀ a, ∀ v ∈ W, f a v ∈ W) ∧ finrank ℂ W = n :=
    ⟨_, ⊤, top_ne_bot, fun _ _ _ => trivial, rfl⟩
  obtain ⟨W, h0, hW, hn⟩ := Nat.find_spec hex
  have key : ∀ a, ∃ c : ℂ, ∀ v ∈ W, f a v = c • v := fun a => by
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 h0
    obtain ⟨c, hc'⟩ := End.exists_eigenvalue ((f a).restrict (hW a))
    obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
    have h1 : f a v = c • (v : V) := congrArg Subtype.val hv.apply_eq_smul
    have h2 := Nat.find_min' hex ⟨W ⊓ (f a).eigenspace c, fun h => hv.2 (Subtype.ext
      ((Submodule.eq_bot_iff _).1 h _ ⟨v.2, End.mem_eigenspace_iff.2 h1⟩)), fun b u hu =>
      ⟨hW b u hu.1, End.mem_eigenspace_iff.2 (by
        rw [← End.mul_apply, (hc a b).eq, End.mul_apply, End.mem_eigenspace_iff.1 hu.2, map_smul])⟩, rfl⟩
    have h3 := Submodule.eq_of_le_of_finrank_le (inf_le_left : W ⊓ (f a).eigenspace c ≤ W) (hn ▸ h2)
    exact ⟨c, fun u hu => End.mem_eigenspace_iff.1 (h3.ge hu).2⟩
  choose Θ hΘ using key
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
  exact ⟨v, Θ, hv0, fun a => hΘ a v hv⟩

theorem tz {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (N : ι → Submodule ℂ V)
    (h1 : iSupIndep N) (h2 : iSup N = ⊤) (σ : ι → ι) (hσ : ∀ i, σ i ≠ i) (f : End ℂ V)
    (hf : ∀ i, ∀ u ∈ N i, f u ∈ N (σ i)) : LinearMap.trace ℂ V f = 0 := by
  classical
  exact LinearMap.trace_eq_zero_of_mapsTo_ne
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h1 h2) σ hσ hf

theorem ind {V α ι : Type} [AddCommGroup V] [Module ℂ V] (f : α → End ℂ V) (hc : ∀ a b, Commute (f a) (f b))
    (s : ι → α → ℂ) (hs : Function.Injective s) : iSupIndep fun χ : ι => ⨅ a, (f a).eigenspace (s χ a) := by
  have h1 := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j φ =>
      End.mapsTo_maxGenEigenspace_of_comm (hc j i) φ
  refine (h1.comp hs).mono fun χ => ?_
  refine iInf_mono fun a => ?_
  exact ((f a).genEigenspace (s χ a)).monotone (le_top : (1 : ℕ∞) ≤ ⊤)

variable {G : Type} [Group G] {d : ℕ} (ρ : G →* Mat d ℂ) (hi : Irred ρ)

theorem exists_eig (hd : 0 < d) (A : Subgroup G) (hc : ∀ a ∈ A, ∀ b ∈ A, Commute (ρ a) (ρ b)) :
    ∃ (v : Fin d → ℂ) (Θ : G → ℂ), v ≠ 0 ∧ ∀ a ∈ A, ρ a *ᵥ v = Θ a • v := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨v, Θ, h0, h⟩ := common_eig (fun a : A => Matrix.toLinAlgEquiv' (ρ a))
    fun a b => (hc a a.2 b b.2).map _
  refine ⟨v, fun g => if hg : g ∈ A then Θ ⟨g, hg⟩ else 0, h0, fun a ha => ?_⟩
  simp only [dif_pos ha]; exact h ⟨a, ha⟩

include hi in
theorem not_comm (hd : 1 < d) : ¬ ∀ a b, Commute (ρ a) (ρ b) := fun hc => by
  obtain ⟨v, Θ, h0, h⟩ := exists_eig ρ hi.1 ⊤ fun a _ b _ => hc a b
  rcases hi.2 (ℂ ∙ v) (fun g u hu => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [Matrix.mulVec_smul, h g trivial]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))) with e | e
  · exact h0 (Submodule.span_singleton_eq_bot.1 e)
  · have := finrank_span_singleton (K := ℂ) h0
    rw [e] at this
    simp at this; omega

variable {A : Subgroup G} [hA : A.Normal] {v : Fin d → ℂ} {Θ : G → ℂ} (h0 : v ≠ 0)
  (h : ∀ a ∈ A, ρ a *ᵥ v = Θ a • v)
include h

theorem eig_tr (x : G) (a : G) (ha : a ∈ A) :
    ρ a *ᵥ (ρ x⁻¹ *ᵥ v) = Θ (x * a * x⁻¹) • (ρ x⁻¹ *ᵥ v) := by
  rw [← Matrix.mulVec_smul, ← h _ (hA.conj_mem a ha x), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← map_mul, ← map_mul]
  congr 2; group

omit h in
include hi h0 in
theorem span_top (W : Submodule ℂ (Fin d → ℂ)) (hW : ∀ x, ρ x *ᵥ v ∈ W) : W = ⊤ := by
  rcases hi.2 (Submodule.span ℂ (Set.range fun x => ρ x *ᵥ v)) (fun g u hu => by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := hu
      exact Submodule.subset_span ⟨g * x, by simp [Matrix.mulVec_mulVec]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ ha) with e | e
  · exact absurd ((Submodule.eq_bot_iff _).1 e v (Submodule.subset_span ⟨1, by simp⟩)) h0
  · exact top_le_iff.1 (e ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hW))

include hi h0 in
theorem scalar_of (a : G) (ha : a ∈ A) (c : ℂ) (hc : ∀ x, Θ (x * a * x⁻¹) = c) : ρ a = c • 1 := by
  have := span_top ρ hi h0 (End.eigenspace (Matrix.toLin' (ρ a)) c) fun x => by
    rw [End.mem_eigenspace_iff, Matrix.toLin'_apply, ← inv_inv x, eig_tr ρ h _ a ha, hc]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun u => ?_
  have hu : u ∈ End.eigenspace (Matrix.toLin' (ρ a)) c := this ▸ trivial
  rw [End.mem_eigenspace_iff.1 hu]; simp

include hi h0 in
theorem trace_zero (hc : ∀ a ∈ A, ∀ b ∈ A, Commute (ρ a) (ρ b)) (g : G)
    (hg : ∀ x, ¬ ∀ a ∈ A, Θ ((x * g * x⁻¹) * a * (x * g * x⁻¹)⁻¹) = Θ a) : (ρ g).trace = 0 := by
  classical
  let f : A → End ℂ (Fin d → ℂ) := fun a => Matrix.toLinAlgEquiv' (ρ a)
  let ι := {χ : A → ℂ // ∃ x : G, ∀ a : A, χ a = Θ (x * a * x⁻¹)}
  let N : ι → Submodule ℂ (Fin d → ℂ) := fun χ => ⨅ a, (f a).eigenspace (χ.1 a)
  have hN : ∀ χ u, u ∈ N χ ↔ ∀ a : A, ρ a *ᵥ u = χ.1 a • u := fun χ u => by
    simp only [N, Submodule.mem_iInf, End.mem_eigenspace_iff]; rfl
  have h1 : iSupIndep N := ind f (fun i j => (hc i i.2 j j.2).map _) _ Subtype.val_injective
  clear_value N
  have h2 : iSup N = ⊤ := span_top ρ hi h0 _ fun x => by
    refine Submodule.mem_iSup_of_mem ⟨fun a => Θ (x⁻¹ * a * x⁻¹⁻¹), x⁻¹, fun _ => rfl⟩ ?_
    refine (hN _ _).2 fun a => ?_
    have := eig_tr ρ h x⁻¹ a a.2
    rwa [show ρ x⁻¹⁻¹ = ρ x by simp] at this
  let σ : ι → ι := fun χ => ⟨fun a => χ.1 ⟨g⁻¹ * a * g⁻¹⁻¹, hA.conj_mem _ a.2 _⟩, by
    obtain ⟨x, hx⟩ := χ.2
    exact ⟨x * g⁻¹, fun a => by simp only [hx]; congr 1; group⟩⟩
  rw [← Matrix.trace_toLin'_eq]
  refine tz N h1 h2 σ (fun χ e => ?_) _ (fun χ u hu => ?_)
  · obtain ⟨x, hx⟩ := χ.2
    refine hg x fun a ha => ?_
    have ha' : g * (x⁻¹ * a * x⁻¹⁻¹) * g⁻¹ ∈ A := hA.conj_mem _ (hA.conj_mem a ha _) _
    have := congrFun (congrArg Subtype.val e) ⟨_, ha'⟩
    simp only [σ, hx] at this
    convert this.symm using 2 <;> group
  · refine (hN _ _).2 fun a => ?_
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_smul, ← (hN _ _).1 hu, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    congr 2; group

omit hA in
include h0 in
theorem th_mul {a b : G} (ha : a ∈ A) (hb : b ∈ A) : Θ (a * b) = Θ a * Θ b := by
  have := h _ (A.mul_mem ha hb)
  rw [map_mul, ← Matrix.mulVec_mulVec, h b hb, Matrix.mulVec_smul, h a ha, smul_smul, mul_comm] at this
  exact (smul_left_injective ℂ h0 this).symm

omit hA in
include h0 in
theorem th_congr {a b : G} (ha : a ∈ A) (hb : b ∈ A) (e : ρ a = ρ b) : Θ a = Θ b :=
  smul_left_injective ℂ h0 (by simp only [← h a ha, ← h b hb, e])

omit hA in
include h0 in
theorem th_one : Θ 1 = 1 :=
  smul_left_injective ℂ h0 (by simp only [← h 1 A.one_mem]; simp)

end BaseChangeAndInduction.T
