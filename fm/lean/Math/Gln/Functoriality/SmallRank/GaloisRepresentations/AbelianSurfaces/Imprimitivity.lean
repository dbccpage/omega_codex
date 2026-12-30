import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.NormalisedTrace
open Module Matrix
open scoped Classical
noncomputable section
namespace AbelianSurfaceModularity.CliffordImprimitivity
variable {K Γ : Type} [Field K] [Group Γ] {n n' d : ℕ} (ρ : Γ →* Matrix (Fin n) (Fin n) K)
def IsStableSubmodule₉ (S : Subgroup Γ) (U : Submodule K (Fin n → K)) : Prop := ∀ s ∈ S, ∀ v ∈ U, ρ s *ᵥ v ∈ U
def IsCommonEigenvector₂ (H : Subgroup Γ) (v : Fin n → K) : Prop := ∀ h ∈ H, ∃ a : K, ρ h *ᵥ v = a • v
def IsIrreducibleMatrixRep : Prop := ∀ U, IsStableSubmodule₉ ρ ⊤ U → U = ⊥ ∨ U = ⊤
lemma mv (g h : Γ) (v) : ρ g *ᵥ ρ h *ᵥ v = ρ (g * h) *ᵥ v := by rw [mulVec_mulVec, map_mul]
lemma mv_conj (g s : Γ) (v) : ρ g *ᵥ ρ s *ᵥ v = ρ s *ᵥ ρ (s⁻¹ * g * s) *ᵥ v := by simp only [mv]; congr 2; group
lemma mv_inj (g : Γ) {v} (h : ρ g *ᵥ v = 0) : v = 0 := by
  have := mv ρ g⁻¹ g v
  rw [h] at this; simpa using this.symm

lemma eig [IsAlgClosed K] [CharZero K] (hn : 0 < n) (H : Subgroup Γ) (χ : Fin d → H →* K)
    (ht : ∀ h : H, (ρ h).trace = ∑ i, χ i h) : ∃ v ≠ 0, IsCommonEigenvector₂ ρ H v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨W, ⟨W0, hW⟩, mn⟩ := wellFounded_lt.has_min {U | U ≠ ⊥ ∧ IsStableSubmodule₉ ρ H U} ⟨⊤, top_ne_bot, fun _ _ _ _ => trivial⟩
  have mn' : ∀ U ≤ W, U ≠ ⊥ → IsStableSubmodule₉ ρ H U → U = W := fun U a b c => a.eq_of_not_lt (mn U ⟨b, c⟩)
  let φ := MonoidAlgebra.lift K _ H (ρ.comp H.subtype)
  let ψ := fun i => MonoidAlgebra.lift K _ H (χ i)
  have key : ∀ a, (φ a).trace = ∑ i, ψ i a ∧ ∀ v ∈ W, φ a *ᵥ v ∈ W := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of h => exact ⟨by simp [φ, ψ, ht], fun v hv => by simpa [φ] using hW h h.2 v hv⟩
    | add a b ha hb => exact ⟨by simp [ha.1, hb.1, Finset.sum_add_distrib], fun v hv => by
        rw [map_add, add_mulVec]; exact W.add_mem (ha.2 v hv) (hb.2 v hv)⟩
    | smul c a ha => exact ⟨by simp [ha.1, Finset.mul_sum], fun v hv => by
        rw [map_smul, smul_mulVec]; exact W.smul_mem c (ha.2 v hv)⟩
  have z : ∀ x, (∀ i, ψ i x = 0) → ∀ w ∈ W, φ x *ᵥ w = 0 := fun x hx w hw => by_contra fun h0 => by
    let L := ((mulVecBilin K K).flip (φ x *ᵥ w)) ∘ₗ φ.toLinearMap
    have eL : ∀ a, L a = φ a *ᵥ φ x *ᵥ w := fun a => rfl
    have e := mn' (LinearMap.range L) (by rintro _ ⟨a, rfl⟩; exact (key a).2 _ ((key x).2 w hw))
      (fun e => h0 (by simpa [eL] using e.le ⟨1, rfl⟩)) (by
        rintro s hs _ ⟨a, rfl⟩
        exact ⟨MonoidAlgebra.of K H ⟨s, hs⟩ * a, by simp [eL, φ, Matrix.mul_assoc]⟩)
    obtain ⟨a, ha⟩ := e.ge hw
    rw [eL, mulVec_mulVec, ← map_mul] at ha
    obtain ⟨k, hk⟩ : IsNilpotent (φ (a * x)) := HilbertGaloisRepresentation.isNilpotent_of_trace_pow_eq_zero₃ fun j => by
      rw [← map_pow, ← map_mul, (key _).1]; simp [hx]
    have : ∀ j, φ (a * x) ^ j *ᵥ w = w := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mulVec_mulVec, ha, ih]
    exact h0 (by rw [← this k, hk]; simp)
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot W0
  refine ⟨v, v0, fun h hh => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 W0
  obtain ⟨a, ha⟩ := End.exists_eigenvalue ((toLin' (ρ h)).restrict (p := W) (q := W) (hW h hh))
  obtain ⟨u, hu⟩ := ha.exists_hasEigenvector
  have e := mn' (W ⊓ End.eigenspace (toLin' (ρ h)) a) inf_le_left ((Submodule.ne_bot_iff _).2
    ⟨u, ⟨u.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val hu.apply_eq_smul)⟩, by simpa using hu.2⟩) (by
      rintro s hs w ⟨hw, h2⟩
      refine ⟨hW s hs w hw, End.mem_eigenspace_iff.2 ?_⟩
      have h3 := z (MonoidAlgebra.of K H (⟨h, hh⟩ * ⟨s, hs⟩) - MonoidAlgebra.of K H (⟨s, hs⟩ * ⟨h, hh⟩))
        (fun i => by simp only [ψ, map_sub, MonoidAlgebra.lift_of, map_mul, mul_comm, sub_self]) w hw
      have h4 : ρ h *ᵥ w = a • w := End.mem_eigenspace_iff.1 h2
      simp only [map_sub, φ, MonoidAlgebra.lift_of, sub_mulVec, sub_eq_zero] at h3
      rw [toLin'_apply, ← mulVec_smul, ← h4, mv, mv]; exact h3)
  exact ⟨a, End.mem_eigenspace_iff.1 (e.ge hv).2⟩

lemma comm (hi : IsIrreducibleMatrixRep ρ) {H : Subgroup Γ} (N : H.Normal) {v} (v0 : v ≠ 0) (hv : IsCommonEigenvector₂ ρ H v) {g h} (hg : g ∈ H) (hh : h ∈ H) :
    Commute (toLin' (ρ g)) (toLin' (ρ h)) := by
  let U := ⨅ p : H × H, LinearMap.eqLocus (toLin' (ρ (p.1 * p.2))) (toLin' (ρ (p.2 * p.1)))
  have m : ∀ w, w ∈ U ↔ ∀ g ∈ H, ∀ h ∈ H, ρ g *ᵥ ρ h *ᵥ w = ρ h *ᵥ ρ g *ᵥ w := fun w => by simp [U]
  rcases hi U (fun s _ w hw => (m _).2 fun g hg h hh => by
    rw [mv_conj ρ h s, mv_conj ρ g s, mv_conj ρ g s, mv_conj ρ h s,
      (m w).1 hw _ (N.conj_mem' g hg s) _ (N.conj_mem' h hh s)]) with e | e
  · refine (v0 (e.le ((m v).2 fun g hg h hh => ?_))).elim
    obtain ⟨a, ha⟩ := hv g hg
    obtain ⟨b, hb⟩ := hv h hh
    rw [ha, hb, mulVec_smul, mulVec_smul, ha, hb, smul_comm]
  · exact LinearMap.ext fun w => (m w).1 (e.ge trivial) g hg h hh

lemma ev_conj {H : Subgroup Γ} (N : H.Normal) {v} (hv : IsCommonEigenvector₂ ρ H v) (s) : IsCommonEigenvector₂ ρ H (ρ s *ᵥ v) := fun h hh => by
  obtain ⟨a, ha⟩ := hv _ (N.conj_mem' h hh s)
  exact ⟨a, by rw [mv_conj, ha, mulVec_smul]⟩

lemma ind (hi : IsIrreducibleMatrixRep ρ) (S : Subgroup Γ) (σ : Fin d → Γ) (hσ : ∀ g, ∃! i, (σ i)⁻¹ * g ∈ S) (B : Matrix (Fin n) (Fin n') K)
    (r : Γ → Matrix (Fin n') (Fin n') K) (hr : ∀ s ∈ S, ρ s * B = B * r s) (hB : Function.Injective B.mulVec)
    (hn : 0 < n') (W : Fin d → Submodule K (Fin n → K)) (hW : iSupIndep W) (hm : ∀ i x, ρ (σ i) *ᵥ B *ᵥ x ∈ W i) :
    n = d * n' ∧ (∀ g, (ρ g).trace = ∑ i, if (σ i)⁻¹ * g * σ i ∈ S then (r ((σ i)⁻¹ * g * σ i)).trace else 0) ∧
    ∀ U : Submodule K (Fin n' → K), (∀ h ∈ S, ∀ v ∈ U, r h *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  have : Nonempty (Fin n') := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -⟩ := hσ 1
  let E : Matrix (Fin n) (Fin d × Fin n') K := of fun a p => (ρ (σ p.1) * B) a p.2
  let Mb := fun g i j => if (σ i)⁻¹ * g * σ j ∈ S then r ((σ i)⁻¹ * g * σ j) else 0
  let M : Γ → Matrix (Fin d × Fin n') (Fin d × Fin n') K := fun g => of fun p q => Mb g p.1 q.1 p.2 q.2
  have EM : ∀ g, ρ g * E = E * M g := fun g => by
    ext a ⟨i, j⟩
    obtain ⟨k, hk, u⟩ := hσ (g * σ i)
    have : (E * M g) a (i, j) = ∑ k, (ρ (σ k) * B * Mb g k i) a j := by
      rw [mul_apply, Fintype.sum_prod_type]; rfl
    rw [this, Finset.sum_eq_single k (fun b _ hb => by
      simp only [Mb]; rw [if_neg fun c => hb (u b (by rwa [mul_assoc] at c))]; simp) (by simp)]
    simp only [Mb]
    rw [mul_assoc _ g, if_pos hk, Matrix.mul_assoc, ← hr _ hk, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel_left,
      map_mul, Matrix.mul_assoc]; rfl
  have inj : Function.Injective (toLin' E) := (injective_iff_map_eq_zero _).2 fun x hx => by
    have : E *ᵥ x = ∑ i, ρ (σ i) *ᵥ B *ᵥ fun j => x (i, j) := by
      ext a; simp only [mulVec_mulVec, Finset.sum_apply]
      rw [mulVec, dotProduct, Fintype.sum_prod_type]; rfl
    have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).1 hW Finset.univ _ (fun i _ => hm i _) (this.symm.trans hx)
    ext ⟨i, j⟩
    exact congrFun (hB ((mv_inj ρ _ (h i (Finset.mem_univ _))).trans (mulVec_zero B).symm)) j
  have top : ∀ U : Submodule K (Fin n' → K), (∀ h ∈ S, ∀ v ∈ U, r h *ᵥ v ∈ U) → U ≠ ⊥ →
      ∀ y, ∃ x, (∀ i, (fun j => x (i, j)) ∈ U) ∧ toLin' E x = y := fun U hU U0 y => by
    let P := ⨅ i, U.comap (LinearMap.funLeft K K (Prod.mk (β := Fin n') (i : Fin d)))
    have m : ∀ x, x ∈ P ↔ ∀ i, (fun j => x (i, j)) ∈ U := fun x => by simp only [P, Submodule.mem_iInf]; rfl
    rcases hi (P.map (toLin' E)) (by
      rintro g - _ ⟨x, hx, rfl⟩
      refine ⟨M g *ᵥ x, (m _).2 fun i => ?_, by simp [EM]⟩
      have : (fun j => (M g *ᵥ x) (i, j)) = ∑ k, Mb g i k *ᵥ fun j => x (k, j) := by
        ext a; simp only [Finset.sum_apply]
        rw [mulVec, dotProduct, Fintype.sum_prod_type]; rfl
      rw [this]
      refine U.sum_mem fun k _ => ?_
      simp only [Mb]; split_ifs with c
      exacts [hU _ c _ ((m x).1 hx k), by simp]) with e | e
    · obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot U0
      have := (injective_iff_map_eq_zero _).1 inj (fun p => u p.2) (e.le ⟨_, (m _).2 fun _ => hu, rfl⟩)
      exact (u0 (funext fun j => congrFun this (i₀, j))).elim
    · obtain ⟨x, hx, h⟩ := e.ge (Submodule.mem_top (x := y))
      exact ⟨x, (m x).1 hx, h⟩
  let e := LinearEquiv.ofBijective _ ⟨inj, fun y => (top ⊤ (fun _ _ _ _ => trivial) top_ne_bot y).imp fun _ h => h.2⟩
  refine ⟨by simpa using e.finrank_eq.symm, fun g => ?_, fun U hU => or_iff_not_imp_left.2 fun U0 => ?_⟩
  · have a : E * LinearMap.toMatrix' e.symm.toLinearMap = 1 := toLin'.injective (by
      rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact LinearMap.ext e.apply_symm_apply)
    have b : LinearMap.toMatrix' e.symm.toLinearMap * E = 1 := toLin'.injective (by
      rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact LinearMap.ext e.symm_apply_apply)
    rw [← Matrix.mul_one (ρ g), ← a, ← Matrix.mul_assoc, EM, trace_mul_comm, ← Matrix.mul_assoc, b, Matrix.one_mul,
      trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (Mb g i i).trace = _
    simp only [Mb]; split_ifs <;> simp
  · refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨x, hx, h⟩ := top U hU U0 (toLin' E fun p => u p.2)
    simpa [inj h] using hx i₀

lemma sub (S : Subgroup Γ) (B : Matrix (Fin n) (Fin n') K) (hB : Function.Injective B.mulVec)
    (st : IsStableSubmodule₉ ρ S (LinearMap.range B.mulVecLin)) : ∃ (L : Matrix (Fin n') (Fin n) K) (r : Γ → GL (Fin n') K), L * B = 1 ∧
      (∀ s ∈ S, (r s).val = L * ρ s * B ∧ ρ s * B = B * (r s).val) ∧ ∀ a ∈ S, ∀ b ∈ S, r (a * b) = r a * r b := by
  obtain ⟨f, hf⟩ := (toLin' B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hB)
  obtain ⟨L, rfl⟩ := toLin'.surjective f
  have e : L * B = 1 := toLin'.injective (by rw [toLin'_mul, hf, toLin'_one])
  have h : ∀ s ∈ S, ρ s * B = B * (L * ρ s * B) := fun s hs => toLin'.injective (LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := st s hs _ ⟨x, rfl⟩
    simp only [toLin'_apply, ← mulVec_mulVec, mulVecLin_apply] at hy ⊢
    rw [← hy, mulVec_mulVec y L B, e, one_mulVec])
  have m : ∀ a, ∀ b ∈ S, L * ρ a * B * (L * ρ b * B) = L * ρ (a * b) * B := fun a b hb => by
    rw [Matrix.mul_assoc _ B, ← h b hb, map_mul]; simp only [Matrix.mul_assoc]
  let r : Γ → GL (Fin n') K := fun s => if hs : s ∈ S then
    ⟨L * ρ s * B, L * ρ s⁻¹ * B, by simp [m _ _ (inv_mem hs), e], by simp [m _ _ hs, e]⟩ else 1
  have v : ∀ s ∈ S, (r s).val = L * ρ s * B := fun s hs => by simp only [r, dif_pos hs]
  exact ⟨L, r, e, fun s hs => ⟨v s hs, v s hs ▸ h s hs⟩, fun a ha b hb => Units.ext (by
    rw [Units.val_mul, v _ ha, v _ hb, v _ (mul_mem ha hb), m a b hb])⟩
end AbelianSurfaceModularity.CliffordImprimitivity
