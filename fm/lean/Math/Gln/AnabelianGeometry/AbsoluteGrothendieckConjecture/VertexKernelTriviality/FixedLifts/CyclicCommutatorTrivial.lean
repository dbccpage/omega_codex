import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.CoprimeAction02

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)

theorem exists_zpow_of_mem_zpowers_sup {F : Type} [Group F] {K : Subgroup F} {z s : F} (hz : z ∈ Subgroup.normalizer (K : Set F))
    (hs : s ∈ Subgroup.zpowers z ⊔ K) : ∃ i : ℤ, s * (z ^ i)⁻¹ ∈ K := by
  let D : Subgroup F :=
    { carrier := {s : F | ∃ i : ℤ, s * (z ^ i)⁻¹ ∈ K}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro s t ⟨i, hi⟩ ⟨k, hk⟩
        refine ⟨i + k, ?_⟩
        have := K.mul_mem hi ((Subgroup.mem_normalizer_iff.1 (Subgroup.zpow_mem _ hz i) _).1 hk)
        convert this using 1
        rw [zpow_add]
        group
      inv_mem' := by
        rintro s ⟨i, hi⟩
        refine ⟨-i, ?_⟩
        have := (Subgroup.mem_normalizer_iff.1 (Subgroup.zpow_mem _ hz (-i)) _).1 (K.inv_mem hi)
        convert this using 1
        group }
  have : Subgroup.zpowers z ⊔ K ≤ D := sup_le (Subgroup.zpowers_le_of_mem ⟨1, by simp⟩)
    fun u hu => ⟨0, by simpa using hu⟩
  exact this hs

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S : Sys F 0} {a : Act S}
  {γ : a.E} {M M' N A : OpenSubgroup F} {p l g j e : ℕ} [Fact p.Prime] [Fact l.Prime]

theorem vertexKernel_fixed_mod_of_commutator_cyclic (hl : l ≠ p) (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (hA : Nle M A)
    (hp : HasPrimePowerIndex l M A) (kA : PreservesSubgroup (a.κ γ) A) (kM : PreservesSubgroup (a.κ γ) M) (hT : a.Tr A M (γ ^ p ^ j))
    (he : ¬ p ^ (e + 1) ∣ l - 1) {v : (S.X M).V} (hv : a.ev M γ v = v) {z : F} (hz : z ∈ A)
    (hc : Cv a A M (γ ^ p ^ e) v ≤ Subgroup.zpowers z ⊔ (M : Subgroup F)) :
    ∀ k ∈ (S.X M).K v ⊓ (A : Subgroup F), k * (a.κ (γ ^ p ^ e) k)⁻¹ ∈ M := by
  have hK := hX.2.2.2.2.2.1 v
  have hC := kernelCommutator_le_vertexKernel_inf hX ok hA.1 (operator_pow_preserves kM (p ^ e)) (operator_pow_preserves kA _) (vertexOperator_pow_fixed ok kM hv _)
  have hT' : a.Tr A M ((γ ^ p ^ e) ^ p ^ j) := by
    rw [← pow_mul, mul_comm, pow_mul]; exact trivialOperator_pow ok hT _
  have hk : Cv a A M (γ ^ p ^ e) v ≤ (Cv a A M (γ ^ p ^ e) v).comap (a.κ γ).toMonoidHom := by
    refine sup_le (autCommutator_le_of_forall_mem fun k hk => ?_) fun u hu => Subgroup.mem_sup_right ((kM u).2 hu)
    have h1 : a.κ γ k * (a.κ (γ ^ p ^ e) (a.κ γ k))⁻¹ ∈ Cv a A M (γ ^ p ^ e) v :=
      Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator ((preserves_vertexKernel_inf_of_fixed ok kM kA hv k).2 hk))
    rw [← MulAut.mul_apply, ← map_mul, ← pow_succ, pow_succ', map_mul, MulAut.mul_apply, ← map_inv, ← map_mul] at h1
    exact h1
  obtain ⟨r, hr⟩ := hp
  have key := pow_apply_mul_inv_mem_of_cyclic_mod (r := r) (j := j) Fact.out Fact.out hl he (a.κ γ) A M (Cv a A M (γ ^ p ^ e) v) z hA.2
    (fun s hs => (kA s).2 hs) (fun s hs _ => (kM s).2 hs) (fun s hs => hk hs) (hC.trans inf_le_right) hz
    (fun s hs => exists_zpow_of_mem_zpowers_sup (hA.2 hz) (hc hs)) (by rw [← hr]; exact pow_relIndex_mem_of_le_normaliser hA.2 hz)
    (fun s hs => by rw [← map_pow]; exact hT.2.2.2 s (hC hs).2)
  have h2 := autCommutator_sup_le_of_coprime_relIndex (p := p) (M : Subgroup F) ((S.X M).K v ⊓ A) (Cv a A M (γ ^ p ^ e) v) (a.κ (γ ^ p ^ e)) j
    (fun k hk => by rw [← map_pow]; exact hT'.2.2.2 k hk.2)
    (fun u hu => (operator_pow_preserves kM _ u).2 hu) (le_inf hK.1 hA.1) le_sup_right (inf_le_right.trans hA.2)
    (fun k hk => ⟨hC (Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator hk)), Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator hk)⟩)
    (coprime_relIndex_of_le _ _ _ (le_inf hK.1 hA.1) inf_le_left hK.2.2.1)
  have h3 : CmA (Cv a A M (γ ^ p ^ e) v) (a.κ (γ ^ p ^ e)) ⊔ (M : Subgroup F) ≤ M := by
    refine sup_le (autCommutator_le_of_forall_mem fun s hs => ?_) le_rfl
    have := Subgroup.inv_mem _ (key s hs)
    rwa [mul_inv_rev, inv_inv, ← map_pow] at this
  exact fun k hk => h3 (h2 (Subgroup.mem_sup_left (mul_apply_inv_mem_autCommutator hk)))

omit [Fact p.Prime] in
theorem centralises_descends_level (hS : S.Cmp p (nil F) g) (h0 : Nle M M') (h1 : Nle M N) (h2 : Nle M' N) {v : (S.X M).V}
    {v' : (S.X M').V} (ho : S.ov M M' v v') {y : F} (hy : y ∈ N) (h : Cen S N M v y) : Cen S N M' v' y := by
  have hP := hS.2.1 M M' h0
  refine ⟨?_, fun k hk hkN => ?_⟩
  · have := hP.2.2.1 y ⟨h1.2 hy, h2.2 hy⟩ v v' ho
    rw [h.1] at this
    exact hP.1 v _ _ this ho
  · obtain ⟨u, hu, h3⟩ := (hP.2.2.2.2.1 v v' ho k ⟨h1.2 hkN, h2.2 hkN⟩).1 hk
    have h4 := h0.1 (h.2 _ h3 (N.mul_mem (h2.1 hu) hkN))
    have h5 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) h4) (conj_mem_of_mem_normaliser₃ (h2.2 hy) hu)
    have e : k * y * k⁻¹ * y⁻¹ = u⁻¹ * (u * k * y * (u * k)⁻¹ * y⁻¹) * (y * u * y⁻¹) := by group
    rw [e]
    exact h5

omit [Fact p.Prime] in
theorem mul_operator_inv_centralises (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (hM : Nle M N) (hA : Nle A N) (kM : PreservesSubgroup (a.κ γ) M)
    (kN : PreservesSubgroup (a.κ γ) N) {v : (S.X M).V} (hv : a.ev M γ v = v) (hKA : ∀ k ∈ (S.X M).K v, k ∈ N → k ∈ A)
    (hc : ∀ k ∈ (S.X M).K v ⊓ (A : Subgroup F), k * (a.κ γ k)⁻¹ ∈ M) {d : F} (hd : d ∈ N)
    (hdv : (S.X M).av d v = v) : Cen S N M v (d * (a.κ γ d)⁻¹) := by
  have hD : a.κ γ d ∈ (N : Subgroup F) := (kN d).2 hd
  have s1 : d ∈ (S.X M).VertexStabiliser v := ⟨hM.2 hd, hdv⟩
  have s2 : a.κ γ d ∈ (S.X M).VertexStabiliser v := ⟨hM.2 hD, by
    have := vertexOperator_vertexAction ok kM (hM.2 hd) v
    rw [hdv, hv] at this
    exact this.symm⟩
  refine ⟨(Subgroup.mul_mem _ s1 (Subgroup.inv_mem _ s2)).2, fun k hk hkN => ?_⟩
  have h1 := hc k ⟨hk, hKA k hk hkN⟩
  have h2 := (hX.2.2.2.2.2.1 v).2.2.2 d⁻¹ (hM.2 (N.inv_mem hd)) k hk
  rw [(Subgroup.inv_mem _ s1).2] at h2
  have h3 := hc _ ⟨h2, conj_mem_of_mem_normaliser₃ (hA.2 (N.inv_mem hd)) (hKA k hk hkN)⟩
  have h4 := Subgroup.mul_mem _ (conj_mem_of_mem_normaliser₃ (hM.2 hd) h3)
    (conj_mem_of_mem_normaliser₃ (hM.2 (Subgroup.mul_mem _ hd (Subgroup.inv_mem _ hD))) (Subgroup.inv_mem _ h1))
  have e : k * (d * (a.κ γ d)⁻¹) * k⁻¹ * (d * (a.κ γ d)⁻¹)⁻¹ =
      d * (d⁻¹ * k * d⁻¹⁻¹ * (a.κ γ (d⁻¹ * k * d⁻¹⁻¹))⁻¹) * d⁻¹ *
        (d * (a.κ γ d)⁻¹ * (k * (a.κ γ k)⁻¹)⁻¹ * (d * (a.κ γ d)⁻¹)⁻¹) := by
    simp only [map_mul, map_inv]
    group
  rw [e]
  exact h4

theorem apply_mul_inv_mem_of_coprime_pow {F : Type} [Group F] {A : Subgroup F} {ψ : MulAut F} {s : F} {i k : ℕ} (h : Nat.Coprime i k)
    (kA : PreservesSubgroup ψ A) (hi : (ψ ^ i) s * s⁻¹ ∈ A) (hk : (ψ ^ k) s * s⁻¹ ∈ A) : ψ s * s⁻¹ ∈ A := by
  let D : Subgroup (MulAut F) :=
    { carrier := {χ : MulAut F | PreservesSubgroup χ A ∧ χ s * s⁻¹ ∈ A}
      one_mem' := ⟨mulAut_one_preserves A, by simp⟩
      mul_mem' := fun {χ χ' : MulAut F} h1 h2 => ⟨mulAut_mul_preserves h1.1 h2.1, by
        have := A.mul_mem ((h1.1 _).2 h2.2) h1.2
        rwa [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at this⟩
      inv_mem' := fun {χ : MulAut F} h1 => ⟨mulAut_inv_preserves h1.1, (h1.1 _).1 (by
        have := A.inv_mem h1.2
        rw [map_mul, map_inv, MulAut.apply_inv_self]
        rwa [mul_inv_rev, inv_inv] at this)⟩ }
  exact (mem_of_coprime_pow_mem₂ (A := D) h ⟨mulAut_pow_preserves kA i, hi⟩ ⟨mulAut_pow_preserves kA k, hk⟩).2

end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
