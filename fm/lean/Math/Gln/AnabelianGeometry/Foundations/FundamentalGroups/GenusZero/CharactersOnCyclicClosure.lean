import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.MatchedActionsStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace MarkedElementPowerConj

open NrLE

theorem character_eq_mul_on_closure_zpowers {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {ι : Type} (x : ι → D) {m : ℕ} (ch : Fin m → D →* Multiplicative ℤ_[l])
    (hc : ∀ k, Continuous (ch k)) (j : ι) {z : D} (hz : z ∈ ZpowersClosure x j) :
    ∃ c : ℤ_[l], ∀ k, Multiplicative.toAdd (ch k z) = c * Multiplicative.toAdd (ch k (x j)) := by
  let v : D → (Fin m → ℤ_[l]) := fun y k => Multiplicative.toAdd (ch k y)
  have hv : Continuous v := continuous_pi fun k => continuous_toAdd.comp (hc k)
  have hcl : IsClosed (Set.range fun c : ℤ_[l] => c • v (x j)) :=
    (isCompact_range (continuous_id.smul continuous_const)).isClosed
  have hsub : (Subgroup.zpowers (x j) : Set D) ⊆ v ⁻¹' Set.range fun c : ℤ_[l] => c • v (x j) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨(t : ℤ_[l]), ?_⟩
    funext k
    simp [v, map_zpow, toAdd_zpow, zsmul_eq_mul]
  have hz' : z ∈ closure (Subgroup.zpowers (x j) : Set D) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hz
  obtain ⟨c, hc'⟩ := closure_minimal hsub (hcl.preimage hv) hz'
  exact ⟨c, fun k => by simpa [v, smul_eq_mul] using (congrFun hc' k).symm⟩


theorem exists_map_marked_eq_conj_pow (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 3 ≤ n) (D : Type) [Group D]
    [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] (y : Fin n → D)
    (ch : Fin (n - 1) → D →* Multiplicative ℤ_[l])
    (hD : GenusZeroNumberField.IsMarkedProLGroup l D (fun i : Fin (n - 1) => y (Fin.castLE (Nat.sub_le n 1) i)) ch)
    (hu : ∀ i, IsUnit (Multiplicative.toAdd (ch i (y ⟨n - 1, by omega⟩))))
    (φ : D ≃ₜ* D) (Q : ℕ) (hZ : ∀ i : Fin n, ∃ f : D,
      (NrLE.ZpowersClosure y i).map φ.toMulEquiv.toMonoidHom ≤ MulAut.conj f • NrLE.ZpowersClosure y i)
    (hQ : ∃ g : D, φ (y ⟨0, by omega⟩) = g * y ⟨0, by omega⟩ ^ Q * g⁻¹) (i : Fin (n - 1)) :
    ∃ g : D,
      φ (y (Fin.castLE (Nat.sub_le n 1) i)) = g * y (Fin.castLE (Nat.sub_le n 1) i) ^ Q * g⁻¹ := by
  obtain ⟨hsep, _, hGen, _, _, hAb2, _, hpow⟩ := hD
  obtain ⟨hcont, hdelta, hGa⟩ := hAb2
  set x : Fin (n - 1) → D := fun i => y (Fin.castLE (Nat.sub_le n 1) i) with hx
  have hAb : AbelianizationIndependence x := (padicCharactersFirstFiltrationStep_holds l D (Fin (n - 1)) x ⟨0, by omega⟩ ch ⟨hcont, hdelta, hGa⟩
    ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ hsep).1 hpow
  have hcj : ∀ (k : Fin (n - 1)) (f z : D), ch k (f * z * f⁻¹) = ch k z := by
    intro k f z
    rw [map_mul, map_mul, map_inv, mul_comm (ch k f), mul_inv_cancel_right]
  have hmv : ∀ j : Fin n, ∃ f z : D, φ (y j) = f * z * f⁻¹ ∧ z ∈ ZpowersClosure y j := by
    intro j
    obtain ⟨f, hf⟩ := hZ j
    have h1 : y j ∈ ZpowersClosure y j :=
      Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (y j))
    have h2 : φ (y j) ∈ MulAut.conj f • ZpowersClosure y j := hf (Subgroup.mem_map_of_mem _ h1)
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h2
    refine ⟨f, (MulAut.conj f)⁻¹ • φ (y j), ?_, h2⟩
    simp [MulAut.smul_def, mul_assoc]
  have hdel : ∀ k m : Fin (n - 1), Multiplicative.toAdd (ch k (x m)) = if k = m then 1 else 0 := by
    intro k m
    rw [hdelta k m]; split_ifs <;> simp
  have h1 : ∀ m : Fin (n - 1), ∃ f z : D, ∃ c : ℤ_[l], φ (x m) = f * z * f⁻¹ ∧ z ∈ ZpowersClosure x m ∧
      ∀ k, Multiplicative.toAdd (ch k z) = c * Multiplicative.toAdd (ch k (x m)) := by
    intro m
    obtain ⟨f, z, hfz, hz⟩ := hmv (Fin.castLE (Nat.sub_le n 1) m)
    obtain ⟨c, hc⟩ := MarkedElementPowerConj.character_eq_mul_on_closure_zpowers x ch hcont m (z := z) hz
    exact ⟨f, z, c, hfz, hz, hc⟩
  choose f z c hφ hz hc using h1
  let S : Subgroup D :=
    { carrier := {u | ∀ k, Multiplicative.toAdd (ch k (φ u)) = c k * Multiplicative.toAdd (ch k u)}
      mul_mem' := by
        intro a b ha hb k
        simp only [Set.mem_ofPred_eq, map_mul, toAdd_mul] at *
        rw [ha k, hb k, mul_add]
      one_mem' := by intro k; simp
      inv_mem' := by
        intro a ha k
        simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv] at *
        rw [ha k, mul_neg] }
  have hSc : IsClosed (S : Set D) := by
    have : (S : Set D) = ⋂ k, {u | Multiplicative.toAdd (ch k (φ u)) =
        c k * Multiplicative.toAdd (ch k u)} := by
      ext u; simp [S]
    rw [this]
    exact isClosed_iInter fun k => isClosed_eq
      (continuous_toAdd.comp ((hcont k).comp φ.continuous))
      (continuous_const.mul (continuous_toAdd.comp (hcont k)))
  have hxS : ∀ m, x m ∈ S := by
    intro m k
    show Multiplicative.toAdd (ch k (φ (x m))) = c k * Multiplicative.toAdd (ch k (x m))
    rw [hφ m, hcj, hc m k, hdel]
    split_ifs with h
    · subst h; rfl
    · simp
  have hS : ∀ u : D, u ∈ S := by
    intro u
    have hle : (Subgroup.closure (Set.range x)).topologicalClosure ≤ S :=
      Subgroup.topologicalClosure_minimal _
        ((Subgroup.closure_le S).2 (by rintro _ ⟨m, rfl⟩; exact hxS m)) hSc
    exact hle (hGen ▸ Subgroup.mem_top u)
  obtain ⟨f', z', hφ', hz'⟩ := hmv ⟨n - 1, by omega⟩
  obtain ⟨c', hc'⟩ := MarkedElementPowerConj.character_eq_mul_on_closure_zpowers y ch hcont ⟨n - 1, by omega⟩ hz'
  have hcc : ∀ k, c k = c' := by
    intro k
    have e1 := hS (y ⟨n - 1, by omega⟩) k
    rw [hφ', hcj, hc' k] at e1
    exact ((hu k).mul_left_inj).1 e1.symm
  obtain ⟨g, hg⟩ := hQ
  have h0 : c ⟨0, by omega⟩ = (Q : ℤ_[l]) := by
    have e1 := hS (x ⟨0, by omega⟩) ⟨0, by omega⟩
    have hx0 : x ⟨0, by omega⟩ = y ⟨0, by omega⟩ := rfl
    rw [hx0, hg, hcj, map_pow, toAdd_pow, ← hx0, hdel] at e1
    simpa [nsmul_eq_mul] using e1.symm
  have hci : ∀ k, c k = (Q : ℤ_[l]) := fun k => (hcc k).trans ((hcc _).symm.trans h0)
  refine ⟨f i, ?_⟩
  have hxQ : x i ^ Q ∈ ZpowersClosure x i :=
    Subgroup.le_topologicalClosure _ (pow_mem (Subgroup.mem_zpowers (x i)) Q)
  obtain ⟨m, hm⟩ : ∃ m : Fin (n - 1), i ≠ m := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega⟩
    · exact ⟨⟨0, by omega⟩, by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega⟩
  have hG2 : z i * (x i ^ Q)⁻¹ * 1 ∈ ClosedLowerCentralTerm D 2 := by
    rw [mul_one, hGa]
    intro k
    rw [← toAdd_eq_zero, map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, hc i k,
      hci, hdel]
    split_ifs <;> simp [nsmul_eq_mul]
  have := hAb i m hm _ (Subgroup.mul_mem _ (hz i) (Subgroup.inv_mem _ hxQ)) 1 (Subgroup.one_mem _)
    hG2
  rw [mul_inv_eq_one] at this
  show φ (x i) = f i * x i ^ Q * (f i)⁻¹
  rw [hφ i, this]

end MarkedElementPowerConj

theorem cu_holds₂ : Nf0SL2.ConjugatePowerAutomorphismProperty := by
  intro l _ n hn D _ _ _ _ _ y ch hD hu φ Q hZ hQ i
  exact MarkedElementPowerConj.exists_map_marked_eq_conj_pow l n hn D y ch hD hu φ Q hZ hQ i

end G
end PadicSections
