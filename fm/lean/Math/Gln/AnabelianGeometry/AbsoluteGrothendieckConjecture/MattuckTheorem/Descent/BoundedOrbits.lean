import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.UltrafilterLimitOfPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ConstantExtension.TorsionClasses

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
noncomputable section

theorem exists_finiteIndex_fixes_finset_of_finite_orbit {Δ F : Type} [Group Δ] [Field F] (ρ : Δ →* RingAut F)
    (h : ∀ f : F, (Set.range fun δ : Δ => ρ δ f).Finite) (T : Finset F) :
    ∃ Δ' : Subgroup Δ, Δ'.FiniteIndex ∧ ∀ δ ∈ Δ', ∀ f ∈ T, ρ δ f = f := by
  let _ : MulAction Δ F := MulAction.compHom F ρ
  refine ⟨⨅ f ∈ T, MulAction.stabilizer Δ f, Subgroup.finiteIndex_iInf' _ fun f _ => ⟨?_⟩, fun δ hδ f hf => ?_⟩
  · rw [MulAction.index_stabilizer]
    exact ((Set.ncard_pos (h f)).2 ⟨f, MulAction.mem_orbit_self f⟩).ne'
  · exact (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hδ f) hf : δ ∈ MulAction.stabilizer Δ f)

theorem exists_finset_orbit_card_le_index_mul {Δ K : Type} [Group Δ] (τ : Δ → K → K) (hτ : ∀ (δ ε : Δ) (c : K), τ (δ * ε) c = τ δ (τ ε c))
    (Δ' : Subgroup Δ) [Δ'.FiniteIndex] (c : K) (T : Finset K) (h : ∀ δ ∈ Δ', τ δ c ∈ T) :
    ∃ T' : Finset K, T'.card ≤ Δ'.index * T.card ∧ ∀ δ : Δ, τ δ c ∈ T' := by
  classical
  have : Finite (Δ ⧸ Δ') := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Δ ⧸ Δ')
  refine ⟨Finset.image₂ (fun (q : Δ ⧸ Δ') (t : K) => τ q.out t) Finset.univ T, ?_, fun δ => ?_⟩
  · refine (Finset.card_image₂_le _ _ _).trans ?_
    rw [Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]
  · obtain ⟨e, he⟩ := QuotientGroup.mk_out_eq_mul Δ' δ
    refine Finset.mem_image₂.2 ⟨(δ : Δ ⧸ Δ'), Finset.mem_univ _, τ (e : Δ)⁻¹ c, h _ (inv_mem e.2), ?_⟩
    rw [he, ← hτ, mul_inv_cancel_right]

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {C : Type} [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] [Algebra K C] {X : Cv K} {XC : Cv C}
  {Δ : Type} [Group Δ] {τ : Δ → K ≃+* K} {ρ : Δ →* RingAut X.F}

theorem descent_mul (h1 : ∀ δ : Δ, Semi (X := X) (Y := X) (τ δ) (ρ δ)) (δ ε : Δ) (c : K) : τ (δ * ε) c = τ δ (τ ε c) := by
  apply (algebraMap K X.F).injective
  rw [← h1, ← h1, ← h1, map_mul]; rfl

theorem descent_lim0 (h1 : ∀ δ : Δ, Semi (X := X) (Y := X) (τ δ) (ρ δ))
    (h4 : ∀ (N : ℕ) (𝓤 : Ultrafilter ℕ) (c : ℕ → K), (∀ n : ℕ, ‖algebraMap K C (c n)‖ ≤ 1) →
      (∀ n : ℕ, ∃ T : Finset K, T.card ≤ N ∧ ∀ δ : Δ, τ δ (c n) ∈ T) →
      ∃ α : C, Tendsto (fun n : ℕ => algebraMap K C (c n)) 𝓤 (𝓝 α))
    (ι : X.F →+* XC.F) (up : Place K X.F → Place C XC.F)
    (hup : ∀ (W : Place K X.F) (f : X.F) (c : K), Val W f c → Val (up W) (ι f) (algebraMap K C c))
    (Δ' : Subgroup Δ) [Δ'.FiniteIndex] (g : ℕ) (𝓤 : Ultrafilter ℕ) (W : ℕ → Place K X.F)
    (hW : ∀ n : ℕ, ∃ V : Fin g → Place K X.F, ∀ δ ∈ Δ', ∃ m : Fin g, Tr (ρ δ) (W n) (V m))
    (s : X.F) (hs : ∀ δ ∈ Δ', ρ δ s = s) (hs' : ∀ α : C, ι s ≠ algebraMap C XC.F α)
    (h : ∀ᶠ n : ℕ in (𝓤 : Filter ℕ), ∃ c : K, Val (W n) s c ∧ ‖algebraMap K C c‖ ≤ 1) :
    ∃ Z : Place C XC.F, Cvg 𝓤 (fun n : ℕ => up (W n)) Z := by
  classical
  have hc : ∀ n : ℕ, ∃ c : K, ‖algebraMap K C c‖ ≤ 1 ∧ (c = 0 ∨ Val (W n) s c) ∧
      ((∃ c : K, Val (W n) s c ∧ ‖algebraMap K C c‖ ≤ 1) → Val (W n) s c) := fun n => by
    by_cases hn : ∃ c : K, Val (W n) s c ∧ ‖algebraMap K C c‖ ≤ 1
    · obtain ⟨c, k1, k2⟩ := hn
      exact ⟨c, k2, Or.inr k1, fun _ => k1⟩
    · exact ⟨0, by simp, Or.inl rfl, fun h => absurd h hn⟩
  choose c c1 c2 c3 using hc
  obtain ⟨α, hα⟩ := h4 (Δ'.index * (g + 1)) 𝓤 c c1 fun n => by
    obtain ⟨V, hV⟩ := hW n
    obtain ⟨T, t1, t2⟩ := exists_finset_orbit_card_le_index_mul (fun δ : Δ => (τ δ : K → K)) (descent_mul h1) Δ' (c n)
      (insert 0 (Finset.univ.image fun m : Fin g => vl (V m) s)) fun δ hδ => by
        rcases c2 n with k | k
        · rw [k, map_zero]; exact Finset.mem_insert_self _ _
        · obtain ⟨m, hm⟩ := hV δ hδ
          have k2 := placeValue_tr_val (h1 δ) hm k
          rw [hs δ hδ] at k2
          exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨m, Finset.mem_univ _, vl_eq_of_val k2⟩)
    refine ⟨T, t1.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans ?_)), t2⟩
    exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1
  have h5 : ∀ᶠ n : ℕ in (𝓤 : Filter ℕ), Val (up (W n)) (ι s) (algebraMap K C (c n)) :=
    h.mono fun n hn => hup _ _ _ (c3 n hn)
  exact limitSetNonemptyStable_holds XC 𝓤 _ (ι s) α (hs' α) (h5.mono fun n hn => mem_place_of_val₈ hn)
    (hα.congr' (h5.mono fun n hn => (vl_eq_of_val hn).symm))

theorem descent_lim (h1 : ∀ δ : Δ, Semi (X := X) (Y := X) (τ δ) (ρ δ))
    (h4 : ∀ (N : ℕ) (𝓤 : Ultrafilter ℕ) (c : ℕ → K), (∀ n : ℕ, ‖algebraMap K C (c n)‖ ≤ 1) →
      (∀ n : ℕ, ∃ T : Finset K, T.card ≤ N ∧ ∀ δ : Δ, τ δ (c n) ∈ T) →
      ∃ α : C, Tendsto (fun n : ℕ => algebraMap K C (c n)) 𝓤 (𝓝 α))
    (ι : X.F →+* XC.F) (up : Place K X.F → Place C XC.F)
    (hup : ∀ (W : Place K X.F) (f : X.F) (c : K), Val W f c → Val (up W) (ι f) (algebraMap K C c))
    (Δ' : Subgroup Δ) [Δ'.FiniteIndex] (g : ℕ) (𝓤 : Ultrafilter ℕ) (W : ℕ → Place K X.F)
    (hW : ∀ n : ℕ, ∃ V : Fin g → Place K X.F, ∀ δ ∈ Δ', ∃ m : Fin g, Tr (ρ δ) (W n) (V m))
    (s : X.F) (hs : ∀ δ ∈ Δ', ρ δ s = s) (hs' : Transcendental C (ι s)) :
    ∃ Z : Place C XC.F, Cvg 𝓤 (fun n : ℕ => up (W n)) Z := by
  rcases 𝓤.em (fun n : ℕ => ∃ c : K, Val (W n) s c ∧ ‖algebraMap K C c‖ ≤ 1) with h | h
  · exact descent_lim0 h1 h4 ι up hup Δ' g 𝓤 W hW s hs (fun α hα => hs' (hα ▸ isAlgebraic_algebraMap α)) h
  · refine descent_lim0 h1 h4 ι up hup Δ' g 𝓤 W hW s⁻¹ (fun δ hδ => by rw [map_inv₀, hs δ hδ]) (fun α hα => hs' ?_)
      (h.mono fun n hn => ?_)
    · rw [map_inv₀, inv_eq_iff_eq_inv, ← map_inv₀] at hα
      exact hα ▸ isAlgebraic_algebraMap α⁻¹
    · by_cases hf : s ∈ (W n).1
      · have k1 : 1 < ‖algebraMap K C (vl (W n) s)‖ := not_le.1 fun h2 => hn ⟨_, val_vl_of_mem hf, h2⟩
        refine ⟨_, place_val_inv₂ (val_vl_of_mem hf) fun k2 => ?_, ?_⟩
        · rw [k2, map_zero, norm_zero] at k1; linarith
        · rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ k1.le
      · exact ⟨0, place_val_inv_zero_of_not_mem hf, by simp⟩

end
end AbsoluteGrothendieck.CurvePlaceCharts
