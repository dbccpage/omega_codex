import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E F : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E]
  [Group F] [TopologicalSpace F] [Pf F]
omit [Pf P] in
theorem isConj_scale_of_isConj_one (σ : P →ₜ* F) (c : Multiplicative ℤ_[p] →ₜ* P) (c' : Multiplicative ℤ_[p] →ₜ* F) (u : ℤ_[p])
    (h : IsConj (c' (ofAdd u)) (σ (c (ofAdd 1)))) (t : ℤ_[p]) : IsConj (c' (ofAdd (u * t))) (σ (c (ofAdd t))) := by
  obtain ⟨k, hk⟩ := isConj_iff.1 h.symm
  have := map_ofAdd_eq_ofAdd_mul_of_map_one ((MulAut.conj k).toMonoidHom.comp σ.toMonoidHom) (by
    change Continuous fun x => k * σ x * k⁻¹
    fun_prop) c c' u hk t
  exact (isConj_iff.2 ⟨k, this⟩).symm
theorem mem_closure_normalClosure_of_isConj (s : Set P) (c : Multiplicative ℤ_[p] →ₜ* P) (u t : ℤ_[p]) (x : P) (h : c (ofAdd u) ∈ closure (Subgroup.normalClosure s : Set P))
    (hx : IsConj (c (ofAdd (u * t))) x) : x ∈ closure (Subgroup.normalClosure s : Set P) := by
  obtain ⟨y, rfl⟩ := isConj_iff.1 hx
  refine (Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure s)).conj_mem _ ?_ y
  clear hx
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_closure.preimage (f := fun t => c (ofAdd (u * t))) ?_) fun m => ?_
  · exact c.continuous.comp (continuous_ofAdd.comp (by fun_prop))
  · have h2 : ofAdd (u * m) = ofAdd u ^ m := by rw [← ofAdd_nsmul]; simp [mul_comm]
    rw [h2, map_pow]
    exact pow_mem (show _ ∈ (Subgroup.normalClosure s).topologicalClosure from h) m
theorem exists_conj_surface_generators (S : ProPSurfaceGroup p g n P) (y : P) : ∃ T : ProPSurfaceGroup p g n P, (∀ i, T.a i = y * S.a i * y⁻¹) ∧ (∀ i, T.b i = y * S.b i * y⁻¹) ∧ ∀ i t, T.c i t = y * S.c i t * y⁻¹ := by
  let κ (y : P) : P →ₜ* P := ⟨(MulAut.conj y).toMonoidHom, by
    change Continuous fun x => y * x * y⁻¹
    fun_prop⟩
  have hκ (y x) : κ y x = y * x * y⁻¹ := rfl
  refine ⟨⟨fun i => κ y (S.a i), fun i => κ y (S.b i), fun i => (κ y).comp (S.c i), S.pro, ?_, fun D _ _ hD u v w h => ?_⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · exact (map_rel S.a S.b (fun i => S.c i (ofAdd 1)) (κ y).toMonoidHom).symm.trans (by rw [S.one, map_one])
  · obtain ⟨t, ⟨t0, t1, t2, t3⟩, ht⟩ := S.univ D hD u v w h
    have e (x) : κ y⁻¹ (κ y x) = x := by simp only [hκ]; group
    refine ⟨t.comp (κ y⁻¹).toMonoidHom, ⟨t0.comp_continuous (κ y⁻¹).continuous, fun i => (congrArg t (e _)).trans (t1 i),
      fun i => (congrArg t (e _)).trans (t2 i), fun i => (congrArg t (e _)).trans (t3 i)⟩, fun r ⟨r0, r1, r2, r3⟩ => ?_⟩
    rw [← ht (r.comp (κ y).toMonoidHom) ⟨r0.comp_continuous (κ y).continuous, r1, r2, r3⟩]
    ext x
    change r x = r (κ y (κ y⁻¹ x))
    simp only [hκ]; group
theorem exists_Mx_conj_cusps {χ : B →* ℤ_[p]ˣ} (N : Mx χ g n P E) (y : P) (h : IsImageOfCurveGroupOver N ⊤) :
    ∃ N' : Mx χ g n P E, N'.j = N.j ∧ N'.π = N.π ∧ IsImageOfCurveGroupOver N' ⊤ ∧ ∀ i t, N'.S.c i t = y * N.S.c i t * y⁻¹ := by
  obtain ⟨T, h1, h2, h3⟩ := exists_conj_surface_generators N.S y
  refine ⟨⟨T, N.j, N.π, N.inj, N.surj, N.ex, fun e σ hσ => ?_⟩, rfl, rfl, ?_, h3⟩
  · obtain ⟨m1, m2⟩ := N.mark e σ hσ
    have e1 (x) : σ (y * x * y⁻¹) = σ y * σ x * (σ y)⁻¹ := N.inj (by simp only [map_mul, map_inv, hσ]; group)
    refine ⟨fun i => ?_, fun l m hl hm => ?_⟩
    · obtain ⟨i', hi⟩ := m1 i
      refine ⟨i', ?_⟩
      rw [h3, h3, e1]
      exact ((isConj_iff.2 ⟨y, rfl⟩).symm.trans hi).trans (isConj_iff.2 ⟨_, rfl⟩)
    · have := m2 l m (fun i t => by simpa [h3] using hl i t) (fun i t => by simpa [h3] using hm i t)
      simpa [ProPSurfaceGroup.om, h1, h2, e1] using this
  · obtain ⟨C, i, ⟨d1, d2, d3, S, b, ε, π, d4, d5, ⟨d6, d7, d8⟩, d9⟩, d⟩ := h
    refine ⟨C, i, ⟨d1, d2, d3, S, b, ε, π, d4, d5, ⟨d6, d7, fun c => ?_⟩, d9⟩, d⟩
    obtain ⟨γ, g1, g2⟩ := d8 c
    exact ⟨γ, g1, g2.trans (isConj_iff.2 ⟨y, (h3 _ _).symm⟩)⟩
end
theorem rescaledCuspSystemLemma_of : OrbifoldQuotientLemma1 → SurfaceMarkingGenusComparison → CuspRescalingLemma → RescaledCuspSystemLemma := by
  classical
  intro fl eu rs p _ g k B F E _ _ _ _ _ _ _ _ _ χ M L f φ z hg ⟨pr, _, _, _, hv⟩
  choose v hv using hv
  have out (i : Fin (k + 1)) (hi : i ∉ Set.range (Fin.castSuccEmb (n := k))) : i = Fin.last k := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | h
    · exact absurd ⟨j, rfl⟩ hi
    · exact h
  have hl : φ (L.N.S.c (Fin.last k) (ofAdd 1)) = 1 := by
    have : L.N.S.c (Fin.last k) (ofAdd 1) ∈ (φ.toMonoidHom.ker : Set L.P) := by
      rw [pr.2]
      exact subset_closure (Subgroup.subset_normalClosure ⟨Fin.last k, by simp⟩)
    exact this
  have hl' (t : ℤ_[p]) : φ (L.N.S.c (Fin.last k) (ofAdd t)) = 1 := map_ofAdd_eq_ofAdd_mul_of_map_one φ.toMonoidHom φ.continuous _ 1 1 hl t
  have ho (i) (hi : i ∉ Set.range (Fin.castSuccEmb (n := k))) : φ (L.N.S.c i (ofAdd 1)) = 1 := by rw [out i hi, hl]
  obtain ⟨T, -, -, hT⟩ := fl p L.g (k + 1) L.P F L.N.S φ _ k Fin.castSuccEmb pr (fun i => Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _) ho
  obtain ⟨rfl, hu⟩ := eu p L.g g k F T M.S
  replace hu := hu (fun i => v i) fun i => (hv i).trans (hT i).symm
  obtain ⟨w, w1, w2⟩ : ∃ w : ℤ_[p]ˣ, (∀ b, IsConj (M.S.c b (ofAdd (w : ℤ_[p]))) (φ (L.N.S.c b.castSucc (ofAdd 1)))) ∧
      ∀ l l' : F →ₜ* Multiplicative ℤ_[p], (∀ b t, l (M.S.c b t) = 1) → (∀ b t, l' (M.S.c b t) = 1) → 0 < L.g → L.N.S.om (l ∘ φ) (l' ∘ φ) = w * M.S.om l l' := by
    rcases Nat.eq_zero_or_pos L.g with h0 | h0
    · refine ⟨v ⟨0, by omega⟩, fun b => ?_, fun _ _ _ _ h => by omega⟩
      rw [hu _ b]; exact hv b
    obtain ⟨u, h⟩ := surfaceGroups_EO_holds p L.g k (k + 1) L.P F L.N.S M.S φ
    obtain ⟨e1, e2, e3⟩ := h fun i => by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact mem_closure_normalClosure_of_isConj _ (M.S.c j) 1 (v j) _ (subset_closure (Subgroup.subset_normalClosure ⟨j, rfl⟩)) (by rw [one_mul]; exact hv j)
      · rw [hl]; exact subset_closure (one_mem _)
    obtain ⟨w, rfl⟩ := e2 pr.1 h0
    refine ⟨w, fun b => ?_, fun l l' a b _ => e1 l l' a b⟩
    rw [e3 (v b) Fin.castSuccEmb b.pos h0 (fun i => by rw [hu b i]; exact hv i) ho]
    exact hv b
  obtain ⟨N₀, n1, n2, n3, n4⟩ := rs p (k + 1) L w⁻¹ (by omega) (by omega)
  obtain ⟨y, hy⟩ := isConj_iff.1 (n4 (Fin.last k))
  obtain ⟨N, m1, m2, m3, m4⟩ := exists_Mx_conj_cusps N₀ (z * y) n3
  have c1 (b) : IsConj (N.S.c b (ofAdd 1)) (L.N.S.c b (ofAdd ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) := (isConj_iff.2 ⟨_, (m4 _ _).symm⟩).symm.trans (n4 b)
  refine ⟨N, w⁻¹, m1.trans n1, m2.trans n2, m3, c1, by rw [m4, ← hy]; group, ?_, fun b => ?_, fun l l' a b => ?_⟩
  · apply Set.Subset.antisymm
    · rw [pr.2]
      have := Subgroup.is_normal_topologicalClosure (Subgroup.normalClosure {N.S.c (Fin.last k) (ofAdd 1)})
      refine closure_minimal (t := ((Subgroup.normalClosure {N.S.c (Fin.last k) (ofAdd 1)}).topologicalClosure : Set L.P)) (Subgroup.normalClosure_le_normal (N := Subgroup.topologicalClosure _) ?_) (Subgroup.isClosed_topologicalClosure _)
      rintro _ ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne, ofAdd_zero, map_one]
        exact one_mem _
      · refine mem_closure_normalClosure_of_isConj _ (L.N.S.c (Fin.last k)) (w⁻¹ : ℤ_[p]ˣ) w _
          (mem_closure_normalClosure_of_isConj _ (N.S.c (Fin.last k)) 1 1 _ (subset_closure (Subgroup.subset_normalClosure rfl)) (by rw [one_mul]; exact c1 _)) ?_
        simp only [Units.inv_mul, Pi.single_eq_same, IsConj.refl]
    · refine closure_minimal (Subgroup.normalClosure_le_normal ?_) (isClosed_singleton.preimage φ.continuous)
      rintro _ rfl
      have := φ.toMonoidHom.map_isConj (c1 (Fin.last k))
      exact isConj_one_left.1 (this.trans (by rw [show φ.toMonoidHom _ = 1 from hl' _]))
  · have := isConj_scale_of_isConj_one φ _ _ _ (w1 b) (w⁻¹ : ℤ_[p]ˣ)
    rw [Units.mul_inv] at this
    exact this.trans (φ.toMonoidHom.map_isConj (c1 _)).symm
  · rcases Nat.eq_zero_or_pos L.g with h0 | h0
    · have : IsEmpty (Fin L.g) := by rw [h0]; infer_instance
      simp [ProPSurfaceGroup.om]
    obtain ⟨u, h⟩ := surfaceGroups_EO_holds p L.g (k + 1) (k + 1) L.P L.P N.S L.N.S (ContinuousMonoidHom.id _)
    obtain ⟨e1, -, e3⟩ := h fun i => mem_closure_normalClosure_of_isConj _ (L.N.S.c i) 1 (w⁻¹ : ℤ_[p]ˣ) _ (subset_closure (Subgroup.subset_normalClosure ⟨i, rfl⟩)) (by rw [one_mul]; exact (c1 i).symm)
    obtain rfl := e3 _ (Function.Embedding.refl _) (by omega) h0 (fun i => (c1 i).symm) fun i hi => absurd ⟨i, rfl⟩ hi
    have kill (l : F →ₜ* Multiplicative ℤ_[p]) (a : ∀ b t, l (M.S.c b t) = 1) (i t) : l.comp φ (L.N.S.c i t) = 1 := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact (isConj_iff_eq.1 (l.toMonoidHom.map_isConj (isConj_scale_of_isConj_one φ _ _ _ (w1 j) (toAdd t)))).symm.trans (a _ _)
      · exact (congrArg l (hl' (toAdd t))).trans (map_one l)
    refine (e1 (l.comp φ) (l'.comp φ) (kill l a) (kill l' b)).trans ?_
    refine (congrArg _ (w2 l l' a b h0)).trans ?_
    rw [Units.inv_mul_cancel_left]
end ProPGrothendieck.OrbifoldSurfaceGroup
