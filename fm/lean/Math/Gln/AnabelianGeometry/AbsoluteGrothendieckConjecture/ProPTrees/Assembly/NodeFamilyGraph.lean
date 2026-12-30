import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.PairedFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_cusp_of_conjCyc {k : ℕ} {z : Fin k → F} {c s d : F} (j : Fin k) (h : ConjCyc (z j) c)
    (hd : d ∈ Cyc (s * c * s⁻¹)) : d ∈ Cusp z := by
  obtain ⟨u, hu⟩ := h
  refine ⟨j, s * u, ?_⟩
  rw [cyc_conj_eq_cyc_conj s hu] at hd
  rwa [show s * u * z j * (s * u)⁻¹ = s * (u * z j * u⁻¹) * s⁻¹ by group]

theorem mem_cusp_of_mem_cyc_conj {n : ℕ} {x : Fin n → F} {c s d : F} (h : c ∈ Cusp x)
    (hd : d ∈ Cyc (s * c * s⁻¹)) : d ∈ Cusp x := by
  obtain ⟨b, u, hu⟩ := h
  refine ⟨b, s * u, ?_⟩
  have := cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ s hu) hd
  rwa [show s * u * x b * (s * u)⁻¹ = s * (u * x b * u⁻¹) * s⁻¹ by group]

theorem exists_noncuspidal_nonconjugate_subfamily {n k : ℕ} (x : Fin n → F) (c : Fin k → F) :
    ∃ (m : ℕ) (κ : Fin m → Fin k), (∀ j, c (κ j) ∉ Cusp x) ∧
      (∀ j j', j ≠ j' → ¬ ConjCyc (c (κ j)) (c (κ j'))) ∧
      ∀ i, c i ∈ Cusp x ∨ ∃ j, ConjCyc (c (κ j)) (c i) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i => c i ∉ Cusp x ∧ ∀ j < i, ¬ ConjCyc (c j) (c i)
  have hS : ∀ i, i ∈ S ↔ c i ∉ Cusp x ∧ ∀ j < i, ¬ ConjCyc (c j) (c i) := fun i => by simp [S]
  let e := S.equivFin.symm
  refine ⟨S.card, fun j => e j, fun j => ((hS _).1 (e j).2).1, fun j j' hne hc => ?_, fun i => ?_⟩
  · have hne' : ((e j : S) : Fin k) ≠ e j' := fun h => hne (e.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ((hS _).1 (e j').2).2 _ h hc
    · exact ((hS _).1 (e j).2).2 _ h (conjCyc_symm₂ hc)
  · induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hx : c i ∈ Cusp x
      · exact Or.inl hx
      by_cases hj : ∃ j < i, ConjCyc (c j) (c i)
      · obtain ⟨j, hji, hc⟩ := hj
        rcases ih j hji with h | ⟨l, hl⟩
        · obtain ⟨u, hu⟩ := hc
          exact Or.inl (mem_cusp_of_mem_cyc_conj h (hu ▸ self_mem_cyc₃ (c i)))
        · exact Or.inr ⟨l, conjCyc_trans hl hc⟩
      · push Not at hj
        refine Or.inr ⟨e.symm ⟨i, (hS i).2 ⟨hx, hj⟩⟩, ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact conjCyc_refl₂ _

theorem padicPower_mul_mem_cyc (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (u a : ℤ_[p]) :
    e (Multiplicative.ofAdd (a * u)) ∈ Cyc (e (Multiplicative.ofAdd u)) := by
  have hcl : IsClosed {a : ℤ_[p] | e (Multiplicative.ofAdd (a * u)) ∈ Cyc (e (Multiplicative.ofAdd u))} :=
    (Subgroup.isClosed_topologicalClosure _).preimage
      (he.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const)))
  refine PadicInt.denseRange_natCast.induction_on a hcl fun m => ?_
  rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow]
  exact (Cyc _).pow_mem (self_mem_cyc₃ _) m

theorem openKeepsCyclicClass_of_openActsByCyclotomicOnClass {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {c : F} (h : OpenActsByCyclotomicOnClass p ρ c) :
    OpenKeepsCyclicClass p ρ c := by
  obtain ⟨e, he, he1, H, hHo, hH, h⟩ := h
  refine ⟨H, hHo, hH, fun σ hσ => ?_⟩
  obtain ⟨s, hs⟩ := h σ hσ
  refine ⟨s, ?_⟩
  rw [hs]
  refine cyc_conj_eq_cyc_conj s (le_antisymm (cyc_le_cyc_of_mem ?_) (cyc_le_cyc_of_mem ?_))
  · have := padicPower_mul_mem_cyc p e he 1 (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    rwa [mul_one, he1] at this
  · have hu : IsUnit (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) : ℤ_[p]) := by
      unfold inertiaCyclotomicCharVal; exact Units.isUnit _
    obtain ⟨u, hu⟩ := hu
    have := padicPower_mul_mem_cyc p e he u (u⁻¹ : ℤ_[p]ˣ)
    rwa [Units.inv_mul, he1, hu] at this
end

theorem z1p_of (hS : StabilityStep p) (hG : GraphOfGroupsFromNodes p) (hU : EdgeGroupsCyclotomicAction p) (hW : CyclotomicActionWeightOne₂ p)
    (hA : GaloisActionStep p) (hL : FiniteRankClosedSubgroupRetract p) : GraphOfGroupsPairedFlags p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM
  obtain ⟨k0, c0, -, hc0, hZ⟩ := supportFinitelyManyProcyclic_holds p H0 F ρ g n α β x hM
  obtain ⟨m, κ, hnc, hpw, hall⟩ := exists_noncuspidal_nonconjugate_subfamily x c0
  obtain ⟨hX, -, -⟩ := cuspDifferenceLowersWeight_holds₂ p hM.1.1 F g n α β x hM.1.2.2.1 hM.2.1
  have hxχ : ∀ b, OpenActsByCyclotomicOnClass p ρ (x b) := fun b => by
    obtain ⟨e, he, he1, h⟩ := hM.2.2 b
    exact ⟨e, he, he1, H0, hM.1.2.1, le_rfl, fun σ _ => h σ⟩
  have hχ : ∀ j, OpenActsByCyclotomicOnClass p ρ (c0 (κ j)) := by
    intro j
    obtain ⟨hm, H, hHo, hH, hk⟩ := hc0 (κ j)
    obtain ⟨w, hw⟩ := (WeightOfLifts.sc_main p H0 F ρ hM.1).1 _ (hS H0 F ρ g n α β x hM _ H hHo hH hk) hm.1 _
      (self_mem_cyc₃ _)
    obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, -, hz, hz', hD⟩ :=
      hG H0 F ρ g n α β x hM 1 (fun _ => c0 (κ j)) (fun _ => w)
        (fun _ => ⟨hm, hnc j, hw, H, hHo, hH, hk⟩) (fun a b h => absurd (Subsingleton.elim a b) h)
        (fun _ _ => by omega)
    obtain ⟨s, hs⟩ := hz' 0
    rw [← hs]
    refine hU H0 F ρ g n α β x hM k r z D o t a a' gv nv α' β' y hGr (fun s => ?_) hD s
    rcases hz s with ⟨b, hb⟩ | ⟨_, hb⟩ <;> rw [hb]
    · exact ⟨hX b, openKeepsCyclicClass_of_openActsByCyclotomicOnClass p (hxχ b)⟩
    · exact ⟨hm, H, hHo, hH, hk⟩
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, hP, hz, hz', hD⟩ :=
    hG H0 F ρ g n α β x hM m (fun j => c0 (κ j)) (fun _ => 1)
      (fun j => ⟨(hc0 _).1, hnc j, hW H0 F ρ g n α β x hM _ (hc0 _).1 (hχ j), (hc0 _).2⟩) hpw
      (fun _ _ => by omega)
  have hzz : ∀ s, MaxCyc (z s) ∧ OpenActsByCyclotomicOnClass p ρ (z s) := fun s => by
    rcases hz s with ⟨b, hb⟩ | ⟨j, hb⟩ <;> rw [hb]
    · exact ⟨hX b, hxχ b⟩
    · exact ⟨(hc0 _).1, hχ j⟩
  have hxz : Cusp x ⊆ Cusp z := by
    rintro d ⟨b, s, hd⟩
    obtain ⟨j, hj⟩ := hGr.2.1 b
    exact ⟨j, s, by rwa [hj]⟩
  have hZz : GaloisEigenclassElements p ρ ⊆ Cusp z := by
    intro d hd
    rcases hZ hd with ⟨i, s, h⟩ | h
    · rcases hall i with h1 | ⟨j, h1⟩
      · exact hxz (mem_cusp_of_mem_cyc_conj h1 h)
      · obtain ⟨s', hs'⟩ := hz' j
        exact mem_cusp_of_conjCyc s' (by rwa [hs']) h
    · rw [Set.mem_singleton_iff.1 h]
      exact hxz ⟨⟨0, hM.2.1.1⟩, 1, (Cyc _).one_mem⟩
  refine ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, hGr, hP, hZz,
    fun s => ⟨(hzz s).1, hW H0 F ρ g n α β x hM _ (hzz s).1 (hzz s).2, (hzz s).2⟩, fun v => ?_⟩
  exact hA hL H0 F ρ g n α β x hM k z (D v) _ _ (α' v) (β' v) (y v) (hGr.1 v).1 (hGr.1 v).2 hzz
    (hGr.2.2.2.1 v) (hD v).1 (hD v).2 hZz

theorem z1v_of (h : GraphOfGroupsPairedFlags p) : GraphOfGroupsVertexTheorem p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM
  obtain ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, h1, -, h2, h3, h4⟩ := h H0 F ρ g n α β x hM
  exact ⟨k, r, z, D, o, t, a, a', gv, nv, α', β', y, h1, h2, fun s => ⟨(h3 s).1, (h3 s).2.1⟩, h4⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.Top
