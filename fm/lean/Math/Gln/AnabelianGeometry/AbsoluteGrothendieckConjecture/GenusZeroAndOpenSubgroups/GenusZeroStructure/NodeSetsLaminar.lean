import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.NonconjugateNodes

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

theorem z0_push (hPF : ProP p F) {E : Type} [Group E] [TopologicalSpace E] (π : F →* E)
    (hπc : Continuous π) (T : Finset (Fin n))
    (hex : ∀ v : Fin n → ℤ_[p], ∑ b, v b = 0 → (∀ b, b ∉ T → v b = 0) →
      ∃ l' : E → ℤ_[p], IsHom p ⊤ l' ∧ ∀ b, l' (π (x b)) = v b)
    {c d : F} {lam : F → ℤ_[p]} (hlam : IsHom p ⊤ lam) (hc : lam c ≠ 0) (hdc : d ∈ Cyc c)
    (hd1 : d ≠ 1) {I : Finset (Fin n)} {u : ℤ_[p]ˣ}
    (hrel : ∀ l, IsHom p ⊤ l → l c = (u : ℤ_[p]) * ∑ b ∈ I, l (x b)) {e : Fin n}
    (hkill : ∀ l' : E → ℤ_[p], IsHom p ⊤ l' → l' (π (x e)) = 0 → l' (π d) = 0)
    {p1 p2 q1 q2 : Fin n} (hp1 : p1 ∈ I) (hp2 : p2 ∈ I) (hp : p1 ≠ p2) (hq1 : q1 ∉ I) (hq2 : q2 ∉ I)
    (hq : q1 ≠ q2) (tp1 : p1 ∈ T) (tp2 : p2 ∈ T) (tq1 : q1 ∈ T) (tq2 : q2 ∈ T) : False := by
  classical
  obtain ⟨P, hPI, hPT, hPe⟩ : ∃ P, P ∈ I ∧ P ∈ T ∧ e ≠ P := by
    by_cases h : e = p1
    · exact ⟨p2, hp2, tp2, by rw [h]; exact hp⟩
    · exact ⟨p1, hp1, tp1, h⟩
  obtain ⟨R, hRI, hRT, hRe⟩ : ∃ R, R ∉ I ∧ R ∈ T ∧ e ≠ R := by
    by_cases h : e = q1
    · exact ⟨q2, hq2, tq2, by rw [h]; exact hq⟩
    · exact ⟨q1, hq1, tq1, h⟩
  obtain ⟨l', hl', hx'⟩ := hex (z0_v p P R) (z0_v_zero p P R) (fun b hb => z0_v_ne p
    (fun h => hb (h ▸ hPT)) (fun h => hb (h ▸ hRT)))
  have h0 := hkill l' hl' (by rw [hx']; exact z0_v_ne p hPe hRe)
  have hl := z0_comp p hl' π hπc
  have hc0 := z0_prop p hPF hlam hl hc hdc hd1 h0
  have := hrel _ hl
  simp only [hx'] at this
  rw [z0_v_I, if_pos hPI, if_neg hRI] at this
  exact u.ne_zero (by simpa using this.symm.trans hc0)

theorem z0_lam (hC : z0_Cuts p) (hM : MarkedGaloisHypotheses p H0 F ρ α β x) {b0 : Fin n} {c c' : F}
    (hc : isNoncuspidalMaxProcyclic p ρ x c) (hc' : isNoncuspidalMaxProcyclic p ρ x c') {I I' : Finset (Fin n)} {u u' : ℤ_[p]ˣ}
    (hrel : ∀ l, IsHom p ⊤ l → l c = (u : ℤ_[p]) * ∑ b ∈ I, l (x b))
    (hrel' : ∀ l, IsHom p ⊤ l → l c' = (u' : ℤ_[p]) * ∑ b ∈ I', l (x b))
    (hb : b0 ∉ I) (hb' : b0 ∉ I') : I ⊆ I' ∨ I' ⊆ I ∨ Disjoint I I' := by
  classical
  by_contra hcon
  obtain ⟨h1, h23⟩ := not_or.1 hcon
  obtain ⟨h2, h3⟩ := not_or.1 h23
  obtain ⟨e1, he1, he1'⟩ := Finset.not_subset.1 h1
  obtain ⟨e2, he2', he2⟩ := Finset.not_subset.1 h2
  obtain ⟨e0, he0, he0'⟩ := Finset.not_disjoint_iff.1 h3
  have n00 : b0 ≠ e0 := fun h => hb (h ▸ he0)
  have n01 : b0 ≠ e1 := fun h => hb (h ▸ he1)
  have n02 : b0 ≠ e2 := fun h => hb' (h ▸ he2')
  have m01 : e0 ≠ e1 := fun h => he1' (h ▸ he0')
  have m02 : e0 ≠ e2 := fun h => he2 (h ▸ he0)
  have m12 : e1 ≠ e2 := fun h => he2 (h ▸ he1)
  have hT : ({b0, e0, e1, e2} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n00, n01, n02]),
      Finset.card_insert_of_notMem (by simp [m01, m02]),
      Finset.card_insert_of_notMem (by simp [m12]), Finset.card_singleton]
  have tb : b0 ∈ ({b0, e0, e1, e2} : Finset (Fin n)) := by simp
  have t0 : e0 ∈ ({b0, e0, e1, e2} : Finset (Fin n)) := by simp
  have t1 : e1 ∈ ({b0, e0, e1, e2} : Finset (Fin n)) := by simp
  have t2 : e2 ∈ ({b0, e0, e1, e2} : Finset (Fin n)) := by simp
  generalize ({b0, e0, e1, e2} : Finset (Fin n)) = T at hT tb t0 t1 t2
  have hPF : ProP p F := hM.1.2.2.1
  obtain ⟨E, _, _, _, _, _, _, ρ', α', β', x', π, hM', hπc, hZG, hex, hcusp⟩ :=
    z0_quo p hC.2.2.2.2.2.1 hC.2.2.2.2.2.2 hM T (by omega)
  have hPE : ProP p E := hM'.1.2.2.1
  obtain ⟨lam, hlam, hunit⟩ := z0_unit p hC hM hc
  obtain ⟨lam', hlam', hunit'⟩ := z0_unit p hC hM hc'
  obtain ⟨-, -, d, hd, hd1, hdc⟩ := hc
  obtain ⟨-, -, d', hd', hd1', hdc'⟩ := hc'
  have hnC : π d ∉ Cusp x' := fun h => by
    obtain ⟨e, -, hkill⟩ := hcusp _ h
    exact z0_push p hPF π hπc T hex hlam hunit.ne_zero hdc hd1 hrel hkill he0 he1 m01 he2 hb
      n02.symm t0 t1 t2 tb
  have hnC' : π d' ∉ Cusp x' := fun h => by
    obtain ⟨e, -, hkill⟩ := hcusp _ h
    exact z0_push p hPF π hπc T hex hlam' hunit'.ne_zero hdc' hd1' hrel' hkill he0' he2' m02 he1' hb'
      n01.symm t0 t2 t1 tb
  have h1C : (1 : E) ∈ Cusp x' := ⟨⟨0, by omega⟩, 1, (Cyc _).one_mem⟩
  have hπd1 : π d ≠ 1 := fun h => hnC (h ▸ h1C)
  have hπd1' : π d' ≠ 1 := fun h => hnC' (h ▸ h1C)
  obtain ⟨k, hdk, hkmax⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hPE hπd1
  obtain ⟨k', hdk', hkmax'⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_mem_cyc_maxCyc p hPE hπd1'
  have hNd : isNoncuspidalMaxProcyclic p ρ' x' k :=
    ⟨hkmax, fun ⟨a, t, ht⟩ => hnC ⟨a, t, cyc_le_cyc_of_mem ht hdk⟩, π d, hZG d hd, hπd1, hdk⟩
  have hNd' : isNoncuspidalMaxProcyclic p ρ' x' k' :=
    ⟨hkmax', fun ⟨a, t, ht⟩ => hnC' ⟨a, t, cyc_le_cyc_of_mem ht hdk'⟩, π d', hZG d' hd', hπd1', hdk'⟩
  have hncc : ¬ ConjCyc k k' := by
    rintro ⟨t, ht⟩
    obtain ⟨l', hl', hx'⟩ := hex (z0_v p e0 e1) (z0_v_zero p e0 e1) (fun b hb => z0_v_ne p
      (fun h => hb (h ▸ t0)) (fun h => hb (h ▸ t1)))
    have hl := z0_comp p hl' π hπc
    have a1 : l' (π c) = 0 := by
      have := hrel _ hl
      simp only [hx'] at this
      rw [z0_v_I, if_pos he0, if_pos he1] at this
      simpa using this
    have a2 : l' (π d) = 0 := z0_ker p hl a1 hdc
    obtain ⟨lamE, hlamE, huE⟩ := z0_unit p hC hM' hNd
    have a3 : l' k = 0 := z0_prop p hPE hlamE hl' huE.ne_zero hdk hπd1 a2
    have a4 : l' (π d') = 0 := z0_ker' p hl' a3 (ht ▸ hdk')
    have a5 := z0_prop p hPF hlam' hl hunit'.ne_zero hdc' hd1' a4
    have := hrel' _ hl
    simp only [hx'] at this
    rw [z0_v_I, if_pos he0', if_neg he1'] at this
    exact u'.ne_zero (by simpa using this.symm.trans a5)
  have := z0_count p hC hM' (![k, k'] : Fin 2 → E) (by
      intro j; fin_cases j
      · exact hNd
      · exact hNd') (by
      intro j l hjl
      fin_cases j <;> fin_cases l <;>
      first
        | exact absurd rfl hjl
        | exact hncc
        | exact fun h => hncc (conjCyc_symm₂ h))
  omega
end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
