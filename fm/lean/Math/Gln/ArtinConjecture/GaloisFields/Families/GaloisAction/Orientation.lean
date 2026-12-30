import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LevelGaloisStability
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open ArtinGaloisProofs.NormalizedDiagonalPreservesLattice (incl mem_asIdeal_iff_incl_mem_of_liesOver)
variable {B : Base} {D : Datum B} {γ : AbsGaloisRat}

theorem natCast_mem_under_iff₃ {A : Fld} {Q : Ideal Zb} {m : ℕ} : (m : 𝓞 A) ∈ Q.under (𝓞 A) ↔ (m : Zb) ∈ Q := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem p_mem {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ D.P w) : (B.p : 𝓞 D.K) ∈ w.asIdeal := by
  obtain ⟨v, hv, hov⟩ := h
  unfold Datum.P at hv
  split at hv
  · obtain ⟨u, h1, -, h3⟩ := hv
    exact (ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver hov B.p).2 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver h1 B.p).1 ((ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver h3 B.p).2 D.hvv))
  · exact hv.elim

theorem p_not_mem {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : (B.p : 𝓞 D.K) ∉ w.asIdeal := fun hp => by
  obtain ⟨v, hv, hov⟩ := h
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split at hv
  · exact hv.elim
  · obtain ⟨i, rfl⟩ := hv
    exact D.qS i n (D.hS0 _ ((ArtinGaloisProofs.LevelSubgroupCompactOpen.natCast_mem_asIdeal_iff_of_liesOver hov B.p).1 hp))

theorem rel_p {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') :
    (B.p : 𝓞 D.K) ∈ w'.asIdeal ↔ (B.p : 𝓞 D.K) ∈ w.asIdeal := (hr _ _ (by simp)).symm

theorem str_same {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') (ht : FixesBaseFieldPointwise (B := B) γ) :
    Str D w' ↔ Str D w := by
  have hk : dn E_sup_F_le_K w' = dn E_sup_F_le_K w := dn_eq hr _ (triv_sup ht (mem_gal.1 hγ.1))
  have he : dn D.hEK w' = dn D.hEK w := dn_eq hr _ ht
  simp only [Str, rel_p hr, Datum.AbP, ov_iff_asIdeal_eq_dn D.hEK, ov_iff_asIdeal_eq_dn E_sup_F_le_K, he, hk]

theorem flip_p {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') (hne : ¬ FixesBaseFieldPointwise (B := B) γ)
    (hp : (B.p : 𝓞 D.K) ∈ w.asIdeal) : D.AbP w' ↔ ¬ D.AbP w := by
  obtain ⟨e0, hInd, he0⟩ := absP_exists (B := B)
  have hA : ∀ u : RamanujanSelberg.Pl D.K, D.AbP u ↔ e0.asIdeal = dn D.hEK u := by
    intro u
    simp only [Datum.AbP, ov_iff_asIdeal_eq_dn D.hEK]
    refine ⟨fun ⟨e, h1, h2⟩ => ?_, fun h => ⟨e0, h, hInd⟩⟩
    rw [← h1]
    exact Ideal.ext fun x => (hInd x).trans (h2 x).symm
  obtain ⟨P, hP, hPw⟩ := exists_over w
  have hp0 : B.p.Prime := Fact.out
  have hPp : (B.p : Zb) ∈ P := natCast_mem_under_iff₃.1 (hPw ▸ hp)
  have htwo : ∀ e : RamanujanSelberg.Pl B.E, (B.p : 𝓞 B.E) ∈ e.asIdeal →
      e.asIdeal = dn D.hEK w ∨ e.asIdeal = dn D.hEK w' := fun e he => by
    obtain ⟨Q, hQ, hQe⟩ := exists_over e
    have hQp : (B.p : Zb) ∈ Q := natCast_mem_under_iff₃.1 (hQe ▸ he)
    have hbot : P.under (𝓞 (⊥ : Fld)) = Q.under (𝓞 (⊥ : Fld)) := Ideal.ext fun a => by
      obtain ⟨m, rfl⟩ := AutomorphyLiftingStatement.bot_int a
      rw [AutomorphyLiftingStatement.under_bot hp0 hP hPp, AutomorphyLiftingStatement.under_bot hp0 hQ hQp]
    rw [← hQe, ← under_dn D.hEK hPw, ← under_dn D.hEK (rel_smul hr hPw)]
    exact two (fun g _ ht => ht) (AutomorphyLiftingStatement.Gal_bot γ) hne P Q hbot
  have hd : dn D.hEK w ≠ dn D.hEK w' := fun h => by
    obtain ⟨v, v', hvv', hv, hv'⟩ := B.spl
    refine hvv' (HeightOneSpectrum.ext ?_)
    rcases htwo v hv with e | e <;> rcases htwo v' hv' with e' | e' <;> simp only [e, e', h]
  rw [hA, hA]
  rcases htwo e0 he0 with h | h
  · rw [h]; exact iff_of_false hd (not_not.2 rfl)
  · rw [h]; exact iff_of_true rfl hd.symm

theorem flip_q {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') (hne : ¬ FixesBaseFieldPointwise (B := B) γ)
    {i : Fin D.r} {n : ℕ} (hov : PlaceLiesAbove w (D.q i n)) :
    (∃ i' n', PlaceLiesAbove w' (D.qt i' n')) ↔ ¬ ∃ i' n', PlaceLiesAbove w (D.qt i' n') := by
  have hFk : D.F ≤ B.E ⊔ D.F := le_sup_right
  have hF : dn D.hFK w = (D.q i n).asIdeal := ((ov_iff_asIdeal_eq_dn D.hFK _ _).1 hov).symm
  have hS : ∀ u : RamanujanSelberg.Pl D.K, dn D.hFK u = (D.q i n).asIdeal →
      ((∃ i' n', PlaceLiesAbove u (D.qt i' n')) ↔ (D.qt i n).asIdeal = dn E_sup_F_le_K u) := by
    intro u hu
    refine ⟨fun ⟨i', n', h⟩ => ?_, fun h => ⟨i, n, (ov_iff_asIdeal_eq_dn E_sup_F_le_K u _).2 h⟩⟩
    have h' := (ov_iff_asIdeal_eq_dn E_sup_F_le_K u _).1 h
    have hq : D.q i' n' = D.q i n := HeightOneSpectrum.ext (by
      ext x
      rw [← hu, mem_asIdeal_iff_incl_mem_of_liesOver hFk (D.hqt i' n') x, h', dn, dn, Ideal.mem_comap, Ideal.mem_comap]
      rfl)
    obtain ⟨rfl, rfl⟩ : i' = i ∧ n' = n := by simpa using D.hq (a₁ := (i', n')) (a₂ := (i, n)) hq
    exact h'
  obtain ⟨P, hP, hPw⟩ := exists_over w
  have : FiniteDimensional ℚ ↥(B.E ⊔ D.F) := inferInstance
  have : NumberField ↥(B.E ⊔ D.F) := {}
  obtain ⟨Q, hQ, hQt⟩ := exists_over (D.qt i n)
  have hPF : P.under (𝓞 D.F) = (D.q i n).asIdeal := by rw [under_dn D.hFK hPw, hF]
  have hQF : P.under (𝓞 D.F) = Q.under (𝓞 D.F) := by
    rw [hPF]
    ext x
    rw [mem_asIdeal_iff_incl_mem_of_liesOver hFk (D.hqt i n) x, ← hQt, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
      show algebraMap (𝓞 ↥(B.E ⊔ D.F)) Zb (incl hFk x) = algebraMap (𝓞 D.F) Zb x from RingOfIntegers.ext rfl]
  have htwo : (D.qt i n).asIdeal = dn E_sup_F_le_K w ∨ (D.qt i n).asIdeal = dn E_sup_F_le_K w' := by
    rw [← hQt, ← under_dn E_sup_F_le_K hPw, ← under_dn E_sup_F_le_K (rel_smul hr hPw)]
    exact two (fun g hg ht => triv_sup ht (mem_gal.1 hg)) hγ.1 hne P Q hQF
  have hd : dn E_sup_F_le_K w ≠ dn E_sup_F_le_K w' := fun h => by
    rw [← under_dn E_sup_F_le_K hPw, ← under_dn E_sup_F_le_K (rel_smul hr hPw)] at h
    obtain ⟨g, hg, e⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F (B.E ⊔ D.F) (γ • P) P h.symm
    have hgE : FixesBaseFieldPointwise (B := B) g := fun x hx => mem_gal.1 hg x (le_sup_left (b := D.F) hx)
    have hgF : g ∈ DworkFamily.St.Gal D.F := mem_gal.2 fun x hx => mem_gal.1 hg x (hFk hx)
    have hD : g * γ ∈ DworkFamily.St.DecompositionGroupAt P := by
      show (g * γ) • P = P
      rw [mul_smul]; exact e.symm
    have hK := D.q_splitsCompletely i n P hP hPF ⟨hD, mul_mem hgF hγ.1⟩
    refine hne fun x hx => ?_
    have h1 : g (γ x) = x := mem_gal.1 hK x (D.hEK hx)
    have h2 : g x = x := hgE x hx
    exact g.injective (h1.trans h2.symm)
  rw [hS w' ((dnF hr).trans hF), hS w hF]
  rcases htwo with h | h
  · rw [h]; exact iff_of_false hd (not_not.2 rfl)
  · rw [h]; exact iff_of_true rfl hd.symm

theorem str_flip {hγ : GalK D γ} {w w' : RamanujanSelberg.Pl D.K} (hr : Rel hγ w w') (hne : ¬ FixesBaseFieldPointwise (B := B) γ) {n : ℕ}
    (hw : D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : Str D w' ↔ ¬ Str D w := by
  rcases hw with h | h
  · simp only [Str, if_pos (p_mem h), if_pos ((rel_p hr).2 (p_mem h))]
    exact flip_p hr hne (p_mem h)
  · have hp := p_not_mem h
    simp only [Str, if_neg hp, if_neg (fun h' => hp ((rel_p hr).1 h'))]
    obtain ⟨v, hv, hov⟩ := h
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split at hv
    · exact hv.elim
    · obtain ⟨i, rfl⟩ := hv
      exact flip_q hr hne hov

end ArtinGaloisProofs.LevelGaloisStability
