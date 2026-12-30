import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CompositionWithNorm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)

theorem conj_conj {L : Type} [Field L] (τ : L →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by
  ext x; simp

theorem typeOf (hCP : CenParC) {K : Type} [Field K] [NumberField K] {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c)
    {χ : RamanujanSelberg.G K 1 → ℂ} (hcs : ∀ ψ ∈ SatakeSpan χ, Cen ψ c) {w : InfinitePlace K} {hw : w.IsComplex} {Q : Multiset (ℤ × ℂ)}
    (hQ : HasComplexLocalParameter w hw χ Q) : ∃ q : ℤ × ℂ, Q = {q} ∧ ∀ z, (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC q.1 q.2 z := by
  obtain ⟨q, rfl⟩ := complexParameter_eq_singleton hQ
  exact ⟨q, rfl, fun z => by simpa using hCP K 1 χ c one_pos hk hcs w hw {q} hQ z⟩

section
variable {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] {h : K ≤ K'}

theorem embeddingParameter_comp_norm (hCP : CenParC) (hP1 : HeckeCharComplexParameter) {N : (RamanujanSelberg.Ad K')ˣ →* (RamanujanSelberg.Ad K)ˣ}
    (hinf : ∀ (w : InfinitePlace K) (hw : w.IsComplex) (w' : InfinitePlace K') (hw' : w'.IsComplex) (z : ℂˣ),
      (ArtinGalois.Fam.rs h w'.embedding = w.embedding → N (uC w' hw' z) = uC w hw z) ∧
      (ArtinGalois.Fam.rs h w'.embedding = ComplexEmbedding.conjugate w.embedding →
        N (uC w' hw' z) = uC w hw (Units.map (starRingEnd ℂ).toMonoidHom z)))
    {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) {χ : RamanujanSelberg.G K 1 → ℂ} (hcs : ∀ ψ ∈ SatakeSpan χ, Cen ψ c) (hk' : IsUnitaryHeckeCharacter₆ (c.comp N))
    (e' : K' →+* ℂ) (P : Multiset (ℤ × ℂ)) (hP : ArtinGalois.Fam.HasEmbeddingParameter (ArtinGalois.Fam.rs h e') χ P) :
    ArtinGalois.Fam.HasEmbeddingParameter e' (toG (c.comp N)) P := by
  intro w' hw'
  set σ := ArtinGalois.Fam.rs h e' with hσdef
  let w := InfinitePlace.mk σ
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  have hemb := InfinitePlace.embedding_mk_eq σ
  have hPw := hP w hw
  have hrs : ∀ τ : K' →+* ℂ, ArtinGalois.Fam.rs h (ComplexEmbedding.conjugate τ) =
      ComplexEmbedding.conjugate (ArtinGalois.Fam.rs h τ) := fun τ => rfl
  have A : ArtinGalois.Fam.rs h w'.embedding = w.embedding → ∀ q : ℤ × ℂ, (∀ z, (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC q.1 q.2 z) →
      HasComplexLocalParameter w' hw' (toG (c.comp N)) {q} := fun hs q hq =>
    hP1 K' (c.comp N) w' hw' q.1 q.2 hk' fun z => by rw [MonoidHom.comp_apply, (hinf w hw w' hw' z).1 hs]; exact hq z
  have B : ArtinGalois.Fam.rs h w'.embedding = ComplexEmbedding.conjugate w.embedding → ∀ q : ℤ × ℂ,
      (∀ z, (c (uC w hw z) : ℂ) = AutomorphicRepresentationsGL.chC q.1 q.2 z) → HasComplexLocalParameter w' hw' (toG (c.comp N)) {(-q.1, q.2)} := fun hs q hq =>
    hP1 K' (c.comp N) w' hw' (-q.1) q.2 hk' fun z => by
      rw [MonoidHom.comp_apply, (hinf w hw w' hw' z).2 hs, hq, complexCharacter_conj₂]
  have flip2 : ∀ Q : Multiset (ℤ × ℂ), (Q.map fun x => (-x.1, x.2)).map (fun x => (-x.1, x.2)) = Q := fun Q => by
    rw [Multiset.map_map]; simp
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have hσ : ArtinGalois.Fam.rs h w'.embedding = σ := by rw [hσdef, he]
    rcases hemb with hm | hm
    · obtain ⟨q, rfl, hq⟩ := typeOf hCP hk hcs (hPw.1 hm.symm)
      exact A (hσ.trans hm.symm) q hq
    · have hσ' : σ = ComplexEmbedding.conjugate w.embedding := by
        rw [hm, conj_conj]
      obtain ⟨q, hQ, hq⟩ := typeOf hCP hk hcs (hPw.2 hσ')
      have e1 : P = {(-q.1, q.2)} := by rw [← flip2 P, hQ]; simp
      rw [e1]; exact B (hσ.trans hσ') q hq
  · have hσ : ArtinGalois.Fam.rs h w'.embedding = ComplexEmbedding.conjugate σ := by
      rw [hσdef, he, hrs, conj_conj]
    rcases hemb with hm | hm
    · obtain ⟨q, rfl, hq⟩ := typeOf hCP hk hcs (hPw.1 hm.symm)
      rw [Multiset.map_singleton]
      exact B (by rw [hσ, ← hm]) q hq
    · obtain ⟨q, hQ, hq⟩ := typeOf hCP hk hcs (hPw.2 (by rw [hm, conj_conj]))
      rw [hQ]; exact A (by rw [hσ, ← hm]) q hq
end

section
variable {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] {h : K ≤ K'}

theorem finiteParameter_comp_norm (hLLC : LocalCorrespondence.LLC) {N : (RamanujanSelberg.Ad K')ˣ →* (RamanujanSelberg.Ad K)ˣ}
    (hloc : ∀ (v : RamanujanSelberg.Pl K) (v' : RamanujanSelberg.Pl K') (e : LocalCorrespondence.Ext (lf v) (lf v')), ArtinGalois.Fam.EOv h e →
      ∀ (b : (v'.adicCompletion K')ˣ) (a : (v.adicCompletion K)ˣ), (a : v.adicCompletion K) = e.nm b →
        N (uF v' b) = uF v a)
    {c : (RamanujanSelberg.Ad K)ˣ →* Circle} {χ : RamanujanSelberg.G K 1 → ℂ} (hcs : ∀ ψ ∈ SatakeSpan χ, Cen ψ c) (hk' : IsUnitaryHeckeCharacter₆ (c.comp N))
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'}
    (e : LocalCorrespondence.Ext (lf w) (lf w')) (he : ArtinGalois.Fam.EOv h e) {V : LocalCorrespondence.WD (lf w) 1} {V' : LocalCorrespondence.WD (lf w') 1}
    (hV : HasFiniteLocalParameter r w χ V) (hR : LocalCorrespondence.WD.IsRes e V V') : HasFiniteLocalParameter r w' (toG (c.comp N)) V' := by
  obtain ⟨σ, hl, hiso⟩ := hV
  obtain ⟨hcc, -⟩ := loc_cc hcs hl
  obtain ⟨X0, -, hXρ⟩ := hR
  have hnat := ((hLLC.2.2.2.2.2.2 ar ε r hL).2 (lf w) (lf w') e).1
  refine ⟨chRep (om (c.comp N) w') (isOpen_ker_localCharacter hk' w'), localComponent_characterForm hk' w' _, 1, ?_, fun u' => ?_⟩
  · rw [weilDeligne_rank_one_monodromy_eq_zero, weilDeligne_rank_one_monodromy_eq_zero]; simp
  · simp only [Units.val_one, mul_one, one_mul]
    apply matrix_fin_one_eq_of_det_eq
    obtain ⟨u, hu, -⟩ := hLLC.2.1.2.1 (lf w) (lf w') e u'
    rw [det_conj X0 (hXρ u' u hu), det_iso hiso u, hL.2.2.cc _ 1 σ _ hcc u,
      hL.2.2.cc _ 1 _ _ (chRep_cc _ _) u', localCharacter_val₃, localCharacter_val₃, MonoidHom.comp_apply, hloc w w' e he _ _ (hnat u' u hu)]
end
end ArtinGaloisProofs.F8B_hk2
