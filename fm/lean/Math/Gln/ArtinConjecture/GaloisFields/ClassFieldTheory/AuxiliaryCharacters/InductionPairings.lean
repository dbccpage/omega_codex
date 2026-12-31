import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.DegreeOnePlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.BaseChangeFibres (HasPowerSaving pair_symm pair_left pair_right pair_sum hasPowerSaving_formDatum hasPowerSaving_res hasPowerSaving_ind hasPowerSaving_sum conv_form)

section adj
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem conv_ind {b : Dat K} (hb : Conv b) : Conv (ind F b) := ((adj_holds F K).2.1 b 1 hb one_pos).1

theorem pair_adj' {b : Dat K} {a : Dat F} {c : ℂ} (hb : Conv b) (ha : Conv a) (h : Pair b (res K a) c) :
    Pair (ind F b) a c := by
  refine ⟨conv_ind hb, ha, h.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ArtinGaloisProofs.e_adj.ind_Z hb ha (by simpa using Set.mem_Ioi.1 hx)]

theorem res_form (hM : Main) (hk : HeckeCharacterRankOneForm) (χ : RamanujanSelberg.Form F) (hn : χ.n = 1) :
    ∃ g : RamanujanSelberg.Form K, g.n = 1 ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (res K (cuspFormDatum χ)) := by
  obtain ⟨g, hwb, -⟩ := hM.norm F K χ hn (ArtinGaloisProofs.e_r1.sph_one hk χ hn)
  have hgn : g.n = 1 := by
    have h0 : (single g).rank = χ.n := hwb.2.2.1
    change ∑ _i : Fin 1, g.n = χ.n at h0
    simp at h0
    rw [h0, hn]
  have hs : Sph g.φ := ArtinGaloisProofs.e_r1.sph_one hk g hgn
  have h1 := ((ArtinGalois.Pair.weakTransferIffDataEq_holds F K).2.1 χ (single g) (ArtinGaloisProofs.e_r1.sph_one hk χ hn) ⟨fun _ => rfl, fun _ => hs⟩).1 hwb
  rw [ArtinGaloisProofs.e_r1.isobaric_data_single] at h1
  exact ⟨g, hgn, h1⟩
end adj

section pi
variable {F M M' : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field M'] [NumberField M']
  [Algebra F M] [Algebra F M']

theorem pair_ind (hM : Main) (hB : Base) (D : Dec F M M') (g : RamanujanSelberg.Form M) (g' : RamanujanSelberg.Form M')
    (hg : g.n = 1) (hg' : g'.n = 1) (P : Fin D.r → Prop)
    (hP : ∀ i, letI := D.nf i; letI := D.a₁ i; letI := D.a₂ i; ∀ h h' : RamanujanSelberg.Form (D.M i), h.n = 1 → h'.n = 1 →
      EqAtAlmostAllPlaces (cuspFormDatum h) (res (D.M i) (cuspFormDatum g)) → EqAtAlmostAllPlaces (cuspFormDatum h') (res (D.M i) (cuspFormDatum g')) → (ArtinGalois.Pair.Near h h' ↔ P i)) :
    Pair (ind F (cuspFormDatum g')) (ind F (cuspFormDatum g)) (∑ i, if P i then (1 : ℂ) else 0) := by
  have hk := hB.hk
  have hl := hM.lrs
  have ho := hM.orth
  have sg := ArtinGaloisProofs.e_r1.sph_one hk g hg
  have sg' := ArtinGaloisProofs.e_r1.sph_one hk g' hg'
  have cg := conv_form ho sg
  have cg' := conv_form ho sg'
  have Gg := hasPowerSaving_formDatum hl g sg
  have Gg' := hasPowerSaving_formDatum hl g' sg'
  let a : Fin D.r → Dat M' := fun i => letI := D.nf i; letI := D.a₁ i; letI := D.a₂ i; ind M' (res (D.M i) (cuspFormDatum g))
  have comp : ∀ i, Pair (a i) (cuspFormDatum g') (if P i then 1 else 0) := by
    intro i
    letI := D.nf i; letI := D.a₁ i; letI := D.a₂ i
    obtain ⟨h, hn, hh⟩ := res_form (K := D.M i) hM hk g hg
    obtain ⟨h', hn', hh'⟩ := res_form (K := D.M i) hM hk g' hg'
    have sh := ArtinGaloisProofs.e_r1.sph_one hk h hn
    have sh' := ArtinGaloisProofs.e_r1.sph_one hk h' hn'
    have base := (ho (D.M i) h h' sh sh').2
    have hPi := hP i h h' hn hn' hh hh'
    have base' : Pair (cuspFormDatum h) (cuspFormDatum h') (if P i then 1 else 0) := by simpa only [hPi] using base
    have p1 := pair_left base' hh (hasPowerSaving_formDatum hl h sh) (hasPowerSaving_res Gg) (hasPowerSaving_formDatum hl h' sh')
    have p2 := pair_right p1 hh' (hasPowerSaving_res Gg) (hasPowerSaving_formDatum hl h' sh') (hasPowerSaving_res Gg')
    exact pair_adj' (ArtinGaloisProofs.e_adj.res_conv cg) cg' p2
  have ca : ∀ i, Conv (a i) := fun i => by
    letI := D.nf i; letI := D.a₁ i; letI := D.a₂ i
    exact conv_ind (ArtinGaloisProofs.e_adj.res_conv cg)
  have Ga : ∀ i, HasPowerSaving (a i) := fun i => by
    letI := D.nf i; letI := D.a₁ i; letI := D.a₂ i
    exact hasPowerSaving_ind (hasPowerSaving_res Gg)
  have hsum := pair_sum ca cg' comp
  have hmk := (hB.mackey F M M').2 D (cuspFormDatum g)
  have hmk' : EqAtAlmostAllPlaces (fun v m => ∑ i, a i v m) (res M' (ind F (cuspFormDatum g))) := by
    filter_upwards [hmk] with v hv m hm
    rw [hv m hm, Finset.sum_apply, Finset.sum_apply]
  have h3 := pair_left hsum hmk' (hasPowerSaving_sum Ga) (hasPowerSaving_res (hasPowerSaving_ind Gg)) Gg'
  have h5 := pair_adj' cg' (conv_ind cg) (pair_symm h3)
  convert h5 using 1
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp
end pi

section diag
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def A1 (D : Dec F K K) (i : Fin D.r) : K →+* D.M i := @algebraMap K (D.M i) _ _ (D.a₁ i)
def A2 (D : Dec F K K) (i : Fin D.r) : K →+* D.M i := @algebraMap K (D.M i) _ _ (D.a₂ i)

theorem exists_diag (D : Dec F K K) : ∃ c₀, A1 D c₀ = A2 D c₀ ∧ Function.Bijective (A1 D c₀) ∧
    ∀ c, A1 D c = A2 D c → c = c₀ := by
  obtain ⟨⟨c₀, π⟩, ⟨h1, h2⟩, -⟩ := D.univ K (RingHom.id K) (RingHom.id K) rfl
  have hA : A1 D c₀ = A2 D c₀ := by
    refine RingHom.ext fun x => ?_
    apply π.injective
    exact (RingHom.congr_fun h1 x).trans (RingHom.congr_fun h2 x).symm
  have hb : Function.Bijective (A1 D c₀) := by
    refine ⟨(A1 D c₀).injective, fun y => ⟨π y, π.injective ?_⟩⟩
    exact RingHom.congr_fun h1 (π y)
  refine ⟨c₀, hA, hb, fun c hc => ?_⟩
  obtain ⟨p, -, hu⟩ := D.univ (D.M c) (A1 D c) (A1 D c) rfl
  have e1 := hu ⟨c, RingHom.id _⟩ ⟨RingHom.ext fun x => rfl, RingHom.ext fun x => (RingHom.congr_fun hc x).symm⟩
  have e2 := hu ⟨c₀, (A1 D c).comp π⟩ ⟨RingHom.ext fun x => congrArg (A1 D c) (RingHom.congr_fun h1 x),
    RingHom.ext fun x => congrArg (A1 D c) (RingHom.congr_fun h2 x)⟩
  exact congrArg Sigma.fst (e1.trans e2.symm)

theorem diag_of_place (hM : Main) {M : Type} [Field M] [NumberField M] (a₁ a₂ : K →+* M)
    (hc : ∀ x : F, a₁ (algebraMap F K x) = a₂ (algebraMap F K x)) (w : RamanujanSelberg.Pl K) (Q : RamanujanSelberg.Pl M)
    (hw : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hw' : w.asIdeal.inertiaDeg (𝓞 F) = 1)
    (h₁ : (letI := a₁.toAlgebra; Q.under (𝓞 K)) = w) (h₂ : (letI := a₂.toAlgebra; Q.under (𝓞 K)) = w) :
    a₁ = a₂ := by
  have hD := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc F K w
  obtain ⟨e₀, ho₀⟩ := hD.1
  have hd0 : e₀.deg = 1 := by rw [(hD.2 e₀ ho₀).1, hw, hw']
  have hs0 := ext_surj e₀ hd0
  have get : ∀ a : K →+* M, (letI := a.toAlgebra; Q.under (𝓞 K)) = w →
      ∃ e : LocalCorrespondence.Ext (lf w) (lf Q), ∀ x : K, e.f (algebraMap K (lf w).K x) = algebraMap M (lf Q).K (a x) := by
    intro a ha
    letI := a.toAlgebra
    obtain ⟨e, he⟩ := (ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc K M Q).1
    have key : ∃ e : LocalCorrespondence.Ext (lf (Q.under (𝓞 K))) (lf Q),
        ∀ x : K, e.f (algebraMap K (lf (Q.under (𝓞 K))).K x) = algebraMap M (lf Q).K (a x) := ⟨e, he⟩
    rw [ha] at key
    exact key
  obtain ⟨e₁, o₁⟩ := get a₁ h₁
  obtain ⟨e₂, o₂⟩ := get a₂ h₂
  have hd := HeightOneSpectrum.denseRange_algebraMap (K := F) (v := w.under (𝓞 F))
  have heq : (⇑e₁.f ∘ ⇑e₀.f) = (⇑e₂.f ∘ ⇑e₀.f) := by
    refine hd.equalizer (e₁.cont.comp e₀.cont) (e₂.cont.comp e₀.cont) ?_
    funext t
    simp only [Function.comp_apply]
    have h0 := ho₀ t
    rw [h0, o₁, o₂, hc]
  refine RingHom.ext fun x => ?_
  apply (algebraMap M (lf Q).K).injective
  obtain ⟨y, hy⟩ := hs0 (algebraMap K (lf w).K x)
  rw [← o₁, ← o₂, ← hy]
  exact congrFun heq y
end diag

end ArtinGaloisProofs.e_chars
