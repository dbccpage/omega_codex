import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace FillerWeightsOnCMType
open PolarisedDeformation.mh1
variable {l m : ℕ} [Fact l.Prime]

lemma red_c1_eq {a b : G → (Ol l)ˣ} {g : G} (h : Units.map (residue (Ol l)).toMonoidHom (a g) = 1)
    (h' : Units.map (residue (Ol l)).toMonoidHom (b g) = 1) : red (c1 a) g = red (c1 b) g := by
  rw [reduction_diagonal, reduction_diagonal, TensorProductLifting.diagonalCharacters_eq_iff]
  intro _
  rw [h, h']

lemma fieldCondition_of_le_of_split {K K₁ : Fld} {Z : Set (Ideal Zb)} (d : IsSplitPlaceSetAwayFromEll l K Z) (le : K ≤ K₁) (sZ : ∀ P ∈ Z, Spl K₁ P) :
    IsSplitPlaceSetAwayFromEll l K₁ Z :=
  ⟨d.max, sZ, d.ne, d.fin, fun P h g hg => d.inv P h g (Gal_anti (hu.totally_real_subfield_mono le) hg)⟩

def ph (π π' : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m * m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    ((Equiv.prodCongr π π'.symm).trans finProdFinEquiv))

lemma fst_finProdFinEquiv_symm_ph (π π' : Equiv.Perm (Fin m)) (u : Fin (m * m)) :
    (finProdFinEquiv.symm (ph π π' u)).1 = π (finProdFinEquiv.symm u).2 := by
  simp [ph, Equiv.prodCongr]

lemma snd_finProdFinEquiv_symm_ph (π π' : Equiv.Perm (Fin m)) (u : Fin (m * m)) :
    π' (finProdFinEquiv.symm (ph π π' u)).2 = (finProdFinEquiv.symm u).1 := by
  simp [ph, Equiv.prodCongr]

end FillerWeightsOnCMType

open PolarisedDeformation.b2 PolarisedDeformation.mh1

theorem FillerWeightsOnCMType.harrisFillerPairAnyWeight_of_FillW_inducedPair (hFl : PolarisedDeformation.K.Fl) (hSim : PolarisedDeformation.K.Sim) (hF : ExistsAuxiliaryInducedCharacter) (hA : AutomorphyLifting.T.AdequateTensorInduced) (hIm : PolarisedDeformation.H.ImUp) : HarrisFillerPairAnyWeight := by
  intro l m e' _ hB Φ Z K ι rB om dvZ cm lm wB fdK rr cb bg
  have lp : l.Prime := Fact.out
  have fK : FiniteDimensional ℚ K := fdK.1.fd
  have : NumberField K := nf K
  choose Xf fXf gXf KXf kf cf up using fun b => hIm l m K (rB b) fdK (rr b)
  obtain ⟨X, hX⟩ : ∃ X, X = Xf false ⊔ Xf true := ⟨_, rfl⟩
  have fX : FiniteDimensional ℚ X := hX ▸ fd_sup (fXf false) (fXf true)
  have gX : GalOver ⊥ X := hX ▸ galOver_sup₃ (gXf false) (gXf true)
  have hle : ∀ b, Xf b ≤ X := fun b => by
    cases b
    · exact hX ▸ le_sup_left
    · exact hX ▸ le_sup_right
  have KX : K ≤ X := (KXf false).trans (hle false)
  have kill : ∀ b, ∀ g ∈ Gal X, red (rB b) g = 1 := fun b g hg => kf b g (Gal_anti (hle b) hg)
  have cX : cyc l ≤ X := (cf false).trans (hle false)
  choose N fN _ leN pN using fun b => exists_connects_crystalline_diagonal hFl fK (rr b) fun P h h' => (cb b P h h').1
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' (fd_sup (fd_sup (fN false) (fN true)) fX)
  have gX' : GalOver (kp K) X := ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨K₁, t1, f1, dj1, sZ, sL⟩ := enlarge2 hFl fdK fX gX' f0 n0 dvZ
  have le1 := le_of_fieldTower₃ t1
  have fK₁ : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lN : ∀ b, N b ≤ N₀ := fun b => by
    cases b
    · exact le_sup_left.trans (le_sup_left.trans l0)
    · exact le_sup_right.trans (le_sup_left.trans l0)
  have subN : ∀ b Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal (N b) := fun b Q h h' =>
    (sL Q h h').2.trans (Gal_anti (lN b))
  have subX : ∀ Q, Q.IsMaximal → (l : Zb) ∈ Q → loc K₁ Q ≤ Gal X := fun Q h h' =>
    (sL Q h h').2.trans (Gal_anti (le_sup_right.trans l0))
  have ch : ∀ (b : Bool) (Q : Ideal Zb), ∃ (χ : Fin m → G → (Ol l)ˣ) (a : Fin m → (Qb →+* Ql l) → ℤ),
      (Q.IsMaximal ∧ (l : Zb) ∈ Q) → IsRep (loc K₁ Q) (TensorProductLifting.dg χ) ∧
      PadicHodge.D.cris m l K₁ Q (TensorProductLifting.dg χ) ∧ simB PadicHodge.D m l K₁ Q (rB b) (TensorProductLifting.dg χ) ∧
      (∀ g ∈ loc K₁ Q, red (TensorProductLifting.dg χ) g = 1) ∧
      (∀ i, IsRep (loc K₁ Q) (c1 (χ i)) ∧ PadicHodge.D.cris 1 l K₁ Q (c1 (χ i)) ∧
        PadicHodge.D.dR 1 l K₁ Q (c1 (χ i)) fun τ => {a i τ}) ∧
      ∀ τ, Induces τ Q → (Finset.univ.val.map fun i => a i τ) = hB b τ := fun b Q => by
    by_cases h : Q.IsMaximal ∧ (l : Zb) ∈ Q
    · obtain ⟨χ, a, p⟩ := CMTypeCharacterWeights₃.chars hSim le1 fK fK₁ (fN b) h.1 h.2 (pN b Q h.1 h.2) (subN b Q h.1 h.2) (rr b)
        (cb b Q h.1 h.2).2 fun g hg => kill b g (subX Q h.1 h.2 hg)
      exact ⟨χ, a, fun _ => p⟩
    · exact ⟨fun _ _ => 1, fun _ _ => 0, fun z => (h z).elim⟩
  choose x a hx using ch
  have cm1 : IsPlaceCMType l K₁ Φ := CMTypeCharacterWeights₃.isPlaceCMType_extension cm fdK f1 le1
  obtain ⟨T, rT, tT₀, cT₀⟩ := reps_of hFl f1.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ P ∈ Φ})
    (B := {l}) fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  have tT : ∀ Q ∈ T, Q.IsMaximal ∧ (l : Zb) ∈ Q := fun Q h => ⟨(tT₀ Q h).1, (tT₀ Q h).2.1⟩
  have tΦ : ∀ Q ∈ T, Q ∈ Φ := fun Q h => (tT₀ Q h).2.2
  have cT : ∀ P : Ideal Zb, (P.IsMaximal ∧ (l : Zb) ∈ P) → ¬ GreenbergWilesCohomology.Out (kp K₁) T P := fun P h =>
    CMTypeCharacterWeights₃.cov_of f1 cm1 cT₀ P h.1 h.2
  have hout : ∀ Q : Ideal Zb, Q.IsMaximal → ((l : Zb) ∈ Q ↔ ¬ GreenbergWilesCohomology.Out (kp K₁) T Q) := fun Q hm' =>
    ⟨fun h => cT Q ⟨hm', h⟩, fun h => by
      obtain ⟨Q', hQ', g, -, rfl⟩ := not_out h
      exact nat_mem_smul.2 (tT Q' hQ').2⟩
  obtain ⟨L, M, _, σ, θ, W, χ, tL, -, dj2, dj3, har, hZ, -, hW1, hred, hb⟩ :=
    hF l m e' true K₁ (X ⊔ K₁) ι Z T
      (fun b τ => (hB b τ).map (· + sw Φ τ 0 (2 * e' - (m - 1 : ℕ))))
      (fun b Q j τ => a b Q j τ) (fun b Q j g => x b Q j g) om
      (FillerWeightsOnCMType.fieldCondition_of_le_of_split dvZ le1 fun P h => (sZ P h).1)
      (fun b => FillerWeightsOnCMType.WOk_map_add_sw cm1 (FillerWeightsOnCMType.isConjugateSymmetricWeights_of_le (wB b) fdK f1 le1)) lm f1 (fd_sup fX inferInstance)
      (galOver_sup f1.1 rfl gX (inf_le_left.trans le_sup_right))
      rT hout (fun Q h => (sL Q (tT Q h).1 (tT Q h).2).1)
      (fun b Q h τ hτ => by
        rw [(hx b Q (tT Q h)).2.2.2.2.2 τ hτ, FillerWeightsOnCMType.cmTypeSwitch_eq_ite hτ, if_pos (tΦ Q h)]
        simp)
      (fun b Q h j => by
        obtain ⟨-, -, -, rd, ci, -⟩ := hx b Q (tT Q h)
        obtain ⟨-, -, -, rd', -, -⟩ := hx true Q (tT Q h)
        obtain ⟨c1, c2, c3⟩ := ci j
        refine ⟨c1, c2, c3, fun g hg => ?_⟩
        have hg' : g ∈ loc K₁ Q := ⟨Ine_le_Dec Q hg.1, hg.2⟩
        exact FillerWeightsOnCMType.red_c1_eq (red_char (rd g hg') _) (red_char (rd' g hg') _))
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have le2 := le_of_fieldTower₃ tL
  have leL := le1.trans le2
  have leM : K ≤ M := leL.trans har.le
  have djL : LinearlyDisjointFromGalois K L X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  have djM : LinearlyDisjointFromGalois K M X := disj_trans dj1 (disj_mono dj3 le_sup_left)
  obtain ⟨T₁, r₁, t₁, c₁⟩ := reps_of hFl har.fdL.1.tr.1
    (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2.1⟩
  refine ⟨L, M, ‹_›, σ, θ, W, χ, T₁, t1.trans tL, disj_mono djL cX, har,
    fun P h => ⟨fun g hg => (hZ P h).1 ⟨hg.1, ?_⟩, (hZ P h).2⟩, hred,
    fun b => ⟨(hb b).1, TensorBigImage.irr_mono inf_le_left ((up b X M (hle b) leM djM).2.2 (bg b).1), fun b' => ?_⟩,
    r₁, fun P h => (t₁ P h).2.1, ?_, fun P h h' => spl_mono f1.1 har.fdL.1 le2 (sL P h h').1, ?_⟩
  · have : g ∈ loc K₁ P := by
      rw [(sZ P h).2]
      exact ⟨Ine_le_Dec P hg.1, hg.2⟩
    exact this.2
  · obtain ⟨e, -, i⟩ := up b X L (hle b) leL djL
    exact TensorBigImage.big_reduction_tensor hA om om fK (rr b) (hb b').1.rep leL
      (cX.trans le_sup_left) (fun g hg => kill b g (Gal_anti le_sup_left hg)) (bg b) e (i (bg b).1)
      (hb b').2.1 (hb b').2.2.1
  · intro P hm hl
    obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out (cT P ⟨hm, hl⟩)
    by_cases hgK : g ∈ Gal K₁
    · obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ ⟨hm, hl, Q, hQ, g, hgK, rfl⟩)
      exact ⟨P', h', t, ht, e⟩
    · obtain ⟨c, hc⟩ := mh1.exists_conj
      have cL : c ∈ Gal (kp L) := kb.conj_mem hc
      have cg : c * g ∈ Gal K₁ := f1.1.two c (kb.conj_mem hc) g hg (f1.1.cx c hc) hgK
      have hS : (c * g) • Q ∈ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∃ Q ∈ T, ∃ s ∈ Gal K₁, P = s • Q} :=
        ⟨smul_max _ (tT Q hQ).1, nat_mem_smul.2 (tT Q hQ).2, Q, hQ, _, cg, rfl⟩
      obtain ⟨P', h', t, ht, e⟩ := not_out (c₁ _ hS)
      refine ⟨P', h', c⁻¹ * t, mul_mem (inv_mem cL) ht, ?_⟩
      rw [mul_smul, ← e, ← mul_smul]
      simp
  · intro Q₁ hQ₁
    obtain ⟨mQ, lQ, Q, hQ, s, hs, rfl⟩ := t₁ Q₁ hQ₁
    obtain ⟨mQ₀, lQ₀⟩ := tT Q hQ
    obtain ⟨α, π₁, d1, e1⟩ := (hb true).2.2.2 Q hQ s hs
    obtain ⟨α', π₂, d2, e2⟩ := (hb false).2.2.2 Q hQ s hs
    obtain ⟨r0, c0, s0, rd0, -, -⟩ := hx false Q ⟨mQ₀, lQ₀⟩
    obtain ⟨r1, c1, s1, rd1, -, -⟩ := hx true Q ⟨mQ₀, lQ₀⟩
    obtain ⟨sa, ca, ra'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr false) r0 c0 s0 rd0
    obtain ⟨sb, -, rb'⟩ := sim_conj le1 le2 fK₁ fLd mQ₀ lQ₀ hs (rr true) r1 c1 s1 rd1
    have iL : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsRep (loc L (s • Q)) ρ := fun h =>
      h.mono (loc_le.trans (Gal_anti leL))
    refine sim_at1 hSim ⟨fLd, mQ, lQ⟩ (iL (rr false)) (iL (rr true)) ((hb true).1.rep.mono loc_le)
      ((hb false).1.rep.mono loc_le) sa sb ca ((hb true).1.ell _ mQ lQ).2.1 ((hb false).1.ell _ mQ lQ).2.1
      d1 d2 (hW1 rfl _ mQ lQ true) (hW1 rfl _ mQ lQ false) ra' rb' (FillerWeightsOnCMType.ph π₁ π₂) fun u g hg => ?_
    rw [e1 _ g hg, e2 _ g hg, FillerWeightsOnCMType.fst_finProdFinEquiv_symm_ph, FillerWeightsOnCMType.snd_finProdFinEquiv_symm_ph]
    exact mul_comm _ _

end AutomorphyLifting.X
