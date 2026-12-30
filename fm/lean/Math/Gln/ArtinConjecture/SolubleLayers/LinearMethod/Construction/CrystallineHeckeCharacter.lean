import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField Filter Topology
noncomputable section
namespace ArtinSoluble.L.Construct
variable {p : ℕ} [hp : Fact p.Prime] {k k' : Fld} {ψ : CharactersWithLocalConditions.G → GL (Fin 1) (Ql p)}

variable (k ψ) in
structure AllCrys : Prop where
  mul : ∀ a ∈ Gal k, ∀ b ∈ Gal k, ψ (a * b) = ψ a * ψ b
  cont : ContinuousOn (fun g => (ψ g).val) (Gal k)
  crys : ∀ j P, PadicHodge.Ind j P → PadicHodge.Crys (PadicHodge.localGaloisComap j k P) fun s => ψ (PadicHodge.res j s)

variable (ψ) in
def wtOf (j : Qb →+* Ql p) : Ql p := P.wt (P.Slope.chr fun s => ψ (PadicHodge.res j s)) 1

theorem AllCrys.mono [NumberField k'] (h : AllCrys k ψ) (le : Gal k' ≤ Gal k) : AllCrys k' ψ :=
  ⟨fun a ha b hb => h.mul a (le ha) b (le hb), h.cont.mono le, fun j P hj =>
    (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) (H := PadicHodge.localGaloisComap j k P) ((PadicHodge.trans p).op P j k' hj inferInstance).1 (fun _ h => ⟨h.1, le h.2⟩)
      (X := 1) (by simp)).1 (h.crys j P hj)⟩

variable [NumberField k]

theorem norm_lAt (σ : k →+* Ql p) {y : IdeleGroup₄ k} (hy : y ∈ IdelesUnitOutside₂ ∅) : ‖(lAt σ y : Ql p)‖ = 1 := by
  obtain ⟨v, τ, h⟩ := exists_ellAdicCharacterLocal σ
  have : CompactSpace (CompletionUnits v) := isCompact_iff_compactSpace.1 (isCompact_completionUnits v)
  rw [h.lAt]
  exact P.Log.norm_char (G := CompletionUnits v) ⟨(Units.map τ.toMonoidHom).comp (CompletionUnits v).subtype,
    (Continuous.units_map τ.toMonoidHom h.1).comp continuous_subtype_val⟩ ⟨evI v y, mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 hy v id)⟩

attribute [local irreducible] PadicHodge.res weilReciprocityMap lAt atF WeilDeligneTheory.hecke AutomorphicRepresentationsGL.localIdeleEmbedding₂

omit [NumberField k] in
theorem AllCrys.chr (h : AllCrys k ψ) : AutomorphicRepresentationsGL.IsChr (Gal k) fun g => (ψ g).val 0 0 :=
  have one : ψ 1 = 1 := by simpa using h.mul 1 (one_mem _) 1 (one_mem _)
  ⟨fun a ha b hb => by simp [h.mul a ha b hb, Matrix.mul_apply], by simp [one], (continuous_apply_apply 0 0).comp_continuousOn h.cont⟩

theorem AllCrys.at_place {x : Pt} (h : AllCrys x.k ψ) (ι : Ql p ≃+* ℂ) {j : CharactersWithLocalConditions.Qb →+* Ql p} (hj : PadicHodge.Ind j x.P) {A a}
    (B : LocalCoefficients.Gal.HasBlk x j A a) (η : x.Kˣ →* ℂˣ) (cη : Continuous η)
    (e : ∀ w : x.W, (ψ w).val 0 0 = ι.symm (η (weilReciprocityMap x w)) * A (weilReciprocityMap x w)) :
    wtOf ψ j = -a ∧ ∀ w : x.W, w.1 ∈ Ine x.P → ι.symm (η (weilReciprocityMap x w)) = 1 := by
  have ch := h.chr
  have mem (w : x.W) : w.1 ∈ AutomorphyLiftingStatement.loc x.k x.P := (WeilDeligneTheory.weil.le x).2 w.2
  have : ∀ g ∈ Gal x.k, ∃ u : (Ol p)ˣ, ((u : Ol p) : Ql p) = (ψ g).val 0 0 := fun g hg => by
    have : CompactSpace (Gal x.k) := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed x.k).isCompact
    exact ⟨(((Units.coeHom _).comp (LocalCoefficients.Lift.uH ch)).codRestrict (Ol p) fun g =>
      (ArtinSoluble.P.Log.norm_char ⟨_, LocalCoefficients.Lift.continuous_uH ch⟩ g).le).toHomUnits ⟨g, hg⟩, rfl⟩
  choose! ν hν using this
  have n : TensorProductLifting.IsCh x.D ν := ⟨fun a ha b hb => Units.ext (Subtype.ext (by
    push_cast; rw [hν a ha.2, hν b hb.2, hν _ (mul_mem ha hb).2]; exact ch.1 a ha.2 b hb.2)),
    (ch.2.2.congr hν).mono fun _ h => h.2⟩
  have hl : (p : CharactersWithLocalConditions.Zb) ∈ x.P := (hj _).2 (by simpa using ArtinSoluble.P.Log.norm_p_lt)
  obtain ⟨wd, -, ht⟩ := LocalCoefficients.Gal.core hl hj B ι cη n fun w => (hν _ (mem w).2).trans (e w)
  have cr := h.crys j x.P hj
  have eq (s) (hs : s ∈ PadicHodge.localGaloisComap j x.k x.P) : (PadicHodge.localPullbackRep j (r1 ν) s).val 0 0 = (ψ (PadicHodge.res j s)).val 0 0 := hν _ hs.2
  refine ⟨ArtinSoluble.P.weight_eq_neg_of_hodgeTateWeight cr.1.1 (ArtinSoluble.P.Slope.isChar cr.1) (fun s hs => by rw [eq s hs, ArtinSoluble.P.Slope.val_chr]) ht, fun ⟨g, m⟩ hg => ?_⟩
  have cr' : PadicHodge.Crys (PadicHodge.localGaloisComap j x.k x.P) (PadicHodge.localPullbackRep j (r1 ν)) := (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws p) cr.1.1 le_rfl (X := 1) fun s hs => by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, eq s hs]; simp).1 cr
  obtain ⟨γ, rfl⟩ : g ∈ (PadicHodge.res j).range := ((PadicHodge.trans p).range _ j hj).ge (mem ⟨g, m⟩).1
  have h1 := ((PadicHodge.weilDeligneProperties_holds p).cris _ _ _ _ _ wd).2.1 (PadicHodge.semistable_of_crystalline cr') γ (mem ⟨_, m⟩) (((PadicHodge.trans p).ine _ j γ hj).1 hg)
  simp only [WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ m] at h1
  exact (LocalCoefficients.Gal.wdOf_val ι x _ cη ⟨_, m⟩).symm.trans (congrFun₂ h1 0 0)

theorem AllCrys.global (h : AllCrys k ψ) : ∃ (a : (k →+* Ql p) → ℤ) (μ : IdeleGroup₄ k →* (Ql p)ˣ),
    (∀ x, μ x = hecke k (LocalCoefficients.Lift.uH h.chr) x * ∏ σ, lAt σ x ^ a σ) ∧ (∀ᶠ x in 𝓝 1, μ x = 1) ∧
    ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ α : kˣ, (μ x : Ql p) ^ n = ∏ σ : k →+* Ql p, σ α ^ a σ ∧
      ∀ σ : k →+* Ql p, ‖σ α‖ = ‖(lAt σ x : Ql p)‖ ^ n := by
  have ch := h.chr
  have hc := LocalCoefficients.Lift.continuous_uH ch
  obtain ⟨a, c, c0, e1, e2⟩ := LocalCoefficients.Lift.alg_lc ClassFieldsTheory.classFieldTheory_of_reciprocity hc <| LocalCoefficients.Lift.HodgeTateCharacter.la ch ⟨ψ, fun _ _ => rfl, fun j => by
    obtain ⟨P, -, -, hj⟩ := (PadicHodge.trans p).ind j
    rw [show (Gal k).comap (PadicHodge.res j) = PadicHodge.localGaloisComap j k P from
      Subgroup.ext fun s => ⟨fun h => ⟨((PadicHodge.trans p).range P j hj).le ⟨s, rfl⟩, h⟩, (·.2)⟩]
    exact (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ (h.crys j P hj))⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : IdeleGroup₄ k →* (Ql p)ˣ, ∀ x, μ x = hecke k (LocalCoefficients.Lift.uH ch) x * ∏ σ, lAt σ x ^ a σ :=
    ⟨hecke k (LocalCoefficients.Lift.uH ch) * ∏ σ, lAt σ ^ a σ, fun x => by simp⟩
  simp only [← hμ] at e1 e2
  refine ⟨a, μ, hμ, e2, fun x => ?_⟩
  · obtain ⟨_, ⟨α, rfl⟩, y, hy, e⟩ := Subgroup.mem_sup.1 (((principalIdele₄ k).range ⊔ IdelesUnitOutside₂ ∅).pow_index_mem x)
    replace e : x ^ (CFT.classNo k * c) = principalIdele₄ k (α ^ c) * y ^ c := by rw [pow_mul, CFT.classNo, ← e, mul_pow, map_pow]
    refine ⟨_, Nat.mul_pos (Nat.pos_of_ne_zero (CFT.classNo_ne (k := k))) c0, α ^ c, ?_, fun σ => ?_⟩
    · rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_mul, map_pow μ y, e1 y hy, mul_one, hμ,
        ((hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k _ _ hc).2.1, one_mul, Units.coe_prod]
      simp only [Units.val_zpow_eq_zpow_val, lAt_principal]
    · rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, e, map_mul, Units.val_mul, norm_mul, norm_lAt σ (pow_mem hy c),
        lAt_principal, mul_one]

abbrev pt (v : HeightOneSpectrum (𝓞 k)) (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) : Pt := ⟨k, inferInstance, v, P, hP, ho⟩

def weilElementIdele {v : HeightOneSpectrum (𝓞 k)} {P : Ideal CharactersWithLocalConditions.Zb} (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (w : WW k P) : IdeleGroup₄ k := atF v (weilReciprocityMap (pt v P hP ho) w)

theorem hasBlk (ι : Ql p ≃+* ℂ) (a : (k →+* Ql p) → ℤ) (v : HeightOneSpectrum (𝓞 k)) {P} (hP ho) {j} (hj : PadicHodge.Ind j P) :
    LocalCoefficients.Gal.HasBlk (pt v P hP ho) j (fun u => (∏ σ : k →+* Ql p, (lAt σ (atF v u) : Ql p) ^ a σ)⁻¹) (a (j.comp (algebraMap k _))) := by
  let ε : (k →+* ℂ) ≃ (k →+* Ql p) :=
    ⟨fun τ => ι.symm.toRingHom.comp τ, fun σ => ι.toRingHom.comp σ, fun τ => by ext; simp, fun σ => by ext; simp⟩
  have : LocalCoefficients.Gal.HasBlk (pt v P hP ho) j (fun u => ∏ τ, (lAt (ε τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u) : Ql p) ^ (-a (ε τ))) (a (ε (ε.symm (j.comp (algebraMap k _))))) := by
    obtain rfl : v = (AutomorphicRepresentationsGL.ptk k P hP).v := HeightOneSpectrum.ext ho.symm
    exact LocalCoefficients.Gal.hasLocalBlocksAboveEll_all ι k (fun τ => a (ε τ)) P hP j ((hj _).2 (by simpa using ArtinSoluble.P.Log.norm_p_lt)) hj
  simpa only [ε.apply_symm_apply, LocalCoefficients.Gal.ideleEmbedding_eq, zpow_neg, Finset.prod_inv_distrib, ← ε.prod_comp] using this

theorem AllCrys.core (h : AllCrys k ψ) (ι : Ql p ≃+* ℂ) : ∃ (a : (k →+* Ql p) → ℤ) (μ : IdeleGroup₄ k →* (Ql p)ˣ),
    (∀ x, ∃ n : ℕ, 0 < n ∧ ∃ α : kˣ, (μ x : Ql p) ^ n = ∏ σ : k →+* Ql p, σ α ^ a σ ∧
      ∀ σ : k →+* Ql p, ‖σ α‖ = ‖(lAt σ x : Ql p)‖ ^ n) ∧ (∀ j, wtOf ψ j = -a (j.comp (algebraMap k _))) ∧
    ∀ (v : HeightOneSpectrum (𝓞 k)) P hP ho (j : CharactersWithLocalConditions.Qb →+* Ql p), PadicHodge.Ind j P → ∀ w : WW k P,
      (μ (weilElementIdele (v := v) hP ho w) : Ql p) = (ψ w).val 0 0 * ∏ σ : k →+* Ql p, (lAt σ (weilElementIdele hP ho w) : Ql p) ^ a σ ∧
      (w.1 ∈ Ine P → (μ (weilElementIdele hP ho w) : Ql p) = 1) := by
  obtain ⟨a, μ, hμ, e2, glob⟩ := h.global
  have loc (v : HeightOneSpectrum (𝓞 k)) (P hP ho) (w : WW k P) :
      (μ (weilElementIdele (v := v) hP ho w) : Ql p) = (ψ w).val 0 0 * ∏ σ : k →+* Ql p, (lAt σ (weilElementIdele hP ho w) : Ql p) ^ a σ := by
    have e : hecke k (LocalCoefficients.Lift.uH h.chr) (weilElementIdele hP ho w) = _ := (loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (LocalCoefficients.Lift.continuous_uH h.chr) v P hP ho w).trans
      (ext1_coe (H := Gal k) _ ⟨w.1, ((WeilDeligneTheory.weil.le (pt v P hP ho)).2 w.2).2⟩)
    rw [hμ, e, Units.val_mul, LocalCoefficients.Lift.coe_uH_apply, Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
  obtain ⟨η, hη, cη⟩ : ∃ η : IdeleGroup₄ k →* ℂˣ, (∀ x, ι.symm (η x) = μ x) ∧ Continuous η :=
    ⟨(Units.map ι.toMonoidHom).comp μ, fun _ => ι.symm_apply_apply _, cont_of_ker _ e2 fun x (hx : μ x = 1) => by simp [hx]⟩
  have key (v : HeightOneSpectrum (𝓞 k)) (P hP ho j) (hj : PadicHodge.Ind j P) :=
    AllCrys.at_place (x := pt v P hP ho) h ι hj (hasBlk ι a v hP ho hj) (η.comp (atF v)) (cη.comp ((AutomorphicRepresentationsGL.continuous_localIdeleInclusion v).congr (LocalCoefficients.Gal.ideleEmbedding_eq v)))
      fun w => (eq_mul_inv_iff_mul_eq₀ (Finset.prod_ne_zero_iff.2 fun _ _ => zpow_ne_zero _ (Units.ne_zero _))).2
        ((hη _).trans (loc v P hP ho w)).symm
  refine ⟨a, μ, glob, fun j => ?_, fun v P hP ho j hj w => ⟨loc v P hP ho w, fun hw => (hη _).symm.trans ((key v P hP ho j hj).2 w hw)⟩⟩
  obtain ⟨P, hP, -, hj⟩ := (PadicHodge.trans p).ind j
  exact (key (AutomorphicRepresentationsGL.ptk k P hP).v P hP rfl j hj).1

end ArtinSoluble.L.Construct
