import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.IwahoriLevelTypes
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Augmentation
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedConstituents
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GroupRingCharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ChangeOfCoefficients
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Main
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mem_lev)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma comm_T (i : Fin d.q) (h : Gv (d.w i) c.a) (j : d.JT) :
    Commute (c.SphericalHeckeOperator (kl c.l) j.1.1.1) (c.D.tr (d.w i) (kl c.l) c.ι h) :=
  doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ j.1.2.1 (d.taylorWiles_place_good i) (j.2 _ (d.w_mem i)) x h
lemma comm_V (i m : Fin d.q) (hne : i ≠ m) (h : Gv (d.w i) c.a) :
    Commute (d.ReducedVOperator m) (c.D.tr (d.w i) (kl c.l) c.ι h) := by
  rw [reducedVOperator_eq_Vop, TaylorWilesLevels.Vop]
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  exact doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ (d.taylorWiles_place_good m) (d.taylorWiles_place_good i) (d.w_apart m i hne) x h
lemma translate_mem_GG_of_notMem (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) (h : Gv (d.w i) c.a) :
    ∀ m ∈ d.GG B, c.D.tr (d.w i) (kl c.l) c.ι h m ∈ d.GG B := by
  rintro m ⟨h1, h2⟩
  refine ⟨(Submodule.mem_iInf _).2 fun j => gen_comm (d.comm_T i h j) ((Submodule.mem_iInf _).1 h1 j), ?_⟩
  refine (Submodule.mem_iInf _).2 fun m' => (Submodule.mem_iInf _).2 fun hm' => ?_
  exact gen_comm (d.comm_V i m' (fun e => hi (e ▸ hm')) h)
    ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 m') hm')
lemma eig (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) : ∀ j ≤ c.a, ∃ N : ℕ,
    ∀ m ∈ c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val) 1 ⊓ d.GG B,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a)
        (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) S) - (d.β i).esymm j • 1 :
          Module.End (kl c.l) (c.Γ → c.ι → kl c.l)) ^ N) m = 0 := by
  obtain ⟨k₀, x₀, ho, hc⟩ := c.ex
  have hB : B.image d.w ⊆ d.TaylorWilesPlaceFinset := Finset.image_subset_image (Finset.subset_univ _)
  have H := eigHyp c.l c.a c.E c.F c.L c.T c.ρb c.Γ c.U c.Δ c.D c.ι (c.τ k₀) (c.𝒜 k₀)
    (d.TaylorWilesPlaceFinset.erase (d.w i)) d.bQ (d.w i) (d.Q.P i) (d.Q.φ i) (d.ϖ (d.w i)) c.unif d.N c.res
    (d.adm _ (Finset.erase_subset _ _) _ fun j _ => ⟨d.monotone_bQ j, d.bQ_lt_rank j⟩)
    (Finset.notMem_erase _ _) (d.taylorWiles_place_good i)
    (fun w' hw' => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
      exact d.w_apart i j fun e => h1 (e ▸ rfl))
    (d.taylorWiles_prime_lies_over i) (d.w_frob i) (d.ϖ_spec i).1.symm (d.ϖ_spec i).2 c.unif_spec d.hN
    ((pow_dvd_pow _ (by omega)).trans (d.w_norm i)) ⟨x₀, ho, hc⟩
  intro j hj
  obtain ⟨M, hM⟩ := H j hj
  refine ⟨M, fun m hm => hM m ⟨?_, (Submodule.mem_iInf _).2 fun j' => ?_⟩⟩
  · have h1 := hm.1
    have h2 : m ∈ AlgebraicForms₃ c.Δ (c.D.lev (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val)) (fun g => (c.τ k g).map (rs c.E)) := by
      rwa [forms_trivialCharacter_eq_algebraicForms₂] at h1
    rw [forms_trivialCharacter_eq_algebraicForms₂]
    have hle : ∀ u ∈ c.D.lev (insert (d.w i) (d.TaylorWilesPlaceFinset.erase (d.w i)))
        (Function.update d.bQ (d.w i) fun x => x.val), u ∈ c.U ∧
        u ∈ c.D.lev (insert (d.w i) (B.image d.w)) (Function.update d.bQ (d.w i) fun x => x.val) := by
      intro u hu
      obtain ⟨hU, hP⟩ := (mem_lev c.D _ _ u).1 hu
      refine ⟨hU, (mem_lev c.D _ _ u).2 ⟨hU, fun w' hw' => hP w' ?_⟩⟩
      rw [Finset.insert_erase (d.w_mem i)]
      exact Finset.insert_subset (d.w_mem i) hB hw'
    refine ⟨h2.1, fun u hu x => ?_⟩
    obtain ⟨hU, hl⟩ := hle u hu
    have := h2.2 u hl x
    show (c.τ k₀ u).map (rs c.E) *ᵥ m (x * u) = m x
    rw [← τ_cong k k₀ hU]
    exact this
  · have hj' : ∀ w' ∈ d.TaylorWilesPlaceFinset, Apart c.F j'.1.1 w' := fun w' hw' => j'.2.2.2.2 w' (by
      rw [Finset.insert_erase (d.w_mem i)]; exact hw')
    have h := (Submodule.mem_iInf _).1 hm.2.1 ⟨⟨j'.1, j'.2.1, j'.2.2.1, j'.2.2.2.1⟩, hj'⟩
    rw [c.a0_spec] at h
    exact h
lemma step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    Set.BijOn (d.ParahoricToSphericalTrace i) (d.LL k (insert i B)) (d.LL k B) := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaceFinset := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_bij c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (LevelFormsLifting.rep_K c.D (c.𝒜 k)).1
    (LevelFormsLifting.inv_K c.D (c.𝒜 k) _ (d.taylorWiles_place_good i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWiles_place_good j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWiles_place_good i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_bQ_eq i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (LevelFormsLifting.S_fd c.D (c.𝒜 k) c.automorphicFormsBaseChange (d.admissible_insert_iwahori₄ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_GG_of_notMem i B hi h) (d.eig k i B) (d.residue_xv_eq_sum_esymm i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← reducedVOperator_eq_Vop]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
lemma chain (k : c.κ) (ℓ : List (Fin d.q)) (hnd : ℓ.Nodup) (B : Finset (Fin d.q))
    (hB : ∀ i ∈ ℓ, i ∉ B) :
    Set.BijOn (ℓ.map d.ParahoricToSphericalTrace).prod (d.LL k (B ∪ ℓ.toFinset)) (d.LL k B) := by
  induction ℓ generalizing B with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Finset.union_empty]
    exact Set.bijOn_id _
  | cons i ℓ ih =>
    have h1 := ih (List.nodup_cons.1 hnd).2 (insert i B) fun j hj => by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact (List.nodup_cons.1 hnd).1 hj
      · exact hB j (List.mem_cons_of_mem _ hj) h
    have h2 := d.step k i B (hB i List.mem_cons_self)
    have e : insert i B ∪ ℓ.toFinset = B ∪ (i :: ℓ).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [e] at h1
    have := h2.comp h1
    simpa [List.map_cons, List.prod_cons, Module.End.mul_eq_comp] using this
theorem trsBij (c : Ctx) (d : AutomorphicTaylorWilesLevelData c) : TraceMapBijective c d := by
  intro k
  have h := d.chain k (List.finRange d.q) (List.nodup_finRange _) ∅ (by simp)
  have e1 : d.LL k (∅ ∪ (List.finRange d.q).toFinset) = d.LQk k := by
    have : (∅ ∪ (List.finRange d.q).toFinset : Finset (Fin d.q)) = Finset.univ := by
      ext x; simp
    rw [this, LL, LQk, GG, iInf_sum]
    simp only [Finset.mem_univ, iInf_pos]
    rfl
  have e0 : d.LL k ∅ = d.L0k k := by
    rw [LL, L0k, GG, Finset.image_empty, forms_trivialCharacter_eq_algebraicForms₂]
    have : c.D.lev ∅ d.bQ = c.U := by simp [Fac.lev]
    rw [this]
    simp only [Finset.notMem_empty, iInf_false, iInf_top, inf_top_eq]
    rfl
  rw [e1, e0] at h
  exact h
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma LL_univ_eq_LQk (k : c.κ) : d.LL k Finset.univ = d.LQk k := by
  rw [LL, LQk, GG, iInf_sum]
  simp only [Finset.mem_univ, iInf_pos]
  rfl
lemma nil_step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    ∀ y ∈ d.LL k (insert i B), ∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
      ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
        d.αb i • 1) ^ M) y = 0 := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaceFinset := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_nil c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (LevelFormsLifting.rep_K c.D (c.𝒜 k)).1
    (LevelFormsLifting.inv_K c.D (c.𝒜 k) _ (d.taylorWiles_place_good i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWiles_place_good j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWiles_place_good i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_bQ_eq i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (LevelFormsLifting.S_fd c.D (c.𝒜 k) c.automorphicFormsBaseChange (d.admissible_insert_iwahori₄ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_GG_of_notMem i B hi h) (d.eig k i B) (d.residue_xv_eq_sum_esymm i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← reducedVOperator_eq_Vop]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
theorem taylorWilesResidualStep_holds₃ (c : Ctx) (d : AutomorphicTaylorWilesLevelData c) : TaylorWilesResidualStep c d := by
  intro k i y hy
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase _ _
  have e : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hy' : y ∈ d.LL k (insert i (Finset.univ.erase i)) := by rw [e, LL_univ_eq_LQk]; exact hy
  refine ⟨fun s hs => d.nil_step k i _ hi y hy' s hs, fun h0 => ?_⟩
  exact (d.step k i _ hi).injOn hy' (Submodule.zero_mem _) (h0.trans (map_zero _).symm)
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.FixedVectorLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems (Adm Fv Iso Pl hk)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.ResidualOperators₂ hiding S_fd residualForms_le_iwahoriFixed S_lift sphericalHecke_comm_residualForms sphericalHecke_mem_residualForms iwahoriHecke_mem_residualForms inv_K rep_K
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces _root_.AutomorphyLifting.LR.EigenvalueComparison _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.AutomorphyLifting.LR.LevelFormsLifting
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem lift_fix (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ)
    {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X)
    {ft : Γ → ι → Ol l} (hft : pf (Ol l).subtype ft ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ)
    (h0 : pf (residue (Ol l)) ft ≠ 0) (Ls : Finset (Fin a)) (αb : kl l)
    (hnil : ∀ s ∈ Ls, ∃ M : ℕ, ((hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - αb • 1) ^ M)
      (pf (residue (Ol l)) ft) = 0) :
    ∃ (f : Γ → ι → Ql l) (co : Fin (a + 1) → Ol l),
      f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ∧ f ≠ 0 ∧
      (∀ i : Fin (a + 1), residue (Ol l) (co i) ≠ 0 ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i)) f =
          (co i : Ql l) • f) ∧
      ∀ s ∈ Ls, residue (Ol l) (co s.succ) / residue (Ol l) (co s.castSucc) = αb := by
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  set Sk := D.S Δ (fun g => (τ g).map (rs E)) Q b 1 with hSk
  have hfd : FiniteDimensional (kl l) Sk := S_fd D 𝒜 hFm hQ hχ1
  let W : Submodule (Ql l) (Γ → ι → Ql l) := 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ
  let op : Finset (Fin a) → Module.End (kl l) (Γ → ι → kl l) := fun S =>
    hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S)
  have hiso : ∀ f ∈ Sk, f ∈ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := fun f hf => residual_forms_le_iwahori_invariants D 𝒜 hQ hwQ hb hf
  have hopst : ∀ S, ∀ f ∈ Sk, op S f ∈ Sk := fun S f hf => iwahori_hecke_mem_residual_forms D 𝒜 hQ hwQ hb _ hf
  have hopop : ∀ S S', ∀ f ∈ Sk, op S (op S' f) = op S' (op S f) := fun S S' f hf => by
    have h1 := op_mul (D.tr w (kl l) ι) hH1 hq ϖ (nS S) (nS S') (hiso f hf)
    have h2 := op_mul (D.tr w (kl l) ι) hH1 hq ϖ (nS S') (nS S) (hiso f hf)
    exact h1.trans (by rw [add_comm]; exact h2.symm)
  let Y : Submodule (kl l) (Γ → ι → kl l) :=
    { carrier := {v | ∃ g : Γ → ι → Ol l, pf (Ol l).subtype g ∈ W ∧ pf (residue (Ol l)) g = v}
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g + g', by rw [mapCoeff_add]; exact W.add_mem hg hg', mapCoeff_add _ _ _⟩
      zero_mem' := ⟨0, by rw [mapCoeff_zero]; exact W.zero_mem, mapCoeff_zero _⟩
      smul_mem' := by
        rintro c _ ⟨g, hg, rfl⟩
        obtain ⟨ct, rfl⟩ := residue_surjective c
        refine ⟨ct • g, ?_, by rw [pf_smul]⟩
        rw [pf_smul]
        exact W.smul_mem _ hg }
  have hYS : ∀ v ∈ Y, v ∈ Sk := by
    rintro _ ⟨g, hg, rfl⟩
    exact red_mem D hQ hχ1 hg.2
  have hYst : ∀ S, ∀ v ∈ Y, op S v ∈ Y := by
    rintro S _ ⟨g, hg, rfl⟩
    refine ⟨hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ S) g, ?_, U_K D hχ' (hχ1 w hwQ) _ g⟩
    rw [U_Q D hχ']
    exact U_stab D 𝒜 hQ hwQ hb ϖ _ x hg
  let Oj : Ls → Module.End (kl l) (Γ → ι → kl l) := fun s => op {s.1}
  let Z : Submodule (kl l) (Γ → ι → kl l) := Y ⊓ ⨅ s, (Oj s).maxGenEigenspace ((fun _ => αb) s)
  have hZst : ∀ S, ∀ v ∈ Z, op S v ∈ Z := fun S v hv =>
    gen_stab Oj (fun _ => αb) Y (fun s => hYst _) (op S) (hYst S)
      (fun s f hf => hopop _ _ f (hYS f hf)) hv
  have hZS : ∀ v ∈ Z, v ∈ Sk := fun v hv => hYS v hv.1
  have hv0Z : pf (residue (Ol l)) ft ∈ Z := by
    refine ⟨⟨ft, hft, rfl⟩, (Submodule.mem_iInf _).2 fun s => ?_⟩
    obtain ⟨M, hM⟩ := hnil s.1 s.2
    exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨M, hM⟩
  haveI : FiniteDimensional (kl l) Z := Submodule.finiteDimensional_of_le (S₂ := Sk) hZS
  haveI : Nontrivial Z := Submodule.nontrivial_iff_ne_bot.2
    ((Submodule.ne_bot_iff _).2 ⟨_, hv0Z, h0⟩)
  let fo : Finset (Fin a) → Module.End (kl l) Z := fun S => (op S).restrict (hZst S)
  have hfo : ∀ S S', Commute (fo S) (fo S') := fun S S' =>
    LinearMap.ext fun v => Subtype.ext (hopop S S' v (hZS v v.2))
  obtain ⟨v', hv'0, hv'⟩ := CommonEigenvectors.common_eig fo hfo
  choose cS hcS' using hv'
  obtain ⟨v, hvZ⟩ := v'
  have hv0 : v ≠ 0 := fun e => hv'0 (Subtype.ext e)
  have hcS : ∀ S, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) v = cS S • v := fun S =>
    congrArg Subtype.val (hcS' S)
  have hvS : v ∈ Sk := hZS v hvZ
  have hvI := hiso v hvS
  have hαb : ∀ s ∈ Ls, cS {s} = αb := by
    intro s hs
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1
      ((Submodule.mem_iInf _).1 hvZ.2 ⟨s, hs⟩)
    have h1 : Oj ⟨s, hs⟩ v = cS {s} • v := hcS {s}
    rw [pow_eig _ _ _ h1] at hk
    have h2 := (smul_eq_zero.1 hk).resolve_right hv0
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.2 hne) h2
  obtain ⟨g, hgW, hgv⟩ := hvZ.1
  have hfdS : FiniteDimensional (Ql l) (D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b χ) := by
    obtain ⟨d, bs, ⟨-, hsp⟩, -⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
    rw [← hsp]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  haveI : FiniteDimensional (Ql l) W := Submodule.finiteDimensional_of_le inf_le_right
  let A : Fin (a + 1) → Module.End (Ql l) (Γ → ι → Ql l) := fun i =>
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i))
  have hst : ∀ i, ∀ f ∈ W, A i f ∈ W := fun i f hf => U_stab D 𝒜 hQ hwQ hb ϖ _ x hf
  let Wf : Unit → Submodule (Ql l) (Γ → ι → Ql l) := fun _ => W
  have hG : ∀ (i : Fin (a + 1)) (c : Ql l), (∃ f ∈ W, f ≠ 0 ∧ A i f = c • f) →
      (∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = cS (firstS a i)) ∨ IsIntegralPreservingOperator Wf v (A i - c • 1) := by
    rintro i c ⟨f, hf, h0, he⟩
    have hn := int_eig D hFm 𝒜 hQ hχ' _ hf.2 h0 he
    let co : Ol l := ⟨c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩
    by_cases hr : residue (Ol l) co = cS (firstS a i)
    · exact Or.inl ⟨co, rfl, hr⟩
    · exact Or.inr (Kp_sub_smul_one_of_residue_ne (AO := hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ (firstS a i)))
        (AK := hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ (firstS a i)))
        (fun _ f hf => hst i f hf) (U_Q D hχ' _) (U_K D hχ' (hχ1 w hwQ) _) (hcS _) co hr)
  rcases NilpotentOfEigenvalues.ds A (fun i c => ∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = cS (firstS a i)) (IsIntegralPreservingOperator Wf v)
    Kp_one_holds (fun _ _ => Kp_mul_of_Kp) _ W inferInstance le_rfl hst
    (fun i j f hf => U_comm D 𝒜 hQ hwQ hb hϖ i j hf.2) hG with ⟨f, hf, hf0, he⟩ | ⟨P, hP, hz⟩
  · choose c hc he' using he
    choose co hco hco' using hc
    refine ⟨f, co, hf, hf0, fun i => ⟨?_, by rw [hco]; exact he' i⟩, fun s hs => ?_⟩
    · rw [hco' i]; exact c_ne _ hH1 hq hvI hv0 hcS _
    · rw [hco', hco', ← hαb s hs]
      exact c_ratio _ hH1 hq hvI hv0 hcS s
  · exact (false_of_Kp_of_apply_eq_zero hP hgv (hz _ hgW) hv0).elim
end
end LR.FixedVectorLifting
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat mat_spec)
noncomputable section
structure Lat {c : Ctx} (d : AutomorphicTaylorWilesLevelData c) where
  DA : c.κ → ℕ
  bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N
  eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  h1 : ∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
  h2 : ∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))
  h3 : ∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))
  h4 : ∀ k (j : d.JT), (RQ k * mat (bA k) (c.SphericalHeckeOperator _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.LocalisedHeckeMatrix₃ k j.1
  h5 : ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.SphericalHeckeOperator _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.SphericalHeckeOperator _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
lemma lat_of {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (h : AutomorphicTaylorWilesLevelData.TaylorWilesLocalisedLattice c d) : Nonempty (Lat d) := by
  obtain ⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩⟩
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
def pfA {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') : (c.Γ → c.ι → A) →+ (c.Γ → c.ι → A') where
  toFun := pf φ
  map_zero' := IntegralEigenvalues₂.mapCoeff_zero φ
  map_add' f g := by funext x i; simp [pf]
def LatticeOperatorMatrix (k : c.κ) (j : d.JT ⊕ Fin d.q) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  mat (B.bA k) (d.OpQ _ d.alg d.χA j)
lemma li (k : c.κ) : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (B.bA k) := (B.h1 k _ (RingHom.id _)).1
lemma span_eq (k : c.κ) : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) = d.AutomorphicTaylorWilesLevelForms k _ d.alg d.χA :=
  (B.h1 k _ (RingHom.id _)).2
lemma OpQ_lattice_basis_mem_span (k : c.κ) (j : d.JT ⊕ Fin d.q) (i : Fin (B.DA k)) :
    d.OpQ _ d.alg d.χA j (B.bA k i) ∈ Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) := by
  rw [B.span_eq]
  refine d.OpQ_mem_SQ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_
  show B.bA k i ∈ d.AutomorphicTaylorWilesLevelForms k _ d.alg d.χA
  rw [← B.span_eq]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma cb_latticeOperatorMatrix_mulVec (k : c.κ) (j : d.JT ⊕ Fin d.q) {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (z : Fin (B.DA k) → A') :
    cb (fun i => pf φ (B.bA k i)) ((B.LatticeOperatorMatrix k j).map φ *ᵥ z) =
      d.TaylorWilesOperatorsBaseChange A' φ j (cb (fun i => pf φ (B.bA k i)) z) := by
  have hc : ∀ i, d.TaylorWilesOperatorsBaseChange A' φ j (pfA φ (B.bA k i)) = pfA φ (d.OpQ _ d.alg d.χA j (B.bA k i)) := fun i =>
    (d.map_OpQ_apply d.alg d.χA φ j _).symm
  have hm := mat_map φ (pfA (c := c) φ) (fun c' x => IntegralEigenvalues₂.pf_smul φ c' x) (B.bA k) (B.h1 k A' φ).1
    (d.OpQ _ d.alg d.χA j) (d.TaylorWilesOperatorsBaseChange A' φ j) (B.OpQ_lattice_basis_mem_span k j) hc
  have hO' : ∀ i, d.TaylorWilesOperatorsBaseChange A' φ j (pfA φ (B.bA k i)) ∈ Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) := by
    intro i
    have e : Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) = d.AutomorphicBaseChangedLevelForms k A' φ := (B.h1 k A' φ).2
    rw [e]
    refine d.OpQ_mem_SQ k A' _ _ (d.q2_adm φ) j _ ?_
    rw [← show Submodule.span A' (Set.range fun i => pf φ (B.bA k i)) = _ from (B.h1 k A' φ).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  have := mat_spec (fun i => pfA (c := c) φ (B.bA k i)) (d.TaylorWilesOperatorsBaseChange A' φ j) hO' z
  rw [hm] at this
  exact this
lemma latticeOperatorMatrix_mul_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) : B.LatticeOperatorMatrix k j * B.LatticeOperatorMatrix k j' = B.LatticeOperatorMatrix k j' * B.LatticeOperatorMatrix k j := by
  have hs : ∀ j x, cb (B.bA k) (B.LatticeOperatorMatrix k j *ᵥ x) = d.OpQ _ d.alg d.χA j (cb (B.bA k) x) := fun j x =>
    mat_spec _ _ (B.OpQ_lattice_basis_mem_span k j) x
  have hmem : ∀ x, cb (B.bA k) x ∈ d.AutomorphicBaseChangedLevelForms k _ (RingHom.id _) := fun x => by
    rw [d.Sq_id, ← B.span_eq, ← range_basisCombination]; exact ⟨x, rfl⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => cb_injective_of_linearIndependent _ (B.li k) ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hs]
  have := d.taylorWilesOperatorsBaseChange_comm k j j' _ (hmem x)
  rw [d.taylorWilesOperatorsBaseChange_id] at this
  exact this
lemma e_comm (k : c.κ) (j : d.JT ⊕ Fin d.q) : B.eQ k * B.LatticeOperatorMatrix k j = B.LatticeOperatorMatrix k j * B.eQ k := by
  have h := (B.h2 k).2.2.2
  refine Algebra.adjoin_induction (p := fun y _ => y * B.LatticeOperatorMatrix k j = B.LatticeOperatorMatrix k j * y) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j', rfl⟩; exact B.latticeOperatorMatrix_mul_comm k j' j
  · intro r; exact (Algebra.commutes' r (B.LatticeOperatorMatrix k j))
  · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
  · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
lemma e_C (k : c.κ) : B.eQ k * B.CQ k = B.CQ k := by
  rw [← (B.h2 k).2.1, Matrix.mul_assoc, (B.h2 k).1, Matrix.mul_one]
lemma incl_mul_retract_mul_hecke_mul_incl (k : c.κ) (j : d.JT ⊕ Fin d.q) :
    B.CQ k * (B.RQ k * B.LatticeOperatorMatrix k j * B.CQ k) = B.LatticeOperatorMatrix k j * B.CQ k := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (B.h2 k).2.1, B.e_comm k j, Matrix.mul_assoc, B.e_C k]
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂ (chr prim)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
omit B in
lemma isLocalHom_groupRingReduction₃ : IsLocalHom d.groupRingReduction₂ := ⟨fun x hx => by
  by_contra h
  have hm : x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (mem_maximalIdeal _).2 h
  have h1 := (d.gr_max x).1 hm
  have h0 : d.groupRingReduction₂ x = 0 := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N x) = 0
    rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ← map_zero (residue (Ol c.l)), ReducedTraces.res_eq_iff]
    show ‖((PolarisedDeformation.aug c.E d.q d.N x : OE c.E) : Ql c.l) - ((0 : Ol c.l) : Ql c.l)‖ < 1
    simpa using h1
  rw [h0] at hx
  exact not_isUnit_zero hx⟩
omit B in
lemma res_chr' (t : DiamondGroup c.l d.q d.N) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    residue (Ol c.l) (chr c.E t x) = d.groupRingReduction₂ x := RingHom.congr_fun (res_chr c.E t) x
theorem eig_close (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l)
    (hz : (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z) (h0 : z ≠ 0) (j : d.JT ⊕ Fin d.q) (μ : Ql c.l)
    (he : (B.LatticeOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z) : ‖μ - (d.aQ j : Ql c.l)‖ < 1 := by
  obtain ⟨hRC, hCR, -, -⟩ := B.h2 k
  set v := (B.RQ k).map (groupRingCharacterToField c.E t) *ᵥ z with hv
  have hzv : (B.CQ k).map (groupRingCharacterToField c.E t) *ᵥ v = z := by
    rw [hv, Matrix.mulVec_mulVec, ← Matrix.map_mul, hCR, hz]
  have hv0 : v ≠ 0 := fun e => h0 (by rw [← hzv, e, Matrix.mulVec_zero])
  obtain ⟨s, vO, hs, hvO, i0, hi0⟩ := prim v hv0
  set zO := (B.CQ k).map (chr c.E t) *ᵥ vO with hzOd
  have hsub : ∀ {D D' : ℕ} (M : Matrix (Fin D) (Fin D') (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (y : Fin D' → Ol c.l) (i : Fin D),
      ((M.map (chr c.E t) *ᵥ y) i : Ql c.l) = (M.map (groupRingCharacterToField c.E t) *ᵥ fun i => (y i : Ql c.l)) i := by
    intro D D' M y i
    exact RingHom.map_mulVec (Ol c.l).subtype (M.map (chr c.E t)) y i
  have hres : ∀ {D D' : ℕ} (M : Matrix (Fin D) (Fin D') (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (y : Fin D' → Ol c.l) (i : Fin D),
      residue (Ol c.l) ((M.map (chr c.E t) *ᵥ y) i) = (M.map d.groupRingReduction₂ *ᵥ fun i => residue (Ol c.l) (y i)) i := by
    intro D D' M y i
    have h1 := RingHom.map_mulVec (residue (Ol c.l)) (M.map (chr c.E t)) y i
    have h2 : (M.map (chr c.E t)).map (residue (Ol c.l)) = M.map d.groupRingReduction₂ := by
      ext a b; exact res_chr' t _
    rw [h2] at h1
    exact h1
  have hzO : ∀ i, (zO i : Ql c.l) = s * z i := by
    intro i
    rw [hzOd, hsub]
    have : (fun i => (vO i : Ql c.l)) = s • v := funext fun i => hvO i
    rw [this, Matrix.mulVec_smul, hzv]; rfl
  set vb : Fin c.dd → kl c.l := fun i => residue (Ol c.l) (vO i) with hvb
  set zb : Fin (B.DA k) → kl c.l := fun i => residue (Ol c.l) (zO i) with hzb
  have hzbv : zb = (B.CQ k).map d.groupRingReduction₂ *ᵥ vb := funext fun i => hres _ _ i
  have hvbz : (B.RQ k).map d.groupRingReduction₂ *ᵥ zb = vb := by
    rw [hzbv, Matrix.mulVec_mulVec, ← Matrix.map_mul, hRC]
    simp
  have hzb0 : zb ≠ 0 := fun e => hi0 (by
    have h1 : vb = 0 := by rw [← hvbz, e, Matrix.mulVec_zero]
    exact congrFun h1 i0)
  obtain ⟨i1, hi1⟩ : ∃ i, zb i ≠ 0 := by
    by_contra hn; push Not at hn; exact hzb0 (funext hn)
  have hn1 : ‖(zO i1 : Ql c.l)‖ = 1 := by
    have h1 : ¬ ‖(zO i1 : Ql c.l)‖ < 1 := fun h => hi1 (res_iff.2 h)
    exact le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 (zO i1).2) (not_lt.1 h1)
  have hT : ∀ i, (((B.LatticeOperatorMatrix k j).map (chr c.E t) *ᵥ zO) i : Ql c.l) = μ * (zO i : Ql c.l) := by
    intro i
    rw [hsub]
    have : (fun i => (zO i : Ql c.l)) = s • z := funext fun i => hzO i
    rw [this, Matrix.mulVec_smul, he, smul_smul, mul_comm s μ, ← smul_smul, hzO i]
    rfl
  have hμ : ‖μ‖ ≤ 1 := by
    have h1 : ‖μ * (zO i1 : Ql c.l)‖ ≤ 1 := by
      rw [← hT i1]; exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.property _)
    rwa [norm_mul, hn1, mul_one] at h1
  let μO : Ol c.l := ⟨μ, mem_padicClosureIntegers_iff_norm_le_one₂.2 hμ⟩
  have hTO : (B.LatticeOperatorMatrix k j).map (chr c.E t) *ᵥ zO = μO • zO := funext fun i => Subtype.ext (hT i)
  have hTb : (B.LatticeOperatorMatrix k j).map d.groupRingReduction₂ *ᵥ zb = residue (Ol c.l) μO • zb := by
    funext i
    have := hres (B.LatticeOperatorMatrix k j) zO i
    rw [hTO] at this
    rw [← this]
    simp [zb]
  have hli := (B.h1 k (kl c.l) d.groupRingReduction₂).1
  set y := cb (A := kl c.l) (fun i => pf d.groupRingReduction₂ (B.bA k i)) zb with hy
  have hy0 : y ≠ 0 := fun e => hzb0 (cb_injective_of_linearIndependent _ hli (by rw [← hy, e, map_zero]))
  have hO : d.TaylorWilesOperatorsBaseChange (kl c.l) d.groupRingReduction₂ j y = residue (Ol c.l) μO • y := by
    rw [hy, ← B.cb_latticeOperatorMatrix_mulVec, hTb, map_smul]
  have hL : y ∈ Loc (maximalIdeal (kl c.l)) (d.OpQ (kl c.l) (d.groupRingReduction₂.comp d.alg) fun v j y => d.groupRingReduction₂ (d.χA v j y))
      (fun j => d.groupRingReduction₂ (d.alg (d.aQ j)))
      (d.AutomorphicTaylorWilesLevelForms k (kl c.l) (d.groupRingReduction₂.comp d.alg) fun v j y => d.groupRingReduction₂ (d.χA v j y)) := by
    rw [B.h3 k (kl c.l) d.groupRingReduction₂ (cl_field _) isLocalHom_groupRingReduction₃]
    exact ⟨zb, ⟨vb, by rw [Matrix.toLin'_apply, hzbv]⟩, rfl⟩
  obtain ⟨-, hn⟩ := (loc_field _ _ _ _).1 hL
  obtain ⟨n, hn⟩ := hn j
  have h2 := ResidualOperators₂.pow_eig _ (d.groupRingReduction₂ (d.alg (d.aQ j))) _ hO n
  have h3 : (residue (Ol c.l) μO - d.groupRingReduction₂ (d.alg (d.aQ j))) ^ n • y = 0 := h2.symm.trans hn
  have h4 : residue (Ol c.l) μO = d.groupRingReduction₂ (d.alg (d.aQ j)) := by
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 (by first | exact pow_eq_zero h | exact eq_zero_of_pow_eq_zero h)
    · exact absurd h hy0
  have h5 : d.groupRingReduction₂ (d.alg (d.aQ j)) = residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.aQ j)) := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N (algebraMap _ _ (d.aQ j))) = _
    rw [AlgHom.commutes]; rfl
  rw [h5, ReducedTraces.res_eq_iff] at h4
  exact h4
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (cap)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io mat)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
abbrev automorphicCharacterCombination (k : c.κ) (t : DiamondGroup c.l d.q d.N) : (Fin (B.DA k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (groupRingCharacterToField c.E t) (B.bA k i)
lemma cbt_injective (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Function.Injective (B.automorphicCharacterCombination k t) :=
  cb_injective_of_linearIndependent _ (B.h1 k _ _).1
lemma range_cbt_eq_Sq (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (B.automorphicCharacterCombination k t) = d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
  (range_basisCombination _).trans (B.h1 k _ _).2
lemma cbt_latticeOperatorMatrix_mulVec (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (z : Fin (B.DA k) → Ql c.l) :
    B.automorphicCharacterCombination k t ((B.LatticeOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) = d.TaylorWilesOperatorsBaseChange (Ql c.l) (groupRingCharacterToField c.E t) j (B.automorphicCharacterCombination k t z) :=
  B.cb_latticeOperatorMatrix_mulVec k j _ z
omit B in
lemma Sq_eq (k : c.κ) (t : DiamondGroup c.l d.q d.N) : d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) =
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceFinset d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [AutomorphicTaylorWilesLevelData.AutomorphicBaseChangedLevelForms, AutomorphicTaylorWilesLevelData.AutomorphicTaylorWilesLevelForms, show (groupRingCharacterToField c.E t).comp d.alg = io c.E from groupRingCharacterToField_comp_algebraMap c.E t]
  rfl
omit B in
lemma taylorWiles_operator_mem_constituent (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (x : (c.𝒜 k).X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ (c.𝒜 k).V x) : d.TaylorWilesOperatorsBaseChange (Ql c.l) (groupRingCharacterToField c.E t) j f ∈ (c.𝒜 k).V x := by
  rcases j with j | i
  · have : Finite (Kx j.1.1.1 c.a ⧸ cap (Kx j.1.1.1 c.a) (Kx j.1.1.1 c.a) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))) :=
      (c.finIdx c.L j.1.1.1 c.a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))).1
    exact HeckeOperatorCongruence.tr_sub c.D j.1.1.1 ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x j.1.1.1 j.1.2.1 h f hf)
      (Kx j.1.1.1 c.a) 1 (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1)) hf
  · rw [AutomorphicTaylorWilesLevelData.TaylorWilesOperatorsBaseChange, d.OpQ_inr, AutomorphicTaylorWilesLevelData.Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have := (c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m))).1
    exact HeckeOperatorCongruence.tr_sub c.D (d.w i) ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x (d.w i) (d.taylorWiles_place_good i) h f hf)
      (Par (d.w i) (d.bQ (d.w i))) _ (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m)) hf
def AutomorphicCharacterEigenPiece (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (B.DA k) → Ql c.l) :=
  LinearMap.ker (Matrix.toLin' ((B.eQ k).map (groupRingCharacterToField c.E t)) - 1) ⊓ ((c.𝒜 k).V x).comap (B.automorphicCharacterCombination k t)
lemma mem_Pc_iff {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l} :
    z ∈ B.AutomorphicCharacterEigenPiece k t x ↔ (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z ∧ B.automorphicCharacterCombination k t z ∈ (c.𝒜 k).V x := by
  rw [AutomorphicCharacterEigenPiece, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
    sub_eq_zero, Submodule.mem_comap]
lemma adj_V (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) {y : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)}
    (hy : y ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (B.bA k) (d.OpQ _ d.alg d.χA j))) :
    ∀ z, B.automorphicCharacterCombination k t z ∈ (c.𝒜 k).V x → B.automorphicCharacterCombination k t (y.map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x :=
  adjoin_stable (groupRingCharacterToField c.E t) _ (((c.𝒜 k).V x).comap (B.automorphicCharacterCombination k t)) (by
    rintro _ ⟨j, rfl⟩ z hz
    show B.automorphicCharacterCombination k t ((B.LatticeOperatorMatrix k j).map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x
    rw [B.cbt_latticeOperatorMatrix_mulVec k t j z]
    exact taylorWiles_operator_mem_constituent k t j x hz) hy
lemma e_idem (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    (B.eQ k).map (groupRingCharacterToField c.E t) * (B.eQ k).map (groupRingCharacterToField c.E t) = (B.eQ k).map (groupRingCharacterToField c.E t) := by
  rw [← Matrix.map_mul, (B.h2 k).2.2.1]
lemma e_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) {z : Fin (B.DA k) → Ql c.l}
    (hz : z ∈ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t)))) :
    (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z := by
  obtain ⟨u, rfl⟩ := hz
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_C]
lemma Pc_le_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) :
    B.AutomorphicCharacterEigenPiece k t x ≤ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) := by
  intro z hz
  refine ⟨(B.RQ k).map (groupRingCharacterToField c.E t) *ᵥ z, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, (B.h2 k).2.1]
  exact (B.mem_Pc_iff.1 hz).1
theorem top_pieces (k : c.κ) (t : DiamondGroup c.l d.q d.N) : ∃ s : Finset (c.𝒜 k).X,
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ s, B.AutomorphicCharacterEigenPiece k t x := by
  have hfg : (d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)).FG := by
    rw [← B.range_cbt_eq_Sq, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (B.DA k) → Ql c.l)).map _
  have hS : d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) ≤ ⨆ x, (c.𝒜 k).V x ⊓ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := by
    rw [Sq_eq]
    exact (c.𝒜 k).span _ _ _ (d.q2_adm (groupRingCharacterToField c.E t))
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg _ hS
  refine ⟨s, fun z hz => ?_⟩
  have hez := B.e_range k t hz
  have h1 : B.automorphicCharacterCombination k t z ∈ ⨆ x ∈ s, (c.𝒜 k).V x ⊓ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) :=
    hs (by rw [← B.range_cbt_eq_Sq]; exact ⟨z, rfl⟩)
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1
  obtain ⟨μ, hμ⟩ := h1
  have hz' : ∀ x, ∃ y, B.automorphicCharacterCombination k t y = μ x := fun x => by
    have h2 : (μ x : c.Γ → c.ι → Ql c.l) ∈ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t) := (μ x).2.2
    have h3 : (μ x : c.Γ → c.ι → Ql c.l) ∈ LinearMap.range (B.automorphicCharacterCombination k t) := by
      rw [B.range_cbt_eq_Sq]; exact h2
    exact h3
  choose y hy using hz'
  have e1 : z = ∑ x ∈ s, y x := B.cbt_injective k t (by rw [map_sum]; simp only [hy]; exact hμ.symm)
  have e2 : z = ∑ x ∈ s, (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ y x := by
    rw [← Matrix.mulVec_sum, ← e1, hez]
  rw [e2]
  refine Submodule.sum_mem _ fun x hx => ?_
  refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx (B.mem_Pc_iff.2 ⟨?_, ?_⟩))
  · rw [Matrix.mulVec_mulVec, B.e_idem]
  · exact B.adj_V k t x (B.h2 k).2.2.2 _ (by rw [hy]; exact (μ x).2.1)
def sS (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Finset (c.𝒜 k).X := Classical.choose (B.top_pieces k t)
lemma range_le_iSup_Pc_sS (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ B.sS k t, B.AutomorphicCharacterEigenPiece k t x :=
  Classical.choose_spec (B.top_pieces k t)
def LatticeHeckePoints (k : c.κ) : Type :=
  {p : DiamondGroup c.l d.q d.N × (c.𝒜 k).X // p.2 ∈ B.sS k p.1 ∧ B.AutomorphicCharacterEigenPiece k p.1 p.2 ≠ ⊥}
instance (k : c.κ) : Finite (B.LatticeHeckePoints k) :=
  Finite.of_injective (β := Σ t : DiamondGroup c.l d.q d.N, {x // x ∈ B.sS k t})
    (fun p => ⟨p.1.1, ⟨p.1.2, p.2.1⟩⟩) (by
      rintro ⟨⟨t, x⟩, h⟩ ⟨⟨t', x'⟩, h'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := eq_of_heq e
      simp only [Subtype.mk.injEq] at this
      subst this
      rfl)
lemma range_le_iSup_latticeHeckePoints (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤
      ⨆ p : {p : B.LatticeHeckePoints k // p.1.1 = t}, B.AutomorphicCharacterEigenPiece k p.1.1.1 p.1.1.2 := by
  refine (B.range_le_iSup_Pc_sS k t).trans (iSup₂_le fun x hx => ?_)
  by_cases h : B.AutomorphicCharacterEigenPiece k t x = ⊥
  · rw [h]; exact bot_le
  · exact le_iSup (fun p : {p : B.LatticeHeckePoints k // p.1.1 = t} => B.AutomorphicCharacterEigenPiece k p.1.1.1 p.1.1.2) ⟨⟨(t, x), hx, h⟩, rfl⟩
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (HasSameResidualTraces rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (lift trace_generic_conj)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
lemma basisComb_mem_forms (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l) :
    B.automorphicCharacterCombination k t z ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceFinset d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [← Sq_eq, ← B.range_cbt_eq_Sq]; exact ⟨z, rfl⟩
variable {B} {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l}
lemma cbt_mem_constituent_inf_forms (hz : z ∈ B.AutomorphicCharacterEigenPiece k t x) : B.automorphicCharacterCombination k t z ∈ (c.𝒜 k).V x ⊓
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceFinset d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) :=
  ⟨(B.mem_Pc_iff.1 hz).2, B.basisComb_mem_forms k t z⟩
lemma T_eig (hz : z ∈ B.AutomorphicCharacterEigenPiece k t x) (j : d.JT) :
    (B.LatticeOperatorMatrix k (.inl j)).map (groupRingCharacterToField c.E t) *ᵥ z = c.μ0 k x j.1 • z := by
  apply B.cbt_injective k t
  rw [B.cbt_latticeOperatorMatrix_mulVec, map_smul]
  exact CongruenceIsotypicEigenvalues.eig c.D (c.𝒜 k) (d.q2_adm _) x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 (cbt_mem_constituent_inf_forms hz)
lemma close_T (hz : z ∈ B.AutomorphicCharacterEigenPiece k t x) (h0 : z ≠ 0) (j : d.JT) :
    ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1 :=
  B.eig_close k t z (B.mem_Pc_iff.1 hz).1 h0 (.inl j) _ (T_eig hz j)
theorem congruent_residual_of_mem_Pc (hz : z ∈ B.AutomorphicCharacterEigenPiece k t x) (h0 : z ≠ 0) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) :=
  c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaceFinset fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (close_T hz h0 ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)
variable (B) in
theorem common (hne : B.AutomorphicCharacterEigenPiece k t x ≠ ⊥) : ∃ z ∈ B.AutomorphicCharacterEigenPiece k t x, z ≠ 0 ∧
    ∀ i, ∃ μ : Ql c.l, (B.LatticeOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z := by
  have st : ∀ i : Fin d.q, ∀ z ∈ B.AutomorphicCharacterEigenPiece k t x,
      Matrix.toLin' ((B.LatticeOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) z ∈ B.AutomorphicCharacterEigenPiece k t x := by
    intro i z hz
    obtain ⟨h1, h2⟩ := B.mem_Pc_iff.1 hz
    rw [Matrix.toLin'_apply]
    refine B.mem_Pc_iff.2 ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_comm, Matrix.map_mul, ← Matrix.mulVec_mulVec, h1]
    · rw [B.cbt_latticeOperatorMatrix_mulVec]; exact taylorWiles_operator_mem_constituent k t _ x h2
  let fo : Fin d.q → Module.End (Ql c.l) (B.AutomorphicCharacterEigenPiece k t x) := fun i => (Matrix.toLin' _).restrict (st i)
  have hc : ∀ i i', Commute (fo i) (fo i') := fun i i' => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show Matrix.toLin' ((B.LatticeOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.LatticeOperatorMatrix k (.inr i')).map (groupRingCharacterToField c.E t)) v.1) =
      Matrix.toLin' ((B.LatticeOperatorMatrix k (.inr i')).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.LatticeOperatorMatrix k (.inr i)).map (groupRingCharacterToField c.E t)) v.1)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.latticeOperatorMatrix_mul_comm k (.inr i) (.inr i')]
  have : Nontrivial (B.AutomorphicCharacterEigenPiece k t x) := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨v, hv0, hv⟩ := c.commonEig (Ql c.l) (B.AutomorphicCharacterEigenPiece k t x) (Fin d.q) fo hc inferInstance
  refine ⟨v, v.2, fun e => hv0 (Subtype.ext e), fun i => ?_⟩
  obtain ⟨s, hs⟩ := hv i
  refine ⟨s, ?_⟩
  have := congrArg Subtype.val hs
  rw [← Matrix.toLin'_apply]
  exact this
lemma iso_gen_conjugate (X : GL (Fin c.a) (Ol c.l)) (r : Rep c.a (Ol c.l)) :
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen (cj X r)) (gen r) := Ctx.generic_conj_iso _ _ _
theorem unramified_outside_taylorWiles_primes (hz : z ∈ B.AutomorphicCharacterEigenPiece k t x) (h0 : z ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal)
    (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) (hS : ∀ i, ¬ Same c.F (d.Q.P i) P) : Unram c.L P ((c.𝒜 k).r x) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw, hgd, hap⟩ := (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).2 P hP hO hS hs
    have hap' : ∀ w' ∈ d.TaylorWilesPlaceFinset, Apart c.F w w' := fun w' h => by
      obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h
      exact hap i _ (d.taylorWiles_prime_lies_over i)
    refine ((c.𝒜 k).sph x w P hgd hw ?_).1
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨(cbt_mem_constituent_inf_forms hz).1, ?_⟩, fun e => h0 (B.cbt_injective k t (by rw [e, map_zero]))⟩
    exact CongruenceIsotypicEigenvalues.S_le_Iso' c.D (c.𝒜 k) (d.q2_adm _) hgd hap' (cbt_mem_constituent_inf_forms hz).2
  · exact (c.𝒜 k).inert x P hP hO hs
theorem piece (hTW : AutomorphicTaylorWilesLevelData.TaylorWilesForPiece c d) {τ : Fin d.q → G}
    (hτ : ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1)
    (hne : B.AutomorphicCharacterEigenPiece k t x ≠ ⊥) (X : GL (Fin c.a) (Ol c.l)) (hX : cj X ((c.𝒜 k).r x) ∈ Lifts (Gal c.L) c.ρb) :
    PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P (cj X ((c.𝒜 k).r x)) ∧ (∀ P ∈ c.T, c.S k P (cj X ((c.𝒜 k).r x))) ∧
    ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) (cj X ((c.𝒜 k).r x)) (τ i) (groupRingCharacterToField c.E t (d.groupRingFactorGenerator₃ i)) := by
  obtain ⟨z, hz, h0, hV⟩ := B.common hne
  have hf0 : B.automorphicCharacterCombination k t z ≠ 0 := fun e => h0 (B.cbt_injective k t (by rw [e, map_zero]))
  refine ⟨⟨hX, fun s hs hsL g hg => ?_, fun P hP hO hS g hg => ?_⟩, fun P hP => ?_, fun i => ?_⟩
  · show _ * (gen (cj X _) _).val.trace = (gen (cj X _) _).val.trace
    rw [trace_generic_conj, trace_generic_conj]
    exact (c.𝒜 k).pol x s hs hsL g hg
  · have := unramified_outside_taylorWiles_primes hz h0 hP hO hS g hg
    simp [cj, this]
  · exact c.hS k x d.TaylorWilesPlaceFinset d.bQ _ (d.q2_adm (groupRingCharacterToField c.E t))
      ((Submodule.ne_bot_iff _).2 ⟨_, cbt_mem_constituent_inf_forms hz, hf0⟩) _ hX (iso_gen_conjugate X _) P hP
  · refine hTW τ hτ k x (groupRingCharacterToField c.E t) (B.automorphicCharacterCombination k t z) (groupRingCharacterToField_comp_algebraMap c.E t) hf0 ?_ (fun j => close_T hz h0 j) ?_ _ hX
      (iso_gen_conjugate X _) i
    · refine ⟨(cbt_mem_constituent_inf_forms hz).1, ?_⟩
      show _ ∈ d.AutomorphicBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)
      rw [← B.range_cbt_eq_Sq]; exact ⟨z, rfl⟩
    · intro i
      obtain ⟨μ, hμ⟩ := hV i
      refine ⟨μ, B.eig_close k t z (B.mem_Pc_iff.1 hz).1 h0 (.inr i) μ hμ, 1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 := B.cbt_latticeOperatorMatrix_mulVec k t (.inr i) z
      rw [hμ, map_smul] at h1
      exact h1.symm
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (HasSameResidualTraces Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io lift mat trace_generic_conj)
noncomputable section
section dense
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
def AutomorphicGeometricFrobeniusApart : Set G := {g | ∃ j : d.JT, g = j.1.1.2.2⁻¹}
lemma Dn_sub : AutomorphicGeometricFrobeniusApart d ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j.1)
theorem Dn_dense : (Gal c.L : Set G) ⊆ closure (AutomorphicGeometricFrobeniusApart d) := by
  choose pw hpw hpm using fun w' : Pl c.L => ReducedTraces.exists_prime_mem w'
  exact c.splitDense c.F c.L c.T (d.TaylorWilesPlaceFinset.image pw) (closure (AutomorphicGeometricFrobeniusApart d)) c.res.cm isClosed_closure
    fun w P φ hw hP hB hφ => subset_closure ⟨⟨⟨(w, P, φ), hw, hP, hφ⟩, fun w' hw' =>
      ReducedTraces.apart_of (hpm w') fun hmem =>
        hB (pw w') (Finset.mem_image_of_mem _ hw') (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem)⟩, rfl⟩
end dense
lemma Mt_eq_of_frobenius_eq {c : Ctx} (k : c.κ) (j j' : c.J0) (h : j.1.2.2 = j'.1.2.2) : c.LocalisedHeckeMatrix₃ k j = c.LocalisedHeckeMatrix₃ k j' := by
  have hz : ∀ z ∈ ⨆ x : c.X0 k, c.ConstituentCoordinateSubspace k x.1,
      (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z := by
    intro z hz
    refine Submodule.iSup_induction (fun x : c.X0 k => c.ConstituentCoordinateSubspace k x.1)
      (motive := fun z => (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z) hz ?_ ?_ ?_
    · intro x z hz
      rw [c.hecke_mulVec_eq_smul_of_mem_constituentCoordinateSubspace k x.1 z hz j, c.hecke_mulVec_eq_smul_of_mem_constituentCoordinateSubspace k x.1 z hz j', Ctx.μ0, Ctx.μ0, h]
    · simp
    · intro a b ha hb; rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb]
  have hC : (c.T0 k j * c.C0' k).map (io c.E) = (c.T0 k j' * c.C0' k).map (io c.E) := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.toLin'_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    refine hz _ (c.range_jQ_le_iSup_constituentCoordinateSubspace k ?_)
    rw [c.range_jQ_j0_eq]
    exact ⟨v, by rw [Matrix.toLin'_apply]⟩
  have hC' : c.T0 k j * c.C0' k = c.T0 k j' * c.C0' k :=
    Matrix.map_injective Subtype.val_injective hC
  rw [Ctx.LocalisedHeckeMatrix₃, Ctx.LocalisedHeckeMatrix₃, Matrix.mul_assoc, Matrix.mul_assoc, hC']
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (B : Lat d)
def LatticeFrobeniusHeckeMatrix (k : c.κ) (g : G) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  if h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ then B.LatticeOperatorMatrix k (.inl (Classical.choose h)) else 0
lemma latticeFrobeniusHeckeMatrix_eq_latticeOperatorMatrix (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) :
    B.LatticeFrobeniusHeckeMatrix k g = B.LatticeOperatorMatrix k (.inl (Classical.choose h)) := dif_pos h
lemma cg_X {k : c.κ} (p : B.LatticeHeckePoints k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r p.1.2) := by
  obtain ⟨z, hz, h0, -⟩ := B.common p.2.2
  exact congruent_residual_of_mem_Pc hz h0
def XlQ {k : c.κ} (p : B.LatticeHeckePoints k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
lemma conjugate_XlQ_mem_lifts {k : c.κ} (p : B.LatticeHeckePoints k) : cj (B.XlQ p) ((c.𝒜 k).r p.1.2) ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
def rrQ {k : c.κ} (p : B.LatticeHeckePoints k) : Rep c.a (Ol c.l) := cj (B.XlQ p) ((c.𝒜 k).r p.1.2)
theorem hm (k : c.κ) : ∃ (W : B.LatticeHeckePoints k → Submodule (Ql c.l) (Ql c.l ⊗[OE c.E] (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)))
      (t : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)), (⨆ x, W x = ⊤) ∧ (∀ x, W x ≠ ⊥) ∧
      (∀ g ∈ Gal c.L, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql c.l) w = (gen (B.rrQ x) g).val.trace • w) ∧
      (∀ g ∈ AutomorphicGeometricFrobeniusApart d, t g = t₀m (B.CQ k) (B.RQ k) (B.LatticeFrobeniusHeckeMatrix k g)) ∧
      (∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m') ∧
      ∀ (x : B.LatticeHeckePoints k) (y : PolarisedDeformation.DiamondGroupRing c.E d.q d.N), ∀ w ∈ W x,
        ((y • LinearMap.id : Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))).baseChange (Ql c.l) w =
          groupRingCharacterToField c.E x.1.1 y • w := by
  refine heckeModule_build c.hmext c.res.fd c.L (B.h2 k).1 (fun p : B.LatticeHeckePoints k => p.1.1) (fun p => B.rrQ p)
    (fun p => (B.conjugate_XlQ_mem_lifts p).1) (fun p => B.AutomorphicCharacterEigenPiece k p.1.1 p.1.2) (fun p => p.2.2) (fun p => B.Pc_le_range k _ _)
    (B.range_le_iSup_latticeHeckePoints k) (AutomorphicGeometricFrobeniusApart d) (Dn_sub d) (Dn_dense d) (B.LatticeFrobeniusHeckeMatrix k) ?_ ?_
  · rintro g h s
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [← Matrix.map_mul, ← Matrix.map_mul, B.latticeFrobeniusHeckeMatrix_eq_latticeOperatorMatrix k h', B.incl_mul_retract_mul_hecke_mul_incl]
  · rintro g h p z hz
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [B.latticeFrobeniusHeckeMatrix_eq_latticeOperatorMatrix k h', T_eig hz, rrQ, trace_generic_conj, Ctx.μ0, ← Classical.choose_spec h']
lemma t₀_apply (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    t₀m (B.CQ k) (B.RQ k) (B.LatticeFrobeniusHeckeMatrix k g) m =
      (B.RQ k * mat (B.bA k) (c.SphericalHeckeOperator _ (Classical.choose h).1.1.1) * B.CQ k) *ᵥ m := by
  rw [B.latticeFrobeniusHeckeMatrix_eq_latticeOperatorMatrix k h]; rfl
theorem aug_Dn (k : c.κ) {g : G} (hg : g ∈ AutomorphicGeometricFrobeniusApart d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    (fun j => PolarisedDeformation.aug c.E d.q d.N (t₀m (B.CQ k) (B.RQ k) (B.LatticeFrobeniusHeckeMatrix k g) m j)) =
      c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j) := by
  have h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := hg
  have h' : ∃ j : c.J0, g = j.1.2.2⁻¹ := ⟨(Classical.choose h).1, Classical.choose_spec h⟩
  rw [c.t0_Dn k g h', Ctx.t00, dif_pos h', B.t₀_apply k h, Matrix.toLin'_apply]
  have e : c.LocalisedHeckeMatrix₃ k (Classical.choose h') = c.LocalisedHeckeMatrix₃ k (Classical.choose h).1 :=
    Mt_eq_of_frobenius_eq k _ _ (inv_injective ((Classical.choose_spec h').symm.trans (Classical.choose_spec h)))
  rw [e, ← B.h4 k]
  funext i
  exact RingHom.map_mulVec (PolarisedDeformation.aug c.E d.q d.N).toRingHom _ m i
theorem cong_Dn (k k' : c.κ) {g : G} (hg : g ∈ AutomorphicGeometricFrobeniusApart d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (i : Fin c.dd) :
    t₀m (B.CQ k) (B.RQ k) (B.LatticeFrobeniusHeckeMatrix k g) m i - t₀m (B.CQ k') (B.RQ k') (B.LatticeFrobeniusHeckeMatrix k' g) m i ∈
      PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  have h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := hg
  rw [B.t₀_apply k h, B.t₀_apply k' h]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun s _ => ?_
  rw [← sub_mul]
  exact Ideal.mul_mem_right _ _ (B.h5 k k' _ i s)
end Lat
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems.TaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (pow_small)
noncomputable section
section ext
variable {c : Ctx} {d : AutomorphicTaylorWilesLevelData c}
lemma l_mem : algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  Ideal.subset_span ⟨c.l, by simpa using norm_l_lt, rfl⟩
theorem cong_ext (t t' : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hD : ∀ g ∈ AutomorphicGeometricFrobeniusApart d, ∀ m i, t g m i - t' g m i ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (h1 : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t g' m - t g m = ((c.l : OE c.E) ^ n) • m')
    (h2 : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t' g' m - t' g m = ((c.l : OE c.E) ^ n) • m') {g : G} (hg : g ∈ Gal c.L) (m) (i) :
    t g m i - t' g m i ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  obtain ⟨U, hU, e1⟩ := h1 g hg 1
  obtain ⟨U', hU', e2⟩ := h2 g hg 1
  obtain ⟨g', ⟨hgU, hgU'⟩, hgD⟩ := mem_closure_iff_nhds.1 (Dn_dense d hg) (U ∩ U') (Filter.inter_mem hU hU')
  obtain ⟨m1, f1⟩ := e1 g' hgU (Dn_sub d hgD) m
  obtain ⟨m2, f2⟩ := e2 g' hgU' (Dn_sub d hgD) m
  have g1 := congrFun f1 i
  have g2 := congrFun f2 i
  simp only [Pi.sub_apply, Pi.smul_apply, pow_one] at g1 g2
  have key : t g m i - t' g m i = (t g' m i - t' g' m i) -
      algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) * m1 i +
      algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) * m2 i := by
    rw [← Algebra.smul_def, ← Algebra.smul_def, ← g1, ← g2]; ring
  rw [key]
  exact add_mem (sub_mem (hD g' hgD m i) (Ideal.mul_mem_right _ _ l_mem)) (Ideal.mul_mem_right _ _ l_mem)
theorem aug_ext (k : c.κ) (t : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hD : ∀ g ∈ AutomorphicGeometricFrobeniusApart d, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N (t g m j)) = c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j))
    (h1 : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t g' m - t g m = ((c.l : OE c.E) ^ n) • m') {g : G} (hg : g ∈ Gal c.L) (m) :
    (fun j => PolarisedDeformation.aug c.E d.q d.N (t g m j)) = c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j) := by
  funext i
  set am : Fin c.dd → OE c.E := fun j => PolarisedDeformation.aug c.E d.q d.N (m j) with ham
  have hb : ∀ n : ℕ, ‖((PolarisedDeformation.aug c.E d.q d.N (t g m i) - c.t0 k g am i : OE c.E) : Ql c.l)‖ ≤ ‖(c.l : Ql c.l)‖ ^ n := by
    intro n
    obtain ⟨U, hU, e1⟩ := h1 g hg n
    obtain ⟨U', hU', e2⟩ := c.t0_cont k g hg n
    obtain ⟨g', ⟨hgU, hgU'⟩, hgD⟩ := mem_closure_iff_nhds.1 (Dn_dense d hg) (U ∩ U') (Filter.inter_mem hU hU')
    obtain ⟨m1, f1⟩ := e1 g' hgU (Dn_sub d hgD) m
    obtain ⟨m2, f2⟩ := e2 g' hgU' (Dn_sub d hgD) am
    have g1 := congrFun f1 i
    have g2 := congrFun f2 i
    have g3 := congrFun (hD g' hgD m) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at g1 g2 g3
    have g1' := congrArg (PolarisedDeformation.aug c.E d.q d.N) g1
    rw [map_sub, map_smul, smul_eq_mul] at g1'
    have key : PolarisedDeformation.aug c.E d.q d.N (t g m i) - c.t0 k g am i =
        (c.l : OE c.E) ^ n * (m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i)) := by
      rw [mul_sub, ← g1', ← g2, g3]; ring
    rw [key]
    have e : (((c.l : OE c.E) ^ n * (m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i)) : OE c.E) : Ql c.l) =
        (c.l : Ql c.l) ^ n * ((m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i) : OE c.E) : Ql c.l) := by
      push_cast; rfl
    rw [e, norm_mul, norm_pow]
    have h3 : ‖((m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i) : OE c.E) : Ql c.l)‖ ≤ 1 :=
      mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 (m2 i - PolarisedDeformation.aug c.E d.q d.N (m1 i)).2).2
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h3
  have h0 := pow_small norm_l_lt hb (norm_nonneg _)
  have h1' : ((PolarisedDeformation.aug c.E d.q d.N (t g m i) - c.t0 k g am i : OE c.E) : Ql c.l) = 0 :=
    norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
  exact sub_eq_zero.1 (Subtype.ext h1')
end ext
theorem QHM_of_taylorWilesForPiece {c : Ctx} {d : AutomorphicTaylorWilesLevelData c} (hTW : AutomorphicTaylorWilesLevelData.TaylorWilesForPiece c d) (hT : AutomorphicTaylorWilesLevelData.TauEx c d) : AutomorphicTaylorWilesLevelData.TaylorWilesLevelHeckeModules c d := by
  intro hL
  obtain ⟨B⟩ := lat_of hL
  obtain ⟨τ, hτ⟩ := hT
  choose W t htop hne hact hDn hcont hdia using fun k => B.hm k
  let M : ∀ k, PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := fun k =>
    { X := B.LatticeHeckePoints k, fin := inferInstance, r := fun p => B.rrQ p, W := W k, top := htop k, ne := hne k,
      t := t k, act := hact k }
  refine ⟨M, τ, fun i => (hτ i).1, fun k x => ?_, fun k g hg m => ?_, fun k k' g hg m j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Lat.piece hTW hτ x.2.2 (B.XlQ x) (B.conjugate_XlQ_mem_lifts x)
    exact ⟨h1, h2, fun i => ⟨_, h3 i, fun w hw => hdia k x _ w hw⟩⟩
  · exact aug_ext k (t k) (fun g hg m => by rw [hDn k g hg]; exact B.aug_Dn k hg m) (hcont k) hg m
  · exact cong_ext (t k) (t k') (fun g hg m i => by
      rw [hDn k g hg, hDn k' g hg]; exact B.cong_Dn k k' hg m i) (hcont k) (hcont k') hg m j
end
end LR.HeckeModuleSystems.TaylorWilesLattices
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (rc)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma q3_ℓ_surj (i : Fin d.q) : ∃ y, Valued.v y = 1 ∧ d.ℓ (d.w i) y = 1 := by
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact this.2.2 1
theorem tauEx (c : Ctx) (d : AutomorphicTaylorWilesLevelData c) : TauEx c d := by
  have h : ∀ i, ∃ τ : G, τ ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) τ) = 1 := by
    intro i
    obtain ⟨y, hy, hl⟩ := d.q3_ℓ_surj i
    have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    obtain ⟨g, hg, hr, hI, -⟩ := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWiles_prime_lies_over i)).2.1 (Units.mk0 y hy0)
    exact ⟨g, ⟨hI hy, hg.2⟩, by rw [hr]; exact hl⟩
  choose τ hτ using h
  exact ⟨τ, hτ⟩
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Fv Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io)
noncomputable section
section gen
variable {l : ℕ} [Fact l.Prime] {Γ ι : Type}
open _root_.TameTaylorWilesSystems.IntegralEigenvalues₂
end gen
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l)
lemma q4_pow (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    (AddMonoidAlgebra.single δ 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ^ (c.l ^ d.N) = 1 := by
  rw [AddMonoidAlgebra.single_pow, one_pow]
  have : (c.l ^ d.N) • δ = 0 := by
    funext i
    simp
  rw [this]; rfl
lemma psi_single_mem (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    ψ (AddMonoidAlgebra.single δ 1) ∈ Ol c.l := by
  have h : ψ (AddMonoidAlgebra.single δ 1) ^ (c.l ^ d.N) = 1 := by rw [← map_pow, q4_pow, map_one]
  have h1 : ‖ψ (AddMonoidAlgebra.single δ 1)‖ ^ (c.l ^ d.N) = 1 := by rw [← norm_pow, h, NormOneClass.norm_one]
  exact mem_padicClosureIntegers_iff_norm_le_one₂.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (pow_pos (Fact.out : c.l.Prime).pos _).ne').1 h1).le
variable {ψ}
lemma psi_alg (hψ : ψ.comp d.alg = io c.E) (o : OE c.E) : ψ (d.alg o) = (o : Ql c.l) :=
  RingHom.congr_fun hψ o
lemma psi_mem (hψ : ψ.comp d.alg = io c.E) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) : ψ x ∈ Ol c.l := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single δ o =>
    have e : (AddMonoidAlgebra.single δ o : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = d.alg o * AddMonoidAlgebra.single δ 1 := by
      show _ = AddMonoidAlgebra.single 0 o * AddMonoidAlgebra.single δ 1
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [e, map_mul]
    refine mul_mem ?_ (d.psi_single_mem ψ δ)
    rw [d.psi_alg hψ]
    exact (coefficientRingInclusion₂ c.E o).2
def groupRingHomIntegralValued (hψ : ψ.comp d.alg = io c.E) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ol c.l :=
  ψ.codRestrict (Ol c.l) (d.psi_mem hψ)
lemma res_single (hψ : ψ.comp d.alg = io c.E) (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    residue (Ol c.l) (d.groupRingHomIntegralValued hψ (AddMonoidAlgebra.single δ 1)) = 1 := by
  have h1 : (residue (Ol c.l) (d.groupRingHomIntegralValued hψ (AddMonoidAlgebra.single δ 1))) ^ (c.l ^ d.N) = 1 := by
    rw [← map_pow, ← map_pow, q4_pow, map_one, map_one]
  have h2 := sub_pow_char_pow (R := kl c.l) (p := c.l) (n := d.N)
    (x := residue (Ol c.l) (d.groupRingHomIntegralValued hψ (AddMonoidAlgebra.single δ 1))) (y := 1)
  rw [h1, one_pow, sub_self] at h2
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : c.l.Prime).pos d.N).ne' |>.1 h2)
lemma χA_single (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    ∃ δ, d.χA v j y = AddMonoidAlgebra.single δ 1 := by
  unfold χA
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
lemma res_χA (hψ : ψ.comp d.alg = io c.E) (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    residue (Ol c.l) (d.groupRingHomIntegralValued hψ (d.χA v j y)) = 1 := by
  obtain ⟨δ, e⟩ := d.χA_single v j y
  rw [e, res_single]
lemma chi_close (hψ : ψ.comp d.alg = io c.E) (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    ‖ψ (d.χA v j y) - 1‖ < 1 := by
  have h := (ReducedTraces.res_eq_iff (d.groupRingHomIntegralValued hψ (d.χA v j y)) 1).1 (by rw [res_χA, map_one])
  have h2 : ‖((d.groupRingHomIntegralValued hψ (d.χA v j y) : Ol c.l) : Ql c.l) - 1‖ < 1 := by simpa using h
  exact h2
lemma res_alg (hψ : ψ.comp d.alg = io c.E) :
    (residue (Ol c.l)).comp ((d.groupRingHomIntegralValued hψ).comp d.alg) = rs c.E := by
  ext o
  have : d.groupRingHomIntegralValued hψ (d.alg o) = coefficientRingInclusion₂ c.E o := Subtype.ext (d.psi_alg hψ o)
  simp only [RingHom.comp_apply, this, LocalLiftingRing.coefficientResidue_eq_residue_inclusion]
lemma op_sub (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (Ol c.l).subtype (d.OpQ (Ol c.l) ((d.groupRingHomIntegralValued hψ).comp d.alg) (fun v j y => d.groupRingHomIntegralValued hψ (d.χA v j y)) j g) =
      d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) j (pf (Ol c.l).subtype g) :=
  d.map_OpQ_apply _ _ (Ol c.l).subtype j g
lemma op_res (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (residue (Ol c.l)) (d.OpQ (Ol c.l) ((d.groupRingHomIntegralValued hψ).comp d.alg) (fun v j y => d.groupRingHomIntegralValued hψ (d.χA v j y)) j g) =
      d.OpQ (kl c.l) (rs c.E) 1 j (pf (residue (Ol c.l)) g) := by
  have e2 : (fun (v : Pl c.L) (j : Fin c.a) (y : Fv v) => residue (Ol c.l) (d.groupRingHomIntegralValued hψ (d.χA v j y))) = 1 := by
    funext v j y
    exact d.res_χA hψ v j y
  rw [d.map_OpQ_apply, d.res_alg hψ, e2]
theorem exists_scaling_reduction_mem_LQk (k : c.κ) (x : (c.𝒜 k).X) (hψ : ψ.comp d.alg = io c.E) {f : c.Γ → c.ι → Ql c.l} (hf0 : f ≠ 0)
    (hf : f ∈ (c.𝒜 k).V x ⊓ d.AutomorphicTaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)))
    (hT : ∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1)
    (hV : ∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
      ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) :
    ∃ (ft : c.Γ → c.ι → Ol c.l) (e : Ql c.l), e ≠ 0 ∧ pf (Ol c.l).subtype ft = e • f ∧
      pf (residue (Ol c.l)) ft ≠ 0 ∧ pf (residue (Ol c.l)) ft ∈ d.LQk k := by
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceFinset d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [AutomorphicTaylorWilesLevelForms, hψ] at h
    exact h
  obtain ⟨ft, e, he, hft, hb0, -⟩ := CongruenceReductionIso.scale c.D c.automorphicFormsBaseChange (c.𝒜 k) hA hfS hf0
  refine ⟨ft, e, he, hft, hb0, ?_, ?_⟩
  · have h2 : pf (Ol c.l).subtype ft ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceFinset d.bQ
        (fun v j y => ψ (d.χA v j y)) := by
      rw [hft]; exact Submodule.smul_mem _ _ hfS
    exact ResidualLifting.red_mem c.D hA (fun v _ j y _ => d.chi_close hψ v j y) h2
  · refine (Submodule.mem_iInf _).2 fun j => ?_
    rcases j with j | i
    · let t' : Ol c.l := (((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace
      have hf1 : f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceFinset d.bQ
          (fun v j y => ψ (d.χA v j y)) := ⟨hf.1, hfS⟩
      have he1 := CongruenceIsotypicEigenvalues.eig c.D (c.𝒜 k) hA x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec j.1.1.1) j.1.2.2.2 hf1
      have h1 : (((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inl j)) - (t' : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ 1)
          (pf (Ol c.l).subtype ft) = 0 := by
        rw [hft, map_smul, pow_one]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        rw [OpQ_inl, Ctx.SphericalHeckeOperator, he1, ReducedTraces.trace_gen, sub_self, smul_zero]
      have h2 := red_pow (d.op_sub hψ (.inl j)) (d.op_res hψ (.inl j)) t' 1 h1
      have h3 : residue (Ol c.l) t' = rs c.E (d.aQ (.inl j)) := by
        rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
        have := hT j
        rw [ReducedTraces.trace_gen] at this
        exact this
      rw [h3] at h2
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, h2⟩
    · obtain ⟨μ, hμ, n, hn⟩ := hV i
      have hμm : μ ∈ Ol c.l := by
        have h1 : μ - (d.xv i : Ql c.l) ∈ Ol c.l := mem_padicClosureIntegers_iff_norm_le_one₂.2 hμ.le
        have h2 : (d.xv i : Ql c.l) ∈ Ol c.l := (coefficientRingInclusion₂ c.E (d.xv i)).2
        simpa using add_mem h1 h2
      let m : Ol c.l := ⟨μ, hμm⟩
      have h1 : (((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inr i)) - (m : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ n)
          (pf (Ol c.l).subtype ft) = 0 := by
        rw [hft, map_smul]
        have : ((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inr i)) - (m : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ n =
          (d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n := rfl
        rw [this, hn, smul_zero]
      have h2 := red_pow (d.op_sub hψ (.inr i)) (d.op_res hψ (.inr i)) m n h1
      have h3 : residue (Ol c.l) m = rs c.E (d.aQ (.inr i)) := by
        rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
        exact hμ
      rw [h3] at h2
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, h2⟩
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.FixedVectorLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems (Adm Fv Pl)
export _root_.TameTaylorWilesSystems.ResidualLifting (admissible_update_iwahori)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.ResidualOperators₂ hiding S_fd residualForms_le_iwahoriFixed S_lift sphericalHecke_comm_residualForms sphericalHecke_mem_residualForms iwahoriHecke_mem_residualForms inv_K rep_K
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces _root_.AutomorphyLifting.LR.EigenvalueComparison _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.AutomorphyLifting.LR.LevelFormsLifting
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem ps_gen {l : ℕ} [Fact l.Prime] {E : Cf l} {Δ : Subgroup Γ} (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L} (hw : w ∈ Q) (hb : ∀ x, b w x < a)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X) {P : Ideal Zb}
    (hP : Ov w P) {f : Γ → ι → Ql l} (hf0 : f ≠ 0) (hf1 : f ∈ 𝒜.V x)
    (hfS : f ∈ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b χ)
    {ft : Γ → ι → Ol l} {e : Ql l} (hft : pf (Ol l).subtype ft = e • f)
    (hb0 : pf (residue (Ol l)) ft ≠ 0) (Ls : Finset (Fin a)) (αb : kl l)
    (hnil : ∀ s ∈ Ls, ∃ M : ℕ, ((hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - αb • 1) ^ M)
      (pf (residue (Ol l)) ft) = 0)
    (hreg : ∀ j j', b w j ≠ b w j' → ∃ y, Valued.v y = 1 ∧ χ w ⟨b w j, hb j⟩ y ≠ χ w ⟨b w j', hb j'⟩ y)
    (hi : Irr (Gal L) (red (𝒜.r x))) :
    ∃ co : Fin (a + 1) → Ol l, (∀ j, residue (Ol l) (co j) ≠ 0) ∧
      (∀ s ∈ Ls, residue (Ol l) (co s.succ) / residue (Ol l) (co s.castSucc) = αb) ∧
      PSg w P (𝒜.r x) ϖ (fun j => χ w ⟨b w j, hb j⟩) fun j =>
        (Ideal.absNorm w.asIdeal : Ql l) ^ j.val * (co j.succ : Ql l) / (co j.castSucc : Ql l) := by
  have hA2 := admissible_update_iwahori hQ w hb
  have hS2 := forms_le_forms_update_iwahori D (Δ := Δ) (τ := fun g => (τ g).map ((↑) : OE E → Ql l)) hQ hw hb
  have hχ2 : ∀ v ∈ Q, ∀ j y, Valued.v y = 1 →
      ‖(Function.update χ w fun x => χ w ⟨b w x, hb x⟩) v j y - 1‖ < 1 := by
    intro v hv j y hy
    by_cases e : v = w
    · subst e
      rw [Function.update_self]
      exact hχ1 v hv _ y hy
    · rw [Function.update_of_ne e]
      exact hχ1 v hv j y hy
  have hft2 : pf (Ol l).subtype ft ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q
      (Function.update b w fun x => x.val) (Function.update χ w fun x => χ w ⟨b w x, hb x⟩) := by
    rw [hft]
    exact Submodule.smul_mem _ _ ⟨hf1, hS2 hfS⟩
  obtain ⟨f2, co, hf2, hf20, hco, hrat⟩ := lift_fix D hFm hH1 𝒜 hA2 hw (Function.update_self _ _ _)
    hχ2 hq hϖ x hft2 hb0 Ls αb hnil
  have h1 := (HeckeStableSubspaces.rep_Q D 𝒜).1
  have hinvQ := HeckeStableSubspaces.inv_Q D 𝒜
  have hI1 := HeckeOperatorCongruence.S_le_Iso_at D h1 hinvQ hQ hw hfS
  have hI2 := HeckeOperatorCongruence.S_le_Iso_at D h1 hinvQ hA2 hw hf2.2
  rw [Function.update_self, Function.update_self] at hI2
  simp only [Function.update_self] at hco
  let u : ℕ → Ql l := fun j => if h : j < a + 1 then (co ⟨j, h⟩ : Ql l) else 1
  have hu : ∀ j (h : j < a + 1), u j = co ⟨j, h⟩ := fun j h => dif_pos h
  have hco0 : ∀ i, (co i : Ql l) ≠ 0 := fun i h => (hco i).1 (by
    have : co i = 0 := Subtype.ext h
    rw [this, map_zero])
  have hps := 𝒜.ps x w P ϖ (b w) hb (χ w) u hi (hQ.1 w hw).1 hP hϖ (hQ.1 w hw).2.1 (hQ.1 w hw).2.2.2 hreg
    ((Submodule.ne_bot_iff _).2 ⟨f, ⟨hf1, hI1⟩, hf0⟩) f2 ⟨hf2.1, hI2⟩ hf20 (fun j hj => by
      have hj' : j < a + 1 := by omega
      rw [hu j hj']
      exact ⟨hco0 _, (hco ⟨j, hj'⟩).2⟩)
  refine ⟨co, fun j => (hco j).1, hrat, ?_⟩
  convert hps using 2
  rename_i j
  have e1 : u (j.val + 1) = co j.succ := hu _ (by omega)
  have e2 : u j.val = co j.castSucc := hu _ (by omega)
  rw [e1, e2]
end
end LR.FixedVectorLifting
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.FixedVectorLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
export _root_.TameTaylorWilesSystems (Fv rc)
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {L : Fld} [NumberField L]
end
end LR.FixedVectorLifting
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Fv rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (blk)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma ℓ_surj (i : Fin d.q) (m : ZMod (c.l ^ d.N)) : ∃ y, Valued.v y = 1 ∧ d.ℓ (d.w i) y = m := by
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact this.2.2 m
lemma tame_log (i : Fin d.q) : IsTameChar (d.w i)
    (fun y => (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) := by
  obtain ⟨h1, h2⟩ := d.ℓ_spec (d.w i) ⟨i, rfl⟩
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · show (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) 1)) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = 1
    rw [h2 1 (by simp)]; simp [AddMonoidAlgebra.one_def]
  · show (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) (x * y))) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = _
    rw [h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]
  · show (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) x)) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = 1
    rw [h2 x hx]; simp [AddMonoidAlgebra.one_def]
lemma χA_w (i : Fin d.q) (j : Fin c.a) (y : Fv (d.w i)) : d.χA (d.w i) j y =
    if j.val = blk c.a (d.n i) then AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1 else 1 := by
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  simp only [χA, dif_pos h, d.idx_w i h]
lemma character_at_taylorWiles_place_eq_ite (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (i : Fin d.q) (j : Fin c.a) (y : Fv (d.w i)) :
    ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.bQ_lt_rank i j⟩ y) = if j.val + d.n i < c.a then 1 else
      ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := by
  rw [χA_w]
  have e := d.bQ_apply_w_eq_ite i
  by_cases hn : d.n i = c.a
  · have h0 : d.bQ (d.w i) j = 0 := by rw [e, if_pos hn]; rfl
    have hb : blk c.a (d.n i) = 0 := by simp [blk, hn]
    have h1 : ¬ j.val + d.n i < c.a := by omega
    simp only [h0, hb, if_true, if_neg h1]
  · have h0 : d.bQ (d.w i) j = b2 c.a (d.n i) j := by rw [e, if_neg hn]
    have hb : blk c.a (d.n i) = 1 := by simp [blk, hn]
    by_cases h1 : j.val + d.n i < c.a
    · simp [h0, hb, b2, h1]
    · simp [h0, hb, b2, h1]
lemma bQ_eq_of_iff (i : Fin d.q) {j j' : Fin c.a} (h : j.val + d.n i < c.a ↔ j'.val + d.n i < c.a) :
    d.bQ (d.w i) j = d.bQ (d.w i) j' := by
  rw [d.bQ_apply_w_eq_ite i]
  split_ifs
  · rfl
  · simp only [b2, h]
lemma residue_alpha_ne_zero (i : Fin d.q) : rs c.E (d.Q.α i) ≠ 0 := by
  intro h0
  have h1 := d.ok.eig i
  rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at h1
  have h2 := Matrix.det_eq_sign_charpoly_coeff (c.ρb (d.Q.φ i)).val
  rw [h1, mul_zero] at h2
  exact (Matrix.isUnits_det_units (c.ρb (d.Q.φ i))).ne_zero h2
theorem taylorWilesForPieceCases_false (c : Ctx) (d : AutomorphicTaylorWilesLevelData c) : TaylorWilesForPieceCases c d false := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hne
  have hne' : ψ (d.groupRingFactorGenerator₃ i) ≠ 1 := fun e => by simpa using hne.1 e
  obtain ⟨ft, e, -, hft, hb0, hy⟩ := d.exists_scaling_reduction_mem_LQk k x hψ hf0 hf hT hV
  have hnil := fun s hs => ((taylorWilesResidualStep_holds₃ c d) k i _ hy).1 s hs
  obtain ⟨y₁, hy₁, hℓ⟩ := d.ℓ_surj i 1
  obtain ⟨ψ₁, hψdef⟩ : ∃ ψ₁ : Fv (d.w i) → Ql c.l,
      ψ₁ = fun y => ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := ⟨_, rfl⟩
  have hψ₁ : ψ₁ y₁ ≠ 1 := by rw [hψdef]; beta_reduce; rw [hℓ]; exact hne'
  have hT₁ : IsTameChar (d.w i) ψ₁ := by rw [hψdef]; exact GroupRingTwist.tame_map ψ (d.tame_log i)
  have hχ : ∀ j y, ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.bQ_lt_rank i j⟩ y) =
      if j.val + d.n i < c.a then 1 else ψ₁ y := fun j y => by rw [hψdef]; exact d.character_at_taylorWiles_place_eq_ite ψ i j y
  have hreg : ∀ j j', d.bQ (d.w i) j ≠ d.bQ (d.w i) j' → ∃ y, Valued.v y = 1 ∧
      ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.bQ_lt_rank i j⟩ y) ≠
        ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j', d.bQ_lt_rank i j'⟩ y) := by
    intro j j' hb
    refine ⟨y₁, hy₁, ?_⟩
    rw [hχ, hχ]
    by_cases h1 : j.val + d.n i < c.a <;> by_cases h2 : j'.val + d.n i < c.a
    · exact absurd (d.bQ_eq_of_iff i (iff_of_true h1 h2)) hb
    · rw [if_pos h1, if_neg h2]; exact hψ₁.symm
    · rw [if_neg h1, if_pos h2]; exact hψ₁
    · exact absurd (d.bQ_eq_of_iff i (iff_of_false h1 h2)) hb
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceFinset d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [AutomorphicTaylorWilesLevelForms, hψ] at h
    exact h
  obtain ⟨co, hc0, hrat, hPS⟩ := FixedVectorLifting.ps_gen c.D c.automorphicFormsBaseChange c.h1 (c.𝒜 k) (d.q2_adm ψ) (d.w_mem i) (d.bQ_lt_rank i)
    (fun v _ j y _ => d.chi_close hψ v j y) (Or.inl (d.norm_one i)) (d.ϖ_spec i).2 x (d.taylorWiles_prime_lies_over i) hf0 hf.1 hfS hft
    hb0 (lastIndices c.a (d.n i)) (d.αb i) hnil hreg
    (_root_.TameTaylorWilesSystems.CommonEigenvectors.irr_of_tr c.apos ((c.𝒜 k).cont x).1.red c.res.ovr.1 c.residual_irreducible_on_Gal fun g hg => by
      obtain ⟨X, hX⟩ := hiso
      have e := congrArg (fun M : GL (Fin c.a) (Ql c.l) => M.val.trace) (hX g hg)
      simp only [Units.val_mul, Matrix.trace_units_conj, _root_.TameTaylorWilesSystems.ReducedTraces.trace_gen] at e
      rw [← hσ.2 g hg, _root_.TameTaylorWilesSystems.ReducedTraces.trace_red, _root_.TameTaylorWilesSystems.ReducedTraces.trace_red, Subtype.ext e])
  have hq1 : (Ideal.absNorm (d.w i).asIdeal : kl c.l) = 1 := d.norm_one i
  have hz : ∀ j : Fin c.a, ∃ z : Ol c.l, (z : Ql c.l) =
      (Ideal.absNorm (d.w i).asIdeal : Ql c.l) ^ j.val * (co j.succ : Ql c.l) / (co j.castSucc : Ql c.l) ∧
      residue (Ol c.l) z = residue (Ol c.l) (co j.succ) / residue (Ol c.l) (co j.castSucc) := fun j => by
    obtain ⟨z, h1, h2⟩ := ResidualLifting.div_O ((Ideal.absNorm (d.w i).asIdeal : Ol c.l) ^ j.val * co j.succ)
      (co j.castSucc) (hc0 _)
    refine ⟨z, ?_, ?_⟩
    · rw [h1]; push_cast; rfl
    · rw [h2, map_mul, map_pow, map_natCast, hq1, one_pow, one_mul]
  choose cO hcO hcR using hz
  have hPS2 : PSg (d.w i) (d.Q.P i) σ (d.ϖ (d.w i)) (fun j => if j.val + d.n i < c.a then 1 else ψ₁)
      fun j => (cO j : Ql c.l) := by
    have h := ResidualLifting.principalSeriesType_of_iso hPS hiso
    have e1 : (fun j : Fin c.a => (cO j : Ql c.l)) = fun j =>
        (Ideal.absNorm (d.w i).asIdeal : Ql c.l) ^ j.val * (co j.succ : Ql c.l) / (co j.castSucc : Ql c.l) :=
      funext hcO
    have e2 : (fun j : Fin c.a => if j.val + d.n i < c.a then (1 : Fv (d.w i) → Ql c.l) else ψ₁) =
        fun j y => ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.bQ_lt_rank i j⟩ y) := by
      funext j y
      rw [hχ]
      split_ifs <;> rfl
    rw [e1, e2]
    exact h
  have hrc := (d.ϖ_spec i).1.symm
  have hD := ((c.galConj c.L).2 (d.Q.P i) _ _ (d.taylorWiles_prime_lies_over i).1 (d.w_frob i) (d.w_frob i)).1
  have hloc : (d.Q.φ i)⁻¹ ∈ loc c.L (d.Q.P i) := ⟨Subgroup.inv_mem _ hD, Subgroup.inv_mem _ (d.w_frob i).1⟩
  have hroots := ResidualLifting.charpoly_roots_of_principalSeriesType hσ hPS2 hloc hrc
  have hlast : ∀ s ∈ lastIndices c.a (d.n i), residue (Ol c.l) (cO s) = d.αb i := fun s hs => by
    rw [hcR]; exact hrat s hs
  have hfirst := ResidualLifting.first_not (d.n_le i) (fun j => residue (Ol c.l) (cO j)) (d.αb i)
    (by rw [← hroots]; rfl) hlast
  have hα1 : residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.Q.α i)) ≠ 0 := d.residue_alpha_ne_zero i
  obtain ⟨z, hz1, hz2⟩ := ResidualLifting.div_O 1 (coefficientRingInclusion₂ c.E (d.Q.α i)) hα1
  have hz1' : (z : Ql c.l) = (d.Q.α i : Ql c.l)⁻¹ := by
    rw [hz1]; simp; rfl
  have hz2' : residue (Ol c.l) z = d.αb i := by
    rw [hz2, map_one, one_div]; rfl
  have hα : (d.Q.α i : Ql c.l) ≠ 0 := fun h => hα1 (by
    have : coefficientRingInclusion₂ c.E (d.Q.α i) = 0 := Subtype.ext h
    rw [this, map_zero])
  have R := c.tw0ram c.l c.a c.L (d.w i) (d.Q.P i) σ (d.ϖ (d.w i)) (d.n i) ψ₁ (fun j => (cO j : Ql c.l))
    (d.Q.φ i) (τ i) (d.Q.α i) c.rc (d.taylorWiles_prime_lies_over i) hσ.1 (d.ϖ_spec i).2 hT₁ ⟨y₁, hy₁, hψ₁⟩ hPS2 (d.w_frob i) hrc hα
    (fun j hj => by
      rw [← hz1']
      exact (ReducedTraces.res_eq_iff _ _).1 ((hlast j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).trans hz2'.symm))
    (fun j hj => by
      rw [← hz1']
      exact fun h => hfirst j hj (((ReducedTraces.res_eq_iff _ _).2 h).trans hz2'))
    (hτ i).1
  have e3 : ψ₁ (rc (d.w i) (d.Q.P i) (τ i)) = ψ (d.groupRingFactorGenerator₃ i) := by
    rw [hψdef]; beta_reduce; rw [(hτ i).2]; rfl
  rw [e3] at R
  exact R
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Iso cap)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (changeCoeff_injective)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma single_eq_groupRingFactorGenerator_pow₃ (i : Fin d.q) (m : ZMod (c.l ^ d.N)) :
    (AddMonoidAlgebra.single (Pi.single i m) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = d.groupRingFactorGenerator₃ i ^ m.val := by
  rw [groupRingFactorGenerator₃, AddMonoidAlgebra.single_pow, one_pow]
  congr 1
  rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
omit d in
lemma unram_of_iso {σ r : Rep c.a (Ol c.l)} {P : Ideal Zb} (hiso : AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen r))
    (hU : Unram c.L P r) : Unram c.L P σ := by
  intro g hg
  obtain ⟨X, hX⟩ := hiso
  have h1 : gen r g = 1 := by simp [gen, hU g hg]
  have h2 := hX g hg.2
  rw [h1] at h2
  have h3 : gen σ g = 1 := by
    have := congrArg (fun M => X⁻¹ * M * X) h2
    simp only [inv_mul_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one] at this
    simpa [← mul_assoc] using this.symm
  ext i j
  have := congrArg (fun M : GL (Fin c.a) (Ql c.l) => M.val i j) h3
  simp only [gen, Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Units.val_one] at this
  simp only [Units.val_one, Matrix.one_apply] at this ⊢
  split_ifs at this ⊢ <;> simpa using this
theorem taylorWilesForPieceCases_true (c : Ctx) (d : AutomorphicTaylorWilesLevelData c) : TaylorWilesForPieceCases c d true := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hi
  have hψi : ψ (d.groupRingFactorGenerator₃ i) = 1 := hi.2 rfl
  rw [hψi]
  refine c.tw0unr c.l c.a c.L (d.Q.P i) (d.Q.φ i) (τ i) (d.Q.α i) σ (d.ok.max i) hσ.1 (d.w_frob i)
    (unram_of_iso (c := c) hiso ?_) (hτ i).1
  set Tr : Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
    hkR (c.D.tr (d.w i) (Ql c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 with hTr
  have hfin : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a _ _ 1).1
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceFinset d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [AutomorphicTaylorWilesLevelForms, hψ] at h
    exact h
  have hchi : chB (d.w i) (d.bQ (d.w i)) (fun j y => ψ (d.χA (d.w i) j y)) = 1 := by
    ext h
    simp only [chB, Pi.one_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [χA_w]
    split_ifs
    · rw [single_eq_groupRingFactorGenerator_pow₃, map_pow, hψi, one_pow]
    · exact map_one ψ
  have hfI : f ∈ Iso (c.D.tr (d.w i) (Ql c.l) c.ι) (Par (d.w i) (d.bQ (d.w i))) 1 := by
    have := HeckeOperatorCongruence.S_le_Iso_at c.D (by simp [(c.𝒜 k).rep.1]) (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h])
      hA (d.w_mem i) hfS
    rwa [hchi] at this
  refine (c.𝒜 k).sph x (d.w i) (d.Q.P i) (d.taylorWiles_place_good i) (d.taylorWiles_prime_lies_over i) ?_ |>.1
  rw [Submodule.ne_bot_iff]
  refine ⟨Tr f, ⟨?_, hecke_trace_mem_invariants hfin hfI⟩, ?_⟩
  · exact doubleCoset_hecke_mem_of_stable _ _ (fun h m hm => (c.𝒜 k).stab x (d.w i) (d.taylorWiles_place_good i) h m hm) _ _ _ _ hf.1
  · intro h0
    obtain ⟨ft, e, he, hft, hred0, hred⟩ := d.exists_scaling_reduction_mem_LQk k x hψ hf0 hf hT hV
    apply hred0
    refine ((taylorWilesResidualStep_holds₃ c d k i _ hred).2 ?_)
    have h1 : pf (residue (Ol c.l)) (hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i)))
        1 1 ft) = hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
          (pf (residue (Ol c.l)) ft) := by
      have := hk_pushforward' c.D c.ι (Ol c.l) (kl c.l) (d.w i) _ _ 1 1 (residue (Ol c.l)) hfin ft
      simp only [Pi.one_apply, map_one] at this
      exact this
    have h2 : pf (Ol c.l).subtype (hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i)))
        1 1 ft) = Tr (pf (Ol c.l).subtype ft) := by
      have := hk_pushforward' c.D c.ι (Ol c.l) (Ql c.l) (d.w i) _ _ 1 1 (Ol c.l).subtype hfin ft
      simp only [Pi.one_apply, map_one] at this
      exact this
    have h3 : hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 ft = 0 := by
      apply changeCoeff_injective (Ol c.l).subtype Subtype.val_injective
      rw [h2, hft, map_smul, h0, smul_zero]
      ext; simp [pf]
    rw [← h1, h3]
    ext; simp [pf]
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem taylorWiles_systems_of_taylorWilesSystemAtDatum (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (hQ : ∀ (c : HeckeModuleSystems.Ctx) (d : HeckeModuleSystems.AutomorphicTaylorWilesLevelData c), HeckeModuleSystems.AutomorphicTaylorWilesLevelData.TaylorWilesSystemAtDatum c d) : T.TaylorWilesSystemExists := by
  intro l a _ E F L _ T ρb Γ _ U Δ' D ι _ _ κ _ τ 𝒜 S hres heig hcard hcong hS hex
  let c : HeckeModuleSystems.Ctx := ⟨l, a, E, F, L, T, ρb, Γ, U, Δ', D, ι, κ, τ, 𝒜, S, hres, heig, hcard, hcong, hS, hex, hFm, hLoc,
    ParahoricHeckeTheory.finIdx, hH1, hH2, hTW, hRc, hHM, TaylorWilesLevels.splitDense, TaylorWilesLevels.lift, TaylorWilesLevels.jointTri, TaylorWilesLevels.hkS, TaylorWilesLevels.hkC, TaylorWilesLevels.groupRingCompleteLocal_restated,
    TaylorWilesLevels.commonEig, TaylorWilesLevels.nilRed, TaylorWilesLevels.hyp, TaylorWilesLevels.tameLog, TaylorWilesLevels.tW0unr, TaylorWilesLevels.tW0ram, TaylorWilesLevels.irrGen, TaylorWilesLevels.galConj⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨c.dd, c.M0, ⟨HeckeModuleSystems.baseLevelRankPos_holds c, HeckeModuleSystems.m0Base c, ⟨a, fun N hN q Q hOk => ?_⟩⟩, fun k => HeckeModuleSystems.baseLevelOccurrence_holds c k⟩
  exact hQ c ⟨q, N, Q, hOk, TaylorWilesLevels.galQ, (Nat.lt_pow_self hl).le.trans (Nat.pow_le_pow_right (by omega) hN)⟩
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem HeckeModuleSystems.AutomorphicTaylorWilesLevelData.taylorWilesForPiece_holds₃ (c : HeckeModuleSystems.Ctx) (d : HeckeModuleSystems.AutomorphicTaylorWilesLevelData c) : HeckeModuleSystems.AutomorphicTaylorWilesLevelData.TaylorWilesForPiece c d := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
  by_cases h : ψ (d.groupRingFactorGenerator₃ i) = 1
  · exact HeckeModuleSystems.AutomorphicTaylorWilesLevelData.taylorWilesForPieceCases_true c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i ⟨fun _ => rfl, fun _ => h⟩
  · exact HeckeModuleSystems.AutomorphicTaylorWilesLevelData.taylorWilesForPieceCases_false c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
      ⟨fun h' => absurd h' h, fun h' => absurd h' Bool.false_ne_true⟩
theorem HeckeModuleSystems.AutomorphicTaylorWilesLevelData.taylorWilesSystemAtDatum_holds (c : HeckeModuleSystems.Ctx) (d : HeckeModuleSystems.AutomorphicTaylorWilesLevelData c) : HeckeModuleSystems.AutomorphicTaylorWilesLevelData.TaylorWilesSystemAtDatum c d :=
  HeckeModuleSystems.TaylorWilesLattices.QHM_of_taylorWilesForPiece (HeckeModuleSystems.AutomorphicTaylorWilesLevelData.taylorWilesForPiece_holds₃ c d) (HeckeModuleSystems.AutomorphicTaylorWilesLevelData.tauEx c d) (HeckeModuleSystems.AutomorphicTaylorWilesLevelData.qLoc c d (HeckeModuleSystems.AutomorphicTaylorWilesLevelData.trsBij c d))
theorem taylorWiles_systems (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) : T.TaylorWilesSystemExists :=
  taylorWiles_systems_of_taylorWilesSystemAtDatum hFm hLoc hH1 hH2 hTW hRc hHM HeckeModuleSystems.AutomorphicTaylorWilesLevelData.taylorWilesSystemAtDatum_holds
end
end LR
end
end AutomorphyLifting
end
