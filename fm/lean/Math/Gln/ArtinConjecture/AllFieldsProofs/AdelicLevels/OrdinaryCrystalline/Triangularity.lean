import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineSlopes.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.FrobeniusCoefficients
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopeZeroMultiplicity.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedRepresentation.Existence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusFixedPeriods.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.Uniqueness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.WeilDeligneExistence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open DworkFamily.St ArtinGalois.Data
open scoped Matrix
namespace ArtinAllFieldsProofs.SlopesEqualWeights
variable {p : ℕ} [Fact p.Prime]

theorem b14 : LemmaB1_4 :=
  ArtinGalois.AutomorphyLiftingGlobalData.crystallineSlopeLemmaOfCount_holds ArtinGalois.AutomorphyLiftingGlobalData.slNonneg_holds (ArtinGalois.AutomorphyLiftingGlobalData.j_cnt_holds ArtinGalois.AutomorphyLiftingGlobalData.unrRepEx_holds ArtinGalois.AutomorphyLiftingGlobalData.fixFS_holds)

def tw {n : ℕ} (c : ℤ) (W : LocalGaloisMatrixFunction p n) : LocalGaloisMatrixFunction p n := fun g =>
  Units.map (algebraMap (PadicAlgClosure p) (Matrix (Fin n) (Fin n) (PadicAlgClosure p))).toMonoidHom (PadicHodge.epsL g ^ c) * W g

theorem tw_val {n : ℕ} (c : ℤ) (W : LocalGaloisMatrixFunction p n) (g : Γ p) :
    (tw c W g).val = ((PadicHodge.epsL g ^ c : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) • (W g).val := by
  rw [tw, Units.val_mul, Algebra.smul_def]; rfl

theorem tw_crys {n : ℕ} {H : Subgroup (Γ p)} (c : ℤ) {W : LocalGaloisMatrixFunction p n} (hc : IsCrystallineRep H W) : IsCrystallineRep H (tw c W) :=
  ((PadicHodge.local_admissibility_laws p).twist n H W (tw c W) c fun g _ => tw_val c W g).1 hc

theorem tw_ht {n : ℕ} {H : Subgroup (Γ p)} (c : ℤ) (W : LocalGaloisMatrixFunction p n) (γ : Γ p) (M : Multiset ℤ) (h : HasHodgeTateWeightMultiset H W γ M) :
    HasHodgeTateWeightMultiset H (tw c W) γ (M.map fun x => x - c) := by
  intro j
  have e : HodgeTateSpace H (tw c W) γ j = HodgeTateSpace H W γ (j + c) :=
    ((PadicHodge.local_admissibility_laws p).twist n H W (tw c W) c fun g _ => tw_val c W g).2.2.2 γ j
  rw [e, ← h (j + c)]
  have := Multiset.count_map_eq_count' (fun x => x - c) M (fun x y e => by simpa using e) (j + c)
  simpa using this

theorem roots_smul {n : ℕ} (c : PadicAlgClosure p) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  obtain ⟨Y, hY⟩ := PolarisedDeformation.ha2.tri n A
  set T := (Y : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) * A * (↑Y⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) with hT
  have e1 : A.charpoly = T.charpoly := by rw [hT, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have e2 : (c • A).charpoly = (c • T).charpoly := by
    rw [hT, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have r : ∀ (B : Matrix (Fin n) (Fin n) (PadicAlgClosure p)), B.BlockTriangular id →
      B.charpoly.roots = (Finset.univ : Finset (Fin n)).val.map fun a => B a a := by
    intro B hB
    rw [Matrix.charpoly_of_isUpperTriangular B hB, Finset.prod_eq_multiset_prod,
      show ((Finset.univ : Finset (Fin n)).val.map fun a => Polynomial.X - Polynomial.C (B a a)) =
        ((Finset.univ : Finset (Fin n)).val.map fun a => B a a).map (fun a => Polynomial.X - Polynomial.C a) by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [e1, e2, r T hY, r (c • T) (fun i j h => by simp [hY h]), Multiset.map_map]
  rfl

theorem tw_slopes {n : ℕ} {H : Subgroup (Γ p)} (c : ℤ) {W : LocalGaloisMatrixFunction p n} {s : Multiset ℝ} (hs : Slopes H W s) :
    Slopes H (tw c W) (s.map fun x => x + (c : ℝ)) := by
  obtain ⟨r, N, hwd, hsl⟩ := hs
  refine ⟨_, N, PhiModuleTheory.G.wdTwist p n H W (tw c W) c r N (fun g _ => tw_val c W g) hwd, fun γ hγ f hf hd => ?_⟩
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (p : PadicAlgClosure p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have hU : IsUnit (r γ) := (SemistableCompatibility.wd_str n H W r N hwd).2.1 γ hγ ⟨0, f, hd⟩
  rw [hsl γ hγ f hf hd, roots_smul _ (zpow_ne_zero _ hp0), Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α hα => ?_
  obtain ⟨hα0, -⟩ := ArtinGaloisProofs.UnramifiedSlopeZero.root_inv _ hU hα
  simp only [Function.comp_apply]
  rw [norm_mul, norm_zpow, ArtinGaloisProofs.B3break.norm_p, PhiModuleTheory.G.WeilGroupDegree.weilDegree_eq_sub hd,
    Real.logb_mul (zpow_ne_zero _ (inv_ne_zero (by positivity))) (norm_ne_zero_iff.2 hα0), inv_zpow, ← zpow_neg,
    ← Real.rpow_intCast, Real.logb_rpow (by linarith) hp.ne']
  push_cast
  field_simp
  ring

theorem ex_slopes {n : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p n} (hc : IsCrystallineRep H W) : ∃ s, Slopes H W s := by
  obtain ⟨r, hr⟩ := ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p n H H W hc.1 le_rfl hc
  exact (ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p n H W).2.1 r 0 hr

theorem ex_ht {n : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p n} (hc : IsCrystallineRep H W) (γ : Γ p) :
    ∃ M, HasHodgeTateWeightMultiset H W γ M := by
  obtain ⟨M, -, hM⟩ := ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc)).2 γ
  exact ⟨M, hM⟩

theorem ht_uniq {n : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p n} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHodgeTateWeightMultiset H W γ M) (h' : HasHodgeTateWeightMultiset H W γ M') : M = M' :=
  Multiset.ext.2 fun a => (h a).trans (h' a).symm

theorem slope_one {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p 1} (hc : IsCrystallineRep H W) (hM : ∀ γ, HasHodgeTateWeightMultiset H W γ {0})
    {s : Multiset ℝ} (hs : Slopes H W s) : (0 : ℝ) ∈ s := by
  have hτ : ∀ g ∈ H, (ArtinGaloisProofs.UnramifiedSlopeZero.dualRepresentation W g).val = (W g)⁻¹.valᵀ := fun _ _ => rfl
  have L := (PadicHodge.local_admissibility_laws p).dual 1 H W (ArtinGaloisProofs.UnramifiedSlopeZero.dualRepresentation W) hτ
  have hcτ : IsCrystallineRep H (ArtinGaloisProofs.UnramifiedSlopeZero.dualRepresentation W) := L.1 hc
  have hle : ∀ γ M, HasHodgeTateWeightMultiset H W γ M → ∀ m ∈ M, m ≤ 0 := fun γ M h m hm => by
    rw [ht_uniq h (hM γ)] at hm; simp_all
  have hle' : ∀ γ M, HasHodgeTateWeightMultiset H (ArtinGaloisProofs.UnramifiedSlopeZero.dualRepresentation W) γ M → ∀ m ∈ M, m ≤ 0 := fun γ M h m hm => by
    have h0 := (L.2.2 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc))).2 γ {0} (hM γ)
    rw [ht_uniq h h0] at hm; simp_all
  obtain ⟨r, N, hwd, hsl⟩ := hs
  have hwd' := SemistableCompatibility.wd_dual 1 H W _ r N hτ hwd
  obtain ⟨s', hs'⟩ := ex_slopes hcτ
  obtain ⟨γ, hγ, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hc.1.1
  have h1 := ArtinGalois.AutomorphyLiftingGlobalData.slNonneg_holds p 1 H W hc hle s ⟨r, N, hwd, hsl⟩
  have h2 := ArtinGalois.AutomorphyLiftingGlobalData.slNonneg_holds p 1 H _ hcτ hle' s' hs'
  obtain ⟨r', N', hwd'', hsl'⟩ := hs'
  have e2 := hsl' γ hγ f hf hd
  rw [(ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p 1 H _).1 r' N' _ _ hwd'' hwd' γ hγ 0 f hd] at e2
  have hU : IsUnit (r γ) := (SemistableCompatibility.wd_str 1 H W r N hwd).2.1 γ hγ ⟨0, f, hd⟩
  have e1 := hsl γ hγ f hf hd
  have hcard : s.card = 1 := by
    rw [e1, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hcard
  obtain ⟨α, hα, hxα⟩ := Multiset.mem_map.1 (show x ∈ _ from e1 ▸ Multiset.mem_singleton_self x)
  obtain ⟨-, hα'⟩ := ArtinGaloisProofs.UnramifiedSlopeZero.root_inv _ hU hα
  have h3 := h2 _ (by rw [e2]; exact Multiset.mem_map_of_mem _ hα')
  rw [norm_inv, Real.logb_inv, neg_div, hxα] at h3
  have : x = 0 := le_antisymm (by linarith) (h1 x (Multiset.mem_singleton_self x))
  simp [this]

theorem split {m : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p (m + 1)} (hc : IsCrystallineRep H W) (M : Multiset ℤ)
    (hM : ∀ γ, HasHodgeTateWeightMultiset H W γ M) (hle : ∀ x ∈ M, x ≤ 0) (h0 : M.count 0 = 1) {s : Multiset ℝ} (hs : Slopes H W s)
    (hs0 : (0 : ℝ) ∈ s) :
    ∃ (X : GL (Fin (m + 1)) (PadicAlgClosure p)) (U₁ : LocalGaloisMatrixFunction p m) (U₂ : LocalGaloisMatrixFunction p 1),
      (∀ g ∈ H, ∃ c, (X * W g * X⁻¹).val =
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (U₁ g).val c 0 (U₂ g).val)) ∧
      (∀ g ∈ H, PadicHodge.Deg g 0 0 → U₂ g = 1) ∧ IsCrystallineRep H U₁ ∧ (∀ γ, HasHodgeTateWeightMultiset H U₁ γ (M.erase 0)) ∧
      ∀ s₁, Slopes H U₁ s₁ → s₁ = s.erase 0 := by
  classical
  obtain ⟨-, hcnt⟩ := b14 p _ H W hc (fun γ M' h m hm => hle m (by rwa [ht_uniq h (hM γ)] at hm)) ⟨s, hs⟩ s hs
  have hL : PadicHodge.IsHodgeTateLocal H W := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc)
  have hub : UnrQuot H W ≤ 1 := by
    obtain ⟨w, hw, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal hL (hM 1)
    refine ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.unr_le _ hc.1 1 w hb ?_
    rw [← hw, Multiset.count_map] at h0
    exact le_of_eq ((congrArg Multiset.card (Multiset.filter_congr fun k _ => eq_comm)).trans h0)
  have hlb : 1 ≤ UnrQuot H W := hcnt ▸ Multiset.one_le_count_iff_mem.2 hs0
  let S : Set ℕ := {e | ∃ V : Submodule (PadicAlgClosure p) (Fin (m + 1) → PadicAlgClosure p), (∀ g ∈ H, ∀ v ∈ V, (W g).val *ᵥ v ∈ V) ∧
    (∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (W g).val *ᵥ x - x ∈ V) ∧
      Module.finrank (PadicAlgClosure p) ((Fin (m + 1) → PadicAlgClosure p) ⧸ V) = e}
  have hne : S.Nonempty := ⟨0, ⊤, fun _ _ _ _ => Submodule.mem_top, fun _ _ _ _ => Submodule.mem_top, by
    have := Submodule.finrank_quotient_add_finrank (⊤ : Submodule (PadicAlgClosure p) (Fin (m + 1) → PadicAlgClosure p))
    rw [finrank_top] at this
    omega⟩
  have hbd : BddAbove S := ⟨m + 1, fun e ⟨V, _, _, he⟩ => by
    rw [← he]; exact (Submodule.finrank_quotient_le V).trans (by simp)⟩
  obtain ⟨V, hV1, hV2, hV3⟩ := Nat.sSup_mem hne hbd
  have hV4 : Module.finrank (PadicAlgClosure p) ((Fin (m + 1) → PadicAlgClosure p) ⧸ V) = 1 := hV3.trans (le_antisymm hub hlb)
  have hk : Module.finrank (PadicAlgClosure p) V = m := by
    have := Submodule.finrank_quotient_add_finrank V
    rw [Module.finrank_fin_fun, hV4] at this
    omega
  obtain ⟨C, hC⟩ := V.exists_isCompl
  have hCe : Module.finrank (PadicAlgClosure p) C = 1 := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fin_fun, hk] at this
    omega
  let bV := Module.finBasisOfFinrankEq (PadicAlgClosure p) V hk
  let bC := Module.finBasisOfFinrankEq (PadicAlgClosure p) C hCe
  let b : Module.Basis (Fin m ⊕ Fin 1) (PadicAlgClosure p) (Fin (m + 1) → PadicAlgClosure p) :=
    (bV.prod bC).map (Submodule.prodEquivOfIsCompl V C hC)
  have b_inl : ∀ j, b (Sum.inl j) = (bV j : Fin (m + 1) → PadicAlgClosure p) := fun j => by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  have repr_V : ∀ v ∈ V, ∀ i, b.repr v (Sum.inr i) = 0 := fun v hv i => by
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left V C hC ⟨v, hv⟩]
    simp
  let b' := b.reindex finSumFinEquiv
  let std := Pi.basisFun (PadicAlgClosure p) (Fin (m + 1))
  let X : GL (Fin (m + 1)) (PadicAlgClosure p) := ⟨b'.toMatrix std, std.toMatrix b',
    b'.toMatrix_mul_toMatrix_flip std, std.toMatrix_mul_toMatrix_flip b'⟩
  let Mg : Γ p → Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) (PadicAlgClosure p) := fun g i j => b.repr ((W g).val *ᵥ b j) i
  have hX : ∀ g, (X * W g * X⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Mg g) := fun g => by
    have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' std b' std (Matrix.mulVecLin (W g).val)
    rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h
    rw [Units.val_mul, Units.val_mul]
    change b'.toMatrix std * (W g).val * std.toMatrix b' = _
    rw [h]
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp [b', Mg]
  have h21 : ∀ g ∈ H, Matrix.toBlocks₂₁ (Mg g) = 0 := fun g hg => by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Mg, Matrix.zero_apply]
    exact repr_V _ (hV1 g hg _ (by rw [b_inl j]; exact (bV j).2)) i
  have hdet : ∀ g ∈ H, IsUnit (Matrix.toBlocks₁₁ (Mg g)).det ∧ IsUnit (Matrix.toBlocks₂₂ (Mg g)).det := fun g hg => by
    have u : IsUnit (Mg g).det := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 (X * W g * X⁻¹).isUnit
      rwa [hX, Matrix.det_reindex_self] at this
    rw [← Matrix.fromBlocks_toBlocks (Mg g), h21 g hg, Matrix.det_fromBlocks_zero₂₁] at u
    exact ⟨isUnit_of_mul_isUnit_left u, isUnit_of_mul_isUnit_right u⟩
  let U₁ : LocalGaloisMatrixFunction p m := fun g => ArtinGaloisProofs.UnramifiedSlopeZero.gu (Matrix.toBlocks₁₁ (Mg g))
  let U₂ : LocalGaloisMatrixFunction p 1 := fun g => ArtinGaloisProofs.UnramifiedSlopeZero.gu (Matrix.toBlocks₂₂ (Mg g))
  have v1 : ∀ g ∈ H, (U₁ g).val = Matrix.toBlocks₁₁ (Mg g) := fun g hg =>
    ArtinGaloisProofs.UnramifiedSlopeZero.gu_val_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hdet g hg).1)
  have v2 : ∀ g ∈ H, (U₂ g).val = Matrix.toBlocks₂₂ (Mg g) := fun g hg =>
    ArtinGaloisProofs.UnramifiedSlopeZero.gu_val_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hdet g hg).2)
  have hblk : ∀ g ∈ H, ∃ c, (X * W g * X⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (U₁ g).val c 0 (U₂ g).val) := fun g hg =>
    ⟨Matrix.toBlocks₁₂ (Mg g), by rw [hX, v1 g hg, v2 g hg, ← h21 g hg, Matrix.fromBlocks_toBlocks]⟩
  have hunr : ∀ g ∈ H, PadicHodge.Deg g 0 0 → U₂ g = 1 := fun g hg hd => by
    apply Units.ext
    rw [v2 g hg, Units.val_one]
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Mg, Matrix.one_apply]
    have h := repr_V _ (hV2 g hg hd (b (Sum.inr j))) i
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h
    rw [h, b.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  obtain ⟨hc1, hc2, hsl, hht⟩ :=
    ArtinGalois.AutomorphyLiftingGlobalData.slopesAdditiveOfSlopesUnique_holds ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p m 1 H W U₁ U₂ X hc hblk
  refine ⟨X, U₁, U₂, hblk, hunr, hc1, fun γ => ?_, fun s₁ hs₁ => ?_⟩
  · obtain ⟨M₁, hM₁⟩ := ex_ht hc1 γ
    have e := ht_uniq (hM γ) (hht γ M₁ _ hM₁ (((PadicHodge.local_admissibility_laws p).unr 1 H U₂ hc2.1 hunr).2 γ))
    have e' : M.erase 0 = M₁ := by
      rw [e, show Multiset.replicate 1 (0 : ℤ) = {0} from Multiset.replicate_one 0, add_comm,
        Multiset.singleton_add, Multiset.erase_cons_head]
    rw [e']; exact hM₁
  · obtain ⟨s₂, hs₂⟩ := ex_slopes hc2
    have e2 := ArtinGaloisProofs.UnramifiedSlopeZero.unrZero ArtinGalois.AutomorphyLiftingGlobalData.slNonneg_holds p 1 H U₂ hc2 hunr s₂ hs₂
    have e3 := (ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p (m + 1) H W).2.2.1 s (s₁ + s₂) hs (hsl s₁ s₂ hs₁ hs₂)
    rw [e3, e2, Multiset.replicate_one, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]

theorem univ_snoc {α : Type} {m : ℕ} (F : Fin (m + 1) → α) :
    (Finset.univ : Finset (Fin (m + 1))).val.map F =
      F (Fin.last m) ::ₘ (Finset.univ : Finset (Fin m)).val.map fun i => F i.castSucc := by
  rw [Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
  rfl

theorem sum_inr {m : ℕ} (t : Fin 1) : finSumFinEquiv (Sum.inr t : Fin m ⊕ Fin 1) = Fin.last m := by
  apply Fin.ext; simp

theorem symm_cast {m : ℕ} (i : Fin m) : finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin m ⊕ Fin 1) := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; simp

theorem symm_last {m : ℕ} : finSumFinEquiv.symm (Fin.last m) = (Sum.inr 0 : Fin m ⊕ Fin 1) := by
  rw [Equiv.symm_apply_eq, sum_inr]

theorem tri : ∀ (m : ℕ) (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p m) (v : Fin m → ℤ), StrictMono v → IsCrystallineRep H W →
    (∀ γ, HasHodgeTateWeightMultiset H W γ ((Finset.univ : Finset (Fin m)).val.map v)) →
    (∀ s, Slopes H W s → ∀ i : Fin m, 0 < (i : ℕ) → ((-v i : ℤ) : ℝ) ∈ s) →
    ∃ X : GL (Fin m) (PadicAlgClosure p), (∀ g ∈ H, ∀ i j, j < i → (X * W g * X⁻¹).val i j = 0) ∧
      ∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ i, (X * W g * X⁻¹).val i i = ((PadicHodge.epsL g ^ (-v i) : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) := by
  classical
  intro m
  induction m with
  | zero => exact fun H W v _ _ _ _ => ⟨1, fun g _ i => i.elim0, fun g _ _ i => i.elim0⟩
  | succ m ih =>
    intro H W v hv hc hM hsl
    set c := v (Fin.last m) with hcdef
    set v' : Fin m → ℤ := fun i => v i.castSucc - c with hv'
    have hM' : ∀ γ, HasHodgeTateWeightMultiset H (tw c W) γ (0 ::ₘ (Finset.univ : Finset (Fin m)).val.map v') := fun γ => by
      have := tw_ht c W γ _ (hM γ)
      rw [univ_snoc, Multiset.map_cons, Multiset.map_map, ← hcdef, sub_self] at this
      exact this
    have hneg : ∀ i, v' i < 0 := fun i => sub_neg.2 (hv (Fin.castSucc_lt_last i))
    obtain ⟨s, hs⟩ := ex_slopes hc
    have hs' := tw_slopes c hs
    have hs0 : (0 : ℝ) ∈ s.map fun x => x + (c : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact slope_one (tw_crys c hc) (fun γ => by simpa using hM' γ) hs'
      · exact Multiset.mem_map.2 ⟨_, hsl s hs (Fin.last m) (by simpa using hm), by simp [hcdef]⟩
    have hcount : (0 ::ₘ (Finset.univ : Finset (Fin m)).val.map v').count 0 = 1 := by
      rw [Multiset.count_cons_self, Multiset.count_eq_zero.2]
      intro h
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
      exact (hneg i).ne hi
    obtain ⟨X, U₁, U₂, hblk, hunr, hc1, hht1, hsl1⟩ := split (tw_crys c hc) _ hM' (fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | h
      · exact le_rfl
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
        exact (hneg i).le) hcount hs' hs0
    obtain ⟨X₁, ht, hd⟩ := ih H U₁ v' (fun a b h => sub_lt_sub_right (hv (Fin.castSucc_lt_castSucc_iff.2 h)) c) hc1
      (fun γ => by simpa using hht1 γ) (fun s₁ hs₁ i hi => by
        rw [hsl1 s₁ hs₁]
        refine (Multiset.mem_erase_of_ne ?_).2 (Multiset.mem_map.2 ⟨_, hsl s hs i.castSucc hi, ?_⟩)
        · exact_mod_cast neg_ne_zero.2 (hneg i).ne
        · simp only [hv']; push_cast; ring)
    let R : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) (PadicAlgClosure p) → Matrix (Fin (m + 1)) (Fin (m + 1)) (PadicAlgClosure p) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
    have Rmul : ∀ A B, R A * R B = R (A * B) := fun A B => by
      simp [R, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have Rone : R 1 = 1 := by simp [R, Matrix.reindex_apply]
    let Y : GL (Fin (m + 1)) (PadicAlgClosure p) := ⟨R (Matrix.fromBlocks X₁.val 0 0 1), R (Matrix.fromBlocks (X₁⁻¹).val 0 0 1),
      by rw [Rmul, Matrix.fromBlocks_multiply]; simpa [← Units.val_mul] using Rone,
      by rw [Rmul, Matrix.fromBlocks_multiply]; simpa [← Units.val_mul] using Rone⟩
    have key : ∀ g ∈ H, ∃ d, (Y * X * W g * (Y * X)⁻¹).val = ((PadicHodge.epsL g ^ (-c) : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) •
        R (Matrix.fromBlocks (X₁ * U₁ g * X₁⁻¹).val d 0 (U₂ g).val) := fun g hg => by
      obtain ⟨d, hd'⟩ := hblk g hg
      refine ⟨X₁.val * d, ?_⟩
      have e1 : (W g).val = ((PadicHodge.epsL g ^ (-c) : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) • (tw c W g).val := by
        rw [tw_val, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      have e2 : (Y * X * W g * (Y * X)⁻¹).val = ((PadicHodge.epsL g ^ (-c) : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) •
          (Y.val * (X * tw c W g * X⁻¹).val * (Y⁻¹).val) := by
        simp only [mul_inv_rev, Units.val_mul]
        rw [e1]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [e2, hd']
      congr 1
      change R _ * R _ * R _ = R _
      rw [Rmul, Rmul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Units.val_mul]
    refine ⟨Y * X, fun g hg i j hji => ?_, fun g hg hdeg i => ?_⟩
    · obtain ⟨d, e⟩ := key g hg
      rw [e]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hji (lt_irrefl _)
        | cast j => simp [R, Matrix.reindex_apply, symm_cast, symm_last, Matrix.smul_apply]
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd hji (not_lt.2 (Fin.le_last _))
        | cast j =>
          have := ht g hg i j (by simpa using hji)
          simp only [Matrix.smul_apply, R, Matrix.reindex_apply, Matrix.submatrix_apply, symm_cast,
            Matrix.fromBlocks_apply₁₁, this, smul_zero]
    · obtain ⟨d, e⟩ := key g hg
      rw [e]
      induction i using Fin.lastCases with
      | last => simp [R, Matrix.reindex_apply, symm_last, Matrix.smul_apply, hunr g hg hdeg, hcdef]
      | cast i =>
        simp only [Matrix.smul_apply, R, Matrix.reindex_apply, Matrix.submatrix_apply, symm_cast,
          Matrix.fromBlocks_apply₁₁, hd g hg hdeg i, smul_eq_mul, ← Units.val_mul, ← zpow_add]
        rw [show -c + -v' i = -v i.castSucc by simp only [hv']; ring]

end ArtinAllFieldsProofs.SlopesEqualWeights
