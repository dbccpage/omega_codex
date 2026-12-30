import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BaseLevelLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.EigenvalueHypothesis
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (b2_mono)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma w_inj : Function.Injective d.w := by
  intro i j e
  by_contra h
  refine d.w_apart i j (Ne.symm h) (d.Q.P i) (d.Q.P i) (d.taylorWilesPlace_under_prime i) (e ▸ d.taylorWilesPlace_under_prime i) ?_
  exact ⟨1, one_mem _, (one_smul _ _).symm⟩
lemma idx_w (i : Fin d.q) (h : ∃ i', d.w i' = d.w i) : d.idx (d.w i) h = i :=
  d.w_inj (d.w_idx _ h)
lemma blockIndex_taylorWilesPlace (i : Fin d.q) : d.bQ (d.w i) = if d.n i = c.a then 0 else b2 c.a (d.n i) := by
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  simp only [bQ, dif_pos h, d.idx_w i h]
lemma parahoric_blockIndex_eq_twoBlock (i : Fin d.q) : Par (d.w i) (d.bQ (d.w i)) = Par (d.w i) (b2 c.a (d.n i)) := by
  rw [blockIndex_taylorWilesPlace]
  split_ifs with h
  · refine par_congr fun x y => ?_
    simp only [b2, h, Pi.zero_apply, lt_self_iff_false, false_iff]
    have := x.2
    have := y.2
    split_ifs <;> omega
  · rfl
lemma n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
lemma blockIndex_taylorWilesPlace_monotone (i : Fin d.q) : Monotone (d.bQ (d.w i)) := by
  rw [blockIndex_taylorWilesPlace]
  split_ifs
  · exact monotone_const
  · exact b2_mono _ _
lemma blockIndex_taylorWilesPlace_lt (i : Fin d.q) (x : Fin c.a) : d.bQ (d.w i) x < c.a := by
  have := x.2
  have := d.n_le i
  rw [blockIndex_taylorWilesPlace]
  split_ifs with h
  · simpa using by omega
  · simp only [b2]
    split_ifs <;> omega
lemma frob_gal (i : Fin d.q) : (d.Q.φ i)⁻¹ ∈ Gal c.L :=
  inv_mem (d.w_frob i).1
lemma β_card (i : Fin d.q) : (d.β i).card = c.a := by
  rw [β, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
lemma taylorWilesPlaceHypotheses_holds (i : Fin d.q) : d.TaylorWilesPlaceHypotheses i := by
  have hfin : Finite (rs c.E).range := by
    by_contra h
    have h' := not_finite_iff_infinite.1 h
    have := c.card
    rw [Nat.card_eq_zero_of_infinite] at this
    exact absurd this (Nat.not_lt_zero _)
  refine ⟨hfin, fun b hb => ?_, ?_, d.β_card i, rfl, c.card⟩
  · exact c.eig _ (d.frob_gal i) b (Polynomial.isRoot_of_mem_roots hb)
  · obtain ⟨x, hx⟩ : rs c.E (d.Q.α i) ∈ (rs c.E).range := ⟨_, rfl⟩
    by_cases h0 : rs c.E (d.Q.α i) = 0
    · rw [αb, h0, inv_zero]; exact zero_mem _
    · have hF := Finite.isDomain_to_isField (rs c.E).range
      obtain ⟨y, hy⟩ := hF.mul_inv_cancel (a := ⟨rs c.E (d.Q.α i), _, rfl⟩)
        (fun e => h0 (congrArg Subtype.val e))
      have : (rs c.E (d.Q.α i)) * y.1 = 1 := congrArg Subtype.val hy
      rw [αb, ← eq_inv_of_mul_eq_one_right this]
      exact y.2
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Pl hk rc)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
def ParahoricTraceMap (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) :=
  hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
def ResidualVOperator₂ (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) := d.Vop (kl c.l) (rs c.E) 1 i
def cf (i : Fin d.q) : ℕ → kl c.l := fun j => rs c.E (d.ct i j)
def HeckeLocalisedSubspace : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  ⨅ j : d.JT, (c.SphericalHeckeEnd (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))
def GG (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.HeckeLocalisedSubspace ⊓ ⨅ i ∈ B, (d.ResidualVOperator₂ i).maxGenEigenspace (rs c.E (d.xv i))
def LL (k : c.κ) (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (B.image d.w) d.bQ 1 ⊓ d.GG B
lemma cc_spec (i : Fin d.q) : (∀ j, d.cc i j ∈ (rs c.E).range) ∧ ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * γ.esymm j =
      ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j →
    γ = Multiset.replicate (d.n i) (d.αb i) := by
  have h := d.taylorWilesPlaceHypotheses_holds i
  unfold cc
  rw [dif_pos h]
  exact Classical.choose_spec (c.hyp (kl c.l) (rs c.E).range c.a (d.n i) (d.β i) (d.αb i) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
omit d in
lemma residue_lift_of_mem_range {z : kl c.l} (h : z ∈ (rs c.E).range) : rs c.E (lft (c := c) z) = z := by
  unfold lft
  rw [dif_pos h]
  exact Classical.choose_spec h
lemma coeff_eq_at_taylorWiles_index (i : Fin d.q) : d.cf i = d.cc i := funext fun j => residue_lift_of_mem_range ((d.cc_spec i).1 j)
lemma residue_eigenvalueLift_eq (i : Fin d.q) : rs c.E (d.αt i) = d.αb i := residue_lift_of_mem_range (d.taylorWilesPlaceHypotheses_holds i).2.2.1
lemma residue_eq_sum_mul_esymm_replicate (i : Fin d.q) : rs c.E (d.xv i) =
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j := by
  simp only [xv, map_sum, map_mul, map_esymm, Multiset.map_replicate, residue_eigenvalueLift_eq, cf]
lemma sep (i : Fin d.q) : ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * γ.esymm j = rs c.E (d.xv i) →
    γ = Multiset.replicate (d.n i) (d.αb i) := fun γ h1 h2 h3 =>
  (d.cc_spec i).2 γ h1 h2 (by rw [d.residue_eq_sum_mul_esymm_replicate, d.coeff_eq_at_taylorWiles_index] at h3; exact h3)
lemma residualVOperator_eq₂ (i : Fin d.q) :
    d.ResidualVOperator₂ i = TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i)) := by
  have e : chB (d.w i) (d.bQ (d.w i)) ((1 : ∀ v : Pl c.L, Fin c.a → Fv v → kl c.l) (d.w i)) = 1 :=
    funext fun g => by simp [chB]
  simp only [ResidualVOperator₂, TaylorWilesLevelData₄.Vop, TaylorWilesLevels.Vop, e, parahoric_blockIndex_eq_twoBlock, cf]
lemma norm_one (i : Fin d.q) : ((Ideal.absNorm (d.w i).asIdeal : ℕ) : kl c.l) = 1 := by
  have hl : c.l ∣ Ideal.absNorm (d.w i).asIdeal - 1 := (dvd_pow_self c.l (by omega)).trans (d.w_norm i)
  have hpos : 1 ≤ Ideal.absNorm (d.w i).asIdeal := Nat.pos_of_ne_zero fun h =>
    (d.w i).ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨k, hk⟩ := hl
  have e : Ideal.absNorm (d.w i).asIdeal = 1 + c.l * k := by omega
  rw [e]
  simp
lemma ϖ_spec (i : Fin d.q) :
    ((d.ϖ (d.w i) : (Fv (d.w i))ˣ) : Fv (d.w i)) = rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ ∧ Unif (d.ϖ (d.w i)) := by
  have hv := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWilesPlace_under_prime i)).2.2.2 _ (d.w_frob i)
  have hne : rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  have e : ((d.ϖ (d.w i) : (Fv (d.w i))ˣ) : Fv (d.w i)) = rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ := by
    simp only [TaylorWilesLevelData₄.ϖ, dif_pos h, d.idx_w i h, dif_pos hne, Units.val_mk0]
  exact ⟨e, by rw [Unif, e]; exact hv⟩
lemma adm {A : Type} [CommRing A] (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaces₅) (b' : Pl c.L → Fin c.a → ℕ)
    (hb : ∀ i, d.w i ∈ Q' → Monotone (b' (d.w i)) ∧ ∀ x, b' (d.w i) x < c.a) :
    Adm c.F c.T Q' b' (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' hne => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    exact ⟨d.taylorWilesPlace_good₂ i, (hb i hv).1, (hb i hv).2, fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hQ' hv')
    exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma w_mem (i : Fin d.q) : d.w i ∈ d.TaylorWilesPlaces₅ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
lemma admissible_insert_iwahori₂ {A : Type} [CommRing A] (i : Fin d.q) (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaces₅) :
    Adm c.F c.T (insert (d.w i) Q') (Function.update d.bQ (d.w i) fun x => x.val)
      (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine d.adm _ (Finset.insert_subset (d.w_mem i) hQ') _ fun j _ => ?_
  by_cases e : d.w j = d.w i
  · rw [e, Function.update_self]
    exact ⟨fun x y h => h, fun x => x.2⟩
  · rw [Function.update_of_ne e]
    exact ⟨d.blockIndex_taylorWilesPlace_monotone j, d.blockIndex_taylorWilesPlace_lt j⟩
omit d in
lemma τ_cong (k k' : c.κ) {u : c.Γ} (hu : u ∈ c.U) :
    (c.τ k u).map (rs c.E) = (c.τ k' u).map (rs c.E) := by
  ext i j
  simp only [Matrix.map_apply]
  rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
  have h : ‖((c.τ k u i j : OE c.E) : Ql c.l) - ((c.τ k' u i j : OE c.E) : Ql c.l)‖ < 1 := by
    simpa using LocalLiftingRing.mem_lam.1 (c.cong k k' u hu i j)
  exact h
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mem_lev)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma comm_T (i : Fin d.q) (h : Gv (d.w i) c.a) (j : d.JT) :
    Commute (c.SphericalHeckeEnd (kl c.l) j.1.1.1) (c.D.tr (d.w i) (kl c.l) c.ι h) :=
  doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ j.1.2.1 (d.taylorWilesPlace_good₂ i) (j.2 _ (d.w_mem i)) x h
lemma comm_V (i m : Fin d.q) (hne : i ≠ m) (h : Gv (d.w i) c.a) :
    Commute (d.ResidualVOperator₂ m) (c.D.tr (d.w i) (kl c.l) c.ι h) := by
  rw [residualVOperator_eq₂, TaylorWilesLevels.Vop]
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  exact doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ (d.taylorWilesPlace_good₂ m) (d.taylorWilesPlace_good₂ i) (d.w_apart m i hne) x h
lemma translate_mem_of_index_notMem (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) (h : Gv (d.w i) c.a) :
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
  have hB : B.image d.w ⊆ d.TaylorWilesPlaces₅ := Finset.image_subset_image (Finset.subset_univ _)
  have H := eigHyp c.l c.a c.E c.F c.L c.T c.ρb c.Γ c.U c.Δ c.D c.ι (c.τ k₀) (c.𝒜 k₀)
    (d.TaylorWilesPlaces₅.erase (d.w i)) d.bQ (d.w i) (d.Q.P i) (d.Q.φ i) (d.ϖ (d.w i)) c.unif d.N c.res
    (d.adm _ (Finset.erase_subset _ _) _ fun j _ => ⟨d.blockIndex_taylorWilesPlace_monotone j, d.blockIndex_taylorWilesPlace_lt j⟩)
    (Finset.notMem_erase _ _) (d.taylorWilesPlace_good₂ i)
    (fun w' hw' => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
      exact d.w_apart i j fun e => h1 (e ▸ rfl))
    (d.taylorWilesPlace_under_prime i) (d.w_frob i) (d.ϖ_spec i).1.symm (d.ϖ_spec i).2 c.unif_spec d.hN
    ((pow_dvd_pow _ (by omega)).trans (d.w_norm i)) ⟨x₀, ho, hc⟩
  intro j hj
  obtain ⟨M, hM⟩ := H j hj
  refine ⟨M, fun m hm => hM m ⟨?_, (Submodule.mem_iInf _).2 fun j' => ?_⟩⟩
  · have h1 := hm.1
    have h2 : m ∈ AlgebraicForms₃ c.Δ (c.D.lev (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val)) (fun g => (c.τ k g).map (rs c.E)) := by
      rwa [forms_trivialCharacter_eq_algebraicForms₂] at h1
    rw [forms_trivialCharacter_eq_algebraicForms₂]
    have hle : ∀ u ∈ c.D.lev (insert (d.w i) (d.TaylorWilesPlaces₅.erase (d.w i)))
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
  · have hj' : ∀ w' ∈ d.TaylorWilesPlaces₅, Apart c.F j'.1.1 w' := fun w' hw' => j'.2.2.2.2 w' (by
      rw [Finset.insert_erase (d.w_mem i)]; exact hw')
    have h := (Submodule.mem_iInf _).1 hm.2.1 ⟨⟨j'.1, j'.2.1, j'.2.2.1, j'.2.2.2.1⟩, hj'⟩
    rw [c.a0_spec] at h
    exact h
lemma step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    Set.BijOn (d.ParahoricTraceMap i) (d.LL k (insert i B)) (d.LL k B) := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaces₅ := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_bij c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (ResidualOperators₂.rep_K c.D (c.𝒜 k)).1
    (ResidualOperators₂.inv_K c.D (c.𝒜 k) _ (d.taylorWilesPlace_good₂ i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWilesPlace_good₂ j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWilesPlace_good₂ i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_blockIndex_eq_twoBlock i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (ResidualOperators₂.S_fd c.D (c.𝒜 k) c.formsBaseChange (d.admissible_insert_iwahori₂ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_of_index_notMem i B hi h) (d.eig k i B) (d.residue_eq_sum_mul_esymm_replicate i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← residualVOperator_eq₂]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
lemma chain (k : c.κ) (ℓ : List (Fin d.q)) (hnd : ℓ.Nodup) (B : Finset (Fin d.q))
    (hB : ∀ i ∈ ℓ, i ∉ B) :
    Set.BijOn (ℓ.map d.ParahoricTraceMap).prod (d.LL k (B ∪ ℓ.toFinset)) (d.LL k B) := by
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
theorem trsBij (c : Ctx) (d : TaylorWilesLevelData₄ c) : TraceMapBijective c d := by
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
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
