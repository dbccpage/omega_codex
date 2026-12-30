import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualLattices
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
section
variable {l : ℕ} [Fact l.Prime]
end
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma norm_eigenvalue_sub_lt_one_of_away_taylorWiles₂ (k : c.κ) (x : (c.𝒜 k).X) (hx : ∀ j : d.JT, ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 :=
  c.close_of_cg k x (c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaceSet fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (hx ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)) j
theorem exists_idempotent_localisation_away_taylorWiles₂ (k : c.κ) : ∃ e ∈ Algebra.adjoin (OE c.E) (Set.range fun j : d.JT => c.T0 k j.1), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)) :=
  c.locBC (OE c.E) (c.D0 k) d.JT (fun j => c.T0 k j.1) (fun j => c.a0 j.1) (completeLocal_integers c.E c.res.fd)
    (fun i j => c.T0_comm k i.1 j.1)
theorem localizedHecke_mat (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
      LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)) := by
  obtain ⟨e, he, hee, hL⟩ := d.exists_idempotent_localisation_away_taylorWiles₂ k
  have pJ := pieces_range c.E c.res.fd (fun j : d.JT => c.T0 k j.1) (fun j => c.a0 j.1) e he hee hL (c.CoordinatePiece k)
    (fun x j => c.μ0 k x j.1) (fun x z hz j => c.heckeMatrix_mulVec_of_mem_coordinatePiece k x z hz j.1) (c.s0 k) (c.s0_spec k)
  have p0 := c.pieces0 k
  have a1 : c.e0 k * e = e := fix_of_range c.E e (c.e0 k) (c.CoordinatePiece k) _ pJ.2 fun x hx z hz =>
    p0.1 x (d.norm_eigenvalue_sub_lt_one_of_away_taylorWiles₂ k x (Finset.mem_filter.1 hx).2.2) z hz
  have a2 : e * c.e0 k = c.e0 k := fix_of_range c.E (c.e0 k) e (c.CoordinatePiece k) _ p0.2 fun x hx z hz =>
    pJ.1 x (fun j => (Finset.mem_filter.1 hx).2.2 j.1) z hz
  rw [hL A' φ h1 h2, range_eq_of a1 a2 φ, range_idempotent_map_eq_range_factor (c.latticeProj_mul_latticeIncl_eq_one k) (c.latticeIncl_mul_latticeProj_eq_idempotent k)]
theorem localized_forms_away (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => c.UnramifiedHeckeOperator₂ A' j.1.1.1) (fun j => φ (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) =
      ↑(Submodule.map (cb fun i => pf φ (c.b0 k i)) (LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)))) := by
  have hb := (c.b0_spec k A' φ).1
  have hsp := (c.b0_spec k A' φ).2
  have hO : ∀ (j : d.JT) i, c.UnramifiedHeckeOperator₂ A' j.1.1.1 (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := fun j i => c.unramifiedHeckeOperator_basis_mem_span k A' φ j.1.2.1 i
  have hL := d.localizedHecke_mat k A' φ h1 h2
  ext f
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hf
    have hS := hf.1
    rw [← hsp, ← range_basisCombination] at hS
    obtain ⟨x, rfl⟩ := hS
    refine ⟨x, ?_, rfl⟩
    rw [← SetLike.mem_coe, ← hL]
    have := (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.UnramifiedHeckeOperator₂ A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).1
      (by rw [hsp]; exact hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, ← hL] at hx
    rw [← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.UnramifiedHeckeOperator₂ A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).2 ?_
    simpa only [c.T0_map] using hx
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
section
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
end
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
def ResidualParahoricTraceOperator (A' : Type) [CommRing A'] (i : Fin d.q) : Module.End A' (c.Γ → c.ι → A') :=
  hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
lemma map_localTrace₃ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (i : Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.ResidualParahoricTraceOperator A i f) = d.ResidualParahoricTraceOperator A' i (pf φ f) := by
  haveI : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a (fun _ => 0) _ 1).1
  exact mapCoeff_heckeOperator_two_levels c.D _ _ _ _ φ f
lemma map_prod_localTrace₃ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (s : List (Fin d.q)) (f : c.Γ → c.ι → A) :
    pf φ ((s.map (d.ResidualParahoricTraceOperator A)).prod f) = (s.map (d.ResidualParahoricTraceOperator A')).prod (pf φ f) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [d.map_localTrace₃, ih]
lemma levelTrace_eq_prod_localTrace₂ (A' : Type) [CommRing A'] : d.TrQ A' = ((List.finRange d.q).map (d.ResidualParahoricTraceOperator A')).prod := rfl
lemma map_levelTrace₃ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (f : c.Γ → c.ι → A) :
    pf φ (d.TrQ A f) = d.TrQ A' (pf φ f) := by
  rw [levelTrace_eq_prod_localTrace₂, levelTrace_eq_prod_localTrace₂, d.map_prod_localTrace₃]
lemma Tw_HT (A : Type) [CommRing A] (j : d.JT) (i : Fin d.q) : Commute (c.UnramifiedHeckeOperator₂ A j.1.1.1) (d.ResidualParahoricTraceOperator A i) := by
  have ap := j.2 _ (d.mem_taylorWilesPlaceSet_iff.2 ⟨i, rfl⟩)
  refine (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => ?_).symm
  exact (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun y => tr_comm c.D A c.ι j.1.2.1 (d.taylorWilesPlace_good₃ i) ap y x).symm
lemma commute_heckeOperator_levelTrace₂ (A : Type) [CommRing A] (j : d.JT) : Commute (c.UnramifiedHeckeOperator₂ A j.1.1.1) (d.TrQ A) := by
  rw [levelTrace_eq_prod_localTrace₂]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact d.Tw_HT A j i
lemma list_lev (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (s : List (Fin d.q)) (hs : s.Nodup)
    (P : Finset (Pl c.L)) (hP : P ⊆ d.TaylorWilesPlaceSet) (hd : ∀ i ∈ s, d.w i ∉ P) (f : c.Γ → c.ι → A)
    (hf : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) (P ∪ (s.map d.w).toFinset) d.bQ 1) :
    (s.map (d.ResidualParahoricTraceOperator A)).prod f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) P d.bQ 1 := by
  induction s generalizing P f with
  | nil => simpa using hf
  | cons i s ih =>
    have hi : d.w i ∉ P := hd i (by simp)
    have hmem : d.w i ∈ d.TaylorWilesPlaceSet := d.mem_taylorWilesPlaceSet_iff.2 ⟨i, rfl⟩
    have h2 := ih (List.nodup_cons.1 hs).2 (insert (d.w i) P)
      (Finset.insert_subset hmem hP) (fun i' hi' h => by
        rcases Finset.mem_insert.1 h with e | e
        · exact (List.nodup_cons.1 hs).1 (d.q2_w_inj e ▸ hi')
        · exact hd i' (by simp [hi']) e) f (by
        convert hf using 2
        ext v; simp)
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    have h3 := tr_step c.D c.finIdx c.Δ d.bQ (w := d.w i) (Q := P) (τ := fun g => (c.τ k g).map ψ)
      (by show (c.τ k 1).map ψ = 1
          rw [(c.𝒜 k).rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _)) (fun g h => by simp only [(c.𝒜 k).inv _ (d.taylorWilesPlace_good₃ i) g h])
      (fun w' h => d.good_of_mem_taylorWilesPlaceSet (hP h)) hi (d.taylorWilesPlace_good₃ i) (fun w' h => d.apart_of_mem_taylorWilesPlaceSet hmem (hP h) fun e => hi (e ▸ h))
      (d.bQ (d.w i)) (f := (s.map (d.ResidualParahoricTraceOperator A)).prod f) (by simpa using h2)
    exact h3
lemma levelTrace_mem_forms₂ (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (f : c.Γ → c.ι → A) (hf : f ∈ d.ResidualTaylorWilesLevelForms k A ψ 1) :
    d.TrQ A f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map ψ := by
  have e : (List.map d.w (List.finRange d.q)).toFinset = d.TaylorWilesPlaceSet := by
    ext v; simp [TaylorWilesPlaceSet]
  have := d.list_lev k ψ (List.finRange d.q) (List.nodup_finRange _) ∅ (by simp) (by simp) f (by
    rw [Finset.empty_union, e]; exact hf)
  rw [S_empty] at this
  exact this
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
abbrev groupRingAugmentation₃ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* OE c.E := (PolarisedDeformation.aug c.E d.q d.N).toRingHom
lemma groupRingAugmentation_comp_algebraMap : d.groupRingAugmentation₃.comp d.alg = RingHom.id _ := by
  ext o; exact congr_arg _ (aug_alg c.E d.q d.N o)
lemma residualAugmentation_comp_algebraMap : d.residualAugmentation₂.comp d.alg = rs c.E := by
  rw [residualAugmentation₂, RingHom.comp_assoc]
  exact congr_arg _ d.groupRingAugmentation_comp_algebraMap
lemma aug_χ (v : Pl c.L) (j : Fin c.a) (y : Fv v) : d.groupRingAugmentation₃ (d.χA v j y) = 1 := by
  simp only [χA]
  split_ifs <;> simp [PolarisedDeformation.aug]
lemma groupRingAugmentation_character_eq_one : (fun v j y => d.groupRingAugmentation₃ (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → OE c.E) := by
  funext v j y; exact d.aug_χ v j y
lemma residualAugmentation_character_eq_one : (fun v j y => d.residualAugmentation₂ (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → kl c.l) := by
  funext v j y
  show rs c.E (d.groupRingAugmentation₃ (d.χA v j y)) = 1
  rw [d.aug_χ, map_one]
lemma levelOperatorsBaseChange_augmentation : d.LevelOperatorsBaseChange _ d.groupRingAugmentation₃ = d.OpQ _ (RingHom.id _) 1 := by rw [LevelOperatorsBaseChange, d.groupRingAugmentation_comp_algebraMap, d.groupRingAugmentation_character_eq_one]
lemma Sq_aug (k : c.κ) : d.ResidualBaseChangedLevelForms k _ d.groupRingAugmentation₃ = d.ResidualTaylorWilesLevelForms k _ (RingHom.id _) 1 := by rw [ResidualBaseChangedLevelForms, d.groupRingAugmentation_comp_algebraMap, d.groupRingAugmentation_character_eq_one]
lemma levelOperatorsBaseChange_reduction : d.LevelOperatorsBaseChange _ d.residualAugmentation₂ = d.OpQ _ (rs c.E) 1 := by rw [LevelOperatorsBaseChange, d.residualAugmentation_comp_algebraMap, d.residualAugmentation_character_eq_one]
lemma Sq_red (k : c.κ) : d.ResidualBaseChangedLevelForms k _ d.residualAugmentation₂ = d.ResidualTaylorWilesLevelForms k _ (rs c.E) 1 := by rw [ResidualBaseChangedLevelForms, d.residualAugmentation_comp_algebraMap, d.residualAugmentation_character_eq_one]
lemma aug_local : IsLocalHom d.groupRingAugmentation₃ := ⟨fun x hx => by
  by_contra hu
  have h1 := (d.gr_max x).1 ((mem_maximalIdeal _).2 hu)
  exact (unit_iff.1 hx) h1⟩
lemma red_local : IsLocalHom d.residualAugmentation₂ := by
  have := isLocalHom_residueMap₂ c.E
  have := d.aug_local
  exact RingHom.isLocalHom_comp _ _
lemma levelTrace_mem_localisation₃ (k : c.κ) (f : c.Γ → c.ι → OE c.E)
    (hf : f ∈ Loc (maximalIdeal (OE c.E)) (d.LevelOperatorsBaseChange _ d.groupRingAugmentation₃) (fun j => d.groupRingAugmentation₃ (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k _ d.groupRingAugmentation₃)) :
    d.TrQ _ f ∈ Loc (maximalIdeal (OE c.E)) (fun j : d.JT => c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1)
      (fun j => (RingHom.id _) (c.a0 j.1)) (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (RingHom.id _)) := by
  obtain ⟨hS, hN⟩ := hf
  rw [d.Sq_aug] at hS hN
  have hmem := d.levelTrace_mem_forms₂ k _ f hS
  refine ⟨hmem, fun j N => ?_⟩
  obtain ⟨n, hn⟩ := hN (.inl j) N
  refine ⟨n, ?_⟩
  have e1 : d.groupRingAugmentation₃ (d.alg (d.aQ (.inl j))) = c.a0 j.1 := congr_fun (congr_arg DFunLike.coe d.groupRingAugmentation_comp_algebraMap) _
  beta_reduce at hn ⊢
  rw [e1, d.levelOperatorsBaseChange_augmentation, levelOperator_inl₃] at hn
  have cm : Commute ((c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) (d.TrQ (OE c.E)) :=
    Commute.pow_left ((d.commute_heckeOperator_levelTrace₂ _ j).sub_left ((Commute.one_left _).smul_left _)) n
  have e2 : ((c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 - (RingHom.id _) (c.a0 j.1) • 1) ^ n) (d.TrQ _ f) =
      d.TrQ _ (((c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) := LinearMap.congr_fun cm.eq f
  rw [e2]
  have h3 : d.TrQ _ (((c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) ∈
      Submodule.map (d.TrQ (OE c.E)) (maximalIdeal (OE c.E) ^ N • d.ResidualTaylorWilesLevelForms k _ (RingHom.id _) 1) :=
    Submodule.mem_map_of_mem hn
  rw [Submodule.map_smul''] at h3
  refine Submodule.smul_mono le_rfl ?_ h3
  rintro _ ⟨g, hg, rfl⟩
  exact d.levelTrace_mem_forms₂ k _ g hg
lemma mem_residualLocalisedLevelForms_iff₂ (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.LQk k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (d.LevelOperatorsBaseChange _ d.residualAugmentation₂) (fun j => d.residualAugmentation₂ (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k _ d.residualAugmentation₂) := by
  rw [loc_field, d.Sq_red, d.levelOperatorsBaseChange_reduction]
  have e : ∀ j, d.residualAugmentation₂ (d.alg (d.aQ j)) = rs c.E (d.aQ j) := fun j =>
    congr_fun (congr_arg DFunLike.coe d.residualAugmentation_comp_algebraMap) _
  simp only [LQk, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, e]
lemma mem_residualLocalisedBaseForms_iff₂ (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.L0k k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (fun j : d.JT => c.UnramifiedHeckeOperator₂ (kl c.l) j.1.1.1) (fun j => rs c.E (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (rs c.E)) := by
  rw [loc_field]
  simp only [L0k, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
theorem G_ex (k : c.κ) {m : ℕ} (C : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hL : Loc (maximalIdeal (OE c.E)) (d.LevelOperatorsBaseChange _ d.groupRingAugmentation₃) (fun j => d.groupRingAugmentation₃ (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k _ d.groupRingAugmentation₃) =
      ↑(Submodule.map (cb fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map d.groupRingAugmentation₃))))) :
    ∃ G : Matrix (Fin c.dd) (Fin m) (OE c.E), ∀ y : Fin m → OE c.E,
      d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C.map d.groupRingAugmentation₃ *ᵥ y)) = cb (c.b0 k) (c.C0' k *ᵥ (G *ᵥ y)) := by
  have hJ := d.localized_forms_away k (OE c.E) (RingHom.id _) (completeLocal_integers c.E c.res.fd) inferInstance
  have h1 : ∀ i : Fin m, ∃ g : Fin c.dd → OE c.E,
      d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C.map d.groupRingAugmentation₃ *ᵥ Pi.single i 1)) = cb (c.b0 k) (c.C0' k *ᵥ g) := by
    intro i
    have hm : cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C.map d.groupRingAugmentation₃ *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal (OE c.E)) (d.LevelOperatorsBaseChange _ d.groupRingAugmentation₃) (fun j => d.groupRingAugmentation₃ (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k _ d.groupRingAugmentation₃) := by
      rw [hL]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    have h2 := d.levelTrace_mem_localisation₃ k _ hm
    rw [hJ] at h2
    obtain ⟨_, ⟨g, rfl⟩, h3⟩ := h2
    refine ⟨g, h3.symm.trans ?_⟩
    rw [Matrix.toLin'_apply]
    rfl
  choose g hg using h1
  refine ⟨Matrix.of fun r i => g i r, fun y => ?_⟩
  let f1 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingAugmentation₃)
  let f2 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    cb (c.b0 k) ∘ₗ Matrix.toLin' (c.C0' k) ∘ₗ Matrix.toLin' (Matrix.of fun r i => g i r)
  have : f1 = f2 := lin_eq_single f1 f2 fun i => by
    simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [hg i]
    congr 2
    ext r
    simp [Matrix.mulVec_single_one]
  simpa [f1, f2] using LinearMap.congr_fun this y
theorem lat_ex (hT : TraceMapBijective c d) (k : c.κ) : ∃ (e : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin (d.TaylorWilesFormsRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin c.dd) (Fin (d.TaylorWilesFormsRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    (∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.LevelOperatorsBaseChange A' φ) (fun j => φ (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (e.map φ))))) ∧
    ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C.map d.groupRingAugmentation₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v) := by
  obtain ⟨e, m, C, R, he, h1, h2, hL⟩ := d.loc_ex k
  have hLO := hL (OE c.E) d.groupRingAugmentation₃ (completeLocal_integers c.E c.res.fd) d.aug_local
  obtain ⟨G, hG⟩ := d.G_ex k C hLO
  have hLk := hL (kl c.l) d.residualAugmentation₂ (cl_field _) d.red_local
  have hJk := d.localized_forms_away k (kl c.l) (rs c.E) (cl_field _) (isLocalHom_residueMap₂ c.E)
  have H2 : ∀ y : Fin m → kl c.l, d.TrQ _ (cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) (C.map d.residualAugmentation₂ *ᵥ y)) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ (G.map (rs c.E) *ᵥ y)) := by
    let f1 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      d.TrQ _ ∘ₗ cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.residualAugmentation₂)
    let f2 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      cb (fun i => pf (rs c.E) (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0' k).map (rs c.E)) ∘ₗ Matrix.toLin' (G.map (rs c.E))
    have : f1 = f2 := lin_eq_single f1 f2 fun i => by
      have e0 := congr_arg (pf (rs c.E)) (hG (Pi.single i 1))
      rw [d.map_levelTrace₃, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
      have e1 : (fun r => rs c.E ((G *ᵥ Pi.single i 1) r)) = G.map (rs c.E) *ᵥ Pi.single i 1 := by
        rw [← single_map (rs c.E) i]
        exact funext (RingHom.map_mulVec _ _ _)
      rw [e1] at e0
      exact e0
    intro y
    simpa [f1, f2] using LinearMap.congr_fun this y
  have hb := (d.levelBasis_baseChange_spec₂ k (kl c.l) d.residualAugmentation₂).1
  have hb0 := (c.b0_spec k (kl c.l) (rs c.E)).1
  have hX : ∀ y y', cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) (C.map d.residualAugmentation₂ *ᵥ y) =
      cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) (C.map d.residualAugmentation₂ *ᵥ y') → y = y' := fun y y' h =>
    inj_C h1 d.residualAugmentation₂ (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb h)
  have hY : ∀ z z', cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z') → z = z' := fun z z' h =>
    inj_C (c.latticeProj_mul_latticeIncl_eq_one k) (rs c.E) (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb0 h)
  have memQ : ∀ y, cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) (C.map d.residualAugmentation₂ *ᵥ y) ∈ d.LQk k := fun y => by
    rw [d.mem_residualLocalisedLevelForms_iff₂, hLk]
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have formQ : ∀ f ∈ d.LQk k, ∃ y, cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) (C.map d.residualAugmentation₂ *ᵥ y) = f := fun f hf => by
    rw [d.mem_residualLocalisedLevelForms_iff₂, hLk] at hf
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := hf
    exact ⟨y, h⟩
  have mem0 : ∀ z, cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) ∈ d.L0k k := fun z => by
    rw [d.mem_residualLocalisedBaseForms_iff₂, hJk]
    exact ⟨_, ⟨z, rfl⟩, rfl⟩
  have hinj : Function.Injective (Matrix.toLin' (G.map (rs c.E))) := fun y y' h => by
    simp only [Matrix.toLin'_apply] at h
    have e1 := (H2 y).trans ((by rw [h] : _ = _).trans (H2 y').symm)
    exact hX _ _ ((hT k).injOn (memQ y) (memQ y') e1)
  have hsurj : Function.Surjective (Matrix.toLin' (G.map (rs c.E))) := fun z => by
    obtain ⟨f, hf, e1⟩ := (hT k).surjOn (mem0 z)
    obtain ⟨y, rfl⟩ := formQ f hf
    exact ⟨y, by rw [Matrix.toLin'_apply]; exact hY _ _ ((H2 y).symm.trans e1)⟩
  have hm : m = c.dd := by
    have := (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq
    simpa using this
  subst hm
  have hdet : IsUnit G.det := by
    have h0 : rs c.E G.det ≠ 0 := by
      rw [RingHom.map_det]; exact det_ne_of_inj _ hinj
    exact unit_iff.2 fun h => h0 ((residueMap_eq_zero_iff₅ c.E _).2 h)
  have hGZ := Matrix.mul_nonsing_inv G hdet
  have hZG := Matrix.nonsing_inv_mul G hdet
  have one_map : ((1 : Matrix (Fin c.dd) (Fin c.dd) (OE c.E))).map d.alg = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨e, C * G⁻¹.map d.alg, G.map d.alg * R, he, ?_, ?_, fun A' _ _ φ h3 h4 => ?_, fun v => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h1, Matrix.one_mul, ← Matrix.map_mul, hGZ, one_map]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G⁻¹.map d.alg), ← Matrix.map_mul, hZG, one_map, Matrix.one_mul, h2]
  · rw [range_idempotent_map_eq_range_factor h1 h2 φ]; exact hL A' φ h3 h4
  · have eZ : (G⁻¹.map d.alg).map d.groupRingAugmentation₃ = G⁻¹ := by
      exact Matrix.ext fun i j => congr_fun (congr_arg DFunLike.coe d.groupRingAugmentation_comp_algebraMap) (G⁻¹ i j)
    rw [Matrix.map_mul, eZ, ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_mulVec _ G, hGZ, Matrix.one_mulVec]
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
abbrev lam : Ideal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
abbrev BB : Type := PolarisedDeformation.DiamondGroupRing c.E d.q d.N ⧸ d.lam
abbrev pB : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* d.BB := Ideal.Quotient.mk d.lam
lemma lam_le : d.lam ≤ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := Ideal.span_le.2 (by
  rintro _ ⟨o, ho, rfl⟩
  rw [SetLike.mem_coe, gr_max, aug_alg]
  exact ho)
lemma alg_lam (o : OE c.E) (ho : o ∈ maximalIdeal (OE c.E)) : d.alg o ∈ d.lam :=
  Ideal.subset_span ⟨o, mem_lam.1 ho, rfl⟩
instance heckeAlgebra_nontrivial : Nontrivial d.BB :=
  Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top d.lam_le)
instance pbLocal : IsLocalHom d.pB := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
instance bbLocal : IsLocalRing d.BB := IsLocalRing.of_surjective d.pB Ideal.Quotient.mk_surjective
lemma isCompleteNoetherianLocal_coeffRing : IsCompleteNoetherianLocal₇ d.BB := by
  have hN := d.groupRing_completeLocal₃.1
  refine ⟨inferInstance, ?_⟩
  obtain ⟨n, hn⟩ := Ideal.exists_radical_pow_le_of_fg (lI c.E d.q d.N)
    (IsNoetherian.noetherian (lI c.E d.q d.N).radical)
  have hl : lI c.E d.q d.N ≤ d.lam := Ideal.map_le_iff_le_comap.2 fun o ho => d.alg_lam o ho
  have hm : maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ≤ (lI c.E d.q d.N).radical := fun x hx =>
    mI_le_radical_lI c.E d.q d.N (mem_lam.2 ((d.gr_max x).1 hx))
  have hmap : maximalIdeal d.BB = (maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)).map d.pB := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hx (hu.map d.pB))
    · refine Ideal.map_le_iff_le_comap.2 fun y hy => (mem_maximalIdeal _).2 fun hu => ?_
      exact (mem_maximalIdeal _).1 hy (isUnit_of_map_unit d.pB y hu)
  have h0 : maximalIdeal d.BB ^ n = ⊥ := by
    rw [hmap, ← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    have : x ∈ d.lam := hl (hn (Ideal.pow_right_mono hm n hx))
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.2 this
  exact LocalLiftingRing.A.compl_nil h0
def rB : d.BB →+* kl c.l := Ideal.Quotient.lift d.lam d.residualAugmentation₂ fun a ha => by
  have h := (d.gr_max a).1 (d.lam_le ha)
  exact (residueMap_eq_zero_iff₅ c.E _).2 h
lemma Sq_B (k k' : c.κ) : d.ResidualBaseChangedLevelForms k d.BB d.pB = d.ResidualBaseChangedLevelForms k' d.BB d.pB := by
  rw [ResidualBaseChangedLevelForms, ResidualBaseChangedLevelForms, ResidualTaylorWilesLevelForms, ResidualTaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  refine IntegralEigenvalues₂.Fm_congr_of_eq_on_level fun u hu => ?_
  have hU : u ∈ c.U := ((mem_lev c.D _ _ _).1 hu).1
  simp only [GroupRingTwist.twG]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  refine Ideal.Quotient.eq.2 ?_
  show d.alg _ - d.alg _ ∈ d.lam
  rw [← map_sub]
  exact d.alg_lam _ (c.cong k k' u hU i j)
end ResidualTaylorWilesLevelData
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def ιk : c.kE →+* kl c.l :=
  have := isLocalHom_residueMap₂ c.E
  ResidueField.lift (rs c.E)
lemma ιk_comp : c.ιk.comp c.rE = rs c.E := by
  have := isLocalHom_residueMap₂ c.E
  exact ResidueField.lift_comp_residue (rs c.E)
def γl (i : Fin c.dd) : c.Γ → c.ι → kl c.l := pf c.ιk (c.γ i)
lemma combination_residue_basisMatrix_mulVec₂ (k : c.κ) (z : Fin c.dd → kl c.l) :
    cb (fun m => pf (rs c.E) (c.b0 k m)) ((c.C0' k).map (rs c.E) *ᵥ z) = cb (A := kl c.l) c.γl z := by
  let f1 : (Fin c.dd → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
    cb (fun m => pf (rs c.E) (c.b0 k m)) ∘ₗ Matrix.toLin' ((c.C0' k).map (rs c.E))
  have : f1 = cb (A := kl c.l) c.γl := lin_eq_single _ _ fun i => by
    have e0 := congr_arg (pf c.ιk) (c.basisComb_incl_mulVec k (Pi.single i 1))
    rw [pushforward_cb_mul, TaylorWilesLevelData₃.single_map, cb_single_one] at e0
    have e1 : ((c.C0' k).map c.rE).map c.ιk = (c.C0' k).map (rs c.E) := by
      rw [← c.ιk_comp]; rfl
    have e2 : (fun m => pf c.ιk (pf c.rE (c.b0 k m))) = fun m => pf (rs c.E) (c.b0 k m) := by
      rw [← c.ιk_comp]; rfl
    rw [e1, e2] at e0
    rw [cb_single_one]
    simpa [f1, γl] using e0
  simpa [f1] using LinearMap.congr_fun this z
lemma γl_inj (k : c.κ) {z z' : Fin c.dd → kl c.l} (h : cb (A := kl c.l) c.γl z = cb (A := kl c.l) c.γl z') :
    z = z' := by
  rw [← c.combination_residue_basisMatrix_mulVec₂ k, ← c.combination_residue_basisMatrix_mulVec₂ k] at h
  exact inj_C (c.latticeProj_mul_latticeIncl_eq_one k) (rs c.E) (by
    simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ (c.b0_spec k (kl c.l) (rs c.E)).1 h)
end Ctx
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma red_γ (k : c.κ) (C : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C.map d.groupRingAugmentation₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (z : Fin c.dd → kl c.l) :
    d.TrQ _ (cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) (C.map d.residualAugmentation₂ *ᵥ z)) = cb (A := kl c.l) c.γl z := by
  let f1 : (Fin c.dd → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.residualAugmentation₂ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.residualAugmentation₂)
  have : f1 = cb (A := kl c.l) c.γl := lin_eq_single _ _ fun i => by
    have e0 := congr_arg (pf (rs c.E)) (hN (Pi.single i 1))
    rw [d.map_levelTrace₃, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    exact e0.trans (c.combination_residue_basisMatrix_mulVec₂ k _)
  simpa [f1] using LinearMap.congr_fun this z
theorem Y_ex (e : ∀ k, Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin (d.TaylorWilesFormsRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : ∀ k, Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (R : ∀ k, Matrix (Fin c.dd) (Fin (d.TaylorWilesFormsRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (h1 : ∀ k, R k * C k = 1) (h2 : ∀ k, C k * R k = e k)
    (hL : ∀ k, Loc (maximalIdeal d.BB) (d.LevelOperatorsBaseChange _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((e k).map d.pB)))))
    (hN : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) ((C k).map d.groupRingAugmentation₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (k₁ k : c.κ) :
    ∃ Y : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N), Y.map d.groupRingAugmentation₃ = 1 ∧ ∀ v : Fin c.dd → d.BB,
      cb (fun i => pf d.pB (d.bA k i)) ((C k * Y).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
  have hLB : ∀ k, Loc (maximalIdeal d.BB) (d.LevelOperatorsBaseChange _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((C k).map d.pB)))) :=
    fun k => by rw [hL k, range_idempotent_map_eq_range_factor (h1 k) (h2 k) d.pB]
  have step : ∀ i : Fin c.dd, ∃ y : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ y) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) := fun i => by
    have m1 : cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal d.BB) (d.LevelOperatorsBaseChange _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k₁ _ d.pB) := by
      rw [hLB k₁]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    rw [d.Sq_B k₁ k, hLB k] at m1
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := m1
    exact ⟨y, h⟩
  choose y hy using step
  have hs : ∀ r i, ∃ a, d.pB a = y i r := fun r i => Ideal.Quotient.mk_surjective _
  choose Y2 hY2 using hs
  let Y3 : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := Matrix.of Y2
  have hcol : ∀ i, Y3.map d.pB *ᵥ Pi.single i 1 = y i := fun i => by
    ext r; simp [Y3, Matrix.mulVec_single_one, hY2]
  have P : ∀ v : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ (Y3.map d.pB *ᵥ v)) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
    let f1 : (Fin c.dd → d.BB) →ₗ[d.BB] (c.Γ → c.ι → d.BB) :=
      cb (fun i => pf d.pB (d.bA k i)) ∘ₗ Matrix.toLin' ((C k).map d.pB) ∘ₗ Matrix.toLin' (Y3.map d.pB)
    let f2 : (Fin c.dd → d.BB) →ₗ[d.BB] (c.Γ → c.ι → d.BB) :=
      cb (fun i => pf d.pB (d.bA k₁ i)) ∘ₗ Matrix.toLin' ((C k₁).map d.pB)
    have : f1 = f2 := lin_eq_single _ _ fun i => by
      simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
      rw [hcol, hy]
    intro v
    simpa [f1, f2] using LinearMap.congr_fun this v
  have hred : ∀ i, (fun j => d.rB (y i j)) = Pi.single i 1 := fun i => by
    have e0 := congr_arg (pf d.rB) (hy i)
    rw [pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    have e1 := congr_arg (d.TrQ (kl c.l)) e0
    have a1 := d.red_γ k (C k) (hN k) (fun j => d.rB (y i j))
    have a2 := d.red_γ k₁ (C k₁) (hN k₁) (Pi.single i 1)
    exact c.γl_inj k (a1.symm.trans (e1.trans a2))
  have hY1 : Y3.map d.residualAugmentation₂ = 1 := Matrix.ext fun r i => by
    have := congr_fun (hred i) r
    have e2 : d.rB (y i r) = d.residualAugmentation₂ (Y2 r i) := by rw [← hY2]; rfl
    rw [e2] at this
    simp only [Matrix.map_apply, Y3, Matrix.of_apply]
    rw [this, Matrix.one_apply, Pi.single_apply]
  let T : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := Y3.map d.groupRingAugmentation₃ - 1
  have hT : ∀ r i, T r i ∈ maximalIdeal (OE c.E) := fun r i => by
    refine mem_lam.2 ((residueMap_eq_zero_iff₅ c.E _).1 ?_)
    have := congr_fun (congr_fun hY1 r) i
    simp only [T, Matrix.sub_apply, map_sub, Matrix.map_apply]
    have e3 : rs c.E (d.groupRingAugmentation₃ (Y3 r i)) = d.residualAugmentation₂ (Y3 r i) := rfl
    rw [e3]
    simp only [Matrix.map_apply] at this
    rw [this, sub_eq_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨Y3 - T.map d.alg, Matrix.ext fun r i => ?_, fun v => ?_⟩
  · simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    have : d.groupRingAugmentation₃ (d.alg (T r i)) = T r i := congr_fun (congr_arg DFunLike.coe d.groupRingAugmentation_comp_algebraMap) _
    rw [this]
    simp [T]
  · have e4 : (Y3 - T.map d.alg).map d.pB = Y3.map d.pB := Matrix.ext fun r i => by
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (d.alg_lam _ (hT r i)), sub_zero]
    rw [Matrix.map_mul, e4, ← Matrix.mulVec_mulVec]
    exact P v
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma levelOperatorsBaseChange_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT ⊕ Fin d.q)
    (i : Fin (d.TaylorWilesFormsRank k)) : d.LevelOperatorsBaseChange A' φ j (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := by
  rw [(d.levelBasis_baseChange_spec₂ k A' φ).2]
  refine d.levelOperator_mem_levelForms₃ k A' _ _ (d.q2_adm φ) j _ ?_
  rw [← (d.levelBasis_baseChange_spec₂ k A' φ).2]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma Tw_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT)
    (i : Fin (d.TaylorWilesFormsRank k)) : c.UnramifiedHeckeOperator₂ A' j.1.1.1 (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := d.levelOperatorsBaseChange_basis_mem_span k A' φ (.inl j) i
lemma mat_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) :
    mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j) * mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j') =
      mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j') * mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j) := by
  have hb : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (d.bA k) := (d.levelBasis_baseChange_spec₂ k _ (RingHom.id _)).1
  have hsp : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) = d.ResidualBaseChangedLevelForms k _ (RingHom.id _) :=
    (d.levelBasis_baseChange_spec₂ k _ (RingHom.id _)).2
  have m1 : ∀ j i, d.LevelOperatorsBaseChange _ (RingHom.id _) j (d.bA k i) ∈
      Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) := fun j i => d.levelOperatorsBaseChange_basis_mem_span k _ (RingHom.id _) j i
  rw [← mat_mul (d.bA k) hb _ _ (m1 j) (m1 j'), ← mat_mul (d.bA k) hb _ _ (m1 j') (m1 j)]
  refine mat_congr (d.bA k) hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [hsp]
    refine d.levelOperator_mem_levelForms₃ k _ _ _ (d.q2_adm (RingHom.id _)) j' _ (d.levelOperator_mem_levelForms₃ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_)
    show _ ∈ d.ResidualBaseChangedLevelForms k _ (RingHom.id _)
    rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
  · exact d.levelOperatorsBaseChange_id_comm k j j' _ (by rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩)
lemma mat_Tw_map (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    (mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1)).map φ = mat (fun i => pf φ (d.bA k i)) (c.UnramifiedHeckeOperator₂ A' j.1.1.1) :=
  (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (d.bA k)
    (d.levelBasis_baseChange_spec₂ k A' φ).1 (c.UnramifiedHeckeOperator₂ _ j.1.1.1) (c.UnramifiedHeckeOperator₂ A' j.1.1.1) (fun i => d.Tw_span k _ (RingHom.id _) j i)
    (fun i => (map_heckeOperator₃ φ _ _).symm)).symm
lemma M_act (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (C' : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * C') (v : Fin c.dd → A') :
    cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ (M.map φ *ᵥ v)) =
      c.UnramifiedHeckeOperator₂ A' j.1.1.1 (cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCM, Matrix.map_mul, d.mat_Tw_map k j A' φ,
    ← Matrix.mulVec_mulVec, mat_spec _ _ (d.Tw_span k A' φ j)]
lemma aug_M (k : c.κ) (j : d.JT) (C' : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * C')
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C'.map d.groupRingAugmentation₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) : M.map d.groupRingAugmentation₃ = c.HeckeMatrixOnLocalisation k j.1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  have hb : LinearIndependent (OE c.E) (c.b0 k) := (c.b0_spec k _ (RingHom.id _)).1
  have hT : ∀ i, c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 (c.b0 k i) ∈ Submodule.span (OE c.E) (Set.range (c.b0 k)) := fun i =>
    c.unramifiedHeckeOperator_basis_mem_span k _ (RingHom.id _) j.1.2.1 i
  have e1 := hN (M.map d.groupRingAugmentation₃ *ᵥ v)
  rw [d.M_act k j _ d.groupRingAugmentation₃ C' M hCM v] at e1
  have e2 : d.TrQ _ (c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C'.map d.groupRingAugmentation₃ *ᵥ v))) =
      c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1 (d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i)) (C'.map d.groupRingAugmentation₃ *ᵥ v))) :=
    (LinearMap.congr_fun (d.commute_heckeOperator_levelTrace₂ _ j).eq _).symm
  rw [e2, hN v, ← mat_spec (c.b0 k) _ hT] at e1
  have e3 : mat (c.b0 k) (c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1.1) *ᵥ (c.C0' k *ᵥ v) = c.C0' k *ᵥ (c.HeckeMatrixOnLocalisation k j.1 *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact (c.incl_mul_heckeMatrix k j.1).symm
  rw [e3] at e1
  have e4 := cb_injective_of_linearIndependent _ hb e1
  exact (inj_C (c.latticeProj_mul_latticeIncl_eq_one k) (RingHom.id _) (by simpa using e4)).symm
theorem qLoc (c : Ctx) (d : ResidualTaylorWilesLevelData c) (hT : TraceMapBijective c d) : HasTaylorWilesFormsLattice c d := by
  choose e C R he h1 h2 hL hN using d.lat_ex hT
  have hLB := fun k => hL k d.BB d.pB d.isCompleteNoetherianLocal_coeffRing inferInstance
  choose Y hY1 hY2 using d.Y_ex e C R h1 h2 hLB hN c.k₀
  have hdet : ∀ k, IsUnit (Y k).det := fun k => by
    have := d.aug_local
    refine isUnit_of_map_unit d.groupRingAugmentation₃ _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hY1 k]; simp
  have YZ := fun k => Matrix.mul_nonsing_inv (Y k) (hdet k)
  have ZY := fun k => Matrix.nonsing_inv_mul (Y k) (hdet k)
  have h1' : ∀ k, ((Y k)⁻¹ * R k) * (C k * Y k) = 1 := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R k), h1, Matrix.one_mul, ZY]
  have h2' : ∀ k, (C k * Y k) * ((Y k)⁻¹ * R k) = e k := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y k), YZ, Matrix.one_mul, h2]
  have eC : ∀ k, e k * (C k * Y k) = C k * Y k := fun k => by
    rw [← h2' k, Matrix.mul_assoc, h1', Matrix.mul_one]
  have comm : ∀ k j, e k * mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j) = mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j) * e k :=
    fun k j => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (he k)
      (by rintro _ ⟨j', rfl⟩; exact d.mat_comm k j j')).symm.eq
  have hCM : ∀ k (j : d.JT), (C k * Y k) * ((Y k)⁻¹ * R k * mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * (C k * Y k)) =
      mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * (C k * Y k) := fun k j => by
    have e1 : mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) = mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) (.inl j)) := by
      rw [d.levelOperatorsBaseChange_id]; rfl
    rw [e1]
    calc _ = ((C k * Y k) * ((Y k)⁻¹ * R k)) * mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) (.inl j)) * (C k * Y k) := by
          simp only [Matrix.mul_assoc]
      _ = mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) (.inl j)) * (e k * (C k * Y k)) := by
          rw [h2', comm, Matrix.mul_assoc]
      _ = _ := by rw [eC]
  have hN' : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentation₃ (d.bA k i))
      ((C k * Y k).map d.groupRingAugmentation₃ *ᵥ v)) = cb (c.b0 k) (c.C0' k *ᵥ v) := fun k v => by
    rw [Matrix.map_mul, hY1 k, Matrix.mul_one]; exact hN k v
  refine ⟨d.TaylorWilesFormsRank, d.bA, e, fun k => C k * Y k, fun k => (Y k)⁻¹ * R k, fun k A' _ φ => d.levelBasis_baseChange_spec₂ k A' φ,
    fun k => ⟨h1' k, h2' k, ?_, ?_⟩, fun k A' _ _ φ a b => ?_, fun k j => ?_, fun k k' j r s => ?_⟩
  · rw [← h2' k, Matrix.mul_assoc, ← Matrix.mul_assoc _ (C k * Y k), h1', Matrix.one_mul]
  · have := he k
    rwa [d.levelOperatorsBaseChange_id] at this
  · rw [← range_idempotent_map_eq_range_factor (h1' k) (h2' k) φ]
    exact hL k A' φ a b
  · exact d.aug_M k j _ _ (hCM k j) (hN' k)
  · have hbB := (d.levelBasis_baseChange_spec₂ c.k₀ d.BB d.pB).1
    have inj : ∀ v v' : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v') → v = v' := fun v v' h =>
      inj_C (h1 c.k₀) d.pB (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hbB h)
    have act : ∀ k (v : Fin c.dd → d.BB),
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ
          (((Y k)⁻¹ * R k * mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * (C k * Y k)).map d.pB *ᵥ v)) =
        c.UnramifiedHeckeOperator₂ d.BB j.1.1.1 (cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v)) := fun k v => by
      rw [← hY2 k, ← hY2 k v]
      exact d.M_act k j _ d.pB _ _ (hCM k j) v
    have eq : ((Y k)⁻¹ * R k * mat (d.bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * (C k * Y k)).map d.pB =
        ((Y k')⁻¹ * R k' * mat (d.bA k') (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * (C k' * Y k')).map d.pB := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [Matrix.toLin'_apply]
      exact inj _ _ ((act k v).trans (act k' v).symm)
    exact Ideal.Quotient.eq.1 (congr_fun (congr_fun eq r) s)
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma w_inj : Function.Injective d.w := by
  intro i j e
  by_contra h
  refine d.w_apart i j (Ne.symm h) (d.Q.P i) (d.Q.P i) (d.taylorWilesPlace_under_prime₂ i) (e ▸ d.taylorWilesPlace_under_prime₂ i) ?_
  exact ⟨1, one_mem _, (one_smul _ _).symm⟩
lemma idx_w (i : Fin d.q) (h : ∃ i', d.w i' = d.w i) : d.idx (d.w i) h = i :=
  d.w_inj (d.w_idx _ h)
lemma blockIndex_taylorWilesPlace₂ (i : Fin d.q) : d.bQ (d.w i) = if d.n i = c.a then 0 else b2 c.a (d.n i) := by
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  simp only [bQ, dif_pos h, d.idx_w i h]
lemma parahoric_blockIndex_eq_twoBlock₂ (i : Fin d.q) : Par (d.w i) (d.bQ (d.w i)) = Par (d.w i) (b2 c.a (d.n i)) := by
  rw [blockIndex_taylorWilesPlace₂]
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
lemma blockIndex_taylorWilesPlace_monotone₂ (i : Fin d.q) : Monotone (d.bQ (d.w i)) := by
  rw [blockIndex_taylorWilesPlace₂]
  split_ifs
  · exact monotone_const
  · exact b2_mono _ _
lemma blockIndex_taylorWilesPlace_lt₂ (i : Fin d.q) (x : Fin c.a) : d.bQ (d.w i) x < c.a := by
  have := x.2
  have := d.n_le i
  rw [blockIndex_taylorWilesPlace₂]
  split_ifs with h
  · simpa using by omega
  · simp only [b2]
    split_ifs <;> omega
lemma frob_gal (i : Fin d.q) : (d.Q.φ i)⁻¹ ∈ Gal c.L :=
  inv_mem (d.w_frob i).1
lemma β_card (i : Fin d.q) : (d.β i).card = c.a := by
  rw [β, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
lemma taylorWilesPlaceHypotheses_holds₂ (i : Fin d.q) : d.TaylorWilesPlaceHypotheses i := by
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
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
def TraceAtTaylorWilesPlace (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) :=
  hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
def VOperatorModLambda (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) := d.Vop (kl c.l) (rs c.E) 1 i
def cf (i : Fin d.q) : ℕ → kl c.l := fun j => rs c.E (d.ct i j)
def HeckeGenEigenspace : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  ⨅ j : d.JT, (c.UnramifiedHeckeOperator₂ (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))
def GG (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.HeckeGenEigenspace ⊓ ⨅ i ∈ B, (d.VOperatorModLambda i).maxGenEigenspace (rs c.E (d.xv i))
def LL (k : c.κ) (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (B.image d.w) d.bQ 1 ⊓ d.GG B
lemma cc_spec (i : Fin d.q) : (∀ j, d.cc i j ∈ (rs c.E).range) ∧ ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * γ.esymm j =
      ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j →
    γ = Multiset.replicate (d.n i) (d.αb i) := by
  have h := d.taylorWilesPlaceHypotheses_holds₂ i
  unfold cc
  rw [dif_pos h]
  exact Classical.choose_spec (c.hyp (kl c.l) (rs c.E).range c.a (d.n i) (d.β i) (d.αb i) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
omit d in
lemma residue_lift_of_mem_range₂ {z : kl c.l} (h : z ∈ (rs c.E).range) : rs c.E (lft (c := c) z) = z := by
  unfold lft
  rw [dif_pos h]
  exact Classical.choose_spec h
lemma residual_coeff_eq_at_taylorWiles_index (i : Fin d.q) : d.cf i = d.cc i := funext fun j => residue_lift_of_mem_range₂ ((d.cc_spec i).1 j)
lemma residue_eigenvalueLift_eq₂ (i : Fin d.q) : rs c.E (d.αt i) = d.αb i := residue_lift_of_mem_range₂ (d.taylorWilesPlaceHypotheses_holds₂ i).2.2.1
lemma residue_eq_sum_mul_esymm_replicate₂ (i : Fin d.q) : rs c.E (d.xv i) =
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j := by
  simp only [xv, map_sum, map_mul, map_esymm, Multiset.map_replicate, residue_eigenvalueLift_eq₂, cf]
lemma sep (i : Fin d.q) : ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * γ.esymm j = rs c.E (d.xv i) →
    γ = Multiset.replicate (d.n i) (d.αb i) := fun γ h1 h2 h3 =>
  (d.cc_spec i).2 γ h1 h2 (by rw [d.residue_eq_sum_mul_esymm_replicate₂, d.residual_coeff_eq_at_taylorWiles_index] at h3; exact h3)
lemma vOperatorModLambda_eq (i : Fin d.q) :
    d.VOperatorModLambda i = TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i)) := by
  have e : chB (d.w i) (d.bQ (d.w i)) ((1 : ∀ v : Pl c.L, Fin c.a → Fv v → kl c.l) (d.w i)) = 1 :=
    funext fun g => by simp [chB]
  simp only [VOperatorModLambda, ResidualTaylorWilesLevelData.Vop, TaylorWilesLevels.Vop, e, parahoric_blockIndex_eq_twoBlock₂, cf]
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
  have hv := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWilesPlace_under_prime₂ i)).2.2.2 _ (d.w_frob i)
  have hne : rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  have e : ((d.ϖ (d.w i) : (Fv (d.w i))ˣ) : Fv (d.w i)) = rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ := by
    simp only [ResidualTaylorWilesLevelData.ϖ, dif_pos h, d.idx_w i h, dif_pos hne, Units.val_mk0]
  exact ⟨e, by rw [Unif, e]; exact hv⟩
lemma adm {A : Type} [CommRing A] (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaceSet) (b' : Pl c.L → Fin c.a → ℕ)
    (hb : ∀ i, d.w i ∈ Q' → Monotone (b' (d.w i)) ∧ ∀ x, b' (d.w i) x < c.a) :
    Adm c.F c.T Q' b' (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' hne => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    exact ⟨d.taylorWilesPlace_good₃ i, (hb i hv).1, (hb i hv).2, fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hQ' hv')
    exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma w_mem (i : Fin d.q) : d.w i ∈ d.TaylorWilesPlaceSet := Finset.mem_image_of_mem _ (Finset.mem_univ _)
lemma admissible_insert_iwahori₃ {A : Type} [CommRing A] (i : Fin d.q) (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaceSet) :
    Adm c.F c.T (insert (d.w i) Q') (Function.update d.bQ (d.w i) fun x => x.val)
      (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine d.adm _ (Finset.insert_subset (d.w_mem i) hQ') _ fun j _ => ?_
  by_cases e : d.w j = d.w i
  · rw [e, Function.update_self]
    exact ⟨fun x y h => h, fun x => x.2⟩
  · rw [Function.update_of_ne e]
    exact ⟨d.blockIndex_taylorWilesPlace_monotone₂ j, d.blockIndex_taylorWilesPlace_lt₂ j⟩
omit d in
lemma τ_cong (k k' : c.κ) {u : c.Γ} (hu : u ∈ c.U) :
    (c.τ k u).map (rs c.E) = (c.τ k' u).map (rs c.E) := by
  ext i j
  simp only [Matrix.map_apply]
  rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
  have h : ‖((c.τ k u i j : OE c.E) : Ql c.l) - ((c.τ k' u i j : OE c.E) : Ql c.l)‖ < 1 := by
    simpa using LocalLiftingRing.mem_lam.1 (c.cong k k' u hu i j)
  exact h
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma comm_T (i : Fin d.q) (h : Gv (d.w i) c.a) (j : d.JT) :
    Commute (c.UnramifiedHeckeOperator₂ (kl c.l) j.1.1.1) (c.D.tr (d.w i) (kl c.l) c.ι h) :=
  doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ j.1.2.1 (d.taylorWilesPlace_good₃ i) (j.2 _ (d.w_mem i)) x h
lemma comm_V (i m : Fin d.q) (hne : i ≠ m) (h : Gv (d.w i) c.a) :
    Commute (d.VOperatorModLambda m) (c.D.tr (d.w i) (kl c.l) c.ι h) := by
  rw [vOperatorModLambda_eq, TaylorWilesLevels.Vop]
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  exact doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ (d.taylorWilesPlace_good₃ m) (d.taylorWilesPlace_good₃ i) (d.w_apart m i hne) x h
lemma translate_mem_of_index_notMem₂ (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) (h : Gv (d.w i) c.a) :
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
  have hB : B.image d.w ⊆ d.TaylorWilesPlaceSet := Finset.image_subset_image (Finset.subset_univ _)
  have H := eigHyp c.l c.a c.E c.F c.L c.T c.ρb c.Γ c.U c.Δ c.D c.ι (c.τ k₀) (c.𝒜 k₀)
    (d.TaylorWilesPlaceSet.erase (d.w i)) d.bQ (d.w i) (d.Q.P i) (d.Q.φ i) (d.ϖ (d.w i)) c.unif d.N c.res
    (d.adm _ (Finset.erase_subset _ _) _ fun j _ => ⟨d.blockIndex_taylorWilesPlace_monotone₂ j, d.blockIndex_taylorWilesPlace_lt₂ j⟩)
    (Finset.notMem_erase _ _) (d.taylorWilesPlace_good₃ i)
    (fun w' hw' => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
      exact d.w_apart i j fun e => h1 (e ▸ rfl))
    (d.taylorWilesPlace_under_prime₂ i) (d.w_frob i) (d.ϖ_spec i).1.symm (d.ϖ_spec i).2 c.unif_spec d.hN
    ((pow_dvd_pow _ (by omega)).trans (d.w_norm i)) ⟨x₀, ho, hc⟩
  intro j hj
  obtain ⟨M, hM⟩ := H j hj
  refine ⟨M, fun m hm => hM m ⟨?_, (Submodule.mem_iInf _).2 fun j' => ?_⟩⟩
  · have h1 := hm.1
    have h2 : m ∈ AlgebraicForms₃ c.Δ (c.D.lev (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val)) (fun g => (c.τ k g).map (rs c.E)) := by
      rwa [forms_trivialCharacter_eq_algebraicForms₂] at h1
    rw [forms_trivialCharacter_eq_algebraicForms₂]
    have hle : ∀ u ∈ c.D.lev (insert (d.w i) (d.TaylorWilesPlaceSet.erase (d.w i)))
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
  · have hj' : ∀ w' ∈ d.TaylorWilesPlaceSet, Apart c.F j'.1.1 w' := fun w' hw' => j'.2.2.2.2 w' (by
      rw [Finset.insert_erase (d.w_mem i)]; exact hw')
    have h := (Submodule.mem_iInf _).1 hm.2.1 ⟨⟨j'.1, j'.2.1, j'.2.2.1, j'.2.2.2.1⟩, hj'⟩
    rw [c.a0_spec] at h
    exact h
lemma step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    Set.BijOn (d.TraceAtTaylorWilesPlace i) (d.LL k (insert i B)) (d.LL k B) := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaceSet := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_bij c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (EhG.rep_K c.D (c.𝒜 k)).1
    (EhG.inv_K c.D (c.𝒜 k) _ (d.taylorWilesPlace_good₃ i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWilesPlace_good₃ j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWilesPlace_good₃ i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_blockIndex_eq_twoBlock₂ i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (EhG.S_fd c.D (c.𝒜 k) c.residualFormsBaseChange (d.admissible_insert_iwahori₃ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_of_index_notMem₂ i B hi h) (d.eig k i B) (d.residue_eq_sum_mul_esymm_replicate₂ i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← vOperatorModLambda_eq]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
lemma chain (k : c.κ) (ℓ : List (Fin d.q)) (hnd : ℓ.Nodup) (B : Finset (Fin d.q))
    (hB : ∀ i ∈ ℓ, i ∉ B) :
    Set.BijOn (ℓ.map d.TraceAtTaylorWilesPlace).prod (d.LL k (B ∪ ℓ.toFinset)) (d.LL k B) := by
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
theorem trsBij (c : Ctx) (d : ResidualTaylorWilesLevelData c) : TraceMapBijective c d := by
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
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma partialLocalisation_univ₂ (k : c.κ) : d.LL k Finset.univ = d.LQk k := by
  rw [LL, LQk, GG, iInf_sum]
  simp only [Finset.mem_univ, iInf_pos]
  rfl
lemma nil_step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    ∀ y ∈ d.LL k (insert i B), ∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
      ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
        d.αb i • 1) ^ M) y = 0 := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaceSet := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_nil c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (EhG.rep_K c.D (c.𝒜 k)).1
    (EhG.inv_K c.D (c.𝒜 k) _ (d.taylorWilesPlace_good₃ i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWilesPlace_good₃ j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWilesPlace_good₃ i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_blockIndex_eq_twoBlock₂ i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (EhG.S_fd c.D (c.𝒜 k) c.residualFormsBaseChange (d.admissible_insert_iwahori₃ (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.translate_mem_of_index_notMem₂ i B hi h) (d.eig k i B) (d.residue_eq_sum_mul_esymm_replicate₂ i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← vOperatorModLambda_eq]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H
theorem taylorWilesResidualStep_holds₂ (c : Ctx) (d : ResidualTaylorWilesLevelData c) : TaylorWilesResidualStep c d := by
  intro k i y hy
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase _ _
  have e : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hy' : y ∈ d.LL k (insert i (Finset.univ.erase i)) := by rw [e, partialLocalisation_univ₂]; exact hy
  refine ⟨fun s hs => d.nil_step k i _ hi y hy' s hs, fun h0 => ?_⟩
  exact (d.step k i _ hi).injOn hy' (Submodule.zero_mem _) (h0.trans (map_zero _).symm)
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
section gen
variable {l : ℕ} [Fact l.Prime] {Γ ι : Type}
open _root_.TameTaylorWilesSystems.IntegralEigenvalues₂
end gen
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l)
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
def integralValuedHom (hψ : ψ.comp d.alg = io c.E) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ol c.l :=
  ψ.codRestrict (Ol c.l) (d.psi_mem hψ)
lemma res_single (hψ : ψ.comp d.alg = io c.E) (δ : Fin d.q → ZMod (c.l ^ d.N)) :
    residue (Ol c.l) (d.integralValuedHom hψ (AddMonoidAlgebra.single δ 1)) = 1 := by
  have h1 : (residue (Ol c.l) (d.integralValuedHom hψ (AddMonoidAlgebra.single δ 1))) ^ (c.l ^ d.N) = 1 := by
    rw [← map_pow, ← map_pow, q4_pow, map_one, map_one]
  have h2 := sub_pow_char_pow (R := kl c.l) (p := c.l) (n := d.N)
    (x := residue (Ol c.l) (d.integralValuedHom hψ (AddMonoidAlgebra.single δ 1))) (y := 1)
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
    residue (Ol c.l) (d.integralValuedHom hψ (d.χA v j y)) = 1 := by
  obtain ⟨δ, e⟩ := d.χA_single v j y
  rw [e, res_single]
lemma chi_close (hψ : ψ.comp d.alg = io c.E) (v : Pl c.L) (j : Fin c.a) (y : Fv v) :
    ‖ψ (d.χA v j y) - 1‖ < 1 := by
  have h := (ReducedTraces.res_eq_iff (d.integralValuedHom hψ (d.χA v j y)) 1).1 (by rw [res_χA, map_one])
  have h2 : ‖((d.integralValuedHom hψ (d.χA v j y) : Ol c.l) : Ql c.l) - 1‖ < 1 := by simpa using h
  exact h2
lemma res_alg (hψ : ψ.comp d.alg = io c.E) :
    (residue (Ol c.l)).comp ((d.integralValuedHom hψ).comp d.alg) = rs c.E := by
  ext o
  have : d.integralValuedHom hψ (d.alg o) = coefficientRingInclusion₂ c.E o := Subtype.ext (d.psi_alg hψ o)
  simp only [RingHom.comp_apply, this, LocalLiftingRing.coefficientResidue_eq_residue_inclusion]
lemma op_sub (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (Ol c.l).subtype (d.OpQ (Ol c.l) ((d.integralValuedHom hψ).comp d.alg) (fun v j y => d.integralValuedHom hψ (d.χA v j y)) j g) =
      d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) j (pf (Ol c.l).subtype g) :=
  d.map_levelOperator₃ _ _ (Ol c.l).subtype j g
lemma op_res (hψ : ψ.comp d.alg = io c.E) (j : d.JT ⊕ Fin d.q) (g : c.Γ → c.ι → Ol c.l) :
    pf (residue (Ol c.l)) (d.OpQ (Ol c.l) ((d.integralValuedHom hψ).comp d.alg) (fun v j y => d.integralValuedHom hψ (d.χA v j y)) j g) =
      d.OpQ (kl c.l) (rs c.E) 1 j (pf (residue (Ol c.l)) g) := by
  have e2 : (fun (v : Pl c.L) (j : Fin c.a) (y : Fv v) => residue (Ol c.l) (d.integralValuedHom hψ (d.χA v j y))) = 1 := by
    funext v j y
    exact d.res_χA hψ v j y
  rw [d.map_levelOperator₃, d.res_alg hψ, e2]
theorem exists_smul_reduction_mem_localisedForms₂ (k : c.κ) (x : (c.𝒜 k).X) (hψ : ψ.comp d.alg = io c.E) {f : c.Γ → c.ι → Ql c.l} (hf0 : f ≠ 0)
    (hf : f ∈ (c.𝒜 k).V x ⊓ d.ResidualTaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)))
    (hT : ∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1)
    (hV : ∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
      ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) :
    ∃ (ft : c.Γ → c.ι → Ol c.l) (e : Ql c.l), e ≠ 0 ∧ pf (Ol c.l).subtype ft = e • f ∧
      pf (residue (Ol c.l)) ft ≠ 0 ∧ pf (residue (Ol c.l)) ft ∈ d.LQk k := by
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceSet d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [ResidualTaylorWilesLevelForms, hψ] at h
    exact h
  obtain ⟨ft, e, he, hft, hb0, -⟩ := CgN.scale c.D c.residualFormsBaseChange (c.𝒜 k) hA hfS hf0
  refine ⟨ft, e, he, hft, hb0, ?_, ?_⟩
  · have h2 : pf (Ol c.l).subtype ft ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceSet d.bQ
        (fun v j y => ψ (d.χA v j y)) := by
      rw [hft]; exact Submodule.smul_mem _ _ hfS
    exact ResidualLifting.red_mem c.D hA (fun v _ j y _ => d.chi_close hψ v j y) h2
  · refine (Submodule.mem_iInf _).2 fun j => ?_
    rcases j with j | i
    · let t' : Ol c.l := (((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace
      have hf1 : f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceSet d.bQ
          (fun v j y => ψ (d.χA v j y)) := ⟨hf.1, hfS⟩
      have he1 := CgE.eig c.D (c.𝒜 k) hA x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec j.1.1.1) j.1.2.2.2 hf1
      have h1 : (((d.OpQ (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) (.inl j)) - (t' : Ql c.l) • 1 :
          Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l)) ^ 1)
          (pf (Ol c.l).subtype ft) = 0 := by
        rw [hft, map_smul, pow_one]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        rw [levelOperator_inl₃, Ctx.UnramifiedHeckeOperator₂, he1, ReducedTraces.trace_gen, sub_self, smul_zero]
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
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.Q4
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualLifting
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {L : Fld} [NumberField L]
end
end LR.Q4
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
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
lemma character_blockIndex_eq_ite₂ (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (i : Fin d.q) (j : Fin c.a) (y : Fv (d.w i)) :
    ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt₂ i j⟩ y) = if j.val + d.n i < c.a then 1 else
      ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := by
  rw [χA_w]
  have e := d.blockIndex_taylorWilesPlace₂ i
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
lemma blockIndex_eq_of_add_lt_iff₂ (i : Fin d.q) {j j' : Fin c.a} (h : j.val + d.n i < c.a ↔ j'.val + d.n i < c.a) :
    d.bQ (d.w i) j = d.bQ (d.w i) j' := by
  rw [d.blockIndex_taylorWilesPlace₂ i]
  split_ifs
  · rfl
  · simp only [b2, h]
lemma residue_taylorWilesEigenvalue_ne_zero₂ (i : Fin d.q) : rs c.E (d.Q.α i) ≠ 0 := by
  intro h0
  have h1 := d.ok.eig i
  rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero] at h1
  have h2 := Matrix.det_eq_sign_charpoly_coeff (c.ρb (d.Q.φ i)).val
  rw [h1, mul_zero] at h2
  exact (Matrix.isUnits_det_units (c.ρb (d.Q.φ i))).ne_zero h2
theorem taylorWilesForPieceCases_false (c : Ctx) (d : ResidualTaylorWilesLevelData c) : TaylorWilesForPieceCases c d false := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hne
  have hne' : ψ (d.cyclicFactorGenerator i) ≠ 1 := fun e => by simpa using hne.1 e
  obtain ⟨ft, e, -, hft, hb0, hy⟩ := d.exists_smul_reduction_mem_localisedForms₂ k x hψ hf0 hf hT hV
  have hnil := fun s hs => ((taylorWilesResidualStep_holds₂ c d) k i _ hy).1 s hs
  obtain ⟨y₁, hy₁, hℓ⟩ := d.ℓ_surj i 1
  obtain ⟨ψ₁, hψdef⟩ : ∃ ψ₁ : Fv (d.w i) → Ql c.l,
      ψ₁ = fun y => ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := ⟨_, rfl⟩
  have hψ₁ : ψ₁ y₁ ≠ 1 := by rw [hψdef]; beta_reduce; rw [hℓ]; exact hne'
  have hT₁ : IsTameChar (d.w i) ψ₁ := by rw [hψdef]; exact GroupRingTwist.tame_map ψ (d.tame_log i)
  have hχ : ∀ j y, ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt₂ i j⟩ y) =
      if j.val + d.n i < c.a then 1 else ψ₁ y := fun j y => by rw [hψdef]; exact d.character_blockIndex_eq_ite₂ ψ i j y
  have hreg : ∀ j j', d.bQ (d.w i) j ≠ d.bQ (d.w i) j' → ∃ y, Valued.v y = 1 ∧
      ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt₂ i j⟩ y) ≠
        ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j', d.blockIndex_taylorWilesPlace_lt₂ i j'⟩ y) := by
    intro j j' hb
    refine ⟨y₁, hy₁, ?_⟩
    rw [hχ, hχ]
    by_cases h1 : j.val + d.n i < c.a <;> by_cases h2 : j'.val + d.n i < c.a
    · exact absurd (d.blockIndex_eq_of_add_lt_iff₂ i (iff_of_true h1 h2)) hb
    · rw [if_pos h1, if_neg h2]; exact hψ₁.symm
    · rw [if_neg h1, if_pos h2]; exact hψ₁
    · exact absurd (d.blockIndex_eq_of_add_lt_iff₂ i (iff_of_false h1 h2)) hb
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceSet d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [ResidualTaylorWilesLevelForms, hψ] at h
    exact h
  obtain ⟨co, hc0, hrat, hPS⟩ := Q4.ps_gen c.D c.residualFormsBaseChange c.h1 (c.𝒜 k) (d.q2_adm ψ) (d.w_mem i) (d.blockIndex_taylorWilesPlace_lt₂ i)
    (fun v _ j y _ => d.chi_close hψ v j y) (Or.inl (d.norm_one i)) (d.ϖ_spec i).2 x (d.taylorWilesPlace_under_prime₂ i) hf0 hf.1 hfS hft
    hb0 (lastIndices c.a (d.n i)) (d.αb i) hnil hreg
    (_root_.TameTaylorWilesSystems.CommonEigenvectors.irr_of_tr c.apos ((c.𝒜 k).cont x).1.red c.res.ovr.1 c.residualRep_irreducible₃ fun g hg => by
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
        fun j y => ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt₂ i j⟩ y) := by
      funext j y
      rw [hχ]
      split_ifs <;> rfl
    rw [e1, e2]
    exact h
  have hrc := (d.ϖ_spec i).1.symm
  have hD := ((c.galConj c.L).2 (d.Q.P i) _ _ (d.taylorWilesPlace_under_prime₂ i).1 (d.w_frob i) (d.w_frob i)).1
  have hloc : (d.Q.φ i)⁻¹ ∈ loc c.L (d.Q.P i) := ⟨Subgroup.inv_mem _ hD, Subgroup.inv_mem _ (d.w_frob i).1⟩
  have hroots := ResidualLifting.charpoly_roots_of_principalSeriesType hσ hPS2 hloc hrc
  have hlast : ∀ s ∈ lastIndices c.a (d.n i), residue (Ol c.l) (cO s) = d.αb i := fun s hs => by
    rw [hcR]; exact hrat s hs
  have hfirst := ResidualLifting.first_not (d.n_le i) (fun j => residue (Ol c.l) (cO j)) (d.αb i)
    (by rw [← hroots]; rfl) hlast
  have hα1 : residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.Q.α i)) ≠ 0 := d.residue_taylorWilesEigenvalue_ne_zero₂ i
  obtain ⟨z, hz1, hz2⟩ := ResidualLifting.div_O 1 (coefficientRingInclusion₂ c.E (d.Q.α i)) hα1
  have hz1' : (z : Ql c.l) = (d.Q.α i : Ql c.l)⁻¹ := by
    rw [hz1]; simp; rfl
  have hz2' : residue (Ol c.l) z = d.αb i := by
    rw [hz2, map_one, one_div]; rfl
  have hα : (d.Q.α i : Ql c.l) ≠ 0 := fun h => hα1 (by
    have : coefficientRingInclusion₂ c.E (d.Q.α i) = 0 := Subtype.ext h
    rw [this, map_zero])
  have R := c.tw0ram c.l c.a c.L (d.w i) (d.Q.P i) σ (d.ϖ (d.w i)) (d.n i) ψ₁ (fun j => (cO j : Ql c.l))
    (d.Q.φ i) (τ i) (d.Q.α i) c.rc (d.taylorWilesPlace_under_prime₂ i) hσ.1 (d.ϖ_spec i).2 hT₁ ⟨y₁, hy₁, hψ₁⟩ hPS2 (d.w_frob i) hrc hα
    (fun j hj => by
      rw [← hz1']
      exact (ReducedTraces.res_eq_iff _ _).1 ((hlast j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).trans hz2'.symm))
    (fun j hj => by
      rw [← hz1']
      exact fun h => hfirst j hj (((ReducedTraces.res_eq_iff _ _).2 h).trans hz2'))
    (hτ i).1
  have e3 : ψ₁ (rc (d.w i) (d.Q.P i) (τ i)) = ψ (d.cyclicFactorGenerator i) := by
    rw [hψdef]; beta_reduce; rw [(hτ i).2]; rfl
  rw [e3] at R
  exact R
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma single_eq_cyclicFactorGenerator_pow (i : Fin d.q) (m : ZMod (c.l ^ d.N)) :
    (AddMonoidAlgebra.single (Pi.single i m) 1 : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) = d.cyclicFactorGenerator i ^ m.val := by
  rw [cyclicFactorGenerator, AddMonoidAlgebra.single_pow, one_pow]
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
theorem taylorWilesForPieceCases_true (c : Ctx) (d : ResidualTaylorWilesLevelData c) : TaylorWilesForPieceCases c d true := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i hi
  have hψi : ψ (d.cyclicFactorGenerator i) = 1 := hi.2 rfl
  rw [hψi]
  refine c.tw0unr c.l c.a c.L (d.Q.P i) (d.Q.φ i) (τ i) (d.Q.α i) σ (d.ok.max i) hσ.1 (d.w_frob i)
    (unram_of_iso (c := c) hiso ?_) (hτ i).1
  set Tr : Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
    hkR (c.D.tr (d.w i) (Ql c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 with hTr
  have hfin : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a _ _ 1).1
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceSet d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [ResidualTaylorWilesLevelForms, hψ] at h
    exact h
  have hchi : chB (d.w i) (d.bQ (d.w i)) (fun j y => ψ (d.χA (d.w i) j y)) = 1 := by
    ext h
    simp only [chB, Pi.one_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [χA_w]
    split_ifs
    · rw [single_eq_cyclicFactorGenerator_pow, map_pow, hψi, one_pow]
    · exact map_one ψ
  have hfI : f ∈ Iso (c.D.tr (d.w i) (Ql c.l) c.ι) (Par (d.w i) (d.bQ (d.w i))) 1 := by
    have := HeckeOperatorCongruence.S_le_Iso_at c.D (by simp [(c.𝒜 k).rep.1]) (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h])
      hA (d.w_mem i) hfS
    rwa [hchi] at this
  refine (c.𝒜 k).sph x (d.w i) (d.Q.P i) (d.taylorWilesPlace_good₃ i) (d.taylorWilesPlace_under_prime₂ i) ?_ |>.1
  rw [Submodule.ne_bot_iff]
  refine ⟨Tr f, ⟨?_, hecke_trace_mem_invariants hfin hfI⟩, ?_⟩
  · exact doubleCoset_hecke_mem_of_stable _ _ (fun h m hm => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good₃ i) h m hm) _ _ _ _ hf.1
  · intro h0
    obtain ⟨ft, e, he, hft, hred0, hred⟩ := d.exists_smul_reduction_mem_localisedForms₂ k x hψ hf0 hf hT hV
    apply hred0
    refine ((taylorWilesResidualStep_holds₂ c d k i _ hred).2 ?_)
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
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
section dense
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
def ResidualGeometricFrobeniusApart : Set G := {g | ∃ j : d.JT, g = j.1.1.2.2⁻¹}
lemma Dn_sub : ResidualGeometricFrobeniusApart d ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j.1)
theorem Dn_dense : (Gal c.L : Set G) ⊆ closure (ResidualGeometricFrobeniusApart d) := by
  choose pw hpw hpm using fun w' : Pl c.L => ReducedTraces.exists_prime_mem w'
  exact c.splitDense c.F c.L c.T (d.TaylorWilesPlaceSet.image pw) (closure (ResidualGeometricFrobeniusApart d)) c.res.cm isClosed_closure
    fun w P φ hw hP hB hφ => subset_closure ⟨⟨⟨(w, P, φ), hw, hP, hφ⟩, fun w' hw' =>
      ReducedTraces.apart_of (hpm w') fun hmem =>
        hB (pw w') (Finset.mem_image_of_mem _ hw') (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem)⟩, rfl⟩
end dense
lemma heckeMatrix_eq_of_frobenius_eq₃ {c : Ctx} (k : c.κ) (j j' : c.J0) (h : j.1.2.2 = j'.1.2.2) : c.HeckeMatrixOnLocalisation k j = c.HeckeMatrixOnLocalisation k j' := by
  have hz : ∀ z ∈ ⨆ x : c.X0 k, c.CoordinatePiece k x.1,
      (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z := by
    intro z hz
    refine Submodule.iSup_induction (fun x : c.X0 k => c.CoordinatePiece k x.1)
      (motive := fun z => (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z) hz ?_ ?_ ?_
    · intro x z hz
      rw [c.heckeMatrix_mulVec_of_mem_coordinatePiece k x.1 z hz j, c.heckeMatrix_mulVec_of_mem_coordinatePiece k x.1 z hz j', Ctx.μ0, Ctx.μ0, h]
    · simp
    · intro a b ha hb; rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb]
  have hC : (c.T0 k j * c.C0' k).map (io c.E) = (c.T0 k j' * c.C0' k).map (io c.E) := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.toLin'_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    refine hz _ (c.range_embedding_le_iSup_coordinatePiece k ?_)
    rw [c.range_baseChange_embedding_eq_range_basisMatrix₂]
    exact ⟨v, by rw [Matrix.toLin'_apply]⟩
  have hC' : c.T0 k j * c.C0' k = c.T0 k j' * c.C0' k :=
    Matrix.map_injective Subtype.val_injective hC
  rw [Ctx.HeckeMatrixOnLocalisation, Ctx.HeckeMatrixOnLocalisation, Matrix.mul_assoc, Matrix.mul_assoc, hC']
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d)
def HeckeMatrixAtFrobenius (k : c.κ) (g : G) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  if h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ then B.TaylorWilesOperatorMatrix k (.inl (Classical.choose h)) else 0
lemma heckeMatrixAtFrobenius_eq_taylorWilesOperatorMatrix (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) :
    B.HeckeMatrixAtFrobenius k g = B.TaylorWilesOperatorMatrix k (.inl (Classical.choose h)) := dif_pos h
lemma cg_X {k : c.κ} (p : B.TaylorWilesModulePoints k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r p.1.2) := by
  obtain ⟨z, hz, h0, -⟩ := B.common p.2.2
  exact congruent_of_mem_localisedPiece₂ hz h0
def XlQ {k : c.κ} (p : B.TaylorWilesModulePoints k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
lemma conj_taylorWilesModulePoint_mem_lifts {k : c.κ} (p : B.TaylorWilesModulePoints k) : cj (B.XlQ p) ((c.𝒜 k).r p.1.2) ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
def rrQ {k : c.κ} (p : B.TaylorWilesModulePoints k) : Rep c.a (Ol c.l) := cj (B.XlQ p) ((c.𝒜 k).r p.1.2)
theorem hm (k : c.κ) : ∃ (W : B.TaylorWilesModulePoints k → Submodule (Ql c.l) (Ql c.l ⊗[OE c.E] (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)))
      (t : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)), (⨆ x, W x = ⊤) ∧ (∀ x, W x ≠ ⊥) ∧
      (∀ g ∈ Gal c.L, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql c.l) w = (gen (B.rrQ x) g).val.trace • w) ∧
      (∀ g ∈ ResidualGeometricFrobeniusApart d, t g = t₀m (B.CQ k) (B.RQ k) (B.HeckeMatrixAtFrobenius k g)) ∧
      (∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m') ∧
      ∀ (x : B.TaylorWilesModulePoints k) (y : PolarisedDeformation.DiamondGroupRing c.E d.q d.N), ∀ w ∈ W x,
        ((y • LinearMap.id : Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))).baseChange (Ql c.l) w =
          groupRingCharacterToField c.E x.1.1 y • w := by
  refine heckeModule_build c.hmext c.res.fd c.L (B.h2 k).1 (fun p : B.TaylorWilesModulePoints k => p.1.1) (fun p => B.rrQ p)
    (fun p => (B.conj_taylorWilesModulePoint_mem_lifts p).1) (fun p => B.ResidualCharacterEigenPiece k p.1.1 p.1.2) (fun p => p.2.2) (fun p => B.localisedPiece_le_range₂ k _ _)
    (B.range_le_iSup_taylorWilesModulePoints k) (ResidualGeometricFrobeniusApart d) (Dn_sub d) (Dn_dense d) (B.HeckeMatrixAtFrobenius k) ?_ ?_
  · rintro g h s
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [← Matrix.map_mul, ← Matrix.map_mul, B.heckeMatrixAtFrobenius_eq_taylorWilesOperatorMatrix k h', B.incl_mul_retract_mul_hecke_mul_incl]
  · rintro g h p z hz
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [B.heckeMatrixAtFrobenius_eq_taylorWilesOperatorMatrix k h', T_eig hz, rrQ, trace_generic_conj, Ctx.μ0, ← Classical.choose_spec h']
lemma t₀_apply (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    t₀m (B.CQ k) (B.RQ k) (B.HeckeMatrixAtFrobenius k g) m =
      (B.RQ k * mat (B.bA k) (c.UnramifiedHeckeOperator₂ _ (Classical.choose h).1.1.1) * B.CQ k) *ᵥ m := by
  rw [B.heckeMatrixAtFrobenius_eq_taylorWilesOperatorMatrix k h]; rfl
theorem aug_Dn (k : c.κ) {g : G} (hg : g ∈ ResidualGeometricFrobeniusApart d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    (fun j => PolarisedDeformation.aug c.E d.q d.N (t₀m (B.CQ k) (B.RQ k) (B.HeckeMatrixAtFrobenius k g) m j)) =
      c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j) := by
  have h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := hg
  have h' : ∃ j : c.J0, g = j.1.2.2⁻¹ := ⟨(Classical.choose h).1, Classical.choose_spec h⟩
  rw [c.t0_Dn k g h', Ctx.t00, dif_pos h', B.t₀_apply k h, Matrix.toLin'_apply]
  have e : c.HeckeMatrixOnLocalisation k (Classical.choose h') = c.HeckeMatrixOnLocalisation k (Classical.choose h).1 :=
    heckeMatrix_eq_of_frobenius_eq₃ k _ _ (inv_injective ((Classical.choose_spec h').symm.trans (Classical.choose_spec h)))
  rw [e, ← B.h4 k]
  funext i
  exact RingHom.map_mulVec (PolarisedDeformation.aug c.E d.q d.N).toRingHom _ m i
theorem cong_Dn (k k' : c.κ) {g : G} (hg : g ∈ ResidualGeometricFrobeniusApart d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (i : Fin c.dd) :
    t₀m (B.CQ k) (B.RQ k) (B.HeckeMatrixAtFrobenius k g) m i - t₀m (B.CQ k') (B.RQ k') (B.HeckeMatrixAtFrobenius k' g) m i ∈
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
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
section ext
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c}
lemma l_mem : algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  Ideal.subset_span ⟨c.l, by simpa using norm_l_lt, rfl⟩
theorem cong_ext (t t' : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hD : ∀ g ∈ ResidualGeometricFrobeniusApart d, ∀ m i, t g m i - t' g m i ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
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
    (hD : ∀ g ∈ ResidualGeometricFrobeniusApart d, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N (t g m j)) = c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j))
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
theorem levelHeckeModule_of_taylorWilesForPiece₂ {c : Ctx} {d : ResidualTaylorWilesLevelData c} (hTW : ResidualTaylorWilesLevelData.TaylorWilesForPiece c d) (hT : ResidualTaylorWilesLevelData.TauEx c d) : ResidualTaylorWilesLevelData.TaylorWilesHeckeModuleSystem c d := by
  intro hL
  obtain ⟨B⟩ := lat_of hL
  obtain ⟨τ, hτ⟩ := hT
  choose W t htop hne hact hDn hcont hdia using fun k => B.hm k
  let M : ∀ k, PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := fun k =>
    { X := B.TaylorWilesModulePoints k, fin := inferInstance, r := fun p => B.rrQ p, W := W k, top := htop k, ne := hne k,
      t := t k, act := hact k }
  refine ⟨M, τ, fun i => (hτ i).1, fun k x => ?_, fun k g hg m => ?_, fun k k' g hg m j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Lat.piece hTW hτ x.2.2 (B.XlQ x) (B.conj_taylorWilesModulePoint_mem_lifts x)
    exact ⟨h1, h2, fun i => ⟨_, h3 i, fun w hw => hdia k x _ w hw⟩⟩
  · exact aug_ext k (t k) (fun g hg m => by rw [hDn k g hg]; exact B.aug_Dn k hg m) (hcont k) hg m
  · exact cong_ext (t k) (t k') (fun g hg m i => by
      rw [hDn k g hg, hDn k' g hg]; exact B.cong_Dn k k' hg m i) (hcont k) (hcont k') hg m j
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma q3_ℓ_surj (i : Fin d.q) : ∃ y, Valued.v y = 1 ∧ d.ℓ (d.w i) y = 1 := by
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact this.2.2 1
theorem tauEx (c : Ctx) (d : ResidualTaylorWilesLevelData c) : TauEx c d := by
  have h : ∀ i, ∃ τ : G, τ ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) τ) = 1 := by
    intro i
    obtain ⟨y, hy, hl⟩ := d.q3_ℓ_surj i
    have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    obtain ⟨g, hg, hr, hI, -⟩ := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWilesPlace_under_prime₂ i)).2.1 (Units.mk0 y hy0)
    exact ⟨g, ⟨hI hy, hg.2⟩, by rw [hr]; exact hl⟩
  choose τ hτ using h
  exact ⟨τ, hτ⟩
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem taylorWilesSystemsExist_of_clauseAt (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (hQ : ∀ (c : ResidualHeckeModules.Ctx) (d : ResidualHeckeModules.ResidualTaylorWilesLevelData c), ResidualHeckeModules.ResidualTaylorWilesLevelData.TaylorWilesClauseAt c d) : _root_.AutomorphyLifting.E.TaylorWilesSystemsExist₄ := by
  intro l a _ E F L _ T ρb Γ _ U Δ' D ι _ _ κ _ τ 𝒜 S hres heig hcard hcong hS hex
  let c : ResidualHeckeModules.Ctx := ⟨l, a, E, F, L, T, ρb, Γ, U, Δ', D, ι, κ, τ, 𝒜, S, hres, heig, hcard, hcong, hS, hex, hFm, hLoc,
    ParahoricHeckeTheory.finIdx, hH1, hH2, hTW, hRc, hHM, TaylorWilesLevels.splitDense, TaylorWilesLevels.lift, TaylorWilesLevels.jointTri, TaylorWilesLevels.hkS, TaylorWilesLevels.hkC, TaylorWilesLevels.groupRingCompleteLocal_restated,
    TaylorWilesLevels.commonEig, TaylorWilesLevels.nilRed, TaylorWilesLevels.hyp, TaylorWilesLevels.tameLog, TaylorWilesLevels.tW0unr, TaylorWilesLevels.tW0ram, TaylorWilesLevels.irrGen, TaylorWilesLevels.galConj⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨c.dd, c.M0, ⟨ResidualHeckeModules.baseModuleRankPos₂ c, ResidualHeckeModules.m0Base c, ⟨a, fun N hN q Q hOk => ?_⟩⟩, fun k => ResidualHeckeModules.baseLevelOccurrence₄ c k⟩
  exact hQ c ⟨q, N, Q, hOk, ResidualHeckeModules.galQ, (Nat.lt_pow_self hl).le.trans (Nat.pow_le_pow_right (by omega) hN)⟩
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesForPiece_holds₂ (c : ResidualHeckeModules.Ctx) (d : ResidualHeckeModules.ResidualTaylorWilesLevelData c) : ResidualHeckeModules.ResidualTaylorWilesLevelData.TaylorWilesForPiece c d := by
  intro τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
  by_cases h : ψ (d.cyclicFactorGenerator i) = 1
  · exact ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesForPieceCases_true c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i ⟨fun _ => rfl, fun _ => h⟩
  · exact ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesForPieceCases_false c d τ hτ k x ψ f hψ hf0 hf hT hV σ hσ hiso i
      ⟨fun h' => absurd h' h, fun h' => absurd h' Bool.false_ne_true⟩
theorem ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesClauseAt_holds (c : ResidualHeckeModules.Ctx) (d : ResidualHeckeModules.ResidualTaylorWilesLevelData c) : ResidualHeckeModules.ResidualTaylorWilesLevelData.TaylorWilesClauseAt c d :=
  ResidualHeckeModules.ResidualTaylorWilesLattices.levelHeckeModule_of_taylorWilesForPiece₂ (ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesForPiece_holds₂ c d) (ResidualHeckeModules.ResidualTaylorWilesLevelData.tauEx c d) (ResidualHeckeModules.ResidualTaylorWilesLevelData.qLoc c d (ResidualHeckeModules.ResidualTaylorWilesLevelData.trsBij c d))
theorem taylorWilesSystemsExist₅ (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) : _root_.AutomorphyLifting.E.TaylorWilesSystemsExist₄ :=
  taylorWilesSystemsExist_of_clauseAt hFm hLoc hH1 hH2 hTW hRc hHM ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesClauseAt_holds
end
end LR
end
end AutomorphyLifting.E
end
