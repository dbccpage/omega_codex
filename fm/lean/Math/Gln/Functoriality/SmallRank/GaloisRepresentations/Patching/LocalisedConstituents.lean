import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BaseLevelLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.EigenvalueHypothesis
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedEigenvalues
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.LocalisedConstituents
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Gd Pl Small)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (blk)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma q2_w_inj : Function.Injective d.w := fun i j h => by
  by_contra hne
  have := d.w_apart i j (Ne.symm hne)
  rw [h] at this
  exact UnitaryFormTowers.not_apart_self _ this
lemma mem_taylorWilesPlaces_iff₂ {v : Pl c.L} : v ∈ d.TaylorWilesPlaces₅ ↔ ∃ i, d.w i = v := by simp [TaylorWilesPlaces₅]
lemma good_of_mem_taylorWilesPlaces₂ {v : Pl c.L} (h : v ∈ d.TaylorWilesPlaces₅) : Gd c.F c.T v := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaces_iff₂.1 h; exact d.taylorWilesPlace_good₂ i
lemma apart_of_mem_taylorWilesPlaces₂ {v v' : Pl c.L} (h : v ∈ d.TaylorWilesPlaces₅) (h' : v' ∈ d.TaylorWilesPlaces₅) (hne : v ≠ v') : Apart c.F v v' := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaces_iff₂.1 h
  obtain ⟨j, rfl⟩ := d.mem_taylorWilesPlaces_iff₂.1 h'
  exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma q2_n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim]; simp
lemma blockIndex_monotone_and_lt₂ (v : Pl c.L) (h : ∃ i, d.w i = v) : Monotone (d.bQ v) ∧ ∀ i, d.bQ v i < c.a := by
  have hn := d.q2_n_le (d.idx v h)
  simp only [bQ, dif_pos h]
  split_ifs with e
  · exact ⟨fun _ _ _ => le_rfl, fun i => by have := i.2; simp; omega⟩
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := Fin.le_def.1 hij
      simp only [b2]; split_ifs <;> omega
    · have := i.2
      simp only [b2]; split_ifs <;> omega
lemma ℓ_spec (v : Pl c.L) (h : ∃ i, d.w i = v) :
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → d.ℓ v (x * y) = d.ℓ v x + d.ℓ v y) ∧
    ∀ x, Valued.v (x - 1) < 1 → d.ℓ v x = 0 := by
  obtain ⟨i, rfl⟩ := id h
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact ⟨this.1, this.2.1⟩
lemma χA_tame (v : Pl c.L) (h : ∃ i, d.w i = v) (j : Fin c.a) : IsTameChar v (d.χA v j) := by
  obtain ⟨h1, h2⟩ := d.ℓ_spec v h
  by_cases e : j.val = blk c.a (d.n (d.idx v h))
  · have hχ : ∀ y, d.χA v j y = AddMonoidAlgebra.single (Pi.single (d.idx v h) (d.ℓ v y)) 1 := fun y => by
      simp only [χA, dif_pos h, if_pos e]
    refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · rw [hχ, h2 1 (by simp)]; simp [AddMonoidAlgebra.one_def]
    · rw [hχ, hχ, hχ, h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]
    · rw [hχ, h2 x hx]; simp [AddMonoidAlgebra.one_def]
  · have hχ : ∀ y, d.χA v j y = 1 := fun y => by simp only [χA, dif_pos h, if_neg e]
    exact ⟨hχ 1, fun x y _ _ => by simp [hχ], fun x _ => hχ x⟩
lemma q2_adm {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    Adm c.F c.T d.TaylorWilesPlaces₅ d.bQ (fun v j y => φ (d.χA v j y)) :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaces₂ hv, (d.blockIndex_monotone_and_lt₂ v (d.mem_taylorWilesPlaces_iff₂.1 hv)).1, (d.blockIndex_monotone_and_lt₂ v (d.mem_taylorWilesPlaces_iff₂.1 hv)).2,
    fun j => GroupRingTwist.tame_map φ (d.χA_tame v (d.mem_taylorWilesPlaces_iff₂.1 hv) j)⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaces₂ h h' e⟩
lemma admissible_taylorWilesPlaces_one₂ (A' : Type) [CommRing A'] : Adm c.F c.T d.TaylorWilesPlaces₅ d.bQ (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A') :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaces₂ hv, (d.blockIndex_monotone_and_lt₂ v (d.mem_taylorWilesPlaces_iff₂.1 hv)).1, (d.blockIndex_monotone_and_lt₂ v (d.mem_taylorWilesPlaces_iff₂.1 hv)).2,
    fun j => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaces₂ h h' e⟩
instance grLocal : IsLocalRing (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.gRloc c.l c.E d.q d.N c.res.fd).1
lemma groupRing_completeLocal₂ : IsCompleteNoetherianLocal₇ (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  obtain ⟨i, h, -⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h
lemma gr_max (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ↔ ‖(PolarisedDeformation.aug c.E d.q d.N x : Ql c.l)‖ < 1 := by
  obtain ⟨i, -, h⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h x
def τA (k : c.κ) (g : c.Γ) : Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.τ k g).map d.alg
lemma repOn_groupRing_coefficients₂ (k : c.κ) : RepOn c.U (d.τA k) := repOn_map (c.𝒜 k).rep d.alg
def twA (k : c.κ) : c.Γ → Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := GroupRingTwist.twG c.D d.TaylorWilesPlaces₅ d.bQ d.χA (d.τA k)
theorem exists_basis_levelForms_baseChange (k : c.κ) : ∃ (D : ℕ) (b : Fin D → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N),
    ∀ (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) =
        d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) := by
  have hrep := GroupRingTwist.repOn_twistedRep c.D (d.q2_adm (RingHom.id _)) (d.repOn_groupRing_coefficients₂ k)
  have hsm : Small (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) c.Δ (c.D.lev d.TaylorWilesPlaces₅ d.bQ) :=
    IntegralTwistedLevel.small_sub d.alg inf_le_left (IntegralTwistedLevel.lev_fin c.D (d.admissible_taylorWilesPlaces_one₂ (Ql c.l))) (c.𝒜 k).small
  obtain ⟨D, b, h⟩ := c.formsBaseChange c.Γ _ c.ι c.Δ _ (d.twA k) hrep hsm
  refine ⟨D, b, fun A' _ φ => ⟨(h A' φ).1, ?_⟩⟩
  rw [(h A' φ).2, TaylorWilesLevelForms₂, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  congr 1
  funext g
  rw [twA, GroupRingTwist.twistedRep_map]
  congr 1
def TaylorWilesLevelRank (k : c.κ) : ℕ := Classical.choose (d.exists_basis_levelForms_baseChange k)
def bA (k : c.κ) : Fin (d.TaylorWilesLevelRank k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N :=
  Classical.choose (Classical.choose_spec (d.exists_basis_levelForms_baseChange k))
lemma levelBasis_baseChange_spec (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    LinearIndependent A' (fun i => pf φ (d.bA k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) =
        d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) :=
  Classical.choose_spec (Classical.choose_spec (d.exists_basis_levelForms_baseChange k)) A' φ
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Gd Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (Vop io mat)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma heckeIndex_notMem_taylorWilesPlaces (j : d.JT) : j.1.1.1 ∉ d.TaylorWilesPlaces₅ := fun h => UnitaryFormTowers.not_apart_self _ (j.2 _ h)
lemma levelOperator_mem_levelForms₂ (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A')
    (hχ : Adm c.F c.T d.TaylorWilesPlaces₅ d.bQ χ') (j : d.JT ⊕ Fin d.q) :
    ∀ f ∈ d.TaylorWilesLevelForms₂ k A' ψ' χ', d.OpQ A' ψ' χ' j f ∈ d.TaylorWilesLevelForms₂ k A' ψ' χ' := by
  have hinv : ∀ w, Gd c.F c.T w → ∀ g h, (fun g => (c.τ k g).map ψ') (g * c.D.i w h) =
      (fun g => (c.τ k g).map ψ') g := fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]
  have hrep : RepOn c.U fun g => (c.τ k g).map ψ' := repOn_map (c.𝒜 k).rep ψ'
  intro f hf
  rcases j with j | i
  · exact c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaces₅ d.bQ χ' j.1.1.1 (Kx _ c.a) 1 _ c.finIdx hrep hinv
      hχ j.1.2.1 (fun w' h _ => j.2 w' h) (fun h => absurd h (d.heckeIndex_notMem_taylorWilesPlaces j)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => rfl) f hf
  · show d.Vop A' ψ' χ' i f ∈ _
    rw [Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hw : d.w i ∈ d.TaylorWilesPlaces₅ := d.mem_taylorWilesPlaces_iff₂.2 ⟨i, rfl⟩
    refine c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaces₅ d.bQ χ' (d.w i) (Par _ (d.bQ (d.w i)))
      (chB _ _ (χ' (d.w i))) _ c.finIdx hrep hinv hχ (d.taylorWilesPlace_good₂ i) (fun w' h e => d.apart_of_mem_taylorWilesPlaces₂ hw h (Ne.symm e))
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hw h) ?_ f hf
    exact ((c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) 1).2.2 A' c.a (χ' (d.w i)) (hχ.1 _ hw).2.2.2).2.2 _ _
lemma map_heckeOperator₂ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (w : Pl c.L) (f : c.Γ → c.ι → A) :
    pf φ (c.SphericalHeckeEnd A w f) = c.SphericalHeckeEnd A' w (pf φ f) := by
  have := changeCoeff_doubleCoset_hecke c.D c.ι A A' w _ 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) φ c.finIdx (.inl rfl) f
  simp only [Pi.one_apply, map_one] at this
  exact this
lemma levelOperator_inl₂ {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT) :
    d.OpQ A ψ χ (.inl j) = c.SphericalHeckeEnd A j.1.1.1 := rfl
lemma levelOperator_inr₂ {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i : Fin d.q) :
    d.OpQ A ψ χ (.inr i) = d.Vop A ψ χ i := rfl
lemma map_levelOperator₂ {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A)
    (φ : A →+* A') (j : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.OpQ A ψ χ j f) = d.OpQ A' (φ.comp ψ) (fun v j y => φ (χ v j y)) j (pf φ f) := by
  rcases j with j | i
  · rw [levelOperator_inl₂, levelOperator_inl₂]
    exact map_heckeOperator₂ φ _ f
  · rw [levelOperator_inr₂, levelOperator_inr₂]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [IntegralEigenvalues₂.mapCoeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IntegralEigenvalues₂.pf_smul, changeCoeff_doubleCoset_hecke c.D c.ι A A' _ _ _ _ φ c.finIdx (.inr ⟨_, rfl⟩) f]
    have : (fun h => φ (chB (d.w i) (d.bQ (d.w i)) (χ (d.w i)) h)) =
        chB (d.w i) (d.bQ (d.w i)) (fun j y => φ (χ (d.w i) j y)) := by
      funext h; simp [chB, map_prod]
    rw [this]
    rfl
lemma map_mem_levelForms₂ (k : c.κ) {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A)
    (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (φ : A →+* A') (f : c.Γ → c.ι → A) (hf : f ∈ d.TaylorWilesLevelForms₂ k A ψ χ) :
    pf φ f ∈ d.TaylorWilesLevelForms₂ k A' (φ.comp ψ) (fun v j y => φ (χ v j y)) := by
  have := forms_map₂ c.Δ _ _ φ f hf
  rw [TaylorWilesLevelForms₂, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  convert this using 2
  funext g
  have := GroupRingTwist.twistedRep_map c.D φ d.TaylorWilesPlaces₅ d.bQ χ (fun g => (c.τ k g).map ψ) g
  rw [show (∏ w ∈ d.TaylorWilesPlaces₅, chB w (d.bQ w) (χ w) (c.D.p w g⁻¹)) • (c.τ k g).map ψ =
    GroupRingTwist.twG c.D d.TaylorWilesPlaces₅ d.bQ χ (fun g => (c.τ k g).map ψ) g from rfl, this]
  congr 1
lemma comm_apart (A : Type) [CommRing A] {w w' : Pl c.L} (hw : Gd c.F c.T w) (hw' : Gd c.F c.T w')
    (ap : Apart c.F w w') (V : Subgroup (Gv w c.a)) (V' : Subgroup (Gv w' c.a)) (ψ : Gv w c.a → A)
    (ψ' : Gv w' c.a → A) (g : Gv w c.a) (g' : Gv w' c.a) (hV : V = Kx w c.a ∨ ∃ b, V = Par w b) :
    Commute (hkR (c.D.tr w A c.ι) V V ψ g) (hkR (c.D.tr w' A c.ι) V' V' ψ' g') :=
  LinearMap.ext fun f => (c.hkC c.a c.F c.L c.T c.Γ c.U c.D c.ι A A w w' V V' ψ ψ' g g' (RingHom.id A)
    c.finIdx hw hw' ap hV).1 f
lemma commute_heckeOperator_vOperator {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT)
    (i : Fin d.q) : Commute (c.SphericalHeckeEnd A j.1.1.1) (d.Vop A ψ χ i) := by
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  exact comm_apart A j.1.2.1 (d.taylorWilesPlace_good₂ i) (j.2 _ (d.mem_taylorWilesPlaces_iff₂.2 ⟨i, rfl⟩)) _ _ _ _ _ _ (.inl rfl)
lemma commute_vOperator_vOperator {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i i' : Fin d.q) :
    Commute (d.Vop A ψ χ i) (d.Vop A ψ χ i') := by
  by_cases e : i = i'
  · subst e; exact Commute.refl _
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  refine Commute.sum_left _ _ _ fun m' _ => Commute.smul_left ?_ _
  exact comm_apart A (d.taylorWilesPlace_good₂ i) (d.taylorWilesPlace_good₂ i') (d.w_apart i i' (Ne.symm e)) _ _ _ _ _ _ (.inr ⟨_, rfl⟩)
lemma TT_comm (k : c.κ) (j j' : d.JT) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (hf : f ∈ d.TaylorWilesLevelForms₂ k _ d.alg d.χA) :
    c.SphericalHeckeEnd _ j.1.1.1 (c.SphericalHeckeEnd _ j'.1.1.1 f) = c.SphericalHeckeEnd _ j'.1.1.1 (c.SphericalHeckeEnd _ j.1.1.1 f) := by
  funext x i
  rw [← sub_eq_zero]
  refine gr_sep c.E d.q d.N _ fun ψ => ?_
  let ψ' : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l := ψ.toRingHom
  have e0 : ψ'.comp d.alg = io c.E := by
    ext o; exact ψ.commutes o
  have hS : pf ψ' f ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₅ d.bQ (fun v j y => ψ' (d.χA v j y)) := by
    have := d.map_mem_levelForms₂ k d.alg d.χA ψ' f hf
    rw [e0] at this
    exact this
  have hp := (c.𝒜 k).span d.TaylorWilesPlaces₅ d.bQ _ (d.q2_adm ψ') hS
  have h1 : ∀ j : d.JT, ∀ x : (c.𝒜 k).X, ∃ s : Ql c.l, ∀ f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑))
      d.TaylorWilesPlaces₅ d.bQ (fun v j y => ψ' (d.χA v j y)), c.SphericalHeckeEnd (Ql c.l) j.1.1.1 f = s • f := fun j x =>
    ⟨_, fun f hf => SphericalAtGoodPlaces.eig c.D (c.𝒜 k) (d.q2_adm ψ') x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 hf⟩
  have key := comm_of_pieces _ (c.SphericalHeckeEnd (Ql c.l) j.1.1.1) (c.SphericalHeckeEnd (Ql c.l) j'.1.1.1) (h1 j) (h1 j') _ hp
  have e1 := congr_fun (congr_fun (((map_heckeOperator₂ ψ' _ _).trans (congr_arg _ (map_heckeOperator₂ ψ' _ f))).trans key) x) i
  have e2 := congr_fun (congr_fun ((map_heckeOperator₂ ψ' j'.1.1.1 (c.SphericalHeckeEnd _ j.1.1.1 f)).trans
    (congr_arg _ (map_heckeOperator₂ ψ' j.1.1.1 f))) x) i
  show ψ' _ = 0
  rw [map_sub, sub_eq_zero]
  exact e1.trans e2.symm
def BaseChangedLevelOperators (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A') :=
  d.OpQ A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
def BaseChangedLevelForms₂ (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : Submodule A' (c.Γ → c.ι → A') :=
  d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
lemma baseChangedLevelOperators_id : d.BaseChangedLevelOperators _ (RingHom.id _) = d.OpQ _ d.alg d.χA := by
  simp only [BaseChangedLevelOperators, RingHom.id_comp, RingHom.id_apply]
lemma Sq_id (k : c.κ) : d.BaseChangedLevelForms₂ k _ (RingHom.id _) = d.TaylorWilesLevelForms₂ k _ d.alg d.χA := by
  simp only [BaseChangedLevelForms₂, RingHom.id_comp, RingHom.id_apply]
lemma baseChangedLevelOperators_id_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (hf : f ∈ d.BaseChangedLevelForms₂ k _ (RingHom.id _)) :
    d.BaseChangedLevelOperators _ (RingHom.id _) j (d.BaseChangedLevelOperators _ (RingHom.id _) j' f) = d.BaseChangedLevelOperators _ (RingHom.id _) j' (d.BaseChangedLevelOperators _ (RingHom.id _) j f) := by
  rw [d.Sq_id] at hf
  rw [d.baseChangedLevelOperators_id]
  rcases j with j | i <;> rcases j' with j' | i'
  · exact d.TT_comm k j j' f hf
  · exact LinearMap.congr_fun (d.commute_heckeOperator_vOperator d.alg d.χA j i').eq f
  · exact (LinearMap.congr_fun (d.commute_heckeOperator_vOperator d.alg d.χA j' i).eq f).symm
  · exact LinearMap.congr_fun (d.commute_vOperator_vOperator d.alg d.χA i i').eq f
theorem loc_ex (k : c.κ) : ∃ (e : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin (d.TaylorWilesLevelRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (m : ℕ)
    (C : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin m) (Fin (d.TaylorWilesLevelRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.BaseChangedLevelOperators A' φ) (fun j => φ (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) :=
  loc_free' d.groupRing_completeLocal₂ c.locBC (d.bA k) (d.BaseChangedLevelForms₂ k) (d.levelBasis_baseChange_spec k) d.BaseChangedLevelOperators
    (fun A' _ φ j f hf => d.levelOperator_mem_levelForms₂ k A' _ _ (d.q2_adm φ) j f hf)
    (fun A' _ φ j f => d.map_levelOperator₂ _ _ φ j f) (fun j j' f hf => d.baseChangedLevelOperators_id_comm k j j' f hf) _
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
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces AlgebraicForms₃)
noncomputable section
section
variable {l : ℕ} [Fact l.Prime]
end
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma norm_eigenvalue_sub_lt_one_of_away_taylorWiles (k : c.κ) (x : (c.𝒜 k).X) (hx : ∀ j : d.JT, ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 :=
  c.close_of_cg k x (c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaces₅ fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (hx ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)) j
theorem exists_idempotent_localisation_away_taylorWiles (k : c.κ) : ∃ e ∈ Algebra.adjoin (OE c.E) (Set.range fun j : d.JT => c.T0 k j.1), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)) :=
  c.locBC (OE c.E) (c.D0 k) d.JT (fun j => c.T0 k j.1) (fun j => c.a0 j.1) (completeLocal_integers c.E c.res.fd)
    (fun i j => c.T0_comm k i.1 j.1)
theorem localizedHecke_mat (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
      LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)) := by
  obtain ⟨e, he, hee, hL⟩ := d.exists_idempotent_localisation_away_taylorWiles k
  have pJ := pieces_range c.E c.res.fd (fun j : d.JT => c.T0 k j.1) (fun j => c.a0 j.1) e he hee hL (c.PieceInCoordinates k)
    (fun x j => c.μ0 k x j.1) (fun x z hz j => c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k x z hz j.1) (c.s0 k) (c.s0_spec k)
  have p0 := c.pieces0 k
  have a1 : c.e0 k * e = e := fix_of_range c.E e (c.e0 k) (c.PieceInCoordinates k) _ pJ.2 fun x hx z hz =>
    p0.1 x (d.norm_eigenvalue_sub_lt_one_of_away_taylorWiles k x (Finset.mem_filter.1 hx).2.2) z hz
  have a2 : e * c.e0 k = c.e0 k := fix_of_range c.E (c.e0 k) e (c.PieceInCoordinates k) _ p0.2 fun x hx z hz =>
    pJ.1 x (fun j => (Finset.mem_filter.1 hx).2.2 j.1) z hz
  rw [hL A' φ h1 h2, range_eq_of a1 a2 φ, range_idempotent_map_eq_range_factor (c.latticeRow_mul_latticeCol_eq_one k) (c.latticeCol_mul_latticeRow_eq_idempotent k)]
theorem localized_forms_away (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => c.SphericalHeckeEnd A' j.1.1.1) (fun j => φ (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) =
      ↑(Submodule.map (cb fun i => pf φ (c.b0 k i)) (LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)))) := by
  have hb := (c.b0_spec k A' φ).1
  have hsp := (c.b0_spec k A' φ).2
  have hO : ∀ (j : d.JT) i, c.SphericalHeckeEnd A' j.1.1.1 (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := fun j i => c.sphericalHeckeEnd_basis_mem_span k A' φ j.1.2.1 i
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
    have := (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.SphericalHeckeEnd A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).1
      (by rw [hsp]; exact hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, ← hL] at hx
    rw [← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.SphericalHeckeEnd A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).2 ?_
    simpa only [c.T0_map] using hx
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃ Pl cap)
noncomputable section
section
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
end
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
def ParahoricTraceOperator₂ (A' : Type) [CommRing A'] (i : Fin d.q) : Module.End A' (c.Γ → c.ι → A') :=
  hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
lemma map_localTrace₂ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (i : Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.ParahoricTraceOperator₂ A i f) = d.ParahoricTraceOperator₂ A' i (pf φ f) := by
  haveI : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a (fun _ => 0) _ 1).1
  exact mapCoeff_heckeOperator_two_levels c.D _ _ _ _ φ f
lemma map_prod_localTrace₂ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (s : List (Fin d.q)) (f : c.Γ → c.ι → A) :
    pf φ ((s.map (d.ParahoricTraceOperator₂ A)).prod f) = (s.map (d.ParahoricTraceOperator₂ A')).prod (pf φ f) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [d.map_localTrace₂, ih]
lemma levelTrace_eq_prod_localTrace (A' : Type) [CommRing A'] : d.TrQ A' = ((List.finRange d.q).map (d.ParahoricTraceOperator₂ A')).prod := rfl
lemma map_levelTrace₂ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (f : c.Γ → c.ι → A) :
    pf φ (d.TrQ A f) = d.TrQ A' (pf φ f) := by
  rw [levelTrace_eq_prod_localTrace, levelTrace_eq_prod_localTrace, d.map_prod_localTrace₂]
lemma Tw_HT (A : Type) [CommRing A] (j : d.JT) (i : Fin d.q) : Commute (c.SphericalHeckeEnd A j.1.1.1) (d.ParahoricTraceOperator₂ A i) := by
  have ap := j.2 _ (d.mem_taylorWilesPlaces_iff₂.2 ⟨i, rfl⟩)
  refine (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => ?_).symm
  exact (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun y => tr_comm c.D A c.ι j.1.2.1 (d.taylorWilesPlace_good₂ i) ap y x).symm
lemma commute_heckeOperator_levelTrace (A : Type) [CommRing A] (j : d.JT) : Commute (c.SphericalHeckeEnd A j.1.1.1) (d.TrQ A) := by
  rw [levelTrace_eq_prod_localTrace]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact d.Tw_HT A j i
lemma list_lev (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (s : List (Fin d.q)) (hs : s.Nodup)
    (P : Finset (Pl c.L)) (hP : P ⊆ d.TaylorWilesPlaces₅) (hd : ∀ i ∈ s, d.w i ∉ P) (f : c.Γ → c.ι → A)
    (hf : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) (P ∪ (s.map d.w).toFinset) d.bQ 1) :
    (s.map (d.ParahoricTraceOperator₂ A)).prod f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) P d.bQ 1 := by
  induction s generalizing P f with
  | nil => simpa using hf
  | cons i s ih =>
    have hi : d.w i ∉ P := hd i (by simp)
    have hmem : d.w i ∈ d.TaylorWilesPlaces₅ := d.mem_taylorWilesPlaces_iff₂.2 ⟨i, rfl⟩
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
          rw [(c.𝒜 k).rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _)) (fun g h => by simp only [(c.𝒜 k).inv _ (d.taylorWilesPlace_good₂ i) g h])
      (fun w' h => d.good_of_mem_taylorWilesPlaces₂ (hP h)) hi (d.taylorWilesPlace_good₂ i) (fun w' h => d.apart_of_mem_taylorWilesPlaces₂ hmem (hP h) fun e => hi (e ▸ h))
      (d.bQ (d.w i)) (f := (s.map (d.ParahoricTraceOperator₂ A)).prod f) (by simpa using h2)
    exact h3
lemma levelTrace_mem_forms (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (f : c.Γ → c.ι → A) (hf : f ∈ d.TaylorWilesLevelForms₂ k A ψ 1) :
    d.TrQ A f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map ψ := by
  have e : (List.map d.w (List.finRange d.q)).toFinset = d.TaylorWilesPlaces₅ := by
    ext v; simp [TaylorWilesPlaces₅]
  have := d.list_lev k ψ (List.finRange d.q) (List.nodup_finRange _) ∅ (by simp) (by simp) f (by
    rw [Finset.empty_union, e]; exact hf)
  rw [S_empty] at this
  exact this
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃ Fv Pl)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
abbrev augmentationRingHom₃ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* OE c.E := (PolarisedDeformation.aug c.E d.q d.N).toRingHom
lemma augmentationRingHom_comp_algebraMap : d.augmentationRingHom₃.comp d.alg = RingHom.id _ := by
  ext o; exact congr_arg _ (aug_alg c.E d.q d.N o)
lemma groupRingReduction_comp_algebraMap : d.groupRingReduction.comp d.alg = rs c.E := by
  rw [groupRingReduction, RingHom.comp_assoc]
  exact congr_arg _ d.augmentationRingHom_comp_algebraMap
lemma aug_χ (v : Pl c.L) (j : Fin c.a) (y : Fv v) : d.augmentationRingHom₃ (d.χA v j y) = 1 := by
  simp only [χA]
  split_ifs <;> simp [PolarisedDeformation.aug]
lemma augmentationRingHom_character_eq_one₂ : (fun v j y => d.augmentationRingHom₃ (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → OE c.E) := by
  funext v j y; exact d.aug_χ v j y
lemma groupRingReduction_character_eq_one₂ : (fun v j y => d.groupRingReduction (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → kl c.l) := by
  funext v j y
  show rs c.E (d.augmentationRingHom₃ (d.χA v j y)) = 1
  rw [d.aug_χ, map_one]
lemma baseChangedLevelOperators_augmentation : d.BaseChangedLevelOperators _ d.augmentationRingHom₃ = d.OpQ _ (RingHom.id _) 1 := by rw [BaseChangedLevelOperators, d.augmentationRingHom_comp_algebraMap, d.augmentationRingHom_character_eq_one₂]
lemma Sq_aug (k : c.κ) : d.BaseChangedLevelForms₂ k _ d.augmentationRingHom₃ = d.TaylorWilesLevelForms₂ k _ (RingHom.id _) 1 := by rw [BaseChangedLevelForms₂, d.augmentationRingHom_comp_algebraMap, d.augmentationRingHom_character_eq_one₂]
lemma baseChangedLevelOperators_reduction : d.BaseChangedLevelOperators _ d.groupRingReduction = d.OpQ _ (rs c.E) 1 := by rw [BaseChangedLevelOperators, d.groupRingReduction_comp_algebraMap, d.groupRingReduction_character_eq_one₂]
lemma Sq_red (k : c.κ) : d.BaseChangedLevelForms₂ k _ d.groupRingReduction = d.TaylorWilesLevelForms₂ k _ (rs c.E) 1 := by rw [BaseChangedLevelForms₂, d.groupRingReduction_comp_algebraMap, d.groupRingReduction_character_eq_one₂]
lemma aug_local : IsLocalHom d.augmentationRingHom₃ := ⟨fun x hx => by
  by_contra hu
  have h1 := (d.gr_max x).1 ((mem_maximalIdeal _).2 hu)
  exact (unit_iff.1 hx) h1⟩
lemma red_local : IsLocalHom d.groupRingReduction := by
  have := isLocalHom_residueMap₂ c.E
  have := d.aug_local
  exact RingHom.isLocalHom_comp _ _
lemma levelTrace_mem_localisation₂ (k : c.κ) (f : c.Γ → c.ι → OE c.E)
    (hf : f ∈ Loc (maximalIdeal (OE c.E)) (d.BaseChangedLevelOperators _ d.augmentationRingHom₃) (fun j => d.augmentationRingHom₃ (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k _ d.augmentationRingHom₃)) :
    d.TrQ _ f ∈ Loc (maximalIdeal (OE c.E)) (fun j : d.JT => c.SphericalHeckeEnd (OE c.E) j.1.1.1)
      (fun j => (RingHom.id _) (c.a0 j.1)) (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (RingHom.id _)) := by
  obtain ⟨hS, hN⟩ := hf
  rw [d.Sq_aug] at hS hN
  have hmem := d.levelTrace_mem_forms k _ f hS
  refine ⟨hmem, fun j N => ?_⟩
  obtain ⟨n, hn⟩ := hN (.inl j) N
  refine ⟨n, ?_⟩
  have e1 : d.augmentationRingHom₃ (d.alg (d.aQ (.inl j))) = c.a0 j.1 := congr_fun (congr_arg DFunLike.coe d.augmentationRingHom_comp_algebraMap) _
  beta_reduce at hn ⊢
  rw [e1, d.baseChangedLevelOperators_augmentation, levelOperator_inl₂] at hn
  have cm : Commute ((c.SphericalHeckeEnd (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) (d.TrQ (OE c.E)) :=
    Commute.pow_left ((d.commute_heckeOperator_levelTrace _ j).sub_left ((Commute.one_left _).smul_left _)) n
  have e2 : ((c.SphericalHeckeEnd (OE c.E) j.1.1.1 - (RingHom.id _) (c.a0 j.1) • 1) ^ n) (d.TrQ _ f) =
      d.TrQ _ (((c.SphericalHeckeEnd (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) := LinearMap.congr_fun cm.eq f
  rw [e2]
  have h3 : d.TrQ _ (((c.SphericalHeckeEnd (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) ∈
      Submodule.map (d.TrQ (OE c.E)) (maximalIdeal (OE c.E) ^ N • d.TaylorWilesLevelForms₂ k _ (RingHom.id _) 1) :=
    Submodule.mem_map_of_mem hn
  rw [Submodule.map_smul''] at h3
  refine Submodule.smul_mono le_rfl ?_ h3
  rintro _ ⟨g, hg, rfl⟩
  exact d.levelTrace_mem_forms k _ g hg
lemma mem_residualLocalisedLevelForms_iff (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.LQk k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (d.BaseChangedLevelOperators _ d.groupRingReduction) (fun j => d.groupRingReduction (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k _ d.groupRingReduction) := by
  rw [loc_field, d.Sq_red, d.baseChangedLevelOperators_reduction]
  have e : ∀ j, d.groupRingReduction (d.alg (d.aQ j)) = rs c.E (d.aQ j) := fun j =>
    congr_fun (congr_arg DFunLike.coe d.groupRingReduction_comp_algebraMap) _
  simp only [LQk, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, e]
lemma mem_residualLocalisedBaseForms_iff (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.L0k k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (fun j : d.JT => c.SphericalHeckeEnd (kl c.l) j.1.1.1) (fun j => rs c.E (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (rs c.E)) := by
  rw [loc_field]
  simp only [L0k, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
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
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat residueMap_eq_zero_iff₅)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
theorem G_ex (k : c.κ) {m : ℕ} (C : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hL : Loc (maximalIdeal (OE c.E)) (d.BaseChangedLevelOperators _ d.augmentationRingHom₃) (fun j => d.augmentationRingHom₃ (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k _ d.augmentationRingHom₃) =
      ↑(Submodule.map (cb fun i => pf d.augmentationRingHom₃ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map d.augmentationRingHom₃))))) :
    ∃ G : Matrix (Fin c.dd) (Fin m) (OE c.E), ∀ y : Fin m → OE c.E,
      d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C.map d.augmentationRingHom₃ *ᵥ y)) = cb (c.b0 k) (c.C0' k *ᵥ (G *ᵥ y)) := by
  have hJ := d.localized_forms_away k (OE c.E) (RingHom.id _) (completeLocal_integers c.E c.res.fd) inferInstance
  have h1 : ∀ i : Fin m, ∃ g : Fin c.dd → OE c.E,
      d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C.map d.augmentationRingHom₃ *ᵥ Pi.single i 1)) = cb (c.b0 k) (c.C0' k *ᵥ g) := by
    intro i
    have hm : cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C.map d.augmentationRingHom₃ *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal (OE c.E)) (d.BaseChangedLevelOperators _ d.augmentationRingHom₃) (fun j => d.augmentationRingHom₃ (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k _ d.augmentationRingHom₃) := by
      rw [hL]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    have h2 := d.levelTrace_mem_localisation₂ k _ hm
    rw [hJ] at h2
    obtain ⟨_, ⟨g, rfl⟩, h3⟩ := h2
    refine ⟨g, h3.symm.trans ?_⟩
    rw [Matrix.toLin'_apply]
    rfl
  choose g hg using h1
  refine ⟨Matrix.of fun r i => g i r, fun y => ?_⟩
  let f1 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.augmentationRingHom₃)
  let f2 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    cb (c.b0 k) ∘ₗ Matrix.toLin' (c.C0' k) ∘ₗ Matrix.toLin' (Matrix.of fun r i => g i r)
  have : f1 = f2 := lin_eq_single f1 f2 fun i => by
    simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [hg i]
    congr 2
    ext r
    simp [Matrix.mulVec_single_one]
  simpa [f1, f2] using LinearMap.congr_fun this y
theorem lat_ex (hT : TraceMapBijective c d) (k : c.κ) : ∃ (e : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin (d.TaylorWilesLevelRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : Matrix (Fin (d.TaylorWilesLevelRank k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin c.dd) (Fin (d.TaylorWilesLevelRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.BaseChangedLevelOperators _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    (∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.BaseChangedLevelOperators A' φ) (fun j => φ (d.alg (d.aQ j))) (d.BaseChangedLevelForms₂ k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (e.map φ))))) ∧
    ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.augmentationRingHom₃ (d.bA k i)) (C.map d.augmentationRingHom₃ *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v) := by
  obtain ⟨e, m, C, R, he, h1, h2, hL⟩ := d.loc_ex k
  have hLO := hL (OE c.E) d.augmentationRingHom₃ (completeLocal_integers c.E c.res.fd) d.aug_local
  obtain ⟨G, hG⟩ := d.G_ex k C hLO
  have hLk := hL (kl c.l) d.groupRingReduction (cl_field _) d.red_local
  have hJk := d.localized_forms_away k (kl c.l) (rs c.E) (cl_field _) (isLocalHom_residueMap₂ c.E)
  have H2 : ∀ y : Fin m → kl c.l, d.TrQ _ (cb (fun i => pf d.groupRingReduction (d.bA k i)) (C.map d.groupRingReduction *ᵥ y)) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ (G.map (rs c.E) *ᵥ y)) := by
    let f1 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingReduction (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingReduction)
    let f2 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      cb (fun i => pf (rs c.E) (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0' k).map (rs c.E)) ∘ₗ Matrix.toLin' (G.map (rs c.E))
    have : f1 = f2 := lin_eq_single f1 f2 fun i => by
      have e0 := congr_arg (pf (rs c.E)) (hG (Pi.single i 1))
      rw [d.map_levelTrace₂, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
      have e1 : (fun r => rs c.E ((G *ᵥ Pi.single i 1) r)) = G.map (rs c.E) *ᵥ Pi.single i 1 := by
        rw [← single_map (rs c.E) i]
        exact funext (RingHom.map_mulVec _ _ _)
      rw [e1] at e0
      exact e0
    intro y
    simpa [f1, f2] using LinearMap.congr_fun this y
  have hb := (d.levelBasis_baseChange_spec k (kl c.l) d.groupRingReduction).1
  have hb0 := (c.b0_spec k (kl c.l) (rs c.E)).1
  have hX : ∀ y y', cb (fun i => pf d.groupRingReduction (d.bA k i)) (C.map d.groupRingReduction *ᵥ y) =
      cb (fun i => pf d.groupRingReduction (d.bA k i)) (C.map d.groupRingReduction *ᵥ y') → y = y' := fun y y' h =>
    inj_C h1 d.groupRingReduction (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb h)
  have hY : ∀ z z', cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z') → z = z' := fun z z' h =>
    inj_C (c.latticeRow_mul_latticeCol_eq_one k) (rs c.E) (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb0 h)
  have memQ : ∀ y, cb (fun i => pf d.groupRingReduction (d.bA k i)) (C.map d.groupRingReduction *ᵥ y) ∈ d.LQk k := fun y => by
    rw [d.mem_residualLocalisedLevelForms_iff, hLk]
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have formQ : ∀ f ∈ d.LQk k, ∃ y, cb (fun i => pf d.groupRingReduction (d.bA k i)) (C.map d.groupRingReduction *ᵥ y) = f := fun f hf => by
    rw [d.mem_residualLocalisedLevelForms_iff, hLk] at hf
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := hf
    exact ⟨y, h⟩
  have mem0 : ∀ z, cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) ∈ d.L0k k := fun z => by
    rw [d.mem_residualLocalisedBaseForms_iff, hJk]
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
  · have eZ : (G⁻¹.map d.alg).map d.augmentationRingHom₃ = G⁻¹ := by
      exact Matrix.ext fun i j => congr_fun (congr_arg DFunLike.coe d.augmentationRingHom_comp_algebraMap) (G⁻¹ i j)
    rw [Matrix.map_mul, eZ, ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_mulVec _ G, hGZ, Matrix.one_mulVec]
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mem_lev residueMap_eq_zero_iff₅)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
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
  have hN := d.groupRing_completeLocal₂.1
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
def rB : d.BB →+* kl c.l := Ideal.Quotient.lift d.lam d.groupRingReduction fun a ha => by
  have h := (d.gr_max a).1 (d.lam_le ha)
  exact (residueMap_eq_zero_iff₅ c.E _).2 h
lemma Sq_B (k k' : c.κ) : d.BaseChangedLevelForms₂ k d.BB d.pB = d.BaseChangedLevelForms₂ k' d.BB d.pB := by
  rw [BaseChangedLevelForms₂, BaseChangedLevelForms₂, TaylorWilesLevelForms₂, TaylorWilesLevelForms₂, GroupRingTwist.levelForms_eq_algebraicForms_twist, GroupRingTwist.levelForms_eq_algebraicForms_twist]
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
end TaylorWilesLevelData₄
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
lemma combination_residue_basisMatrix_mulVec (k : c.κ) (z : Fin c.dd → kl c.l) :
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
  rw [← c.combination_residue_basisMatrix_mulVec k, ← c.combination_residue_basisMatrix_mulVec k] at h
  exact inj_C (c.latticeRow_mul_latticeCol_eq_one k) (rs c.E) (by
    simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ (c.b0_spec k (kl c.l) (rs c.E)).1 h)
end Ctx
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules.LocalisedConstituents
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat mat_spec)
noncomputable section
structure Lat {c : Ctx} (d : TaylorWilesLevelData₄ c) where
  DA : c.κ → ℕ
  bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N
  eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
  h1 : ∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
  h2 : ∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))
  h3 : ∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.TaylorWilesLevelForms₂ k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))
  h4 : ∀ k (j : d.JT), (RQ k * mat (bA k) (c.SphericalHeckeEnd _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.LocalisedLatticeHeckeMatrix k j.1
  h5 : ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.SphericalHeckeEnd _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.SphericalHeckeEnd _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
lemma lat_of {c : Ctx} {d : TaylorWilesLevelData₄ c} (h : TaylorWilesLevelData₄.HasTaylorWilesLevelLattice c d) : Nonempty (Lat d) := by
  obtain ⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨DA, bA, eQ, CQ, RQ, h1, h2, h3, h4, h5⟩⟩
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : TaylorWilesLevelData₄ c} (B : Lat d)
def pfA {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') : (c.Γ → c.ι → A) →+ (c.Γ → c.ι → A') where
  toFun := pf φ
  map_zero' := IntegralEigenvalues₂.mapCoeff_zero φ
  map_add' f g := by funext x i; simp [pf]
def LevelOperatorMatrix₂ (k : c.κ) (j : d.JT ⊕ Fin d.q) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  mat (B.bA k) (d.OpQ _ d.alg d.χA j)
lemma li (k : c.κ) : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (B.bA k) := (B.h1 k _ (RingHom.id _)).1
lemma span_eq (k : c.κ) : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) = d.TaylorWilesLevelForms₂ k _ d.alg d.χA :=
  (B.h1 k _ (RingHom.id _)).2
lemma levelOperator_basis_mem_span₂ (k : c.κ) (j : d.JT ⊕ Fin d.q) (i : Fin (B.DA k)) :
    d.OpQ _ d.alg d.χA j (B.bA k i) ∈ Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (B.bA k)) := by
  rw [B.span_eq]
  refine d.levelOperator_mem_levelForms₂ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_
  show B.bA k i ∈ d.TaylorWilesLevelForms₂ k _ d.alg d.χA
  rw [← B.span_eq]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma combination_levelOperatorMatrix_mulVec (k : c.κ) (j : d.JT ⊕ Fin d.q) {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (z : Fin (B.DA k) → A') :
    cb (fun i => pf φ (B.bA k i)) ((B.LevelOperatorMatrix₂ k j).map φ *ᵥ z) =
      d.BaseChangedLevelOperators A' φ j (cb (fun i => pf φ (B.bA k i)) z) := by
  have hc : ∀ i, d.BaseChangedLevelOperators A' φ j (pfA φ (B.bA k i)) = pfA φ (d.OpQ _ d.alg d.χA j (B.bA k i)) := fun i =>
    (d.map_levelOperator₂ d.alg d.χA φ j _).symm
  have hm := mat_map φ (pfA (c := c) φ) (fun c' x => IntegralEigenvalues₂.pf_smul φ c' x) (B.bA k) (B.h1 k A' φ).1
    (d.OpQ _ d.alg d.χA j) (d.BaseChangedLevelOperators A' φ j) (B.levelOperator_basis_mem_span₂ k j) hc
  have hO' : ∀ i, d.BaseChangedLevelOperators A' φ j (pfA φ (B.bA k i)) ∈ Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) := by
    intro i
    have e : Submodule.span A' (Set.range fun i => pfA (c := c) φ (B.bA k i)) = d.BaseChangedLevelForms₂ k A' φ := (B.h1 k A' φ).2
    rw [e]
    refine d.levelOperator_mem_levelForms₂ k A' _ _ (d.q2_adm φ) j _ ?_
    rw [← show Submodule.span A' (Set.range fun i => pf φ (B.bA k i)) = _ from (B.h1 k A' φ).2]
    exact Submodule.subset_span ⟨i, rfl⟩
  have := mat_spec (fun i => pfA (c := c) φ (B.bA k i)) (d.BaseChangedLevelOperators A' φ j) hO' z
  rw [hm] at this
  exact this
lemma levelOperatorMatrix_comm₂ (k : c.κ) (j j' : d.JT ⊕ Fin d.q) : B.LevelOperatorMatrix₂ k j * B.LevelOperatorMatrix₂ k j' = B.LevelOperatorMatrix₂ k j' * B.LevelOperatorMatrix₂ k j := by
  have hs : ∀ j x, cb (B.bA k) (B.LevelOperatorMatrix₂ k j *ᵥ x) = d.OpQ _ d.alg d.χA j (cb (B.bA k) x) := fun j x =>
    mat_spec _ _ (B.levelOperator_basis_mem_span₂ k j) x
  have hmem : ∀ x, cb (B.bA k) x ∈ d.BaseChangedLevelForms₂ k _ (RingHom.id _) := fun x => by
    rw [d.Sq_id, ← B.span_eq, ← range_basisCombination]; exact ⟨x, rfl⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => cb_injective_of_linearIndependent _ (B.li k) ?_
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hs]
  have := d.baseChangedLevelOperators_id_comm k j j' _ (hmem x)
  rw [d.baseChangedLevelOperators_id] at this
  exact this
lemma e_comm (k : c.κ) (j : d.JT ⊕ Fin d.q) : B.eQ k * B.LevelOperatorMatrix₂ k j = B.LevelOperatorMatrix₂ k j * B.eQ k := by
  have h := (B.h2 k).2.2.2
  refine Algebra.adjoin_induction (p := fun y _ => y * B.LevelOperatorMatrix₂ k j = B.LevelOperatorMatrix₂ k j * y) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨j', rfl⟩; exact B.levelOperatorMatrix_comm₂ k j' j
  · intro r; exact (Algebra.commutes' r (B.LevelOperatorMatrix₂ k j))
  · intro x y _ _ hx hy; rw [add_mul, mul_add, hx, hy]
  · intro x y _ _ hx hy; rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
lemma e_C (k : c.κ) : B.eQ k * B.CQ k = B.CQ k := by
  rw [← (B.h2 k).2.1, Matrix.mul_assoc, (B.h2 k).1, Matrix.mul_one]
lemma incl_mul_retract_mul_hecke_mul_incl (k : c.κ) (j : d.JT ⊕ Fin d.q) :
    B.CQ k * (B.RQ k * B.LevelOperatorMatrix₂ k j * B.CQ k) = B.LevelOperatorMatrix₂ k j * B.CQ k := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (B.h2 k).2.1, B.e_comm k j, Matrix.mul_assoc, B.e_C k]
end Lat
end
end LR.BaseLevelHeckeModules.LocalisedConstituents
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules.LocalisedConstituents
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂ (chr prim)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : TaylorWilesLevelData₄ c} (B : Lat d)
omit B in
lemma isLocalHom_groupRingReduction₂ : IsLocalHom d.groupRingReduction := ⟨fun x hx => by
  by_contra h
  have hm : x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (mem_maximalIdeal _).2 h
  have h1 := (d.gr_max x).1 hm
  have h0 : d.groupRingReduction x = 0 := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N x) = 0
    rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ← map_zero (residue (Ol c.l)), ReducedTraces.res_eq_iff]
    show ‖((PolarisedDeformation.aug c.E d.q d.N x : OE c.E) : Ql c.l) - ((0 : Ol c.l) : Ql c.l)‖ < 1
    simpa using h1
  rw [h0] at hx
  exact not_isUnit_zero hx⟩
omit B in
lemma res_chr' (t : DiamondGroup c.l d.q d.N) (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    residue (Ol c.l) (chr c.E t x) = d.groupRingReduction x := RingHom.congr_fun (res_chr c.E t) x
theorem eig_close (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l)
    (hz : (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z) (h0 : z ≠ 0) (j : d.JT ⊕ Fin d.q) (μ : Ql c.l)
    (he : (B.LevelOperatorMatrix₂ k j).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z) : ‖μ - (d.aQ j : Ql c.l)‖ < 1 := by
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
      residue (Ol c.l) ((M.map (chr c.E t) *ᵥ y) i) = (M.map d.groupRingReduction *ᵥ fun i => residue (Ol c.l) (y i)) i := by
    intro D D' M y i
    have h1 := RingHom.map_mulVec (residue (Ol c.l)) (M.map (chr c.E t)) y i
    have h2 : (M.map (chr c.E t)).map (residue (Ol c.l)) = M.map d.groupRingReduction := by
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
  have hzbv : zb = (B.CQ k).map d.groupRingReduction *ᵥ vb := funext fun i => hres _ _ i
  have hvbz : (B.RQ k).map d.groupRingReduction *ᵥ zb = vb := by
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
  have hT : ∀ i, (((B.LevelOperatorMatrix₂ k j).map (chr c.E t) *ᵥ zO) i : Ql c.l) = μ * (zO i : Ql c.l) := by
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
  have hTO : (B.LevelOperatorMatrix₂ k j).map (chr c.E t) *ᵥ zO = μO • zO := funext fun i => Subtype.ext (hT i)
  have hTb : (B.LevelOperatorMatrix₂ k j).map d.groupRingReduction *ᵥ zb = residue (Ol c.l) μO • zb := by
    funext i
    have := hres (B.LevelOperatorMatrix₂ k j) zO i
    rw [hTO] at this
    rw [← this]
    simp [zb]
  have hli := (B.h1 k (kl c.l) d.groupRingReduction).1
  set y := cb (A := kl c.l) (fun i => pf d.groupRingReduction (B.bA k i)) zb with hy
  have hy0 : y ≠ 0 := fun e => hzb0 (cb_injective_of_linearIndependent _ hli (by rw [← hy, e, map_zero]))
  have hO : d.BaseChangedLevelOperators (kl c.l) d.groupRingReduction j y = residue (Ol c.l) μO • y := by
    rw [hy, ← B.combination_levelOperatorMatrix_mulVec, hTb, map_smul]
  have hL : y ∈ Loc (maximalIdeal (kl c.l)) (d.OpQ (kl c.l) (d.groupRingReduction.comp d.alg) fun v j y => d.groupRingReduction (d.χA v j y))
      (fun j => d.groupRingReduction (d.alg (d.aQ j)))
      (d.TaylorWilesLevelForms₂ k (kl c.l) (d.groupRingReduction.comp d.alg) fun v j y => d.groupRingReduction (d.χA v j y)) := by
    rw [B.h3 k (kl c.l) d.groupRingReduction (cl_field _) isLocalHom_groupRingReduction₂]
    exact ⟨zb, ⟨vb, by rw [Matrix.toLin'_apply, hzbv]⟩, rfl⟩
  obtain ⟨-, hn⟩ := (loc_field _ _ _ _).1 hL
  obtain ⟨n, hn⟩ := hn j
  have h2 := ResidualOperators₂.pow_eig _ (d.groupRingReduction (d.alg (d.aQ j))) _ hO n
  have h3 : (residue (Ol c.l) μO - d.groupRingReduction (d.alg (d.aQ j))) ^ n • y = 0 := h2.symm.trans hn
  have h4 : residue (Ol c.l) μO = d.groupRingReduction (d.alg (d.aQ j)) := by
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 (by first | exact pow_eq_zero h | exact eq_zero_of_pow_eq_zero h)
    · exact absurd h hy0
  have h5 : d.groupRingReduction (d.alg (d.aQ j)) = residue (Ol c.l) (coefficientRingInclusion₂ c.E (d.aQ j)) := by
    show rs c.E (PolarisedDeformation.aug c.E d.q d.N (algebraMap _ _ (d.aQ j))) = _
    rw [AlgHom.commutes]; rfl
  rw [h5, ReducedTraces.res_eq_iff] at h4
  exact h4
end Lat
end
end LR.BaseLevelHeckeModules.LocalisedConstituents
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules.LocalisedConstituents
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (cap)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io mat)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : TaylorWilesLevelData₄ c} (B : Lat d)
abbrev characterCombination (k : c.κ) (t : DiamondGroup c.l d.q d.N) : (Fin (B.DA k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (groupRingCharacterToField c.E t) (B.bA k i)
lemma characterCombination_injective (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Function.Injective (B.characterCombination k t) :=
  cb_injective_of_linearIndependent _ (B.h1 k _ _).1
lemma range_characterCombination_eq (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (B.characterCombination k t) = d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t) :=
  (range_basisCombination _).trans (B.h1 k _ _).2
lemma characterCombination_levelOperatorMatrix_mulVec (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (z : Fin (B.DA k) → Ql c.l) :
    B.characterCombination k t ((B.LevelOperatorMatrix₂ k j).map (groupRingCharacterToField c.E t) *ᵥ z) = d.BaseChangedLevelOperators (Ql c.l) (groupRingCharacterToField c.E t) j (B.characterCombination k t z) :=
  B.combination_levelOperatorMatrix_mulVec k j _ z
omit B in
lemma Sq_eq (k : c.κ) (t : DiamondGroup c.l d.q d.N) : d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t) =
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₅ d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [TaylorWilesLevelData₄.BaseChangedLevelForms₂, TaylorWilesLevelData₄.TaylorWilesLevelForms₂, show (groupRingCharacterToField c.E t).comp d.alg = io c.E from groupRingCharacterToField_comp_algebraMap c.E t]
  rfl
omit B in
lemma levelOperator_mem_constituent₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) (j : d.JT ⊕ Fin d.q) (x : (c.𝒜 k).X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ (c.𝒜 k).V x) : d.BaseChangedLevelOperators (Ql c.l) (groupRingCharacterToField c.E t) j f ∈ (c.𝒜 k).V x := by
  rcases j with j | i
  · have : Finite (Kx j.1.1.1 c.a ⧸ cap (Kx j.1.1.1 c.a) (Kx j.1.1.1 c.a) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))) :=
      (c.finIdx c.L j.1.1.1 c.a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1))).1
    exact HeckeOperatorCongruence.tr_sub c.D j.1.1.1 ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x j.1.1.1 j.1.2.1 h f hf)
      (Kx j.1.1.1 c.a) 1 (diagonalPowerOnSet (c.unif j.1.1.1) (firstS c.a 1)) hf
  · rw [TaylorWilesLevelData₄.BaseChangedLevelOperators, d.levelOperator_inr₂, TaylorWilesLevelData₄.Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have := (c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m))).1
    exact HeckeOperatorCongruence.tr_sub c.D (d.w i) ((c.𝒜 k).V x) (fun h f hf => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good₂ i) h f hf)
      (Par (d.w i) (d.bQ (d.w i))) _ (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a m)) hf
def CharacterEigenPiece (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (B.DA k) → Ql c.l) :=
  LinearMap.ker (Matrix.toLin' ((B.eQ k).map (groupRingCharacterToField c.E t)) - 1) ⊓ ((c.𝒜 k).V x).comap (B.characterCombination k t)
lemma mem_localisedPiece_iff {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l} :
    z ∈ B.CharacterEigenPiece k t x ↔ (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z ∧ B.characterCombination k t z ∈ (c.𝒜 k).V x := by
  rw [CharacterEigenPiece, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, Module.End.one_apply,
    sub_eq_zero, Submodule.mem_comap]
lemma adj_V (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) {y : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)}
    (hy : y ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (B.bA k) (d.OpQ _ d.alg d.χA j))) :
    ∀ z, B.characterCombination k t z ∈ (c.𝒜 k).V x → B.characterCombination k t (y.map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x :=
  adjoin_stable (groupRingCharacterToField c.E t) _ (((c.𝒜 k).V x).comap (B.characterCombination k t)) (by
    rintro _ ⟨j, rfl⟩ z hz
    show B.characterCombination k t ((B.LevelOperatorMatrix₂ k j).map (groupRingCharacterToField c.E t) *ᵥ z) ∈ (c.𝒜 k).V x
    rw [B.characterCombination_levelOperatorMatrix_mulVec k t j z]
    exact levelOperator_mem_constituent₂ k t j x hz) hy
lemma e_idem (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    (B.eQ k).map (groupRingCharacterToField c.E t) * (B.eQ k).map (groupRingCharacterToField c.E t) = (B.eQ k).map (groupRingCharacterToField c.E t) := by
  rw [← Matrix.map_mul, (B.h2 k).2.2.1]
lemma e_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) {z : Fin (B.DA k) → Ql c.l}
    (hz : z ∈ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t)))) :
    (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ z = z := by
  obtain ⟨u, rfl⟩ := hz
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_C]
lemma localisedPiece_le_range (k : c.κ) (t : DiamondGroup c.l d.q d.N) (x : (c.𝒜 k).X) :
    B.CharacterEigenPiece k t x ≤ LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) := by
  intro z hz
  refine ⟨(B.RQ k).map (groupRingCharacterToField c.E t) *ᵥ z, ?_⟩
  rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, (B.h2 k).2.1]
  exact (B.mem_localisedPiece_iff.1 hz).1
theorem top_pieces (k : c.κ) (t : DiamondGroup c.l d.q d.N) : ∃ s : Finset (c.𝒜 k).X,
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ s, B.CharacterEigenPiece k t x := by
  have hfg : (d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t)).FG := by
    rw [← B.range_characterCombination_eq, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (B.DA k) → Ql c.l)).map _
  have hS : d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t) ≤ ⨆ x, (c.𝒜 k).V x ⊓ d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t) := by
    rw [Sq_eq]
    exact (c.𝒜 k).span _ _ _ (d.q2_adm (groupRingCharacterToField c.E t))
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg _ hS
  refine ⟨s, fun z hz => ?_⟩
  have hez := B.e_range k t hz
  have h1 : B.characterCombination k t z ∈ ⨆ x ∈ s, (c.𝒜 k).V x ⊓ d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t) :=
    hs (by rw [← B.range_characterCombination_eq]; exact ⟨z, rfl⟩)
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1
  obtain ⟨μ, hμ⟩ := h1
  have hz' : ∀ x, ∃ y, B.characterCombination k t y = μ x := fun x => by
    have h2 : (μ x : c.Γ → c.ι → Ql c.l) ∈ d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t) := (μ x).2.2
    have h3 : (μ x : c.Γ → c.ι → Ql c.l) ∈ LinearMap.range (B.characterCombination k t) := by
      rw [B.range_characterCombination_eq]; exact h2
    exact h3
  choose y hy using hz'
  have e1 : z = ∑ x ∈ s, y x := B.characterCombination_injective k t (by rw [map_sum]; simp only [hy]; exact hμ.symm)
  have e2 : z = ∑ x ∈ s, (B.eQ k).map (groupRingCharacterToField c.E t) *ᵥ y x := by
    rw [← Matrix.mulVec_sum, ← e1, hez]
  rw [e2]
  refine Submodule.sum_mem _ fun x hx => ?_
  refine Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx (B.mem_localisedPiece_iff.2 ⟨?_, ?_⟩))
  · rw [Matrix.mulVec_mulVec, B.e_idem]
  · exact B.adj_V k t x (B.h2 k).2.2.2 _ (by rw [hy]; exact (μ x).2.1)
def sS (k : c.κ) (t : DiamondGroup c.l d.q d.N) : Finset (c.𝒜 k).X := Classical.choose (B.top_pieces k t)
lemma range_le_biSup_localisedPiece (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤ ⨆ x ∈ B.sS k t, B.CharacterEigenPiece k t x :=
  Classical.choose_spec (B.top_pieces k t)
def HeckeModulePoints₂ (k : c.κ) : Type :=
  {p : DiamondGroup c.l d.q d.N × (c.𝒜 k).X // p.2 ∈ B.sS k p.1 ∧ B.CharacterEigenPiece k p.1 p.2 ≠ ⊥}
instance (k : c.κ) : Finite (B.HeckeModulePoints₂ k) :=
  Finite.of_injective (β := Σ t : DiamondGroup c.l d.q d.N, {x // x ∈ B.sS k t})
    (fun p => ⟨p.1.1, ⟨p.1.2, p.2.1⟩⟩) (by
      rintro ⟨⟨t, x⟩, h⟩ ⟨⟨t', x'⟩, h'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have := eq_of_heq e
      simp only [Subtype.mk.injEq] at this
      subst this
      rfl)
lemma range_le_iSup_heckeModulePoints₂ (k : c.κ) (t : DiamondGroup c.l d.q d.N) :
    LinearMap.range (Matrix.toLin' ((B.CQ k).map (groupRingCharacterToField c.E t))) ≤
      ⨆ p : {p : B.HeckeModulePoints₂ k // p.1.1 = t}, B.CharacterEigenPiece k p.1.1.1 p.1.1.2 := by
  refine (B.range_le_biSup_localisedPiece k t).trans (iSup₂_le fun x hx => ?_)
  by_cases h : B.CharacterEigenPiece k t x = ⊥
  · rw [h]; exact bot_le
  · exact le_iSup (fun p : {p : B.HeckeModulePoints₂ k // p.1.1 = t} => B.CharacterEigenPiece k p.1.1.1 p.1.1.2) ⟨⟨(t, x), hx, h⟩, rfl⟩
end Lat
end
end LR.BaseLevelHeckeModules.LocalisedConstituents
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules.LocalisedConstituents
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (HasSameResidualTraces rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (lift trace_generic_conj)
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : TaylorWilesLevelData₄ c} (B : Lat d)
lemma basisComb_mem_forms (k : c.κ) (t : DiamondGroup c.l d.q d.N) (z : Fin (B.DA k) → Ql c.l) :
    B.characterCombination k t z ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₅ d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) := by
  rw [← Sq_eq, ← B.range_characterCombination_eq]; exact ⟨z, rfl⟩
variable {B} {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X} {z : Fin (B.DA k) → Ql c.l}
lemma characterCombination_mem_of_mem_localisedPiece (hz : z ∈ B.CharacterEigenPiece k t x) : B.characterCombination k t z ∈ (c.𝒜 k).V x ⊓
    c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaces₅ d.bQ (fun v j y => groupRingCharacterToField c.E t (d.χA v j y)) :=
  ⟨(B.mem_localisedPiece_iff.1 hz).2, B.basisComb_mem_forms k t z⟩
lemma T_eig (hz : z ∈ B.CharacterEigenPiece k t x) (j : d.JT) :
    (B.LevelOperatorMatrix₂ k (.inl j)).map (groupRingCharacterToField c.E t) *ᵥ z = c.μ0 k x j.1 • z := by
  apply B.characterCombination_injective k t
  rw [B.characterCombination_levelOperatorMatrix_mulVec, map_smul]
  exact SphericalAtGoodPlaces.eig c.D (c.𝒜 k) (d.q2_adm _) x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 (characterCombination_mem_of_mem_localisedPiece hz)
lemma close_T (hz : z ∈ B.CharacterEigenPiece k t x) (h0 : z ≠ 0) (j : d.JT) :
    ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1 :=
  B.eig_close k t z (B.mem_localisedPiece_iff.1 hz).1 h0 (.inl j) _ (T_eig hz j)
theorem congruent_of_mem_localisedPiece (hz : z ∈ B.CharacterEigenPiece k t x) (h0 : z ≠ 0) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) :=
  c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaces₅ fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (close_T hz h0 ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)
variable (B) in
theorem common (hne : B.CharacterEigenPiece k t x ≠ ⊥) : ∃ z ∈ B.CharacterEigenPiece k t x, z ≠ 0 ∧
    ∀ i, ∃ μ : Ql c.l, (B.LevelOperatorMatrix₂ k (.inr i)).map (groupRingCharacterToField c.E t) *ᵥ z = μ • z := by
  have st : ∀ i : Fin d.q, ∀ z ∈ B.CharacterEigenPiece k t x,
      Matrix.toLin' ((B.LevelOperatorMatrix₂ k (.inr i)).map (groupRingCharacterToField c.E t)) z ∈ B.CharacterEigenPiece k t x := by
    intro i z hz
    obtain ⟨h1, h2⟩ := B.mem_localisedPiece_iff.1 hz
    rw [Matrix.toLin'_apply]
    refine B.mem_localisedPiece_iff.2 ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, B.e_comm, Matrix.map_mul, ← Matrix.mulVec_mulVec, h1]
    · rw [B.characterCombination_levelOperatorMatrix_mulVec]; exact levelOperator_mem_constituent₂ k t _ x h2
  let fo : Fin d.q → Module.End (Ql c.l) (B.CharacterEigenPiece k t x) := fun i => (Matrix.toLin' _).restrict (st i)
  have hc : ∀ i i', Commute (fo i) (fo i') := fun i i' => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show Matrix.toLin' ((B.LevelOperatorMatrix₂ k (.inr i)).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.LevelOperatorMatrix₂ k (.inr i')).map (groupRingCharacterToField c.E t)) v.1) =
      Matrix.toLin' ((B.LevelOperatorMatrix₂ k (.inr i')).map (groupRingCharacterToField c.E t)) (Matrix.toLin' ((B.LevelOperatorMatrix₂ k (.inr i)).map (groupRingCharacterToField c.E t)) v.1)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, B.levelOperatorMatrix_comm₂ k (.inr i) (.inr i')]
  have : Nontrivial (B.CharacterEigenPiece k t x) := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨v, hv0, hv⟩ := c.commonEig (Ql c.l) (B.CharacterEigenPiece k t x) (Fin d.q) fo hc inferInstance
  refine ⟨v, v.2, fun e => hv0 (Subtype.ext e), fun i => ?_⟩
  obtain ⟨s, hs⟩ := hv i
  refine ⟨s, ?_⟩
  have := congrArg Subtype.val hs
  rw [← Matrix.toLin'_apply]
  exact this
lemma iso_generic_conj (X : GL (Fin c.a) (Ol c.l)) (r : Rep c.a (Ol c.l)) :
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen (cj X r)) (gen r) := Ctx.generic_conj_iso _ _ _
theorem unramified_of_mem_localisedPiece (hz : z ∈ B.CharacterEigenPiece k t x) (h0 : z ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal)
    (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) (hS : ∀ i, ¬ Same c.F (d.Q.P i) P) : Unram c.L P ((c.𝒜 k).r x) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw, hgd, hap⟩ := (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).2 P hP hO hS hs
    have hap' : ∀ w' ∈ d.TaylorWilesPlaces₅, Apart c.F w w' := fun w' h => by
      obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaces_iff₂.1 h
      exact hap i _ (d.taylorWilesPlace_under_prime i)
    refine ((c.𝒜 k).sph x w P hgd hw ?_).1
    refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨(characterCombination_mem_of_mem_localisedPiece hz).1, ?_⟩, fun e => h0 (B.characterCombination_injective k t (by rw [e, map_zero]))⟩
    exact SphericalAtGoodPlaces.S_le_Iso' c.D (c.𝒜 k) (d.q2_adm _) hgd hap' (characterCombination_mem_of_mem_localisedPiece hz).2
  · exact (c.𝒜 k).inert x P hP hO hs
theorem piece (hTW : TaylorWilesLevelData₄.TaylorWilesForPiece c d) {τ : Fin d.q → G}
    (hτ : ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1)
    (hne : B.CharacterEigenPiece k t x ≠ ⊥) (X : GL (Fin c.a) (Ol c.l)) (hX : cj X ((c.𝒜 k).r x) ∈ Lifts (Gal c.L) c.ρb) :
    PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P (cj X ((c.𝒜 k).r x)) ∧ (∀ P ∈ c.T, c.S k P (cj X ((c.𝒜 k).r x))) ∧
    ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) (cj X ((c.𝒜 k).r x)) (τ i) (groupRingCharacterToField c.E t (d.groupRingFactorGenerator₂ i)) := by
  obtain ⟨z, hz, h0, hV⟩ := B.common hne
  have hf0 : B.characterCombination k t z ≠ 0 := fun e => h0 (B.characterCombination_injective k t (by rw [e, map_zero]))
  refine ⟨⟨hX, fun s hs hsL g hg => ?_, fun P hP hO hS g hg => ?_⟩, fun P hP => ?_, fun i => ?_⟩
  · show _ * (gen (cj X _) _).val.trace = (gen (cj X _) _).val.trace
    rw [trace_generic_conj, trace_generic_conj]
    exact (c.𝒜 k).pol x s hs hsL g hg
  · have := unramified_of_mem_localisedPiece hz h0 hP hO hS g hg
    simp [cj, this]
  · exact c.hS k x d.TaylorWilesPlaces₅ d.bQ _ (d.q2_adm (groupRingCharacterToField c.E t))
      ((Submodule.ne_bot_iff _).2 ⟨_, characterCombination_mem_of_mem_localisedPiece hz, hf0⟩) _ hX (iso_generic_conj X _) P hP
  · refine hTW τ hτ k x (groupRingCharacterToField c.E t) (B.characterCombination k t z) (groupRingCharacterToField_comp_algebraMap c.E t) hf0 ?_ (fun j => close_T hz h0 j) ?_ _ hX
      (iso_generic_conj X _) i
    · refine ⟨(characterCombination_mem_of_mem_localisedPiece hz).1, ?_⟩
      show _ ∈ d.BaseChangedLevelForms₂ k (Ql c.l) (groupRingCharacterToField c.E t)
      rw [← B.range_characterCombination_eq]; exact ⟨z, rfl⟩
    · intro i
      obtain ⟨μ, hμ⟩ := hV i
      refine ⟨μ, B.eig_close k t z (B.mem_localisedPiece_iff.1 hz).1 h0 (.inr i) μ hμ, 1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 := B.characterCombination_levelOperatorMatrix_mulVec k t (.inr i) z
      rw [hμ, map_smul] at h1
      exact h1.symm
end Lat
end
end LR.BaseLevelHeckeModules.LocalisedConstituents
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules.LocalisedConstituents
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems (HasSameResidualTraces Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io lift mat trace_generic_conj)
noncomputable section
section dense
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
def GeometricFrobeniusApart : Set G := {g | ∃ j : d.JT, g = j.1.1.2.2⁻¹}
lemma Dn_sub : GeometricFrobeniusApart d ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j.1)
theorem Dn_dense : (Gal c.L : Set G) ⊆ closure (GeometricFrobeniusApart d) := by
  choose pw hpw hpm using fun w' : Pl c.L => ReducedTraces.exists_prime_mem w'
  exact c.splitDense c.F c.L c.T (d.TaylorWilesPlaces₅.image pw) (closure (GeometricFrobeniusApart d)) c.res.cm isClosed_closure
    fun w P φ hw hP hB hφ => subset_closure ⟨⟨⟨(w, P, φ), hw, hP, hφ⟩, fun w' hw' =>
      ReducedTraces.apart_of (hpm w') fun hmem =>
        hB (pw w') (Finset.mem_image_of_mem _ hw') (hpw w') ((ReducedTraces.natCast_mem_iff_of_over hP _).2 hmem)⟩, rfl⟩
end dense
lemma heckeMatrix_eq_of_frobenius_eq₂ {c : Ctx} (k : c.κ) (j j' : c.J0) (h : j.1.2.2 = j'.1.2.2) : c.LocalisedLatticeHeckeMatrix k j = c.LocalisedLatticeHeckeMatrix k j' := by
  have hz : ∀ z ∈ ⨆ x : c.X0 k, c.PieceInCoordinates k x.1,
      (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z := by
    intro z hz
    refine Submodule.iSup_induction (fun x : c.X0 k => c.PieceInCoordinates k x.1)
      (motive := fun z => (c.T0 k j).map (io c.E) *ᵥ z = (c.T0 k j').map (io c.E) *ᵥ z) hz ?_ ?_ ?_
    · intro x z hz
      rw [c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k x.1 z hz j, c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k x.1 z hz j', Ctx.μ0, Ctx.μ0, h]
    · simp
    · intro a b ha hb; rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb]
  have hC : (c.T0 k j * c.C0' k).map (io c.E) = (c.T0 k j' * c.C0' k).map (io c.E) := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    simp only [Matrix.toLin'_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    refine hz _ (c.range_embedding_le_iSup_pieceInCoordinates k ?_)
    rw [c.range_baseChange_embedding_eq_range_basisMatrix]
    exact ⟨v, by rw [Matrix.toLin'_apply]⟩
  have hC' : c.T0 k j * c.C0' k = c.T0 k j' * c.C0' k :=
    Matrix.map_injective Subtype.val_injective hC
  rw [Ctx.LocalisedLatticeHeckeMatrix, Ctx.LocalisedLatticeHeckeMatrix, Matrix.mul_assoc, Matrix.mul_assoc, hC']
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : TaylorWilesLevelData₄ c} (B : Lat d)
def FrobeniusHeckeMatrix (k : c.κ) (g : G) : Matrix (Fin (B.DA k)) (Fin (B.DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  if h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ then B.LevelOperatorMatrix₂ k (.inl (Classical.choose h)) else 0
lemma frobeniusHeckeMatrix_eq_levelOperatorMatrix (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) :
    B.FrobeniusHeckeMatrix k g = B.LevelOperatorMatrix₂ k (.inl (Classical.choose h)) := dif_pos h
lemma cg_X {k : c.κ} (p : B.HeckeModulePoints₂ k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r p.1.2) := by
  obtain ⟨z, hz, h0, -⟩ := B.common p.2.2
  exact congruent_of_mem_localisedPiece hz h0
def XlQ {k : c.κ} (p : B.HeckeModulePoints₂ k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
lemma conj_heckeModulePoint_mem_lifts {k : c.κ} (p : B.HeckeModulePoints₂ k) : cj (B.XlQ p) ((c.𝒜 k).r p.1.2) ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont p.1.2) (B.cg_X p))
def rrQ {k : c.κ} (p : B.HeckeModulePoints₂ k) : Rep c.a (Ol c.l) := cj (B.XlQ p) ((c.𝒜 k).r p.1.2)
theorem hm (k : c.κ) : ∃ (W : B.HeckeModulePoints₂ k → Submodule (Ql c.l) (Ql c.l ⊗[OE c.E] (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)))
      (t : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)), (⨆ x, W x = ⊤) ∧ (∀ x, W x ≠ ⊥) ∧
      (∀ g ∈ Gal c.L, ∀ x, ∀ w ∈ W x, (t g).baseChange (Ql c.l) w = (gen (B.rrQ x) g).val.trace • w) ∧
      (∀ g ∈ GeometricFrobeniusApart d, t g = t₀m (B.CQ k) (B.RQ k) (B.FrobeniusHeckeMatrix k g)) ∧
      (∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m') ∧
      ∀ (x : B.HeckeModulePoints₂ k) (y : PolarisedDeformation.DiamondGroupRing c.E d.q d.N), ∀ w ∈ W x,
        ((y • LinearMap.id : Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))).baseChange (Ql c.l) w =
          groupRingCharacterToField c.E x.1.1 y • w := by
  refine heckeModule_build c.hmext c.res.fd c.L (B.h2 k).1 (fun p : B.HeckeModulePoints₂ k => p.1.1) (fun p => B.rrQ p)
    (fun p => (B.conj_heckeModulePoint_mem_lifts p).1) (fun p => B.CharacterEigenPiece k p.1.1 p.1.2) (fun p => p.2.2) (fun p => B.localisedPiece_le_range k _ _)
    (B.range_le_iSup_heckeModulePoints₂ k) (GeometricFrobeniusApart d) (Dn_sub d) (Dn_dense d) (B.FrobeniusHeckeMatrix k) ?_ ?_
  · rintro g h s
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [← Matrix.map_mul, ← Matrix.map_mul, B.frobeniusHeckeMatrix_eq_levelOperatorMatrix k h', B.incl_mul_retract_mul_hecke_mul_incl]
  · rintro g h p z hz
    have h' : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := h
    rw [B.frobeniusHeckeMatrix_eq_levelOperatorMatrix k h', T_eig hz, rrQ, trace_generic_conj, Ctx.μ0, ← Classical.choose_spec h']
lemma t₀_apply (k : c.κ) {g : G} (h : ∃ j : d.JT, g = j.1.1.2.2⁻¹) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    t₀m (B.CQ k) (B.RQ k) (B.FrobeniusHeckeMatrix k g) m =
      (B.RQ k * mat (B.bA k) (c.SphericalHeckeEnd _ (Classical.choose h).1.1.1) * B.CQ k) *ᵥ m := by
  rw [B.frobeniusHeckeMatrix_eq_levelOperatorMatrix k h]; rfl
theorem aug_Dn (k : c.κ) {g : G} (hg : g ∈ GeometricFrobeniusApart d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    (fun j => PolarisedDeformation.aug c.E d.q d.N (t₀m (B.CQ k) (B.RQ k) (B.FrobeniusHeckeMatrix k g) m j)) =
      c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j) := by
  have h : ∃ j : d.JT, g = j.1.1.2.2⁻¹ := hg
  have h' : ∃ j : c.J0, g = j.1.2.2⁻¹ := ⟨(Classical.choose h).1, Classical.choose_spec h⟩
  rw [c.t0_Dn k g h', Ctx.t00, dif_pos h', B.t₀_apply k h, Matrix.toLin'_apply]
  have e : c.LocalisedLatticeHeckeMatrix k (Classical.choose h') = c.LocalisedLatticeHeckeMatrix k (Classical.choose h).1 :=
    heckeMatrix_eq_of_frobenius_eq₂ k _ _ (inv_injective ((Classical.choose_spec h').symm.trans (Classical.choose_spec h)))
  rw [e, ← B.h4 k]
  funext i
  exact RingHom.map_mulVec (PolarisedDeformation.aug c.E d.q d.N).toRingHom _ m i
theorem cong_Dn (k k' : c.κ) {g : G} (hg : g ∈ GeometricFrobeniusApart d) (m : Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (i : Fin c.dd) :
    t₀m (B.CQ k) (B.RQ k) (B.FrobeniusHeckeMatrix k g) m i - t₀m (B.CQ k') (B.RQ k') (B.FrobeniusHeckeMatrix k' g) m i ∈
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
end LR.BaseLevelHeckeModules.LocalisedConstituents
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules.LocalisedConstituents
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (pow_small)
noncomputable section
section ext
variable {c : Ctx} {d : TaylorWilesLevelData₄ c}
lemma l_mem : algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (c.l : OE c.E) ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :=
  Ideal.subset_span ⟨c.l, by simpa using norm_l_lt, rfl⟩
theorem cong_ext (t t' : G → Module.End (OE c.E) (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hD : ∀ g ∈ GeometricFrobeniusApart d, ∀ m i, t g m i - t' g m i ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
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
    (hD : ∀ g ∈ GeometricFrobeniusApart d, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N (t g m j)) = c.t0 k g fun j => PolarisedDeformation.aug c.E d.q d.N (m j))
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
theorem levelHeckeModule_of_taylorWilesForPiece {c : Ctx} {d : TaylorWilesLevelData₄ c} (hTW : TaylorWilesLevelData₄.TaylorWilesForPiece c d) (hT : TaylorWilesLevelData₄.TauEx c d) : TaylorWilesLevelData₄.HeckeModulesAtTaylorWilesLevel c d := by
  intro hL
  obtain ⟨B⟩ := lat_of hL
  obtain ⟨τ, hτ⟩ := hT
  choose W t htop hne hact hDn hcont hdia using fun k => B.hm k
  let M : ∀ k, PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := fun k =>
    { X := B.HeckeModulePoints₂ k, fin := inferInstance, r := fun p => B.rrQ p, W := W k, top := htop k, ne := hne k,
      t := t k, act := hact k }
  refine ⟨M, τ, fun i => (hτ i).1, fun k x => ?_, fun k g hg m => ?_, fun k k' g hg m j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Lat.piece hTW hτ x.2.2 (B.XlQ x) (B.conj_heckeModulePoint_mem_lifts x)
    exact ⟨h1, h2, fun i => ⟨_, h3 i, fun w hw => hdia k x _ w hw⟩⟩
  · exact aug_ext k (t k) (fun g hg m => by rw [hDn k g hg]; exact B.aug_Dn k hg m) (hcont k) hg m
  · exact cong_ext (t k) (t k') (fun g hg m i => by
      rw [hDn k g hg, hDn k' g hg]; exact B.cong_Dn k k' hg m i) (hcont k) (hcont k') hg m j
end
end LR.BaseLevelHeckeModules.LocalisedConstituents
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (rc)
noncomputable section
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma q3_ℓ_surj (i : Fin d.q) : ∃ y, Valued.v y = 1 ∧ d.ℓ (d.w i) y = 1 := by
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact this.2.2 1
theorem tauEx (c : Ctx) (d : TaylorWilesLevelData₄ c) : TauEx c d := by
  have h : ∀ i, ∃ τ : G, τ ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) τ) = 1 := by
    intro i
    obtain ⟨y, hy, hl⟩ := d.q3_ℓ_surj i
    have hy0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    obtain ⟨g, hg, hr, hI, -⟩ := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWilesPlace_under_prime i)).2.1 (Units.mk0 y hy0)
    exact ⟨g, ⟨hI hy, hg.2⟩, by rw [hr]; exact hl⟩
  choose τ hτ using h
  exact ⟨τ, hτ⟩
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
