import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.CharactersSeparatePoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceGradedPieces
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.IwahoriLevelTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Uniformisers
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Gd Pl Small)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (blk)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma q2_w_inj : Function.Injective d.w := fun i j h => by
  by_contra hne
  have := d.w_apart i j (Ne.symm hne)
  rw [h] at this
  exact UnitaryFormTowers.not_apart_self _ this
lemma mem_taylorWilesPlaceFinset {v : Pl c.L} : v ∈ d.TaylorWilesPlaceFinset ↔ ∃ i, d.w i = v := by simp [TaylorWilesPlaceFinset]
lemma good_of_mem_taylorWilesPlaceFinset {v : Pl c.L} (h : v ∈ d.TaylorWilesPlaceFinset) : Gd c.F c.T v := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h; exact d.taylorWiles_place_good i
lemma apart_of_mem_taylorWilesPlaceFinset {v v' : Pl c.L} (h : v ∈ d.TaylorWilesPlaceFinset) (h' : v' ∈ d.TaylorWilesPlaceFinset) (hne : v ≠ v') : Apart c.F v v' := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h
  obtain ⟨j, rfl⟩ := d.mem_taylorWilesPlaceFinset.1 h'
  exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma q2_n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim]; simp
lemma monotone_bQ_and_lt_rank (v : Pl c.L) (h : ∃ i, d.w i = v) : Monotone (d.bQ v) ∧ ∀ i, d.bQ v i < c.a := by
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
    Adm c.F c.T d.TaylorWilesPlaceFinset d.bQ (fun v j y => φ (d.χA v j y)) :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaceFinset hv, (d.monotone_bQ_and_lt_rank v (d.mem_taylorWilesPlaceFinset.1 hv)).1, (d.monotone_bQ_and_lt_rank v (d.mem_taylorWilesPlaceFinset.1 hv)).2,
    fun j => GroupRingTwist.tame_map φ (d.χA_tame v (d.mem_taylorWilesPlaceFinset.1 hv) j)⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaceFinset h h' e⟩
lemma admissible_taylorWilesPlaceFinset_one (A' : Type) [CommRing A'] : Adm c.F c.T d.TaylorWilesPlaceFinset d.bQ (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A') :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaceFinset hv, (d.monotone_bQ_and_lt_rank v (d.mem_taylorWilesPlaceFinset.1 hv)).1, (d.monotone_bQ_and_lt_rank v (d.mem_taylorWilesPlaceFinset.1 hv)).2,
    fun j => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaceFinset h h' e⟩
instance grLocal : IsLocalRing (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.gRloc c.l c.E d.q d.N c.res.fd).1
lemma groupRing_CL : IsCompleteNoetherianLocal₇ (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  obtain ⟨i, h, -⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h
lemma gr_max (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ↔ ‖(PolarisedDeformation.aug c.E d.q d.N x : Ql c.l)‖ < 1 := by
  obtain ⟨i, -, h⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h x
def τA (k : c.κ) (g : c.Γ) : Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.τ k g).map d.alg
lemma repOn_tauA (k : c.κ) : RepOn c.U (d.τA k) := repOn_map (c.𝒜 k).rep d.alg
def twA (k : c.κ) : c.Γ → Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := GroupRingTwist.twG c.D d.TaylorWilesPlaceFinset d.bQ d.χA (d.τA k)
theorem exists_basis_taylorWilesLevel_forms_baseChange (k : c.κ) : ∃ (D : ℕ) (b : Fin D → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N),
    ∀ (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) =
        d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) := by
  have hrep := GroupRingTwist.repOn_twistedRep c.D (d.q2_adm (RingHom.id _)) (d.repOn_tauA k)
  have hsm : Small (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) c.Δ (c.D.lev d.TaylorWilesPlaceFinset d.bQ) :=
    IntegralTwistedLevel.small_sub d.alg inf_le_left (IntegralTwistedLevel.lev_fin c.D (d.admissible_taylorWilesPlaceFinset_one (Ql c.l))) (c.𝒜 k).small
  obtain ⟨D, b, h⟩ := c.automorphicFormsBaseChange c.Γ _ c.ι c.Δ _ (d.twA k) hrep hsm
  refine ⟨D, b, fun A' _ φ => ⟨(h A' φ).1, ?_⟩⟩
  rw [(h A' φ).2, AutomorphicTaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  congr 1
  funext g
  rw [twA, GroupRingTwist.twistedRep_map]
  congr 1
def FormsRankAtTaylorWilesLevel (k : c.κ) : ℕ := Classical.choose (d.exists_basis_taylorWilesLevel_forms_baseChange k)
def bA (k : c.κ) : Fin (d.FormsRankAtTaylorWilesLevel k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N :=
  Classical.choose (Classical.choose_spec (d.exists_basis_taylorWilesLevel_forms_baseChange k))
lemma bA_linearIndependent_and_span_eq (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    LinearIndependent A' (fun i => pf φ (d.bA k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) =
        d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) :=
  Classical.choose_spec (Classical.choose_spec (d.exists_basis_taylorWilesLevel_forms_baseChange k)) A' φ
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Gd Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (Vop io mat)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma notMem_taylorWilesPlaceFinset_of_JT (j : d.JT) : j.1.1.1 ∉ d.TaylorWilesPlaceFinset := fun h => UnitaryFormTowers.not_apart_self _ (j.2 _ h)
lemma OpQ_mem_SQ (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A')
    (hχ : Adm c.F c.T d.TaylorWilesPlaceFinset d.bQ χ') (j : d.JT ⊕ Fin d.q) :
    ∀ f ∈ d.AutomorphicTaylorWilesLevelForms k A' ψ' χ', d.OpQ A' ψ' χ' j f ∈ d.AutomorphicTaylorWilesLevelForms k A' ψ' χ' := by
  have hinv : ∀ w, Gd c.F c.T w → ∀ g h, (fun g => (c.τ k g).map ψ') (g * c.D.i w h) =
      (fun g => (c.τ k g).map ψ') g := fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]
  have hrep : RepOn c.U fun g => (c.τ k g).map ψ' := repOn_map (c.𝒜 k).rep ψ'
  intro f hf
  rcases j with j | i
  · exact c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaceFinset d.bQ χ' j.1.1.1 (Kx _ c.a) 1 _ c.finIdx hrep hinv
      hχ j.1.2.1 (fun w' h _ => j.2 w' h) (fun h => absurd h (d.notMem_taylorWilesPlaceFinset_of_JT j)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => rfl) f hf
  · show d.Vop A' ψ' χ' i f ∈ _
    rw [Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hw : d.w i ∈ d.TaylorWilesPlaceFinset := d.mem_taylorWilesPlaceFinset.2 ⟨i, rfl⟩
    refine c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaceFinset d.bQ χ' (d.w i) (Par _ (d.bQ (d.w i)))
      (chB _ _ (χ' (d.w i))) _ c.finIdx hrep hinv hχ (d.taylorWiles_place_good i) (fun w' h e => d.apart_of_mem_taylorWilesPlaceFinset hw h (Ne.symm e))
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hw h) ?_ f hf
    exact ((c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) 1).2.2 A' c.a (χ' (d.w i)) (hχ.1 _ hw).2.2.2).2.2 _ _
lemma map_sphericalHeckeOperator_apply {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (w : Pl c.L) (f : c.Γ → c.ι → A) :
    pf φ (c.SphericalHeckeOperator A w f) = c.SphericalHeckeOperator A' w (pf φ f) := by
  have := changeCoeff_doubleCoset_hecke c.D c.ι A A' w _ 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) φ c.finIdx (.inl rfl) f
  simp only [Pi.one_apply, map_one] at this
  exact this
lemma OpQ_inl {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT) :
    d.OpQ A ψ χ (.inl j) = c.SphericalHeckeOperator A j.1.1.1 := rfl
lemma OpQ_inr {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i : Fin d.q) :
    d.OpQ A ψ χ (.inr i) = d.Vop A ψ χ i := rfl
lemma map_OpQ_apply {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A)
    (φ : A →+* A') (j : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.OpQ A ψ χ j f) = d.OpQ A' (φ.comp ψ) (fun v j y => φ (χ v j y)) j (pf φ f) := by
  rcases j with j | i
  · rw [OpQ_inl, OpQ_inl]
    exact map_sphericalHeckeOperator_apply φ _ f
  · rw [OpQ_inr, OpQ_inr]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [IntegralEigenvalues₂.mapCoeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IntegralEigenvalues₂.pf_smul, changeCoeff_doubleCoset_hecke c.D c.ι A A' _ _ _ _ φ c.finIdx (.inr ⟨_, rfl⟩) f]
    have : (fun h => φ (chB (d.w i) (d.bQ (d.w i)) (χ (d.w i)) h)) =
        chB (d.w i) (d.bQ (d.w i)) (fun j y => φ (χ (d.w i) j y)) := by
      funext h; simp [chB, map_prod]
    rw [this]
    rfl
lemma map_mem_SQ (k : c.κ) {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A)
    (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (φ : A →+* A') (f : c.Γ → c.ι → A) (hf : f ∈ d.AutomorphicTaylorWilesLevelForms k A ψ χ) :
    pf φ f ∈ d.AutomorphicTaylorWilesLevelForms k A' (φ.comp ψ) (fun v j y => φ (χ v j y)) := by
  have := forms_map₂ c.Δ _ _ φ f hf
  rw [AutomorphicTaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  convert this using 2
  funext g
  have := GroupRingTwist.twistedRep_map c.D φ d.TaylorWilesPlaceFinset d.bQ χ (fun g => (c.τ k g).map ψ) g
  rw [show (∏ w ∈ d.TaylorWilesPlaceFinset, chB w (d.bQ w) (χ w) (c.D.p w g⁻¹)) • (c.τ k g).map ψ =
    GroupRingTwist.twG c.D d.TaylorWilesPlaceFinset d.bQ χ (fun g => (c.τ k g).map ψ) g from rfl, this]
  congr 1
lemma comm_apart (A : Type) [CommRing A] {w w' : Pl c.L} (hw : Gd c.F c.T w) (hw' : Gd c.F c.T w')
    (ap : Apart c.F w w') (V : Subgroup (Gv w c.a)) (V' : Subgroup (Gv w' c.a)) (ψ : Gv w c.a → A)
    (ψ' : Gv w' c.a → A) (g : Gv w c.a) (g' : Gv w' c.a) (hV : V = Kx w c.a ∨ ∃ b, V = Par w b) :
    Commute (hkR (c.D.tr w A c.ι) V V ψ g) (hkR (c.D.tr w' A c.ι) V' V' ψ' g') :=
  LinearMap.ext fun f => (c.hkC c.a c.F c.L c.T c.Γ c.U c.D c.ι A A w w' V V' ψ ψ' g g' (RingHom.id A)
    c.finIdx hw hw' ap hV).1 f
lemma commute_sphericalHeckeOperator_Vop {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT)
    (i : Fin d.q) : Commute (c.SphericalHeckeOperator A j.1.1.1) (d.Vop A ψ χ i) := by
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  exact comm_apart A j.1.2.1 (d.taylorWiles_place_good i) (j.2 _ (d.mem_taylorWilesPlaceFinset.2 ⟨i, rfl⟩)) _ _ _ _ _ _ (.inl rfl)
lemma commute_Vop_Vop {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i i' : Fin d.q) :
    Commute (d.Vop A ψ χ i) (d.Vop A ψ χ i') := by
  by_cases e : i = i'
  · subst e; exact Commute.refl _
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  refine Commute.sum_left _ _ _ fun m' _ => Commute.smul_left ?_ _
  exact comm_apart A (d.taylorWiles_place_good i) (d.taylorWiles_place_good i') (d.w_apart i i' (Ne.symm e)) _ _ _ _ _ _ (.inr ⟨_, rfl⟩)
lemma TT_comm (k : c.κ) (j j' : d.JT) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (hf : f ∈ d.AutomorphicTaylorWilesLevelForms k _ d.alg d.χA) :
    c.SphericalHeckeOperator _ j.1.1.1 (c.SphericalHeckeOperator _ j'.1.1.1 f) = c.SphericalHeckeOperator _ j'.1.1.1 (c.SphericalHeckeOperator _ j.1.1.1 f) := by
  funext x i
  rw [← sub_eq_zero]
  refine gr_sep c.E d.q d.N _ fun ψ => ?_
  let ψ' : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l := ψ.toRingHom
  have e0 : ψ'.comp d.alg = io c.E := by
    ext o; exact ψ.commutes o
  have hS : pf ψ' f ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceFinset d.bQ (fun v j y => ψ' (d.χA v j y)) := by
    have := d.map_mem_SQ k d.alg d.χA ψ' f hf
    rw [e0] at this
    exact this
  have hp := (c.𝒜 k).span d.TaylorWilesPlaceFinset d.bQ _ (d.q2_adm ψ') hS
  have h1 : ∀ j : d.JT, ∀ x : (c.𝒜 k).X, ∃ s : Ql c.l, ∀ f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑))
      d.TaylorWilesPlaceFinset d.bQ (fun v j y => ψ' (d.χA v j y)), c.SphericalHeckeOperator (Ql c.l) j.1.1.1 f = s • f := fun j x =>
    ⟨_, fun f hf => CongruenceIsotypicEigenvalues.eig c.D (c.𝒜 k) (d.q2_adm ψ') x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 hf⟩
  have key := comm_of_pieces _ (c.SphericalHeckeOperator (Ql c.l) j.1.1.1) (c.SphericalHeckeOperator (Ql c.l) j'.1.1.1) (h1 j) (h1 j') _ hp
  have e1 := congr_fun (congr_fun (((map_sphericalHeckeOperator_apply ψ' _ _).trans (congr_arg _ (map_sphericalHeckeOperator_apply ψ' _ f))).trans key) x) i
  have e2 := congr_fun (congr_fun ((map_sphericalHeckeOperator_apply ψ' j'.1.1.1 (c.SphericalHeckeOperator _ j.1.1.1 f)).trans
    (congr_arg _ (map_sphericalHeckeOperator_apply ψ' j.1.1.1 f))) x) i
  show ψ' _ = 0
  rw [map_sub, sub_eq_zero]
  exact e1.trans e2.symm
def TaylorWilesOperatorsBaseChange (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A') :=
  d.OpQ A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
def AutomorphicBaseChangedLevelForms (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : Submodule A' (c.Γ → c.ι → A') :=
  d.AutomorphicTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
lemma taylorWilesOperatorsBaseChange_id : d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) = d.OpQ _ d.alg d.χA := by
  simp only [TaylorWilesOperatorsBaseChange, RingHom.id_comp, RingHom.id_apply]
lemma Sq_id (k : c.κ) : d.AutomorphicBaseChangedLevelForms k _ (RingHom.id _) = d.AutomorphicTaylorWilesLevelForms k _ d.alg d.χA := by
  simp only [AutomorphicBaseChangedLevelForms, RingHom.id_comp, RingHom.id_apply]
lemma taylorWilesOperatorsBaseChange_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (hf : f ∈ d.AutomorphicBaseChangedLevelForms k _ (RingHom.id _)) :
    d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j' f) = d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j' (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j f) := by
  rw [d.Sq_id] at hf
  rw [d.taylorWilesOperatorsBaseChange_id]
  rcases j with j | i <;> rcases j' with j' | i'
  · exact d.TT_comm k j j' f hf
  · exact LinearMap.congr_fun (d.commute_sphericalHeckeOperator_Vop d.alg d.χA j i').eq f
  · exact (LinearMap.congr_fun (d.commute_sphericalHeckeOperator_Vop d.alg d.χA j' i).eq f).symm
  · exact LinearMap.congr_fun (d.commute_Vop_Vop d.alg d.χA i i').eq f
theorem loc_ex (k : c.κ) : ∃ (e : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin (d.FormsRankAtTaylorWilesLevel k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (m : ℕ)
    (C : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin m) (Fin (d.FormsRankAtTaylorWilesLevel k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.TaylorWilesOperatorsBaseChange A' φ) (fun j => φ (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) :=
  loc_free' d.groupRing_CL c.locBC (d.bA k) (d.AutomorphicBaseChangedLevelForms k) (d.bA_linearIndependent_and_span_eq k) d.TaylorWilesOperatorsBaseChange
    (fun A' _ φ j f hf => d.OpQ_mem_SQ k A' _ _ (d.q2_adm φ) j f hf)
    (fun A' _ φ j f => d.map_OpQ_apply _ _ φ j f) (fun j j' f hf => d.taylorWilesOperatorsBaseChange_comm k j j' f hf) _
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
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces AlgebraicForms₃)
noncomputable section
section
variable {l : ℕ} [Fact l.Prime]
end
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma norm_eigenvalue_sub_lt_one_of_JT (k : c.κ) (x : (c.𝒜 k).X) (hx : ∀ j : d.JT, ‖c.μ0 k x j.1 - (c.a0 j.1 : Ql c.l)‖ < 1) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 :=
  c.close_of_cg k x (c.cg_of_close _ ((c.𝒜 k).cont x) d.TaylorWilesPlaceFinset fun w P φ hw hP hap hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (hx ⟨⟨(w, P, φ), hw, hP, hφ⟩, hap⟩)) j
theorem exists_matrix_localisation_eq_range (k : c.κ) : ∃ e ∈ Algebra.adjoin (OE c.E) (Set.range fun j : d.JT => c.T0 k j.1), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)) :=
  c.locBC (OE c.E) (c.D0 k) d.JT (fun j => c.T0 k j.1) (fun j => c.a0 j.1) (completeLocal_integers c.E c.res.fd)
    (fun i j => c.T0_comm k i.1 j.1)
theorem localizedHecke_mat (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => Matrix.toLin' ((c.T0 k j.1).map φ)) (fun j => φ (c.a0 j.1)) ⊤ =
      LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)) := by
  obtain ⟨e, he, hee, hL⟩ := d.exists_matrix_localisation_eq_range k
  have pJ := pieces_range c.E c.res.fd (fun j : d.JT => c.T0 k j.1) (fun j => c.a0 j.1) e he hee hL (c.ConstituentCoordinateSubspace k)
    (fun x j => c.μ0 k x j.1) (fun x z hz j => c.hecke_mulVec_eq_smul_of_mem_constituentCoordinateSubspace k x z hz j.1) (c.s0 k) (c.s0_spec k)
  have p0 := c.pieces0 k
  have a1 : c.e0 k * e = e := fix_of_range c.E e (c.e0 k) (c.ConstituentCoordinateSubspace k) _ pJ.2 fun x hx z hz =>
    p0.1 x (d.norm_eigenvalue_sub_lt_one_of_JT k x (Finset.mem_filter.1 hx).2.2) z hz
  have a2 : e * c.e0 k = c.e0 k := fix_of_range c.E (c.e0 k) e (c.ConstituentCoordinateSubspace k) _ p0.2 fun x hx z hz =>
    pJ.1 x (fun j => (Finset.mem_filter.1 hx).2.2 j.1) z hz
  rw [hL A' φ h1 h2, range_eq_of a1 a2 φ, range_idempotent_map_eq_range_factor (c.latticeRetraction_mul_latticeSection_eq_one k) (c.latticeSection_mul_latticeRetraction_eq_idempotent k)]
theorem localized_forms_away (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j : d.JT => c.SphericalHeckeOperator A' j.1.1.1) (fun j => φ (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) =
      ↑(Submodule.map (cb fun i => pf φ (c.b0 k i)) (LinearMap.range (Matrix.toLin' ((c.C0' k).map φ)))) := by
  have hb := (c.b0_spec k A' φ).1
  have hsp := (c.b0_spec k A' φ).2
  have hO : ∀ (j : d.JT) i, c.SphericalHeckeOperator A' j.1.1.1 (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := fun j i => c.sphericalHeckeOperator_basis_mem_span k A' φ j.1.2.1 i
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
    have := (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.SphericalHeckeOperator A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).1
      (by rw [hsp]; exact hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← SetLike.mem_coe, ← hL] at hx
    rw [← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal A') _ hb (fun j : d.JT => c.SphericalHeckeOperator A' j.1.1.1) (fun j => φ (c.a0 j.1)) hO x).2 ?_
    simpa only [c.T0_map] using hx
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃ Pl cap)
noncomputable section
section
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]
end
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
def AutomorphicParahoricTraceOperator (A' : Type) [CommRing A'] (i : Fin d.q) : Module.End A' (c.Γ → c.ι → A') :=
  hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
lemma map_HT_apply {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (i : Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.AutomorphicParahoricTraceOperator A i f) = d.AutomorphicParahoricTraceOperator A' i (pf φ f) := by
  haveI : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a (fun _ => 0) _ 1).1
  exact mapCoeff_heckeOperator_two_levels c.D _ _ _ _ φ f
lemma map_list_prod_HT_apply {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (s : List (Fin d.q)) (f : c.Γ → c.ι → A) :
    pf φ ((s.map (d.AutomorphicParahoricTraceOperator A)).prod f) = (s.map (d.AutomorphicParahoricTraceOperator A')).prod (pf φ f) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [d.map_HT_apply, ih]
lemma TrQ_eq_list_prod (A' : Type) [CommRing A'] : d.TrQ A' = ((List.finRange d.q).map (d.AutomorphicParahoricTraceOperator A')).prod := rfl
lemma map_TrQ_apply {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (f : c.Γ → c.ι → A) :
    pf φ (d.TrQ A f) = d.TrQ A' (pf φ f) := by
  rw [TrQ_eq_list_prod, TrQ_eq_list_prod, d.map_list_prod_HT_apply]
lemma Tw_HT (A : Type) [CommRing A] (j : d.JT) (i : Fin d.q) : Commute (c.SphericalHeckeOperator A j.1.1.1) (d.AutomorphicParahoricTraceOperator A i) := by
  have ap := j.2 _ (d.mem_taylorWilesPlaceFinset.2 ⟨i, rfl⟩)
  refine (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => ?_).symm
  exact (doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun y => tr_comm c.D A c.ι j.1.2.1 (d.taylorWiles_place_good i) ap y x).symm
lemma commute_sphericalHeckeOperator_TrQ (A : Type) [CommRing A] (j : d.JT) : Commute (c.SphericalHeckeOperator A j.1.1.1) (d.TrQ A) := by
  rw [TrQ_eq_list_prod]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact d.Tw_HT A j i
lemma list_lev (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (s : List (Fin d.q)) (hs : s.Nodup)
    (P : Finset (Pl c.L)) (hP : P ⊆ d.TaylorWilesPlaceFinset) (hd : ∀ i ∈ s, d.w i ∉ P) (f : c.Γ → c.ι → A)
    (hf : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) (P ∪ (s.map d.w).toFinset) d.bQ 1) :
    (s.map (d.AutomorphicParahoricTraceOperator A)).prod f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ψ) P d.bQ 1 := by
  induction s generalizing P f with
  | nil => simpa using hf
  | cons i s ih =>
    have hi : d.w i ∉ P := hd i (by simp)
    have hmem : d.w i ∈ d.TaylorWilesPlaceFinset := d.mem_taylorWilesPlaceFinset.2 ⟨i, rfl⟩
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
          rw [(c.𝒜 k).rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _)) (fun g h => by simp only [(c.𝒜 k).inv _ (d.taylorWiles_place_good i) g h])
      (fun w' h => d.good_of_mem_taylorWilesPlaceFinset (hP h)) hi (d.taylorWiles_place_good i) (fun w' h => d.apart_of_mem_taylorWilesPlaceFinset hmem (hP h) fun e => hi (e ▸ h))
      (d.bQ (d.w i)) (f := (s.map (d.AutomorphicParahoricTraceOperator A)).prod f) (by simpa using h2)
    exact h3
lemma TrQ_mem_baseLevel_forms (k : c.κ) {A : Type} [CommRing A] (ψ : OE c.E →+* A) (f : c.Γ → c.ι → A) (hf : f ∈ d.AutomorphicTaylorWilesLevelForms k A ψ 1) :
    d.TrQ A f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map ψ := by
  have e : (List.map d.w (List.finRange d.q)).toFinset = d.TaylorWilesPlaceFinset := by
    ext v; simp [TaylorWilesPlaceFinset]
  have := d.list_lev k ψ (List.finRange d.q) (List.nodup_finRange _) ∅ (by simp) (by simp) f (by
    rw [Finset.empty_union, e]; exact hf)
  rw [S_empty] at this
  exact this
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃ Fv Pl)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
abbrev groupRingAugmentationHom : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* OE c.E := (PolarisedDeformation.aug c.E d.q d.N).toRingHom
lemma groupRingAugmentationHom_comp_alg : d.groupRingAugmentationHom.comp d.alg = RingHom.id _ := by
  ext o; exact congr_arg _ (aug_alg c.E d.q d.N o)
lemma groupRingReduction_comp_alg₂ : d.groupRingReduction₂.comp d.alg = rs c.E := by
  rw [groupRingReduction₂, RingHom.comp_assoc]
  exact congr_arg _ d.groupRingAugmentationHom_comp_alg
lemma aug_χ (v : Pl c.L) (j : Fin c.a) (y : Fv v) : d.groupRingAugmentationHom (d.χA v j y) = 1 := by
  simp only [χA]
  split_ifs <;> simp [PolarisedDeformation.aug]
lemma groupRingAugmentationHom_character_eq_one : (fun v j y => d.groupRingAugmentationHom (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → OE c.E) := by
  funext v j y; exact d.aug_χ v j y
lemma groupRingReduction_character_eq_one₃ : (fun v j y => d.groupRingReduction₂ (d.χA v j y)) = (1 : ∀ w : Pl c.L, Fin c.a → Fv w → kl c.l) := by
  funext v j y
  show rs c.E (d.groupRingAugmentationHom (d.χA v j y)) = 1
  rw [d.aug_χ, map_one]
lemma taylorWilesOperatorsBaseChange_augmentation : d.TaylorWilesOperatorsBaseChange _ d.groupRingAugmentationHom = d.OpQ _ (RingHom.id _) 1 := by rw [TaylorWilesOperatorsBaseChange, d.groupRingAugmentationHom_comp_alg, d.groupRingAugmentationHom_character_eq_one]
lemma Sq_aug (k : c.κ) : d.AutomorphicBaseChangedLevelForms k _ d.groupRingAugmentationHom = d.AutomorphicTaylorWilesLevelForms k _ (RingHom.id _) 1 := by rw [AutomorphicBaseChangedLevelForms, d.groupRingAugmentationHom_comp_alg, d.groupRingAugmentationHom_character_eq_one]
lemma taylorWilesOperatorsBaseChange_reduction : d.TaylorWilesOperatorsBaseChange _ d.groupRingReduction₂ = d.OpQ _ (rs c.E) 1 := by rw [TaylorWilesOperatorsBaseChange, d.groupRingReduction_comp_alg₂, d.groupRingReduction_character_eq_one₃]
lemma Sq_red (k : c.κ) : d.AutomorphicBaseChangedLevelForms k _ d.groupRingReduction₂ = d.AutomorphicTaylorWilesLevelForms k _ (rs c.E) 1 := by rw [AutomorphicBaseChangedLevelForms, d.groupRingReduction_comp_alg₂, d.groupRingReduction_character_eq_one₃]
lemma aug_local : IsLocalHom d.groupRingAugmentationHom := ⟨fun x hx => by
  by_contra hu
  have h1 := (d.gr_max x).1 ((mem_maximalIdeal _).2 hu)
  exact (unit_iff.1 hx) h1⟩
lemma red_local : IsLocalHom d.groupRingReduction₂ := by
  have := isLocalHom_residueMap₂ c.E
  have := d.aug_local
  exact RingHom.isLocalHom_comp _ _
lemma TrQ_mem_localisation (k : c.κ) (f : c.Γ → c.ι → OE c.E)
    (hf : f ∈ Loc (maximalIdeal (OE c.E)) (d.TaylorWilesOperatorsBaseChange _ d.groupRingAugmentationHom) (fun j => d.groupRingAugmentationHom (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k _ d.groupRingAugmentationHom)) :
    d.TrQ _ f ∈ Loc (maximalIdeal (OE c.E)) (fun j : d.JT => c.SphericalHeckeOperator (OE c.E) j.1.1.1)
      (fun j => (RingHom.id _) (c.a0 j.1)) (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (RingHom.id _)) := by
  obtain ⟨hS, hN⟩ := hf
  rw [d.Sq_aug] at hS hN
  have hmem := d.TrQ_mem_baseLevel_forms k _ f hS
  refine ⟨hmem, fun j N => ?_⟩
  obtain ⟨n, hn⟩ := hN (.inl j) N
  refine ⟨n, ?_⟩
  have e1 : d.groupRingAugmentationHom (d.alg (d.aQ (.inl j))) = c.a0 j.1 := congr_fun (congr_arg DFunLike.coe d.groupRingAugmentationHom_comp_alg) _
  beta_reduce at hn ⊢
  rw [e1, d.taylorWilesOperatorsBaseChange_augmentation, OpQ_inl] at hn
  have cm : Commute ((c.SphericalHeckeOperator (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) (d.TrQ (OE c.E)) :=
    Commute.pow_left ((d.commute_sphericalHeckeOperator_TrQ _ j).sub_left ((Commute.one_left _).smul_left _)) n
  have e2 : ((c.SphericalHeckeOperator (OE c.E) j.1.1.1 - (RingHom.id _) (c.a0 j.1) • 1) ^ n) (d.TrQ _ f) =
      d.TrQ _ (((c.SphericalHeckeOperator (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) := LinearMap.congr_fun cm.eq f
  rw [e2]
  have h3 : d.TrQ _ (((c.SphericalHeckeOperator (OE c.E) j.1.1.1 - c.a0 j.1 • 1) ^ n) f) ∈
      Submodule.map (d.TrQ (OE c.E)) (maximalIdeal (OE c.E) ^ N • d.AutomorphicTaylorWilesLevelForms k _ (RingHom.id _) 1) :=
    Submodule.mem_map_of_mem hn
  rw [Submodule.map_smul''] at h3
  refine Submodule.smul_mono le_rfl ?_ h3
  rintro _ ⟨g, hg, rfl⟩
  exact d.TrQ_mem_baseLevel_forms k _ g hg
lemma mem_LQk_iff_mem_localisation (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.LQk k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (d.TaylorWilesOperatorsBaseChange _ d.groupRingReduction₂) (fun j => d.groupRingReduction₂ (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k _ d.groupRingReduction₂) := by
  rw [loc_field, d.Sq_red, d.taylorWilesOperatorsBaseChange_reduction]
  have e : ∀ j, d.groupRingReduction₂ (d.alg (d.aQ j)) = rs c.E (d.aQ j) := fun j =>
    congr_fun (congr_arg DFunLike.coe d.groupRingReduction_comp_alg₂) _
  simp only [LQk, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, e]
lemma mem_L0k_iff_mem_localisation (k : c.κ) (f : c.Γ → c.ι → kl c.l) : f ∈ d.L0k k ↔
    f ∈ Loc (maximalIdeal (kl c.l)) (fun j : d.JT => c.SphericalHeckeOperator (kl c.l) j.1.1.1) (fun j => rs c.E (c.a0 j.1))
      (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (rs c.E)) := by
  rw [loc_field]
  simp only [L0k, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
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
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat residueMap_eq_zero_iff₅)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
theorem G_ex (k : c.κ) {m : ℕ} (C : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hL : Loc (maximalIdeal (OE c.E)) (d.TaylorWilesOperatorsBaseChange _ d.groupRingAugmentationHom) (fun j => d.groupRingAugmentationHom (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k _ d.groupRingAugmentationHom) =
      ↑(Submodule.map (cb fun i => pf d.groupRingAugmentationHom (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map d.groupRingAugmentationHom))))) :
    ∃ G : Matrix (Fin c.dd) (Fin m) (OE c.E), ∀ y : Fin m → OE c.E,
      d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C.map d.groupRingAugmentationHom *ᵥ y)) = cb (c.b0 k) (c.C0' k *ᵥ (G *ᵥ y)) := by
  have hJ := d.localized_forms_away k (OE c.E) (RingHom.id _) (completeLocal_integers c.E c.res.fd) inferInstance
  have h1 : ∀ i : Fin m, ∃ g : Fin c.dd → OE c.E,
      d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C.map d.groupRingAugmentationHom *ᵥ Pi.single i 1)) = cb (c.b0 k) (c.C0' k *ᵥ g) := by
    intro i
    have hm : cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C.map d.groupRingAugmentationHom *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal (OE c.E)) (d.TaylorWilesOperatorsBaseChange _ d.groupRingAugmentationHom) (fun j => d.groupRingAugmentationHom (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k _ d.groupRingAugmentationHom) := by
      rw [hL]
      exact ⟨_, ⟨Pi.single i 1, rfl⟩, rfl⟩
    have h2 := d.TrQ_mem_localisation k _ hm
    rw [hJ] at h2
    obtain ⟨_, ⟨g, rfl⟩, h3⟩ := h2
    refine ⟨g, h3.symm.trans ?_⟩
    rw [Matrix.toLin'_apply]
    rfl
  choose g hg using h1
  refine ⟨Matrix.of fun r i => g i r, fun y => ?_⟩
  let f1 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingAugmentationHom)
  let f2 : (Fin m → OE c.E) →ₗ[OE c.E] (c.Γ → c.ι → OE c.E) :=
    cb (c.b0 k) ∘ₗ Matrix.toLin' (c.C0' k) ∘ₗ Matrix.toLin' (Matrix.of fun r i => g i r)
  have : f1 = f2 := lin_eq_single f1 f2 fun i => by
    simp only [f1, f2, LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [hg i]
    congr 2
    ext r
    simp [Matrix.mulVec_single_one]
  simpa [f1, f2] using LinearMap.congr_fun this y
theorem lat_ex (hT : TraceMapBijective c d) (k : c.κ) : ∃ (e : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin (d.FormsRankAtTaylorWilesLevel k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin c.dd) (Fin (d.FormsRankAtTaylorWilesLevel k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    (∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.TaylorWilesOperatorsBaseChange A' φ) (fun j => φ (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (e.map φ))))) ∧
    ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C.map d.groupRingAugmentationHom *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v) := by
  obtain ⟨e, m, C, R, he, h1, h2, hL⟩ := d.loc_ex k
  have hLO := hL (OE c.E) d.groupRingAugmentationHom (completeLocal_integers c.E c.res.fd) d.aug_local
  obtain ⟨G, hG⟩ := d.G_ex k C hLO
  have hLk := hL (kl c.l) d.groupRingReduction₂ (cl_field _) d.red_local
  have hJk := d.localized_forms_away k (kl c.l) (rs c.E) (cl_field _) (isLocalHom_residueMap₂ c.E)
  have H2 : ∀ y : Fin m → kl c.l, d.TrQ _ (cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) (C.map d.groupRingReduction₂ *ᵥ y)) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ (G.map (rs c.E) *ᵥ y)) := by
    let f1 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingReduction₂)
    let f2 : (Fin m → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
      cb (fun i => pf (rs c.E) (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0' k).map (rs c.E)) ∘ₗ Matrix.toLin' (G.map (rs c.E))
    have : f1 = f2 := lin_eq_single f1 f2 fun i => by
      have e0 := congr_arg (pf (rs c.E)) (hG (Pi.single i 1))
      rw [d.map_TrQ_apply, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
      have e1 : (fun r => rs c.E ((G *ᵥ Pi.single i 1) r)) = G.map (rs c.E) *ᵥ Pi.single i 1 := by
        rw [← single_map (rs c.E) i]
        exact funext (RingHom.map_mulVec _ _ _)
      rw [e1] at e0
      exact e0
    intro y
    simpa [f1, f2] using LinearMap.congr_fun this y
  have hb := (d.bA_linearIndependent_and_span_eq k (kl c.l) d.groupRingReduction₂).1
  have hb0 := (c.b0_spec k (kl c.l) (rs c.E)).1
  have hX : ∀ y y', cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) (C.map d.groupRingReduction₂ *ᵥ y) =
      cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) (C.map d.groupRingReduction₂ *ᵥ y') → y = y' := fun y y' h =>
    inj_C h1 d.groupRingReduction₂ (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb h)
  have hY : ∀ z z', cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) =
      cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z') → z = z' := fun z z' h =>
    inj_C (c.latticeRetraction_mul_latticeSection_eq_one k) (rs c.E) (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hb0 h)
  have memQ : ∀ y, cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) (C.map d.groupRingReduction₂ *ᵥ y) ∈ d.LQk k := fun y => by
    rw [d.mem_LQk_iff_mem_localisation, hLk]
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  have formQ : ∀ f ∈ d.LQk k, ∃ y, cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) (C.map d.groupRingReduction₂ *ᵥ y) = f := fun f hf => by
    rw [d.mem_LQk_iff_mem_localisation, hLk] at hf
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := hf
    exact ⟨y, h⟩
  have mem0 : ∀ z, cb (fun i => pf (rs c.E) (c.b0 k i)) ((c.C0' k).map (rs c.E) *ᵥ z) ∈ d.L0k k := fun z => by
    rw [d.mem_L0k_iff_mem_localisation, hJk]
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
  · have eZ : (G⁻¹.map d.alg).map d.groupRingAugmentationHom = G⁻¹ := by
      exact Matrix.ext fun i j => congr_fun (congr_arg DFunLike.coe d.groupRingAugmentationHom_comp_alg) (G⁻¹ i j)
    rw [Matrix.map_mul, eZ, ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_mulVec _ G, hGZ, Matrix.one_mulVec]
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mem_lev residueMap_eq_zero_iff₅)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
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
  have hN := d.groupRing_CL.1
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
def rB : d.BB →+* kl c.l := Ideal.Quotient.lift d.lam d.groupRingReduction₂ fun a ha => by
  have h := (d.gr_max a).1 (d.lam_le ha)
  exact (residueMap_eq_zero_iff₅ c.E _).2 h
lemma Sq_B (k k' : c.κ) : d.AutomorphicBaseChangedLevelForms k d.BB d.pB = d.AutomorphicBaseChangedLevelForms k' d.BB d.pB := by
  rw [AutomorphicBaseChangedLevelForms, AutomorphicBaseChangedLevelForms, AutomorphicTaylorWilesLevelForms, AutomorphicTaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist, GroupRingTwist.levelForms_eq_algebraicForms_twist]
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
end AutomorphicTaylorWilesLevelData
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
lemma cb_reduction_mulVec_eq_cb_gamma (k : c.κ) (z : Fin c.dd → kl c.l) :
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
  rw [← c.cb_reduction_mulVec_eq_cb_gamma k, ← c.cb_reduction_mulVec_eq_cb_gamma k] at h
  exact inj_C (c.latticeRetraction_mul_latticeSection_eq_one k) (rs c.E) (by
    simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ (c.b0_spec k (kl c.l) (rs c.E)).1 h)
end Ctx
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
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (residueMap_eq_zero_iff₅)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma red_γ (k : c.κ) (C : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C.map d.groupRingAugmentationHom *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (z : Fin c.dd → kl c.l) :
    d.TrQ _ (cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) (C.map d.groupRingReduction₂ *ᵥ z)) = cb (A := kl c.l) c.γl z := by
  let f1 : (Fin c.dd → kl c.l) →ₗ[kl c.l] (c.Γ → c.ι → kl c.l) :=
    d.TrQ _ ∘ₗ cb (fun i => pf d.groupRingReduction₂ (d.bA k i)) ∘ₗ Matrix.toLin' (C.map d.groupRingReduction₂)
  have : f1 = cb (A := kl c.l) c.γl := lin_eq_single _ _ fun i => by
    have e0 := congr_arg (pf (rs c.E)) (hN (Pi.single i 1))
    rw [d.map_TrQ_apply, pushforward_cb_mul, pushforward_cb_mul, single_map] at e0
    exact e0.trans (c.cb_reduction_mulVec_eq_cb_gamma k _)
  simpa [f1] using LinearMap.congr_fun this z
theorem Y_ex (e : ∀ k, Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin (d.FormsRankAtTaylorWilesLevel k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (C : ∀ k, Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (R : ∀ k, Matrix (Fin c.dd) (Fin (d.FormsRankAtTaylorWilesLevel k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (h1 : ∀ k, R k * C k = 1) (h2 : ∀ k, C k * R k = e k)
    (hL : ∀ k, Loc (maximalIdeal d.BB) (d.TaylorWilesOperatorsBaseChange _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((e k).map d.pB)))))
    (hN : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) ((C k).map d.groupRingAugmentationHom *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) (k₁ k : c.κ) :
    ∃ Y : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N), Y.map d.groupRingAugmentationHom = 1 ∧ ∀ v : Fin c.dd → d.BB,
      cb (fun i => pf d.pB (d.bA k i)) ((C k * Y).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ v) := by
  have hLB : ∀ k, Loc (maximalIdeal d.BB) (d.TaylorWilesOperatorsBaseChange _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k _ d.pB) =
      ↑(Submodule.map (cb fun i => pf d.pB (d.bA k i)) (LinearMap.range (Matrix.toLin' ((C k).map d.pB)))) :=
    fun k => by rw [hL k, range_idempotent_map_eq_range_factor (h1 k) (h2 k) d.pB]
  have step : ∀ i : Fin c.dd, ∃ y : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA k i)) ((C k).map d.pB *ᵥ y) =
      cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) := fun i => by
    have m1 : cb (fun i => pf d.pB (d.bA k₁ i)) ((C k₁).map d.pB *ᵥ Pi.single i 1) ∈
        Loc (maximalIdeal d.BB) (d.TaylorWilesOperatorsBaseChange _ d.pB) (fun j => d.pB (d.alg (d.aQ j))) (d.AutomorphicBaseChangedLevelForms k₁ _ d.pB) := by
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
  have hY1 : Y3.map d.groupRingReduction₂ = 1 := Matrix.ext fun r i => by
    have := congr_fun (hred i) r
    have e2 : d.rB (y i r) = d.groupRingReduction₂ (Y2 r i) := by rw [← hY2]; rfl
    rw [e2] at this
    simp only [Matrix.map_apply, Y3, Matrix.of_apply]
    rw [this, Matrix.one_apply, Pi.single_apply]
  let T : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := Y3.map d.groupRingAugmentationHom - 1
  have hT : ∀ r i, T r i ∈ maximalIdeal (OE c.E) := fun r i => by
    refine mem_lam.2 ((residueMap_eq_zero_iff₅ c.E _).1 ?_)
    have := congr_fun (congr_fun hY1 r) i
    simp only [T, Matrix.sub_apply, map_sub, Matrix.map_apply]
    have e3 : rs c.E (d.groupRingAugmentationHom (Y3 r i)) = d.groupRingReduction₂ (Y3 r i) := rfl
    rw [e3]
    simp only [Matrix.map_apply] at this
    rw [this, sub_eq_zero]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨Y3 - T.map d.alg, Matrix.ext fun r i => ?_, fun v => ?_⟩
  · simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    have : d.groupRingAugmentationHom (d.alg (T r i)) = T r i := congr_fun (congr_arg DFunLike.coe d.groupRingAugmentationHom_comp_alg) _
    rw [this]
    simp [T]
  · have e4 : (Y3 - T.map d.alg).map d.pB = Y3.map d.pB := Matrix.ext fun r i => by
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (d.alg_lam _ (hT r i)), sub_zero]
    rw [Matrix.map_mul, e4, ← Matrix.mulVec_mulVec]
    exact P v
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (mat mat_spec)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma taylorWilesOperatorsBaseChange_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT ⊕ Fin d.q)
    (i : Fin (d.FormsRankAtTaylorWilesLevel k)) : d.TaylorWilesOperatorsBaseChange A' φ j (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := by
  rw [(d.bA_linearIndependent_and_span_eq k A' φ).2]
  refine d.OpQ_mem_SQ k A' _ _ (d.q2_adm φ) j _ ?_
  rw [← (d.bA_linearIndependent_and_span_eq k A' φ).2]
  exact Submodule.subset_span ⟨i, rfl⟩
lemma Tw_span (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') (j : d.JT)
    (i : Fin (d.FormsRankAtTaylorWilesLevel k)) : c.SphericalHeckeOperator A' j.1.1.1 (pf φ (d.bA k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) := d.taylorWilesOperatorsBaseChange_basis_mem_span k A' φ (.inl j) i
lemma mat_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) :
    mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j) * mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j') =
      mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j') * mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j) := by
  have hb : LinearIndependent (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (d.bA k) := (d.bA_linearIndependent_and_span_eq k _ (RingHom.id _)).1
  have hsp : Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) = d.AutomorphicBaseChangedLevelForms k _ (RingHom.id _) :=
    (d.bA_linearIndependent_and_span_eq k _ (RingHom.id _)).2
  have m1 : ∀ j i, d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j (d.bA k i) ∈
      Submodule.span (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range (d.bA k)) := fun j i => d.taylorWilesOperatorsBaseChange_basis_mem_span k _ (RingHom.id _) j i
  rw [← mat_mul (d.bA k) hb _ _ (m1 j) (m1 j'), ← mat_mul (d.bA k) hb _ _ (m1 j') (m1 j)]
  refine mat_congr (d.bA k) hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [hsp]
    refine d.OpQ_mem_SQ k _ _ _ (d.q2_adm (RingHom.id _)) j' _ (d.OpQ_mem_SQ k _ _ _ (d.q2_adm (RingHom.id _)) j _ ?_)
    show _ ∈ d.AutomorphicBaseChangedLevelForms k _ (RingHom.id _)
    rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩
  · exact d.taylorWilesOperatorsBaseChange_comm k j j' _ (by rw [← hsp]; exact Submodule.subset_span ⟨i, rfl⟩)
lemma mat_Tw_map (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    (mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1)).map φ = mat (fun i => pf φ (d.bA k i)) (c.SphericalHeckeOperator A' j.1.1.1) :=
  (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (d.bA k)
    (d.bA_linearIndependent_and_span_eq k A' φ).1 (c.SphericalHeckeOperator _ j.1.1.1) (c.SphericalHeckeOperator A' j.1.1.1) (fun i => d.Tw_span k _ (RingHom.id _) j i)
    (fun i => (map_sphericalHeckeOperator_apply φ _ _).symm)).symm
lemma M_act (k : c.κ) (j : d.JT) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A')
    (C' : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) * C') (v : Fin c.dd → A') :
    cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ (M.map φ *ᵥ v)) =
      c.SphericalHeckeOperator A' j.1.1.1 (cb (fun i => pf φ (d.bA k i)) (C'.map φ *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCM, Matrix.map_mul, d.mat_Tw_map k j A' φ,
    ← Matrix.mulVec_mulVec, mat_spec _ _ (d.Tw_span k A' φ j)]
lemma aug_M (k : c.κ) (j : d.JT) (C' : Matrix (Fin (d.FormsRankAtTaylorWilesLevel k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (M : Matrix (Fin c.dd) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (hCM : C' * M = mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) * C')
    (hN : ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C'.map d.groupRingAugmentationHom *ᵥ v)) =
      cb (c.b0 k) (c.C0' k *ᵥ v)) : M.map d.groupRingAugmentationHom = c.LocalisedHeckeMatrix₃ k j.1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  have hb : LinearIndependent (OE c.E) (c.b0 k) := (c.b0_spec k _ (RingHom.id _)).1
  have hT : ∀ i, c.SphericalHeckeOperator (OE c.E) j.1.1.1 (c.b0 k i) ∈ Submodule.span (OE c.E) (Set.range (c.b0 k)) := fun i =>
    c.sphericalHeckeOperator_basis_mem_span k _ (RingHom.id _) j.1.2.1 i
  have e1 := hN (M.map d.groupRingAugmentationHom *ᵥ v)
  rw [d.M_act k j _ d.groupRingAugmentationHom C' M hCM v] at e1
  have e2 : d.TrQ _ (c.SphericalHeckeOperator (OE c.E) j.1.1.1 (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C'.map d.groupRingAugmentationHom *ᵥ v))) =
      c.SphericalHeckeOperator (OE c.E) j.1.1.1 (d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i)) (C'.map d.groupRingAugmentationHom *ᵥ v))) :=
    (LinearMap.congr_fun (d.commute_sphericalHeckeOperator_TrQ _ j).eq _).symm
  rw [e2, hN v, ← mat_spec (c.b0 k) _ hT] at e1
  have e3 : mat (c.b0 k) (c.SphericalHeckeOperator (OE c.E) j.1.1.1) *ᵥ (c.C0' k *ᵥ v) = c.C0' k *ᵥ (c.LocalisedHeckeMatrix₃ k j.1 *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact (c.incl_mul_heckeMatrix k j.1).symm
  rw [e3] at e1
  have e4 := cb_injective_of_linearIndependent _ hb e1
  exact (inj_C (c.latticeRetraction_mul_latticeSection_eq_one k) (RingHom.id _) (by simpa using e4)).symm
theorem qLoc (c : Ctx) (d : AutomorphicTaylorWilesLevelData c) (hT : TraceMapBijective c d) : TaylorWilesLocalisedLattice c d := by
  choose e C R he h1 h2 hL hN using d.lat_ex hT
  have hLB := fun k => hL k d.BB d.pB d.isCompleteNoetherianLocal_coeffRing inferInstance
  choose Y hY1 hY2 using d.Y_ex e C R h1 h2 hLB hN c.k₀
  have hdet : ∀ k, IsUnit (Y k).det := fun k => by
    have := d.aug_local
    refine isUnit_of_map_unit d.groupRingAugmentationHom _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hY1 k]; simp
  have YZ := fun k => Matrix.mul_nonsing_inv (Y k) (hdet k)
  have ZY := fun k => Matrix.nonsing_inv_mul (Y k) (hdet k)
  have h1' : ∀ k, ((Y k)⁻¹ * R k) * (C k * Y k) = 1 := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R k), h1, Matrix.one_mul, ZY]
  have h2' : ∀ k, (C k * Y k) * ((Y k)⁻¹ * R k) = e k := fun k => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y k), YZ, Matrix.one_mul, h2]
  have eC : ∀ k, e k * (C k * Y k) = C k * Y k := fun k => by
    rw [← h2' k, Matrix.mul_assoc, h1', Matrix.mul_one]
  have comm : ∀ k j, e k * mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j) = mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) j) * e k :=
    fun k j => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (he k)
      (by rintro _ ⟨j', rfl⟩; exact d.mat_comm k j j')).symm.eq
  have hCM : ∀ k (j : d.JT), (C k * Y k) * ((Y k)⁻¹ * R k * mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) * (C k * Y k)) =
      mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) * (C k * Y k) := fun k j => by
    have e1 : mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) = mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) (.inl j)) := by
      rw [d.taylorWilesOperatorsBaseChange_id]; rfl
    rw [e1]
    calc _ = ((C k * Y k) * ((Y k)⁻¹ * R k)) * mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) (.inl j)) * (C k * Y k) := by
          simp only [Matrix.mul_assoc]
      _ = mat (d.bA k) (d.TaylorWilesOperatorsBaseChange _ (RingHom.id _) (.inl j)) * (e k * (C k * Y k)) := by
          rw [h2', comm, Matrix.mul_assoc]
      _ = _ := by rw [eC]
  have hN' : ∀ k, ∀ v : Fin c.dd → OE c.E, d.TrQ _ (cb (fun i => pf d.groupRingAugmentationHom (d.bA k i))
      ((C k * Y k).map d.groupRingAugmentationHom *ᵥ v)) = cb (c.b0 k) (c.C0' k *ᵥ v) := fun k v => by
    rw [Matrix.map_mul, hY1 k, Matrix.mul_one]; exact hN k v
  refine ⟨d.FormsRankAtTaylorWilesLevel, d.bA, e, fun k => C k * Y k, fun k => (Y k)⁻¹ * R k, fun k A' _ φ => d.bA_linearIndependent_and_span_eq k A' φ,
    fun k => ⟨h1' k, h2' k, ?_, ?_⟩, fun k A' _ _ φ a b => ?_, fun k j => ?_, fun k k' j r s => ?_⟩
  · rw [← h2' k, Matrix.mul_assoc, ← Matrix.mul_assoc _ (C k * Y k), h1', Matrix.one_mul]
  · have := he k
    rwa [d.taylorWilesOperatorsBaseChange_id] at this
  · rw [← range_idempotent_map_eq_range_factor (h1' k) (h2' k) φ]
    exact hL k A' φ a b
  · exact d.aug_M k j _ _ (hCM k j) (hN' k)
  · have hbB := (d.bA_linearIndependent_and_span_eq c.k₀ d.BB d.pB).1
    have inj : ∀ v v' : Fin c.dd → d.BB, cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v) =
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v') → v = v' := fun v v' h =>
      inj_C (h1 c.k₀) d.pB (by simpa only [Matrix.toLin'_apply] using cb_injective_of_linearIndependent _ hbB h)
    have act : ∀ k (v : Fin c.dd → d.BB),
        cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ
          (((Y k)⁻¹ * R k * mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) * (C k * Y k)).map d.pB *ᵥ v)) =
        c.SphericalHeckeOperator d.BB j.1.1.1 (cb (fun i => pf d.pB (d.bA c.k₀ i)) ((C c.k₀).map d.pB *ᵥ v)) := fun k v => by
      rw [← hY2 k, ← hY2 k v]
      exact d.M_act k j _ d.pB _ _ (hCM k j) v
    have eq : ((Y k)⁻¹ * R k * mat (d.bA k) (c.SphericalHeckeOperator _ j.1.1.1) * (C k * Y k)).map d.pB =
        ((Y k')⁻¹ * R k' * mat (d.bA k') (c.SphericalHeckeOperator _ j.1.1.1) * (C k' * Y k')).map d.pB := by
      refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [Matrix.toLin'_apply]
      exact inj _ _ ((act k v).trans (act k' v).symm)
    exact Ideal.Quotient.eq.1 (congr_fun (congr_fun eq r) s)
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
