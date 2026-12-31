import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.InvariantDetection.AdjointInvariants
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingOverField.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrossModuleInvariants
open ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient Matrix

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

theorem exists_add (S : D.K.Lev) (X : Finset D.K.Prime) :
    ∃ T : D.K.Lev, ∀ w, w ∈ T ↔ w ∈ S ∨ D.K.prime w ∈ X := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨S, fun w => by simp⟩
  | insert v X hv ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T.add v.place, fun w => ?_⟩
    have e : w ∈ v.place.prime D.K.G ↔ D.K.prime w = v := by
      constructor
      · rintro ⟨g, hg, e⟩
        exact (D.K.prime_eq_iff.2 ⟨g, hg, e⟩).trans (D.K.prime_place v)
      · intro e
        exact D.K.prime_eq_iff.1 (e.trans (D.K.prime_place v).symm)
    show w ∈ T ∨ w ∈ v.place.prime D.K.G ↔ _
    rw [hT, e, Finset.mem_insert]
    tauto

variable [𝔶.IsPrime] {C : Cut n}

theorem eps_Γ {g : D.K.G} (hg : (g : 𝔾 p) ∈ D.Γ) : eps p (g : 𝔾 p) = 1 := mem_epsKer.1 hg.2

theorem tate_dot {B κ ι : Type} [CommRing B] [IsCNL B] [Field κ] [Algebra B κ] [Fintype ι] [DecidableEq ι]
    {r : ArtinSoluble.MatRep D.K.G ι κ} {g : D.K.G} (hg : eps p (g : 𝔾 p) = 1) (m a : ι → κ) :
    (r.tate B).lin g m ⬝ᵥ a = m ⬝ᵥ r.lin g⁻¹ a := by
  have e : (epsChar D.K.G B κ g : κ) = 1 := by
    unfold epsChar
    split_ifs <;> simp [hg]
  rw [MatRep.lin_apply, MatRep.lin_apply, MatRep.tate_apply, e, one_smul, mulVec_transpose, ← dotProduct_mulVec]

theorem detect {κ ι : Type} [Field κ] [Fintype ι] (T₀ : D.K.Lev) (V : Submodule κ (D.K.G → ι → κ))
    [FiniteDimensional κ V] (Inv : D.K.G → (ι → κ) → Prop) (Good : Set D.K.G)
    (hgood : ∀ y ∈ V, ∀ g ∈ Good, ∀ a, Inv g a → y g ⬝ᵥ a ≠ 0 →
      ∃ W : Set D.K.G, IsOpen W ∧ g ∈ W ∧ ∀ g' ∈ W, ∃ a', Inv g' a' ∧ y g' ⬝ᵥ a' ≠ 0) :
    ∀ᶠ S in far A, ∀ y ∈ V,
      (∀ w ∈ A.set, w ∈ S → w ∉ T₀ → ∀ g : D.K.G, (g : 𝔾 p) ∈ w.D → ∀ a, Inv g a → y g ⬝ᵥ a = 0) →
      ∀ g ∈ Good, (g : 𝔾 p) ∈ D.Γ → ∀ a, Inv g a → y g ⬝ᵥ a = 0 := by
  let Q : Set (Submodule κ V) := {W | ∀ᶠ S in far A, ∀ y : V,
    (∀ w ∈ A.set, w ∈ S → w ∉ T₀ → ∀ g : D.K.G, (g : 𝔾 p) ∈ w.D → ∀ a, Inv g a → y.1 g ⬝ᵥ a = 0) → y ∈ W}
  obtain ⟨W, hW, hmin⟩ := (IsWellFounded.wf : WellFounded ((· < ·) : Submodule κ V → Submodule κ V → Prop)).has_min Q
    ⟨⊤, .of_forall fun _ _ _ => trivial⟩
  suffices h : ∀ y : V, y ∈ W → ∀ g ∈ Good, (g : 𝔾 p) ∈ D.Γ → ∀ a, Inv g a → y.1 g ⬝ᵥ a = 0 from
    hW.mono fun S hS y hy hk => h ⟨y, hy⟩ (hS ⟨y, hy⟩ hk)
  intro y hyW g hg hΓ a ha
  by_contra hne
  obtain ⟨U, hUo, hgU, hU⟩ := hgood y.1 y.2 g hg a ha hne
  obtain ⟨M, hM⟩ := BaseChange₃.AuxiliaryPrimeTowers.exists_coset ((D.K.K.isOpen.isOpenMap_subtype_val _ hUo).mem_nhds ⟨g, hgU, rfl⟩)
  obtain ⟨w, hwA, hwX, -, φ, fr, hm⟩ := A.dense _ hΓ M _ T₀.isLevel.finite
  obtain ⟨φ, hφ, rfl⟩ : ∃ x ∈ U, x.1 = φ := (hM _ hm).imp fun _ h => ⟨h.1, h.2.trans (mul_inv_cancel_left _ _)⟩
  obtain ⟨a', ha', hne'⟩ := hU φ hφ
  let ev : V →ₗ[κ] κ :=
    { toFun := fun z => z.1 φ ⬝ᵥ a', map_add' := fun _ _ => add_dotProduct _ _ _, map_smul' := fun c z => smul_dotProduct c (z.1 φ) a' }
  refine hmin (W ⊓ LinearMap.ker ev) ?_ (lt_of_le_of_ne inf_le_left fun e => hne' (LinearMap.mem_ker.1 ((SetLike.ext_iff.1 e y).2 hyW).2))
  have hp : (D.K.prime w).place ∈ A.set := D.K.mover_smul w ▸ A.stable _ (D.K_le_F (D.K.mover_mem w)) w hwA
  show ∀ᶠ S in far A, _
  filter_upwards [hW, StableLevel.far_mem hp] with S hS hwS z hz
  exact ⟨hS z hz, hz w hwA (S.prime_mem_primes.1 hwS) (fun h => hwX ⟨w, h, rfl⟩) φ (Place.Aux.frob_mem fr) a' ha'⟩

theorem diag_injective {k : Type} [Field k] {y : Mat n k} (h : (toMat 0 y).charpoly.Separable) :
    Function.Injective fun i => y i i := by
  rw [Matrix.charpoly_of_upperTriangular] at h
  · simp only [toMat_apply, wt_self, one_mul] at h
    exact Polynomial.separable_prod_X_sub_C_iff.1 h
  · intro i l (hli : l < i)
    rw [toMat_apply, show wt (0 : Fin n → k) i l = 0 from
      Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩) (if_pos ⟨le_rfl, hli⟩), zero_mul]

theorem single_mem_selmerLocalCondition {σ : Type} [DecidableEq σ] (v : σ → Place p) (X : D.K.G →* MatrixVectorAlgebra n (Kap 𝔶)) (W Z U : Set (Place p))
    (i : σ) (c : ArtinSoluble.MatRep.localOneCocycles (𝒰 O D.K n ⧸ 𝔶) (adjointTwistRep X) (v i)) (hW : v i ∉ W) (hZ : v i ∉ Z) (hU : v i ∉ U) :
    Pi.single i c ∈ selmerLocalCondition (K := D.K.G) (A₀ := 𝒰 O D.K n ⧸ 𝔶) v (adjointTwistRep X) W Z U := by
  intro j
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_⟩ <;>
    rcases eq_or_ne j i with rfl | hne
  · exact absurd hj hW
  · rw [Pi.single_eq_of_ne hne]; exact zero_mem _
  · exact absurd hj hZ
  · intro g; rw [Pi.single_eq_of_ne hne]; rfl
  · exact absurd hj hU
  · intros; rw [Pi.single_eq_of_ne hne]; rfl

theorem map_loc {G : Subgroup (𝔾 p)} {ι ι' B k : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [CommRing B] [Field k]
    [Algebra B k] {w : Place p} (r : ArtinSoluble.MatRep G ι k) (r' : ArtinSoluble.MatRep G ι' k) (f : (ι → k) →ₗ[k] (ι' → k))
    (hf : ∀ g x, f (r.lin g x) = r'.lin g (f x)) (c : Tate.Loc G w → ι → k)
    (hc : IsContCocycle B (r.loc w).lin ∅ c) : IsContCocycle B (r'.loc w).lin ∅ fun g => f (c g) :=
  ⟨fun a b => (congrArg f (hc.mul a b)).trans ((f.map_add _ _).trans (congrArg _ (hf (Tate.toK a) (c b)))),
    hc.cont.map (f.restrictScalars B), fun g hg => hg.elim⟩

theorem block_inclusion_intertwines {G : Subgroup (𝔾 p)} {k : Type} [Field k] (C : Cut n) (X : G →* MatrixVectorAlgebra n k) (g : G) (x : IxH C → k) :
    jH C ((rhoH C X : ArtinSoluble.MatRep G (IxH C) k).lin g x) = (adjointTwistRep X : ArtinSoluble.MatRep G (EntryCentralTwistIndex n) k).lin g (jH C x) :=
  (seq_exact C X).2.2.2.1 g x

abbrev R1 (h : IsBase A 𝔶) (C : Cut n) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) :=
  rhoH C (xRep h hs)

abbrev R0 (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶) := adjointTwistRep (xRep h hs)

set_option maxHeartbeats 700000

theorem loc_cob (C : Cut n) {S₁ : D.K.Lev} (hs : sols O n S₁ ≤ 𝔶) (T : D.K.Lev) (X : D.K.G →* MatrixVectorAlgebra n (Kap 𝔶))
    (hρ₁ : ArtinSoluble.MatRep.IsRep (K := D.K.G) (𝒰 O D.K n ⧸ 𝔶) (rhoH C X : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶)) T.set)
    {σ : Type} [Fintype σ] (v : σ → Place p) (W Z U : Set (Place p)) {y : D.K.G → IxH C → Kap 𝔶}
    (hy : y ∈ ArtinSoluble.MatRep.cocycles (𝒰 O D.K n ⧸ 𝔶) (ArtinSoluble.MatRep.tate (𝒰 O D.K n ⧸ 𝔶) (rhoH C X : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶))) T.set)
    (ho : ∀ (x₁ : ∀ i, ArtinSoluble.MatRep.localOneCocycles (𝒰 O D.K n ⧸ 𝔶) (rhoH C X : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶)) (v i)),
      ∀ x ∈ selmerLocalCondition (K := D.K.G) (A₀ := 𝒰 O D.K n ⧸ 𝔶) v (adjointTwistRep X : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶)) W Z U,
      (∀ i, (x i).1 = fun g => jH C ((x₁ i).1 g)) →
      ∑ i, ArtinSoluble.Tate.pair (𝒰 O D.K n ⧸ 𝔶) (x₁ i).1 (ArtinSoluble.Tate.loc (v i) y) = 0)
    (i : σ) (hW : v i ∉ W) (hZ : v i ∉ Z) (hU : v i ∉ U) :
    ∃ m : IxH C → Kap 𝔶, ∀ g : D.K.G, (g : 𝔾 p) ∈ (v i).D →
      y g = (ArtinSoluble.MatRep.tate (𝒰 O D.K n ⧸ 𝔶) (rhoH C X : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶))).lin g m - m := by
  classical
  haveI := isCNL_quotient_of_sols_le₂ (𝔶 := 𝔶) hs
  set B := 𝒰 O D.K n ⧸ 𝔶
  set ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := rhoH C X
  have t := hρ₁.isTate (v i)
  have hloc : IsContCocycle B ((ρ₁.tate B).loc (v i)).lin ∅ (ArtinSoluble.Tate.loc (v i) y) :=
    ⟨fun a b => hy.mul (Tate.toK a) (Tate.toK b), hy.cont.comp (Continuous.subtype_mk continuous_subtype_val _), fun g hg => hg.elim⟩
  obtain ⟨m, hm⟩ := Tate.IsTate.mem_range_cobd t.symm hloc fun c hc => by
    rw [t.pair_flip hc hloc, neg_eq_zero]
    let x₁ : ∀ j, ArtinSoluble.MatRep.localOneCocycles B ρ₁ (v j) := Pi.single i ⟨c, hc⟩
    let d : ArtinSoluble.MatRep.localOneCocycles B (adjointTwistRep X : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶)) (v i) := ⟨fun g => jH C (c g),
      map_loc ρ₁ (adjointTwistRep X : ArtinSoluble.MatRep D.K.G (EntryCentralTwistIndex n) (Kap 𝔶)) (jH C) (block_inclusion_intertwines C X) c hc⟩
    have := ho x₁ (Pi.single i d) (single_mem_selmerLocalCondition v _ W Z U i d hW hZ hU) fun j => by
      rcases eq_or_ne j i with rfl | hne
      · simp [x₁, d]
      · rw [Pi.single_eq_of_ne hne, show x₁ j = 0 from Pi.single_eq_of_ne hne _]
        funext g
        exact (map_zero (jH C (k := Kap 𝔶))).symm
    rw [Finset.sum_eq_single i (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ i) h)] at this
    · simpa [x₁] using this
    · rw [show x₁ j = 0 from Pi.single_eq_of_ne hne _]
      have z := (hρ₁.isTate (v j)).pair_cobd (M := Kap 𝔶) 0
        (h' := ArtinSoluble.Tate.loc (v j) y) ⟨fun a b => hy.mul (Tate.toK a) (Tate.toK b),
          hy.cont.comp (Continuous.subtype_mk continuous_subtype_val _), fun g hg => hg.elim⟩
      rw [map_zero] at z
      exact z
  exact ⟨m, fun g hg => (congrFun hm ⟨g, hg, g.2⟩).symm⟩

theorem cob_smul {ι κ : Type} [CommRing κ] [Fintype ι] [DecidableEq ι] (r : ArtinSoluble.MatRep D.K.G ι κ) {y : D.K.G → ι → κ}
    (hy : ∀ a b, y (a * b) = y a + r.lin a (y b)) {w : Place p} {m : ι → κ}
    (hm : ∀ g : D.K.G, (g : 𝔾 p) ∈ w.D → y g = r.lin g m - m) (u : D.K.G) :
    ∃ m' : ι → κ, ∀ g : D.K.G, (g : 𝔾 p) ∈ ((u : 𝔾 p) • w).D → y g = r.lin g m' - m' := by
  refine ⟨r.lin u m - y u, fun g hg => ?_⟩
  have hu : y (u⁻¹ * g * u) = r.lin (u⁻¹ * g * u) m - m := hm _ (Place.mem_D_smul.1 hg)
  have e := hy u (u⁻¹ * g * u)
  rw [show u * (u⁻¹ * g * u) = g * u by group, hy, hu, map_sub, ← Module.End.mul_apply, ← map_mul,
    show u * (u⁻¹ * g * u) = g * u by group, map_mul, Module.End.mul_apply] at e
  rw [map_sub, eq_sub_of_add_eq e]
  abel

theorem main (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) (S₀ : A.Level) (h₀ : core O n D S₀.1 ≤ 𝔶) :
    ∀ᶠ S in far A, ∀ (hs : sols O n S ≤ 𝔶) (T : D.K.Lev), S ≤ T → T.primes = S.primes ∪ X →
    ∀ {σ : Type} [Fintype σ] (v : σ → Place p), IsReps D.K.G T.set v →
    ∀ y₁ ∈ ArtinSoluble.MatRep.cocycles (𝒰 O D.K n ⧸ 𝔶) (ArtinSoluble.MatRep.tate (𝒰 O D.K n ⧸ 𝔶) (R1 h C hs)) T.set,
      (∀ (x₁ : ∀ i, ArtinSoluble.MatRep.localOneCocycles (𝒰 O D.K n ⧸ 𝔶) (R1 h C hs) (v i)),
        ∀ x ∈ selmerLocalCondition (K := D.K.G) (A₀ := 𝒰 O D.K n ⧸ 𝔶) v (R0 h hs) (pPlaces p) {w | w ∈ S₀.1 ∨ D.K.prime w ∈ X}
          {w | w ∉ S},
        (∀ i, (x i).1 = fun g => jH C ((x₁ i).1 g)) →
        ∑ i, ArtinSoluble.Tate.pair (𝒰 O D.K n ⧸ 𝔶) (x₁ i).1 (ArtinSoluble.Tate.loc (v i) y₁) = 0) →
      ∀ g : D.K.G, (g : 𝔾 p) ∈ D.Γ → (toMat 0 (xRep h hs g).y).charpoly.Separable →
        ∀ a : IxH C → Kap 𝔶, (R1 h C hs).lin g a = a → y₁ g ⬝ᵥ a = 0 := by
  classical
  have hs₀ : sols O n S₀.1 ≤ 𝔶 := (le_sup_left.trans le_sup_left).trans h₀
  haveI := isCNL_quotient_of_sols_le₂ (𝔶 := 𝔶) hs₀
  obtain ⟨T₀, hT₀⟩ := exists_add S₀.1 X
  have l₀ : S₀.1 ≤ T₀ := fun w hw => (hT₀ w).2 (.inl hw)
  set B := 𝒰 O D.K n ⧸ 𝔶
  set ρ₁ : ArtinSoluble.MatRep D.K.G (IxH C) (Kap 𝔶) := R1 h C hs₀
  obtain ⟨hρ, hρ₁, -⟩ := isRep_adjoint_reps h C hs₀ T₀ l₀
  set V := ArtinSoluble.MatRep.cocycles B (ArtinSoluble.MatRep.tate B ρ₁) T₀.set
  haveI : FiniteDimensional (Kap 𝔶) V := Selmer.finite_cocycles (K := D.K.K) totallyComplex_K T₀.isLevel (hρ₁.tate T₀.isLevel.pPlaces_subset)
  filter_upwards [far_isLevel, detect (A := A) T₀ V (fun g a => ρ₁.lin g a = a)
    {g | Function.Injective fun i => (xRep h hs₀ g).y i i} fun y hy g hg a ha hne =>
      exists_nhd (A := B) (fun g => xRep h hs₀ g) (isUnit_rep _) (fun a b => hρ₁.cont a b)
        (fun a => (hρ.cont a a)) hy.cont hg ha hne] with S hSA hdet
  intro hs T hST hTp σ _ v hv y₁ hy ho g hΓ hsep a ha
  have cob : ∀ w : Place p, w ∈ T → w ∉ T₀ → w ∈ A.set ∧
      ∃ m : IxH C → Kap 𝔶, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.D → y₁ g = (ArtinSoluble.MatRep.tate B ρ₁).lin g m - m := by
    intro w hwT hwT₀
    have key : ∀ u : Place p, D.K.prime u = D.K.prime w → u ∈ S ∧ u ∉ S₀.1 ∧ D.K.prime u ∉ X := fun u hu => by
      have hX : D.K.prime w ∉ X := fun hx => hwT₀ ((hT₀ w).2 (.inr hx))
      refine ⟨S.prime_mem_primes.1 (hu ▸ ?_), fun hx => hwT₀ ((hT₀ w).2 (.inl ?_)), hu ▸ hX⟩
      · exact (Finset.mem_union.1 (hTp ▸ T.prime_mem_primes.2 hwT)).resolve_right hX
      · exact S₀.1.prime_mem_primes.1 (hu ▸ S₀.1.prime_mem_primes.2 hx)
    obtain ⟨hwS, hw₀, -⟩ := key w rfl
    refine ⟨(hSA.1.2 w hwS).resolve_left fun hp => hw₀ (S₀.1.isLevel.pPlaces_subset hp), ?_⟩
    obtain ⟨i, u, hu, rfl⟩ := hv.surj w hwT
    obtain ⟨hiS, hi₀, hiX⟩ := key (v i) (D.K.prime_smul hu).symm
    obtain ⟨m, hm⟩ := loc_cob C hs T (xRep h hs) (isRep_adjoint_reps h C hs T hST).2.1 v _ _ _ hy ho i (fun hp => hi₀ (S₀.1.isLevel.pPlaces_subset hp))
      (fun hz => hz.elim hi₀ hiX) (fun hU => hU hiS)
    exact cob_smul (ArtinSoluble.MatRep.tate B ρ₁) hy.mul hm ⟨u, hu⟩
  have split : ∀ w ∈ A.set, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.D → eps p (g : 𝔾 p) = 1 := fun w hw g hg => eps_Γ (A.split w hw hg)
  have hV : y₁ ∈ V := ⟨hy.mul, hy.cont, fun g hg => by
    obtain ⟨w, hw, hgw⟩ := hg
    by_cases hT : w ∈ T
    · obtain ⟨hA, m, hm⟩ := cob w hT hw
      have hD : (g : 𝔾 p) ∈ w.D := Place.I_le_D _ hgw
      rw [hm g hD, sub_eq_zero]
      have e : ρ₁ g = 1 := hρ₁.unr g ⟨w, hw, hgw⟩
      have e' : ρ₁ g⁻¹ = 1 := hρ₁.unr g⁻¹ ⟨w, hw, w.I.inv_mem hgw⟩
      refine dotProduct_eq _ _ fun a => ?_
      rw [tate_dot (split w hA g hD), MatRep.lin_apply, e', one_mulVec]
    · exact hy.unr g ⟨w, hT, hgw⟩⟩
  refine hdet y₁ hV (fun w hwA hwS hw₀ g hg a ha => ?_) g (diag_injective hsep) hΓ a ha
  obtain ⟨-, m, hm⟩ := cob w (hST hwS) hw₀
  rw [hm g hg, sub_dotProduct, tate_dot (split w hwA g hg)]
  have e : ρ₁.lin g⁻¹ a = a := by
    conv_lhs => rw [← ha, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [e, sub_self]

end ArtinAllFieldsProofs.CrossModuleInvariants
