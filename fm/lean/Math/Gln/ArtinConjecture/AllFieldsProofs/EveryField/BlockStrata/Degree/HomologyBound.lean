import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.FinitelyGenerated
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Gln.ArtinConjecture.AllFields.Chains.Syzygy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

section radical
variable {N : ℕ} {K : Type} [Field K] [NumberField K] {F : CoordSubspace K N}

private def offOne (γ : rad F) : Matrix (Fin N) (Fin N) K := (γ.1 : GeneralLinearOver K N).1 - 1

private theorem offOne_mulVec (γ : rad F) (x : Fin N → K) :
    (offOne γ).mulVec x = (γ.1 : GeneralLinearOver K N).1.mulVec x - x := by
  rw [offOne, Matrix.sub_mulVec, Matrix.one_mulVec]

private theorem offOne_one : offOne (1 : rad F) = 0 := by simp [offOne]

private theorem offOne_mul (γ δ : rad F) : offOne (γ * δ) = offOne γ + offOne δ := by
  have z : offOne γ * offOne δ = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, offOne_mulVec, offOne_mulVec, Matrix.zero_mulVec, γ.2.1 _ (δ.2.2 _), sub_self]
  simp only [offOne, Subgroup.coe_mul, Units.val_mul] at z ⊢
  linear_combination (norm := noncomm_ring) z

private theorem offOne_inv (γ : rad F) : offOne γ⁻¹ = -offOne γ := by
  have h := offOne_mul γ⁻¹ γ
  rw [inv_mul_cancel, offOne_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem offOne_pow (γ : rad F) (n : ℕ) : offOne (γ ^ n) = n • offOne γ := by
  induction n with
  | zero => simp [offOne_one]
  | succ n ih => rw [pow_succ, offOne_mul, ih, succ_nsmul]

private theorem rad_eq_bot_of_finite (G : Subgroup (rad F)) (h : Finite G) : G = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro γ hγ
  obtain ⟨n, n0, hn⟩ := (isOfFinOrder_of_finite (⟨γ, hγ⟩ : G)).exists_pow_eq_one
  have e := offOne_pow γ n
  rw [show γ ^ n = 1 from congrArg Subtype.val hn, offOne_one] at e
  have z : offOne γ = 0 := by
    ext i j
    have := (congrFun (congrFun e i) j).symm
    simpa [n0.ne'] using this
  exact Subtype.ext (Subtype.ext (Units.ext (sub_eq_zero.1 z)))

private theorem rad_move (γ : rad F) (E : CoordSubspace K N) (h : E ≤ F ∨ F ≤ E) : CoordSubspace.move (γ.1 : GeneralLinearOver K N) E = E := by
  have fwd : ∀ δ : rad F, ∀ x ∈ E, (δ.1 : GeneralLinearOver K N).1.mulVec x ∈ E := by
    intro δ x hx
    rcases h with le | le
    · rw [δ.2.1 x (le hx)]; exact hx
    · simpa using E.add_mem (le (δ.2.2 x)) hx
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact fwd γ x hx
  · refine ⟨_, fwd γ⁻¹ x hx, ?_⟩
    simp [Matrix.mulVec_mulVec]

end radical

theorem hDim_rad (N : ℕ) (K : Type) [Field K] [NumberField K] :
    ∃ b : ℕ, ∀ (F : CoordSubspace K N) (G : Subgroup (rad F)), G.FG → HasHomologicalDimensionLE G b := by
  obtain ⟨b, hb⟩ := hDim_arith N (Module.finrank ℚ K) 0
  refine ⟨b, fun F G hG => ?_⟩
  obtain ⟨T, rfl⟩ := hG
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (NumberField.RingOfIntegers K))
    (T ×ˢ (Finset.univ : Finset (Fin N × Fin N))) (fun x => offOne x.1 x.2.1 x.2.2)
  have c0 : ((c : NumberField.RingOfIntegers K) : K) ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero c.2)
  let O := (algebraMap (NumberField.RingOfIntegers K) K).range
  have all : ∀ γ ∈ Subgroup.closure (T : Set (rad F)), ∀ i j, algebraMap _ K c.1 * offOne γ i j ∈ O := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      intro i j
      obtain ⟨r, hr⟩ := hc (x, i, j) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
    | one => intro i j; rw [offOne_one, Matrix.zero_apply, mul_zero]; exact zero_mem O
    | mul x y _ _ hx hy => intro i j; rw [offOne_mul, Matrix.add_apply, mul_add]; exact add_mem (hx i j) (hy i j)
    | inv x _ hx => intro i j; rw [offOne_inv, Matrix.neg_apply, mul_neg]; exact neg_mem (hx i j)
  let ι : Subgroup.closure (T : Set (rad F)) →* GeneralLinearOver K N :=
    (ArtinAllFields.Ch.par F).subtype.comp ((rad F).subtype.comp (Subgroup.closure (T : Set (rad F))).subtype)
  have inj : Function.Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  refine HasHomologicalDimensionLE.of_injective (hb K le_rfl ∅ (by simp) ι.range ⟨Units.mk0 _ c0, ?_⟩) ι.rangeRestrict
    (ι.rangeRestrict_injective_iff.2 inj)
  rintro _ ⟨γ, rfl⟩ v - i j
  have m : algebraMap _ K c.1 * ((γ.1.1 : GeneralLinearOver K N).1 i j) ∈ O := by
    have e : (γ.1.1 : GeneralLinearOver K N).1 i j = offOne γ.1 i j + (1 : Matrix (Fin N) (Fin N) K) i j := by simp [offOne]
    rw [e, mul_add]
    refine add_mem (all _ γ.2 i j) ?_
    rw [Matrix.one_apply]
    split_ifs
    · rw [mul_one]; exact ⟨_, rfl⟩
    · rw [mul_zero]; exact zero_mem O
  obtain ⟨r, hr⟩ := m
  show v.valuation K (algebraMap _ K c.1 * ((γ.1.1 : GeneralLinearOver K N).1 i j)) ≤ 1
  rw [← hr]
  exact v.valuation_le_one r

section cone
open ArtinSoluble.Z.K
variable {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A}

private theorem exactAt_cone [Subsingleton Γ] (v : Φ.Valid) (P : I → Prop) {S₀ N₀ : Submodule R A}
    (sub : ∀ s : List I, s ≠ [] → Φ.sub s = if ∀ i ∈ s, P i then S₀ else ⊥)
    (null : ∀ s : List I, s ≠ [] → (∀ i ∈ s, P i) → Φ.null s = N₀) {n : ℤ} (hn : 0 < n) : ExactAt Φ.Ch n := by
  intro x hx cl
  by_cases ex : ∃ i, P i
  swap
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm]
    clear hx cl
    induction x using Sys.Ch.ind with
    | of s a ha =>
      by_cases e : s = []
      · simp [e]
      · rw [sub s e, if_neg (fun h => ex ⟨_, h _ (List.head_mem e)⟩), Submodule.mem_bot] at ha
        simp [ha]
    | add x y a b => simp [a, b]
  obtain ⟨v₀, h₀⟩ := ex
  let η : List I → A → Φ.Ch := fun s a => if s ≠ [] ∧ ∀ i ∈ s, P i then Φ.of (v₀ :: s) a else 0
  have cons {s : List I} (h : ∀ i ∈ s, P i) : ∀ i ∈ v₀ :: s, P i := List.forall_mem_cons.2 ⟨h₀, h⟩
  have subc {s : List I} (h : s ≠ [] ∧ ∀ i ∈ s, P i) {a : A} (ha : a ∈ Φ.sub s) : a ∈ Φ.sub (v₀ :: s) := by
    rw [sub _ h.1, if_pos h.2] at ha
    rw [sub _ (List.cons_ne_nil _ _), if_pos (cons h.2)]
    exact ha
  have co : Φ.IsCo η := by
    refine ⟨fun a => by simp [η], fun s => ?_, fun s a ha hz => ?_, fun γ s a _ _ => ?_⟩
    · by_cases h : s ≠ [] ∧ ∀ i ∈ s, P i
      · simp only [η, if_pos h]
        exact ⟨fun a ha b hb => (Φ.isCo_of.lin _).add a (subc h ha) b (subc h hb),
          fun r a ha => (Φ.isCo_of.lin _).smul r a (subc h ha)⟩
      · simp only [η, if_neg h]
        exact ⟨fun _ _ _ _ => (add_zero _).symm, fun r _ _ => (smul_zero r).symm⟩
    · simp only [η]
      split_ifs with h
      · exact Sys.of_null (by rwa [null _ (List.cons_ne_nil _ _) (cons h.2), ← null _ h.1 h.2])
      · rfl
    · rw [Subsingleton.elim γ 1, v.ρ_one, show Φ.act 1 = id from funext v.act_one, List.map_id]
  have k := Sys.mem_of_deg (S := ⊥) (Φ.D ∘ₗ Φ.desc η + Φ.desc η ∘ₗ Φ.D - LinearMap.id) (n := n) (fun s a ha l => ?_) hx
  · refine ⟨Φ.desc η x, ?_⟩
    simpa [cl, sub_eq_zero] using k
  · have s0 : s ≠ [] := fun e => by subst e; simp at l; omega
    by_cases h : ∀ i ∈ s, P i
    · have e₁ : cob (fun t => η t a) s = cob (fun t => Φ.of (v₀ :: t) a) s := by
        refine cob_congr fun t u m => ?_
        have t0 : t ≠ [] := fun e => by subst e; simp at m; omega
        exact if_pos ⟨t0, fun i hi => h i (u hi)⟩
      have e₂ : d (Φ.desc η (Φ.of s a)) = Φ.of s a - cob (fun t => Φ.of (v₀ :: t) a) s := by
        rw [co.desc_of ha]
        simp only [η, if_pos (And.intro s0 h), v.d_of (subc ⟨s0, h⟩ ha)]
        rfl
      simp only [AddSubgroup.mem_bot, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.id_apply, Sys.D_apply, co.desc_d v ha, e₁, e₂]
      abel
    · rw [sub s s0, if_neg h, Submodule.mem_bot] at ha
      simp [ha]

end cone

theorem homologyBound_of_constant {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A}
    (v : Φ.Valid) (P : I → Prop) {S₀ N₀ : Submodule R A}
    (sub : ∀ s : List I, s ≠ [] → Φ.sub s = if ∀ i ∈ s, P i then S₀ else ⊥)
    (null : ∀ s : List I, s ≠ [] → (∀ i ∈ s, P i) → Φ.null s = N₀)
    (tf : ∀ G : Subgroup Γ, Finite G → G = ⊥) {b : ℕ} (dim : ∀ G : Subgroup Γ, G.FG → HasHomologicalDimensionLE G b) :
    HBound Φ (b + 2) := by
  refine homologyBound_of_fg Φ v (b + 2) fun G hG n hn => ?_
  have w : (Φ.res G.subtype).Valid := v.res G.subtype Subtype.val_injective
  refine Syzygy₂.exactAt_of_hDim w (e := 0) (dim G hG) (fun Δ fin m hm => ?_) (by push_cast at hn ⊢; omega)
  have z : Δ.map G.subtype = ⊥ := tf _ (Finite.of_surjective _ (G.subtype.subgroupMap_surjective Δ))
  rw [Subgroup.map_eq_bot_iff_of_injective _ G.subtype_injective] at z
  subst z
  exact exactAt_cone (w.res (⊥ : Subgroup G).subtype Subtype.val_injective) P sub null (by simpa using hm)

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem deg_phi (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R]
    {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {V : Rep.{0} R (GA K M)} (hV : IsSmoothRep V)
    {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A) (j₁ : B.Inv X A₁) (jA : B.Inv X A) (le₁ : A₁ ⊆ A)
    (one : OneKey S B A₁ A) {I₀ : Pos K} {k : ℕ} (hI : I₀ ∈ A \ A₁) (k0 : 0 < k) (kN : k < N)
    (fam : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) {b : ℕ} (hb : ∀ G : Subgroup (rad (EndAndLeviPositions.stp N K k)), G.FG → HasHomologicalDimensionLE G b)
    {𝔣 : Set (CoordSubspace K N)} {Z₀ : Set (GA K N)} (ad : Adm X S B A₁ k 𝔣 Z₀) :
    HBound (Phi X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ 0) (b + 2) := by
  set 𝒮 := blockCoefficients X S δ B V with h𝒮
  set Φ := Phi X 𝒮 A₁ A k 𝔣 Z₀ 0 with hΦ
  have fix (γ : rad (EndAndLeviPositions.stp N K k)) : ∀ E ∈ 𝔣, CoordSubspace.move (γ.1 : GeneralLinearOver K N) E = E :=
    fun E hE => rad_move γ E (ad.cmp E hE)
  have sh (γ : rad (EndAndLeviPositions.stp N K k)) (s : List (SubspaceFlagVertex K N)) :
      (∀ E ∈ 𝔣, Shares (s.map (Φ.act γ)) E) ↔ ∀ E ∈ 𝔣, Shares s E := by
    refine forall₂_congr fun E hE => ?_
    have := StratumShapiroLemma.shares_map (γ.1 : GeneralLinearOver K N) s E
    rwa [fix γ E hE] at this
  have anti {t s : List (SubspaceFlagVertex K N)} (l : t ⊆ s) (h : ∀ E ∈ 𝔣, Shares s E) : ∀ E ∈ 𝔣, Shares t E :=
    fun E hE u hu => h E hE u (l hu)
  have alEq {s : List (SubspaceFlagVertex K N)} (s0 : s ≠ []) (h : ∀ E ∈ 𝔣, Shares s E) :
      ArtinAllFields.Cx.FlagStrata.al X (insert k (Set.Iio 0)) A {E | Shares s E} = allowSet X A (EndAndLeviPositions.stp N K k) := by
    have fk := StratumShapiroLemma.finrank_standard_step (K := K) kN.le
    ext a
    refine ⟨fun m => m _ (h _ ad.mem) (Or.inl fk), fun m E hE d => ?_⟩
    obtain rfl | d := d
    · rwa [StratumShapiroLemma.shares_unique s0 hE (h _ ad.mem) fk.symm]
    · exact (Nat.not_lt_zero _ d).elim
  have sub (s : List (SubspaceFlagVertex K N)) :
      Φ.sub s = if ∀ E ∈ 𝔣, Shares s E then 𝒮 ⊓ vanish R V Z₀ else ⊥ := rfl
  have null {s : List (SubspaceFlagVertex K N)} (s0 : s ≠ []) :
      Φ.null s = if ∀ E ∈ 𝔣, Shares s E then vanish R V (allowSet X A (EndAndLeviPositions.stp N K k)) else ⊥ := by
    show (if _ then _ else _) = _
    split_ifs with h
    · rw [alEq s0 h]
    · rfl
  have w : (Psi X 𝒮 A₁ A k).Valid := StratumShapiroLemma.valid_flat.res (rad (EndAndLeviPositions.stp N K k)).subtype Subtype.val_injective
  have v : Φ.Valid :=
  { act_one := w.act_one
    act_mul := w.act_mul
    free := w.free
    lin := w.lin
    ρ_one := w.ρ_one
    ρ_mul := w.ρ_mul
    sub_anti := fun t s _ l => by
      rw [sub, sub]
      by_cases h : ∀ E ∈ 𝔣, Shares s E
      · rw [if_pos h, if_pos (anti l h)]
      · rw [if_neg h]; exact bot_le
    null_anti := fun t s n l => by
      have s0 : s ≠ [] := fun e => n (List.subset_nil.1 (e ▸ l))
      rw [null n, null s0]
      by_cases h : ∀ E ∈ 𝔣, Shares s E
      · rw [if_pos h, if_pos (anti l h)]
      · rw [if_neg h]; exact bot_le
    sub_act := fun γ s f m => by
      rw [sub] at m ⊢
      by_cases h : ∀ E ∈ 𝔣, Shares s E
      · rw [if_pos h] at m
        rw [if_pos ((sh γ s).2 h)]
        exact ⟨BorelIwasawa.coef_left m.1 _, fun a ha => m.2 _ (ad.left _ (fun E hE => rad_move γ E hE) a ha)⟩
      · rw [if_neg h, Submodule.mem_bot] at m
        subst m
        exact zero_mem _
    null_act := fun γ s f m => by
      by_cases s0 : s = []
      · subst s0
        change f ∈ (if _ then _ else _) at m
        change (fun a => f ((X.emb (γ.1 : GeneralLinearOver K N))⁻¹ * a)) ∈ (if _ then _ else _)
        split_ifs at m with h
        · rw [if_pos ((sh γ []).2 h)]
          intro a ha
          refine m _ fun E _ d => (StratumShapiroLemma.allows_move A (γ.1 : GeneralLinearOver K N) E _).1 ?_
          rw [mul_inv_cancel_left]
          exact ha _ (fun u hu => absurd hu List.not_mem_nil) (by rwa [StratumShapiroLemma.finrank_move])
        · rw [Submodule.mem_bot] at m
          subst m
          exact zero_mem _
      · rw [null s0] at m
        rw [null (by simpa using s0)]
        by_cases h : ∀ E ∈ 𝔣, Shares s E
        · rw [if_pos h] at m
          rw [if_pos ((sh γ s).2 h)]
          intro a ha
          refine m _ ((StratumShapiroLemma.allows_move A (γ.1 : GeneralLinearOver K N) (EndAndLeviPositions.stp N K k) _).1 ?_)
          rw [show CoordSubspace.move (γ.1 : GeneralLinearOver K N) (EndAndLeviPositions.stp N K k) = EndAndLeviPositions.stp N K k from γ.1.2]
          erw [mul_inv_cancel_left]
          exact ha
        · rw [if_neg h, Submodule.mem_bot] at m
          subst m
          exact zero_mem _ }
  refine homologyBound_of_constant v (fun i => ∀ E ∈ 𝔣, E ∈ i.fl) (S₀ := 𝒮 ⊓ vanish R V Z₀)
    (N₀ := vanish R V (allowSet X A (EndAndLeviPositions.stp N K k))) (fun s _ => ?_) (fun s s0 h => ?_) rad_eq_bot_of_finite hb
  · rw [sub]
    exact if_congr ⟨fun h i hi E hE => h E hE i hi, fun h E hE i hi => h i hi E hE⟩ rfl rfl
  · rw [null s0]
    exact if_pos fun E hE i hi => h i hi E hE

end ArtinAllFieldsProofs.StrataBlockAnnihilation
