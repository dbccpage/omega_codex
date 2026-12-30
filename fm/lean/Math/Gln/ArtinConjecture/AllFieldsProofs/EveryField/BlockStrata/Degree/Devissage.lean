import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.TwoOutOfThree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

namespace StrataDevissage
open ArtinAllFields.Cx.Lc Module
open ArtinSoluble.Z.K (cob cob_congr cob_zero)

section generic
variable {R G I A : Type} [CommRing R] [AddCommGroup A] [Module R A]

theorem map_id_comm {Φ Ψ : Sys R G I A} {g : G → G} (m : Φ.IsMap Ψ g id id) {q q' : G → G} {π : I → I} {f : A → A}
    (t : Φ.IsMap Φ q π f) (t' : Ψ.IsMap Ψ q' π f) (x : Φ.Ch) :
    Φ.map Ψ id id (Φ.map Φ π f x) = Ψ.map Ψ π f (Φ.map Ψ id id x) := by
  induction x using Sys.Ch.ind with
  | of s a ha =>
    by_cases e : s = []
    · subst e; simp
    · have h₂ := t.sub s e a ha
      have h₁ : a ∈ Ψ.sub s := by simpa using m.sub s e a ha
      rw [t.map_of ha, m.map_of h₂, m.map_of ha]
      simp only [List.map_id, id]
      rw [t'.map_of h₁]
  | add x y a b => simp [a, b]

theorem pow_comm' {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (i : M →ₗ[R] N)
    (T : Module.End R M) (T' : Module.End R N) (h : ∀ x, i (T x) = T' (i x)) (c : R) :
    ∀ (a : ℕ) (x : M), i (((T - c • LinearMap.id : Module.End R M) ^ a) x) = ((T' - c • LinearMap.id : Module.End R N) ^ a) (i x)
  | 0, x => by simp
  | a + 1, x => by
    simp only [pow_succ, Module.End.mul_apply]
    rw [pow_comm' i T T' h c a]
    simp [h]

end generic

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

section fix
variable {F : CoordSubspace K N}

omit [NumberField K] in
theorem rad_fixAll (γ : rad F) : ((γ : ArtinAllFields.Ch.par F) : GeneralLinearOver K N) ∈ fixAll F := by
  obtain ⟨h1, h2⟩ := γ.2
  intro E hE
  refine Submodule.eq_of_le_of_finrank_eq ?_ (StratumShapiroLemma.finrank_move _ E)
  change Submodule.map ((γ : ArtinAllFields.Ch.par F) : GeneralLinearOver K N).1.mulVecLin E ≤ E
  rintro _ ⟨x, hx, rfl⟩
  rw [Matrix.mulVecLin_apply]
  rcases hE with l | l
  · rw [h1 x (l hx)]; exact hx
  · simpa using E.add_mem (l (h2 x)) hx

omit [NumberField K] in
theorem shares_fix {γ : GeneralLinearOver K N} (hγ : γ ∈ fixAll F) {E : CoordSubspace K N} (hE : E ≤ F ∨ F ≤ E) (s : List (SubspaceFlagVertex K N)) :
    Shares (s.map (γ • ·)) E ↔ Shares s E := by
  simpa only [hγ E hE] using StratumShapiroLemma.shares_map γ s E

omit [NumberField K] in
theorem rad_conj (z : ArtinAllFields.Ch.par F) {γ : ArtinAllFields.Ch.par F} (h : γ ∈ rad F) : z * γ * z⁻¹ ∈ rad F := by
  obtain ⟨h1, h2⟩ := h
  have mem : ∀ (w : ArtinAllFields.Ch.par F) (x : Fin N → K), x ∈ F → (w : GeneralLinearOver K N).1.mulVec x ∈ F := fun w x hx => by
    have e : Submodule.map (w : GeneralLinearOver K N).1.mulVecLin F = F := w.2
    rw [← Matrix.mulVecLin_apply]
    exact e.le (Submodule.mem_map_of_mem hx)
  have r : ∀ x, (z : GeneralLinearOver K N).1.mulVec ((z⁻¹ : ArtinAllFields.Ch.par F).1.1.mulVec x) = x := fun x => by
    rw [Matrix.mulVec_mulVec]; simp
  refine ⟨fun x hx => ?_, fun x => ?_⟩ <;> simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
  · rw [h1 _ (mem z⁻¹ x hx), r]
  · have e := mem z _ (h2 ((z⁻¹ : ArtinAllFields.Ch.par F).1.1.mulVec x))
    rw [Matrix.mulVec_sub, r] at e
    exact e

end fix

section cut
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Side p K)
  (𝒮 : Submodule R (GA K N → V)) (A₁ A : Set (Pos K)) (k : ℕ)

def Cut (𝔣 : Set (CoordSubspace K N)) (Y W : List (SubspaceFlagVertex K N) → Set (GA K N)) :
    Sys R (rad (EndAndLeviPositions.stp N K k)) (SubspaceFlagVertex K N) (GA K N → V) :=
  { Psi X 𝒮 A₁ A k with
    sub := fun s => if ∀ E ∈ 𝔣, Shares s E then 𝒮 ⊓ vanish R V (Y s) else ⊥
    null := fun s => if ∀ E ∈ 𝔣, Shares s E then vanish R V (W s) else ⊥ }

structure Good (Y : List (SubspaceFlagVertex K N) → Set (GA K N)) : Prop where
  mono : ∀ ⦃t s⦄, t ≠ [] → t ⊆ s → Y t ⊆ Y s
  eqv : ∀ γ ∈ fixAll (EndAndLeviPositions.stp N K k), ∀ s, ∀ a ∈ Y (s.map (γ • ·)), (X.emb γ)⁻¹ * a ∈ Y s

theorem good_sharedSubspaces (J : Set ℕ) : Good X k (fun s : List (SubspaceFlagVertex K N) => FlagStrata.al X J A {E | Shares s E}) := by
  refine ⟨fun t s _ le a m E sh e => m E (fun v hv => sh v (le hv)) e, fun γ _ s a m E sh e => ?_⟩
  refine (StratumShapiroLemma.allows_move (X := X) A γ E _).1 ?_
  rw [mul_inv_cancel_left]
  exact m _ ((StratumShapiroLemma.shares_map γ s E).2 sh) (by rwa [StratumShapiroLemma.finrank_move])

def DevissageSupportSet (Z₀ : Set (GA K N)) (j : ℕ) (s : List (SubspaceFlagVertex K N)) : Set (GA K N) := Z₀ ∪ FlagStrata.al X {j} A {E | Shares s E}

variable {X 𝒮 A₁ A k} {𝔣 : Set (CoordSubspace K N)} {Y W : List (SubspaceFlagVertex K N) → Set (GA K N)}

theorem sub_pos {s : List (SubspaceFlagVertex K N)} (sh : ∀ E ∈ 𝔣, Shares s E) :
    (Cut X 𝒮 A₁ A k 𝔣 Y W).sub s = 𝒮 ⊓ vanish R V (Y s) := if_pos sh

theorem sub_neg {s : List (SubspaceFlagVertex K N)} (sh : ¬ ∀ E ∈ 𝔣, Shares s E) : (Cut X 𝒮 A₁ A k 𝔣 Y W).sub s = ⊥ := if_neg sh

theorem null_pos {s : List (SubspaceFlagVertex K N)} (sh : ∀ E ∈ 𝔣, Shares s E) :
    (Cut X 𝒮 A₁ A k 𝔣 Y W).null s = vanish R V (W s) := if_pos sh

theorem null_neg {s : List (SubspaceFlagVertex K N)} (sh : ¬ ∀ E ∈ 𝔣, Shares s E) : (Cut X 𝒮 A₁ A k 𝔣 Y W).null s = ⊥ := if_neg sh

theorem act_sub (left : ∀ (γ : GeneralLinearOver K N) (f : GA K N → V), f ∈ 𝒮 → (fun a => f ((X.emb γ)⁻¹ * a)) ∈ 𝒮)
    (cmp : ∀ E ∈ 𝔣, E ≤ EndAndLeviPositions.stp N K k ∨ EndAndLeviPositions.stp N K k ≤ E) (gY : Good X k Y) (gW : Good X k W)
    (γ : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (hγ : (γ : GeneralLinearOver K N) ∈ fixAll (EndAndLeviPositions.stp N K k)) (s : List (SubspaceFlagVertex K N)) :
    (∀ a ∈ (Cut X 𝒮 A₁ A k 𝔣 Y W).sub s, (flatB X 𝒮 A₁ A k).ρ γ a ∈
        (Cut X 𝒮 A₁ A k 𝔣 Y W).sub (s.map ((flatB X 𝒮 A₁ A k).act γ))) ∧
      ∀ a ∈ (Cut X 𝒮 A₁ A k 𝔣 Y W).null s, (flatB X 𝒮 A₁ A k).ρ γ a ∈
        (Cut X 𝒮 A₁ A k 𝔣 Y W).null (s.map ((flatB X 𝒮 A₁ A k).act γ)) := by
  by_cases sh : ∀ E ∈ 𝔣, Shares s E
  · have sh' : ∀ E ∈ 𝔣, Shares (s.map ((flatB X 𝒮 A₁ A k).act γ)) E :=
      fun E hE => (shares_fix hγ (cmp E hE) s).2 (sh E hE)
    rw [sub_pos sh, sub_pos sh', null_pos sh, null_pos sh']
    exact ⟨fun f m => ⟨left _ f m.1, fun a ha => m.2 _ (gY.eqv _ hγ s a ha)⟩, fun f m a ha => m _ (gW.eqv _ hγ s a ha)⟩
  · rw [sub_neg sh, null_neg sh]
    constructor <;> intro f m <;> rw [Submodule.mem_bot] at m <;> subst m <;> exact zero_mem _

variable (left : ∀ (γ : GeneralLinearOver K N) (f : GA K N → V), f ∈ 𝒮 → (fun a => f ((X.emb γ)⁻¹ * a)) ∈ 𝒮)
  (v : (Psi X 𝒮 A₁ A k).Valid) (cmp : ∀ E ∈ 𝔣, E ≤ EndAndLeviPositions.stp N K k ∨ EndAndLeviPositions.stp N K k ≤ E)
  (gY : Good X k Y) (gW : Good X k W)
include left v cmp gY gW

theorem valid_cut : (Cut X 𝒮 A₁ A k 𝔣 Y W).Valid := by
  refine { v with
    sub_anti := fun t s n le => ?_, null_anti := fun t s n le => ?_,
    sub_act := fun γ s => (act_sub left cmp gY gW γ.1 (rad_fixAll γ) s).1,
    null_act := fun γ s => (act_sub left cmp gY gW γ.1 (rad_fixAll γ) s).2 }
  · by_cases sh : ∀ E ∈ 𝔣, Shares s E
    · rw [sub_pos sh, sub_pos fun E hE w m => sh E hE w (le m)]
      exact fun f m => ⟨m.1, fun a ha => m.2 a (gY.mono n le ha)⟩
    · rw [sub_neg sh]; exact bot_le
  · by_cases sh : ∀ E ∈ 𝔣, Shares s E
    · rw [null_pos sh, null_pos fun E hE w m => sh E hE w (le m)]
      exact fun f m a ha => m a (gW.mono n le ha)
    · rw [null_neg sh]; exact bot_le

theorem isMap_z (vf : (flatB X 𝒮 A₁ A k).Valid) (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k))
    (hz : (z : GeneralLinearOver K N) ∈ fixAll (EndAndLeviPositions.stp N K k)) :
    ∃ q, (Cut X 𝒮 A₁ A k 𝔣 Y W).IsMap (Cut X 𝒮 A₁ A k 𝔣 Y W) q
      ((flatB X 𝒮 A₁ A k).act z) ((flatB X 𝒮 A₁ A k).ρ z) := by
  refine ⟨fun γ => ⟨z * γ.1 * z⁻¹, rad_conj z γ.2⟩, fun γ i => ?_,
    fun _ _ => ⟨fun a _ b _ => (vf.lin z).1 a b, fun r a _ => (vf.lin z).2 r a⟩, fun γ _ _ a _ => ?_,
    fun s _ => (act_sub left cmp gY gW z hz s).1, fun s _ a _ => (act_sub left cmp gY gW z hz s).2 a⟩
  · change (flatB X 𝒮 A₁ A k).act z ((flatB X 𝒮 A₁ A k).act γ.1 i) =
      (flatB X 𝒮 A₁ A k).act (z * γ.1 * z⁻¹) ((flatB X 𝒮 A₁ A k).act z i)
    simp only [← vf.act_mul, inv_mul_cancel_right]
  · change (flatB X 𝒮 A₁ A k).ρ z ((flatB X 𝒮 A₁ A k).ρ γ.1 a) =
      (flatB X 𝒮 A₁ A k).ρ (z * γ.1 * z⁻¹) ((flatB X 𝒮 A₁ A k).ρ z a)
    simp only [← vf.ρ_mul, inv_mul_cancel_right]

end cut

section step
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}
  {B : Blk N M K} {V : Rep.{0} R (GA K M)} {A₁ A : Set (Pos K)} {k j : ℕ}

variable (X S δ B V A₁ A k) in
abbrev BlockCoefficientSystem (𝔣 : Set (CoordSubspace K N)) (Z₀ : Set (GA K N)) (j : ℕ) := Phi X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ j

variable (X S δ B V A₁ A k) in
abbrev DevissageSystem (𝔣 : Set (CoordSubspace K N)) (Z₀ : Set (GA K N)) (j : ℕ) :=
  Cut X (blockCoefficients X S δ B V) A₁ A k 𝔣 (DevissageSupportSet X A Z₀ j) (fun s => FlagStrata.al X (insert k (Set.Iio j)) A {E | Shares s E})

variable {𝔣 : Set (CoordSubspace K N)} {Z₀ : Set (GA K N)}

theorem left_coef (γ : GeneralLinearOver K N) (f : GA K N → V) (hf : f ∈ blockCoefficients X S δ B V) :
    (fun a => f ((X.emb γ)⁻¹ * a)) ∈ blockCoefficients X S δ B V := BorelIwasawa.coef_left hf _

theorem valid_psi : (Psi X (blockCoefficients X S δ B V) A₁ A k).Valid := StratumShapiroLemma.valid_flat.res _ Subtype.val_injective

theorem good_Z (hA : Adm X S B A₁ k 𝔣 Z₀) : Good X k (fun _ : List (SubspaceFlagVertex K N) => Z₀) :=
  ⟨fun _ _ _ _ => subset_rfl, fun γ hγ _ a ha => hA.left γ hγ a ha⟩

theorem good_devissageSupportSet (hA : Adm X S B A₁ k 𝔣 Z₀) (j : ℕ) : Good X k (DevissageSupportSet X A Z₀ j) :=
  ⟨fun _ _ n le => Set.union_subset_union_right Z₀ ((good_sharedSubspaces X A k {j}).mono n le),
    fun γ hγ s a ha => Or.imp (hA.left γ hγ a) ((good_sharedSubspaces X A k {j}).eqv γ hγ s a) ha⟩

theorem valid_phi (hA : Adm X S B A₁ k 𝔣 Z₀) (j : ℕ) : (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).Valid :=
  valid_cut left_coef valid_psi hA.cmp (good_Z hA) (good_sharedSubspaces X A k _)

theorem valid_th (hA : Adm X S B A₁ k 𝔣 Z₀) (j : ℕ) : (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).Valid :=
  valid_cut left_coef valid_psi hA.cmp (good_devissageSupportSet hA j) (good_sharedSubspaces X A k _)

variable (X S δ B V A₁ A k) in
abbrev iT (𝔣 : Set (CoordSubspace K N)) (Z₀ : Set (GA K N)) (j : ℕ) :=
  (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).map (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j) id id

variable (X S δ B V A₁ A k) in
abbrev qT (𝔣 : Set (CoordSubspace K N)) (Z₀ : Set (GA K N)) (j : ℕ) :=
  (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).map (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ (j + 1)) id id

theorem al_insert_Iio_succ (l : Set (CoordSubspace K N)) :
    FlagStrata.al X (insert k (Set.Iio (j + 1))) A l = FlagStrata.al X (insert k (Set.Iio j)) A l ∩ FlagStrata.al X {j} A l := by
  ext
  simp only [FlagStrata.al, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_insert_iff, Set.mem_Iio, Nat.lt_add_one_iff_lt_or_eq,
    Set.mem_singleton_iff, or_imp, forall_and, and_assoc]

theorem blockCoefficientSystem_sub {s : List (SubspaceFlagVertex K N)} (sh : ∀ E ∈ 𝔣, Shares s E) :
    (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s = blockCoefficients X S δ B V ⊓ vanish R V Z₀ := if_pos sh

theorem phi_null {s : List (SubspaceFlagVertex K N)} (sh : ∀ E ∈ 𝔣, Shares s E) :
    (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).null s = vanish R V (FlagStrata.al X (insert k (Set.Iio j)) A {E | Shares s E}) := if_pos sh

theorem phi_sub_neg {s : List (SubspaceFlagVertex K N)} (sh : ¬ ∀ E ∈ 𝔣, Shares s E) :
    (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s = ⊥ := if_neg sh

theorem isMap_i : (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).IsMap (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j) id id id := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s _ a m => ?_, fun s _ a _ m => ?_⟩
  · rw [List.map_id]
    by_cases sh : ∀ E ∈ 𝔣, Shares s E
    · rw [sub_pos sh] at m
      rw [id_eq, blockCoefficientSystem_sub sh]
      exact ⟨m.1, fun x hx => m.2 x (Or.inl hx)⟩
    · rw [sub_neg sh, Submodule.mem_bot] at m
      subst m; exact zero_mem _
  · rw [List.map_id]; exact m

theorem isMap_q : (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).IsMap (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ (j + 1)) id id id := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s _ a m => ?_, fun s _ a _ m => ?_⟩
  · rw [List.map_id]; exact m
  · rw [List.map_id]
    simp only [Phi] at m ⊢
    split_ifs at m ⊢ with sh
    · rw [al_insert_Iio_succ]; exact fun x hx => m x hx.1
    · exact m

theorem devissage_shortExact (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A) (hA : Adm X S B A₁ k 𝔣 Z₀) :
    IsSES (iT X S δ B V A₁ A k 𝔣 Z₀ j) (qT X S δ B V A₁ A k 𝔣 Z₀ j) := by
  have i := isMap_i (δ := δ) (V := V) (X := X) (S := S) (B := B) (A₁ := A₁) (A := A) (k := k) (j := j) (𝔣 := 𝔣) (Z₀ := Z₀)
  have q := isMap_q (δ := δ) (V := V) (X := X) (S := S) (B := B) (A₁ := A₁) (A := A) (k := k) (j := j) (𝔣 := 𝔣) (Z₀ := Z₀)
  have u := valid_th (δ := δ) (V := V) (A := A) hA j
  have v := valid_phi (δ := δ) (V := V) (A := A) hA j
  have w := valid_phi (δ := δ) (V := V) (A := A) hA (j + 1)
  have cl (J : Set ℕ) (l : Set (CoordSubspace K N)) : IsClosed (FlagStrata.al X J A l) := by
    simp only [FlagStrata.al, Set.ofPred_forall]
    exact isClosed_biInter fun F _ => isClosed_iInter fun _ => X.isClosed_allows finS sA F
  have st (J : Set ℕ) (l : Set (CoordSubspace K N)) : ∀ a ∈ FlagStrata.al X J A l, ∀ h ∈ StratumShapiroLemma.stab p S B, a * h ∈ FlagStrata.al X J A l :=
    fun a m h hh F g e => StratumShapiroLemma.allows_stab fin sA jA hh (m F g e)
  refine ⟨(i.isHom u v).comm, (q.isHom v w).comm, FlagStrata.inj i u v fun _ _ _ => id, FlagStrata.surj q fun _ _ f m => ⟨f, m, rfl⟩,
    fun x => ⟨fun z => LinearMap.mem_range.1 (Submodule.span_le.2 ?_ ((q.ker v w).le z)), ?_⟩, v.isDifferentialGraded₂.dd⟩
  · rintro _ ⟨s, f, m, z, rfl⟩
    refine FlagStrata.of_range i m fun _ => ?_
    by_cases sh : ∀ E ∈ 𝔣, Shares s E
    · have m' : f ∈ blockCoefficients X S δ B V ⊓ vanish R V Z₀ :=
        (if_pos sh : (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s = _).le m
      have z' : f ∈ vanish R V (FlagStrata.al X (insert k (Set.Iio (j + 1))) A {E | Shares s E}) :=
        (if_pos sh : (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ (j + 1)).null s = _).le z
      obtain ⟨g, hg, gY, gW⟩ := StratumShapiroLemma.split fin (hA.cl.union (cl {j} {E | Shares s E}))
        (cl (insert k (Set.Iio j)) {E | Shares s E})
        (fun a ha h hh => Or.imp (hA.right a · h hh) (st _ _ a · h hh) ha) (st _ _) m'.1
        fun a ha hw => ha.elim (m'.2 a) fun hy => z' a (by rw [al_insert_Iio_succ]; exact ⟨hw, hy⟩)
      refine ⟨g, by rw [sub_pos sh]; exact ⟨hg, gY⟩, ?_⟩
      rw [phi_null sh]
      exact fun a ha => sub_eq_zero.2 (gW a ha)
    · have m' : f ∈ (⊥ : Submodule R (GA K N → V)) := (if_neg sh : (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s = _).le m
      rw [Submodule.mem_bot] at m'
      subst m'
      exact ⟨0, zero_mem _, by simp⟩
  · rintro ⟨x, rfl⟩
    refine Sys.Ch.ind (fun s f m => ?_) (fun a b ha hb => by simp only [map_add, ha, hb, add_zero]) x
    by_cases n : s = []
    · subst n; simp
    have m₁ := i.sub s n f m
    rw [List.map_id, id_eq] at m₁
    rw [i.map_of m, List.map_id, id_eq, q.map_of m₁, List.map_id, id_eq]
    refine Sys.of_null ?_
    by_cases sh : ∀ E ∈ 𝔣, Shares s E
    · rw [sub_pos sh] at m
      rw [phi_null sh]
      intro a ha
      rw [al_insert_Iio_succ] at ha
      exact m.2 a (Or.inr ha.2)
    · rw [sub_neg sh, Submodule.mem_bot] at m
      subst m; exact zero_mem _

variable (N K k j) in
abbrev Mem : Type := {E : CoordSubspace K N // finrank K E = j ∧ (E ≤ EndAndLeviPositions.stp N K k ∨ EndAndLeviPositions.stp N K k ≤ E)}

variable (X S δ B V A₁ A k) in
abbrev BlockSystemPieceAtSubspace (𝔣 : Set (CoordSubspace K N)) (Z₀ : Set (GA K N)) (j : ℕ) (E : CoordSubspace K N) :=
  BlockCoefficientSystem X S δ B V A₁ A k (insert E 𝔣) (Z₀ ∪ allowSet X A E) j

theorem adm_step (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A) (hA : Adm X S B A₁ k 𝔣 Z₀)
    (E : Mem N K k j) : Adm X S B A₁ k (insert E.1 𝔣) (Z₀ ∪ allowSet X A E.1) where
  mem := Set.mem_insert_of_mem _ hA.mem
  cmp := Set.forall_mem_insert.2 ⟨E.2.2, hA.cmp⟩
  cl := hA.cl.union (X.isClosed_allows finS sA E.1)
  le := hA.le.trans Set.subset_union_left
  right a ha h hh := ha.imp (hA.right a · h hh) (StratumShapiroLemma.allows_stab fin sA jA hh ·)
  left γ hγ a ha := ha.imp (hA.left γ hγ a) fun m => (StratumShapiroLemma.allows_move (X := X) A γ E.1 _).1 (by
    rw [hγ E.1 E.2.2, mul_inv_cancel_left]; exact m)

theorem al_singleton_eq_allowSet (E : Mem N K k j) {s : List (SubspaceFlagVertex K N)} (n : s ≠ []) (sh : Shares s E.1) :
    FlagStrata.al X {j} A {G | Shares s G} = allowSet X A E.1 :=
  Set.Subset.antisymm (fun _ m => m E.1 sh E.2.1)
    fun _ m _ g e => StratumShapiroLemma.shares_unique n g sh (Eq.trans e E.2.1.symm) ▸ m

theorem exists_mem (hA : Adm X S B A₁ k 𝔣 Z₀) {s : List (SubspaceFlagVertex K N)} (n : s ≠ []) {f : GA K N → V}
    (m : f ∈ (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s) (f0 : f ≠ 0) : ∃ E : Mem N K k j, Shares s E.1 := by
  by_cases sh : ∀ E ∈ 𝔣, Shares s E
  · rw [sub_pos sh] at m
    by_contra no
    refine f0 (funext fun a => m.2 a (Or.inr fun G g e => (no ⟨⟨G, e, ?_⟩, g⟩).elim))
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil s n
    exact v.chain.total (g v hv) (sh _ hA.mem v hv)
  · rw [sub_neg sh, Submodule.mem_bot] at m
    exact (f0 m).elim

theorem piece_eq (E : Mem N K k j) {s : List (SubspaceFlagVertex K N)} (n : s ≠ []) (sh : Shares s E.1) :
    (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).sub s = (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s ∧
      (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).null s = (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).null s := by
  have e : (∀ G ∈ insert E.1 𝔣, Shares s G) ↔ ∀ G ∈ 𝔣, Shares s G := by simp [sh]
  simp only [Phi, DevissageSystem, Cut, DevissageSupportSet, e, al_singleton_eq_allowSet E n sh, and_self]

theorem isMap_incl (E : Mem N K k j) :
    (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).IsMap (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j) id id id := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun s n a m => ?_, fun s n a m z => ?_⟩ <;> rw [List.map_id] <;> by_cases sh : Shares s E.1
  · exact (piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E n sh).1 ▸ m
  · have m' : a ∈ (⊥ : Submodule R (GA K N → V)) :=
      (if_neg fun h => sh (h _ (Set.mem_insert _ _)) : (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).sub s = _).le m
    rw [Submodule.mem_bot] at m'; subst m'; exact zero_mem _
  · exact (piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E n sh).2 ▸ z
  · have m' : a ∈ (⊥ : Submodule R (GA K N → V)) :=
      (if_neg fun h => sh (h _ (Set.mem_insert _ _)) : (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).sub s = _).le m
    rw [Submodule.mem_bot] at m'; subst m'; exact zero_mem _

variable (X S δ B V A₁ A k) in
def projectionProperty (𝔣 : Set (CoordSubspace K N)) (Z₀ : Set (GA K N)) (j : ℕ) (E : CoordSubspace K N) (s : List (SubspaceFlagVertex K N)) (a : GA K N → V) :
    (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E).Ch :=
  if Shares s E then (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E).of s a else 0

theorem isCo_prc_of_mem (E : Mem N K k j) :
    (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).IsCo (projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1) := by
  have C := (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).isCo_of
  refine ⟨fun a => by simp [projectionProperty], fun s => ?_, fun s a _ z => ?_, fun γ s a ha hb => ?_⟩
  · by_cases sh : Shares s E.1
    · by_cases n : s = []
      · subst n; constructor <;> simp [projectionProperty]
      · rw [show projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1 s = (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).of s from funext fun _ => if_pos sh]
        exact (piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E n sh).1 ▸ C.lin s
    · constructor <;> simp [projectionProperty, sh]
  · by_cases sh : Shares s E.1
    · simp only [projectionProperty, if_pos sh]
      by_cases n : s = []
      · subst n; simp
      · exact Sys.of_null ((piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E n sh).2.symm ▸ z)
    · simp [projectionProperty, sh]
  · have e : Shares (s.map ((DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).act γ)) E.1 ↔ Shares s E.1 :=
      shares_fix (rad_fixAll γ) E.2.2 s
    by_cases sh : Shares s E.1
    · simp only [projectionProperty, if_pos sh, if_pos (e.2 sh)]
      by_cases n : s = []
      · subst n; simp
      · exact C.inv γ s a ((piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E n sh).1.symm ▸ ha)
          ((piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E (by simpa using n) (e.2 sh)).1.symm ▸ hb)
    · simp only [projectionProperty, if_neg sh, if_neg (mt e.1 sh)]

theorem prc_eq_zero_of_not_shares (hA : Adm X S B A₁ k 𝔣 Z₀) (E : Mem N K k j) {s : List (SubspaceFlagVertex K N)} (n : s ≠ []) {a : GA K N → V}
    (ha : a ∈ (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).sub s) (sh : ¬ Shares s E.1) (t : List (SubspaceFlagVertex K N)) (le : t ⊆ s) :
    projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1 t a = 0 := by
  by_cases ht : Shares t E.1
  · simp only [projectionProperty, if_pos ht]
    by_cases a0 : a = 0
    · simp [a0]
    by_cases nt : t = []
    · subst nt; simp
    obtain ⟨G, g⟩ := exists_mem hA n ha a0
    exact (sh (StratumShapiroLemma.shares_unique nt ht (fun v m => g v (le m)) (E.2.1.trans G.2.1.symm) ▸ g)).elim
  · exact if_neg ht

theorem isHom_devissage_proj (hA : Adm X S B A₁ k 𝔣 Z₀) (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A)
    (E : Mem N K k j) :
    IsHom 0 ((DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).desc (projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1)) := by
  have w := valid_phi (δ := δ) (V := V) (A := A) (adm_step fin finS sA jA hA E) j
  refine (isCo_prc_of_mem E).isHom (valid_th hA j) (fun s a ha => ?_) fun s n a ha => ?_
  · by_cases sh : Shares s E.1
    · simp only [projectionProperty, if_pos sh]; exact Sys.of_mem (by simp)
    · simp only [projectionProperty, if_neg sh]; exact zero_mem _
  · by_cases sh : Shares s E.1
    · simp only [projectionProperty, if_pos sh]
      rw [w.d_of ((piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) E n sh).1.symm ▸ ha)]
      exact cob_congr fun t le _ => (if_pos fun v m => sh v (le m)).symm
    · simp only [projectionProperty, if_neg sh, DifferentialGrading.d.map_zero]
      exact (cob_zero (s := s)).symm.trans (cob_congr fun t le _ => (prc_eq_zero_of_not_shares hA E n ha sh t le).symm)

theorem exists_sum (hA : Adm X S B A₁ k 𝔣 Z₀) (x : (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).Ch) :
    ∃ ℰ₀ : Finset (Mem N K k j), ∀ ℰ, ℰ₀ ⊆ ℰ →
      ∑ E ∈ ℰ, (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).map (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j) id id
        ((DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).desc (projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1) x) = x := by
  induction x using Sys.Ch.ind with
  | of s a ha =>
    by_cases n : s = []
    · subst n; exact ⟨∅, by simp⟩
    by_cases a0 : a = 0
    · subst a0; exact ⟨∅, by simp⟩
    obtain ⟨G, g⟩ := exists_mem hA n ha a0
    refine ⟨{G}, fun ℰ le => ?_⟩
    rw [Finset.sum_eq_single_of_mem G (le (Finset.mem_singleton_self G)) fun E _ ne => ?_]
    · rw [(isCo_prc_of_mem G).desc_of ha]
      simp only [projectionProperty, if_pos g]
      rw [(isMap_incl (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) G).map_of ((piece_eq (X := X) (S := S) (δ := δ) (B := B) (V := V) (A₁ := A₁) (A := A) (𝔣 := 𝔣) (Z₀ := Z₀) G n g).1.symm ▸ ha), List.map_id, id_eq]
    · rw [(isCo_prc_of_mem E).desc_of ha, projectionProperty, if_neg fun sh => ne (Subtype.ext (StratumShapiroLemma.shares_unique n sh g (E.2.1.trans G.2.1.symm))),
        map_zero]
  | add x y hx hy =>
    obtain ⟨e₁, h₁⟩ := hx
    obtain ⟨e₂, h₂⟩ := hy
    refine ⟨e₁ ∪ e₂, fun ℰ le => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [h₁ ℰ (Finset.union_subset_left le), h₂ ℰ (Finset.union_subset_right le)]

theorem theta_kills (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A) (hA : Adm X S B A₁ k 𝔣 Z₀)
    (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (hz : (z : GeneralLinearOver K N) ∈ fixAll (EndAndLeviPositions.stp N K k)) (c : R) (a : ℕ)
    (h : ∀ 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ →
      KillsBy (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j) (phiMap X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ j z) c a) :
    KillsBy (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j) ((DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).map (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j)
      ((flatB X (blockCoefficients X S δ B V) A₁ A k).act z) ((flatB X (blockCoefficients X S δ B V) A₁ A k).ρ z)) c a := by
  intro x hx
  have vt := valid_th (δ := δ) (V := V) (A := A) hA j
  obtain ⟨ℰ, hℰ⟩ := exists_sum hA x
  have key : ∀ E : Mem N K k j, ∃ y, DifferentialGrading.d y = (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).map (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j) id id
      (((phiMap X (blockCoefficients X S δ B V) A₁ A k (insert E.1 𝔣) (Z₀ ∪ allowSet X A E.1) j z - c • LinearMap.id :
        Module.End R (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).Ch) ^ a)
          ((DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).desc (projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1) x)) := fun E => by
    have hE := adm_step fin finS sA jA hA E
    obtain ⟨y, hy⟩ := h _ _ hE _ (by rw [(isHom_devissage_proj hA fin finS sA jA E).comm, hx, map_zero])
    exact ⟨_, ((isMap_incl E).isHom (valid_phi hE j) vt).comm y |>.trans (congrArg _ hy)⟩
  choose y hy using key
  refine ⟨∑ E ∈ ℰ, y E, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← hℰ ℰ subset_rfl, map_sum]
  refine Finset.sum_congr rfl fun E _ => (hy E).trans (pow_comm' _ _ _ (fun u => ?_) c a _)
  obtain ⟨_, t⟩ := isMap_z (A₁ := A₁) (𝒮 := blockCoefficients X S δ B V) (W := fun s => FlagStrata.al X (insert k (Set.Iio j)) A {G | Shares s G}) (𝔣 := insert E.1 𝔣)
    left_coef valid_psi (adm_step fin finS sA jA hA E).cmp (good_Z (adm_step fin finS sA jA hA E)) (good_sharedSubspaces X A k _)
    StratumShapiroLemma.valid_flat z hz
  obtain ⟨_, t'⟩ := isMap_z (A₁ := A₁) (𝒮 := blockCoefficients X S δ B V) (W := fun s => FlagStrata.al X (insert k (Set.Iio j)) A {G | Shares s G}) (𝔣 := 𝔣)
    left_coef valid_psi hA.cmp (good_devissageSupportSet hA j) (good_sharedSubspaces X A k _) StratumShapiroLemma.valid_flat z hz
  exact map_id_comm (isMap_incl E) t t' u

theorem homologyBound_devissageSystem (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A) (hA : Adm X S B A₁ k 𝔣 Z₀)
    (L : ℕ) (h : ∀ 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ → HBound (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j) L) :
    HBound (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j) L := by
  intro n hn x xm hx
  have vt := valid_th (δ := δ) (V := V) (A := A) hA j
  obtain ⟨ℰ, hℰ⟩ := exists_sum hA x
  have key : ∀ E : Mem N K k j, ∃ y, DifferentialGrading.d y = (BlockSystemPieceAtSubspace X S δ B V A₁ A k 𝔣 Z₀ j E.1).map (DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j) id id
      ((DevissageSystem X S δ B V A₁ A k 𝔣 Z₀ j).desc (projectionProperty X S δ B V A₁ A k 𝔣 Z₀ j E.1) x) := fun E => by
    have hE := adm_step fin finS sA jA hA E
    have p' := isHom_devissage_proj (δ := δ) (V := V) hA fin finS sA jA E
    obtain ⟨y, hy⟩ := h _ _ hE n hn _ (by simpa using p'.deg xm) (by rw [p'.comm, hx, map_zero])
    exact ⟨_, ((isMap_incl E).isHom (valid_phi hE j) vt).comm y |>.trans (congrArg _ hy)⟩
  choose y hy using key
  exact ⟨∑ E ∈ ℰ, y E, by rw [map_sum, Finset.sum_congr rfl fun E _ => hy E, hℰ ℰ subset_rfl]⟩

theorem kills_all (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A)
    (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (hz : (z : GeneralLinearOver K N) ∈ fixAll (EndAndLeviPositions.stp N K k)) (c : R) (e : ℕ)
    (h : ∀ 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ →
      KillsBy (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ 0) (phiMap X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ 0 z) c e) :
    ∀ (j : ℕ) 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ →
      KillsBy (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j) (phiMap X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ j z) c (2 ^ j * e)
  | 0, 𝔣, Z₀, hA => by simpa using h 𝔣 Z₀ hA
  | j + 1, 𝔣, Z₀, hA => by
    have ih := kills_all fin finS sA jA z hz c e h j
    obtain ⟨_, t₁⟩ := isMap_z (A₁ := A₁) (𝒮 := blockCoefficients X S δ B V) (W := fun s => FlagStrata.al X (insert k (Set.Iio j)) A {G | Shares s G}) (𝔣 := 𝔣)
      left_coef valid_psi hA.cmp (good_devissageSupportSet hA j) (good_sharedSubspaces X A k _) StratumShapiroLemma.valid_flat z hz
    obtain ⟨_, t₂⟩ := isMap_z (A₁ := A₁) (𝒮 := blockCoefficients X S δ B V) (W := fun s => FlagStrata.al X (insert k (Set.Iio j)) A {G | Shares s G}) (𝔣 := 𝔣)
      left_coef valid_psi hA.cmp (good_Z hA) (good_sharedSubspaces X A k _) StratumShapiroLemma.valid_flat z hz
    obtain ⟨_, t₃⟩ := isMap_z (A₁ := A₁) (𝒮 := blockCoefficients X S δ B V) (W := fun s => FlagStrata.al X (insert k (Set.Iio (j + 1))) A {G | Shares s G}) (𝔣 := 𝔣)
      left_coef valid_psi hA.cmp (good_Z hA) (good_sharedSubspaces X A k _) StratumShapiroLemma.valid_flat z hz
    have v := valid_phi (δ := δ) (V := V) (A := A) hA j
    rw [show 2 ^ (j + 1) * e = 2 ^ j * e + 2 ^ j * e by ring]
    exact three_killsBy (devissage_shortExact fin finS sA jA hA) v.isDifferentialGraded₂ _ _ _ (map_id_comm isMap_i t₁ t₂) (map_id_comm isMap_q t₂ t₃)
      (fun y => (Sys.IsMap.isHom t₂ v v).comm y) c _ _ (theta_kills fin finS sA jA hA z hz c _ ih) (ih 𝔣 Z₀ hA)

theorem homologyBound_add (fin : B.V.Finite) (finS : S.Finite) (sA : X.IsSupp S A) (jA : B.Inv X A) (L : ℕ)
    (h : ∀ 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ → HBound (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ 0) L) :
    ∀ (j : ℕ) 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ → HBound (BlockCoefficientSystem X S δ B V A₁ A k 𝔣 Z₀ j) (L + j)
  | 0, 𝔣, Z₀, hA => h 𝔣 Z₀ hA
  | j + 1, 𝔣, Z₀, hA => by
    have ih := homologyBound_add fin finS sA jA L h j
    have u := valid_th (δ := δ) (V := V) (A := A) hA j
    have v := valid_phi (δ := δ) (V := V) (A := A) hA j
    have w := valid_phi (δ := δ) (V := V) (A := A) hA (j + 1)
    exact three_hbound (devissage_shortExact fin finS sA jA hA) u.isDifferentialGraded₂ v.isDifferentialGraded₂ w.isDifferentialGraded₂
      (fun n x hx => by simpa using (isMap_i.isHom u v).deg hx) (fun n x hx => by simpa using (isMap_q.isHom v w).deg hx)
      (L + j) (homologyBound_devissageSystem fin finS sA jA hA _ ih) (ih 𝔣 Z₀ hA)

theorem adm_top (fin : B.V.Finite) (finS : S.Finite) (s₁ : X.IsSupp S A₁) (j₁ : B.Inv X A₁) :
    Adm X S B A₁ k ({EndAndLeviPositions.stp N K k} : Set (CoordSubspace K N)) (allowSet X A₁ (EndAndLeviPositions.stp N K k)) where
  mem := rfl
  cmp := fun E hE => Or.inl (le_of_eq hE)
  cl := X.isClosed_allows finS s₁ _
  le := subset_rfl
  right a ha h hh := StratumShapiroLemma.allows_stab fin s₁ j₁ hh ha
  left γ hγ a ha := (StratumShapiroLemma.allows_move (X := X) A₁ γ _ _).1 (by
    rw [hγ _ (Or.inl le_rfl), mul_inv_cancel_left]; exact ha)

theorem phi_top {W : Type} [AddCommGroup W] [Module R W] (𝒮 : Submodule R (GA K N → W)) :
    Phi X 𝒮 A₁ A k {EndAndLeviPositions.stp N K k} (allowSet X A₁ (EndAndLeviPositions.stp N K k)) (N + 1) = Psi X 𝒮 A₁ A k := by
  have e (s : List (SubspaceFlagVertex K N)) : FlagStrata.al X (insert k (Set.Iio (N + 1))) A {E | Shares s E} = X.alive A s :=
    Set.ext fun a => ⟨fun m F g => m F g (Set.mem_insert_of_mem _ (Nat.lt_succ_of_le (by simpa using Submodule.finrank_le F))),
      fun m F g _ => m F g⟩
  simp only [Phi, Psi, restrictToSubgroup, flatB, Sys.res, Set.mem_singleton_iff, forall_eq, e, allowSet]

end step

end StrataDevissage

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

set_option linter.unusedVariables false in
theorem dev (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R]
    {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {V : Rep.{0} R (GA K M)} (hV : IsSmoothRep V)
    {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A) (j₁ : B.Inv X A₁) (jA : B.Inv X A) (le₁ : A₁ ⊆ A)
    (one : OneKey S B A₁ A) {I₀ : Pos K} {k : ℕ} (hI : I₀ ∈ A \ A₁) (k0 : 0 < k) (kN : k < N)
    (fam : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k)
    (z : par (EndAndLeviPositions.stp N K k)) (hz : (z : GeneralLinearOver K N) ∈ fixAll (EndAndLeviPositions.stp N K k)) (c : R) (e : ℕ)
    (h : ∀ 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ →
      KillsBy (Phi X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ 0) (phiMap X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ 0 z) c e) :
    KillsBy (Psi X (blockCoefficients X S δ B V) A₁ A k) (conjMap (flatB X (blockCoefficients X S δ B V) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z) c
      (2 ^ (N + 1) * e) := by
  have fin : B.V.Finite := hδ.lev.finite.subset (le.trans hδ.lev.wild)
  have H := StrataDevissage.kills_all (δ := δ) (V := V) fin hδ.lev.finite sA jA z hz c e h (N + 1) _ _
    (StrataDevissage.adm_top fin hδ.lev.finite s₁ j₁)
  unfold phiMap StrataDevissage.BlockCoefficientSystem at H
  rw [StrataDevissage.phi_top] at H
  exact H

set_option linter.unusedVariables false in
theorem homologyBound_psi_of_devissage (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R]
    {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (hδ : IsChar p S δ) {V : Rep.{0} R (GA K M)} (hV : IsSmoothRep V)
    {A₁ A : Set (Pos K)} (s₁ : X.IsSupp S A₁) (sA : X.IsSupp S A) (j₁ : B.Inv X A₁) (jA : B.Inv X A) (le₁ : A₁ ⊆ A)
    (one : OneKey S B A₁ A) {I₀ : Pos K} {k : ℕ} (hI : I₀ ∈ A \ A₁) (k0 : 0 < k) (kN : k < N)
    (fam : ∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) (L : ℕ)
    (h : ∀ 𝔣 Z₀, Adm X S B A₁ k 𝔣 Z₀ → HBound (Phi X (blockCoefficients X S δ B V) A₁ A k 𝔣 Z₀ 0) L) :
    HBound (Psi X (blockCoefficients X S δ B V) A₁ A k) (L + (N + 1)) := by
  have fin : B.V.Finite := hδ.lev.finite.subset (le.trans hδ.lev.wild)
  have H := StrataDevissage.homologyBound_add (δ := δ) (V := V) fin hδ.lev.finite sA jA L h (N + 1) _ _
    (StrataDevissage.adm_top fin hδ.lev.finite s₁ j₁)
  unfold StrataDevissage.BlockCoefficientSystem at H
  rw [StrataDevissage.phi_top] at H
  exact H

end ArtinAllFieldsProofs.StrataBlockAnnihilation
