import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.Extensions
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.InfiniteCyclic
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.FiniteGroups
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

theorem finite_homology_of_mulEquiv {R G H : Type} [CommRing R] [IsNoetherianRing R] [Group G] [Group H]
    (e : G ≃* H) (hG : FinHom R G) : FinHom R H := by
  have : Subsingleton (e.symm.toMonoidHom.ker) := ⟨fun a b => by
    apply Subtype.ext
    have ha : e.symm a.1 = 1 := a.2
    have hb : e.symm b.1 = 1 := b.2
    exact e.symm.injective (ha.trans hb.symm)⟩
  exact finHom_of_ext e.symm.toMonoidHom e.symm.surjective finHom_of_finite hG

theorem finHom_of_subsingleton {R G : Type} [CommRing R] [IsNoetherianRing R] [Group G] [Subsingleton G] :
    FinHom R G := by
  have : Finite G := Finite.of_subsingleton
  exact finHom_of_finite

theorem finHom_zpow {R : Type} [CommRing R] [IsNoetherianRing R] :
    ∀ j : ℕ, FinHom R (Multiplicative (Fin j → ℤ)) := by
  intro j
  induction j with
  | zero => exact finHom_of_subsingleton
  | succ j ih =>
    let f : Multiplicative (Fin (j + 1) → ℤ) →* Multiplicative (Fin j → ℤ) :=
      { toFun := fun x => Multiplicative.ofAdd (Fin.tail (Multiplicative.toAdd x))
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have su : Function.Surjective f := fun y =>
      ⟨Multiplicative.ofAdd (Fin.cons 0 (Multiplicative.toAdd y)), by
        show Multiplicative.ofAdd (Fin.tail (Fin.cons (0 : ℤ) (Multiplicative.toAdd y) : Fin (j+1) → ℤ)) = y
        rw [Fin.tail_cons]; rfl⟩
    have e : f.ker ≃* Multiplicative ℤ :=
      { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x.1 0)
        invFun := fun n => ⟨Multiplicative.ofAdd (Fin.cons (Multiplicative.toAdd n) 0), by
          show Multiplicative.ofAdd (Fin.tail (Fin.cons (Multiplicative.toAdd n) (0 : Fin j → ℤ) : Fin (j+1) → ℤ)) = 1
          rw [Fin.tail_cons]; rfl⟩
        left_inv := fun x => by
          apply Subtype.ext
          have hx : Multiplicative.ofAdd (Fin.tail (Multiplicative.toAdd x.1)) = 1 := x.2
          have ht : Fin.tail (Multiplicative.toAdd x.1) = 0 := by
            have := congrArg Multiplicative.toAdd hx; simpa using this
          show Multiplicative.ofAdd (Fin.cons (Multiplicative.toAdd x.1 0) (0 : Fin j → ℤ)) = x.1
          rw [← ht, Fin.cons_self_tail]; rfl
        right_inv := fun n => by simp
        map_mul' := fun _ _ => rfl }
    exact finHom_of_ext f su (finite_homology_of_mulEquiv e.symm finHom_int) ih

theorem finHom_of_le_fg {R Q : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup Q] [Module.IsTorsionFree ℤ Q]
    (H : Subgroup (Multiplicative Q)) (T : Submodule ℤ Q) (fg : T.FG)
    (le : ∀ q : Q, Multiplicative.ofAdd q ∈ H → q ∈ T) : FinHom R H := by
  let B : Submodule ℤ Q := (Subgroup.toAddSubgroup' H).toIntSubmodule
  have hB : B ≤ T := fun q hq => le q hq
  have : Module.Finite ℤ B := Module.Finite.iff_fg.2 (Submodule.FG.of_le fg hB)
  have : Module.Free ℤ B := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ B
  let e1 : H ≃* Multiplicative B :=
    { toFun := fun x => Multiplicative.ofAdd ⟨Multiplicative.toAdd x.1, x.2⟩
      invFun := fun y => ⟨Multiplicative.ofAdd (Multiplicative.toAdd y).1, (Multiplicative.toAdd y).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let e2 : Multiplicative B ≃* Multiplicative (Fin (Module.finrank ℤ B) → ℤ) :=
    AddEquiv.toMultiplicative b.equivFun.toAddEquiv
  exact finite_homology_of_mulEquiv (e1.trans e2).symm (finHom_zpow _)

end ArtinAllFieldsProofs.NeatLevelResolution

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section filt
variable {F : Type} [Field F] [CharZero F] {n : ℕ}

def filtrationLoweringMatrices (V : ℤ → Submodule F (Fin n → F)) (k : ℤ) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | ∀ i, ∀ x ∈ V i, A.mulVec x ∈ V (i - k)}
  add_mem' := fun {A B} hA hB i x hx => by
    rw [Matrix.add_mulVec]; exact add_mem (hA i x hx) (hB i x hx)
  zero_mem' := fun i x _ => by rw [Matrix.zero_mulVec]; exact zero_mem _
  smul_mem' := fun c A hA i x hx => by
    rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ c (hA i x hx)

theorem isTorsionFree_matrix_quotient (E : Submodule F (Matrix (Fin n) (Fin n) F)) :
    Module.IsTorsionFree ℤ (Matrix (Fin n) (Fin n) F ⧸ E) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [← Int.cast_smul_eq_zsmul F, smul_eq_zero, Int.cast_eq_zero] at h; exact h

theorem finHom_filt {R : Type} [CommRing R] [IsNoetherianRing R]
    (V : ℤ → Submodule F (Fin n → F)) (mono : Monotone V) (bot : ∀ i ≤ 0, V i = ⊥) (r : ℕ) (top : V r = ⊤)
    (M : Submodule ℤ (Matrix (Fin n) (Fin n) F)) (fg : M.FG) :
    ∀ (d k : ℕ), r ≤ k + d → 1 ≤ k → ∀ (G : Type) [Group G] (ι : G →* GL (Fin n) F), Function.Injective ι →
      (∀ g, ((ι g : Matrix (Fin n) (Fin n) F) - 1) ∈ filtrationLoweringMatrices V k) →
      (∀ g, ((ι g : Matrix (Fin n) (Fin n) F) - 1) ∈ M) → FinHom R G := by
  intro d
  induction d with
  | zero =>
    intro k hk _ G _ ι inj lev _
    have one : ∀ g, ι g = 1 := fun g => by
      apply Units.ext
      have hz : ((ι g : Matrix (Fin n) (Fin n) F) - 1) = 0 := by
        have h0 : Matrix.toLin' ((ι g : Matrix (Fin n) (Fin n) F) - 1) = 0 := LinearMap.ext fun x => by
          rw [Matrix.toLin'_apply, LinearMap.zero_apply]
          have hx := lev g r x (by rw [top]; exact Submodule.mem_top)
          rw [bot _ (by omega)] at hx
          exact (Submodule.mem_bot F).1 hx
        exact (LinearEquiv.map_eq_zero_iff _).1 h0
      rw [sub_eq_zero] at hz
      simpa using hz
    have : Subsingleton G := ⟨fun a b => inj ((one a).trans (one b).symm)⟩
    exact finHom_of_subsingleton
  | succ d ih =>
    intro k hk k1 G _ ι inj lev bd
    by_cases hk' : r ≤ k + d
    · exact ih k hk' k1 G ι inj lev bd
    · let E := filtrationLoweringMatrices V ((k : ℤ) + 1)
      have := isTorsionFree_matrix_quotient E
      have mul_mem : ∀ g h : G,
          ((ι g : Matrix (Fin n) (Fin n) F) - 1) * ((ι h : Matrix (Fin n) (Fin n) F) - 1) ∈ E := by
        intro g h i x hx
        rw [← Matrix.mulVec_mulVec]
        have h1 := lev h i x hx
        have h2 := lev g _ _ h1
        exact mono (show i - (k : ℤ) - k ≤ i - ((k : ℤ) + 1) by omega) h2
      let φ : G →* Multiplicative (Matrix (Fin n) (Fin n) F ⧸ E) :=
        { toFun := fun g => Multiplicative.ofAdd (Submodule.Quotient.mk ((ι g : Matrix (Fin n) (Fin n) F) - 1))
          map_one' := by simp
          map_mul' := fun g h => by
            show Multiplicative.ofAdd (Submodule.Quotient.mk _) =
              Multiplicative.ofAdd (Submodule.Quotient.mk _ + Submodule.Quotient.mk _)
            congr 1
            rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, map_mul, Units.val_mul]
            convert mul_mem g h using 1
            noncomm_ring }
      have ker : ∀ g, φ g = 1 ↔ ((ι g : Matrix (Fin n) (Fin n) F) - 1) ∈ E := fun g => by
        show Multiplicative.ofAdd _ = 1 ↔ _
        rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
      refine finHom_of_ext φ.rangeRestrict φ.rangeRestrict_surjective ?_ ?_
      · rw [MonoidHom.ker_rangeRestrict]
        refine ih (k + 1) (by omega) (by omega) φ.ker (ι.comp φ.ker.subtype) (inj.comp Subtype.val_injective) ?_
          (fun g => bd g.1)
        intro g
        have h := (ker g.1).1 g.2
        show ((ι g.1 : Matrix (Fin n) (Fin n) F) - 1) ∈ filtrationLoweringMatrices V ((k + 1 : ℕ) : ℤ)
        rw [Nat.cast_add, Nat.cast_one]
        exact h
      · refine finHom_of_le_fg φ.range (M.map (E.mkQ.toAddMonoidHom.toIntLinearMap)) (fg.map _) ?_
        rintro q ⟨g, hg⟩
        refine ⟨(ι g : Matrix (Fin n) (Fin n) F) - 1, bd g, ?_⟩
        have h := congrArg Multiplicative.toAdd hg
        exact h

end filt

end ArtinAllFieldsProofs.NeatLevelResolution

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section flag
variable {K : Type} [Field K] {N : ℕ}

def flagFiltration (σ : Set (CoordSubspace K N)) (i : ℤ) : CoordSubspace K N :=
  ⨆ F ∈ insert ⊤ σ, ⨆ (_ : (Module.finrank K F : ℤ) ≤ i), F

theorem flagFiltration_mono (σ : Set (CoordSubspace K N)) : Monotone (flagFiltration σ) := fun _ _ hij =>
  iSup₂_mono fun _ _ => iSup_mono' fun h => ⟨h.trans hij, le_rfl⟩

theorem flagFiltration_bot (σ : Set (CoordSubspace K N)) (i : ℤ) (hi : i ≤ 0) : flagFiltration σ i = ⊥ :=
  eq_bot_iff.2 <| iSup₂_le fun _ _ => iSup_le fun h => (Submodule.finrank_eq_zero.1 (by omega)).le

theorem flagFiltration_top (σ : Set (CoordSubspace K N)) : flagFiltration σ (N : ℕ) = ⊤ :=
  eq_top_iff.2 <| le_iSup₂_of_le ⊤ (Set.mem_insert _ _) (le_iSup_of_le (by simp) le_rfl)

theorem flagFiltration_low [CharZero K] (σ : Set (CoordSubspace K N)) {γ : GeneralLinearOver K N} (hγ : γ ∈ flagUnipotentRadical σ) :
    ((γ : Matrix (Fin N) (Fin N) K) - 1) ∈ filtrationLoweringMatrices (flagFiltration σ) ((1 : ℕ) : ℤ) := by
  have hγ' : γ ∈ flagStabilizer σ ∧ ∀ F ∈ insert ⊤ σ, ∀ x ∈ F,
      (γ : Matrix (Fin N) (Fin N) K).mulVec x - x ∈ below σ F := hγ
  intro i x hx
  have key : flagFiltration σ i ≤ (flagFiltration σ (i - ((1 : ℕ) : ℤ))).comap (Matrix.toLin' ((γ : Matrix (Fin N) (Fin N) K) - 1)) := by
    refine iSup₂_le fun F hF => iSup_le fun hle => ?_
    intro y hy
    rw [Submodule.mem_comap, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    have h1 := hγ'.2 F hF y hy
    refine (show below σ F ≤ flagFiltration σ (i - ((1 : ℕ) : ℤ)) from ?_) h1
    refine iSup₂_le fun F' hF' => iSup_le fun lt => ?_
    refine le_iSup₂_of_le F' (Set.mem_insert_of_mem _ hF') (le_iSup_of_le ?_ le_rfl)
    have := Submodule.finrank_lt_finrank_of_lt lt
    push_cast
    omega
  have := key hx
  rwa [Submodule.mem_comap, Matrix.toLin'_apply] at this

end flag

section bound
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
open ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

def hasIntegralMultiple (m : ℕ) (A : Matrix (Fin N) (Fin N) (Af K)) : Prop := ∀ i j, (m : Af K) * A i j ∈ integralFiniteAdeles₈ K

theorem hasIntegralMultiple_of_compact {C : Set (GA K N)} (hC : IsCompact C) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ a ∈ C, hasIntegralMultiple m (a : Matrix (Fin N) (Fin N) (Af K)) := by
  let f : GA K N → (Fin N × Fin N → Af K) := fun a ij => (a : Matrix (Fin N) (Fin N) (Af K)) ij.1 ij.2
  have cf : Continuous f := continuous_pi fun ij => Units.continuous_val.matrix_elem ij.1 ij.2
  have U0 : (Set.univ.pi fun _ : Fin N × Fin N => (integralFiniteAdeles₈ K : Set (Af K))) ∈ nhds (0 : Fin N × Fin N → Af K) :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_integral_finiteAdeles₂).mem_nhds fun ij _ => (integralFiniteAdeles₈ K).zero_mem
  obtain ⟨m, hm, hS⟩ := absorb (hC.image cf) U0
  refine ⟨m, hm, fun a ha i j => ?_⟩
  have := hS (f a) ⟨a, ha, rfl⟩ (i, j) (Set.mem_univ _)
  simpa [f, nsmul_eq_mul] using this

theorem hasIntegralMultiple_mul {m m' : ℕ} {A B : Matrix (Fin N) (Fin N) (Af K)} (hA : hasIntegralMultiple m A) (hB : hasIntegralMultiple m' B) :
    hasIntegralMultiple (m * m') (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Subring.sum_mem _ fun k _ => ?_
  have e : ((m * m' : ℕ) : Af K) * (A i k * B k j) = ((m : Af K) * A i k) * ((m' : Af K) * B k j) := by
    push_cast; ring
  rw [e]; exact Subring.mul_mem _ (hA i k) (hB k j)

theorem hasIntegralMultiple_mono {m : ℕ} (m' : ℕ) {A : Matrix (Fin N) (Fin N) (Af K)} (hA : hasIntegralMultiple m A) : hasIntegralMultiple (m' * m) A := by
  intro i j
  have e : ((m' * m : ℕ) : Af K) * A i j = (m' : Af K) * ((m : Af K) * A i j) := by push_cast; ring
  rw [e]; exact Subring.mul_mem _ (natCast_mem (integralFiniteAdeles₈ K) m') (hA i j)

theorem idem_mem_ints₂ (P : Set (Pl K)) : idem P ∈ integralFiniteAdeles₈ K := by
  show ∀ w, val w (idem P) ≤ 1
  intro w
  rw [val_eq, ev_idem]
  split_ifs <;> simp

theorem idem_add_idem_compl (P : Set (Pl K)) : idem P + idem Pᶜ = 1 :=
  ev_ext fun w => by
    rw [map_add, ev_idem, ev_idem, map_one]
    by_cases h : w ∈ P <;> simp [h]

theorem idem_mul_self₂ (P : Set (Pl K)) : idem P * idem P = idem P :=
  ev_ext fun w => by
    rw [map_mul, ev_idem]
    by_cases h : w ∈ P <;> simp [h]

theorem idem_mul_idem_compl (P : Set (Pl K)) : idem P * idem Pᶜ = 0 :=
  ev_ext fun w => by
    rw [map_mul, ev_idem, ev_idem, map_zero]
    by_cases h : w ∈ P <;> simp [h]

end bound

end ArtinAllFieldsProofs.NeatLevelResolution

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section bound2
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
open ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

theorem coe_part_eq_idem_smul (T : Set (Pl K)) (a : GA K N) :
    ((part T a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) = idem T • (a : Matrix (Fin N) (Fin N) (Af K)) + idem Tᶜ • 1 := rfl

theorem emb_apply_eq_idem (X : Side p K) (γ : GeneralLinearOver K N) (i j : Fin N) :
    ((X.emb γ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) i j =
      idem X.P * algebraMap K (Af K) (((γ⁻¹ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K) j i) +
        idem X.Pᶜ * algebraMap K (Af K) ((γ : Matrix (Fin N) (Fin N) K) i j) := by
  have e : ((X.emb γ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) =
      idem X.P • Matrix.transpose (((rat γ)⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) +
        idem X.Pᶜ • ((rat γ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := rfl
  rw [e, ← map_inv]
  rfl

theorem exists_integer_eq_mul_entry (X : Side p K) {D : ℕ} {γ : GeneralLinearOver K N}
    (h1 : hasIntegralMultiple D ((X.emb γ : GA K N) : Matrix (Fin N) (Fin N) (Af K)))
    (h2 : hasIntegralMultiple D ((X.emb γ⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K))) (i j : Fin N) :
    ∃ a : NumberField.RingOfIntegers K, (a : K) = D * (γ : Matrix (Fin N) (Fin N) K) i j := by
  apply of_alg_mem
  have E1 := emb_apply_eq_idem X γ i j
  have E2 := emb_apply_eq_idem X γ⁻¹ j i
  rw [inv_inv] at E2
  set x := algebraMap K (Af K) ((γ : Matrix (Fin N) (Fin N) K) i j)
  set y := algebraMap K (Af K) (((γ⁻¹ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K) j i)
  have hee := idem_mul_self₂ (K := K) X.P
  have hff := idem_mul_self₂ (K := K) X.Pᶜ
  have hef := idem_mul_idem_compl (K := K) X.P
  have he1 := idem_add_idem_compl (K := K) X.P
  have key : algebraMap K (Af K) (D * (γ : Matrix (Fin N) (Fin N) K) i j) =
      idem X.P * ((D : Af K) * ((X.emb γ⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) j i) +
        idem X.Pᶜ * ((D : Af K) * ((X.emb γ : GA K N) : Matrix (Fin N) (Fin N) (Af K)) i j) := by
    rw [E1, E2, map_mul, map_natCast]
    linear_combination (-((D : Af K) * x)) * hee + (-((D : Af K) * x)) * hff + (-(2 * (D : Af K) * y)) * hef +
      (-((D : Af K) * x)) * he1
  rw [key]
  exact Subring.add_mem _ (Subring.mul_mem _ (idem_mem_ints₂ _) (h2 j i))
    (Subring.mul_mem _ (idem_mem_ints₂ _) (h1 i j))

end bound2

end ArtinAllFieldsProofs.NeatLevelResolution

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section bound3
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
open ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

theorem bound_lvl (X : Side p K) {S : Set (Pl K)} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J)
    (H : Subgroup (GeneralLinearOver K N)) (g : GA K N) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ x : lvl X S J H g,
      hasIntegralMultiple m ((X.emb ((x : H) : GeneralLinearOver K N) : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := by
  obtain ⟨m1, hm1, b1⟩ := hasIntegralMultiple_of_compact h.compact
  obtain ⟨mg, hmg, bg⟩ := hasIntegralMultiple_of_compact (isCompact_singleton (x := g))
  obtain ⟨mg', hmg', bg'⟩ := hasIntegralMultiple_of_compact (isCompact_singleton (x := g⁻¹))
  refine ⟨mg * m1 * mg', mul_ne_zero (mul_ne_zero hmg hm1) hmg', fun x => ?_⟩
  obtain ⟨h1, h2⟩ := x.2
  set a := conjEmb X H g x.1 with ha
  change part S a ∈ J at h1
  change part Sᶜ a ∈ (cong p K N).map (part Sᶜ) at h2
  obtain ⟨c, hc, hca⟩ := Subgroup.mem_map.1 h2
  obtain ⟨c', -, rfl⟩ := Subgroup.mem_map.1 hc
  have hP1 : hasIntegralMultiple m1 ((part S a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := b1 _ h1
  have hP2 : hasIntegralMultiple m1 ((part Sᶜ a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := by
    have h0 : hasIntegralMultiple 1 ((part Sᶜ a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) := by
      rw [← hca, coe_part_eq_idem_smul]
      intro i j
      rw [Nat.cast_one, one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      refine Subring.add_mem _ (Subring.mul_mem _ (idem_mem_ints₂ _) ?_) (Subring.mul_mem _ (idem_mem_ints₂ _) ?_)
      · exact ((c' : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ K)) i j).2
      · rw [Matrix.one_apply]; split_ifs
        · exact (integralFiniteAdeles₈ K).one_mem
        · exact (integralFiniteAdeles₈ K).zero_mem
    simpa using hasIntegralMultiple_mono m1 h0
  have hone : hasIntegralMultiple m1 (1 : Matrix (Fin N) (Fin N) (Af K)) := by
    intro i j
    rw [Matrix.one_apply]; split_ifs
    · rw [mul_one]; exact natCast_mem (integralFiniteAdeles₈ K) m1
    · rw [mul_zero]; exact (integralFiniteAdeles₈ K).zero_mem
  have hsum : (a : Matrix (Fin N) (Fin N) (Af K)) =
      ((part S a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) + ((part Sᶜ a : GA K N) : Matrix (Fin N) (Fin N) (Af K)) - 1 := by
    rw [coe_part_eq_idem_smul, coe_part_eq_idem_smul, compl_compl]
    have e := idem_add_idem_compl (K := K) S
    have e' : idem Sᶜ + idem S = 1 := by rw [add_comm]; exact e
    calc (a : Matrix (Fin N) (Fin N) (Af K))
        = (idem S + idem Sᶜ) • (a : Matrix (Fin N) (Fin N) (Af K)) + (idem Sᶜ + idem S) • 1 - 1 := by
          rw [e, e', one_smul, one_smul, add_sub_cancel_right]
      _ = _ := by rw [add_smul, add_smul]; abel
  have ha' : hasIntegralMultiple m1 (a : Matrix (Fin N) (Fin N) (Af K)) := by
    rw [hsum]
    intro i j
    rw [Matrix.sub_apply, Matrix.add_apply, mul_sub, mul_add]
    exact Subring.sub_mem _ (Subring.add_mem _ (hP1 i j) (hP2 i j)) (hone i j)
  have he : (X.emb ((x : H) : GeneralLinearOver K N) : GA K N) = g * a * g⁻¹ := by
    rw [ha]
    show X.emb ((x : H) : GeneralLinearOver K N) = g * (g⁻¹ * X.emb ((x : H) : GeneralLinearOver K N) * g⁻¹⁻¹) * g⁻¹
    group
  rw [he, Units.val_mul, Units.val_mul]
  exact hasIntegralMultiple_mul (hasIntegralMultiple_mul (bg g rfl) ha') (bg' g⁻¹ rfl)

end bound3

end ArtinAllFieldsProofs.NeatLevelResolution
