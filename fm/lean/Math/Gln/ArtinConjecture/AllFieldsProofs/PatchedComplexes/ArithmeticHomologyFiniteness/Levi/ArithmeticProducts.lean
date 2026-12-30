import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.NeatArithmeticGroups
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.Extensions
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.FiniteGroups
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.NeatLatticeStabilisers
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon.Norm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section grp
variable {R : Type} [CommRing R] [IsNoetherianRing R]

theorem finHom_of_equiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (h : FinHom R H) : FinHom R G := by
  have hk : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 e.injective
  refine finHom_of_ext e.toMonoidHom e.surjective ?_ h
  rw [hk]
  exact finHom_of_finite

theorem finHom_of_injective {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Injective f)
    (h : FinHom R f.range) : FinHom R G :=
  finHom_of_equiv (MonoidHom.ofInjective hf) h

end grp

def core {G : Type} [Group G] (U : Subgroup G) (T : Set G) : Subgroup G where
  carrier := {z | ∀ t ∈ T, t⁻¹ * z * t ∈ U}
  one_mem' t _ := by simp
  mul_mem' {a b} ha hb t ht := by
    have e : t⁻¹ * (a * b) * t = (t⁻¹ * a * t) * (t⁻¹ * b * t) := by group
    rw [e]; exact U.mul_mem (ha t ht) (hb t ht)
  inv_mem' {a} ha t ht := by
    have e : t⁻¹ * a⁻¹ * t = (t⁻¹ * a * t)⁻¹ := by group
    rw [e]; exact U.inv_mem (ha t ht)

theorem exists_fin_cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {L' U : Subgroup G}
    (c : IsCompact (L' : Set G)) (o : IsOpen (U : Set G)) :
    ∃ T : Set G, T.Finite ∧ T ⊆ L' ∧ ∀ y ∈ L', ∃ t ∈ T, t⁻¹ * y ∈ U := by
  obtain ⟨T, hT⟩ := c.elim_finite_subcover (fun y : L' => (fun z => (y : G)⁻¹ * z) ⁻¹' (U : Set G))
    (fun y => o.preimage (continuous_const.mul continuous_id))
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, by simp⟩)
  refine ⟨(fun y : L' => (y : G)) '' (T : Set L'), T.finite_toSet.image _, ?_, fun y hy => ?_⟩
  · rintro _ ⟨t, -, rfl⟩; exact t.2
  · obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (hT hy)
    exact ⟨t, ⟨t, ht, rfl⟩, h⟩

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
variable {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eq_one_of_conj_mem_cong_of_isOfFinOrder {n : ℕ} {γ : GeneralLinearOver K n} {a : GA K n} (m : a⁻¹ * rat γ * a ∈ cong p K n) (odd : p ≠ 2)
    (o : IsOfFinOrder γ) : γ = 1 := by
  obtain ⟨m0, m0p, hm⟩ := o.exists_pow_eq_one
  have fix : ∀ x : Fin n → K, Matrix.mulVec γ.val x = x := fun x =>
    EpsilonCharacter.mulVec_eq_self_of_pow_mulVec_eq_self (EpsilonCharacter.wild_nonempty p K) odd m (Nat.pos_iff_ne_zero.1 m0p) (by rw [hm]; simp)
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := congrFun (fix (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using this

theorem finHom_arith (X : Side p K) {n : ℕ} (Δ : Subgroup (GeneralLinearOver K n)) {L L' : Subgroup (GA K n)}
    (hL : IsOpen (L : Set (GA K n))) (hL' : IsCompact (L' : Set (GA K n)))
    (lo : L.comap rat ≤ Δ) (up : Δ ≤ L'.comap rat) : FinHom R Δ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set U : Subgroup (GA K n) := L ⊓ cong p K n with hUdef
  have hU : IsOpen (U : Set (GA K n)) := hL.inter Lc.isOpen_cong
  obtain ⟨T, Tf, hTL, hT⟩ := exists_fin_cover hL' hU
  set L1 := core U (insert 1 T) with hyp200
  have hL1U : L1 ≤ U := fun z hz => by simpa using hz 1 (Set.mem_insert _ _)
  have hL1o : IsOpen (L1 : Set (GA K n)) := by
    have e : (L1 : Set (GA K n)) = ⋂ t ∈ insert 1 T, (fun z => t⁻¹ * z * t) ⁻¹' (U : Set (GA K n)) := by
      ext z; simp [L1, core]
    rw [e]
    exact (Tf.insert 1).isOpen_biInter fun t _ => hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hL1c : IsCompact (L1 : Set (GA K n)) :=
    Lc.isCompact_cong.of_isClosed_subset (L1.isClosed_of_isOpen hL1o) fun z hz => (hL1U hz).2
  have neat : ∀ (a : GA K n) (γ : GeneralLinearOver K n), a⁻¹ * rat γ * a ∈ L1 → IsOfFinOrder γ → γ = 1 :=
    fun a γ h o => eq_one_of_conj_mem_cong_of_isOfFinOrder (hL1U h).2 X.odd o
  have normal : ∀ y ∈ L', ∀ z ∈ L1, y * z * y⁻¹ ∈ L1 := by
    intro y hy z hz t ht
    have ht' : t ∈ L' := by
      rcases ht with rfl | ht
      · exact L'.one_mem
      · exact hTL ht
    obtain ⟨s, hs, hsu⟩ := hT (y⁻¹ * t) (L'.mul_mem (L'.inv_mem hy) ht')
    have hzs := hz s (Set.mem_insert_of_mem _ hs)
    have e : t⁻¹ * (y * z * y⁻¹) * t = (s⁻¹ * (y⁻¹ * t))⁻¹ * (s⁻¹ * z * s) * (s⁻¹ * (y⁻¹ * t)) := by group
    rw [e]
    exact U.mul_mem (U.mul_mem (U.inv_mem hsu) hzs) hsu
  have hle : L1.comap rat ≤ Δ := le_trans (Subgroup.comap_mono (le_trans hL1U inf_le_left)) lo
  set Δ1 := (L1.comap rat).subgroupOf Δ with hΔ1
  have nΔ1 : Δ1.Normal := ⟨fun x hx d => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.mem_comap, map_mul, map_inv] at hx ⊢
    exact normal _ (up d.2) _ hx⟩
  let φ : Δ →* L' := (rat.comp Δ.subtype).codRestrict L' fun d => up d.2
  have eΔ1 : Δ1 = (L1.subgroupOf L').comap φ := by
    ext d; simp only [Δ1, φ, Subgroup.mem_subgroupOf, Subgroup.mem_comap]; exact Iff.rfl
  have fin : Finite (Δ ⧸ Δ1) := by
    have : CompactSpace L' := isCompact_iff_compactSpace.1 hL'
    have : Finite (L' ⧸ L1.subgroupOf L') :=
      Subgroup.quotient_finite_of_isOpen _ (hL1o.preimage continuous_subtype_val)
    have : (L1.subgroupOf L').Normal := ⟨fun x hx y => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      simpa using normal _ y.2 _ hx⟩
    let ψ : Δ →* L' ⧸ L1.subgroupOf L' := (QuotientGroup.mk' (L1.subgroupOf L')).comp φ
    have eψ : Δ1 = ψ.ker := by
      rw [eΔ1]; ext d; simp [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    rw [eψ]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  refine finHom_of_ext (QuotientGroup.mk' Δ1) (QuotientGroup.mk'_surjective _) ?_ finHom_of_finite
  rw [QuotientGroup.ker_mk']
  exact finHom_of_equiv (Subgroup.subgroupOfEquivOfLe hle) (finHom_gl X hL1o hL1c neat)

abbrev rationalToAdelicGL₇ (ι : Type) [Fintype ι] [DecidableEq ι] : GL ι K →* GL ι (Af K) :=
  Matrix.GeneralLinearGroup.map (algebraMap K (Af K))

def reindexGL₂ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Type) [CommRing A] : GL ι A ≃* GL (Fin (Fintype.card ι)) A :=
  Units.mapEquiv (Matrix.reindexAlgEquiv A A (Fintype.equivFin ι)).toMulEquiv

theorem continuous_reindexGL₂ (ι : Type) [Fintype ι] [DecidableEq ι] : Continuous (reindexGL₂ ι (Af K)) :=
  Lc.continuous_of_val (f := (reindexGL₂ ι (Af K)).toMonoidHom) (Units.continuous_val.matrix_submatrix _ _)

theorem continuous_reindexGL_symm (ι : Type) [Fintype ι] [DecidableEq ι] : Continuous (reindexGL₂ ι (Af K)).symm :=
  Lc.continuous_of_val (f := (reindexGL₂ ι (Af K)).symm.toMonoidHom) (Units.continuous_val.matrix_submatrix _ _)

theorem rat_reindexGL (ι : Type) [Fintype ι] [DecidableEq ι] (x : GL ι K) :
    rat (reindexGL₂ ι K x) = reindexGL₂ ι (Af K) (rationalToAdelicGL₇ ι x) := rfl

theorem finHom_arith_idx (X : Side p K) {ι : Type} [Fintype ι] [DecidableEq ι] (Δ : Subgroup (GL ι K))
    {L L' : Subgroup (GL ι (Af K))} (hL : IsOpen (L : Set (GL ι (Af K)))) (hL' : IsCompact (L' : Set (GL ι (Af K))))
    (lo : L.comap (rationalToAdelicGL₇ ι) ≤ Δ) (up : Δ ≤ L'.comap (rationalToAdelicGL₇ ι)) : FinHom R Δ := by
  refine finHom_of_equiv (Δ.equivMapOfInjective (reindexGL₂ ι K).toMonoidHom (reindexGL₂ ι K).injective) ?_
  refine finHom_arith X (L := L.comap (reindexGL₂ ι (Af K)).symm.toMonoidHom) (L' := L'.comap (reindexGL₂ ι (Af K)).symm.toMonoidHom) _
    (hL.preimage (continuous_reindexGL_symm ι)) ?_ ?_ ?_
  · have e : ((L'.comap (reindexGL₂ ι (Af K)).symm.toMonoidHom : Subgroup _) : Set (GL (Fin (Fintype.card ι)) (Af K))) =
        (reindexGL₂ ι (Af K)) '' (L' : Set (GL ι (Af K))) := by
      ext y; simp only [Subgroup.coe_comap, Set.mem_preimage, SetLike.mem_coe, MulEquiv.coe_toMonoidHom]
      exact ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [e]; exact hL'.image (continuous_reindexGL₂ ι)
  · intro y hy
    refine ⟨(reindexGL₂ ι K).symm y, lo ?_, by simp⟩
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] at hy ⊢
    have := rat_reindexGL ι ((reindexGL₂ ι K).symm y)
    rw [MulEquiv.apply_symm_apply] at this
    rw [this, MulEquiv.symm_apply_apply] at hy
    exact hy
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    rw [rat_reindexGL, MulEquiv.symm_apply_apply]
    exact up hx

theorem finHom_pi (X : Side p K) {C : Type} [Fintype C] [DecidableEq C] {ι : C → Type} [∀ c, Fintype (ι c)]
    [∀ c, DecidableEq (ι c)] (Δ : Subgroup (∀ c, GL (ι c) K)) (L L' : ∀ c, Subgroup (GL (ι c) (Af K)))
    (hL : ∀ c, IsOpen (L c : Set (GL (ι c) (Af K)))) (hL' : ∀ c, IsCompact (L' c : Set (GL (ι c) (Af K))))
    (lo : ∀ x : ∀ c, GL (ι c) K, (∀ c, rationalToAdelicGL₇ (ι c) (x c) ∈ L c) → x ∈ Δ)
    (up : ∀ x ∈ Δ, ∀ c, rationalToAdelicGL₇ (ι c) (x c) ∈ L' c) : FinHom R Δ := by
  suffices H : ∀ s : Finset C, ∀ Δ : Subgroup (∀ c, GL (ι c) K), (∀ x ∈ Δ, ∀ c ∉ s, x c = 1) →
      (∀ x : ∀ c, GL (ι c) K, (∀ c ∉ s, x c = 1) → (∀ c ∈ s, rationalToAdelicGL₇ (ι c) (x c) ∈ L c) → x ∈ Δ) →
      (∀ x ∈ Δ, ∀ c, rationalToAdelicGL₇ (ι c) (x c) ∈ L' c) → FinHom R Δ from
    H Finset.univ Δ (fun x _ c hc => absurd (Finset.mem_univ c) hc) (fun x _ h => lo x fun c => h c (Finset.mem_univ c)) up
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Δ sup _ _
    have : Subsingleton Δ := ⟨fun x y => Subtype.ext (funext fun c =>
      (sup x x.2 c (Finset.notMem_empty c)).trans (sup y y.2 c (Finset.notMem_empty c)).symm)⟩
    exact finHom_of_finite
  | insert c s hc ih =>
    intro Δ sup lo up
    let π : Δ →* GL (ι c) K := (Pi.evalMonoidHom (fun c => GL (ι c) K) c).comp Δ.subtype
    refine finHom_of_ext π.rangeRestrict π.rangeRestrict_surjective ?_ ?_
    · rw [MonoidHom.ker_rangeRestrict]
      refine finHom_of_equiv (π.ker.equivMapOfInjective Δ.subtype Subtype.val_injective) (ih _ ?_ ?_ ?_)
      · rintro _ ⟨d, hd, rfl⟩ c' hc'
        by_cases e : c' = c
        · subst e; exact MonoidHom.mem_ker.1 hd
        · exact sup d d.2 c' (by simp [e, hc'])
      · intro x hx hl
        have hxc : x c = 1 := hx c hc
        have hxΔ : x ∈ Δ := lo x (fun c' hc' => hx c' fun h => hc' (Finset.mem_insert_of_mem h)) fun c' hc' => by
          rcases Finset.mem_insert.1 hc' with rfl | h
          · rw [hxc, map_one]; exact (L c').one_mem
          · exact hl c' h
        exact ⟨⟨x, hxΔ⟩, MonoidHom.mem_ker.2 hxc, rfl⟩
      · rintro _ ⟨d, -, rfl⟩ c'; exact up d d.2 c'
    · refine finHom_arith_idx X π.range (L := L c) (L' := L' c) (hL c) (hL' c) ?_ ?_
      · intro y hy
        refine ⟨⟨Pi.mulSingle c y, lo _ (fun c' hc' => ?_) (fun c' hc' => ?_)⟩, ?_⟩
        · have : c' ≠ c := fun e => hc' (e ▸ Finset.mem_insert_self c s)
          simp [this]
        · by_cases e : c' = c
          · subst e; simpa using hy
          · simp [e]
        · simp [π]
      · rintro _ ⟨d, rfl⟩; exact up d d.2 c

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
