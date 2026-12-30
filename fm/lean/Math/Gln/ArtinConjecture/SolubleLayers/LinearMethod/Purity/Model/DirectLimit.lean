import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Eigenvectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Filter Topology
open Blk (Weil weil gal weilToGalois recip H Conj ofChar)
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] {F F' : PField p} [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] F']
  {s t : Weil p} {δ : Fˣ →ₜ* Cˣ} {δ' : F'ˣ →ₜ* Cˣ}

open scoped commutatorElement in
theorem exists_char (f : weil F →* Cˣ) (c : Continuous f) : ∃ δ : Fˣ →ₜ* Cˣ, ∀ w, δ (recip w) = f w := by
  let i : Blk.inertia F →* weil F := Subgroup.inclusion inf_le_left
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let A := (f.comp i).ker.map (weilToGalois.toMonoidHom.comp i)
  have cl : IsClosed (A : Set F.fixingSubgroup) := (((isClosed_singleton (x := 1)).preimage (c.comp ci)).isCompact.image (weilToGalois.continuous.comp ci)).isClosed
  have le : (commutator F.fixingSubgroup).topologicalClosure ≤ A := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a _ b _ =>
    Blk.denseRange_weilToGalois.induction_on₂ (p := fun a b => a * b * a⁻¹ * b⁻¹ ∈ A) (cl.preimage (by fun_prop))
      (fun a b => ⟨⟨_, (a * b * a⁻¹ * b⁻¹).2, by simp⟩, show f (a * b * a⁻¹ * b⁻¹) = 1 by simp, rfl⟩) a b) cl
  have k : (recip (K := F)).toMonoidHom.ker ≤ f.ker := fun w h => by
    obtain ⟨a, z, e⟩ := le ((QuotientGroup.eq_one_iff _).1 (((Blk.recip_eq_iff w 1).1 h).symm.trans (map_one _)))
    exact (Subtype.ext (Blk.gal_injective (congrArg Subtype.val e)) : i a = w) ▸ z
  obtain ⟨g, e⟩ : ∃ g : Fˣ →* Cˣ, ∀ w, g (recip w) = f w :=
    ⟨_, MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv Blk.recip_surjective) ⟨f, k⟩⟩
  exact ⟨⟨g, (Blk.isOpenMap_recip.isQuotientMap recip.continuous Blk.recip_surjective).continuous_iff.2 (c.congr fun w => (e w).symm)⟩, e⟩

open Classical in
def weilCharacter (δ : Fˣ →ₜ* Cˣ) (w : Weil p) : Cˣ := if h : w ∈ weil F then δ (recip ⟨w, h⟩) else 1

theorem apply_recip_eq_weilCharacter {F : PField p} (δ : Fˣ →ₜ* Cˣ) (w : weil F) : δ (recip w) = weilCharacter δ w := by rw [weilCharacter, dif_pos w.2]

theorem isChar_weilCharacter (δ : Fˣ →ₜ* Cˣ) : IsChar (weil F) (weilCharacter δ) := fun a ha b hb =>
  by rw [← apply_recip_eq_weilCharacter δ ⟨a, ha⟩, ← apply_recip_eq_weilCharacter δ ⟨b, hb⟩, ← map_mul, ← map_mul, apply_recip_eq_weilCharacter, Subgroup.coe_mul]

theorem conj_iff : Conj s (ofChar δ) (ofChar δ') ↔ ∀ w ∈ weil F', s⁻¹ * w * s ∈ weil F ∧ weilCharacter δ (s⁻¹ * w * s) = weilCharacter δ' w :=
  ⟨fun h w m => ⟨h.1 ⟨w, m⟩, Units.ext (by simpa [apply_recip_eq_weilCharacter] using congrFun₂ (h.2 ⟨w, m⟩) () ())⟩,
    fun h => ⟨fun w => (h w w.2).1, fun w => by ext; simp [apply_recip_eq_weilCharacter, (h w w.2).2]⟩⟩

theorem exists_conj (δ : Fˣ →ₜ* Cˣ) (h : ∀ w ∈ weil F', s⁻¹ * w * s ∈ weil F) : ∃ δ' : F'ˣ →ₜ* Cˣ, Conj s (ofChar δ) (ofChar δ') :=
  (exists_char ((δ.comp recip).toMonoidHom.comp (.mk' (fun w : weil F' => ⟨_, h w w.2⟩) fun _ _ => by simp [mul_assoc]))
    ((δ.comp recip).continuous.comp (Continuous.subtype_mk (by fun_prop) _))).imp fun _ e =>
      ⟨fun w => h w w.2, fun w => Matrix.ext fun _ _ => congrArg Units.val (e w).symm⟩

variable (p) in
abbrev FiniteGaloisPadicField : Type := FiniteGaloisIntermediateField ℚ_[p] (PadicAlgCl p)

theorem FiniteGaloisPadicField.normal (M : FiniteGaloisPadicField p) : M.1.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance

theorem FiniteGaloisPadicField.small {U : Subgroup (PadicAbsoluteGaloisGroup₂ p)} (o : IsOpen (U : Set (PadicAbsoluteGaloisGroup₂ p))) : ∀ᶠ M : FiniteGaloisPadicField p in atTop, M.1.fixingSubgroup ≤ U := by
  obtain ⟨M, h⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 (o.mem_nhds U.one_mem)
  exact (eventually_ge_atTop M).mono fun _ l _ m => h (IntermediateField.fixingSubgroup_le l m)

variable (F) in
theorem FiniteGaloisPadicField.conj : ∀ᶠ M : FiniteGaloisPadicField p in atTop, ∀ s, ∀ w ∈ weil M.1, s⁻¹ * w * s ∈ weil F :=
  (FiniteGaloisPadicField.small F.fixingSubgroup_isOpen).mono fun M l s _ m => l (M.normal.conj_mem' _ m (gal s))

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

variable (p C) in
structure Univ₀ where
  V : Type
  [add : AddCommGroup V]
  [mod : Module C V]
  ρ : Representation C (Weil p) V
  inc : ∀ {F : PField p} [FiniteDimensional ℚ_[p] F] (δ : Fˣ →ₜ* Cˣ), H δ →ₗ[C] V
  inj : ∀ {F : PField p} [FiniteDimensional ℚ_[p] F] (δ : Fˣ →ₜ* Cˣ) x, inc δ x = 0 → x = 0
  pull : ∀ {F F' : PField p} [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] F'] {δ : Fˣ →ₜ* Cˣ} {δ' : F'ˣ →ₜ* Cˣ} {s}
    (h : Conj s (ofChar δ) (ofChar δ')) x, ρ s (inc δ x) = inc δ' (h.pull x)

attribute [instance] Univ₀.add Univ₀.mod

variable (p C) in
structure Univ extends Univ₀ p C where
  span : ∀ v, ∀ᶠ M : FiniteGaloisPadicField p in atTop, v ∈ ⨆ δ : M.1ˣ →ₜ* Cˣ, LinearMap.range (inc δ)

instance : Nonempty (Univ₀ p C) := by
  classical
  let X := Weil p → ∀ a : Σ M : FiniteGaloisPadicField p, M.1ˣ →ₜ* Cˣ, H a.2
  let R : Submodule C X :=
    { carrier := {f | ∀ᶠ M in atTop, ∀ s δ, f s ⟨M, δ⟩ = 0}
      zero_mem' := .of_forall fun _ _ _ => rfl
      add_mem' := fun a b => (Eventually.and a b).mono fun _ h s δ => (congrArg₂ (· + ·) (h.1 s δ) (h.2 s δ)).trans (add_zero 0)
      smul_mem' := fun t _ a => Eventually.mono a fun _ h s δ => (congrArg (t • ·) (h s δ)).trans (smul_zero t) }
  let ρ : Representation C (Weil p) X := ⟨⟨fun t => LinearMap.funLeft C _ (· * t), by simp; rfl⟩, fun a b => by simp only [← mul_assoc]; rfl⟩
  let i {F : PField p} (δ : Fˣ →ₜ* Cˣ) : H δ →ₗ[C] X := .pi fun s => .pi fun a => if h : Conj s (ofChar δ) (ofChar a.2) then h.pull else 0
  have hi {F : PField p} (δ : Fˣ →ₜ* Cˣ) (x s M η) : i δ x s ⟨M, η⟩ = (if h : Conj s (ofChar δ) (ofChar η) then h.pull else 0) x := rfl
  refine ⟨⟨X ⧸ R, ρ.quotient R fun t f h => Eventually.mono h fun _ h s => h _, fun δ => R.mkQ ∘ₗ i δ, fun {F} _ δ x z => ?_,
    fun {F F'} _ _ δ δ' t h x => (Submodule.Quotient.eq R).2 ((FiniteGaloisPadicField.conj F').mono fun M l s η => sub_eq_zero.2 ?_)⟩⟩
  · obtain ⟨M, l, z⟩ := ((FiniteGaloisPadicField.conj F).and ((Submodule.Quotient.mk_eq_zero R).1 z)).exists
    obtain ⟨η, h⟩ := exists_conj δ (l 1)
    exact (map_eq_zero_iff _ h.pull_injective).1 (by simpa only [hi, dif_pos h] using z 1 η)
  · have : Conj (s * t) (ofChar δ) (ofChar η) ↔ Conj s (ofChar δ') (ofChar η) := by
      simp only [conj_iff] at h ⊢
      refine forall₂_congr fun w m => ?_
      rw [show (s * t)⁻¹ * w * (s * t) = t⁻¹ * (s⁻¹ * w * s) * t by group]
      simp only [h _ (l s w m), l s w m]
    show i δ x (s * t) ⟨M, η⟩ = i δ' _ s ⟨M, η⟩
    by_cases k : Conj s (ofChar δ') (ofChar η)
    · rw [hi, hi, dif_pos k, dif_pos (this.2 k), k.pull_pull h (this.2 k) rfl]
    · rw [hi, hi, dif_neg k, dif_neg (mt this.1 k)]; rfl

instance : Nonempty (Univ p C) := by
  obtain ⟨U⟩ : Nonempty (Univ₀ p C) := inferInstance
  let A (M : FiniteGaloisPadicField p) := ⨆ δ : M.1ˣ →ₜ* Cˣ, LinearMap.range (U.inc δ)
  let R : Submodule C U.V :=
    { carrier := {v | ∀ᶠ M in atTop, v ∈ A M}
      zero_mem' := .of_forall fun _ => zero_mem _
      add_mem' := fun a b => (Eventually.and a b).mono fun _ h => add_mem h.1 h.2
      smul_mem' := fun t _ a => Eventually.mono a fun _ => Submodule.smul_mem _ t }
  have m {F : PField p} [FiniteDimensional ℚ_[p] F] (δ : Fˣ →ₜ* Cˣ) (s x) : U.ρ s (U.inc δ x) ∈ R :=
    (FiniteGaloisPadicField.conj F).mono fun M l => let ⟨η, h⟩ := exists_conj δ (l s); Submodule.mem_iSup_of_mem η ⟨_, (U.pull h x).symm⟩
  refine ⟨⟨R, U.ρ.subrepresentation R fun s v h => ?_, fun δ => (U.inc δ).codRestrict R fun x => by simpa using m δ 1 x,
    fun δ x z => U.inj δ x (congrArg Subtype.val z), fun h x => Subtype.ext (U.pull h x)⟩, fun v => Eventually.mono v.2 fun M h => ?_⟩
  · obtain ⟨M, h⟩ := Eventually.exists h
    exact (iSup_le (by rintro δ _ ⟨x, rfl⟩; exact m δ s x) : A M ≤ R.comap (U.ρ s)) h
  · refine (Submodule.comap_map_eq_of_injective R.injective_subtype _).le ?_
    simp only [Submodule.map_iSup, ← LinearMap.range_comp]
    exact h

namespace Univ
variable (U : Univ p C)

theorem inc_mem (x) : U.inc δ x ∈ eig U.ρ (weil F) (weilCharacter δ) := fun w m => by
  have h : Conj w (ofChar δ) (ofChar δ) := conj_iff.2 fun a k => ⟨mul_mem (mul_mem (inv_mem m) k) m, by simpa using (isChar_weilCharacter δ).conj (inv_mem m) k⟩
  rw [U.pull h, ← map_smul, ← apply_recip_eq_weilCharacter δ ⟨w, m⟩, Conj.pull_self (w := ⟨w, m⟩) h]

theorem exists_inc {v} (e : v ∈ eig U.ρ (weil F) (weilCharacter δ)) : ∃ x, U.inc δ x = v := by
  obtain ⟨M, l, m⟩ := ((FiniteGaloisPadicField.conj F).and (U.span v)).exists
  obtain ⟨η, h⟩ := exists_conj δ (l 1)
  have r : ∀ w ∈ weil M.1, w ∈ weil F ∧ weilCharacter δ w = weilCharacter η w := by simpa using conj_iff.1 h
  have le (θ : M.1ˣ →ₜ* Cˣ) : LinearMap.range (U.inc θ) ≤ LinearMap.range (U.inc η) ⊔ other U.ρ (weil M.1) (weilCharacter η) := by
    by_cases! n : ∃ w ∈ weil M.1, weilCharacter θ w ≠ weilCharacter η w
    · rintro _ ⟨x, rfl⟩; exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨_, n⟩ (U.inc_mem x))
    obtain rfl : θ = η := DFunLike.ext _ _ (Blk.recip_surjective.forall.2 fun w => by simpa only [apply_recip_eq_weilCharacter] using n w w.2)
    exact le_sup_left
  obtain ⟨_, ⟨x, rfl⟩, b, hb, k⟩ := Submodule.mem_sup.1 (iSup_le le m)
  have : v ∈ eig U.ρ (weil M.1) (weilCharacter η) := fun w m => (r w m).2 ▸ e w (r w m).1
  obtain rfl := Submodule.disjoint_def.1 disjoint_other b ((Submodule.add_mem_iff_right _ (U.inc_mem x)).1 (k ▸ this)) hb
  rw [add_zero] at k; subst k
  have g (w : weil F) : Conj w.1 (ofChar η) (ofChar η) := conj_iff.2 fun a m =>
    have n : w.1⁻¹ * a * w ∈ weil M.1 := M.normal.conj_mem' _ m (gal w.1)
    ⟨n, by rw [← (r _ n).2, ← (r _ m).2]; simpa using (isChar_weilCharacter δ).conj w⁻¹.2 (r _ m).1⟩
  obtain ⟨y, rfl⟩ := (h.mem_range_iff g x).2 fun w => sub_eq_zero.1 (U.inj η _ (by rw [map_sub, map_smul, ← U.pull, apply_recip_eq_weilCharacter, e w w.2, sub_self]))
  exact ⟨y, by simpa using U.pull h y⟩

variable (δ) in
theorem exists_proj : ∃ π : U.V →ₗ[C] H δ, (∀ x, π (U.inc δ x) = x) ∧ ∀ v, π v = 0 ↔ v ∈ aug U.ρ (weil F) (weilCharacter δ) := by
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  have c := isCompl_eig (σ := U.ρ) (fun v => by
    obtain ⟨M, m⟩ := (U.span v).exists
    refine (iSup_le ?_ : _ ≤ Submodule.span C _) m
    rintro η _ ⟨x, rfl⟩
    have := Subgroup.quotient_finite_of_isOpen _ M.1.fixingSubgroup_isOpen
    have : M.1.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Submodule.subset_span ⟨_, _, Space.finiteIndex_comap M.1.fixingSubgroup _, U.inc_mem x⟩) (isChar_weilCharacter δ)
  rw [show eig U.ρ (weil F) (weilCharacter δ) = LinearMap.range (U.inc δ) from le_antisymm (fun _ => U.exists_inc) (by rintro _ ⟨x, rfl⟩; exact U.inc_mem x)] at c
  have i := (injective_iff_map_eq_zero _).2 (U.inj δ)
  exact ⟨LinearMap.linearProjOfIsCompl _ _ i c, by simp, fun v => by rw [← LinearMap.mem_ker]; simp only [LinearMap.ker_linearProjOfIsCompl]⟩

theorem rank_le [HasQuad F] (hp : p ≠ 2) (A : Submodule C U.V) (f : Weil p → C) (h : ∀ v ∈ A, ∀ w ∈ weil F, U.ρ w v = f w • v) :
    Module.rank C A ≤ (Module.finrank ℚ_[p] F + 1 : ℕ) := by
  obtain rfl | n := eq_or_ne A ⊥
  · simp
  obtain ⟨v, m, n⟩ := A.ne_bot_iff.1 n
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one C n
  let g : weil F →* C := ⟨⟨fun w => l (U.ρ w v), by simpa⟩, fun a b => by simp [h v m b b.2, e, mul_comm]⟩
  have co (v) : ContinuousAt (fun w => l (U.ρ w v)) 1 := by
    obtain ⟨M, m⟩ := (U.span v).exists
    refine Submodule.iSup_induction _ (motive := fun v => ContinuousAt (fun w => l (U.ρ w v)) 1) m ?_ (by simpa using continuousAt_const)
      fun _ _ a b => by simpa using a.fun_add b
    rintro η _ ⟨x, rfl⟩
    refine ContinuousOn.continuousAt (s := weil M.1) (continuousOn_iff_continuous_restrict.2 ?_)
      ((M.1.fixingSubgroup_isOpen.preimage gal.continuous).mem_nhds (weil M.1).one_mem)
    exact ((Units.continuous_coe_inv.comp (map_continuous (η.comp recip))).mul_const (l (U.inc η x))).congr fun w => by
      show _ = l (U.ρ w _)
      simp [eig_apply (U.inc_mem x) w.2, apply_recip_eq_weilCharacter]
  have cg : Continuous g := continuous_of_continuousAt_one g ((co v).comp_of_eq continuousAt_subtype_val rfl)
  obtain ⟨δ, hδ⟩ := exists_char g.toHomUnits⁻¹ (Continuous.of_coeHom_comp (f := g.toHomUnits) cg).inv
  refine (Submodule.rank_mono (t := LinearMap.range (U.inc δ)) fun x k => U.exists_inc fun w hw => ?_).trans ((rank_range_le _).trans ?_)
  · have : f w = g.toHomUnits ⟨w, hw⟩ := by simp [g, h v m w hw, e]
    rw [h x k w hw, ← apply_recip_eq_weilCharacter δ ⟨w, hw⟩, hδ, this, smul_smul, MonoidHom.inv_apply, Units.inv_mul, one_smul]
  · rw [Blk.rank_H hp]; exact Nat.cast_le.2 (by split_ifs <;> omega)

end Univ
end ArtinSoluble.L.Purity₂.Mod
