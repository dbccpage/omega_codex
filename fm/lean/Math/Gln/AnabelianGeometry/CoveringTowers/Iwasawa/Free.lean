import Gln.AnabelianGeometry.CoveringTowers.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Definitions

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {x : ι → T}

namespace IsBasis

def equiv (hx : IsBasis p x) : T ≃ₜ* Multiplicative (ι → ℤ_[p]) := hx.choose

@[simp]
theorem equiv_basis (hx : IsBasis p x) (i : ι) : hx.equiv (x i) = .ofAdd (Pi.single i 1) :=
  hx.choose_spec i

def coord (hx : IsBasis p x) (i : ι) : T →ₜ* Multiplicative ℤ_[p] where
  toFun t := .ofAdd ((hx.equiv t).toAdd i)
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun :=
    continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp hx.equiv.continuous))

theorem toAdd_coord (hx : IsBasis p x) (i : ι) (t : T) :
    (hx.coord i t).toAdd = (hx.equiv t).toAdd i := rfl

@[simp]
theorem coord_basis (hx : IsBasis p x) (i j : ι) :
    (hx.coord i (x j)).toAdd = if i = j then 1 else 0 := by
  simp [toAdd_coord, Pi.single_apply]

theorem ext_coord (hx : IsBasis p x) {s t : T}
    (h : ∀ i, (hx.coord i s).toAdd = (hx.coord i t).toAdd) : s = t :=
  hx.equiv.injective (Multiplicative.toAdd.injective (funext h))

theorem ne_one (hx : IsBasis p x) (i : ι) : x i ≠ 1 := fun h => by
  have := hx.coord_basis i i
  simp [h] at this

theorem of_equiv (e : T ≃ₜ* Multiplicative (ι → ℤ_[p])) :
    IsBasis p fun i => e.symm (.ofAdd (Pi.single i 1)) :=
  ⟨e, fun _ => e.apply_symm_apply _⟩

theorem map (hx : IsBasis p x) (e : T ≃ₜ* T') : IsBasis p fun i => e (x i) :=
  ⟨e.symm.trans hx.equiv, fun i => by simp⟩

theorem reindex (hx : IsBasis p x) (e : κ ≃ ι) : IsBasis p fun i => x (e i) := by
  let f : Multiplicative (ι → ℤ_[p]) ≃ₜ* Multiplicative (κ → ℤ_[p]) :=
    { toFun v := .ofAdd fun i => v.toAdd (e i)
      invFun v := .ofAdd fun i => v.toAdd (e.symm i)
      left_inv _ := by simp
      right_inv _ := by simp
      map_mul' _ _ := rfl
      continuous_toFun :=
        continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd)
      continuous_invFun :=
        continuous_ofAdd.comp (continuous_pi fun _ => (continuous_apply _).comp continuous_toAdd) }
  refine ⟨hx.equiv.trans f, fun i => Multiplicative.toAdd.injective (funext fun j => ?_)⟩
  change (hx.equiv (x (e i))).toAdd (e j) = _
  simp [Pi.single_apply]

theorem isFree [Finite ι] (hx : IsBasis p x) : IsFree p T :=
  ⟨_, _, hx.reindex (Finite.equivFin ι).symm⟩

theorem denseRange_prod_pow [Fintype ι] (hx : IsBasis p x) :
    DenseRange fun n : ι → ℕ => ∏ i, x i ^ n i := by
  have h := (hx.equiv.symm.surjective.comp Multiplicative.ofAdd.surjective).denseRange.comp
    (DenseRange.piMap fun _ : ι => PadicInt.denseRange_natCast (p := p))
    (hx.equiv.symm.continuous.comp continuous_ofAdd)
  convert h with n
  refine hx.ext_coord fun i => ?_
  simp [toAdd_coord]

theorem induction_on [Finite ι] (hx : IsBasis p x) {P : T → Prop} (t : T)
    (isClosed : IsClosed {t | P t}) (one : P 1) (basis : ∀ i, P (x i))
    (mul : ∀ s t, P s → P t → P (s * t)) : P t := by
  have := Fintype.ofFinite ι
  let S : Submonoid T := ⟨⟨{t | P t}, mul _ _⟩, one⟩
  exact hx.denseRange_prod_pow.induction_on t isClosed fun n =>
    S.prod_mem fun i _ => S.pow_mem (basis i) _

theorem topologicallyGenerates [Finite ι] (hx : IsBasis p x) :
    TopologicallyGenerates (Set.range x) := by
  have := Fintype.ofFinite ι
  refine Dense.mono (Set.range_subset_iff.2 fun n => ?_) hx.denseRange_prod_pow
  exact Subgroup.prod_mem _ fun i _ => pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

theorem hom_ext [Finite ι] (hx : IsBasis p x) {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    {f g : T →ₜ* M} (h : ∀ i, f (x i) = g (x i)) : f = g :=
  DFunLike.ext _ _ fun t => hx.induction_on (P := fun t => f t = g t) t
    (isClosed_eq f.continuous g.continuous) (by simp) h fun _ _ hs ht => by simp [hs, ht]

theorem equiv_eq [Finite ι] (hx : IsBasis p x) {e : T ≃ₜ* Multiplicative (ι → ℤ_[p])}
    (h : ∀ i, e (x i) = .ofAdd (Pi.single i 1)) : hx.equiv = e :=
  have : T2Space (Multiplicative (ι → ℤ_[p])) := inferInstanceAs (T2Space (ι → ℤ_[p]))
  DFunLike.ext _ _ fun t => hx.induction_on (P := fun t => hx.equiv t = e t) t
    (isClosed_eq hx.equiv.continuous e.continuous) (by simp) (by simp [h])
    fun _ _ hs ht => by simp [hs, ht]

end IsBasis

namespace IsFree

theorem of_equiv_pi {ι : Type} [Finite ι] (e : T ≃ₜ* Multiplicative (ι → ℤ_[p])) : IsFree p T := by
  classical exact (IsBasis.of_equiv e).isFree

instance pi (ι : Type) [Finite ι] : IsFree p (Multiplicative (ι → ℤ_[p])) := of_equiv_pi (.refl _)

instance padicInt : IsFree p (Multiplicative ℤ_[p]) :=
  of_equiv_pi (ι := Unit)
    { (Homeomorph.funUnique Unit ℤ_[p]).symm with map_mul' _ _ := rfl }

variable (p T) [IsFree p T]

def rank : ℕ := (exists_basis (p := p) (T := T)).choose

def basis : Fin (rank p T) → T := (exists_basis (p := p) (T := T)).choose_spec.choose

theorem isBasis : IsBasis p (basis p T) := (exists_basis (p := p) (T := T)).choose_spec.choose_spec

def homeomorph : T ≃ₜ (Fin (rank p T) → ℤ_[p]) := (isBasis p T).equiv.toHomeomorph

section

include p

theorem isTopologicalGroup : IsTopologicalGroup T :=
  IsInducing.isTopologicalGroup (isBasis p T).equiv (isBasis p T).equiv.toHomeomorph.isInducing

theorem compactSpace : CompactSpace T := (homeomorph p T).symm.compactSpace

theorem t2Space : T2Space T := (homeomorph p T).symm.t2Space

theorem totallyDisconnectedSpace : TotallyDisconnectedSpace T :=
  (homeomorph p T).symm.totallyDisconnectedSpace

theorem profinite : IsTopologicalGroup T ∧ CompactSpace T ∧ TotallyDisconnectedSpace T :=
  ⟨isTopologicalGroup p T, compactSpace p T, totallyDisconnectedSpace p T⟩

theorem isMulTorsionFree : IsMulTorsionFree T :=
  (isBasis p T).equiv.injective.isMulTorsionFree (isBasis p T).equiv.toMonoidHom

end

variable {T}

theorem ext_dual {s t : T} (h : ∀ φ : T →ₜ* Multiplicative ℤ_[p], (φ s).toAdd = (φ t).toAdd) : s = t :=
  (isBasis p T).ext_coord fun _ => h _

variable {p}

def powerMap (m : ℤ_[p]) : T →ₜ* T where
  toFun t := (isBasis p T).equiv.symm (.ofAdd (m • ((isBasis p T).equiv t).toAdd))
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun := (homeomorph p T).symm.continuous.comp ((homeomorph p T).continuous.const_smul m)

@[fun_prop]
theorem continuous_powerMap {X : Type*} [TopologicalSpace X] {m : X → ℤ_[p]} {t : X → T}
    (hm : Continuous m) (ht : Continuous t) : Continuous fun a => powerMap (m a) (t a) :=
  (homeomorph p T).symm.continuous.comp (hm.smul ((homeomorph p T).continuous.comp ht))

@[simp]
theorem powerMap_intCast (n : ℤ) (t : T) : powerMap (n : ℤ_[p]) t = t ^ n := by
  refine (isBasis p T).equiv.symm_apply_eq.2 ?_
  rw [Int.cast_smul_eq_zsmul, ofAdd_zsmul, ofAdd_toAdd, map_zpow]

@[simp]
theorem powerMap_natCast (n : ℕ) (t : T) : powerMap (n : ℤ_[p]) t = t ^ n := by
  exact_mod_cast powerMap_intCast (p := p) n t

@[simp]
theorem toAdd_map_powerMap {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [ContinuousSMul ℤ_[p] M] [T2Space M] (φ : T →ₜ* Multiplicative M) (m : ℤ_[p]) (t : T) :
    (φ (powerMap m t)).toAdd = m • (φ t).toAdd :=
  PadicInt.denseRange_natCast.induction_on m
    (isClosed_eq (continuous_toAdd.comp (by fun_prop)) (by fun_prop)) fun n => by
      simp [Nat.cast_smul_eq_nsmul]

theorem isPowerMap (m : ℤ_[p]) : IsPowerMap m (powerMap m : T →ₜ* T) :=
  fun φ => toAdd_map_powerMap φ m

theorem map_powerMap [IsFree p T'] (f : T →ₜ* T') (m : ℤ_[p]) (t : T) :
    f (powerMap m t) = powerMap m (f t) :=
  ext_dual p fun φ => (isPowerMap m (φ.comp f) t).trans (isPowerMap m φ (f t)).symm

@[simp]
theorem powerMap_zero (t : T) : powerMap (0 : ℤ_[p]) t = 1 := ext_dual p (by simp)

@[simp]
theorem powerMap_one (t : T) : powerMap (1 : ℤ_[p]) t = t := ext_dual p (by simp)

theorem powerMap_add (m n : ℤ_[p]) (t : T) : powerMap (m + n) t = powerMap m t * powerMap n t :=
  ext_dual p (by simp [add_mul])

theorem powerMap_sub (m n : ℤ_[p]) (t : T) : powerMap (m - n) t = powerMap m t / powerMap n t :=
  ext_dual p (by simp [sub_mul])

theorem powerMap_mul (m n : ℤ_[p]) (t : T) : powerMap (m * n) t = powerMap m (powerMap n t) :=
  ext_dual p (by simp [mul_assoc])

theorem powerMap_mem {S : Subgroup T} (hS : IsClosed (S : Set T)) (m : ℤ_[p]) {t : T} (ht : t ∈ S) :
    powerMap m t ∈ S :=
  PadicInt.denseRange_natCast.induction_on m
    (hS.preimage (continuous_powerMap continuous_id continuous_const)) fun n => by
      simpa using pow_mem ht n

def powerEquiv (m : ℤ_[p]ˣ) : T ≃ₜ* T where
  toFun := powerMap (m : ℤ_[p])
  invFun := powerMap (m⁻¹ : ℤ_[p]ˣ).val
  left_inv t := by simp [← powerMap_mul]
  right_inv t := by simp [← powerMap_mul]
  map_mul' := map_mul _
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

@[simp]
theorem powerEquiv_apply (m : ℤ_[p]ˣ) (t : T) : powerEquiv m t = powerMap (m : ℤ_[p]) t := rfl

@[simp]
theorem powerEquiv_symm (m : ℤ_[p]ˣ) : (powerEquiv m : T ≃ₜ* T).symm = powerEquiv m⁻¹ := rfl

variable (p T) in
instance (priority := 100) isProP : IsProP p T where
  tendsto_pow t := by
    have h := ((continuous_powerMap continuous_id (continuous_const (y := t))).tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl))
    simpa only [Function.comp_def, id, ← Nat.cast_pow, powerMap_natCast, powerMap_zero] using h

theorem eventually_pow_mem {U : Set T} (hU : U ∈ 𝓝 1) : ∀ᶠ n in atTop, ∀ t : T, t ^ p ^ n ∈ U := by
  have := compactSpace p T
  have h : ∀ᶠ m : ℤ_[p] in 𝓝 0, ∀ t ∈ Set.univ, powerMap m t ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      (continuous_powerMap continuous_fst continuous_snd).tendsto' ((0 : ℤ_[p]), t) 1 (by simp) hU
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).eventually h] with n hn t
  simpa only [← Nat.cast_pow, powerMap_natCast] using hn t trivial

end IsFree

namespace IsPowerMap

variable {m n : ℤ_[p]} {f g : T →ₜ* T}

protected theorem id : IsPowerMap (1 : ℤ_[p]) (.id T) := fun _ _ => (one_mul _).symm

theorem map_apply [IsFree p T'] {f' : T' →ₜ* T'} (hf : IsPowerMap m f) (hf' : IsPowerMap m f')
    (j : T →ₜ* T') (t : T) : j (f t) = f' (j t) :=
  IsFree.ext_dual p fun φ => (hf (φ.comp j) t).trans (hf' φ (j t)).symm

variable [IsFree p T]

theorem unique (hf : IsPowerMap m f) (hg : IsPowerMap m g) : f = g :=
  DFunLike.ext _ _ (hf.map_apply hg (.id T))

theorem eq_powerMap (hf : IsPowerMap m f) : f = IsFree.powerMap m := hf.unique (IsFree.isPowerMap m)

theorem eq_id (hf : IsPowerMap (1 : ℤ_[p]) f) : f = .id T := hf.unique .id

theorem bijective {m : ℤ_[p]ˣ} (hf : IsPowerMap (m : ℤ_[p]) f) : Function.Bijective f :=
  hf.eq_powerMap ▸ (IsFree.powerEquiv m).bijective

end IsPowerMap

namespace IsBasis

open IsFree

variable [Fintype ι]

theorem prod_powerMap_coord [IsFree p T] (hx : IsBasis p x) (t : T) :
    ∏ i, powerMap (hx.coord i t).toAdd (x i) = t :=
  hx.ext_coord (by simp)

theorem toAdd_map_eq_sum (hx : IsBasis p x) {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [ContinuousSMul ℤ_[p] M] [T2Space M] (φ : T →ₜ* Multiplicative M) (t : T) :
    (φ t).toAdd = ∑ i, (hx.coord i t).toAdd • (φ (x i)).toAdd := by
  have := hx.isFree
  conv_lhs => rw [← hx.prod_powerMap_coord t]
  simp

def constr [IsFree p T'] (hx : IsBasis p x) (y : ι → T') : T →ₜ* T' where
  toFun t := ∏ i, powerMap (hx.coord i t).toAdd (y i)
  map_one' := by simp
  map_mul' _ _ := by simp [powerMap_add, Finset.prod_mul_distrib]
  continuous_toFun :=
    have := isTopologicalGroup p T'
    continuous_finsetProd _ fun i _ =>
      continuous_powerMap (continuous_toAdd.comp (hx.coord i).continuous) continuous_const

theorem constr_apply [IsFree p T'] (hx : IsBasis p x) (y : ι → T') (t : T) :
    hx.constr y t = ∏ i, powerMap (hx.coord i t).toAdd (y i) := rfl

@[simp]
theorem constr_basis [IsFree p T'] (hx : IsBasis p x) (y : ι → T') (i : ι) : hx.constr y (x i) = y i :=
  ext_dual p (by simp [constr_apply])

theorem card_eq [Fintype κ] {y : κ → T} (hx : IsBasis p x) (hy : IsBasis p y) :
    Fintype.card ι = Fintype.card κ := by
  have h₁ (i : ι) := hy.toAdd_map_eq_sum (hx.coord i) (x i)
  have h₂ (j : κ) := hx.toAdd_map_eq_sum (hy.coord j) (y j)
  have : ∑ i, (hx.coord i (x i)).toAdd = ∑ j, (hy.coord j (y j)).toAdd := by
    rw [Fintype.sum_congr _ _ h₁, Fintype.sum_congr _ _ h₂, Finset.sum_comm]
    simp only [smul_eq_mul, mul_comm]
  simpa using this

end IsBasis

end MainClauses.AnabelianReciprocity.Tower
