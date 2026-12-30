import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Generic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Function Module
open Forms.Rigidity (IsProPGroup IsProPresentation)
open AnabelianReciprocityLaw (surfaceWord)

variable {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] {t : Character p P} {c : P → PadicAlgCl p}

def IsCrossedHom (t : Character p P) (c : P → PadicAlgCl p) : Prop := ∀ x y, c (x * y) = c x + t x * c y

def foxRelation (t : Character p P) (a b : Fin g → P) :
    Dual (PadicAlgCl p) ((Fin g → PadicAlgCl p) × (Fin g → PadicAlgCl p)) where
  toFun u := ∑ i, ((1 - (t (b i)).val) * u.1 i + ((t (a i)).val - 1) * u.2 i)
  map_add' _ _ := by simp [← Finset.sum_add_distrib, mul_add, add_add_add_comm]
  map_smul' r _ := by simp [Finset.mul_sum, mul_add, mul_left_comm r]

theorem foxRelation_apply (a b : Fin g → P) (u) :
    foxRelation t a b u = ∑ i, ((1 - (t (b i)).val) * u.1 i + ((t (a i)).val - 1) * u.2 i) := rfl

theorem Character.exists_sub_one_ne_zero (ne : t ≠ 1) : ∃ γ, (t γ).val - 1 ≠ 0 := by
  simpa [sub_eq_zero, DFunLike.ext_iff] using ne

namespace IsCrossedHom
variable (hc : IsCrossedHom t c)
include hc

theorem apply_one : c 1 = 0 := by simpa using hc 1 1

theorem apply_inv (x : P) : c x⁻¹ = -((t x).val⁻¹ * c x) :=
  eq_neg_of_add_eq_zero_left (by simpa [hc.apply_one] using (hc x⁻¹ x).symm)

theorem apply_pow {x : P} (hx : t x = 1) (n : ℕ) : c (x ^ n) = n * c x := by
  induction n with
  | zero => simp [hc.apply_one]
  | succ n ih => simp [pow_succ, hc _ _, ih, hx, add_mul]

theorem apply_conj (γ x : P) : c (γ * x * γ⁻¹) = t γ * c x + (1 - (t x).val) * c γ := by
  rw [hc, hc, hc.apply_inv, map_mul, Units.val_mul]
  field [(t γ).ne_zero]

theorem apply_commutator (x y : P) :
    c (x * y * x⁻¹ * y⁻¹) = (1 - (t y).val) * c x + ((t x).val - 1) * c y := by
  rw [hc, hc.apply_conj, hc.apply_inv]
  simp
  ring

theorem apply_surfaceWord (a b : Fin g → P) :
    c (surfaceWord a b ![]) = foxRelation t a b (c ∘ a, c ∘ b) := by
  induction g with
  | zero => simp [surfaceWord, foxRelation_apply, hc.apply_one]
  | succ g ih =>
    rw [Forms.Prym.surfaceWord_succ, hc, ih, commutatorElement_def, hc.apply_commutator]
    simp [foxRelation_apply, Fin.sum_univ_succ, Fin.tail]

end IsCrossedHom

namespace CrossedHoms

def Affine (_ : Character p P) : Type := PadicAlgCl p × P

namespace Affine

instance instMul : Mul (Affine t) := ⟨fun x y => (x.1 + t x.2 * y.1, x.2 * y.2)⟩
instance instOne : One (Affine t) := ⟨(0, 1)⟩
instance instInv : Inv (Affine t) := ⟨fun x => (-(t x.2⁻¹ * x.1), x.2⁻¹)⟩

instance instGroup : Group (Affine t) :=
  .ofLeftAxioms
    (fun x y z => Prod.ext (show x.1 + t x.2 * y.1 + t (x.2 * y.2) * z.1 =
      x.1 + t x.2 * (y.1 + t y.2 * z.1) by rw [map_mul, Units.val_mul]; ring) (mul_assoc x.2 y.2 z.2))
    (fun x => Prod.ext (show 0 + t 1 * x.1 = x.1 by simp) (one_mul x.2))
    fun x => Prod.ext (neg_add_cancel (t x.2⁻¹ * x.1)) (inv_mul_cancel x.2)

def proj : Affine t →* P := .mk' (·.2) fun _ _ => rfl

theorem isCrossedHom : IsCrossedHom (t.comp proj) fun x : Affine t => x.1 := fun _ _ => rfl

variable [TopologicalSpace P]

instance instTopologicalSpace : TopologicalSpace (Affine t) := inferInstanceAs (TopologicalSpace (PadicAlgCl p × P))

instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace P] : TotallyDisconnectedSpace (Affine t) :=
  inferInstanceAs (TotallyDisconnectedSpace (PadicAlgCl p × P))

variable [IsTopologicalGroup P]

theorem isTopologicalGroup (ht : IsOpen (t.ker : Set P)) : IsTopologicalGroup (Affine t) :=
  have h := Character.continuous_val ht
  have h₁ : Continuous fun x : (PadicAlgCl p × P) × PadicAlgCl p × P =>
    (x.1.1 + t x.1.2 * x.2.1, x.1.2 * x.2.2) :=
      (continuous_fst.fst.add ((h.comp continuous_fst.snd).mul continuous_snd.fst)).prodMk (by fun_prop)
  have h₂ : Continuous fun x : PadicAlgCl p × P => (-(t x.2⁻¹ * x.1), x.2⁻¹) :=
    ((h.comp continuous_snd.inv).mul continuous_fst).neg.prodMk continuous_snd.inv
  { continuous_mul := h₁, continuous_inv := h₂ }

theorem tendsto_pow [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProPGroup p P)
    (ht : IsOpen (t.ker : Set P)) (x : Affine t) : Tendsto (x ^ p ^ ·) atTop (𝓝 1) := by
  refine Tendsto.prodMk_nhds (mx := fun n => (x ^ p ^ n).1) (my := fun n => proj (x ^ p ^ n)) ?_ ?_
  · obtain ⟨r, hr⟩ := Character.exists_pow_eq_one hP ht
    have (n : ℕ) : (x ^ p ^ (n + r)).1 = p ^ n * (x ^ p ^ r).1 := by
      rw [pow_add, pow_mul', ← Nat.cast_pow]
      exact isCrossedHom.apply_pow ((map_pow ..).trans (DFunLike.congr_fun hr x.2)) _
    rw [← tendsto_add_atTop_iff_nat r]
    simpa [this] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      ((PadicAlgCl.norm_extends p p).trans_lt Padic.norm_p_lt_one)).mul_const (x ^ p ^ r).1
  refine tendsto_nhds.2 fun U hU one => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU one
  obtain ⟨n, hn⟩ := hP N (proj (t := t) x : P)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [Set.mem_preimage, map_pow, ← pow_mul_pow_sub p hm, pow_mul]
  exact hN (N.toSubgroup.pow_mem ((QuotientGroup.eq_one_iff _).1 hn) _)

theorem exists_isCompact [CompactSpace P] (ht : IsOpen (t.ker : Set P)) {s : Set (PadicAlgCl p)}
    (hs : s.Finite) :
    ∃ H : Subgroup (Affine t), IsCompact (H : Set (Affine t)) ∧ ∀ x : Affine t, x.1 ∈ s → x ∈ H := by
  let M := Submodule.span ℤ_[p] (Set.image2 (fun u x => u.val * x) (Set.range t) s)
  have stable (γ) : M ≤ M.comap (.mulLeft _ (t γ).val) := Submodule.span_le.2 <| by
    rintro _ ⟨_, ⟨δ, rfl⟩, x, hx, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨γ * δ, rfl⟩, x, hx, by simp [mul_assoc]⟩
  have : ContinuousSMul ℤ_[p] (PadicAlgCl p) := continuousSMul_of_algebraMap _ _
    ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)
  have : IsCompact (M : Set (PadicAlgCl p)) :=
    Submodule.isCompact_of_fg (Submodule.fg_span ((Character.isLocallyConstant ht).range_finite.image2 _ hs))
  exact ⟨⟨⟨⟨{x | x.1 ∈ M}, fun hx hy => M.add_mem hx (stable _ hy)⟩, M.zero_mem⟩,
    fun hx => M.neg_mem (stable _ hx)⟩, (isProperMap_fst_of_compactSpace (Y := P)).isCompact_preimage this,
    fun x hx => Submodule.subset_span ⟨_, ⟨1, rfl⟩, _, hx, by simp⟩⟩

end Affine
end CrossedHoms

variable [TopologicalSpace P]

def crossedHoms (t : Character p P) : Submodule (PadicAlgCl p) (P → PadicAlgCl p) where
  carrier := {c | Continuous c ∧ IsCrossedHom t c}
  zero_mem' := ⟨continuous_const, by simp [IsCrossedHom]⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x y => by simp [h.2 x y, h'.2 x y, mul_add, add_add_add_comm]⟩
  smul_mem' r _ h := ⟨h.1.const_smul r, fun x y => by simp [h.2 x y, mul_add, mul_left_comm]⟩

theorem mem_crossedHoms : c ∈ crossedHoms t ↔ Continuous c ∧ IsCrossedHom t c := Iff.rfl

variable (t) in
@[simps] def generatorValues (a b : Fin g → P) :
    crossedHoms t →ₗ[PadicAlgCl p] (Fin g → PadicAlgCl p) × (Fin g → PadicAlgCl p) where
  toFun c := (c.1 ∘ a, c.1 ∘ b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsTopologicalGroup P]

section restriction
variable (ht : IsOpen (t.ker : Set P))

@[simps] def coboundary : crossedHoms t :=
  ⟨fun x => (t x).val - 1, (Character.continuous_val ht).sub continuous_const,
    fun x y => by simp [mul_sub]⟩

theorem coboundary_ne_zero (ne : t ≠ 1) : coboundary ht ≠ 0 := fun h =>
  (Character.exists_sub_one_ne_zero ne).elim fun γ hγ => hγ (congrArg (·.1 γ) h)

def cohomologyClass : crossedHoms t →ₗ[PadicAlgCl p] cohomology t where
  toFun c := ⟨(t.ker : Set P).indicator c,
    ⟨IsClopen.continuous_indicator ⟨t.ker.isClosed_of_isOpen ht, ht⟩ c.2.1,
      fun _ hx => Set.indicator_of_notMem hx _,
      fun x (hx : t x = 1) y (hy : t y = 1) => by simp [hx, hy, c.2.2 x y]⟩,
    fun γ x => by by_cases hx : t x = 1 <;> simp [hx, c.2.2.apply_conj]⟩
  map_add' _ _ := Subtype.ext (Set.indicator_add ..)
  map_smul' r c := Subtype.ext (Set.indicator_const_smul (t.ker : Set P) r c.1)

theorem coe_cohomologyClass (c : crossedHoms t) :
    (cohomologyClass ht c).1 = (t.ker : Set P).indicator c := rfl

theorem cohomologyClass_apply (c : crossedHoms t) {x : P} (hx : t x = 1) :
    (cohomologyClass ht c).1 x = c.1 x := Set.indicator_of_mem (s := (t.ker : Set P)) hx _

theorem cohomologyClass_eq_iff {c : crossedHoms t} {f : cohomology t} :
    cohomologyClass ht c = f ↔ ∀ x, t x = 1 → c.1 x = f.1 x := by
  refine Subtype.ext_iff.trans (funext_iff.trans (forall_congr' fun x => ?_))
  by_cases hx : t x = 1
  · simp [coe_cohomologyClass, hx]
  · simp [coe_cohomologyClass, hx, f.2.1.2.1 x hx]

theorem cohomologyClass_surjective (ne : t ≠ 1) : Surjective (cohomologyClass ht) := by
  rintro ⟨f, ⟨hf, _, add⟩, conj⟩
  obtain ⟨γ, hγ⟩ := Character.exists_sub_one_ne_zero ne
  have crossed : IsCrossedHom t fun x => f (γ * x * γ⁻¹ * x⁻¹) := fun x y => by
    dsimp only
    rw [← conj x, ← add _ (by simp) _ (by simp)]
    simp [mul_assoc]
  refine ⟨((t γ).val - 1)⁻¹ • ⟨_, by fun_prop, crossed⟩,
    (cohomologyClass_eq_iff ht).2 fun x hx => (inv_mul_eq_iff_eq_mul₀ hγ).2 ?_⟩
  have := add (γ * x * γ⁻¹ * x⁻¹) (by simp) x hx
  rw [inv_mul_cancel_right, conj] at this
  linear_combination -this

theorem ker_cohomologyClass (ne : t ≠ 1) :
    LinearMap.ker (cohomologyClass ht) = Submodule.span (PadicAlgCl p) {coboundary ht} := by
  obtain ⟨γ, hγ⟩ := Character.exists_sub_one_ne_zero ne
  ext c
  rw [LinearMap.mem_ker, cohomologyClass_eq_iff, Submodule.mem_span_singleton]
  refine ⟨fun h => ⟨c.1 γ / ((t γ).val - 1), Subtype.ext (funext fun x => ?_)⟩, ?_⟩
  · have : _ = (0 : PadicAlgCl p) := (c.2.2.apply_commutator γ x).symm.trans (h _ (by simp))
    refine (div_mul_eq_mul_div _ _ ((t x).val - 1)).trans ((div_eq_iff hγ).2 ?_)
    linear_combination -this
  · rintro ⟨r, rfl⟩ x hx
    simp [hx]

end restriction

variable [CompactSpace P] [TotallyDisconnectedSpace P] {a b : Fin g → P}

omit [Fact p.Prime] in
theorem mem_of_generators (hP : IsProPGroup p P) (h : IsProPresentation p a b) (H : Subgroup P)
    (hH : IsClosed (H : Set P)) (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) (x : P) : x ∈ H :=
  closure_minimal (Forms.Prym.Schreier.generated_le.2 fun i => ⟨ha i, hb i⟩) hH
    (IsProPresentation.dense (P := .of P) h hP x)

theorem generatorValues_injective (hP : IsProPGroup p P) (h : IsProPresentation p a b) :
    Injective (generatorValues t a b) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨c, cont, hc⟩ e => Subtype.ext (funext ?_)
  exact mem_of_generators hP h
    { carrier := {x | c x = 0}
      one_mem' := hc.apply_one
      mul_mem' := by simp +contextual [hc _ _]
      inv_mem' := by simp [hc.apply_inv] }
    (isClosed_eq cont continuous_const) (congrFun (congrArg Prod.fst e)) (congrFun (congrArg Prod.snd e))

open CrossedHoms in
theorem exists_crossedHom (hP : IsProPGroup p P) (h : IsProPresentation p a b)
    (ht : IsOpen (t.ker : Set P)) {u v : Fin g → PadicAlgCl p} (fox : foxRelation t a b (u, v) = 0) :
    ∃ c ∈ crossedHoms t, c ∘ a = u ∧ c ∘ b = v := by
  have := Affine.isTopologicalGroup ht
  obtain ⟨H, compact, mem⟩ := Affine.exists_isCompact ht ((Set.finite_range u).union (Set.finite_range v))
  have : CompactSpace H := isCompact_iff_compactSpace.1 compact
  have hH : IsProPGroup p H :=
    Forms.Rigidity.isProPGroup_of_tendsto fun x => tendsto_subtype_rng.2 (Affine.tendsto_pow hP ht x.1)
  let a' (i) : H := ⟨(u i, a i), mem _ (.inl ⟨i, rfl⟩)⟩
  let b' (i) : H := ⟨(v i, b i), mem _ (.inr ⟨i, rfl⟩)⟩
  have : surfaceWord a' b' ![] = 1 := Subtype.ext <| (Forms.Rigidity.map_surfaceWord H.subtype a' b').trans <|
    Prod.ext ((Affine.isCrossedHom.apply_surfaceWord ..).trans fox)
      ((Forms.Rigidity.map_surfaceWord Affine.proj ..).trans h.1)
  obtain ⟨f, ha, hb⟩ : ∃ f : P →ₜ* H, f ∘ a = a' ∧ f ∘ b = b' := h.exists_lift (P := .of H) hH this
  have cont : Continuous (Y := PadicAlgCl p × P) fun x => (f x).1 := (map_continuous f).subtype_val
  have proj : ∀ x, (f x).1.2 = x :=
    mem_of_generators hP h ((Affine.proj.comp (H.subtype.comp f.toMonoidHom)).eqLocus (.id P))
      (isClosed_eq cont.snd continuous_id) (fun i => congrArg (fun x : H => x.1.2) (congrFun ha i))
      fun i => congrArg (fun x : H => x.1.2) (congrFun hb i)
  exact ⟨fun x => (f x).1.1, ⟨cont.fst, fun x y => (congrArg (·.1.1) (map_mul f x y)).trans
    (congrArg ((f x).1.1 + t · * (f y).1.1) (proj x))⟩,
    funext fun i => congrArg (·.1.1) (congrFun ha i), funext fun i => congrArg (·.1.1) (congrFun hb i)⟩

theorem range_generatorValues (hP : IsProPGroup p P) (h : IsProPresentation p a b)
    (ht : IsOpen (t.ker : Set P)) :
    LinearMap.range (generatorValues t a b) = LinearMap.ker (foxRelation t a b) := by
  refine le_antisymm ?_ fun u hu => ?_
  · rintro _ ⟨c, rfl⟩
    exact (c.2.2.apply_surfaceWord a b).symm.trans (h.1 ▸ c.2.2.apply_one)
  · obtain ⟨c, hc, ha, hb⟩ := exists_crossedHom hP h ht hu
    exact ⟨⟨c, hc⟩, Prod.ext ha hb⟩

theorem foxRelation_ne_zero (hP : IsProPGroup p P) (h : IsProPresentation p a b)
    (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) : foxRelation t a b ≠ 0 := fun e => by
  refine ne (MonoidHom.ext (mem_of_generators hP h t.ker (t.ker.isClosed_of_isOpen ht)
    (fun i => ?_) fun i => Units.ext (.symm ?_)))
  · simpa [foxRelation_apply, Pi.single_apply, sub_eq_zero] using LinearMap.congr_fun e (0, Pi.single i 1)
  · simpa [foxRelation_apply, Pi.single_apply, sub_eq_zero] using LinearMap.congr_fun e (Pi.single i 1, 0)

namespace IsProSurfaceGroup
variable (hP : IsProSurfaceGroup p g P)
include hP

theorem finiteDimensional_crossedHoms (t : Character p P) :
    FiniteDimensional (PadicAlgCl p) (crossedHoms t) :=
  let ⟨_, _, h⟩ := hP.exists_presentation
  .of_injective _ (generatorValues_injective hP.1 h)

theorem finrank_crossedHoms (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) :
    finrank (PadicAlgCl p) (crossedHoms t) + 1 = 2 * g := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  rw [← LinearMap.finrank_range_of_inj (generatorValues_injective hP.1 h), range_generatorValues hP.1 h ht,
    Dual.finrank_ker_add_one_of_ne_zero (foxRelation_ne_zero hP.1 h ht ne)]
  simp [two_mul]

theorem finiteDimensional_cohomology (ht : IsOpen (t.ker : Set P)) :
    FiniteDimensional (PadicAlgCl p) (cohomology t) := by
  have := hP.finiteDimensional_crossedHoms t
  obtain rfl | ne := eq_or_ne t 1
  · exact Submodule.finiteDimensional_of_le (S₂ := crossedHoms 1) fun f hf =>
      ⟨hf.1.1, fun x y => by simpa using hf.1.2.2 x rfl y rfl⟩
  · exact .of_surjective _ (cohomologyClass_surjective ht ne)

theorem finrank_cohomology (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) :
    finrank (PadicAlgCl p) (cohomology t) = 2 * g - 2 := by
  have := hP.finiteDimensional_crossedHoms t
  have rank := (cohomologyClass ht).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (cohomologyClass_surjective ht ne), finrank_top, ker_cohomologyClass ht ne,
    finrank_span_singleton (coboundary_ne_zero ht ne)] at rank
  have := hP.finrank_crossedHoms ht ne
  omega

theorem finrank_member (ht : IsOpen (t.ker : Set P)) (ne : t ≠ 1) :
    finrank (PadicAlgCl p) (Member t) = 2 * g - 2 :=
  Subspace.dual_finrank_eq.trans (hP.finrank_cohomology ht ne)

end IsProSurfaceGroup
end MainClauses.AnabelianReciprocity.ProP
