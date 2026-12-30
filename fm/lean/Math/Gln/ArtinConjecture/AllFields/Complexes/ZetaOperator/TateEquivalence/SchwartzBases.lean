import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.BlockLattices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BaseChange
noncomputable section
open scoped Classical
open Function Filter Topology NumberField IsDedekindDomain
namespace ArtinAllFields.Zeta.Tate
open Ch ArtinAllFields.Cx AmalgamFibre
open ArtinSoluble.Z.K.Ad (boxGrp hasBasis_box isClopen_box isCompact_box)
variable {n : ℕ} {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {S : Set (Pl K)}

variable (n K) in
theorem vec_tower : ∃ U : ℕ → Subgroup (Multiplicative (Fin n → Af K)), Ind.Tower U :=
  have : FirstCountableTopology (Multiplicative (Fin n → Af K)) := ⟨fun x => (hasBasis_box x.toAdd).isCountablyGenerated⟩
  Ind.exists_tower (boxGrp (Fin n) .univ (1 : K)).toSubgroup (isClopen_box _ _ one_ne_zero).2 (isCompact_box _ _)

variable (R R' S) in
theorem exists_common_schwartz_basis [Algebra R R'] (Z : Set (Fin n → Af K)) : ∃ (ι : Type) (e : ι → _ → R), (∀ k, e k ∈ schwartzOnComponents n R S) ∧
    BorelIwasawa.IsBas e (schwartzOnComponents n R S) (vanish R R Z) ∧ BorelIwasawa.IsBas e (schwartzOnComponents n R' S) (vanish R' R' Z) := by
  obtain ⟨U, t⟩ := vec_tower n K
  obtain ⟨ι, e, i, -, h⟩ := t.exists_basis (R := R) (H := ⊥) (χ := 1) (isClosed_singleton (X := Fin n → Af K)) .one ∅ ((fun w => .ofAdd (idem S • w)) '' Z)
  have key (W : Type) [CommRing W] [Algebra R W] : BorelIwasawa.IsBas (fun k w => e k (.ofAdd (idem S • w))) (schwartzOnComponents n W S) (vanish W W Z) := by
    obtain ⟨a, b⟩ := h W
    simp only [Set.forall_mem_image, Ind.comb_apply] at a b
    refine ⟨by simpa only [mem_vanish, Ind.comb_apply] using a, fun f m => ?_⟩
    obtain ⟨f, s, rfl⟩ := ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 m
    simp only [mem_vanish, Pi.sub_apply, sub_eq_zero, Ind.comb_apply]
    exact b (fun w => f w.toAdd) ⟨by simp, s.smooth, Multiplicative.toAdd ⁻¹' tsupport f, s.compact, fun w z => ⟨1, by simpa using subset_tsupport f z⟩⟩ (by simp)
  refine ⟨ι, _, fun k => ?_, key R, key R'⟩
  obtain ⟨C, c, s⟩ := (i k).cpt
  exact ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 ⟨fun w => e k (.ofAdd w), ⟨(i k).lc, .of_support_subset_isCompact (K := Multiplicative.ofAdd ⁻¹' C) c fun w z => by simpa using s _ z,
    Set.subset_univ _⟩, rfl⟩

theorem exists_choice (T : Type) [Finite T] [Nonempty T] : ∃ D : (T → Fin n → Af K) → T → Prop, (∀ x (σ : T ≃ T) t, D (x ∘ σ) t ↔ D x (σ t)) ∧
    ∀ x, Injective x → (∃! t, D x t) ∧ ∀ᶠ y in 𝓝 x, D y = D x := by
  obtain ⟨Q, q, lc, sep⟩ : ∃ (Q : Type) (q : ℕ → (Fin n → Af K) → Q), (∀ m, IsLocallyConstant (q m)) ∧ ∀ x y, ∀ᶠ m in atTop, q m x = q m y → x = y := by
    obtain ⟨U, t⟩ := vec_tower n K
    obtain ⟨q, iff, mono, left, -⟩ := t.balls ⊥
    have : T1Space (Multiplicative (Fin n → Af K)) := inferInstanceAs (T1Space (Fin n → Af K))
    suffices h : ∀ x y, ∀ᶠ m in atTop, q m x = q m y → x = y from ⟨_, q, fun m => Ind.lc_of_smooth (f := q m) ((t.nhds m).mono (left m)), h⟩
    intro x y
    rcases eq_or_ne x y with e | ne
    · simp [e]
    obtain ⟨m, h⟩ := t.small _ (compl_singleton_mem_nhds (div_ne_one.2 ne.symm).symm)
    refine eventually_atTop.2 ⟨m, fun k l e => ?_⟩
    obtain ⟨u, mu, _, (rfl : _ = 1), rfl⟩ := (iff ..).1 (mono _ _ l _ _ e)
    simpa using h u mu
  obtain ⟨_, _⟩ := exists_wellFoundedLT Q
  let l (x : T → Fin n → Af K) := sInf {m | Injective (q m ∘ x)}
  refine ⟨fun x t => ∀ u, (q (l x) ∘ x) t ≤ (q (l x) ∘ x) u, fun x σ t => ?_, fun x inj => ?_⟩
  · simp only [l, ← comp_assoc, Equiv.injective_comp]
    exact σ.forall_congr fun _ => .rfl
  have m : Injective (q (l x) ∘ x) := Nat.sInf_mem (s := {m | Injective (q m ∘ x)})
    ((eventually_all.2 fun i : T × T => sep (x i.1) (x i.2)).exists.imp fun m h t u e => inj (h (t, u) e))
  refine ⟨existsUnique_of_exists_of_unique (Finite.exists_min _) fun t u a b => m ((a u).antisymm (b t)), ?_⟩
  have near (m) : ∀ᶠ y in 𝓝 x, q m ∘ y = q m ∘ x :=
    (eventually_all.2 fun t => ((lc m).comp_continuous (continuous_apply t)).eventually_eq x).mono fun _ => funext
  filter_upwards [(Set.finite_Iic (l x)).eventually_all.2 fun m _ => near m] with y h
  have e := h _ (le_refl (l x))
  rw [show l y = l x from IsLeast.csInf_eq ⟨by rwa [← e] at m, fun k (i : Injective _) => (le_total _ _).elim id fun le => Nat.sInf_le (by rwa [h k le] at i)⟩, e]

theorem aug_ker {q : ℕ} [NeZero q] (x : Cyc R q) : Cyc.aug R q x = 0 ↔ per R q 0 ∣ x := by
  refine ⟨fun h => ?_, fun ⟨y, e⟩ => by simp [e, per, Cyc.aug]⟩
  suffices ∀ x, per R q 0 ∣ x - algebraMap R _ (Cyc.aug R q x) by simpa only [h, map_zero, sub_zero] using this x
  refine fun x => x.induction_on (motive := fun x => per R q 0 ∣ x - algebraMap R _ (Cyc.aug R q x)) (fun g => ?_) (fun x y a b => ?_) fun r x a => ?_
  · rw [Cyc.aug, MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one, show g = .ofAdd 1 ^ g.toAdd.val by simp [← ofAdd_nsmul], map_pow, per, if_pos .zero, pow_one]
    exact sub_one_dvd_pow_sub_one ..
  · simpa only [map_add, sub_add_sub_comm] using a.add b
  · simpa only [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, mul_sub] using a.mul_left (algebraMap R _ r)

theorem sUnits_fg (fin : S.Finite) : (S.unit K).toAddSubgroup.toIntSubmodule.FG := by
  have := fin.to_subtype
  let f : Additive Kˣ →+ S → ℤ := .pi fun v => v.1.valuationOfNeZero.toAdditiveLeft
  refine Submodule.fg_of_fg_map_of_fg_inf_ker f.toIntLinearMap (IsNoetherian.noetherian _)
    ((Submodule.fg_range (Units.map (algebraMap (𝓞 K) K).toMonoidHom).toAdditive.toIntLinearMap).of_le fun x m => ?_)
  have one (v : Pl K) : v.valuation K x.toMul = 1 := by
    by_cases h : v ∈ S
    · rw [← v.valuationOfNeZero_eq, show v.valuationOfNeZero x.toMul = 1 from congrFun m.2 ⟨v, h⟩]; rfl
    · exact m.1 v h
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x.toMul fun v => (one v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x.toMul.val⁻¹ (by simp [one])
  exact ⟨.ofMul (.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by simp [ha, hb]))), Units.ext ha⟩

end ArtinAllFields.Zeta.Tate
