import Gln.ForMathlib.Entropy.Basic

open Function Discrete Module Filter

noncomputable section

namespace LatticeBox

variable {Λ δ ι α β : Type} [AddCommGroup Λ] [Fintype δ] (ω : Basis δ ℤ Λ)

def coordMod (q : ℕ) : Λ →+ δ → ZMod q :=
  ((Int.castAddHom _).compLeft δ).comp ω.equivFun.toAddMonoidHom

def boxRep {q : ℕ} (y : δ → ZMod q) : Λ := ω.equivFun.symm fun i => (y i).cast

def boxDiv (q : ℕ) (x : Λ) : Λ := ω.equivFun.symm fun i => ω.repr x i / q

abbrev _root_.Module.Basis.power (ι : Type) [Fintype ι] : Basis (ι × δ) ℤ (ι → Λ) :=
  (Pi.basis fun _ => ω).reindex (.sigmaEquivProd ι δ)

structure UniformMod (m : ℕ) (V : SampleSpace → Λ) (Z : SampleSpace → β := by exact fun _ => ()) :
    Prop where
  isLocal : IsLocal V
  uniform : Uniform (coordMod ω m ∘ V)
  independent : Independent (coordMod ω m ∘ V) Z

section Arithmetic

variable (q : ℕ) (x y : Λ)

@[simp] theorem repr_boxRep (y : δ → ZMod q) (i : δ) : ω.repr (boxRep ω y) i = (y i).cast := by
  rw [boxRep, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem repr_boxDiv (i : δ) : ω.repr (boxDiv ω q x) i = ω.repr x i / q := by
  rw [boxDiv, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem boxRep_add_smul_boxDiv : boxRep ω (coordMod ω q x) + q • boxDiv ω q x = x :=
  ω.ext_elem fun i => by simp [coordMod, ZMod.coe_intCast, Int.emod_add_mul_ediv]

theorem boxRep_add_smul_boxDiv_comp (V : α → Λ) :
    boxRep ω ∘ coordMod ω q ∘ V + q • (boxDiv ω q ∘ V) = V :=
  funext fun o => boxRep_add_smul_boxDiv ω q (V o)

@[simp] theorem coordMod_boxRep (y : δ → ZMod q) : coordMod ω q (boxRep ω y) = y :=
  funext fun i => by simp [coordMod]

theorem coordMod_surjective : Surjective (coordMod ω q) :=
  RightInverse.surjective (coordMod_boxRep ω q)

theorem boxRep_injective : Injective (boxRep ω (q := q)) :=
  LeftInverse.injective (coordMod_boxRep ω q)

theorem coordMod_smul_self : coordMod ω q (q • x) = 0 := funext fun i => by simp [coordMod]

theorem coordMod_add_smul : coordMod ω q (x + q • y) = coordMod ω q x := by
  rw [map_add, coordMod_smul_self, add_zero]

variable {q}

theorem abs_repr_boxRep_le [NeZero q] (y : δ → ZMod q) (i : δ) :
    |(ω.repr (boxRep ω y) i : ℝ)| ≤ q := by
  simpa [← ZMod.natCast_val] using (y i).val_le

theorem exists_equiv_boxRep_eq {n q' : ℕ} [NeZero q] [NeZero q'] (eq : n = q * q') :
    ∃ e : (δ → ZMod n) ≃ (δ → ZMod q) × (δ → ZMod q'), ∀ y, boxRep ω (e y).1 +
      q • boxRep ω (e y).2 = boxRep ω y := by
  classical
  subst eq
  let low (y : δ → ZMod (q * q')) := coordMod ω q (boxRep ω y)
  let high (y : δ → ZMod (q * q')) := coordMod ω q' (boxDiv ω q (boxRep ω y))
  have quotient (y) : boxRep ω (high y) = boxDiv ω q (boxRep ω y) := ω.ext_elem fun i => by
    simpa [high, coordMod, ZMod.val_intCast, ← ZMod.natCast_val] using
      mod_cast Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (y i).val_lt)
  have digits (y) : boxRep ω (low y) + q • boxRep ω (high y) = boxRep ω y := by
    rw [quotient, boxRep_add_smul_boxDiv]
  have injective : Injective (pair low high) := fun y y' eq => boxRep_injective ω _ <| by
    rw [← digits, ← digits y', (Prod.mk.inj eq).1, (Prod.mk.inj eq).2]
  exact ⟨.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨injective, by simp [mul_pow]⟩), digits⟩

theorem exists_comp_coordMod_eq {G : Type} [AddCommGroup G] (π : Λ →+ G)
    (kills : ∀ x, π (q • x) = 0) :
    ∃ φ : (δ → ZMod q) →+ G, φ.comp (coordMod ω q) = π := by
  refine ⟨(coordMod ω q).liftOfSurjective (coordMod_surjective ω q)
    ⟨π, fun x (hx : coordMod ω q x = 0) => ?_⟩, by simp⟩
  rw [AddMonoidHom.mem_ker, ← boxRep_add_smul_boxDiv ω q x, map_add, kills]
  simp [boxRep, hx]

end Arithmetic

variable {ω} {m q q' : ℕ} {U V T : SampleSpace → Λ} {Z : SampleSpace → β} {Z' : SampleSpace → α}

namespace UniformMod

variable {Λ' δ' G : Type} [AddCommGroup Λ'] [Fintype δ'] {ω' : Basis δ' ℤ Λ'} [AddCommGroup G]

section

variable (h : UniformMod ω m V Z)
include h

theorem of_independent (indep : Independent V Z') : UniformMod ω m V Z' :=
  { h with independent := indep.comp_left _ }

theorem unconditional : UniformMod ω m V := h.of_independent h.isLocal.independent_unit

theorem uniform_comp (π : Λ →+ G) (onto : Surjective π) (kills : ∀ x, π (m • x) = 0) :
    Uniform (π ∘ V) ∧ Independent (π ∘ V) Z := by
  obtain ⟨φ, rfl⟩ := exists_comp_coordMod_eq ω π kills
  exact ⟨h.uniform.comp (.of_surjective_addMonoidHom φ (.of_comp (g := coordMod ω m) onto)),
    h.independent.comp_left φ⟩

theorem uniform_comp_pair {U : SampleSpace → Λ'} (hU : UniformMod ω' q U V) {π : Λ × Λ' →+ G}
    (onto : Surjective π) (left : ∀ x, ∃ y, (m • x, y) ∈ π.ker) (right : ∀ y, (0, q • y) ∈ π.ker) :
    Uniform (π ∘ pair V U) := by
  let first := π.comp (.inl ..)
  let φ := QuotientAddGroup.mk' (π.comp (.inr ..)).range
  have zero (y) : φ (π (0, y)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩
  let second : Λ' →+ φ.ker := (π.comp (.inr ..)).codRestrict _ zero
  have split (x y) : π (x, y) = first x + second y := by
    simpa using! π.map_add (x, 0) (0, y)
  have same (x y) : φ (first x) = φ (π (x, y)) := by
    rw [split, map_add, (second y).2, add_zero]
  have fills : Surjective second := fun ⟨_, mem⟩ =>
    ((QuotientAddGroup.eq_zero_iff _).1 mem).imp fun _ => Subtype.ext
  obtain ⟨uniform_second, indep⟩ : Uniform (second ∘ U) ∧ Independent (second ∘ U) V :=
    hU.uniform_comp second fills fun y => Subtype.ext (right y)
  have covers : Surjective (φ.comp first) :=
    ((QuotientAddGroup.mk'_surjective _).comp onto).forall.2 fun x => ⟨x.1, same ..⟩
  have kills (x) : φ (first (m • x)) = 0 := by
    obtain ⟨y, mem⟩ := left x
    rw [same _ y, π.mem_ker.1 mem, map_zero]
  have uniform_first : Uniform (φ ∘ first ∘ V) := (h.uniform_comp _ covers kills).1
  have sum : π ∘ pair V U = first ∘ V + Subtype.val ∘ second ∘ U := funext fun o => split ..
  rw [sum]
  exact uniform_second.add_ker (indep.comp id first) uniform_first

omit h in
theorem uniform_comp_pair' {U : SampleSpace → Λ'} (h : UniformMod ω m V U)
    (hU : UniformMod ω' q U Z)
    {π : Λ × Λ' →+ G} (onto : Surjective π) (left : ∀ x, (m • x, 0) ∈ π.ker)
    (right : ∀ y, ∃ x, (x, q • y) ∈ π.ker) : Uniform (π ∘ pair V U) :=
  hU.uniform_comp_pair h (π := π.comp (.prod (.snd ..) (.fst ..))) (onto.comp Prod.swap_surjective)
    right left

theorem mono (hq : q ∣ m) (hZ : Z'.FactorsThrough Z) : UniformMod ω q V Z' := by
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨uniform, indep⟩ :=
    h.uniform_comp _ (coordMod_surjective ω q) fun x => mul_smul q k x ▸ coordMod_smul_self ..
  exact ⟨h.isLocal, uniform, indep.mono .rfl hZ⟩

theorem map (f : Λ →+ Λ') (onto : Surjective f) : UniformMod ω' m (f ∘ V) Z :=
  have ⟨uniform, indep⟩ := h.uniform_comp ((coordMod ω' m).comp f)
    ((coordMod_surjective ω' m).comp onto) fun x => by simpa using coordMod_smul_self ω' m (f x)
  ⟨h.isLocal.comp f, uniform, indep⟩

theorem add (hT : T.FactorsThrough Z) : UniformMod ω m (V + T) Z := by
  obtain ⟨t, rfl⟩ := (factorsThrough_iff T).1 hT
  obtain ⟨uniform, indep⟩ := h.uniform.add_comp_and_independent h.independent (coordMod ω m ∘ t)
  rw [comp_assoc, ← map_comp_add] at uniform indep
  exact ⟨h.isLocal.add (indep.right.comp t), uniform, indep⟩

theorem uniform_pair_of_factorsThrough (hZ' : Uniform Z') (known : Z'.FactorsThrough Z) :
    Uniform (pair (coordMod ω m ∘ V) Z') :=
  uniform_pair_iff.2 ⟨h.uniform, hZ', h.independent.mono .rfl known⟩

theorem add_left (hT : T.FactorsThrough Z) : UniformMod ω m (T + V) Z := add_comm V T ▸ h.add hT

theorem add_smul_self (hT : IsLocal T) : UniformMod ω m (V + m • T) Z :=
  have same : coordMod ω m ∘ (V + m • T) = coordMod ω m ∘ V := funext fun _ => coordMod_add_smul ..
  ⟨h.isLocal.add (hT.comp (m • ·)), same ▸ h.uniform, same ▸ h.independent⟩

theorem sub (hT : T.FactorsThrough Z) : UniformMod ω m (V - T) Z := by
  simpa only [sub_eq_add_neg] using! h.add (hT.comp_left Neg.neg)

theorem sub_left (hT : T.FactorsThrough Z) : UniformMod ω m (T - V) Z := by
  simpa only [sub_eq_add_neg] using! (h.map negAddMonoidHom neg_surjective).add_left hT

theorem prodMk {U : SampleSpace → Λ'} (hU : UniformMod ω' m U Z') (hV : V.FactorsThrough Z') :
    UniformMod (ω.prod ω') m (pair V U) := by
  have joint : Uniform (pair (coordMod ω m ∘ V) (coordMod ω' m ∘ U)) :=
    uniform_pair_iff.2 ⟨h.uniform, hU.uniform, hU.independent.symm.mono (hV.comp_left _) .rfl⟩
  have coords : Uniform (coordMod (ω.prod ω') m ∘ pair V U) := by
    convert joint.comp (.of_bijective (Equiv.sumArrowEquivProdArrow δ δ' (ZMod m)).symm.bijective)
    simp [funext_iff, coordMod]
  exact ⟨h.isLocal.prodMk hU.isLocal, coords, coords.isLocal.independent_unit⟩

end

theorem uniform_pair {U : SampleSpace → Λ'} (h : UniformMod (ω.prod ω') m (pair V U) Z) :
    Uniform (pair (coordMod ω m ∘ V) (coordMod ω' m ∘ U)) :=
  (h.uniform_comp ((coordMod ω m).prodMap (coordMod ω' m))
    ((coordMod_surjective ω m).prodMap (coordMod_surjective ω' m))
    fun x => Prod.ext (coordMod_smul_self ω m x.1) (coordMod_smul_self ω' m x.2)).1

end UniformMod

section Box

variable {E : SampleSpace → δ → ZMod q} (hE : Uniform E)
include hE

theorem entropy_eq_card_mul_log : entropy E = Fintype.card δ * Real.log q := by
  have := hE.finite
  have := Fintype.ofFinite (δ → ZMod q)
  simp [hE.entropy_eq, ← Nat.card_eq_fintype_card, Nat.card_fun]

variable (ω)

theorem uniformMod_boxRep (indep : Independent E Z) : UniformMod ω q (boxRep ω ∘ E) Z :=
  ⟨hE.isLocal.comp _, by simpa [comp_def], by simpa [comp_def]⟩

end Box

theorem UniformMod.exists_independent (h : UniformMod ω m V Z) (hZ' : IsLocal Z') :
    ∃ U, UniformMod ω m U Z' ∧ Independent U Z' :=
  have := h.uniform.finite
  have ⟨_, hE, fresh⟩ := hZ'.exists_uniform_independent (δ → ZMod m)
  ⟨_, uniformMod_boxRep ω hE fresh, fresh.comp_left _⟩

section Norm

variable (ω) in
def CoordLE (V : SampleSpace → Λ) (B : ℕ) : Prop := ∀ o i, |ω.repr (V o) i| ≤ B

variable {D : SampleSpace → Λ} {B B' : ℕ}

omit [Fintype δ] in
theorem CoordLE.mono (h : CoordLE ω D B) (le : B ≤ B') : CoordLE ω D B' :=
  fun o i => by grw [h o i, le]

omit [Fintype δ] in
theorem CoordLE.nsmul (h : CoordLE ω D B) (q : ℕ) : CoordLE ω (q • D) (q * B) :=
  fun o i => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (h o i) q.cast_nonneg

variable (ω)

theorem exists_coordLE {S : Set Λ} (finite : S.Finite) :
    ∃ B, ∀ D : SampleSpace → Λ, (∀ o, D o ∈ S) → CoordLE ω D B := by
  have large : ∀ᶠ B : ℕ in atTop, ∀ x ∈ S, ∀ i, |ω.repr x i| ≤ B := by
    simpa only [finite.eventually_all, eventually_all] using
      fun _ _ _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  exact large.exists.imp fun _ le _ mem o => le _ (mem o)

variable (q B V) in
def NearBox : Prop := ∀ o i, ω.repr (V o) i ∈ Set.Ico (-B : ℤ) (q + B)

theorem nearBox_boxRep [NeZero q] (E : SampleSpace → δ → ZMod q) : NearBox ω q (boxRep ω ∘ E) 0 :=
  fun o i => by simpa [← ZMod.natCast_val] using (E o i).val_lt

variable {ω}

omit [Fintype δ] in
theorem NearBox.nsmul (h : NearBox ω q V 0) (m : ℕ) [NeZero m] : NearBox ω (m * q) (m • V) 0 :=
  fun o i => by simpa [NeZero.pos m] using h o i

omit [Fintype δ] in
theorem NearBox.add (h : NearBox ω q V B) (h' : CoordLE ω T B') : NearBox ω q (V + T) (B + B') :=
  fun o i => by simpa using by grind [h o i, h' o i]

omit [Fintype δ] in
theorem NearBox.coordLE (h : NearBox ω q V B) : CoordLE ω V (q + B) := fun o i => by grind [h o i]

open Finset Real in
open scoped BigOperators in
theorem UniformMod.sqrt_entropy_boxDiv_le [NeZero q] (h : UniformMod ω q V Z)
    (near : NearBox ω q V B)
    {K : ℝ} (hK : 1 ≤ K) (le : K ^ 4 * B ≤ q) :
    √(entropy (boxDiv ω q ∘ V)) ≤ 2 * √(Fintype.card δ) / K := by
  classical
  obtain ⟨I, on_V⟩ := h.isLocal
  obtain ⟨v, rfl⟩ := exists_eq_comp_pattern on_V
  let c (w i) : ℤ := ω.repr (v w) i / q
  let edge := range B ∪ Ico (q - B) q
  have B_le : B ≤ q := mod_cast (le_mul_of_one_le_left B.cast_nonneg (one_le_pow₀ hK)).trans le
  have values (w i) : |c w i| ≤ if (coordMod ω q (v w) i).val ∈ edge then 1 else 0 := by
    let s := ω.repr (v w) i
    obtain ⟨lower, upper⟩ : -B ≤ s ∧ s < q + B := by
      obtain ⟨o, rfl⟩ := pattern_surjective I w
      exact near o i
    have division : (s : ZMod q).val + q * (s / q) = s := by
      rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
    have pos : (0 : ℤ) < q := mod_cast NeZero.pos _
    have small : |s / q| ≤ 1 := by
      rw [abs_le, Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
      omega
    show |s / q| ≤ if (s : ZMod q).val ∈ edge then 1 else 0
    obtain eq | eq | eq := Int.abs_le_one_iff.1 small <;> grind
  have rare (i) : 𝔼 w, |(c w i : ℝ)| ≤ 2 / K ^ 4 :=
    calc _ ≤ univ.prob fun z : ZMod q => z.val ∈ edge := by
          rw [← ((uniform_pattern I).isBalanced_of_comp (f := fun w => coordMod ω q (v w) i)
            (h.uniform.apply i)).prob_comp, ← expect_ite_eq_prob]
          exact expect_le_expect fun w _ => mod_cast values w i
      _ ≤ #edge / q := by
          rw [prob, card_univ, ZMod.card]
          gcongr
          exact card_le_card_of_injOn _ (by simp [Set.MapsTo]) (ZMod.val_injective _).injOn
      _ ≤ (q / K ^ 4 + q / K ^ 4) / q := by
          grw [card_union_le, card_range, Nat.card_Ico, tsub_tsub_le, Nat.cast_add,
            (le_div_iff₀' (by positivity)).2 le]
      _ = 2 / K ^ 4 := by field [NeZero.ne q]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ = entropy (c ∘ pattern I) := entropy_comp_injective ω.equivFun.symm.injective
    _ ≤ Fintype.card δ * (log (1 + 2 / K ^ 2) + K ^ 2 * (2 / K ^ 4)) :=
        (uniform_pattern I).entropy_le_of_expect_abs_le (by positivity) rare
    _ ≤ _ := by
        grw [log_le_sub_one_of_pos (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
        exact le_of_eq (by field)

theorem CoordLE.sqrt_entropy_carry_le [NeZero q] (short : CoordLE ω T B) {E : _ → δ → ZMod q}
    (hE : Uniform E) (indep : Independent E T) {K : ℝ} (hK : 1 ≤ K) (le : K ^ 4 * B ≤ q) :
    √(entropy (boxRep ω ∘ E + T - boxRep ω ∘ (E + coordMod ω q ∘ T))) ≤
      2 * √(Fintype.card δ) / K := by
  have flat := (uniformMod_boxRep ω hE indep).add .rfl
  set S := boxRep ω ∘ E + T
  have carry : S - boxRep ω ∘ (E + coordMod ω q ∘ T) = (q • ·) ∘ boxDiv ω q ∘ S := by
    simpa [S, sub_eq_iff_eq_add', comp_def] using! (boxRep_add_smul_boxDiv_comp ω q S).symm
  grw [carry, entropy_le_of_factorsThrough (flat.isLocal.comp _) (.comp_left .rfl _),
    flat.sqrt_entropy_boxDiv_le ((nearBox_boxRep ω E).add short) hK (by simpa)]

end Norm

section Ring

variable {R : Type} [CommRing R] (ω : Basis δ ℤ R)

theorem exists_coordLE_smul (r : R) : ∃ C, ∀ {D B}, CoordLE ω D B → CoordLE ω (r • D) (C * B) := by
  obtain ⟨C, bounded⟩ := exists_coordLE ω (Set.finite_range (r * ω ·))
  refine ⟨Fintype.card δ * C, fun {D B} h o i => ?_⟩
  have le (j) : |ω.repr (r * ω j) i| ≤ C := bounded _ (fun _ => ⟨j, rfl⟩) o i
  calc |ω.repr (r * D o) i| = |∑ j, ω.repr (r * ω j) i * ω.repr (D o) j| := by
        conv_lhs => rw [← ω.sum_repr (D o)]
        simp [Finset.mul_sum, mul_comm, -zsmul_eq_mul, -Basis.sum_repr]
    _ ≤ ∑ _ : δ, (C * B : ℤ) := by grw [Finset.abs_sum_le_sum_abs, (abs_mul ..).le, le, h o]
    _ = _ := by simp [mul_assoc]

theorem coordMod_eq_zero_iff {x : R} : coordMod ω q x = 0 ↔ (q : R) ∣ x := by
  refine ⟨fun zero => ⟨boxDiv ω q x, ?_⟩,
    fun ⟨z, hz⟩ => by rw [hz, ← nsmul_eq_mul, coordMod_smul_self]⟩
  simpa [zero, boxRep] using (boxRep_add_smul_boxDiv ω q x).symm

end Ring

end LatticeBox
