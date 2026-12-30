import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Monomials

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Vol
open Grand.Volume (Exact vol ofMap)
open Grand.Variety (late)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Flow k}

def lift (j : J) (P : Val (𝓕 j).E → ℝ) : Val (∀ j, (𝓕 j).E) → ℝ := fun G => P (G.comp (AddMonoidHom.single (fun j => (𝓕 j).E) j))

omit [Fintype J] in
@[fun_prop] theorem isPolytope_lift {j} {P : Val (𝓕 j).E → ℝ} (p : IsPolytope P) : IsPolytope (lift j P) := p.comp _

theorem Vol.systems_of_holds {𝓕 : Factor} {X A} : 𝓕.isUnits.Holds 𝓕.stable X A → Systems 𝓕.k late X
  | ⟨_, r, o, _⟩ => .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))

namespace Compositum
variable (𝓚 : Compositum 𝓕 φ) [Exact k] {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} {Λ : ℝ} {P : ∀ j, Val (𝓕 j).E → ℝ}

theorem exists_box (j) {P : Val (𝓕 j).E → ℝ} (p : IsPolytope P) (z : 0 ≤ P) : ∃ X, (𝓕 j).isUnits.Fills (𝓕 j).stable X (points P) ∧ (𝓕 j).H.Bounded late X ∧
    Fills (𝓚.monos 𝓢) (sysMap (𝓚.emb j) ∘ X) (points (lift j P)) := by
  obtain ⟨s, o, e⟩ := Volume.exists_digits p z
  obtain ⟨X, x, b, f⟩ := 𝓚.exists_row 𝓢 j o
  obtain ⟨l, ⟨x, b⟩, f⟩ := ((x.box b p z e).and <| (𝓚.sized 𝓢 (𝓚.isRow R)).fills_box f (isPolytope_lift p) (fun _ => z _) <| by
    unfold lift; rw [points_comp p, ← Set.image_add, e]; exact Set.image_smul_comm _ _ _ (map_rat_smul _ _)).exists
  refine ⟨_, x, b, ?_⟩
  convert f using 1
  ext1 n
  simp only [Function.comp, Vol.box]
  induction l n with
  | zero => simp
  | succ c ih =>
    rw [Finset.prod_range_succ, ← ih, ← Scaling.box_mul_box (b := -(c + 1 : ℕ) + 1) _ _ (by omega) (by omega), Scaling.box_succ _ _ le_rfl, Scaling.box_self, one_mul,
      mul_comm, map_mul, zpow_neg, zpow_natCast, show -((c + 1 : ℕ) : ℤ) + 1 = -c by omega]
    congr 1
    rw [Flow.along_apply, Function.comp, ← (X n).sys_source]
    simp only [Scaling.flow_sys, sysMap_sys, Flow.flow_sys, 𝓚.flow j (show (0 : ℝ) < (2 ^ (c + 1))⁻¹ by positivity)]
    push_cast; rfl

theorem exists_family (p : ∀ j, IsPolytope (P j)) (z : ∀ j, 0 ≤ P j) : ∃ X : ∀ j, ℕ → Sys (𝓕 j).F,
    (∀ j, (𝓕 j).isUnits.Fills (𝓕 j).stable (X j) (points (P j)) ∧ (𝓕 j).H.Bounded late (X j)) ∧
    ∀ a : J → ℚ, (∀ j, 0 < a j) → Holds (𝓚.monos 𝓢) (𝓚.family fun j n => (𝓕 j).φ.flow (a j) (X j n)) (points (∑ j, (a j : ℝ) • lift j (P j))) := by
  choose X x b f using fun j => 𝓚.exists_box 𝓢 j (p j) (z j)
  refine ⟨X, fun j => ⟨x j, b j⟩, fun a q => ?_⟩
  rw [family_eq_prod, Toric.points_sum fun j => (isPolytope_lift (p j)).ratCast_smul (q j).le]
  refine .prod fun j => ?_
  convert f j _ (q j) using 1
  · ext1 n
    simp only [Flow.along_apply, Function.comp]; rw [← (X j n).sys_source]
    simp only [Scaling.flow_sys, sysMap_sys, Flow.flow_sys, 𝓚.flow j (Rat.cast_pos.2 (q j))]
  · exact Volume.points_smul (q j) _

theorem exists_tail {X} (p : ∀ j, IsPolytope (P j)) (z : ∀ j, 0 ≤ P j) (x : ∀ j, (𝓕 j).isUnits.Holds (𝓕 j).stable (X j) (points (P j))) :
    ∃ V, (𝓚.monos 𝓢).Fills V (points (∑ j, lift j (P j))) ∧ ∀ Λ ≥ 0, 𝓢.hull (𝓚.family X) Λ = Λ * 𝓢.counter.tail V Λ := by
  obtain ⟨Y, y, h⟩ := 𝓚.exists_family 𝓢 p z
  obtain ⟨V, r, o, f⟩ : Holds (𝓚.monos 𝓢) (𝓚.family Y) (points (∑ j, lift j (P j))) := by simpa using h 1 (by simp)
  replace y j := (y j).1.holds
  have sys {X} (x : ∀ j, (𝓕 j).isUnits.Holds (𝓕 j).stable (X j) (points (P j))) : Systems k late (𝓚.family X) :=
    (eventually_all.2 fun j => systems_of_holds (x j)).mono fun _ => 𝓚.over_prod
  refine ⟨V, f, fun Λ l => ?_⟩
  obtain rfl | l := l.eq_or_lt
  · obtain ⟨_, _, -, -, -, b⟩ := 𝓢.bases (Set.countable_singleton (𝓚.family X))
    simp [← (b _ rfl (sys x)).eq le_rfl]
  rw [𝓢.tail_eq r o l]
  exact (𝓢.hull_le_of_le (𝓚.le_of_holds p x y fun _ => subset_rfl) (sys x) (sys y) l.le).antisymm
    (𝓢.hull_le_of_le (𝓚.le_of_holds p y x fun _ => subset_rfl) (sys y) (sys x) l.le)

theorem exists_nat : ∃ d : ℕ, 𝓢.D = d :=
  have ⟨_, f, e⟩ := 𝓚.exists_tail 𝓢 (R · |>.polytope) (R · |>.nonneg) fun j => (R j).fills.holds
  (𝓚.sized 𝓢 (𝓚.isRow R)).filled.exists_nat 𝓢.nonneg (.sum fun j _ => isPolytope_lift (R j).polytope) f <| by
    linarith [(𝓢.ruler zero_le_one).symm.trans (e 1 zero_le_one), min_self (1 : ℝ)]

theorem filled (e : 𝓢.D = d) : (𝓚.monos 𝓢).Filled d := Filled.nat (e ▸ (𝓚.sized 𝓢 (𝓚.isRow R)).filled)

@[irreducible] def numbers (e : 𝓢.D = d) : Numbers (∀ j, (𝓕 j).E) d := (𝓚.filled 𝓢 e).exists_numbers.choose

theorem hasMult (e : 𝓢.D = d) {P V} (p : IsPolytope P) (f : (𝓚.monos 𝓢).Fills V (points P)) : 𝓢.counter.HasMult V (vol (𝓚.numbers 𝓢 e) P) := by
  unfold numbers; exact (𝓚.filled 𝓢 e).exists_numbers.choose_spec P V p f

theorem hull_holds (e : 𝓢.D = d) {P X} (p : IsPolytope P) (l : 0 < Λ) : Holds (𝓚.monos 𝓢) X (points P) → 𝓢.hull X Λ = min (vol (𝓚.numbers 𝓢 e) P) Λ
  | ⟨_, r, o, f⟩ => (𝓢.tail_eq r o l).symm.trans (𝓚.hasMult 𝓢 e p f Λ l)

theorem hull_family (e : 𝓢.D = d) {X} (p : ∀ j, IsPolytope (P j)) (z : ∀ j, 0 ≤ P j)
    (x : ∀ j, (𝓕 j).isUnits.Holds (𝓕 j).stable (X j) (points (P j))) (l : 0 ≤ Λ) :
    𝓢.hull (𝓚.family X) Λ = min (vol (𝓚.numbers 𝓢 e) (∑ j, lift j (P j))) Λ := by
  obtain ⟨V, f, h⟩ := 𝓚.exists_tail 𝓢 p z x
  have m := 𝓚.hasMult 𝓢 e (.sum fun j _ => isPolytope_lift (p j)) f
  rw [h Λ l]
  obtain rfl | l := l.eq_or_lt
  exacts [by simp [m.nonneg], m Λ l]

theorem vol_ruler (e : 𝓢.D = d) : vol (𝓚.numbers 𝓢 e) (∑ j, lift j (R j).Q) = 1 := by
  have := (𝓢.ruler zero_le_two).symm.trans (𝓚.hull_family 𝓢 e (R · |>.polytope) (R · |>.nonneg) (fun j => (R j).fills.holds) zero_le_two)
  grind

end Compositum
end FormsAsCovers.Powers
