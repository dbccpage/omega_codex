import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.Main.Top

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Shift
variable {K : Type} [Field K] [NumberField K]

theorem list {α : Type} (P : Multiset α) : Finset.univ.val.map P.toList.get = P := by
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

theorem sum {α M : Type} [AddCommMonoid M] (P : Multiset α) (F : α → M) : ∑ i, F (P.toList.get i) = (P.map F).sum := by
  conv_rhs => rw [← list P, Multiset.map_map]
  rfl

theorem all {α : Type} (P : Multiset α) (p : α → Prop) : (∀ i, p (P.toList.get i)) ↔ ∀ y ∈ P, p y := by
  conv_rhs => rw [← list P, Multiset.forall_mem_map_iff]
  exact ⟨fun h i _ => h i, fun h i => h i (Finset.mem_univ i)⟩

theorem size (P : Shifted K) : P.toIsobaricSum₂.r = P.card ∧ P.toIsobaricSum₂.rank = (P.map (·.1.n)).sum := ⟨P.length_toList, sum P (·.1.n)⟩

variable (F : FormProperties K) (L : CuspidalRepLevelProperties K)

include L in
theorem sat (P : Shifted K) (v a) : P.toIsobaricSum₂.HasIsobaricSatakeParameters v a ↔ (∀ y ∈ P, y.1.conductor v = 0) ∧ P.roots v = a := by
  have e : _ = P.roots v := sum P fun y => (y.1.roots v).map fun z : ℂ => z * (q v ^ (-y.2) : ℝ)
  rw [← all, ← e]
  refine ⟨fun ⟨b, h, e⟩ => ⟨fun i => ((L.sat _ _ _).1 (h i)).1, ?_⟩, fun ⟨h, e⟩ => ⟨_, fun i => (L.sat _ _ _).2 ⟨h i, rfl⟩, e.symm⟩⟩
  exact (Finset.sum_congr rfl fun i _ => congrArg _ ((L.sat _ _ _).1 (h i)).2).trans e.symm

include F in
theorem exponents {π : CuspidalRep K} {τ l} (h : RamanujanSelberg.HasInfinitesimalCharacter τ π.form.φ l) : l = π.exponents τ :=
  s_ExactTransfers_St_inU K _ _ τ _ _ (F.max π).1.2.1 h (F.inf π τ)

include F in
theorem inf (P : Shifted K) (τ l) : P.toIsobaricSum₂.HasIsobaricInfinitesimalCharacter τ l ↔ l = P.bind fun y => (y.1.exponents τ).map fun z : ℂ => z + y.2 := by
  have e : _ = P.bind _ := sum P fun y => (y.1.exponents τ).map fun z : ℂ => z + y.2
  rw [← e]
  exact ⟨fun ⟨b, h, e⟩ => e.trans (Finset.sum_congr rfl fun i _ => congrArg _ (exponents F (h i))), fun e => ⟨_, fun i => F.inf _ τ, e⟩⟩

include F L in
theorem ex (Y : RealIsobaricSum K) (h : ∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a) : ∃ P : Shifted K, (Y.Unitary → ∀ y ∈ P, y.2 = 0) ∧ P.card = Y.r ∧ P.toIsobaricSum₂.rank = Y.rank ∧
    (∀ v a, Y.HasIsobaricSatakeParameters v a → P.toIsobaricSum₂.HasIsobaricSatakeParameters v a) ∧ ∀ τ l, Y.HasIsobaricInfinitesimalCharacter τ l → P.toIsobaricSum₂.HasIsobaricInfinitesimalCharacter τ l := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  choose π s using fun i => (F.ex (Y.f i) (h.mono fun _ ⟨_, b, h, _⟩ => ⟨_, h i⟩)).exists
  have m := fun i => (F.max (π i)).2.2 _ (s i)
  refine ⟨Finset.univ.val.map fun i => (π i, Y.x i), fun u => Multiset.forall_mem_map_iff.2 fun i _ => u i, by simp, ?_, ?_, ?_⟩
  · rw [(size _).2, Multiset.map_map]
    exact Finset.sum_congr rfl fun i _ => let ⟨_, _, x, y⟩ := (s i).exists; x.1.symm.trans y.1
  · rintro v _ ⟨b, h, rfl⟩
    have k := fun i => (L.sat _ _ _).1 ((m i).1 v _ (h i))
    refine (sat L ..).2 ⟨Multiset.forall_mem_map_iff.2 fun i _ => (k i).1, (Multiset.bind_map ..).trans ?_⟩
    exact Finset.sum_congr rfl fun i _ => congrArg _ (k i).2
  · rintro τ _ ⟨b, h, rfl⟩
    refine (inf F ..).2 (Eq.trans ?_ (Multiset.bind_map ..).symm)
    exact Finset.sum_congr rfl fun i _ => congrArg _ (exponents F ((m i).2 τ _ (h i)))

include L in
theorem ae (P : Shifted K) : ∀ᶠ v in cofinite, P.toIsobaricSum₂.HasIsobaricSatakeParameters v (P.roots v) :=
  (eventually_all.2 fun i => (L.invariants (P.toList.get i).1).unramified).mono fun v h =>
    (sat L ..).2 ⟨(all P fun y => y.1.conductor v = 0).1 fun i => (h i).1, rfl⟩

include F L in
theorem unique (M : Reciprocity.St_members K) (P Q : Shifted K) (h : P.roots =ᶠ[cofinite] Q.roots) : P = Q := by
  obtain ⟨e, H⟩ := M P.toIsobaricSum₂ Q.toIsobaricSum₂ P.roots (by filter_upwards [h, ae L P, ae L Q] with v a b c using ⟨b, a ▸ c⟩)
  have : P.toList.get = Q.toList.get ∘ e := funext fun i => Prod.ext
    ((F.ex _ ((H i).2.mono fun _ ⟨a, h⟩ => ⟨a, h.2⟩)).unique (H i).2 (F.max _).1.2.1) (H i).1.symm
  rw [← list P, this]
  exact (Multiset.map_map ..).symm.trans ((congrArg _ (Multiset.map_univ_val_equiv e)).trans (list Q))

include F L in
theorem core (M : Reciprocity.St_members K) : ShiftedIsobaricProperties K := ⟨size, sat L, inf F, ex F L, unique F L M⟩

end Shift

theorem s_shift : St_shift := fun t F L K _ _ => Shift.core (F K) (L K) (Reciprocity.s_members t K)

end GeneralLinearForms.MainStatements₂
