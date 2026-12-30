import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
open Multiplicative
theorem exists_padicInt_mul_natCast_eq_one {p : ℕ} [Fact p.Prime] {n : ℕ} (h : ¬ p ∣ n) : ∃ u : ℤ_[p], u * (n : ℤ_[p]) = 1 := by
  have : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_iff.2 (by
    by_contra c
    exact h ((PadicInt.norm_int_lt_one_iff_dvd (p := p) n).1 (lt_of_le_of_ne (PadicInt.norm_le_one _) (by simpa using c)) |> Int.natCast_dvd_natCast.1))
  exact ⟨_, this.val_inv_mul⟩
theorem v1_res {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {U V : Subgroup P} [V.Normal] (le : V ≤ U) {F : U → ℤ_[p]} (hF : F ∈ HomClassModule p) :
    ∃ h : F ∘ Subgroup.inclusion le ∈ HomClassModule p, ∀ g ∈ U, conjugationOnClasses V g ⟨_, h⟩ = ⟨_, h⟩ := by
  obtain ⟨cF, aF⟩ := mem_homClassModule_iff.1 hF
  refine ⟨mem_homClassModule_iff.2 ⟨cF.comp (continuous_inclusion le), fun a b => by simp only [Function.comp, map_mul, aF]⟩, fun g hg => Subtype.ext (funext fun d => ?_)⟩
  show F (Subgroup.inclusion le (v1c V g d)) = F (Subgroup.inclusion le d)
  rw [show Subgroup.inclusion le (v1c V g d) = (⟨g, hg⟩ : U)⁻¹ * Subgroup.inclusion le d * ⟨g, hg⟩ from rfl, aF, aF, (v1_hi hF).2.1]; ring
theorem v1_of (_ : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (_ : LayersOverTameLayer) (_ : InertiaProPTameLayersGood) (om : ClassesAndPairing) : V1 := by
  intro p _ X ζ U _ hU k _ ρ _ _
  filter_upwards [Filter.eventually_gt_atTop p] with l hl lp 𝓗 h𝓗
  have pp : p.Prime := Fact.out
  have pl : ¬ p ∣ l := fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq pp lp).1 h)
  obtain ⟨oV, ri, -⟩ := ly p X U.toOpenSubgroup l _ lp.ne_zero rfl
  have nV : (Lw U.toSubgroup l).Normal := normal_levelKernel
  obtain ⟨V, hV⟩ : ∃ V, V = Lw U.toSubgroup l := ⟨_, rfl⟩
  rw [← hV] at h𝓗 oV ri nV ⊢
  have le : V ≤ U.toSubgroup := hV ▸ Lw_le_self
  have pr : ¬ p ∣ V.relIndex U.toSubgroup := fun h => pl (pp.dvd_of_dvd_pow (ri ▸ h))
  have iV : ¬ p ∣ V.index := by
    rw [← Subgroup.relIndex_mul_index le]
    exact fun h => (pp.dvd_mul.1 h).elim pr hU
  have : Finite (X.P ⧸ V) := V.quotient_finite_of_isOpen oV
  let _ : Fintype (X.P ⧸ V) := Fintype.ofFinite _
  choose u hu using fun B : Subgroup (X.P ⧸ V) => exists_padicInt_mul_natCast_eq_one (p := p) (n := Nat.card B) fun h => iV (h.trans (Subgroup.card_subgroup_dvd_card B))
  have hy : ElementaryAbelianQuotient X U.toSubgroup V l u := ⟨le, fun g hg => hV ▸ pow_mem_levelKernel hg, fun g hg h hh => hV ▸ commutator_mem_levelKernel hg hh, lp, pl, hu⟩
  have cV : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen oV).isCompact
  have cU : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 (U.toSubgroup.isClosed_of_isOpen U.isOpen').isCompact
  obtain ⟨a, b, sU⟩ := X.sq.2 U.toOpenSubgroup p pp
  obtain ⟨o1, o2⟩ := om p U.toSubgroup _ a b X.odd sU
  obtain ⟨F, ⟨hF, Fa, Fb⟩, -⟩ := o1 (Pi.single ⟨0, Nat.succ_pos _⟩ 1) 0
  obtain ⟨F', ⟨hF', Fa', Fb'⟩, -⟩ := o1 0 (Pi.single ⟨0, Nat.succ_pos _⟩ 1)
  have nP : ¬ CupProductVanishes F F' := fun h => by
    have := (o2 F hF F' hF').1 h
    simp [show ∀ j, F (a j) = _ from fun j => congrFun Fa j, show ∀ j, F (b j) = _ from fun j => congrFun Fb j, show ∀ j, F' (a j) = _ from fun j => congrFun Fa' j,
      show ∀ j, F' (b j) = _ from fun j => congrFun Fb' j, Pi.single_apply] at this
  obtain ⟨h1, f1⟩ := v1_res le hF
  obtain ⟨h2, f2⟩ := v1_res le hF'
  have fi : (V.subgroupOf U.toSubgroup).FiniteIndex := ⟨by
    show V.relIndex U.toSubgroup ≠ 0
    rw [ri]; exact pow_ne_zero _ lp.ne_zero⟩
  have n : ¬ CupProductVanishes (F ∘ Subgroup.inclusion le) (F' ∘ Subgroup.inclusion le) := fun ⟨f, cf, ef⟩ =>
    nP (nf_tr (V.subgroupOf U.toSubgroup) (oV.preimage continuous_subtype_val) pr hF hF'
      ⟨fun d => f ⟨d.1.1, d.2⟩, cf.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _), fun x y => ef ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩⟩)
  obtain ⟨a', b', sV⟩ := X.sq.2 ⟨V, oV⟩ p pp
  have fin := v1_fin (V := V) fun H hH => (h𝓗 H hH).1
  have hs : ∀ H ∈ fin.toFinset, IsLineSubgroup X U.toSubgroup V l H := fun H hH => h𝓗 H (fin.mem_toFinset.1 hH)
  have up := v1_up hy fin.toFinset hs (fun g a b sf => om p V g a b X.odd sf) ⟨_, a', b', sV⟩ f1 f2 n
  rw [fin.coe_toFinset] at up
  refine ⟨up, fin, v1_ind hy h𝓗, fun S hS => ?_⟩
  have := v1_dec hy fin.toFinset hs S hS
  rwa [fin.coe_toFinset] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
