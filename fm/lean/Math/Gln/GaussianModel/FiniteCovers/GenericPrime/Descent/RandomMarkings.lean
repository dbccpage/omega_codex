import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.FlagGain
import Gln.GaussianModel.FiniteCovers.Probes.Average

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Filter Function
open Set hiding pair_comm
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {ψ : Z → ℝ} {T C K : Type} [Fintype T] [Fintype C] [DecidableEq C]
  [Fintype K]

theorem mass_pos (o : IsOpenProfile ψ) {z} (h : ψ z ≠ 0) : 0 < mass ψ :=
  (integral_pos_iff_support_of_nonneg o.nonneg o.profile.integrable).2 <|
    ((o.lsc.isOpen_preimage 0).measure_pos _ ⟨z, (o.nonneg z).lt_of_ne' h⟩).trans_le (measure_mono fun _ k => ne_of_gt k)

variable (P ψ T) in
structure Family where
  M : T → Marking P
  m : Z → L.SubspaceFlag
  ψ_eq (t) : (M t).ψ = ψ
  const (t z) : P.Const ((M t).N z)
  constW (z) : (m z).In P.ConstW
  carries {z} : ψ z ≠ 0 → Carries (mass ψ) (fun t => (M t).N z) (m z)

namespace Family
variable (F : Family P ψ T) {R : L.SubspaceFlag}

def var : ℝ := 𝔼 t, (F.M t).var

theorem var_nonneg : 0 ≤ F.var := Finset.expect_nonneg fun _ _ => Marking.var_nonneg _

theorem pair_eq {z} (h : ψ z ≠ 0) (r : R.mean = 0) : pair R (F.m z) = mass ψ * 𝔼 t, R.meanOn ((F.M t).N z) := F.carries h .id R r

theorem compare [Nonempty T] [Nonempty K] (F' : Family P ψ (C → K)) (pos : 0 < mass ψ) {c : Z → C} (step : Stepwise c)
    (loc : ∀ t u z, t (c z) = u (c z) → (F'.M t).N z = (F'.M u).N z) {μ η η' ε e : ℝ} (small : ∀ j, ∫ z, ψ z * (if c z = j then 1 else 0) ≤ μ)
    (r : R.In P.ConstW) (r0 : R.mean = 0) {U : Set Site} (o : ∀ t z, On U ((F'.M t).N z)) (o' : R.In (On Uᶜ ·)) (pη : 0 ≤ η + η') (pε : 0 < ε)
    (near : ∀ z, ψ z ≠ 0 → ∃ m : L.SubspaceFlag, m.In P.ConstW ∧ m.In (On U ·) ∧ d2 (F'.m z) m ≤ η' ∧ d2 (F.m z + R) (m + R) ≤ η)
    (blind : ∀ᶠ y in P.c.generic, 𝔼 t, pair ((F.M t).avg y) R ≤ e) :
    ε * ((1 - ε - (η + η')) * F'.var - (η + η') - 4 * mass ψ * μ - F.var) ≤ 2 * (η * ‖R‖ + e) := by
  classical
  have prof : IsOpenProfile ψ := F.ψ_eq (Classical.arbitrary T) ▸ Marking.profile _
  let M := Sum.elim F.M F'.M
  have same (t) : (M t).ψ = ψ := t.rec F.ψ_eq F'.ψ_eq
  have const (t z) : P.ConstW ((M t).N z) := ⟨t.rec (F.const · z) (F'.const · z), Marking.inW ..⟩
  obtain ⟨I, _, V, z, part, ne, mem, val⟩ : ∃ (I : Type) (_ : Fintype I) (V : I → Set Z) (z : I → Z), IsPartition ψ .univ V ∧ (∀ i, ψ (z i) ≠ 0) ∧
      (∀ i, z i ∈ V i) ∧ ∀ i, ∀ y ∈ V i, c y = c (z i) ∧ ∀ t, (M t).N y = (M t).N (z i) := by
    let f z := (c z, fun t => (M t).N z)
    have s : Stepwise f := step.prod (.pi fun t => (M t).stepwise)
    let I := {i | ∃ z ∈ cellOf f i, ψ z ≠ 0}
    have fin : I.Finite := s.finite.subset fun i ⟨z, h, _⟩ => ⟨z, eq_of_mem_cellOf h⟩
    choose z mem ne using fun i : I => i.2
    refine ⟨I, fin.fintype, fun i => cellOf f i, z, ⟨fun _ => isOpen_cellOf .., fun i _ j _ n => disjoint_left.2 fun y a b =>
      n (Subtype.ext ((eq_of_mem_cellOf a).symm.trans (eq_of_mem_cellOf b))), (s.isPartition ψ).ae.mono fun y h n => ?_⟩, ne, mem, fun i y h => ?_⟩
    · obtain ⟨i, -, h⟩ := h n
      exact ⟨⟨i, y, h, n⟩, fin.fintype.complete _, h⟩
    · simpa [f, funext_iff, -Sum.forall] using (eq_of_mem_cellOf h).trans (eq_of_mem_cellOf (mem i)).symm
  obtain ⟨y, blind, g, h⟩ := (blind.and <| P.eventually_generic.and <| eventually_all.2 fun t => (M t).eventually_good.and <| (M t).var_avg.and <|
    (M t).isShadow_avg ((same t).symm ▸ part) fun i _ y h _ => (val i y h).2 t).exists
  have cell (i) := prof.onOpen (part.isOpen i)
  have sum := part.sum_mass prof.profile.integrable
  let S (i) : Spot P (mass ψ) := ⟨y.graph ((V i).indicator ψ), ⌈mass ψ + mass ((V i).indicator ψ)⌉₊ + 1, g.regular (cell i).profile,
    g.integral (cell i).profile ▸ mass_pos (cell i) (z := z i) (by simp [mem, ne]), by simp, by
      rw [g.integral (cell i).profile]; push_cast; linarith [Nat.le_ceil (mass ψ + mass ((V i).indicator ψ))]⟩
  have μ_eq (i) : (S i).μ = mass ((V i).indicator ψ) := g.integral (cell i).profile
  have avg (t) : IsAvg S (fun i => (M t).N (z i)) (((M t).avg y).shift (-(M t).mean)) := by
    obtain ⟨g, -, s⟩ := h t
    simp only [y.map_const (const _ _).1, same] at s
    exact g.mean ▸ isAvg_of_isShadow pos.le (fun _ => const ..) s (fun t => ⟨g.rat t, g.inW t⟩) (same t ▸ g.lawSupportedIn_avg_Icc_neg_mass)
  have key := Descent.compare pos.le (fun t => avg (.inl t)) (fun t => avg (.inr t)) (by simpa only [μ_eq] using sum) pos (c := c ∘ z) (μ := μ)
    (fun t u _ => loc t u _) (fun j => le_trans ?_ (small j)) r r0 (fun t => In.shift ?_ _) o' pη pε fun i => ?_
  · simp only [(h _).2.1, pair_shift_left, r0, mul_zero, add_zero] at key
    exact key.trans (by gcongr; exact blind)
  · rw [part.integral_eq prof.profile.integrable (c := fun i => if c (z i) = j then 1 else 0) fun i _ y h _ => by rw [(val i y h).1], Finset.sum_filter]
    simp [μ_eq]
  · rw [(h _).1.avg_eq]
    exact Plane.Lat.on_flag _ fun X => let ⟨z, e⟩ := (F'.M t).stepwise.finite.mem_toFinset.1 X.2; y.on (e ▸ o t z)
  · obtain ⟨m, w, k, a, b⟩ := near _ (ne i)
    exact ⟨_, _, m, F.carries (ne i), F'.carries (ne i), a, by simp [(factors_on disjoint_compl_left).pair_eq o' k, r0], b, F.constW _, F'.constW _, w⟩

end Family
end FiniteCoverTheory.Generic.Descent
