import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Point
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Lines Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {q : Marked p}
  {W : MatRep K.toSubgroup ν k} {e : Fin (2 * half K ν) → Chain K k ν} {ℓ : ι → ν → k}
  {v : Place p}

variable (A W v) in
def lev (c : Chain K k ν) : W.localOneCocycles A v →ₗ[k] k :=
  ev c ∘ₗ LinearMap.funLeft k _ (fun g : K.toSubgroup => inK _ g.1) ∘ₗ Submodule.subtype _

omit [Fact p.Prime] [CA.IsCNL A] in
theorem lev_apply (c : Chain K k ν) (h) : lev A W v c h = c.sum fun g a => a ⬝ᵥ h.1 (inK _ g) := ev_apply _ _

omit [Fact p.Prime] [CA.IsCNL A] in
theorem lev_loc {c : Chain K k ν} (hc : ∀ g ∈ c.support, (g : 𝔾 p) ∈ v.D) {x : W.localOneCocycles A v} (h) (hx : loc v h = x.1) :
    lev A W v c x = ev c h := by
  rw [lev_apply, ev_apply, ← hx]
  exact Finsupp.sum_congr fun g hg => by rw [inK_of_mem (K := v.D ⊓ K.toSubgroup) ⟨hc g hg, g.2⟩]; rfl

theorem exists_cycle (hW : W.IsRep A S) (f : W.localOneCocycles A v →ₗ[k] k) (hf : ∀ x : W.localOneCocycles A v, x.1 ∈ W.localOneCoboundaries v → f x = 0) :
    ∃ c, IsCycle W v c ∧ lev A W v c = f := by
  have : FiniteDimensional k (W.localOneCocycles A v) := (hW.isTate v).finrank_contCocycles.1
  obtain ⟨L, hL⟩ : ∃ L : Chain K k ν →ₗ[k] Module.Dual k (W.localOneCocycles A v), ∀ c, L c = lev A W v c :=
    ⟨(evₗ K k ν).compl₂ _, fun _ => rfl⟩
  obtain ⟨c, hc, e⟩ : f ∈ (Finsupp.supported (ν → k) k {g : K.toSubgroup | g.1 ∈ v.D}).map L := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.map L _), Submodule.mem_dualAnnihilator]
    refine fun x hx => hf x ⟨0, funext fun g => ?_⟩
    rw [map_zero]
    refine (dotProduct_eq_zero _ fun a => ?_).symm
    have := (Submodule.mem_dualCoannihilator _).1 hx _ ⟨.single (toK g) a, Finsupp.single_mem_supported _ _ g.2.1, rfl⟩
    simpa [hL, lev_apply, dotProduct_comm] using this
  rw [hL] at e
  refine ⟨c, ⟨fun g hg => hc hg, mem_closed'.1 (mem_closed.2 fun x => ?_)⟩, e⟩
  rw [← lev_loc (fun g hg => hc hg) (x := ⟨_, (hW.isTate v).cobd_mem x⟩) (cobd W.lin x) rfl, e, hf _ ⟨x, rfl⟩]

theorem finrank_loc (hW : W.IsRep A S) (inv : localInv W.lin v = ⊥ ∧ localInv (W.tate A).lin v = ⊥) : W.localOneCoboundaries v ≤ W.localOneCocycles A v ∧
    finrank k (W.localOneCocycles A v) = finrank k (W.localOneCoboundaries v) + Dual.pDeg K v * Fintype.card ν :=
  ⟨fun _ ⟨x, h⟩ => h ▸ (hW.isTate v).cobd_mem x, by
    rw [(hW.isTate v).finrank_contCocycles.2, invariants_loc, inv.2, finrank_bot, D.Cond.finrank_cobd' ((invariants_loc v).trans inv.1)]; ring⟩

section
variable (hW : W.IsRep A S) {c : κ → Chain K k ν} (hc : ∀ i, IsCycle W v (c i)) {x : κ → W.localOneCocycles A v}
  (hx : ∀ i j, lev A W v (c j) (x i) = if j = i then 1 else 0)

omit [Fact p.Prime] [CA.IsCNL A] in
theorem lev_bd {c} (hc : IsCycle W v c) {h : W.localOneCocycles A v} (hh : h.1 ∈ W.localOneCoboundaries v) : lev A W v c h = 0 :=
  let ⟨y, hy⟩ := hh; (lev_loc hc.mem (cobd W.lin y) hy).trans (mem_closed.1 (mem_closed'.2 hc.zero) y)

include hW hc hx

theorem card_le (inv : localInv W.lin v = ⊥ ∧ localInv (W.tate A).lin v = ⊥) : Fintype.card κ ≤ Dual.pDeg K v * Fintype.card ν ∧
    (Fintype.card κ = Dual.pDeg K v * Fintype.card ν → ∀ h, (∀ i, lev A W v (c i) h = 0) → h.1 ∈ W.localOneCoboundaries v) := by
  have : FiniteDimensional k (W.localOneCocycles A v) := (hW.isTate v).finrank_contCocycles.1
  obtain ⟨le, h1⟩ := finrank_loc hW inv
  let L := LinearMap.pi fun i => lev A W v (c i)
  have h2 := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun y => ⟨∑ i, y i • x i, funext fun j => by simp [L, hx]⟩, finrank_top,
    finrank_fintype_fun_eq_card, ← Submodule.finrank_map_subtype_eq] at h2
  have h3 : W.localOneCoboundaries v ≤ (LinearMap.ker L).map (Submodule.subtype _) := fun h hh => ⟨⟨h, le hh⟩, funext fun i => lev_bd (hc i) hh, rfl⟩
  exact ⟨by linarith [Submodule.finrank_mono h3], fun _ h hh =>
    (Submodule.eq_of_le_of_finrank_le h3 (by linarith)).ge ⟨h, funext hh, rfl⟩⟩

theorem local_dual (h0 : ∀ h, (∀ i, lev A W v (c i) h = 0) → h.1 ∈ W.localOneCoboundaries v) :
    ∃ c' : κ → Chain K k ν, (∀ i, IsCycle (W.tate A) v (c' i)) ∧ (∀ y : κ → k, ∃ b, ∀ i, lev A (W.tate A) v (c' i) b = y i) ∧
      ∀ T, ∀ h ∈ W.cocycles A T, ∀ b ∈ (W.tate A).cocycles A T, pair A (loc v h) (loc v b) = ∑ i, ev (c i) h * ev (c' i) b := by
  have t := hW.isTate v
  obtain ⟨F, hF⟩ : ∃ F : W.localOneCocycles A v →ₗ[k] (W.tate A).localOneCocycles A v →ₗ[k] k, ∀ h b, F h b = pair A h.1 b.1 := ⟨t.form k, t.form_apply⟩
  choose c' hc' e using fun i => exists_cycle ((hW.mono (Set.subset_univ _)).tate (Set.subset_univ _)) (F (x i)) fun b ⟨y, hy⟩ => by
    rw [hF, ← hy]; exact t.pair_cobd' (x i).2 y
  refine ⟨c', hc', fun y => ?_, fun T h hh b hb => ?_⟩
  · have : Function.Surjective (LinearMap.pi fun i => F (x i)) := by
      rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero, (dotProductEquiv k κ).surjective.forall]
      refine fun a ha => (LinearEquiv.map_eq_zero_iff _).2 (funext fun i => ?_)
      have := lev_bd (hc i) (t.mem_range_cobd (∑ i, a i • x i).2 fun b hb => (hF _ ⟨b, hb⟩).symm.trans (by
        simpa [dotProduct] using LinearMap.congr_fun ha ⟨b, hb⟩))
      simpa [hx] using this
    exact (this y).imp fun b hb i => by rw [e, ← hb]; rfl
  · have : ∀ h b, F h b = ∑ i, lev A W v (c i) h * lev A _ v (c' i) b := fun h b => by
      obtain ⟨y, hy⟩ := h0 (h - ∑ i, lev A W v (c i) h • x i) (by simp [hx])
      have : F (h - ∑ i, lev A W v (c i) h • x i) b = 0 := by rw [hF, ← hy]; exact t.pair_cobd y b.2
      simpa [e, sub_eq_zero] using this
    refine ((hF ⟨_, loc_mem hh v⟩ ⟨_, loc_mem hb v⟩).symm.trans (this _ _)).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [lev_loc (hc i).mem h rfl, lev_loc (hc' i).mem b rfl]
end

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
theorem exists_reps_through (hS : IsPrimeSet K S) {v : κ → Place p} (hv : ∀ i, v i ∈ S) (h : ∀ i j, v j ∈ (v i).prime K → v j = v i) :
    ∃ (n : ℕ) (w : Fin n → Place p) (a : κ → Fin n), IsReps K S w ∧ v = w ∘ a := by
  obtain ⟨n, w, hw⟩ := hS.exists_reps
  have : ∀ j, ∃ g ∈ K.toSubgroup, ∀ i, v i ∈ (w j).prime K → v i = g • w j := fun j => by
    by_cases H : ∃ i, v i ∈ (w j).prime K
    · obtain ⟨i, hi⟩ := H
      have ⟨g, hg⟩ := hi
      exact ⟨g, hg.1, fun i' hi' => hg.2 ▸ h _ _ (Place.prime_eq_of_mem hi ▸ hi')⟩
    · exact ⟨1, one_mem _, fun i hi => (H ⟨i, hi⟩).elim⟩
  choose g hg e using this
  choose a ha using fun i => hw.surj _ (hv i)
  refine ⟨n, fun j => g j • w j, a, ⟨fun j => hS.stable _ (hg j) _ (hw.mem j), fun x hx => ?_, fun i j x hx H =>
    hw.inj i j ((g j)⁻¹ * x * g i) (mul_mem (mul_mem (inv_mem (hg j)) hx) (hg i)) (by simp [mul_smul, H])⟩, funext fun i => e _ _ (ha i)⟩
  obtain ⟨j, y, hy, rfl⟩ := hw.surj x hx
  exact ⟨j, y * (g j)⁻¹, mul_mem hy (inv_mem (hg j)), by simp [mul_smul]⟩

variable (hK : TotallyComplex K.toSubgroup) (hW : W.IsRep A S)
  (inv : ∀ w ∈ pPlaces p, localInv W.lin w = ⊥ ∧ localInv (W.tate A).lin w = ⊥) (he : Indep A W e)

include hK in
omit [DecidableEq ν] in
theorem sum_deg {v : ι → Place p} (hv : IsReps K (pPlaces p) v) : ∑ j, Dual.pDeg K (v j) * Fintype.card ν = 2 * half K ν := by
  rw [← Finset.sum_mul, Selmer.sum_pDeg_level (isLevel_pPlaces _) hv, half, mul_left_comm, Nat.mul_div_cancel' (Selmer.two_dvd_index hK), mul_comm]

include hK hW inv he

theorem exists_blocks : ∃ (n : ℕ) (v : Fin n → Place p) (a : Fin (2 * half K ν) → Fin n), IsReps K (pPlaces p) v ∧ ∀ j,
    ∃ x : {i // a i = j} → W.localOneCocycles A (v j), (∀ i : {i // a i = j}, IsCycle W (v j) (e i)) ∧
      (∀ i i' : {i // a i = j}, lev A W (v j) (e i') (x i) = if i' = i then 1 else 0) ∧
      ∀ h, (∀ i : {i // a i = j}, lev A W (v j) (e i) h = 0) → h.1 ∈ W.localOneCoboundaries (v j) := by
  obtain ⟨v, h1, h2, h3⟩ := he
  obtain ⟨n, v, a, hv, rfl⟩ := exists_reps_through (isLevel_pPlaces K.toSubgroup).toIsPrimeSet (fun i => (h1 i).1) h2
  have hc : ∀ j (i : {i // a i = j}), IsCycle W (v j) (e i) := by rintro _ ⟨i, rfl⟩; exact (h1 i).2
  have : ∀ j (i : {i // a i = j}), ∃ x, ∀ i' : {i // a i = j}, lev A W (v j) (e i') x = if i' = i then 1 else 0 := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨h, hh, H⟩ := h3 i
    exact ⟨⟨h, hh⟩, fun i' => (lev_apply _ _).trans ((H i' (congrArg v i'.2)).trans (by simp [Subtype.ext_iff]))⟩
  choose x hx using this
  have H := fun j => card_le hW (hc j) (hx j) (inv _ (hv.mem j))
  refine ⟨n, v, a, hv, fun j => ⟨x j, hc j, hx j, (H j).2 ((Finset.sum_eq_sum_iff_of_le fun j _ => (H j).1).1 ?_ j (Finset.mem_univ j))⟩⟩
  rw [sum_deg hK hv, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv a), Fintype.card_fin]

theorem detects {h} (hh : h ∈ W.cocycles A T) (h0 : ∀ i, ev (e i) h = 0) : h ∈ trivialOn W.lin (pPlaces p) := by
  obtain ⟨n, v, a, hv, H⟩ := exists_blocks hK hW inv he
  choose x hc _ H using H
  exact (mem_trivialOn_iff hh hv).2 fun j => H j ⟨_, loc_mem hh _⟩ fun i => (lev_loc (hc j i).mem h rfl).trans (h0 i)

theorem exists_dual : ∃ (e' : Fin (2 * half K ν) → Chain K k ν) (n : ℕ) (v : Fin n → Place p), Indep A (W.tate A) e' ∧
    IsReps K (pPlaces p) v ∧ ∀ T, ∀ h ∈ W.cocycles A T, ∀ b ∈ (W.tate A).cocycles A T,
      ∑ j, pair A (loc (v j) h) (loc (v j) b) = ∑ i, ev (e i) h * ev (e' i) b := by
  obtain ⟨n, v, a, hv, H⟩ := exists_blocks hK hW inv he
  choose x hc hx H using H
  choose c h1 h2 h3 using fun j => local_dual hW (hc j) (hx j) (H j)
  obtain ⟨e', rfl⟩ : ∃ e' : Fin (2 * half K ν) → Chain K k ν, c = fun _ i => e' i.1 :=
    ⟨fun i => c _ ⟨i, rfl⟩, funext₂ <| by rintro _ ⟨i, rfl⟩; rfl⟩
  refine ⟨e', n, v, ⟨fun i => v (a i), fun i => ⟨hv.mem _, h1 _ ⟨i, rfl⟩⟩, fun i j ⟨g, hg, h⟩ => congrArg v (hv.inj _ _ g hg h).symm,
    fun i => ?_⟩, hv, fun T h hh b hb => ?_⟩
  · obtain ⟨b, hb⟩ := h2 (a i) fun j => if j.1 = i then 1 else 0
    exact ⟨b.1, b.2, fun j h => (lev_apply _ b).symm.trans (hb ⟨j, hv.inj _ _ 1 (one_mem _) ((one_smul _ _).trans h)⟩)⟩
  · rw [← Fintype.sum_fiberwise a]
    exact Finset.sum_congr rfl fun j _ => h3 j T h hh b hb

end ArtinSoluble.L.Rep.Point
