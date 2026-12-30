import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.FundamentalDomain
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitCounting.OrbitStabilizerVolume
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem volume_identity : OrbitVolumeFormula := by
  intro A X Om _ _ _ _ U Γ dg dX a f hf hdX ha hK hfin hidx
  obtain ⟨⟨hinv, T, hT⟩, hst⟩ := hf
  set m := (dg a).toAdd with hmd
  have hm0 : m ≠ 0 := by omega
  obtain ⟨R0, hR1, hR2⟩ := exists_finset_orbit_representatives (G := A) f T hT
  set R := R0.filter (fun r => f r ≠ 0) with hRd
  have hR1' : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ g : A, g • r1 = r2 → r1 = r2 := fun r1 h1 r2 h2 =>
    hR1 r1 (Finset.mem_filter.1 h1).1 r2 (Finset.mem_filter.1 h2).1
  have hR2' : ∀ x, f x ≠ 0 → ∃ g : A, g • x ∈ R := fun x hx => by
    obtain ⟨g, hg⟩ := hR2 x hx
    exact ⟨g, Finset.mem_filter.2 ⟨hg, by rw [hinv]; exact hx⟩⟩
  have hfR : ∀ r ∈ R, f r ≠ 0 := fun r hr => (Finset.mem_filter.1 hr).2
  have hfinS : ∀ r, f r ≠ 0 → Finite ↥(Γ ⊓ stabilizer A r) := fun r hr =>
    Finite.of_injective (fun y : ↥(Γ ⊓ stabilizer A r) =>
      (⟨y.1, (hst r hr).1 y.2.2, y.2.1⟩ : ↥(U ⊓ Γ)))
      (fun y1 y2 h => Subtype.ext (congrArg (fun z : ↥(U ⊓ Γ) => (z : A)) h))
  have hidx1 : ∀ r, f r ≠ 0 → (Γ ⊔ stabilizer A r ⊔ Subgroup.zpowers a).index ≠ 0 := by
    intro r hr h0
    have e := index_sup_zpowers_mul_card_inf_eq U Γ (stabilizer A r) dg a (hst r hr).1 hK hm0
    rw [h0, zero_mul, relIndex_stabilizer_eq_ncard_orbit] at e
    haveI := hfinS r hr
    have h1 : (orbit U r).ncard ≠ 0 :=
      (Set.ncard_pos (hst r hr).2).2 ⟨r, mem_orbit_self r⟩ |>.ne'
    have h2 : Nat.card ↥(Γ ⊓ stabilizer A r) ≠ 0 := Nat.card_pos.ne'
    exact (mul_ne_zero (mul_ne_zero hidx h1) h2) e.symm
  have hW : ∀ r, f r ≠ 0 → ∀ t : ℤ, ∃ W : Finset X, (∀ x ∈ W, ∃ c : A, c • r = x) ∧
      (∀ x ∈ W, t ≤ dX x ∧ dX x < t + m) ∧
      (∀ x1 ∈ W, ∀ x2 ∈ W, ∀ γ : Γ, γ • x1 = x2 → x1 = x2) ∧
      (∀ c : A, t ≤ dX (c • r) → dX (c • r) < t + m → ∃ γ : Γ, γ • (c • r) ∈ W) ∧
      W.card = (Γ ⊔ stabilizer A r ⊔ Subgroup.zpowers a).index :=
    fun r hr t => exists_finite_window_card_eq_index U Γ dg dX a r t (fun c => hdX c r hr) ha hK (hidx1 r hr)
  choose! W hW1 hW2 hW3 hW4 hW5 using hW
  have hdXΓ : ∀ (γ : Γ) x, f x ≠ 0 → dX (γ • x) = dX x := by
    intro γ x hx
    rw [Subgroup.smul_def, hdX _ _ hx, MonoidHom.mem_ker.1 (hK (le_sup_right (a := U) γ.2)),
      toAdd_one, add_zero]
  have hindinv : ∀ d (γ : Γ) x, {x | dX x = d}.indicator f (γ • x) = {x | dX x = d}.indicator f x := by
    intro d γ x
    have hfγ : f (γ • x) = f x := by rw [Subgroup.smul_def, hinv]
    by_cases hx : f x = 0
    · rw [Set.indicator_apply_eq_zero.2 (fun _ => hfγ.trans hx),
        Set.indicator_apply_eq_zero.2 (fun _ => hx)]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hdXΓ γ x hx, hfγ]
  have hstabΓ : ∀ x, f x ≠ 0 → Finite (stabilizer Γ x) := fun x hx =>
    Finite.of_injective (fun g : stabilizer Γ x =>
      (⟨g.1.1, (hst x hx).1 (mem_stabilizer_iff.2 (mem_stabilizer_iff.1 g.2)), g.1.2⟩ : ↥(U ⊓ Γ)))
      (fun g1 g2 h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(U ⊓ Γ) => (z : A)) h)))
  have hind : ∀ d x, {x | dX x = d}.indicator f x ≠ 0 → f x ≠ 0 ∧ dX x = d := by
    intro d x hx
    by_cases h : dX x = d
    · exact ⟨by rwa [Set.indicator_of_mem (s := {x | dX x = d}) h] at hx, h⟩
    · exact absurd (Set.indicator_of_notMem (s := {x | dX x = d}) h f) hx
  have cover : ∀ t x, f x ≠ 0 → t ≤ dX x → dX x < t + m → ∃ r ∈ R, ∃ γ : Γ, γ • x ∈ W r t := by
    intro t x hx h1 h2
    obtain ⟨g, hg⟩ := hR2' x hx
    have hx' : g⁻¹ • (g • x) = x := inv_smul_smul g x
    obtain ⟨γ, hγ⟩ := hW4 _ (hfR _ hg) t g⁻¹ (by rw [hx']; exact h1) (by rw [hx']; exact h2)
    exact ⟨_, hg, γ, by rw [hx'] at hγ; exact hγ⟩
  refine ⟨fun d => ⟨⟨hindinv d, ⟨R.biUnion fun r => W r d, fun x hx => ?_⟩⟩, fun x hx =>
    hstabΓ x (hind d x hx).1⟩, ?_⟩
  · obtain ⟨h0, hd⟩ := hind d x hx
    obtain ⟨r, hr, γ, hγ⟩ := cover d x h0 (by omega) (by omega)
    exact ⟨γ, Finset.mem_biUnion.2 ⟨r, hr, hγ⟩⟩
  · set Rw := R.biUnion fun r => W r 0 with hRw
    have hsep : ∀ r1 ∈ R, ∀ r2 ∈ R, ∀ x1 ∈ W r1 0, ∀ x2 ∈ W r2 0, ∀ γ : Γ, γ • x1 = x2 →
        r1 = r2 ∧ x1 = x2 := by
      intro r1 h1 r2 h2 x1 hx1 x2 hx2 γ h
      obtain ⟨c1, rfl⟩ := hW1 r1 (hfR r1 h1) 0 x1 hx1
      obtain ⟨c2, rfl⟩ := hW1 r2 (hfR r2 h2) 0 x2 hx2
      have e : r1 = r2 := hR1' r1 h1 r2 h2 (c2⁻¹ * ((γ : A) * c1)) (by
        rw [mul_smul, mul_smul, ← Subgroup.smul_def, h, inv_smul_smul])
      subst e
      exact ⟨rfl, hW3 r1 (hfR r1 h1) 0 _ hx1 _ hx2 γ h⟩
    have hRw1 : ∀ x1 ∈ Rw, ∀ x2 ∈ Rw, ∀ γ : Γ, γ • x1 = x2 → x1 = x2 := by
      intro x1 h1 x2 h2 γ h
      obtain ⟨r1, hr1, hx1⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨r2, hr2, hx2⟩ := Finset.mem_biUnion.1 h2
      exact (hsep r1 hr1 r2 hr2 x1 hx1 x2 hx2 γ h).2
    have hgs : ∀ d ∈ Finset.Ico 0 m, gs Γ ({x | dX x = d}.indicator f)
        = ∑ x ∈ Rw.filter (fun x => dX x = d), f x / (Nat.card (stabilizer Γ x) : Om) := by
      intro d hd
      rw [Finset.mem_Ico] at hd
      unfold gs
      refine (finsum_orbit_eq_sum_representatives (G := Γ) (fun x => {x | dX x = d}.indicator f x
        / (Nat.card (stabilizer Γ x) : Om)) ?_ (Rw.filter (fun x => dX x = d)) ?_ ?_).trans ?_
      · intro γ x
        rw [hindinv, card_stabilizer_smul₂]
      · intro x1 h1 x2 h2 γ h
        exact hRw1 x1 (Finset.mem_filter.1 h1).1 x2 (Finset.mem_filter.1 h2).1 γ h
      · intro x hx
        have hx' : {x | dX x = d}.indicator f x ≠ 0 := fun h => hx (by rw [h, zero_div])
        obtain ⟨h0, hdx⟩ := hind d x hx'
        obtain ⟨r, hr, γ, hγ⟩ := cover 0 x h0 (by omega) (by omega)
        refine ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨r, hr, hγ⟩, ?_⟩⟩
        rw [hdXΓ γ x h0, hdx]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.indicator_of_mem (s := {x | dX x = d}) (Finset.mem_filter.1 hx).2]
    have hos : os U f = ∑ r ∈ R, f r * ((orbit U r).ncard : Om) := by
      unfold os
      refine finsum_orbit_eq_sum_representatives (G := A) (fun x => f x * ((orbit U x).ncard : Om)) ?_ R hR1' ?_
      · intro g x
        rw [hinv, ncard_orbit_smul]
      · intro x hx
        exact hR2' x (fun h => hx (by simp [h]))
    rw [Finset.sum_congr rfl hgs, Finset.sum_fiberwise_of_maps_to (fun x hx => by
      obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.1 hx
      have := hW2 r (hfR r hr) 0 x hx
      exact Finset.mem_Ico.2 ⟨this.1, by omega⟩), hRw, Finset.sum_biUnion, hos, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hs : ∀ x ∈ W r 0, f x / (Nat.card (stabilizer Γ x) : Om)
          = f r / (Nat.card (stabilizer Γ r) : Om) := by
        intro x hx
        obtain ⟨c, rfl⟩ := hW1 r (hfR r hr) 0 x hx
        rw [hinv, stabilizer_subgroup_smul_eq]
      rw [Finset.sum_congr rfl hs, Finset.sum_const, hW5 r (hfR r hr) 0, nsmul_eq_mul]
      have e := index_sup_zpowers_mul_card_inf_eq U Γ (stabilizer A r) dg a (hst r (hfR r hr)).1 hK hm0
      rw [relIndex_stabilizer_eq_ncard_orbit, ← card_stabilizer_subgroup_eq_card_inf] at e
      haveI := hfinS r (hfR r hr)
      have h3 : (Nat.card (stabilizer Γ r) : Om) ≠ 0 := by
        rw [card_stabilizer_subgroup_eq_card_inf]
        exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
      have h4 : (Nat.card ↥(U ⊓ Γ) : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
      have e' : ((Γ ⊔ stabilizer A r ⊔ Subgroup.zpowers a).index : Om) * (Nat.card ↥(U ⊓ Γ) : Om)
          = ((U ⊔ Γ ⊔ Subgroup.zpowers a).index : Om) * ((orbit U r).ncard : Om)
            * (Nat.card (stabilizer Γ r) : Om) := by exact_mod_cast e
      field_simp
      linear_combination (f r) * e'
    · intro r1 h1 r2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have := hsep r1 h1 r2 h2 x hx1 x hx2 1 (one_smul _ _)
      exact hne this.1
