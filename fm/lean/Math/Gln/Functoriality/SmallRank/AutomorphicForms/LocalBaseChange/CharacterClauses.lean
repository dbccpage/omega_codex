import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem rk_chars {x : Pt} (Z : Multiset (Chr x)) (hZ : ∀ ψ ∈ Z, Continuous ψ) : rk (Z.map ch) = Z.card := by
  rw [rk, Multiset.map_map]
  rw [Multiset.map_congr rfl fun ψ hψ => (show (dm ∘ ch) ψ = 1 from dim_charClass (hZ ψ hψ))]
  simp
theorem count_map_charClass {x : Pt} (Z : Multiset (Chr x)) (μ : Chr x) : (Z.map ch).count (ch μ) = Z.count μ :=
  Multiset.count_map_eq_count' _ _ charClass_injective _
theorem sum_ite_filter {α β : Type*} [DecidableEq β] (X : Multiset α) (f : α → β) (b : β) :
    (X.map fun a => if f a = b then 1 else 0).sum = (X.filter fun a => b = f a).card := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    by_cases h : f a = b
    · simp [h]; omega
    · simp [h, Ne.symm h]
theorem clD (LG : GammaComparisonOverExtensions) (hgl : Glob) (WO : WeakLiftFormalProperties) (P : AutomorphicTensorProduct.Places) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {B : Isob k'} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (hB : IsWeakAutomorphicInduction C.le B A) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (X : Multiset (Chr (ptV k v))) (hX : ∀ χ ∈ X, Continuous χ)
    (e : isobaricSupport B w = X.map fun χ => ch (cN C.le w χ)) :
    isobaricSupport A v = X.bind fun χ => (Finset.range d).val.map fun j => ch (χ * lch η v ^ j) := by
  set Y := X.bind fun χ => (Finset.range d).val.map fun j => ch (χ * lch η v ^ j)
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have hc : ∀ μ : Chr (ptV k v), Continuous μ → (isobaricSupport A v).count (ch μ) = Y.count (ch μ) := by
    intro μ hμ
    rw [count_support_automorphicInduction LG hgl WO uB uA hB hw μ hμ, e, Multiset.count_map]
    rw [Multiset.filter_congr (q := fun ψ => cN C.le w μ = cN C.le w ψ) fun ψ _ => charClass_injective.eq_iff,
      orbit_card P C dp hw X hX μ hμ, Multiset.count_bind]
    have h1 : ∀ χ ∈ X, ((Finset.range d).val.map fun j => ch (χ * lch η v ^ j)).count (ch μ) =
        if cN C.le w χ = cN C.le w μ then 1 else 0 := by
      intro χ hχ
      rw [show ((Finset.range d).val.map fun j => ch (χ * lch η v ^ j)) =
        ((Finset.range d).val.map fun j => χ * lch η v ^ j).map ch by rw [Multiset.map_map]; rfl, count_map_charClass,
        Multiset.count_map]
      have := orbit_card P C dp hw {μ} (by simpa using hμ) χ (hX χ hχ)
      simp only [Multiset.filter_singleton, Multiset.count_singleton] at this
      rw [Finset.sum_boole, Finset.card_def, Finset.filter_val, Finset.range_val] at this
      split_ifs at this with hh
      · rw [if_pos hh]; simpa [Finset.filter_val, eq_comm] using this.symm
      · rw [if_neg hh]; simpa [Finset.filter_val, eq_comm] using this.symm
    rw [Multiset.map_congr rfl h1, sum_ite_filter]
    exact (orbit_card P C dp hw X hX μ hμ).symm
  have hZc : ∀ ψ ∈ X.bind (fun χ => (Finset.range d).val.map fun j => χ * lch η v ^ j), Continuous ψ := by
    intro ψ hψ
    obtain ⟨χ, hχ, h'⟩ := Multiset.mem_bind.1 hψ
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 h'
    exact (hX χ hχ).mul ((BaseChangeAndInduction.continuous_heckeChar_localChar η v).pow j)
  have hY : Y = (X.bind fun χ => (Finset.range d).val.map fun j => χ * lch η v ^ j).map ch := by
    simp only [Y, Multiset.map_bind, Multiset.map_map]; rfl
  have hle : Y ≤ isobaricSupport A v := Multiset.le_iff_count.2 fun a => by
    by_cases ha : a ∈ Y
    · rw [hY] at ha
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 ha
      rw [hc μ (hZc μ hμ)]
    · rw [Multiset.count_eq_zero.2 ha]; exact Nat.zero_le _
  refine eq_of_le_rk hle (le_of_eq ?_) (allCuspidal_isobaricSupport_of_global hgl A v)
  have hr : rank A = rank B * k.relfinrank k' := ((WO k k' C.le A A B B).1 hB).2.1
  have hb : rank B = X.card := by
    rw [← rank_isobaricSupport_eq_rank hgl B w, e, show (X.map fun χ => ch (cN C.le w χ)) = (X.map (cN C.le w)).map ch by
      rw [Multiset.map_map]; rfl, rk_chars _ (fun ψ hψ => by
        obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hψ; exact BaseChangeAndInduction.continuous_compNorm hwv (hX χ hχ)), Multiset.card_map]
  rw [rank_isobaricSupport_eq_rank hgl, hr, hb, AutomorphicTensorProduct.relfinrank_cyc C dp, hY, rk_chars _ hZc, Multiset.card_bind]
  simp [mul_comm]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem pow_zero' {x : Pt} (a : Chr x) : a ^ (0 : ℕ) = 1 := pow_zero a
theorem ps_chars {x : Pt} {S : Multiset (Cl x)} (h : PS S) : ∃ X : Multiset (Chr x), (∀ χ ∈ X, Continuous χ) ∧ S = X.map ch := by
  let f : Cl x → Chr x := fun a => if h : dm a = 1 then (exists_charClass_of_dim_eq_one h).choose else 1
  refine ⟨S.map f, fun χ hχ => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hχ
    simp only [f, dif_pos (h a ha)]; exact (exists_charClass_of_dim_eq_one (h a ha)).choose_spec.1
  · rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id S]
    refine Multiset.map_congr rfl fun a ha => ?_
    simp only [Function.comp_apply, f, dif_pos (h a ha), id]
    exact (exists_charClass_of_dim_eq_one (h a ha)).choose_spec.2.symm
theorem clA (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) (P : AutomorphicTensorProduct.Places) {d s σ η} (C : CycExt k k' d s σ η)
    (dp : d.Prime) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hA : WBC C.le A A')
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) (hps : PS (isobaricSupport A v)) : IsLocalCharacterBaseChange C.le (isobaricSupport A v) (isobaricSupport A' w) := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  obtain ⟨X, hX, hS⟩ := ps_chars hps
  refine ⟨X, hX, hS, ?_⟩
  have hYc : ∀ ψ ∈ X.map (cN C.le w), Continuous ψ := fun ψ hψ => by
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hψ; exact BaseChangeAndInduction.continuous_compNorm hwv (hX χ hχ)
  have hY : (X.map fun χ => ch (cN C.le w χ)) = (X.map (cN C.le w)).map ch := by rw [Multiset.map_map]; rfl
  have hle : (X.map fun χ => ch (cN C.le w χ)) ≤ isobaricSupport A' w := Multiset.le_iff_count.2 fun a => by
    by_cases ha : a ∈ X.map fun χ => ch (cN C.le w χ)
    · obtain ⟨χ0, h0, rfl⟩ := Multiset.mem_map.1 ha
      rw [count_charClass_compNorm_baseChange LG hgl hP WO C dp uA uA' hA hw χ0 (hX χ0 h0), Multiset.count_map,
        Multiset.filter_congr (q := fun ψ => cN C.le w χ0 = cN C.le w ψ) fun ψ _ => charClass_injective.eq_iff,
        orbit_card P C dp hw X hX χ0 (hX χ0 h0), hS]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => (count_map_charClass X _).symm)
    · rw [Multiset.count_eq_zero.2 ha]; exact Nat.zero_le _
  refine eq_of_le_rk hle (le_of_eq ?_) (allCuspidal_isobaricSupport_of_global hgl A' w)
  rw [rank_isobaricSupport_eq_rank hgl, ((WO k k' C.le A A A' A').2 hA).2.1, ← rank_isobaricSupport_eq_rank hgl A v, hS, rk_chars X hX, hY, rk_chars _ hYc,
    Multiset.card_map]
theorem clB (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) (P : AutomorphicTensorProduct.Places) {d s σ η} (C : CycExt k k' d s σ η)
    (dp : d.Prime) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hA : WBC C.le A A')
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (hch : ∀ a ∈ isobaricSupport A' w, ∃ χ : Chr (ptV k v), Continuous χ ∧ a = ch (cN C.le w χ)) : PS (isobaricSupport A v) := by
  let g : Cl (ptV k' w) → Chr (ptV k v) := fun a => if h : ∃ χ : Chr (ptV k v), Continuous χ ∧ a = ch (cN C.le w χ)
    then h.choose else 1
  have hg : ∀ a ∈ isobaricSupport A' w, Continuous (g a) ∧ a = ch (cN C.le w (g a)) := fun a ha => by
    simp only [g, dif_pos (hch a ha)]; exact (hch a ha).choose_spec
  set X := (isobaricSupport A' w).map g
  have hX : ∀ χ ∈ X, Continuous χ := fun χ hχ => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hχ; exact (hg a ha).1
  have e : isobaricSupport A' w = X.map fun χ => ch (cN C.le w χ) := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (isobaricSupport A' w)]
    exact Multiset.map_congr rfl fun a ha => (hg a ha).2
  have uη := isUnitaryHeckeCharacter_of_cyclic C dp.ne_zero
  have hI : IsWeakAutomorphicInduction C.le A' (twistOrbitSum η d A) := ((hP k k' d s σ η C dp A A A' A' uA uA uA' uA').1 hA).2.2.2.2
  have hD := clD LG hgl WO P C dp uA' (unitary_twistOrbit₂ hgl uη d uA) hI hw X hX e
  intro a ha
  have h1 : a ∈ isobaricSupport (twistOrbitSum η d A) v := by
    rw [isobaricSupport_twistOrbit_eq_sum hgl]
    refine Multiset.mem_sum.2 ⟨0, Finset.mem_range.2 dp.pos, ?_⟩
    rw [pow_zero', map_tw_one]; exact ha
  rw [hD] at h1
  obtain ⟨χ, hχ, h'⟩ := Multiset.mem_bind.1 h1
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 h'
  exact dim_charClass ((hX χ hχ).mul ((BaseChangeAndInduction.continuous_heckeChar_localChar η v).pow j))
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isobaricSupport_isobaricConj (hgl : Glob) {K : Fld} [NumberField K] (B : Isob K) (τ : K ≃+* K) {w : AutomorphicTensorProduct.Pl K}
    {e : (ptV K w).K ≃+* (ptV K w).K} (he : IsSplitCompletionIso τ.toRingHom w w e) :
    isobaricSupport (cjI τ B) w = (isobaricSupport B w).map (pull e.toRingHom) := by
  simp only [isobaricSupport, cjI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hgl K π.rk π.f w π.2
  show supp (localComponentClass (π.f.cj τ) w) = _
  rw [(hcj τ).2 w e he, BaseChangeAndInduction.supp_pull (BaseChangeAndInduction.splE_aut he) (gl_pos hgl π w).1]
theorem localIso_pow {K : Fld} [NumberField K] {τ : K ≃+* K} {w : AutomorphicTensorProduct.Pl K} {e : (ptV K w).K ≃+* (ptV K w).K}
    (he : IsSplitCompletionIso τ.toRingHom w w e) (j : ℕ) : IsSplitCompletionIso (τ ^ j).toRingHom w w (e ^ j) := by
  induction j with
  | zero => exact WeilDeligneTheory.F.ex_id
  | succ j ih => exact WeilDeligneTheory.F.Ex.comp ih he
theorem pull_pow {x : Pt} (e : x.K ≃+* x.K) (a : Cl x) (j : ℕ) : pull (e ^ j).toRingHom a = (pull e.toRingHom)^[j] a := by
  induction j with
  | zero => exact BaseChangeAndInduction.pull_id a
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, BaseChangeAndInduction.pull_pull, pow_succ]
    rfl
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem clG (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {B : Isob k'} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (hB : IsWeakAutomorphicInduction C.le B A) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) (b : Cl (ptV k' w)) (hb : isobaricSupport B w = {b}) (hne : isobaricSupport (cjI σ B) w ≠ {b}) :
    ∃ a, isobaricSupport A v = {a} ∧ tw (lch η v) a = a := by
  have hbw := BaseChangeAndInduction.below_eq_self_of_placesOver_eq_singleton C hw
  obtain ⟨π, -⟩ : ∃ π, π ∈ B := by
    by_contra h; push_neg at h
    rw [Multiset.eq_zero_of_forall_notMem h, isobaricSupport_zero_eq] at hb
    exact (Multiset.zero_ne_singleton b) hb
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hgl k' π.rk π.f w π.2
  have h0 := (hcj σ).1
  rw [hbw] at h0
  obtain ⟨e, he⟩ := h0
  set p := pull (x := ptV k' w) (y := ptV k' w) e.toRingHom
  have h1 : p b ≠ b := fun h => hne (by rw [isobaricSupport_isobaricConj hgl B σ he, hb, Multiset.map_singleton]; exact congrArg _ h)
  have hd : p^[d] b = b := by
    have q1 := localIso_pow he d
    have q0 := localIso_pow he 0
    rw [TwistActionPoleCount.sig_pow C] at q1
    rw [pow_zero] at q0
    have := WeilDeligneTheory.F.Ex.uniq q1 q0
    rw [← pull_pow, this, pull_pow]; rfl
  have hjp : ∀ j, 0 < j → j < d → p^[j] b ≠ b := by
    intro j hj0 hjd hjb
    have g := Function.IsPeriodicPt.gcd (f := p) (x := b) hjb hd
    rw [(Nat.coprime_of_lt_prime hj0.ne' hjd dp).symm] at g
    exact h1 g
  have horb : isobaricSupport (orb σ d B) w = ∑ j ∈ Finset.range d, {p^[j] b} := by
    rw [orb, isobaricSupport_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      rw [isobaricSupport_isobaricConj hgl B _ (localIso_pow he j), hb, Multiset.map_singleton, pull_pow]
  have hcount : (isobaricSupport (orb σ d B) w).count b = 1 := by
    rw [horb, Multiset.count_sum', Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      rw [Multiset.count_singleton, if_neg]
      exact fun h => hjp j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj) h.symm
    · intro h; exact absurd (Finset.mem_range.2 dp.pos) h
  have par := partner hP C dp uB uA hB
  have hi := inner_support_automorphicInduction LG hgl WO uB uA uA (unit_orb uB σ d) hB par.1 hw (1 : Chr (ptV k v)) continuous_const
  rw [BaseChangeAndInduction.characterCompNorm_one, map_tw_one, map_tw_one, hb, scalarProduct_singleton_left, hcount] at hi
  have hne0 : isobaricSupport A v ≠ 0 := by
    intro h0
    have r := rank_isobaricSupport_eq_rank hgl A v
    rw [h0, ((WO k k' C.le A A B B).1 hB).2.1, ← rank_isobaricSupport_eq_rank hgl B w, hb, AutomorphicTensorProduct.relfinrank_cyc C dp] at r
    have := (allCuspidal_isobaricSupport_of_global hgl B w b (by rw [hb]; exact Multiset.mem_singleton_self b)).pos
    simp [rk] at r
    rcases r with r | r
    · omega
    · exact dp.ne_zero r
  have hc : (isobaricSupport A v).card = 1 := by
    have := card_le_classScalarProduct_self (S := isobaricSupport A v)
    have : (isobaricSupport A v).card ≠ 0 := fun h => hne0 (Multiset.card_eq_zero.1 h)
    omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hc
  refine ⟨a, ha, ?_⟩
  have := isobaricSupport_isobaricTwist_eq_map hgl η A v
  rw [par.2, ha, Multiset.map_singleton] at this
  exact (Multiset.singleton_inj.1 this).symm
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open BaseChangeAndInduction.LocalBaseChange₃
theorem locN (LG : GammaComparisonOverExtensions) (hgl : Glob) (WO : WeakLiftFormalProperties) (hP : P1) (P : AutomorphicTensorProduct.Places) : WeakLiftNonSplitProperties := by
  intro k k' _ _ d s σ η C dp v w hw
  refine ⟨fun A A' uA uA' hA => ⟨fun hps => clA LG hgl hP WO P C dp uA uA' hA hw hps,
    fun hch => clB LG hgl hP WO P C dp uA uA' hA hw hch,
    fun B B' χ uB uB' hχ hB => ⟨inner_support_baseChange LG hgl hP WO C dp uA uB uA' uB' hA hB hw χ hχ,
      fun e => localBaseChange_support_twist LG hgl hP WO C dp uA uB uA' uB' hA hB hw χ hχ e,
      fun e => orbUniq LG hgl hP WO C dp uA uB uA' uB' hA hB hw χ hχ e⟩⟩,
    fun B A uB uA hB => ⟨fun X hX e => clD LG hgl WO P C dp uB uA hB hw X hX e,
      fun T T' χ uT uT' hχ hT => inner_support_automorphicInduction LG hgl WO uB uA uT uT' hB hT hw χ hχ,
      fun B₁ A₁ χ uB₁ uA₁ hχ hB₁ e => support_automorphicInduction_twist LG hgl hP WO C dp uB uB₁ uA uA₁ hB hB₁ hw χ hχ e,
      fun b hb hne => clG LG hgl hP WO C dp uB uA hB hw b hb hne⟩⟩
end BaseChangeAndInduction

end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
def IsGlobalisationWithWeakLift (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (πa : Cl (ptV k v) → CF k) (za : Cl (ptV k v) → ℂ) (Aa : Cl (ptV k v) → Isob k')
    (a : Cl (ptV k v)) : Prop :=
  (πa a).f.Unitary ∧ localComponentClass (πa a).f v = tw (nu _ (za a)) a ∧ AutomorphicTensorProduct.Unit (Aa a) ∧ WBC h {πa a} (Aa a)
def LocalBaseChangeSupport {v : AutomorphicTensorProduct.Pl k} (w : AutomorphicTensorProduct.Pl k') (za : Cl (ptV k v) → ℂ) (Aa : Cl (ptV k v) → Isob k') (a : Cl (ptV k v)) :
    Multiset (Cl (ptV k' w)) := (isobaricSupport (Aa a) w).map (tw (nu (ptV k' w) (-(za a))))
theorem isobaricSupport_singleton_eq_support {K : Fld} [NumberField K] (π : CF K) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport ({π} : Isob K) v = supp (localComponentClass π.f v) := by
  rw [isobaricSupport, Multiset.singleton_bind]
theorem unit_single {K : Fld} [NumberField K] {π : CF K} (u : π.f.Unitary) : AutomorphicTensorProduct.Unit ({π} : Isob K) := by
  intro ρ h; rw [Multiset.mem_singleton] at h; subst h; exact u
theorem isobaricSupport_globalisation {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {πa za Aa} {a : Cl (ptV k v)} (H : IsGlobalisationWithWeakLift h v πa za Aa a) (ha : Cu a) :
    isobaricSupport ({πa a} : Isob k) v = {tw (nu _ (za a)) a} := by
  rw [isobaricSupport_singleton_eq_support, H.2.1, (ha.tw (nu_cont _)).supp]
theorem scalarProduct_bind_left {x : Pt} {ι : Type*} (S : Multiset ι) (F : ι → Multiset (Cl x)) (T : Multiset (Cl x)) :
    ip (S.bind F) T = (S.map fun i => ip (F i) T).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [ip]
  | cons a S ih =>
    rw [Multiset.cons_bind, Multiset.map_cons, Multiset.sum_cons, ← ih]
    simp [ip, Multiset.map_add, Multiset.sum_add]
theorem scalarProduct_bind_right {x : Pt} {ι : Type*} (S : Multiset (Cl x)) (T : Multiset ι) (F : ι → Multiset (Cl x)) :
    ip S (T.bind F) = (T.map fun i => ip S (F i)).sum := by
  rw [classScalarProduct_comm, scalarProduct_bind_left]; simp_rw [classScalarProduct_comm (S := F _)]
theorem scalarProduct_singleton_singleton {x : Pt} (a b : Cl x) : ip {a} {b} = if a = b then 1 else 0 := by
  rw [scalarProduct_singleton_left, Multiset.count_singleton]
theorem nu_inv_mul {x : Pt} (z z' : ℂ) : (nu x (-z))⁻¹ * nu x (-z') = nu x (z - z') := by
  rw [← nu_neg, neg_neg, ← nu_add, sub_eq_add_neg]
theorem tw_cancel {x : Pt} (a b : Cl x) (z z' : ℂ) (μ : Chr x) :
    tw (nu x z) a = tw (nu x (z - z') * μ) (tw (nu x z') b) ↔ a = tw μ b := by
  have e : nu x (z - z') * μ * nu x z' = nu x z * μ := by
    rw [mul_comm (nu x (z - z')) μ, mul_assoc, ← nu_add, sub_add_cancel]; exact mul_comm μ (nu x z)
  rw [tw_tw, e, ← tw_tw]
  exact (tw_inj _).eq_iff
theorem scalarProduct_localLift_eq_card (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} {a b : Cl (ptV k v)} (Ha : IsGlobalisationWithWeakLift C.le v πa za Aa a)
    (Hb : IsGlobalisationWithWeakLift C.le v πa za Aa b) (ha : Cu a) (hb : Cu b) :
    ip (LocalBaseChangeSupport w za Aa a) (LocalBaseChangeSupport w za Aa b) = ((Finset.range d).filter fun j => a = tw (lch η v ^ j) b).card := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have key := inner_support_baseChange LG hgl hP WO C dp (unit_single Ha.1) (unit_single Hb.1) Ha.2.2.1 Hb.2.2.1 Ha.2.2.2 Hb.2.2.2 hw
    (nu _ (za a - za b)) (nu_cont _)
  rw [isobaricSupport_globalisation Ha ha, isobaricSupport_globalisation Hb hb, BaseChangeAndInduction.characterCompNorm_nu hwv] at key
  rw [LocalBaseChangeSupport, LocalBaseChangeSupport, scalarProduct_twist_left, map_twist_map_twist, nu_inv_mul, key, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.map_singleton, scalarProduct_singleton_singleton]
  exact if_congr (tw_cancel a b _ _ _) rfl rfl
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem cuspidal_localLift (hgl : Glob) {v : AutomorphicTensorProduct.Pl k} (w : AutomorphicTensorProduct.Pl k') (za : Cl (ptV k v) → ℂ) (Aa : Cl (ptV k v) → Isob k')
    (a : Cl (ptV k v)) : AllCuspidal (LocalBaseChangeSupport w za Aa a) := (allCuspidal_isobaricSupport_of_global hgl _ w).tw (nu_cont _)
theorem rank_localLift (hgl : Glob) (WO : WeakLiftFormalProperties) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {πa za Aa} {a : Cl (ptV k v)}
    (Ha : IsGlobalisationWithWeakLift h v πa za Aa a) : rk (LocalBaseChangeSupport w za Aa a) = dm a := by
  rw [LocalBaseChangeSupport, rk_tw (nu_cont _), rank_isobaricSupport_eq_rank hgl, ((WO k k' h {πa a} {πa a} (Aa a) (Aa a)).2 Ha.2.2.2).2.1, ← rank_isobaricSupport_eq_rank hgl _ v, isobaricSupport_singleton_eq_support,
    rk_supp (gl_pos hgl _ v).1, Ha.2.1, rank_class_twist (nu_cont _)]
theorem chr_eq {x : Pt} (c : Chr x) (z z' : ℂ) : nu x (-z') * (nu x (z' - z) * c) = c * nu x (-z) := by
  have e : nu x (z' - z) = nu x z' * nu x (-z) := by rw [sub_eq_add_neg, nu_add]
  rw [e, nu_neg z']
  ext u
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
  group
  rw [mul_comm]
theorem chr_eq2 {x : Pt} (z z' : ℂ) (c : Chr x) : nu x z' * c = nu x (z' - z) * c * nu x z := by
  have e : nu x z' = nu x (z' - z) * nu x z := by rw [← nu_add, sub_add_cancel]
  rw [e]
  ext u
  simp only [MonoidHom.mul_apply]
  rw [mul_assoc, mul_assoc, mul_comm ((nu x z) u)]
theorem nn_cancel {x : Pt} (z : ℂ) (c : Chr x) : nu x (-z) * (nu x z * c) = c := by
  rw [nu_neg]; exact inv_mul_cancel_left (nu x z) c
theorem localLift_twist (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} {a : Cl (ptV k v)} (χ : Chr (ptV k v))
    (hχ : Continuous χ) (Ha : IsGlobalisationWithWeakLift C.le v πa za Aa a) (Ha' : IsGlobalisationWithWeakLift C.le v πa za Aa (tw χ a)) (ha : Cu a) :
    LocalBaseChangeSupport w za Aa (tw χ a) = (LocalBaseChangeSupport w za Aa a).map (tw (cN C.le w χ)) := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have e : isobaricSupport ({πa (tw χ a)} : Isob k) v = (isobaricSupport ({πa a} : Isob k) v).map (tw (nu _ (za (tw χ a) - za a) * χ)) := by
    rw [isobaricSupport_globalisation Ha ha, isobaricSupport_globalisation Ha' (ha.tw hχ), Multiset.map_singleton, tw_tw, tw_tw]
    congr 2
    exact chr_eq2 _ _ _
  have := localBaseChange_support_twist LG hgl hP WO C dp (unit_single Ha.1) (unit_single Ha'.1) Ha.2.2.1 Ha'.2.2.1 Ha.2.2.2 Ha'.2.2.2 hw
    _ ((nu_cont _).mul hχ) e
  rw [LocalBaseChangeSupport, LocalBaseChangeSupport, this, map_twist_map_twist, map_twist_map_twist, BaseChangeAndInduction.compNorm_mul₂, BaseChangeAndInduction.characterCompNorm_nu hwv, chr_eq]
theorem localLift_character (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) (P : AutomorphicTensorProduct.Places) {d s σ η} (C : CycExt k k' d s σ η)
    (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} (χ : Chr (ptV k v))
    (hχ : Continuous χ) (Ha : IsGlobalisationWithWeakLift C.le v πa za Aa (ch χ)) : LocalBaseChangeSupport w za Aa (ch χ) = {ch (cN C.le w χ)} := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have hS := isobaricSupport_globalisation Ha (cuspidal_charClass hχ)
  rw [twist_charClass] at hS
  have hps : PS (isobaricSupport ({πa (ch χ)} : Isob k) v) := by
    rw [hS]; intro a ha; rw [Multiset.mem_singleton.1 ha]; exact dim_charClass ((nu_cont _).mul hχ)
  obtain ⟨X, hX, h1, h2⟩ := clA LG hgl hP WO P C dp (unit_single Ha.1) Ha.2.2.1 Ha.2.2.2 hw hps
  rw [hS] at h1
  obtain ⟨x, rfl, hx⟩ := Multiset.map_eq_singleton.1 h1.symm
  rw [charClass_injective hx] at h2
  rw [LocalBaseChangeSupport, h2, Multiset.map_singleton, Multiset.map_singleton, twist_charClass, BaseChangeAndInduction.compNorm_mul₂, BaseChangeAndInduction.characterCompNorm_nu hwv]
  exact congrArg (fun c => ({ch c} : Multiset (Cl (ptV k' w)))) (nn_cancel _ _)
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem nu_h4 {x : Pt} (z z' : ℂ) : nu x (-z') * nu x (z' + z) = (nu x (-z))⁻¹ := by
  rw [nu_neg, nu_neg, nu_add]
  ext u
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
  group
theorem nu_h5 {x : Pt} (z z' : ℂ) : nu x (z' + z) * (nu x z)⁻¹ = nu x z' := by
  rw [nu_add]
  ext u
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
  group
theorem map_twist_map_classDual {x : Pt} (S : Multiset (Cl x)) (μ : Chr x) : (S.map (tw μ)).map mirrorClass = (S.map mirrorClass).map (tw μ⁻¹) := by
  simp only [Multiset.map_map, Function.comp_def, classDual_twist]
theorem localLift_classDual (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} {a : Cl (ptV k v)}
    (Ha : IsGlobalisationWithWeakLift C.le v πa za Aa a) (Ha' : IsGlobalisationWithWeakLift C.le v πa za Aa (mirrorClass a)) (ha : Cu a) :
    LocalBaseChangeSupport w za Aa (mirrorClass a) = (LocalBaseChangeSupport w za Aa a).map mirrorClass := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have hD : WBC C.le (dualI {πa a}) (dualI (Aa a)) := ((WO k k' C.le {πa a} {πa a} (Aa a) (Aa a)).2 Ha.2.2.2).2.2.1
  have e : isobaricSupport ({πa (mirrorClass a)} : Isob k) v = (isobaricSupport (dualI {πa a}) v).map (tw (nu _ (za (mirrorClass a) + za a))) := by
    rw [isobaricSupport_isobaricDual_eq_map hgl, isobaricSupport_globalisation Ha ha, isobaricSupport_globalisation Ha' ha.dualClass_supercuspidal, Multiset.map_singleton, Multiset.map_singleton, classDual_twist, tw_tw,
      nu_h5]
  have := localBaseChange_support_twist LG hgl hP WO C dp (unit_dual (unit_single Ha.1)) (unit_single Ha'.1) (unit_dual Ha.2.2.1) Ha'.2.2.1
    hD Ha'.2.2.2 hw _ (nu_cont _) e
  rw [LocalBaseChangeSupport, LocalBaseChangeSupport, this, isobaricSupport_isobaricDual_eq_map hgl, BaseChangeAndInduction.characterCompNorm_nu hwv, map_twist_map_twist, nu_h4, map_twist_map_classDual]
theorem multiset_sum_map_finset_sum_comm₂ {α : Type*} (S : Multiset α) (t : Finset ℕ) (f : α → ℕ → ℕ) :
    (S.map fun a => ∑ j ∈ t, f a j).sum = ∑ j ∈ t, (S.map fun a => f a j).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih, Finset.sum_add_distrib]
theorem count_tw_map {x : Pt} (S : Multiset (Cl x)) (a : Cl x) (μ ν : Chr x) :
    (S.map (tw (μ * ν))).count (tw μ a) = (S.map (tw ν)).count a := by
  rw [← map_twist_map_twist, Multiset.count_map_eq_count' _ _ (tw_inj μ)]
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem sum_ite_filter' {α : Type*} (X : Multiset α) (p : α → Prop) [DecidablePred p] :
    (X.map fun a => if p a then 1 else 0).sum = (X.filter p).card := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a X ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.filter_cons]
    by_cases h : p a
    · simp [h]; omega
    · simp [h]
theorem isobaricSupport_eq_bind_localLift (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} (H : ∀ a, Cu a → IsGlobalisationWithWeakLift C.le v πa za Aa a)
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hA : WBC C.le A A') :
    isobaricSupport A' w = (isobaricSupport A v).bind (LocalBaseChangeSupport w za Aa) := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  set S := isobaricSupport A v
  set X := isobaricSupport A' w
  set T := S.bind (LocalBaseChangeSupport w za Aa)
  have hS : AllCuspidal S := allCuspidal_isobaricSupport_of_global hgl A v
  set N := ∑ j ∈ Finset.range d, ip S (S.map (tw (lch η v ^ j)))
  have hXX : ip X X = N := by
    have := inner_support_baseChange LG hgl hP WO C dp uA uA uA' uA' hA hA hw (1 : Chr (ptV k v)) continuous_const
    rw [BaseChangeAndInduction.characterCompNorm_one, map_tw_one] at this
    exact this.trans (Finset.sum_congr rfl fun j _ => by rw [one_mul'])
  have hTX : ip T X = N := by
    rw [scalarProduct_bind_left]
    have h1 : ∀ a ∈ S, ip (LocalBaseChangeSupport w za Aa a) X = ∑ j ∈ Finset.range d, (S.map (tw (lch η v ^ j))).count a := by
      intro a ha
      have Ha := H a (hS a ha)
      have := inner_support_baseChange LG hgl hP WO C dp (unit_single Ha.1) uA Ha.2.2.1 uA' Ha.2.2.2 hA hw (nu _ (za a)) (nu_cont _)
      rw [isobaricSupport_globalisation Ha (hS a ha), BaseChangeAndInduction.characterCompNorm_nu hwv] at this
      rw [LocalBaseChangeSupport, scalarProduct_twist_left, ← nu_neg, neg_neg, this]
      exact Finset.sum_congr rfl fun j _ => by rw [scalarProduct_singleton_left, count_tw_map]
    rw [Multiset.map_congr rfl h1, multiset_sum_map_finset_sum_comm₂]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hTT : ip T T = N := by
    rw [scalarProduct_bind_left]
    have h1 : ∀ a ∈ S, ip (LocalBaseChangeSupport w za Aa a) T = ∑ j ∈ Finset.range d, (S.map (tw (lch η v ^ j))).count a := by
      intro a ha
      rw [scalarProduct_bind_right, Multiset.map_congr rfl fun b hb => scalarProduct_localLift_eq_card LG hgl hP WO C dp hw (H a (hS a ha)) (H b (hS b hb))
        (hS a ha) (hS b hb)]
      simp_rw [Finset.card_filter]
      rw [multiset_sum_map_finset_sum_comm₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Multiset.count_map]
      exact sum_ite_filter' S _
    rw [Multiset.map_congr rfl h1, multiset_sum_map_finset_sum_comm₂]
    exact Finset.sum_congr rfl fun j _ => rfl
  exact eq_of_classScalarProduct_eq (hXX.trans (hTX.symm.trans classScalarProduct_comm)) ((classScalarProduct_comm.trans hTX).trans hTT.symm)
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem orbit_fix {X : Type*} (p : X → X) (c : X) {d : ℕ} (dp : d.Prime) (hd : p^[d] c = c) :
    ((Finset.range d).filter fun j => p^[j] c = c).card = if p c = c then d else 1 := by
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun j _ => Function.iterate_fixed h j, Finset.card_range]
  · rw [Finset.card_eq_one]
    refine ⟨0, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hjc⟩
      by_contra hj0
      have g := Function.IsPeriodicPt.gcd (f := p) (x := c) hjc hd
      rw [(Nat.coprime_of_lt_prime hj0 hj dp).symm] at g
      exact h g
    · rintro rfl; exact ⟨dp.pos, rfl⟩
theorem orb_count (hgl : Glob) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hw : ov C.le v = {w}) {B : Isob k'} (c : Cl (ptV k' w)) (hc : isobaricSupport B w = {c}) :
    (isobaricSupport (orb σ d B) w).count c = 1 ∨ (isobaricSupport (orb σ d B) w).count c = d := by
  have hbw := BaseChangeAndInduction.below_eq_self_of_placesOver_eq_singleton C hw
  obtain ⟨π, -⟩ : ∃ π, π ∈ B := by
    by_contra h; push_neg at h
    rw [Multiset.eq_zero_of_forall_notMem h, isobaricSupport_zero_eq] at hc
    exact (Multiset.zero_ne_singleton c) hc
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hgl k' π.rk π.f w π.2
  have h0 := (hcj σ).1
  rw [hbw] at h0
  obtain ⟨e, he⟩ := h0
  set p := pull (x := ptV k' w) (y := ptV k' w) e.toRingHom
  have hd : p^[d] c = c := by
    have q1 := localIso_pow he d
    have q0 := localIso_pow he 0
    rw [TwistActionPoleCount.sig_pow C] at q1
    rw [pow_zero] at q0
    have := WeilDeligneTheory.F.Ex.uniq q1 q0
    rw [← pull_pow, this, pull_pow]; rfl
  have horb : isobaricSupport (orb σ d B) w = ∑ j ∈ Finset.range d, {p^[j] c} := by
    rw [orb, isobaricSupport_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      rw [isobaricSupport_isobaricConj hgl B _ (localIso_pow he j), hc, Multiset.map_singleton, pull_pow]
  have hcnt : (isobaricSupport (orb σ d B) w).count c = ((Finset.range d).filter fun j => p^[j] c = c).card := by
    rw [horb, Multiset.count_sum', Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => by rw [Multiset.count_singleton]; exact if_congr eq_comm rfl rfl
  rw [hcnt, orbit_fix p c dp hd]
  split_ifs <;> simp
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem nu_sub_mul {x : Pt} (z z' : ℂ) : nu x (z - z') * nu x z' = nu x z := by rw [← nu_add, sub_add_cancel]
theorem rk_le {x : Pt} {S T : Multiset (Cl x)} (h : S ≤ T) : rk S ≤ rk T := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [rk_add]; omega
theorem pow_succ'' {x : Pt} (a : Chr x) (j : ℕ) : a ^ (j + 1) = a ^ j * a := pow_succ a j
theorem tw_pow_fix {x : Pt} {a : Cl x} {μ : Chr x} (h : tw μ a = a) (j : ℕ) : tw (μ ^ j) a = a := by
  induction j with
  | zero => rw [pow_zero']; exact tw_one a
  | succ j ih => rw [pow_succ'', ← tw_tw, h, ih]
theorem count_localLift_of_fixed (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} {a : Cl (ptV k v)} (Ha : IsGlobalisationWithWeakLift C.le v πa za Aa a)
    (ha : Cu a) {b : Cl (ptV k' w)} (τ : CF k') (z : ℂ) (uτ : τ.f.Unitary) (hτ : localComponentClass τ.f w = tw (nu _ z) b)
    (hb : Cu b) (Sg : Isob k) (uSg : AutomorphicTensorProduct.Unit Sg) (hSg : IsWeakAutomorphicInduction C.le {τ} Sg) :
    (isobaricSupport Sg v).count (tw (nu _ z) a) = (LocalBaseChangeSupport w za Aa a).count b ∧ rk (isobaricSupport Sg v) = d * dm b ∧
      ((isobaricSupport Sg v).count (tw (nu _ z) a) ^ 2 ≤ ip (isobaricSupport Sg v) (isobaricSupport Sg v)) ∧
      (ip (isobaricSupport Sg v) (isobaricSupport Sg v) = 1 ∨ ip (isobaricSupport Sg v) (isobaricSupport Sg v) = d) := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  have hsτ : isobaricSupport ({τ} : Isob k') w = {tw (nu _ z) b} := by rw [isobaricSupport_singleton_eq_support, hτ, (hb.tw (nu_cont _)).supp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := inner_support_automorphicInduction LG hgl WO (unit_single uτ) uSg (unit_single Ha.1) Ha.2.2.1 hSg Ha.2.2.2 hw (nu _ (z - za a)) (nu_cont _)
    rw [isobaricSupport_globalisation Ha ha, Multiset.map_singleton, tw_tw, nu_sub_mul, classScalarProduct_singleton_right, hsτ, scalarProduct_singleton_left, BaseChangeAndInduction.characterCompNorm_nu hwv] at this
    rw [this, LocalBaseChangeSupport, show nu (ptV k' w) (z - za a) = nu _ z * nu _ (-za a) by rw [← nu_add, sub_eq_add_neg], ← map_twist_map_twist,
      Multiset.count_map_eq_count' _ _ (tw_inj _)]
  · rw [rank_isobaricSupport_eq_rank hgl, ((WO k k' C.le Sg Sg {τ} {τ}).1 hSg).2.1, AutomorphicTensorProduct.relfinrank_cyc C dp, ← rank_isobaricSupport_eq_rank hgl _ w, hsτ]
    simp [rk, rank_class_twist (nu_cont _), mul_comm]
  · rw [classScalarProduct_self]
    by_cases hm : tw (nu _ z) a ∈ isobaricSupport Sg v
    · exact Finset.single_le_sum (f := fun c => (isobaricSupport Sg v).count c ^ 2) (fun _ _ => Nat.zero_le _)
        (Multiset.mem_toFinset.2 hm)
    · rw [Multiset.count_eq_zero.2 hm]; simp
  · have par := partner hP C dp (unit_single uτ) uSg hSg
    have := inner_support_automorphicInduction LG hgl WO (unit_single uτ) uSg uSg (unit_orb (unit_single uτ) σ d) hSg par.1 hw (1 : Chr (ptV k v))
      continuous_const
    rw [map_tw_one, BaseChangeAndInduction.characterCompNorm_one, map_tw_one, hsτ, scalarProduct_singleton_left] at this
    rw [this]; exact orb_count hgl C dp hw _ hsτ
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem count_mul_dim_le_rank {x : Pt} (S : Multiset (Cl x)) (c : Cl x) : S.count c * dm c ≤ rk S := by
  have h := rk_le (Multiset.le_count_iff_replicate_le.1 (le_refl (S.count c)))
  simpa [rk, Multiset.map_replicate, Multiset.sum_replicate] using h
theorem rk_toFinset {x : Pt} (S : Multiset (Cl x)) : rk S = ∑ b ∈ S.toFinset, S.count b * dm b := by
  rw [rk, Finset.sum_multiset_map_count]; simp [smul_eq_mul]
theorem not_sq_prime {d m : ℕ} (dp : d.Prime) (h : m ^ 2 = d) : False := by
  have hm : m ∣ d := ⟨m, by rw [← h]; ring⟩
  rcases (Nat.dvd_prime dp).1 hm with h1 | h1
  · rw [h1] at h; simp at h; exact dp.one_lt.ne h
  · rw [h1] at h
    have : d * d = d * 1 := by rw [mul_one, ← sq]; exact h
    exact dp.one_lt.ne' (Nat.eq_of_mul_eq_mul_left dp.pos this)
theorem rank_eq_mul_rank_of_mem_localLift (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} {a : Cl (ptV k v)} (Ha : IsGlobalisationWithWeakLift C.le v πa za Aa a)
    (ha : Cu a) (hfix : tw (lch η v) a = a)
    (hG' : ∀ c : Cl (ptV k' w), Cu c → ∃ (τ : CF k') (z : ℂ), τ.f.Unitary ∧ localComponentClass τ.f w = tw (nu _ z) c)
    (hAI : ∀ τ : CF k', τ.f.Unitary → ∃ Sg : Isob k, AutomorphicTensorProduct.Unit Sg ∧ IsWeakAutomorphicInduction C.le {τ} Sg) :
    ∀ b ∈ LocalBaseChangeSupport w za Aa a, dm a = d * dm b := by
  set S := LocalBaseChangeSupport w za Aa a
  have hS : AllCuspidal S := cuspidal_localLift hgl w za Aa a
  have key : ∀ b ∈ S, ∃ Sg : Isob k, ∃ z : ℂ, (isobaricSupport Sg v).count (tw (nu _ z) a) = S.count b ∧ rk (isobaricSupport Sg v) = d * dm b ∧
      ((isobaricSupport Sg v).count (tw (nu _ z) a) ^ 2 ≤ ip (isobaricSupport Sg v) (isobaricSupport Sg v)) ∧
      (ip (isobaricSupport Sg v) (isobaricSupport Sg v) = 1 ∨ ip (isobaricSupport Sg v) (isobaricSupport Sg v) = d) ∧ AllCuspidal (isobaricSupport Sg v) := by
    intro b hb
    obtain ⟨τ, z, uτ, hτ⟩ := hG' b (hS b hb)
    obtain ⟨Sg, uSg, hSg⟩ := hAI τ uτ
    obtain ⟨h1, h2, h3, h4⟩ := count_localLift_of_fixed LG hgl hP WO C dp hw Ha ha τ z uτ hτ (hS b hb) Sg uSg hSg
    exact ⟨Sg, z, h1, h2, h3, h4, allCuspidal_isobaricSupport_of_global hgl Sg v⟩
  have ineq : ∀ b ∈ S, S.count b * dm a ≤ d * dm b := by
    intro b hb
    obtain ⟨Sg, z, h1, h2, -⟩ := key b hb
    have := count_mul_dim_le_rank (isobaricSupport Sg v) (tw (nu _ z) a)
    rw [h1, h2, rank_class_twist (nu_cont _)] at this; exact this
  have hip : ip S S = d := by
    rw [scalarProduct_localLift_eq_card LG hgl hP WO C dp hw Ha Ha ha ha, Finset.filter_true_of_mem fun j _ => (tw_pow_fix hfix j).symm,
      Finset.card_range]
  have hsum : ∑ b ∈ S.toFinset, S.count b * (S.count b * dm a) = ∑ b ∈ S.toFinset, S.count b * (d * dm b) := by
    have e1 : ∑ b ∈ S.toFinset, S.count b * (S.count b * dm a) = ip S S * dm a := by
      rw [classScalarProduct_self, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
    have e2 : ∑ b ∈ S.toFinset, S.count b * (d * dm b) = d * rk S := by
      rw [rk_toFinset, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [e1, e2, hip, rank_localLift hgl WO Ha, mul_comm]
  have tight := (Finset.sum_eq_sum_iff_of_le fun b hb =>
    Nat.mul_le_mul_left _ (ineq b (Multiset.mem_toFinset.1 hb))).1 hsum
  intro b hb
  have hm0 : 0 < S.count b := Multiset.count_pos.2 hb
  have e := Nat.eq_of_mul_eq_mul_left hm0 (tight b (Multiset.mem_toFinset.2 hb))
  obtain ⟨Sg, z, h1, h2, h3, h4, hc⟩ := key b hb
  have hrep : isobaricSupport Sg v = Multiset.replicate (S.count b) (tw (nu _ z) a) := by
    refine eq_of_le_rk ?_ ?_ hc
    · rw [← h1]; exact Multiset.le_count_iff_replicate_le.1 (le_refl _)
    · rw [h2, ← e]; simp [rk, Multiset.map_replicate, Multiset.sum_replicate, rank_class_twist (nu_cont _)]
  have hsq : ip (isobaricSupport Sg v) (isobaricSupport Sg v) = S.count b ^ 2 := by
    rw [hrep, classScalarProduct_self]; simp [Multiset.toFinset_replicate, hm0.ne']
  rcases h4 with h4 | h4
  · rw [hsq] at h4
    have : S.count b = 1 := by nlinarith
    rw [this, one_mul] at e; exact e
  · rw [hsq] at h4; exact (not_sq_prime dp h4).elim
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem unit_om' {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (hu : π.Unitary) {ω : Hecke K}
    (hω : π.IsCC ω) (x) : ‖(ω.χ x : ℂ)‖ = 1 := by
  obtain ⟨⟨r, hr⟩, -⟩ := (AutomorphicRepresentationsGL.heckeAbs K).2 ω
  obtain ⟨s, hs, hc⟩ := hu
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((hω φ p _ g).symm.trans (hc φ p 1 g))
  have r0 : r = 0 := by
    have := hr (aI 1)
    rw [a, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, Complex.norm_exp] at this
    have h1 : Real.exp ((dK K : ℝ) * 1) ^ r = 1 := by rw [← this]; simp [hs]
    rw [← Real.exp_mul, Real.exp_eq_one_iff] at h1
    have : (0 : ℝ) < dK K := by exact_mod_cast dK_pos
    nlinarith
  rw [hr, r0, Real.rpow_zero]
theorem cc_unit_form {K : Fld} [NumberField K] (π : CF K) (hu : π.f.Unitary) (v : AutomorphicTensorProduct.Pl K) (u) :
    ‖((cc (localComponentClass π.f v) u : ℂˣ) : ℂ)‖ = 1 := by
  rw [← localChar_globalCentralChar, BaseChangeAndInduction.localCharacter_apply]
  exact unit_om' hu π.f.exists_cc.choose_spec _
theorem norm_nu_unif {x : Pt} (z : ℂ) : ‖((nu x z (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ)‖ = (SymplecticTransfer.qv x.v : ℝ) ^ (-z.re) := by
  rw [QuadraticCharacterInduction.nu_unif, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]; simp
theorem re_zero_of {x : Pt} {z : ℂ} {m : ℕ} (m0 : 0 < m) (h : ‖((nu x z (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ)‖ ^ m = 1) : z.re = 0 := by
  rw [norm_nu_unif] at h
  have h1 := (pow_eq_one_iff_of_nonneg (Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _) m0.ne').1 h
  have h2 : (1 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ _
  rcases lt_trichotomy z.re 0 with h3 | h3 | h3
  · have := Real.one_lt_rpow h2 (by linarith : (0 : ℝ) < -z.re); linarith
  · exact h3
  · have := Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith : -z.re < 0); linarith
theorem norm_nu_of_re {x : Pt} {z : ℂ} (hz : z.re = 0) (u : x.Kˣ) : ‖((nu x z u : ℂˣ) : ℂ)‖ = 1 := by
  rw [QuadraticCharacterInduction.nu_apply, norm_zpow, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]
  simp [hz]
theorem norm_multisetCentralChar_eq_one {x : Pt} (S : Multiset (Cl x)) (h : ∀ c ∈ S, ∀ u, ‖((cc c u : ℂˣ) : ℂ)‖ = 1) (u) :
    ‖((ccM S u : ℂˣ) : ℂ)‖ = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp [ccM]
  | cons c S ih =>
    rw [ccM, Multiset.map_cons, Multiset.prod_cons, ← ccM, MonoidHom.mul_apply, Units.val_mul, norm_mul,
      h c (Multiset.mem_cons_self c S) u, ih fun c' hc' => h c' (Multiset.mem_cons_of_mem hc'), one_mul]
theorem nu_pow_cancel {x : Pt} (z : ℂ) (n : ℕ) (c : Chr x) : nu x (-z) ^ n * (nu x z ^ n * c) = c := by
  rw [nu_neg]
  ext u
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply]
  group
theorem multisetCentralChar_localLift (hgl : Glob) (WO : WeakLiftFormalProperties) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hwv : und h w = v) {πa za Aa}
    {a : Cl (ptV k v)} (Ha : IsGlobalisationWithWeakLift h v πa za Aa a) (ha : Cu a) : ccM (LocalBaseChangeSupport w za Aa a) = cN h w (cc a) := by
  have e := centralCharacter_weakBaseChange hgl Ha.2.2.2 w
  have c1 : ccM ({tw (nu _ (za a)) a} : Multiset (Cl (ptV k v))) = cc (tw (nu _ (za a)) a) := by simp [ccM]
  rw [hwv, isobaricSupport_globalisation Ha ha, c1, cc_tw (nu_cont _) ha.pos, BaseChangeAndInduction.compNorm_mul₂, BaseChangeAndInduction.characterCompNorm_pow, BaseChangeAndInduction.characterCompNorm_nu hwv] at e
  have hr : rk (isobaricSupport (Aa a) w) = dm a := by
    rw [← rk_tw (S := isobaricSupport (Aa a) w) (χ := nu (ptV k' w) (-(za a))) (nu_cont _)]; exact rank_localLift hgl WO Ha
  rw [LocalBaseChangeSupport, multisetCentralChar_map_twist (allCuspidal_isobaricSupport_of_global hgl _ w) (nu_cont _), e, hr]
  exact nu_pow_cancel _ _ _
end BaseChangeAndInduction.LocalBaseChange₃
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.LocalBaseChange₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem orb_unit (hgl : Glob) {d s σ η} (C : CycExt k k' d s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (τ : CF k') (uτ : τ.f.Unitary) (c0 : Cl (ptV k' w)) (hc0 : isobaricSupport ({τ} : Isob k') w = {c0}) :
    ∀ c ∈ isobaricSupport (orb σ d {τ}) w, ∀ u, ‖((cc c u : ℂˣ) : ℂ)‖ = 1 := by
  have hbw := BaseChangeAndInduction.below_eq_self_of_placesOver_eq_singleton C hw
  obtain ⟨-, -, -, -, -, -, -, -, hcj, -⟩ := hgl k' τ.rk τ.f w τ.2
  have h0 := (hcj σ).1
  rw [hbw] at h0
  obtain ⟨e, he⟩ := h0
  intro c hc u
  rw [orb, isobaricSupport_sum_range] at hc
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hc
  set ρ : CF k' := cf (τ.f.cj (σ ^ j)) τ.2
  have h1 : isobaricSupport ({ρ} : Isob k') w = {pull (e ^ j).toRingHom c0} := by
    have := isobaricSupport_isobaricConj hgl {τ} (σ ^ j) (localIso_pow he j)
    rw [hc0, Multiset.map_singleton] at this
    exact this
  have h2 : cjI (σ ^ j) ({τ} : Isob k') = {ρ} := Multiset.map_singleton _ _
  rw [h2, h1, Multiset.mem_singleton] at hj
  have h3 : cc c = cc (localComponentClass ρ.f w) := by
    rw [← multisetCentralChar_support (gl_pos hgl ρ w).1, ← isobaricSupport_singleton_eq_support, h1, ← hj]; simp [ccM]
  rw [h3]
  exact cc_unit_form ρ (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary uτ _) w u
theorem norm_centralChar_eq_one_of_mem_localLift (LG : GammaComparisonOverExtensions) (hgl : Glob) (hP : P1) (WO : WeakLiftFormalProperties) {d s σ η} (C : CycExt k k' d s σ η) (dp : d.Prime)
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) {πa za Aa} (H : ∀ a, Cu a → IsGlobalisationWithWeakLift C.le v πa za Aa a)
    {a : Cl (ptV k v)} (ha : Cu a) (hu : ∀ u, ‖((cc a u : ℂˣ) : ℂ)‖ = 1)
    (hG' : ∀ c : Cl (ptV k' w), Cu c → ∃ (τ : CF k') (z : ℂ), τ.f.Unitary ∧ localComponentClass τ.f w = tw (nu _ z) c)
    (hAI : ∀ τ : CF k', τ.f.Unitary → ∃ Sg : Isob k, AutomorphicTensorProduct.Unit Sg ∧ IsWeakAutomorphicInduction C.le {τ} Sg) :
    ∀ b ∈ LocalBaseChangeSupport w za Aa a, ∀ u, ‖((cc b u : ℂˣ) : ℂ)‖ = 1 := by
  have hwv : und C.le w = v := BaseChangeAndInduction.mem_placesOver₆.1 (hw ▸ Finset.mem_singleton_self w)
  intro b hb
  have hb' : Cu b := cuspidal_localLift hgl w za Aa a b hb
  obtain ⟨τ, z, uτ, hτ⟩ := hG' b hb'
  obtain ⟨Sg, uSg, hSg⟩ := hAI τ uτ
  have par := partner hP C dp (unit_single uτ) uSg hSg
  have hsum := isobaricSupport_eq_bind_localLift LG hgl hP WO C dp hw H uSg (unit_orb (unit_single uτ) σ d) par.1
  have cnt := (count_localLift_of_fixed LG hgl hP WO C dp hw (H a ha) ha τ z uτ hτ hb' Sg uSg hSg).1
  set az := tw (nu (ptV k v) z) a
  have haz : Cu az := ha.tw (nu_cont _)
  have hmem : az ∈ isobaricSupport Sg v := Multiset.count_pos.1 (by rw [cnt]; exact Multiset.count_pos.2 hb)
  have hsτ : isobaricSupport ({τ} : Isob k') w = {tw (nu _ z) b} := by rw [isobaricSupport_singleton_eq_support, hτ, (hb'.tw (nu_cont _)).supp]
  have hun := orb_unit hgl C hw τ uτ _ hsτ
  have hsub : ∀ c ∈ LocalBaseChangeSupport w za Aa az, ∀ u, ‖((cc c u : ℂˣ) : ℂ)‖ = 1 := fun c hc =>
    hun c (by rw [hsum]; exact Multiset.mem_bind.2 ⟨az, hmem, hc⟩)
  have htw := localLift_twist LG hgl hP WO C dp hw (nu _ z) (nu_cont _) (H a ha) (H az haz) ha
  rw [BaseChangeAndInduction.characterCompNorm_nu hwv] at htw
  have hcc := multisetCentralChar_localLift hgl WO hwv (H az haz) haz
  have n1 := norm_multisetCentralChar_eq_one _ hsub (SymplecticTransfer.unif (ptV k' w).v)
  rw [hcc, cc_tw (nu_cont _) ha.pos, BaseChangeAndInduction.compNorm_mul₂, BaseChangeAndInduction.characterCompNorm_pow, BaseChangeAndInduction.characterCompNorm_nu hwv, MonoidHom.mul_apply, Units.val_mul, norm_mul,
    MonoidHom.pow_apply, Units.val_pow_eq_pow_val, norm_pow, BaseChangeAndInduction.characterCompNorm_apply, hu, mul_one] at n1
  have hz : z.re = 0 := re_zero_of ha.pos n1
  intro u
  have hb2 : tw (nu (ptV k' w) z) b ∈ LocalBaseChangeSupport w za Aa az := by rw [htw]; exact Multiset.mem_map_of_mem _ hb
  have := hsub _ hb2 u
  rw [cc_tw (nu_cont _) hb'.pos, MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val, norm_pow, norm_nu_of_re hz, one_pow, one_mul] at this
  exact this
end BaseChangeAndInduction.LocalBaseChange₃
end
end
