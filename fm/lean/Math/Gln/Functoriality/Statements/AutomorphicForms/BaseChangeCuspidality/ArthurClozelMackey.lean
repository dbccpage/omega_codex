import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ArthurClozelMackeyCriteria

theorem sum_one_iff {ι : Type} [Fintype ι] (p : ι → Prop) (i0 : ι) (hi : p i0) :
    (∑ i, if p i then 1 else 0) = 1 ↔ ∀ i, i ≠ i0 → ¬ p i := by
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩ i hne hp
    have h1 : i ∈ Finset.univ.filter p := by simp [hp]
    have h2 : i0 ∈ Finset.univ.filter p := by simp [hi]
    rw [hx, Finset.mem_singleton] at h1 h2
    exact hne (h1.trans h2.symm)
  · intro h
    refine ⟨i0, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      by_contra hne
      exact h i hne hp
    · rintro rfl
      exact hi

theorem sum_one_ex {ι : Type} [Fintype ι] (p : ι → Prop) (h : (∑ i, if p i then 1 else 0) = 1) :
    ∃ i, p i ∧ ∀ j, p j → j = i := by
  rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one] at h
  obtain ⟨x, hx⟩ := h
  have h1 : x ∈ Finset.univ.filter p := by simp [hx]
  refine ⟨x, by simpa using h1, fun j hj => ?_⟩
  have h2 : j ∈ Finset.univ.filter p := by simp [hj]
  rwa [hx, Finset.mem_singleton] at h2

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem homPoleOrder_isCuspidalFamily (P : Pairing F) {a b : Fam F} (ha : IsCuspidalFamily a) (hb : IsCuspidalFamily b) :
    homPoleOrder a b = if Iso a b then 1 else 0 := P.cusp a b ha hb

theorem deg_eq [IsGalois F K] (w w' : Pl K) (h : w.under (𝓞 F) = w'.under (𝓞 F)) :
    w.asIdeal.inertiaDeg (𝓞 F) = w'.asIdeal.inertiaDeg (𝓞 F) := by
  have : (w.under (𝓞 F)).asIdeal.IsMaximal := (w.under (𝓞 F)).isMaximal
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have : w'.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨by rw [h]; rfl⟩
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup (w.under (𝓞 F)).asIdeal w.asIdeal w'.asIdeal Gal(K/F)

theorem mem_zeta (h : BaseChangeSatakeIdentities F K) {v : Pl F} {z : ℂ} (hz : z ∈ zeta F K v) :
    ∃ w : Pl K, w.under (𝓞 F) = v ∧ z ^ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  unfold zeta automorphicInductionSatake at hz
  rw [finsum_mem_eq_finite_toFinset_sum _ (h.fin v), Multiset.mem_sum] at hz
  obtain ⟨w, hw, hz⟩ := hz
  refine ⟨w, by simpa using hw, ?_⟩
  simp only [Multiset.singleton_bind] at hz
  exact (Polynomial.mem_nthRoots (h.deg w).1).1 hz

theorem baseChange_sing_iso_triv [IsGalois F K] (h : BaseChangeSatakeIdentities F K) {n : ℕ} (c : Fin n → Pl F → ℂ)
    (hz : Iso (zeta F K) fun v => Finset.univ.val.map (c · v)) (i : Fin n) :
    Iso (bc K (sing (c i))) triv := by
  have h2 := h.up (fun v => zeta F K v = Finset.univ.val.map (c · v)) hz
  unfold Iso
  filter_upwards [h2] with w hw
  have hm : c i (w.under (𝓞 F)) ∈ zeta F K (w.under (𝓞 F)) := by
    rw [hw]
    exact Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨w', hw', e⟩ := mem_zeta h hm
  have d := deg_eq (F := F) w' w hw'
  simp only [bc, sing, triv, Multiset.map_singleton]
  rw [← d, e]

theorem pole_sum (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (x : ι → Fam F) (m : ι → ℕ)
    (h : ∀ i ∈ s, Pole (x i) (m i)) : Pole (∑ i ∈ s, x i) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (k.poleOrderCalculus₂ F).2.2.2.1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (k.poleOrderCalculus₂ F).2.2.1 _ _ _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem tensorSatake_finset_sum (h0 : SatakeFamilyIdentities₂ F) {ι : Type} (s : Finset ι) (x : Fam F) (y : ι → Fam F) :
    tensorSatake x (∑ i ∈ s, y i) = ∑ i ∈ s, tensorSatake x (y i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [h0.comm, h0.zeroL]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h0.addR, ih]

theorem sum_sing {n : ℕ} (c : Fin n → Pl F → ℂ) :
    (fun v => Finset.univ.val.map (c · v)) = ∑ i, sing (c i) := by
  funext v
  rw [Finset.sum_apply]
  have e := Multiset.sum_map_singleton (Finset.univ.val.map (c · v))
  rw [Multiset.map_map] at e
  exact e.symm

theorem sing_one (c : Pl F → ℂ) :
    Iso (sing c) (sing fun _ => 1) ↔ ∀ᶠ v in cofinite, c v = 1 := by
  unfold Iso
  simp only [sing, Multiset.singleton_inj]

theorem norm_count (k : CuspidalityInputs) {n : ℕ} (c : Fin n → Pl F → ℂ) (hc : ∀ i, IsUnitaryHeckeCharacter₂ (c i))
    (hz : Iso (zeta F K) fun v => Finset.univ.val.map (c · v)) (a : Fam F) (ha : IsCuspidalFamily a) :
    Pole (tensorSatake (hom a a) (zeta F K)) (∑ i, if Iso (tw (c i) a) a then 1 else 0) := by
  have h0 := k.l0 F
  have P := k.pr F
  have hA := (k.dec F).ofCusp a ha
  have hz' : Iso (zeta F K) (∑ i, sing (c i)) := by rw [← sum_sing]; exact hz
  have e : Iso (∑ i, hom (tw (c i) a) a) (tensorSatake (hom a a) (zeta F K)) := by
    have e1 := h0.tensorIso₂ (hom a a) (hom a a) _ _ (h0.refl _) hz'
    rw [tensorSatake_finset_sum h0] at e1
    have e2 : ∀ i, tensorSatake (hom a a) (sing (c i)) = hom (tw (c i) a) a := fun i => by
      rw [h0.homE (tw (c i) a) a, h0.twE, h0.assoc, ← h0.homE, h0.comm]
    simp only [e2] at e1
    exact h0.symm _ _ e1
  refine (k.poleOrderCalculus₂ F).2.1 _ _ _ e (pole_sum k _ _ _ fun i _ => ?_)
  have hcu : IsCuspidalFamily (tw (c i) a) := ((k.ops F).2.2 a ha).2.2.1 (c i) (hc i)
  have e3 := P.pole _ _ ((k.dec F).ofCusp _ hcu) hA
  rwa [homPoleOrder_isCuspidalFamily P hcu ha] at e3

theorem chr_count (k : CuspidalityInputs) (adj : AdjunctionInExtensions) {n : ℕ} (c : Fin n → Pl F → ℂ) (hc : ∀ i, IsUnitaryHeckeCharacter₂ (c i))
    (hz : Iso (zeta F K) fun v => Finset.univ.val.map (c · v)) (d : Pl F → ℂ) (hd : IsUnitaryHeckeCharacter₂ d)
    (hb : Iso (bc K (sing d)) triv) : (∑ i, if Iso (sing (c i)) (sing d) then 1 else 0) = 1 := by
  have h0 := k.l0 F
  have P := k.pr F
  have l1 := k.l1 F K
  have hdi : IsUnitaryHeckeCharacter₂ d⁻¹ := ((k.dec F).chr d hd).2.1
  have hb' : Iso (bc K (sing d⁻¹)) triv := by
    have e := (k.l0 K).dualI _ _ hb
    rwa [← l1.baseChange_dual, h0.dualS, (k.l0 K).dual1] at e
  have ht : IsCuspidalFamily (triv : Fam K) := (k.ops K).1
  have hAut : Aut (bc K (sing d⁻¹)) :=
    (k.dec K).isoA _ _ ((k.l0 K).symm _ _ hb') ((k.dec K).ofCusp _ ht)
  have p1 := (adj F K).zeta1 d⁻¹ hdi hAut
  rw [if_pos hb'] at p1
  have hz' : Iso (zeta F K) (∑ i, sing (c i)) := by rw [← sum_sing]; exact hz
  have e : Iso (∑ i, hom (sing (c i)) (sing d)) (tw d⁻¹ (zeta F K)) := by
    have e1 := h0.tensorIso₂ (sing d⁻¹) (sing d⁻¹) _ _ (h0.refl _) hz'
    rw [tensorSatake_finset_sum h0, ← h0.twE d⁻¹ (zeta F K)] at e1
    have e2 : ∀ i, tensorSatake (sing d⁻¹) (sing (c i)) = hom (sing (c i)) (sing d) := fun i => by
      rw [h0.homE, h0.dualS, h0.comm]
    simp only [e2] at e1
    exact h0.symm _ _ e1
  have p2 : Pole (tw d⁻¹ (zeta F K)) (∑ i, if Iso (sing (c i)) (sing d) then 1 else 0) := by
    refine (k.poleOrderCalculus₂ F).2.1 _ _ _ e (pole_sum k _ _ _ fun i _ => ?_)
    have hci : IsCuspidalFamily (sing (c i)) := hc i
    have hdc : IsCuspidalFamily (sing d) := hd
    have e3 := P.pole _ _ ((k.dec F).ofCusp _ hci) ((k.dec F).ofCusp _ hdc)
    rwa [homPoleOrder_isCuspidalFamily P hci hdc] at e3
  exact (k.poleOrderCalculus₂ F).1 _ _ _ p2 p1

end
end TransferCuspidality.ArthurClozelMackeyCriteria

namespace TransferCuspidality

theorem critB (k : CuspidalityInputs) (adj : AdjunctionInExtensions) : BaseChangeCuspidalityCriterion₂ := by
  intro F K _ _ _ _ _ a ha hB
  have PK := k.pr K
  have h0 := k.l0 F
  have l1 := k.l1 F K
  have hN : Pole (tensorSatake (hom a a) (zeta F K)) (homPoleOrder (bc K a) (bc K a)) := (adj F K).norm a a hB hB
  have h1 : IsCuspidalFamily (bc K a) ↔ homPoleOrder (bc K a) (bc K a) = 1 := PK.crit _ hB
  refine ⟨?_, fun hab => ?_⟩
  · rw [h1]
    constructor
    · intro e
      rwa [e] at hN
    · intro hp
      exact (k.poleOrderCalculus₂ F).1 _ _ _ hN hp
  · have := hab
    have : IsGalois F K := inferInstance
    obtain ⟨c, hc, hz⟩ := k.cf2 F K hab
    have eN := (k.poleOrderCalculus₂ F).1 _ _ _ hN (ArthurClozelMackeyCriteria.norm_count k c hc hz a ha)
    have hone : IsUnitaryHeckeCharacter₂ (fun _ : Pl F => (1 : ℂ)) := (k.ops F).1
    have hb1 : Iso (bc K (sing fun _ : Pl F => (1 : ℂ))) triv := by
      rw [h0.sing1, l1.bcOne]
      exact (k.l0 K).refl _
    obtain ⟨i0, hi0, hu⟩ := ArthurClozelMackeyCriteria.sum_one_ex _ (ArthurClozelMackeyCriteria.chr_count k adj c hc hz _ hone hb1)
    have hi0' := (ArthurClozelMackeyCriteria.sing_one _).1 hi0
    have hT : Iso (tw (c i0) a) a := by
      unfold Iso
      filter_upwards [hi0'] with v hv
      simp [tw, hv]
    rw [h1, eN, ArthurClozelMackeyCriteria.sum_one_iff _ i0 hT]
    constructor
    · rintro h ⟨d, hd, hbd, hda⟩
      obtain ⟨j, hj, -⟩ := ArthurClozelMackeyCriteria.sum_one_ex _ (ArthurClozelMackeyCriteria.chr_count k adj c hc hz d hd.1 hbd)
      have hjT : Iso (tw (c j) a) a := by
        refine h0.trans _ _ _ ?_ hda
        rw [h0.twE, h0.twE d]
        exact h0.tensorIso₂ _ _ _ _ hj (h0.refl _)
      refine h j ?_ hjT
      rintro rfl
      apply hd.2
      have e := h0.trans _ _ _ (h0.symm _ _ hj) hi0
      exact (ArthurClozelMackeyCriteria.sing_one _).1 e
    · intro h i hne hTi
      refine h ⟨c i, ⟨hc i, fun hi => hne (hu i ((ArthurClozelMackeyCriteria.sing_one _).2 hi))⟩,
        ArthurClozelMackeyCriteria.baseChange_sing_iso_triv l1 c hz i, hTi⟩

theorem critA (k : CuspidalityInputs) (adj : AdjunctionInExtensions) : InductionCuspidalityCriterion := by
  intro F K _ _ _ _ _ b hb hA
  have P := k.pr F
  have l2 := k.l2 F K
  have h0 := k.l0 K
  refine ⟨P.critP _ hA, fun hG => ?_⟩
  choose c hc using fun σ : Gal(K/F) => l2.ex σ b
  have hcu : ∀ σ, IsCuspidalFamily (c σ) := fun σ => ((adj F K).conj σ b _ (hc σ)).2 hb
  have hAb := (k.dec K).ofCusp b hb
  have e := (adj F K).gal hG b b c hAb hAb hc
  have e2 : ∀ σ, homPoleOrder b (c σ) = if IsGaloisConjugate σ b b then 1 else 0 := by
    intro σ
    have e3 := l2.uniq σ b (c σ) b (hc σ)
    have e4 : Iso b (c σ) ↔ IsGaloisConjugate σ b b :=
      ⟨fun h => e3.2 (h0.symm _ _ h), fun h => h0.symm _ _ (e3.1 h)⟩
    rw [(k.pr K).cusp _ _ hb (hcu σ)]
    simp only [e4]
  have h1 : IsGaloisConjugate (1 : Gal(K/F)) b b := (l2.one b b).2 (h0.refl b)
  rw [P.crit _ hA, e]
  simp only [e2]
  exact ArthurClozelMackeyCriteria.sum_one_iff _ 1 h1

theorem crit (k : CuspidalityInputs) (adj : AdjunctionInExtensions) : TransferCuspidalityCriteria := by
  intro F K _ _ _ _ _
  exact ⟨critB k adj F K, critA k adj F K⟩

end TransferCuspidality
