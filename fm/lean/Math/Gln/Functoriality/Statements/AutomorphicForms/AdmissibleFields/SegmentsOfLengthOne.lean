import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.DominanceSegmentLength
open AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
variable {x : Pt}
def weilPartDim (a : IrrF x) : ℕ := ⌊(a.1.1 1).re⌋₊
theorem one_le_weilPartDim (a : IrrF x) : 1 ≤ weilPartDim a := by
  obtain ⟨n, ρ, -, ⟨hn, -⟩, -, e⟩ := a.1.2
  have h1 : a.1.1 1 = (n : ℂ) := by
    rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
    have : ρ ⟨1, one_mem _⟩ = 1 := map_one ρ
    rw [this]
    simp
  rw [weilPartDim, h1]
  simpa using Nat.succ_le_of_lt hn
theorem dim_eq (a : IrrF x) : (locOf x).dim a = weilPartDim a * (a.2 + 1) := rfl
theorem hg_add (θ : ℝ) (φ ψ : Par x) : hgP θ (φ + ψ) = hgP θ φ + hgP θ ψ := by
  simp [hgP]
theorem hg_one (θ : ℝ) (a : IrrF x × ℝ) : hgP θ ({a} : Par x) = (locOf x).dim a.1 * max (a.2 - θ) 0 :=
  (congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _)
theorem hg_sup_one (θ : ℝ) (a : IrrF x × ℝ) : hgP θ (sup ({a} : Par x)) =
    weilPartDim a.1 * ∑ j ∈ Finset.range (a.1.2 + 1), max (a.2 + (((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j - θ) 0 := by
  have e1 : sup ({a} : Par x) = (Multiset.range (a.1.2 + 1)).map
      (fun j : ℕ => (((a.1.1, 0) : IrrF x), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j))) :=
    Multiset.singleton_bind _ _
  rw [hgP, e1, Finset.mul_sum]
  refine (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_))
  have e : (locOf x).dim ((a.1.1, 0) : IrrF x) = weilPartDim a.1 := by
    show weilPartDim a.1 * (0 + 1) = _
    simp
  simp only [Function.comp]
  rw [e]
  congr 2
  ring
theorem jensen_posPart_segment_le (r : ℕ) (c θ : ℝ) :
    (r + 1 : ℕ) * max (c - θ) 0 ≤ ∑ j ∈ Finset.range (r + 1), max (c + (((r + 1 : ℕ) : ℝ) - 1) / 2 - j - θ) 0 := by
  have s0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range (r + 1), max (c + (((r + 1 : ℕ) : ℝ) - 1) / 2 - j - θ) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  have s1 : ∑ j ∈ Finset.range (r + 1), (c + (((r + 1 : ℕ) : ℝ) - 1) / 2 - j - θ) ≤
      ∑ j ∈ Finset.range (r + 1), max (c + (((r + 1 : ℕ) : ℝ) - 1) / 2 - j - θ) 0 :=
    Finset.sum_le_sum fun _ _ => le_max_left _ _
  have s2 : ∑ j ∈ Finset.range (r + 1), (c + (((r + 1 : ℕ) : ℝ) - 1) / 2 - j - θ) = (r + 1 : ℕ) * (c - θ) := by
    have g : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) = n * (n - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, g]
    ring
  rcases le_total (c - θ) 0 with h | h
  · rw [max_eq_right h]; simpa using s0
  · rw [max_eq_left h, ← s2]; exact s1
theorem jensen_posPart_segment_lt (r : ℕ) (c : ℝ) :
    (r + 2 : ℕ) * max (c - c) 0 < ∑ j ∈ Finset.range (r + 2), max (c + (((r + 2 : ℕ) : ℝ) - 1) / 2 - j - c) 0 := by
  have h0 : (0 : ℝ) < max (c + (((r + 2 : ℕ) : ℝ) - 1) / 2 - ((0 : ℕ) : ℝ) - c) 0 := by
    refine lt_max_of_lt_left ?_
    push_cast
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have h1 := Finset.single_le_sum (f := fun j : ℕ => max (c + (((r + 2 : ℕ) : ℝ) - 1) / 2 - j - c) 0)
    (s := Finset.range (r + 2)) (fun _ _ => le_max_right _ _) (Finset.mem_range.2 (by omega : 0 < r + 2))
  simp only [sub_self, max_self, mul_zero]
  exact h0.trans_le h1
theorem le_one (θ : ℝ) (a : IrrF x × ℝ) : hgP θ ({a} : Par x) ≤ hgP θ (sup ({a} : Par x)) := by
  rw [hg_one, hg_sup_one, dim_eq, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (jensen_posPart_segment_le a.1.2 a.2 θ) (Nat.cast_nonneg _)
theorem lt_one (a : IrrF x × ℝ) (h : a.1.2 ≠ 0) : hgP a.2 ({a} : Par x) < hgP a.2 (sup ({a} : Par x)) := by
  obtain ⟨r, e⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hg_one, hg_sup_one, dim_eq, Nat.cast_mul, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (by exact_mod_cast one_le_weilPartDim a.1)
  rw [show a.1.2 + 1 = r + 2 by omega]
  exact jensen_posPart_segment_lt r a.2
theorem le_all (θ : ℝ) (φ : Par x) : hgP θ φ ≤ hgP θ (sup φ) := by
  induction φ using Multiset.induction with
  | empty => simp [hgP, sup]
  | cons a φ ih =>
    rw [← Multiset.singleton_add, hg_add, SymmetricPowerDeduction.Loc.sup_add, hg_add]
    exact add_le_add (le_one θ a) ih
theorem len_zero (φ : Par x) (h : ParameterMajorizedBy (sup φ) φ) (a) (ha : a ∈ φ) : a.1.2 = 0 := by
  by_contra n
  obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem ha
  have := h a.2
  rw [← Multiset.singleton_add, hg_add, SymmetricPowerDeduction.Loc.sup_add, hg_add] at this
  exact absurd this (not_le.2 (add_lt_add_of_lt_of_le (lt_one a n) (le_all a.2 ψ)))
theorem jensen_support_eq_of_dominance : SupportEqOfDominance := by
  intro x φ h
  have e : ∀ a ∈ φ, (Multiset.map (fun j : ℕ => ((locOf x).cu a.1, a.2 + ((((locOf x).len a.1 : ℕ) - 1 : ℝ) / 2 - j)))
      (Multiset.range ((locOf x).len a.1))) = {a} := by
    rintro ⟨⟨c, j⟩, t⟩ ha
    have : j = 0 := len_zero φ h _ ha
    subst this
    show Multiset.map (fun j : ℕ => (((c, 0) : IrrF x), t + ((((0 + 1 : ℕ) : ℝ) - 1) / 2 - j)))
      (Multiset.range (0 + 1)) = _
    have e2 : Multiset.range (0 + 1) = {0} := rfl
    rw [e2, Multiset.map_singleton]
    simp
    rfl
  rw [sup, Multiset.bind_congr (g := fun a => {a}) e]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
end AdmissibleField.DominanceSegmentLength
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.DominanceSegmentLength
open AdmissibleField.In
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
variable {x y : Pt} {s : G}
theorem res_add (φ ψ : Par x) : resP x y s (φ + ψ) = resP x y s φ + resP x y s ψ := by
  simp [resP]
theorem sum_dim_restrictIrreducible (o : Ov x y s) (a : IrrF x) : ((restrictIndecomposable x y s a).map (locOf y).dim).sum = (locOf x).dim a := by
  have h := dim_restrictParameter weil o ({(a, 0)} : Par x)
  have e1 : restrictParameter₂ x y s ({(a, 0)} : Par x) = (restrictIndecomposable x y s a).map fun c => (c, (0 : ℝ)) := Multiset.singleton_bind _ _
  rw [e1] at h
  have h1 : parameterDim (l := locOf y) ((restrictIndecomposable x y s a).map fun c => (c, (0 : ℝ))) = ((restrictIndecomposable x y s a).map (locOf y).dim).sum :=
    congrArg Multiset.sum (Multiset.map_map _ _ _)
  have h2 : parameterDim (l := locOf x) ({(a, 0)} : Par x) = (locOf x).dim a :=
    (congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _)
  exact h1.symm.trans (h.trans h2)
theorem sum_cast {α : Type} (M : Multiset α) (f : α → ℕ) (m : ℝ) :
    (M.map fun c => (f c : ℝ) * m).sum = ((M.map f).sum : ℕ) * m := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih => simp [ih, add_mul]
theorem hg_res_one (o : Ov x y s) (θ : ℝ) (a : IrrF x × ℝ) : hgP θ (resP x y s ({a} : Par x)) = hgP θ ({a} : Par x) := by
  have e1 : resP x y s ({a} : Par x) = (restrictIndecomposable x y s a.1).map fun c => (c, a.2) := Multiset.singleton_bind _ _
  have h1 : hgP θ ((restrictIndecomposable x y s a.1).map fun c => (c, a.2)) =
      ((restrictIndecomposable x y s a.1).map fun c => ((locOf y).dim c : ℝ) * max (a.2 - θ) 0).sum :=
    congrArg Multiset.sum (Multiset.map_map _ _ _)
  refine (congrArg (hgP θ) e1).trans (h1.trans (Eq.trans ?_ (hg_one θ a).symm))
  exact (sum_cast (restrictIndecomposable x y s a.1) (locOf y).dim _).trans
    (congrArg (fun n : ℕ => (n : ℝ) * max (a.2 - θ) 0) (sum_dim_restrictIrreducible o a.1))
theorem hg_res (o : Ov x y s) (θ : ℝ) (φ : Par x) : hgP θ (resP x y s φ) = hgP θ φ := by
  induction φ using Multiset.induction with
  | empty => simp [hgP, resP]
  | cons a φ ih =>
    rw [← Multiset.singleton_add, res_add, hg_add, hg_add]
    exact congrArg₂ (· + ·) (hg_res_one o θ a) ih
theorem restrict_tensor₂ (o : Ov x y s) (φ ψ : Par x) : resP x y s (tenP φ ψ) = tenP (resP x y s φ) (resP x y s ψ) :=
  resQ_tenP weil o φ ψ
theorem split_W (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) {g} (hg : g ∈ x.W) : s * g * s⁻¹ ∈ y.W := by
  rw [o.eqW weil]
  refine ⟨(o.memW weil).2 (by simpa [mul_assoc] using hg), hs g ((weil.le x).2 hg)⟩
theorem split_I (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) {g} (hg : g ∈ LocalInertiaGroup x.k x.P) :
    s * g * s⁻¹ ∈ LocalInertiaGroup y.k y.P := by
  have h1 : s * g * s⁻¹ ∈ LocalInertiaGroup x.k y.P := o.memI.2 (by simpa [mul_assoc] using hg)
  exact ⟨h1.1, hs g ((weil.le x).2 ((weil.le x).1 hg))⟩
theorem back_W (o : Ov x y s) {g} (hg : g ∈ y.W) : s⁻¹ * g * s ∈ x.W := (o.memW weil).1 (o.leW weil hg)
theorem back_I (o : Ov x y s) {g} (hg : g ∈ LocalInertiaGroup y.k y.P) : s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P := o.memI.1 (o.leI hg)
theorem isIrr_res (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (a : BoundedIrreducibleWeilCharacter x.k x.P) :
    IsIrr y.k y.P (restrictConjCharacter y.W s a.1) := by
  obtain ⟨n, ρ, h1, ⟨h2, h3⟩, ⟨C, h4⟩, e⟩ := a.2
  have k1 : ∀ g ∈ y.W, s⁻¹ * g * s ∈ x.W := fun g => back_W o
  have k2 : ∀ g ∈ LocalInertiaGroup y.k y.P, s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P := fun g => back_I o
  have surj : ∀ g : x.W, ∃ g' : y.W, cjH s y.W x.W k1 g' = g := fun g =>
    ⟨⟨s * g * s⁻¹, split_W o hs g.2⟩, Subtype.ext (by simp [cjH, mul_assoc])⟩
  refine ⟨n, ρ.comp (cjH s y.W x.W k1), h1.cj k1 k2, ⟨h2, fun V hV => h3 V fun g v hv => ?_⟩,
    ⟨C, fun g i j => h4 _ i j⟩, ?_⟩
  · obtain ⟨g', rfl⟩ := surj g
    exact hV g' v hv
  · rw [character_comp_conj, e]
    rfl
def trI (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (a : IrrF x × ℝ) : IrrF y × ℝ :=
  ((⟨restrictConjCharacter y.W s a.1.1.1, isIrr_res o hs a.1.1⟩, a.1.2), a.2)
theorem restrictIrreducible_of_split (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (a : IrrF x × ℝ) :
    (restrictIndecomposable x y s a.1).map (fun c => (c, a.2)) = {trI o hs a} := by
  have e : boundedConstituents y.k y.P (restrictConjCharacter y.W s a.1.1.1) = {⟨restrictConjCharacter y.W s a.1.1.1, isIrr_res o hs a.1.1⟩} :=
    boundedConstituents_eq_of_sum_eq weil (x := y) ((congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _))
  rw [restrictIndecomposable, e]
  rfl
theorem res_split (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (φ : Par x) :
    resP x y s φ = φ.map (trI o hs) := by
  exact (Multiset.bind_congr (g := fun a => {trI o hs a}) fun a _ => restrictIrreducible_of_split o hs a).trans (Multiset.bind_singleton φ _)
theorem val_one (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (a : IrrF x × ℝ) {g} (hg : g ∈ y.W) :
    (trI o hs a).1.1.1 g = a.1.1.1 (s⁻¹ * g * s) := restrictConjCharacter_of_mem hg
theorem unr_tr (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (a : IrrF x × ℝ) :
    IsUnramifiedIrreducible (trI o hs a).1.1 ↔ IsUnramifiedIrreducible a.1.1 := by
  constructor
  · intro h g hg
    have := h _ (split_I o hs hg)
    rw [val_one o hs a ((weil.le y).1 (split_I o hs hg))] at this
    simpa [mul_assoc] using this
  · intro h g hg
    rw [val_one o hs a ((weil.le y).1 hg)]
    exact h _ (back_I o hg)
theorem sup_tr (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (φ : Par x) :
    sup (φ.map (trI o hs) : Par y) = ((sup φ).map (trI o hs) : Par y) := by
  simp only [sup]
  refine (Multiset.bind_map _ _ _).trans ?_
  refine Eq.trans ?_ (Multiset.map_bind _ _ _).symm
  refine Multiset.bind_congr fun a _ => ?_
  refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
  rfl
theorem filt_map {α β : Type} (f : α → β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (M : Multiset α) (h : ∀ a, q (f a) ↔ p a) : (M.map f).filter q = (M.filter p).map f := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons]
    by_cases hp : p a
    · rw [Multiset.filter_cons_of_pos _ ((h a).2 hp), Multiset.filter_cons_of_pos _ hp, Multiset.map_cons, ih]
    · rw [Multiset.filter_cons_of_neg _ (fun e => hp ((h a).1 e)), Multiset.filter_cons_of_neg _ hp, ih]
theorem le_map {α β : Type} (f : α → β) (M : Multiset α) (T : Multiset β) (h : T ≤ M.map f) :
    ∃ T' ≤ M, T'.map f = T := by
  induction M using Multiset.induction generalizing T with
  | empty => exact ⟨0, le_rfl, by simpa using (Multiset.le_zero.1 (by simpa using h)).symm⟩
  | cons a M ih =>
    rw [Multiset.map_cons] at h
    by_cases m : f a ∈ T
    · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem m
      obtain ⟨T', h1, h2⟩ := ih U ((Multiset.cons_le_cons_iff _).1 h)
      exact ⟨a ::ₘ T', (Multiset.cons_le_cons_iff _).2 h1, by simp [h2]⟩
    · obtain ⟨T', h1, h2⟩ := ih T ((Multiset.le_cons_of_notMem m).1 h)
      exact ⟨T', h1.trans (Multiset.le_cons_self _ _), h2⟩
theorem unramifiedLinePart_map_split (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (φ : Par x) :
    unramifiedLinePart (φ.map (trI o hs) : Par y) = ((unramifiedLinePart φ).map (trI o hs) : Par y) :=
  filt_map _ _ _ φ fun a => unr_tr o hs a
theorem ab_split (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (φ : Par x) :
    AbP (φ.map (trI o hs) : Par y) ↔ AbP φ := by
  have e : ∀ a : IrrF x × ℝ, (trI o hs a).1.1.1 1 = a.1.1.1 1 := fun a => by
    rw [val_one o hs a (one_mem _)]
    simp
  constructor
  · intro h a ha
    exact (e a).symm.trans (h _ (Multiset.mem_map_of_mem _ ha))
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact (e a).trans (h a ha)
theorem filt_split (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (φ : Par x) :
    (sup (φ.map (trI o hs) : Par y)).filter (fun a => ¬ IsUnramifiedIrreducible a.1.1) =
      (((sup φ).filter fun a => ¬ IsUnramifiedIrreducible a.1.1).map (trI o hs) : Par y) := by
  rw [sup_tr]
  exact filt_map _ _ _ (sup φ) fun a => not_congr (unr_tr o hs a)
theorem prod_tr (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (T : Multiset (IrrF x × ℝ)) {g} (hg : g ∈ y.W) :
    ((T.map (trI o hs)).map fun a => a.1.1.1 g).prod = (T.map fun a => a.1.1.1 (s⁻¹ * g * s)).prod := by
  rw [Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => val_one o hs a hg)
theorem ramifiedSupportIndependent_map_iff (o : Ov x y s) (hs : ∀ g ∈ x.D, s * g * s⁻¹ ∈ Gal y.k) (φ : Par x) :
    RamifiedSupportIndependent (φ.map (trI o hs) : Par y) ↔ RamifiedSupportIndependent φ := by
  constructor
  · intro h T hT n
    obtain ⟨g, hg, e⟩ := h (T.map (trI o hs))
      ((filt_split o hs φ).symm ▸ Multiset.map_le_map hT) (fun e => n (Multiset.map_eq_zero.1 e))
    refine ⟨_, back_I o hg, fun e' => e ?_⟩
    exact (prod_tr o hs T ((weil.le y).1 hg)).trans e'
  · intro h T hT n
    rw [filt_split o hs φ] at hT
    obtain ⟨U, hU, rfl⟩ := le_map _ _ _ hT
    obtain ⟨g, hg, e⟩ := h U hU (by rintro rfl; exact n (Multiset.map_zero _))
    refine ⟨_, split_I o hs hg, fun e' => e ?_⟩
    have e2 := (prod_tr o hs U ((weil.le y).1 (split_I o hs hg))).symm.trans e'
    have c : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [c] at e2
    exact e2
end AdmissibleField.DominanceSegmentLength
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField
open AdmissibleField.In
open WeilDeligneTheory
theorem jensen_supportEqOfDominance_holds : AdmissibleField.In.SupportEqOfDominance := AdmissibleField.DominanceSegmentLength.jensen_support_eq_of_dominance
theorem parameterRestrictionLaws_holds : AdmissibleField.In.ParameterRestrictionLaws := fun x y s o φ ψ =>
  ⟨fun θ => AdmissibleField.DominanceSegmentLength.hg_res o θ φ, AdmissibleField.DominanceSegmentLength.restrict_tensor₂ o φ ψ, AdmissibleField.DominanceSegmentLength.res_add φ ψ, fun hs => by
    rw [AdmissibleField.DominanceSegmentLength.res_split o hs φ, AdmissibleField.DominanceSegmentLength.res_split o hs (unramifiedLinePart φ)]
    exact ⟨AdmissibleField.DominanceSegmentLength.unramifiedLinePart_map_split o hs φ, AdmissibleField.DominanceSegmentLength.ab_split o hs φ, AdmissibleField.DominanceSegmentLength.ramifiedSupportIndependent_map_iff o hs φ⟩⟩
end AdmissibleField
end
end
