import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace Lim

abbrev T : Type := UnitAddCircle

theorem circlePoint_add (s t : T) : circlePoint₂ (s + t) = circlePoint₂ s * circlePoint₂ t := by simp only [circlePoint₂, AddCircle.toCircle_add, Circle.coe_mul]
theorem circlePoint_zero : circlePoint₂ 0 = 1 := by simp [circlePoint₂]
theorem norm_circlePoint (t : T) : ‖circlePoint₂ t‖ = 1 := Circle.norm_coe _
theorem circlePoint_neg (t : T) : circlePoint₂ (-t) = conj (circlePoint₂ t) := by
  simp only [circlePoint₂, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
theorem circlePoint_mul_conj (t : T) : circlePoint₂ t * conj (circlePoint₂ t) = 1 := by rw [← circlePoint_neg, ← circlePoint_add, add_neg_cancel, circlePoint_zero]
theorem circlePoint_injective : Function.Injective circlePoint₂ := fun _ _ h => AddCircle.injective_toCircle one_ne_zero (Circle.ext h)
theorem continuous_circlePoint₂ : Continuous circlePoint₂ := continuous_subtype_val.comp AddCircle.continuous_toCircle
theorem exists_circlePoint_eq_of_norm_eq_one (y : ℂ) (h : ‖y‖ = 1) : ∃ t, circlePoint₂ t = y := by
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective ⟨y, by simpa [Submonoid.unitSphere] using h⟩
  refine ⟨t, ?_⟩
  rw [AddCircle.homeomorphCircle_apply] at ht
  unfold circlePoint₂
  rw [ht]
theorem circlePoint_multiset_sum (w : Multiset T) : circlePoint₂ w.sum = (w.map circlePoint₂).prod := by
  induction w using Multiset.induction_on with
  | empty => simp [circlePoint_zero]
  | cons a w ih => simp [circlePoint_add, ih]

theorem exists_enum {X : Type} (a : Multiset X) : ∃ (n : ℕ) (α : Fin n → X), Finset.univ.val.map α = a := by
  induction a using Quotient.inductionOn with
  | _ l =>
    refine ⟨l.length, l.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get]
    rfl

variable {𝒰 : Ultrafilter ℕ}

theorem exists_seq {X : ℕ → Type} [∀ i, Nonempty (X i)] (d : ℕ) (m : ∀ i, Multiset (X i))
    (h : ∀ᶠ i in (𝒰 : Filter ℕ), (m i).card = d) : ∃ W : Multiset (∀ i, X i), ∀ᶠ i in (𝒰 : Filter ℕ), W.map (· i) = m i := by
  induction d generalizing m with
  | zero => exact ⟨0, h.mono fun i hi => by rw [Multiset.card_eq_zero.1 hi]; rfl⟩
  | succ d ih =>
    have h1 : ∀ i, ∃ (a : X i) (s : Multiset (X i)), (m i).card = d + 1 → s.card = d ∧ m i = a ::ₘ s := by
      intro i
      by_cases hi : (m i).card = d + 1
      · obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (m i).card by omega)
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
        refine ⟨a, s, fun _ => ⟨?_, hs⟩⟩
        rw [hs, Multiset.card_cons] at hi
        omega
      · exact ⟨Classical.arbitrary _, 0, fun h => absurd h hi⟩
    choose a s has using h1
    obtain ⟨W, hW⟩ := ih s (h.mono fun i hi => (has i hi).1)
    refine ⟨a ::ₘ W, ?_⟩
    filter_upwards [h, hW] with i h1 h2
    rw [Multiset.map_cons, h2, (has i h1).2]

theorem exists_const (f : ℕ → ℕ) (B : ℕ) (h : ∀ᶠ i in (𝒰 : Filter ℕ), f i ≤ B) : ∃ d, ∀ᶠ i in (𝒰 : Filter ℕ), f i = d := by
  obtain ⟨d, -, hd⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun d i => f i = d) (Set.finite_Iic B)).1
    (h.mono fun i hi => ⟨f i, hi, rfl⟩)
  exact ⟨d, hd⟩

theorem ev_all {X : Type} (W : Multiset X) (p : X → ℕ → Prop) (h : ∀ y ∈ W, ∀ᶠ i in (𝒰 : Filter ℕ), p y i) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ y ∈ W, p y i := by
  have := (eventually_all_finset W.toFinset (l := (𝒰 : Filter ℕ)) (p := p)).2 fun y hy => h y (Multiset.mem_toFinset.1 hy)
  exact this.mono fun i hi y hy => hi y (Multiset.mem_toFinset.2 hy)

variable (𝒰) in
def lm (f : ℕ → T) : T := (𝒰.map f).lim

theorem tendsto_lm (f : ℕ → T) : Tendsto f 𝒰 (𝓝 (lm 𝒰 f)) := (𝒰.map f).le_nhds_lim
theorem lm_eq {f : ℕ → T} {t : T} (h : Tendsto f 𝒰 (𝓝 t)) : lm 𝒰 f = t := tendsto_nhds_unique (tendsto_lm f) h
theorem lm_add (f g : ℕ → T) : lm 𝒰 (f + g) = lm 𝒰 f + lm 𝒰 g := lm_eq ((tendsto_lm f).add (tendsto_lm g))
theorem lm_neg (f : ℕ → T) : lm 𝒰 (-f) = -lm 𝒰 f := lm_eq (tendsto_lm f).neg
theorem lm_zero : lm 𝒰 0 = 0 := lm_eq tendsto_const_nhds
theorem lm_congr {f g : ℕ → T} (h : ∀ᶠ i in (𝒰 : Filter ℕ), f i = g i) : lm 𝒰 f = lm 𝒰 g :=
  lm_eq ((tendsto_lm g).congr' (h.mono fun _ e => e.symm))
theorem lm_sum (W : Multiset (ℕ → T)) : lm 𝒰 W.sum = (W.map (lm 𝒰)).sum := by
  induction W using Multiset.induction_on with
  | empty => simp [lm_zero]
  | cons a w ih => simp [lm_add, ih]

theorem lm_uniq (W W' : Multiset (ℕ → T)) (h : ∀ᶠ i in (𝒰 : Filter ℕ), W.map (· i) = W'.map (· i)) :
    W.map (lm 𝒰) = W'.map (lm 𝒰) := by
  induction W using Multiset.induction_on generalizing W' with
  | empty =>
    obtain ⟨i, hi⟩ := h.exists
    rw [Multiset.map_eq_zero.1 hi.symm]
  | cons f W ih =>
    obtain ⟨g, hg, hfg⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (g : ℕ → T) i => g i = f i) W'.finite_toSet).1
      (h.mono fun i hi => Multiset.mem_map.1 (by rw [← hi, Multiset.map_cons]; exact Multiset.mem_cons_self _ _))
    obtain ⟨V, rfl⟩ := Multiset.exists_cons_of_mem hg
    rw [Multiset.map_cons, Multiset.map_cons, lm_congr hfg, ih V]
    filter_upwards [h, hfg] with i h1 h2
    rw [Multiset.map_cons, Multiset.map_cons, h2] at h1
    exact (Multiset.cons_inj_right _).1 h1

variable (𝒰) in
def Rep (W : Multiset (ℕ → T)) (m : ℕ → Multiset ℂ) : Prop := ∀ᶠ i in (𝒰 : Filter ℕ), W.map (fun f => circlePoint₂ (f i)) = m i
variable (𝒰) in
def L (m : ℕ → Multiset ℂ) : Multiset T := if h : ∃ W, Rep 𝒰 W m then h.choose.map (lm 𝒰) else 0

theorem L_eq {W : Multiset (ℕ → T)} {m : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) : L 𝒰 m = W.map (lm 𝒰) := by
  have h0 : ∃ W, Rep 𝒰 W m := ⟨W, h⟩
  rw [L, dif_pos h0]
  refine lm_uniq _ _ ?_
  filter_upwards [h, h0.choose_spec] with i h1 h2
  refine Multiset.map_injective circlePoint_injective ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact h2.trans h1.symm

theorem Rep.congr {W : Multiset (ℕ → T)} {m m' : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) (e : ∀ᶠ i in (𝒰 : Filter ℕ), m i = m' i) : Rep 𝒰 W m' := by
  filter_upwards [h, e] with i h1 h2
  exact h1.trans h2

theorem exists_rep (d : ℕ) (m : ℕ → Multiset ℂ) (h : ∀ᶠ i in (𝒰 : Filter ℕ), (m i).card = d ∧ ∀ y ∈ m i, ‖y‖ = 1) :
    ∃ W, Rep 𝒰 W m ∧ W.card = d := by
  have h1 : ∀ y : ℂ, ∃ t, ‖y‖ = 1 → circlePoint₂ t = y := fun y => by
    by_cases hy : ‖y‖ = 1
    · exact (exists_circlePoint_eq_of_norm_eq_one y hy).imp fun _ e _ => e
    · exact ⟨0, fun h => absurd h hy⟩
  choose a ha using h1
  obtain ⟨W, hW⟩ := exists_seq (𝒰 := 𝒰) (X := fun _ => T) d (fun i => (m i).map a) (h.mono fun i hi => by rw [Multiset.card_map, hi.1])
  refine ⟨W, ?_, ?_⟩
  · filter_upwards [h, hW] with i h1 h2
    have h3 := congrArg (Multiset.map circlePoint₂) h2
    rw [Multiset.map_map, Multiset.map_map] at h3
    refine h3.trans ?_
    conv_rhs => rw [← Multiset.map_id (m i)]
    exact Multiset.map_congr rfl fun y hy => ha y (h1.2 y hy)
  · obtain ⟨i, h1, h2⟩ := (h.and hW).exists
    have h3 := congrArg Multiset.card h2
    rw [Multiset.card_map, Multiset.card_map] at h3
    exact h3.trans h1.1

def multisetPairwiseSums {X : Type} [Add X] (w w' : Multiset X) : Multiset X := w.bind fun κ => w'.map (κ + ·)

theorem map_multisetPairwiseSums {X Y : Type} [Add X] [Add Y] (f g h : X → Y) (e : ∀ a b, h (a + b) = f a + g b) (w w' : Multiset X) :
    (multisetPairwiseSums w w').map h = multisetPairwiseSums (w.map f) (w'.map g) := by
  unfold multisetPairwiseSums
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun κ _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun κ' _ => e κ κ'

theorem Rep.tens {W W' : Multiset (ℕ → T)} {m m' : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) (h' : Rep 𝒰 W' m') :
    Rep 𝒰 (multisetPairwiseSums W W') fun i => tens (m i) (m' i) := by
  filter_upwards [h, h'] with i h1 h2
  rw [← h1, ← h2]
  unfold multisetPairwiseSums UnramifiedPlaces.PotentialAutomorphy.tens
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun κ _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun κ' _ => circlePoint_add _ _

theorem Rep.add {W W' : Multiset (ℕ → T)} {m m' : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) (h' : Rep 𝒰 W' m') :
    Rep 𝒰 (W + W') fun i => m i + m' i := by
  filter_upwards [h, h'] with i h1 h2
  rw [Multiset.map_add, h1, h2]

theorem Rep.star {W : Multiset (ℕ → T)} {m : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) : Rep 𝒰 (W.map (-·)) fun i => (m i).map conj := by
  filter_upwards [h] with i h1
  rw [← h1, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun f _ => circlePoint_neg _

theorem Rep.prod {W : Multiset (ℕ → T)} {m : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) : Rep 𝒰 {W.sum} fun i => {(m i).prod} := by
  filter_upwards [h] with i h1
  have h2 : W.sum i = (W.map (· i)).sum := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : ℕ => T) i) W
  rw [← h1, Multiset.map_singleton, h2, circlePoint_multiset_sum, Multiset.map_map]
  rfl

theorem rep_one : Rep 𝒰 {0} fun _ => {1} := Eventually.of_forall fun i => by
  rw [Multiset.map_singleton]
  exact congrArg _ circlePoint_zero

theorem rep_sum {ι : Type} (V : Multiset ι) (m : ι → ℕ → Multiset ℂ) (h : ∀ y ∈ V, ∃ W, Rep 𝒰 W (m y)) :
    ∃ W, Rep 𝒰 W (fun i => (V.map (m · i)).sum) ∧ W.map (lm 𝒰) = (V.map fun y => L 𝒰 (m y)).sum := by
  induction V using Multiset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun i => rfl, rfl⟩
  | cons a V ih =>
    obtain ⟨W, h1, h2⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨W', h3⟩ := h a (Multiset.mem_cons_self _ _)
    refine ⟨W' + W, (h3.add h1).congr (Eventually.of_forall fun i => ?_), ?_⟩
    · rw [Multiset.map_cons, Multiset.sum_cons]
    · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, h2, L_eq h3]

theorem Rep.tendsto {W : Multiset (ℕ → T)} {m : ℕ → Multiset ℂ} (h : Rep 𝒰 W m) :
    Tendsto (fun i => (m i).sum) 𝒰 (𝓝 ((L 𝒰 m).map circlePoint₂).sum) := by
  rw [L_eq h, Multiset.map_map]
  refine (tendsto_multiset_sum (f := fun (f : ℕ → T) i => circlePoint₂ (f i)) W fun f _ => (continuous_circlePoint₂.tendsto _).comp (tendsto_lm f)).congr' ?_
  filter_upwards [h] with i h1
  rw [h1]

abbrev G : Type := AddMonoidAlgebra ℤ T

def hm {B : Type} [CommRing B] (χ : T → B) (h0 : χ 0 = 1) (ha : ∀ s t, χ (s + t) = χ s * χ t) : G →+* B :=
  (AddMonoidAlgebra.lift ℤ B T { toFun := fun t => χ t.toAdd, map_one' := h0, map_mul' := fun _ _ => ha _ _ }).toRingHom

theorem hm_single_one_eq_apply {B : Type} [CommRing B] (χ : T → B) (h0 ha) (t : T) : hm χ h0 ha (AddMonoidAlgebra.single t 1) = χ t :=
  (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)

theorem hom_ext {B : Type} [CommRing B] {f g : G →+* B} (h : ∀ t, f (AddMonoidAlgebra.single t 1) = g (AddMonoidAlgebra.single t 1)) : f = g :=
  AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun t => h t.toAdd)

def S : Multiset T →+ G := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun t => AddMonoidAlgebra.single t (1 : ℤ))

theorem S_apply (w : Multiset T) : S w = (w.map fun t => AddMonoidAlgebra.single t (1 : ℤ)).sum := rfl

theorem S_tadd_eq_mul (w w' : Multiset T) : S (multisetPairwiseSums w w') = S w * S w' := by
  rw [S_apply, S_apply, S_apply, multisetPairwiseSums, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun κ _ => ?_
  rw [← Multiset.sum_map_mul_left, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun κ' _ => ?_
  simp [AddMonoidAlgebra.single_mul_single]

theorem hm_S_eq_sum_map {B : Type} [CommRing B] (χ : T → B) (h0 ha) (w : Multiset T) : hm χ h0 ha (S w) = (w.map χ).sum := by
  rw [S_apply, map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun t _ => hm_single_one_eq_apply χ h0 ha t

def aug : G →+* ℤ := hm (fun _ => 1) rfl fun _ _ => rfl
def ng : G →+* G := hm (fun t => AddMonoidAlgebra.single (-t) 1) (by rw [neg_zero]; rfl) fun s t => by
  rw [AddMonoidAlgebra.single_mul_single, neg_add, one_mul]
def J : G →+* AddMonoidAlgebra ℂ T := hm (fun t => AddMonoidAlgebra.single t 1) rfl fun s t => by
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
def E : G →+* ℂ := hm circlePoint₂ circlePoint_zero circlePoint_add

theorem aug_S (w : Multiset T) : aug (S w) = w.card := by rw [aug, hm_S_eq_sum_map]; simp
theorem negation_multisetSum (w : Multiset T) : ng (S w) = S (w.map (-·)) := by rw [ng, hm_S_eq_sum_map, S_apply, Multiset.map_map]; rfl
theorem J_S (w : Multiset T) : J (S w) = (w.map fun t => AddMonoidAlgebra.single t (1 : ℂ)).sum := by rw [J, hm_S_eq_sum_map]
theorem E_S (w : Multiset T) : E (S w) = (w.map circlePoint₂).sum := by rw [E, hm_S_eq_sum_map]
theorem S_zero : S {0} = 1 := by rw [S_apply, Multiset.map_singleton, Multiset.sum_singleton]; rfl

theorem negation_negation (g : G) : ng (ng g) = g := by
  have : ng.comp ng = RingHom.id G := hom_ext fun t => by
    rw [RingHom.comp_apply, RingHom.id_apply, ng, hm_single_one_eq_apply, hm_single_one_eq_apply, neg_neg]
  exact RingHom.congr_fun this g

theorem eval_negation_eq_conj (g : G) : E (ng g) = conj (E g) := by
  have : E.comp ng = (starRingEnd ℂ).comp E := hom_ext fun t => by
    rw [RingHom.comp_apply, RingHom.comp_apply, ng, hm_single_one_eq_apply, E, hm_single_one_eq_apply, hm_single_one_eq_apply, circlePoint_neg]
  exact RingHom.congr_fun this g

theorem augmentation_negation (g : G) : aug (ng g) = aug g := by
  have : aug.comp ng = aug := hom_ext fun t => by
    rw [RingHom.comp_apply, ng, hm_single_one_eq_apply, aug, hm_single_one_eq_apply, hm_single_one_eq_apply]
  exact RingHom.congr_fun this g

theorem ev_J (g : G) : ev circlePoint₂ (J g) = E g := by
  let e : AddMonoidAlgebra ℂ T →ₐ[ℂ] ℂ :=
    AddMonoidAlgebra.lift ℂ ℂ T { toFun := fun t => circlePoint₂ t.toAdd, map_one' := circlePoint_zero, map_mul' := fun _ _ => circlePoint_add _ _ }
  have h1 : ∀ f, e f = ev circlePoint₂ f := fun f => AddMonoidAlgebra.lift_apply _ _
  have : e.toRingHom.comp J = E := hom_ext fun t => by
    rw [RingHom.comp_apply, J, hm_single_one_eq_apply, E, hm_single_one_eq_apply]
    exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  rw [← h1]
  exact RingHom.congr_fun this g

end Lim
end UnramifiedPlaces.PotentialAutomorphy
