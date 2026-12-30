import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Separating
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.AtomCount

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter MeasureTheory OrderDual
open scoped Pointwise

theorem hasProductFormula : HasProductFormula Place.abs {w | w.1 = none} :=
  ⟨fun a _ => Place.integrable_log_abs a, fun a _ => Place.integral_log_abs a, Place.measurableSet_above _,
    Place.volume_above _, fun _ => Place.abs_ratCast_of_none⟩

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] {𝒞 : Profinite.{0}}

namespace Tower
variable (T : Tower p F)

def generated (S : Finset F) : IntermediateField Qbar F := T.X ⊔ .adjoin Qbar S

theorem generated_fg (S : Finset F) : (T.generated S).FG :=
  IntermediateField.fg_sup T.fg (IntermediateField.fg_adjoin_finset S)

theorem mem_generated {S : Finset F} {f : F} (h : f ∈ S) : f ∈ T.generated S :=
  le_sup_right (a := T.X) (IntermediateField.subset_adjoin _ _ h)

def towerOver (S : Finset F) : IntermediateField Qbar F := T.generated S ⊔ T.tower

theorem le_towerOver (S : Finset F) : T.X ≤ T.towerOver S := le_sup_left.trans le_sup_left

theorem mem_towerOver {S : Finset F} {f : F} (h : f ∈ S) : f ∈ T.towerOver S :=
  le_sup_left (b := T.tower) (T.mem_generated h)

theorem towerOver_mono : Monotone T.towerOver := fun _ _ h =>
  sup_le_sup_right (sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ (Finset.coe_subset.2 h)) _) _

theorem exists_generated_ne {K : IntermediateField Qbar F} (hK : T.X ≤ K) (z : Point F) {E : Set (Point F)}
    (hE : E.Finite) : ∃ S, T.generated S ≤ K ∧
      ∀ z' ∈ E, Point.SameCentre (T.generated S) T.t z z' → Point.SameCentre K T.t z z' := by
  obtain ⟨s, hs⟩ := T.isLinearSystem.exists_inChart z
  have (z' : Point F) : ∃ f ∈ chart K T.t s, z f = z' f → ∀ f ∈ chart K T.t s, z f = z' f := by
    by_cases! h : ∀ f ∈ chart K T.t s, z f = z' f
    · exact ⟨0, zero_mem _, fun _ => h⟩
    · exact h.imp fun f h => ⟨h.1, fun e => (h.2 e).elim⟩
  choose f hf h using this
  refine ⟨(hE.image f).toFinset, sup_le hK (IntermediateField.adjoin_le_iff.2 ?_), fun z' hz' H => ?_⟩
  · rw [Set.Finite.coe_toFinset, Set.image_subset_iff]
    exact fun z' _ => (hf z').1
  obtain ⟨h1, h2⟩ := (hs.sameCentre_iff (T.isLinearSystem.mono le_sup_left)).1 H
  exact ⟨s, hs, h1, h z' (h2 _ ⟨T.mem_generated ((hE.image f).mem_toFinset.2 ⟨z', hz', rfl⟩), (hf z').2⟩)⟩

def centreSetoid {K : IntermediateField Qbar F} (hK : T.X ≤ K) : Setoid (𝒞 × T.interior) where
  r x y := Point.SameCentre K T.t x.2.1 y.2.1
  iseqv := ⟨fun _ => .refl T.isLinearSystem _, .symm, fun h => h.trans (T.isLinearSystem.mono hK)⟩

def levelSetoid (i : (DiscreteQuotient 𝒞)ᵒᵈ × Finset F) : Setoid (𝒞 × T.interior) :=
  Setoid.ker (fun x => (ofDual i.1).proj x.1) ⊓ T.centreSetoid (T.le_towerOver i.2)

theorem isCompleteTower [DecidableEq F] : IsCompleteTower (T.levelSetoid (𝒞 := 𝒞)) where
  antitone _ _ h _ _ hr :=
    ⟨congrArg (DiscreteQuotient.ofLE h.1) hr.1, Point.SameCentre.mono hr.2 (T.towerOver_mono h.2)⟩
  complete x hx := by
    have ht (S) := T.isLinearSystem.mono (T.le_towerOver S)
    obtain ⟨c, hc⟩ := DiscreteQuotient.exists_of_compat (fun Q => Q.proj (x (toDual Q, ∅)).1)
      fun A B h => Eq.symm (hx (toDual B, ∅) (toDual A, ∅) ⟨h, le_rfl⟩).1
    obtain ⟨z, hz⟩ := Point.exists_sameCentre (K := fun i : (DiscreteQuotient 𝒞)ᵒᵈ × _ => T.towerOver i.2)
      (T.towerOver_mono.comp monotone_snd).directed_le (fun _ => ht _) (fun i => (x i).2.1) fun i j h =>
        Point.SameCentre.trans (hx i _ le_sup_left).2 (ht _)
          (Point.SameCentre.mono (hx j (i ⊔ j) le_sup_right).2 h).symm
    exact ⟨⟨c, z, T.mem_interior (x ⊥).2.2 ((hz ⊥).mono (T.le_towerOver _))⟩, fun i =>
      ⟨((hc (ofDual i.1)).trans (hx (i.1, ∅) i ⟨le_rfl, Finset.empty_subset _⟩).1).symm, hz i⟩⟩

def ball (u : Set F) (w : Place) (c : ℝ) : Set (𝒞 × T.interior → Qbar) :=
  {φ | ∃ f : LocallyConstant 𝒞 F, (∀ a, Dominated w.abs u (Real.exp c) (f a)) ∧
    ∀ x, x.2.1 ∈ T.domain u → φ x = x.2.1 (f x.1)}

variable {T} {u : Set F} {h : Place → ℝ} {w : Place} {c : ℝ} {i : (DiscreteQuotient 𝒞)ᵒᵈ × Finset F}

theorem exists_mem_ball (f : (ofDual i.1 : DiscreteQuotient 𝒞) → F) (hf : ∀ q, f q ∈ T.towerOver i.2)
    (hd : ∀ q, Dominated w.abs u (Real.exp c) (f q)) : ∃ φ ∈ T.ball u w c, Invariant (T.levelSetoid i) φ ∧
      ∀ x, (x.2.1 ∈ T.domain u → φ x = x.2.1 (f ((ofDual i.1).proj x.1))) ∧ (x.2.1 ∉ T.domain u → φ x = 0) := by
  classical
  have ht := T.isLinearSystem.mono (T.le_towerOver i.2)
  refine ⟨fun x => if x.2.1 ∈ T.domain u then x.2.1 (f ((ofDual i.1).proj x.1)) else 0,
    ⟨⟨_, (ofDual i.1).proj_isLocallyConstant.comp f⟩, fun _ => hd _, fun _ h => ite_eq_left h⟩, fun x y hr => ?_,
    fun _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩
  have h1 : (ofDual i.1).proj x.1 = (ofDual i.1).proj y.1 := hr.1
  have h2 : Point.SameCentre (T.towerOver i.2) T.t x.2.1 y.2.1 := hr.2
  refine if_ctx_congr (by simp [PeriodMap.domain, (h2.mono (T.le_towerOver _)).stalk_eq T.isLinearSystem])
    (fun hy => ?_) fun _ => rfl
  rw [h1, h2.symm.value_eq ht (Point.mem_stalk_of_mem_sections ht
    (Set.Subset.trans hy (Point.stalk_mono (T.le_towerOver _))) ((hd _).mem_sections (hf _)))]

theorem isolates_of_separates {K : IntermediateField Qbar F} {x : 𝒞 × T.interior} {S : Set (Point F)}
    (H : Separates w.abs u (Real.exp c) K x.2.1 S) (hK : K ≤ T.towerOver i.2) (hx : x.2.1 ∈ T.domain u)
    {E : Set (𝒞 × T.interior)} (hE : ∀ y ∈ E, (ofDual i.1).proj x.1 = (ofDual i.1).proj y.1 → y.2.1 ∈ S) :
    Isolates (T.ball u w c) (T.levelSetoid i) x E := by
  classical
  obtain ⟨f, hf, hd, h1, h0⟩ := H
  obtain ⟨φ, hφ, hi, he⟩ := exists_mem_ball (T := T) (u := u) (w := w) (c := c)
    (fun q => if (ofDual i.1).proj x.1 = q then f else 0)
    (fun q => by split_ifs; exacts [hK hf, zero_mem _])
    fun q => by split_ifs; exacts [hd, .zero hd.nonempty hd.nonneg]
  refine ⟨φ, hφ, hi, by simp [(he x).1 hx, h1], fun y hy => ?_⟩
  by_cases hyu : y.2.1 ∈ T.domain u
  · rw [(he y).1 hyu]
    split_ifs with hq
    exacts [h0 _ (hE y hy hq), Point.value_zero _]
  · exact (he y).2 hyu

theorem Separating.square_family (H : T.Separating u h) (Z : Finset F) {ι : Type} (z : ι → Point F) (S : Finset ι)
    (hS : ∀ x ∈ S, z x ∈ T.domain u)
    (hne : ∀ x ∈ S, ∀ y ∈ S, Point.SameCentre (T.towerOver Z) T.t (z x) (z y) → x = y) :
    ∀ᵐ w : Place, w.1 = none → ∀ a : ι → Qbar, ∑ x ∈ S, w.abs (a x) ^ 2 ≤ 1 →
      ∃ f ∈ T.towerOver Z, Dominated w.abs u (Real.exp (h w)) f ∧ ∀ x ∈ S, z x f = a x := by
  classical
  have hinj : Set.InjOn z S := fun x hx y hy e => hne x hx y hy (by rw [e]; exact .refl T.isLinearSystem _)
  unfold towerOver at hne ⊢
  have := H.square (T.generated Z) (T.generated_fg Z) le_sup_left (S.image z)
  rw [Finset.coe_image, Set.image_subset_iff, hinj.pairwise_image] at this
  filter_upwards [this hS fun x hx y hy hn h => hn (hne x hx y hy h)] with w hsq hw a ha
  obtain ⟨b, hb⟩ : ∃ b : Point F → Qbar, ∀ x ∈ S, b (z x) = a x :=
    ⟨_, fun x hx => hinj.injective.extend_apply (fun x => a x.1) 0 ⟨x, hx⟩⟩
  obtain ⟨f, hf, hd, he⟩ := hsq hw b (by
    rw [Finset.sum_image hinj]
    exact (Finset.sum_congr rfl fun x hx => by rw [hb x hx]).trans_le ha)
  exact ⟨f, hf, hd, fun x hx => (he _ (Finset.mem_image_of_mem z hx)).trans (hb x hx)⟩

theorem Separating.interpolate (H : T.Separating u h) (S : Finset (𝒞 × T.interior))
    (hS : ∀ x ∈ S, x.2.1 ∈ T.domain u) (hne : ∀ x ∈ S, ∀ y ∈ S, T.levelSetoid i x y → x = y) :
    ∀ᵐ w : Place, w.1 = none → ∀ a : 𝒞 × T.interior → Qbar, ∑ x ∈ S, w.abs (a x) ^ 2 ≤ 1 →
      ∃ φ ∈ T.ball u w (h w), Invariant (T.levelSetoid i) φ ∧ ∀ x ∈ S, φ x = a x := by
  classical
  have := fun q =>
    H.square_family i.2 (fun x : 𝒞 × T.interior => x.2.1) (S.filter fun x => (ofDual i.1).proj x.1 = q)
  simp only [Finset.mem_filter] at this
  replace this := eventually_all.2 fun q => this q (fun x hx => hS x hx.1) fun x hx y hy h =>
    hne x hx.1 y hy.1 ⟨hx.2.trans hy.2.symm, h⟩
  filter_upwards [this] with w hsq hw a ha
  have hle (R) (hR : R ⊆ S) : ∑ x ∈ R, w.abs (a x) ^ 2 ≤ 1 := by
    refine le_trans ?_ ha
    gcongr
  choose f hf hd he using fun q => hsq q hw a (hle _ (Finset.filter_subset _ _))
  obtain ⟨φ, hφ, hi, hv⟩ := exists_mem_ball (T := T) (i := i) (w := w) (c := h w) f hf hd
  exact ⟨φ, hφ, hi, fun x hx => ((hv x).1 (hS x hx)).trans (he _ x ⟨hx, rfl⟩)⟩

theorem Separating.exists_support (H : T.Separating u h) (hU : Siegel.Uniqueness p (Fin T.genus))
    {L : (𝒞 × T.interior → Qbar) →ₗ[Qbar] Qbar} (hL : ∀ i, IsAtomic L (T.levelSetoid i))
    (hmem : ∀ i x, mass L (T.levelSetoid i) x ≠ 0 → x.2.1 ∈ T.domain u)
    (hbound : ∀ᵐ w : Place, ∀ c φ (f : LocallyConstant 𝒞 F), (∀ a, Dominated w.abs (u * u * u) (Real.exp c) (f a)) →
      (∀ x, x.2.1 ∈ T.domain u → φ x = x.2.1 (f x.1)) → w.abs (L φ) ≤ Real.exp (h w + c)) :
    ∃ S, ∀ᶠ i in atTop, IsSupport L (T.levelSetoid i) S := by
  classical
  have ht := T.isLinearSystem
  have hE := T.equivalence hU
  let pts (S : Finset (𝒞 × T.interior)) (Q : Point F → Prop) : Set (Point F) :=
    {z ∈ (fun x : 𝒞 × T.interior => x.2.1) '' S | Q z}
  have fin (S Q) : (pts S Q).Finite := (S.finite_toSet.image _).sep _
  have sub {S : Finset (𝒞 × T.interior)} (hS : ∀ x ∈ S, x.2.1 ∈ T.domain u) (Q) : pts S Q ⊆ T.domain u := by
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩; exact hS x hx
  refine CountData.exists_support (v := Place.abs) (infinite := {w | w.1 = none})
    { U := {x | x.2.1 ∈ T.domain u}
      away := {w | w.IsAway p}
      ball := T.ball u
      base := T.centreSetoid le_rfl
      equivalent := Setoid.comap (·.2.1) ⟨_, hE⟩
      h := h
      integrable := H.integrable
      formula := hasProductFormula
      tower := T.isCompleteTower
      atomic := hL
      le_equivalent := fun i x y hr =>
        T.equivalent_of_sameCentre (T.isStable_tower hU) (Point.SameCentre.mono hr.2 le_sup_right)
      mem := hmem
      one_mem := fun w => ⟨1, fun _ => (Dominated.of_mem H.one_mem).mono (Real.one_le_exp (H.nonneg w)),
        fun _ _ => by simp⟩
      bound := ?_
      finite := fun x _ => ?_
      interpolate := fun i S => H.interpolate S
      isolate := fun i x hx S hS w h1 h2 => ?_
      isolate_fibre := fun i x hx S w hw => ?_
      isolate_class := fun x hx => ?_
      isolate_inequivalent := fun i x hx S hS => ?_
      isolate_above := fun i x hx S hS => ?_ }
  · filter_upwards [hbound] with w hw c φ ⟨f₁, d₁, e₁⟩ ψ ⟨f₂, d₂, e₂⟩ χ ⟨f₃, d₃, e₃⟩
    refine (hw (c + h w + h w) _ (f₁ * f₂ * f₃) (fun a => ?_) fun x hx => ?_).trans_eq (by ring_nf)
    · rw [Real.exp_add, Real.exp_add]; exact ((d₁ a).mul (d₂ a)).mul (d₃ a)
    have hr : u ⊆ x.2.1.ring := fun _ hf => Point.mem_ring_of_mem_stalk (hx hf)
    simp only [Pi.mul_apply, LocallyConstant.coe_mul, e₁ x hx, e₂ x hx, e₃ x hx]
    rw [Point.value_mul _ (mul_mem ((d₁ _).mem_ring hr) ((d₂ _).mem_ring hr)) ((d₃ _).mem_ring hr),
      Point.value_mul _ ((d₁ _).mem_ring hr) ((d₂ _).mem_ring hr)]
  · obtain ⟨S, hS⟩ := T.finiteClasses x.2.1 x.2.2
    refine ⟨{x.1} ×ˢ S.subtype _, fun y _ he => ?_⟩
    obtain ⟨z, hz, h⟩ := hS y.2.1 y.2.2 (T.sameRepresentation hU he)
    exact ⟨⟨x.1, z, T.mem_interior y.2.2 h⟩, by simpa using hz, h⟩
  · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 h1
    obtain rfl : ℓ = ⟨p, Fact.out⟩ := Subtype.ext (by_contra fun h => h2 ⟨ℓ, hℓ, h⟩)
    exact isolates_of_separates (H.atP _ (T.generated_fg i.2) le_sup_left w hℓ _ hx _ (sub hS _) (fin _ _)
      fun _ h => h.2) le_rfl hx fun y hy hq => ⟨⟨y, hy.1, rfl⟩, fun h => hy.2 ⟨hq, h⟩⟩
  · obtain ⟨Z, hZ, hne⟩ := T.exists_generated_ne (T.le_towerOver i.2) x.2.1 (S.finite_toSet.image (·.2.1))
    exact isolates_of_separates (H.fibre _ (T.generated_fg Z) le_sup_left _ hx w hw) hZ hx fun y hy hq =>
      ⟨hy.2.1, fun h => hy.2.2 ⟨hq, hne _ ⟨y, hy.1, rfl⟩ h⟩⟩
  · obtain ⟨f, hf, hv⟩ := H.classes _ hx
    obtain ⟨h', hi, hd⟩ := exists_integrable_dominated H.finite ⟨1, H.one_mem⟩ hf
    exact ⟨h', hi, fun i z hz he hb w => isolates_of_separates (S := {z | z f = 0})
      ⟨f, mem_of_mem_sections hf, hd w, (hv _ hz he).1 hb, fun _ => id⟩ le_sup_right hz fun y hy _ =>
        (hv _ hy.1 (hE.trans he hy.2.1)).2 fun h => hy.2.2 ((Point.SameCentre.symm hb).trans ht h)⟩
  · filter_upwards [H.inequivalent _ (.inr rfl) _ hx _ (sub hS _) (fin _ _) fun _ h => h.2] with w h hw
    exact isolates_of_separates (h hw) le_sup_right hx fun y hy _ => ⟨⟨y, hy.1, rfl⟩, hy.2⟩
  · have := T.countable
    refine ⟨.range fun f : F => (i.1, {f}), Set.countable_range _, ?_⟩
    filter_upwards [H.inequivalent _ (.inl rfl) _ hx _ (sub hS _) (fin _ _) fun _ h => h.2] with w h hw
    obtain ⟨f, -, hf⟩ := h hw
    exact ⟨(i.1, {f}), ⟨f, rfl⟩, isolates_of_separates (i := (i.1, {f})) (K := T.towerOver {f})
      ⟨f, T.mem_towerOver (Finset.mem_singleton_self f), hf⟩ le_rfl hx
      fun y hy hq => ⟨⟨y, hy.1, rfl⟩, fun h => hy.2 ⟨hq, (T.rigid _ x.2.2 _ y.2.2 h).mono le_top⟩⟩⟩

end Tower
end MainClauses.AnabelianReciprocity.Forms.Transfer
