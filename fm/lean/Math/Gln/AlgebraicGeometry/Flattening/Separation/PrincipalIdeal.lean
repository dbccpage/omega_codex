import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Scheme IdealSheafData

universe u

namespace FlatteningTheory.Sep

variable {T P P₁ P₂ : Scheme.{u}}

lemma aff {z : T} {O : T.Opens} (h : z ∈ O) : ∃ W : T.affineOpens, z ∈ W.1 ∧ W.1 ≤ O :=
  let ⟨W, a, b, c⟩ := exists_isAffineOpen_mem_and_subset h; ⟨⟨W, a⟩, b, c⟩

lemma mem_comap {I : P.IdealSheafData} {g : T ⟶ P} {z : T} : z ∈ (I.comap g).support ↔ g z ∈ I.support := by
  rw [support_comap]; rfl

lemma mem_mul {I J : T.IdealSheafData} {z : T} : z ∈ (I * J).support ↔ z ∈ I.support ∨ z ∈ J.support := by
  rw [support_mul]; rfl

lemma idealSheaf_comap_mul (hC : RowComap.{u}) (I J : P.IdealSheafData) (g : T ⟶ P) : (I * J).comap g = I.comap g * J.comap g := by
  choose V hV _ using fun y : T => aff (z := g y) (O := ⊤) trivial
  choose W hW e using fun y : T => aff (z := y) (O := g ⁻¹ᵁ (V y).1) (hV y)
  refine ext_of_iSup_eq_top W (top_unique fun y _ => Opens.mem_iSup.2 ⟨y, hW y⟩) fun y => ?_
  simp only [ideal_mul, Pi.mul_apply, hC _ _ _ g (V y) (W y) (e y), Ideal.map_mul]

lemma cpow (hC : RowComap.{u}) (I : P.IdealSheafData) (g : T ⟶ P) (n : ℕ) :
    (I ^ (n + 1)).comap g = I.comap g ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_one]
  | succ n ih => rw [pow_succ, idealSheaf_comap_mul hC, ih, ← pow_succ]

lemma pw [CompactSpace T] {A B : T.IdealSheafData} (h : A.support ≤ B.support)
    (fg : ∀ z, ∃ W : T.affineOpens, z ∈ W.1 ∧ (B.ideal W).FG) : ∃ n, B ^ (n + 1) ≤ A := by
  choose W hW fg using fg
  have r : B ≤ A.radical := vanishingIdeal_support (I := A) ▸ le_support_iff_le_vanishingIdeal.1 h
  choose n hn using fun z => Ideal.exists_pow_le_of_le_radical_of_fg ((r (W z)).trans_eq (radical_ideal A _)) (fg z)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun z => ((W z).1 : Set T)) fun z => (W z).1.2.mem_nhds (hW z)
  refine ⟨t.sup n, le_of_iSup_eq_top (fun z : t => W z) (top_unique fun y _ => ?_) fun z => ?_⟩
  · obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ y))
    exact Opens.mem_iSup.2 ⟨⟨z, hz⟩, h⟩
  · rw [ideal_pow]
    exact (Ideal.pow_le_pow_right ((Finset.le_sup z.2).trans (Nat.le_succ _))).trans (hn z)

lemma alg {a₁ a₂ b₁ b₂ : T.IdealSheafData} (h : b₁ * b₂ ≤ a₁ * a₂) :
    (a₁ ⊔ b₁) * (a₂ ⊔ b₂) ≤ a₁ * (a₂ ⊔ b₂) ⊔ (a₁ ⊔ b₁) * a₂ := fun V => by
  have := h V
  simp only [ideal_mul, ideal_sup, Pi.mul_apply, Pi.sup_apply] at *
  rw [Ideal.sup_mul]
  refine sup_le le_sup_left (le_sup_of_le_right ?_)
  rw [Ideal.mul_sup]
  exact sup_le (Ideal.mul_mono_left le_sup_right) (this.trans (Ideal.mul_mono_left le_sup_left))

def IsLeMulPointIdeal (A C : P.IdealSheafData) (y : P) : Prop :=
  ∃ V : P.affineOpens, y ∈ V.1 ∧ ∃ c, C.ideal V = Ideal.span {c} ∧
    ∀ a ∈ A.ideal V, ∃ e, y ∉ P.basicOpen e ∧ e * c = a

lemma support_subset_or_isLeMulPointIdeal {A C : P.IdealSheafData} (hK : IsCartier C) (le : A ≤ C) (y : P) :
    (∃ O : P.Opens, IsCompact (O : Set P) ∧ y ∈ O ∧ ∀ w ∈ O, w ∈ A.support → w ∈ C.support) ∨ IsLeMulPointIdeal A C y := by
  obtain ⟨V, hV, c, -, hc⟩ := hK y
  refine or_iff_not_imp_left.2 fun n => ⟨V, hV, c, hc, fun a ha => ?_⟩
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.1 (hc.le (le V ha))
  refine ⟨e, fun he => n ⟨_, (V.2.basicOpen e).isCompact, he, fun w hw hA => ?_⟩, rfl⟩
  rw [mem_support_iff_of_mem (P.basicOpen_le e hw), Scheme.mem_zeroLocus_iff] at hA ⊢
  intro f hf h
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 (hc.le hf)
  rw [Scheme.basicOpen_mul] at h
  exact hA _ ha (by rw [Scheme.basicOpen_mul]; exact ⟨hw, h.2⟩)

noncomputable def pr {W : T.Opens} {z : T} (hz : z ∈ W) : Ideal Γ(T, W) :=
  (IsLocalRing.maximalIdeal (T.presheaf.stalk z)).comap (T.presheaf.germ W z hz).hom

lemma mem_pointIdeal_iff_not_mem_basicOpen {W : T.Opens} {z : T} (hz : z ∈ W) {r : Γ(T, W)} : r ∈ pr hz ↔ z ∉ T.basicOpen r :=
  (T.mem_basicOpen r z hz).not.symm

lemma pull (hC : RowComap.{u}) {A C : P.IdealSheafData} (q : T ⟶ P) {z : T} (s : IsLeMulPointIdeal A C (q z)) :
    ∃ O : T.Opens, z ∈ O ∧ ∀ W : T.affineOpens, W.1 ≤ O → ∀ hz : z ∈ W.1, ((C.comap q).ideal W).FG ∧
      (A.comap q).ideal W ≤ pr hz * (C.comap q).ideal W := by
  obtain ⟨V, hV, c, hc, H⟩ := s
  refine ⟨q ⁻¹ᵁ V.1, hV, fun W le hz => ?_⟩
  rw [hC _ _ _ q V W le, hC _ _ _ q V W le, hc]
  refine ⟨Ideal.FG.map (Submodule.fg_span_singleton c) _, Ideal.map_le_iff_le_comap.2 fun a ha => ?_⟩
  obtain ⟨e, he, rfl⟩ := H a ha
  rw [Ideal.mem_comap, map_mul]
  exact Ideal.mul_mem_mul ((mem_pointIdeal_iff_not_mem_basicOpen hz).2 fun h => he ((basicOpen_appLE q W.1 V.1 le e).le h).2)
    (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self c))

lemma key (hC : RowComap.{u}) {A₁ C₁ : P₁.IdealSheafData} {A₂ C₂ : P₂.IdealSheafData} (q₁ : T ⟶ P₁) (q₂ : T ⟶ P₂)
    {z : T} (s₁ : IsLeMulPointIdeal A₁ C₁ (q₁ z)) (s₂ : IsLeMulPointIdeal A₂ C₂ (q₂ z))
    (h : C₁.comap q₁ * C₂.comap q₂ ≤ A₁.comap q₁ * C₂.comap q₂ ⊔ C₁.comap q₁ * A₂.comap q₂) :
    ∃ O : T.Opens, z ∈ O ∧ ∀ w ∈ O, w ∈ (C₁.comap q₁ * C₂.comap q₂).support := by
  obtain ⟨O₁, z₁, H₁⟩ := pull hC q₁ s₁
  obtain ⟨O₂, z₂, H₂⟩ := pull hC q₂ s₂
  obtain ⟨W, hz, le⟩ := aff (O := O₁ ⊓ O₂) ⟨z₁, z₂⟩
  obtain ⟨f₁, l₁⟩ := H₁ W (le.trans inf_le_left) hz
  obtain ⟨f₂, l₂⟩ := H₂ W (le.trans inf_le_right) hz
  have := h W
  simp only [ideal_mul, ideal_sup, Pi.mul_apply, Pi.sup_apply] at this
  obtain ⟨r, h1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (pr hz) _ (f₁.mul f₂)
    (this.trans (sup_le ((Ideal.mul_mono_left l₁).trans_eq (mul_assoc _ _ _))
      ((Ideal.mul_mono_right l₂).trans_eq (mul_left_comm _ _ _))))
  refine ⟨T.basicOpen r, by_contra fun n => ?_, fun w hw => ?_⟩
  · have := (mem_pointIdeal_iff_not_mem_basicOpen hz).1 (sub_mem ((mem_pointIdeal_iff_not_mem_basicOpen hz).2 n) h1)
    rw [sub_sub_cancel, T.basicOpen_of_isUnit isUnit_one] at this
    exact this hz
  · rw [mem_support_iff_of_mem (T.basicOpen_le r hw), Scheme.mem_zeroLocus_iff, ideal_mul]
    intro f hf h
    have : w ∈ T.basicOpen (r * f) := by rw [Scheme.basicOpen_mul]; exact ⟨hw, h⟩
    rwa [show r * f = 0 from hr f hf, Scheme.basicOpen_zero] at this

lemma fin (j : T ⟶ P) [IsOpenImmersion j] {G : T.Opens} (hG : IsCompact (G : Set T)) {ι : Type u} (t : Finset ι)
    {O : ι → P.Opens} (k : ∀ z, IsCompact (O z : Set P)) (e : ∀ z, j ⁻¹ᵁ O z ≤ G) :
    ∃ Q : P.Opens, IsCompact (Q : Set P) ∧ j ⁻¹ᵁ Q = G ∧ ∀ z ∈ t, O z ≤ Q := by
  refine ⟨j ''ᵁ G ⊔ ⨆ z : t, O z, ?_, le_antisymm (fun x hx => ?_) fun x hx => .inl ⟨x, hx, rfl⟩,
    fun z hz => le_sup_of_le_right (le_iSup (fun z : t => O z) ⟨z, hz⟩)⟩
  · rw [Opens.coe_sup, Opens.coe_iSup]
    exact (hG.image j.continuous).union (isCompact_iUnion fun z => k z)
  · rcases Opens.mem_sup.1 (show j x ∈ _ from hx) with h | h
    · exact (j.preimage_image_eq G).le h
    · obtain ⟨z, hz⟩ := Opens.mem_iSup.1 h
      exact e z hz

end FlatteningTheory.Sep
