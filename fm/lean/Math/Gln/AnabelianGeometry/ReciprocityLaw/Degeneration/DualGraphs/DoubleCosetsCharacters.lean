import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.SubgroupCusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
open Subgroup DoubleCoset

variable {E G B : Type} [Group E] [Group G] {f : E →* G} {U P : Subgroup G}

theorem apply_mem_doubleCoset {H : Subgroup E} {x z : E} :
    f z ∈ doubleCoset (f x) U (H.map f) ↔ z ∈ doubleCoset x (U.comap f) H := by
  simp only [mem_doubleCoset]
  constructor
  · rintro ⟨u, hu, _, ⟨h, hh, rfl⟩, e⟩
    exact ⟨z * h⁻¹ * x⁻¹, by simpa [e] using hu, h, hh, by simp⟩
  · rintro ⟨u, hu, h, hh, rfl⟩
    exact ⟨f u, hu, _, ⟨h, hh, rfl⟩, by simp⟩

theorem fixedCosets_map (hP : P ≤ f.range) (H : Subgroup E) (g : E) :
    fixedCosets U P (H.map f) (f g) = fixedCosets (U.comap f) (P.comap f) H g := by
  refine Set.ncard_congr (fun s _ => f ⁻¹' s) ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl, h⟩
    obtain ⟨x, rfl⟩ := hP hx
    exact ⟨x, hx, Set.ext fun _ => apply_mem_doubleCoset, by simpa using h⟩
  · rintro _ _ ⟨x, hx, rfl, -⟩ ⟨y, -, rfl, -⟩ h
    obtain ⟨x, rfl⟩ := hP hx
    exact doubleCoset_eq_of_mem ((Set.ext_iff.1 h x).1 (mem_doubleCoset_self U (H.map f) (f x)))
  · rintro _ ⟨x, hx, rfl, h⟩
    exact ⟨_, ⟨f x, hx, rfl, map_mul f g x ▸ apply_mem_doubleCoset.2 h⟩,
      Set.ext fun _ => apply_mem_doubleCoset⟩

theorem preimage_conjugates (hP : P ≤ f.range) (D : B → Subgroup G) :
    f ⁻¹' conjugates P D = conjugates (P.comap f) fun b => (D b).comap f := by
  refine Set.ext fun x => exists_congr fun b =>
    ⟨fun ⟨d, hd, h⟩ => ?_, fun ⟨d, hd, h⟩ => ⟨f d, hd, by simpa using h⟩⟩
  obtain ⟨d, rfl⟩ := hP hd
  exact ⟨d, hd, by simpa using h⟩

variable [TopologicalSpace E] [TopologicalSpace G]

section homs
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {S : Set G} {φ : G → A}

theorem comp_mem_homs (hf : Continuous f) (h : φ ∈ homs A U S) :
    φ ∘ f ∈ homs A (U.comap f) (f ⁻¹' S) :=
  ⟨h.1.comp hf.continuousOn fun _ => id, fun x hx y hy => by simpa using h.2.1 _ hx _ hy,
    fun _ => h.2.2.1 _, fun _ => h.2.2.2 _⟩

theorem mem_homs_empty (h : φ ∈ homs A U S) : φ ∈ homs A U ∅ := ⟨h.1, h.2.1, h.2.2.1, by simp⟩

theorem comp_conj_mem_homs [IsTopologicalGroup G] (hU : U.Normal) (h : φ ∈ homs A U ∅) (e : G) :
    φ ∘ MulAut.conj e ∈ homs A U ∅ := by
  have := comp_mem_homs (f := (MulAut.conj e).toMonoidHom) (IsTopologicalGroup.continuous_conj e) h
  rwa [show U.comap (MulAut.conj e).toMonoidHom = U from
    Subgroup.ext fun x => hU.mem_comm_iff.trans (by rw [inv_mul_cancel_left])] at this

omit [TopologicalSpace E] in
theorem mem_homs_iff (hU : U ≤ f.range) (h : φ ∈ homs A U ∅) :
    φ ∈ homs A U S ↔ ∀ x ∈ f ⁻¹' S, φ (f x) = 0 := by
  refine ⟨fun h _ => h.2.2.2 _, fun h0 => ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩⟩
  by_cases hu : x ∈ U
  · obtain ⟨x, rfl⟩ := hU hu
    exact h0 x hx
  · exact h.2.2.1 x hu

omit [TopologicalSpace E] in
theorem eq_of_comp_eq {ψ : G → A} (hU : U ≤ f.range) (h : φ ∈ homs A U S) (h' : ψ ∈ homs A U S)
    (e : ∀ x, φ (f x) = ψ (f x)) : φ = ψ := by
  ext x
  by_cases hu : x ∈ U
  · obtain ⟨x, rfl⟩ := hU hu
    exact e x
  · rw [h.2.2.1 x hu, h'.2.2.1 x hu]

variable [CompactSpace E] [T2Space G] (hf : Continuous f) (hU : U ≤ f.range)
  (hc : IsClosed (U.comap f : Set E))
include hf hU hc

theorem exists_comp_eq {ψ : E → A} (h : ψ ∈ homs A (U.comap f) (f ⁻¹' S))
    (h0 : ∀ x ∈ f.ker, ψ x = 0) : ∃ φ ∈ homs A U S, φ ∘ f = ψ := by
  have hfac : ψ.FactorsThrough f := fun x y e => by
    by_cases hx : f x ∈ U
    · simpa [h0 (x⁻¹ * y) (by simp [e])] using (h.2.1 x hx (x⁻¹ * y) (by simp [e])).symm
    · rw [h.2.2.1 x hx, h.2.2.1 y (by rwa [e] at hx)]
  have e := hfac.extend_apply (0 : G → A)
  refine ⟨_, (mem_homs_iff hU ⟨?_, fun x hx y hy => ?_, fun x hx => ?_, by simp⟩).2
    fun x hx => (e x).trans (h.2.2.2 x hx), funext e⟩
  · refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨_, hf.isClosedMap _ (h.1.preimage_isClosed_of_isClosed hc ht),
        Set.ext fun x => and_congr_left fun hx => ⟨fun hxt => ?_, ?_⟩⟩
    · obtain ⟨x, rfl⟩ := hU hx
      exact ⟨x, ⟨hx, by simpa [e] using hxt⟩, rfl⟩
    · rintro ⟨x, ⟨-, hxt⟩, rfl⟩
      simpa [e] using hxt
  · obtain ⟨x, rfl⟩ := hU hx
    obtain ⟨y, rfl⟩ := hU hy
    rw [← map_mul, e, e, e, h.2.1 x hx y hy]
  · obtain ⟨x, rfl⟩ | hr := em (∃ z, f z = x)
    · exact (e x).trans (h.2.2.1 x hx)
    · exact Function.extend_apply' _ _ _ hr

theorem exists_pullback (S : Set G) (h0 : ∀ ψ ∈ homs A (U.comap f) ∅, ∀ x ∈ f.ker, ψ x = 0) :
    ∃ e : homs A U S ≃ₗ[A] homs A (U.comap f) (f ⁻¹' S), ∀ φ x, (e φ).1 x = φ.1 (f x) := by
  refine ⟨.ofBijective ((LinearMap.funLeft A A f).restrict fun _ => comp_mem_homs hf)
    ⟨fun φ ψ e => Subtype.ext (eq_of_comp_eq hU φ.2 ψ.2 (congrFun (congrArg Subtype.val e))),
      fun ψ => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨φ, h, e⟩ := exists_comp_eq hf hU hc ψ.2 (h0 _ (mem_homs_empty ψ.2))
  exact ⟨⟨φ, h⟩, Subtype.ext e⟩

end homs

def IsQuasi (q : ℕ) (N : Subgroup G) : Prop :=
  ∀ m, ¬ q ∣ m → ∀ H : Subgroup G, IsClosed (H : Set G) → (∀ x ∈ N, x ^ m ∈ H) → N ≤ H

theorem IsQuasi.eq_zero [CompactSpace G] {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime] {N : Subgroup G}
    (h : IsQuasi q N) (hN : IsClosed (N : Set G)) (hℓ : ℓ ≠ q) (φ : N → ℚ_[ℓ]) (hc : Continuous φ)
    (ha : ∀ x y, φ (x * y) = φ x + φ y) (x : N) : φ x = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨1, trivial⟩ hc.norm.continuousOn
  by_contra h0
  have pos : 0 < ‖φ y‖ := (norm_pos_iff.2 h0).trans_le (hy (Set.mem_univ x))
  let W := IsUltrametricDist.ball_openAddSubgroup ℚ_[ℓ] pos
  let ψ : N →* Multiplicative ℚ_[ℓ] := .mk' (fun x => .ofAdd (φ x)) ha
  have mem (z : N) : z.1 ∈ (W.toAddSubgroup.toSubgroup.comap ψ).map N.subtype ↔ ‖φ z‖ < ‖φ y‖ :=
    (mem_map_iff_mem N.subtype_injective).trans (mem_ball_zero_iff (a := φ z))
  refine ((mem y).1 (h ℓ (mt (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 hℓ.symm) _
    (hN.isClosedMap_subtype_val _ (W.isClosed.preimage hc))
    (fun z hz => (mem (⟨z, hz⟩ ^ ℓ)).2 ?_) y.2)).false
  rw [show φ (⟨z, hz⟩ ^ ℓ) = ℓ • φ ⟨z, hz⟩ from congrArg Multiplicative.toAdd (ψ.map_pow _ ℓ),
    nsmul_eq_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hy (Set.mem_univ _)) (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left pos Padic.norm_p_lt_one)

variable [IsTopologicalGroup E] [IsTopologicalGroup G]

theorem map_topologicalClosure [CompactSpace E] [T2Space G] (hf : Continuous f) (H : Subgroup E) :
    H.topologicalClosure.map f = (H.map f).topologicalClosure :=
  SetLike.coe_injective (hf.isClosedMap.closure_image_eq_of_continuous hf _).symm

theorem map_squares [CompactSpace E] [T2Space G] (hf : Continuous f) (H : Subgroup E) :
    (squares H).map f = squares (H.map f) := by
  simp [squares, map_topologicalClosure hf, MonoidHom.map_closure, Set.image_image]

theorem sq_mem_squares {x : G} (h : x ∈ P) : x ^ 2 ∈ squares P :=
  le_topologicalClosure _ (Subgroup.subset_closure ⟨x, h, rfl⟩)

theorem squares_le (hP : IsClosed (P : Set G)) : squares P ≤ P :=
  topologicalClosure_minimal _ ((closure_le _).2 (Set.image_subset_iff.2 fun _ h => P.pow_mem h 2)) hP

theorem fixedCosets_topologicalClosure (hP : IsClosed (P : Set G)) (hU : IsOpenIn U P) {H : Subgroup G}
    (hH : H ≤ P) (g : G) : fixedCosets U P H.topologicalClosure g = fixedCosets U P H g := by
  refine congrArg Set.ncard (Set.ext fun s => exists_congr fun x => and_congr_right fun hx => ?_)
  suffices doubleCoset x U H.topologicalClosure = doubleCoset x U H by rw [this]
  refine subset_antisymm (fun z hz => ?_) (Set.mul_subset_mul_left H.le_topologicalClosure)
  obtain ⟨u, hu, y, hy, rfl⟩ := mem_doubleCoset.1 hz
  obtain ⟨O, ho, hO⟩ := isOpen_induced_iff.1 hU.isOpen
  have h1 : (1 : G) ∈ O := (Set.ext_iff.1 hO 1).2 U.one_mem
  obtain ⟨h, hho, hh⟩ := _root_.mem_closure_iff.1 hy _
    (ho.preimage (f := fun h => x * y * (x * h)⁻¹) (by fun_prop)) (by simpa [mul_assoc] using h1)
  have hmem : x * y * (x * h)⁻¹ ∈ U := (Set.ext_iff.1 hO ⟨_, mul_mem
    (mul_mem hx (H.topologicalClosure_minimal hH hP hy)) (inv_mem (mul_mem hx (hH hh)))⟩).1 hho
  exact mem_doubleCoset.2 ⟨_, U.mul_mem hu hmem, h, hh, by group⟩

variable [CompactSpace G]

theorem isOpenIn_iff (hP : IsClosed (P : Set G)) :
    IsOpenIn U P ↔ U ≤ P ∧ IsClosed (U : Set G) ∧ U.relIndex P ≠ 0 := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  refine ⟨fun h => ⟨h.le, ?_, ?_⟩, fun ⟨h, hc, hi⟩ => ⟨h, ?_⟩⟩
  · rw [← map_subgroupOf_eq_of_le h.le]
    exact hP.isClosedMap_subtype_val _ ((U.subgroupOf P).isClosed_of_isOpen h.isOpen)
  · have := quotient_finite_of_isOpen _ h.isOpen
    exact index_ne_zero_of_finite
  · have : (U.subgroupOf P).FiniteIndex := ⟨hi⟩
    exact isOpen_of_isClosed_of_finiteIndex _ (hc.preimage continuous_subtype_val)

theorem exists_pow_primitive {ℓ : ℕ} [Fact ℓ.Prime] {φ : G → ℤ_[ℓ]} {c y : G} (hU : IsClosed (U : Set G))
    (hc : c ^ 2 ∈ U) (hy : y ∈ (zpowers c).topologicalClosure) (hφ : φ ∈ homs ℤ_[ℓ] U ∅) (h1 : φ y = 1) :
    ∃ n : ℕ, ∃ ψ ∈ homs ℤ_[ℓ] U ∅, ψ (c ^ n) = 1 := by
  suffices ∃ n : ℕ, IsUnit (φ (c ^ n)) from
    this.imp fun n h => ⟨_, Submodule.smul_mem _ h.unit⁻¹.1 hφ, h.val_inv_mul⟩
  by_contra! h
  have hyU : y ∈ U := by_contra fun hn => one_ne_zero (h1.symm.trans (hφ.2.2.1 y hn))
  have closed : IsClosed ((U ∩ φ ⁻¹' {a | IsUnit a}ᶜ : Set G) ∪ {x | c ∉ U ∧ c * x ∈ U}) :=
    (hφ.1.preimage_isClosed_of_isClosed hU Units.isOpen.isClosed_compl).union
      (isClosed_const.inter (hU.preimage (f := (c * ·)) (by fun_prop)))
  refine (closure_minimal (Set.range_subset_iff.2 fun n => ?_) closed
    ((closure_range_zpow_eq_pow c).le hy)).elim (fun h => h.2 (by simp [h1]))
    fun h => h.1 ((U.mul_mem_cancel_right hyU).1 h.2)
  by_cases hn : c ^ n ∈ U
  · exact .inl ⟨hn, h n⟩
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · exact (hn (pow_mul c 2 k ▸ pow_mem hc k)).elim
  · exact .inr ⟨fun h => hn (pow_mem h _), by convert pow_mem hc (k + 1) using 1; group⟩

theorem exists_isQuasi [T2Space G] {q : ℕ} [hq : Fact q.Prime] [hn : P.Normal]
    (hP : IsClosed (P : Set G)) : ∃ N ≤ P, N.Normal ∧ IsClosed (N : Set G) ∧ IsQuasi q N ∧
      ∀ U, IsOpenIn U P → N ≤ U → ¬ q ∣ U.relIndex P := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  let Z : Set P := {x | ∀ m, ¬ q ∣ m → ∃ y, y ^ m = x}
  have meets (C : Set P) (hC : IsClosed C) (h : ∀ m, ¬ q ∣ m → ∃ y, y ^ m ∈ C) : ∃ x ∈ C, x ∈ Z := by
    have one : {m // ¬ q ∣ m} := ⟨1, hq.out.not_dvd_one⟩
    have := Nonempty.intro one
    have hc (m : {m // ¬ q ∣ m}) : IsClosed (C ∩ Set.range (· ^ m.1)) :=
      hC.inter (isCompact_range (continuous_pow _)).isClosed
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun m : {m // ¬ q ∣ m} => C ∩ Set.range (· ^ m.1))
      (fun m n => ⟨⟨m * n, hq.out.not_dvd_mul m.2 n.2⟩,
        fun x ⟨hx, y, e⟩ => ⟨hx, y ^ n.1, (pow_mul' ..).symm.trans e⟩,
        fun x ⟨hx, y, e⟩ => ⟨hx, y ^ m.1, (pow_mul ..).symm.trans e⟩⟩)
      (fun m => (h m m.2).elim fun y hy => ⟨_, hy, y, rfl⟩) (fun m => (hc m).isCompact) hc
    rw [Set.mem_iInter] at hx
    exact ⟨x, (hx one).1, fun m hm => (hx ⟨m, hm⟩).2⟩
  let S := Subgroup.closure (Subtype.val '' Z)
  have : S.Normal := ⟨fun _ hx g => (closure_le (S.comap (MulAut.conj g).toMonoidHom)).2
    (Set.image_subset_iff.2 fun x h => Subgroup.subset_closure ⟨MulAut.conjNormal g x, fun m hm =>
      (h m hm).elim fun y e => ⟨MulAut.conjNormal g y, by rw [← map_pow, e]⟩, rfl⟩) hx⟩
  have normal := S.is_normal_topologicalClosure
  have mem (x) (h : x ∈ Z) : x.1 ∈ S.topologicalClosure :=
    S.le_topologicalClosure (Subgroup.subset_closure ⟨x, h, rfl⟩)
  have le (H : Subgroup G) (hH : IsClosed (H : Set G)) (h : ∀ x ∈ Z, x.1 ∈ H) :=
    S.topologicalClosure_minimal ((closure_le H).2 (Set.image_subset_iff.2 h)) hH
  refine ⟨_, le P hP fun x _ => x.2, normal, isClosed_closure,
    fun m hm H hH h => le H hH fun x hx => ?_, fun U hU hle hdvd => ?_⟩
  · obtain ⟨y, rfl, hy⟩ := meets {y | y ^ m = x} (isClosed_eq (continuous_pow m) continuous_const)
      fun k hk => (hx _ (hq.out.not_dvd_mul hk hm)).imp fun y e => (pow_mul ..).symm.trans e
    exact h _ (mem y hy)
  · have : (U.subgroupOf P).FiniteIndex := ⟨((isOpenIn_iff hP).1 hU).2.2⟩
    let V := (U.subgroupOf P).normalCore
    have : IsClosed (V : Set P) := normalCore_isClosed _ (isClosed_of_isOpen _ hU.isOpen)
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ V) q
      (hdvd.trans (index_dvd_of_le (normalCore_le _)))
    obtain ⟨x, rfl, hx⟩ := meets {x | (x : P ⧸ V) = g}
      (isClosed_singleton.preimage QuotientGroup.continuous_mk) fun m hm => by
        obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := g) (n := m)
          (hg ▸ (hq.out.coprime_iff_not_dvd.2 hm).symm)
        exact ⟨g.out ^ k, by simpa [pow_right_comm] using hk⟩
    rw [(QuotientGroup.eq_one_iff (N := V) x).2 fun d => hle (normal.conj_mem _ (mem x hx) d.1),
      orderOf_one] at hg
    exact hq.out.ne_one hg.symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
