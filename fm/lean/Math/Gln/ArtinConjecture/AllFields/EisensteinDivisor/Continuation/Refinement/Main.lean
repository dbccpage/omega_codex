import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Gluing.Rings
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {𝒜 : Base O (n + 1) b S} {𝒜' : Base O (n + 1) b T} {π : 𝒜'.A →ₐ[O] 𝒜.A} {l : S ≤ T}
  {Q : Finset F.Prime} {𝒬 : Set (Place p)} {α : Root F (n + 1)}
namespace LevelRefinement

theorem Down.t_eq (D : Down π l) (i) : π.toRingHom (𝒜'.P.t i) = 𝒜.P.t i := congrArg (GPt.t · i) D.P_eq

theorem Down.map_I0 (D : Down π l) : 𝒜'.AugmentationIdealModP.map π.toRingHom = 𝒜.AugmentationIdealModP := by
  rw [Glue.I0_eq, Glue.I0_eq, Ideal.map_span, Set.image_insert_eq, map_natCast, ← Set.range_comp, ← D.P_eq]; rfl

theorem Down.map_root (D : Down π l) : (𝒜'.root α).map π.toRingHom = 𝒜.root α := by
  rw [Base.root, Ideal.map_sup, Glue.map_rootIdeal, D.P_eq, Ideal.map_span, Set.image_singleton, D.t_eq]; rfl

theorem le_ker {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {I : Ideal A} {z : Point B} (h : I.map f ≤ z.ker) : I ≤ (z.comap f).ker :=
  fun _ m => h (Ideal.mem_map_of_mem f m)

theorem der_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {q : B →+* C} {d} (h : d ∈ Der q ∅) (f : A →+* B) :
    d ∘ f ∈ Der (q.comp f) ∅ := ⟨by simp [h.1], by simp [h.2.1], nofun⟩

theorem map_flagVec {A B : Type} [CommRing A] [CommRing B] (P : GPt F (n + 1) A) (g : A →+* B) : (P.flagVec α).map g = (P.map g).flagVec α := by
  simp only [GPt.flagVec, GPt.map, GPt.mk.injEq, funext_iff]
  refine ⟨by simp, by simp [El.map], fun v => ?_, by simp⟩
  obtain rfl | h := eq_or_ne v α.v
  · simp [map_orderMul]
  · simp [h]

theorem Sim.flat {Γ' : GenericLocalData Th 𝒜'} {Γ : GenericLocalData Th 𝒜} {x' x} (h : Sim π Γ' Γ x' x) (D : Down π l)
    (reg : Γ'.Reg ((𝒜.root α ⊔ 𝒜.AugmentationIdealModP).comap π.toRingHom) x') (flat : Γ'.Flat α x') : Γ.Flat α x := fun k => by
  obtain ⟨s, hs, t, e⟩ := reg k
  refine ⟨π s, hs, π t, h k s t e, fun d hd => ?_⟩
  obtain ⟨d', hd', -⟩ := InitialPoints₂.existsUnique_flagDer 𝒜' α
  obtain ⟨s₁, hs₁, t₁, e₁, w⟩ := Glue.flat flat hd' k
  let q := Ideal.Quotient.mk (𝒜'.root α)
  have m : s * t₁ - s₁ * t ∈ 𝒜'.AugmentationIdealModP ^ k ⊔ .span {𝒜'.P.t (.last n)} := by
    rw [← Γ'.comap_pow, Ideal.mem_comap]
    convert sub_mem (Ideal.mul_mem_left _ (Γ'.c s₁) e) (Ideal.mul_mem_left _ (Γ'.c s) e₁) using 1
    simp only [map_sub, map_mul]; ring
  have qt : q (𝒜'.P.t (.last n)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have eq : (𝒜'.AugmentationIdealModP ^ k ⊔ .span {𝒜'.P.t (.last n)}).map q = 𝒜'.AugmentationIdealModP.map q ^ k := by
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton, qt]; simp
  have dt i : d' (𝒜'.P.t i) = 0 := congrFun (congrArg GPt.t hd'.flag) i
  have m₂ := eq.le (((Glue.Const.pow hd'.der ⟨_, Glue.I0_eq 𝒜', by simp [dt, Glue.der_nat hd'.der]⟩ k).sup (dt _)).der_mem hd'.der m)
  have sub (a c) : d' (a - c) = d' a - d' c := by rw [eq_sub_iff_add_eq, ← hd'.der.1, sub_add_cancel]
  have W : q (s₁ ^ 2) * (q s * d' t - q t * d' s) ∈ 𝒜'.AugmentationIdealModP.map q ^ k := by
    convert add_mem (sub_mem (Ideal.mul_mem_left _ (q s ^ 2) w) (Ideal.mul_mem_left _ (q s * q s₁) m₂))
      (Ideal.mul_mem_left _ (q s * d' s₁ + q s₁ * d' s) (eq.le (Ideal.mem_map_of_mem q m))) using 1
    simp only [map_sub, map_mul, map_pow, sub, hd'.der.2.1, q]; ring
  rw [← Glue.I0_elim] at W
  have W := Glue.primary_facet (Glue.root_faces 𝒜' Γ'.ready.toClean α) (some (.last n)) (K := 𝒜'.root α) rfl
    (by rw [Glue.I0_elim]; exact mt ((Glue.root_primes 𝒜' Γ'.ready.toClean α).2.2.2.mem_of_pow_mem 2) hs₁) W
  let g := Ideal.quotientMap (𝒜.root α) π.toRingHom (Ideal.le_comap_of_map_le D.map_root.le)
  have : IsAdicComplete (Ideal.span {(p : 𝒜.A ⧸ 𝒜.root α)}) (𝒜.A ⧸ 𝒜.root α) := by
    simpa [Ideal.map_span] using ArtinAllFields.Sheet.complete_of_surjective (I := .span {(p : 𝒜.A)})
      (ArtinAllFields.complete_of_le (J := maximalIdeal _) inferInstance (IsNoetherian.noetherian _)
        ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.le_radical (PComplete.mem_maximalIdeal p _)))) (Ideal.Quotient.mk_surjective (I := 𝒜.root α))
  have comm : g ∘ d' = d ∘ π.toRingHom := InitialPoints₂.der_ext 𝒜' ⟨by simp [hd'.der.1], by simp [hd'.der.2.1, g], nofun⟩ (der_comp hd.der _) (by
    change (𝒜'.P.map d').map g = (𝒜'.P.map π.toRingHom).map d
    rw [D.P_eq, hd.flag, hd'.flag, map_flagVec, ← D.P_eq]; rfl)
  have := Ideal.mem_map_of_mem g W
  rw [Glue.I0_elim, Ideal.map_pow, Ideal.map_map, Ideal.quotientMap_comp_mk, ← Ideal.map_map, D.map_I0, map_sub, map_mul, map_mul,
    ← Function.comp_apply (f := g) (g := d'), ← Function.comp_apply (f := g) (g := d'), comm] at this
  exact this

theorem flat_mul {Γ : GenericLocalData Th 𝒜} {x y} (h : Γ.Flat α x) {s r} (hs : s ∉ 𝒜.root α ⊔ 𝒜.AugmentationIdealModP) (e : Γ.c s * y = Γ.c r)
    (kill : ∀ d, 𝒜.IsFlagDer α d → Ideal.Quotient.mk _ s * d r = Ideal.Quotient.mk _ r * d s) : Γ.Flat α (x * y) := fun k => by
  obtain ⟨s', hs', r', e', w⟩ := h k
  refine ⟨s * s', (Glue.root_primes 𝒜 Γ.ready.toClean α).2.2.2.mul_notMem hs hs', r * r', ?_, fun d hd => ?_⟩
  · convert Ideal.mul_mem_left _ (Γ.c r) e' using 1
    rw [map_mul, map_mul, ← e]; ring
  · convert Ideal.mul_mem_left _ (Ideal.Quotient.mk _ (s * r)) (w d hd) using 1
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, hd.der.2.1]
    linear_combination Ideal.Quotient.mk (𝒜.root α) s' * Ideal.Quotient.mk _ r' * kill d hd

theorem exists_aux (l : S ≤ T) (new : ∀ w ∈ T, w ∉ S → w ∈ 𝒬) (sub : F.prime ⁻¹' Q ⊆ 𝒬) :
    ∃ Q' : Finset F.Prime, F.prime ⁻¹' Q' ⊆ 𝒬 ∧ auxiliaryLevels n b T Q ⊆ auxiliaryLevels n b S Q' := by
  refine ⟨T.primes \ S.primes ∪ Q, fun w h => (Finset.mem_union.1 h).elim (fun h => ?_) (sub ·), fun V h => ⟨l.trans h.1, h.2.1.trans ?_, h.2.2⟩⟩
  · simp only [Finset.mem_sdiff, Fld.Lev.prime_mem_primes] at h; exact new w h.1 h.2
  · intro v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

def WithFamilyValues (Γ : GenericLocalData Th 𝒜) (a : S.H) (𝒬 : Set (Place p)) (Φ : Γ.C → Prop) : Prop :=
  ∃ Q : Finset F.Prime, F.prime ⁻¹' Q ⊆ 𝒬 ∧ ∀ m f₀, Γ.IsVal Q m (Γ.u a ^ m * f₀) → Φ (Γ.j f₀)

theorem WithFamilyValues.all {Γ : GenericLocalData Th 𝒜} {a} {ι : Type} [Finite ι] {Φ : ι → Γ.C → Prop} (h : ∀ i, WithFamilyValues Γ a 𝒬 (Φ i)) : WithFamilyValues Γ a 𝒬 fun x => ∀ i, Φ i x := by
  have := Fintype.ofFinite ι
  choose Q sub e using h
  exact ⟨Finset.univ.biUnion Q, fun w hw => let ⟨i, _, m⟩ := Finset.mem_biUnion.1 hw; sub i m, fun m f o i => e i m f (o.imp fun _ h =>
    ⟨h.1.anti fun T h => ⟨h.1, h.2.1.trans (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem Q (Finset.mem_univ _))), h.2.2⟩, h.2⟩)⟩

theorem fraction (Γ : GenericLocalData Th 𝒜) (r : Ready (n + 1) b T) {z : Point 𝒜.A} (le : 𝒜.AugmentationIdealModP ≤ z.ker) {a} (suits : Suits ((z.comap 𝒜.ι).at l) a) :
    IsUnit ((𝒜.P.map Γ.c).lastTriple T a) ∧ ∃ s ∉ z.ker, ∃ t, Γ.c s * (𝒜.P.map Γ.c).lastTriple T a = Γ.c t ∧
      ∀ α : Root F (n + 1), T.proj ⟨α.v, α.wild.mem T⟩ a = 1 → 𝒜.root α ≤ z.ker →
        ∀ d, 𝒜.IsFlagDer α d → Ideal.Quotient.mk _ s * d t = Ideal.Quotient.mk _ t * d s := by
  obtain ⟨s, hs, t, ht, frac, kill⟩ := exists_fraction r (InitialPoints₂.at_le (le_ker le) l) suits
  let f := 𝒜.ι.comp (lower _ b l)
  have eP : (upt _ b T).map f = 𝒜.P := congrArg (GPt.map · 𝒜.ι) (universalPoint_map_lower _ b l)
  have un (y) (k : y ∉ ((z.comap 𝒜.ι).at l).ker) : IsUnit (Γ.c (f y)) := not_not.1 fun u => k (le ((centre_c Γ).le u))
  have e : Γ.c (f s) * (𝒜.P.map Γ.c).lastTriple T a = Γ.c (f t) := by rw [← eP]; exact frac _ (Γ.c.comp f) un
  refine ⟨isUnit_of_dvd_unit (Dvd.intro_left _ e) (un t ht), f s, hs, f t, e, fun α one root d hd => ?_⟩
  have := (Glue.root_primes 𝒜 Γ.ready.toClean α).1
  have flag := hd.flag
  rw [← eP] at flag
  exact kill α one _ ((Ideal.Quotient.mk (𝒜.root α)).comp f) (fun y h => root (Ideal.Quotient.eq_zero_iff_mem.1 h))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span (congrArg (GPt.t · _) eP)))) _ (der_comp hd.der f) flag

variable (H : Imports F Th n) (Γ : GenericLocalData Th 𝒜)
include H

theorem withFamilyValues_of_with {a Φ} (h : Γ.With a 𝒬 Φ) : WithFamilyValues Γ a 𝒬 Φ := h.imp fun _ h => ⟨h.1, fun m f o => h.2 m f (order H Γ o)⟩

theorem of_resolves (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) {z : Point 𝒜.A} (le : 𝒜.AugmentationIdealModP ≤ z.ker) {a} (h : Resolves (z.comap 𝒜.ι) a) : WithFamilyValues Γ a 𝒬 (Γ.Reg z.ker) := by
  obtain ⟨T, l, new, next, ⟨a', lifts, suits⟩, sp⟩ := h 𝒬 h𝒬
  obtain ⟨𝒜', Γ', π, D⟩ := exists_down 𝒜 l H next.1
  obtain ⟨w, γ, eγ, ew, -, -, st⟩ := step H Γ Γ' D next lifts.mem (fraction Γ next.1 le suits).1
  obtain rfl := ew a lifts
  rw [D.point] at sp suits
  obtain ⟨V, i, k, sp, kind⟩ := sp
  obtain ⟨Q', sub, reg⟩ := withFamilyValues_of_with H Γ' (Γ'.special H sp kind suits h𝒬)
  obtain ⟨Q, sub, le⟩ := exists_aux (n := n + 1) (b := b) l new sub
  refine ⟨Q, sub, fun m f o => ?_⟩
  obtain ⟨f', f₀, e, o', sim⟩ := st Q Q' m _ le o
  obtain ⟨_, pr⟩ := u_prime H Γ
  rw [mul_left_cancel₀ (pow_ne_zero m (left_ne_zero_of_mul (eγ ▸ pr.ne_zero))) e]
  exact sim.reg (reg m f' o')

theorem of_refined (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) {z : Point 𝒜.A} (le : 𝒜.AugmentationIdealModP ≤ z.ker) {a} (h : Refined (z.comap 𝒜.ι) a) : WithFamilyValues Γ a 𝒬 (Γ.Reg z.ker) := by
  obtain ⟨prime, normal, -⟩ := 𝒜.normal Γ.ready.toClean
  obtain ⟨o, max⟩ := Glue.over_and_ideal_eq_maximalIdeal Γ
  obtain ⟨s, hs, seeds⟩ := reg_seeds H Γ h.1.1 (fraction (l := le_rfl) Γ Γ.ready le (by rw [InitialPoints₂.at_self]; exact h.1)).1
  let Z := {y : Ideal 𝒜.A | y.IsPrime ∧ 𝒜.AugmentationIdealModP ≤ y ∧ (y.map (Ideal.Quotient.mk 𝒜.AugmentationIdealModP)).height ≤ 1 ∧ s ∈ y ∧ y ≤ z.ker}
  have fin : Finite Z := ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _).subset
    fun z ⟨_, a, c, e, _⟩ => Glue.mem_minimalPrimes hs e a c
  obtain ⟨Q, sub, all⟩ := WithFamilyValues.all (Γ := Γ) (a := a) (𝒬 := 𝒬) (Φ := fun y : Z => Γ.Reg y) fun ⟨y, pr, h0, ht, _, l⟩ => by
    obtain ⟨y, rfl⟩ := GenericPointOpenness.exists_point pr
    exact of_resolves H Γ h𝒬 h0 (h.2 _ (le_ker h0) (fun _ k => l k) (dim_comap Γ.ready h0 ht))
  refine ⟨Q, sub, fun m f val => ?_⟩
  rw [GenericLocalData.Reg, ← max]
  refine o.regAt le fun y pr h0 l ht => ?_
  rw [max]
  by_cases k : s ∈ y
  exacts [all m f val ⟨y, pr, h0, ht, k, l⟩, (seeds y pr h0 k).2 Q m f val]

theorem continues (Γ' : GenericLocalData Th 𝒜') (D : Down π l) (next : Next n b l) (new : ∀ w ∈ T, w ∉ S → w ∈ 𝒬) {a} (mem : a ∈ T.U₀)
    (unit : IsUnit ((𝒜.P.map Γ.c).lastTriple T a)) {Φ' Φ} (h : WithFamilyValues Γ' a 𝒬 Φ') (sim : ∀ x' x, Sim π Γ' Γ x' x → Φ' x' → Φ x)
    (mul : ∀ x, Φ x → Φ (x * (𝒜.P.map Γ.c).lastTriple T a)) : Γ.Continues 𝒬 Φ := by
  obtain ⟨w, γ, eγ, -, low, high, st⟩ := step H Γ Γ' D next mem unit
  generalize (𝒜.P.map Γ.c).lastTriple T a = B at *
  obtain ⟨Q', sub, h⟩ := h
  obtain ⟨Q, sub, le⟩ := exists_aux (n := n + 1) (b := b) l new sub
  obtain ⟨v, hv : Γ.diamondElement₂ Γ.a * v = 1⟩ := Γ.isUnit.exists_right_inv
  refine ⟨Q, sub, Γ.j γ * B * v, by simpa [sub_mul, hv] using low.mul_right v,
    fun law => by rw [high (law T (le (self_mem next.1)) _ Γ'), hv], fun m f val => ?_⟩
  obtain ⟨f', f₀, e, val', s⟩ := st Q Q' m f le val
  obtain ⟨g, rfl⟩ : Γ.u Γ.a ^ m ∣ f := by obtain ⟨φ, fam, rfl⟩ := val; exact fam.ord S (self_mem Γ.ready) _ Γ
  obtain ⟨_, pr⟩ := u_prime H Γ
  rw [eγ, mul_pow, mul_assoc] at e
  obtain rfl := mul_left_cancel₀ (pow_ne_zero m (left_ne_zero_of_mul (eγ ▸ pr.ne_zero))) e
  have pow (k : ℕ) : Φ (Γ.j (γ ^ m * g) * B ^ k) := by
    induction k with
    | zero => simpa using sim _ _ s (h m f' val')
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact mul _ ih
  convert pow m using 1
  have : Γ.diamondElement₂ Γ.a ^ m * v ^ m = 1 := by rw [← mul_pow, hv, one_pow]
  rw [Γ.lead_eq H.one (galois H Γ.ready), map_mul, map_pow]
  linear_combination Γ.j γ ^ m * Γ.j g * B ^ m * this

end LevelRefinement

namespace GenericLocalData
open LevelRefinement
variable (H : Imports F Th n) (Γ : GenericLocalData Th 𝒜)
include H

theorem reg_open : ∃ s ∉ 𝒜.AugmentationIdealModP, ∀ z : Ideal 𝒜.A, z.IsPrime → 𝒜.AugmentationIdealModP ≤ z → s ∉ z → ∀ Q m f, Γ.IsVal Q m f → Γ.Reg z (Γ.lead m f) := by
  obtain ⟨s, hs, h⟩ := reg_seeds H Γ Γ.mem Γ.isUnit
  refine ⟨s, hs, fun z pr le ne Q m f val => ?_⟩
  obtain ⟨br, reg⟩ := h z pr le ne
  obtain ⟨g, rfl⟩ : Γ.u Γ.a ^ m ∣ f := by obtain ⟨φ, fam, rfl⟩ := val; exact fam.ord S (self_mem Γ.ready) _ Γ
  rw [Γ.lead_eq H.one (galois H Γ.ready)]
  exact (reg Q m g val).mul (m.rec (by simpa using regAt_map (φ := Γ.c) 1) fun _ ih => by rw [pow_succ]; exact RegAt.mul ih br)

theorem continues_reg (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) {z : Ideal 𝒜.A} [pr : z.IsPrime] (le : 𝒜.AugmentationIdealModP ≤ z)
    (ht : (z.map (Ideal.Quotient.mk 𝒜.AugmentationIdealModP)).height ≤ 1) : Γ.Continues 𝒬 (Γ.Reg z) := by
  obtain ⟨z, rfl⟩ := GenericPointOpenness.exists_point pr
  obtain ⟨T, l, new, next, a, ref⟩ := exists_level_refined (z := z.comap 𝒜.ι) Γ.ready (le_ker le) (dim_comap Γ.ready le ht) 𝒬 h𝒬
  obtain ⟨𝒜', Γ', π, D⟩ := exists_down 𝒜 l H next.1
  obtain ⟨unit, s, hs, t, e, -⟩ := fraction Γ next.1 le ref.1
  rw [D.point] at ref
  exact continues H Γ Γ' D next new ref.1.1 unit (of_refined H Γ' h𝒬 (le_ker (D.map_I0.trans_le le)) ref)
    (fun _ _ sim => sim.reg (z := z.ker)) fun x h => RegAt.mul h fun k => ⟨s, hs, t, by rw [e, sub_self]; exact zero_mem _⟩

theorem continues_flat (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) (α : Root F (n + 1)) : Γ.Continues 𝒬 (Γ.Flat α) := by
  obtain ⟨z, hz⟩ := GenericPointOpenness.exists_point (Glue.root_primes 𝒜 Γ.ready.toClean α).2.2.2
  obtain ⟨T, l, new, next, clean, a, ref, one⟩ := exists_level_refined_rootClean (z := z.comap 𝒜.ι) (α := α) Γ.ready (by
    rw [← Glue.comap_map 𝒜 (_ ⊔ _), Ideal.map_sup, Glue.map_rootIdeal]; exact congrArg (Ideal.comap 𝒜.ι) (hz.trans Glue.root_sup)) 𝒬 h𝒬
  obtain ⟨𝒜', Γ', π, D⟩ := exists_down 𝒜 l H next.1
  obtain ⟨unit, s, hs, t, e, kill⟩ := fraction Γ next.1 (le_sup_right.trans hz.ge) ref.1
  rw [D.point] at ref
  obtain ⟨y, hy⟩ := GenericPointOpenness.exists_point (Glue.root_primes 𝒜' Γ'.ready.toClean α).2.2.2
  have h0 := le_sup_right.trans hy.ge
  have le : y.ker ≤ z.ker.comap π.toRingHom := Ideal.le_comap_of_map_le (by rw [hy, hz, Ideal.map_sup, D.map_I0, D.map_root])
  have flat := withFamilyValues_of_with H Γ' (Γ'.root H clean hy (suits_of_le next.1 ref.1 (le_ker h0) fun _ k => le k) one h𝒬)
  exact continues H Γ Γ' D next new ref.1.1 unit (WithFamilyValues.all (Φ := fun i => cond i (Γ'.Flat α) (Γ'.Reg (z.ker.comap π.toRingHom)))
    (Bool.forall_bool.2 ⟨of_refined (z := z.comap π.toRingHom) H Γ' h𝒬 (h0.trans le) ref, flat⟩))
    (fun _ _ sim h => sim.flat D (hz ▸ h false) (h true)) fun x h => flat_mul h (hz ▸ hs) e (kill α one (le_sup_left.trans hz.ge))

end GenericLocalData
end ArtinAllFields.EisensteinContinuation₃
