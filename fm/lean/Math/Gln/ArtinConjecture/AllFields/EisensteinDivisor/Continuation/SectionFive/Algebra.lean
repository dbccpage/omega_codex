import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Surface
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Flag.Parameters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Descent
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLifting
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

section
variable {W C ι : Type} [CommRing W] [CommRing C] [Fintype ι]

theorem coord_dense [IsNoetherianRing C] [IsLocalRing C] {τ : ι → W} (fr : IsFrame τ) {c : W →+* C}
    (max : (ideal τ).map c = maximalIdeal C) (pow : ∀ k : ℕ, (maximalIdeal C ^ k).comap c = ideal τ ^ k)
    (dense : ∀ r, RegAt c (maximalIdeal C) (ideal τ) r) : IsCoord (c ∘ τ) := by
  have pr := fr.prime
  have one : (maximalIdeal C).comap c = ideal τ := by simpa using pow 1
  rw [Box.map_ideal] at max
  have fc : IsFrame (c ∘ τ) := Box.isFrame_of (by rw [max]; infer_instance) fun d f h => by
    obtain ⟨s, hs, r, hr, e⟩ : RegAux.InMod c (maximalIdeal C ^ (∑ i, d i + 1)) (ideal τ) (Box.box τ d) (f * Box.mon (c ∘ τ) d) := by
      obtain ⟨x, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
      rw [← e]
      refine .sum fun i _ => ?_
      obtain ⟨s, hs, r, e⟩ := dense (x i) (∑ i, d i + 1)
      exact ⟨s, hs, _, Ideal.mul_mem_left _ r (Box.pow_mem_box τ d i),
        by simpa [sub_mul, mul_assoc] using Ideal.mul_mem_right (c (τ i) ^ (d i + 1)) _ e⟩
    obtain ⟨s', hs', r', e'⟩ := dense f (∑ i, d i + 1)
    have : s * r' * Box.mon τ d - s' * r ∈ Box.box τ d := Box.pow_le_box (Nat.lt_add_one _) <| (pow _).le <| by
      rw [Ideal.mem_comap]
      convert sub_mem (Ideal.mul_mem_left _ (c s') e) (Ideal.mul_mem_left _ (c s * Box.mon (c ∘ τ) d) e') using 1
      simp only [map_sub, map_mul, Box.map_mon]; ring
    have := (pr.mem_or_mem (Box.mem_of_mul_mon fr ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ s' hr)).1 this))).resolve_left hs
    have := (Submodule.sub_mem_iff_left (maximalIdeal C) (one.ge this)).1 (Ideal.pow_le_self (Nat.succ_ne_zero _) e')
    exact max.ge ((Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left fun k => hs' (one.le k))
  refine Surf.isCoord_of_height max ?_
  rw [← max]
  exact le_add_self.trans (Box.frame_height fc Function.injective_id (.id C) (c ∘ τ) rfl)

theorem normal_quot {τ : ι → W} (h : IsCoord τ) : IsIntegrallyClosed (W ⧸ ideal τ) := by
  have e : τ ∘ Equiv.sumEmpty ι Empty = Sum.elim τ Empty.elim := by ext (i | ⟨⟨⟩⟩); rfl
  obtain ⟨_, -⟩ := FlagBlowupChart.coord_quot (e ▸ h.comp (Equiv.sumEmpty ι Empty).injective) (Ideal.Quotient.mk (ideal τ))
    Ideal.Quotient.mk_surjective Ideal.mk_ker
  have := h.isFrame.prime
  have : UniqueFactorizationMonoid (W ⧸ ideal τ) := by apply ArtinAllFields.RegularLocalRings.ufd
  infer_instance

structure Div (𝔱 y : Ideal W) : Prop where
  prime : y.IsPrime
  le : 𝔱 ≤ y
  height : (y.map (Ideal.Quotient.mk 𝔱)).height ≤ 1

theorem Div.minimal {𝔱 y : Ideal W} (h : Div 𝔱 y) [𝔱.IsPrime] {x : W} (hx : x ∉ 𝔱) (hy : x ∈ y) :
    y ∈ (𝔱 ⊔ Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨h.prime, sup_le h.le (y.span_singleton_le_iff_mem.2 hy)⟩, fun q ⟨pq, l⟩ le => by_contra fun ne => ?_⟩
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at l
  have := h.prime
  have := Ideal.isPrime_map_quotientMk_of_isPrime l.1
  have := Ideal.isPrime_map_quotientMk_of_isPrime h.le
  have a : ⊥ < q.map (Ideal.Quotient.mk 𝔱) := bot_le.lt_of_not_ge fun k => hx (Ideal.Quotient.eq_zero_iff_mem.1 (k (Ideal.mem_map_of_mem _ l.2)))
  have c : q.map (Ideal.Quotient.mk 𝔱) < y.map (Ideal.Quotient.mk 𝔱) := (Ideal.map_mono le).lt_of_not_ge fun k =>
    ne fun w hw => (Ideal.mem_quotient_iff_mem l.1).1 (k (Ideal.mem_map_of_mem _ hw))
  exact absurd ((add_le_add (le_add_self.trans (Ideal.height_add_one_le_of_lt_of_isPrime a)) le_rfl).trans
    ((Ideal.height_add_one_le_of_lt_of_isPrime c).trans h.height)) (by decide)

theorem span_Ici (x : W) {t : Fin (n + 1) → W} (h : t (Fin.last n) = 0) :
    Ideal.span {x} ⊔ Ideal.span (t '' Set.Ici j) = Ideal.span (Matrix.vecCons x (Fin.init t) '' {i | i = 0 ∨ j < i}) := by
  refine eq_of_forall_ge_iff fun I => ?_
  simp only [sup_le_iff, Ideal.span_le, Set.subset_def, Set.forall_mem_image]
  conv_lhs => rw [Fin.forall_fin_succ']
  conv_rhs => rw [Fin.forall_fin_succ]
  simp [h, Fin.init, Fin.le_castSucc_iff]
end

variable {𝒜 : Base O (n + 1) b S} {z : Ideal 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z)

theorem t_last : 𝒱.f (𝒜.P.t (Fin.last n)) = 0 := by
  obtain ⟨g, e, -⟩ := 𝒱.stalk
  simp [← e]

theorem 𝔱_eq : 𝒱.𝔱 = Ideal.span (Matrix.vecCons (p : 𝒱.W) (𝒱.f ∘ Fin.init 𝒜.P.t) '' {i | i = 0 ∨ j < i}) :=
  span_Ici _ (t_last 𝒱)

theorem I0_eq : 𝒜.AugmentationIdealModP.map 𝒱.f = ideal (Matrix.vecCons (p : 𝒱.W) (𝒱.f ∘ Fin.init 𝒜.P.t)) := by
  refine .trans ?_ ((span_Ici (j := 0) (t := 𝒱.f ∘ 𝒜.P.t) (p : 𝒱.W) (t_last 𝒱)).trans ?_)
  · change ((Ideal.span (insert _ (Set.range _))).map _).map _ = _
    simp only [Ideal.map_span, Set.image_insert_eq, map_natCast, ← Set.range_comp]
    rw [Ideal.span_insert, show Set.Ici (0 : Fin (n + 1)) = .univ from Set.Ici_bot, Set.image_univ]; rfl
  · rw [Set.eq_univ_of_forall (s := {i : Fin (n + 1) | i = 0 ∨ 0 < i}) fun i => (Fin.zero_le i).eq_or_lt', Set.image_univ]; rfl

theorem prime_𝔱 : 𝒱.𝔱.IsPrime := 𝔱_eq 𝒱 ▸ Box.frame_prime 𝒱.coord.isFrame _
theorem prime_I0 : (𝒜.AugmentationIdealModP.map 𝒱.f).IsPrime := I0_eq 𝒱 ▸ 𝒱.coord.isFrame.prime
theorem 𝔱_le : 𝒱.𝔱 ≤ 𝒜.AugmentationIdealModP.map 𝒱.f := by rw [𝔱_eq, I0_eq]; exact Ideal.span_mono (Set.image_subset_range _ _)
theorem comap_max : (maximalIdeal 𝒱.C).comap 𝒱.c = 𝒜.AugmentationIdealModP.map 𝒱.f := by simpa using 𝒱.comap_pow 1

theorem c_injective : Function.Injective 𝒱.c := (injective_iff_map_eq_zero _).2 fun x h =>
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (prime_I0 𝒱).ne_top).le (Ideal.mem_iInf.2 fun k => (𝒱.comap_pow k).le (by simp [h]))

theorem le_of_t_mem {y} (h : Div 𝒱.𝔱 y) (i : Fin j) (m : 𝒱.f (𝒜.P.t (i.castLE j.2.le)) ∈ y) : y ≤ 𝒜.AugmentationIdealModP.map 𝒱.f := by
  have := prime_𝔱 𝒱
  let l : Fin n := ⟨i, by omega⟩
  have nm := Box.frame_notMem 𝒱.coord.isFrame (V := {i | i = 0 ∨ j < i}) (i := l.succ)
    (not_or.2 ⟨l.succ_ne_zero, Nat.not_lt.2 i.2⟩)
  have pr := Box.frame_prime 𝒱.coord.isFrame ({i | i = 0 ∨ j < i} ∪ {l.succ})
  rw [Set.image_union, Set.image_singleton, Ideal.span_union] at pr
  rw [← 𝔱_eq] at nm pr
  exact ((h.minimal nm m).2 ⟨pr, le_rfl⟩ (h.minimal nm m).1.2).trans
    (sup_le (𝔱_le 𝒱) ((Ideal.span_singleton_le_iff_mem _).2 ((I0_eq 𝒱).ge (Box.mem_ideal _ _))))

theorem exists_eq {x : 𝒱.C} (h : ∀ y, Div 𝒱.𝔱 y → RegAt 𝒱.c (𝒱.𝔱.map 𝒱.c) y x) : ∃ w, 𝒱.c w = x := by
  have cC := coord_dense 𝒱.coord.isFrame (c := 𝒱.c) (I0_eq 𝒱 ▸ 𝒱.max) (I0_eq 𝒱 ▸ 𝒱.comap_pow) (I0_eq 𝒱 ▸ 𝒱.dense)
  obtain ⟨τ, e, cW, cC⟩ : ∃ τ : {i : Fin (n + 1) | i = 0 ∨ j < i} → 𝒱.W, 𝒱.𝔱 = ideal τ ∧ IsCoord τ ∧ IsCoord (𝒱.c ∘ τ) :=
    ⟨_, (𝔱_eq 𝒱).trans (congrArg _ (Set.image_eq_range _ _)), 𝒱.coord.comp Subtype.val_injective, cC.comp Subtype.val_injective⟩
  have := prime_I0 𝒱
  have cm := CollisionDescent.comap_map_of_dense 𝒱.comap_pow 𝒱.dense (prime_𝔱 𝒱) (𝔱_le 𝒱)
  rw [e, Box.map_ideal] at h cm
  have := normal_quot cW
  exact ((regAt_iff_inAt.1 (regAt_of_height_le_one cC.isFrame cm fun y a b _ c => h y ⟨a, b, c⟩)).exists_eq
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ cC.isFrame.prime.ne_top)).imp fun _ => And.right

theorem comap_I0 : (maximalIdeal 𝒱.C).comap ((𝒱.c.comp 𝒱.f).comp 𝒜.ι) = I0 _ b S := by
  rw [← Ideal.comap_comap, ← Ideal.comap_comap, comap_max]
  have pr := (𝒜.normal 𝒱.ready.toClean).1
  have : (𝒜.AugmentationIdealModP.map 𝒱.f).comap 𝒱.f = 𝒜.AugmentationIdealModP := Ideal.le_comap_map.antisymm' fun x hx => by
    obtain ⟨g, e, st⟩ := 𝒱.stalk
    rw [Ideal.mem_comap, ← e, ← Ideal.map_map] at hx
    obtain ⟨s, hs, m⟩ := CollisionDescent.memAt_of_flat st.flat hx
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [← map_mul, Ideal.mem_quotient_iff_mem] at m
    · refine (pr.mem_or_mem m).resolve_left fun k => hs ?_
      rw [Ideal.mem_comap, ← RingHom.comp_apply, e]
      exact le_maximalIdeal (prime_I0 𝒱).ne_top (Ideal.mem_map_of_mem _ k)
    · exact (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ (Ideal.subset_span (.inr ⟨_, rfl⟩)))
  rw [this]
  refine Ideal.le_comap_map.antisymm' fun x hx => ?_
  obtain ⟨s, hs, m⟩ := CollisionDescent.memAt_of_flat 𝒜.flat hx
  exact (Ideal.unit_mul_mem_iff_mem _ (𝒜.isStalk.2.1.1 s (of_not_not hs))).1 m

end ArtinAllFields.EisensteinContinuation₃.ContinuationLifting
