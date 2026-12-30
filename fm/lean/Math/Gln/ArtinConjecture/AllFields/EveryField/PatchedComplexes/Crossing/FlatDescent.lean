import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
namespace ArtinAllFields.EF.Sh.PatchedCrossing
open IsLocalRing Ideal Common
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B] {g : A →+* R} {I Y K D : Ideal A} {𝔦 𝔮 𝔲 T X Z J W : Ideal R} {t L' : R}

def LeAt (𝔦 X T : Ideal R) : Prop := ∃ s ∉ 𝔦, ∀ a ∈ X, s * a ∈ T

theorem mul_map {s : R} (h : ∀ a ∈ Y, s * g a ∈ T) : ∀ a ∈ Y.map g, s * a ∈ T :=
  map_le_of_le_comap (K := Submodule.comap (LinearMap.mulLeft R s) T) h

namespace LeAt
theorem map (h : LeAt (𝔦.comap g) Y I) : LeAt 𝔦 (Y.map g) (I.map g) :=
  let ⟨s, n, h⟩ := h; ⟨g s, n, mul_map fun a m => g.map_mul s a ▸ mem_map_of_mem g (h a m)⟩
theorem anti (h : LeAt 𝔮 X T) (le : 𝔦 ≤ 𝔮) : LeAt 𝔦 X T := h.imp fun _ => .imp_left (mt (@le _))
variable [P : 𝔦.IsPrime]
theorem of_le (h : X ≤ T) : LeAt 𝔦 X T := ⟨1, P.one_notMem, fun _ m => T.mul_mem_left _ (h m)⟩
theorem trans : LeAt 𝔦 X T → LeAt 𝔦 T Z → LeAt 𝔦 X Z := fun ⟨s, n, h⟩ ⟨r, m, k⟩ =>
  ⟨r * s, P.mul_notMem m n, fun a x => mul_assoc r s a ▸ k _ (h a x)⟩
theorem sup : LeAt 𝔦 X Z → LeAt 𝔦 T Z → LeAt 𝔦 (X ⊔ T) Z := fun ⟨s, n, h⟩ ⟨r, m, k⟩ => ⟨r * s, P.mul_notMem m n, fun a z => by
  obtain ⟨a, x, b, y, rfl⟩ := Submodule.mem_sup.1 z
  convert Z.add_mem (Z.mul_mem_left r (h a x)) (Z.mul_mem_left s (k b y)) using 1; ring⟩
theorem sup_sup (h : LeAt 𝔦 X Z) (k : LeAt 𝔦 T J) : LeAt 𝔦 (X ⊔ T) (Z ⊔ J) := (h.trans (of_le le_sup_left)).sup (k.trans (of_le le_sup_right))

theorem pick {k : R} (m : k ∈ Y.map g) (h : LeAt 𝔦 (Y.map g) (T ⊔ span {k})) : ∃ a ∈ Y, LeAt 𝔦 (Y.map g) (T ⊔ span {g a}) := by
  obtain ⟨s, n, l⟩ := id h
  obtain ⟨a, y, r, e, u⟩ : ∃ a ∈ Y, ∃ r, s * g a - k * r ∈ T ∧ r ∉ 𝔦 := by
    by_contra! c
    have := mul_map (T := T ⊔ span {k} * 𝔦) (s := s) (fun a y =>
      let ⟨r, e⟩ := mem_sup_span.1 (l _ (mem_map_of_mem g y))
      Submodule.mem_sup.2 ⟨_, e, _, mul_mem_mul (mem_span_singleton_self k) (c a y r e), sub_add_cancel ..⟩) k m
    obtain ⟨a, x, b, y, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨r, i, rfl⟩ := mem_span_singleton_mul.1 y
    exact n (by simpa using 𝔦.sub_mem i (c 0 Y.zero_mem (r - s) (by rw [g.map_zero]; convert x using 1; linear_combination -e)))
  refine ⟨a, y, h.trans ((of_le le_sup_left).sup ⟨r, u, fun b x => ?_⟩)⟩
  obtain ⟨b, rfl⟩ := mem_span_singleton.1 x
  exact mem_sup_span.2 ⟨s * b, by convert T.mul_mem_left (-b) e using 1; ring⟩

variable [IsNoetherianRing R]
theorem of_forall (h : ∀ a ∈ X, ∃ s ∉ 𝔦, s * a ∈ T) : LeAt 𝔦 X T := by
  classical
  obtain ⟨s, rfl⟩ : X.FG := IsNoetherian.noetherian X
  induction s using Finset.induction with
  | empty => exact of_le (by simp)
  | insert a s _ ih =>
    rw [Finset.coe_insert, span_insert] at h ⊢
    obtain ⟨r, n, m⟩ := h a (mem_sup_left (mem_span_singleton_self a))
    exact sup ⟨r, n, fun b x => T.mem_of_dvd (mul_dvd_mul_left r (mem_span_singleton.1 x)) m⟩ (ih fun a m => h a (mem_sup_right m))

theorem exists_of_not (h : ¬ LeAt 𝔦 X T) : ∃ k ∈ X, ∀ s, k * s ∈ T → s ∈ 𝔦 := by
  by_contra! c
  exact h (of_forall fun a m => (c a m).imp fun s k => ⟨k.2, mul_comm a s ▸ k.1⟩)

theorem iff_map : LeAt 𝔦 X T ↔ X.map (algebraMap R (Localization.AtPrime 𝔦)) ≤ T.map (algebraMap _ _) := by
  rw [map_le_iff_le_comap]
  simp only [SetLike.le_def, mem_comap, IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔦.primeCompl]
  exact ⟨fun ⟨s, n, h⟩ a m => ⟨s, n, h a m⟩, of_forall⟩

theorem nakayama (h : LeAt 𝔦 X (T ⊔ span {t})) (pr : X.IsPrime) (le : T ≤ X) (n : t ∉ X) (m : t ∈ 𝔦) : LeAt 𝔦 X T := by
  have : LeAt 𝔦 X (T ⊔ 𝔦 * X) := h.imp fun s => .imp_right fun k a x => by
    obtain ⟨r, e⟩ := mem_sup_span.1 (k a x)
    exact Submodule.mem_sup.2 ⟨_, e, _, mul_mem_mul m ((pr.mem_or_mem (by simpa using X.sub_mem (X.mul_mem_left s x) (le e) : t * r ∈ X)).resolve_left n), sub_add_cancel ..⟩
  rw [iff_map] at this ⊢
  rw [Ideal.map_sup, Ideal.map_mul, Localization.AtPrime.map_eq_maximalIdeal] at this
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) this
end LeAt

def Col (g : A →+* R) (K : Ideal A) (W : Ideal R) : Prop :=
  ∀ ⦃I I' : Ideal A⦄ ⦃a y⦄, K ≤ I → (∀ b, a * b ∈ I → b ∈ I') → g a * y ∈ W ⊔ I.map g → y ∈ W ⊔ I'.map g

namespace Col
theorem of_flat (h : g.Flat) : Col g ⊥ ⊥ := fun I I' a y _ c => by
  algebraize [g]
  simp only [bot_sup_eq]
  exact ArtinSoluble.FlatColon.mem c

theorem of_smooth [IsLocalRing A] (h : Smooth g W) : Col g ⊥ W := fun I I' a y l c m =>
  Smooth.mk_mem.1 (by simpa using of_flat h.flat (y := Ideal.Quotient.mk W y) l c (mem_sup_right (Smooth.mk_mem.2 m)))

theorem of_lift (tf : K ≤ RingHom.ker g) (h : (Ideal.Quotient.lift K g tf).Flat) : Col g K ⊥ := fun I I' a y l c m => by
  have := of_flat h (I := I.map (Ideal.Quotient.mk K)) (I' := I'.map (Ideal.Quotient.mk K)) (a := Ideal.Quotient.mk K a) (y := y) bot_le
    (Ideal.Quotient.mk_surjective.forall.2 fun b m => mem_map_of_mem _ (c b ((mem_quotient_iff_mem l).1 m)))
  rw [map_map, map_map] at this
  exact this m

theorem of_comp [IsNoetherianRing B] {M} (h : AdicCompletionLimits.IsLocalisedAdicCompletion I M g) {f : R →+* B} (hj : I.map (f.comp g) ≤ jacobson ⊥) (fl : Col (f.comp g) K ⊥) : Col f (K.map g) ⊥ := by
  have := h.noetherian
  simp only [Col, bot_sup_eq] at fl ⊢
  refine fun J J' a y le hJ hy => AdicCompletionLimits.mem_of_forall hj fun k => ?_
  obtain ⟨m, hm⟩ := AdicCompletionLimits.artin_rees (I.map g) hJ k
  obtain ⟨c, hc, a₀, e⟩ := h.dense a m
  replace e := mem_sup_right (S := J) e
  have key := fl (I := (J ⊔ I.map g ^ m).comap g) (I' := (J' ⊔ I.map g ^ k).comap g) (a := a₀) (y := y) (le_comap_of_map_le (le_sup_of_le_left le)) fun x hx =>
    hm _ ((unit_mul_mem_iff_mem _ (h.isUnit c hc)).1 (by simpa [sub_mul, mul_assoc] using Ideal.add_mem _ (mul_mem_right (g x) _ e) (mem_comap.1 hx)))
  rw [← map_map, ← map_map, h.map_comap le_sup_right, h.map_comap le_sup_right] at key
  rw [← map_map, ← Ideal.map_pow, ← Ideal.map_sup]
  refine key ?_
  simpa [sub_mul, mul_assoc] using Ideal.sub_mem _ (mul_mem_left _ (f (g c)) (map_mono le_sup_left hy)) (mul_mem_right y _ (mem_map_of_mem f e))

theorem leAt [IsNoetherianRing A] [𝔦.IsPrime] (h : Col g K ⊥) (le : K ≤ I) : LeAt 𝔦 (Y.map g) (I.map g) → LeAt (𝔦.comap g) Y I := fun ⟨s, n, l⟩ => by
  by_contra c
  obtain ⟨k, m, c⟩ := LeAt.exists_of_not c
  exact n (map_comap_le (f := g) (K := 𝔦) ((bot_sup_eq (α := Ideal R) _).le (h le c (mem_sup_right (mul_comm s (g k) ▸ l _ (mem_map_of_mem g m))))))

variable [IsLocalRing A] [IsLocalRing R] [IsLocalHom g] (h : Col g K W) (ne : W ≠ ⊤) (le : K ≤ I)
include h ne le
theorem comap_eq : (W ⊔ I.map g).comap g = I := le_antisymm (fun a m => not_not.1 fun n =>
  sup_le (le_maximalIdeal ne) (map_maximalIdeal_le g) (h (I' := maximalIdeal A) le (fun _ k u => n ((mul_unit_mem_iff_mem _ u).1 k)) (mul_mem_right 1 _ m)) isUnit_one)
  (le_comap_of_map_le le_sup_right)
theorem radical (k : Y.map g ≤ (W ⊔ I.map g).radical) : Y ≤ I.radical := by rwa [map_le_iff_le_comap, comap_radical, h.comap_eq ne le] at k
end Col

theorem exists_chain [IsLocalRing A] [IsLocalRing R] [IsLocalHom g] (fl : g.Flat) {𝔭 : ℕ → Ideal A} (h : Antitone 𝔭) (pr : ∀ k, (𝔭 k).IsPrime) :
    ∃ 𝔮 : ℕ → Ideal R, Antitone 𝔮 ∧ (∀ k, (𝔮 k).IsPrime) ∧ 𝔭 = fun k => (𝔮 k).comap g := by
  obtain ⟨Q, q⟩ := (comap_map_eq_self_iff_of_isPrime (f := g) (𝔭 0)).1 (by simpa using (Col.of_flat fl).comap_eq bot_ne_top (I := 𝔭 0) bot_le)
  have (k) (Q : Ideal R) (q : Q.IsPrime ∧ Q.comap g = 𝔭 k) : ∃ P ≤ Q, P.IsPrime ∧ P.comap g = 𝔭 (k + 1) := by
    algebraize [g]
    have := q.1
    have : Q.LiesOver (𝔭 k) := ⟨q.2.symm⟩
    obtain ⟨P, a, b, c⟩ := exists_ideal_le_liesOver_of_le Q (h k.le_succ)
    exact ⟨P, a, b, c.1.symm⟩
  choose! f le hf using this
  let 𝔮 (k : ℕ) : Ideal R := k.rec Q f
  have H (k) : (𝔮 k).IsPrime ∧ (𝔮 k).comap g = 𝔭 k := k.rec q fun k => hf k _
  exact ⟨𝔮, antitone_nat_of_succ_le fun k => le k _ (H k), fun k => (H k).1, funext fun k => (H k).2.symm⟩

structure Meet (𝔦 X : Ideal R) (T : Bool → Ideal R) : Prop where
  sum : LeAt 𝔦 X (T true ⊔ T false)
  cyc : ∀ b, ∃ k ∈ X, LeAt 𝔦 X (T b ⊔ span {k})

theorem Meet.map {I} (h : Meet (𝔦.comap g) Y I) : Meet 𝔦 (Y.map g) fun b => (I b).map g :=
  ⟨Ideal.map_sup g .. ▸ h.sum.map, fun b => let ⟨k, m, l⟩ := h.cyc b; ⟨g k, mem_map_of_mem g m, by simpa [Ideal.map_sup, map_span] using l.map⟩⟩

theorem Meet.of_map [IsNoetherianRing A] [𝔦.IsPrime] {I : Bool → Ideal A} (fl : g.Flat) (h : Meet 𝔦 (Y.map g) fun b => (I b).map g) : Meet (𝔦.comap g) Y I :=
  ⟨(Col.of_flat fl).leAt bot_le (by rw [Ideal.map_sup]; exact h.sum), fun b => let ⟨_, m, l⟩ := h.cyc b
    (l.pick m).imp fun k => .imp_right fun l => (Col.of_flat fl).leAt bot_le (by simpa [Ideal.map_sup, map_span] using l)⟩

variable [IsLocalRing A]

structure Up (g : A →+* R) (𝔲 : Ideal R) (I Y : Ideal A) (T X : Ideal R) (L' : R) (W J : Ideal R) (t : R) : Prop where
  sm : Smooth g W
  mem : ∀ r, r ∈ J ↔ t * r ∈ T
  t_mem : t ∈ 𝔲
  gen : 𝔲 ≤ T ⊔ span {t}
  reg : ∀ r, t * r ∈ J → r ∈ J
  le : J ≤ X
  prime : X.IsPrime
  off : t ∉ X
  eqJ : J ⊔ 𝔲 = W ⊔ I.map g
  eqX : X ⊔ 𝔲 = W ⊔ Y.map g
  ann : J ⊔ 𝔲 = T ⊔ 𝔲 ⊔ span {L'}
  nz : ∀ r, L' * r ∈ T ⊔ 𝔲 → r ∈ T ⊔ 𝔲

theorem sup_gen (m : t ∈ 𝔲) (gen : 𝔲 ≤ T ⊔ span {t}) (le : T ≤ Z) : Z ⊔ 𝔲 = Z ⊔ span {t} :=
  le_antisymm (sup_le le_sup_left (gen.trans (sup_le_sup_right le _))) (sup_le_sup_left ((span_singleton_le_iff_mem _).2 m) _)

theorem exists_up [IsNoetherianRing A] [IsLocalRing R] [IsNoetherianRing R] {V : Ideal R} {L M M' : R} (sm : Smooth g V)
    (hL : IsPair (V ⊔ (maximalIdeal A).map g) L L') (m : t ∈ 𝔲) (gen : 𝔲 ≤ T ⊔ span {t}) (cut : T ⊔ 𝔲 = V ⊔ span {L} ⊔ I.map g)
    (ann : T.colon 𝔲 ⊔ 𝔲 = T ⊔ 𝔲 ⊔ span {L'}) (cm : IsCM (R ⧸ T)) (le : T ≤ X) (pr : X.IsPrime) (off : ¬ 𝔲 ≤ X) (ne : Y ≠ ⊤)
    (hM : M ∈ maximalIdeal R) (hM' : M' ∈ maximalIdeal R) (eqX : X ⊔ 𝔲 = V ⊔ Y.map g ⊔ span {M, M'}) : ∃ W J, Up g 𝔲 I Y T X L' W J t := by
  have s1 := (sm.cut hL.mem fun h => (hL.indep 1 0 (by simpa using h)).1 isUnit_one).1
  obtain ⟨s2, nz⟩ := s1.cut hL.mem' fun h => by
    rw [sup_right_comm V, sup_right_comm, mem_sup_span] at h
    obtain ⟨r, hr⟩ := h
    exact (hL.indep (-r) 1 (by convert hr using 1; ring)).2 isUnit_one
  replace nz := cut ▸ nz I
  have mem (r) : r ∈ T.colon 𝔲 ↔ t * r ∈ T := Submodule.mem_colon.trans ⟨fun k => mul_comm r t ▸ k t m, fun k u hu => by
    obtain ⟨a, ha⟩ := mem_sup_span.1 (gen hu)
    convert T.add_mem (T.mul_mem_left r ha) (T.mul_mem_left a k) using 1
    simp only [smul_eq_mul]; ring⟩
  replace off : t ∉ X := fun k => off (gen.trans (sup_le le ((span_singleton_le_iff_mem _).2 k)))
  have le' : T.colon 𝔲 ≤ X := fun r k => (pr.mem_or_mem (le ((mem r).1 k))).resolve_left off
  have l' := ann.ge (mem_sup_right (mem_span_singleton_self _))
  refine ⟨_, _, s2, mem, m, gen, fun r h => ?_, le', pr, off, by rw [ann, cut, sup_right_comm], ?_, ann, nz⟩
  · rw [mem] at h ⊢
    refine IsCM.mem_of_minimalPrimes T fun P hP => ?_
    by_cases ht : t ∈ P
    · obtain ⟨s, hs⟩ := mem_sup_span.1 ((sup_gen m gen le_colon).le l')
      refine ⟨L' - t * s, fun h => ?_, by convert T.mul_mem_right r ((mem _).1 hs) using 1; ring⟩
      have : P ∈ (T ⊔ 𝔲).minimalPrimes := ⟨⟨hP.1.1, sup_gen m gen le_rfl ▸ sup_le hP.1.2 ((span_singleton_le_iff_mem _).2 ht)⟩,
        fun Q hQ => hP.2 ⟨hQ.1, le_sup_left.trans hQ.2⟩⟩
      obtain ⟨y, n, hy⟩ := exists_mul_mem_of_mem_minimalPrimes this ((Submodule.sub_mem_iff_left _ (P.mul_mem_right s ht)).1 h)
      exact n (nz y hy)
    · exact ⟨t, ht, h⟩
  · rw [eqX, hL.sup_eq (sup_le_sup_left (map_mono (le_maximalIdeal ne)) V) hM hM'
      (eqX.le (sup_le_sup_right le 𝔲 (cut.ge (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))))) (eqX.le (sup_le_sup_right le' 𝔲 l')), span_insert]
    ac_rfl

namespace Up
section
variable (h : Up g 𝔲 I Y T X L' W J t)
include h
theorem le_J : T ≤ J := fun r m => (h.mem r).2 (T.mul_mem_left t m)
theorem le_X : T ≤ X := h.le_J.trans h.le
theorem sup_eq : T ≤ Z → Z ⊔ 𝔲 = Z ⊔ span {t} := sup_gen h.t_mem h.gen
theorem ne_top : W ≠ ⊤ := ne_top_of_le_ne_top (isPrime_of_regular h.sm.fibre).ne_top le_sup_left
theorem away (on : X ≤ 𝔦) (n : ¬ 𝔲 ≤ 𝔦) : LeAt 𝔦 J T :=
  ⟨t, fun k => n (h.gen.trans (sup_le (h.le_X.trans on) ((span_singleton_le_iff_mem _).2 k))), fun r => (h.mem r).1⟩

theorem lift [IsNoetherianRing R] [𝔮.IsPrime] (u : 𝔲 ≤ 𝔮) (k : LeAt (𝔮.comap g) Y (I ⊔ K)) (a : T ≤ Z) (b : Z ≤ X) (c : LeAt 𝔮 J (Z ⊔ 𝔲))
    (d : K.map g ≤ Z ⊔ 𝔲) : LeAt 𝔮 X Z := by
  refine .nakayama (.trans (.of_le (le_sup_left.trans h.eqX.le)) (.trans (.sup_sup (.of_le le_rfl) k.map) ?_)) h.prime b h.off (u h.t_mem)
  rw [← h.sup_eq a, Ideal.map_sup, ← sup_assoc, ← h.eqJ]
  exact (c.sup (.of_le le_sup_right)).sup (.of_le d)

theorem not_base : ¬ LeAt (X ⊔ 𝔲) X T := fun ⟨s, n, l⟩ => by
  obtain ⟨k, j, u, m, e⟩ := Submodule.mem_sup.1 (h.ann.ge (mem_sup_right (mem_span_singleton_self _)))
  exact n (sup_le_sup_right h.le_X 𝔲 (h.nz s (Submodule.mem_sup.2 ⟨_, l k (h.le j), _, 𝔲.mul_mem_left s m, by rw [← e]; ring⟩)))

theorem not_step [IsNoetherianRing A] (ap : Apart I Y Y) [D.IsPrime] [(W ⊔ D.map g).IsPrime] (on : Y ≤ D) (n : ¬ LeAt D Y I) :
    ∃ P : Ideal R, P.IsPrime ∧ X ≤ P ∧ P ≤ W ⊔ D.map g ∧ t ∉ P ∧ ¬ LeAt P X T := by
  have kill (a) (m : a ∈ J.colon X) (k) (z : k ∈ Y.map g) : k * a ∈ W ⊔ I.map g := by
    obtain ⟨k, x, u, y, rfl⟩ := Submodule.mem_sup.1 (h.eqX.ge (mem_sup_right z))
    exact h.eqJ.le (Submodule.mem_sup.2 ⟨a * k, Submodule.mem_colon.1 m k x, _, 𝔲.mul_mem_left a y, by ring⟩)
  obtain ⟨k, y, c⟩ := LeAt.exists_of_not n
  obtain ⟨P, m, le⟩ := exists_minimalPrimes_le (I := J.colon X ⊔ X) (J := W ⊔ D.map g) (sup_le
    (fun a m => Col.of_smooth h.sm bot_le c (kill a m _ (mem_map_of_mem g y))) (le_sup_left.trans (h.eqX.le.trans (sup_le_sup_left (map_mono on) _))))
  refine ⟨P, m.1.1, le_sup_right.trans m.1.2, le, fun k => ?_, fun ⟨s, n, l⟩ => n (m.1.2 (mem_sup_left (Submodule.mem_colon.2 fun a x => h.le_J (l a x))))⟩
  obtain ⟨r, n, e⟩ := exists_mul_mem_of_mem_minimalPrimes m k
  obtain ⟨a, j, b, x, e⟩ := Submodule.mem_sup.1 e
  have := h.sm.apart ap a (by rw [← h.eqX, h.sup_eq h.le_X]; exact mem_sup_span.2 ⟨r, by simpa [← e] using x⟩) (kill a j)
  rw [← h.eqJ, h.sup_eq h.le_J, mem_sup_span] at this
  obtain ⟨s, hs⟩ := this
  refine n (Submodule.mem_sup.2 ⟨s, Submodule.mem_colon.2 fun c x => h.reg _ ?_, r - s, (h.prime.mem_or_mem ?_).resolve_left h.off, by ring⟩)
  · convert J.sub_mem (Submodule.mem_colon.1 j c x) (J.mul_mem_left c hs) using 1
    simp only [smul_eq_mul]; ring
  · convert X.add_mem (h.le hs) x using 1
    linear_combination -e
end

variable [IsNoetherianRing R] [𝔦.IsPrime] {I : Bool → Ideal A} {T W J : Bool → Ideal R} {t : Bool → R}

theorem meet_base (h : ∀ b, Up g 𝔲 (I b) Y (T b) X L' (W b) (J b) (t b)) (u : 𝔲 ≤ 𝔦) (k : ∀ b, LeAt (𝔦.comap g) Y (I b)) {q} (n : q ∉ 𝔦)
    (m : q * L' ∈ T true ⊔ T false ⊔ 𝔲) : Meet 𝔦 X T := by
  have H (b Z) (l : T b ≤ Z) (x : Z ≤ X) (q) (n : q ∉ 𝔦) (m : q * L' ∈ Z ⊔ 𝔲) : LeAt 𝔦 X Z :=
    (h b).lift (K := ⊥) u (by simpa using k b) l x (.trans (.of_le (le_sup_left.trans (h b).ann.le)) (.sup (.of_le (sup_le_sup_right l _))
      ⟨q, n, fun a x => mem_of_dvd _ (mul_dvd_mul_left q (mem_span_singleton.1 x)) m⟩)) (by simp)
  refine ⟨H true _ le_sup_left (sup_le (h _).le_X (h _).le_X) q n m, fun b => ?_⟩
  obtain ⟨k, j, u, m, e⟩ := Submodule.mem_sup.1 ((h b).ann.ge (mem_sup_right (mem_span_singleton_self _)))
  exact ⟨k, (h b).le j, H b _ le_sup_left (sup_le (h _).le_X ((span_singleton_le_iff_mem _).2 ((h b).le j))) 1 ‹𝔦.IsPrime›.one_notMem
    (mul_mem_left _ _ (Submodule.mem_sup.2 ⟨k, mem_sup_right (mem_span_singleton_self _), u, m, e⟩))⟩

theorem meet_step [𝔮.IsPrime] {L' : Bool → R} (h : ∀ b, Up g 𝔲 (I b) Y (T b) X (L' b) (W b) (J b) (t b)) (u : 𝔲 ≤ 𝔮) (k : Meet (𝔮.comap g) Y I) (le : 𝔦 ≤ 𝔮)
    (on : X ≤ 𝔦) (n : ¬ 𝔲 ≤ 𝔦) : Meet 𝔦 X T := by
  have H (b) {K Z} (k : LeAt (𝔮.comap g) Y (I b ⊔ K)) (x : Z ≤ X) (d : K.map g ≤ Z ⊔ 𝔲) : LeAt 𝔦 X (T b ⊔ Z) :=
    (((h b).lift u k (le_sup_of_le_left (h b).le_J) (sup_le (h b).le x) (.of_le (le_sup_of_le_left le_sup_left))
      (d.trans (sup_le_sup_right le_sup_right _))).anti le).trans (.sup_sup ((h b).away on n) (.of_le le_rfl))
  refine ⟨(H true k.sum (h false).le (le_sup_right.trans (h _).eqJ.ge)).trans (.sup_sup (.of_le le_rfl) ((h _).away on n)), fun b => ?_⟩
  obtain ⟨a, y, l⟩ := k.cyc b
  obtain ⟨k, x, u, m, e⟩ := Submodule.mem_sup.1 ((h b).eqX.ge (mem_sup_right (mem_map_of_mem g y)))
  exact ⟨k, x, H b l ((span_singleton_le_iff_mem _).2 x) (map_le_of_le_comap ((span_singleton_le_iff_mem _).2
    (mem_comap.2 (Submodule.mem_sup.2 ⟨k, mem_span_singleton_self _, u, m, e⟩))))⟩
end Up

end ArtinAllFields.EF.Sh.PatchedCrossing
