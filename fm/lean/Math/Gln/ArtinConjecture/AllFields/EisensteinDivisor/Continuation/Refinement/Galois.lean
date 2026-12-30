import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Openness
import Gln.ArtinConjecture.AllFields.GaloisPoints.DiamondRationalFunction
import Gln.ArtinConjecture.AllFields.GaloisPoints.Turn
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {z : Point (Y (n + 1) b S)} {a : S.H}
namespace LevelRefinement

variable (n b) in
def Next (l : S ≤ T) : Prop := Ready (n + 1) b T ∧ ∀ z : Point (Y (n + 1) b S), z.ker = I0 (n + 1) b S → (z.at l).IsSeed

structure Lifts (a : S.H) (a' : T.H) : Prop where
  mem : a' ∈ T.U₀
  old : T.mapH S le_rfl a' = a
  new : ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} a' = T.loc v.1.place τ

variable (z a) in
def Resolves : Prop := BaseChange₃.HoldsAtLargerLevel S fun T l => Next n b l ∧ (∃ a' : T.H, Lifts a a' ∧ Suits (z.at l) a') ∧ ∃ V i k,
  (z.at l).Special V i k ∧ ∀ v ∈ V, Deep v ∧ (z.at l).coranks = n + 1 ∧ (z.at l).pt.Jordan v i ∧ (z.at l).Turns v i k

variable (z a) in
def Refined : Prop := Suits z a ∧
  ∀ y : Point (Y (n + 1) b S), I0 _ b S ≤ y.ker → y.ker ≤ z.ker → expectedDimension (n + 1) S ≤ y.dim + 1 → Resolves y a

variable (h : Ready (n + 1) b S)
include h

theorem suits_of_le (suits : Suits z a) {y : Point (Y (n + 1) b S)} (h0 : I0 _ b S ≤ y.ker) (le : y.ker ≤ z.ker) : Suits y a := by
  have np : Tm.NoPole a y := fun v d => (suits.one v d).imp_right fun s i k ne =>
    (sub_ne_zero.2 fun e => sub_ne_zero.1 (s ne).ne_zero ((RingHom.sub_mem_ker_iff z.f).1 (le ((RingHom.sub_mem_ker_iff y.f).2 e)))).isUnit
  obtain ⟨s, hs, r, H⟩ := Tm.exists_frac h.deep (h0.trans le) suits.one
  refine ⟨suits.mem, np, fun e => suits.ne ?_⟩
  rw [Tm.tripleAt_last h.deep h0 np suits.mem.1] at e
  rw [Tm.tripleAt_last h.deep (h0.trans le) suits.one suits.mem.1]
  exact (mul_eq_zero.1 ((H _ z.f fun _ => Ne.isUnit).trans
    (le ((H _ y.f fun _ c => Ne.isUnit fun x => c (le x)).symm.trans (mul_eq_zero_of_right _ e))))).resolve_left hs

theorem lifts (l : S ≤ T) (hT : T.Full) (mem : a ∈ S.U₀) : ∃ a' : T.H, Lifts a a' := by
  obtain ⟨a', m, old, k, new⟩ := BaseChange₃.exists_unit_level (BaseChange₃.hypU_of_full h.large.toFull) (BaseChange₃.hypU_of_full hT) l mem.1
  refine ⟨a', ⟨m, fun g o => k ▸ mem.2 g ?_⟩, old, new⟩
  have : Fld.Lev.lower l (T.toCl g) = S.toCl g := congrArg S.toCl (Subtype.ext (by simp))
  exact this ▸ (Fld.Lev.lower l).toMonoidHom.isOfFinOrder o

theorem exists_larger_level_next_and (h0 : I0 _ b S ≤ z.ker) {v} (hv : z.pt.Apart v) {P : ∀ T, S ≤ T → Prop}
    (H : BaseChange₃.HoldsAtLargerLevel S fun T _ => ∃ 𝒬 ∈ BaseChange₃.fresh F, ∀ U (l : S ≤ U), T ≤ U → (∀ w ∈ U, w ∉ T → w ∈ 𝒬) → z.IsApartAtNewDeepPrimes U → Ready (n + 1) b U → P U l) :
    BaseChange₃.HoldsAtLargerLevel S fun T l => Next n b l ∧ P T l := by
  obtain ⟨_, q₁, s⟩ := exists_spared h0 hv
  obtain ⟨_, q₂, sd⟩ := h.toSeeded.lasts
  have q := Filter.inter_mem q₁ q₂
  refine H.bind q fun T l x ⟨_, q', K⟩ => (BaseChange₃.exists_level_large T h.large.witness h.large.witnessBar).mono (Filter.inter_mem q q') fun U l' y L => ?_
  have u w (a : w ∈ U) (c : w ∉ S) := (em (w ∈ T)).elim (x w · c) (y w a · |>.1)
  obtain ⟨e, g⟩ := sd U (l.trans l') (u · · · |>.2)
  exact ⟨⟨⟨e, h.std, L⟩, (g · · |>.2)⟩, K U _ l' (y · · · |>.2) (s U (u · · · |>.1)) ⟨e, h.std, L⟩⟩

theorem resolves (su : Suits z a) {V i k} (m : z.Mild V i k) (hV : ∀ v ∈ V, Deep v ∧ z.coranks = n + 1 ∧ z.pt.Jordan v i) : Resolves z a := by
  have turns := (Filter.eventually_all_finset V).2 fun v hv => Point.Mild.play_turns (v := v) (i := i) (k := k) h.toSeeded
    (Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => Finset.card_le_one.1 m.card w hw v hv⟩ ▸ m) (hV v hv).1 (hV v hv).2.1 (hV v hv).2.2
  refine exists_larger_level_next_and h m.le m.exists_apart.choose_spec (BaseChange₃.HoldsAtLargerLevel.mono ((m.play_special h.toOk).and turns) Filter.univ_mem fun _ _ _ H =>
    ⟨_, Filter.univ_mem, fun U l l' _ s r => ⟨?_, V, i, k, (H U l' s).1 l s, fun v hv => ?_⟩⟩)
  swap
  · simp only [Point.coranks, corank_at m.le l r.deep, Point.pt_at, (H U l' s).2 v hv l s, and_true]; exact hV v hv
  obtain ⟨a', L⟩ := lifts h l r.large.toFull su.mem
  have np : Tm.NoPole a' (z.at l) := fun v d => by
    rw [Point.pt_at]
    by_cases c : v.1 ∈ S.primes
    · have := su.one ⟨v, c⟩ d
      rwa [← L.old, Tm.proj_levelNormHom l] at this
    · exact .inr (Tm.sep_of_apart m.le d (s v (by simp [c])).2)
  refine ⟨a', L, L.mem, np, ?_⟩
  rw [Tm.tripleAt_last r.deep ((I0_le_at l).2 m.le) np L.mem.1, Point.pt_at]
  exact (Tm.lastTriple_level l r.deep z.f L.new).trans_ne (by rw [L.old]; exact (Tm.tripleAt_last h.deep m.le su.one su.mem.1).symm.trans_ne su.ne)

theorem eventually_refined (h0 : I0 _ b S ≤ z.ker) (sp : z.pt.Spans) : ∀ᶠ T in big F, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T → Ready (n + 1) b T →
    ∃ a : T.H, Refined (z.at l) a ∧ ∀ v : T.primes, v.1 ∈ S.primes → T.proj v a = 1 := by
  filter_upwards [eventually_hasUnit h.toOk h0 le_rfl (fun _ a c => (c a).elim) sp (.last n), eventually_mild h.base n.succ_pos S] with T u M l s r
  obtain ⟨a, m, one, ne⟩ := u l s
  have su : Suits (z.at l) a := ⟨m, fun v d => (em _).imp (one v) fun c => Tm.sep_of_apart ((I0_le_at l).2 h0) d (s.apart l v.2 (c · |>.elim)), ne⟩
  refine ⟨a, ⟨su, fun y y0 le d => ?_⟩, one⟩
  obtain ⟨i, k, m | ⟨v, d, m, c⟩⟩ := M l z s y y0 le d
  exacts [resolves r (suits_of_le r su y0 le) m (by simp), resolves r (suits_of_le r su y0 le) m (by simpa using ⟨d, c⟩)]

theorem exists_level_refined (le : I0 _ b S ≤ z.ker) (dim : expectedDimension (n + 1) S ≤ z.dim + 1) :
    BaseChange₃.HoldsAtLargerLevel S fun T l => Next n b l ∧ ∃ a : T.H, Refined (z.at l) a := by
  obtain ⟨u, w, -⟩ := GenericPointOpenness.exists_wild (F := F) (J := ∅) (by simp)
  obtain ⟨f, -, g⟩ := h.toClean.general (le p_mem_I0) (by omega)
  exact exists_larger_level_next_and h le (apart_of_indep le (g u w).1) ((later_of_eventually h.deep (eventually_refined h le f.spans)).mono Filter.univ_mem
    fun _ _ _ H => ⟨_, Filter.univ_mem, fun U l l' _ s r => (H.2 U l' r.deep l s r).imp fun _ => And.left⟩)

theorem exists_level_refined_rootClean {α : Root F (n + 1)} (hz : z.ker = (upt _ b S).rootIdeal α ⊔ I0 _ b S) :
    BaseChange₃.HoldsAtLargerLevel S fun T l => Next n b l ∧ RootClean b T α ∧ ∃ a : T.H, Refined (z.at l) a ∧ T.proj ⟨α.v, α.wild.mem T⟩ a = 1 := by
  obtain ⟨u, w, ne⟩ := GenericPointOpenness.exists_wild (J := {α.v}) (by simp)
  obtain ⟨le, -, sp, -, g⟩ := GenericPointOpenness.root_facts h.toClean hz
  exact exists_larger_level_next_and h le (apart_of_indep le (g u w ne)) ((later_of_eventually h.deep (eventually_refined h le sp)).bind Filter.univ_mem fun _ _ _ H =>
    (backports_rootClean_of_isDeep h.base H.1 α).mono Filter.univ_mem fun _ l₁ _ c => let ⟨_, q, K⟩ := c.lasts
      ⟨_, q, fun U l l' x s r => ⟨K U l' x, (H.2 U (l₁.trans l') r.deep l s r).imp fun _ e => ⟨e.1, e.2 _ (α.wild.mem S)⟩⟩⟩)

omit h in
theorem height_comap_le {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
    {I : Ideal A} {P : Ideal B} [P.IsPrime] (le : I.map (algebraMap A B) ≤ P) :
    ((P.under A).map (Ideal.Quotient.mk I)).height ≤ (P.map (Ideal.Quotient.mk (I.map (algebraMap A B)))).height := by
  have l := Ideal.map_le_iff_le_comap.1 le
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  have := Ideal.isPrime_map_quotientMk_of_isPrime l
  have := Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  have : (P.map (Ideal.Quotient.mk (I.map (algebraMap A B)))).LiesOver ((P.under A).map (Ideal.Quotient.mk I)) :=
    ⟨Ideal.ext (Ideal.Quotient.mk_surjective.forall.2 fun _ => (Ideal.mem_quotient_iff_mem l).trans (Ideal.mem_quotient_iff_mem le).symm)⟩
  exact le_self_add.trans (Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown _ _).ge

theorem dim_comap {𝒜 : Base O (n + 1) b S} {y : Point 𝒜.A} (le : 𝒜.AugmentationIdealModP ≤ y.ker)
    (height : (y.ker.map (Ideal.Quotient.mk 𝒜.AugmentationIdealModP)).height ≤ 1) : expectedDimension (n + 1) S ≤ (y.comap 𝒜.ι).dim + 1 := by
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y (n + 1) b S) 𝒜.A := 𝒜.flat
  have := h.toClean.nice.height .univ (z := y.comap 𝒜.ι)
  rw [bot_sup_eq, face_univ, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at this
  have := (this fun _ m => le (Ideal.mem_map_of_mem 𝒜.ι m)).ge.trans (add_le_add ((height_comap_le (I := I0 _ b S) le).trans height) le_rfl)
  norm_cast at this
  omega

theorem seeds_open : ∃ s ∉ I0 (n + 1) b S, ∀ z : Point (Y (n + 1) b S), I0 _ b S ≤ z.ker → s ∉ z.ker → z.IsSeed := by
  exact h.toSeeded.seeds_open

variable {R : Type} [CommRing R] [IsLocalRing R] {f : Y (n + 1) b S →+* R}

theorem suits_of_isUnit (seed : z.IsSeed) (centre : (maximalIdeal R).comap f = z.ker) (mem : a ∈ S.U₀)
    (unit : IsUnit (((upt _ b S).map f).lastTriple S a)) : Suits z a := by
  have np : Tm.NoPole a z := fun v d => .inr (Tm.sep_of_apart seed.le d (seed.apart v v.2))
  obtain ⟨s, hs, r, H⟩ := Tm.exists_frac h.deep seed.le np
  have u y (c : y ∉ z.ker) : IsUnit (f y) := by_contra fun x => c (centre.le x)
  refine ⟨mem, np, fun e => ?_⟩
  rw [Tm.tripleAt_last h.deep seed.le np mem.1] at e
  exact centre.ge ((H _ z.f fun _ => Ne.isUnit).symm.trans (mul_eq_zero_of_right _ e)) (H R f u ▸ (u s hs).mul unit)

theorem exists_lifts {l : S ≤ T} (next : Next n b l) (centre : (maximalIdeal R).comap f = I0 _ b S)
    (cone : f ((upt _ b S).t (Fin.last n)) = 0) (mem : a ∈ S.U₀) :
    ∃ a' : T.H, Lifts a a' ∧ ((upt _ b S).map f).lastTriple T a' = ((upt _ b S).map f).lastTriple S a := by
  exact (lifts h l next.1.large.toFull mem).imp fun _ L => ⟨L, by rw [Tm.lastTriple_level l next.1.deep f L.new, L.old]⟩

theorem exists_fraction (le : I0 _ b S ≤ z.ker) (suits : Suits z a) : ∃ s ∉ z.ker, ∃ r ∉ z.ker,
    (∀ (R : Type) [CommRing R] (f : Y (n + 1) b S →+* R), (∀ y ∉ z.ker, IsUnit (f y)) → f s * ((upt _ b S).map f).lastTriple S a = f r) ∧
    ∀ (α : Root F (n + 1)), S.proj ⟨α.v, α.wild.mem S⟩ a = 1 → ∀ (R : Type) [CommRing R] [IsDomain R] (f : Y (n + 1) b S →+* R),
      RingHom.ker f ≤ z.ker → f ((upt _ b S).t (Fin.last n)) = 0 →
      ∀ d ∈ Der f ∅, (upt _ b S).map d = ((upt _ b S).map f).flagVec α → f s * d r = f r * d s := by
  obtain ⟨s, hs, r, H⟩ := Tm.exists_frac h.deep le suits.one
  refine ⟨s, hs, r, (H _ z.f fun _ => Ne.isUnit).symm.trans_ne (mul_ne_zero hs ((Tm.tripleAt_last h.deep le suits.one suits.mem.1).symm.trans_ne suits.ne)),
    H, fun α e R _ _ f k c d hd m => ?_⟩
  let i := algebraMap R (FractionRing R)
  have inj : Function.Injective i := IsFractionRing.injective _ _
  have (u : FractionRing R) : ∃ g : Y (n + 1) b S →+* DualNumber (FractionRing R), ∀ y, g y = .inl (i (f y)) + .inr (u * i (d y)) :=
    ⟨.mk' ⟨⟨fun y => .inl (i (f y)) + .inr (u * i (d y)), by simp [show d 1 = 0 by simpa using hd.2.1 1 1]⟩, fun x y => by ext <;> simp [hd.2.1]; ring⟩
      fun x y => by ext <;> simp [hd.1, mul_add], fun _ => rfl⟩
  choose g hg using this
  have E u := H _ (g u) fun y x => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa [hg, map_eq_zero_iff i inj] using fun e => x (k e))
  have dt j : d ((upt _ b S).t j) = 0 := congr(($m).t j)
  have dy x j l : d (((upt _ b S).x x).y j l) = 0 := congr((($m).x x).y j l)
  have de x j : d (((upt _ b S).x x).e j) = 0 := congr((($m).x x).e j)
  have dk u (ne : u ≠ α.v) j l : d ((upt _ b S).k u j l) = 0 := by simpa [GPt.flagVec, ne] using congr(($m).k u j l)
  have : g 0 s * g 1 r = g 0 r * g 1 s := by
    rw [← E, ← E, Tm.lastTriple_flag (f := g 0) (g := g 1) (by simp [hg, c]) α.wild e (by funext; simp [hg, dt])
      (by ext : 3 <;> simp [hg, dy, de]) fun u ne => by ext : 1; simp [hg, dk u ne]]
    ring
  exact inj (by simpa [hg] using congrArg TrivSqZeroExt.snd this)

end LevelRefinement
end ArtinAllFields.EisensteinContinuation₃
