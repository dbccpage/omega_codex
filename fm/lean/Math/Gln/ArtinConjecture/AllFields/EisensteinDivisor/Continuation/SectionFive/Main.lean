import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.LastStep
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Refinement.Galois
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Family
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Conormal
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

namespace ContinuationLifting
variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (H : Imports F Th n) (Γ : GenericLocalData Th 𝒜) {V : Finset F.Prime} {i : Fin (n + 2)}
  (sp : (z.comap 𝒜.ι).Special V i j.succ) {a : S.H} (suits : Suits (z.comap 𝒜.ι) a)

theorem exists_aux {ι : Type} [Fintype ι] {P : ι → F.Lev → Prop} (h : ∀ y, BaseChange₃.HoldsAtLargerLevel S fun T _ => Ready n b T ∧ P y T) {𝒬}
    (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) : ∃ Q : Finset F.Prime, F.prime ⁻¹' Q ⊆ 𝒬 ∧ ∀ y, ∃ T ∈ auxiliaryLevels n b S Q, P y T := by
  choose T le new ready done using fun y => h y 𝒬 h𝒬
  refine ⟨Finset.univ.biUnion fun y => (T y).primes \ S.primes, fun x h => ?_, fun y => ⟨T y, ⟨le y, fun v hv => ?_, ready y⟩, done y⟩⟩
  · obtain ⟨y, -, h⟩ := Finset.mem_biUnion.1 h
    simp only [Finset.mem_sdiff, Fld.Lev.prime_mem_primes] at h
    exact new y x h.1 h.2
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    exact or_iff_not_imp_left.2 fun k => ⟨y, Finset.mem_univ y, hv, k⟩

theorem lifts_self (h : a ∈ S.U₀) : LevelRefinement.Lifts a a := ⟨h, by rw [S.levelNormHom_self]; rfl, fun v h => (h (S.mem_primes.1 v.2)).elim⟩

section
variable (𝒱 : View (Th := Th) T j 𝒜 z.ker) {g : Γ.C →+* 𝒱.C} (hg : g.comp Γ.c = 𝒱.c.comp 𝒱.f) {y : Ideal 𝒱.W}

variable (a g y) in
def Done (T' : F.Lev) : Prop :=
  ∀ Q, T' ∈ auxiliaryLevels (n + 1) b S Q → ∀ m f₀, Γ.Order Q m (Γ.u a ^ m * f₀) → RegAt 𝒱.c (𝒱.𝔱.map 𝒱.c) y (g (Γ.j f₀))

theorem prime_image [y.IsPrime] (le : 𝒱.𝔱 ≤ y) : (𝒱.image y).IsPrime :=
  (Ideal.isPrime_map_quotientMk_of_isPrime (le_sup_right.trans le)).comap _

theorem mem_image (le : 𝒱.𝔱 ≤ y) {x w} (e : Ideal.Quotient.mk _ w = 𝒱.ω x) : x ∈ 𝒱.image y ↔ w ∈ y := by
  rw [View.image, Ideal.mem_comap, ← e, Ideal.mem_quotient_iff_mem (le_sup_right.trans le)]

theorem le_max [y.IsPrime] (le : 𝒱.𝔱 ≤ y) : (𝒱.image y).comap 𝒱.σ.π ≤ maximalIdeal _ :=
  le_maximalIdeal ((prime_image 𝒱 le).comap _).ne_top

include H

theorem 𝔢_le (le : 𝒱.𝔱 ≤ y) : 𝒱.e.𝔢 ≤ 𝒱.image y := (𝒱.𝔢_le H).1.trans (Ideal.comap_mono (Ideal.map_mono le))

theorem J_le (le : 𝒱.𝔱 ≤ y) : 𝒱.σ.eis.J ≤ 𝒱.image y :=
  .trans (by simp [Eis.J, Ideal.span_le, Set.subset_def, Spot.Seed.𝔢, 𝒱.σ.p_eq, map_L H.one 𝒱.e]) (𝔢_le H 𝒱 le)

include sp suits hg

theorem done_free (next : LevelRefinement.Next n b 𝒱.le) (spared : (z.comap 𝒜.ι).IsApartAtNewDeepPrimes T) {a₁ : T.H} (lifts : LevelRefinement.Lifts a a₁)
    (kum : T.kummerClass a₁ = S.kummerClass a) : ∃ a₀, IsUnit (𝒱.e.ψ (𝒱.σ.eis.dL a₀)) ∧ ∀ y, Div 𝒱.𝔱 y → 𝒱.σ.NoDeep (𝒱.image y) →
      (∃ x : Point 𝒱.σ.Λ, 𝒱.image y = x.ker ∧ 𝒱.fam.VersalAt T x ∅ ∧ 𝒱.fam.corank x ≤ 2) ∨
        𝒱.σ.eis.Good (𝒱.image y) ∧ 𝒱.σ.eis.dL a₀ ∉ 𝒱.image y → Done Γ a 𝒱 g y T := by
  have good := 𝒱.e.good H.one
  obtain ⟨a', a₀, lifts, unit, early, last⟩ : ∃ (a' : T.H) (a₀ : T.U₀), LevelRefinement.Lifts a a' ∧ IsUnit (𝒱.e.ψ (𝒱.σ.eis.dL a₀)) ∧
      (j ≠ Fin.last n → T.IsChartUnit 𝒱.σ.δ.centre (Fin.last n).succ a') ∧
      (j = Fin.last n → a' = a₀ ∧ ∃ w : 𝒱.Wˣ, (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a₀ = 𝒱.c w) := by
    rcases eq_or_ne j (Fin.last n) with rfl | ne
    · obtain ⟨a', l, e⟩ := LevelRefinement.exists_lifts 𝒱.ready next (comap_I0 𝒱) ((congrArg 𝒱.c (t_last 𝒱)).trans (map_zero _)) suits.mem
      obtain ⟨s, hs, r, hr, fr, -⟩ := LevelRefinement.exists_fraction 𝒱.ready sp.le suits
      have u (x) (h : x ∉ (z.comap 𝒜.ι).ker) : IsUnit (𝒱.f (𝒜.ι x)) := of_not_not fun k => h (𝒱.centre.le k)
      have fr := fr _ ((𝒱.c.comp 𝒱.f).comp 𝒜.ι) fun x h => (u x h).map 𝒱.c
      have hw : (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a' = 𝒱.c ((u s hs).unit⁻¹ * (u r hr).unit : 𝒱.Wˣ) := by
        refine ((u s hs).map 𝒱.c).mul_left_cancel ?_
        rw [← e] at fr
        rw [← map_mul, Units.val_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]; exact fr
      exact ⟨a', ⟨a', l.mem⟩, l, isUnit_derivative_L 𝒱 H hw, fun h => (h rfl).elim, fun _ => ⟨rfl, _, hw⟩⟩
    · obtain ⟨a₀, m, h⟩ := 𝒱.e.sheet.on.near.seed.exists_isT 𝒱.σ.large j.succ
      exact ⟨a₁, ⟨a₀, m⟩, lifts, (𝒱.e.isUnit_iff H.one _).2 h,
        fun _ => isT ne.symm lifts.mem.1 (kum ▸ dzeta_notMem 𝒱 H sp spared suits ne), fun h => (ne h).elim⟩
  refine ⟨a₀, unit, fun y ⟨pr, le, _⟩ free kind Q hQ m f₀ ord => ?_⟩
  obtain ⟨f, adm, e⟩ := 𝒱.exists_adm H Γ hg hQ suits lifts.mem.1 lifts.old lifts.new ord
  rw [← e]
  obtain ⟨γ, one, lead⟩ := 𝒱.e.exists_ratio H.one unit
  obtain ⟨γ', triple⟩ := 𝒱.fam.exists_triple (ψ := 𝒱.e.ψ) (by simp [Eis.plus, Ideal.span_le, Set.subset_def, map_L H.one 𝒱.e]) good
  replace kind := kind.imp_left (b := 𝒱.σ.eis.Positive (𝒱.image y) 𝒱.e.ψ γ' ∧ 𝒱.σ.eis.Iso (𝒱.image y) 𝒱.e.ψ (𝒱.e.ρ ∘ γ) γ')
    fun ⟨x, e, versal, corank⟩ => by
      have pos := triple.positive good (e ▸ J_le H 𝒱 le) versal corank
      exact e ▸ ⟨pos, 𝒱.fam.iso H 𝒱.e (e ▸ 𝔢_le H 𝒱 le) (e ▸ free) corank pos.nodal ⟨unit, lead⟩ triple⟩
  have site := 𝒱.e.site H.one (kind.imp (·.1.nodal) (·.1)) (𝔢_le H 𝒱 le)
  obtain ⟨r, ⟨ι⟩⟩ := Finite.exists_equiv_fin (Set.Ioi j)
  choose t ht top using show ∀ k : Set.Ioi j, ∃ t, T.IsChartUnit 𝒱.σ.δ.centre k.1.succ t ∧ (k = Fin.last n → t = a') by
    rintro ⟨k, lt : j < k⟩
    rcases eq_or_ne k (Fin.last n) with rfl | ne
    exacts [⟨a', early lt.ne, fun _ => rfl⟩, (exists_isT 𝒱.σ lt.ne').imp fun _ h => ⟨h, fun e => (ne e).elim⟩]
  obtain ⟨G, Gπ, Gρ, Gt, Gw, -, Gγ, G𝔪, -, fn⟩ := 𝒱.e.exists_germ H.one (H.moves.good _) site unit lead ι.symm (t ∘ ι.symm) fun _ => ht _
  have law := G.isLaw
  rw [Gρ, Gγ] at law
  rcases j.le_last.eq_or_lt with rfl | lt
  · obtain ⟨rfl, w, hw⟩ := last rfl
    have sec := Eis.Germ.IsFun.sec (G := G) (F := f) (m := m) (by rw [Gt]; exact fn _ adm)
    rw [Gρ, Gγ] at sec
    rcases kind with ⟨pos, iso⟩ | ⟨good, ne⟩
    · refine reg_of_form 𝒱 (reg_of_close 𝒱 H hw le free one triple (iso.close site law pos)) fun k => ?_
      obtain ⟨k', h⟩ := iso.ample site law pos m k
      have h := h 1 (𝒱.e.ρ f) site.prime.not_dvd_one
      simp only [one_mul] at h
      obtain ⟨s, hs, Q, -, d⟩ := h (sec k')
      exact ⟨s, hs, Q, d⟩
    · refine reg_of_form 𝒱 (γ := Empty.elim) (·.elim) fun k => ?_
      obtain ⟨s, hs, r, d⟩ := sec k _ le_rfl good a₀ ne
      exact ⟨s, hs, .C r, by simpa [one] using d⟩
  · have fn : G.IsFun f := .of_pow_mul (ι ⟨_, lt⟩) m (by
      rw [Gw, Function.comp, ι.symm_apply_apply, top _ rfl]; exact fn _ adm)
    refine 𝒱.reg_of_regAt H le free ?_
    rw [← G𝔪, ← Gπ]
    exact kind.elim (fun h => fn.regAt (by rw [Gρ, Gγ]; exact h.2.ample site law h.1)) fun h => fn _ le_rfl h.1
end

variable (𝒱 : View (Th := Th) S j 𝒜 z.ker) {g : Γ.C →+* 𝒱.C} (hg : g.comp Γ.c = 𝒱.c.comp 𝒱.f) {y : Ideal 𝒱.W}
include H sp suits hg

theorem done_open : ∃ w ∉ 𝒜.AugmentationIdealModP.map 𝒱.f, ∀ y, Div 𝒱.𝔱 y → w ∉ y → Done Γ a 𝒱 g y S := by
  obtain ⟨a₀, unit, h⟩ := done_free H Γ sp suits 𝒱 hg ⟨𝒱.ready, fun z h => by rw [at_self]; exact 𝒱.ready.seed z h⟩
    (by simp [Point.IsApartAtNewDeepPrimes]) (lifts_self suits.mem) rfl
  obtain ⟨a₁, a₂, indep⟩ := (𝒱.e.good H.one).indep
  choose c hc ne using fun x : S.primes × Set.Iio j.succ => SetLike.not_le_iff_exists.1 (not_coll_seed (v := x.1) 𝒱.e x.2.2)
  let M := ((maximalIdeal 𝒱.e.D).comap 𝒱.e.ψ).primeCompl
  have m := M.mul_mem (M.mul_mem indep (y := 𝒱.σ.eis.dL a₀) (not_not.2 unit)) (M.prod_mem (t := .univ) (f := 𝒱.σ.π ∘ c) fun x _ => ne x)
  generalize hx : _ * 𝒱.σ.eis.dL a₀ * _ = x at m
  obtain ⟨w, e⟩ := Ideal.Quotient.mk_surjective (𝒱.ω x)
  refine ⟨w, by rw [← mem_image 𝒱 (𝔱_le 𝒱) e, (𝒱.𝔢_le H).2.2]; exact m, fun y d k => ?_⟩
  have := d.prime
  have pr := prime_image 𝒱 d.le
  rw [← mem_image 𝒱 d.le e, ← hx, pr.mul_mem_iff_mem_or_mem, pr.mul_mem_iff_mem_or_mem, pr.prod_mem_iff, not_or, not_or] at k
  exact h y d (fun v _ i lt l => k.2 ⟨(v, ⟨i, lt⟩), Finset.mem_univ _, l (hc (v, ⟨i, lt⟩))⟩) (.inr ⟨⟨pr, J_le H 𝒱 d.le, a₁, a₂, k.1.1⟩, k.1.2⟩)

theorem exists_level_of_no_collision (deep : ∀ v ∈ V, Deep v ∧ (z.comap 𝒜.ι).coranks = n + 1) (d : Div 𝒱.𝔱 y) (off : ¬ y ≤ 𝒜.AugmentationIdealModP.map 𝒱.f)
    (free : ∀ v, ∀ i < j.succ, ¬ 𝒱.σ.coll v i ≤ (𝒱.image y).comap 𝒱.σ.π) :
    BaseChange₃.HoldsAtLargerLevel S fun T _ => Ready (n + 1) b T ∧ Done Γ a 𝒱 g y T := by
  intro 𝒬 h𝒬
  have := d.prime
  have := prime_image 𝒱 d.le
  obtain ⟨x, _, e⟩ : ∃ x : Point 𝒱.σ.Λ, IsAlgClosed x.k ∧ 𝒱.image y = x.ker :=
    ⟨⟨(algebraMap _ (AlgebraicClosure (𝒱.image y).ResidueField)).comp (algebraMap _ (𝒱.image y).ResidueField)⟩,
      AlgebraicClosure.isAlgClosed _, ((RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans (Ideal.ker_algebraMap_residueField _)).symm⟩
  have hp : (p : 𝒱.σ.Λ) ∈ x.ker := e.le (𝔢_le H 𝒱 d.le (by simp [Spot.Seed.𝔢]))
  have wild : Wild (F.prime E.v) := mem_wildLev.1 ((wildLev F).prime_mem_primes.2 ((wildLev F).isLevel.2 E.v_mem))
  obtain ⟨𝒬₁, h₁, spared⟩ := exists_spared sp.le (sp.apart _ (wild.mem S) fun h => (deep _ h).1.not_wild wild)
  obtain ⟨𝒬₂, h₂, next⟩ := 𝒱.ready.lasts
  obtain ⟨T, le, new, hT, large, sep, versal⟩ := 𝒱.fam.exists_larger_level_versalAt H hp (fun i h => off (le_of_t_mem 𝒱 d i
    (𝒱.t_mem_of_image sp d.le i (e.ge h))))
    (e ▸ free) _ (Filter.inter_mem h𝒬 (Filter.inter_mem h₁ h₂))
  have spared := spared T fun w a b => (new w a b).2.1
  have next := next T le (fun w a b => (new w a b).2.2) large
  refine ⟨T, le, fun w a b => (new w a b).1, next.1, ?_⟩
  obtain ⟨σ', e', ⟨U⟩⟩ := 𝒱.e.exists_up H le hT large sep
  obtain ⟨fam', -, -, -, -, up⟩ := 𝒱.fam.exists_up H U
  obtain ⟨_, -, h⟩ := done_free H Γ sp suits (𝒱.up H U fam') hg ⟨next.1, fun z h => (next.2 z h).2⟩ spared
    ⟨(U.unit ⟨a, suits.mem⟩).2, (U.unit_compatible _).1, U.unit_new _⟩ (U.unit_compatible _).2
  refine h y d (fun v _ i lt l => ?_) (.inl ⟨x.comap U.onΛ, congrArg (Ideal.comap U.onΛ) e, (up x hp).2 _ versal,
    (up x hp).1.le.trans (𝒱.corank_le H (V := V) (i := i) (by rwa [at_self]) (fun v h _ => (deep v h).2) x hp)⟩)
  by_cases hv : v.1 ∈ S.primes
  · exact free _ i lt (coll_up U hv l)
  · exact lt.ne (eq_of_apart sp.le (spared v (Finset.mem_sdiff.2 ⟨v.2, hv⟩)).2
      (χ_eq (𝒱.up H U fam') H sp.le (l.trans (le_max (𝒱.up H U fam') d.le))))

theorem done_coll (kind : ∀ v ∈ V, Deep v ∧ (z.comap 𝒜.ι).coranks = n + 1 ∧ (z.comap 𝒜.ι).pt.Jordan v i ∧ (z.comap 𝒜.ι).Turns v i j.succ)
    (d : Div 𝒱.𝔱 y) {v l} (lt : l < j.succ) (coll : 𝒱.σ.coll v l ≤ (𝒱.image y).comap 𝒱.σ.π) : Done Γ a 𝒱 g y S := by
  intro Q hQ m f₀ ord k
  have := d.prime
  have eq := χ_eq 𝒱 H sp.le (coll.trans (le_max 𝒱 d.le))
  obtain ⟨rfl, rfl⟩ := mild_only sp.toMild v.2 lt.ne eq
  obtain ⟨deep, -, jordan, turns⟩ := kind v (Finset.mem_singleton_self _)
  obtain ⟨s, sp2⟩ := 𝒱.exists_sp2_of_collision H (by rwa [at_self]) eq
  obtain ⟨Y, cross, unit⟩ := 𝒱.crossing H deep sp turns jordan d.le d.height coll
  have one := (suits.one v deep).resolve_right fun h => (h lt.ne).ne_zero (sub_eq_zero.2 (eq _ (frob_mem _)))
  have lifts := lifts_self suits.mem
  obtain ⟨f, adm, e⟩ := 𝒱.exists_adm H Γ hg hQ suits lifts.mem.1 lifts.old lifts.new ord
  obtain ⟨t, ht, r, h⟩ := H.moves.deep 𝒱.e v l s sp2 deep _ Y cross (𝔢_le H 𝒱 d.le) ⟨a, suits.mem⟩ one
    (dzeta_notMem 𝒱 H sp (by simp [Point.IsApartAtNewDeepPrimes]) suits) (fun h => unit _ one (by rw [h]; exact suits.ne)) m f adm k
  obtain ⟨t', et, mt⟩ := 𝒱.exists_hom_inv H sp2 t.2
  obtain ⟨r', er, -⟩ := 𝒱.exists_hom_inv H sp2 r.2
  refine ⟨t', fun h => ht ((mem_image 𝒱 d.le mt).2 h), r', Ideal.pow_right_mono (𝒱.𝔢_le H).2.1 k ?_⟩
  rw [← e, et, er, ← map_mul, ← map_sub, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

end ContinuationLifting

open ContinuationLifting in
theorem GenericLocalData.special (H : Imports F Th n) {𝒜 : Base O (n + 1) b S} (Γ : GenericLocalData Th 𝒜) {z : Point 𝒜.A} {V i k}
    (sp : (z.comap 𝒜.ι).Special V i k) (kind : ∀ v ∈ V, Deep v ∧ (z.comap 𝒜.ι).coranks = n + 1 ∧ (z.comap 𝒜.ι).pt.Jordan v i ∧ (z.comap 𝒜.ι).Turns v i k)
    {a : S.H} (suits : Suits (z.comap 𝒜.ι) a) {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) : Γ.With a 𝒬 (Γ.Reg z.ker) := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt sp.lt)
  obtain ⟨𝒱⟩ := nonempty_view H Γ.ready sp (.inl fun v h => (kind v h).1)
  obtain ⟨g, -, hg⟩ := 𝒱.exists_isLocalHom_comp_c_eq H Γ
  obtain ⟨w, hw, gen⟩ := done_open H Γ sp suits 𝒱 hg
  have := prime_𝔱 𝒱
  have : Fintype {y | ContinuationLifting.Div 𝒱.𝔱 y ∧ w ∈ y} := ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (𝒱.𝔱 ⊔ .span {w})).subset
    fun y h => ContinuationLifting.Div.minimal (And.left h) (fun k => hw (𝔱_le 𝒱 k)) (And.right h)).fintype
  have key (y : {y | ContinuationLifting.Div 𝒱.𝔱 y ∧ w ∈ y}) : BaseChange₃.HoldsAtLargerLevel S fun T _ => Ready (n + 1) b T ∧ Done Γ a 𝒱 g y T := by
    by_cases! h : ∃ v, ∃ l < j.succ, 𝒱.σ.coll v l ≤ (𝒱.image y).comap 𝒱.σ.π
    · obtain ⟨v, l, lt, coll⟩ := h
      exact .of_self ⟨Γ.ready, done_coll H Γ sp suits 𝒱 hg kind y.2.1 lt coll⟩
    · exact exists_level_of_no_collision H Γ sp suits 𝒱 hg (fun v h => (kind v h).imp_right And.left) y.2.1 (fun l => hw (l y.2.2)) h
  obtain ⟨Q, sub, hQ⟩ := ContinuationLifting.exists_aux key h𝒬
  refine ⟨Q, sub, fun m f₀ ord => ?_⟩
  refine (ContinuationLifting.exists_eq 𝒱 (x := g (Γ.j f₀)) fun y d => ?_).elim fun _ e => 𝒱.descend H Γ hg e.symm
  by_cases h : w ∈ y
  · obtain ⟨T, hT, done⟩ := hQ ⟨y, d, h⟩
    exact done Q hT m f₀ ord
  · exact gen y d h Q ⟨le_rfl, Finset.subset_union_left, Γ.ready⟩ m f₀ ord

end ArtinAllFields.EisensteinContinuation₃
