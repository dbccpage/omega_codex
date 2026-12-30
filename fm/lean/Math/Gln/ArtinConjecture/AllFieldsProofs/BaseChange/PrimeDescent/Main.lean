import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.PrimeDescent.FullLevels
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.DeterminantalIdealHeight
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S T V : F.Lev} {A : Set (Place p)}

theorem q_mem {I : Ideal T.Λ} (hp : (p : T.Λ) ∈ I) : (F.q : T.Λ) ∈ I := by
  obtain ⟨m, m0, e⟩ := F.q_spec
  rw [e, Nat.cast_pow]
  exact I.pow_mem_of_mem hp m m0

theorem down_zeta (h : T ≤ V) (hV : V.IsDeep) :
    ∃ u : (T.Λ)ˣ, down h V.zeta = (∏ v : New T V, (of ℤ_[p] (T.toCl (Gal.frob v.1)) - 1)) * u * T.zeta := by
  obtain ⟨u, hu⟩ := (adds h hV).euler.symm
  exact ⟨u, hu.symm.trans (mul_right_comm _ _ _)⟩

theorem dash_zeta_eq_zetaPrime (S : F.Lev) : LinkLocus.dash S S.zeta = S.zeta' := rfl

theorem down_zeta' (h : T ≤ V) {a : T.Λ} (e : down h V.zeta = a * T.zeta) :
    down h V.zeta' = LinkLocus.dash T a * T.zeta + (a + F.q * LinkLocus.dash T a) * T.zeta' := by
  rw [← dash_zeta_eq_zetaPrime, LinkLocus.down_derivative₂, e, LinkLocus.derivative_mul₂, dash_zeta_eq_zetaPrime]

theorem collides_of_frob (hV : V.IsDeep) (v : New T V) {I : Ideal T.Λ}
    (hI : of ℤ_[p] (T.toCl (Gal.frob v.1)) - 1 ∈ I) : T.Collides I v.1.place := fun g hg => by
  have := (augIdeal_le (s := {T.toCl (Gal.frob v.1)})).2 (by simpa using hI)
  rw [← augIdeal_topologicalClosure] at this
  set H := (Subgroup.closure {T.toCl (Gal.frob v.1)}).topologicalClosure
  have c : IsClosed (H : Set T.LevelClassGroup) := isClosed_closure
  refine augIdeal_le.1 this _ ?_
  obtain ⟨y, hy, e⟩ := (deep_new hV v).marked.toIsOver.D_le (H := (H.comap T.toCl.toMonoidHom).map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ (c.preimage T.toCl.continuous))
    ⟨Gal.tau v.1, (show T.toCl (Gal.tau v.1) ∈ H by rw [toCl_tau hV v]; exact one_mem _), rfl⟩
    ⟨Gal.frob v.1, subset_closure (Subgroup.subset_closure rfl), rfl⟩ ⟨hg, g.2⟩
  exact (Subtype.ext e : y = g) ▸ hy

theorem frob_notMem (hV : V.IsDeep) {I : Ideal T.Λ} (hs : Spares T V I) (v : New T V) :
    of ℤ_[p] (T.toCl (Gal.frob v.1)) - 1 ∉ I := fun a =>
  hs _ (V.mem_primes.1 v.2.1) (fun b => v.2.2 (T.mem_primes.2 b)) (collides_of_frob hV v a)

theorem zeta'_up (h : T ≤ V) (hV : V.IsDeep) {I : Ideal T.Λ} (hz : T.zeta ∈ I) (hz' : T.zeta' ∈ I) :
    V.zeta' ∈ I.comap (down h) := by
  obtain ⟨u, e⟩ := down_zeta h hV
  rw [Ideal.mem_comap, down_zeta' h e]
  exact I.add_mem (I.mul_mem_left _ hz) (I.mul_mem_left _ hz')

theorem zeta'_down (h : T ≤ V) (hV : V.IsDeep) {I : Ideal T.Λ} [hI : I.IsPrime] (hs : Spares T V I) (hp : (p : T.Λ) ∈ I)
    (hz : T.zeta ∈ I) (hz' : V.zeta' ∈ I.comap (down h)) : T.zeta' ∈ I := by
  obtain ⟨u, e⟩ := down_zeta h hV
  rw [Ideal.mem_comap, down_zeta' h e, I.add_mem_iff_right (I.mul_mem_left _ hz)] at hz'
  refine (hI.mem_or_mem hz').resolve_left fun a => ?_
  rw [I.add_mem_iff_left (I.mul_mem_right _ (q_mem hp))] at a
  rcases hI.mem_or_mem a with a | a
  · obtain ⟨v, -, a⟩ := hI.prod_mem_iff.1 a
    exact frob_notMem hV hs v a
  · exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ a u.isUnit)

theorem continuous_toZMod' : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) :=
  ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
    fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm, PadicInt.norm_lt_one_iff_dvd] at hy
      obtain ⟨z, hz⟩ := hy
      exact sub_eq_zero.1 (by rw [← map_sub, hz, map_mul, map_natCast, ZMod.natCast_self, zero_mul])⟩).continuous

theorem bar_mem' {η : F.G → ℤ_[p]} (h : η ∈ T.homs ℤ_[p]) : bar η ∈ T.homs (ZMod p) :=
  ⟨by simp [bar, h.1], fun g hg => by simp [bar, h.2 g hg]⟩

def key (T : F.Lev) (g : F.G) : T.homs ℤ_[p] → ZMod p := fun η => bar η.1 g

def vecs (T : F.Lev) (k : T.homs ℤ_[p] → ZMod p) : Set (Fin 3 → T.Λ) :=
  Set.range (fun η : T.homs ℤ_[p] => ![T.zetaMul η.1, T.zetaMul (F.dε * η.1), ((k η).val : T.Λ)]) ∪
    {x | k = 0 ∧ x = ![0, 0, 1]}

theorem algebraMap_sub_val_mem {I : Ideal T.Λ} (hp : (p : T.Λ) ∈ I) (x : ℤ_[p]) :
    algebraMap ℤ_[p] T.Λ x - ((PadicInt.toZMod x).val : T.Λ) ∈ I := by
  obtain ⟨y, hy⟩ := Lev.Sd.p_dvd (a := x - ((PadicInt.toZMod x).val : ℤ_[p])) (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
  have := congrArg (algebraMap ℤ_[p] T.Λ) hy
  simp only [map_sub, map_natCast, map_mul] at this
  exact this ▸ I.mul_mem_right _ hp

theorem smooth_iff {I : Ideal T.Λ} [hI : I.IsPrime] (hp : (p : T.Λ) ∈ I) (g : F.G) :
    (∀ a b c : T.Λ, (∀ η ∈ T.homs ℤ_[p], a * T.zetaMul η + b * T.zetaMul (F.dε * η) + c * algebraMap ℤ_[p] T.Λ (η g) ∈ I) →
      a ∈ I ∧ b ∈ I) ↔ ¬ detIdeal (vecs T (key T g)) ≤ I := by
  rw [detIdeal_le_iff, not_not]
  have d (η : T.homs ℤ_[p]) (c : T.Λ) : c * algebraMap ℤ_[p] T.Λ (η.1 g) - c * ((key T g η).val : T.Λ) ∈ I := by
    rw [← mul_sub]; exact I.mul_mem_left _ (algebraMap_sub_val_mem hp _)
  constructor
  · intro sm L hL
    have h3 : ∀ η : T.homs ℤ_[p], L 0 * T.zetaMul η.1 + L 1 * T.zetaMul (F.dε * η.1) + L 2 * ((key T g η).val : T.Λ) ∈ I :=
      fun η => by simpa [dotProduct, Fin.sum_univ_three] using hL _ (.inl ⟨η, rfl⟩)
    obtain ⟨a, b⟩ := sm (L 0) (L 1) (L 2) fun η hη => by
      convert I.add_mem (h3 ⟨η, hη⟩) (d ⟨η, hη⟩ (L 2)) using 1; ring
    have c : L 2 ∈ I := by
      by_cases k0 : key T g = 0
      · simpa [dotProduct, Fin.sum_univ_three] using hL _ (.inr ⟨k0, rfl⟩)
      · obtain ⟨η, hη⟩ := Function.ne_iff.1 k0
        have hu : IsUnit ((((key T g η).val : ℕ)) : T.Λ) := by
          have : IsUnit (((key T g η).val : ℤ_[p])) := PadicInt.isUnit_iff.2 (by
            by_contra ne
            have lt := lt_of_le_of_ne (PadicInt.norm_le_one _) ne
            rw [PadicInt.norm_lt_one_iff_dvd] at lt
            obtain ⟨y, hy⟩ := lt
            exact hη (by simpa using congrArg PadicInt.toZMod hy))
          have := this.map (algebraMap ℤ_[p] T.Λ)
          rwa [map_natCast] at this
        have := (I.add_mem_iff_right (I.add_mem (I.mul_mem_right _ a) (I.mul_mem_right _ b))).1 (h3 η)
        exact (hI.mem_or_mem this).resolve_right fun x => hI.ne_top (Ideal.eq_top_of_isUnit_mem _ x hu)
    intro i; fin_cases i
    exacts [a, b, c]
  · intro sp a b c h
    by_cases k0 : key T g = 0
    · have := sp ![a, b, 0] ?_
      · exact ⟨this 0, this 1⟩
      rintro x (⟨η, rfl⟩ | ⟨-, rfl⟩)
      · have e : c * algebraMap ℤ_[p] T.Λ (η.1 g) ∈ I := by simpa [k0] using d η c
        simpa [dotProduct, Fin.sum_univ_three] using (I.add_mem_iff_left e).1 (h η.1 η.2)
      · simp [dotProduct, Fin.sum_univ_three]
    · have := sp ![a, b, c] ?_
      · exact ⟨this 0, this 1⟩
      rintro x (⟨η, rfl⟩ | ⟨a', -⟩)
      · have := I.sub_mem (h η.1 η.2) (d η c)
        simpa [dotProduct, Fin.sum_univ_three, add_sub_assoc] using this
      · exact absurd a' k0

theorem isLink_iff_key {I : Ideal T.Λ} (hI : T.IsZero I) (hz' : T.zeta' ∈ I) :
    T.IsLink I ↔ ∀ g, ¬ detIdeal (vecs T (key T g)) ≤ I := by
  have := hI.prime
  refine ⟨fun h g => (smooth_iff hI.p_mem g).1 fun a b c => h.smooth a b c g,
    fun h => { toIsZero := hI, zeta'_mem := hz', smooth := fun a b c g => (smooth_iff hI.p_mem g).2 (h g) a b c }⟩

theorem finite_key (T : F.Lev) : (Set.range (key T)).Finite := by
  classical
  obtain ⟨s, hs⟩ := Cl.fg (p := p) (K := F.K) T.isLevel.1
  let ψ : T.LevelClassGroup → T.homs ℤ_[p] → ZMod p := fun c => key T (T.out c)
  have e : ∀ g, key T g = ψ (T.toCl g) := fun g => funext fun η => by
    obtain ⟨f, hf⟩ := T.mem_homs_iff.1 η.2
    simp [ψ, key, bar, hf]
  have ψc : Continuous ψ := continuous_pi fun η =>
    continuous_toZMod'.comp (Lev.isFn_of_mem η.2).continuous
  let φ : T.LevelClassGroup →* Multiplicative (T.homs ℤ_[p] → ZMod p) := .mk' (fun c => .ofAdd (ψ c)) fun c c' => by
    rw [← ofAdd_add]; congr 1
    conv_lhs => rw [← T.toCl_out c, ← T.toCl_out c', ← map_mul, ← e]
    exact funext fun η => by simp [ψ, key, bar, η.2.1]
  set W := Submodule.span (ZMod p) (ψ '' (s : Set T.LevelClassGroup))
  have : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ (s.finite_toSet.image _)
  have fW : (W : Set (T.homs ℤ_[p] → ZMod p)).Finite := by
    have : Finite W := Module.finite_of_finite (ZMod p)
    exact Set.toFinite _
  refine fW.subset ?_
  rintro _ ⟨g, rfl⟩
  rw [e]
  have sub : (Subgroup.closure (s : Set T.LevelClassGroup) : Set T.LevelClassGroup) ⊆ ψ ⁻¹' W := by
    have := (Subgroup.closure_le (K := (AddSubgroup.toSubgroup W.toAddSubgroup).comap φ)).2
      (fun c (hc : c ∈ (s : Set T.LevelClassGroup)) => (Submodule.subset_span ⟨c, hc, rfl⟩ : ψ c ∈ W))
    exact fun c hc => this hc
  exact (closure_minimal sub (fW.isClosed.preimage ψc)) (by rw [← Subgroup.topologicalClosure_coe, hs]; exact Subgroup.mem_top _)

abbrev top (𝔭 : Ideal (Gal.wildLev F).Λ) (T : F.Lev) : Ideal T.Λ := 𝔭.comap (down (Gal.wildLev_le T))

theorem top_comap (𝔭 : Ideal (Gal.wildLev F).Λ) (h : T ≤ V) : (top 𝔭 T).comap (down h) = top 𝔭 V := by
  rw [top, top, Ideal.comap_comap, down_down]

structure Ok (𝔭 : Ideal (Gal.wildLev F).Λ) (T : F.Lev) : Prop where
  deep : T.IsDeep
  spares : Spares (Gal.wildLev F) T 𝔭
  full : T.Full

structure Bad (𝔭 : Ideal (Gal.wildLev F).Λ) (T : F.Lev) (𝔮 : Ideal T.Λ) : Prop where
  le : 𝔮 ≤ top 𝔭 T
  onX : LinkLocus.OnLinkLocus 𝔮
  height : 𝔮.height ≤ 4
  not_link : ¬ T.IsLink 𝔮

variable {𝔭 : Ideal (Gal.wildLev F).Λ}

theorem mem_wild {w : Place p} : w ∈ Gal.wildLev F ↔ w ∈ pPlaces p := .rfl

theorem collides_mono {I J : Ideal T.Λ} (h : I ≤ J) {w : Place p} (c : T.Collides I w) : T.Collides J w := fun g hg => h (c g hg)

theorem Ok.spare (o' : Ok 𝔭 V) (h : T ≤ V) {I : Ideal T.Λ} (hI : I ≤ top 𝔭 T) : Spares T V I := fun w hw hw' c =>
  o'.spares w hw (fun a => hw' (Gal.wildLev_le T a)) ((collides_down _).1 (collides_mono hI c))

theorem Ok.ext (o : Ok 𝔭 T) (h : T ≤ V) (hn : ∀ w ∈ V, w ∉ T → w.IsDeep F.G ∧ ¬ (Gal.wildLev F).Collides 𝔭 w) : Ok 𝔭 V where
  deep w hw := (em (w ∈ T)).elim (o.deep w) fun a => .inr (hn w hw a).1
  spares w hw a := (em (w ∈ T)).elim (fun b => o.spares w b a) fun b => (hn w hw b).2
  full := full_mono o.full ⟨h, fun w hw a => (hn w hw a).1⟩

theorem Ok.isZero (hF : F.IsBase (n + 1) A) (o : Ok 𝔭 T) {𝔮 : Ideal T.Λ} (le : 𝔮 ≤ top 𝔭 T) (x : LinkLocus.OnLinkLocus 𝔮)
    (h4 : 𝔮.height ≤ 4) : T.IsZero 𝔮 where
  prime := x.prime
  p_mem := x.p_mem
  zeta_mem := x.zeta_mem
  free w hw c := by
    have := x.prime
    by_cases a : w ∈ pPlaces p
    · refine (wild_height o.full a hF.f1 ?_ x.p_mem c).not_ge h4
      have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have := hF.deg_ge w a
      omega
    · exact o.spares w hw (mt mem_wild.1 a) ((collides_down _).1 (collides_mono le c))

variable [h𝔭 : 𝔭.IsPrime]

theorem Bad.descend (hF : F.IsBase (n + 1) A) (o : Ok 𝔭 T) (o' : Ok 𝔭 V) (h : T ≤ V) {𝔮 : Ideal V.Λ} (b : Bad 𝔭 V 𝔮) :
    ∃ 𝔮' : Ideal T.Λ, Bad 𝔭 T 𝔮' ∧ 𝔮 ≤ 𝔮'.comap (down h) ∧ 𝔮'.height ≤ 𝔮.height := by
  have := b.onX.prime
  obtain ⟨Q, hQ, le, le', ht⟩ :=
    ArtinAllFieldsProofs.DeterminantalIdealHeight.descend h o'.deep o.full o'.full b.onX.p_mem (R := top 𝔭 T) (by rw [top_comap]; exact b.le)
  have hs := o'.spare h le
  have hp : (p : T.Λ) ∈ Q := by simpa using le' b.onX.p_mem
  have hz := (zeta_mem_down h hs).1 (le' b.onX.zeta_mem)
  have x : LinkLocus.OnLinkLocus Q := ⟨hQ, hp, hz, zeta'_down h o'.deep hs hp hz (le' b.onX.zeta'_mem)⟩
  refine ⟨Q, ⟨le, x, ht.trans b.height, fun l => b.not_link ?_⟩, le', ht⟩
  have lV := isLink_up l h hs
  refine (isLink_iff_key (o'.isZero hF b.le b.onX b.height) b.onX.zeta'_mem).2 fun g a => ?_
  exact (isLink_iff_key lV.toIsZero lV.zeta'_mem).1 lV g (a.trans le')

omit h𝔭 in
theorem finite_least (T : F.Lev) (h : ℕ∞) (least : ∀ 𝔮, Bad 𝔭 T 𝔮 → h ≤ 𝔮.height) (hF : F.IsBase (n + 1) A) (o : Ok 𝔭 T) :
    {𝔮 | Bad 𝔭 T 𝔮 ∧ 𝔮.height ≤ h}.Finite := by
  refine Set.Finite.subset ((finite_key T).biUnion fun k _ => Ideal.finite_minimalPrimes_of_isNoetherianRing _
    (Ideal.span {(p : T.Λ), T.zeta, T.zeta'} ⊔ detIdeal (vecs T k))) ?_
  rintro 𝔮 ⟨b, ht⟩
  have hq := b.onX.prime
  obtain ⟨g, hg⟩ : ∃ g, detIdeal (vecs T (key T g)) ≤ 𝔮 := by
    by_contra a
    push Not at a
    exact b.not_link ((isLink_iff_key (o.isZero hF b.le b.onX b.height) b.onX.zeta'_mem).2 a)
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (show Ideal.span {(p : T.Λ), T.zeta, T.zeta'} ⊔ detIdeal (vecs T (key T g)) ≤ 𝔮 from
    sup_le (Ideal.span_le.2 (by simp [Set.insert_subset_iff, b.onX.p_mem, b.onX.zeta_mem, b.onX.zeta'_mem])) hg)
  have : Q.IsPrime := hQ.1.1
  have m (x : T.Λ) (hx : x ∈ ({(p : T.Λ), T.zeta, T.zeta'} : Set T.Λ)) : x ∈ Q := hQ.1.2 (Ideal.mem_sup_left (Ideal.subset_span hx))
  have bQ : Bad 𝔭 T Q := ⟨le.trans b.le, ⟨hQ.1.1, m _ (by simp), m _ (by simp), m _ (by simp)⟩,
    (Ideal.height_mono le).trans b.height,
    fun l => (isLink_iff_key l.toIsZero l.zeta'_mem).1 l g (le_sup_right.trans hQ.1.2)⟩
  refine Set.mem_biUnion ⟨g, rfl⟩ ?_
  rcases eq_or_lt_of_le le with e | e
  · exact e ▸ hQ
  · exact absurd (least Q bQ) (((Ideal.height_strict_mono_of_isPrime e).trans_le ht).not_ge)

variable (𝒬 : Set (Place p))
  (h𝒬 : 𝒬 ∈ fresh F) (good : ∀ w ∈ 𝒬, w.IsDeep F.G ∧ ¬ (Gal.wildLev F).Collides 𝔭 w)
  (hF : F.IsBase (n + 1) A)
include h𝒬 good hF

theorem sweep (h : ℕ∞) (R D : ∀ T : F.Lev, Ideal T.Λ → Prop)
    (up : ∀ (T V : F.Lev) (le : T ≤ V) 𝔯, Ok 𝔭 T → Ok 𝔭 V → R T 𝔯 → R V (𝔯.comap (down le)))
    (keep : ∀ (T V : F.Lev) (le : T ≤ V) 𝔮 𝔮', Ok 𝔭 T → Ok 𝔭 V → Bad 𝔭 V 𝔮 → Bad 𝔭 T 𝔮' → 𝔮 ≤ 𝔮'.comap (down le) →
      D T 𝔮' → D V 𝔮)
    (one : ∀ (T : F.Lev) 𝔯, Ok 𝔭 T → R T 𝔯 → HoldsAtLargerLevel T fun V le => Ok 𝔭 V → ∀ 𝔮, Bad 𝔭 V 𝔮 → 𝔮 ≤ 𝔯.comap (down le) → D V 𝔮) :
    ∀ (T : F.Lev) (L : List (Ideal T.Λ)), Ok 𝔭 T → (∀ 𝔯 ∈ L, R T 𝔯) →
      (∀ 𝔮, Bad 𝔭 T 𝔮 → 𝔮.height ≤ h → D T 𝔮 ∨ ∃ 𝔯 ∈ L, 𝔮 ≤ 𝔯) →
      HoldsAtLargerLevel T fun V _ => Ok 𝔭 V ∧ ∀ 𝔮, Bad 𝔭 V 𝔮 → 𝔮.height ≤ h → D V 𝔮 := by
  suffices ∀ (k : ℕ) (T : F.Lev) (L : List (Ideal T.Λ)), L.length = k → Ok 𝔭 T → (∀ 𝔯 ∈ L, R T 𝔯) →
      (∀ 𝔮, Bad 𝔭 T 𝔮 → 𝔮.height ≤ h → D T 𝔮 ∨ ∃ 𝔯 ∈ L, 𝔮 ≤ 𝔯) →
      HoldsAtLargerLevel T fun V _ => Ok 𝔭 V ∧ ∀ 𝔮, Bad 𝔭 V 𝔮 → 𝔮.height ≤ h → D V 𝔮 from fun T L => this _ T L rfl
  intro k
  induction k with
  | zero =>
    intro T L hL o hR hD
    rw [List.length_eq_zero_iff] at hL
    subst hL
    exact .of_self ⟨o, fun 𝔮 b ht => (hD 𝔮 b ht).resolve_right (by simp)⟩
  | succ k ih =>
    intro T L hL o hR hD
    obtain _ | ⟨𝔯, L⟩ := L
    · simp at hL
    refine (one T 𝔯 o (hR _ (by simp))).bind h𝒬 fun V le hn P => ?_
    have o' := o.ext le fun w a b => good w (hn w a b)
    refine ih V (L.map (Ideal.comap (down le))) (by simpa using hL) o' (fun 𝔰 h𝔰 => ?_) fun 𝔮 b ht => ?_
    · obtain ⟨𝔯', m, rfl⟩ := List.mem_map.1 h𝔰
      exact up T V le 𝔯' o o' (hR _ (List.mem_cons_of_mem _ m))
    obtain ⟨Q, bQ, lQ, htQ⟩ := b.descend hF o o' le
    rcases hD Q bQ (htQ.trans ht) with d | ⟨𝔯', m, lr⟩
    · exact .inl (keep T V le 𝔮 Q o o' b bQ lQ d)
    rcases List.mem_cons.1 m with rfl | m
    · exact .inl (P o' 𝔮 b (lQ.trans (Ideal.comap_mono lr)))
    · exact .inr ⟨_, List.mem_map.2 ⟨𝔯', m, rfl⟩, lQ.trans (Ideal.comap_mono lr)⟩

def HasNonzeroZetaDerivative (T : F.Lev) (𝔮 : Ideal T.Λ) : Prop := ∃ η ∈ T.homs (ZMod p), T.zetaDifferential η ∉ 𝔮

theorem step (o : Ok 𝔭 T) (h : ℕ∞) (least : ∀ 𝔮, Bad 𝔭 T 𝔮 → h ≤ 𝔮.height) :
    HoldsAtLargerLevel T fun V _ => Ok 𝔭 V ∧ ∀ 𝔮, Bad 𝔭 V 𝔮 → h < 𝔮.height := by
  have fin := finite_least T h least hF o
  refine (sweep 𝒬 h𝒬 good hF h (fun T 𝔯 => T.IsZero 𝔯 ∧ 𝔯 ≤ top 𝔭 T) HasNonzeroZetaDerivative ?_ ?_ ?_ T fin.toFinset.toList o ?_ ?_).bind h𝒬 ?_
  · exact fun T V le 𝔯 _ o' hr => ⟨isZero_up hr.1 le (o'.spare le hr.2), (Ideal.comap_mono hr.2).trans (top_comap 𝔭 le).le⟩
  · rintro T V le 𝔮 𝔮' o o' - b' l ⟨η, hη, d⟩
    exact ⟨η, Lev.homs_mono (S := T) (T := V) le hη, fun a =>
      d ((dzeta_mem_down (o.isZero hF b'.le b'.onX b'.height) le (o'.spare le b'.le) hη).1 (l a))⟩
  · intro T 𝔯 o hr
    refine (exists_level_zetaMul_notMem o.full hr.1).mono h𝒬 fun V le _ P o' 𝔮 b l => ?_
    obtain ⟨η, hη, d⟩ := P 𝔮 l (o'.isZero hF b.le b.onX b.height) b.height
    exact ⟨bar η, bar_mem' hη, fun a => d ((dzeta_bar_mem b.onX.p_mem hη).1 a)⟩
  · intro 𝔯 m
    obtain ⟨b, -⟩ := fin.mem_toFinset.1 (Finset.mem_toList.1 m)
    exact ⟨o.isZero hF b.le b.onX b.height, b.le⟩
  · exact fun 𝔮 b ht => .inr ⟨𝔮, Finset.mem_toList.2 (fin.mem_toFinset.2 ⟨b, ht⟩), le_rfl⟩
  intro U le hn ⟨oU, hS⟩
  have leastU : ∀ 𝔮, Bad 𝔭 U 𝔮 → h ≤ 𝔮.height := fun 𝔮 b =>
    let ⟨Q, bQ, _, htQ⟩ := b.descend hF o oU le
    (least Q bQ).trans htQ
  have finU := finite_least U h leastU hF oU
  refine (sweep 𝒬 h𝒬 good hF h (fun T 𝔯 => IsSimple T 𝔯 ∧ T.zeta' ∈ 𝔯 ∧ 𝔯 ≤ top 𝔭 T) (fun _ _ => False) ?_ ?_ ?_ U
    finU.toFinset.toList oU ?_ ?_).mono h𝒬 ?_
  · exact fun T V le 𝔯 _ o' hr => ⟨hr.1.up le (o'.spare le hr.2.2), zeta'_up le o'.deep hr.1.zeta_mem hr.2.1,
      (Ideal.comap_mono hr.2.2).trans (top_comap 𝔭 le).le⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ f => f.elim
  · intro T 𝔯 o hr
    refine (exists_level_isLink o.full hr.1 hr.2.1).mono h𝒬 fun V le _ P o' 𝔮 b l => b.not_link ?_
    exact (isLink_iff_key (o'.isZero hF b.le b.onX b.height) b.onX.zeta'_mem).2 fun g a =>
      (isLink_iff_key P.toIsZero P.zeta'_mem).1 P g (a.trans l)
  · intro 𝔯 m
    obtain ⟨b, ht⟩ := finU.mem_toFinset.1 (Finset.mem_toList.1 m)
    obtain ⟨η, hη, d⟩ := hS 𝔯 b ht
    exact ⟨isSimple_of_dzeta (oU.isZero hF b.le b.onX b.height) hη d, b.onX.zeta'_mem, b.le⟩
  · exact fun 𝔮 b ht => .inr ⟨𝔮, Finset.mem_toList.2 (finU.mem_toFinset.2 ⟨b, ht⟩), le_rfl⟩
  exact fun V _ _ ⟨oV, no⟩ => ⟨oV, fun 𝔮 b => lt_of_not_ge (no 𝔮 b)⟩

theorem exists_level_bad_prime_height_bound (o : Ok 𝔭 T) : ∀ k : ℕ, HoldsAtLargerLevel T fun V _ => Ok 𝔭 V ∧ ∀ 𝔮, Bad 𝔭 V 𝔮 → (k : ℕ∞) ≤ 𝔮.height
  | 0 => .of_self ⟨o, fun _ _ => by simp⟩
  | k + 1 => (exists_level_bad_prime_height_bound o k).bind h𝒬 fun U _ _ ⟨oU, hU⟩ =>
    (step 𝒬 h𝒬 good hF oU _ hU).mono h𝒬 fun V _ _ ⟨oV, hV⟩ => ⟨oV, fun 𝔮 b => by
      rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt (hV 𝔮 b)⟩

omit h𝒬 good 𝒬 in
theorem eventually_normal_top (hp : IsPlain (Gal.wildLev F) 𝔭) :
    HoldsAtLargerLevel (Gal.wildLev F) fun T _ => ∀ V, T ≤ V → V.IsDeep → Spares _ V 𝔭 → LinkLocus.Normal (top 𝔭 V) := by
  let 𝒬 : Set (Place p) := {w | (w.IsDeep F.G ∧ w.D ≤ F.G) ∧ ¬ (Gal.wildLev F).Collides 𝔭 w}
  have h𝒬 : 𝒬 ∈ fresh F := fresh_deep.and hp.fresh
  have good : ∀ w ∈ 𝒬, w.IsDeep F.G ∧ ¬ (Gal.wildLev F).Collides 𝔭 w := fun w hw => ⟨hw.1.1, hw.2⟩
  refine (exists_level_above_L1 (Gal.wildLev F) le_rfl).bind h𝒬 fun T le hn l1 => ?_
  obtain ⟨wP, hP⟩ := E.P_nonempty
  obtain ⟨wB, hB⟩ := E.nonempty_Pbar
  have o : Ok 𝔭 T :=
    { deep := fun w hw => (em (w ∈ pPlaces p)).elim .inl fun a => .inr (good w (hn w hw (mt mem_wild.1 a))).1
      spares := fun w hw a => (good w (hn w hw a)).2
      full := ⟨⟨wP, hP, hF.f1 wP (E.P_subset hP)⟩, ⟨wB, hB, hF.f1 wB hB.1⟩, l1⟩ }
  refine (exists_level_bad_prime_height_bound 𝒬 h𝒬 good hF o 5).mono h𝒬 fun U _ _ ⟨oU, hU⟩ => fun V UV dV sV 𝔮 le x h4 => ?_
  by_contra nl
  have oV : Ok 𝔭 V := oU.ext UV fun w hw a =>
    ⟨(dV w hw).resolve_left fun b => a (wild_mem b U), sV w hw fun b => a (Gal.wildLev_le U b)⟩
  obtain ⟨Q, bQ, -, -⟩ := Bad.descend hF oU oV UV ⟨le, x, h4, nl⟩
  exact absurd ((hU Q bQ).trans bQ.height) (by norm_num)

end ArtinAllFieldsProofs.DeterminantalIdealHeight
