import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CriticalFlatDeformation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PathProduct
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.FlatLinePoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Transport
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]
  {𝔱 : ComplexChoices W D} {𝒜 : D.Cls} {b' : ℕ}

theorem Site.reads [IsCNL B] {Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫)} {𝔶 N 𝔮 𝒯 ρ g θ e σ} {π : B →+* H} (s : Site (𝔱.fr n S) Z 𝔶 N 𝔮 𝒯 ρ π g θ e) (h : Leg b 𝔱 𝒜 b' Z 𝔶 𝔮 σ)
    (ag : Agrees (𝔱.fr n S) Z 𝔶 π g θ) (m₁ : 𝔱.crit n b' S ∈ 𝒯) (m₂ : 𝔱.comp n b' S ∈ 𝒯) [IsLocalRing B'] {f : B →+* B'} (su : Surjective f)
    (ker : RingHom.ker f = ((𝔱.fr n S).weightIdeal₂ (blk D b')).map ρ) {w} (hw : f (ρ (𝔱.fr n S).wInLimitRing) = w) :
    ∃ I val, ((𝔱.fr n S).cxR (𝔱.crit n b' S) (f.comp ρ)).Resolves (emap f e) (Sh.top (n + 1) 𝔱.𝔫.K) I val ∧
      I ⊔ .span {w} = (germ π g (hecke ((blk D b').locus 𝔶 S))).map f ∧ (IsRegularLocalRing (B' ⧸ I) ∧ w ∉ I ⊔ maximalIdeal B' ^ 2) ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] (q : B' →+* R), Surjective q → I ≤ RingHom.ker q → ∃ G : _ →+* R, (∀ a, G ((𝔱.fr n S).ι a) = q (f (ρ a))) ∧
        rel₀ _ n S ≤ RingHom.ker G ∧ (maximalIdeal R).comap G = 𝔮 ∧ 𝔱.Reads Z 𝔶 b' G (emap q (emap f e)) (q ∘ val) := by
  subst hw
  obtain ⟨I, val, res, sup, fl, hon⟩ := s.crit h ag m₁ m₂ su ker
  have := isNoetherianRing_of_surjective _ _ f su
  have lg := le_sup_right.trans (s.le_germ h.1)
  have gl := s.germ_le h.1
  have rg := h.reg
  rw [h.eq] at lg gl rg
  have r₀ := s.nb.regular (s.le_sheet.trans h.le) rg
  obtain ⟨r₁, nw⟩ := regular_of_sup (sup ▸ regular_map su (ker.trans_le lg) r₀) fl
  refine ⟨I, _, res, sup, ⟨r₁, nw⟩, fun R _ _ q sq kq => ?_⟩
  obtain ⟨C, _, _, c, sc, kc⟩ := exists_quot (kq.trans (le_maximalIdeal (RingHom.ker_ne_top q)))
  obtain ⟨E, _, _, y, sy, ky⟩ := exists_quot gl
  have := regular_of sc kc r₁
  have := regular_of sy ky r₀
  have := RegularLocalRings.isDomain C
  have := RegularLocalRings.isDomain E
  obtain ⟨q, rfl⟩ := fac sc (kc.trans_le kq)
  obtain ⟨x, eq⟩ := fac s.nb.surj (le_trans (Ideal.comap_mono bot_le) ky.ge)
  have kx : RingHom.ker (x.comp g) = hecke ((blk D b').locus 𝔶 S) := by
    rw [← RingHom.comap_ker, ker_fac s.nb.surj, eq, ky, germ, Ideal.map_comap_of_surjective _ s.nb.surj, s.nb.comap_map (s.le_sheet.trans h.le)]
    exact (sat_le h.line.prime le_rfl rg.le).antisymm (le_sat rg.1)
  have ly := sy.isLocalHom
  obtain ⟨y, rfl⟩ := fac su ((ker.trans_le lg).trans ky.ge)
  have k₁ := ((ker_fac su y).trans (congrArg _ ky)).trans sup.symm
  obtain ⟨χ, rfl⟩ := fac sc ((kc.trans_le le_sup_left).trans k₁.ge)
  have sχ : Surjective χ := .of_comp (g := c ∘ f) sy
  replace hon := hon E x kx.ge
  rw [eq, show ((χ.comp c).comp f).comp ρ = χ.comp (c.comp (f.comp ρ)) from rfl] at hon
  obtain ⟨G, gι, gχ, rel, o, mem⟩ := 𝔱.exists_reads h.hb h.theta (ρ := c.comp (f.comp ρ)) (map_natCast (c.comp f) p ▸ s.up.map _)
    (fun r m => (congrArg c (ker.ge (Ideal.mem_map_of_mem ρ m))).trans c.map_zero) (fun z => nw (Ideal.mem_sup_left (kc.le z))) sχ
    (by rw [ker_fac sc, k₁, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 kc.ge, bot_sup_eq, map_single]; rfl) kx
    (RingHom.ext fun a => (congrArg x (s.nb.comm a)).trans (RingHom.congr_fun eq _)) ((s.un.map f).map c).supp (val := fun T => c (f (val T)))
    (res.vec kc.ge (Frame.cxR_baseChange ..)) (hon.2.imp fun _ => And.right)
    fun v m i => (hon.1 _ (Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩)))).unique kx.ge (h.theta.hecke m i)
  have := sχ.isLocalHom
  have := (Surjective.of_comp (f := q) (g := c) sq).isLocalHom
  have mx (z) : q z ∈ maximalIdeal R ↔ χ z ∈ maximalIdeal E := not_congr ((isUnit_map_iff q z).trans (isUnit_map_iff χ z).symm)
  replace gχ (r) : χ (G r) = x (g r) := RingHom.congr_fun gχ r
  refine ⟨q.comp G, fun a => congrArg q (RingHom.congr_fun gι a), fun r m => (congrArg q (rel m)).trans q.map_zero, Ideal.ext fun r => (mx _).trans ?_,
    fun m r k => (map_pow q _ m).symm.dvd.trans (map_dvd q (mem m r k)), fun T m => Frame.monos_le (((s.un.map f).map _).supp T m), ?_, fun T m a d t => ?_⟩
  · obtain ⟨z, k⟩ := s.nb.surj (g r)
    rw [gχ, ← k, ← RingHom.comp_apply, eq, ← mem_max s.nb k]; exact not_congr (isUnit_map_iff _ z)
  · rw [← extendedMap_comp]; exact o.map q
  · have z : χ (G d * c (f (val T)) - G a) = 0 := by rw [map_sub, map_mul, gχ, gχ, sub_eq_zero]; exact (hon.1 T m).eq kx.ge t
    have := (mx _).2 (z ▸ zero_mem _)
    rwa [map_sub, map_mul] at this

theorem apart_sup [IsLocalRing B] {I I' J : Ideal B} {c} (h : Apart (I ⊔ J) (I' ⊔ J) c) : Apart I (I' ⊔ J) c := by
  obtain ⟨x, m, ind⟩ := h
  choose y a z b e using fun i => Submodule.mem_sup.1 (m i)
  refine ⟨y, a, fun i => ?_, fun t k => ind.indep t ?_⟩
  · refine (Ideal.add_mem_iff_left _ (le_maximalIdeal ?_ (b i))).1 (e i ▸ ind.mem i)
    rintro rfl; exact ind.indep 1 (by simp) i isUnit_one
  · simp only [← e, mul_add, Finset.sum_add_distrib]
    exact add_mem k (Ideal.mem_sup_left (Ideal.mem_sup_right (sum_mem fun i _ => J.mul_mem_left _ (b i))))

theorem on_hecke {𝔣 : Frame W n S} {𝔫} {τ : 𝔣.Tower 𝔫} {g : _ →+* B} {e val} (h : 𝔣.CutsOutRankOneEigenmodule τ g e val) {v : TamePrime D.K} (m : v.1 ∉ S.primes) (i) :
    val (𝔫.hecke _ S _ v.1 i) = g ((uT _ D.K n).rev v i) := by
  obtain ⟨a, c, -, k⟩ := h
  obtain ⟨f, e⟩ := 𝔣.exists_opHom τ g
  have o : val 1 = 1 := by rw [← k, ← e, f.map_one]; exact c.one
  have := (a v m i 1).1
  rwa [one_mul, o, mul_one] at this

variable {k : ℕ} {Z : Set ((𝔱.fr (k + k + 1) S).Ops 𝔱.𝔫)} {𝔶 : Ideal (𝒰 (OO W) D.K (k + k + 1))}

theorem last_sq : CharacterOrdering.last D (k + k + 1) * .last D _ = 1 := by
  funext v
  by_cases m : v ∈ DistinguishedWildPrimes D <;> simp only [Pi.mul_apply, CharacterOrdering.last, m, if_true, if_false, mul_one, Pi.one_apply]
  rw [← Equiv.addLeft_add, ← Equiv.addLeft_zero]
  congr 1
  ext
  rw [Fin.val_add, Fin.val_ofNat, ← Nat.add_mod, show (k + k + 1) / 2 + 1 + ((k + k + 1) / 2 + 1) = k + k + 1 + 1 by omega, Nat.mod_self]; rfl

theorem cut_mono (U : IsUnobstructed₃ 𝔶 S) (b) {C C'} (l : C ≤ C') : Cond.locus { blk D b with cut := C } 𝔶 S ≤ Cond.locus { blk D b with cut := C' } 𝔶 S ∧
    (Cond.locus { blk D b with cut := C' } 𝔶 S).IsPrime := by
  have a (C) : Cond.At { blk D b with cut := C } 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ m => m.elim⟩
  refine ⟨locus_mono (Ideal.span_mono fun r m => ?_) le_rfl U U (a C).1 (a C'), (U.nice (a C')).prime⟩
  cases m with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h a b => exact .wt v g i h a b
  | cut v g i k h => exact .cut v g i k (h.imp fun _ => .imp_left (l v ·))
  | _ => exact False.elim ‹_›

theorem split_le (U : IsUnobstructed₃ 𝔶 S) (b) : (split D b k).locus 𝔶 S ≤ (blk D b).diag.locus 𝔶 S := (cut_mono U b le_top).1

theorem Steps.leg (h : Steps b (𝔱.fr _ S) Z 𝒜 𝔶) {σ : CharacterOrdering D _} (eq : σ.blk b = blk D b') (hb : b' + 2 * D.b ≤ k + k + 1)
    (a : (𝔱.fr _ S).IsLine 𝔱.𝔫 (hecke ((blk D b').locus 𝔶 S)) ∧ 𝔱.NotBad _ b' S Z 𝔶 ((split D b' k).locus 𝔶 S)) {𝔮} (e : 𝔮 = hecke ((split D b' k).locus 𝔶 S)) :
    Leg b 𝔱 𝒜 b' Z 𝔶 𝔮 σ := by
  obtain ⟨l, q⟩ : (blk D b').locus 𝔶 S ≤ (split D b' k).locus 𝔶 S ∧ ((split D b' k).locus 𝔶 S).IsPrime := cut_mono h.U b' bot_le
  have i := inner_diag (b := b) h.y h.lev h.U σ
  have l' : (split D b' k).locus 𝔶 S ≤ (σ.blk b).diag.locus 𝔶 S := eq ▸ split_le h.U b'
  exact ⟨⟨h.1, _, _, e, inner_mono i q (eq ▸ l) l', l', i, h.diag σ⟩, eq, hb, a.1, _, e, q, l, a.2⟩

theorem pT_last : pT W (.last D n) = (swapParameters (OO W) D n).toRingHom := by rw [pT, permuteCharacters_last]

variable (h : Steps b (𝔱.fr _ S) Z 𝒜 𝔶) (hb : b + 2 * D.b ≤ k)
include h hb

theorem Steps.distant {𝔠} (m : 𝔠 ∈ [split D b k, (blk D b).diag]) :
    Distant (hecke ((blk D b).locus 𝔶 S)) ((hecke ((blk D (k + 1 + b)).locus 𝔶 S)).comap (pT W (.last D _))) (hecke (𝔠.locus 𝔶 S)) (degree D k) := by
  have := h.noeth (h.sheet_le (σ := .last D _) (b := b))
  rw [blk_last hb] at this
  rw [pT_last]; exact distant_split h.y h.lev h.U hb 𝔠 m

variable (a : Leg b 𝔱 𝒜 b Z 𝔶 (hecke ((split D b k).locus 𝔶 S)) 1)
  (a' : Leg b 𝔱 𝒜 (k + 1 + b) Z 𝔶 ((hecke ((split D b k).locus 𝔶 S)).comap (pT W (.last D _))) (.last D _))
include a a'

theorem Steps.iota [IsCNL B] {N 𝒯 ρ g θ e} {π : B →+* H} (s : Site (𝔱.fr _ S) Z 𝔶 N (hecke ((split D b k).locus 𝔶 S)) 𝒯 ρ π g θ e) (ag : Agrees (𝔱.fr _ S) Z 𝔶 π g θ)
    [IsLocalRing B'] {f : B →+* B'} (su : Surjective f) (ker : RingHom.ker f = ((𝔱.fr _ S).weightIdeal₂ (blk D b)).map ρ) : letI 𝔣 := 𝔱.fr (k + k + 1) S
    Agrees 𝔣 Z 𝔶 π (g.comp (pT W (.last D _))) θ ∧ ∃ C C' t, (𝔣.cxR (𝔱.crit _ b S) (f.comp ρ)).Eqv C ∧
      (𝔣.cxR (𝔱.crit _ (k + 1 + b) S) (f.comp (ρ.comp (𝔣.framePermuteCharacters (.last D _))))).Eqv C' ∧
      C.IsTr C' {T | 𝔣.IsConst T} (degree D k) t ∧ C.Hits C' (𝔣.monos Z) (f ∘ θ) (Sh.top (k + k + 1 + 1) 𝔱.𝔫.K) (degree D k) t := by
  obtain ⟨𝔵, q, l, mem, clear⟩ := exists_clear h.U b
  have ls : hecke ((split D b k).locus 𝔶 S) ≤ hecke _ := Ideal.comap_mono (split_le h.U b)
  have z : (𝔱.fr _ S).weightIdeal₂ (blk D b) ≤ RingHom.ker (f.comp ρ) := fun r m => ker.ge (Ideal.mem_map_of_mem ρ m)
  have lw : (𝔱.fr _ S).weightIdeal₂ (blk D b) ≤ 𝔵.comap (𝔱.fr _ S).ι := fun r m => l (ls ((mem_max s.nb (s.nb.comm r).symm).1 (le_maximalIdeal (RingHom.ker_ne_top f) (z m))))
  have : IsCNL (𝔱.fr (k + k + 1) S).Λ := Fr.completeNoetherianLocal_powerSeries ..
  have := Fr.isCNL_ultrapower (𝔱.fr (k + k + 1) S).Λ
  obtain ⟨A, _, _, α, sα, kα⟩ := exists_quot (lw.trans (le_maximalIdeal (q.comap _).ne_top))
  have := isNoetherianRing_of_surjective _ _ α sα
  have mx (r) : α r ∈ (𝔵.comap (𝔱.fr _ S).ι).map α ↔ (𝔱.fr _ S).ι r ∈ 𝔵 :=
    SetLike.ext_iff.1 ((Ideal.comap_map_of_surjective' _ sα _).trans (sup_of_le_left (kα.trans_le lw))) r
  obtain ⟨𝔰⟩ := Stages.nonempty (𝔱.fr _ S) α
  obtain ⟨ψ, eq⟩ := fac sα (kα.trans_le z)
  obtain ⟨γ, t, w⟩ := h.path 𝔰 sα kα (path_last hb) last_sq (by rw [a.eq]) (by rw [a.eq, a'.eq]; exact h.distant hb (.tail _ (.head _))) ls a.1 a'.1
  obtain ⟨ag', K, _, κ, kκ, sees⟩ := s.exists_hits_baseChange_cmat 𝔰 (b := b) (𝒜 := 𝒜) (by rw [comap_one]; exact a.1) (by rwa [pT_one, RingHom.comp_id]) sα su eq w
  have := su.isLocalHom
  have kf : RingHom.ker (κ.comp f) = maximalIdeal B := by rw [← RingHom.comap_ker, kκ]; exact Ideal.ext fun x => not_congr (isUnit_map_iff f x)
  obtain ⟨x, ex⟩ := fac s.nb.surj ((ker_le s.nb).trans kf.ge)
  have th (T m) : (𝔱.fr _ S).ThVal (sheet S 𝔶) (x.comp g) T (κ.comp f (θ T)) := ex ▸ ag K x (ex ▸ kf) T m
  obtain ⟨C, C', t, e₁, e₂, tr, sees⟩ := 𝔰.transport 𝔱 h.th.deep hb kα.ge (Ideal.map_isPrime_of_surjective sα (kα.trans_le lw))
    (by rwa [← map_natCast α, mx, map_natCast]) (fun v I J i => (clear v I J (i.imp fun _ m => ⟨m.1, m.2.1, hb.trans_lt m.2.2⟩)).imp fun γ => And.imp_right (mt fun m => by
      have d (i) : Ideal.Quotient.mk 𝔵 ((𝔱.fr _ S).ι ((𝔱.fr _ S).δR v γ i)) = Ideal.Quotient.mk 𝔵 ((uT _ D.K _).δ v γ i) :=
        Ideal.Quotient.eq.2 (l (ls (a.reg₀.le (s.le_sheet (s.rel ((𝔱.fr _ S).δ v γ i))))))
      rw [mx] at m
      rw [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢
      simpa only [map_sub, map_prod, map_one, d] using m)) t (ψ := ψ) (map_natCast f p ▸ s.up.map f)
    (sα.forall.2 fun r m => by
      rw [← RingHom.comp_apply, eq]
      exact IsUnit.map f (not_not.1 fun u => m ((mx r).2 (l (ls ((mem_max s.nb (s.nb.comm r).symm).1 u)))))) (f := κ)
    ((congrArg κ (RingHom.congr_fun eq _)).trans (kf.ge (s.germ_le a.1 (s.le_germ a.1 (Ideal.mem_sup_left (Ideal.subset_span rfl))))))
    (𝔐 := (𝔱.fr _ S).monos Z) (fun _ => h.th.const) (θ := κ ∘ f ∘ θ)
    (fun T m T' m' => (th _ (mul_mem m m')).unique (a.reg₀.le.trans (ker_centre s.nb (ex ▸ kf)).ge) (h.th.mul (Frame.monos_le m) (Frame.monos_le m') (th T m) (th T' m')))
    ((OrdinaryComplexParts.seesAt_comp ψ κ).1 sees) (by rw [eq, RingHom.comp_assoc, ← RingHom.comp_assoc _ f]; exact (s.twist _).absent a' ag' kf)
  rw [eq] at e₁ e₂
  rw [RingHom.comp_assoc] at e₂
  exact ⟨ag', C, C', t, e₁, e₂, tr, K, inferInstance, κ, kκ, sees⟩

theorem Steps.exchange : 𝔱.Exchange Z 𝔶 b := by
  obtain ⟨N, B, H, _, _, _, ρ, π, g, θ, e, s, ag⟩ := a.exists_site ([𝔱.crit _ b S, 𝔱.comp _ b S] ++ [𝔱.crit _ (k + 1 + b) S, 𝔱.comp _ (k + 1 + b) S])
    (List.forall_mem_append.2 ⟨fun V m => 𝔱.isFin h.th.deep a.hb V (.tail _ m), fun V m => 𝔱.isFin h.th.deep a'.hb V (.tail _ m)⟩)
  obtain ⟨B', _, _, f, su, ker⟩ := exists_quot (le_sup_right.trans ((s.le_germ a.1).trans (s.germ_le a.1)))
  rw [a.eq] at ker
  obtain ⟨ag', C, C', t, e₁, e₂, tr, hit⟩ := h.iota hb a a' s ag su ker
  have ker' := ker
  rw [← Frame.map_wtsR_permR _ (.last D _), Ideal.map_map] at ker'
  have lg := ker'.trans_le (le_sup_right.trans ((s.twist _).le_germ a'.1))
  rw [a'.eq] at ker' lg
  obtain ⟨I, val, res, sup, -, rd⟩ := s.reads a ag (.head _) (.tail _ (.head _)) su ker rfl
  obtain ⟨I', val', res', sup', ⟨reg, nw⟩, rd'⟩ := (s.twist _).reads a' ag' (List.mem_append_right _ (.head _)) (List.mem_append_right _ (.tail _ (.head _))) su ker'
    (w := f (ρ (𝔱.fr _ S).wInLimitRing)) (by rw [RingHom.comp_apply, Frame.framePermuteCharacters_wR])
  obtain ⟨reg, nw, same⟩ := (res.eqv e₁).meet (res'.eqv e₂) (s.un.map f) (fun _ => h.th.const) tr hit reg nw (apart_sup <| by
    rw [sup, sup']; exact (s.apart last_sq (a.eq ▸ a.reg.le) a'.le (a'.eq ▸ a'.reg.le) (h.distant hb (.head _))).map su lg)
  have := h.noeth a.le
  have mx : I ⊔ I' ⊔ .span {f (ρ (𝔱.fr _ S).wInLimitRing)} = maximalIdeal B' := by
    rw [sup_sup_distrib_right, sup, sup', ← Ideal.map_sup, germ_invol (pT_inv last_sq), ← germ_sup s.nb, ← germ_sat s.nb, pT_last,
      ← map_maximalIdeal_of_surjective f su, ← s.nb.germ_max]
    exact congrArg (fun J => (germ π g J).map f) (meet_split h.y h.lev h.U hb)
  obtain ⟨R, _, _, q, sq, kq⟩ := exists_quot (le_sup_left.trans mx.le)
  have := regular_of sq kq reg
  have dom := RegularLocalRings.isDomain R
  have mR : maximalIdeal R = .span {q (f (ρ (𝔱.fr _ S).wInLimitRing))} := by
    rw [← map_maximalIdeal_of_surjective q sq, ← mx, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 kq.ge, bot_sup_eq, map_single]
  have dvr : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R fun z => nw (kq.le (Ideal.span_singleton_eq_bot.1
    (mR.symm.trans (isField_iff_maximalIdeal_eq.1 z))))).out 1 5).2 (⟨_, mR⟩ : (maximalIdeal R).IsPrincipal)
  obtain ⟨G, gι, rel, cen, r⟩ := rd R q sq (le_sup_left.trans kq.ge)
  obtain ⟨G', gι', rel', cen', r'⟩ := rd' R q sq (le_sup_right.trans kq.ge)
  replace same (T m) : (q ∘ val) T = (q ∘ val') T := (RingHom.sub_mem_ker_iff q).1 (kq.ge (same T m))
  have eq : G.comp (pT W (.last D _)) = G' := by
    refine (𝔱.fr _ S).point_ext h.th.finite (List.forall_mem_cons.2 ⟨⟨fun r m => rel ((comap_permuteCharacters_rel0 _).ge m), a'.reg₀.le.trans (Ideal.comap_mono cen.ge)⟩,
      List.forall_mem_singleton.2 ⟨rel', a'.reg₀.le.trans cen'.ge⟩⟩) (RingHom.ext fun x => ?_) fun v m i => ?_
    · exact ((RingHom.sub_mem_ker_iff G).1 (rel (Frame.iota_framePermuteCharacters _ _ x))).symm.trans ((gι _).trans (gι' x).symm)
    · rw [← on_hecke r'.on_ m, ← same _ (h.th.const (Submonoid.subset_closure (.inr ⟨_, _, rfl⟩))), on_hecke r.on_ m]
      exact congrArg G (permuteCharacters_rev _ v i)
  refine ⟨R, _, dom, dvr, G, _, _, _, cen, ?_, r, by rw [← pT_last, eq]; exact r', same⟩
  rwa [← (𝔱.fr _ S).iota_wR, gι, IsDiscreteValuationRing.irreducible_iff_uniformizer]

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
