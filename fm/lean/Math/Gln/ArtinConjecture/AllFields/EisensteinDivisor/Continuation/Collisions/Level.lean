import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Hull
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Point
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Refinement.Galois
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinAllFields.Sheet.LevelChange₄ (dn dl dl_dn_eq_dl_mapH dn_map unr_map centre_unr)
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime} {T' : F.Lev}
  {A R : Type} [CommRing A] [IsCNL A] [CommRing R]

section
variable {ι : O →+* A} {f : A →+* R} {P : GPt F n A} {x : Pt O (T.Tor (n + 1)) R} (h : IsLocPt b S P) (hx : P.ToTorus b T ι f x)
include h hx

theorem torus_dn (le : S ≤ T) : P.ToTorus b S ι f (dn S x) := by
  obtain ⟨B, _, _, j, g, δ, fin, e, ch, sm, rfl⟩ := hx
  have hp : (p : B) ∈ maximalIdeal B := by
    simpa using (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j fin.to_isIntegral (maximalIdeal B))).ge h.p_mem
  have key {w} (hw : w ∈ S.primes) (i) (g : F.G) : δ.comp (S.toTor T _ le_rfl).toMonoidHom (S.emb i (S.loc w.place g)) = δ (T.emb i (T.loc w.place g)) :=
    congrArg δ ((Fld.Lev.torMap_emb ..).trans (congrArg _ (S.levelNormHom_loc T _ (S.mem_primes.1 hw) g.2)))
  refine ⟨B, _, ‹_›, j, g, δ.comp (S.toTor T _ le_rfl).toMonoidHom, fin, e, ⟨fun u hu g hg i => ?_, fun w hw d => ?_, fun w hw d i => ?_⟩,
    fun _ => sm _, by rw [dn, Pt.map_pull, Pt.ofChr_pull _ _ ⟨_, inferInstance, hp, sm⟩]⟩
  · rw [key (hu.mem S), ch.wild u hu g hg]
  · simp only [key hw, ch.roots w (primes_subset.2 le hw) d]
  · rw [key hw, key hw, ch.chart w (primes_subset.2 le hw) d]

theorem torus_unr (deep : T.IsDeep) : T.Unr S x := by
  intro u hu g hg i
  by_cases m : u ∈ T
  swap; · simp [T.loc_of_not_mem m]
  by_cases mg : g ∈ u.D ⊓ F.G
  swap; · simp [T.loc_of_not_mem_D mg]
  have hg : F.mover u * g * (F.mover u)⁻¹ ∈ (F.prime u).place.I ⊓ F.G :=
    ⟨F.mover_smul u ▸ Place.conj_mem_I_smul.2 hg, (Fld.Lev.mover_conj_mem.2 mg).2⟩
  rw [← T.loc_smul (F.mover_mem u), F.mover_smul]
  rw [← Fld.Lev.prime_mem_primes] at m hu
  generalize F.prime u = w at *
  have d : Deep w := (deep _ (T.mem_primes.1 m)).resolve_left fun k => hu (Wild.mem k S)
  have hτ : x.chr (T.emb i (T.loc w.place (tau w))) = 1 := Units.ext (by
    simp [(hx.chars h.p_mem).1.chart w m d, h.η_zero w fun k => hu (S.mem_primes.2 k.2)])
  have c : IsClosed (x.chr.ker : Set (T.Tor (n + 1))) := by
    convert Fld.Lev.Sd.isClosed_ker (RingHom.ker x) using 2
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Fld.Lev.Sd.character_eq_one_iff_sub_one_mem, RingHom.sub_mem_ker_iff, map_one, Units.ext_iff]; rfl
  let φ := (T.emb i).comp (T.locHom w.place)
  have c' : IsClosed ((x.chr.ker.comap φ.toMonoidHom).map (Subgroup.subtype _) : Set (𝔾 p)) :=
    (w.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ (c.preimage φ.continuous)
  obtain ⟨a, ha, e⟩ := (isTau_tau d.not_wild).1.I_le (K := F.K) d.1 c' ⟨⟨_, tau_mem d.not_wild, (tau w).2⟩, hτ, rfl⟩ hg
  exact e ▸ ha
end

theorem rt_dn_eq_of_mem_primes (x : Pt O (T.Tor (n + 1)) R) (hw : w ∈ S.primes) (i) : rt (dn S x) w i = rt x w i := by
  rw [rt, dn, Pt.chr_pull, Fld.Lev.torMap_emb, S.levelNormHom_loc T _ (S.mem_primes.1 hw) (frob w).2, rt]

variable {𝒜 : Base O (n + 1) b S}

theorem dn_eq [IsCNL R] {f : 𝒜.A →+* R} {x : Pt O (T.Tor (n + 2)) R} {x' : Pt O (T'.Tor (n + 2)) R} (h : 𝒜.Sends f x) (h' : 𝒜.Sends f x')
    (le : S ≤ T) (W : LevelRaising₂.Two Th T T') (deep : T.IsDeep) (seed : T.IsSeedPt x.centre) : dn T x' = x :=
  ((locPt 𝒜 le).existsUnique_inOrder deep (algebraMap O _) f (maximalIdeal R) (fun j => h.le (InitialPoints₂.t_mem 𝒜 j))
    fun _ => sep_of_seed h le deep W.hS W.uS seed).unique
    ⟨torus_dn (locPt 𝒜 le) h'.torus W.le, fun w hw d i => by rw [← rt, rt_dn_eq_of_mem_primes _ hw]; exact h'.order w (primes_subset.2 W.le hw) d i⟩ ⟨h.torus, h.order⟩

theorem on_local [IsLocalRing R] (P : Th.ComplexesTheorems) (hT : T.Large) {x : Pt O (T.Tor (n + 1)) R} (h : Th.IsPointOfSheet x) (g : R →+* A) [IsLocalHom g] :
    Th.IsPointOfSheet (x.map g) := P.on_map hT h (.of_complete (by rw [Pt.centre_map]; exact h.near.seed))

variable {z : Point 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z.ker)

theorem spans : (𝒜.P.map ((residue _).comp (𝒱.c.comp 𝒱.f))).Spans := by
  refine ((𝒱.ready.seed ⟨((residue _).comp (𝒱.c.comp 𝒱.f)).comp 𝒜.ι⟩ ?_).spans 𝒱.ready.toOk).1
  rw [Point.ker, ← RingHom.comap_ker, ← RingHom.comap_ker, ker_residue, IsStalkV.generic 𝒱.stalk 𝒱.ready.toClean (hull 𝒱)]
  exact ArtinAllFields.Sheet.comap_map_of_flat 𝒜.flat 𝒱.ready.toClean.isPrime_I0 (InitialPoints₂.normal 𝒜 𝒱.ready.toClean).1.ne_top

variable (H : Imports F Th n)
include H

theorem sends_up (W : LevelRaising₂.Two Th T T') (deep : T'.IsDeep) {x : Pt O (T'.Tor (n + 2)) 𝒱.C} (on : Th.IsPointOfSheet x) (chain : T'.IsChain (T'.ratios x.centre))
    (unr : T'.Unr T x) (near : T.Near (dn T x)) (h : 𝒜.Sends (𝒱.c.comp 𝒱.f) (dn T x)) : 𝒜.Sends (𝒱.c.comp 𝒱.f) x := by
  have le := 𝒱.le.trans W.le
  obtain ⟨y, ⟨t, o⟩, -⟩ := (locPt 𝒜 le).existsUnique_inOrder deep (algebraMap O _) (𝒱.c.comp 𝒱.f) (maximalIdeal _) (fun j => h.le (InitialPoints₂.t_mem 𝒜 j))
    fun w hw d => by
      by_cases m : w ∈ T.primes
      · exact sep_of_seed h 𝒱.le 𝒱.σ.deep W.hS W.uS near.seed m d
      have hw := T'.mem_primes.1 hw
      have e (i) : residue _ (dl x i (T'.loc w.place (frob w)) : 𝒱.C) = residue _ (𝒱.c.comp 𝒱.f (𝒜.P.χ i (frob w))) :=
        (res_eq.2 (ArtinAllFields.Sheet.LevelChange₄.up_dn W.uS W.le unr on.near.seed.eis_le (Iwasawa.of O _))).trans <|
          (congrArg (fun u : 𝒱.Cˣ => residue _ u.1) (ArtinAllFields.Sheet.LevelChange₄.dl_up_loc_eq_chr_glob W.le hw (frob w) (frob_mem w) i)).trans
            (chr_res h 𝒱.le 𝒱.σ.deep i (W.uS.artin_section _))
      intro a c ne
      have := ArtinAllFields.Sheet.LevelChange₄.distinct W.hT.toFull on.near.seed unr hw (mt T.mem_primes.2 m) (isFrob_frob w) a c ne
      rwa [← residue_ne_zero_iff_isUnit, map_sub, e, e, ← map_sub, residue_ne_zero_iff_isUnit] at this
  have hy : 𝒜.Sends (𝒱.c.comp 𝒱.f) y := ⟨h.le, t, o⟩
  have e := dn_eq h hy 𝒱.le W 𝒱.σ.deep near.seed
  have uy := torus_unr (locPt 𝒜 𝒱.le) t deep
  have ce : x.centre = y.centre := by
    rw [centre_unr W.uS W.le on.near.seed.eis_le unr, ← e, ← centre_unr W.uS W.le _ uy]
    exact (dict hy ⟨𝒱.ready.base, deep, W.hT.l1⟩ (𝒜.ι.comp (lower _ b le)) (congrArg (GPt.map · 𝒜.ι) (universalPoint_map_lower _ b le)) (Point.ker_ofPrime _)).1
  have oy := (hy.on H.one (H.ih F (.inl rfl) T' deep W.hT n le_rfl) 𝒱.ready.std 𝒱.ready.base le deep W.hT (.of_complete (ce ▸ on.near.seed))
    (ce ▸ chain) (spans 𝒱) (by simp [(hull 𝒱).last]) (hull 𝒱).p_reg).1
  rwa [(W.isRaise oy uy (e ▸ near)).unique W.PS W.theory_upTo W.le on.near unr (W.isRaise on unr near).roots e]

theorem up_spec {σ' : Spot Th T' j} {e' : σ'.Seed} (U : 𝒱.e.Up e') : IsLocalHom (𝒱.k.comp U.onX) ∧ IsLocalHom (𝒱.ω.comp U.onΛ) ∧
    𝒜.Sends (𝒱.c.comp 𝒱.f) ((σ'.δ.map e'.φ).map (𝒱.k.comp U.onX)) ∧ ∀ x w, 𝒱.ω (U.onΛ (σ'.π x)) = Ideal.Quotient.mk _ w →
      𝒱.k (U.onX (e'.φ x)) - 𝒱.c w ∈ (Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici j)).map 𝒱.c := by
  have := U.isLocalHom
  have : IsLocalHom U.onΛ := .of_surjective _ (𝒱.σ.onto.forall.2 fun x => ⟨_, U.onΛ_toB x⟩)
  have e : (𝒱.σ.δ.map 𝒱.e.φ).map 𝒱.k = dn T ((σ'.δ.map e'.φ).map (𝒱.k.comp U.onX)) := by
    rw [dn_map, dn_map, dn, ← U.δ_eq]
    exact RingHom.ext fun μ => congrArg 𝒱.k (U.onX_toB _).symm
  refine ⟨inferInstance, inferInstance, sends_up 𝒱 H ⟨H.one, H.two, 𝒱.σ.large, σ'.large, U.le⟩ σ'.deep (on_local H.one σ'.large e'.sheet.on _)
    (by rw [Pt.centre_map]; exact e'.chain) (unr_map U.unrX 𝒱.k) (e ▸ (on_local H.one 𝒱.σ.large 𝒱.e.sheet.on _).near) (e ▸ 𝒱.sends), fun x w h => ?_⟩
  obtain ⟨y, hy⟩ := 𝒱.σ.onto (U.onΛ (σ'.π x))
  have m : U.onX (e'.φ x) - 𝒱.e.φ y ∈ RingHom.ker 𝒱.e.ρ := by rw [RingHom.sub_mem_ker_iff, ← U.onD_ρ, e'.comm, U.onD_ψ, 𝒱.e.comm, hy]
  simpa only [map_sub, sub_add_sub_cancel] using add_mem (Ideal.mem_comap.1 (ker_ρ 𝒱 (H.one.hypU 𝒱.σ.large) m)) (𝒱.comm y w (hy ▸ h))

theorem exists_adm (Γ : GenericLocalData Th 𝒜) {g : Γ.C →+* 𝒱.C} (hg : g.comp Γ.c = 𝒱.c.comp 𝒱.f) {Q} (aux : T ∈ auxiliaryLevels (n + 1) b S Q) {a : S.H}
    (suits : Suits (z.comap 𝒜.ι) a) {a' : T.H} (mem : a' ∈ T.U) (old : T.mapH S le_rfl a' = a)
    (new : ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} a' = T.loc v.1.place τ) {m f₀} (ord : Γ.Order Q m (Γ.u a ^ m * f₀)) :
    ∃ f₁, 𝒱.e.φ (𝒱.σ.u (Fin.last _) a') ^ m * f₁ ∈ 𝒱.e.Adm ∧ 𝒱.k f₁ = g (Γ.j f₀) := by
  have W : LevelRaising₂.Two Th S T := ⟨H.one, H.two, Γ.ready.large, 𝒱.σ.large, 𝒱.le⟩
  have ih := H.ih F (.inl rfl) S Γ.ready.deep W.hS n le_rfl
  have : IsLocalHom g := ((local_hom_TFAE g).out 1 3).2 (by rw [← Γ.max, Ideal.map_map, hg, ← Ideal.map_map, 𝒱.max])
  have oΓ : Th.IsPointOfSheet Γ.x := Γ.sheet.on
  have o₀ := on_local H.one W.hS oΓ (g.comp Γ.j)
  have on := on_local H.one W.hT 𝒱.e.sheet.on 𝒱.k
  have unr := torus_unr (InitialPoints₂.isLocPt 𝒜) 𝒱.sends.torus 𝒱.σ.deep
  have e := dn_eq (x := Γ.x.map (g.comp Γ.j)) (hg ▸ sends_map Γ.sends g) 𝒱.sends le_rfl W Γ.ready.deep o₀.near.seed
  have sd := on.near.seed
  rw [centre_unr W.uS W.le sd.eis_le unr, e, Pt.centre_map] at sd
  obtain ⟨y, ra, ey⟩ := ArtinAllFields.Sheet.LevelChange₄.exists_isRaise W.PS W.theory_upTo W.le oΓ sd
  have oy : Th.IsPointOfSheet y := (H.two.levels W.hS W.hT W.le y (ra.near W.PS W.le (ey ▸ sd)) ra.unr _ rfl ra.low.near).on_iff.2 ⟨ra.low, ra.roots⟩
  have eq := (ra.map W.PS (g := g.comp Γ.j) (by rw [dn_map, ey]; exact o₀.near)).unique W.PS W.theory_upTo W.le on.near unr
    (W.isRaise on unr (e ▸ o₀.near)).roots (by rw [e, dn_map, ey])
  have ce : (𝒱.σ.δ.map 𝒱.e.φ).centre = y.centre := by rw [← Pt.centre_map _ 𝒱.k, eq, Pt.centre_map]
  obtain ⟨X, _, _, x : Pt O (T.Tor (n + 2)) X, sh, cx⟩ := exists_isSheet (δ := .univ O _) H.one W.hT y.centre oy.near.seed
  have ox : Th.IsPointOfSheet x := sh.on
  obtain ⟨g₁, rfl : x.map g₁ = y, -⟩ := sh.lift _ y oy cx.ge
  obtain ⟨g₂, e₂ : x.map g₂ = _, -⟩ := sh.lift _ (𝒱.σ.δ.map 𝒱.e.φ) 𝒱.e.sheet.on (ce.le.trans cx.ge)
  have l₁ : IsLocalHom g₁ := sheet_local H.one W.hT sh cx
  have comm : 𝒱.k.comp g₂ = (g.comp Γ.j).comp g₁ := (sh.lift _ ((𝒱.σ.δ.map 𝒱.e.φ).map 𝒱.k) on
    ((Pt.centre_map_le ..).trans (ce.le.trans cx.ge))).unique (congrArg 𝒱.k.comp e₂) eq.symm
  obtain ⟨f, ef, adm, pw⟩ := ord.2 T aux W.le X x g₁ sh l₁ ra.unr ey
  have eu : g₁ (x.chr (T.emb (.last _) a') - 1) = Γ.u a := by
    rw [GenericLocalData.u, ArtinAllFields.Sheet.apply_u, map_sub, map_one, ← old, ← ey]
    exact congrArg (·.1 - 1) (LevelRaising₂.dl_eq_dl_dn_mapH ra.unr new _)
  obtain ⟨t, ht⟩ : ∃ t, (T.GlobalCharacterIdeal O (.last _)).map x = Ideal.span {t} := by
    choose c _ hc using ox.near.seed.exists_isT W.hT
    refine ⟨x.chr (T.emb (.last _) (c (.last _))) - 1, le_antisymm ((H.one.globalCharacterIdeal_le_sup_span W.hT ox.near (fun j => hc j.succ) _).trans ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (ArtinAllFields.Sheet.map_globalCharacterIdeal_le_iff.1 le_rfl _ (hc _).1))⟩
    simp [ox.eq_bot]
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.1 (ArtinAllFields.Sheet.map_globalCharacterIdeal_le_iff.1 ht.le a' mem)
  obtain ⟨v, hv⟩ : Γ.u Γ.a ∣ g₁ t := by
    have := (W.map_IU_le_iff_dn oy ra.unr ra.low.near (.last _) (Ideal.span {Γ.u Γ.a})).2
      (fun i k => by rw [Fin.last_le_iff.1 k, ey, Γ.map_IU_last_eq_span_u H.one ih]) _ le_rfl
    rwa [ArtinAllFields.Sheet.map_pt, ht, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton] at this
  have ua : Γ.u a = Γ.u Γ.a * (v * g₁ γ) := by rw [← eu, hγ, map_mul, hv, mul_assoc]
  have br : IsUnit (Γ.diamondElement₂ a) := by
    obtain ⟨s, -, r, hr, fr, -⟩ := LevelRefinement.exists_fraction (z := z.comap 𝒜.ι) Γ.ready ((Ideal.map_le_iff_le_comap (f := 𝒜.ι) (K := z.ker)).1 ((I0_le 𝒱).trans 𝒱.centre.le)) suits
    have un (y) (k : y ∉ (z.comap 𝒜.ι).ker) : IsUnit (Γ.c.comp 𝒜.ι y) := .of_map g _ (by
      rw [← RingHom.comp_apply, ← RingHom.comp_assoc, hg]
      exact IsUnit.map 𝒱.c (not_not.1 fun u => k (𝒱.centre.le u)))
    exact isUnit_of_mul_isUnit_right (fr _ _ un ▸ un r hr)
  have un : IsUnit (v * g₁ γ) := by
    have := res_eq.2 (Ideal.mem_of_dvd _ (Γ.law_mod_p H.one ih suits.mem) (p_max Γ.sends))
    rw [← residue_ne_zero_iff_isUnit, ← this, residue_ne_zero_iff_isUnit, ua, ← pow_one (Γ.u Γ.a), Γ.lead_eq H.one ih] at br
    exact .of_map Γ.j _ (isUnit_of_mul_isUnit_left br)
  rw [ht, ← Ideal.span_singleton_mul_right_unit (IsUnit.of_map g₁ _ (isUnit_of_mul_isUnit_right un)), ← hγ, Ideal.span_singleton_pow] at pw
  obtain ⟨f₁, rfl⟩ := Ideal.mem_span_singleton.1 pw
  obtain ⟨_, co, -⟩ := Γ.coordX H.one ih
  have := Box.frame_isDomain co.isFrame
  have ne : Γ.u a ≠ 0 := ua ▸ mul_ne_zero (by simpa using Box.frame_notMem co.isFrame (V := ∅) (i := 1) id) un.ne_zero
  rw [map_mul, map_pow, eu] at ef
  refine ⟨g₂ f₁, ?_, mul_left_cancel₀ (pow_ne_zero m ne) ef ▸ RingHom.congr_fun comm f₁⟩
  have := isSheet_noetherian H.one W.hT sh
  have := isSheet_noetherian H.one W.hT 𝒱.e.sheet
  have := adm_map H.one W.hT ox g₂ (e₂ ▸ 𝒱.e.sheet.on) adm
  rw [map_mul, map_pow, map_sub, map_one, ← Pt.coe_chr_map, e₂] at this
  rwa [Spot.u, map_sub, map_one]

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
