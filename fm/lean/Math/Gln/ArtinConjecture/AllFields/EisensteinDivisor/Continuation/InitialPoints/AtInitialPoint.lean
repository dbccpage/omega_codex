import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Level
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinAllFields.Sheet.LevelChange₄ (dn dl dl_dn_eq_dl_mapH dn_map unr_map centre_unr)
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {R X : Type} [CommRing R] [CommRing X] {𝒜 : Base O (n + 1) b S} {f : 𝒜.A →+* R}

theorem pow_dvd_back [IsDomain R] (g : X →+* R) {d} (ne : g d ≠ 0) (h : ((Ideal.span {d}).map g).comap g = .span {d}) (k : ℕ) :
    ∀ w, g d ^ k ∣ g w → d ^ k ∣ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro w dv
    rw [pow_succ'] at dv ⊢
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (h.le (Ideal.mem_comap.2
      (Ideal.mem_of_dvd _ (dvd_of_mul_right_dvd dv) (Ideal.mem_map_of_mem g (Ideal.mem_span_singleton_self d)))))
    rw [map_mul, mul_dvd_mul_iff_left ne] at dv
    exact mul_dvd_mul_left d (ih w dv)

structure Base.AtSeed [IsLocalRing R] (𝒜 : Base O (n + 1) b S) (f : 𝒜.A →+* R) (y : Pt O (S.Tor (n + 2)) R) : Prop where
  sends : 𝒜.Sends f y
  seed : S.IsSeedPt y.centre
  chain : S.IsChain (S.ratios y.centre)
  cone : f (𝒜.P.t (.last n)) = 0
  spans : (𝒜.P.map ((residue R).comp f)).Spans

variable [IsLocalRing X] {x : Pt O (S.Tor (n + 2)) X} {a : S.H}

theorem isSheet_prime (P : Th.ComplexesTheorems) (hS : S.Large) (h : Th.IsSheet (.univ O _) x) (ha : S.IsChartUnit x.centre (.last _) a) :
    IsDomain X ∧ Prime (x (S.u O _ a)) := by
  have := ArtinAllFields.Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p O)
  have := FFinite.of_completeNoetherianLocal p O
  obtain ⟨R, _, _, (y : Pt O _ R), g, (ch : S.IsChart y), -, -, (rfl : y.map g = x), su, k : _ = Th.sheet y⟩ :=
    isSheet_chart P hS (δ := .univ O _) (RingHom.Flat.id _) (.of_bijective Function.bijective_id) h
  have := IsLocalHom.of_surjective g su
  rw [Pt.centre_map] at ha
  choose c _ hc using ch.near.seed.exists_isT hS
  have reg := P.regular hS ch (a := fun j => if j = .last n then a else c j.succ) fun j => by
    split_ifs with e; exacts [e ▸ ha, hc _]
  have r1 := (reg {(Fin.last n).succ}).1
  have r2 := (reg ∅).2 (Fin.last n).succ id
  rw [Set.image_singleton] at r1
  rw [Fin.cons_succ, if_pos rfl, Fin.succ_last, ← ArtinAllFields.Sheet.apply_u] at r1 r2
  have : (RingHom.ker g).IsPrime := k ▸ (P.isPrime hS ch).1
  refine ⟨(RingHom.quotientKerEquivOfSurjective su).symm.toMulEquiv.isDomain, (Ideal.span_singleton_prime fun z =>
    r2 (Ideal.mem_sup_left (Ideal.mem_sup_left (k.le z)))).1 ?_⟩
  have := (Ideal.Quotient.isDomain_iff_prime (Th.sheet y ⊔ Ideal.span {y (S.u O _ a)})).1
    (Box.frame_isDomain (IsCoord.isFrame (τ := ![]) ⟨r1, finZeroElim, fun _ _ => finZeroElim⟩))
  have := Ideal.map_isPrime_of_surjective su (H := this) (k.trans_le le_sup_left)
  rwa [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker g).2 k.ge, bot_sup_eq, Ideal.map_span, Set.image_singleton] at this

theorem isSheet_flat [IsLocalRing R] (P : Th.ComplexesTheorems) (hS : S.Large) (h : Th.IsSheet (.univ O _) x) {g : X →+* R}
    (h' : Th.IsSheet (.univ O _) (x.map g)) : g.Flat := by
  have ex {X : Type} [CommRing X] [IsLocalRing X] {x : Pt O (S.Tor (n + 2)) X} (h : Th.IsSheet (.univ O _) x) :
      ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (u : Pt O (S.Tor (n + 2)) B),
        AdicCompletionLimits.IsLocalisedAdicCompletion ((S.eis O _).map (Pt.univ O _)) x.centre.primeCompl u ∧ S.Near u ∧
          ∃ q : B →+* X, q.comp u = x ∧ Function.Surjective q ∧ RingHom.ker q = Th.sheet u := by
    obtain ⟨B, _, u, c⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion ((S.eis O _).map (Pt.univ O _)) x.centre.primeCompl
    obtain ⟨_, -⟩ := c.isLocalRing (Ideal.map_le_of_le_comap h.on.near.seed.eis_le)
    exact ⟨B, _, ‹_›, u, c, (Sh.comap_eq_and_near_of_isCpl (𝔰 := x.centre) (δ := .univ O _) h.on.near.seed c).2, Sh.exists_surjective_ker_eq_sheet P hS h c⟩
  obtain ⟨B, _, _, u, c, nr, q, e, su, k⟩ := ex h
  obtain ⟨B', _, _, u', c', nr', q', e', su', k'⟩ := ex h'
  obtain ⟨v, rfl⟩ := c.lift ⟨c'.complete, fun a m => c'.isUnit a fun z => m (x.centre_map_le g z)⟩
  have := c'.noetherian
  obtain ⟨g', cm, fl⟩ := Sh.flat_base (c.flat_of_comp c'.le_jacobson c'.flat) su su'
    (by rw [k, k']; exact ((P.atLevel hS _).sheet_map u v nr nr').symm)
  rwa [(h.lift R (x.map g) h'.on (x.centre_map_le g)).unique (y₁ := g) (y₂ := g') rfl (by rw [← e', ← e]; exact RingHom.ext fun _ => cm _)]

theorem spans_of_map {k K : Type} [Field k] [Field K] (g : k →+* K) {P : GPt F n k} (h : (P.map g).Spans) : P.Spans := by
  by_contra ne
  obtain ⟨ℓ, nz, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
  let L : Mat n K →ₗ[K] K := ∑ i, ∑ l, g (ℓ (.single i l 1)) • Matrix.entryLinearMap K K i l
  have e (y : Mat n k) : L (y.map g) = g (ℓ y) := by
    conv_rhs => rw [show y = ∑ i, ∑ l, y i l • Matrix.single i l (1 : k) by simpa using y.matrix_eq_sum_single]
    simp [L, -Matrix.smul_single, mul_comm]
  have z : L = 0 := LinearMap.ext_on h (Set.forall_mem_image.2 fun a m =>
    (e _).trans ((map_eq_zero g).2 (le (Submodule.subset_span ⟨a, m, rfl⟩))))
  exact nz (LinearMap.ext fun y => (map_eq_zero g).1 (by rw [← e, z]; rfl))

variable (𝒜) in
theorem Base.sends_comp [IsCNL R] [Algebra O R] (deep : S.IsDeep) (π : 𝒜.A →ₐ[O] R) (loc : IsLocalHom π.toRingHom) {P}
    (e : 𝒜.P.map π.toRingHom = P) {g : R →+* X} (hp : (p : X) ∈ maximalIdeal X) (ht : ∀ j, g (P.t j) ∈ maximalIdeal X)
    (tor : P.ToTorus b S (algebraMap O _) g x) (ord : (P.map g).InOrder S x.chr (maximalIdeal X)) : 𝒜.Sends (g.comp π.toRingHom) x := by
  subst e
  exact ⟨(InitialPoints₂.I0_eq 𝒜).trans_le (Box.ideal_le.2 (Fin.cases (by simpa using hp) ht)),
    (𝒜.isLocPt.toTorus_comp deep π.toRingHom g).1 (by rwa [show π.toRingHom.comp (algebraMap O _) = _ from π.comp_algebraMap]), ord⟩

namespace Base.AtSeed
variable {u : 𝒜.A →+* X} (s : 𝒜.AtSeed u x) (r : Ready (n + 1) b S)
include s r

theorem isT_iff (ha : a ∈ S.U) : S.IsChartUnit x.centre (.last _) a ↔ IsUnit ((𝒜.P.map u).lastTriple S a) :=
  InitialPoints₂.isT_last s.sends le_rfl r.toOk s.seed.seed s.chain ha

theorem sep (g : X →+* R) : ∀ w ∈ S.primes, Deep w → (𝒜.P.map (g.comp u)).Sep w := fun w m d i l ne => by
  have := (InitialPoints₂.sep s.sends le_rfl r.toOk s.seed.seed w m d ne).map g
  rwa [map_sub] at this

theorem map_triple (g : X →+* R) (a) : g ((𝒜.P.map u).lastTriple S a) = (𝒜.P.map (g.comp u)).lastTriple S a := by
  obtain ⟨d, hd, _, h⟩ := Tm.exists_frac (a := a) r.deep (InitialPoints₂.pt_le s.sends.le) fun v d => .inr (s.sep r (residue X) v v.2 d)
  have un (y) (m : y ∉ (InitialPoints₂.pt u).ker) : IsUnit (u (𝒜.ι y)) := (residue_ne_zero_iff_isUnit _).1 m
  refine ((un d hd).map g).mul_left_cancel ?_
  rw [← map_mul]
  exact (congrArg g (h X (u.comp 𝒜.ι) un)).trans (h R ((g.comp u).comp 𝒜.ι) fun y m => (un y m).map g).symm
end Base.AtSeed

namespace GenericLocalData
variable (Γ : GenericLocalData Th 𝒜) [IsCNL R]

theorem atSeed : 𝒜.AtSeed Γ.c (Γ.x.map Γ.j) :=
  have e := Γ.cmp.comap.trans (InitialPoints₂.I0_eq 𝒜).symm
  have g := InitialPoints₂.generic Γ.ready e Γ.sends
  ⟨Γ.sends, g.1.1, g.2.1, Γ.cmp.last, ((InitialPoints₂.isSeed Γ.ready e).spans Γ.ready.toOk).1⟩

variable (f) in
structure Roof : Type 1 where
  {W : Type}
  [ringW : CommRing W]
  [localW : IsLocalRing W]
  [noethW : IsNoetherianRing W]
  u : 𝒜.A →+* W
  toC : W →+* Γ.C
  toR : W →+* R
  toR_local : IsLocalHom toR
  toC_u : toC.comp u = Γ.c
  toR_u : toR.comp u = f
  cone : u (𝒜.P.t (.last n)) = 0
  complete : IsAdicComplete (𝒜.AugmentationIdealModP.map u) W
  dense : ∀ w, RegAt u (𝒜.AugmentationIdealModP.map u) ((maximalIdeal W).comap u) w
attribute [instance] Roof.ringW Roof.localW Roof.noethW Roof.toR_local Roof.complete

theorem nonempty_roof_of_le_comap (le : 𝒜.AugmentationIdealModP ≤ (maximalIdeal R).comap f) (cone : f (𝒜.P.t (.last n)) = 0) : Nonempty (Γ.Roof f) := by
  obtain ⟨V, _, _, _, q, -, su, k⟩ := AdicCompletionLimits.exists_quot (le_maximalIdeal (RingHom.ker_ne_top Γ.c))
  obtain ⟨c, hc⟩ := AdicCompletionLimits.exists_factor su k.le
  obtain ⟨f, rfl⟩ := AdicCompletionLimits.exists_factor (g := f) su (by rwa [k, Γ.ker_c, Ideal.span_singleton_le_iff_mem])
  obtain ⟨W, _, u, h⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion (𝒜.AugmentationIdealModP.map q) ((maximalIdeal R).comap f).primeCompl
  have le' : 𝒜.AugmentationIdealModP.map q ≤ (maximalIdeal R).comap f := Ideal.map_le_of_le_comap le
  obtain ⟨_, mx, cm⟩ := h.isLocalRing le'
  have := h.noetherian
  obtain ⟨toC, rfl⟩ := h.lift (y := c) ⟨by rw [Ideal.map_map, ← hc, Γ.max]; infer_instance, su.forall.2 fun a m => not_not.1 fun z =>
    m (le ((Γ.cmp.comap.trans (InitialPoints₂.I0_eq 𝒜).symm).le (hc ▸ z)))⟩
  obtain ⟨toR, rfl⟩ := h.lift (y := f) ⟨ArtinAllFields.complete_of_le (J := maximalIdeal R) inferInstance (IsNoetherian.noetherian _)
    ((Ideal.map_le_of_le_comap le').trans Ideal.le_radical), fun _ => not_not.1⟩
  refine ⟨⟨u.comp q, toC, toR, ((local_hom_TFAE toR).out 1 3).2 (by rw [← mx, Ideal.map_map]; exact Ideal.map_comap_le), hc.symm, rfl,
    (congrArg u (k.ge Γ.atSeed.cone)).trans u.map_zero, by rw [← Ideal.map_map]; exact h.complete, fun w i => ?_⟩⟩
  obtain ⟨s, m, r, e⟩ := h.dense w i
  obtain ⟨s, rfl⟩ := su s
  obtain ⟨r, rfl⟩ := su r
  exact ⟨s, not_not.2 (h.isUnit _ m), r, by rwa [← Ideal.map_map]⟩

variable {Γ} in
theorem Roof.comap_pow (L : Γ.Roof f) (k : ℕ) : (maximalIdeal Γ.C ^ k).comap L.toC = 𝒜.AugmentationIdealModP.map L.u ^ k := by
  have le : 𝒜.AugmentationIdealModP.map L.u ^ k ≤ (maximalIdeal Γ.C ^ k).comap L.toC := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_map, L.toC_u, Γ.max]
  refine le.antisymm' fun w m => ?_
  obtain ⟨s, un, r, e⟩ := L.dense w k
  have := (Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ _ m)).1 (le e)
  rw [← Ideal.mem_comap, Ideal.comap_comap, L.toC_u, Γ.comap_pow] at this
  refine (Ideal.unit_mul_mem_iff_mem _ (not_not.1 un)).1 ((Submodule.sub_mem_iff_left _ ?_).1 e)
  simpa [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, L.cone] using Ideal.mem_map_of_mem L.u this

variable {Γ} in
theorem Roof.injective (L : Γ.Roof f) : Function.Injective L.toC := (injective_iff_map_eq_zero _).2 fun w z =>
  L.complete.toIsHausdorff.haus w fun k => by rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← L.comap_pow, Ideal.mem_comap, z]; exact zero_mem _

variable {Γ} in
theorem Roof.p_dvd (L : Γ.Roof f) : (p : L.W) ∈ nonZeroDivisors _ ∧ ∀ (k : ℕ) w, (p : Γ.C) ^ k ∣ L.toC w → (p : L.W) ^ k ∣ w := by
  have := Box.frame_isDomain Γ.coord.isFrame
  have := L.injective.isDomain
  have c1 : (maximalIdeal Γ.C).comap L.toC = 𝒜.AugmentationIdealModP.map L.u := by simpa using L.comap_pow 1
  have pr : (𝒜.AugmentationIdealModP.map L.u).IsPrime := c1 ▸ inferInstance
  have fr : IsFrame (Matrix.vecCons (p : L.W) (L.u ∘ Fin.init 𝒜.P.t)) := by
    have co := Γ.coord.isFrame.coeff
    rw [← CollisionDescent.map_I0 Γ.atSeed.cone, Γ.max] at co
    constructor <;> rw [← CollisionDescent.map_I0 L.cone]
    · exact pr
    intro k P hP m d
    rw [← c1, Ideal.mem_comap, ← MvPolynomial.coeff_map]
    rw [← L.comap_pow, Ideal.mem_comap, MvPolynomial.map_eval] at m
    refine co k _ (hP.map _) ?_ d
    rwa [show Matrix.vecCons (p : Γ.C) (Γ.c ∘ Fin.init 𝒜.P.t) = L.toC ∘ Matrix.vecCons (p : L.W) (L.u ∘ Fin.init 𝒜.P.t) from
      funext (Fin.cases (by simp) (by simp [← L.toC_u]))]
  have pp : Prime (p : L.W) := InitialPoints₂.prime_of_frame fr 0
  rw [← map_natCast L.toC]
  refine ⟨mem_nonZeroDivisors_of_ne_zero pp.ne_zero, pow_dvd_back _ ((map_ne_zero_iff _ L.injective).2 pp.ne_zero) <|
    CollisionDescent.comap_map_of_dense L.comap_pow (fun r k => ?_) ((Ideal.span_singleton_prime pp.ne_zero).2 pp)
      (by simpa using Ideal.mem_map_of_mem L.u (InitialPoints₂.p_mem 𝒜))⟩
  obtain ⟨s, m, a, e⟩ := Γ.dense r k
  refine ⟨L.u s, ?_, L.u a, by rwa [← L.toC_u] at e⟩
  rwa [← c1, ← Ideal.mem_comap, Ideal.comap_comap, L.toC_u, Γ.cmp.comap, ← InitialPoints₂.I0_eq]

variable (f x) in
structure Link (j : X →+* R) : Type 1 extends Γ.Roof f where
  {Z : Type}
  [ringZ : CommRing Z]
  [localZ : IsLocalRing Z]
  y : Pt O (S.Tor (n + 2)) Z
  k : Z →+* W
  gen : Z →+* Γ.X
  toX : Z →+* X
  k_local : IsLocalHom k
  sheet : Th.IsSheet (.univ O _) y
  centre : y.centre = x.centre
  atSeed : 𝒜.AtSeed u (y.map k)
  gen_y : y.map gen = Γ.x
  toX_y : y.map toX = x
  toC_k : ∀ z, toC (k z) = Γ.j (gen z)
  toR_k : ∀ z, toR (k z) = j (toX z)
attribute [instance] Link.ringZ Link.localZ Link.k_local

variable {j : X →+* R} (P : Th.ComplexesTheorems)
include P

theorem nonempty_link [IsLocalHom j] (ih : Th.IsGalois S n) (on : Th.IsPointOfSheet x) (s : 𝒜.AtSeed f (x.map j)) : Nonempty (Γ.Link f x j) := by
  obtain ⟨L⟩ := Γ.nonempty_roof_of_le_comap s.sends.le s.cone
  have r := Γ.ready
  have sep (w) (m : w ∈ S.primes) (d : Deep w) : (𝒜.P.map L.u).Sep w := fun i l ne => .of_map L.toR _ (by
    rw [map_sub]; exact (L.toR_u.symm ▸ s).sep r (.id _) w m d ne)
  have ht (i) := Ideal.mem_map_of_mem L.u (InitialPoints₂.t_mem 𝒜 i)
  obtain ⟨v, ⟨tor, ord⟩, -⟩ := 𝒜.isLocPt.existsUnique_inOrder r.deep (algebraMap O _) L.u _ ht sep
  have key {R : Type} [CommRing R] [IsCNL R] {g : L.W →+* R} {f y} (s : 𝒜.AtSeed f y) (e : g.comp L.u = f) : v.map g = y := by
    subst e
    refine (𝒜.isLocPt.existsUnique_inOrder r.deep (algebraMap O _) (g.comp L.u) (maximalIdeal R) (fun j => s.sends.le (InitialPoints₂.t_mem 𝒜 j))
      (s.sep r (.id _))).unique ⟨tor.map g, fun w m d i => ?_⟩ ⟨s.sends.torus, s.sends.order⟩
    have := Ideal.map_le_of_le_comap (K := (maximalIdeal R).comap g) s.sends.le (ord w m d i)
    rwa [Ideal.mem_comap, map_sub] at this
  have eR := key s L.toR_u
  have eC := key Γ.atSeed L.toC_u
  have ce : v.centre = (x.map j).centre := by rw [← eR, Pt.centre_map]
  have le : 𝒜.AugmentationIdealModP.map L.u ≤ maximalIdeal _ := (IsAdicComplete.le_jacobson_bot _).trans (jacobson_eq_maximalIdeal _ bot_ne_top).le
  have sW : 𝒜.AtSeed L.u v := by
    refine ⟨⟨Ideal.le_comap_of_map_le le, tor, fun w m d i => le (ord w m d i)⟩, ce ▸ s.seed, ce ▸ s.chain, L.cone, ?_⟩
    exact spans_of_map (ResidueField.map L.toR) (L.toR_u.symm ▸ s).spans
  have eis : S.eis O _ ≤ (𝒜.AugmentationIdealModP.map L.u).comap v := Fld.Lev.eis_le_iff.2 ⟨by simpa using Ideal.mem_map_of_mem L.u (InitialPoints₂.p_mem 𝒜), fun i a ha => by
    obtain ⟨Q, _, _, _, q, -, -, k⟩ := AdicCompletionLimits.exists_quot le
    rw [Ideal.mem_comap, ← k, map_sub, RingHom.sub_mem_ker_iff]
    refine (CollisionDescent.chr_sum 𝒜.isLocPt r.deep (f := q.comp L.u) (fun j => k.ge (ht j)) (tor.map q)
      (fun w m d i => (RingHom.sub_mem_ker_iff q).1 (k.ge (ord w m d i))) i (a := a) (g := 1) (by rwa [map_one])).trans ?_
    simp [GPt.χ, 𝒜.isLocPt.one]⟩
  have ov := (sW.sends.on P ih r.std r.base le_rfl r.deep r.large ⟨ArtinAllFields.complete_of_le L.complete (IsNoetherian.noetherian _)
    ((Ideal.map_le_of_le_comap eis).trans Ideal.le_radical), sW.seed⟩ sW.chain sW.spans L.cone L.p_dvd.1).1
  rw [Pt.centre_map] at ce
  obtain ⟨Z, _, _, y : Pt O (S.Tor (n + 2)) Z, sh, cy : y.centre = _⟩ := exists_isSheet (δ := .univ O _) P r.large v.centre sW.seed
  have lg : (Γ.x.map Γ.j).centre ≤ y.centre := by rw [← eC, cy]; exact v.centre_map_le _
  obtain ⟨k, rfl : y.map k = v, -⟩ := sh.lift _ v ov cy.ge
  obtain ⟨gen, e₁, -⟩ := sh.lift _ Γ.x Γ.sheet.on ((Γ.x.centre_map Γ.j).ge.trans lg)
  obtain ⟨toX, e₂, -⟩ := sh.lift _ x on (cy.trans ce).ge
  exact ⟨⟨L, y, k, gen, toX, CollisionDescent.sheet_local P r.large sh cy, sh, cy.trans ce, sW, e₁, e₂,
    RingHom.congr_fun ((sh.lift _ (Γ.x.map Γ.j) (CollisionDescent.on_local P r.large Γ.sheet.on Γ.j) lg).unique (y₁ := L.toC.comp k) (y₂ := Γ.j.comp gen)
      eC (congrArg Γ.j.comp e₁)),
    RingHom.congr_fun ((sh.lift _ (x.map j) (CollisionDescent.on_local P r.large on j) ((x.centre_map_le j).trans (cy.trans ce).ge)).unique
      (y₁ := L.toR.comp k) (y₂ := j.comp toX) eR (congrArg j.comp e₂))⟩⟩

variable {Γ} in
theorem Link.u_dvd (L : Γ.Link f x j) (ha : S.IsChartUnit x.centre (.last _) a) :
    S.IsChartUnit Γ.x.centre (.last _) a ∧ ∀ (m : ℕ) z, Γ.u a ^ m ∣ L.gen z → L.y (S.u O _ a) ^ m ∣ z := by
  rw [← L.centre] at ha
  have t : S.IsChartUnit Γ.x.centre (.last _) a := by
    rw [← Γ.x.centre_map Γ.j, Γ.atSeed.isT_iff Γ.ready ha.1, ← L.toC_u, ← L.atSeed.map_triple Γ.ready]
    exact ((L.atSeed.isT_iff Γ.ready ha.1).1 (by rwa [Pt.centre_map])).map _
  obtain ⟨_, pr⟩ := isSheet_prime P Γ.ready.large Γ.sheet t
  obtain ⟨_, pz⟩ := isSheet_prime P Γ.ready.large L.sheet ha
  refine ⟨t, ?_⟩
  rw [GenericLocalData.u]
  rw [← L.gen_y] at pr ⊢
  exact pow_dvd_back L.gen pr.ne_zero (ArtinAllFields.Sheet.comap_map_of_flat (isSheet_flat P Γ.ready.large L.sheet (L.gen_y.symm ▸ Γ.sheet))
    ((Ideal.span_singleton_prime pz.ne_zero).2 pz) (by rw [Ideal.map_span, Set.image_singleton]; exact Ideal.span_singleton_ne_top pr.not_unit))
end GenericLocalData

open CollisionDescent in
theorem Base.AtSeed.sends_up [IsCNL R] {x : Pt O (T.Tor (n + 2)) R} (s : 𝒜.AtSeed f (dn S x)) (r : Ready (n + 1) b S) (W : LevelRaising₂.Two Th S T)
    (ih : Th.IsGalois T n) (deep : T.IsDeep) (on : Th.IsPointOfSheet x) (chain : T.IsChain (T.ratios x.centre)) (unr : T.Unr S x)
    (reg : (p : R) ∈ nonZeroDivisors R) : 𝒜.Sends f x := by
  have h := s.sends
  have near : S.Near (dn S x) := .of_complete s.seed
  have le := W.le
  obtain ⟨y, ⟨t, o⟩, -⟩ := (locPt 𝒜 le).existsUnique_inOrder deep (algebraMap O _) f (maximalIdeal _) (fun j => h.le (InitialPoints₂.t_mem 𝒜 j))
    fun w hw d => by
      by_cases m : w ∈ S.primes
      · exact sep_of_seed h le_rfl r.deep W.hS W.uS near.seed m d
      have hw := T.mem_primes.1 hw
      have e (i) : residue _ (dl x i (T.loc w.place (frob w)) : R) = residue _ (f (𝒜.P.χ i (frob w))) :=
        (res_eq.2 (ArtinAllFields.Sheet.LevelChange₄.up_dn W.uS W.le unr on.near.seed.eis_le (Iwasawa.of O _))).trans <|
          (congrArg (fun u : Rˣ => residue _ u.1) (ArtinAllFields.Sheet.LevelChange₄.dl_up_loc_eq_chr_glob W.le hw (frob w) (frob_mem w) i)).trans
            (chr_res h le_rfl r.deep i (W.uS.artin_section _))
      intro a c ne
      have := ArtinAllFields.Sheet.LevelChange₄.distinct W.hT.toFull on.near.seed unr hw (mt S.mem_primes.2 m) (isFrob_frob w) a c ne
      rwa [← residue_ne_zero_iff_isUnit, map_sub, e, e, ← map_sub, residue_ne_zero_iff_isUnit] at this
  have hy : 𝒜.Sends f y := ⟨h.le, t, o⟩
  have e := dn_eq h hy le_rfl W r.deep near.seed
  have uy := torus_unr (locPt 𝒜 le_rfl) t deep
  have ce : x.centre = y.centre := by
    rw [centre_unr W.uS W.le on.near.seed.eis_le unr, ← e, ← centre_unr W.uS W.le _ uy]
    exact (dict hy ⟨r.base, deep, W.hT.l1⟩ (𝒜.ι.comp (lower _ b le)) (congrArg (GPt.map · 𝒜.ι) (universalPoint_map_lower _ b le)) (Point.ker_ofPrime _)).1
  have oy := (hy.on W.one ih r.std r.base le deep W.hT (.of_complete (ce ▸ on.near.seed))
    (ce ▸ chain) s.spans s.cone reg).1
  rwa [(W.isRaise oy uy (e ▸ near)).unique W.PS W.theory_upTo W.le on.near unr (W.isRaise on unr near).roots e]

theorem GenericLocalData.exists_raise (Γ : GenericLocalData Th 𝒜) (W : LevelRaising₂.Two Th S T) (ih : Th.IsGalois T n) (deep : T.IsDeep)
    (sp : ∀ i l, i < l → BaseChange₃.Spares S T (S.ratios Γ.x.centre i l)) {𝒜' : Base O (n + 1) b T} (π : 𝒜'.A →ₐ[O] 𝒜.A)
    (loc : IsLocalHom π.toRingHom) (e : 𝒜'.P.map π.toRingHom = 𝒜.P) :
    ∃ x : Pt O (T.Tor (n + 2)) Γ.X, Th.IsPointOfSheet x ∧ T.Unr S x ∧ dn S x = Γ.x ∧ 𝒜'.AtSeed (Γ.c.comp π.toRingHom) (x.map Γ.j) := by
  have oΓ : Th.IsPointOfSheet Γ.x := Γ.sheet.on
  have rs : T.ratios (ArtinAllFields.Sheet.LevelChange₄.levelRaisedIdeal W.le Γ.x.centre) = _ := LevelRaising₂.ratios_up (y := Γ.x) W.uT W.le
  have sd : T.IsSeedPt (ArtinAllFields.Sheet.LevelChange₄.levelRaisedIdeal W.le Γ.x.centre) := ⟨Ideal.comap_isPrime _ _,
    (ArtinAllFields.Sheet.LevelChange₄.eis_up W.le Γ.x).trans (Ideal.comap_mono (Ideal.map_le_of_le_comap oΓ.near.seed.eis_le)),
    rs ▸ BaseChange₃.isSeed_up oΓ.near.seed.seed W.le sp⟩
  obtain ⟨y, ra, ey⟩ := ArtinAllFields.Sheet.LevelChange₄.exists_isRaise W.PS W.theory_upTo W.le oΓ sd
  have oy : Th.IsPointOfSheet y := (W.two.levels W.hS W.hT W.le y (ra.near W.PS W.le (ey ▸ sd)) ra.unr _ rfl ra.low.near).on_iff.2 ⟨ra.low, ra.roots⟩
  have on := CollisionDescent.on_local W.one W.hT oy Γ.j
  have ch : T.IsChain (T.ratios (y.map Γ.j).centre) := by
    rw [Pt.centre_map, centre_unr W.uS W.le oy.near.seed.eis_le ra.unr, ey, rs]
    exact fun i l h => (BaseChange₃.zeta_mem_down W.le (sp i l (by omega))).2 (Γ.generic.2.1 i l h)
  have s := Base.AtSeed.sends_up (f := Γ.c) (by rw [dn_map, ey]; exact Γ.atSeed) Γ.ready W ih deep on ch (unr_map ra.unr _) (InitialPoints₂.cmp_p Γ.cmp).2
  have e' : 𝒜'.P.map (Γ.c.comp π.toRingHom) = 𝒜.P.map Γ.c := e ▸ rfl
  exact ⟨y, oy, ra.unr, ey, 𝒜'.sends_comp deep π loc e (CollisionDescent.p_max s) (fun j => s.le (InitialPoints₂.t_mem 𝒜 j)) s.torus s.order, on.near.seed, ch,
    (congrArg (·.t (.last n)) e').trans Γ.atSeed.cone, by have := Γ.atSeed.spans; rwa [← e] at this⟩

end ArtinAllFields.EisensteinContinuation₃
