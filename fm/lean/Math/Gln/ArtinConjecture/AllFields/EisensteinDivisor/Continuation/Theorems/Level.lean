import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.AtInitialPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Refinement.Galois
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.LevelRefinement
open ArtinAllFields.Sheet.LevelChange₄ (dn dl centre_unr)
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {𝒜 : Base O (n + 1) b S} {𝒜' : Base O (n + 1) b T} {π : 𝒜'.A →ₐ[O] 𝒜.A} {l : S ≤ T}
  {Q : Finset F.Prime} {m : ℕ}

variable (π l) in
def Down : Prop := π.toRingHom.comp 𝒜'.ι = 𝒜.ι.comp (lower _ b l)

theorem Down.P_eq (h : Down π l) : 𝒜'.P.map π.toRingHom = 𝒜.P :=
  (congrArg (fun f : _ →+* _ => (upt _ b T).map f) h).trans (congrArg (GPt.map · 𝒜.ι) (universalPoint_map_lower _ b l))

theorem Down.loc (h : Down π l) : IsLocalHom π.toRingHom := ((local_hom_TFAE π.toRingHom).out 1 3).2 (by
  rw [← 𝒜'.max, Ideal.map_map, h, ringJacobson_eq_maximalIdeal]; exact map_maximalIdeal_le _)

theorem Down.point (h : Down π l) (z : Point 𝒜.A) : (z.comap 𝒜.ι).at l = (z.comap π.toRingHom).comap 𝒜'.ι :=
  congrArg (fun f => Point.mk (z.f.comp f)) (Eq.symm h)

theorem self_mem (r : Ready n b S) : S ∈ auxiliaryLevels n b S Q := ⟨le_rfl, Finset.subset_union_left, r⟩

theorem centre_c (Γ : GenericLocalData Th 𝒜) : (maximalIdeal Γ.C).comap Γ.c = 𝒜.AugmentationIdealModP := Γ.cmp.comap.trans (InitialPoints₂.I0_eq 𝒜).symm

theorem centre_Y (Γ : GenericLocalData Th 𝒜) : (maximalIdeal Γ.C).comap (Γ.c.comp 𝒜.ι) = I0 _ b S := by
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y (n + 1) b S) 𝒜.A := 𝒜.flat
  have : IsLocalHom (algebraMap (Y (n + 1) b S) 𝒜.A) := 𝒜.isStalk.2.1
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y (n + 1) b S) (B := 𝒜.A)
  rw [← Ideal.comap_comap, centre_c]
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝒜.A) _

theorem ker_pt (Γ : GenericLocalData Th 𝒜) : (InitialPoints₂.pt Γ.c).ker = I0 _ b S := (InitialPoints₂.ker_res (Γ.c.comp 𝒜.ι)).trans (centre_Y Γ)

variable (π) in
def Sim (Γ' : GenericLocalData Th 𝒜') (Γ : GenericLocalData Th 𝒜) (r' : Γ'.C) (r : Γ.C) : Prop :=
  ∀ (k : ℕ) s t, Γ'.c s * r' - Γ'.c t ∈ maximalIdeal _ ^ k → Γ.c (π s) * r - Γ.c (π t) ∈ maximalIdeal _ ^ k

theorem Sim.reg {Γ' : GenericLocalData Th 𝒜'} {Γ : GenericLocalData Th 𝒜} {r' r} (h : Sim π Γ' Γ r' r) {z : Ideal 𝒜.A} (reg : Γ'.Reg (z.comap π.toRingHom) r') :
    Γ.Reg z r := fun k => let ⟨s, a, t, e⟩ := reg k; ⟨π s, a, π t, h k s t e⟩

variable (H : Imports F Th n)
include H

theorem galois (r : Ready (n + 1) b S) : Th.IsGalois S n := H.ih F (.inl rfl) S r.deep r.large n le_rfl

variable (𝒜 l) in
theorem exists_down (r : Ready (n + 1) b T) : ∃ (𝒜' : Base O (n + 1) b T) (_ : GenericLocalData Th 𝒜') (π : 𝒜'.A →ₐ[O] 𝒜.A), Down π l := by
  obtain ⟨𝒜'⟩ := nonempty_base (O := O) (n := n + 1) (b := b) (S := T)
  obtain ⟨π, e, -⟩ := 𝒜'.existsUnique_hom (𝒜.ι.comp (lower _ b l))
  exact ⟨𝒜', (nonempty_divisorMap_of_isGalois 𝒜' H.one (galois H r) r).some, π, RingHom.ext e⟩

theorem u_dvd (Γ : GenericLocalData Th 𝒜) {a} (h : a ∈ S.U) : Γ.u Γ.a ∣ Γ.u a :=
  Ideal.mem_span_singleton.1 ((Γ.map_IU_last_eq_span_u H.one (galois H Γ.ready)).le (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, ⟨a, h, rfl⟩, rfl⟩)))

theorem u_prime (Γ : GenericLocalData Th 𝒜) : IsDomain Γ.X ∧ Prime (Γ.u Γ.a) :=
  isSheet_prime H.one Γ.ready.large Γ.sheet (by rw [← Γ.x.centre_map Γ.j, Γ.atSeed.isT_iff Γ.ready Γ.mem.1]; exact Γ.isUnit)

theorem dvd_u (Γ : GenericLocalData Th 𝒜) {a} (h : S.IsChartUnit Γ.x.centre (.last _) a) : Γ.u a ∣ Γ.u Γ.a := by
  obtain ⟨_, pr⟩ := u_prime H Γ
  exact pr.irreducible.dvd_symm (isSheet_prime H.one Γ.ready.large Γ.sheet h).2.irreducible (u_dvd H Γ h.1)

theorem persists {φ} (fam : IsFam (n := n) b S Th Q m φ) (hT : T ∈ auxiliaryLevels (n + 1) b S Q) (Γ : GenericLocalData Th 𝒜') {X : Type} [CommRing X]
    [IsLocalRing X] {x : Pt O (T.Tor (n + 2)) X} (sh : Th.IsSheet (.univ O _) x) (le : Γ.x.centre ≤ x.centre) :
    Th.Persists (auxiliaryLevels (n + 1) b S Q) m 0 T X x (φ T X x) := by
  have P := H.one
  have large := Γ.ready.large
  have chain : T.IsChain (T.ratios x.centre) := fun i k h => le (Γ.generic.2.1 i k h)
  obtain ⟨a, -, ha⟩ := sh.on.near.seed.exists_isT large (Fin.last _)
  obtain ⟨g, e : x.map g = Γ.x, -⟩ := sh.lift _ Γ.x Γ.sheet.on le
  obtain ⟨_, pr⟩ := isSheet_prime (a := a) P large Γ.sheet ⟨ha.1, fun i lt z k => ha.2 i lt (le z) (le k)⟩
  obtain ⟨_, px⟩ := isSheet_prime P large sh ha
  have dv := (pow_dvd_pow_of_dvd (dvd_u H Γ ⟨ha.1, fun i lt z k => ha.2 i lt (le z) (le k)⟩) m).trans (fam.ord T hT _ Γ)
  rw [GenericLocalData.u] at dv
  rw [← e] at pr dv
  rw [fam.map T hT x g sh.on chain (e ▸ Γ.sheet.on)] at dv
  exact ⟨fam.adm T hT x sh chain, Ideal.mem_of_dvd _ (pow_dvd_back g pr.ne_zero (ArtinAllFields.Sheet.comap_map_of_flat
    (isSheet_flat P large sh (e ▸ Γ.sheet)) ((Ideal.span_singleton_prime px.ne_zero).2 px)
    (by rw [Ideal.map_span, Set.image_singleton]; exact Ideal.span_singleton_ne_top pr.not_unit)) m _ dv)
    (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ (Ideal.subset_span (by exact ⟨_, ⟨a, ha.1, rfl⟩, rfl⟩))) m)⟩

theorem order (Γ : GenericLocalData Th 𝒜) {f} (h : Γ.IsVal Q m f) : Th.Persists (auxiliaryLevels (n + 1) b S Q) m 1 S Γ.X Γ.x f := by
  obtain ⟨φ, fam, rfl⟩ := h
  have P := H.one
  have hT := self_mem (Q := Q) Γ.ready
  refine ⟨persists H fam hT Γ Γ.sheet le_rfl, fun V hV l X' _ _ x' g sh' _ unr e => ?_⟩
  have W : LevelRaising₂.Two Th S V := ⟨P, H.two, hT.2.2.large, hV.2.2.large, l⟩
  obtain ⟨𝒜', Γ', π, D⟩ := exists_down 𝒜 l H hV.2.2
  have seed : V.IsSeedPt (x'.map g).centre := by rw [Pt.centre_map]; exact sh'.on.near.seed
  have ce := centre_unr W.uS l seed.eis_le unr
  rw [dn, e] at ce
  have rs : V.ratios (x'.map g).centre = _ := (congrArg _ ce).trans (LevelRaising₂.ratios_up (y := Γ.x) W.uT l)
  obtain ⟨y, oy, uy, ey, sy⟩ := Γ.exists_raise W (galois H hV.2.2) hV.2.2.deep (fun i k lt w hw _ c => by
    have c' : V.Collides (V.ratios (x'.map g).centre i k) w := fun a ha => by
      rw [rs]; simpa [BaseChange₃.down, Fld.Lev.Sd.lower_toCl] using c a ha
    exact (BaseChange₃.ratios_free W.hT.toFull seed lt.ne).2 w hw c') π D.loc D.P_eq
  obtain ⟨L⟩ := Γ'.nonempty_link P (galois H hV.2.2) oy sy
  have le' : Γ'.x.centre ≤ x'.centre := by
    rw [← L.gen_y, ← x'.centre_map g, ce]
    refine (L.y.centre_map_le _).trans ?_
    rw [L.centre, centre_unr W.uS l oy.near.seed.eis_le uy, ey]
  have chain : V.IsChain (V.ratios x'.centre) := fun i k h => le' (Γ'.generic.2.1 i k h)
  choose c _ hc using Γ.sheet.on.near.seed.exists_isT W.hS
  have := (Sh.sheet_dense P W.hS Γ.sheet).1
  have : IsAdicComplete (maximalIdeal Γ.X) Γ.X := (InitialPoints₂.sheet_coord P W.hS Γ.sheet Γ.generic.1 fun j => hc j.succ).2.2 ▸ Γ.sheet.on.near.complete
  have : IsCNL Γ.X := {}
  have on : Th.IsPointOfSheet (x'.map g) := CollisionDescent.on_local P W.hT sh'.on g
  refine ⟨φ V X' x', ?_, persists H fam hV Γ' sh' le'⟩
  rw [← fam.map V hV x' g sh'.on chain on]
  exact fam.lower S hT V hV l _ on (by rwa [Pt.centre_map]) unr _ e Γ.sheet.on Γ.generic.2.1

theorem reg_seeds (Γ : GenericLocalData Th 𝒜) {a} (mem : a ∈ S.U₀) (unit : IsUnit (Γ.diamondElement₂ a)) : ∃ s ∉ 𝒜.AugmentationIdealModP, ∀ z : Ideal 𝒜.A, z.IsPrime → 𝒜.AugmentationIdealModP ≤ z → s ∉ z →
    Γ.Reg z (Γ.diamondElement₂ a) ∧ ∀ Q m f₀, Γ.IsVal Q m (Γ.u a ^ m * f₀) → Γ.Reg z (Γ.j f₀) := by
  have r := Γ.ready
  obtain ⟨o, ho, seeds⟩ := seeds_open r
  obtain ⟨s, -, t, ht, frac, -⟩ := exists_fraction r (ker_pt Γ).ge
    (suits_of_isUnit r (InitialPoints₂.isSeed r (centre_c Γ)) ((centre_Y Γ).trans (ker_pt Γ).symm) mem unit)
  rw [ker_pt] at ht frac
  refine ⟨𝒜.ι (o * t), fun k => r.toClean.isPrime_I0.mul_notMem ho ht ((centre_Y Γ).le ((centre_c Γ).ge k)), fun z pr le ne => ?_⟩
  obtain ⟨z, rfl⟩ := GenericPointOpenness.exists_point pr
  rw [Point.mem_ker, map_mul, map_mul, mul_eq_zero, not_or] at ne
  have ce : (maximalIdeal z.k).comap z.f = z.ker := by rw [maximalIdeal_eq_bot]; rfl
  rw [← ce] at le ⊢
  have seed := seeds (InitialPoints₂.pt z.f) (InitialPoints₂.pt_le le) ((map_ne_zero (residue z.k)).2 ne.1)
  obtain ⟨sp, -, sep⟩ := seed.spans r.toOk
  obtain ⟨x, ⟨tor, ord⟩, -⟩ := 𝒜.isLocPt.existsUnique_inOrder r.deep (algebraMap O _) z.f (maximalIdeal _) (fun j => le (InitialPoints₂.t_mem 𝒜 j))
    fun w a c i k ne => .of_map (residue _) _ (by rw [map_sub]; exact sep w a c ne)
  have sends : 𝒜.Sends z.f x := ⟨le, tor, ord⟩
  obtain ⟨eis, rs, -⟩ := InitialPoints₂.dict sends le_rfl r.toOk
  rw [InitialPoints₂.at_self] at rs
  have sd : S.IsSeedPt x.centre := ⟨inferInstance, eis, rs ▸ seed.seed⟩
  have : IsCNL z.k := {}
  obtain ⟨L⟩ := Γ.nonempty_link (j := .id z.k) (x := x) H.one (galois H r)
    ⟨.of_complete sd, (Ideal.eq_bot_or_top _).resolve_right (H.one.sheet_ne_top r.large (.of_complete sd))⟩
    ⟨sends, sd, (rs ▸ seed.chain : S.IsChain (S.ratios x.centre)), ce.le (le (InitialPoints₂.t_mem 𝒜 _)), sp⟩
  have reg (w) : Γ.Reg ((maximalIdeal z.k).comap z.f) (L.toC w) := (L.dense w).map (.id _) L.toC (RingHom.congr_fun L.toC_u)
    (by simpa using (L.comap_pow 1).ge) fun y k u => k (RingHom.congr_fun L.toR_u y ▸ u.map L.toR)
  have br : L.toC ((𝒜.P.map L.u).lastTriple S a) = Γ.diamondElement₂ a := by rw [L.atSeed.map_triple r, L.toC_u]; rfl
  refine ⟨br ▸ reg _, fun Q m f₀ ⟨φ, fam, e⟩ => ?_⟩
  obtain ⟨t', dv⟩ := L.u_dvd (a := a) H.one (by
    rw [← L.centre, ← L.y.centre_map L.k, L.atSeed.isT_iff r mem.1]
    refine isUnit_of_dvd_unit (y := L.u (𝒜.ι t)) (Dvd.intro_left (L.u (𝒜.ι s)) (L.injective ?_)) (.of_map L.toR _ ?_)
    · rw [map_mul, br, ← RingHom.comp_apply L.toC, ← RingHom.comp_apply L.toC, L.toC_u]
      exact frac _ (Γ.c.comp 𝒜.ι) fun y k => not_not.1 fun u => k ((centre_Y Γ).le u)
    · rw [← RingHom.comp_apply, L.toR_u]; exact .mk0 _ ne.2)
  have nat := fam.map S (self_mem r) L.y L.gen L.sheet.on (by rw [L.centre, rs]; exact seed.chain) (L.gen_y.symm ▸ Γ.sheet.on)
  rw [L.gen_y, e] at nat
  obtain ⟨f, hf⟩ := dv m _ ⟨_, nat.symm⟩
  obtain ⟨_, pr⟩ := isSheet_prime H.one r.large Γ.sheet t'
  rw [hf, map_mul, map_pow, show L.gen _ = Γ.u a from RingHom.congr_fun L.gen_y _] at nat
  rw [mul_left_cancel₀ (pow_ne_zero m pr.ne_zero) nat, ← L.toC_k]
  exact reg _

theorem step (Γ : GenericLocalData Th 𝒜) (Γ' : GenericLocalData Th 𝒜') (D : Down π l) (next : Next n b l) {a} (mem : a ∈ T.U₀)
    (unit : IsUnit ((𝒜.P.map Γ.c).lastTriple T a)) : ∃ w γ : Γ.X, Γ.u Γ.a = w * γ ∧ (∀ a₀, Lifts a₀ a → w = Γ.u a₀) ∧
    (p : Γ.C) ∣ Γ.j γ * (𝒜.P.map Γ.c).lastTriple T a - Γ.diamondElement₂ Γ.a ∧ (Γ'.ContinuationLaw → Γ.j γ * (𝒜.P.map Γ.c).lastTriple T a = Γ.diamondElement₂ Γ.a) ∧
    ∀ Q Q' m f, auxiliaryLevels (n + 1) b T Q' ⊆ auxiliaryLevels (n + 1) b S Q → Γ.IsVal Q m f →
      ∃ f' f₀, f = w ^ m * f₀ ∧ Γ'.IsVal Q' m (Γ'.u a ^ m * f') ∧ Sim π Γ' Γ (Γ'.j f') (Γ.j f₀) := by
  have P := H.one
  have r := Γ'.ready
  have ih := galois H r
  obtain ⟨x, on, unr, ex, sx⟩ := Γ.exists_raise ⟨P, H.two, Γ.ready.large, r.large, l⟩ ih r.deep (fun i k lt => by
    rw [← Γ.x.centre_map Γ.j, (InitialPoints₂.dict Γ.sends le_rfl Γ.ready.toOk).2.1, InitialPoints₂.at_self]
    refine Point.IsApartAtNewDeepPrimes.spares (ker_pt Γ).ge (fun w hw => ?_) lt.ne
    rw [Finset.mem_sdiff] at hw
    have := (next.2 _ (ker_pt Γ)).apart w hw.1
    rw [Point.pt_at] at this
    exact ⟨InitialPoints₂.deep_of_mem r.deep hw.1 fun k => hw.2 (k.mem S), this⟩) π D.loc D.P_eq
  obtain ⟨L⟩ := Γ'.nonempty_link P ih on sx
  have eP : 𝒜'.P.map (Γ.c.comp π.toRingHom) = 𝒜.P.map Γ.c := congrArg (GPt.map · Γ.c) D.P_eq
  have ha : T.IsChartUnit x.centre (.last _) a := by rwa [← x.centre_map Γ.j, sx.isT_iff r mem.1, eP]
  have chain : T.IsChain (T.ratios x.centre) := x.centre_map Γ.j ▸ sx.chain
  have gen (c) : L.gen (L.y (T.u O _ c)) = Γ'.u c := RingHom.congr_fun L.gen_y _
  have toX (μ) : L.toX (L.y μ) = x μ := RingHom.congr_fun L.toX_y _
  have lift {a₀ a} (h : Lifts a₀ a) : x (T.u O _ a) = Γ.u a₀ := by
    rw [GenericLocalData.u, ArtinAllFields.Sheet.apply_u, ArtinAllFields.Sheet.apply_u, ← ex, ← h.old]
    exact congrArg (fun u : Γ.Xˣ => u.1 - 1) (LevelRaising₂.dl_eq_dl_dn_mapH unr h.new _)
  obtain ⟨c, hc, tr⟩ := exists_lifts Γ.ready next (centre_Y Γ) Γ.atSeed.cone Γ.mem
  obtain ⟨γ, eγ, -⟩ := P.exists_gamma_zeta r.large (x := L.y) L.sheet.on (L.centre ▸ ha) hc.mem.1 (Fin.castSucc_lt_last (.last n))
    (L.centre ▸ chain _ _ rfl)
  let δ := L.k γ * (𝒜'.P.map L.u).lastTriple T a - (𝒜'.P.map L.u).lastTriple T c
  have dR : L.toR δ = Γ.j (L.toX γ) * (𝒜.P.map Γ.c).lastTriple T a - Γ.diamondElement₂ Γ.a := by
    simp only [δ, map_sub, map_mul, L.atSeed.map_triple r, L.toR_u, L.toR_k, eP]
    exact congrArg _ tr
  have dC : L.toC δ = Γ'.lead 1 (Γ'.u c) - Γ'.diamondElement₂ c - Γ'.j (L.gen γ) * (Γ'.lead 1 (Γ'.u a) - Γ'.diamondElement₂ a) := by
    obtain ⟨e, he⟩ := u_dvd H Γ' mem.1
    rw [← gen c, eγ, map_mul, gen, he, mul_assoc, ← pow_one (Γ'.u Γ'.a), Γ'.lead_eq P ih, Γ'.lead_eq P ih]
    simp only [δ, map_sub, map_mul, L.atSeed.map_triple r, L.toC_u, L.toC_k, GenericLocalData.diamondElement₂]; ring
  refine ⟨x (T.u O _ a), L.toX γ, by rw [← lift hc, ← toX, eγ, map_mul, toX], fun _ => lift, ?_, fun law => ?_, ?_⟩
  · rw [← dR]
    simpa using map_dvd L.toR (L.p_dvd.2 1 δ (by
      rw [dC, pow_one]; exact (Γ'.law_mod_p P ih hc.mem).sub ((Γ'.law_mod_p P ih mem).mul_left _)))
  · rw [← sub_eq_zero, ← dR, show δ = 0 from L.injective (by simp [dC, law _ mem, law _ hc.mem]), map_zero]
  rintro Q Q' m _ sub ⟨φ, fam, rfl⟩
  have hT := sub (self_mem r)
  have n₁ := fam.map T hT L.y L.gen L.sheet.on (L.centre ▸ chain) (L.gen_y.symm ▸ Γ'.sheet.on)
  have n₂ := fam.map T hT L.y L.toX L.sheet.on (L.centre ▸ chain) (L.toX_y.symm ▸ on)
  rw [L.gen_y] at n₁
  rw [L.toX_y, fam.lower S (self_mem Γ.ready) T hT l x on chain unr _ ex Γ.sheet.on Γ.generic.2.1] at n₂
  obtain ⟨f, hf⟩ := (L.u_dvd P ha).2 m _ (n₁ ▸ (pow_dvd_pow_of_dvd (dvd_u H Γ' (L.u_dvd P ha).1) m).trans (fam.ord T hT _ Γ'))
  rw [hf, map_mul, map_pow] at n₁ n₂
  refine ⟨L.gen f, L.toX f, toX _ ▸ n₂, ⟨φ, fam.anti sub, gen a ▸ n₁⟩, fun k s t h => ?_⟩
  have : L.u s * L.k f - L.u t ∈ 𝒜'.AugmentationIdealModP.map L.u ^ k := by
    rw [← L.toC_u] at h; rwa [← L.comap_pow, Ideal.mem_comap, map_sub, map_mul, L.toC_k]
  have := Ideal.mem_map_of_mem L.toR this
  rw [Ideal.map_pow, Ideal.map_map, map_sub, map_mul, L.toR_k, ← RingHom.comp_apply L.toR, ← RingHom.comp_apply L.toR, L.toR_u] at this
  exact Ideal.pow_right_mono (Ideal.map_le_of_le_comap sx.sends.le) k this

end ArtinAllFields.EisensteinContinuation₃.LevelRefinement
