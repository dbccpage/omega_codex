import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Hull
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Family
import Gln.ArtinConjecture.AllFields.GaloisPoints.RootSmoothness
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime}
  {W R : Type} [CommRing W] [CommRing R] {𝒜 : Base O (n + 1) b S} {f : 𝒜.A →+* W}

structure IsSum (f : 𝒜.A →+* W) (x : Pt O (S.Tor (n + 2)) W) : Prop where
  torus : 𝒜.P.ToTorus b S (algebraMap O _) f x
  eq : ∀ w ∈ S.primes, Deep w → ∀ i, rt x w i = f (𝒜.P.χ i (frob w))

theorem IsSum.map {x} (h : IsSum f x) (g : W →+* R) : IsSum (g.comp f) (x.map g) :=
  ⟨h.torus.map g, fun w hw d i => congrArg g (h.eq w hw d i)⟩

theorem IsSum.unique {x x'} (h : IsSum f x) (hS : S.IsDeep) (h' : IsSum f x') : x = x' :=
  torus_ext (InitialPoints₂.isLocPt 𝒜) hS h.torus h'.torus fun w hw d i => (h.eq w hw d i).trans (h'.eq w hw d i).symm

theorem exists_isSum [IsLocalRing W] (hS : S.IsDeep) (le : 𝒜.AugmentationIdealModP ≤ RingHom.ker f) : ∃ x, IsSum f x ∧ 𝒜.Sends f x := by
  obtain ⟨x, t, H⟩ := exists_sum (f := f) (algebraMap O _) (InitialPoints₂.isLocPt 𝒜) hS fun j => le (InitialPoints₂.t_mem 𝒜 j)
  have s : IsSum f x := ⟨t, fun w hw _ i => H _ _ _ (S.artin_loc (S.mem_primes.1 hw) _ (frob_mem w))⟩
  exact ⟨x, s, le.trans (Ideal.ker_le_comap _), t, fun w hw d i => res_eq.1 (congrArg _ (s.eq w hw d i))⟩

variable [IsCNL W] [IsCNL R] {c : W →+* R} {z : Point 𝒜.A} {V : Finset F.Prime} {i : Fin (n + 2)}

theorem exists_spot_hom [IsAlgClosed (ResidueField W)] (P : Th.ComplexesTheorems) (ready : Ready (n + 1) b S) (sp : (z.comap 𝒜.ι).Special V i j.succ)
    (H : Hull f c) {γ : z.k →+* ResidueField W} (mv : IsMoved γ) (e : (residue W).comp f = γ.comp z.f) {x : Pt O (S.Tor (n + 2)) R}
    (hx : 𝒜.Sends (c.comp f) x) : ∃ (σ : Spot Th S j) (h : σ.B →+* R) (γ : z.k →+* ResidueField σ.B), σ.δ.map h = x ∧
      𝒜.Sends (γ.comp z.f) (σ.δ.map (residue _)) ∧ ∀ a, ∃ w, h a - c w ∈ maximalIdeal R ∧ (IsUnit w → IsUnit a) := by
  obtain ⟨xz, sz, hz⟩ := exists_isSum (f := z.f) ready.deep (Ideal.map_le_iff_le_comap.2 sp.le)
  obtain ⟨eis, rat, -⟩ := dict hz ready.toOk 𝒜.ι rfl (y := z.comap 𝒜.ι) (by rw [maximalIdeal_eq_bot]; rfl)
  rw [show xz.centre = RingHom.ker (xz.map γ) by ext; simp [Pt.map_apply]] at eis rat
  obtain ⟨σ, g, hg⟩ := exists_spot (j := j) P ready.base.f1 ready.deep ready.large (xz.map γ) (mv.comp xz (.id _)) eis
    (rat ▸ ⟨fun a c h k => sp.link a c h (by simp [k]), fun a c h k => sp.zeta a c h (by simp [k])⟩)
  have le : 𝒜.AugmentationIdealModP.map f ≤ maximalIdeal W := H.comap ▸ le_maximalIdeal_of_isPrime _
  have := isCompleteNoetherianLocal_quotient₂ le
  have ch {A : Type} [CommRing A] [IsLocalRing A] (h : (p : A) ∈ maximalIdeal A) : CharP (ResidueField A) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 h)
  have := ch (A := W) (H.coord.2.1 0)
  have := ch (p_max hx)
  obtain ⟨x₀, s₀, -⟩ := exists_isSum (f := (Ideal.Quotient.mk (𝒜.AugmentationIdealModP.map f)).comp f) ready.deep
    fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem f m)
  let ρ : W ⧸ 𝒜.AugmentationIdealModP.map f →+* ResidueField W := Ideal.Quotient.factor le
  let q : W ⧸ 𝒜.AugmentationIdealModP.map f →+* ResidueField R := Ideal.quotientMap _ c H.comap.ge
  obtain ⟨β, ⟨rfl, hβ⟩, -⟩ := Stalk.lift σ.stalk.etale (r := ρ) (Ideal.Quotient.factor_surjective le) x₀ (g.toRingHom.comp (residue _))
    (Eq.trans (RingHom.ext hg) ((sz.map γ).unique ready.deep (e ▸ s₀.map ρ)))
  obtain ⟨h, ⟨h1, h2⟩, -⟩ := Stalk.lift σ.stalk.etale residue_surjective x (q.comp β)
    ((s₀.map q).unique ready.deep ⟨hx.torus.map (residue R), fun _ => residue_rt_eq_residue_frob hx⟩)
  refine ⟨σ, h, g.symm.toRingHom.comp γ, h1, ?_, fun a => ?_⟩
  · rw [show σ.δ.map (residue _) = xz.map (g.symm.toRingHom.comp γ) from RingHom.ext fun μ => g.eq_symm_apply.2 (hg μ)]
    exact sends_map hz _
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (β a)
  have k : residue W w = g (residue _ a) := (congrArg ρ hw).trans (RingHom.congr_fun hβ a)
  exact ⟨w, res_eq.1 ((RingHom.congr_fun h2 a).trans (congrArg q hw.symm)), fun u => .of_map (residue _) _ (.of_map g _ (k ▸ u.map _))⟩

theorem exists_omega (σ : Spot Th S j) (inj : Function.Injective c) (h0 : ∀ l ≥ j, f (𝒜.P.t l) = 0) {h : σ.B →+* R}
    (hx : 𝒜.Sends (c.comp f) (σ.δ.map h)) (sep : ∀ w ∈ S.primes, Deep w → (𝒜.P.map (c.comp f)).Sep w)
    (col : ∀ w ∈ S.primes, Deep w → ∀ a l, a < l → l ≠ j.succ → IsUnit (f (𝒜.P.χ a (frob w)) - f (𝒜.P.χ l (frob w))))
    (m : ∀ a, ∃ w, h a - c w ∈ maximalIdeal R) : ∃ g : σ.B →+* W, c.comp g = h := by
  refine stalk_inj (InitialPoints₂.isLocPt 𝒜) σ.deep (p_max hx) inj σ.stalk.etale hx.torus (fun w hw d a => ?_) m
  have ro := roots (InitialPoints₂.isLocPt 𝒜) hx.torus hw d
  have top : c (f (𝒜.P.χ j.succ (frob w))) = rt (σ.δ.map h) w j.succ := by
    refine eq_root (Finset.mem_univ _) ?_ fun l _ ne k => res_eq.1 (k.trans (residue_rt_eq_residue_frob hx hw d l)) (sep w hw d ne.symm)
    rw [← ro, ← Matrix.charpoly_map, ← GPt.mat_map]
    exact isRoot_diag ((𝒜.P.map (c.comp f)).x (frob w)).y j.succ fun l k => by simp [h0 l (Fin.succ_le_succ_iff.1 k)]
  obtain rfl | ne := eq_or_ne a j.succ
  · exact ⟨_, top⟩
  refine root_mem c (χ := fun a => f (𝒜.P.χ a (frob w))) (residue_rt_eq_residue_frob hx hw d) (fun l k => ?_) (Finset.mem_univ a) ((Polynomial.map_map f c _).trans ro)
  obtain rfl | ne' := eq_or_ne l j.succ
  exacts [.inr ⟨_, top⟩, .inl (k.lt_or_gt.elim (fun lt => IsUnit.sub_iff.1 (col w hw d l a lt ne)) fun lt => col w hw d a l lt ne')]

theorem exists_wild (h : V.card ≤ 1) : ∃ v, Wild v ∧ v ∉ V := by
  have ex (s) : ∃ v : F.Prime, Wild v ∧ up v = s := by
    obtain ⟨v, m, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_locDeg F s).trans_ne fun e =>
      Subgroup.FiniteIndex.index_ne_zero (H := F.G) (by rw [index_eq, e, mul_zero]))
    exact ⟨v, by simpa [mem_wildLev] using m⟩
  choose v wild e using ex
  by_contra! k
  simpa [e] using congrArg up (Finset.card_le_one.1 h _ (k _ (wild true)) _ (k _ (wild false)))

theorem view_of_hull [IsAlgClosed (ResidueField W)] (I : Imports F Th n) (ready : Ready (n + 1) b S) (sp : (z.comap 𝒜.ι).Special V i j.succ)
    (st : IsStalkV f) (H : Hull f c) {γ : z.k →+* ResidueField W} (mv : IsMoved γ) (eγ : (residue W).comp f = γ.comp z.f)
    (ce : (maximalIdeal W).comap f = z.ker) : Nonempty (View (Th := Th) S j 𝒜 z.ker) := by
  have gen := st.generic ready.toClean H
  have hU := I.one.hypU ready.large
  let y : Point (Y (n + 1) b S) := ⟨((residue R).comp (c.comp f)).comp 𝒜.ι⟩
  have hy : y.ker = ((maximalIdeal R).comap (c.comp f)).comap 𝒜.ι := Ideal.ext fun _ => residue_eq_zero_iff _
  have seed := ready.seed y (by
    rw [hy, gen]; exact ArtinAllFields.Sheet.comap_map_of_flat 𝒜.flat ready.toClean.isPrime_I0 (InitialPoints₂.normal 𝒜 ready.toClean).1.ne_top)
  obtain ⟨spans, -, sep⟩ := seed.spans ready.toOk
  replace sep (w) (hw : w ∈ S.primes) (d : Deep w) : (𝒜.P.map (c.comp f)).Sep w := fun _ _ k => .of_map (residue R) _ (sep w hw d k)
  obtain ⟨x, ⟨t, o⟩, -⟩ := (InitialPoints₂.isLocPt 𝒜).existsUnique_inOrder ready.deep (algebraMap O _) (c.comp f) (maximalIdeal R) (fun j => gen.ge (InitialPoints₂.t_mem 𝒜 j)) sep
  have hx : 𝒜.Sends (c.comp f) x := ⟨gen.ge, t, o⟩
  obtain ⟨eis, rat, -⟩ := dict hx ready.toOk 𝒜.ι rfl hy
  have sd : S.IsSeedPt x.centre := ⟨inferInstance, eis, rat ▸ seed.seed⟩
  have ch : S.IsChain (S.ratios x.centre) := rat ▸ seed.chain
  have on := (hx.on I.one (I.ih F (.inl rfl) S ready.deep ready.large n le_rfl) ready.std ready.base le_rfl ready.deep ready.large
    (.of_complete sd) ch spans (by simp [H.last]) H.p_reg).1
  obtain ⟨σ, h, ζ, rfl, hz, near⟩ := exists_spot_hom I.one ready sp H mv eγ hx
  obtain ⟨e, he⟩ := σ.exists_seed I.one ((maximalIdeal R).comap h) sd ch
  obtain ⟨k, rfl, -⟩ := e.sheet.lift R h on he.ge
  have kl : IsLocalHom k := sheet_local I.one σ.large e.sheet he
  obtain ⟨v, wild, hv⟩ := exists_wild sp.card
  obtain ⟨fam⟩ := Spot.nonempty_family I le_rfl ready hz
    (openOn_spans.of_le (z := z.comap 𝒜.ι) (y := ⟨(ζ.comp z.f).comp 𝒜.ι⟩) bot_le (fun _ m => (map_eq_zero ζ).1 m) sp.spans) wild
    fun a r => sp.indep v wild hv a fun g hg e => show ∏ x, (𝒜.P.map z.f).δ v x g ^ a x = 1 from ζ.injective (by
      simpa only [map_prod, map_zpow₀, map_one, GPt.δ_map, RingHom.comp_apply] using r g hg e)
  let J := Ideal.span (f ∘ 𝒜.P.t '' Set.Ici j)
  have : IsCNL (W ⧸ J) := isCompleteNoetherianLocal_quotient₂ (H.le_max _)
  have : IsCNL (R ⧸ J.map c) := isCompleteNoetherianLocal_quotient₂ (H.map_le _)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (J.map c)) Ideal.Quotient.mk_surjective
  have tJ (l) (h : l ≥ j) : f (𝒜.P.t l) ∈ J := Ideal.subset_span ⟨l, h, rfl⟩
  choose w w1 w2 using near
  replace w1 (a) := (mem_max (Ideal.Quotient.mk (J.map c))).2 (w1 a)
  obtain ⟨g, hg⟩ := exists_omega (f := (Ideal.Quotient.mk J).comp f) (h := (Ideal.Quotient.mk (J.map c)).comp (k.comp e.φ)) σ (H.inj_t _)
    (fun l h => Ideal.Quotient.eq_zero_iff_mem.2 (tJ l h)) (sends_map hx (Ideal.Quotient.mk (J.map c)))
    (fun w hw d _ _ ne => (sep w hw d ne).map (Ideal.Quotient.mk (J.map c)))
    (fun w hw d a l lt ne => by
      rw [← map_sub]
      refine IsUnit.map (Ideal.Quotient.mk J) (not_not.1 fun u => ne (eq_succ_of_not_isUnit_frob_sub hz le_rfl hU σ (Pt.centre_map ..) hw d lt ?_))
      rw [← map_sub, RingHom.comp_apply, z.mem_ker.1 (ce.le u)]; simp) fun a => ⟨w a, w1 a⟩
  replace hg (a) : Ideal.quotientMap (J.map c) c Ideal.le_comap_map (g a) = k (e.φ a) := RingHom.congr_fun hg a
  obtain ⟨ω, rfl⟩ : ∃ ω : σ.Λ →+* W ⧸ J, ω.comp σ.π = g := by
    refine ⟨σ.π.liftOfSurjective σ.onto ⟨g, fun a m => H.inj_t _ ((hg a).trans ?_)⟩, RingHom.liftOfRightInverse_comp ..⟩
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (ker_ρ_le (k := k) (J := J.map c) hx le_rfl hU (fun l h => Ideal.mem_map_of_mem c (tJ l h))
      (by rw [RingHom.mem_ker, e.comm, m, map_zero]))
  refine ⟨W, R, f, c, σ, fam, e, k, ω, le_rfl, ready, st, ce, H.coord, H.max, H.comap_pow, H.dense, kl,
    ⟨σ.onto.forall.2 fun a u => (w2 a (.of_map (Ideal.Quotient.mk J) _ ?_)).map _⟩, hx, fun a w eq => Ideal.Quotient.eq.1 ?_⟩
  · rwa [← residue_ne_zero_iff_isUnit, ← (res_eq (x := ω.comp σ.π a)).2, residue_ne_zero_iff_isUnit]
    intro u
    have := u.map (Ideal.quotientMap (J.map c) c Ideal.le_comap_map)
    rw [map_sub, hg] at this
    exact w1 a this
  · exact (hg a).symm.trans (congrArg (Ideal.quotientMap (J.map c) c Ideal.le_comap_map) eq)

theorem nonempty_view (I : Imports F Th n) (ready : Ready (n + 1) b S) (sp : (z.comap 𝒜.ι).Special V i j.succ)
    (kind : (∀ v ∈ V, Deep v) ∨ ∃ α, (z.comap 𝒜.ι).ker = (upt (n + 1) b S).rootIdeal α ⊔ I0 (n + 1) b S) :
    Nonempty (View (Th := Th) S j 𝒜 z.ker) := by
  have le : 𝒜.AugmentationIdealModP ≤ z.ker := Ideal.map_le_iff_le_comap.2 sp.le
  have free := sp.free.anti ready.deep (Finset.empty_subset _)
  obtain ⟨W, _, _, f, γ, _, st, mv, e⟩ := exists_stalkV le
  have ce : (maximalIdeal W).comap f = z.ker := by rw [← ker_residue, RingHom.comap_ker, e]; ext; simp
  obtain ⟨R, _, _, c, H⟩ := st.exists_hull (st.coord ready.toClean le ce (kind.elim
    (fun k => free.tangentDim_le ready.toOk fun v hv => Count.indep_distinct hv (sp.indep v hv fun m => (k v m).not_wild hv))
    fun ⟨_, k⟩ => ready.toClean.tangentDim_root k free))
  exact view_of_hull I ready sp st H mv e ce

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
