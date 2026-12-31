import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TorusMap.Specialization
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TorusMap.Levels
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TorusMap.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.UnitsStep
import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev} {ψ : F.G → ZMod p}
namespace Tr

open EisensteinContinuation₃.SU BaseChange₃.UnitsAndCharacters in
theorem norm_mem {S' : F'.Lev} (h : S.HasStep S' ψ) {a} (ha : a ∈ S'.U₀) : S'.mapH S h.step.le a ∈ S.U₀ := by
  have dp : S'.IsDeep := fun w s => (h.deep w ((mem_lev h).1 s)).imp_right (·.mono h.step.le)
  refine (mem_U₀ h.large.toFull h.deep h.step.f1.1 (norm_mem_units₂ h ha.1)).2 fun v => ?_
  refine (character_ext_of_local (comp_mem_additiveCharacters (comp_mem_characters₂ S.σ_mem v) (nm h)) (Submodule.sum_mem _ (t := {u : S'.primes | v.1 = F.prime u.1.place})
    fun u _ => comp_mem_characters₂ S'.σ_mem u) (fun u x d => ?_) a).trans ?_
  · rw [norm_loc₂ h (S'.mem_primes.1 u.2) x.2]
    refine (BaseChange₃.comp_loc S.σ_mem v (g := Fld.res h.step.le x) d).trans ?_
    simp [BaseChange₃.comp_loc S'.σ_mem _ d, σ_res h]
  · simp [(mem_U₀ h.large'.toFull dp h.step.f1.2 ha.1).1 ha]

theorem triple_eq {D : Type} [CommRing D] [IsLocalRing D] (σ : Site Th n A S) {f : σ.𝒜.A →+* D} {x : Pt O (S.Tor (n + 2)) D}
    (s : σ.𝒜.Sends f x) (sd : S.IsSeedPt x.centre) {a} (ha : a ∈ S.U) (q : D →+* R) {t} (ht : f (σ.𝒜.P.t (.last n)) = t) (z : q t = 0) :
    ∃ γ, x (S.u O _ a) = t * γ ∧ q γ = (σ.𝒜.P.map (q.comp f)).lastTriple S a := by
  have r := σ.Γ.ready
  have sep := InitialPoints₂.sep s le_rfl r.toOk sd.seed
  obtain ⟨k, e⟩ := (σ.𝒜.isLocPt.torus_last r.deep s.torus (fun j => s.le (InitialPoints₂.t_mem _ j)) s.order ha fun w d => .inr (sep w w.2 d)).1
  refine ⟨(σ.𝒜.P.map f).lastTriple S a + t * k, by rw [ArtinAllFields.Sheet.apply_u, ← ht]; linear_combination e, ?_⟩
  obtain ⟨d, hd, _, h⟩ := Tm.exists_frac (a := a) r.deep (InitialPoints₂.pt_le s.le) fun v d => .inr fun i l ne => (sep v v.2 d ne).map (residue D)
  have un (y) (m : y ∉ (InitialPoints₂.pt f).ker) : IsUnit (f (σ.𝒜.ι y)) := (residue_ne_zero_iff_isUnit _).1 m
  refine ((un d hd).map q).mul_left_cancel ?_
  rw [map_add, map_mul, z, zero_mul, add_zero, ← map_mul]
  exact (congrArg q (h D (f.comp σ.𝒜.ι) un)).trans (h R ((q.comp f).comp σ.𝒜.ι) fun y m => (un y m).map q).symm

variable {le : F' ≤ F} {σ : Site Th n A S} {σ' : Site Th n A (S.above le)} {b : Frame F} {ℬ : Base O (n + 1) b S}

variable (ψ σ σ' ℬ) in
structure Sharp where
  step : S.HasStep (S.above le) ψ
  seeded : Seeded (n + 1) b S
  good : ∀ z : Point (Y (n + 1) b S), z.ker = I0 _ b S → S.IsTransverse z.characterRatioPrimes ψ ∧
    (S.above le).IsSeed fun i j => (z.characterRatioPrimes i j).comap (BaseChange₃.norm S le)
  α : σ.𝒜.A →ₐ[O] ℬ.A
  β : σ'.𝒜.A →ₐ[O] ℬ.A
  η : F.Prime → Fin (n + 2) → ℬ.A
  α_loc : IsLocalHom α.toRingHom
  β_loc : IsLocalHom β.toRingHom
  flat : σ.𝒜.P.map α.toRingHom = { ℬ.P with η := η }
  chart : ∀ w, (ℬ.P.mat (frob w)).charpoly ∣ chartPolynomial (η w) .X - chartPolynomial (ℬ.P.η w) (.X ^ b.deg w)
  res : IsRes le b ℬ.P (σ'.𝒜.P.map β.toRingHom)

namespace Sharp
variable (W : Sharp ψ σ σ' ℬ)

include W in
theorem generic [IsLocalRing R] {f : ℬ.A →+* R} (e : (maximalIdeal R).comap f = ℬ.AugmentationIdealModP) : (InitialPoints₂.pt f).ker = I0 _ b S := by
  rw [Point.ker, ← RingHom.comap_ker, InitialPoints₂.ker_res, e]
  exact ArtinAllFields.Sheet.comap_map_of_flat ℬ.flat W.seeded.isPrime_I0 (ℬ.normal W.seeded.toClean).1.ne_top

section
variable [IsLocalRing R] {f : ℬ.A →+* R} {x : Pt O (S.Tor (n + 2)) R} (ce : (maximalIdeal R).comap f = ℬ.AugmentationIdealModP) (s : ℬ.Sends f x)
include ce s

theorem below : σ.𝒜.Sends (f.comp W.α.toRingHom) x ∧ S.IsSeedPt x.centre ∧ S.ratios x.centre = (InitialPoints₂.pt f).characterRatioPrimes := by
  obtain ⟨eis, e, -⟩ := InitialPoints₂.dict s le_rfl W.seeded.toOk
  rw [InitialPoints₂.at_self] at e
  exact ⟨σ.𝒜.sends_comp W.step.deep W.α W.α_loc W.flat (CollisionDescent.p_max s) (fun j => s.le (InitialPoints₂.t_mem ℬ j))
    (toTorus_flat ℬ.isLocPt s.torus W.chart) s.order, ⟨inferInstance, eis, e ▸ (W.seeded.seed _ (W.generic ce)).seed⟩, e⟩

theorem above {x'} (e : x' = x.pull ((S.above le).toTor S _ le)) : σ'.𝒜.Sends (f.comp W.β.toRingHom) x' ∧ (S.above le).IsSeedPt x'.centre ∧
    (S.above le).IsChain ((S.above le).ratios x'.centre) := by
  obtain ⟨-, sd, sp⟩ := W.below ce s
  obtain ⟨eis, r, -⟩ := BaseChange₃.ratios_baseChangeSeed le (BaseChange₃.hypU_of_full W.step.large.toFull) (BaseChange₃.hypU_of_full W.step.large'.toFull) sd.eis_le
  rw [show BaseChange₃.baseChangeSeed le x.centre = x'.centre from e ▸ rfl] at eis r
  rw [sp] at r
  have ht (j) := s.le (InitialPoints₂.t_mem ℬ j)
  refine ⟨?_, ⟨inferInstance, eis, by rw [r]; exact (W.good _ (W.generic ce)).2⟩, ?_⟩
  · subst e
    refine σ'.𝒜.sends_comp σ'.Γ.ready.deep W.β W.β_loc rfl (CollisionDescent.p_max s) (by rw [W.res.t]; exact ht)
      (toTorus_res ℬ.isLocPt s.torus W.step.deep ht s.order (InitialPoints₂.sep s le_rfl W.seeded.toOk sd.seed) W.res) fun w m _ i => ?_
    rw [Fld.Lev.mem_primes] at m
    rw [Pt.chr_pull, Fld.Lev.torMap_emb, (S.above le).levelNormHom_loc S le m (frob w).2, GPt.χ_map, GPt.χ, W.res.x]
    exact CollisionDescent.res_eq.1 (CollisionDescent.chr_res s le_rfl W.step.deep i (S.artin_loc m (Fld.res le (frob w)) (frob_mem w)))
  · rw [r]
    exact fun i l h => (zeta_above W.step.step W.step.mem W.seeded.full (spots_prime (W.generic ce).ge i l)).2
      ((W.seeded.seed _ (W.generic ce)).chain i l h)

theorem atSeed (z : f (ℬ.P.t (.last n)) = 0) :
    σ.𝒜.AtSeed (f.comp W.α.toRingHom) x ∧ σ'.𝒜.AtSeed (f.comp W.β.toRingHom) (x.pull ((S.above le).toTor S _ le)) := by
  have sd := W.seeded.seed _ (W.generic ce)
  have sp := (sd.spans W.seeded.toOk).1
  have a := W.below ce s
  have a' := W.above ce s rfl
  refine ⟨⟨a.1, a.2.1, a.2.2 ▸ sd.chain, (congrArg (fun P => f (P.t (.last n))) W.flat).trans z, ?_⟩,
    a'.1, a'.2.1, a'.2.2, (congrArg (fun t => f (t (.last n))) W.res.t).trans z, ?_⟩
  · show ((σ.𝒜.P.map W.α.toRingHom).map ((residue R).comp f)).Spans
    rw [W.flat]; exact sp
  · refine top_unique ((spans_open sd.le sp ⟨F'.G.subgroupOf F.G, F'.K.isOpen.preimage continuous_subtype_val⟩).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨g, ⟨e, m⟩, rfl⟩
    exact ⟨⟨g, m⟩, e, congrArg (·.y.map ((residue R).comp f)) (W.res.x ⟨g, m⟩)⟩
end

theorem exists_point : ∃ (D : Type) (_ : CommRing D) (_ : CA.IsCNL D) (f : ℬ.A →+* D) (x : Pt O (S.Tor (n + 2)) D),
    (maximalIdeal D).comap f = ℬ.AugmentationIdealModP ∧ ℬ.Sends f x ∧ f (ℬ.P.t (.last n)) = 0 ∧
    (∀ a ∈ (S.above le).U₀, (σ'.𝒜.P.map (f.comp W.β.toRingHom)).lastTriple _ a =
      (σ.𝒜.P.map (f.comp W.α.toRingHom)).lastTriple S ((S.above le).mapH S le a)) ∧
    (∀ c, c = p ∨ c = 0 → ∀ r, (c : D) ∣ f r → r ∈ Ideal.span {(c : ℬ.A), ℬ.P.t (.last n)}) ∧ (p : D) ∈ nonZeroDivisors D := by
  have pr := (ℬ.normal W.seeded.toClean).1
  obtain ⟨C, _, f, h⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion ℬ.AugmentationIdealModP ℬ.AugmentationIdealModP.primeCompl
  obtain ⟨_, mx, ce⟩ := h.isLocalRing le_rfl
  have := h.noetherian
  have : IsAdicComplete (maximalIdeal C) C := mx ▸ h.complete
  have : CA.IsCNL C := {}
  obtain ⟨x, ⟨y1, y2⟩, -⟩ := ℬ.isLocPt.existsUnique_inOrder W.step.deep (algebraMap O _) f (maximalIdeal C) (fun j => ce.ge (InitialPoints₂.t_mem ℬ j))
    fun w m d i l ne => .of_map (residue C) _ (((W.seeded.seed _ (W.generic ce)).spans W.seeded.toOk).2.2 w m d ne)
  have s : ℬ.Sends f x := ⟨ce.ge, y1, y2⟩
  obtain ⟨D, _, _, q, su, k⟩ := Sh.exists_completeNoetherianLocal_quotient (I := .span {f (ℬ.P.t (.last n))}) ((Ideal.span_singleton_le_iff_mem _).2 (ce.ge (InitialPoints₂.t_mem ℬ _)))
  have := IsLocalHom.of_surjective q su
  have z : q (f _) = 0 := k.ge (Ideal.mem_span_singleton_self _)
  refine ⟨D, _, ‹_›, q.comp f, x.map q, by rwa [← Ideal.comap_comap, maximalIdeal_comap q], CollisionDescent.sends_map s q, z, fun a ha => ?_, fun c hc r d => ?_, ?_⟩
  · obtain ⟨γ, u, e⟩ := triple_eq σ (W.below ce s).1 (W.below ce s).2.1 (norm_mem W.step ha).1 q (t := f (ℬ.P.t (.last n)))
      (congrArg (fun P => f (P.t (.last n))) W.flat) z
    obtain ⟨γ', u', e'⟩ := triple_eq σ' (W.above ce s rfl).1 (W.above ce s rfl).2.1 ha.1 q (congrArg (fun t => f (t (.last n))) W.res.t) z
    rw [ArtinAllFields.Sheet.apply_u, Pt.chr_pull, Fld.Lev.torMap_emb, ← ArtinAllFields.Sheet.apply_u, u] at u'
    have fr := (ℬ.normal W.seeded.toClean).2.2
    have := Box.frame_isDomain fr
    let := f.toAlgebra
    have : Module.Flat ℬ.A C := h.flat
    obtain rfl : γ = γ' := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) (r := ℬ.P.t (.last n))
      (mem_nonZeroDivisors_of_ne_zero (InitialPoints₂.prime_of_frame fr (Fin.last n).succ).ne_zero) u'
    exact e'.symm.trans e
  · have : (Ideal.span {(c : ℬ.A), ℬ.P.t (.last n)}).IsPrime := by
      obtain rfl | rfl := hc
      · exact (InitialPoints₂.faces ℬ W.seeded.toClean {0, (Fin.last n).succ} (by rw [Set.image_pair]; rfl)).1
      · exact (InitialPoints₂.faces ℬ W.seeded.toClean {(Fin.last n).succ} (by rw [Set.image_singleton, Nat.cast_zero, Ideal.span_insert_zero]; rfl)).1
    rwa [← ArtinAllFields.Sheet.comap_map_of_flat h.flat this (ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top
      ((Ideal.map_mono (Sh.pair_le.2 ⟨by obtain rfl | rfl := hc <;> simp [InitialPoints₂.p_mem ℬ], InitialPoints₂.t_mem ℬ _⟩)).trans mx.le)),
      Ideal.mem_comap, Ideal.map_span, Set.image_pair, ← InitialPoints₂.dvd_iff_mem su k, map_natCast, map_natCast]
  · have : (ideal (f ∘ Matrix.vecCons (p : ℬ.A) ℬ.P.t)).IsMaximal := by
      rw [ideal, Set.range_comp, ← Ideal.map_span, ← ideal, ← InitialPoints₂.I0_eq, mx]; infer_instance
    let := Ideal.Quotient.field (ideal (f ∘ Matrix.vecCons (p : ℬ.A) ℬ.P.t))
    have fr := InitialPoints₂.frame_init (CollisionDescent.coord_of_flat h.flat (ℬ.normal W.seeded.toClean).2.2 inferInstance).isFrame su k
    have := Box.frame_isDomain fr
    exact mem_nonZeroDivisors_of_ne_zero (by simpa [Fin.init] using (InitialPoints₂.prime_of_frame fr 0).ne_zero)

theorem ev_eq {G : Coef p n} (h : G.IsSupportedOnFieldGroup F') : W.β.toRingHom (Coef.ev σ'.𝒜.P G) = W.α.toRingHom (Coef.ev σ.𝒜.P G) := by
  rw [ev_map, ev_map, W.flat]
  refine MvPolynomial.eval₂Hom_congr' rfl ?_ rfl
  rintro (j | a) m -
  · exact congrFun W.res.t j
  · rw [Sum.elim_inr, Sum.elim_inr, dif_pos (h a m), dif_pos (show a.1 ∈ F.G from le (h a m)), W.res.x]; rfl

theorem sub_mem (H : Hyp Th n) (mode : Mode Th n c) {ι : Type} [Fintype ι] {G : ι → Coef p n} {φ : ι → Fam F O n} {φ' : ι → Fam F' O n}
    (hG : ∀ i, (G i).IsSupportedOnFieldGroup F') (ok : ∀ i, Fam.Ok Th (φ i) S S) (ok' : ∀ i, Fam.Ok Th (φ' i) (S.above le) (S.above le))
    (pull : ∀ i, Fam.IsPull Th (φ i) (φ' i) W.step) (ord : ∀ i, σ.Ord m (φ i)) (ord' : ∀ i, σ'.Ord m (φ' i)) {r r'}
    (sym : σ.IsSym e c (σ.form m G φ) r) (sym' : σ'.IsSym e c (σ'.form m G φ') r') :
    W.α.toRingHom r - W.β.toRingHom r' ∈ Ideal.span {(c : ℬ.A), ℬ.P.t (.last n)} := by
  obtain ⟨D, _, _, f, y, ce, s, z, br, back, reg⟩ := W.exists_point
  have rd := σ.Γ.ready
  obtain ⟨a, a'⟩ := W.atSeed ce s z
  have oy := (a.sends.on H.one (ih H σ) rfl rd.base le_rfl rd.deep rd.large (.of_complete a.seed) a.chain a.spans a.cone reg).1
  obtain ⟨X, _, _, x : Pt O (S.Tor (n + 2)) X, sh, cx : x.centre = _⟩ := exists_isSheet (δ := .univ O _) H.one rd.large y.centre a.seed
  obtain ⟨j, rfl : x.map j = y, -⟩ := sh.lift _ y oy cx.ge
  have := CollisionDescent.sheet_local (k := j) H.one rd.large sh cx
  have on : Th.IsPointOfSheet x := sh.on
  have tr : S.IsTransverse (S.ratios x.centre) ψ := by rw [cx, (W.below ce s).2.2]; exact (W.good _ (W.generic ce)).1
  rw [Pt.map_pull] at a'
  have on' := (H.two.baseChange W.step x on tr _ rfl (by rw [← Pt.centre_map _ j]; exact a'.seed)).1
  obtain ⟨u, hu, un'⟩ := a'.seed.exists_isT W.step.large' (.last _)
  rw [a'.isT_iff σ'.Γ.ready hu.1] at un'
  have un := br u hu ▸ un'
  have nu := norm_mem W.step hu
  obtain ⟨g, v, d⟩ := spec H σ on a nu un le_rfl ok ord
  obtain ⟨g', v', d'⟩ := spec H σ' on' a' hu un' le_rfl ok' ord'
  obtain ⟨_, pr⟩ := isSheet_prime H.one rd.large sh (by rw [cx]; exact (a.isT_iff rd nu.1).2 un)
  obtain rfl : g = g' := funext fun i => mul_left_cancel₀ (pow_ne_zero m pr.ne_zero) (by
    rw [← v, ← pull i x ⟨on, rd.deep, rd.large, by rw [cx]; exact a.chain⟩ tr
      ⟨on', σ'.Γ.ready.deep, W.step.large', by rw [← Pt.centre_map _ j]; exact a'.chain⟩,
      v', ArtinAllFields.Sheet.apply_u, Pt.chr_pull, Fld.Lev.torMap_emb, ← ArtinAllFields.Sheet.apply_u])
  obtain ⟨k, hk⟩ := (d' mode sym').sub (d mode sym)
  rw [br u hu] at hk
  simp only [RingHom.comp_apply, W.ev_eq (hG _)] at hk
  exact back c (mode.imp_right And.left) _ ⟨k, (mul_cancel_left_mem_nonZeroDivisors (pow_mem reg e)).1 (by rw [map_sub]; linear_combination hk)⟩

end Sharp
end Tr
end ArtinAllFields.EisensteinLadder
