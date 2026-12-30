import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Thin
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.SiteLemmas.Geometry
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.FlatOffDiscriminant
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
open scoped ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
variable {p : ℕ} [Fact p.Prime] {W W₀ R L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R] [Field L]
  {D : Setting p} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {𝔞 : LevelAlphabet 𝔱 S}
  [Module.Finite W₀ W] [IsLocalRing R] [Algebra R L] [IsLocalHom (algebraMap R L)] (σ : EdgeLemmas.Site 𝒪 𝔰 ν) (s : Seed b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S)

theorem val_eq {A B G : Type} {P : Type*} [Monoid P] [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing G] [Algebra A B] {Q : ℕ → Type} [∀ j, CommRing (Q j)] [∀ j, Algebra ℤ_[p] (Q j)]
    [∀ j, Algebra W₀ (Q j)] {𝔫 : Sh.Num D.K} {x : Sh.StageRingProduct Q →+* A} {y : Sh.Datum (n + 1) (Sh.StageRingProduct Q) S} {δ τ} {γ : B →+* G} {θ : P →* G} (h : EdgeLemmas.Gen 𝔫 x 𝒪 y δ γ τ θ) {χ : _ → B}
    (vec : letI f := algebraMap A B; letI j := Sh.top (n + 1) 𝔫.K
      ∀ (L : Type) [Field L] (g : B →+* L), MC.MainConjecturePropagation.contributingFamilies δ (RingHom.ker g) = ∅ → 𝒪.Th.sheet (δ.map f) ≤ RingHom.ker g → ∃ c,
        (∀ v ∉ S.primes, ∀ k, Sh.OperatorProjectors.hm (g.comp f) j (𝔫.patchedOperatorEnd x ⊥ (𝔫.hecke _ S Q v k) y) c = g ((𝒪.Th.hecke (δ.map f) v).coeff k) • c) ∧
        ∀ T (r : L), Sh.OperatorProjectors.hm (g.comp f) j (𝔫.patchedOperatorEnd x ⊥ T y) c = r • c → g (χ T) = r) (k) : γ (χ (τ k)) = θ k := by
  obtain ⟨Ω, _, ω, H, a, hk, inj, ⟨e, he⟩, hh, line⟩ := h.line
  have ker := RingHom.ker_comp_of_injective γ inj
  obtain ⟨c, ei, val⟩ := vec Ω (ω.comp γ) (ker.symm ▸ h.int) (h.on.trans ker.ge)
  refine inj (val _ _ (e.injective ((he k c).trans ((line _ (fun i => ?_) k).trans (e.map_smul ..).symm))))
  rw [← he, ← e.map_smul]
  simp only [(hh i).1, (hh i).2.1]
  exact congrArg e (ei _ i.1.2 _)

variable (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))) (kz : 𝔞.HasKatz 𝒪 S) (fo : EdgeLemmas.Forced S 𝔱 ((zer D b {C.edge}).locus 𝔶 S) C)
include s U line kz fo

theorem crossing {q : σ.G →+* L} (ker : RingHom.ker q = σ.I b {C.edge}) {g : σ.B →+* R} (res : ∀ a, algebraMap R L (g a) = q (σ.γ a)) {l}
    (sl : Slice (σ.f (EdgeLemmas.wOf ν)) l ((σ.I b {C.edge}).comap σ.γ) g) (e : .ofList (l.map σ.γ) = σ.I b ∅) (rs : AlongRegularLocalRings ⊥ (l.map σ.γ)) {φ} (eφ : g.comp σ.f = φ) :
    ∃ (χ : _ → σ.B) (J : _) (k : _), ∃ a ∈ S.U, 𝔞.IsTheta 𝔶 σ.u (σ.γ ∘ χ) ∧ Crossing (ordinaryFaceComplex ν C {false} φ) ((𝔱.fr n S).cxR ((𝔱.fr n S).ord 𝔱.𝔫) (φ.comp ν.oo))
      ((𝔱.fr n S).polys (𝔞.set n)) (g ∘ χ) (Sh.top (n + 1) 𝔱.𝔫.K) J (φ (uu ν C a)) k := by
  subst eφ
  have lt : C.edge < n := by have := EdgeLemmas.cut_cases C; omega
  have : NeZero (n - C.edge) := ⟨by omega⟩
  have d : (maximalIdeal R).comap g = (σ.I b {C.edge}).comap σ.γ := Ideal.ext fun a => by
    rw [← ker]; exact (isUnit_map_iff (algebraMap R L) _).not.symm.trans (by rw [res, isUnit_iff_ne_zero]; exact not_not)
  have le (e) := (σ.hat₀_eq e).ge.trans (Sh.PatchedCrossing.hat₀_le 𝒪.real σ.chain.large σ.near e)
  have x : _ ≤ (σ.I b {C.edge}).comap σ.γ := σ.on.trans (Ideal.ker_le_comap _)
  obtain ⟨θ, th⟩ := σ.exists_th s U line 𝔞
  have div := σ.div s U kz th fo
  obtain ⟨a, m, off, mu, br⟩ := exists_u σ s U (C := C)
  obtain ⟨χ, Φ, tame, one, vec⟩ := exists_single R σ.atSeed (m := C.edge + 1) (m' := n - C.edge) (by omega) (cells (ν := ν) kz) (w := σ.f (EdgeLemmas.wOf ν)) (fun u => (u.map σ.γ).ne_zero σ.γ_w) σ.flat_w
  replace vec := val_eq div.toGen vec
  replace rs : AlongRegularLocalRings (𝒪.Th.sheet σ.x ⊔ .span {σ.f (EdgeLemmas.wOf ν)}) (l ++ [σ.f (uu ν C a)]) := by
    refine regularSeq_of_map (g := σ.γ) (fun J => (σ.pure s U J).trans (sup_assoc ..).le) le_rfl ?_
    rw [(Ideal.map_eq_bot_iff_le_ker σ.γ).2 (sup_le σ.on ((Ideal.span_singleton_le_iff_mem _).2 σ.γ_w)), List.map_append, AlongRegularLocalRings, along_append, e, bot_sup_eq]
    exact ⟨rs, fun y m => ((σ.prime s U ∅).mem_or_mem m).resolve_left off, trivial⟩
  obtain ⟨thin, nu, k, hk, nk, depth⟩ := sl.cross div.meet tame (fun _ => le _) (σ.branch_w s U lt _) rs x
    (Ideal.le_comap_of_map_le (by rw [Ideal.map_ofList, e]; exact σ.I_mono (Set.empty_subset _))) mu (by rw [Ideal.mem_comap, map_natCast]; exact σ.p_notMem s U _) br
  replace one : Single (ordinaryFaceComplex ν C {false} (g.comp σ.f)) _ _ _ _ :=
    one g thin (not_not.1 fun m => σ.disc_notMem s U {C.edge} (d.le m)) (by rw [d]; exact fun _ => σ.faces s U) (((le _).trans x).trans d.ge)
  obtain ⟨ρ, eρ⟩ : ∃ ρ : 𝕋 (OO W) D.K n →+* R, ρ.comp (𝔱.fr n S).ι = (g.comp σ.f).comp ν.oo :=
    (𝔱.fr n S).exists_retr.elim fun κ h => ⟨((g.comp σ.f).comp ν.oo).comp κ, by rw [RingHom.comp_assoc, h.1, RingHom.comp_id]⟩
  obtain ⟨t, top⟩ := (div.top_part_eigensystem ker g res (EdgeLemmas.opP (𝔞.set n) ρ) (EdgeLemmas.eqv_frame σ.chain.deep (f := g.comp σ.f) (g := ρ) (RingHom.congr_fun eρ.symm) _)).2.2.2 true
  exact ⟨fun T => χ (EdgeLemmas.lift ν T), _, k, a, m, fun T m a c h => (congrArg (_ * ·) (vec ⟨T, m⟩)).trans (th.spec ⟨T, m⟩ a c h), one.off, one.top,
    kills_frame eρ top (fun T => (res _).trans (congrArg q (vec T))) hk, nu, nk, depth⟩

theorem nonempty_site (h : b + D.N ≤ n + 1) {𝔮 : Ideal σ.G} [𝔮.IsPrime] (le : σ.I b {C.edge} ≤ 𝔮)
    (ap : ∀ (k : Type) [Field k] (q : σ.B →+* k), RingHom.ker q = 𝔮.comap σ.γ → Apart ν C h (q.comp σ.f)) : Nonempty (Site ν C h 𝔞 𝔶 ((zer D b {C.edge}).locus 𝔶 S)) := by
  have : IsRegularLocalRing (OO (𝔱.fr n S).Λ) := inferInstanceAs (IsRegularLocalRing (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing (𝔱.fr n S).Λ)))
  have : IsCM σ.B := by
    obtain ⟨_, _⟩ := ν.regular
    have := ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (OO ν.Λ)
    have := ArtinAllFields.Stalk.isFFinite p σ.stalkB.surj
    exact σ.stalkB.etale.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ fun u => σ.centre.ge s.p_mem (by simpa only [map_natCast] using u.map σ.γ))
  have := σ.prime s U {C.edge}
  obtain ⟨l, wt, e, rs, par⟩ := exists_params σ s U
  obtain ⟨B, O, O', _, _, _, _, _, _, _, f, g, π, q, _, kf, kq, res, res', z, reg, su, ker, sl⟩ := exists_rings σ.stalkB.surj le ((ν.ok σ.chain.deep).2.2.comp σ.flatB) (par _)
  rw [RingHom.coe_comp, ← List.map_map] at e rs
  refine ⟨{ B, O, O', f := f.comp σ.f, γ := g, π, s := q.comp σ.u, apart := ap _ _ kf, ker_s := by rw [← RingHom.comap_ker, kq, σ.comap_I s U]
            ov := fun a => (res _).trans (congrArg q (σ.gamma_ultrapowerMap a)), splits := ?_, weightsLeKer := wt.le.trans z, reg, surj := su, ker_π := ker, cross := ?_ }⟩
  · rw [show (residue O).comp (g.comp (f.comp σ.f)) = (q.comp σ.γ).comp σ.f from RingHom.ext fun _ => res _]
    exact σ.splits s q kq.ge
  obtain ⟨χ, J, k, a, m, th, cr⟩ := crossing σ s U line kz fo kq (g := π.comp (g.comp f)) res' sl e rs (φ := (π.comp g).comp (f.comp σ.f)) rfl
  refine ⟨false, fun T => g (f (χ T)), J, k, a, m, fun T m a c h => ?_, cr⟩
  rw [Function.comp_apply, res]
  exact (q.map_mul ..).symm.trans (congrArg q (th T m a c h))

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcSiteLemmas
