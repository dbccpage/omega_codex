import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

omit [Algebra ℤ_[p] W] in
theorem blk_le {J : Ideal (𝒰 W D.K n)} (a : Cond.all W n {} S ≤ J) (w : relWt W n (blk D b) ≤ hecke J) : (blk D b).all W n S ≤ J := by
  refine sup_le (le_sup_left.trans a) (Ideal.span_le.2 fun r h => ?_)
  have k {r} (h : Cond.Eqn W {} (uS W D.K n).toLoc r) : r ∈ J := a (Ideal.mem_sup_right (Ideal.subset_span h))
  cases h with
  | w => exact k .w
  | tri v g i l h => exact k (.tri v g i l h)
  | chr v g i => exact k (.chr v g i)
  | tors v g j h => exact k (.tors v g j h)
  | wt v g i h e m =>
    have := w (Ideal.subset_span ⟨v, g, i, h, e, m, rfl⟩)
    rwa [Ideal.mem_comap, map_sub, epow, AlgHom.commutes, show data W _ n ((uT W _ n).δ v g i) = (uS W _ n).δ v g i from congrArg (·.δ v g i) (map_data (O := W) (F := D.K) (n := n))] at this
  | cut v g i l h => exact k (.cut v g i l h)
  | zero _ h | half _ _ _ _ h _ | tie _ _ _ _ h | modp _ h _ => exact False.elim h

namespace Site
variable [Module.Finite W₀ W] (σ : Site 𝒪 𝔰 ν) (s : Seed b 𝔶 S 𝔰) (U : IsUnobstructed₃ 𝔶 S)
include s U

theorem t_of_det (g : σ.B →+* R) (h : ∀ a ∈ S.U, ∏ i : Fin (C.k' + 1), g (σ.f (ultraLimitHom _ fun _ => (ν.y.δ (sh C.c' i) a).1)) = 1) (j : Fin n) (e : j.1 = C.edge) :
    σ.u ((uS _ _ n).t j) ∈ (RingHom.ker g).map σ.γ := by
  have cc := cut_cases C
  have l : C.c' + C.k' ≤ n := by omega
  have := (σ.domain s U).1
  obtain ⟨Ω, _, ω, inj⟩ := exists_field σ.G
  obtain ⟨J, mem, prod⟩ : ∃ J : Finset (Fin (n + 1)), (∀ i, i ∈ J ↔ C.c' ≤ i.1 ∧ i.1 ≤ C.c' + C.k') ∧ ∀ f : _ → Ω, ∏ i, (if i ∈ J then f i else 1) = ∏ i : Fin (C.k' + 1), f (sh C.c' i) := by
    refine ⟨Finset.univ.image (sh C.c' : Fin (C.k' + 1) → _), fun i => ?_, fun f => ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, Summands₂.sh_val l]
      exact ⟨fun ⟨a, _⟩ => by omega, fun h => ⟨⟨i.1 - C.c', by omega⟩, Nat.add_sub_cancel' h.1⟩⟩
    · rw [Fintype.prod_ite_mem, Finset.prod_image fun a _ c _ e => by simpa [Fin.ext_iff, Summands₂.sh_val l] using e]
  refine (σ.const_le (J := J)).1 (Ideal.map_le_of_le_comap (Ideal.span_le.2 ?_)) j (by rw [mem, mem, Fin.val_succ, Fin.val_castSucc]; omega)
  rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩
  have E : σ.γ (σ.x (ArtinSoluble.Iwasawa.of _ (S.torusElementOfFamily (fun _ => J) a))) = σ.γ (∏ i : Fin (C.k' + 1), σ.f (ultraLimitHom _ fun _ => (ν.y.δ (sh C.c' i) a).1)) := inj <| by
    refine (congrArg Units.val (σ.atSeed.torChr ((ω.comp σ.γ).comp σ.f) (S.torusElementOfFamily (fun _ => J) a))).symm.trans ?_
    rw [map_prod, map_prod, ← prod fun i => ω (σ.γ (σ.f (ultraLimitHom _ fun _ => (ν.y.δ i a).1))), Sh.Datum.torChr, Units.coe_prod, Fld.Lev.torusElementOfFamily_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases k : i ∈ J
    · simp only [k, if_true]; exact congrArg (fun x => ω (σ.γ (σ.f x))) (Sh.lim_red ν.Λ fun _ => (ν.y.δ i a).1)
    · simp only [k, if_false, map_one, Units.val_one]
  have := Ideal.mem_map_of_mem σ.γ ((RingHom.sub_mem_ker_iff g).2 ((map_prod g ..).trans ((h a m).trans g.map_one.symm)))
  rwa [map_sub, ← E, ← map_sub, ← map_one σ.x, ← map_sub] at this

variable {𝔞 : LevelAlphabet 𝔱 S} {θ : (𝔱.fr n S).polys (𝔞.set n) →+* σ.G} (th : IsTh (Cond.locus {} 𝔶 S) σ.u θ)
include th
theorem theta_mem (G : 𝔞.Generic A 𝔶 b) (T : (𝔱.fr n S).polys (𝔞.set n)) (z : (𝔱.fr n S).theta (RankInduction₂.hecke ((blk D b).locus 𝔶 S)) T.1 = 0) : θ T ∈ σ.I b ∅ := by
  have a₀ := U.at_of_std nil_std
  have a₁ : (blk D b).At 𝔶 := U.at_of_std (zero_condition_std ∅)
  have N := U.nice a₀
  have N' := U.nice a₁
  have l : (blk D b).locus 𝔶 S ≤ 𝔰 := (nice s U (zero_condition_std ∅) (s.zero_condition_all_le ∅)).ge
  have le := s.locus_le U a₀.toValid ⟨N'.prime, (sheet_le_all _).trans N'.ge, l⟩
  have := G.line.noeth σ.chain.deep N.prime N.ge
  obtain ⟨a, c, nc, h⟩ := G.line.defAt σ.chain.deep N.prime N.ge th.letter
    (Inner.smooth G.base G.level U a₀ rfl (s.inner ⟨N'.prime, le, l⟩ (U.p_mem a₁).1 fun j => (U.t_mem a₁ j).1)).1 T.2
  have k := ThetaCoefficients.th_mono σ.chain.deep G.line G.lineY (Ideal.comap_mono le) th.letter T.2 h
  rw [Frame.Th, z, mul_zero] at k
  refine ((σ.prime s U _).mem_or_mem (x := σ.u (data _ _ n c)) ?_).resolve_left fun m => nc ((σ.comap_I s U ∅).le m)
  rw [th.spec T _ _ (TowerConstituents.thU h)]
  have := ThetaCoefficients.gen_eq_zero.1 k.symm
  exact (σ.comap_I s U ∅).ge this

variable (kz : 𝔞.HasKatz 𝒪 S) (fo : Forced S 𝔱 ((zer D b {C.edge}).locus 𝔶 S) C)
include kz fo
set_option maxHeartbeats 400000 in
theorem line (e : (zer D b {C.edge}).locus 𝔶 S = 𝔦) : ∃ val, 𝔞.Cuts ((𝔱.fr n S).ord _) ((RankInduction₂.gen 𝔦).comp (data (OO W) D.K n).toRingHom) val ∧ 𝔞.IsTheta 𝔶 (RankInduction₂.gen 𝔦) val := by
  have := (σ.domain s U).1
  have pr := σ.prime s U {C.edge}
  obtain ⟨R, L, _, _, _, l, π, il, su, k⟩ : ∃ (R L : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Field L) (l : σ.G →+* R) (π : R →+* L),
      Function.Injective l ∧ Function.Surjective π ∧ RingHom.ker (π.comp l) = σ.I b {C.edge} := by
    generalize σ.I b {C.edge} = P at pr
    exact ⟨Localization.AtPrime P, P.ResidueField, _, inferInstance, inferInstance, algebraMap _ _, residue _, IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors, residue_surjective, P.ker_algebraMap_residueField⟩
  have K {K : Type} [Field K] (_ : CharZero K) {φ : K →+* L} {s₀ : 𝒰 (OO W) D.K n →+* K} (e : ∀ a, φ (s₀ a) = π.comp l (σ.u a)) (g : 𝕋 (OO W) D.K n →+* K) (eg : ∀ r, g r = s₀ (data _ _ n r)) :
      ∃ val, 𝔞.Cuts ((𝔱.fr n S).ord _) g val ∧ 𝔞.IsTheta 𝔶 s₀ val := by
    have E (r) : π (l (σ.u (data _ _ n r))) = φ.comp g r := ((congrArg φ (eg r)).trans (e _)).symm
    obtain ⟨-, top, up, -⟩ := (σ.div s U kz th fo).top_part_eigensystem k (C := L) ((π.comp l).comp σ.γ) (fun _ => rfl) (opP _ (φ.comp g))
      (eqv_frame (f := ((π.comp l).comp σ.γ).comp (algebraMap (OO ν.Λ) σ.B)) (g := φ.comp g) σ.chain.deep (fun a => by exact (congrArg (π.comp l) (σ.gamma_ultrapowerMap a)).trans (E _)) _)
    obtain ⟨χ, I, h, top⟩ := top fun a m => (congrArg (π.comp l) m).trans (map_zero _)
    obtain rfl : χ = (π.comp l).toMonoidHom.comp θ.toMonoidHom := MonoidHom.ext fun T => (h T).elim fun _ ⟨a, c⟩ => c.symm.trans (congrArg (π.comp l) a)
    obtain ⟨m, c, pr, hv⟩ := top.line up ((MC.LValueAlgebra.same (𝔱.fr n S) 𝔱.𝔫 (φ.comp g) fun X _ => ∃ b, ∀ i > b, Subsingleton (X.X i)).mp (MC.LValueAlgebra.above _ _ σ.chain.deep _))
      (th.occurs σ.chain.deep il su E fun _ => rfl)
    exact th.line σ.chain.deep e eg pr hv
  replace e := (σ.comap_I s U _).trans e
  have : 𝔦.IsPrime := e ▸ pr.comap _
  obtain ⟨φ, eφ⟩ := exists_ext (J := 𝔦) ((π.comp l).comp σ.u) (by rwa [← RingHom.comap_ker, k])
  exact K (TowerConstituents.charZero_gen fun m => σ.p_notMem s U {C.edge} (map_natCast σ.u p ▸ e.ge m)) (φ := φ) (RingHom.congr_fun eφ) _ fun _ => rfl

set_option maxHeartbeats 600000 in
theorem values [IsLocalRing R] {x g} {val : _ → R} (k : RingHom.ker x = (zer D b {C.edge}).locus 𝔶 S) (df : 𝔞.Deforms 𝔶 b ((𝔱.fr n S).ord _) x g val) (w : g (uT _ _ n).w = 0) :
    ∃ J : Ideal σ.G, RankInduction₂.hecke (J.comap σ.u) = RingHom.ker g ∧ (𝔞.Cuts ((𝔱.fr n S).ord _) g val → ∀ T, θ T ∈ J → val T.1 = 0) ∧
      ∀ g₃ : C.𝕋₃ (OO W) D.K →+* R, g₃.comp (C.in₀ _ _).toRingHom = g → (∀ r, residue R (g₃ r) = x (C.data₃ _ _ r)) → ends₃ (OO W) C S ≤ RingHom.ker g₃ →
        ∀ j : Fin n, j.1 = C.edge → σ.u ((uS _ _ n).t j) ∈ J := by
  have := (σ.domain s U).1
  have dp := σ.chain.deep
  obtain ⟨L, _, q, i, kq, ei⟩ : ∃ (L : Type) (_ : Field L) (q : σ.G →+* L) (i : ResidueField R →+* L), RingHom.ker q = σ.I b {C.edge} ∧ ∀ a, q (σ.u a) = i (x a) := by
    obtain ⟨_, _, q, kq⟩ := σ.exists_point s U {C.edge}
    obtain ⟨L, _, i, i', e⟩ := Sh.AutomorphicLocus.exists_common (q.comp σ.u) x fun a => by rw [← RingHom.comap_ker, kq, σ.comap_I s U, ← k, RingHom.mem_ker]
    exact ⟨L, _, i.comp q, i', (RingHom.ker_comp_of_injective q i.injective).trans kq, e⟩
  obtain ⟨R', _, _, _, ι, f, _, inj, ov, rι, rf⟩ := RankOnePolynomial.exists_over (g.comp (𝔱.fr n S).ι) ((ν.ok dp).2.2.comp σ.flatB) i (q.comp σ.γ)
    fun a => (congrArg i (df.ov _)).trans ((congrArg q (σ.gamma_ultrapowerMap a)).trans (ei _)).symm
  obtain ⟨sh, top, -⟩ := (σ.div s U kz th fo).top_part_eigensystem kq f rf (opP _ (ι.comp g)) (eqv_frame (f := f.comp (algebraMap (OO ν.Λ) σ.B)) (g := ι.comp g) dp (by exact ov) _)
  have rv (T : (𝔱.fr n S).polys (𝔞.set n)) : algebraMap R' L (ι (val T.1)) = q (θ T) := by
    obtain ⟨a, c, un, h⟩ := th.frac T
    refine (un.map q).mul_left_cancel ?_
    rw [← q.map_mul, th.spec T a c h, rι, ei, ei, ← i.map_mul]; exact congrArg i (df.theta _ T.2 a c h)
  have has := df.has.map ι
  have pu := σ.pure_le s U (has.2.elim fun c hv => sh c fun T => by rw [ordinaryFrameOperator_apply, hv]; exact rv T)
    (show f (σ.f (wOf ν)) = 0 from (ov _).trans (by rw [RingHom.comp_apply, ι_w, w, ι.map_zero]))
  obtain ⟨χ, I, h, top⟩ := top ((Ideal.ker_le_comap _).trans pu)
  have M (T) : θ T ∈ (RingHom.ker f).map σ.γ ↔ χ T = 0 := by
    obtain ⟨a, e : _ = θ T, e'⟩ := h T
    rw [← e, ← e']; exact ⟨fun m => pu m, fun m => Ideal.mem_map_of_mem _ m⟩
  have ku : rel₀ (OO W) n S ≤ RankInduction₂.hecke (RingHom.ker σ.u) := by
    have := RingHom.ker_isPrime σ.u
    have := Sh.AutomorphicLocus.isCNL_quotient_of_sols_le (le_sup_left.trans σ.ker)
    have := Summands₂.mk_local (RingHom.ker_ne_top σ.u)
    exact fun r m => Ideal.Quotient.eq_zero_iff_mem (I := RingHom.ker σ.u) |>.1
      ((Sh.AutomorphicLocus.sol_dat (Ideal.Quotient.mkₐ (OO W) (RingHom.ker σ.u)) ((le_sup_left.trans σ.ker).trans Ideal.mk_ker.ge)).2 m)
  obtain ⟨hk, cut⟩ := th.values dp ku top (fun T => (h T).elim fun a ⟨e, e'⟩ => e' ▸ (rf a).trans (congrArg q e)) has rv ((le_sup_left.trans df.ker).trans (RingHom.ker_comp_of_injective g inj).ge)
  refine ⟨(RingHom.ker f).map σ.γ, Ideal.ext fun r => ?_, fun ⟨e, on, su⟩ T m => (map_eq_zero_iff ι inj).1 (cut _ (on.map ι) (fun T m => su T (Finsupp.support_mapRange m)) T ((M T).1 m)),
    fun g₃ e₀ res ends => σ.t_of_det s U f fun a m => ?_⟩
  · obtain ⟨T, a, c⟩ := hk r
    rw [Ideal.mem_comap, Ideal.mem_comap, ← a, M, c]; exact map_eq_zero_iff ι inj
  refine det_other dp σ.chain.large (g := ι.comp g₃) (ends.trans (RingHom.ker_comp_of_injective g₃ inj).ge) (f := f.comp σ.f) (fun a => (ov a).trans (congrArg ι (RingHom.congr_fun e₀ _).symm))
    ?_ (algebraMap R' L) ?_ m
  · rw [← map_natCast (f.comp σ.f), ← map_mul]
    exact .of_map (algebraMap R' L) _ ((rf _).trans_ne fun e => σ.disc_notMem s U _ (kq.le e)).isUnit
  · rw [← RingHom.comp_assoc, show (algebraMap R' L).comp f = q.comp σ.γ from RingHom.ext rf,
      show (algebraMap R' L).comp (ι.comp g₃) = (q.comp σ.u).comp (C.data₃ _ _).toRingHom from RingHom.ext fun r => (rι _).trans ((congrArg i (res r)).trans (ei _).symm)]
    exact σ.splits s q kq.ge
end Site

theorem Site.atEdge [Module.Finite W₀ W] (σ : Site 𝒪 𝔰 ν) (s : Seed (C.c + b) 𝔶 S 𝔰) {𝔞 : LevelAlphabet 𝔱 S} (G : 𝔞.Generic A 𝔶 (C.c + b)) (kz : 𝔞.HasKatz 𝒪 S) (fo : Forced S 𝔱 𝔦 C)
    (e : (zer D (C.c + b) {C.edge}).locus 𝔶 S = 𝔦) : 𝔞.AtEdge 𝔶 b C 𝔦 := by
  obtain ⟨θ, th⟩ := σ.exists_th s G.unob G.line 𝔞
  rw [← e] at fo
  refine ⟨σ.line s G.unob th kz fo e, fun R _ _ _ x g val k df w => ?_⟩
  obtain ⟨J, hk, cut, t⟩ := σ.values s G.unob th kz fo (k.trans e.symm) df w
  have l := blk_le (σ.ker.trans (Ideal.ker_le_comap (K := J) _)) ((le_sup_right.trans df.ker).trans hk.ge)
  refine ⟨fun c T m z => cut c ⟨T, m⟩ (Ideal.map_le_of_le_comap l (σ.theta_mem s G.unob th G _ z)), fun g₃ a c d => ?_⟩
  rw [← hk, ← e, ← σ.comap_I s G.unob]
  exact Ideal.comap_mono (Ideal.comap_mono (Ideal.map_le_of_le_comap (zero_condition_all_le_iff.2 ⟨l, t g₃ a c d⟩)))

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
