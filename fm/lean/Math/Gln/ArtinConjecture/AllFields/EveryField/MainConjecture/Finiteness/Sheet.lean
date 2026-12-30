import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (O : Type) [CommRing O] [IsCoef p O] [IsScal p O] {A : Set (Place p)} {S₀ : F.Lev}

section
variable {Λ : Type} [CommRing Λ] {b : Gal.Frame F} {S : F.Lev}

theorem span_generic [IsDomain Λ] (𝔰 : Ideal Λ) [𝔰.IsPrime] (y : F.G → Gal.Mat n Λ)
    (h : Submodule.span 𝔰.ResidueField (.range fun g => (y g).map (algebraMap Λ 𝔰.ResidueField)) = ⊤) :
    ∃ c ∉ 𝔰, ∀ m, c • m ∈ Submodule.span Λ (.range y) := by
  let L : Gal.Mat n Λ →ₗ[Λ] Gal.Mat n (Localization.AtPrime 𝔰) := (Algebra.linearMap _ _).mapMatrix
  have inj : Function.Injective L := Matrix.map_injective (IsLocalization.injective _ 𝔰.primeCompl_le_nonZeroDivisors)
  have top := Top.Gen.span_of_residue (L ∘ y) h
  have : (⟨𝔰, ‹_›⟩ : PrimeSpectrum Λ) ∉ Module.support Λ (Gal.Mat n Λ ⧸ Submodule.span Λ (.range y)) := by
    refine Module.notMem_support_iff'.2 ((Submodule.mkQ_surjective _).forall.2 fun m => ?_)
    obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span 𝔰.primeCompl _ _ (L m) (top.ge trivial)
    rw [Set.range_comp, ← Submodule.map_span, Submonoid.smul_def, ← L.map_smul] at hc
    obtain ⟨m', a, e⟩ := hc
    obtain rfl := inj e
    exact ⟨c, c.2, (Submodule.Quotient.mk_eq_zero _).2 a⟩
  obtain ⟨c, a, ne⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 this)
  exact ⟨c, ne, fun m => (Submodule.Quotient.mk_eq_zero _).1 (Module.mem_annihilator.1 a (Submodule.Quotient.mk m))⟩

theorem isSeedAt_of_isSeed [IsCNL Λ] [IsDomain Λ] (ok : Gal.Ok n b S) (φ : Gal.Y n b S →+* Λ) [IsLocalHom φ] (𝔰 : Ideal Λ) [𝔰.IsPrime]
    (hz : (Gal.Point.mk ((algebraMap Λ 𝔰.ResidueField).comp φ)).IsSeed) : Sh.IsSeedAt S ((Gal.upt n b S).map φ) 𝔰 := by
  have ht (j) : φ ((Gal.upt n b S).t j) ∈ 𝔰 := Ideal.algebraMap_residueField_eq_zero.1 (hz.le (Ideal.subset_span (.inr ⟨j, rfl⟩)))
  refine ⟨‹_›, ht, span_generic 𝔰 _ (top_unique ((Eq.ge (hz.spans ok).1).trans (Submodule.span_mono (Set.image_subset_range _ _)))), ?_⟩
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := 𝔰))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := 𝔰))
  let q := (Ideal.Quotient.mk 𝔰).comp φ
  let ι := q.comp (algebraMap ℤ_[p] _)
  let f := algebraMap (Λ ⧸ 𝔰) 𝔰.ResidueField
  replace hz : (Gal.Point.mk (f.comp q)).IsSeed := hz
  have h := (Gal.isLocPt_universalPoint n b S).map q
  have h0 : ((Gal.upt n b S).map q).t = 0 := funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (ht j)
  let χ (i) : F.G →* (Λ ⧸ 𝔰)ˣ := MonoidHom.toHomUnits
    ⟨⟨((Gal.upt n b S).map q).χ i, by rw [GPt.χ, h.one]; simp⟩, fun _ _ => by simp only [GPt.χ]; rw [h.mul, Gal.groupMul_y_eq_algebraMul, h0, Gal.triangularAlgebraMul_zero_diag]⟩
  obtain ⟨has, tt, io⟩ := h.toTorus_sum ok.deep ι h0 χ fun _ _ => rfl
  have c := ArtinAllFields.Pt.chr_ofChr ι (η := S.sum χ) ⟨maximalIdeal _, inferInstance, h.p_mem, Fld.Lev.sum_sub_one_mem has fun i g => by
    simpa [GPt.coord, Gal.Frame.o, χ, GPt.χ] using h.mem (.y g i i)⟩
  have k := Gal.torus_ker q (f := f) (tt.map f) (fun w m d i => by
    rw [Ideal.mem_bot, sub_eq_zero, ArtinAllFields.Pt.coe_chr_map, c, sub_eq_zero.1 (io w m d i)]; rfl) ok hz.le
  rw [show RingHom.ker ((ArtinAllFields.Pt.ofChr ι (S.sum χ)).map f) = _ from RingHom.ker_comp_of_injective _ (IsFractionRing.injective (Λ ⧸ 𝔰) 𝔰.ResidueField)] at k
  refine ⟨.ofChr ι (S.sum χ), fun g i => ?_, ⟨RingHom.ker_isPrime _, k.1, by rw [k.2.1]; exact hz.seed⟩, by rw [k.2.1]; exact hz.chain,
    fun I a c => hz.regular I ((k.2.2 I).1 ⟨a, c⟩)⟩
  rw [c, show S.glob i (S.toCl g) = S.emb i (S.sec (S.toCl g)) from rfl, Fld.Lev.sum_emb, (BaseChange₃.hypU_of_full ok.full).artin_section, S.desc_toCl (has i)]
  rfl

theorem isRep_of_isLocPt [IsCNL Λ] [Algebra ℤ_[p] Λ] {P : GPt F n Λ} (h : IsLocPt (.std F A) S P) (dp : S.IsDeep) : Sh.IsRep S P where
  repIsFlagged := h.toIsFlagged
  chart v := by simpa using h.chart v.1.1 (Top.Gen.deep_of dp v.1.2 v.2)
  p_mem := h.p_mem
  y_mem g i k := h.mem (.y g i k)
  η_mem v i := by simpa [GPt.coord, Gal.Frame.o] using h.mem (.η v i)

omit [IsScal p O] in
theorem isUniv_base (𝒜 : EisensteinContinuation₃.Base O n b S) : IsUniv O b S 𝒜.P := by
  refine ⟨inferInstance, EisensteinContinuation₃.InitialPoints₂.isLocPt 𝒜, fun C _ _ _ _ Q h => ?_⟩
  obtain ⟨f, _, rfl⟩ := h.exists_hom
  obtain ⟨g, e, un⟩ := EisensteinContinuation₃.InitialPoints₂.hom_of_etale 𝒜 (EisensteinContinuation₃.InitialPoints₂.etale 𝒜) f
  have lo : IsLocalHom g.toRingHom := ((local_hom_TFAE g.toRingHom).out 3 1).1 (by
    rw [← 𝒜.max, Ideal.map_map, show g.toRingHom.comp 𝒜.ι = f from RingHom.ext e, ringJacobson_eq_maximalIdeal]
    exact ((local_hom_TFAE f).out 1 3).1 ‹_›)
  refine ⟨g, ⟨⟨lo.1⟩, congrArg (Gal.upt n b S).map (funext e)⟩, fun z ⟨l, e⟩ => un z ?_⟩
  have : IsLocalHom z.toRingHom := ⟨l.1⟩
  exact RingHom.congr_fun (Gal.Y.hom_ext (f := z.toRingHom.comp 𝒜.ι) (g := f) e)
end

theorem exists_sheet (inp : Inputs) (hn : 0 < n) (hF : F.IsBase (n + 1) A) (dp : S₀.IsDeep) :
    ∃ S ≥ S₀, ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : IsDomain Λ) (_ : IsIntegrallyClosed Λ) (_ : Algebra ℤ_[p] Λ) (_ : Algebra O Λ) (_ : FFinite p Λ) (P : GPt F n Λ) (𝔰 : _),
      IsUniv O (.std F A) S P ∧ OnSheet S P 𝔰 ∧ ∀ s, (Ideal.span (P.t '' s)).IsPrime ∧ (p : Λ) ∉ Ideal.span (P.t '' s) ∧ ∀ i ∉ s, P.t i ∉ Ideal.span (P.t '' s) := by
  obtain ⟨S, le, sd, large⟩ := Top.Gen.exists_level (b := .std F A) hF dp
  obtain ⟨𝒜, -⟩ := EisensteinContinuation₃.InitialPoints₂.exists_base O S n (.std F A)
  have fc (s : Set (Fin n)) := EisensteinContinuation₃.InitialPoints₂.faces 𝒜 sd.toClean (Fin.succ '' s) (J := .span (𝒜.P.t '' s)) (by rw [Set.image_image]; rfl)
  obtain ⟨pr, ic, reg⟩ := EisensteinContinuation₃.InitialPoints₂.faces 𝒜 sd.toClean ∅ (J := ⊥) (by simp)
  have : IsDomain 𝒜.A := .of_bot_isPrime _
  have := (EisensteinContinuation₃.InitialPoints₂.normal 𝒜 sd.toClean).1
  let alg := (padicIntHom p 𝒜.A).toAlgebra
  have pt := EisensteinContinuation₃.InitialPoints₂.isLocPt 𝒜
  have := (isUniv_base O 𝒜).loc
  have : PComplete p 𝒜.A := .of_mem (maximalIdeal _) pt.p_mem
  have : CharP (ResidueField 𝒜.A) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 pt.p_mem)
  have : IsAlgClosed (ResidueField 𝒜.A) := .of_ringEquiv _ _ (.ofBijective (ResidueField.map (algebraMap O 𝒜.A)) ⟨RingHom.injective _, .of_comp (g := residue O) 𝒜.res⟩)
  refine ⟨S, le, 𝒜.A, _, inferInstance, ‹_›, .of_equiv (RingEquiv.quotientBot 𝒜.A), alg, inferInstance, .of_completeNoetherianLocal p _, 𝒜.P, 𝒜.AugmentationIdealModP, isUniv_base O 𝒜,
    ⟨hF.f1, sd.deep, large, isRep_of_isLocPt pt sd.deep, isSeedAt_of_isSeed sd.toOk 𝒜.ι _ (sd.seed _ ?_),
      fun e => pr.one_notMem (reg 0 id 1 (by simp [e])), fun j => ?_, fun v h => pt.η_zero v fun a => h (S.mem_primes.2 a.2)⟩, fun s => ?_⟩
  · let _ := 𝒜.ι.toAlgebra
    have : Module.Flat (Gal.Y n (.std F A) S) 𝒜.A := 𝒜.flat
    have : IsLocalHom (algebraMap (Gal.Y n (.std F A) S) 𝒜.A) := EisensteinContinuation₃.InitialPoints₂.ι_local 𝒜
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Gal.Y n (.std F A) S) (B := 𝒜.A)
    exact (congrArg (Ideal.comap 𝒜.ι) 𝒜.AugmentationIdealModP.ker_algebraMap_residueField).trans (Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝒜.A) _)
  · obtain ⟨pr, -, reg⟩ := fc {j}ᶜ
    refine ⟨_, Ideal.span_le.2 (Set.image_subset_iff.2 fun i _ => EisensteinContinuation₃.InitialPoints₂.t_mem 𝒜 i), pr, fun i => ⟨?_, fun ne => Ideal.subset_span ⟨i, ne, rfl⟩⟩⟩
    rintro m rfl
    exact pr.one_notMem (reg i.succ (by simp) 1 (by rwa [mul_one]))
  · obtain ⟨pr, -, reg⟩ := fc s
    exact ⟨pr, fun m => pr.one_notMem (reg 0 (by simp) 1 (by rwa [mul_one])), fun i h m => pr.one_notMem (reg i.succ (by simpa using h) 1 (by rwa [mul_one]))⟩

end ArtinAllFields.EF.MC.TupleFiniteness
