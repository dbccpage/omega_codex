import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Torus
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Minimal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Base
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
variable {O A k : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [Field k]
variable {φ : Y n b S →+* A} [IsLocalHom φ] {ι : O →+* A} {f : A →+* k} {x : Pt O (S.Tor (n + 1)) k}

theorem exists_omega (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [IsLocalRing K] (hp : (p : K) ∈ maximalIdeal K) :
    ∃ (E : Type) (ω : E → K), (∀ o : K, ∃ (s : Finset E) (c : E → ℤ), o - ∑ e ∈ s, (c e : K) * ω e ∈ maximalIdeal K) ∧
      ∀ (s : Finset E) (c : E → ℤ), ∑ e ∈ s, (c e : K) * ω e ∈ maximalIdeal K → ∀ e ∈ s, (p : ℤ) ∣ c e := by
  have : CharP (ResidueField K) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    ((map_natCast _ p).symm.trans ((residue_eq_zero_iff _).2 hp))
  let _ := ZMod.algebra (ResidueField K) p
  let B := Module.Free.chooseBasis (ZMod p) (ResidueField K)
  choose ω hω using fun e => residue_surjective (R := K) (B e)
  have sm (c : ℤ) (e) : residue K ((c : K) * ω e) = (c : ZMod p) • B e := by
    rw [map_mul, map_intCast, hω, Algebra.smul_def, map_intCast]
  refine ⟨_, ω, fun o => ⟨(B.repr (residue K o)).support, fun e => ((B.repr (residue K o) e).val : ℤ), ?_⟩, fun s c h e he => ?_⟩
  · rw [← residue_eq_zero_iff, map_sub, map_sum, sub_eq_zero]
    conv_lhs => rw [← B.linearCombination_repr (residue K o), Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sm, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [← residue_eq_zero_iff, map_sum, Finset.sum_congr rfl fun e _ => sm (c e) e] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (linearIndependent_iff'.1 B.linearIndependent s _ h e he)

omit [Fact p.Prime] in
theorem isCNL_iwasawa₂ [IsCoef p O] (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : IsCNL (Iwasawa O G) := {}

theorem max_map {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] {g : R →+* R'}
    (hg : Function.Surjective g) : (maximalIdeal R).map g = maximalIdeal R' := by
  have := IsLocalHom.of_surjective g hg
  refine le_antisymm (((local_hom_TFAE g).out 1 3 rfl rfl).1 this) fun y hy => ?_
  obtain ⟨x, rfl⟩ := hg y
  exact Ideal.mem_map_of_mem g fun u => (mem_maximalIdeal _).1 hy (u.map g)

theorem torus_mem_max (ok : Ok n b S) {y : S.𝔸 ℤ_[p] (n + 1)} (hy : y ∈ maximalIdeal _) : Y0.torus n b S y ∈ maximalIdeal (Y0 n b S) := by
  have loc := isLocPt_universalPoint n b S
  have lY : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have loc0 := loc.map (Ideal.Quotient.mk (I0 n b S))
  have sm : Pt.Small p (S.sum (Y0.chars n b S)) := small_sum loc0.p_mem fun i g => residue_chars loc0 i g
  revert y
  rw [Iwasawa.maximalIdeal_eq, Iwasawa.adicIdeal, PadicInt.maximalIdeal_eq_span_p]
  refine fun {y} hy => (show _ ≤ (maximalIdeal (Y0 n b S)).comap (Y0.torus n b S) from ?_) hy
  refine sup_le ?_ (Iwasawa.augIdeal_le.2 fun g _ => ?_)
  · simp [Ideal.map_span, Ideal.span_le, loc0.p_mem]
  · rw [Ideal.mem_comap, map_sub, map_one, Y0.torus, Pt.ofChr_of _ sm, ← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero,
      Fld.Lev.sum]
    simp [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    generalize S.art (g i) = c
    obtain ⟨h, rfl⟩ := toCl_surjective F.G S.set c
    rw [desc_toCl ((IsLocPt.toTorus_sum loc0 ok.deep (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S) fun i g => Y0.coe_chars n b S i g).1 i)]
    exact residue_chars loc0 i h

theorem isSeedPt_comap [IsCoef p O] {𝔱 : Ideal (S.𝔸 O (n + 1))} (t : S.IsSeedPt 𝔱) :
    S.IsSeedPt (𝔱.comap (Iwasawa.mapCoeff (S.Tor (n + 1)) (padicIntHom p O))) := by
  have r : S.ratios (𝔱.comap (Iwasawa.mapCoeff (S.Tor (n + 1)) (padicIntHom p O))) = S.ratios 𝔱 := by
    funext i j
    have e : ((Pt.univ O (S.Tor (n + 1))).pull (S.glob i / S.glob j)).zp =
        (Iwasawa.mapCoeff (S.Tor (n + 1)) (padicIntHom p O)).comp ((Pt.univ ℤ_[p] (S.Tor (n + 1))).pull (S.glob i / S.glob j)).zp := by
      rw [Pt.zp_pull_comm, Pt.zp_pull_comm, Pt.zp_eq_self_of_padicInt]; rfl
    exact ((Ideal.comap_comap _ _).trans (congrArg (fun q => 𝔱.comap q) e.symm))
  refine ⟨t.1.comap _, ?_, ?_⟩
  · rw [← Ideal.map_le_iff_le_comap]
    refine le_trans ?_ t.eis_le
    simp [Fld.Lev.eis, Fld.Lev.GlobalCharacterIdeal, Ideal.map_sup, Ideal.map_iSup, Iwasawa.augIdeal, Ideal.map_span, Set.image_image]
  · rw [r]; exact t.seed

theorem minimal_seed_of_torus [IsCoef p O] (ok : Ok n b S) (hφ : φ.Flat) (hm : (maximalIdeal _).map φ = maximalIdeal A)
    (hx : ((upt n b S).map φ).ToTorus b S ι f x)
    (ho : ((upt n b S).map (f.comp φ)).InOrder S x.chr ⊥) (hf : RingHom.ker f = (I0 n b S).map φ)
    (seed : S.IsSeedPt (RingHom.ker x)) (min : Minimal S.IsSeedPt (RingHom.ker (Y0.torus n b S))) :
    Minimal S.IsSeedPt (RingHom.ker x) := by
  refine ⟨seed, fun 𝔱 t le a ha => ?_⟩
  obtain ⟨-, -, Ψ, ex, hΨ, ez⟩ := exists_lift ok.deep hx ho hf.ge
  have cB := isCompleteNoetherianLocal_iwasawa₃ (p := p) (S.Tor (n + 1))
  have cO := isCNL_iwasawa₂ (p := p) (O := O) (S.Tor (n + 1))
  let B := S.𝔸 ℤ_[p] (n + 1)
  let BO := S.𝔸 O (n + 1)
  let ι0 : B →+* BO := Iwasawa.mapCoeff _ (padicIntHom p O)
  let j : O →+* BO := algebraMap O BO
  let π : B →+* Y0 n b S := Y0.torus n b S
  let I := (I0 n b S).map φ
  have nA : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top f) hf.ge)
  have : IsCNL (A ⧸ I) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hpO : (p : O) ∈ maximalIdeal O := IsCoef.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _)
  have hpA : (p : A) ∈ maximalIdeal A := ((isLocPt_universalPoint n b S).map φ).p_mem
  have hιA : ∀ o ∈ maximalIdeal O, ι o ∈ maximalIdeal A := fun o ho => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (IsCoef.maximalIdeal_eq.le ho)
    rw [map_mul, map_natCast]; exact Ideal.mul_mem_right _ _ hpA
  have hιA' : ∀ o, ι o ∈ maximalIdeal A → o ∈ maximalIdeal O := fun o h => by_contra fun u =>
    (mem_maximalIdeal _).1 h ((notMem_maximalIdeal.1 u).map ι)
  have hmeq : (maximalIdeal B).map ι0 = maximalIdeal BO := by
    rw [Iwasawa.maximalIdeal_eq, Iwasawa.maximalIdeal_eq, Iwasawa.adicIdeal, Iwasawa.adicIdeal, Ideal.map_sup, PadicInt.maximalIdeal_eq_span_p,
      IsCoef.maximalIdeal_eq (p := p) (O := O)]
    simp [Iwasawa.augIdeal, Ideal.map_span, ← Set.range_comp, Function.comp_def, ι0, BO]
    congr 3
    funext g
    exact congrArg (· - 1) (Iwasawa.mapCoeff_of (padicIntHom p O) g)
  have hι0 := hmeq.le
  have hmB := hmeq.ge
  have hj : ∀ o ∈ maximalIdeal O, j o ∈ maximalIdeal BO := fun o ho => by
    rw [Iwasawa.maximalIdeal_eq]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ho)
  have hres : ∀ y : BO, ∃ o, y - j o ∈ maximalIdeal BO := fun y => ⟨Iwasawa.aug O _ y, by
    rw [Iwasawa.maximalIdeal_eq]
    refine Ideal.mem_sup_right ?_
    rw [← Iwasawa.ker_aug, RingHom.mem_ker]; simp [j]⟩
  obtain ⟨E, ω, hs, hi⟩ := exists_omega p O hpO
  have hw : ∀ (s : Finset E) (c : E → ℤ), ∑ e ∈ s, (c e : A) * ι (ω e) ∈ maximalIdeal A → ∀ e ∈ s, (p : ℤ) ∣ c e :=
    fun s c h => hi s c (hιA' _ (by simpa [map_sum] using h))
  have hΨm : ∀ N, (maximalIdeal BO ^ N).map Ψ ≤ maximalIdeal (A ⧸ I) ^ N := fun N => by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ((Ideal.map_mono hmB).trans ?_) N
    rw [Ideal.map_map]
    have lq : IsLocalHom (Ideal.quotientMap I φ Ideal.le_comap_map) := by
      refine ⟨fun y hy => ?_⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine IsUnit.map _ (by_contra fun u => ?_)
      have : Ideal.Quotient.mk I (φ y) ∈ maximalIdeal (A ⧸ I) :=
        ((max_map (g := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).le) (Ideal.mem_map_of_mem _ (hm ▸ Ideal.mem_map_of_mem φ u))
      exact (mem_maximalIdeal _).1 this hy
    have e : Ψ.comp ι0 = (Ideal.quotientMap I φ Ideal.le_comap_map).comp π := congrArg (fun q => (q : B →+* A ⧸ I)) ez
    rw [e, ← Ideal.map_map]
    refine (Ideal.map_mono (?_ : _ ≤ maximalIdeal (Y0 n b S))).trans (((local_hom_TFAE _).out 1 3 rfl rfl).1 lq)
    exact Ideal.map_le_iff_le_comap.2 fun y hy => torus_mem_max ok hy
  have le' : (RingHom.ker π).map ι0 ≤ 𝔱 := Ideal.map_le_iff_le_comap.2 (min.2 (isSeedPt_comap t) (by
    intro y hy
    have : x (ι0 y) = 0 := le hy
    rw [ex] at this
    have h2 : Ψ (ι0 y) = Ideal.quotientMap I φ Ideal.le_comap_map (π y) := congrArg (fun q => q y) ez
    have : Ideal.Quotient.lift _ f hf.ge (Ψ (ι0 y)) = 0 := this
    rw [h2] at this
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π y)
    rw [← hz] at this
    change f (φ z) = 0 at this
    let _ := φ.toAlgebra
    have fl : Module.Flat (Y n b S) A := hφ
    have ff := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y n b S) (B := A)
    rw [RingHom.mem_ker, ← hz, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := A) (I0 n b S)]
    exact hf.le this))
  refine le' ?_
  have sep : ∀ M, a ∈ (RingHom.ker π).map ι0 ⊔ maximalIdeal BO ^ M := fun M => by
    obtain ⟨N, hN⟩ := exists_comap_pow_le π M
    obtain ⟨s, b', hb⟩ := exists_approx_omega ι0 j ω hmB hι0 hres hj hs (max M N) a
    choose y hy using fun e => Ideal.Quotient.mk_surjective (π (b' e))
    have hy' : ∀ e, Ψ (ι0 (b' e)) = Ideal.Quotient.mk I (φ (y e)) := fun e => by
      rw [show Ψ (ι0 (b' e)) = Ideal.quotientMap I φ Ideal.le_comap_map (π (b' e)) from congrArg (fun q => q (b' e)) ez, ← hy, Ideal.quotientMap_mk]
    have za : Ψ a = 0 := by
      have : x a = 0 := ha
      rw [ex] at this
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Ψ a)
      have : Ideal.Quotient.lift _ f hf.ge (Ψ a) = 0 := this
      rw [← hz] at this
      change f z = 0 at this
      rw [← hz, Ideal.Quotient.eq_zero_iff_mem]; exact hf.le this
    have h : ∑ e ∈ s, ι (ω e) * φ (y e) ∈ Ideal.map φ (I0 n b S ⊔ maximalIdeal (Y n b S) ^ N) := by
      rw [Ideal.map_sup, Ideal.map_pow, hm, sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_pow]
      have := neg_mem (Ideal.pow_le_pow_right (le_max_right M N) (hΨm _ (Ideal.mem_map_of_mem Ψ hb)))
      rw [map_sub, za, map_sum] at this
      have up : maximalIdeal (A ⧸ I) ≤ (maximalIdeal A).map (Ideal.Quotient.mk I) :=
        (max_map (g := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).ge
      refine Ideal.pow_right_mono up N ?_
      have e2 : ∀ e, Ψ (j (ω e)) = Ideal.Quotient.mk I (ι (ω e)) := fun e => hΨ (ω e)
      simp only [map_mul, map_sum, e2, hy'] at this ⊢
      simpa [I] using this
    have key := indep φ hφ (fun y => Y.exists_int y) (fun e => ι (ω e)) p (isLocPt_universalPoint n b S).p_mem hw _ N le_sup_right s y h
    have hb' : ∀ e ∈ s, b' e ∈ RingHom.ker π ⊔ maximalIdeal B ^ M := fun e he => hN (by
      have : π (b' e) ∈ (maximalIdeal (Y n b S)).map (Ideal.Quotient.mk (I0 n b S)) ^ N := by
        rw [← hy, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, sup_comm]; exact key e he
      exact Ideal.pow_right_mono (max_map Ideal.Quotient.mk_surjective).le N this)
    have hsum : ∑ e ∈ s, j (ω e) * ι0 (b' e) ∈ (RingHom.ker π).map ι0 ⊔ maximalIdeal BO ^ M := Ideal.sum_mem _ fun e he => by
      refine Ideal.mul_mem_left _ _ ?_
      have := Ideal.mem_map_of_mem ι0 (hb' e he)
      rw [Ideal.map_sup, Ideal.map_pow] at this
      exact sup_le_sup_left (Ideal.pow_right_mono hι0 M) _ this
    simpa using add_mem (Ideal.mem_sup_right (S := (RingHom.ker π).map ι0) (Ideal.pow_le_pow_right (le_max_left M N) hb)) hsum
  exact mem_of_mem_sup_pow sep

end ArtinAllFieldsProofs.YSeeds
