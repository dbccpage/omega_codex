import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointMinimality.Tangent
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Minimal
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Fibre
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
open Iwasawa
namespace Sd
variable {Γ k : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Field k] [CharP k p]

theorem tors_le {I : Ideal (Iwasawa ℤ_[p] Γ)} (pr : I.IsPrime) (hp : (p : Iwasawa ℤ_[p] Γ) ∈ I) : tors ℤ_[p] Γ ≤ I := augIdeal_le.2 fun g h => by
  obtain ⟨m, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) h
  have : CharP (_ ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hp)
  refine pr.mem_of_pow_mem (p ^ m) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [map_pow, map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, e]; simp

theorem der_span {R : Type} [CommRing R] {f : R →+* k} {s d} (h : d ∈ Der f s) (l : Ideal.span s ≤ RingHom.ker f) : d ∈ Der f (Ideal.span s) :=
  ⟨h.1, h.2.1, fun a m => (GaloisCoincidences.snd_dual h a).symm.trans (congrArg TrivSqZeroExt.snd ((Ideal.span_le (I := RingHom.ker (GaloisCoincidences.dual h))).2
    (fun a m => TrivSqZeroExt.ext ((GaloisCoincidences.fst_dual h a).trans (l (Ideal.subset_span m))) ((GaloisCoincidences.snd_dual h a).trans (h.2.2 a m))) m))⟩

theorem der_zero [Algebra (Iwasawa ℤ_[p] Γ) k] {s d} (hd : d ∈ Der (algebraMap (Iwasawa ℤ_[p] Γ) k) s) (h : ∀ g, d (of _ g) = 0) (a) : d a = 0 := by
  have := ArtinAllFieldsProofs.YSeeds.isCompleteNoetherianLocal_iwasawa₃ (p := p) Γ
  have := ArtinAllFieldsProofs.YSeeds.resFin_iwasawa (p := p) Γ
  have := Univ.isFFinite p (Iwasawa ℤ_[p] Γ)
  have dn (n : ℕ) : d n = 0 := by induction n <;> simp [GaloisCoincidences.d_zero hd, GaloisCoincidences.d_one hd, hd.1, *]
  obtain ⟨N, fg, mN, -⟩ := Univ.der_fg (p := p) (by simp) (Univ.toDer hd)
  refine (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal _) (.span (Iwasawa ℤ_[p] Γ) (.range d))
    (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 mN))) (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_))
    (maximalIdeal_le_jacobson _)).le (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨I, hI⟩ : ∃ I : Ideal (Iwasawa ℤ_[p] Γ), ∀ a, a ∈ I ↔ a ∈ maximalIdeal _ ∧
      d a ∈ maximalIdeal (Iwasawa ℤ_[p] Γ) • Submodule.span (Iwasawa ℤ_[p] Γ) (.range d) :=
    ⟨{ carrier := {a | a ∈ maximalIdeal _ ∧ d a ∈ maximalIdeal (Iwasawa ℤ_[p] Γ) • Submodule.span (Iwasawa ℤ_[p] Γ) (.range d)}
       zero_mem' := ⟨zero_mem _, by rw [GaloisCoincidences.d_zero hd]; exact zero_mem _⟩
       add_mem' a c := ⟨add_mem a.1 c.1, by rw [hd.1]; exact add_mem a.2 c.2⟩
       smul_mem' r _ a := ⟨Submodule.smul_mem _ _ a.1, by
        rw [smul_eq_mul, hd.2.1, ← Algebra.smul_def, ← Algebra.smul_def]
        exact add_mem (Submodule.smul_mem _ _ a.2) (Submodule.smul_mem_smul a.1 (Submodule.subset_span ⟨r, rfl⟩))⟩ }, fun _ => .rfl⟩
  have le : maximalIdeal _ ≤ I := by
    rw [maximalIdeal_eq, adicIdeal, sup_le_iff, augIdeal_le, Ideal.map_le_iff_le_comap, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem]
    simp only [Ideal.mem_comap, map_natCast, hI, dn, ArtinAllFieldsProofs.YSeeds.d_sub' hd, h, GaloisCoincidences.d_one hd, sub_self, zero_mem, and_true]
    exact ⟨ResFin.p_mem p _, fun g m => maximalIdeal_eq.ge (Ideal.mem_sup_right (of_sub_one_mem_augIdeal m))⟩
  obtain ⟨m, -, e⟩ := PadicInt.exists_mem_range (aug ℤ_[p] Γ a)
  have := ((hI (a - m)).1 (le fun u => e (by simpa only [map_sub, map_natCast] using u.map (aug ℤ_[p] Γ)))).2
  rwa [ArtinAllFieldsProofs.YSeeds.d_sub' hd, dn, sub_zero] at this

theorem finrank_aux {ι R G : Type} [Fintype ι] [CommRing R] [CommGroup G] (x : R →+* k) (φ : G →* R) (s : Ideal R) (a : ι → G)
    (gen : ∀ K : Subgroup G, (∀ g, g ^ p ∈ K) → (∀ g, IsOfFinOrder g → g ∈ K) → (∀ i, a i ∈ K) → ∀ g, g ∈ K)
    (tor : ∀ g, IsOfFinOrder g → φ g - 1 ∈ s) (zero : ∀ d ∈ Der x s, (∀ g, d (φ g) = 0) → ∀ a, d a = 0) : finrank k (Der x s) ≤ Fintype.card ι := by
  refine (((LinearMap.funLeft k k fun i => φ (a i)).domRestrict (Der x s)).finrank_le_finrank_of_injective ?_).trans (by simp)
  rw [injective_iff_map_eq_zero]
  rintro ⟨d, h⟩ z
  let _ := x.toAlgebra
  obtain ⟨K, mK⟩ : ∃ K : Subgroup G, ∀ g, g ∈ K ↔ d (φ g) = 0 :=
    ⟨((GaloisCoincidences.dual h).toMonoidHom.comp φ).eqLocus (((algebraMap k (DualNumber k)).comp x).toMonoidHom.comp φ), fun g => GaloisCoincidences.dual_eq h (a := φ g)⟩
  have := gen K
  simp only [mK, map_pow] at this
  refine Subtype.ext (funext (zero d h (this (fun g => ((Univ.toDer h).leibniz_pow (φ g) p).trans (by simp)) (fun g t => ?_) (congrFun z))))
  have := h.2.2 _ (tor g t)
  rwa [ArtinAllFieldsProofs.YSeeds.d_sub' h, GaloisCoincidences.d_one h, sub_zero] at this

theorem finrank_le {ι : Type} [Fintype ι] (x : Pt ℤ_[p] Γ k) (a : ι → Γ)
    (gen : ∀ K : Subgroup Γ, (∀ g, g ^ p ∈ K) → (∀ g, IsOfFinOrder g → g ∈ K) → (∀ i, a i ∈ K) → ∀ g, g ∈ K) :
    finrank k (Der x (tors ℤ_[p] Γ)) ≤ Fintype.card ι := by
  let _ := x.toAlgebra
  refine finrank_aux x (of ℤ_[p]) (tors ℤ_[p] Γ) a gen (fun g t => ?_) fun d h => der_zero (s := tors ℤ_[p] Γ) h
  exact Ideal.subset_span ⟨g, t, rfl⟩

theorem exists_gens {ι G : Type} [Fintype ι] [CommGroup G] (π : G →* Multiplicative (ι → ℤ_[p])) (su : Function.Surjective π) :
    ∃ a : ι → G, ∀ K : Subgroup G, (∀ g, g ^ p ∈ K) → (∀ g, π g = 1 → g ∈ K) → (∀ i, a i ∈ K) → ∀ g, g ∈ K := by
  classical
  choose a ha using fun i => su (.ofAdd (Pi.single i 1))
  refine ⟨a, fun K pK ker z g => ?_⟩
  choose m _ c using fun l => PadicInt.exists_mem_range ((π g).toAdd l)
  simp only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at c
  choose c e using c
  obtain ⟨y, hy⟩ := su (.ofAdd c)
  rw [← div_mul_cancel g (y ^ p * ∏ l, a l ^ m l)]
  exact mul_mem (ker _ (Multiplicative.toAdd.injective (funext fun l => by simp [ha, hy, ← e, Pi.single_apply])))
    (mul_mem (pK _) (prod_mem fun l _ => pow_mem (z l) _))

theorem finrank_der {ι : Type} [Fintype ι] (x : Pt ℤ_[p] (S.Tor n) k) (π : S.H →* Multiplicative (ι → ℤ_[p])) (su : Function.Surjective π)
    (ker : ∀ g, π g = 1 → IsOfFinOrder g) : finrank k (Der x (tors ℤ_[p] (S.Tor n))) ≤ n * Fintype.card ι := by
  obtain ⟨a, h⟩ := exists_gens π su
  refine (finrank_le x (fun i : Fin n × ι => Pi.mulSingle i.1 (a i.2)) fun K pK t z g => Subgroup.pi_mem_of_mulSingle_mem g fun i => ?_).trans (by simp)
  have := h (K.comap (MonoidHom.mulSingle (fun _ : Fin n => S.H) i))
  simp only [Subgroup.mem_comap, map_pow] at this
  exact this (fun _ => pK _) (fun g e => t _ (MonoidHom.isOfFinOrder _ (ker g e))) (fun l => z (i, l)) (g i)

theorem fin_der (x : Pt ℤ_[p] Γ k) (s) : FiniteDimensional k (Der x s) :=
  have := ArtinAllFieldsProofs.YSeeds.isCompleteNoetherianLocal_iwasawa₃ (p := p) Γ
  have := ArtinAllFieldsProofs.YSeeds.resFin_iwasawa (p := p) Γ
  finite_Der (p := p) (z := ⟨x⟩) ((map_natCast x p).trans (CharP.cast_eq_zero k p)) s

theorem finrank_seed (hU : S.HasSplitArtinAndInjectiveUnits) {x : Pt ℤ_[p] (S.Tor (n + 1)) k} {𝔰} (h : S.IsSeedPt 𝔰) (hx : RingHom.ker x = 𝔰) :
    finrank k (Der x (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal 𝔰 : Ideal _)) + 2 * n ≤ (n + 1) * finrank ℤ_[p] (S.homs ℤ_[p]) := by
  have : PComplete p k := .of_mem ⊥ (CharP.cast_eq_zero k p)
  have := fin_der x
  obtain ⟨s, a, B⟩ := Sheet.exists_uBasis hU
  obtain ⟨π, su, ker⟩ := B.rank
  obtain ⟨e, m, ind⟩ := Sheet.PadicTangentLemmas.exists_indep B hU h (z := x) hx.le
  obtain ⟨V, eV⟩ : ∃ V, V = Der x (tors ℤ_[p] (S.Tor (n + 1))) := ⟨_, rfl⟩
  have : FiniteDimensional k V := eV ▸ this _
  have t η : Sheet.PadicTangentLemmas.tan x η ∈ V := eV.ge (der_span ⟨(Sheet.PadicTangentLemmas.isDer_tan x η).1, (Sheet.PadicTangentLemmas.isDer_tan x η).2, by
    rintro _ ⟨g, o, rfl⟩
    simp [Sheet.PadicTangentLemmas.tan_of, (η.isOfFinOrder o).eq_one']⟩ ((tors_le h.prime (h.eis_le Fld.Lev.p_mem_eis)).trans hx.ge))
  let L i : Module.Dual k V := LinearMap.proj (e i) ∘ₗ V.subtype
  have li : LinearIndependent k L := Fintype.linearIndependent_iff.2 fun c z => ind c fun η => by simpa [L] using congr($z ⟨_, t η⟩)
  have r := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span k (.range L))
  have le : Der x (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal 𝔰 : Ideal _) ≤ (Submodule.span k (.range L)).dualCoannihilator.map V.subtype := fun d h =>
    ⟨⟨d, eV.ge ⟨h.1, h.2.1, fun a m => h.2.2 a (Ideal.mem_sup_left (Ideal.mem_sup_right m))⟩⟩, by
      rw [Submodule.coe_dualCoannihilator_span]
      rintro _ ⟨i, rfl⟩
      exact h.2.2 _ (sup_le_sup_right (le_sup_of_le_left (iSup_le Fld.Lev.IU_le_eis_ideal)) (S.linkIdeal 𝔰) (m i)), rfl⟩
  have a := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have c := finrank_der x π su ker
  rw [← eV, ← r, finrank_span_eq_card li] at c
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at c
  linarith

theorem submersion (h : Seeded n b S) (hz : z.IsSeed) : z.tangentDim (ts n b S) ≤ expectedDimension n S ∧
    let f := Ideal.Quotient.lift _ z.f hz.le
    ∀ d ∈ Der (f.comp (Y0.torus n b S)) (S.eis ℤ_[p] (n + 1) ⊔ tors ℤ_[p] _ ⊔ S.linkIdeal (z.specialFibrePrime.comap (Y0.torus n b S)) : Ideal _),
      ∃ d' ∈ Der f ∅, d = d' ∘ Y0.torus n b S := by
  classical
  extract_lets f
  have ok := h.toClean.toOk
  have hp := hz.le p_mem_I0
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (map_natCast z.f p ▸ hp)
  have := h.toClean.isPrime_I0
  obtain ⟨y, hy⟩ : ∃ y : Point (Y n b S), y.ker = I0 n b S := ⟨_, Point.ker_ofPrime _⟩
  have sz := (ArtinAllFieldsProofs.YSeeds.isSeedPt_torus ok hz).1
  have sy := (ArtinAllFieldsProofs.YSeeds.isSeedPt_torus ok (h.seed y hy)).1
  rw [Point.specialFibrePrime, hy, Ideal.map_quotient_self] at sy
  have := sy.prime
  have kill := sup_le ((sz.iff_of_le (Ideal.comap_mono bot_le)).1 sy) (tors_le this (sy.eis_le Fld.Lev.p_mem_eis))
  rw [sup_right_comm] at kill
  have r₁ := finrank_seed (x := f.comp (Y0.torus n b S)) (BaseChange₃.hypU_of_full ok.full) sz (congrArg (Ideal.comap (Y0.torus n b S)) (Ideal.ker_quotient_lift _ hz.le))
  generalize S.eis ℤ_[p] (n + 1) ⊔ _ ⊔ _ = I at kill r₁ ⊢
  have : finrank ℤ_[p] (S.homs ℤ_[p]) = F.d + tamePrimeCount S.primes + 1 := by
    rw [BaseChange₃.finrank_homs ok.full, tamePrimeCount]
    exact congrArg (fun s : Finset F.Prime => F.d + s.card + 1) (Finset.filter_congr fun v m => ⟨Deep.not_wild, (ok.deep _ (S.mem_primes.1 m)).resolve_left⟩)
  rw [this] at r₁
  have r₂ := ArtinAllFieldsProofs.YSeeds.tangentDim_fibre_le ok hz
  have := finite_Der hp; have := fin_der (f.comp (Y0.torus n b S))
  have r₃ := (Point.dim_le_tangentDim (hy.ge p_mem_I0) (hy.trans_le hz.le)).trans (Point.tangentDim_anti hp (s := ts n b S) fun _ m => hy.ge (Ideal.subset_span (.inr m)))
  rw [h.toClean.dim_generic hy] at r₃
  choose o ho using Ideal.Quotient.mk_surjective (I := I0 n b S)
  have D {d} (h : d ∈ Der z.f (ts n b S)) a : d (o (Ideal.Quotient.mk _ a)) = d a := by
    rw [← sub_eq_zero, ← ArtinAllFieldsProofs.YSeeds.d_sub' h]
    exact (der_span ⟨h.1, h.2.1, Set.forall_mem_insert.2 ⟨(Univ.toDer h).map_natCast p, h.2.2⟩⟩ hz.le).2.2 _ (Ideal.Quotient.eq.1 (ho _))
  have D' {d} (h : d ∈ Der z.f (ts n b S)) : d ∘ o ∈ Der f ∅ :=
    ⟨Ideal.Quotient.mk_surjective.forall₂.2 fun a c => by simp only [Function.comp, ← map_add, D h, h.1],
      Ideal.Quotient.mk_surjective.forall₂.2 fun a c => by simp only [Function.comp, ← map_mul, D h, h.2.1]; rfl, nofun⟩
  have χ i g : ∃ μ, Y0.torus n b S μ = Ideal.Quotient.mk _ ((upt n b S).χ i g) := by
    have : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
    have l := (isLocPt_universalPoint n b S).map (Ideal.Quotient.mk (I0 n b S))
    have has := (l.toTorus_sum ok.deep (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S) (Y0.coe_chars n b S)).1
    refine ⟨of _ (S.emb i (S.sec (S.toCl g))), ?_⟩
    rw [Y0.torus, Pt.ofChr_of _ (ArtinAllFieldsProofs.YSeeds.small_sum (χ := Y0.chars n b S) l.p_mem (ArtinAllFieldsProofs.YSeeds.residue_chars l)), Fld.Lev.sum_emb,
      (BaseChange₃.hypU_of_full ok.full).artin_section, S.desc_toCl (has i)]; rfl
  let L := (LinearMap.funLeft z.k z.k (o ∘ Y0.torus n b S)).domRestrict (Der z.f (ts n b S))
  have eL d a : L d a = (d.1 ∘ o) (Y0.torus n b S a) := rfl
  clear_value L
  have le : L.range ≤ Der (f.comp (Y0.torus n b S)) I := by
    rintro _ ⟨d, rfl⟩
    exact ⟨fun _ _ => by simp only [eL, map_add, (D' d.2).1], fun _ _ => by simp only [eL, map_mul, (D' d.2).2.1]; rfl,
      fun a m => by rw [eL, show Y0.torus n b S a = 0 from kill m, GaloisCoincidences.d_zero (D' d.2)]⟩
  have r₄ : L.ker.map (Submodule.subtype _) ≤ Der z.f (ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}) := by
    rintro _ ⟨d, z, rfl⟩
    refine ⟨d.2.1, d.2.2.1, fun a m => m.elim (d.2.2.2 a) ?_⟩
    rintro ⟨i, g, rfl⟩
    obtain ⟨μ, e⟩ := χ i g
    exact (D d.2 _).symm.trans (e ▸ (eL d μ).symm.trans (congrFun z μ))
  replace r₄ := (Submodule.finrank_map_subtype_eq _ _).ge.trans (Submodule.finrank_mono r₄)
  have r₅ := L.finrank_range_add_finrank_ker
  have r₆ := Submodule.finrank_mono le
  unfold Point.tangentDim at r₂ r₃ ⊢
  refine ⟨by omega, fun d m => ?_⟩
  obtain ⟨d, rfl⟩ := (Submodule.eq_of_le_of_finrank_le le (by omega)).ge m
  exact ⟨_, D' d.2, funext (eL d)⟩
end Sd

end ArtinAllFields.Gal
