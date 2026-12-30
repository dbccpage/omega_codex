import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.SpecialPoint
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinContinuation₃.Sh Iwasawa IsLocalRing

section
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

theorem exists_ultraMap (g : A →+* B) [IsLocalHom g] :
    ∃ G : UltraRing A →+* UltraRing B, ∀ a : ℕ → A, G (UltraRing.mk a) = UltraRing.mk (g ∘ a) := by
  refine ⟨Ideal.Quotient.lift _ (UltraRing.mk.comp (g.compLeft ℕ)) fun a ha => ?_, fun a => rfl⟩
  have h := UltraRing.mk_eq_zero.1 (Ideal.Quotient.eq_zero_iff_mem.2 ha : UltraRing.mk a = 0)
  refine UltraRing.mk_eq_zero.2 fun k => (h k).mono fun m hm => ?_
  exact Ideal.pow_right_mono (((IsLocalRing.local_hom_TFAE g).out 1 3).1 ‹_›) k (Ideal.map_pow g _ k ▸ Ideal.mem_map_of_mem g hm)

theorem isUltra_comap {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {𝔷 : Ideal B} {y : (ℕ → B) →+* R} (h : IsUltra 𝔷 y)
    (φ : A →+* B) : IsUltra (𝔷.comap φ) (y.comp (φ.compLeft ℕ)) := by
  obtain ⟨hp, g, rfl⟩ := h
  refine ⟨Ideal.comap_isPrime φ 𝔷, ?_⟩
  have := Localization.isLocalHom_localRingHom (𝔷.comap φ) 𝔷 φ rfl
  obtain ⟨G, hG⟩ := exists_ultraMap (Localization.localRingHom (𝔷.comap φ) 𝔷 φ rfl)
  refine ⟨g.comp G, RingHom.ext fun a => congrArg g ((hG _).trans ?_).symm⟩
  exact congrArg UltraRing.mk (funext fun m => Localization.localRingHom_to_map _ _ _ rfl (a m))

theorem isUltra_comp {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] {𝔷 : Ideal A} {y : (ℕ → A) →+* R} (h : IsUltra 𝔷 y)
    (g : R →+* R') : IsUltra 𝔷 (g.comp y) := by
  obtain ⟨hp, f, rfl⟩ := h
  exact ⟨hp, g.comp f, rfl⟩

end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n : ℕ} {j : Fin (n + 1)}

theorem exists_moved (σ : Spot Th S j) : ∃ y : (ℕ → Iwasawa O (S.Tor (n + 2))) →+* σ.B, base y = σ.δ ∧ IsUltra σ.δ.centre y := by
  have := σ.stalk.cnl
  have : FFinite p O := .of_completeNoetherianLocal p O
  have := (spot_near σ).pComplete
  obtain ⟨K₀, _, _, z₀, g, e⟩ := σ.moved
  have hz (a) : a ∈ σ.δ.centre ↔ z₀ a = 0 := by
    have := e a
    rw [show a ∈ σ.δ.centre ↔ residue σ.B (σ.δ a) = 0 from (residue_eq_zero_iff _).symm]
    change σ.δ.map (residue σ.B) a = 0 ↔ _
    rw [this]; exact map_eq_zero (g.comp (algebraMap K₀ (UltraRing K₀)))
  have : σ.δ.centre.IsPrime := Ideal.comap_isPrime _ _
  let a₀ : Localization.AtPrime σ.δ.centre →+* σ.B := IsLocalization.lift (M := σ.δ.centre.primeCompl) (g := σ.δ) fun s =>
    not_not.1 fun h => s.2 h
  let z₁ : Localization.AtPrime σ.δ.centre →+* K₀ := IsLocalization.lift (M := σ.δ.centre.primeCompl) (g := z₀) fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((hz _).2 h)
  have : IsLocalHom z₁ := ⟨fun x hx => by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq σ.δ.centre.primeCompl x
    refine (IsLocalization.AtPrime.isUnit_mk'_iff _ σ.δ.centre _ _).2 fun m => ?_
    exact hx.ne_zero (by simp [z₁, IsLocalization.lift_mk', (hz a).1 m])⟩
  obtain ⟨G, hG⟩ := exists_ultraMap z₁
  have : FFinite p (Localization.AtPrime σ.δ.centre) := FFinite.of_essFiniteType (p := p) (Iwasawa O (S.Tor (n + 2)))
  have : IsAdicComplete (RingHom.ker (residue σ.B)) σ.B := by rw [ker_residue]; infer_instance
  have nil : IsNilpotent (p : ResidueField σ.B) := by
    rw [← map_natCast (residue σ.B), (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal (p := p) (A := σ.B))]; exact IsNilpotent.zero
  have eq : (g.comp G).comp (algebraMap _ _) = (residue σ.B).comp a₀ := by
    refine IsLocalization.ringHom_ext σ.δ.centre.primeCompl (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, UltraRing.algebraMap_eq, hG]
    simp only [Function.comp_def, z₁, a₀, IsLocalization.lift_eq]
    exact (e a).symm
  obtain ⟨x, ⟨hx, -⟩, -⟩ := PEtale.lift (PEtale.ultraRing p (Localization.AtPrime σ.δ.centre)) (residue σ.B) residue_surjective nil a₀ (g.comp G) eq
  refine ⟨x.comp (OperatorCalculus.ultra (algebraMap _ _)), RingHom.ext fun a => ?_, ‹_›, x, rfl⟩
  exact (RingHom.congr_fun hx _).trans (IsLocalization.lift_eq _ _)

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_stalk_at (σ : Spot Th S j) (𝔤 : Ideal σ.Λ) [𝔤.IsPrime] [PComplete p 𝔤.ResidueField] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : PComplete p R) (_ : IsAlgClosed (ResidueField R)) (f : σ.B →+* R),
      IsStalk p f (residue R) ∧ (maximalIdeal R).comap f = 𝔤.comap σ.π := by
  have := σ.stalk.cnl
  have := (spot_near σ).pComplete
  have : CharP (ResidueField σ.B) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    ((map_natCast (residue σ.B) p).symm.trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal (p := p) (A := σ.B))))
  have := PerfectField.toPerfectRing (K := ResidueField σ.B) p
  have := Stalk.isFFinite p σ.stalk.surj
  let K := AlgebraicClosure 𝔤.ResidueField
  have : CharP 𝔤.ResidueField p := (CharP.charP_iff_prime_eq_zero Fact.out).2
    (by simpa [maximalIdeal_eq_bot] using PComplete.mem_maximalIdeal (p := p) (A := 𝔤.ResidueField))
  have : CharP K p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective 𝔤.ResidueField K) p
  have := PerfectField.toPerfectRing (K := K) p
  obtain ⟨R, _, f, r, st, hr⟩ := exists_isStalk p ((algebraMap 𝔤.ResidueField K).comp ((algebraMap σ.Λ 𝔤.ResidueField).comp σ.π))
  have := st.cnl
  have kr := ker_eq_maximalIdeal r st.surj
  let q : ResidueField R ≃+* K := (Ideal.quotEquivOfEq kr.symm).trans (RingHom.quotientKerEquivOfSurjective st.surj)
  have : PComplete p R := .of_mem (maximalIdeal R) (kr ▸ RingHom.mem_ker.2 (by rw [map_natCast, CharP.cast_eq_zero]))
  refine ⟨R, _, st.cnl, this, IsAlgClosed.of_ringEquiv _ _ q.symm, f, ⟨st.cnl, residue_surjective, st.etale, st.flat⟩, ?_⟩
  ext b
  have := RingHom.congr_fun hr b
  simp only [RingHom.comp_apply] at this
  rw [Ideal.mem_comap, ← kr, RingHom.mem_ker, this, map_eq_zero, Ideal.mem_comap, Ideal.algebraMap_residueField_eq_zero]

theorem eisFrom_le (σ : Spot Th S j) {𝔥 : Ideal σ.Λ} (hp : (p : σ.Λ) ∈ 𝔥) :
    eisFrom S (n + 2) O (j + 1) ≤ (𝔥.comap σ.π).comap σ.δ := by
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (iSup₂_le fun i hi a ha => ?_)
  · simpa using hp
  · have h : σ.δ a ∈ RingHom.ker σ.π := by
      rw [σ.ker, lowIdeal]
      refine Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem σ.δ (Ideal.mem_sup_right ?_)))
      exact Ideal.mem_iSup_of_mem i (Ideal.mem_iSup_of_mem (show j.succ ≤ i from Fin.le_def.2 (by simpa using hi)) ha)
    exact Ideal.mem_comap.2 (Ideal.mem_comap.2 (by rw [RingHom.mem_ker.1 h]; exact zero_mem _))

end ArtinAllFields.CyclicPatchedModules.S1
