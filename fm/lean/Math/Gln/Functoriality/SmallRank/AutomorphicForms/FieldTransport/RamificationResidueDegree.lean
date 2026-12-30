import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.ForMathlib.Compatibility.MemLp
section
open NumberField IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace RamificationInertiaTransport
section rings
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A' B']
  (a : A ≃+* A') (b : B ≃+* B') (hc : ∀ x, b (algebraMap A B x) = algebraMap A' B' (a x))

theorem comap_pow' (P : Ideal B') (n : ℕ) : (P.comap (b : B →+* B')) ^ n = (P ^ n).comap (b : B →+* B') := by
  have hm : ∀ J : Ideal B', J.comap (b : B →+* B') = J.map (b.symm : B' →+* B) :=
    fun J => (Ideal.map_comap_of_equiv (I := J) b.symm).symm
  rw [hm, hm, Ideal.map_pow]

include hc
theorem under_eq (P : Ideal B') : (P.comap (b : B →+* B')).under A = (P.under A').comap (a : A →+* A') := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap, RingHom.coe_coe, hc]

theorem map_le_iff (P : Ideal B') (p : Ideal A') (n : ℕ) :
    ((p.comap (a : A →+* A')).map (algebraMap A B) ≤ (P.comap (b : B →+* B')) ^ n) ↔
      p.map (algebraMap A' B') ≤ P ^ n := by
  rw [comap_pow', Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  constructor
  · intro h y hy
    have h1 : a.symm y ∈ p.comap (a : A →+* A') := by
      rw [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]; exact hy
    have h2 := h h1
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.coe_coe, hc, RingEquiv.apply_symm_apply] at h2
    exact h2
  · intro h x hx
    rw [Ideal.mem_comap, RingHom.coe_coe] at hx
    have h2 := h hx
    rw [Ideal.mem_comap] at h2
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.coe_coe, hc]; exact h2

theorem ramIdx'_eq (P : Ideal B') (p : Ideal A') :
    (p.comap (a : A →+* A')).ramificationIdx' (P.comap (b : B →+* B')) = p.ramificationIdx' P := by
  simp only [Ideal.ramificationIdx', map_le_iff a b hc]
end rings

theorem absNorm_comap {B B' : Type} [CommRing B] [CommRing B'] [IsDedekindDomain B] [Module.Free ℤ B]
    [IsDedekindDomain B'] [Module.Free ℤ B'] (b : B ≃+* B') (I : Ideal B') :
    Ideal.absNorm (I.comap (b : B →+* B')) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ b ?_).toEquiv
  exact (Ideal.map_comap_of_surjective _ b.surjective I).symm

theorem norm_pow (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (P : Ideal (𝓞 K))
    [P.IsPrime] (hP : P ≠ ⊥) (hp : P.under (𝓞 F) ≠ ⊥) :
    Ideal.absNorm P = Ideal.absNorm (P.under (𝓞 F)) ^ P.inertiaDeg (𝓞 F) := by
  have hm : (P.under (𝓞 F)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  have hM : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  rw [Ideal.inertiaDeg_eq_of_isMaximal (P.under (𝓞 F)) P, ← Ideal.inertiaDeg'_algebraMap]
  exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver P _ inferInstance hp

section fields
variable {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))

abbrev oi {k K : Type} [Field k] [Field K] (σ : k ≃+* K) : 𝓞 k ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ

include hc
theorem hcO (x : 𝓞 f) : oi σ (algebraMap (𝓞 f) (𝓞 k) x) = algebraMap (𝓞 F) (𝓞 K) (oi s x) :=
  RingOfIntegers.ext (hc (x : f))

theorem e_eq (P : Pl K) : (P.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)).ramificationIdx (𝓞 f) = P.asIdeal.ramificationIdx (𝓞 F) := by
  set Q := P.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K) with hQ
  have hp : P.asIdeal.under (𝓞 F) ≠ ⊥ := (P.under (𝓞 F)).ne_bot
  have hu := under_eq (oi s) (oi σ) (hcO s σ hc) P.asIdeal
  have hp' : Q.under (𝓞 f) ≠ ⊥ := by
    rw [hu]; intro h; apply hp
    have h2 := Ideal.map_comap_of_surjective (oi s : 𝓞 f →+* 𝓞 F) (oi s).surjective (P.asIdeal.under (𝓞 F))
    rw [h, Ideal.map_bot] at h2; exact h2.symm
  have := P.isPrime
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Q.under (𝓞 f)) Q hp',
    ← Ideal.ramificationIdx'_eq_ramificationIdx (P.asIdeal.under (𝓞 F)) P.asIdeal hp, hQ, hu]
  exact ramIdx'_eq (oi s) (oi σ) (hcO s σ hc) _ _

theorem f_eq (P : Pl K) : (P.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)).inertiaDeg (𝓞 f) = P.asIdeal.inertiaDeg (𝓞 F) := by
  set Q := P.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K) with hQ
  have hp : P.asIdeal.under (𝓞 F) ≠ ⊥ := (P.under (𝓞 F)).ne_bot
  have hu := under_eq (oi s) (oi σ) (hcO s σ hc) P.asIdeal
  have hp' : Q.under (𝓞 f) ≠ ⊥ := by
    rw [hu]; intro h; apply hp
    have h2 := Ideal.map_comap_of_surjective (oi s : 𝓞 f →+* 𝓞 F) (oi s).surjective (P.asIdeal.under (𝓞 F))
    rw [h, Ideal.map_bot] at h2; exact h2.symm
  have hQ0 : Q ≠ ⊥ := by
    intro h; apply P.ne_bot
    have h2 := Ideal.map_comap_of_surjective (oi σ : 𝓞 k →+* 𝓞 K) (oi σ).surjective P.asIdeal
    rw [← hQ, h, Ideal.map_bot] at h2; exact h2.symm
  have := P.isPrime
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have h1 := norm_pow F K P.asIdeal P.ne_bot hp
  have h2 := norm_pow f k Q hQ0 hp'
  rw [hu, absNorm_comap, hQ, absNorm_comap, h1, ← hQ] at h2
  have hm : (P.asIdeal.under (𝓞 F)).IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  have h0 : Ideal.absNorm (P.asIdeal.under (𝓞 F)) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h3 : Ideal.absNorm (P.asIdeal.under (𝓞 F)) ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hm.ne_top
  exact (Nat.pow_right_injective (by omega) h2).symm
end fields
end RamificationInertiaTransport
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace RamificationInertiaTransport
section tr
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

structure Dat (σ : k ≃+* K) (pl : Pl K ≃ Pl k) (π : UC K) (π' : UC k) : Prop where
  hinf : ∀ τ : K →+* ℂ, inf π' (τ.comp (σ : k →+* K)) = inf π τ
  hsph : ∀ v, sph π' (pl v) ↔ sph π v
  hsat : ∀ v, sph π v → sat π' (pl v) = sat π v

theorem tr2 (hT : Tr) (σ : k ≃+* K) : ∃ pl : Pl K ≃ Pl k,
    (∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)) ∧ (∀ π : UC K, ∃ π' : UC k, Dat σ pl π π') ∧
    ∀ π' : UC k, ∃ π : UC K, Dat σ pl π π' := by
  obtain ⟨pl, h, fw⟩ := hT k K σ
  obtain ⟨pl2, h2, bw⟩ := hT K k σ.symm
  have hid : ∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K) := fun v => by
    ext x; exact h v x
  have hinv : ∀ v, pl2 (pl v) = v := fun v => by
    apply HeightOneSpectrum.ext; ext x
    rw [h2, h]
    have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x :=
      RingOfIntegers.ext (by simp)
    rw [this]
  refine ⟨pl, hid, fun π => ?_, fun π' => ?_⟩
  · obtain ⟨π', _, h1, h3⟩ := fw π
    exact ⟨π', h1, fun v => (h3 v).1, fun v => (h3 v).2.1⟩
  · obtain ⟨π, _, h1, h3⟩ := bw π'
    refine ⟨π, fun τ => ?_, fun v => ?_, fun v hv => ?_⟩
    · have := h1 (τ.comp (σ : k →+* K))
      rw [← this]; congr 1; ext x; simp
    · have := (h3 (pl v)).1
      rw [hinv] at this; exact this.symm
    · have := (h3 (pl v)).2.1
      rw [hinv] at this
      exact (this ((by have := (h3 (pl v)).1; rw [hinv] at this; exact this.1 hv))).symm

theorem q_eq (σ : k ≃+* K) (pl : Pl K ≃ Pl k) (h : ∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)) (v : Pl K) :
    q (pl v) = q v := by
  simp only [q, h, absNorm_comap]

def tS (T : UC k → UC K) (S : IsobaricMultiset k) : IsobaricMultiset K := S.map fun p => (T p.1, p.2)

theorem isUnitaryIsobaric_transport (T : UC k → UC K) {S : IsobaricMultiset k} (h : IsUnitaryIsobaric S) : IsUnitaryIsobaric (tS T S) := by
  intro p hp
  obtain ⟨p0, h0, rfl⟩ := Multiset.mem_map.1 hp
  exact h p0 h0

theorem hasIsobaricSatake_transport (σ : k ≃+* K) (pl : Pl K ≃ Pl k) (h : ∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K))
    (T : UC k → UC K) (hT : ∀ ρ, Dat σ pl (T ρ) ρ) {S : IsobaricMultiset k} {v : Pl K} {a : Multiset ℂ} (hS : HasIsobaricSatake S (pl v) a) :
    HasIsobaricSatake (tS T S) v a := by
  obtain ⟨h1, h2⟩ := hS
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨p0, h0, rfl⟩ := Multiset.mem_map.1 hp
    exact ((hT p0.1).hsph v).1 (h1 p0 h0)
  · rw [h2, tS, Multiset.bind, Multiset.bind, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p hp => ?_
    have hs := ((hT p.1).hsph v).1 (h1 p hp)
    simp only [Function.comp, (hT p.1).hsat v hs, q_eq σ pl h v]

theorem isobaricInfChar_transport (σ : k ≃+* K) (pl : Pl K ≃ Pl k) (T : UC k → UC K) (hT : ∀ ρ, Dat σ pl (T ρ) ρ) (S : IsobaricMultiset k) (τ : K →+* ℂ) :
    isobaricInfChar (tS T S) τ = isobaricInfChar S (τ.comp (σ : k →+* K)) := by
  rw [isobaricInfChar, isobaricInfChar, tS, Multiset.bind, Multiset.bind, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun p hp => ?_
  simp only [Function.comp, (hT p.1).hinf τ]
end tr
end RamificationInertiaTransport
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace RamificationInertiaTransport
section main
variable {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))

def emb' {k K : Type} [Field k] [Field K] (σ : k ≃+* K) : (K →+* ℂ) ≃ (k →+* ℂ) where
  toFun τ := τ.comp (σ : k →+* K)
  invFun τ := τ.comp (σ.symm : K →+* k)
  left_inv τ := by ext x; simp
  right_inv τ := by ext x; simp

include hc
theorem comp_alg (τ : K →+* ℂ) : (τ.comp (σ : k →+* K)).comp (algebraMap f k) = (τ.comp (algebraMap F K)).comp (s : f →+* F) := by
  ext x; simp [hc]

theorem under_placeTransport (plF : Pl F ≃ Pl f) (plK : Pl K ≃ Pl k)
    (hF : ∀ v, (plF v).asIdeal = v.asIdeal.comap (oi s : 𝓞 f →+* 𝓞 F))
    (hK : ∀ v, (plK v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)) (w : Pl K) :
    (plK w).under (𝓞 f) = plF (w.under (𝓞 F)) := by
  apply HeightOneSpectrum.ext
  rw [hF, HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, hK]
  exact under_eq (oi s) (oi σ) (hcO s σ hc) w.asIdeal

theorem r6 (hT : Tr) (hR : R6 f k) : R6 F K := by
  obtain ⟨plF, hF, fwF, -⟩ := tr2 hT s
  obtain ⟨plK, hK, -, bwK⟩ := tr2 hT σ
  intro π
  obtain ⟨π', dπ⟩ := fwF π
  obtain ⟨S, uS, hv, hi⟩ := hR π'
  choose T hTK using bwK
  refine ⟨tS T S, isUnitaryIsobaric_transport T uS, fun w hw => ?_, fun τ => ?_⟩
  · have hu := under_placeTransport s σ hc plF plK hF hK w
    have h1 := hv (plK w) (by rw [hu]; exact (dπ.hsph _).2 hw)
    rw [hu, dπ.hsat _ hw] at h1
    have hf : (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [hK]; exact f_eq s σ hc w
    rw [hf] at h1
    exact hasIsobaricSatake_transport σ plK hK T hTK h1
  · rw [isobaricInfChar_transport σ plK T hTK, hi, comp_alg s σ hc, dπ.hinf]

theorem r1 (hT : Tr) (hR : R1 f k) : R1 F K := by
  obtain ⟨plF, hF, -, bwF⟩ := tr2 hT s
  obtain ⟨plK, hK, fwK, -⟩ := tr2 hT σ
  intro π
  obtain ⟨π', dπ⟩ := fwK π
  obtain ⟨S, uS, hv, hi⟩ := hR π'
  choose T hTF using bwF
  have hu := under_placeTransport s σ hc plF plK hF hK
  have he : ∀ w : Pl K, (plK w).asIdeal.ramificationIdx (𝓞 f) = w.asIdeal.ramificationIdx (𝓞 F) := fun w => by
    rw [hK]; exact e_eq s σ hc w
  have hf : ∀ w : Pl K, (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := fun w => by
    rw [hK]; exact f_eq s σ hc w
  have hover : ∀ (v : Pl F) (w : Pl K), (plK w).under (𝓞 f) = plF v ↔ w.under (𝓞 F) = v := fun v w => by
    rw [hu]; exact plF.injective.eq_iff
  refine ⟨tS T S, isUnitaryIsobaric_transport T uS, fun v hw => ?_, fun τ => ?_⟩
  · have h1 := hv (plF v) (fun w0 h0 => by
      obtain ⟨w, rfl⟩ := plK.surjective w0
      have h2 := hw w ((hover v w).1 h0)
      exact ⟨by rw [he]; exact h2.1, (dπ.hsph w).2 h2.2⟩)
    have h3 : (∑ᶠ w0 ∈ {w0 : Pl k | w0.under (𝓞 f) = plF v},
          (sat π' w0).bind (Polynomial.nthRoots (w0.asIdeal.inertiaDeg (𝓞 f)))) =
        ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (sat π w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := by
      refine (finsum_mem_eq_of_bijOn plK ⟨fun w hw' => (hover v w).2 hw', plK.injective.injOn, fun w0 h0 => ?_⟩
        fun w hw' => ?_).symm
      · obtain ⟨w, rfl⟩ := plK.surjective w0
        exact ⟨w, (hover v w).1 h0, rfl⟩
      · rw [dπ.hsat w (hw w hw').2, hf]
    rw [h3] at h1
    exact hasIsobaricSatake_transport s plF hF T hTF h1
  · rw [isobaricInfChar_transport s plF T hTF, hi]
    refine (Finset.sum_equiv (emb' σ) (fun τ' => ?_) fun τ' _ => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact comp_alg s σ hc τ'
      · intro h; ext y
        have := RingHom.congr_fun h (s.symm y)
        simpa [emb', hc] using this
    · exact (dπ.hinf τ').symm
end main
end RamificationInertiaTransport

theorem t16 : FieldTowerTransport := fun hT f k F K _ _ _ _ _ _ _ _ _ _ s σ hc =>
  ⟨RamificationInertiaTransport.r1 s σ hc hT, RamificationInertiaTransport.r6 s σ hc hT⟩
end RamanujanSelberg
end
end
