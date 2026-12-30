import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.InertialTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.RegularTensorWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChainOfCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.KillingTameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.HarrisTrick
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChoiceOfPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.ChangeOfTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KummerCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation
namespace b1
variable {l n : ℕ} [Fact l.Prime]

def cU (σ : ℂ ≃+* ℂ) (ϑ : G → ℂˣ) : G → ℂˣ := fun g => Units.map σ.toRingHom.toMonoidHom (ϑ g)

theorem unitsMap_ringEquiv_injective (σ : ℂ ≃+* ℂ) : Function.Injective (Units.map σ.toRingHom.toMonoidHom) := fun a b h =>
  Units.ext (σ.injective (congrArg Units.val h))

theorem tm_cU_of_tm {K : Fld} {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (σ : ℂ ≃+* ℂ) (h : Tm K P e ϑ) : Tm K P e (cU σ ϑ) := by
  obtain ⟨a, ⟨N, f, b⟩, c, g, hg, d⟩ := h
  refine ⟨fun x hx y hy => ?_, ⟨N, f, fun x hx hN => ?_⟩, fun x hx => ?_, g, hg, ?_⟩
  · simp only [cU]; rw [a x hx y hy, map_mul]
  · simp only [cU]; rw [b x hx hN, map_one]
  · simp only [cU]; rw [← map_pow, c x hx, map_one]
  · simp only [cU]; rw [orderOf_injective _ (unitsMap_ringEquiv_injective σ), d]

theorem charPowerOrbit_map_ringEquiv (σ : ℂ ≃+* ℂ) (m q : ℕ) (ϑ : G → ℂˣ) :
    charPowerOrbit m q (cU σ ϑ) = (charPowerOrbit m q ϑ).map fun ξ g => σ (ξ g) := by
  simp only [charPowerOrbit, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  funext g
  simp [cU]

theorem inertial_type_map_ringEquiv {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {X : Multiset (G → ℂ)}
    (σ : ℂ ≃+* ℂ) (h : InT ι K P R X) : InT (ι.trans σ) K P R (X.map fun ξ g => σ (ξ g)) := by
  obtain ⟨χ, Y, rfl, d⟩ := h
  refine ⟨fun j g => σ (χ j g), Y, by rw [Multiset.map_map]; rfl, fun g hg => ?_⟩
  ext i j
  have e := congrFun (congrFun (d g hg) i) j
  simp only [Matrix.map_apply, Matrix.diagonal_apply] at e ⊢
  rw [RingEquiv.trans_apply, e]
  split_ifs <;> simp

theorem pot (hGAL : GaloisRepresentationAtSplitPlace) (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hGt : K.InertialTypeCompatibility) (hKill : K.Kill) (hFl : K.Fl)
    (hClz : B.Clz) (hPot : B.PotentiallySphericalType) {F : Fld} [NumberField F] {A A' : Cusp F (Fin n)} {σ : ℂ ≃+* ℂ}
    {P P' : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (rg : Rg A) (rg' : Rg A') (act : Act σ A A') (hP : P.IsMaximal)
    (hP' : P'.IsMaximal) (far : Far P P') (sp : Spl F P) (sp' : Spl F P') (sc : IsSupercuspidalAt₂ A P') (sc' : IsSupercuspidalAt₂ A' P')
    (ep : e.Prime) (ty : IsDepthZeroSupercuspidalType A P e ϑ) : ∃ Y, IsPotentiallyPrincipalSeries A' P Y := by
  have hn : 0 < n := by have := rg.one; omega
  have uA := rg.conjSelfDual₂.1
  obtain ⟨l', hl, nl, nl', hsplit⟩ := mh2.ex_l2 F P P' hP hP'
  have : Fact l'.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l' ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l'
  have ell : ∀ Q : Ideal Zb, Q.IsMaximal → (l' : Zb) ∈ Q → Spl F Q := fun Q hQ h g hg => hsplit Q hQ h hg.1
  obtain ⟨R, ha, ss, -⟩ := hGAL l' n F ι A P' rg (.inr ell) sp' sc nl'
  have gt := hGt l' n F ι A R P P' rg ha sp' sc nl' far ss hP nl
  have inT := (gt.1 _ ty.2.2.2).1
  obtain ⟨p, pp, mp⟩ := @exists_prime_under P hP
  obtain ⟨N, fN, gN, H⟩ := hKill n F A {P} {p} rg.fd uA fun Q hQ o => by
    rw [Set.mem_singleton_iff.1 hQ] at o
    exact o p (by simp) pp mp
  obtain ⟨L, t, fL, c1, -, c3⟩ := kg.tow hFl rg.fd hP hP' far fN
    fun g hg h hh => gN.2 g (Gal_anti bot_le hg.2) h hh.2
  have : NumberField L := PolarisedDeformation.hu.nf fL
  obtain ⟨AL, uL, bL⟩ := hBc n F L A P' hn rg.fd t uA sc c3
  have U := hUp n F L A AL rg.fd t uA uL bL
  have rgL := U.2.2.2.2.1 rg
  have spL := (U.2.2.2.2.2.2 P').1 sp'
  have scL := ((U.2.2.2.2.2.2 P').2.2.2.2.2.2.2.2 c3).2.1 sc
  have temp := (H L AL t uL bL P rfl c1).2 ⟨e, ϑ, ty⟩
  obtain ⟨AL', cs', actL, -, -⟩ := hClz n L AL P' σ rgL spL scL
  have sph' : Sph AL' P := ((actL P hP).1).1 temp.1
  have le := PolarisedDeformation.hu.le_of_fieldTower₂ t
  have atL : IsAttachedIntegerExponent AL ι (hf n) R := ((hAt l' n F ι A (hf n) R hn uA ha).1 L AL le).1 bL
  have atA' : IsAttachedIntegerExponent A' (ι.trans σ) (hf n) R := mh2.isAttachedIntegerExponent_trans_of_map σ ha fun Q hQ s => ⟨(act Q hQ).1.1 s, (act Q hQ).2 s⟩
  have atL' : IsAttachedIntegerExponent AL' (ι.trans σ) (hf n) R := mh2.isAttachedIntegerExponent_trans_of_map σ atL fun Q hQ s =>
    ⟨(actL Q hQ).1.1 s, (actL Q hQ).2 s⟩
  have bc' : IsWeakBaseChangeOf A' AL' := ((hAt l' n F (ι.trans σ) A' (hf n) R hn rg'.conjSelfDual₂.1 atA').1 L AL' le).2 atL'
  have inT' : InT (ι.trans σ) F P R (charPowerOrbit n (GaloisComparison.qq F P) (cU σ ϑ)) := by
    rw [charPowerOrbit_map_ringEquiv]
    exact inertial_type_map_ringEquiv σ inT
  exact ⟨_, (hPot l' n e F L (ι.trans σ) A' AL' R P P' (cU σ ϑ) rg' atA' ss sp' sc' nl' far hP nl sp ep
    (tm_cU_of_tm σ ty.1) ty.2.1 ty.2.2.1 inT' t cs'.1 bc' sph').2.2.2⟩

end b1

theorem B.act' (hGAL : GaloisRepresentationAtSplitPlace) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hBc : K.BaseChangeSupercuspidalSplit) (hGt : K.InertialTypeCompatibility) (hKill : K.Kill)
    (hFl : K.Fl) (hClz : B.Clz) (hPot : B.PotentiallySphericalType) (hTy : B.TypesTransfer) : B.Act' := by
  intro n u K F _ _ x y D σ dv two ov fx fy hu0 act ⟨A, ba, sph, dl⟩
  obtain ⟨rg, apA, ty⟩ := hTy n u K F x A D dv two ov fx.rg fx.ap fx.ty hu0 ba (fun P s _ => sph P s) dl
  have fdK := fx.rg.fd
  obtain ⟨fdF, le, -⟩ := ov
  have hn : 0 < n := by have := rg.one; omega
  have spF : ∀ Q ∈ D, Spl F Q := fun Q m => ke.spl_mono fdK fdF le (dv.spl Q m)
  obtain ⟨P₀, m₀, P₁, m₁, far, -, -⟩ := two
  obtain ⟨A', cs', act', inf', scc⟩ := hClz n F A P₀ σ rg (spF _ m₀) (dl _ m₀).1
  have apA' : HasArithmeticProgressionWeights A' u := fun φ => by rw [inf', apA]
  have rg' : Rg A' :=
    { odd := rg.odd
      one := rg.one
      fd := fdF
      conjSelfDual₂ := cs'
      ra := (hLo n F A' P₀ hn fdF cs'.1).2.1 u hu0 rg.odd apA'
      gd := fun Q hQ => (rg.gd Q hQ).imp id fun s => ((act' Q hQ).1).1 s }
  have mx := dv.max
  obtain ⟨l, hl, nl0, -, hsplit⟩ := mh2.ex_l2 F P₀ P₁ (mx _ m₀) (mx _ m₁)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have ell : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl K Q := fun Q hQ h g hg =>
    Gal_anti le (hsplit Q hQ h hg.1)
  obtain ⟨e₀, ϑ₀, -, -, -, ity₀⟩ := fx.ty _ m₀
  have sx : IsSupercuspidalAt₂ x P₀ := mh2.isSupercuspidalAt_of_depthZeroType₂ hLo hn fdK fx.rg.conjSelfDual₂.1 ity₀
  obtain ⟨r, ra, -, -⟩ := hGAL l n K ι x P₀ fx.rg (.inr ell) (dv.spl _ m₀) sx nl0
  have atA : IsAttachedIntegerExponent A ι (hf n) r := ((hAt l n K ι x (hf n) r hn fx.rg.conjSelfDual₂.1 ra).1 F A le).1 ba.2.1
  have atY : IsAttachedIntegerExponent y (ι.trans σ) (hf n) r := mh2.isAttachedIntegerExponent_trans_of_map σ ra fun Q hQ s => ⟨(act Q hQ).1.1 s, (act Q hQ).2 s⟩
  have atA' : IsAttachedIntegerExponent A' (ι.trans σ) (hf n) r := mh2.isAttachedIntegerExponent_trans_of_map σ atA fun Q hQ s =>
    ⟨(act' Q hQ).1.1 s, (act' Q hQ).2 s⟩
  have bcY : IsWeakBaseChangeOf y A' := ((hAt l n K (ι.trans σ) y (hf n) r hn fy.rg.conjSelfDual₂.1 atY).1 F A' le).2 atA'
  refine ⟨A', ⟨cs', bcY, fun φ => by rw [apA', fy.ap]⟩, fun Q s => ?_, fun Q m => ?_⟩
  · obtain ⟨hQ, -⟩ := id s
    exact ((act' Q hQ).1).1 (sph Q ((act Q hQ).1.2 s))
  · have sQ : IsSupercuspidalAt₂ A' Q := scc Q (spF Q m) (dl Q m).1
    refine ⟨sQ, ?_⟩
    obtain ⟨e, ϑ, ep, -, -, ity⟩ := fx.ty Q m
    have tyA := ty Q m e ϑ ity
    rcases PolarisedDeformation.hu.far_or (mx Q m) far with f | f
    · exact b1.pot hGAL hAt hUp hBc hGt hKill hFl hClz hPot rg rg' act' (mx Q m) (mx _ m₀) f (spF Q m) (spF _ m₀)
        (dl _ m₀).1 (scc _ (spF _ m₀) (dl _ m₀).1) ep tyA
    · exact b1.pot hGAL hAt hUp hBc hGt hKill hFl hClz hPot rg rg' act' (mx Q m) (mx _ m₁) f (spF Q m) (spF _ m₁)
        (dl _ m₁).1 (scc _ (spF _ m₁) (dl _ m₁).1) ep tyA

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b4
variable {m : ℕ} {K M₀ F : Fld} {T : Finset (Ideal Zb)} {s : Ideal Zb → ℕ} {θ : Ideal Zb → G → ℂˣ}
  {σ : Fin m → G} {l₀ : ℕ} [Fact l₀.Prime] {ι₀ : Ql l₀ ≃+* ℂ} {θ₀ : G → (Ol l₀)ˣ}
  {w : (Qb →+* Ql l₀) → ℤ}

theorem exists_depthZeroType_conj_place (hLo : PolarisedDeformation.K.Lo) (d : InitialCharacterData m K M₀ T s θ σ l₀ ι₀ θ₀ w) [NumberField K] [NumberField F]
    [NumberField (F ⊔ M₀ : Fld)] (hm : m.Prime) (hK : Fd K) (hR : GreenbergWilesCohomology.Reps (kp K) T) {π₀ : Cusp K (Fin m)}
    (hc₀ : IsUnitaryConjSelfDual π₀) (hty₀ : ∀ P ∈ T, IsDepthZeroSupercuspidalType π₀ P (s P) (θ P)) (KF : K ≤ F)
    (hD : ∀ P, ¬ GreenbergWilesCohomology.Out (kp K) T P → loc K P ≤ Gal F) {σ' : Fin m → G} (h2 : ∀ j, (σ j)⁻¹ * σ' j ∈ Gal M₀)
    {A : Cusp F (Fin m)} (tFM : FieldTower₃ F (F ⊔ M₀))
    (hB : ∃ (h : F ≤ (F ⊔ M₀ : Fld)) (hB : 0 < m) (B' : AutomorphicTensorProduct.Isob (F ⊔ M₀ : Fld)), AutomorphicTensorProduct.Unit B' ∧
      AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf A hB} B' ∧ ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∉ P →
        IsUnlinkedPrincipalSeriesIsobaric B' P (∑ j, {fun g => ι₀ ((θ₀ ((σ' j)⁻¹ * g * σ' j) : Ol l₀) : Ql l₀)}))
    {Q : Ideal Zb} (hQ : Q ∈ T) {x : G} (hx : x ∈ Gal M₀) (hout : ¬ GreenbergWilesCohomology.Out (kp K) T (x • Q)) :
    ∃ e ϑ, IsDepthZeroSupercuspidalType A (x • Q) e ϑ := by
  obtain ⟨hFM, hBpos, B', hB'u, hwbc, hpsi⟩ := hB
  have le := Gal_anti d.hs.2.2.2.1
  have hxK := le hx
  have hQm : Q.IsMaximal := hR.1 Q hQ
  have hxm := WeilDeligneTheory.max_smul x hQm
  have := hxm
  obtain ⟨tm, cop, ord, -⟩ := ((hLo m K π₀ Q hm.pos hK hc₀.1).2.2.2.2.2.2.2.2.2.2 x (Gal_anti hK.1.le hxK) hc₀).2.2.2.2.2.2.2
    (s Q) (θ Q) (hty₀ Q hQ)
  have sF := hD _ hout
  have e1 := mh1.inertia_inf_gal_eq_of_decomposition_le (P := x • Q) KF sF
  have qe : GaloisComparison.qq F (x • Q) = GaloisComparison.qq K (x • Q) := mh1.residueCard_eq_of_split₂ KF hxm sF
  have qe' : GaloisComparison.qq K (x • Q) = GaloisComparison.qq K Q := mk2.residueCard_smul₂ hK.1 (Gal_anti hK.1.le hxK) Q
  have hl := (d.tp Q hQ).2.2.1
  have hl' : (l₀ : Zb) ∉ x • Q := fun z => hl ((hi.nat_smul_mem x l₀).1 z)
  refine ⟨s Q, _, hi.tame_congr_of_inertia_eq e1.symm tm, qe ▸ cop, qe ▸ ord, (F ⊔ M₀ : Fld), inferInstance, hFM, hBpos, B', tFM,
    fun y hy => ?_, hB'u, hwbc, hi.psi_congr (hpsi _ hxm hl') ?_⟩
  · have yK : y ∈ Gal K := Gal_anti KF hy.2
    have y₀ : x⁻¹ * y * x ∈ Gal M₀ := (d.tp Q hQ).2.1
      (Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 hy.1, mul_mem (mul_mem (inv_mem hxK) yK) hxK⟩)
    have := mul_mem (mul_mem hx y₀) (inv_mem hx)
    exact mem_Gal_sup.2 ⟨hy.2, by simpa [mul_assoc] using this⟩
  · exact rel_conj d hQ hx (N := (F ⊔ M₀ : Fld)) (Gal_anti le_sup_right) h2 hxK (by rw [qe, qe']) rfl

theorem exists_depthZeroType_of_place (hLo : PolarisedDeformation.K.Lo) (d : InitialCharacterData m K M₀ T s θ σ l₀ ι₀ θ₀ w) [NumberField F] (hm : m.Prime) (hK : Fd K) (hF : Fd F)
    {A : Cusp F (Fin m)} (hA : IsUnitaryConjSelfDual A)
    (hx : ∀ Q ∈ T, ∀ x ∈ Gal M₀, ¬ GreenbergWilesCohomology.Out (kp K) T (x • Q) → ∃ e ϑ, IsDepthZeroSupercuspidalType A (x • Q) e ϑ)
    {P : Ideal Zb} (hP : ¬ GreenbergWilesCohomology.Out (kp K) T P) : ∃ e ϑ, IsDepthZeroSupercuspidalType A P e ϑ := by
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out hP
  have red : ∀ g' ∈ Gal K, ∃ x ∈ Gal M₀, g' • Q = x • Q := fun g' hg' => by
    obtain ⟨h, hh, hm'⟩ := (d.tp Q hQ).1 g' hg'
    obtain ⟨hD', hhK⟩ := Subgroup.mem_inf.1 hh
    have a : h⁻¹ * g' ∈ Gal M₀ := by simpa using inv_mem hm'
    refine ⟨g' * h⁻¹, by simpa [mul_assoc] using hi.step_normal d.hs h hhK _ a, ?_⟩
    rw [mul_smul, show h⁻¹ • Q = Q from by simpa using (MulAction.mem_stabilizer_iff.1 (inv_mem hD'))]
  by_cases gK : g ∈ Gal K
  · obtain ⟨x, hxM, e⟩ := red g gK
    rw [e] at hP ⊢
    exact hx Q hQ x hxM hP
  · obtain ⟨c, cc⟩ := mh1.exists_conj
    have cK : c⁻¹ ∉ Gal K := fun z => hK.1.cx c cc (by simpa using inv_mem z)
    have cp : c ∈ Gal (kp K) := kb.conj_mem cc
    have g' : c⁻¹ * g ∈ Gal K := hK.1.two _ (inv_mem cp) _ hg cK gK
    obtain ⟨x, hxM, e⟩ := red _ g'
    have e2 : g • Q = c • x • Q := by rw [← e, smul_smul]; simp
    have out : ¬ GreenbergWilesCohomology.Out (kp K) T (x • Q) := fun z => z Q hQ
      ⟨_, mul_mem (inv_mem cp) hg, e ▸ rfl⟩
    obtain ⟨e', ϑ, ty⟩ := hx Q hQ x hxM out
    rw [e2]
    exact ⟨e', _, ((hLo m F A (x • Q) hm.pos hF hA.1).2.2.2.2.2.2.2.2.2.2 c (kb.conj_mem cc) hA).2.2.2.2.2.2.2 e' ϑ ty⟩

end b4
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b4
variable {m : ℕ} {K M₀ : Fld} {T : Finset (Ideal Zb)} {s : Ideal Zb → ℕ} {θ : Ideal Zb → G → ℂˣ}
  {σ : Fin m → G} {l₀ : ℕ} [Fact l₀.Prime] {ι₀ : Ql l₀ ≃+* ℂ} {θ₀ : G → (Ol l₀)ˣ}
  {w : (Qb →+* Ql l₀) → ℤ}

theorem ovr (hAiT : da.AiT) (hBc : PolarisedDeformation.K.BaseChangeExistsAlongTower) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim)
    (hLo : PolarisedDeformation.K.Lo) (hGl : BaseChangeAndInduction.Glob) (d : InitialCharacterData m K M₀ T s θ σ l₀ ι₀ θ₀ w) [NumberField K] [NumberField M₀]
    (hm : m.Prime) (hK : Fd K) (hR : GreenbergWilesCohomology.Reps (kp K) T) {π₀ : Cusp K (Fin m)} (hc₀ : IsUnitaryConjSelfDual π₀)
    (hty₀ : ∀ P ∈ T, IsDepthZeroSupercuspidalType π₀ P (s P) (θ P)) {χ₀ : Cusp M₀ (Fin 1)}
    (hχ₀ : ∀ j : Qb →+* Ql l₀, χ₀.inf (rsC M₀ (ι₀.toRingHom.comp j)) = {((hf m - w j : ℤ) : ℂ)})
    {W₀ : Rep m (Ol l₀)} (hW₀ : TensorProductLifting.IsInd K M₀ σ θ₀ W₀) (hWr₀ : IsRep (Gal K) W₀)
    (hun : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P W₀) {Q₀ : Ideal Zb} (hQ₀ : Q₀ ∈ T)
    {F : Fld} [NumberField F] (hF : Fd F) (KF : K ≤ F) (hD : ∀ P, ¬ GreenbergWilesCohomology.Out (kp K) T P → loc K P ≤ Gal F) :
    ∃ A : Cusp F (Fin m), IsUnitaryConjSelfDual A ∧ IsAttachedIntegerExponent A ι₀ (hf m) W₀ ∧ (∀ φ, A.inf (rsC F φ) = apM m 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (Sph A P ↔ IsInductionUnramifiedAt θ₀ M₀ F P)) ∧
      ∀ P, ¬ GreenbergWilesCohomology.Out (kp K) T P → ∃ e ϑ, IsDepthZeroSupercuspidalType A P e ϑ := by
  obtain ⟨hn, -, hl0, ⟨φ, hφ, hφM⟩, -, hd₀, -⟩ := d.tp Q₀ hQ₀
  have hQm := hR.1 Q₀ hQ₀
  have sQ : loc K Q₀ ≤ Gal F := hD Q₀ (fun z => z Q₀ hQ₀ ⟨1, one_mem _, by simp⟩)
  obtain ⟨σ', s1, s2⟩ := hi.cos_loc d.mem hn
  have s3 : ∀ j, σ' j ∈ Gal F := fun j => sQ (s1 j)
  have hs := hi.step_sup d.hs hF KF (sQ (WeilDeligneTheory.frob_loc hφ)) hφM
  have hM : Fd (F ⊔ M₀) := hs.2.1
  have : NumberField (F ⊔ M₀ : Fld) := hu.nf hM
  have leM : M₀ ≤ F ⊔ M₀ := le_sup_right
  have GM := Gal_anti leM
  have KM := d.hs.2.2.2.1
  have hcos := hi.cos_sup KF d.cos s2 s3
  have θr := rep_mono d.θr GM
  have lc : ∀ P, loc (F ⊔ M₀) P ≤ loc M₀ P := fun P _ a =>
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 a).1, GM (Subgroup.mem_inf.1 a).2⟩
  have is1 : ∀ P, Iso (loc (F ⊔ M₀) P) (gen (c1 θ₀)) (gen (c1 θ₀)) := fun P => ⟨1, fun _ _ => by simp⟩
  obtain ⟨χ, hχc, hχa, hχi, hχl, -⟩ := hCh l₀ (F ⊔ M₀ : Fld) ι₀ (hf m) θ₀ w hM θr
    (fun s' hs' hn' g hg => d.pol s' (Gal_anti (mh1.maximalReal_mono leM) hs') (mh1.not_gal d.hs.2.1.1 hM.1 leM hs' hn') g (GM hg))
    (fun P hP hl => PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l₀) inferInstance (lc P) (is1 P) (d.ell P hP hl).2.2)
  have hcosK : ∀ g ∈ Gal K, ∃! j, (σ' j)⁻¹ * g ∈ Gal M₀ := by
    have := hi.cos_sup (K := K) (K' := K) le_rfl d.cos s2 fun j => Gal_anti KF (s3 j)
    rwa [sup_eq_right.2 KM] at this
  obtain ⟨W₂, hW₂, hW₂r⟩ := hi.ind_ex (fun j => Gal_anti KF (s3 j)) hcosK d.θr
  have hWF : TensorProductLifting.IsInd F (F ⊔ M₀) σ' θ₀ W₂ := fun g hg i j => by
    rw [hW₂ g (Gal_anti KF hg) i j]
    have e : (σ' i)⁻¹ * g * σ' j ∈ Gal F := mul_mem (mul_mem (inv_mem (s3 i)) hg) (s3 j)
    exact if_congr ⟨fun h => mem_Gal_sup.2 ⟨e, h⟩, fun h => (mem_Gal_sup.1 h).2⟩ rfl rfl
  have nsp : da.Nsp F (F ⊔ M₀) Q₀ := fun g hg => by
    obtain ⟨h, hh, hgh⟩ := hn g (Gal_anti KF hg)
    have hF' := sQ hh
    exact ⟨h, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1, hF'⟩, mem_Gal_sup.2 ⟨mul_mem (inv_mem hg) hF', hgh⟩⟩
  have hdF : ∀ g ∈ loc F Q₀, g ∉ Gal (F ⊔ M₀) → ∃ h ∈ Ine Q₀ ⊓ Gal (F ⊔ M₀), θ₀ (g⁻¹ * h * g) ≠ θ₀ h := fun g hg hgM => by
    obtain ⟨gD, gF⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨h, hh, hne⟩ := hd₀ g (Subgroup.mem_inf.2 ⟨gD, Gal_anti KF gF⟩) fun z => hgM (mem_Gal_sup.2 ⟨gF, z⟩)
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
    have hF' : h ∈ Gal F := sQ (Subgroup.mem_inf.2 ⟨Ine_le_Dec _ h1, Gal_anti KM h2⟩)
    exact ⟨h, Subgroup.mem_inf.2 ⟨h1, mem_Gal_sup.2 ⟨hF', h2⟩⟩, hne⟩
  have hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι₀ ((θ₀ g : Ol l₀) : Ql l₀)} :=
    fun P hP hl => (hχl P hP).1 hl
  obtain ⟨A, hAu, hAc, hAa, hAi, hAl, hAB⟩ := hi.exists_cusp_induced_character hAiT hBc hUp hCh hSim hLo hGl ι₀ hs s3 hcos θr hχc hχa hPSU
    hQm hl0 nsp hdF hWF (rep_mono hW₂r (Gal_anti KF))
  refine ⟨A, hAc, ?_, fun ψ => ?_, sph_iff hLo hM hχc hPSU (fun P hP hl => ((hχl P hP).2 hl).2
    (PadicHodge.cris_res (PadicHodge.local_admissibility_laws l₀) inferInstance (lc P) (is1 P) (d.ell P hP hl).2.1)) hAl, fun P hP =>
    exists_depthZeroType_of_place hLo d hm hK hF hAc (fun Q hQ x hx ho => exists_depthZeroType_conj_place hLo d hm hK hR hc₀ hty₀ KF hD s2 (.single ⟨m, hs⟩) hAB hQ hx ho) hP⟩
  · obtain ⟨B, hB⟩ := hun
    exact (hAt l₀ m F ι₀ A (hf m) W₂ hm.pos hAu hAa).2.2.2.2.1 W₀ (rep_mono hWr₀ (Gal_anti KF))
      (fun g hg => (charpoly_of_iso (hi.ind_iso (hi.c1_hom d.θr) hW₀ hW₂ s2 (Gal_anti KF)) g hg).symm)
      ⟨B, fun P hP o g hg => hB P hP o g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti KF (Subgroup.mem_inf.1 hg).2⟩)⟩
  · have a1 : ∀ φ : Qb →+* ℂ, χ.inf (rsC (F ⊔ M₀) φ) = {((hf m - w (ι₀.symm.toRingHom.comp φ) : ℤ) : ℂ)} :=
      fun φ => by have := hχi (ι₀.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
    have a0 : ∀ φ : Qb →+* ℂ, χ₀.inf (rsC M₀ φ) = {((hf m - w (ι₀.symm.toRingHom.comp φ) : ℤ) : ℂ)} :=
      fun φ => by have := hχ₀ (ι₀.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
    rw [hAi ψ, ← d.wts ψ]
    simp_rw [a1]
    rw [hi.sum_single']
    refine Multiset.map_congr rfl fun j _ => ?_
    have e : rsC M₀ (ψ.comp (σ' j : Qb →+* Qb)) = rsC M₀ (ψ.comp (σ j : Qb →+* Qb)) := RingHom.ext fun x => by
      have h0 : ((σ j)⁻¹ * σ' j) (x : Qb) = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (s2 j) x x.2
      have h1 : σ' j (x : Qb) = σ j (x : Qb) := by simpa using congrArg (σ j) h0
      show ψ (σ' j (x : Qb)) = ψ (σ j (x : Qb))
      rw [h1]
    have := a0 (ψ.comp (σ' j : Qb →+* Qb))
    rw [e, a0] at this
    exact (Multiset.singleton_inj.1 this).symm

end b4

theorem B.seed (hSI : hi.SeedIn) (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hCh : K.Ch)
    (hSim : K.Sim) (hLo : K.Lo) (hGl : BaseChangeAndInduction.Glob) (hKI : hi.KillI) : B.Seed := by
  intro m K _ T s θ hm hm2 hK hR hTne hT
  obtain ⟨M₀, σ, l₀, _, ι₀, θ₀, w, hs, hmem, hcos, hθr, polarization_condition, hl₀, hwts, hTP⟩ :=
    hSI m K T s θ hm hm2 hK hR hTne hT
  have : NumberField M₀ := hu.nf hs.2.1
  have d : b4.InitialCharacterData m K M₀ T s θ σ l₀ ι₀ θ₀ w := ⟨hs, hmem, hcos, hθr, polarization_condition, hl₀, hwts, hTP⟩
  obtain ⟨χ₀, hχc, hχa, hχi, hχl, -⟩ :=
    hCh l₀ M₀ ι₀ (hf m) θ₀ w hs.2.1 hθr polarization_condition (fun P hP hl => (hl₀ P hP hl).2.2)
  have hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∉ P →
      IsUnlinkedPrincipalSeries χ₀ P {fun g => ι₀ ((θ₀ g : Ol l₀) : Ql l₀)} := fun P hP hl => (hχl P hP).1 hl
  obtain ⟨W₀, hW, hWr⟩ := hi.ind_ex hmem hcos hθr
  have hTm : ∀ P ∈ T, P.IsMaximal := hR.1
  obtain ⟨P₀, hP₀⟩ := hTne
  obtain ⟨hn0, -, hl0, -, -, hd0, -⟩ := hTP P₀ hP₀
  obtain ⟨π₀, hu, hc, ha, hinf, hloc, hB⟩ := hi.exists_cusp_induced_character hAiT hBc hUp hCh hSim hLo hGl ι₀ hs hmem hcos hθr hχc hχa
    hPSU (hTm P₀ hP₀) hl0 hn0 hd0 hW hWr
  have tKM : FieldTower₃ K M₀ := .single ⟨m, hs⟩
  obtain ⟨hKM, hBpos, B', hB'u, hwbc, hpsi⟩ := hB
  have hty : ∀ P ∈ T, IsDepthZeroSupercuspidalType π₀ P (s P) (θ P) := fun P hP => by
    obtain ⟨-, -, htm, hcopP, hordP⟩ := hT P hP
    obtain ⟨-, hI, hl, -, -, -, hrel⟩ := hTP P hP
    refine ⟨htm, hcopP, hordP, M₀, inferInstance, hKM, hBpos, B', tKM, hI, hB'u, hwbc,
      hi.psi_congr (hpsi P (hTm P hP) hl) ?_⟩
    rw [hi.sum_single']
    exact hrel.mono fun a _ b _ h g hg => h g ⟨hg.1, Gal_anti hs.2.2.2.1 hg.2⟩
  have hun : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P W₀ := by
    obtain ⟨B, hB⟩ := ha.2
    exact ⟨B, fun P hP o => (hB P hP o).2.1⟩
  refine ⟨π₀, ⟨hc, ?_⟩, hty, ?_, ?_⟩
  · refine (kb.weight_zero_iff_arith_progression_one π₀).2 fun ψ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
    have e1 : rsC K Φ = ψ := RingHom.ext hΦ
    have hχi' : ∀ φ : Qb →+* ℂ, χ₀.inf (rsC M₀ φ) = {((hf m - w (ι₀.symm.toRingHom.comp φ) : ℤ) : ℂ)} :=
      fun φ => by have := hχi (ι₀.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
    have e2 : ∀ φ : Qb →+* ℂ, π₀.inf (rsC K φ) = apM m 1 := fun φ => by
      rw [hinf φ]
      simp_rw [hχi']
      rw [hi.sum_single', hwts φ]
    rw [← e1, e2 Φ]
  · intro K' F _ _ π hT' K'F ⟨fF, KF, sF⟩ hu' hbc
    have UP := hUp m K K' π₀ π hK hT' hu hu' hbc
    have le := mh1.le_of_fieldTower₃ hT'
    obtain ⟨A', cA', aA', iA', uA', -⟩ := b4.ovr hAiT hBc hAt hUp hCh hSim hLo hGl d hm hK hR hc hty hχi hW hWr hun hP₀
      UP.1 le fun P hP => (sF P hP).trans (Gal_anti K'F)
    obtain ⟨A, cA, aA, iA, uA, tA⟩ := b4.ovr hAiT hBc hAt hUp hCh hSim hLo hGl d hm hK hR hc hty hχi hW hWr hun hP₀
      fF KF sF
    have atπ := ((hAt l₀ m K ι₀ π₀ (hf m) W₀ hm.pos hu ha).1 K' π le).1 hbc
    have HA := hAt l₀ m K' ι₀ π (hf m) W₀ hm.pos hu' atπ
    obtain rfl : A' = π := HA.2.2.2.2.2.1 A' cA'.1 aA'
    refine ⟨A, ⟨cA, (HA.1 F A K'F).2 aA, fun φ => by rw [iA, iA']⟩, fun P hS => ?_, fun P hP => ?_⟩
    · obtain ⟨hPm, -⟩ := id hS
      exact (uA P hPm).2 (b4.inductionUnramified_mono K'F ((uA' P hPm).1 hS))
    · obtain ⟨e, ϑ, ty⟩ := tA P hP
      exact ⟨(hLo m F A P hm.pos fF cA.1).2.2.2.2.2.2.2.2.1 e ϑ ty, _, ty.2.2.2⟩
  · obtain ⟨Bf, hBf⟩ := (hLo m K π₀ P₀ hm.pos hK hu).2.2.1
    let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off Bf P ∧ ¬ Sph π₀ P ∧ (l₀ : Zb) ∉ P}
    obtain ⟨N, hN1, hN2, hN⟩ := hKI m K π₀ U Bf hK hu (fun P hP => hP.2.1)
      (fun P hP => ⟨M₀, inferInstance, hKM, hBpos, B', _, tKM, hB'u, hwbc, hpsi P hP.1 hP.2.2.2⟩)
    refine ⟨N, hN1, hN2, fun K' _ π' hT' hu' hbc P hP hPD hlocN => ?_⟩
    have UP := ((hUp m K K' π₀ π' hK hT' hu hu' hbc).2.2.2.2.2.2 P).2.1
    by_cases hsph : Sph π₀ P
    · exact UP hsph
    by_cases hl : (l₀ : Zb) ∈ P
    · exfalso
      apply hsph
      refine (hloc P hP).1 (fun x hx => (hl₀ P hP hl).1 ⟨Ine_le_Dec P hx.1, hx.2⟩) fun g hg => ?_
      have hgP := WeilDeligneTheory.max_smul g hP
      have hlg : (l₀ : Zb) ∈ g • P := (hi.nat_smul_mem g l₀).2 hl
      exact ((hχl (g • P) hgP).2 hlg).2 (hl₀ (g • P) hgP hlg).2.1
    · exact hN K' π' hT' hu' hbc P ⟨hP, fun hoff => hsph (hBf P hP hoff), hsph, hl⟩ hlocN

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

structure SingleFactorHypotheses : Prop where
  up : K.Up
  lo : K.Lo
  fl : K.Fl
  att : K.At
  baseChangeSupercuspidal : K.BaseChangeSupercuspidalSplit
  gt : K.InertialTypeCompatibility
  tyirr : K.TypeIrreducibleModEll
  gal : GaloisRepresentationAtSplitPlace
  p92 : H.ResidualImageDichotomy
  irreducibilityInput : H.IrreducibleOverCyclotomic
  htw : M.Htw
  kw : M.Kw
  cor : PrimeRankTameTypeExistence
  tw : B.Tw
  ty : B.TypesTransfer
  de : B.TowerDescent₃
  bup : B.Up
  dn : B.Dn
  act : B.Act'
  move : B.Move
  link : B.Link
  elt : B.AuxiliaryPlaceExists₂

variable {l : ℕ} [Fact l.Prime]

theorem sc_D {K : Fld} [NumberField K] {n u l₀ : ℕ} {π : Cusp K (Fin n)} {D : Set (Ideal Zb)} (hy : SingleFactorHypotheses)
    (fm : IsTypedIwahoriForm π u l₀ D ∅) (n0 : 0 < n) : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
  obtain ⟨e, ϑ, -, -, -, t⟩ := fm.ty P h
  exact mh1.isSupercuspidalAt_of_depthZeroType hy.lo n0 fm.rg.fd fm.rg.conjSelfDual₂.1 t

theorem local_data_weight_zero_split_prime (hy : SingleFactorHypotheses) {n : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {r : Rep n (Ol l)} {D : Set (Ideal Zb)}
    (hn : n.Prime) (hn2 : n ≠ 2) (l2 : l ≠ 2)
    (big : n.factorial * (n * (n ^ 0 * 1) + 1) + 1 < l)
    (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (dg : IsDivisionPlaceSet l n K D) (kD : ∀ P ∈ D, ((1 : ℕ) : Zb) ∉ P) (fm : IsTypedIwahoriForm π (n ^ 0 * 1) l D ∅) (att : IsAttachedIntegerExponent π ι (hf n) r)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) {P : Ideal Zb} (hPD : P ∈ D) {e : ℕ} {ϑ : G → ℂˣ} (he : e.Prime)
    (je : PrimeOrderBound n < e) (el : e ≠ l) (it : IsDepthZeroSupercuspidalType π P e ϑ) :
    TyG ι K P r e ∧ Im K (red r) ∧ ImageBigOrPrimeToEll K (red r) ∧ Irr (Gal K ⊓ Gal (cyc l)) (red r) ∧
      ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' →
        IsCrystallineWeightsInInterval (n * (n ^ 0 * 1)) K P' r ∧ PadicHodge.D.dR n l K P' r (hodgeTateArithProgression l n (n ^ 0 * 1)) := by
  have n0 : 0 < n := hn.pos
  have rg := fm.rg
  have hP : P.IsMaximal := dg.1.max P hPD
  have hl : (l : Zb) ∉ P := dg.1.ne P hPD
  have hlk : ¬ l ∣ n ^ 0 * 1 := by
    simp only [pow_zero, one_mul]; exact fun h => (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.1 h)
  have tyg : TyG ι K P r e := ⟨he, je, el, hP, hl, ϑ, it.1, it.2.1, it.2.2.1,
    mt2.inertialType_of_potentiallyPrincipalSeries hy.gt rg att ss dg.1 dg.2.1 (sc_D hy fm n0) hP hl it.2.2.2⟩
  have unr : UnramIn l K := fun P hP hl => (Ine_le_Dec P).trans (spl P hP hl)
  have H := hy.htw l n n 1 0 K ι π r D hn hn hn2 le_rfl (.inl rfl) odd_one
    (by have := hn.two_le; omega) (by have := hn.two_le; omega) (by norm_num) (fun h => absurd h (by norm_num))
    (fun h => absurd h hlk) dg kD fm att ss
  have im : Im K (red r) := (hy.p92 l n (n * (n ^ 0 * 1)) K ι r P e hn hn2 inferInstance att.1 tyg).1 big unr
    fun P' hP' hl' => (H P' hP' hl').1
  obtain ⟨im0, irr, -⟩ := hy.irreducibilityInput l n K ι r P e hn hn2 inferInstance att.1 tyg im
  exact ⟨tyg, im, im0, irr, fun P' hP' hl' => ⟨(H P' hP' hl').1,
    (H P' hP' hl').2 (fun h => absurd h l2) im0 irr (fun h => absurd h hlk)⟩⟩

theorem gal1 (hy : SingleFactorHypotheses) {K : Fld} [NumberField K] {n : ℕ} (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)}
    (rg : Rg π) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K) {P₁ : Ideal Zb}
    (s1 : Spl K P₁) (c1 : IsSupercuspidalAt₂ π P₁) (l1 : (l : Zb) ∉ P₁) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧ Cmp π ι R :=
  hy.gal l n K ι π P₁ rg (.inr fun P hP hl g hg => spl P hP hl hg.1) s1 c1 l1

def KwC (hy : SingleFactorHypotheses) (n : ℕ) : ℕ := Classical.choose (hy.kw n n 1 0)
def MvC (hy : SingleFactorHypotheses) {m k : ℕ} (pm : Pk m k) : ℕ := Classical.choose (hy.move m k pm)
def FrobeniusPlaceConstant (hy : SingleFactorHypotheses) (m : ℕ) : ℕ := Classical.choose (hy.elt m)
def SingleFactorBound (hy : SingleFactorHypotheses) {m : ℕ} (E : Fld) [NumberField E] (h1 : m.Prime) (h2 : m ≠ 2) (h3 : Fd E) : ℕ :=
  Classical.choose (hy.cor m E h1 h2 h3)

theorem kw1 (hy : SingleFactorHypotheses) {n : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {r : Rep n (Ol l)} {D₁ : Set (Ideal Zb)} {w : Ideal Zb} {φ : G} {c : kl l} {θ : G → ℂˣ}
    (hn : n.Prime) (hn2 : n ≠ 2)
    (hC : KwC hy n < l) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (dg : IsDivisionPlaceSet l n K D₁) (kD : ∀ P ∈ D₁, ((1 : ℕ) : Zb) ∉ P)
    (qD : ∀ P ∈ D₁, ¬ GaloisComparison.qq K P ^ (n * n * 1) ≡ 1 [MOD l])
    (fm : IsTypedIwahoriForm π (n ^ 0 * 1) l D₁ ∅) (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (im0 : ImageBigOrPrimeToEll K (red r)) (irr : Irr (Gal K ⊓ Gal (cyc l)) (red r))
    (wm : w.IsMaximal) (wD : w ∉ D₁) (lw : (l : Zb) ∉ w) (dw : Dec w ≤ Gal K) (fr : IsFrob K w φ)
    (ow : orderOf (GaloisComparison.qq K w : ZMod l) = n) (cp : (red r φ).val.charpoly = X ^ n - Polynomial.C c)
    (tm : Tm K w l θ) :
    ∃ (π'' : Cusp K (Fin n)) (r₂ : Rep n (Ol l)), Rg π'' ∧ HasArithmeticProgressionWeights π'' (n ^ 0 * 1) ∧ IsAttachedIntegerExponent π'' ι (hf n) r₂ ∧
      AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r₂) ∧ Iso (Gal K) (red r) (red r₂) ∧ IsDepthZeroSupercuspidalType π'' w l θ ∧
      (∀ P ∈ D₁, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₁ → ¬ Same (kp K) w P → Sph π'' P := by
  obtain ⟨π'', r'', rg, ap, at'', iso, ty, kp, sph⟩ := Classical.choose_spec (hy.kw n n 1 0) l K ι π r D₁ w φ c θ
    hn hn hn2 le_rfl (.inl rfl) odd_one (by have := hn.two_le; omega) (by have := hn.two_le; omega)
    (by norm_num) (fun h => absurd h (by norm_num)) ⟨hC, spl⟩ dg kD qD fm att ss im0 irr wm wD lw dw fr ow cp tm
  obtain ⟨P₁, h₁, -⟩ := dg.1.2 |> fun _ => dg.2.1
  obtain ⟨e, ϑ, pe, -, ne, it⟩ := fm.ty P₁ h₁
  have sc := mh1.isSupercuspidalAt_of_depthZeroType hy.lo hn.pos rg.fd rg.conjSelfDual₂.1 (kp P₁ h₁ e ϑ (not_dvd pe ne) it)
  obtain ⟨R₂, a₂, s₂, -⟩ := gal1 hy ι rg spl (dg.1.spl P₁ h₁) sc (dg.1.ne P₁ h₁)
  have irr'' : Irr (Gal K) (red r'') := irr_iso (iso_symm iso) (irr_mono inf_le_left irr)
  obtain ⟨X, hX⟩ := ((hy.att l n K ι π'' (hf n) r'' hn.pos rg.conjSelfDual₂.1 at'').2.2.2.1 R₂ a₂).2.2 irr''
  have iso2 : Iso (Gal K) (red r'') (red R₂) := ⟨_, fun g hg => by
    have := reduction_conj₃ X r'' g
    simp only [red] at this ⊢
    rw [hX g hg]; exact this⟩
  exact ⟨π'', R₂, rg, ap, a₂, s₂, iso_trans (iso_symm iso) iso2, ty, kp, sph⟩

theorem mv (hy : SingleFactorHypotheses) {m k : ℕ} (pm : Pk m k) {K F : Fld} [NumberField K] [NumberField F] {ι : Ql l ≃+* ℂ}
    {πa πb : Cusp K (Fin m)} {D Da Db : Set (Ideal Zb)}
    (hC : MvC hy pm < l) (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F)
    (dg : IsDivisionPlaceSet l m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (ov : IsSplitChainField K F (D ∪ Da ∪ Db))
    (qD : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ (m * k) ≡ 1 [MOD l])
    (da : IsSplitPlaceSetAwayFromEll l K Da) (db : IsSplitPlaceSetAwayFromEll l K Db) (dj : Disjoint D (Da ∪ Db))
    (fa : IsTypedIwahoriForm πa 1 1 (D ∪ Da) ∅) (fb : IsTypedIwahoriForm πb 1 1 (D ∪ Db) ∅)
    (ty : ∀ P ∈ D, HasLargePrimeOrderType πa l P ∧ HasLargePrimeOrderType πb l P) (c : CongruentForms ι πa πb) : HasTypedTransfer F πb (D ∪ Db) → HasTypedTransfer F πa (D ∪ Da) := by
  obtain ⟨ra, rb, a, b, sa, sb, i⟩ := c
  exact Classical.choose_spec (hy.move m k pm) l K F ι πa πb ra rb D Da Db ⟨hC, spl⟩
    dg kD ov qD da db dj fa fb ty a b sa sb i

theorem pow_eq_one_of_depthZeroType (hy : SingleFactorHypotheses) {K : Fld} [NumberField K] {n : ℕ} {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {D : Set (Ideal Zb)} (rg : Rg π) (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) (le : ¬ l ∣ e) :
    ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1 := by
  obtain ⟨-, k', -, -, -, h⟩ := ((hy.tyirr l n e K ι R P ϑ inferInstance hP (att.1.mono inf_le_right) it.1 it.2.1 it.2.2.1
    (mt2.inertialType_of_potentiallyPrincipalSeries hy.gt rg att ss dv two sc hP hl it.2.2.2)).2 le)
  exact h

theorem isDepthZeroSupercuspidalType_smul (hy : SingleFactorHypotheses) {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π) {g : G}
    (hg : g ∈ Gal (kp K)) {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) :
    IsDepthZeroSupercuspidalType π (g • P) e fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ) := by
  have n0 : 0 < n := by have := rg.one; omega
  exact ((hy.lo n K π P n0 rg.fd rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.2.2 g hg rg.conjSelfDual₂).2.2.2.2.2.2.2 e ϑ it

def TypeTrivialOverField (E : Fld) (P : Ideal Zb) (e : ℕ) (ϑ : G → ℂˣ) : Prop :=
  P.IsMaximal ∧ (e : Zb) ∉ P ∧ loc E P ≤ Gal (AutomorphyLiftingStatement.cyc e) ∧ ∀ g ∈ Ine P ⊓ Gal E, ϑ g = 1

theorem TypeTrivialOverField.qq {E L : Fld} [NumberField L] {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (h : TypeTrivialOverField E P e ϑ) (le : E ≤ L) :
    GaloisComparison.qq L P ≡ 1 [MOD e] :=
  qq_modEq_one_of_loc_le_gal_cyc h.1 h.2.1 fun g hg => h.2.2.1 ⟨hg.1, Gal_anti le hg.2⟩

theorem TypeTrivialOverField.triv {E L : Fld} {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (h : TypeTrivialOverField E P e ϑ) (le : E ≤ L) :
    ∀ g ∈ Ine P ⊓ Gal L, ϑ g = 1 := fun g hg => h.2.2.2 g ⟨hg.1, Gal_anti le hg.2⟩

theorem one_ne {P : Ideal Zb} (hP : P.IsMaximal) : ((1 : ℕ) : Zb) ∉ P := fun z =>
  hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using z))

theorem ht_one (l n : ℕ) [Fact l.Prime] : hodgeTateArithProgression l n (n ^ 0 * 1) = fun _ => (Multiset.range n).map fun j : ℕ => (j : ℤ) := by
  funext x
  simp [hodgeTateArithProgression]

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

structure Cx where
  E : Fld
  nE : NumberField E
  Fp : Fld
  nF : NumberField Fp
  N : Fld
  Z : ℕ
  P0 : Ideal Zb
  s : ℕ

attribute [instance] Cx.nE Cx.nF

structure Ok (hy : SingleFactorHypotheses) (m k : ℕ) (K F : Fld) [NumberField K] [NumberField F] (D : Set (Ideal Zb)) (c : Cx) :
    Prop where
  pk : Pk m k
  fd : Fd K
  fdF : Fd F
  KF : K ≤ F
  dg : IsDivisionPlaceSet 1 m K D
  kD : ∀ P ∈ D, (k : Zb) ∉ P
  ovD : ∀ P ∈ D, loc K P ≤ Gal F
  twr : FieldTower₃ K c.E
  fdE : Fd c.E
  EF : c.E ≤ c.Fp
  FF : F ≤ c.Fp
  twF : FieldTower₃ F c.Fp
  fdP : Fd c.Fp
  fN : FiniteDimensional ℚ c.N
  gN : GalOver ⊥ c.N
  ExtensionFieldLeN : c.Fp ≤ c.N
  cN : AutomorphyLiftingStatement.cyc (4 * m ^ 2) ≤ c.N
  hK : ∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ m.factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off (PrimesUpTo₂ c.Z) P' → Ine P' ⊓ Gal K ≤ Gal Ω) → Ω ≤ c.N
  hP : ∀ Ω : Fld, FiniteDimensional ℚ Ω → c.Fp ≤ Ω → c.Fp.relfinrank Ω ≤ m.factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off (PrimesUpTo₂ c.Z) P' → Ine P' ⊓ Gal c.Fp ≤ Gal Ω) → Ω ≤ c.N
  zD : ∀ P ∈ D, ∃ p, p.Prime ∧ p ≤ c.Z ∧ (p : Zb) ∈ P
  qD : ∀ P ∈ D, GaloisComparison.qq K P ≤ c.Z
  ram : ∀ p, p.Prime → ¬ UnramIn p c.Fp → p ≤ c.Z
  big : m.factorial * (m * k + 1) + 1 + PrimeOrderBound m + 4 * m ^ 2 + k + KwC hy m + MvC hy pk + FrobeniusPlaceConstant hy m +
    SingleFactorBound hy c.E pk.pm pk.m2 fdE ≤ c.Z
  P0D : c.P0 ∈ D
  sp : c.s.Prime ∧ PrimeOrderBound m < c.s ∧ c.s ≤ c.Z

structure TwoTypedFormsState (c : Cx) {m : ℕ} {K : Fld} [NumberField K] (D : Set (Ideal Zb)) (A B : Cusp K (Fin m))
    (W : Set (Ideal Zb)) (b : ℕ) : Prop where
  fa : IsTypedIwahoriForm A 1 1 (D ∪ W) ∅
  fb : IsTypedIwahoriForm B 1 1 (D ∪ W) ∅
  da : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType A P e ϑ ∧ TypeTrivialOverField c.E P e ϑ
  db : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType B P e ϑ ∧ TypeTrivialOverField c.E P e ϑ
  wa : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType A P e ϑ
  wb : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType B P e ϑ
  sa : ∃ ϑ, IsDepthZeroSupercuspidalType A c.P0 c.s ϑ
  sb : ∃ ϑ, IsDepthZeroSupercuspidalType B c.P0 c.s ϑ
  wm : ∀ P ∈ W, P.IsMaximal ∧ Dec P ≤ Gal c.N ∧ ∃ q, q.Prime ∧ c.Z < q ∧ q ≤ b ∧ (q : Zb) ∈ P
  smulMemPlaces : ∀ P ∈ W, ∀ g ∈ Gal (kp K), g • P ∈ W
  newPlaces_finite : ∃ B : Finset ℕ, ∀ P ∈ W, ¬ Off B P
  bZ : c.Z ≤ b

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {W : Set (Ideal Zb)} {b : ℕ}

theorem Ok.splitField_le_topField (ok : Ok hy m k K F D c) : F ≤ c.N := ok.FF.trans ok.ExtensionFieldLeN
theorem Ok.towerField_le_topField (ok : Ok hy m k K F D c) : c.E ≤ c.N := ok.EF.trans ok.ExtensionFieldLeN
theorem Ok.baseField_le_topField (ok : Ok hy m k K F D c) : K ≤ c.N := ok.KF.trans ok.splitField_le_topField
theorem Ok.le_N (ok : Ok hy m k K F D c) : Gal c.N ≤ Gal K := Gal_anti ok.baseField_le_topField

theorem Ok.spl (ok : Ok hy m k K F D c) {l : ℕ} (hs : SplitsCompletelyPrime c.N l) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := fun P hP hl =>
  (hs.2 P hP hl).trans ok.le_N

theorem Ok.splF (ok : Ok hy m k K F D c) {l : ℕ} (hs : SplitsCompletelyPrime c.N l) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F := fun P hP hl =>
  (hs.2 P hP hl).trans (Gal_anti ok.splitField_le_topField)

theorem TwoTypedFormsState.small (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {P : Ideal Zb} (h : P ∈ D ∪ W) :
    P.IsMaximal ∧ ∃ p, p.Prime ∧ p ≤ b ∧ (p : Zb) ∈ P := by
  rcases h with h | h
  · obtain ⟨p, hp, hz, hpP⟩ := ok.zD P h
    exact ⟨ok.dg.1.max P h, p, hp, hz.trans st.bZ, hpP⟩
  · obtain ⟨a, -, q, hq, -, hb, hqP⟩ := st.wm P h
    exact ⟨a, q, hq, hb, hqP⟩

theorem TwoTypedFormsState.not_mem (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hl : l.Prime) (hb : b < l)
    {P : Ideal Zb} (h : P ∈ D ∪ W) : (l : Zb) ∉ P := fun z => by
  obtain ⟨hP, p, hp, hpb, hpP⟩ := st.small ok h
  have := prime_unique hP.ne_top hp hl hpP z
  omega

theorem TwoTypedFormsState.dv (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hne : ∀ P ∈ D ∪ W, (l : Zb) ∉ P) :
    IsSplitPlaceSetAwayFromEll l K (D ∪ W) where
  max P h := (st.small ok h).1
  spl P h := by
    rcases h with h | h
    · exact ok.dg.1.spl P h
    · exact fun g hg => ok.le_N ((st.wm P h).2.1 hg.1)
  ne := hne
  fin := by
    obtain ⟨B₁, h₁⟩ := ok.dg.1.fin
    obtain ⟨B₂, h₂⟩ := st.newPlaces_finite
    refine ⟨B₁ ∪ B₂, fun P h z => ?_⟩
    rcases h with h | h
    · exact h₁ P h fun p hp => z p (Finset.mem_union_left _ hp)
    · exact h₂ P h fun p hp => z p (Finset.mem_union_right _ hp)
  inv P h g hg := by
    rcases h with h | h
    · exact .inl (ok.dg.1.inv P h g hg)
    · exact .inr (st.smulMemPlaces P h g hg)

theorem TwoTypedFormsState.dg (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hne : ∀ P ∈ D ∪ W, (l : Zb) ∉ P) :
    IsDivisionPlaceSet l m K (D ∪ W) := by
  refine ⟨st.dv ok hne, ?_, fun P h => ?_⟩
  · obtain ⟨a, ha, b', hb', f, -, -⟩ := ok.dg.2.1
    exact ⟨a, .inl ha, b', .inl hb', f, id, id⟩
  · rcases h with h | h
    · exact ok.dg.2.2 P h
    · obtain ⟨hP, dN, q, hq, hZ, -, hqP⟩ := st.wm P h
      have := ok.big
      have hm := ok.pk.pm.pos
      have h4 : 0 < 4 * m ^ 2 := by positivity
      exact qq_modEq_one_of_loc_le_gal_cyc (F := K) (n := 4 * m ^ 2) hP (nat_not_mem hP hq hqP h4 (by omega))
        (fun g hg => Gal_anti ok.cN (dN hg.1))

theorem TwoTypedFormsState.ov (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) : IsSplitChainField K F (D ∪ W) :=
  ⟨ok.fdF, ok.KF, fun P h => h.elim (ok.ovD P) fun h g hg => Gal_anti ok.splitField_le_topField ((st.wm P h).2.1 hg.1)⟩

theorem TwoTypedFormsState.residueCard_le_of_mem_union (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {P : Ideal Zb} (h : P ∈ D ∪ W) :
    GaloisComparison.qq K P ≤ b := by
  rcases h with h | h
  · exact (ok.qD P h).trans st.bZ
  · obtain ⟨hP, dN, q, hq, -, hb, hqP⟩ := st.wm P h
    rw [qq_eq_of_dec_le_gal hP hq hqP (dN.trans ok.le_N)]; exact hb

theorem TwoTypedFormsState.nq (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} {j : ℕ} (j0 : 0 < j)
    (jJ : j ≤ m * m * k) (hl : b ^ (m * m * k) < l) {P : Ideal Zb} (h : P ∈ D ∪ W) :
    ¬ GaloisComparison.qq K P ^ j ≡ 1 [MOD l] := by
  have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance (st.small ok h).1
  have b1 : 1 ≤ b := by have := st.residueCard_le_of_mem_union ok h; omega
  refine not_modEq_one_of_lt ((q2.trans (Nat.le_self_pow j0.ne' _))) (lt_of_le_of_lt ?_ hl)
  exact (Nat.pow_le_pow_left (st.residueCard_le_of_mem_union ok h) j).trans (Nat.pow_le_pow_right b1 jJ)

theorem TwoTypedFormsState.tyA (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hl : b < l) :
    ∀ P ∈ D ∪ W, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e < l ∧ IsDepthZeroSupercuspidalType A P e ϑ := by
  have := ok.big; have := st.bZ
  rintro P (h | h)
  · obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := st.da P h; exact ⟨e, ϑ, pe, je, by omega, it⟩
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := st.wa P h; exact ⟨e, ϑ, pe, by omega, by omega, it⟩

theorem TwoTypedFormsState.tyB (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hl : b < l) :
    ∀ P ∈ D ∪ W, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e < l ∧ IsDepthZeroSupercuspidalType B P e ϑ := by
  have := ok.big; have := st.bZ
  rintro P (h | h)
  · obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := st.db P h; exact ⟨e, ϑ, pe, je, by omega, it⟩
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := st.wb P h; exact ⟨e, ϑ, pe, by omega, by omega, it⟩

theorem TwoTypedFormsState.fA (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hl : b < l) :
    IsTypedIwahoriForm A (m ^ 0 * 1) l (D ∪ W) ∅ := by simpa using typedForm_l st.fa (st.tyA ok hl)
theorem TwoTypedFormsState.fB (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} (hl : b < l) :
    IsTypedIwahoriForm B (m ^ 0 * 1) l (D ∪ W) ∅ := by simpa using typedForm_l st.fb (st.tyB ok hl)

theorem Ok.factorial_mul_add_one_le_bound (ok : Ok hy m k K F D c) : m.factorial * (m * (m ^ 0 * 1) + 1) + 1 ≤ c.Z := by
  have := ok.big
  have h2 : m * (m ^ 0 * 1) + 1 ≤ m * k + 1 := by
    have : m * 1 ≤ m * k := Nat.mul_le_mul_left _ ok.pk.pk.pos
    simp only [pow_zero, mul_one] at this ⊢
    omega
  have := Nat.mul_le_mul_left m.factorial h2
  omega

theorem Ok.notMem_typedPlaces_of_off (ok : Ok hy m k K F D c) {P : Ideal Zb} (hP : P.IsMaximal) (h : Off (PrimesUpTo₂ c.Z) P) : P ∉ D :=
  fun z => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P z
    have := (off_sz hP).1 h p hp hpP; omega

theorem Ok.isDivisionPlaceSet_of_bound_lt (ok : Ok hy m k K F D c) {l : ℕ} [Fact l.Prime] (hl : c.Z < l) : IsDivisionPlaceSet l m K D :=
  ⟨⟨ok.dg.1.max, ok.dg.1.spl, fun P hP z => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P hP
    have := prime_unique (ok.dg.1.max P hP).ne_top hp Fact.out hpP z; omega, ok.dg.1.fin, ok.dg.1.inv⟩,
    ok.dg.2.1, ok.dg.2.2⟩

theorem Ok.nqD (ok : Ok hy m k K F D c) {l j : ℕ} (j0 : 0 < j) (jJ : j ≤ m * m * k)
    (hl : c.Z ^ (m * m * k) < l) {P : Ideal Zb} (h : P ∈ D) : ¬ GaloisComparison.qq K P ^ j ≡ 1 [MOD l] := by
  have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance (ok.dg.1.max P h)
  have b1 : 1 ≤ c.Z := by have := ok.qD P h; omega
  refine not_modEq_one_of_lt ((q2.trans (Nat.le_self_pow j0.ne' _))) (lt_of_le_of_lt ?_ hl)
  exact (Nat.pow_le_pow_left (ok.qD P h) j).trans (Nat.pow_le_pow_right b1 jJ)

theorem TwoTypedFormsState.disj (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) : Disjoint D W :=
  Set.disjoint_left.2 fun P hD hW => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P hD
    obtain ⟨hP, -, q, hq, zq, -, hqP⟩ := st.wm P hW
    have := prime_unique hP.ne_top hp hq hpP hqP; omega

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {W : Set (Ideal Zb)} {b : ℕ}

theorem exists_prime_red_pow_eq_one_on_inertia {u : ℕ} (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} [Fact l.Prime]
    (hbl : b < l) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin m)} {r : Rep m (Ol l)} (fm : IsTypedIwahoriForm π u l (D ∪ W) ∅)
    (att : IsAttachedIntegerExponent π ι (hf m) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (tw : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType π P e ϑ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hW : P ∈ W) (hl : (l : Zb) ∉ P) : ∃ e, e.Prime ∧ c.Z < e ∧ ∀ g ∈ Ine P ⊓ Gal K, red r g ^ e = 1 := by
  have n0 : 0 < m := ok.pk.pm.pos
  obtain ⟨e, ϑ, pe, ze, eb, it⟩ := tw P hW
  have dg := st.dg ok fun P h => st.not_mem ok Fact.out hbl h
  refine ⟨e, pe, ze, fun g hg => red_pow (pow_eq_one_of_depthZeroType hy fm.rg att ss dg.1 dg.2.1 (sc_D hy fm n0) hP hl it
    (fun d => by have := Nat.le_of_dvd pe.pos d; omega) g hg)⟩

theorem unram_of_notMem_union {u : ℕ} (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {l : ℕ} [Fact l.Prime]
    (hbl : b < l) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin m)} {r : Rep m (Ol l)} (fm : IsTypedIwahoriForm π u l (D ∪ W) ∅)
    (cmp : Cmp π ι r) {P : Ideal Zb} (hP : P.IsMaximal) (hD : P ∉ D ∪ W) (hl : (l : Zb) ∉ P) :
    Unram K P r := by
  have n0 : 0 < m := ok.pk.pm.pos
  have dg := st.dg ok fun P h => st.not_mem ok Fact.out hbl h
  exact unr_sph cmp dg.1 dg.2.1 (sc_D hy fm n0) (fm.sph P hP hD (by simp)) hl

theorem exists_auxiliary_place_of_step (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {t : ℕ} [Fact t.Prime]
    (hs : SplitsCompletelyPrime c.N t) {Pt : Ideal Zb} (hPt : Pt.IsMaximal) (htP : (t : Zb) ∈ Pt) (hbt : b < t)
    {ι : Ql t ≃+* ℂ} {rA rB : Rep m (Ol t)}
    (aA : IsAttachedIntegerExponent A ι (hf m) rA) (sA : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rA)) (cA : Cmp A ι rA)
    (aB : IsAttachedIntegerExponent B ι (hf m) rB) (sB : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rB)) (cB : Cmp B ι rB)
    (iA : Im K (red rA)) (iB : Im K (red rB))
    (tA : TyG ι K c.P0 rA c.s) (tB : TyG ι K c.P0 rB c.s)
    (bA : ∀ P' : Ideal Zb, P'.IsMaximal → (t : Zb) ∈ P' →
      IsCrystallineWeightsInInterval (m * (m ^ 0 * 1)) K P' rA ∧ PadicHodge.D.dR m t K P' rA (hodgeTateArithProgression t m (m ^ 0 * 1)))
    (bB : ∀ P' : Ideal Zb, P'.IsMaximal → (t : Zb) ∈ P' →
      IsCrystallineWeightsInInterval (m * (m ^ 0 * 1)) K P' rB ∧ PadicHodge.D.dR m t K P' rB (hodgeTateArithProgression t m (m ^ 0 * 1))) :
    ∃ (w : Ideal Zb) (q : ℕ) (φ : G), w.IsMaximal ∧ q.Prime ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal c.N ∧
      IsFrob K w φ ∧ m.factorial * (t * (m * k + 1)) + 1 < q ∧ t < q ∧
      orderOf (q : ZMod t) = m ∧
      (∃ x, (red rA φ).val.charpoly = X ^ m - Polynomial.C x) ∧
      (∃ x, (red rB φ).val.charpoly = X ^ m - Polynomial.C x) := by
  have big := ok.big; have := st.bZ
  have hm := ok.pk
  have m3 := hm.pm.two_le; have m2 := hm.m2
  have mf : m < c.Z := by
    have := Nat.self_le_factorial m
    have : m.factorial ≤ m.factorial * (m * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have fA := st.fA ok hbt; have fB := st.fB ok hbt
  have n4 : 0 < 4 * m ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hm.pm.pos 2)
  have mod4 := modEq_one_of_splitsCompletelyPrime hs hPt htP ok.cN (nat_not_mem hPt Fact.out htP n4 (by omega))
  have dvd1 : m ∣ 4 * m ^ 2 := ⟨4 * m, by ring⟩
  have tt := (Fact.out : t.Prime).two_le
  obtain ⟨w, q, φ, wm, qp, -, bq, qw, dw, fr, o1, cp⟩ :=
    Classical.choose_spec (hy.elt m) t (m.factorial * (t * (m * k + 1)) + t) K c.N ι (PrimesUpTo₂ c.Z) ![rA, rB] c.P0 c.s
    hm.pm hm.m2 (by show FrobeniusPlaceConstant hy m < t; omega) (not_sz (by omega))
    ok.baseField_le_topField ok.fN ok.gN (fun P hP h => hs.2 P hP h)
    (fun Ω a b c d => ok.hK Ω a b c d)
    (fun P hP hS => by
      by_cases hW : P ∈ W
      · by_cases hPt : (t : Zb) ∈ P
        · exact ⟨1, Nat.coprime_one_left _, fun g hg z => absurd hPt z⟩
        · obtain ⟨e₁, p₁, z₁, h₁⟩ := exists_prime_red_pow_eq_one_on_inertia ok st hbt fA aA sA st.wa hP hW hPt
          obtain ⟨e₂, p₂, z₂, h₂⟩ := exists_prime_red_pow_eq_one_on_inertia ok st hbt fB aB sB st.wb hP hW hPt
          refine ⟨e₁ * e₂, Nat.Coprime.mul_left (cop_fact p₁ (by omega)) (cop_fact p₂ (by omega)),
              fun g hg _ i => ?_⟩
          fin_cases i
          · exact pow_one_of (h₁ g hg) (dvd_mul_right _ _)
          · exact pow_one_of (h₂ g hg) (dvd_mul_left _ _)
      · have hD : P ∉ D ∪ W := fun z => z.elim (ok.notMem_typedPlaces_of_off hP hS) hW
        refine ⟨1, Nat.coprime_one_left _, fun g hg h i => ?_⟩
        fin_cases i
        · simpa using mt1.red_one (unram_of_notMem_union ok st hbt fA cA hP hD h g hg)
        · simpa using mt1.red_one (unram_of_notMem_union ok st hbt fB cB hP hD h g hg))
    (Nat.ModEq.of_dvd dvd1 mod4)
    (Fin.forall_fin_two.2
      ⟨⟨aA.1, iA, tA, fun P hP h => ⟨(bA P hP h).1.1, by have := (bA P hP h).2; rwa [ht_one] at this⟩⟩,
       ⟨aB.1, iB, tB, fun P hP h => ⟨(bB P hP h).1.1, by have := (bB P hP h).2; rwa [ht_one] at this⟩⟩⟩)
    ∅
  have hbq : b < q := by omega
  have wD : w ∉ D ∪ W := fun z => st.not_mem ok qp hbq z qw
  have tw : (t : Zb) ∉ w := fun z => by have := prime_unique wm.ne_top Fact.out qp z qw; omega
  have ur : ∀ {u : ℕ} {π : Cusp K (Fin m)} {r : Rep m (Ol t)},
      IsTypedIwahoriForm π u t (D ∪ W) ∅ → Cmp π ι r → Unram K w (red r) := fun f cm g hg =>
    mt1.red_one (unram_of_notMem_union ok st hbt f cm wm wD tw g hg)
  refine ⟨w, q, φ, wm, qp, qw, dw, frob_up wm fr (dw.trans ok.le_N), by omega, by omega, o1,
    cp 0 (ur fA cA), cp 1 (ur fB cB)⟩

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

theorem form_typed_on_union_orbit (hy : SingleFactorHypotheses) {K : Fld} [NumberField K] {n u l : ℕ} {π π'' : Cusp K (Fin n)} {X : Set (Ideal Zb)}
    {w : Ideal Zb} {θ : G → ℂˣ} (f : IsTypedIwahoriForm π u 1 X ∅) (rg : Rg π'') (ap : HasArithmeticProgressionWeights π'' u) (tyw : IsDepthZeroSupercuspidalType π'' w l θ)
    (lp : l.Prime) (jl : PrimeOrderBound n < l) (keep : ∀ P ∈ X, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ)
    (tyX : ∀ P ∈ X, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e < l ∧ IsDepthZeroSupercuspidalType π P e ϑ)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ X → ¬ Same (kp K) w P → Sph π'' P) :
    IsTypedIwahoriForm π'' u 1 (X ∪ Orb K w) ∅ := by
  refine ⟨rg, ap, fun P hP => ?_, fun P hP h1 h2 => sph P hP (fun z => h1 (.inl z)) (fun z => h1 (.inr z)),
    fun P h => absurd h (by simp)⟩
  rcases hP with h | ⟨g, hg, rfl⟩
  · obtain ⟨e, ϑ, pe, je, el, it⟩ := tyX P h
    exact ⟨e, ϑ, pe, je, pe.ne_one, keep P h e ϑ (fun d => by have := Nat.le_of_dvd pe.pos d; omega) it⟩
  · exact ⟨l, _, lp, jl, lp.ne_one, isDepthZeroSupercuspidalType_smul hy rg hg tyw⟩

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {W : Set (Ideal Zb)} {b : ℕ}

theorem ty1_D {n : ℕ} {π : Cusp K (Fin n)} {l : ℕ} (hl : c.Z < l)
    (h : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ TypeTrivialOverField c.E P e ϑ) :
    ∀ P ∈ D, HasLargePrimeOrderType π l P := fun P hP => by
  obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := h P hP
  exact ⟨e, ϑ, pe, je, by omega, it⟩

theorem mvS (ok : Ok hy m k K F D c) {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} (hs : SplitsCompletelyPrime c.N l)
    (hZ : c.Z < l) (hJ : c.Z ^ (m * m * k) < l)
    {X X' : Cusp K (Fin m)} {Wx Wx' : Set (Ideal Zb)}
    (fx : IsTypedIwahoriForm X 1 1 (D ∪ Wx) ∅) (fx' : IsTypedIwahoriForm X' 1 1 (D ∪ Wx') ∅)
    (tx : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType X P e ϑ ∧ TypeTrivialOverField c.E P e ϑ)
    (tx' : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType X' P e ϑ ∧ TypeTrivialOverField c.E P e ϑ)
    (dv : IsSplitPlaceSetAwayFromEll l K Wx) (dv' : IsSplitPlaceSetAwayFromEll l K Wx') (dj : Disjoint D (Wx ∪ Wx')) (ov : IsSplitChainField K F (D ∪ Wx ∪ Wx'))
    (cx : CongruentForms ι X X') : HasTypedTransfer F X' (D ∪ Wx') → HasTypedTransfer F X (D ∪ Wx) := by
  have := ok.big
  have hm := ok.pk
  have m1 := hm.pm.pos; have k1 := hm.pk.pos
  have jJ : m * k ≤ m * m * k := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ m1
  exact mv hy hm (by show MvC hy hm < l; omega) (ok.splF hs) (ok.isDivisionPlaceSet_of_bound_lt hZ) ok.kD ov
    (fun P h => ok.nqD (Nat.mul_pos m1 k1) jJ hJ h) dv dv' dj fx fx'
    (fun P h => ⟨ty1_D hZ tx P h, ty1_D hZ tx' P h⟩) cx

theorem orb_facts (ok : Ok hy m k K F D c) {w : Ideal Zb} {q : ℕ} (wm : w.IsMaximal) (qw : (q : Zb) ∈ w)
    (dw : Dec w ≤ Gal c.N) {P : Ideal Zb} (h : P ∈ Orb K w) :
    P.IsMaximal ∧ Dec P ≤ Gal c.N ∧ (q : Zb) ∈ P := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨max_smul' g wm, fun x hx => ?_, mh1.nat_mem_smul.2 qw⟩
  have := ok.gN.2 g (Gal_bot g) _ (dw (mem_Dec_smul.1 hx))
  simpa [mul_assoc] using this

theorem TwoTypedFormsState.dvW (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {w : Ideal Zb} {q : ℕ} (wm : w.IsMaximal)
    (qp : q.Prime) (qw : (q : Zb) ∈ w) (dw : Dec w ≤ Gal c.N) {l : ℕ} [Fact l.Prime] (hbl : b < l)
    (lw : (l : Zb) ∉ w) : IsSplitPlaceSetAwayFromEll l K (W ∪ Orb K w) := by
  have dv := st.dv ok fun P h => st.not_mem ok Fact.out hbl h
  refine ⟨fun P h => h.elim (fun h => dv.max P (.inr h)) (fun h => (orb_facts ok wm qw dw h).1),
    fun P h => h.elim (fun h => dv.spl P (.inr h)) (fun h g hg => ok.le_N ((orb_facts ok wm qw dw h).2.1 hg.1)),
    fun P h => h.elim (fun h => dv.ne P (.inr h)) (fun h => by
      obtain ⟨g, -, rfl⟩ := h; exact fun z => lw (mh1.nat_mem_smul.1 z)), ?_,
    fun P h g hg => h.elim (fun h => .inl (st.smulMemPlaces P h g hg)) (fun h => .inr (orb_inv P h g hg))⟩
  obtain ⟨B₀, hB₀⟩ := st.newPlaces_finite
  refine ⟨insert q B₀, fun P h z => h.elim (fun h => hB₀ P h fun p hp => z p (Finset.mem_insert_of_mem hp))
    (fun h => z q (Finset.mem_insert_self _ _) qp (orb_facts ok wm qw dw h).2.2)⟩

theorem TwoTypedFormsState.disjoint_union_orbit (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {w : Ideal Zb} {q : ℕ} (wm : w.IsMaximal)
    (qp : q.Prime) (qw : (q : Zb) ∈ w) (dw : Dec w ≤ Gal c.N) (hq : c.Z < q) : Disjoint D (W ∪ Orb K w) :=
  Set.disjoint_left.2 fun P hD h => h.elim (fun h => Set.disjoint_left.1 (st.disj ok) hD h) fun h => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P hD
    obtain ⟨hP, -, hqP⟩ := orb_facts ok wm qw dw h
    have := prime_unique hP.ne_top hp qp hpP hqP; omega

theorem exists_trivial_supercuspidalType_of_mem {n : ℕ} {π π'' : Cusp K (Fin n)} {l : ℕ} (hl : c.Z < l)
    (kp : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ)
    (h : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ TypeTrivialOverField c.E P e ϑ) :
    ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π'' P e ϑ ∧ TypeTrivialOverField c.E P e ϑ := fun P hP => by
  obtain ⟨e, ϑ, pe, je, ez, it, kl⟩ := h P hP
  exact ⟨e, ϑ, pe, je, ez, kp P (.inl hP) e ϑ (fun d => by have := Nat.le_of_dvd pe.pos d; omega) it, kl⟩

theorem exists_supercuspidalType_of_mem_union_orbit {n : ℕ} {π π'' : Cusp K (Fin n)} {l q : ℕ} {w : Ideal Zb} {θ : G → ℂˣ} (hy' : SingleFactorHypotheses) (rg : Rg π'')
    (hbl : b < l) (lq : l ≤ q) (lp : l.Prime) (hZl : c.Z < l) (tyw : IsDepthZeroSupercuspidalType π'' w l θ)
    (kp : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ)
    (h : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType π P e ϑ) :
    ∀ P ∈ W ∪ Orb K w, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ q ∧ IsDepthZeroSupercuspidalType π'' P e ϑ := by
  rintro P (hP | ⟨g, hg, rfl⟩)
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := h P hP
    exact ⟨e, ϑ, pe, ze, by omega, kp P (.inr hP) e ϑ (fun d => by have := Nat.le_of_dvd pe.pos d; omega) it⟩
  · exact ⟨l, _, lp, hZl, lq, isDepthZeroSupercuspidalType_smul hy' rg hg tyw⟩

theorem newSt (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) {A' B' : Cusp K (Fin m)}
    {w : Ideal Zb} {q t : ℕ} {θ : G → ℂˣ} (wm : w.IsMaximal) (qp : q.Prime)
    (qw : (q : Zb) ∈ w) (dw : Dec w ≤ Gal c.N) (hbt : b < t) (tq : t ≤ q) (tp : t.Prime)
    (rgA : Rg A') (apA : HasArithmeticProgressionWeights A' 1) (tyA : IsDepthZeroSupercuspidalType A' w t θ)
    (kpA : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ t ∣ e → IsDepthZeroSupercuspidalType A P e ϑ → IsDepthZeroSupercuspidalType A' P e ϑ)
    (sphA : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ W → ¬ Same (kp K) w P → Sph A' P)
    (rgB : Rg B') (apB : HasArithmeticProgressionWeights B' 1) (tyB : IsDepthZeroSupercuspidalType B' w t θ)
    (kpB : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ t ∣ e → IsDepthZeroSupercuspidalType B P e ϑ → IsDepthZeroSupercuspidalType B' P e ϑ)
    (sphB : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ W → ¬ Same (kp K) w P → Sph B' P) :
    TwoTypedFormsState c D A' B' (W ∪ Orb K w) q := by
  have big := ok.big; have bZ := st.bZ
  have hZt : c.Z < t := by omega
  have nd : ∀ {l : ℕ}, b < l → ∀ {e : ℕ}, e.Prime → e ≤ c.s → ¬ l ∣ e := fun hl e pe es d => by
    have := Nat.le_of_dvd pe.pos d; have := ok.sp.2.2; omega
  have P0 : c.P0 ∈ D ∪ W := .inl ok.P0D
  refine ⟨?_, ?_, exists_trivial_supercuspidalType_of_mem hZt kpA st.da, exists_trivial_supercuspidalType_of_mem hZt kpB st.db,
    exists_supercuspidalType_of_mem_union_orbit hy rgA hbt tq tp hZt tyA kpA st.wa, exists_supercuspidalType_of_mem_union_orbit hy rgB hbt tq tp hZt tyB kpB st.wb,
    ?_, ?_, fun P h => ?_, fun P h g hg => ?_, ?_, by omega⟩
  · rw [← Set.union_assoc]
    exact form_typed_on_union_orbit hy st.fa rgA apA tyA tp (by omega) kpA (st.tyA ok hbt) sphA
  · rw [← Set.union_assoc]
    exact form_typed_on_union_orbit hy st.fb rgB apB tyB tp (by omega) kpB (st.tyB ok hbt) sphB
  · obtain ⟨ϑ, it⟩ := st.sa
    exact ⟨ϑ, kpA _ P0 _ ϑ (nd hbt ok.sp.1 le_rfl) it⟩
  · obtain ⟨ϑ, it⟩ := st.sb
    exact ⟨ϑ, kpB _ P0 _ ϑ (nd hbt ok.sp.1 le_rfl) it⟩
  · rcases h with h | h
    · obtain ⟨a, d, q₀, hq₀, z₀, b₀, h₀⟩ := st.wm P h
      exact ⟨a, d, q₀, hq₀, z₀, by omega, h₀⟩
    · obtain ⟨a, d, h₀⟩ := orb_facts ok wm qw dw h
      exact ⟨a, d, q, qp, by omega, le_rfl, h₀⟩
  · rcases h with h | h
    · exact .inl (st.smulMemPlaces P h g hg)
    · exact .inr (orb_inv P h g hg)
  · obtain ⟨B₀, hB₀⟩ := st.newPlaces_finite
    refine ⟨insert q B₀, fun P h z => h.elim (fun h => hB₀ P h fun p hp => z p (Finset.mem_insert_of_mem hp))
      (fun h => z q (Finset.mem_insert_self _ _) qp (orb_facts ok wm qw dw h).2.2)⟩

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {W : Set (Ideal Zb)} {b : ℕ}

theorem step (ok : Ok hy m k K F D c) (st : TwoTypedFormsState c D A B W b) :
    ∃ (A' B' : Cusp K (Fin m)) (w : Ideal Zb) (q t : ℕ) (θ : G → ℂˣ),
      TwoTypedFormsState c D A' B' (W ∪ Orb K w) q ∧ b < t ∧ t < q ∧
      w.IsMaximal ∧ q.Prime ∧ t.Prime ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal c.N ∧
      orderOf (q : ZMod t) = m ∧ m.factorial * (t * (m * k + 1)) + 1 < q ∧
      IsDepthZeroSupercuspidalType A' w t θ ∧ IsDepthZeroSupercuspidalType B' w t θ ∧
      (∀ P ∈ W, ∀ e ϑ, e.Prime → e ≤ b → IsDepthZeroSupercuspidalType A P e ϑ → IsDepthZeroSupercuspidalType A' P e ϑ) ∧
      (∀ P ∈ W, ∀ e ϑ, e.Prime → e ≤ b → IsDepthZeroSupercuspidalType B P e ϑ → IsDepthZeroSupercuspidalType B' P e ϑ) ∧
      (HasTypedTransfer F B (D ∪ W) → HasTypedTransfer F B' (D ∪ (W ∪ Orb K w))) ∧ (HasTypedTransfer F A' (D ∪ (W ∪ Orb K w)) → HasTypedTransfer F A (D ∪ W)) := by
  have big := ok.big; have bZ := st.bZ
  have hm := ok.pk
  have m3 := hm.pm.two_le; have m2 := hm.m2
  have m0 := hm.pm.pos; have k0 := hm.pk.pos
  obtain ⟨t, ht, hs, Pt, hPt, htP⟩ := exists_lt_splitsCompletelyPrime ok.fN ok.gN (b ^ (m * m * k) + b)
  haveI : Fact t.Prime := ⟨hs.1⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota t
  have hbt : b < t := by omega
  have Jt : b ^ (m * m * k) < t := by omega
  have ZJ : c.Z ^ (m * m * k) ≤ b ^ (m * m * k) := Nat.pow_le_pow_left bZ _
  have spl := ok.spl hs
  have P0 : c.P0 ∈ D ∪ W := .inl ok.P0D
  have s1 := ok.dg.1.spl c.P0 ok.P0D
  have fA := st.fA ok hbt; have fB := st.fB ok hbt
  have l0 := st.not_mem ok hs.1 hbt P0
  have hne : ∀ P ∈ D ∪ W, (t : Zb) ∉ P := fun P h => st.not_mem ok hs.1 hbt h
  obtain ⟨rA, aA, sA, cA⟩ := gal1 hy ι st.fa.rg spl s1 (sc_D hy fA m0 _ P0) l0
  obtain ⟨rB, aB, sB, cB⟩ := gal1 hy ι st.fb.rg spl s1 (sc_D hy fB m0 _ P0) l0
  have kD1 : ∀ P ∈ D ∪ W, ((1 : ℕ) : Zb) ∉ P := fun P h => one_ne (st.small ok h).1
  have bm := ok.factorial_mul_add_one_le_bound
  obtain ⟨ϑA, itA⟩ := st.sa
  obtain ⟨ϑB, itB⟩ := st.sb
  have sZ := ok.sp.2.2
  have t2 : t ≠ 2 := by
    have : 2 < 4 * m ^ 2 := by nlinarith
    omega
  obtain ⟨tA, iA, i0A, irA, bA⟩ := local_data_weight_zero_split_prime hy (n := m) hm.pm hm.m2 t2
    (by omega) spl (st.dg ok hne) kD1 fA aA sA P0 ok.sp.1 ok.sp.2.1 (by omega) itA
  obtain ⟨tB, iB, i0B, irB, bB⟩ := local_data_weight_zero_split_prime hy (n := m) hm.pm hm.m2 t2
    (by omega) spl (st.dg ok hne) kD1 fB aB sB P0 ok.sp.1 ok.sp.2.1 (by omega) itB
  obtain ⟨w, q, φ, wm, qp, qw, dw, fr, bq, tq, o1, ⟨xA, cpA⟩, ⟨xB, cpB⟩⟩ :=
    exists_auxiliary_place_of_step ok st hs hPt htP hbt aA sA cA aB sB cB iA iB tA tB bA bB
  have dwK := dw.trans ok.le_N
  obtain ⟨θ, hθ⟩ := AutomorphyLiftingStatement.tameExists w q t wm qp Fact.out (by omega) qw
  have tm := tameType_of_tame dwK Fact.out hθ
  have qqw : GaloisComparison.qq K w = q := qq_eq_of_dec_le_gal wm qp qw dwK
  have wD : w ∉ D ∪ W := fun z => st.not_mem ok qp (by omega) z qw
  have tw : (t : Zb) ∉ w := fun z => by have := prime_unique wm.ne_top Fact.out qp z qw; omega
  have jA : m * m * 1 ≤ m * m * k := Nat.mul_le_mul_left _ k0
  obtain ⟨A', rA₂, rgA, apA, aA₂, sA₂, isoA, tyA, kpA, sphA⟩ := kw1 hy (n := m)
    hm.pm hm.m2 (by show KwC hy m < t; omega) spl (st.dg ok hne) kD1
    (fun P h => st.nq ok (by positivity) jA Jt h) fA aA sA i0A irA wm wD tw dwK fr (by rw [qqw]; exact o1) cpA tm
  obtain ⟨B', rB₂, rgB, apB, aB₂, sB₂, isoB, tyB, kpB, sphB⟩ := kw1 hy (n := m)
    hm.pm hm.m2 (by show KwC hy m < t; omega) spl (st.dg ok hne) kD1
    (fun P h => st.nq ok (by positivity) jA Jt h) fB aB sB i0B irB wm wD tw dwK fr (by rw [qqw]; exact o1) cpB tm
  have st' := newSt ok st wm qp qw dw hbt tq.le Fact.out rgA (by simpa using apA) tyA kpA sphA
    rgB (by simpa using apB) tyB kpB sphB
  have dvW := st.dvW ok wm qp qw dw hbt tw
  have dvD := st.dv ok hne
  have dvW0 : IsSplitPlaceSetAwayFromEll t K W := isSplitPlaceSetAwayFromEll_subset dvD Set.subset_union_right st.smulMemPlaces
  have dj := st.disjoint_union_orbit ok wm qp qw dw (by omega)
  have hZt : c.Z < t := by omega
  have hJt : c.Z ^ (m * m * k) < t := by omega
  have ov1 : IsSplitChainField K F (D ∪ (W ∪ Orb K w)) := st'.ov ok
  have sW : W ⊆ W ∪ Orb K w := Set.subset_union_left
  have ovF : IsSplitChainField K F (D ∪ (W ∪ Orb K w) ∪ W) := by
    rwa [Set.union_eq_self_of_subset_right (sW.trans Set.subset_union_right)]
  have ovB : IsSplitChainField K F (D ∪ W ∪ (W ∪ Orb K w)) := by
    rwa [Set.union_assoc, Set.union_eq_self_of_subset_left sW]
  have djF : Disjoint D (W ∪ Orb K w ∪ W) := by rwa [Set.union_eq_self_of_subset_right sW]
  have djB : Disjoint D (W ∪ (W ∪ Orb K w)) := by rwa [Set.union_eq_self_of_subset_left sW]
  have f1 : HasTypedTransfer F B (D ∪ W) → HasTypedTransfer F B' (D ∪ (W ∪ Orb K w)) := mvS ok hs hZt hJt st'.fb st.fb st'.db st.db
    dvW dvW0 djF ovF ⟨rB₂, rB, aB₂, aB, sB₂, sB, iso_symm isoB⟩
  have g1 : HasTypedTransfer F A' (D ∪ (W ∪ Orb K w)) → HasTypedTransfer F A (D ∪ W) := mvS ok hs hZt hJt st.fa st'.fa st.da st'.da
    dvW0 dvW djB ovB ⟨rA, rA₂, aA, aA₂, sA, sA₂, isoA⟩
  have nd : ∀ {l e : ℕ}, b < l → e.Prime → e ≤ b → ¬ l ∣ e := fun hl pe eb d => by
    have := Nat.le_of_dvd pe.pos d; omega
  exact ⟨A', B', w, q, t, θ, st', hbt, tq, wm, qp, hs.1, qw, dw, o1, bq, tyA, tyB,
    fun P h e ϑ pe eb it => kpA P (.inr h) e ϑ (nd hbt pe eb) it,
    fun P h e ϑ pe eb it => kpB P (.inr h) e ϑ (nd hbt pe eb) it, f1, g1⟩

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

structure Three (c : Cx) (k : ℕ) {m : ℕ} {K : Fld} [NumberField K] (D : Set (Ideal Zb)) (A B : Cusp K (Fin m))
    (w : Fin 3 → Ideal Zb) (q t : Fin 3 → ℕ) (θ : Fin 3 → G → ℂˣ) (b : ℕ) : Prop where
  st : TwoTypedFormsState c D A B (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)) b
  wm : ∀ i, (w i).IsMaximal
  qp : ∀ i, (q i).Prime
  tp : ∀ i, (t i).Prime
  qw : ∀ i, (q i : Zb) ∈ w i
  dw : ∀ i, Dec (w i) ≤ Gal c.N
  o1 : ∀ i, orderOf (q i : ZMod (t i)) = m
  bq : ∀ i, m.factorial * (t i * (m * k + 1)) + 1 < q i
  zt : ∀ i, c.Z < t i ∧ t i < q i ∧ q i ≤ b
  ord : q 0 < t 1 ∧ q 1 < t 2
  tyA : ∀ i, IsDepthZeroSupercuspidalType A (w i) (t i) (θ i)
  tyB : ∀ i, IsDepthZeroSupercuspidalType B (w i) (t i) (θ i)

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}

theorem three (ok : Ok hy m k K F D c) {πa πb : Cusp K (Fin m)} (st : TwoTypedFormsState c D πa πb ∅ c.Z) :
    ∃ (A B : Cusp K (Fin m)) (w : Fin 3 → Ideal Zb) (q t : Fin 3 → ℕ)
      (θ : Fin 3 → G → ℂˣ) (b : ℕ), Three c k D A B w q t θ b ∧
      (HasTypedTransfer F πb (D ∪ ∅) → HasTypedTransfer F B (D ∪ (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)))) ∧
      (HasTypedTransfer F A (D ∪ (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2))) → HasTypedTransfer F πa (D ∪ ∅)) := by
  obtain ⟨A₁, B₁, w₁, q₁, t₁, θ₁, s₁, b₁, e₁, wm₁, qp₁, tp₁, qw₁, dw₁, o₁, g₁,
    A₁t, B₁t, -, -, F₁, G₁⟩ := step ok st
  obtain ⟨A₂, B₂, w₂, q₂, t₂, θ₂, s₂, b₂, e₂, wm₂, qp₂, tp₂, qw₂, dw₂, o₂, g₂,
    A₂t, B₂t, kA₂, kB₂, F₂, G₂⟩ := step ok s₁
  obtain ⟨A₃, B₃, w₃, q₃, t₃, θ₃, s₃, b₃, e₃, wm₃, qp₃, tp₃, qw₃, dw₃, o₃, g₃,
    A₃t, B₃t, kA₃, kB₃, F₃, G₃⟩ := step ok s₂
  have bZ := st.bZ
  have m1 : w₁ ∈ ∅ ∪ Orb K w₁ := .inr (mem_orb K w₁)
  have m1' : w₁ ∈ ∅ ∪ Orb K w₁ ∪ Orb K w₂ := .inl m1
  have m2 : w₂ ∈ ∅ ∪ Orb K w₁ ∪ Orb K w₂ := .inr (mem_orb K w₂)
  have z1 : c.Z < t₁ ∧ t₁ < q₁ ∧ q₁ ≤ q₃ := ⟨by omega, e₁, by omega⟩
  have z2 : c.Z < t₂ ∧ t₂ < q₂ ∧ q₂ ≤ q₃ := ⟨by omega, e₂, by omega⟩
  have z3 : c.Z < t₃ ∧ t₃ < q₃ ∧ q₃ ≤ q₃ := ⟨by omega, e₃, le_rfl⟩
  have a1 : IsDepthZeroSupercuspidalType A₃ w₁ t₁ θ₁ := kA₃ _ m1' _ _ tp₁ (by omega) (kA₂ _ m1 _ _ tp₁ (by omega) A₁t)
  have a2 : IsDepthZeroSupercuspidalType A₃ w₂ t₂ θ₂ := kA₃ _ m2 _ _ tp₂ (by omega) A₂t
  have bb1 : IsDepthZeroSupercuspidalType B₃ w₁ t₁ θ₁ := kB₃ _ m1' _ _ tp₁ (by omega) (kB₂ _ m1 _ _ tp₁ (by omega) B₁t)
  have bb2 : IsDepthZeroSupercuspidalType B₃ w₂ t₂ θ₂ := kB₃ _ m2 _ _ tp₂ (by omega) B₂t
  exact ⟨A₃, B₃, ![w₁, w₂, w₃], ![q₁, q₂, q₃], ![t₁, t₂, t₃], ![θ₁, θ₂, θ₃], q₃,
    ⟨s₃, f3 wm₁ wm₂ wm₃, f3 qp₁ qp₂ qp₃, f3 tp₁ tp₂ tp₃, f3 qw₁ qw₂ qw₃,
    f3 dw₁ dw₂ dw₃, f3 o₁ o₂ o₃, f3 g₁ g₂ g₃, f3 z1 z2 z3,
    ⟨show q₁ < t₂ by omega, show q₂ < t₃ by omega⟩,
    f3 a1 a2 A₃t, f3 bb1 bb2 B₃t⟩, fun h => F₃ (F₂ (F₁ h)), fun h => G₁ (G₂ (G₃ h))⟩

variable {A B : Cusp K (Fin m)} {w : Fin 3 → Ideal Zb} {q t : Fin 3 → ℕ} {θ : Fin 3 → G → ℂˣ} {b : ℕ}

theorem Three.inj (th : Three c k D A B w q t θ b) : ∀ i j, q i = q j → i = j := by
  have z := th.zt; have o := th.ord
  have a0 := z 0; have a1 := z 1; have a2 := z 2
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem Three.orb (th : Three c k D A B w q t θ b) {P : Ideal Zb}
    (h : P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)) : P ∈ Orb K (w (ix3 q P)) := by
  have key : ∀ i, P ∈ Orb K (w i) → P ∈ Orb K (w (ix3 q P)) := fun i hi => by
    obtain ⟨g, hg, rfl⟩ := hi
    rw [ix3_eq_of_mem th.qp th.inj (max_smul' g (th.wm i)) (mh1.nat_mem_smul.2 (th.qw i))]
    exact ⟨g, hg, rfl⟩
  rcases h with ((h | h) | h) | h
  · exact absurd h (Set.notMem_empty _)
  · exact key 0 h
  · exact key 1 h
  · exact key 2 h

theorem Three.q_mod (ok : Ok hy m k K F D c) (th : Three c k D A B w q t θ b) (i : Fin 3) :
    q i ≡ 1 [MOD 4 * m ^ 2] := by
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have big := ok.big
  have z := th.zt i
  have hm := ok.pk
  have n4 : 0 < 4 * m ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hm.pm.pos 2)
  have := qq_modEq_one_of_loc_le_gal_cyc (F := ⊥) (n := 4 * m ^ 2) (th.wm i) (nat_not_mem (th.wm i) (th.qp i) (th.qw i) n4 (by omega))
    fun g hg => Gal_anti ok.cN (th.dw i hg.1)
  rwa [qq_eq_of_dec_le_gal (th.wm i) (th.qp i) (th.qw i) (fun g _ => Gal_bot g)] at this

theorem Three.far (th : Three c k D A B w q t θ b) : Far (w 0) (w 1) := fun p hp a z => by
  have e0 := prime_unique (th.wm 0).ne_top hp (th.qp 0) a (th.qw 0)
  have e1 := prime_unique (th.wm 1).ne_top hp (th.qp 1) z (th.qw 1)
  exact absurd (th.inj 0 1 (e0.symm.trans e1)) (by decide)

theorem Three.wmem (th : Three c k D A B w q t θ b) (i : Fin 3) :
    w i ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2) := by
  fin_cases i
  · exact .inl (.inl (.inr (mem_orb K _)))
  · exact .inl (.inr (mem_orb K _))
  · exact .inr (mem_orb K _)

theorem dec_all (ok : Ok hy m k K F D c) {w P : Ideal Zb} {q : ℕ} (qp : q.Prime) (wm : w.IsMaximal)
    (hP : P.IsMaximal) (qw : (q : Zb) ∈ w) (qP : (q : Zb) ∈ P) (dw : Dec w ≤ Gal c.N) : Dec P ≤ Gal c.N := by
  intro x hx
  obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot qp wm hP qw qP
  have := dw (mem_Dec_smul.1 hx)
  simpa [mul_assoc] using ok.gN.2 g (Gal_bot g) _ this

theorem Three.two (th : Three c k D A B w q t θ b) :
    Two (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)) ∅ :=
  ⟨w 0, th.wmem 0, w 1, th.wmem 1, th.far, by simp, by simp⟩

theorem Three.dvL (ok : Ok hy m k K F D c) (th : Three c k D A B w q t θ b) {L : Fld} (KL : K ≤ L)
    (LN : L ≤ c.N) : IsSplitPlaceSetAwayFromEll 1 L (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)) where
  max P h := (th.st.wm P h).1
  spl P h := fun g hg => Gal_anti LN ((th.st.wm P h).2.1 hg.1)
  ne P h := one_ne (th.st.wm P h).1
  fin := by
    obtain ⟨B₀, h⟩ := th.st.newPlaces_finite
    exact ⟨B₀, h⟩
  inv P h g hg := th.st.smulMemPlaces P h g (Gal_anti (mh1.maximalReal_mono KL) hg)

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

section up
variable {hy : SingleFactorHypotheses} {n : ℕ} {K E : Fld} [NumberField K] [NumberField E] {π : Cusp K (Fin n)}
  {π' : Cusp E (Fin n)}

theorem isType_baseChange_of_split (hy : SingleFactorHypotheses) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (hP : P.IsMaximal) (lo : loc K P ≤ Gal E) {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) :
    IsDepthZeroSupercuspidalType π' P e ϑ := by
  have kL := mh1.le_of_fieldTower₃ twr
  have hq : GaloisComparison.qq E P = GaloisComparison.qq K P := mh1.residueCard_eq_of_split₂ kL hP lo
  have ie := mh1.inertia_inf_gal_eq_of_decomposition_le kL lo
  have tm : Tm E P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  exact (((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it).1 tm (by rw [hq]; exact it.2.2.1)

theorem temperedSpherical_baseChange_of_type_trivial (hy : SingleFactorHypotheses) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) (hq : GaloisComparison.qq E P ≡ 1 [MOD e])
    (ht : ∀ g ∈ Ine P ⊓ Gal E, ϑ g = 1) : IsTemperedSpherical π' P :=
  (((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it).2 hq ht

theorem upSph (hy : SingleFactorHypotheses) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (h : Sph π P) : Sph π' P :=
  ((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.1 h

theorem dnSph (hy : SingleFactorHypotheses) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (lo : loc K P ≤ Gal E) (h : Sph π' P) : Sph π P :=
  (((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 lo).1 h

theorem inDefiniteUnitaryRange_baseChange (hy : SingleFactorHypotheses) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    (rg : Rg π) : Rg π' :=
  (hy.up n K E π π' fd twr u u' bc).2.2.2.2.1 rg

theorem ap_of_baseChange (hy : SingleFactorHypotheses) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {a : ℕ} (h : HasArithmeticProgressionWeights π a) : HasArithmeticProgressionWeights π' a :=
  ((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.1 a).1 h

end up

theorem w0_of (hy : SingleFactorHypotheses) {n : ℕ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (rg : Rg π) (ap : HasArithmeticProgressionWeights π 1) : W0 π := by
  have n0 : 0 < n := by have := rg.one; omega
  exact ((hy.lo n K π ⊥ n0 rg.fd rg.conjSelfDual₂.1).1).2 ⟨rg.conjSelfDual₂, ap⟩

theorem ap_of (hy : SingleFactorHypotheses) {n : ℕ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (fd : Fd K) (n0 : 0 < n)
    (h : W0 π) : HasArithmeticProgressionWeights π 1 :=
  (((hy.lo n K π ⊥ n0 fd h.1.1).1).1 h).2

theorem act_symm {n : ℕ} {K : Fld} [NumberField K] {σ : ℂ ≃+* ℂ} {π π' : Cusp K (Fin n)} (h : Act σ π π') :
    Act σ.symm π' π := fun P hP => ⟨(h P hP).1.symm, fun s => by
  rw [(h P hP).2 ((h P hP).1.2 s), Polynomial.map_map]
  have : (σ.symm.toRingHom.comp σ.toRingHom) = RingHom.id ℂ := by ext x; simp
  rw [this, Polynomial.map_id]⟩

theorem spl_smul {K : Fld} (hK : CM (kp K) K) {g : G} (hg : g ∈ Gal (kp K)) {Q : Ideal Zb}
    (h : Dec Q ≤ Gal K) : Spl K (g • Q) := fun x hx => by
  have := h (mem_Dec_smul.1 hx.1)
  simpa [mul_assoc] using mh1.conj_mem_gal_of_cm_kp hK hg this

theorem inDefiniteUnitaryRangeOdd_of_weightZero (hy : SingleFactorHypotheses) {n : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
    {θ : Ideal Zb → G → ℂˣ} {π : Cusp K (Fin n)} (on : Odd n) (n1 : 1 < n) (fd : Fd K)
    (dT : ∀ P ∈ T, Dec P ≤ Gal K) (h : IsWeightZeroTypedForm T t θ π) : Rg π := by
  have n0 : 0 < n := by omega
  have lo := hy.lo n K π ⊥ n0 fd h.1.1.1
  have ap : HasArithmeticProgressionWeights π 1 := ((lo.1).1 h.1).2
  refine ⟨on, n1, fd, h.1.1, lo.2.1 1 one_pos on ap, fun P hP => ?_⟩
  by_cases o : GreenbergWilesCohomology.Out (kp K) T P
  · exact .inr (h.2.1 P hP o)
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out o
    exact .inl (spl_smul fd.1 hg (dT Q hQ))


theorem isDepthZeroSupercuspidalType_thT (hy : SingleFactorHypotheses) {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π)
    {w : Fin 3 → Ideal Zb} {q s : Fin 3 → ℕ} {θ : Fin 3 → G → ℂˣ} (h : ∀ i, IsDepthZeroSupercuspidalType π (w i) (s i) (θ i))
    {P : Ideal Zb} (hP : P ∈ Orb K (w (ix3 q P))) : IsDepthZeroSupercuspidalType π P (s (ix3 q P)) (thT K w q θ P) := by
  obtain ⟨hg, e⟩ := gsel_mem_and_eq_smul hP
  have := isDepthZeroSupercuspidalType_smul hy rg hg (h (ix3 q P))
  rw [← e] at this
  exact this

abbrev W3 (K : Fld) (w : Fin 3 → Ideal Zb) : Set (Ideal Zb) := ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {w : Fin 3 → Ideal Zb} {q t : Fin 3 → ℕ} {θ : Fin 3 → G → ℂˣ} {b : ℕ}

theorem chainE (ok : Ok hy m k K F D c) (th : Three c k D A B w q t θ b)
    {xa xb : Cusp c.E (Fin m)} {T : Finset (Ideal Zb)}
    (reps : GreenbergWilesCohomology.Reps (kp c.E) T) (hT : ∀ P ∈ T, P ∈ W3 K w) (hT' : ∀ P ∈ W3 K w, ¬ GreenbergWilesCohomology.Out (kp c.E) T P)
    (ia : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xa) (ib : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xb) :
    HasTypedTransfer c.Fp xb (W3 K w) → HasTypedTransfer c.Fp xa (W3 K w) := by
  have big := ok.big
  have hm := ok.pk
  have m0 := hm.pm.pos
  have fdE := ok.fdE
  have KE : K ≤ c.E := mh1.le_of_fieldTower₃ ok.twr
  have dT : ∀ P ∈ T, Dec P ≤ Gal c.E := fun P h => (th.st.wm P (hT P h)).2.1.trans (Gal_anti ok.towerField_le_topField)
  have zt := th.zt; have o := th.ord
  have a0 := zt 0; have a1 := zt 1; have a2 := zt 2
  have ts : {P | ¬ GreenbergWilesCohomology.Out (kp c.E) T P} = W3 K w := Set.ext fun P => ⟨fun h => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
    exact th.st.smulMemPlaces Q (hT Q hQ) g (Gal_anti (mh1.maximalReal_mono KE) hg), hT' P⟩
  have out : ∀ P, P ∉ W3 K w → GreenbergWilesCohomology.Out (kp c.E) T P := fun P h => by
    by_contra o
    exact h (by rw [← ts]; exact o)
  have sur : ∀ i, ∃ P ∈ T, ix3 q P = i := fun i => by
    obtain ⟨Q, hQ, g, hg, e⟩ := mh1.not_out (hT' _ (th.wmem i))
    have h1 : (q i : Zb) ∈ g • Q := by rw [← e]; exact th.qw i
    exact ⟨Q, hQ, ix3_eq_of_mem th.qp th.inj (reps.1 Q hQ) (mh1.nat_mem_smul.1 h1)⟩
  have mem : ∀ P ∈ T, (q (ix3 q P) : Zb) ∈ P := fun P h => by
    obtain ⟨g, -, e⟩ := th.orb (hT P h)
    have h1 : (q (ix3 q P) : Zb) ∈ g • w (ix3 q P) := mh1.nat_mem_smul.2 (th.qw _)
    rw [← e] at h1
    exact h1
  have ty3 : TypePlaceRepresentatives m (m * k) c.E c.Fp T (ix3 q) q t (PrimesUpTo₂ c.Z) := by
    refine ⟨reps, sur, mem, fun i P hP h => (dec_all ok (th.qp i) (th.wm i) hP (th.qw i) h (th.dw i)).trans
      (Gal_anti ok.ExtensionFieldLeN), fun i => ⟨th.qp i, th.tp i, by have := zt i; omega,
      by have := zt i; have := Nat.self_le_factorial m
         have : m.factorial ≤ m.factorial * (m * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
         omega, th.q_mod ok i, th.bq i, not_sz (by have := zt i; omega)⟩, ?_, ?_, ?_⟩
    · rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    · intro p hp h
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hp⟩
      rcases h with h | h
      · show p < c.Z + 1; omega
      · have := ok.ram p hp h; omega
    · intro Ω a b' c' d P hP g hg
      exact Gal_anti (ok.hP Ω a b' c' d) ((th.st.wm P (hT P hP)).2.1 hg.1)
  obtain ⟨Q0, hQ0, -⟩ := sur 0
  have spQ : ∀ P ∈ T, Spl c.E P := fun P h g hg => dT P h hg.1
  have qqT : ∀ P ∈ T, GaloisComparison.qq c.E P = q (ix3 q P) := fun P h =>
    qq_eq_of_dec_le_gal (reps.1 P h) (th.qp _) (mem P h) (dT P h)
  have chain := Classical.choose_spec (hy.cor m c.E hm.pm hm.m2 fdE) T (fun P => t (ix3 q P)) (thT K w q θ) ⊥
    reps ⟨Q0, hQ0⟩ inferInstance (fun P h => ⟨spQ P h, dT P h, th.tp _,
      by show SingleFactorBound hy c.E hm.pm hm.m2 fdE < t (ix3 q P); have := zt (ix3 q P); omega,
      by show SingleFactorBound hy c.E hm.pm hm.m2 fdE < GaloisComparison.qq c.E P; rw [qqT P h]; have := zt (ix3 q P); omega⟩) xa xb ia ib
  have rgI : ∀ {x : Cusp c.E (Fin m)}, IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) x → Rg x := fun h =>
    inDefiniteUnitaryRangeOdd_of_weightZero hy (hm.pm.odd_of_ne_two hm.m2) hm.pm.one_lt fdE dT h
  have fmI : ∀ {x : Cusp c.E (Fin m)}, IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) x → IsTypedIwahoriForm x 1 1 (W3 K w) ∅ :=
    fun {x} h => ⟨rgI h, ap_of hy fdE m0 h.1, fun P hP => by
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P hP)
      exact ⟨t (ix3 q Q), _, th.tp _, by have := zt (ix3 q Q); omega, (th.tp _).ne_one,
        isDepthZeroSupercuspidalType_smul hy (rgI h) hg (h.2.2 Q hQ)⟩,
      fun P hP h1 _ => h.2.1 P hP (out P h1), fun P h => absurd h (Set.notMem_empty _)⟩
  have dvE := th.dvL ok KE ok.towerField_le_topField
  have ovE : IsSplitChainField c.E c.Fp (W3 K w) := ⟨ok.fdP, ok.EF, fun P h g hg => Gal_anti ok.ExtensionFieldLeN ((th.st.wm P h).2.1 hg.1)⟩
  have back : ∀ {u v : Cusp c.E (Fin m)}, (IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) u ∧
      IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) v ∧ ((∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), HasCongruentHeckePolynomials ι u v) ∨
        ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ (⊥ : IntermediateField ℚ ℂ), σ z = z) ∧ Act σ u v)) →
      HasTypedTransfer c.Fp v (W3 K w) → HasTypedTransfer c.Fp u (W3 K w) := by
    rintro u v ⟨iu, iv, ⟨l, hl, ι, cg⟩ | ⟨σ, hσ, hact⟩⟩
    · have := hy.link l m k c.E c.Fp ι T (ix3 q) q t (PrimesUpTo₂ c.Z) (thT K w q θ) u v hm fdE ok.fdP ok.EF ty3 iu iv cg
      rw [ts] at this
      exact this
    · exact hy.act m 1 c.E c.Fp v u (W3 K w) σ.symm dvE th.two ovE (fmI iv) (fmI iu) one_pos (act_symm hact)
  clear ib
  induction chain with
  | refl => exact id
  | tail _ hr ih => exact fun p => ih (back hr p)

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

section
variable {hy : SingleFactorHypotheses} {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {w : Fin 3 → Ideal Zb} {q t : Fin 3 → ℕ} {θ : Fin 3 → G → ℂˣ} {b : ℕ}

theorem sph_of_isMaximal_of_out (ok : Ok hy m k K F D c) {u J : ℕ}
    {π : Cusp K (Fin m)} {x : Cusp c.E (Fin m)} (f : IsTypedIwahoriForm π u 1 (D ∪ W3 K w) ∅)
    (ux : x.Unitary) (bc : IsWeakBaseChangeOf π x)
    (dk : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ J < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ TypeTrivialOverField c.E P e ϑ) {T : Finset (Ideal Zb)}
    (hT' : ∀ P ∈ W3 K w, ¬ GreenbergWilesCohomology.Out (kp c.E) T P) :
    ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp c.E) T P → Sph x P := fun P hP o => by
  have u := f.rg.conjSelfDual₂.1
  by_cases hD : P ∈ D
  · obtain ⟨e, ϑ, -, -, -, it, kl⟩ := dk P hD
    exact (temperedSpherical_baseChange_of_type_trivial hy ok.fd ok.twr u ux bc it (kl.qq le_rfl) (kl.triv le_rfl)).1
  · have hW : P ∉ W3 K w := fun h => hT' P h o
    exact upSph hy ok.fd ok.twr u ux bc (f.sph P hP (fun z => z.elim hD hW) (by simp))

theorem toE (ok : Ok hy m k K F D c) (th : Three c k D A B w q t θ b) {xb : Cusp c.E (Fin m)}
    (uxb : xb.Unitary) (bcb : IsWeakBaseChangeOf B xb) (h : HasTypedTransfer F B (D ∪ W3 K w)) : HasTypedTransfer c.Fp xb (W3 K w) := by
  obtain ⟨AB, xab, sAB, cAB⟩ := h
  have st := th.st
  have fd := ok.fd; have twr := ok.twr; have fdF := ok.fdF; have twF := ok.twF
  have uB := st.fb.rg.conjSelfDual₂.1
  have w0 := th.wmem 0
  have locE : ∀ P ∈ W3 K w, loc K P ≤ Gal c.E := fun P h g hg => Gal_anti ok.towerField_le_topField ((st.wm P h).2.1 hg.1)
  have locP : ∀ P ∈ W3 K w, loc F P ≤ Gal c.Fp := fun P h g hg => Gal_anti ok.ExtensionFieldLeN ((st.wm P h).2.1 hg.1)
  have hne : ∀ P ∈ D ∪ W3 K w, ((1 : ℕ) : Zb) ∉ P := fun P h => one_ne (st.small ok h).1
  obtain ⟨-, -, tyAB⟩ := hy.ty m 1 K F B AB (D ∪ W3 K w) (st.dv ok hne) (st.dg ok hne).2.1 (st.ov ok)
    st.fb.rg st.fb.ap st.fb.ty one_pos xab (fun P s _ => sAB P s) cAB
  obtain ⟨A₁, xa₁, bc₁⟩ := hy.bup m K c.E F c.Fp B xb AB (w 0) fdF (mh1.le_of_fieldTower₃ twr) ok.EF twF uB uxb bcb
    (hy.up m K c.E B xb fd twr uB uxb bcb).2.2.1 xab (cAB _ (.inr w0)).1 (locP _ w0)
  have uAB := xab.1.1
  have uA₁ := xa₁.1.1
  refine ⟨A₁, xa₁, fun P s => ?_, fun P h => ?_⟩
  · by_cases hD : P ∈ D
    · obtain ⟨e, ϑ, -, -, -, it, kl⟩ := st.db P hD
      exact (temperedSpherical_baseChange_of_type_trivial hy fdF twF uAB uA₁ bc₁ (tyAB P (.inl hD) e ϑ it) (kl.qq ok.EF) (kl.triv ok.EF)).1
    · refine upSph hy fdF twF uAB uA₁ bc₁ (sAB P ?_)
      by_cases hW : P ∈ W3 K w
      · exact dnSph hy fd twr uB uxb bcb (locE P hW) s
      · exact st.fb.sph P s.1 (fun z => z.elim hD hW) (by simp)
  · have c9 := ((hy.up m F c.Fp AB A₁ fdF twF uAB uA₁ bc₁).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (locP P h)
    obtain ⟨sc, Y, py⟩ := cAB P (.inr h)
    exact ⟨c9.2.1 sc, Y, (c9.2.2.2.1 Y).1 py⟩

theorem hasTypedTransfer_of_baseChange (ok : Ok hy m k K F D c) (th : Three c k D A B w q t θ b) {xa : Cusp c.E (Fin m)}
    (uxa : xa.Unitary) (bca : IsWeakBaseChangeOf A xa) (h : HasTypedTransfer c.Fp xa (W3 K w)) : HasTypedTransfer F A (D ∪ W3 K w) := by
  obtain ⟨A', xa', sA', cA'⟩ := h
  have st := th.st
  have fd := ok.fd; have twr := ok.twr
  have uA := st.fa.rg.conjSelfDual₂.1
  have xaA : BXa A A' := (hy.dn m K c.E c.Fp A xa A' ok.EF bca
    (hy.up m K c.E A xa fd twr uA uxa bca).2.2.1).1 xa'
  obtain ⟨AF, xF, bcF, sF, cF⟩ := hy.de m 1 K F c.Fp A A' (W3 K w) D (th.dvL ok le_rfl ok.baseField_le_topField) th.two ok.dg.1
    (by rw [Set.union_comm]; exact st.ov ok) st.fa.rg st.fa.ap (by rw [Set.union_comm]; exact st.fa.ty) one_pos
    ok.twF (fun P h g hg => Gal_anti ok.ExtensionFieldLeN ((st.wm P h).2.1 hg.1)) xaA
    (fun P h => ⟨1, one_mem _, by rw [one_smul]; exact cA' P h⟩)
    (fun P h _ => by
      obtain ⟨e, ϑ, -, -, -, it, kl⟩ := st.da P h
      exact sA' P (temperedSpherical_baseChange_of_type_trivial hy fd twr uA uxa bca it (kl.qq le_rfl) (kl.triv le_rfl)).1)
    (fun P s _ => sA' P (upSph hy fd twr uA uxa bca s))
  exact ⟨AF, xF, fun P s => sF P s (sA' P (upSph hy fd twr uA uxa bca s)),
    fun P h => cF P (by rw [Set.union_comm]; exact h)⟩

theorem final (ok : Ok hy m k K F D c) (th : Three c k D A B w q t θ b) :
    HasTypedTransfer F B (D ∪ W3 K w) → HasTypedTransfer F A (D ∪ W3 K w) := by
  intro bx
  have hm := ok.pk; have st := th.st
  have m0 := hm.pm.pos
  have fd := ok.fd; have twr := ok.twr; have fdE := ok.fdE
  have locE : ∀ P ∈ W3 K w, loc K P ≤ Gal c.E := fun P h g hg => Gal_anti ok.towerField_le_topField ((st.wm P h).2.1 hg.1)
  have w0 := th.wmem 0
  have uA := st.fa.rg.conjSelfDual₂.1; have uB := st.fb.rg.conjSelfDual₂.1
  obtain ⟨xa, uxa, bca⟩ := hy.baseChangeSupercuspidal m K c.E A (w 0) m0 fd twr uA (mh1.isSupercuspidalAt_of_depthZeroType hy.lo m0 fd uA (th.tyA 0)) (locE _ w0)
  obtain ⟨xb, uxb, bcb⟩ := hy.baseChangeSupercuspidal m K c.E B (w 0) m0 fd twr uB (mh1.isSupercuspidalAt_of_depthZeroType hy.lo m0 fd uB (th.tyB 0)) (locE _ w0)
  obtain ⟨B0, hB0⟩ := st.newPlaces_finite
  obtain ⟨T, reps, hT, hT'⟩ := mh1.reps_of hy.fl fdE.1.tr.1 (S := W3 K w)
    (fun P h => ⟨(st.wm P h).1, hB0 P h⟩)
  have inDefiniteUnitaryRange₂ := inDefiniteUnitaryRange_baseChange hy fd twr uA uxa bca st.fa.rg
  have rgb := inDefiniteUnitaryRange_baseChange hy fd twr uB uxb bcb st.fb.rg
  have tyE : ∀ {π : Cusp K (Fin m)} {x : Cusp c.E (Fin m)}, Rg π → x.Unitary → IsWeakBaseChangeOf π x →
      (∀ i, IsDepthZeroSupercuspidalType π (w i) (t i) (θ i)) → ∀ P ∈ T, IsDepthZeroSupercuspidalType x P (t (ix3 q P)) (thT K w q θ P) := fun rg ux bc h P hP =>
    isType_baseChange_of_split hy fd twr rg.conjSelfDual₂.1 ux bc (reps.1 P hP) (locE P (hT P hP)) (isDepthZeroSupercuspidalType_thT hy rg h (th.orb (hT P hP)))
  have ia : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xa :=
    ⟨w0_of hy inDefiniteUnitaryRange₂ (ap_of_baseChange hy fd twr uA uxa bca st.fa.ap), sph_of_isMaximal_of_out ok st.fa uxa bca st.da hT',
      tyE st.fa.rg uxa bca th.tyA⟩
  have ib : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xb :=
    ⟨w0_of hy rgb (ap_of_baseChange hy fd twr uB uxb bcb st.fb.ap), sph_of_isMaximal_of_out ok st.fb uxb bcb st.db hT',
      tyE st.fb.rg uxb bcb th.tyB⟩
  exact hasTypedTransfer_of_baseChange ok th uxa bca (chainE ok th reps hT hT' ia ib (toE ok th uxb bcb bx))

end

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b5
open mk2

theorem typeTrivialOverField_smul_conj (hy : SingleFactorHypotheses) {K E N₀ : Fld} [NumberField K] (fd : Fd K)
    (nN : ∀ g : G, ∀ h ∈ Gal N₀, g * h * g⁻¹ ∈ Gal N₀) {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) {e : ℕ} {ϑ : G → ℂˣ} (pe : e.Prime) (it : IsDepthZeroSupercuspidalType π Q e ϑ)
    (hc : AutomorphyLiftingStatement.cyc e ≤ N₀) (hs : ∀ x ∈ Ine Q ⊓ Gal K, x ∈ Gal N₀ → ϑ x = 1) {g : G} (hg : g ∈ Gal (kp K))
    (hloc : loc E (g • Q) = loc K (g • Q) ⊓ Gal N₀) :
    IsDepthZeroSupercuspidalType π (g • Q) e (fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ)) ∧
      TypeTrivialOverField E (g • Q) e (fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ)) := by
  have it' := isDepthZeroSupercuspidalType_smul hy rg hg it
  refine ⟨it', max_smul' g hQ, prime_not_mem (max_smul' g hQ) pe it'.2.1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hloc] at hx; exact Gal_anti hc hx.2
  · have h1 : x ∈ loc E (g • Q) := ⟨Ine_le_Dec _ hx.1, hx.2⟩
    rw [hloc] at h1
    have y1 : g⁻¹ * x * g ∈ Gal N₀ := by simpa using nN g⁻¹ x h1.2
    have y2 : g⁻¹ * x * g ∈ Ine Q := mem_Ine_smul.1 hx.1
    have y3 : g⁻¹ * x * g ∈ Gal K := by simpa using mh1.conj_mem_gal_of_cm_kp fd.1 (inv_mem hg) h1.1.2
    simp only [hs _ ⟨y2, y3⟩ y1, one_zpow]

theorem setup (hy : SingleFactorHypotheses) {m k : ℕ} {K F : Fld} [NumberField K] [NumberField F] {D : Set (Ideal Zb)}
    {πa πb : Cusp K (Fin m)} (pk : Pk m k) (dg : IsDivisionPlaceSet 1 m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P) (ov : IsSplitChainField K F D)
    (fa : IsTypedIwahoriForm πa 1 1 D ∅) (fb : IsTypedIwahoriForm πb 1 1 D ∅) (same : ∃ P ∈ D, HaveTypesOfSameOrder πa πb P) :
    ∃ c : Cx, Ok hy m k K F D c ∧ TwoTypedFormsState c D πa πb ∅ c.Z := by
  have fd := fa.rg.fd
  obtain ⟨B₀, hB₀⟩ := dg.1.fin
  obtain ⟨T, reps, hT, hT'⟩ := mh1.reps_of hy.fl fd.1.tr.1 (S := D) (fun P h => ⟨dg.1.max P h, hB₀ P h⟩)
  have tyc : ∀ {π : Cusp K (Fin m)}, IsTypedIwahoriForm π 1 1 D ∅ → ∀ Q, ∃ (e : ℕ) (ϑ : G → ℂˣ) (N : Fld),
      FiniteDimensional ℚ N ∧ (Q ∈ D → e.Prime ∧ PrimeOrderBound m < e ∧ IsDepthZeroSupercuspidalType π Q e ϑ ∧
        ∀ x ∈ Ine Q ⊓ Gal K, x ∈ Gal N → ϑ x = 1) := by
    intro π f Q
    by_cases h : Q ∈ D
    · obtain ⟨e, ϑ, pe, je, -, it⟩ := f.ty Q h
      obtain ⟨N, fN, hN⟩ := it.1.2.1
      exact ⟨e, ϑ, N, fN, fun _ => ⟨pe, je, it, hN⟩⟩
    · exact ⟨0, 1, ⊥, inferInstance, fun h' => absurd h' h⟩
  choose eA ϑA NA fA hA using tyc fa
  choose eB ϑB NB fB hB using tyc fb
  let Fq : Ideal Zb → Fld := fun Q => NA Q ⊔ NB Q ⊔ AutomorphyLiftingStatement.cyc (eA Q * eB Q)
  have fF : ∀ Q ∈ T, FiniteDimensional ℚ ↥(Fq Q) := fun Q hQ => by
    have a := (hA Q (hT Q hQ)).1.pos; have b := (hB Q (hT Q hQ)).1.pos
    exact AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (fA Q) (fB Q)) (fd_cyc (Nat.mul_pos a b))
  haveI := finiteDimensional_finset_sup₃ T Fq fF
  obtain ⟨N₀, fN₀, hN₀, nN₀⟩ := CharactersWithLocalConditions.exists_normal (T.sup Fq)
  have gN₀ : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN₀ g h hh⟩
  obtain ⟨E, twr, fdE, -, -, hE⟩ := mt2.enlargeN hy.fl fd fd.1.tr.1
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (S := D) (B := B₀)
    (fun P h => ⟨dg.1.max P h, hB₀ P h⟩) (fun _ => N₀) (fun P _ => ⟨fN₀, gN₀⟩) (fun P h g hg => ⟨dg.1.inv P h g hg, rfl⟩)
  haveI nE : NumberField E := mt1.nf fdE
  obtain ⟨twF, fdP, -⟩ := hy.tw K E F fd ov.1 ov.2.1 twr
  haveI nP : NumberField ↥(E ⊔ F) := mt1.nf fdP
  obtain ⟨nR, hR⟩ := AutomorphyLiftingStatement.ram_bound (inferInstance : FiniteDimensional ℚ ↥(E ⊔ F))
  obtain ⟨P0, hP0, s, ϑ1, ϑ2, ps, js, ia, ib⟩ := same
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = m.factorial * (m * k + 1) + 1 + PrimeOrderBound m + 4 * m ^ 2 + k +
      KwC hy m + MvC hy pk + FrobeniusPlaceConstant hy m + SingleFactorBound hy E pk.pm pk.m2 fdE +
      (∑ Q ∈ T, (eA Q + eB Q + GaloisComparison.qq K Q)) + s + nR := ⟨_, rfl⟩
  have hsum : ∀ Q ∈ T, eA Q + eB Q + GaloisComparison.qq K Q ≤ ∑ Q ∈ T, (eA Q + eB Q + GaloisComparison.qq K Q) :=
    fun Q hQ => Finset.single_le_sum (f := fun Q => eA Q + eB Q + GaloisComparison.qq K Q) (fun _ _ => Nat.zero_le _) hQ
  obtain ⟨NK, fNK, hNK⟩ := WeilDeligneTheory.hermite K (PrimesUpTo₂ Z) m.factorial inferInstance
  obtain ⟨NP, fNP, hNP⟩ := WeilDeligneTheory.hermite (E ⊔ F) (PrimesUpTo₂ Z) m.factorial inferInstance
  have c0 : 0 < 4 * m ^ 2 := Nat.mul_pos (by norm_num) (pow_pos pk.pm.pos 2)
  haveI : FiniteDimensional ℚ ↥(NK ⊔ NP ⊔ (E ⊔ F) ⊔ AutomorphyLiftingStatement.cyc (4 * m ^ 2)) :=
    AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fNK fNP) inferInstance) (fd_cyc c0)
  obtain ⟨N, fN, hN, nN⟩ := CharactersWithLocalConditions.exists_normal (NK ⊔ NP ⊔ (E ⊔ F) ⊔ AutomorphyLiftingStatement.cyc (4 * m ^ 2))
  have qle : ∀ P ∈ D, GaloisComparison.qq K P ≤ Z := fun P h => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P h)
    rw [residueCard_smul₂ fd.1 hg Q]; have := hsum Q hQ; omega
  have hloc : ∀ P ∈ D, loc E P = loc K P ⊓ Gal N₀ := fun P h => (hE P h).2
  have kill : ∀ {π : Cusp K (Fin m)}, IsTypedIwahoriForm π 1 1 D ∅ → ∀ (e : Ideal Zb → ℕ) (ϑ : Ideal Zb → G → ℂˣ)
      (NX : Ideal Zb → Fld), (∀ Q ∈ D, (e Q).Prime ∧ PrimeOrderBound m < e Q ∧ IsDepthZeroSupercuspidalType π Q (e Q) (ϑ Q) ∧
        ∀ x ∈ Ine Q ⊓ Gal K, x ∈ Gal (NX Q) → ϑ Q x = 1) → (∀ Q ∈ T, AutomorphyLiftingStatement.cyc (e Q) ≤ N₀ ∧ NX Q ≤ N₀) →
      (∀ Q ∈ T, e Q ≤ Z) → ∀ P ∈ D, ∃ e' ϑ', e'.Prime ∧ PrimeOrderBound m < e' ∧ e' ≤ Z ∧ IsDepthZeroSupercuspidalType π P e' ϑ' ∧ TypeTrivialOverField E P e' ϑ' := by
    intro π f e ϑ NX hX hin hz P hP
    obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P hP)
    obtain ⟨pe, je, it, hs⟩ := hX Q (hT Q hQ)
    obtain ⟨hc, hNX⟩ := hin Q hQ
    obtain ⟨a, b⟩ := typeTrivialOverField_smul_conj hy fd nN₀ f.rg (dg.1.max Q (hT Q hQ)) pe it hc
      (fun x hx hxN => hs x hx (Gal_anti hNX hxN)) hg (hloc _ hP)
    exact ⟨e Q, _, pe, je, hz Q hQ, a, b⟩
  have hram : ∀ p, p.Prime → ¬ UnramIn p (E ⊔ F) → p ≤ Z := fun p hp h => by
    by_contra z; exact h (hR p hp (by omega))
  have norms_le_uniformBound : m.factorial * (m * k + 1) + 1 + PrimeOrderBound m + 4 * m ^ 2 + k +
      KwC hy m + MvC hy pk + FrobeniusPlaceConstant hy m + SingleFactorBound hy E pk.pm pk.m2 fdE ≤ Z := by
    rw [hZ]; omega
  have hsZ : s ≤ Z := by omega
  have inF : ∀ Q ∈ T, Fq Q ≤ N₀ := fun Q hQ => (Finset.le_sup (f := Fq) hQ).trans hN₀
  refine ⟨⟨E, nE, E ⊔ F, nP, N, Z, P0, s⟩, ⟨pk, fd, ov.1, ov.2.1, dg, kD, ov.2.2, twr, fdE, le_sup_left,
    le_sup_right, twF, fdP, fN, ⟨bot_le, fun g _ h hh => nN g h hh⟩,
    (le_sup_right.trans le_sup_left).trans hN, le_sup_right.trans hN,
    fun Ω a b' c' d => (hNK Ω a b' c' d).trans (((le_sup_left.trans le_sup_left).trans le_sup_left).trans hN),
    fun Ω a b' c' d => (hNP Ω a b' c' d).trans (((le_sup_right.trans le_sup_left).trans le_sup_left).trans hN),
    fun P h => ?_, qle, hram, norms_le_uniformBound, hP0, ⟨ps, js, hsZ⟩⟩,
    ⟨by rw [Set.union_empty]; exact fa, by rw [Set.union_empty]; exact fb,
      kill fa eA ϑA NA (fun Q h => (hA Q h)) (fun Q hQ => ⟨(cyc_mono ⟨eB Q, by ring⟩).trans
        (le_sup_right.trans (inF Q hQ)), (le_sup_left.trans le_sup_left).trans (inF Q hQ)⟩)
        (fun Q hQ => by have := hsum Q hQ; omega),
      kill fb eB ϑB NB (fun Q h => (hB Q h)) (fun Q hQ => ⟨(cyc_mono ⟨eA Q, by ring⟩).trans
        (le_sup_right.trans (inF Q hQ)), (le_sup_right.trans le_sup_left).trans (inF Q hQ)⟩)
        (fun Q hQ => by have := hsum Q hQ; omega),
      fun P h => absurd h (Set.notMem_empty _), fun P h => absurd h (Set.notMem_empty _), ⟨ϑ1, ia⟩, ⟨ϑ2, ib⟩,
      fun P h => absurd h (Set.notMem_empty _), fun P h => absurd h (Set.notMem_empty _),
      ⟨∅, fun P h => absurd h (Set.notMem_empty _)⟩, le_rfl⟩⟩
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P h)
  haveI := dg.1.max _ h
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under (g • Q)
  refine ⟨p, hp, ?_, hpP⟩
  have d := ha.prime_dvd_residue_card (K := K) inferInstance (dg.1.max _ h) hp hpP
  have q2 := GaloisComparison.two_le_residueCard₄ (k := K) inferInstance (dg.1.max _ h)
  have := Nat.le_of_dvd (by omega) d
  have := qle _ h
  show p ≤ Z
  omega

end b5
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation

theorem B.core (hUp : K.Up) (hLo : K.Lo) (hFl : K.Fl) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hGt : K.InertialTypeCompatibility)
    (hTy : K.TypeIrreducibleModEll) (hGAL : GaloisRepresentationAtSplitPlace) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hHtw : M.Htw) (hKw : M.Kw) (hCor : PrimeRankTameTypeExistence)
    (hTw : B.Tw) (hBTy : B.TypesTransfer) (hDe : B.TowerDescent₃) (hBUp : B.Up) (hDn : B.Dn) (hAct : B.Act') (hMove : B.Move)
    (hLink : B.Link) (hElt : B.AuxiliaryPlaceExists₂) : B.Core := by
  intro m k K F _ _ πa πb D pk dg kD ov fa fb same hb
  have hy : b5.SingleFactorHypotheses := ⟨hUp, hLo, hFl, hAt, hBc, hGt, hTy, hGAL, hP92, hIrrT, hHtw, hKw, hCor, hTw, hBTy, hDe,
    hBUp, hDn, hAct, hMove, hLink, hElt⟩
  obtain ⟨c, ok, st⟩ := b5.setup hy pk dg kD ov fa fb same
  obtain ⟨A, B, w, q, t, θ, b, th, f, g⟩ := b5.three (F := F) ok st
  have := g (b5.final ok th (f (by rwa [Set.union_empty])))
  rwa [Set.union_empty] at this

end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation
namespace b1b
variable {n : ℕ} {K F L : Fld} [NumberField K] [NumberField F] [NumberField L]

theorem inDefiniteUnitaryRangeOdd_and_ap (hLo : PolarisedDeformation.K.Lo) {π : Cusp K (Fin n)} {A : Cusp L (Fin n)} {u : ℕ} (hKL : K ≤ L) (rg : Rg π)
    (ap : HasArithmeticProgressionWeights π u) (u0 : 0 < u) (fL : Fd L) (conjSelfDual₂ : IsUnitaryConjSelfDual A) (inf : ∀ φ, A.inf (rsC L φ) = π.inf (rsC K φ))
    (sph : ∀ P, Sph π P → ¬ Spl L P → Sph A P) : Rg A ∧ HasArithmeticProgressionWeights A u := by
  have hn : 0 < n := by have := rg.one; omega
  have ap' : HasArithmeticProgressionWeights A u := fun φ => by
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, inf, ap]
  refine ⟨{ odd := rg.odd, one := rg.one, fd := fL, conjSelfDual₂ := conjSelfDual₂,
            ra := (hLo n L A ⊥ hn fL conjSelfDual₂.1).2.1 u u0 rg.odd ap', gd := fun P hP => ?_ }, ap'⟩
  by_cases h : Spl L P
  · exact .inl h
  · exact .inr (sph P ((rg.gd P hP).resolve_left fun z => h (ke.spl_mono rg.fd fL hKL z)) h)

theorem aux_R (hGAL : GaloisRepresentationAtSplitPlace) {π : Cusp K (Fin n)} {P Q : Ideal Zb} (rg : Rg π) (hP : P.IsMaximal) (hs : Spl K Q)
    (hc : IsSupercuspidalAt₂ π Q) : ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)), (l : Zb) ∉ P ∧ (l : Zb) ∉ Q ∧
      IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧ Cmp π ι R := by
  obtain ⟨l, hl, n1, n2, hsplit⟩ := mh2.ex_l2 K P Q hP hc.1
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have ell : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl K Q := fun Q hQ h g hg => hsplit Q hQ h hg.1
  obtain ⟨R, ha, ss, cmp⟩ := hGAL l n K ι π Q rg (.inr ell) hs hc n2
  exact ⟨l, inferInstance, ι, R, n1, n2, ha, ss, cmp⟩

theorem sph_dn (hGAL : GaloisRepresentationAtSplitPlace) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) {π : Cusp K (Fin n)} {A : Cusp F (Fin n)}
    {A' : Cusp L (Fin n)} {P Q : Ideal Zb} (rg : Rg π) (rA : Rg A) (bc : IsWeakBaseChangeOf π A) (tw : FieldTower₃ F L) (u' : A'.Unitary)
    (bA : IsWeakBaseChangeOf A A') (hs : Spl K Q) (hsF : Spl F Q) (hc : IsSupercuspidalAt₂ π Q) (hcA : IsSupercuspidalAt₂ A Q) (far : Far P Q) (s : Sph π P)
    (s' : Sph A' P) : Sph A P := by
  have hn : 0 < n := by have := rg.one; omega
  obtain ⟨hP, -⟩ := id s
  obtain ⟨l, _, ι, R, nP, nQ, ha, ss, cmp⟩ := aux_R hGAL rg hP hs hc
  have aA := ((hAt l n K ι π (hf n) R hn rg.conjSelfDual₂.1 ha).1 F A bc.1).1 bc
  have ssF := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l K F (gen R) rA.fd.1.fd bc.1 (hu.hom_gen ha.1.1) ss
  have unr : Unram K P R := (((cmp.2 P hP ⟨Q, hs, hc, nQ, far⟩).1 nP).1 s).1
  exact (hGt l n F ι A R P Q rA aA hsF hcA nQ far ssF hP nP).2 L A' tw u' bA s'
    fun g hg => unr g ⟨hg.1, Gal_anti bc.1 hg.2⟩

theorem exists_galois_inertialType_of_type (hGAL : GaloisRepresentationAtSplitPlace) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) {π : Cusp K (Fin n)} {A : Cusp F (Fin n)}
    {P Q : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (rg : Rg π) (rA : Rg A) (bc : IsWeakBaseChangeOf π A) (hs : Spl K Q) (hc : IsSupercuspidalAt₂ π Q)
    (far : Far P Q) (hP : P.IsMaximal) (s : loc K P ≤ Gal F) (t : IsDepthZeroSupercuspidalType π P e ϑ) :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)), (l : Zb) ∉ P ∧ (l : Zb) ∉ Q ∧
      IsAttachedIntegerExponent A ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) ∧ Tm F P e ϑ ∧ e.Coprime (GaloisComparison.qq F P) ∧
      orderOf (GaloisComparison.qq F P : ZMod e) = n ∧ InT ι F P R (charPowerOrbit n (GaloisComparison.qq F P) ϑ) := by
  have hn : 0 < n := by have := rg.one; omega
  obtain ⟨l, _, ι, R, nP, nQ, ha, ss, cmp⟩ := aux_R hGAL rg hP hs hc
  have aA := ((hAt l n K ι π (hf n) R hn rg.conjSelfDual₂.1 ha).1 F A bc.1).1 bc
  have ssF := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l K F (gen R) rA.fd.1.fd bc.1 (hu.hom_gen ha.1.1) ss
  have i := ((hGt l n K ι π R P Q rg ha hs hc nQ far ss hP nP).1 _ t.2.2.2).1
  refine ⟨l, inferInstance, ι, R, nP, nQ, aA, ssF, ?_⟩
  rw [mh1.residueCard_eq_of_split₂ bc.1 hP s]
  refine ⟨?_, t.2.1, t.2.2.1, ?_⟩
  · unfold Tm; rw [mh1.inertia_inf_gal_eq_of_decomposition_le bc.1 s]; exact t.1
  · unfold InT; rw [mh1.inertia_inf_gal_eq_of_decomposition_le bc.1 s]; exact i

theorem supercuspidalType_of_potentiallyPrincipalSeries (hGAL : GaloisRepresentationAtSplitPlace) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) {π : Cusp K (Fin n)} {A : Cusp F (Fin n)}
    {P Q : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} {Y} (rg : Rg π) (rA : Rg A) (bc : IsWeakBaseChangeOf π A) (hs : Spl K Q) (hsF : Spl F Q)
    (hc : IsSupercuspidalAt₂ π Q) (hcA : IsSupercuspidalAt₂ A Q) (far : Far P Q) (hP : P.IsMaximal) (s : loc K P ≤ Gal F) (t : IsDepthZeroSupercuspidalType π P e ϑ)
    (pot : IsPotentiallyPrincipalSeries A P Y) : IsDepthZeroSupercuspidalType A P e ϑ := by
  obtain ⟨l, _, ι, R, nP, nQ, aA, ssF, a, b, c, d⟩ := exists_galois_inertialType_of_type hGAL hAt hGt rg rA bc hs hc far hP s t
  exact ⟨a, b, c, ((hGt l n F ι A R P Q rA aA hsF hcA nQ far ssF hP nP).1 Y pot).2 _ d⟩

theorem supercuspidalType_of_sph_baseChange (hGAL : GaloisRepresentationAtSplitPlace) (hAt : PolarisedDeformation.K.At) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hPot : B.PotentiallySphericalType) {π : Cusp K (Fin n)} {A : Cusp F (Fin n)}
    {A' : Cusp L (Fin n)} {P Q : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (rg : Rg π) (rA : Rg A) (bc : IsWeakBaseChangeOf π A) (hs : Spl K Q)
    (hsF : Spl F Q) (hc : IsSupercuspidalAt₂ π Q) (hcA : IsSupercuspidalAt₂ A Q) (far : Far P Q) (hP : P.IsMaximal) (s : loc K P ≤ Gal F)
    (spF : Spl F P) (ep : e.Prime) (t : IsDepthZeroSupercuspidalType π P e ϑ) (tw : FieldTower₃ F L) (u' : A'.Unitary) (bA : IsWeakBaseChangeOf A A')
    (sph : Sph A' P) : IsDepthZeroSupercuspidalType A P e ϑ := by
  obtain ⟨l, _, ι, R, nP, nQ, aA, ssF, a, b, c, d⟩ := exists_galois_inertialType_of_type hGAL hAt hGt rg rA bc hs hc far hP s t
  exact hPot l n e F L ι A A' R P Q ϑ rA aA ssF hsF hcA nQ far hP nP spF ep a b c d tw u' bA sph

end b1b

theorem B.ty (hGAL : GaloisRepresentationAtSplitPlace) (hAt : K.At) (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) : B.TypesTransfer := by
  intro n u K F _ _ π A D hD two ov rg ap ty u0 bx sph hpl
  obtain ⟨fF, KF, spF⟩ := ov
  obtain ⟨conjSelfDual₂, bc, inf⟩ := bx
  have hn : 0 < n := by have := rg.one; omega
  obtain ⟨rA, aA⟩ := b1b.inDefiniteUnitaryRangeOdd_and_ap hLo KF rg ap u0 fF conjSelfDual₂ inf fun P s h => sph P s h
  refine ⟨rA, aA, fun P hP e ϑ t => ?_⟩
  have hPm := hD.max P hP
  obtain ⟨Q, hQ, -, far⟩ := mh1.two_far two hPm
  obtain ⟨e', ϑ', -, -, -, tQ⟩ := ty Q hQ
  obtain ⟨Y, pY⟩ := (hpl P hP).2
  exact b1b.supercuspidalType_of_potentiallyPrincipalSeries hGAL hAt hGt rg rA bc (hD.spl Q hQ) (ke.spl_mono rg.fd fF KF (hD.spl Q hQ))
    (mh2.isSupercuspidalAt_of_depthZeroType₂ hLo hn rg.fd rg.conjSelfDual₂.1 tQ) (hpl Q hQ).1 far hPm (spF P hP) t pY

end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation
namespace b1b

theorem exists_attached_form_in_range_of_tower {l n : ℕ} [Fact l.Prime] (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hDe : PolarisedDeformation.K.DescentAlongOneStep) (hGt : PolarisedDeformation.K.InertialTypeCompatibility)
    {K F L : Fld} [NumberField K] [NumberField L] {ι : Ql l ≃+* ℂ} {A' : Cusp L (Fin n)} {r : Rep n (Ol l)}
    {T : Set (Ideal Zb)} {Q : Ideal Zb} (fK : Fd K) (hKF : K ≤ F) (hn : 0 < n) (ha' : IsAttachedIntegerExponent A' ι (hf n) r)
    (rg' : Rg A') (rep : IsRep (Gal K) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (pol : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp K) K (eps l) (gen r)) (irr : Irr (loc K Q) (gen r)) (hloc : loc K Q ≤ Gal L)
    (hQ : Q ∈ T) (hT : ∀ P' ∈ T, Spl F P' ∧ IsSupercuspidalAt₂ A' P' ∧ (l : Zb) ∉ P')
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl F P)
    (gd : ∀ P : Ideal Zb, P.IsMaximal → ¬ Spl F P → Sph A' P ∧ Unram K P r ∧ (l : Zb) ∉ P ∧ ∃ P' ∈ T, Far P P')
    {K₂ : Fld} (hTw : FieldTower₃ K₂ L) : ∀ _ : NumberField K₂, FieldTower₃ F K₂ →
      ∃ A : Cusp K₂ (Fin n), Rg A ∧ IsAttachedIntegerExponent A ι (hf n) r := by
  induction hTw using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ => ⟨A', rg', ha'⟩
  | head hs hrest ih =>
    rename_i K₂ K₃
    intro _ tw₂
    obtain ⟨d, s⟩ := hs
    have : NumberField K₃ := PolarisedDeformation.hu.nf s.2.1
    have tw₃ : FieldTower₃ F K₃ := tw₂.tail ⟨d, s⟩
    obtain ⟨A₃, rg₃, ha₃⟩ := ih inferInstance tw₃
    have fd₂ : Fd K₂ := s.1
    have fd₃ : Fd K₃ := s.2.1
    have le₂ : K ≤ K₂ := hKF.trans (PolarisedDeformation.hu.le_of_fieldTower₂ tw₂)
    have le₃ : K ≤ K₃ := hKF.trans (PolarisedDeformation.hu.le_of_fieldTower₂ tw₃)
    have bcA : IsWeakBaseChangeOf A₃ A' :=
      ((hAt l n K₃ ι A₃ _ r hn rg₃.conjSelfDual₂.1 ha₃).1 L A' (PolarisedDeformation.hu.le_of_fieldTower₂ hrest)).2 ha'
    have UA := hUp n K₃ L A₃ A' fd₃ hrest rg₃.conjSelfDual₂.1 rg'.conjSelfDual₂.1 bcA
    have ss₃ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l K K₃ (gen r) fd₃.1.fd le₃ (hu.hom_gen rep.1) ss
    have sc₃ : ∀ P' ∈ T, Spl K₃ P' ∧ IsSupercuspidalAt₂ A₃ P' := fun P' h =>
      ⟨ke.spl_of_tower tw₃ fd₃ (hT P' h).1, (UA.2.2.2.2.2.2 P').2.2.2.2.2.1 (hT P' h).2.1⟩
    have gd₃ : ∀ P : Ideal Zb, P.IsMaximal → Spl K₂ P ∨ Sph A₃ P := fun P hP => by
      by_cases h : Spl K₂ P
      · exact .inl h
      have nF : ¬ Spl F P := fun z => h (ke.spl_of_tower tw₂ fd₂ z)
      obtain ⟨s1, s2, s3, P', m, far⟩ := gd P hP nF
      exact .inr ((hGt l n K₃ ι A₃ r P P' rg₃ ha₃ (sc₃ P' m).1 (sc₃ P' m).2 (hT P' m).2.2 far ss₃ hP s3).2 L A' hrest
        rg'.conjSelfDual₂.1 bcA s1 fun g hg => s2 g ⟨hg.1, Gal_anti le₃ hg.2⟩)
    obtain ⟨A₂, rg₂, -, ha₂⟩ := hDe l n d ((n - 1) / 2) K₂ K₃ ι A₃ r Q s rg₃
      (.inr fun P hP hl => ke.spl_of_tower tw₂ fd₂ (ell P hP hl)) (PolarisedDeformation.hu.isRep_mono (Gal_anti le₂) rep)
      (PolarisedDeformation.hu.isPolarisedOnTraces_mono fK fd₂ le₂ pol) (PolarisedDeformation.hu.irr_mono (hloc.trans (Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ hrest))) irr) ha₃
      (ke.spl_of_tower tw₂ fd₂ (hT Q hQ).1) (sc₃ Q hQ).2 (hT Q hQ).2.2 gd₃
    exact ⟨A₂, rg₂, ha₂⟩

end b1b

theorem B.de (hGAL : GaloisRepresentationAtSplitPlace) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hDe : K.DescentAlongOneStep) (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll)
    (hPot : B.PotentiallySphericalType) : B.TowerDescent₃ := by
  intro n u K F L _ _ _ π A' D D' hD two hD' ov rg ap ty u0 tw sD bx scD sD' sN
  obtain ⟨fF, KF, spF⟩ := ov
  obtain ⟨csd', bc', inf'⟩ := bx
  have hn : 0 < n := by have := rg.one; omega
  have fd := rg.fd
  obtain ⟨fL, FL⟩ := ke.fieldTower_isUnramifiedCMField_and_le tw fF
  have KL := KF.trans FL
  obtain ⟨rg', -⟩ := b1b.inDefiniteUnitaryRangeOdd_and_ap hLo KL rg ap u0 fL csd' inf' fun P s h => sN P s fun z => h (ke.spl_of_tower tw fL z)
  have scπ : ∀ P ∈ D ∪ D', IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨e, ϑ, -, -, -, t⟩ := ty P h
    exact mh2.isSupercuspidalAt_of_depthZeroType₂ hLo hn fd rg.conjSelfDual₂.1 t
  have splK : ∀ P ∈ D ∪ D', Spl K P := fun P h => h.elim (hD.spl P) (hD'.spl P)
  have gK : ∀ {g : G}, g ∈ Gal (kp F) → g ∈ Gal (kp K) := fun hg => Gal_anti (mh1.maximalReal_mono KF) hg
  obtain ⟨a, ma, b, mb, f, -, -⟩ := two
  obtain ⟨g₁, hg₁, s₁, -⟩ := scD a ma
  obtain ⟨g₂, hg₂, s₂, -⟩ := scD b mb
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q, Q = g₁ • a := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q, Q = g₂ • b := ⟨_, rfl⟩
  rw [← hQ₁] at s₁
  rw [← hQ₂] at s₂
  have m₁ : Q₁ ∈ D := hQ₁ ▸ hD.inv a ma g₁ (gK hg₁)
  have m₂ : Q₂ ∈ D := hQ₂ ▸ hD.inv b mb g₂ (gK hg₂)
  have f₁₂ : Far Q₁ Q₂ := fun p hp x y => f p hp (mh1.nat_mem_smul.1 (hQ₁ ▸ x)) (mh1.nat_mem_smul.1 (hQ₂ ▸ y))
  let T : Set (Ideal Zb) := {Q₁, Q₂}
  have two' : Two T ∅ := ⟨Q₁, by simp [T], Q₂, by simp [T], f₁₂, by simp, by simp⟩
  have TD : ∀ Q ∈ T, Q ∈ D ∧ IsSupercuspidalAt₂ A' Q := fun Q h => by
    rcases h with rfl | rfl
    exacts [⟨m₁, s₁⟩, ⟨m₂, s₂⟩]
  obtain ⟨l, hl, n₁, n₂, hsplit⟩ := mh2.ex_l2 F Q₁ Q₂ (hD.max _ m₁) (hD.max _ m₂)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have ellF : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl F Q := fun Q hQ h g hg => hsplit Q hQ h hg.1
  have ellK : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Spl K Q := fun Q hQ h g hg =>
    Gal_anti KF (hsplit Q hQ h hg.1)
  have nT : ∀ Q ∈ T, (l : Zb) ∉ Q := fun Q h => by
    rcases h with rfl | rfl
    exacts [n₁, n₂]
  obtain ⟨r, ha, ss, cmp⟩ := hGAL l n K ι π Q₁ rg (.inr ellK) (hD.spl _ m₁) (scπ _ (.inl m₁)) n₁
  have ha' : IsAttachedIntegerExponent A' ι (hf n) r := ((hAt l n K ι π _ r hn rg.conjSelfDual₂.1 ha).1 L A' KL).1 bc'
  obtain ⟨e₁, ϑ₁, -, -, -, t₁⟩ := ty Q₁ (.inl m₁)
  have i₁ := ((hGt l n K ι π r Q₁ Q₂ rg ha (hD.spl _ m₂) (scπ _ (.inl m₂)) n₂ f₁₂ ss (hD.max _ m₁) n₁).1 _
    t₁.2.2.2).1
  have irr := (hTy l n e₁ K ι r Q₁ ϑ₁ inferInstance (hD.max _ m₁) (hu.isRep_mono inf_le_right ha.1) t₁.1 t₁.2.1
    t₁.2.2.1 i₁).1
  have hloc : loc K Q₁ ≤ Gal L := fun g hg => sD Q₁ m₁ ⟨hg.1, spF Q₁ (.inl m₁) hg⟩
  have gd : ∀ P : Ideal Zb, P.IsMaximal → ¬ Spl F P → Sph A' P ∧ Unram K P r ∧ (l : Zb) ∉ P ∧ ∃ P' ∈ T, Far P P' := by
    intro P hP nF
    have s := (rg.gd P hP).resolve_left fun z => nF (ke.spl_mono fd fF KF z)
    have nP : (l : Zb) ∉ P := fun m => nF (ellF P hP m)
    obtain ⟨Q, hQ, -, far⟩ := mh1.two_far two' hP
    exact ⟨sN P s nF, (((cmp.2 P hP ⟨Q, hD.spl _ (TD Q hQ).1, scπ _ (.inl (TD Q hQ).1), nT Q hQ, far⟩).1 nP).1 s).1,
      nP, Q, hQ, far⟩
  obtain ⟨A, rA, aA⟩ := b1b.exists_attached_form_in_range_of_tower hAt hUp hDe hGt fd KF hn ha' rg' ha.1 ss (mh2.polE_of_pol_of_odd rg.odd cmp.1) irr hloc
    (T := T) (Q := Q₁) (by simp [T]) (fun P' h => ⟨ke.spl_mono fd fF KF (hD.spl _ (TD P' h).1), (TD P' h).2, nT P' h⟩)
    ellF gd tw inferInstance .refl
  have bA : IsWeakBaseChangeOf A A' := ((hAt l n F ι A _ r hn rA.conjSelfDual₂.1 aA).1 L A' FL).2 ha'
  have bc : IsWeakBaseChangeOf π A := ((hAt l n K ι π _ r hn rg.conjSelfDual₂.1 ha).1 F A KF).2 aA
  have UA := hUp n F L A A' fF tw rA.conjSelfDual₂.1 csd'.1 bA
  have scA : ∀ Q ∈ T, IsSupercuspidalAt₂ A Q := fun Q h => (UA.2.2.2.2.2.2 Q).2.2.2.2.2.1 (TD Q h).2
  have spT : ∀ Q ∈ T, Spl K Q ∧ Spl F Q ∧ IsSupercuspidalAt₂ π Q := fun Q h =>
    ⟨hD.spl _ (TD Q h).1, ke.spl_mono fd fF KF (hD.spl _ (TD Q h).1), scπ _ (.inl (TD Q h).1)⟩
  refine ⟨A, ⟨rA.conjSelfDual₂, bc, fun φ => by rw [← UA.2.2.1 φ, inf' φ]⟩, bA, fun P s s' => ?_, fun P hP => ?_⟩
  · obtain ⟨Q, hQ, -, far⟩ := mh1.two_far two' s.1
    exact b1b.sph_dn hGAL hAt hGt rg rA bc tw csd'.1 bA (spT Q hQ).1 (spT Q hQ).2.1 (spT Q hQ).2.2 (scA Q hQ) far s s'
  have key : ∃ e ϑ, IsDepthZeroSupercuspidalType A P e ϑ := by
    obtain ⟨e, ϑ, ep, -, -, t⟩ := ty P hP
    by_cases hPD : P ∈ D
    · obtain ⟨g, hg, sg, Y, pY⟩ := scD P hPD
      have m : g • P ∈ D := hD.inv P hPD g (gK hg)
      have tg := (hLo n K π P hn fd rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.2.2 g (gK hg) rg.conjSelfDual₂ |>.2.2.2.2.2.2.2 e ϑ t
      have pA := ((UA.2.2.2.2.2.2 (g • P)).2.2.2.2.2.2.2.2 (sD _ m)).2.2.2.1 Y |>.2 pY
      obtain ⟨Q, hQ, -, far⟩ := mh1.two_far two' (hD.max _ m)
      have tA := b1b.supercuspidalType_of_potentiallyPrincipalSeries hGAL hAt hGt rg rA bc (spT Q hQ).1 (spT Q hQ).2.1 (spT Q hQ).2.2 (scA Q hQ) far (hD.max _ m)
        (spF _ (.inl m)) tg pA
      have := (hLo n F A (g • P) hn fF rA.conjSelfDual₂.1).2.2.2.2.2.2.2.2.2.2 g⁻¹ (inv_mem hg) rA.conjSelfDual₂ |>.2.2.2.2.2.2.2 e _ tA
      rw [inv_smul_smul] at this
      exact ⟨_, _, this⟩
    · have hP' : P ∈ D' := hP.resolve_left hPD
      obtain ⟨Q, hQ, -, far⟩ := mh1.two_far two' (hD'.max _ hP')
      exact ⟨e, ϑ, b1b.supercuspidalType_of_sph_baseChange hGAL hAt hGt hPot rg rA bc (spT Q hQ).1 (spT Q hQ).2.1 (spT Q hQ).2.2 (scA Q hQ) far
        (hD'.max _ hP') (spF P hP) (ke.spl_mono fd fF KF (splK P hP)) ep t tw csd'.1 bA (sD' P hP' hPD)⟩
  obtain ⟨e, ϑ, it⟩ := key
  exact ⟨mh2.isSupercuspidalAt_of_depthZeroType₂ hLo hn fF rA.conjSelfDual₂.1 it, _, it.2.2.2⟩

end PolarisedDeformation
end
end
section

namespace PolarisedDeformation
theorem IsobaricInputs.bSeed (I : IsobaricInputs) (g : GaloisRepresentationAtSplitPlace) : B.Seed := B.seed hi.seedIn (da.aiT I.sp) I.baseChangeExists_holds (I.attachedRepresentation_of_galois g) I.up K.ch
  K.sim I.lo I.glob (hi.killI I.sp I.locBC2)
namespace ChainHypotheses
variable (X : ChainHypotheses)
include X
theorem single_factor_potential_holds : B.PotentiallySphericalType := B.potentiallySphericalType_holds X.S.sp X.S.locBC2 flMain X.attachedProperties_of_chain X.S.up X.S.baseChangeSupercuspidalSplit_holds X.S.lo X.gt
  (kg.c1 X.attachedProperties_of_chain X.S.up X.S.baseChangeSupercuspidalSplit_holds (hu.satSp X.S.sp) flMain (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂))
theorem bTy : B.TypesTransfer := B.ty X.g X.attachedProperties_of_chain X.S.lo X.gt
theorem bDe : B.TowerDescent₃ := B.de X.g X.attachedProperties_of_chain X.S.up X.S.lo X.de X.gt K.tyIrr X.single_factor_potential_holds
theorem bUp : B.Up := B.up X.S.baseChangeSupercuspidalSplit_holds X.S.up
theorem bAct (c : UnitaryBaseChange.ClozelU) : B.Act' := B.act' X.g X.attachedProperties_of_chain X.S.up X.S.lo X.S.baseChangeSupercuspidalSplit_holds X.gt X.S.kill flMain
  (B.clz c) X.single_factor_potential_holds X.bTy
theorem bHs : B.HarrisStepSingleFactor := B.hs flMain X.S.baseChangeSupercuspidalSplit_holds X.attachedProperties_of_chain X.S.up X.S.lo X.galoisCompatibilityAwayFromEll₂ X.gt K.sim X.fill X.ind H.shp H.adequate₂
  H.imUp X.uninducing_holds (l1r_of_minimalTaylorWilesSystem X.R.sys1 X.R.rw) X.htw X.bTy X.bDe B.tw
theorem single_factor_transfer_holds : B.Trn := B.single_factor_transfer X.fill K.sim flMain X.inductionIwahoriLevel₂ X.S.lo X.galoisCompatibilityAwayFromEll₂ H.shp X.S.up X.S.baseChangeSupercuspidalSplit_holds X.attachedProperties_of_chain X.gt
  H.imUp X.ind H.adequate₂ X.uninducing_holds TameTaylorWilesSystems.tameGal K.tyIrr B.tw X.bTy X.bDe X.R.g4
  (l2_main X.R.sys2 X.R.rw X.R.flirr X.R.ia)
theorem bMove : B.Move := B.move flMain X.S.kill X.S.up X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.S.lo X.gt K.tyIrr X.htw H.p92
  irrTMain B.tw X.bTy X.bUp B.dn X.bDe X.single_factor_transfer_holds
theorem bLink : B.Link := B.link flMain X.S.kill X.S.up X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.S.lo X.gt K.tyIrr X.galoisCompatibilityAwayFromEll₂ X.htw
  H.p92 irrTMain H.imUp X.R.w2 X.bHs X.bUp B.dn X.bDe X.bTy B.tw
theorem bCore (c : UnitaryBaseChange.ClozelU) : B.Core := B.core X.S.up X.S.lo flMain X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.gt K.tyIrr X.g
  H.p92 irrTMain X.htw X.kw X.R.cor64 B.tw X.bTy X.bDe X.bUp B.dn (X.bAct c) X.bMove X.bLink
  (B.elt ha.cycTot X.R.fontaineLaffailleTame)
theorem bMain (c : UnitaryBaseChange.ClozelU) : B.Main := B.main X.single_factor_transfer_holds X.bHs (X.bCore c) X.bDe B.dn B.tw X.htw H.p92
  irrTMain H.imUp flMain X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.S.up X.S.lo X.gt X.S.kill X.R.cong1 X.R.w2 X.g
end ChainHypotheses
end PolarisedDeformation
end
