import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.DiscLetters
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Main
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TraitCorollary
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.TraitChoice
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientFunctor
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace Dv
open CategoryTheory Sh IsLocalRing
open ArtinSoluble (Iwasawa PComplete MatRep)
open ArtinSoluble.Iwasawa (mapCoeff aug integral)
open CyclicPatchedModules (integ IsLetter)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} (P : Step C 𝔯 n M) (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [PComplete p O] (f : 𝔯.Λ →+* O) [IsLocalHom f]

section
variable {ι₀ ι k : Type} [CommRing k] (m : ℕ) (l : ι₀ → ι) (e e₀ : List ι₀ →₀ k) (ℓ : ι →₀ k)

def wordLetterPowerProduct {𝔄 : Type} [Ring 𝔄] [Algebra A 𝔄] (f : k → A) (v : ι → 𝔄) : 𝔄 := evalWords f (v ∘ l) e * evalWords f (v ∘ l) e₀ * evalLetters f v ℓ ^ m * evalWords f (v ∘ l) e

theorem exists_evp_eq_zz (g : k → A) (z : g 0 = 0) : ∃ Q, ∀ {R 𝔄 : Type} [CommRing R] [Ring 𝔄] [Algebra R 𝔄] (f : A →+* R) (v : ι → 𝔄), evalWords f v Q = wordLetterPowerProduct m l e e₀ ℓ (f ∘ g) v :=
  ⟨letterPowerProduct m ((pmul (e.mapRange g z) (e₀.mapRange g z)).mapDomain (List.map l)) (ℓ.mapRange g z) ((e.mapRange g z).mapDomain (List.map l)),
    fun f v => by simp only [evp_zpol_eq_mul_pow_mul, evp_mapDomain₂, evalPoly_pmul, evp_mapRange, evl_mapRange, wordLetterPowerProduct]⟩

theorem zz_mapRange {𝔄 : Type} [Ring 𝔄] [Algebra A 𝔄] (g : k → A) (z) (v : ι → 𝔄) :
    wordLetterPowerProduct m l (e.mapRange g z) (e₀.mapRange g z) (ℓ.mapRange g z) (RingHom.id A) v = wordLetterPowerProduct m l e e₀ ℓ g v := by simp only [wordLetterPowerProduct, evp_mapRange, evl_mapRange]; rfl
end

theorem on_fits : ∃ 𝔫 : NeatLevel p P.B, ∀ {𝔒 𝔅 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [CharZero 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] [Ring 𝔅] [Algebra (ResidueField 𝔒) 𝔅]
    (𝔡 : Disc C 𝔯 𝔒) (χ a t) (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅), P.Clear ((residue 𝔒).comp 𝔡.f) → P.Inner ((algebraMap 𝔒 (FractionRing 𝔒)).comp 𝔡.f) (algebraMap 𝔒 _) (residue 𝔒) v →
    𝔡.Fits P.y 𝔫 χ a t → IsNilpotent (t.z id (v ∘ org 𝔡.w)) := by
  refine (main P.pos P.wild P.test).imp fun 𝔫 main 𝔒 𝔅 _ _ _ _ _ _ _ 𝔡 χ a t v clear inner fits => ?_
  obtain ⟨𝕄⟩ := exists_tail 𝔒
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible 𝔒
  have ex (c) : ∃ a, residue 𝔒 a = c ∧ (c = 0 → a = 0) := by by_cases h : c = 0 <;> simp [h, residue_surjective c]
  choose s sec z using ex
  obtain ⟨Q, q⟩ := exists_evp_eq_zz (p - 1) t.lift t.e t.e₀ t.ℓ s (z 0 rfl)
  have := P.on_trait 𝔡 clear 𝕄 irr Q (by rw [q MvPowerSeries.C]; exact (main _ P.ok P.tors 𝔒 𝕄 ϖ s 𝔡 χ a t irr sec fits).1) inner _ (exists_org_eq_integral 𝔡.w)
  rwa [q, show residue 𝔒 ∘ s = id from funext sec] at this

variable {k L : Type} [Field k] [Algebra O k] [Field L] [CharZero L] {ρ : MatRep F.G (Fin n) O}

def IsModel (𝔫 : NeatLevel p P.B) (V : Fibre C.S ρ (lastChr (P.at_ f)) k) : Prop := ∃ Z : ZetaOperators V.h F 𝔯.Λ, V.Z = (fun T => (Z T).map (mapCoeff _ f)) ∧
  ∀ (A R : Type) [CommRing A] [CommRing R] (g : w.rings.Λ →+* A) (π : A →+* R) [IsLocalHom π] (j : k →+* R), (∀ a, π (g (w.hom.f a)) = j (algebraMap O k (f a))) →
    C.Faithful g (Fin.init (w.datum P.y).δ) 𝔫 π fun ν => j V.c • (Z ν.T).map fun μ => π (g (integ (mapCoeff _ w.hom.f μ) ν.l))

set_option maxHeartbeats 600000 in
theorem core [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O k] (clear : P.Clear ((algebraMap O k).comp f)) (x : 𝔯.Λ →+* L) (under : RingHom.ker x ≤ RingHom.ker f)
    {Φ} (hΦ : IsForms P w f Φ) {a} (mem : a ∈ C.S.U₀) (ind : ∀ c : ZMod p, C.S.kummerClass a ≠ c • F.σ) (cas : Case (lastChr (P.at_ f)) (C.S.kummerClass a) ((P.at_ x).δ (.last n) a = 1) (xi C.S ρ)) :
    ∃ 𝔫, ∀ V : Fibre C.S ρ _ k, IsModel P w f 𝔫 V → ∀ ℓ : DeepModulusLetter C.S 𝔯.Λ →₀ k, (∀ ν ∈ ℓ.support, ν.Polar (chr P)) → evalLetters id (fun ν => algebraMap O k (theta P f V.μ ν)) ℓ ≠ 0 →
      ∀ (𝔅 : Type) [Ring 𝔅] [Algebra k 𝔅] (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅), P.Inner x x ((algebraMap O k).comp f) v →
        IsNilpotent (wordLetterPowerProduct (p - 1) (org w ∘ Φ.lift) (V.e {ν | IsGood C.S ν.T ρ (lastChr (P.at_ f))}) (V.e {ν | ν.T = C.S}) ℓ id v) := by
  refine (on_fits P).imp fun 𝔫 main V ⟨Z, hZ, faith⟩ ℓ po ne 𝔅 _ _ v inner => by_contra fun no => ?_
  obtain ⟨Q, q⟩ := exists_evp_eq_zz (p - 1) (org w ∘ Φ.lift) (V.e {ν | IsGood C.S ν.T ρ (lastChr (P.at_ f))}) (V.e {ν | ν.T = C.S}) ℓ id rfl
  obtain ⟨𝔒, _, _, _, _, _, g, J, h, v', ker, res, inner, no⟩ := P.exists_trait x _ clear.char clear.disc (fun a m => (congrArg (algebraMap O k) (under m)).trans (map_zero _)) inner
    (z := Q) fun h => no ((congrArg IsNilpotent (q (.id k) v)).mp h)
  choose up e₁ e₂ using exists_polar P w
  let ℓ' := (ℓ.mapDomain up).mapRange J J.map_zero
  have po' : ∀ ν ∈ ℓ'.support, ν.Polar (chr' P w) := fun ν m => by
    classical
    obtain ⟨ν, m', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_mapRange m))
    exact e₂ ν (po ν m')
  have own : ↑ℓ'.support ⊆ Φ.own := hΦ.own ▸ fun ν m => (po' ν m).1
  have unit : evalLetters id (fun ν => J (algebraMap O k (aug O _ (Φ.ap ν V.μ)))) ℓ' ≠ 0 := by
    rw [← RingHom.coe_id, evl_mapRange, RingHom.coe_id, Function.id_comp, evl_mapDomain]
    simpa only [map_evalLetters _ _ J id J fun _ => rfl, Function.comp_def, hΦ.ap, aug_ap, e₁] using (map_ne_zero J).2 ne
  obtain ⟨X, d, cases⟩ := V.exists_disc Φ J ℓ' own unit (cls_kum_of_large C.large mem) C.f1 C.large C.deep cas
  obtain ⟨G, dG, e⟩ := IsDisc.lift (g := g) (Y := X.comp (mapCoeff _ f)) residue_surjective ⟨by simp [d.const, res], by simp [d.origin, res]⟩
  have cl : P.Clear ((residue 𝔒).comp g) := (show (residue 𝔒).comp g = J.comp _ from RingHom.ext res) ▸ clear_map P clear J.injective
  have ent (ν i j) : X (Φ.ap ν (V.Z · i j)) = MvPowerSeries.map (residue 𝔒) (G (integ (mapCoeff _ w.hom.f (Z ν.T i j)) (C.bd _ (chr' P w) ν.l))) := by
    rw [← RingHom.comp_apply _ G, e, RingHom.comp_apply, ← ap_map P w f ν (Z · i j), hΦ.ap, hZ]; rfl
  have := main ⟨w, g, G, dG.const, by simp [dG.origin]⟩ (chr' P w) a (V.table Φ J ℓ' own unit (cls_kum_of_large C.large mem) d) v' cl inner
    ⟨cl.char, rfl, fun b m => congrArg Units.val (cl.glob b m), mem, ind, hΦ.own, po', hΦ.lift, hΦ.D _ _, hΦ.D _ _, hΦ.D _ _,
      ⟨_, faith _ _ G (MvPowerSeries.map (residue 𝔒)) (MvPowerSeries.C.comp J) fun a => (congrArg _ (dG.const a)).trans (by simp [res]), fun ν _ => Matrix.ext fun i j =>
        congrArg (MvPowerSeries.C (J V.c) * ·) (ent ν i j)⟩,
      cases.imp_right (Or.imp_right (And.imp_right fun h => ((RingHom.sub_mem_ker_iff g).1 (ker.ge ((RingHom.sub_mem_ker_iff x).2 ((congrArg Units.val h).trans x.map_one.symm)))).trans g.map_one))⟩
  refine no ((congrArg IsNilpotent ((zz_mapRange (p - 1) Φ.lift _ _ _ J J.map_zero (v' ∘ org w)).trans ?_)).mp this)
  rw [q, Function.comp_id]
  simp only [wordLetterPowerProduct, evl_mapDomain, Function.comp_def, e₁]

end Dv

end ArtinAllFields.EF.BlockStep₂
