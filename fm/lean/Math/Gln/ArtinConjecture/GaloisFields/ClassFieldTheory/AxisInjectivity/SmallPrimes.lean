import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.RestrictionToField
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisReciprocityTransfer
open ArtinGalois.Fam ArtinGalois.Fam.GaloisReciprocityTransfer
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld DecompositionGroupAt)
open ArtinGalois.Data (LieOverSamePlace)

section defs
variable {B : Base} {D : Datum B} (A : F0 D)

def IsSmallPrimeOver (v0 : RamanujanSelberg.Pl D.F) (P : Ideal Zb) : Prop :=
  P.IsMaximal ∧ LieOverSamePlace A.Gv P A.Pv ∧ P.under (𝓞 D.F) = v0.asIdeal

def S0 (v0 : RamanujanSelberg.Pl D.F) : Set (RamanujanSelberg.Pl (compositeField A)) := {w | ∃ P, IsSmallPrimeOver A v0 P ∧ P.under (𝓞 (compositeField A)) = w.asIdeal}
def S1 (v0 : RamanujanSelberg.Pl D.F) : Set (RamanujanSelberg.Pl (compositeField A)) := {w | ∃ P, IsSmallPrimeOver A v0 P ∧ (A.c0 • P).under (𝓞 (compositeField A)) = w.asIdeal}

variable [NumberField (compositeField A)]
def nu (v0 : RamanujanSelberg.Pl D.F) (w : RamanujanSelberg.Pl (compositeField A)) : (w.adicCompletionIntegers (compositeField A))ˣ →* (v0.adicCompletionIntegers D.F)ˣ :=
  if h : ∃ ν, CarriesReciprocity D.F (compositeField A) v0 w ν then h.choose else 1

def chi (v0 : RamanujanSelberg.Pl D.F) (l : (v0.adicCompletionIntegers D.F)ˣ →* Multiplicative ℤ_[B.p]) (w : RamanujanSelberg.Pl (compositeField A)) :
    (w.adicCompletionIntegers (compositeField A))ˣ →* Multiplicative ℤ_[B.p] :=
  if w ∈ S0 A v0 then l.comp (nu A v0 w) else if w ∈ S1 A v0 then (l.comp (nu A v0 w))⁻¹ else 1

theorem carriesReciprocity_nu_of_exists {v0 : RamanujanSelberg.Pl D.F} {w : RamanujanSelberg.Pl (compositeField A)} (h : ∃ ν, CarriesReciprocity D.F (compositeField A) v0 w ν) :
    CarriesReciprocity D.F (compositeField A) v0 w (nu A v0 w) := by
  rw [nu, dif_pos h]; exact h.choose_spec
end defs


section Lemmas₂
variable {K : Type} [Field K] [NumberField K]

theorem unit_of_val (w : HeightOneSpectrum (𝓞 K)) (y : w.adicCompletion K) (hy : Valued.v y = 1) :
    ∃ b : (w.adicCompletionIntegers K)ˣ, (toK w b : w.adicCompletion K) = y := by
  have y0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  have h1 : y ∈ w.adicCompletionIntegers K := (HeightOneSpectrum.mem_adicCompletionIntegers (K := K) (v := w)).2 (le_of_eq hy)
  have h2 : y⁻¹ ∈ w.adicCompletionIntegers K :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (K := K) (v := w)).2 (le_of_eq (by rw [map_inv₀, hy, inv_one]))
  exact ⟨⟨⟨y, h1⟩, ⟨y⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ y0), Subtype.ext (inv_mul_cancel₀ y0)⟩, rfl⟩

theorem val_unit (w : HeightOneSpectrum (𝓞 K)) (b : (w.adicCompletionIntegers K)ˣ) :
    Valued.v (toK w b : w.adicCompletion K) = 1 := by
  have h1 : Valued.v (toK w b : w.adicCompletion K) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers (K := K) (v := w)).1 (b : w.adicCompletionIntegers K).2
  have h2 : Valued.v (toK w b⁻¹ : w.adicCompletion K) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (K := K) (v := w)).1 ((b⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).2
  have e : (toK w b⁻¹ : w.adicCompletion K) = (toK w b : w.adicCompletion K)⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val]
  rw [e, map_inv₀] at h2
  have h0 : Valued.v (toK w b : w.adicCompletion K) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact (toK w b).ne_zero
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)

theorem toK_injective₄ (w : HeightOneSpectrum (𝓞 K)) {b b' : (w.adicCompletionIntegers K)ˣ}
    (h : (toK w b : w.adicCompletion K) = toK w b') : b = b' :=
  Units.ext (Subtype.ext h)
end Lemmas₂

theorem weil_le_gal (k : Fld) (P : Ideal Zb) : WeilDeligneTheory.WW k P ≤ Gal k :=
  (Subgroup.closure_le _).2 fun _ h => h.1

theorem max_smul (c : AbsGaloisRat) (P : Ideal Zb) [hP : P.IsMaximal] : (c • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem coe_smul_algebraicInteger (c : AbsGaloisRat) (z : Zb) : ((c • z : Zb) : Qb) = c (z : Qb) := rfl

theorem smul_smul_inv (c : AbsGaloisRat) (hcc : c * c = 1) (P : Ideal Zb) : c • c • P = P := by
  rw [smul_smul, hcc, one_smul]

theorem inv_fix {F : Fld} (c : AbsGaloisRat) (hcF : ∀ x ∈ F, c x = x) : ∀ x ∈ F, c⁻¹ x = x := fun x hx => by
  have := hcF x hx
  calc c⁻¹ x = c⁻¹ (c x) := by rw [this]
    _ = x := AlgEquiv.symm_apply_apply c x

theorem transp {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {p : ℕ} [Fact p.Prime] (c : AbsGaloisRat) (hcF : ∀ x ∈ F, c x = x)
    {i : Qb →+* (LocalCorrespondence.lf v).Kb} {σ : Qb →+* Ql p} {P : Ideal Zb} {u : (LocalCorrespondence.lf v).W} {g : AbsGaloisRat}
    (ho : RegularReciprocity.St.Over v i) (hs : RegularReciprocity.St.InduceSamePrime i σ P) (hi : RegularReciprocity.St.IsWeilGroupImage i u g) :
    RegularReciprocity.St.Over v (i.comp (c⁻¹ : AbsGaloisRat).toAlgHom.toRingHom) ∧
    RegularReciprocity.St.InduceSamePrime (i.comp (c⁻¹ : AbsGaloisRat).toAlgHom.toRingHom) (σ.comp (c⁻¹ : AbsGaloisRat).toAlgHom.toRingHom) (c • P) ∧
    RegularReciprocity.St.IsWeilGroupImage (i.comp (c⁻¹ : AbsGaloisRat).toAlgHom.toRingHom) u (c * g * c⁻¹) := by
  refine ⟨fun a => ?_, ⟨fun x => ?_, fun z => ?_⟩, fun x => ?_⟩
  · show i (c⁻¹ (a : Qb)) = _
    rw [inv_fix c hcF _ a.2]; exact ho a
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; exact hs.1 _
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; exact hs.2 _
  · show i (c⁻¹ (c (g (c⁻¹ x)))) = u.1.1 (i (c⁻¹ x))
    have e : c⁻¹ (c (g (c⁻¹ x))) = g (c⁻¹ x) := AlgEquiv.symm_apply_apply c _
    rw [e]; exact hi _

theorem core {B : Base} {D : Datum B} (A : F0 D) [NumberField (compositeField A)] (h3 : ArtinMapEqReciprocityAlongEmbedding) (llc : LocalCorrespondence.LLC)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    (hex : ∀ (v : RamanujanSelberg.Pl D.F) (w : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (hP : P.IsMaximal) (hv : P.under (𝓞 D.F) = v.asIdeal)
      (hw : P.under (𝓞 (compositeField A)) = w.asIdeal), DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A) →
      (∃ ν, CarriesReciprocity D.F (compositeField A) v w ν) ∧ ∀ (g : AbsGaloisRat) (hF : g ∈ WeilDeligneTheory.WW D.F P), ∃ hk : g ∈ WeilDeligneTheory.WW (compositeField A) P,
        Valued.v (WeilDeligneTheory.weilReciprocityMap ⟨D.F, inferInstance, v, P, hP, hv⟩ ⟨g, hF⟩ : v.adicCompletion D.F) = 1 →
        Valued.v (WeilDeligneTheory.weilReciprocityMap ⟨compositeField A, inferInstance, w, P, hP, hw⟩ ⟨g, hk⟩ : w.adicCompletion (compositeField A)) = 1)
    (n : ℕ) (θ : Gal (compositeField A) →* Multiplicative ℤ_[B.p])
    (χ : ∀ w : RamanujanSelberg.Pl (compositeField A), (w.adicCompletionIntegers (compositeField A))ˣ →* Multiplicative ℤ_[B.p])
    (hθv : ∀ (w : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (hP : P.IsMaximal) (hw : P.under (𝓞 (compositeField A)) = w.asIdeal)
      (g : AbsGaloisRat) (hW : g ∈ WeilDeligneTheory.WW (compositeField A) P) (hk : g ∈ Gal (compositeField A)) (b : (w.adicCompletionIntegers (compositeField A))ˣ),
      (toK w b : w.adicCompletion (compositeField A)) =
        (WeilDeligneTheory.weilReciprocityMap ⟨compositeField A, inferInstance, w, P, hP, hw⟩ ⟨g, hW⟩ : w.adicCompletion (compositeField A)) →
      θ ⟨g, hk⟩ = χ w b ^ n)
    (v : RamanujanSelberg.Pl D.F) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (σ : Qb →+* Ql B.p) (P : Ideal Zb) [P.IsMaximal] (u : (LocalCorrespondence.lf v).W)
    (g : AbsGaloisRat) (x : (v.adicCompletionIntegers D.F)ˣ)
    (ho : RegularReciprocity.St.Over v i) (hs : RegularReciprocity.St.InduceSamePrime i σ P) (hi : RegularReciprocity.St.IsWeilGroupImage i u g)
    (hx : ((ar (LocalCorrespondence.lf v) u : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K) = (x : v.adicCompletionIntegers D.F))
    (hd : DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (compositeField A)) :
    ∃ (hk : g ∈ Gal (compositeField A)) (b : ((pl (compositeField A) P).adicCompletionIntegers (compositeField A))ˣ),
      (∀ ν, CarriesReciprocity D.F (compositeField A) v (pl (compositeField A) P) ν → ν b = x) ∧ θ ⟨g, hk⟩ = χ (pl (compositeField A) P) b ^ n := by
  obtain ⟨hP', hov, hgW, hrec⟩ := h3 llc D.F v ar ε r hL B.p i σ P u g ho hs hi
  obtain ⟨-, hw⟩ := hex v (pl (compositeField A) P) P hP' hov rfl hd
  obtain ⟨hkW, hval⟩ := hw g hgW
  have hF1 : Valued.v (WeilDeligneTheory.weilReciprocityMap ⟨D.F, inferInstance, v, P, hP', hov⟩ ⟨g, hgW⟩ : v.adicCompletion D.F) = 1 := by
    rw [hrec, hx]; exact val_unit v x
  obtain ⟨b, hb⟩ := unit_of_val _ _ (hval hF1)
  have hk : g ∈ Gal (compositeField A) := weil_le_gal _ _ hkW
  refine ⟨hk, b, fun ν hν => ?_, hθv _ P hP' rfl g hkW hk b hb⟩
  apply toK_injective₄
  rw [hν.2 P hP' hov rfl g hgW hkW b hb, hrec, hx]
  rfl

end ArtinGaloisProofs.GaloisReciprocityTransfer
