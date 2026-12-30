import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.BaseFamily.BaseExists
import Gln.ArtinConjecture.GaloisFields.Algebra.Polynomials.PowerRoots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Filter Polynomial NumberField ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerPolynomialBaseChange
open ArtinSoluble.Main.LayerFamilies (pl)

theorem le_of_G {K K' : DworkFamily.St.Fld} (h : K'.fixingSubgroup ≤ K.fixingSubgroup) : K ≤ K' := by
  have := IntermediateField.fixedField_antitone h
  rwa [InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at this

theorem filter_pow {a : Multiset ℂ} (f : ℕ) (h : (0 : ℂ) ∉ a) : (0 : ℂ) ∉ a.map (· ^ f) := by
  intro hm
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hm
  exact h ((pow_eq_zero_iff'.1 e).1 ▸ hx)

theorem eq_of_ofRoots {a b : Multiset ℂ} (h : ofRoots a = ofRoots b) (ha : (0 : ℂ) ∉ a) (hb : (0 : ℂ) ∉ b) : a = b := by
  refine ArtinSoluble.Main.LayerFamilies.ofRoots_inj h ?_
  rw [← ArtinGaloisProofs.GenericPowerPolynomial.natDegree_ofRoots a fun x hx e => ha (e ▸ hx),
    ← ArtinGaloisProofs.GenericPowerPolynomial.natDegree_ofRoots b fun x hx e => hb (e ▸ hx), h]

theorem sat_tower (hA : ArtinGalois.Fam.BaseChangeTowerProperties) {K K' : DworkFamily.St.Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K]
    (hR : ArtinGalois.Fam.Reach K K') {n n' : ℕ} (hn : 0 < n) (e : n = n') {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G K' n' → ℂ}
    (c : RamanujanSelberg.IsCuspForm φ) (c' : RamanujanSelberg.IsCuspForm φ') (s : ArtinGalois.Aut.Sph φ) (s' : ArtinGalois.Aut.Sph φ')
    (hb : ∀ᶠ w' in cofinite, ∀ w f a, ArtinGalois.Fam.LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w' φ' (a.map (· ^ f)))
    {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} {f : ℕ} {a : Multiset ℂ} (d : ArtinGalois.Fam.LiesOverWithResidueDegree w' w f) (h : ArtinGalois.Fam.SatAt w φ a) :
    ArtinGalois.Fam.SatAt w' φ' (a.map (· ^ f)) := by
  subst e
  obtain ⟨B⟩ := base_ex
  exact (hA B K K' n hn hR φ φ' ⟨c, c', s, s', hb⟩).1 w' w f a d h

theorem ae_pow {π π' : Form} (hx : π.x = 0) (hx' : π'.x = 0) (h : π.IsBC π') :
    ∀ᶠ v in almostAll, ∃ a b, RamanujanSelberg.Sat (pl π.K v) π.f.φ a ∧ RamanujanSelberg.Sat (pl π'.K v) π'.f.φ b ∧
      a.card = π.f.n ∧ b.card = π'.f.n ∧ b = a.map (· ^ (resDeg π'.G v / resDeg π.G v)) := by
  filter_upwards [h.frob, (ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite π.K).eventually π.sph,
    (ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite π'.K).eventually π'.sph] with v ⟨a0, e0, e1⟩ ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨-, ea, ca, za⟩ := euler_satAt hx (ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph ha)
  obtain ⟨-, eb, cb, zb⟩ := euler_satAt hx' (ArtinSoluble.Main.LayerFamilies.satAt π'.f.cusp π'.sph hb)
  have hf : resDeg π'.G v / resDeg π.G v ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (π'.resDeg_ne_zero v)) (resDeg_dvd h.le v))
      (Nat.pos_of_ne_zero (π.resDeg_ne_zero v))).ne'
  refine ⟨a, b, ha, hb, ca, cb, eq_of_ofRoots ?_ zb (filter_pow _ za)⟩
  exact eb.symm.trans (e1.trans (ofRoots_pow_congr (e0.symm.trans ea) hf))

theorem main (hA : ArtinGalois.Fam.BaseChangeTowerProperties) {π π' : Form} [IsTotallyComplex π.K] {v : QPlace}
    (hR : ArtinGalois.Fam.Reach π.K π'.K) (hx : π.x = 0) (hx' : π'.x = 0) (h : π.IsBC π') (hu : π.Unr v) :
    π'.Unr v ∧ ∃ a : Multiset ℂ, π.euler (π.pl v) = ofRoots a ∧
      π'.euler (π'.pl v) = ofRoots (a.map (· ^ (resDeg π'.G v / resDeg π.G v))) := by
  have le : π.K ≤ π'.K := le_of_G h.le
  have hp := ae_pow hx hx' h
  obtain ⟨v0, a0, b0, -, -, ca, cb, e⟩ := exists_inducedPlace hp
  have en : π.f.n = π'.f.n := by rw [← ca, ← cb, e, Multiset.card_map]
  have hb : ∀ᶠ w' in cofinite, ∀ w f a, ArtinGalois.Fam.LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w π.f.φ a →
      RamanujanSelberg.Sat w' π'.f.φ (a.map (· ^ f)) := by
    filter_upwards [eventually_cofinite_of_almostAll (k := π'.K) hp] with w' hw w f a d ha
    obtain ⟨u, rfl⟩ := ArtinSoluble.Main.LayerFamilies.place_surjective₃ w'
    obtain rfl := (ArtinSoluble.Main.LayerFamilies.place_lies_over_iff le).1 d.1
    obtain ⟨a1, b1, h1, h2, -, -, e⟩ := hw u rfl
    have ef : f = resDeg π'.G u / resDeg π.G u :=
      Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm (pl π.K u))
        (d.2.symm.trans (ArtinSoluble.Main.LayerFamilies.ovDeg le u).2)
    obtain ⟨-, x1, -, z1⟩ := euler_satAt hx (ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph h1)
    obtain ⟨-, x, -, z⟩ := euler_satAt hx (ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph ha)
    rwa [ef, eq_of_ofRoots (x.symm.trans x1) z z1, ← e]
  obtain ⟨V, hV, hVu⟩ := hu
  obtain ⟨a, ha⟩ := satAt_of_unr hV hVu
  have hd : ArtinGalois.Fam.LiesOverWithResidueDegree (π'.pl v) (π.pl v) (resDeg π'.G v / resDeg π.G v) := ArtinSoluble.Main.LayerFamilies.ovDeg le v
  have ha' := sat_tower hA hR π.f.pos en π.f.cusp π'.f.cusp π.sph π'.sph hb hd ha
  obtain ⟨-, e1, -, -⟩ := euler_satAt hx ha
  obtain ⟨u', e2, -, -⟩ := euler_satAt hx' ha'
  exact ⟨u', a, e1, e2⟩

end ArtinGaloisProofs.EulerPolynomialBaseChange

theorem ArtinGalois.ZX.unramifiedEulerBaseChangeSatake_holds : ArtinGalois.ZX.UnramifiedEulerBaseChangeSatake := by
  unfold ArtinGalois.ZX.UnramifiedEulerBaseChangeSatake
  intro hA _ p _ ι π π' _ v hR hx hx' _ h hu
  obtain ⟨u', a, e, e'⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.main hA hR hx hx' h hu
  refine ⟨u', fun k _ j r hr => ?_⟩
  have hf : resDeg π'.G v / resDeg π.G v ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (π'.resDeg_ne_zero v)) (resDeg_dvd h.le v))
      (Nat.pos_of_ne_zero (π.resDeg_ne_zero v))).ne'
  have hm : ∀ b : Multiset ℂ, ((ofRoots b).map ι).map j = ofRoots (b.map (j.comp ι)) := fun b => by
    simp [ofRoots, Polynomial.map_multiset_prod, Multiset.map_map]
  rw [Form.H, e, hm] at hr
  rw [Form.H, e', hm, Multiset.map_map]
  refine Eq.trans ?_ (ofRoots_pow_congr hr hf)
  rw [Multiset.map_map]
  simp [Function.comp_def]
