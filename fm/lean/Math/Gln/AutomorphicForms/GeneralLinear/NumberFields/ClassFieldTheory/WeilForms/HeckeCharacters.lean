import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.SeparatingCharacter
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.Cuspidal (IsCuspidalSystem Extra)
open GeneralLinearForms.RankinSelbergDefinitions (IsChar IsUnramifiedWithValueAt)
open GeneralLinearForms.Main.Top
namespace Hecke
variable {K : Type} [Field K] [NumberField K]

theorem norm_one_iff {v : Pl K} (x : v.adicCompletion K) : ‖x‖ = 1 ↔ Valued.v x = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.one_le_norm_iff]

theorem prime_eq (v : Pl K) : ∃ ϖ : (v.adicCompletion K)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) ∧ primeClass v = (atFin v ϖ : IC K) := by
  refine ⟨_, ?_, rfl⟩
  rw [Units.val_mk0, ← GaussianFoundations.Ideles.intValuation_uniformiser v, ← IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K)]
  exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _

def up (χ : IC K →ₜ* Circle) : GaussianFoundations.Ideles.Idele K →ₜ* Circle := χ.comp ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
def eta (χ : IC K →ₜ* Circle) : (Ad K)ˣ →* ℂ := Circle.coeHom.comp (up χ).toMonoidHom

theorem eta_apply (χ : IC K →ₜ* Circle) (x : GaussianFoundations.Ideles.Idele K) : eta χ x = χ (x : IC K) := rfl

theorem isChar (χ : IC K →ₜ* Circle) : IsChar (eta χ) := by
  refine ⟨continuous_subtype_val.comp (up χ).continuous, fun z => Circle.norm_coe _, fun x => ?_⟩
  exact congrArg Subtype.val ((congrArg χ ((QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 K) K) _).2 ⟨x, rfl⟩)).trans (map_one χ))

theorem exists_eta {η : (Ad K)ˣ →* ℂ} (a : IsChar η) : ∃ χ, eta χ = η := by
  let χ₀ : (Ad K)ˣ →* Circle :=
    { toFun := fun z => ⟨η z, by simpa [Submonoid.unitSphere] using a.abs z⟩
      map_one' := Circle.ext (map_one η)
      map_mul' := fun x y => Circle.ext (map_mul η x y) }
  have hc : Continuous χ₀ := a.cont.subtype_mk _
  exact ⟨⟨QuotientGroup.lift _ χ₀ (by rintro _ ⟨x, rfl⟩; exact Circle.ext (a.triv x)), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hc⟩, rfl⟩

theorem characterAt_iff (χ : IC K →ₜ* Circle) (v : Pl K) (e : ℂ) : IsUnramifiedWithValueAt (eta χ) v e ↔ Unram χ v ∧ e = χ (primeClass v) := by
  obtain ⟨ϖ, h1, h2⟩ := prime_eq v
  have key : ∀ t : (v.adicCompletion K)ˣ, eta χ (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G K 1)) = χ (atFin v t : IC K) := fun t => by rw [det_jFin]; rfl
  refine ⟨fun h => ⟨fun x hx => Circle.ext ?_, ?_⟩, fun ⟨h, he⟩ t j ht => ?_⟩
  · rw [← key, h x 0 (by simpa using (norm_one_iff _).1 hx)]; simp
  · rw [h2, ← key, h ϖ 1 h1, zpow_one]
  · have := h (t * ϖ ^ (-j)) ((norm_one_iff _).2 (by
      rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, h1, ht, ← WithZero.exp_zsmul, ← WithZero.exp_add]; simp))
    rw [map_mul, map_zpow, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, map_mul, map_zpow, _root_.zpow_neg, mul_inv_eq_one] at this
    rw [key, this, he, h2]
    exact map_zpow Circle.coeHom _ _

theorem unram_ae (χ : IC K →ₜ* Circle) : ∀ᶠ v in cofinite, Unram χ v := by
  obtain ⟨S, r, hr, h⟩ := GaussianFoundations.Ideles.exists_level (up χ)
  filter_upwards [S.eventually_cofinite_notMem] with v hv x hx
  refine h (atFin v x) (fun w => GaussianFoundations.Ideles.inf_atFin x) (fun w => ?_) fun w hw => ?_
  · by_cases e : w = v
    · subst e; rwa [GaussianFoundations.Ideles.fin_self]
    · rw [GaussianFoundations.Ideles.fin_ne e]; simp
  · rw [GaussianFoundations.Ideles.fin_ne (fun e : w = v => hv (e ▸ hw))]; simpa using hr

theorem uniq (χ χ' : IC K →ₜ* Circle) (h : heckeCharacterSystem χ =ᶠ[cofinite] heckeCharacterSystem χ') : χ = χ' := by
  have h1 : ∀ᶠ v in cofinite, IsUnramifiedWithValueAt (eta (χ / χ')) v 1 := by
    filter_upwards [h, unram_ae (χ / χ')] with v a b
    refine (characterAt_iff _ v 1).2 ⟨b, ?_⟩
    have : χ (primeClass v) = χ' (primeClass v) := Circle.ext (by simpa [heckeCharacterSystem, ch] using a)
    show (1 : ℂ) = ((χ (primeClass v) / χ' (primeClass v) : Circle) : ℂ)
    rw [this, div_self', Circle.coe_one]
  have := adelic_analysis_weak_approximation K _ (eventually_cofinite.1 h1).toFinset (isChar (χ / χ')) fun w hw => by simpa using hw
  ext c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  have e : χ x / χ' x = 1 := Circle.ext (DFunLike.congr_fun this x)
  rw [div_eq_one.1 e]

theorem form (χ : IC K →ₜ* Circle) : ∃ f : Form K, ∀ v, Unram χ v → Sat v f.φ (heckeCharacterSystem χ v) := by
  obtain ⟨c, s⟩ := ideleClassCharacterIsCuspForm_holds K _ (isChar χ)
  exact ⟨⟨1, one_pos, _, c⟩, fun v h => s v _ ((characterAt_iff χ v _).2 ⟨h, rfl⟩)⟩

theorem central (f : Form K) : ∃ χ : IC K →ₜ* Circle, ∀ v a, Sat v f.φ a → Unram χ v ∧ a.prod = χ (primeClass v) := by
  obtain ⟨η, h, -, hv⟩ := (adelic_analysis_character_statement K).1 f
  obtain ⟨χ, rfl⟩ := exists_eta h
  exact ⟨χ, fun v a s => (characterAt_iff χ v _).1 (hv v a s).1⟩

end Hecke
open Hecke

theorem s_hecke : St_hecke := by
  refine ⟨sep, fun K _ _ => ⟨fun e => ⟨fun ⟨f, hf⟩ => ?_, fun ⟨χ, h⟩ => ?_⟩, fun χ => ⟨uniq χ, ?_, fun Y v a hY hs => ?_⟩⟩⟩
  · obtain ⟨χ, h⟩ := central f
    refine ⟨χ, hf.mono fun v s => ?_⟩
    have := (h v _ s).2
    simpa [heckeCharacterSystem, ch] using this
  · obtain ⟨f, hf⟩ := form χ
    refine ⟨f, ?_⟩
    filter_upwards [h, unram_ae χ] with v a b
    exact a ▸ hf v b
  · obtain ⟨f, hf⟩ := form χ
    have : ∀ v, Unram χ v → (⟨1, fun _ => f, fun _ => 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters v (heckeCharacterSystem χ v) := fun v h => ⟨fun _ => heckeCharacterSystem χ v, fun _ => hf v h, by simp⟩
    exact ⟨_, ⟨fun _ => rfl, (unram_ae χ).mono this⟩, this⟩
  · choose ξ hξ using fun i => central (Y.f i)
    have ap : ∀ c, (∏ i, ξ i) c = ∏ i, ξ i c := fun c => map_prod (⟨⟨fun ψ : IC K →ₜ* Circle => ψ c, rfl⟩, fun _ _ => rfl⟩ : _ →* Circle) _ _
    have : χ = ∏ i, ξ i := uniq _ _ (hY.2.mono fun w ⟨b, hb, e⟩ => by
      have := congrArg Multiset.prod e
      simp only [hY.1 _, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id', Multiset.prod_sum, fun i => (hξ i w _ (hb i)).2] at this
      simp only [heckeCharacterSystem, ch, Multiset.prod_singleton] at this ⊢
      rw [this, ap]
      exact congrArg _ (map_prod Circle.coeHom _ _).symm)
    obtain ⟨b, hb, -⟩ := hs
    intro x hx
    rw [this, ap]
    exact Finset.prod_eq_one fun i _ => (hξ i v _ (hb i)).1 x hx

end GeneralLinearForms.WeilForms
