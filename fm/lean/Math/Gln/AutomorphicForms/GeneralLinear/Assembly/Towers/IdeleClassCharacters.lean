import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions
variable {k : Type} [Field k] [NumberField k]

theorem chr_iff {e : Pl k → ℂ} : Chr e ↔ ∃ η, IsChar η ∧ ∀ v, IsUnramifiedWithValueAt η v (e v) := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun ⟨η, h, hv⟩ => ?_⟩
  · obtain ⟨η, h, -, hv⟩ := (adelic_analysis_character_statement k).1 f
    exact ⟨η, h, fun v => by simpa [ch] using (hv v _ (hf v (by simp))).1⟩
  · obtain ⟨c, s⟩ := ideleClassCharacterIsCuspForm_holds k η h
    exact ⟨⟨1, one_pos, _, c⟩, fun v _ => s v _ (hv v)⟩

theorem det_jFin (v : Pl k) (t : (v.adicCompletion k)ˣ) :
    GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G k 1) = IdeleGroup.ofAdicCompletion (𝓞 k) k v t := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, det_fin_one]
  refine Prod.ext (add_zero _) (Subtype.ext (funext fun w => ?_))
  show (1 : w.adicCompletion k) + Pi.single (M := fun w : Pl k => w.adicCompletion k) v (t.val - 1) w = Pi.mulSingle (M := fun w : Pl k => w.adicCompletion k) v t.val w
  by_cases h : w = v
  · subst h; simp
  · simp [h]

theorem s_chr : St_chr := by
  intro k _ _
  have val : ∀ {η : (Ad k)ˣ →* ℂ} {v e}, IsUnramifiedWithValueAt η v e → ∃ z, η z = e := fun {η v e} h => by
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k 1 v).1
    exact ⟨_, (h ϖ 1 hϖ).trans (zpow_one _)⟩
  have one : Chr fun _ : Pl k => 1 := chr_iff.2 ⟨1, ⟨continuous_const, fun z => by simp, fun x => rfl⟩, fun v t j _ => by simp⟩
  have mul : ∀ e e' : Pl k → ℂ, Chr e → Chr e' → Chr (e * e') := fun e e' h h' => by
    obtain ⟨η, a, b⟩ := chr_iff.1 h
    obtain ⟨η', a', b'⟩ := chr_iff.1 h'
    refine chr_iff.2 ⟨η * η', ⟨a.cont.mul a'.cont, fun z => ?_, fun x => ?_⟩, fun v t j hj => ?_⟩
    · rw [MonoidHom.mul_apply, norm_mul, a.abs, a'.abs, one_mul]
    · rw [MonoidHom.mul_apply, a.triv, a'.triv, one_mul]
    · rw [MonoidHom.mul_apply, b v t j hj, b' v t j hj, Pi.mul_apply, mul_zpow]
  refine ⟨one, mul, fun e h => ?_, fun e n h => ?_, fun e h v => ?_, fun e h h1 v => ?_, fun e h => ?_⟩
  · obtain ⟨η, a, b⟩ := chr_iff.1 h
    refine chr_iff.2 ⟨invMonoidHom.comp η, ⟨a.cont.inv₀ fun z => norm_ne_zero_iff.1 (by simp [a.abs]), fun z => ?_, fun x => ?_⟩, fun v t j hj => ?_⟩
    · simp [a.abs]
    · rw [MonoidHom.comp_apply, a.triv, map_one]
    · rw [MonoidHom.comp_apply, b v t j hj]; simp
  · induction n with
    | zero => exact one
    | succ n ih => rw [pow_succ]; exact mul _ _ ih h
  · obtain ⟨η, a, b⟩ := chr_iff.1 h
    obtain ⟨z, hz⟩ := val (b v)
    rw [← hz, a.abs]
  · obtain ⟨η, a, b⟩ := chr_iff.1 h
    obtain ⟨z, hz⟩ := val (b v)
    have := adelic_analysis_weak_approximation k η (eventually_cofinite.1 h1).toFinset a fun w hw => by
      have : e w = 1 := by simpa using hw
      exact this ▸ b w
    rw [← hz, this, MonoidHom.one_apply]
  · obtain ⟨η, a, b⟩ := chr_iff.1 h
    let χ₀ : (Ad k)ˣ →* Circle :=
      { toFun := fun z => ⟨η z, by simpa [Submonoid.unitSphere] using a.abs z⟩
        map_one' := Circle.ext (map_one η)
        map_mul' := fun x y => Circle.ext (map_mul η x y) }
    have hc : Continuous χ₀ := a.cont.subtype_mk _
    let χ : IdeleClassGroup (𝓞 k) k →ₜ* Circle :=
      ⟨QuotientGroup.lift _ χ₀ (by rintro _ ⟨x, rfl⟩; exact Circle.ext (a.triv x)), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hc⟩
    refine ⟨χ, fun v => ?_⟩
    have hv : ∀ ϖ : (v.adicCompletion k)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 k) k v ϖ) : ℂ) = e v := fun ϖ hϖ => by
      rw [← zpow_one (e v), ← b v ϖ 1 hϖ, det_jFin]; rfl
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k 1 v).1
    have ex : ∃ z : ℂ, ∀ ϖ : (v.adicCompletion k)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 k) k v ϖ) : ℂ) = z := ⟨_, hv⟩
    rw [charAt, dif_pos ex, ← ex.choose_spec ϖ hϖ, hv ϖ hϖ]

end GeneralLinearForms.LanglandsGroupStatements
