import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComponentAverages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.SatoTateVarieties.NumberFields

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds CuspFormAnyRank Forward)
open Subgroup (connectedComponentOfOne)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)

namespace Glue
theorem irr_mono {G H : Type} {d : ℕ} {f : G → Matrix (Fin d) (Fin d) ℂ} {f' : H → Matrix (Fin d) (Fin d) ℂ} (i : ModelCorollaries.Statement.IsIrreducible f) (e : ∀ g, ∃ h, f' h = f g) :
    ModelCorollaries.Statement.IsIrreducible f' := ⟨i.1, fun V s => i.2 V fun g => (e g).elim fun h k => k ▸ s h⟩

variable {K : Type} [Field K] [NumberField K]
theorem lacunary_tw (a : Sys K) (t : ℝ) : Lacunary (ST.tw a t) ↔ Lacunary a := by
  have e v : (ST.tw a t v).sum = 0 ↔ (a v).sum = 0 := by rw [ST.tw, Multiset.sum_map_mul_left (f := fun x => x)]; simp
  simp only [Lacunary, e]

theorem algebraic {a : Sys K} (h : ST.OfVarietyAt a) : ∀ᶠ v in cofinite, ∀ z ∈ a v, IsAlgebraic ℚ z := by
  obtain ⟨d, c, S, α, j, s, x, l, rfl⟩ := h
  refine x.mono fun v ⟨size, count⟩ => ST.Var.algebraic_div (GaussianFoundations.Ideles.one_lt_pnorm v) size (fun m => ?_) l
  let _ := Ideal.Quotient.field v.asIdeal
  obtain ⟨p, _⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have := Fact.mk (CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p)
  refine ⟨_, count (FiniteField.Extension (𝓞 K ⧸ v.asIdeal) p (m + 1)) ((algebraMap (𝓞 K ⧸ v.asIdeal) _).comp (Ideal.Quotient.mk _)) _ ?_
    (FiniteField.natCard_extension ..)⟩
  rw [RingHom.ker_comp_of_injective _ (algebraMap (𝓞 K ⧸ v.asIdeal) _).injective, Ideal.mk_ker]

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)
  (h : LanglandsGroupTheory.Equipped L) (ab : LanglandsGroupTheory.IsAbsolute N) (fw : Forward K) (wa : ∀ a : Sys K, LanglandsGroupTheory.Represents Θ a ↔ IsWeaklyAutomorphic a)
include h ab fw

theorem cusp_iff (cv : ModelCorollaries.Statement.Converse K) {d : ℕ} {ρ : Rep Λ.group d} {a : Sys K} (c : Corresponds Λ ρ a) : (∃ π : CuspFormAnyRank K, π.params =ᶠ[cofinite] a) ↔ Irr ρ := by
  refine ⟨fun ⟨π, e⟩ => (Corresponds.card_eq_one (l := {π}) fw h ab (c.congr (e.mono fun v e => by simp [e]))).1 rfl, fun i => ?_⟩
  obtain ⟨l, e⟩ := cv h c.represents
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (((c.congr e).card_eq_one fw h ab).2 i)
  exact ⟨π, e.mono fun v e => by simp [e]⟩

include wa in
theorem normal {a : Sys K} {n : ℕ} (na : Normal a) (hn : ∀ᶠ v in cofinite, (a v).card = n) : ∃ σ : Rep Λ.group n, ST.NoFlow Λ σ ∧ Corresponds Λ σ a := by
  suffices k : ∃ (d : ℕ) (σ : Rep Λ.group d), ST.NoFlow Λ σ ∧ Corresponds Λ σ a by
    obtain ⟨d, σ, k⟩ := k
    have : Infinite (Pl K) := (GeneralLinearForms.Main.Top.numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, x, y⟩ := (k.2.card.and hn).exists
    obtain rfl := x.symm.trans y
    exact ⟨σ, k⟩
  obtain ⟨π, e, k⟩ | ⟨w, alg⟩ := na
  · obtain ⟨ρ, c, i⟩ := fw.exists_rep Λ h ab π
    obtain k | k := k
    · exact ⟨_, ρ, (ModelCorollaries.Statement.lemma42 Λ π ρ c i).1 k, c.congr e.symm⟩
    · obtain ⟨t, σ, f, c, -, z⟩ := ST.st_norm Λ _ ρ a i (c.congr e.symm)
      exact ⟨_, σ, f, c.congr (.of_forall fun v => by simp [z k, ST.tw])⟩
  · obtain ⟨d, ρ, c⟩ := LFunctionPoles₂.s_rep (Λ := Λ) ab a ((wa a).2 w)
    exact ⟨d, ρ, ST.Var.still (ST.st_two Λ h ab) c alg, c⟩
end Glue
open Glue

theorem free_of (d : ForLabels fun Λ _ => St_data Λ) (K : Type) [Field K] [NumberField K] : Free K := by
  obtain ⟨L, _, _, Θ, h, all⟩ := varietiesAreParameters
  obtain ⟨Z, N, ab⟩ := FiniteCoverTheory.Main.setting.closure Θ
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels h ab i K).1
  have d := d K h ab i Λ fun M _ _ _ _ => ⟨_, (ModelCorollaries.Statement.exists_galois h ab Λ M).choose_spec⟩
  refine ⟨fun J _ f => ?_, fun J _ α ha => ?_⟩
  · choose ρ irr c using fun i => (ST.st_two Λ h ab).2 (f i)
    choose t σ nf c _ z using fun i => ST.st_norm Λ _ _ _ (irr i) (c i)
    exact ⟨t, z, (d J _ _ σ fun i => ⟨nf i, c i⟩).imp fun _ ⟨_, k⟩ => k.1⟩
  · choose n ρ c using fun i => LFunctionPoles₂.s_rep (Λ := Λ) ab (α i) (by obtain ⟨d, c, S, β, j, s, x, l, e⟩ := ha i; rw [e]; exact (all K d c S s).2 β x j l)
    exact ⟨n, (d J n α ρ fun i => ⟨ST.Var.still (ST.st_two Λ h ab) (c i) (algebraic (ha i)), c i⟩).imp fun _ ⟨_, k⟩ => k.1⟩

theorem allRanks_of (s : SettingExists) (m : St_mult) (l : ∀ (K : Type) [Field K] [NumberField K], LacunaryIffNotLieIrreducible K) (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : AllRanks K := by
  obtain ⟨L, _, _, Θ, Z, N, Λ, h, ab, s⟩ := s t K
  obtain ⟨ι, i⟩ := FiniteCoverTheory.Main.setting.infinite N h
  obtain ⟨R, A, p⟩ := MainTheorems₃.parametric t (MainTheorems₃.potential t)
  refine ⟨fun J _ n α ha => ?_, fun π => ?_⟩
  · choose σ k using fun i => normal Λ h ab (p.covers K).1 ((p.covers K).2.1 L Θ h) (ha i).1 (ha i).2
    obtain ⟨D, φ, laws, sc, ex⟩ := s J n α σ k
    exact ⟨D, laws, ex (m t K h ab i Λ J n α σ D φ sc)⟩
  obtain ⟨ρ, c, irr⟩ := Forward.exists_rep Λ (p.covers K).1 h ab π
  obtain ⟨u, σ, nf, c', sq, -⟩ := ST.st_norm Λ _ ρ _ irr c
  obtain ⟨D, φ, -, sc, -⟩ := s Unit (fun _ => π.n) (fun _ => ST.tw π.params u) (fun _ => σ) fun _ => ⟨nf, c'⟩
  let τ : Rep D.G π.n := ⟨(Pi.evalMonoidHom _ ()).comp D.G.subtype, (continuous_apply ()).comp continuous_subtype_val⟩
  have val w : (τ (φ w)).1 = (σ w).1 := congrArg Subtype.val (sc.val w ())
  have key (E : Type) [Field E] [NumberField E] [Algebra K E] (Λ' : LanglandsGroupTheory.Labels N E) (e : Λ'.group →ₜ* Λ.group) (r : Res Λ Λ' e) :
      (∃ π' : CuspFormAnyRank E, π'.params =ᶠ[cofinite] SatakeSystemBackground.res E π.params) ↔ Irr (σ.comp e) := by
    rw [cusp_iff Λ' h ab (p.covers E).1 (AllFieldCorollaries.converse (p.covers E).2.1) (r _ ρ _ c), irr_iff_mean irr.1, irr_iff_mean irr.1]
    exact iff_of_eq (congrArg (SteinbergRankThree.Full.Input.Mean · 1) (funext fun w => (sq _).symm))
  have iσ : Irr σ := (irr_iff_mean irr.1).2 (by simpa only [sq] using ST.Irr.mean irr)
  rw [← lacunary_tw _ u, ← l K D.G D.g _ τ _ D.equidistributed₂ (irr_mono iσ fun w => ⟨_, val w⟩) (D.roots.mono fun v k => k ())]
  refine ⟨fun k E _ _ _ => ?_, fun k => ?_⟩
  · obtain ⟨Λ', e, r, le⟩ := sc.ext E
    exact (key E Λ' e r).2 (irr_mono k fun y => (le y.2).imp fun w (x : φ (e w) = y) => (val _).symm.trans congr((τ $x).1))
  · obtain ⟨Λ', e, r, eq⟩ := sc.top
    exact irr_mono ((key _ Λ' e r).1 (k _)) fun w => ⟨⟨φ (e w), eq ▸ ⟨w, rfl⟩⟩, val _⟩

end GeneralLinearForms.Link.SatoTateComponents
