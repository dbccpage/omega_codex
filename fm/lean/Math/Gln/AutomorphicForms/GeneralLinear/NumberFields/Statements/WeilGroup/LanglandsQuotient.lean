import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.LocalMaps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.StatementComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.ModelExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Topology Matrix
open GaussianFoundations.Ideles (primeClass atFin)
open Automorphic.Curve (extend)
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Weil2
open GeneralLinearForms.WeilForms (IC heckeCharacterSystem Pre s_hecke)
open GeneralLinearForms.Local (LG CompletionLanglandsSubgroup)
open GeneralLinearForms.GoodFieldModel.WeilGroup₄
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {W : CommonWitness} {F : Candidate} {θ : W.M.Z →ₜ* F.W}

theorem tied (W : CommonWitness) {F : Pre} (w : F.IsWeil) : ∃ θ : W.M.Z →ₜ* F.W, Tied W.M F θ ∧ IsProperMap θ ∧
    ∀ z, θ z = 1 ↔ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), z ∈ (⁅W.L.sub i, W.L.sub i⁆ : Subgroup W.L.Z).topologicalClosure := by
  obtain ⟨a, T, B⟩ := artin W.liftingCondition W.extra
  obtain ⟨θ, s, p, k⟩ := limit _ F (isOk W.liftingCondition T B) w
  refine ⟨θ, ⟨s, k.1, fun z => (congrArg GaussianFoundations.Ideles.pos (k.2 ℚ _ _ (Pre.mem_H_rat _ _))).trans (T.pos z),
    fun E _ _ χ ξ t u => by rw [← T.char E χ ξ t u, ← k.2 E _ _ (T.mem.2 u.2)]; rfl⟩, p, fun z => ⟨fun e E _ _ i => ?_, fun h => w.2 _ fun E _ _ i => ?_⟩⟩
  · have m : z ∈ (WeilGroupArtinMap.pre a).H i := Pre.mem_H.2 fun x => by rw [← k.1, e, map_one]; rfl
    exact ((B.2 E i).ker z).1 ⟨m, by rw [← k.2 E i z m, e, (w.1.1.2 E i).one]⟩
  · obtain ⟨m, e⟩ := ((B.2 E i).ker z).2 (h E i)
    exact ⟨Pre.mem_H.2 fun x => by rw [k.1]; exact Pre.mem_H.1 m x, (k.2 E i z m).trans e⟩

theorem chi_eq {ε : E →+* Qbar} {P : Isobaric E} {φ x} (h : W.toScene.Carries x ε) (t : W.M.Tr φ P.roots) (z) : W.L.χ ε P z = extend φ (x⁻¹ * z * x) := by
  have e : (∃ x, W.toScene.Carries x ε) ∧ ∃ φ, W.M.Tr φ P.roots := ⟨⟨x, h⟩, φ, t⟩
  obtain ⟨d, c⟩ := t.1
  change W.toScene.chi ε P z = _
  rw [GoodField₂.Scene.chi, dite_eq_left e, tr_eq W.extra e.2.choose_spec t, ← MainStatements₂.Group.extend_conj c (GoodField₂.Group.diff e.1.choose_spec h)]
  congr 1
  group

theorem matches_of (T : Tied W.M F.pre θ) (B : F.pre.Basic) (z) : F.Matches W.L z (θ z) := ⟨T.gal z, fun E _ _ i χ π c h => by
  obtain ⟨y, hy⟩ := WeilGroupSeparation.exists_y W.M i
  obtain ⟨ξ, t⟩ := WeilGroupSeparation.tr W.liftingCondition χ
  exact (WeilGroupSeparation.char_extend T hy B t h).trans (chi_eq hy (((W.liftingCondition.rules E).2.2.1.congr _ _ _ t).2 (roots_ae (W.liftingCondition.rules E).1 c)) z).symm⟩

theorem same {L : Langlands} {z w w'} (a : F.Matches L z w) (b : F.Matches L z w') : WeilForms.WeilFormLifts.Same (F := F.pre) w w' :=
  have k : F.gal w' = F.gal w := b.1.trans a.1.symm
  ⟨k, fun E _ _ j h => WeilForms.WeilFormLifts.sep s_hecke fun χ =>
    have ⟨π, c, _⟩ := characters.1 χ
    (b.2 E j χ π c (WeilForms.WeilFormLifts.mem (F := F.pre) k h)).trans (a.2 E j χ π c h).symm⟩

theorem atPrime (T : Tied W.M F.pre θ) (B : F.pre.Basic) (p : Nat.Primes) (e : Qbar →+* PadicAlgCl p) (x : W.M.Z) (hx : ∀ a, W.M.e p (W.M.gal x a) = e a)
    (l : WeilDeligne p →ₜ* F.W) (hl : ∀ g, l g = θ (x⁻¹ * W.M.j p g * x)) : F.AtPrime e l := by
  obtain ⟨m, c⟩ := loc W.liftingCondition T B p e x hx
  refine ⟨fun g a => by rw [hl]; exact (m g).1 a, fun E _ _ i v d k h => .trans (exists_congr fun g => ?_) (c E i v d k h)⟩
  rw [hl]
  exact and_congr_left' (WeilForms.WeilFormLifts.mem_iff (m g) i)

theorem cj {Γ : Type} [_root_.Group Γ] [TopologicalSpace Γ] (j : Γ →ₜ* W.M.Z) (y : W.M.Z) : ∃ l : Γ →ₜ* F.W, ∀ g, l g = θ (y⁻¹ * j g * y) :=
  ⟨⟨MonoidHom.mk' (fun g => θ (y⁻¹ * j g * y)) fun a b => by simp [mul_assoc], by show Continuous fun g => θ (y⁻¹ * j g * y); fun_prop⟩, fun _ => rfl⟩

theorem pos_inf (W : CommonWitness) (w) : W.M.Z.pos (W.P.ι w) = logNorm w := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, h, -⟩ := W.built
  exact h w

theorem shape (W : CommonWitness) : Shape W.L := ⟨fun F w => by
  obtain ⟨θ, T, p, k⟩ := tied W w.pre
  exact ⟨θ, T.onto, p, k, matches_of T w.pre.1.1, fun p _ => atPrime T w.pre.1.1 ⟨p, Fact.out⟩ _ 1 (by simp) _ fun g => by rw [inv_one, one_mul, mul_one]; rfl,
    fun g => (height_eq ..).trans ((T.pos _).trans (pos_inf W g))⟩⟩

theorem exists_conj (c e : Qbar →+* ℂ) : ∃ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ a, c (σ a) = e a := by
  let := c.toAlgebra
  have : IsScalarTower ℚ Qbar ℂ := .of_algebraMap_eq' (Subsingleton.elim ..)
  let f : Qbar →ₐ[ℚ] ℂ := ⟨e, fun a => RingHom.congr_fun (Subsingleton.elim (e.comp (algebraMap ℚ Qbar)) _) a⟩
  exact ⟨f.restrictNormal' Qbar, fun a => f.restrictNormal_commutes Qbar a⟩

theorem law' [Footing] {F : Candidate} (w : F.pre.IsWeil) (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar)
    (c : ∀ σ τ : Gal(N/K), σ * τ = τ * σ) (Q) : F.ArtinLaw K i Q := fun z σ ϖ u o e => by
  obtain ⟨W⟩ := world
  obtain ⟨θ, T, -⟩ := tied W w
  exact law W.liftingCondition T w.1.1 i c Q z σ o ϖ (norm_unif u) e

theorem free [Footing] : Free := by
  obtain ⟨W⟩ := world
  refine ⟨fun E N _ _ _ _ f => ⟨_, induces_iff.2 rfl, fun _ => induces_iff.1⟩, fun E _ _ => product, fun E _ _ => characters, ?_,
    fun F F' w w' => unique _ _ w.pre w'.pre, fun F w => ?_, fun F K N _ _ _ _ _ _ i Q w c => law' w.pre K N i c Q⟩
  · obtain ⟨a, T, B⟩ := artin W.liftingCondition W.extra
    obtain ⟨F, w⟩ := WeilForms.s_quot _ (isOk W.liftingCondition T B)
    exact ⟨ofPre F, isWeil w (law' (F := ofPre F) w)⟩
  obtain ⟨θ, T, -⟩ := tied W w.pre
  refine ⟨fun p _ e => ?_, fun e => ?_⟩
  · obtain ⟨x, hx⟩ := ((W.liftingCondition.rules ℚ).2.2.2 ⟨p, Fact.out⟩).1.all e
    obtain ⟨l, hl⟩ := cj (F := F) (θ := θ) (W.M.j ⟨p, Fact.out⟩) x
    exact ⟨l, atPrime T w.pre.1.1 ⟨p, Fact.out⟩ e x hx l hl⟩
  · obtain ⟨σ, hx⟩ := exists_conj W.c e
    obtain ⟨x, rfl⟩ := W.M.onto σ
    obtain ⟨l, hl⟩ := cj (F := F) (θ := θ) W.P.ι x
    refine ⟨l, fun g => ⟨?_, fun a => ?_⟩⟩
    · refine (height_eq ..).trans (((congrArg F.pre.pos (hl g)).trans ((T.pos _).trans ?_)).trans (pos_inf W g))
      rw [W.M.Z.pos_mul, W.M.Z.pos_mul, W.M.Z.pos_inv]
      ring
    · rw [← hx, ← hx a]
      refine .trans (congrArg _ ((congrArg (fun s : Qbar ≃ₐ[ℚ] Qbar => W.M.gal x (s a)) ((congrArg F.gal (hl g)).trans (T.gal _))).trans ?_)) (W.act g _)
      simp

end GeneralLinearForms.MainStatements₂.Weil2
