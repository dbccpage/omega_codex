import Gln.GaussianModel.Corollaries.Bijection
import Gln.GaussianModel.Corollaries.CentralCharacter.Main
import Gln.GaussianModel.Corollaries.FunctionalEquation.Main
import Gln.GaussianModel.Corollaries.Galois.Main
import Gln.GaussianModel.Corollaries.SatoTate.Main

noncomputable section

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory Matrix
open GaussianFoundations.Ideles (Place)

variable {n N k : ℕ}

def toGL : unitaryGroup (Fin n) ℂ →ₜ* GL (Fin n) ℂ :=
  ⟨Unitary.toUnits, Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩⟩

theorem isConj_diagonal (A : unitaryGroup (Fin n) ℂ) {α : Fin n → ℂ} (e : A.1.charpoly.roots = Finset.univ.val.map α) : IsConj (diagonal α) A.1 := by
  obtain ⟨V, x, k⟩ := LanglandsGroupTheory.Forms.exists_diagonal A.2
  rw [k, LanglandsGroupTheory.Forms.roots_conj V.2.1] at e
  obtain ⟨p, same⟩ := LanglandsGroupTheory.Forms.exists_reorder e.symm
  have : V.1 * diagonal x = A.1 * V.1 := by rw [k, mul_assoc, V.2.1, mul_one]
  refine ⟨((isUnit_submatrix_equiv (.refl _) p).2 (toGL V).isUnit).unit, Matrix.ext fun i j => ?_⟩
  rw [mul_diagonal, ← same]
  exact (mul_diagonal ..).symm.trans congr($this i (p j))

theorem isConj_units {A B : GL (Fin n) ℂ} : IsConj A.1 B.1 → IsConj A B := fun ⟨P, e⟩ => ⟨toUnits P, Units.ext e⟩

variable {E : Type} [Field E] [NumberField E] {π : Fin k → CuspFormAnyRank E} {M : Type} [Field M] [NumberField M] [Algebra E M] {v : Place E} {c c' : LGroup π M}
  (r : LGroup π M →ₜ* GL (Fin N) ℂ)

theorem roots_eq (p : ∀ i, (π i).IsSatake v (c.1 i)) (q : ∀ i, (π i).IsSatake v (c'.1 i)) (e : IsConj c.2 c'.2) :
    (r c).1.charpoly.roots = (r c').1.charpoly.roots := by
  choose g h using fun i => isConj_iff.1 (isConj_units (IsConj.trans (.symm (p i)) (q i)))
  obtain ⟨σ, e⟩ := isConj_iff.1 e
  exact roots_of_isConj (((Units.coeHom _).comp r.1).map_isConj (isConj_iff.2 ⟨(g, σ), Prod.ext (funext h) e⟩))

def compactForm : (∀ i, unitaryGroup (Fin (π i).n) ℂ) × Gal(M/E) →ₜ* LGroup π M :=
  ⟨.mk' (fun x => (fun i => toGL (x.1 i), x.2)) fun _ _ => Prod.ext (funext fun _ => map_mul ..) rfl,
    (continuous_pi fun i => toGL.2.comp ((continuous_apply i).comp continuous_fst)).prodMk continuous_snd⟩

theorem IsClass.norm_le (ramanujan : ∀ n, RamanujanBound.Statement.Ramanujan n) (h : IsClass v c) (good : ∀ i, v ∉ (π i).form.S) :
    ∀ z ∈ (r c).1.charpoly.roots, ‖z‖ ≤ 1 := fun z m => by
  obtain ⟨ρ, P, e⟩ := exists_unitary (r.comp compactForm)
  let d i : unitaryGroup (Fin (π i).n) ℂ := ⟨diagonal ((π i).form.α v), mem_unitaryGroup_iff.2 <| by
    simp [star_eq_conjTranspose, Complex.mul_conj', ramanujan _ E v _ _ (π i).form.cusp ((π i).form.satake v (good i))]⟩
  rw [roots_eq r (c' := compactForm (d, c.2)) h.1 (fun _ => .refl _) (.refl _), roots_of_isConj (B := (ρ (d, c.2)).1) ⟨P, by simp [SemiconjBy, e]⟩] at m
  exact ((LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨_, ρ, rfl⟩).norm_eq m).le

theorem factor_roots (A : Matrix (Fin N) (Fin N) ℂ) (s : ℂ) : factor v A.charpoly.roots s = (1 - (v.asIdeal.absNorm : ℂ) ^ (-s) • A).det⁻¹ := by
  rw [← LanglandsGroupTheory.Forms.euler_roots]; exact Multiset.prod_map_inv

variable [IsGalois E M] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} {Λ : Labels K E}
  {φ : Λ.group →ₜ* LGroup π M} (p : IsParameter φ) (forward : Forward E) (h : Equipped L) (a : IsAbsolute K)

include forward h a in
variable (Λ π M) in
theorem exists_parameter : ∃ φ : Λ.group →ₜ* LGroup π M, IsParameter φ := by
  choose ρ c _ using fun i => forward.exists_rep Λ h a (π i)
  obtain ⟨γ, artin⟩ := exists_galois h a Λ M
  refine ⟨compactForm.comp (.prod ⟨.pi fun i => (ρ i).1, continuous_pi fun i => (ρ i).2⟩ γ), fun u i => (ρ i u).2, ?_⟩
  filter_upwards [Λ.eventually_exists, eventually_all.2 c, artin] with v e c artin
  exact ⟨e, fun u fr => ⟨fun i => isConj_diagonal _ ((c i).2 u fr), artin u fr⟩⟩

namespace IsParameter

def rep (i : Fin k) : Rep Λ.group (π i).n := ⟨.mk' (fun u => ⟨_, p.unitary u i⟩) fun _ _ => Subtype.ext (by simp),
  (Units.continuous_val.comp ((continuous_apply i).comp φ.2.fst)).subtype_mk _⟩

include p

theorem exists_rep : ∃ (ρ : Rep Λ.group N) (P : GL (Fin N) ℂ) (α : _), (∀ u, (ρ u).1 = (P * r (φ u) * P⁻¹).1) ∧ Corresponds Λ ρ α ∧
    ∀ᶠ v in cofinite, ∀ c, IsClass v c → (r c).1.charpoly.roots = α v := by
  obtain ⟨σ, P, e⟩ := exists_unitary (r.comp compactForm)
  let ψ : Λ.group →ₜ* (∀ i, unitaryGroup (Fin (π i).n) ℂ) × Gal(M/E) :=
    .prod ⟨.pi fun i => (p.rep i).1, continuous_pi fun i => (p.rep i).2⟩ (.comp (.snd ..) φ)
  replace e u : (σ.comp ψ u).1 = (P * r (φ u) * P⁻¹).1 :=
    (e (ψ u)).trans (congrArg (fun x => (P * r x * P⁻¹).1) (Prod.ext (funext fun _ => Units.ext rfl) rfl))
  obtain ⟨α, c⟩ := exists_corresponds (σ.comp ψ)
  refine ⟨_, P, α, e, c, ?_⟩
  filter_upwards [c, p.frobenius, eventually_isConj_artin (E := E) M] with v ⟨⟨u, fr⟩, roots⟩ ⟨_, cls⟩ conj c h
  rw [roots_eq r h.1 (cls u fr).1 (conj _ _ h.2 (cls u fr).2), ← roots u fr, e]
  exact roots_of_isConj ⟨P, by simp [SemiconjBy]⟩

include forward h a in
theorem theorem51 (converse : Converse E) : Theorem51 φ := fun N r => by
  obtain ⟨ρ, P, α, e, c, roots⟩ := p.exists_rep r
  refine ⟨(converse h c.represents).imp fun l same => ⟨(c.congr same).rank, (roots.and same).mono fun v k => k.2 ▸ k.1⟩, fun l t => ?_⟩
  refine ((c.congr ?_).card_eq_one forward h a).trans
    ⟨(·.of_semiconj P⁻¹ fun u => by simp [SemiconjBy, e, mul_assoc]), (·.of_semiconj P fun u => by simp [SemiconjBy, e])⟩
  filter_upwards [p.frobenius, roots, t.params] with v ⟨⟨u, fr⟩, cls⟩ x y using (x _ (cls u fr)).symm.trans (y _ (cls u fr))

include h in
theorem theorem52 (ramanujan : ∀ n, RamanujanBound.Statement.Ramanujan n) (equations : Equations E) : Theorem52 φ := fun N r S c le cls => by
  obtain ⟨ρ, P, α, e, k, roots⟩ := p.exists_rep r
  replace k : Corresponds Λ ρ fun v => (r (c v)).1.charpoly.roots := k.congr ((roots.and S.eventually_cofinite_notMem).mono fun v x => (x.1 _ (cls v x.2)).symm)
  have good v (out : v ∉ S) := (cls v out).norm_le r ramanujan fun i m => out (le i m)
  have equation := equations h k.represents
  obtain ⟨f, half, pole⟩ := k.half_plane good
  obtain ⟨g, meromorphic, whole, same⟩ := half.continues good equation
  obtain ⟨d, β, μ, q, ξ, near, completed⟩ := equation
  obtain rfl : d = N := near.exists.elim fun v x => by rw [← completed.card_β v, x, card_roots]
  exact ⟨⟨g, ⟨by simpa only [factor_roots] using whole.hasProd, meromorphic, whole.analytic, whole.zeros⟩, by simp only [same, pole, e, fixed_conj]⟩,
    β, μ, q, ξ, near, completed, half.completed good near completed⟩

include forward h a in
theorem theorem53 : Theorem53 φ := fun normal => equidistributed φ fun u t e => funext fun i => by
  have c : Corresponds Λ (p.rep i) (π i).params := p.frobenius.mono fun v k => ⟨k.1, fun u fr =>
    (roots_of_isConj ((k.2 u fr).1 i)).symm.trans (by simpa [CuspFormAnyRank.params] using LanglandsGroupTheory.Forms.roots_conj (V := 1) (by simp) ((π i).form.α v))⟩
  have irreducible := (Corresponds.card_eq_one (l := {π i}) forward h a (c.congr (by simp))).1 rfl
  exact Units.ext (congrArg Subtype.val ((lemma42 Λ (π i) _ c irreducible).1 (normal i) u t e))

end ModelCorollaries.Statement.IsParameter
