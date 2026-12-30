import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.WeilGroup.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Main

open NumberField Filter RamanujanSelberg Topology Matrix
open GaussianFoundations.Ideles (primeClass atFin)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ both adeleMap_both₂ both_self ext_both adeleMap_algebraMap₆ continuous_adeleMap₄)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Weil2
open GeneralLinearForms.WeilForms (IC inc heckeCharacterSystem Pre s_hecke s_ideles)
open GeneralLinearForms.Main.Top
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E]

abbrev Candidate.pre (F : Candidate) : Pre := { W := F.W, gal := F.gal, a := F.artin }
abbrev ofPre (F : Pre) : Candidate := { W := F.W, gal := F.gal, artin := F.a }

theorem both_one : both E (1, 0) = ((1, 0) : Ad E) :=
  Prod.ext (show (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm (mixedEmbedding E 1) = 1 by simp) (by simp [both, GaussianFoundations.Ideles.withArch]; rfl)
theorem induces_iff {f : E →+* N} {A : Ad E →+* Ad N} : Induces f A ↔ A = adeleMap₃ f := by
  refine ⟨fun ⟨c, h, e⟩ => RingHom.ext (ext_both (f := A) (g := adeleMap₃ f) (fun a b => ?_) c (continuous_adeleMap₄ f)), ?_⟩
  · have k {F : Type} [Field F] [NumberField F] (a b : F) : both F (a, b) = both F (1, 0) * algebraMap F (Ad F) a + (1 - both F (1, 0)) * algebraMap F (Ad F) b := by
      rw [← both_self, ← both_self, ← map_one (both F), ← map_sub, ← map_mul, ← map_mul, ← map_add]
      congr 1
      ext <;> simp
    rw [← both_one, ← both_one] at e
    rw [adeleMap_both₂, k a b, k (f a) (f b), map_add, map_mul, map_mul, map_sub, map_one, e, h, h]
  · rintro rfl
    exact ⟨continuous_adeleMap₄ f, adeleMap_algebraMap₆ f, by rw [← both_one, adeleMap_both₂, map_one, map_zero, both_one]⟩

theorem pos_mk (x : (Ad E)ˣ) : GaussianFoundations.Ideles.pos (QuotientGroup.mk x : IC E) = -Real.log (modulus x) := rfl
theorem height_eq (F : Candidate) (w : F.W) : F.height w = F.pre.pos w := by
  rw [Candidate.height, ← pos_mk, QuotientGroup.out_eq']; rfl
theorem product (x : (Ad E)ˣ) : modulus (QuotientGroup.mk x : IdeleClass E).out = modulus x := by
  obtain ⟨a, h⟩ := (WeilForms.Ideles.mk_eq (K := E)).1 (QuotientGroup.out_eq' (QuotientGroup.mk x : IC E)).symm
  have k (y : (Ad E)ˣ) : modulus y = GaussianFoundations.Ideles.inorm y := rfl
  rw [k, k, ← mul_inv_cancel_left x (Quotient.out _), ← h, map_mul, GaussianFoundations.Ideles.inorm_diag, mul_one]

theorem norm_unif {v : Pl E} {ϖ} (h : Unif v ϖ) : ‖ϖ.val‖ = (q v)⁻¹ := by simpa using (((adelic_analysis_basis_statement E).nrm v ϖ.val).2.1 1).1 h

theorem Candidate.IsWeil.pre {F : Candidate} (h : F.IsWeil) : F.pre.IsWeil := by
  refine ⟨⟨⟨h.onto, fun E _ _ i => have a := h.abelian E i; ⟨a.mul, a.proper, a.onto, a.ker, a.move⟩⟩, fun K N _ _ _ _ _ _ i c => (h.law K N i c).mono fun Q l w σ o e => ?_,
    fun E N _ _ _ _ f i y hy w hw => ?_⟩, h.limit⟩
  · obtain ⟨ϖ, u, k⟩ := WeilForms.Hecke.prime_eq (Q.under (𝓞 K))
    exact l w σ ϖ u o (e.trans k)
  · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (F.artin (i.comp f) w)
    exact (congrArg (inc f) hx.symm).trans ((WeilForms.Ideles.inc_mk f x).trans (h.transfer E N f _ i y (induces_iff.2 rfl) hy w hw x hx.symm))

theorem isWeil {F : Candidate} (h : F.pre.IsWeil) (l : ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar),
    (∀ σ τ : Gal(N/K), σ * τ = τ * σ) → ∀ Q, F.ArtinLaw K i Q) : F.IsWeil := by
  refine ⟨h.1.1.1, fun E _ _ i => have a := h.1.1.2 E i; ⟨a.mul, a.proper, a.onto, a.ker, a.conj⟩, fun K N _ _ _ _ _ _ i c => .of_forall (l K N i c),
    fun E N _ _ _ _ f A i y a hy w hw x hx => ?_, h.2⟩
  obtain rfl := induces_iff.1 a
  exact (WeilForms.Ideles.inc_mk f x).symm.trans ((congrArg (inc f) hx.symm).trans (h.1.transfer E N f i y hy w hw))

theorem limit : WeilForms.St_limit :=
  have h7 := WeilForms.s_rules s_ideles
  WeilForms.s_limit s_ideles h7 (WeilForms.s_level s_ideles s_hecke h7 WeilForms.s_cocycle)

theorem unique (F F' : Pre) (w : F.IsWeil) (w' : F'.IsWeil) : ∃ θ : F.W ≃ₜ* F'.W, F.Keeps F' θ := by
  obtain ⟨θ, s, p, k⟩ := limit F F' w.1 w'
  have i : Function.Injective θ := (injective_iff_map_eq_one θ).2 fun z e => w.2 z fun E _ _ i =>
    have m : z ∈ F.H i := Pre.mem_H.2 fun x => by rw [← k.1, e, map_one]; rfl
    ⟨m, by rw [← k.2 E i z m, e, (w'.1.1.2 E i).one]⟩
  let e := MulEquiv.ofBijective θ ⟨i, s⟩
  exact ⟨⟨e, θ.continuous, (e.toEquiv.toHomeomorphOfContinuousClosed θ.continuous p.isClosedMap).continuous_invFun⟩, k⟩

def fm (χ : IC E →ₜ* Circle) (n : ℕ) (g : G E n) : ℂ := χ (QuotientGroup.mk (GeneralLinearGroup.det g))
theorem det_scalarGL_rank_one (z : (Ad E)ˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : G E 1) = z := Units.ext (by simp [blockScalarDiagonal])
theorem scalarGL_det_rank_one (g : G E 1) : blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g := Units.ext (Matrix.ext fun a b => by
  obtain rfl := Subsingleton.elim a 0
  obtain rfl := Subsingleton.elim b 0
  simp [blockScalarDiagonal])
theorem fm_dia_mul (χ : IC E →ₜ* Circle) (z g) : fm χ 1 (blockScalarDiagonal 1 z * g) = χ (QuotientGroup.mk z) * fm χ 1 g := by simp [fm, det_scalarGL_rank_one]
theorem isCuspForm_ideleClassCharacter (χ : IC E →ₜ* Circle) : IsCuspForm (fm χ 1) := (ideleClassCharacterIsCuspForm_holds E _ (WeilForms.Hecke.isChar χ)).1

theorem mem_gen {χ : IC E →ₜ* Circle} {φ ψ : G E 1 → ℂ} (c : IsCuspForm φ) (h : ∀ z g, φ (blockScalarDiagonal 1 z * g) = χ (QuotientGroup.mk z) * φ g) :
    ψ ∈ generated φ ↔ IsCuspForm ψ ∧ ∀ z g, ψ (blockScalarDiagonal 1 z * g) = χ (QuotientGroup.mk z) * ψ g := by
  refine ⟨fun m => ⟨m.1, fun z => m.2.1 z _ (h z)⟩, fun ⟨a, b⟩ => ?_⟩
  have e {φ : G E 1 → ℂ} (h : ∀ z g, φ (blockScalarDiagonal 1 z * g) = χ (QuotientGroup.mk z) * φ g) (g) : φ g = fm χ 1 g * φ 1 := by rw [fm, ← h, scalarGL_det_rank_one, mul_one]
  have n : φ 1 ≠ 0 := fun z => c.6 (funext fun g => by rw [e h, z, mul_zero]; rfl)
  refine ⟨a, fun z c k g => by rw [b, mul_right_cancel₀ n ((h z 1).symm.trans (k 1))], fun μ _ δ d => ⟨ψ, ?_, by simpa using d⟩⟩
  have : ψ = (ψ 1 / φ 1) • fun g => φ (g * id 1) := funext fun g => by
    rw [Pi.smul_apply, id, mul_one, e h g, e b g, smul_eq_mul]
    field_simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

theorem central {χ : IC E →ₜ* Circle} {π : CuspidalRep E} (h : IsCharacter χ π) {φ} (m : φ ∈ π.vectors) (z g) : φ (blockScalarDiagonal π.n z * g) = χ (QuotientGroup.mk z) * φ g := by
  obtain ⟨n, _, V, _, gen⟩ := π
  obtain ⟨rfl, k⟩ := h
  exact ((mem_gen (isCuspForm_ideleClassCharacter χ) (fm_dia_mul χ)).1 ((gen _ k).ge m)).2 z g

theorem char_ext {χ χ' : IC E →ₜ* Circle} {n} {φ : G E n → ℂ} (c : IsCuspForm φ) (h : ∀ z g, φ (blockScalarDiagonal n z * g) = χ (QuotientGroup.mk z) * φ g)
    (h' : ∀ z g, φ (blockScalarDiagonal n z * g) = χ' (QuotientGroup.mk z) * φ g) : χ = χ' := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 c.6
  ext x
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective x
  exact mul_right_cancel₀ hg ((h z g).symm.trans (h' z g))

theorem characters : (∀ χ : IdeleClass E →ₜ* Circle, ∃! π, IsCharacter χ π) ∧ ∀ π : CuspidalRep E, π.n = 1 → ∃! χ, IsCharacter χ π := by
  refine ⟨fun χ => ?_, fun π h => ?_⟩
  · have m := (mem_gen (isCuspForm_ideleClassCharacter χ) (fm_dia_mul χ)).2 ⟨isCuspForm_ideleClassCharacter χ, fm_dia_mul χ⟩
    refine ⟨⟨1, one_pos, generated (fm χ 1), ⟨_, m⟩, fun φ k => Set.ext fun ψ => ?_⟩, ⟨rfl, m⟩, ?_⟩
    · obtain ⟨a, b⟩ := (mem_gen (isCuspForm_ideleClassCharacter χ) (fm_dia_mul χ)).1 k
      rw [mem_gen a b, mem_gen (isCuspForm_ideleClassCharacter χ) (fm_dia_mul χ)]
    · rintro ⟨n, _, V, _, gen⟩ ⟨rfl, k⟩
      obtain rfl : generated (fm χ 1) = V := gen _ k
      rfl
  · obtain ⟨η, a, b, -⟩ := (adelic_analysis_character_statement E).1 π.form
    obtain ⟨χ, rfl⟩ := WeilForms.Hecke.exists_eta a
    obtain ⟨φ, m, c, b⟩ : ∃ φ ∈ π.vectors, IsCuspForm φ ∧ ∀ z g, φ (blockScalarDiagonal π.n z * g) = χ (QuotientGroup.mk z) * φ g := ⟨_, Subtype.prop _, π.form.4, b⟩
    refine ⟨χ, ⟨h, ?_⟩, fun χ' k => char_ext c (central k m) b⟩
    obtain ⟨n, _, V, _, gen⟩ := π
    obtain rfl := h
    exact (gen _ m).le ((mem_gen c b).2 ⟨isCuspForm_ideleClassCharacter χ, fm_dia_mul χ⟩)

theorem sat_form {χ : IC E →ₜ* Circle} {π : CuspidalRep E} (h : IsCharacter χ π) (v a) : Sat v π.form.φ a ↔ WeilForms.Unram χ v ∧ a = heckeCharacterSystem χ v := by
  obtain ⟨η, c, b, s⟩ := (adelic_analysis_character_statement E).1 π.form
  obtain ⟨χ', rfl⟩ := WeilForms.Hecke.exists_eta c
  obtain rfl : χ = χ' := char_ext π.form.4 (central h (Subtype.prop _)) b
  have a1 (v a) (k : Sat v π.form.φ a) : WeilForms.Unram χ v ∧ a = heckeCharacterSystem χ v := by
    obtain ⟨u, e⟩ := (WeilForms.Hecke.characterAt_iff χ v _).1 (s v a k).1
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (k.1.trans h.1)
    exact ⟨u, congrArg _ (by simpa using e)⟩
  obtain ⟨f, hf⟩ := WeilForms.Hecke.form χ
  exact ⟨a1 v a, fun ⟨u, e⟩ => (((s_form E).max π).2.2 f ((Level.mem (s_form E) π).2.1.mono fun v ⟨a, k⟩ => ⟨a, k, (a1 v a k).2 ▸ hf v (a1 v a k).1⟩)).1 v a (e ▸ hf v u)⟩

theorem roots_ae (L : Local.LocalRootRules E) {χ : IC E →ₜ* Circle} {π : CuspidalRep E} (h : IsCharacter χ π) : heckeCharacterSystem χ =ᶠ[cofinite] Isobaric.roots {π} := by
  have has : Local.Has ⟨1, fun _ => π.form, 0⟩ (LanglandsGroupStatements.FunctorialLifts₂.sat π.form) :=
    ⟨fun _ => rfl, (Level.mem (s_form E) π).2.1.mono fun v h => ⟨fun _ => LanglandsGroupStatements.FunctorialLifts₂.sat π.form v, fun _ => LanglandsGroupStatements.FunctorialLifts₂.HasSatakeParameterAt.sat (g := π.form) h, by simp⟩⟩
  filter_upwards [WeilForms.Hecke.unram_ae χ] with v u
  rw [Isobaric.roots, Multiset.singleton_bind, (Factor.core (s_form E)).roots]
  exact ((L.sat _ _ has).2 v _ ⟨fun _ => heckeCharacterSystem χ v, fun _ => (sat_form h v _).2 ⟨u, rfl⟩, by simp⟩).symm

theorem satake_char (l : CuspidalRepLevelProperties K) (χ : IdeleClass K →ₜ* Circle) (π : CuspidalRep K) (v ϖ a) (h : IsCharacter χ π) (u : Unif v ϖ) :
    Satake {π} v a ↔ (∀ x : (v.adicCompletion K)ˣ, ‖x.val‖ = 1 → χ (atPlace v x) = 1) ∧ a = {(χ (atPlace v ϖ) : ℂ)} := by
  have : Satake {π} v a ↔ π.conductor v = 0 ∧ π.roots v = a := by simp [Satake, Isobaric.conductor, Isobaric.roots]
  rw [this, ← l.sat, sat_form h]
  refine and_congr_right fun k => ?_
  have := (WeilForms.Hecke.characterAt_iff χ v _).2 ⟨k, rfl⟩ ϖ 1 u
  rw [LanglandsGroupStatements.det_jFin, zpow_one] at this
  rw [heckeCharacterSystem, SatakeSystemBackground.ch, ← this]
  rfl

end GeneralLinearForms.MainStatements₂.Weil2
