import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Transfer
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.LocalBaseChange
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter RamanujanSelberg Topology Function
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre GeneralLinearForms.Main.Top

namespace ArtinTransfer
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W} {p : Nat.Primes}

def emb (p : Nat.Primes) (x : M.Z) : Qbar →+* PadicAlgCl p := (M.e p).comp (M.gal x : Qbar →+* Qbar)

theorem emb_comp {i : K →+* Qbar} {y x : M.Z} (hy : ∀ a, M.gal y (M.ε K a) = i a) {t : K →+* PadicAlgCl p} (h : M.DefinesPadicEmbedding x t) : (emb p (x * y⁻¹)).comp i = t :=
  RingHom.ext fun a => by simp [emb, ← hy, h a]

theorem J_le [IsGalois K N] (i : N →+* Qbar) (c : ∀ σ τ : Gal(N/K), σ * τ = τ * σ) : F.J (i.comp (algebraMap K N)) ≤ F.H i :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a ha b hb => by
    obtain ⟨σ, s⟩ := exists_over ha
    obtain ⟨τ, t⟩ := exists_over hb
    have := ((s.mul t).mul s.inv).mul t.inv
    rw [c σ, mul_inv_cancel_right, mul_inv_cancel] at this
    exact over_one.1 this) isClosed_H

theorem artin (h4 : St_local) (T : Tied M F θ) (B : F.Basic) [IsGalois K N] (i : N →+* Qbar) (c : ∀ σ τ : Gal(N/K), σ * τ = τ * σ) (Q : Pl N) (w) (σ : Gal(N/K))
    (o : F.Over i w σ) (e : F.a (i.comp (algebraMap K N)) w = primeClass (Q.under (𝓞 K))) : IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K))) σ := by
  have h := liftingCondition M
  obtain ⟨p, t, pl⟩ := (h.named N).1 Q
  obtain ⟨x, hx⟩ := ((h.rules N).2.2.2 p).1.ex t
  obtain ⟨y, hy⟩ := CharacterSeparation₂.exists_y M i
  obtain rfl := emb_comp hy hx
  obtain ⟨m, l⟩ := h4 M F θ T B p (emb p (x * y⁻¹)) _ fun _ => rfl
  obtain ⟨pl', nm, fr⟩ := Twisted.s_dec K N p _ Q pl
  obtain ⟨g, hg, d, e'⟩ := (l K (i.comp (algebraMap K N)) _ (primeDegreeK (Q.under (𝓞 K))) (primeClass (Q.under (𝓞 K))) pl').2
    ⟨_, rfl, (GaussianFoundations.Ideles.norm_uniformiser _).trans (congrArg _ (by exact_mod_cast nm))⟩
  simp only [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hg
  have := o.mul (over_one.2 (J_le i c (((B.2 K _).eq_iff o.mem (mem_H.2 fun a => (emb p _).injective (((m g).1 _).trans (hg a)))).1 (e.trans e'.symm))))
  rw [mul_inv_cancel_left, mul_one] at this
  rw [nm]
  exact (fr σ _).2 ⟨g, d, fun a => (congrArg (emb p _) (this a)).trans ((m g).1 _)⟩

theorem restrict (h1 : St_ideles) (h2 : St_hecke) (ti : TensorInduction M.fam) (χ : IC N →ₜ* Circle) (p : Nat.Primes) (t : K →+* PadicAlgCl p) (g) (hg : g ∈ CompletionLanglandsSubgroup t) (T)
    (hT : Reps (weilActionOnEmbeddings g) {t' | t'.comp (algebraMap K N) = t} T) : M.fam t (heckeCharacterSystem (χ.comp (inc (algebraMap K N)))) g = ∏ t' ∈ T, M.fam t' (heckeCharacterSystem χ) (g ^ minimalPeriod (weilActionOnEmbeddings g) t') := by
  have h := liftingCondition M
  obtain ⟨Y, hY, -⟩ := ((h2.2 N).2 χ).2.1
  obtain ⟨Y', γ, hγ, -, s, -, l⟩ := ti K N Y _ hY
  obtain ⟨wa, u⟩ := (h.rules K).1.sat _ _ hγ
  obtain ⟨φ, tr⟩ := (M.aut K γ).1 wa
  refine Eq.trans ?_ (l p t g hg T hT)
  change _ = M.fam t γ g
  rw [h.well K φ γ tr, h.well K φ _ (((h.rules K).2.2.1.congr _ _ _ tr).2 ?_)]
  have hu : ∀ᶠ w : Pl N in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 := GeneralLinearForms.Proofs₂.SelbergMembership_all.unr places_over_level_properties
  filter_upwards [hγ.2, (h1 K N).2.2.2.2 χ, ((eventually_cofinite.1 (hu.and hY.2)).image fun w => w.under (𝓞 K)).eventually_cofinite_notMem] with v a b c
  obtain ⟨z, sz, e⟩ := s v (heckeCharacterSystem χ) fun w hw => not_not.1 fun e => c ⟨w, e, hw⟩
  obtain ⟨S, hS, -⟩ := s_GodementJacquet_St_fib K N v
  change _ = ∏ᶠ w ∈ {w : Pl N | w.under (𝓞 K) = v}, _ at b
  rw [show {w : Pl N | w.under (𝓞 K) = v} = ↑S from Set.ext fun w => (hS w).symm] at e b
  rw [← u v _ a, u v _ sz]
  refine Mod.ps_inj fun j => ?_
  rw [e]
  simp only [finprod_mem_coe_finset, heckeCharacterSystem, ch, FunctorialLifts₂.ps, Multiset.map_singleton, Multiset.sum_singleton, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Finset.prod_pow] at b ⊢
  rw [ContinuousMonoidHom.comp_toFun, b]
  exact congrArg (· ^ j) (map_prod Circle.coeHom ..).symm
end ArtinTransfer
open ArtinTransfer

theorem weilForm_artin_law (h1 : St_ideles) (h2 : St_hecke) (h4 : St_local) : WeilFormArtinLaw := fun M P F θ _ ti T B => by
  refine ⟨B, fun K N _ _ _ _ _ _ i c => .of_forall (artin h4 T B i c), fun E N _ _ _ _ f i y hy w hw => ?_⟩
  let := f.toAlgebra
  have h := liftingCondition M
  rw [Finset.prod_subtype (p := fun j => j.comp f = i.comp f) (F := inferInstance) _ (by simp)]
  change _ = ver B hy ⟨w, hw⟩
  refine CharacterSeparation₂.ext' h2 fun χ => ?_
  obtain ⟨y₁, hy₁⟩ := CharacterSeparation₂.exists_y M (i.comp f)
  let c : M.H E →ₜ* F.H (i.comp f) := ⟨.mk' (fun u => ⟨θ (y₁ * u * y₁⁻¹), (CharacterSeparation₂.mem_H T hy₁).2 (by simp [mul_assoc])⟩) fun a b => Subtype.ext (by simp [mul_assoc]),
    Continuous.subtype_mk (by fun_prop) _⟩
  have ic := isChar ((χ.comp (ver B hy)).comp c)
  obtain ⟨γ, tγ⟩ := M.sys E ⟨_, ic.continuous⟩ 1 ic
  have tr := ((h.rules E).2.2.1.congr _ _ _ tγ).2 <| MainTheorems₃.ae_of_fam M h ((M.aut E γ).2 ⟨_, tγ⟩) (CharacterSeparation₂.wa h2 M (χ.comp (inc f))) fun p t g hg => ?_
  · obtain ⟨z, rfl⟩ := T.onto w
    have := CharacterSeparation₂.char T hy₁ B tr ⟨_, (CharacterSeparation₂.mem_H T hy₁).1 hw⟩
    have e : y₁ * (y₁⁻¹ * z * y₁) * y₁⁻¹ = z := by group
    exact (congrArg (fun z => (χ (inc f (F.a _ (θ z))) : ℂ)) e).symm.trans (this.trans (congrArg (fun z => (χ (ver B hy z) : ℂ)) (Subtype.ext (congrArg θ e))))
  have L := ((h.rules E).2.2.2 p).1
  obtain ⟨x, hx⟩ := L.ex t
  have m := (h4 M F θ T B p (emb p (x * y₁⁻¹)) _ fun _ => rfl).1
  let u : M.H E := ⟨_, (L.mem x t g hx).2 hg⟩
  have e (n : ℕ) : θ ((x * y₁⁻¹)⁻¹ * M.j p (g ^ n) * (x * y₁⁻¹)) = (c u ^ n).1 := by
    rw [← map_pow c]
    refine congrArg θ ?_
    have := conj_pow (a := x⁻¹) (b := M.j p g) (i := n)
    rw [inv_inv] at this
    simp only [u, SubmonoidClass.mk_pow, this, map_pow]
    group
  have inj : Injective fun j : X f i => (emb p (x * y₁⁻¹)).comp j.1 := fun a b e => Subtype.ext (RingHom.ext fun z => (emb p _).injective (RingHom.congr_fun e z))
  obtain ⟨S, r, pr, fx⟩ := cycles (k y) (k_mul B hy) (c u) (weilActionOnEmbeddings g) _ inj fun j => RingHom.ext fun a => by
    have := (m (g ^ 1)).1 (j.1 a)
    rwa [e, pow_one, pow_one] at this
  rw [h.well E _ _ tγ, L.eq x t _ g hx ic.map_conj, Automorphic.Curve.extend, dite_eq_left u.2]
  refine Eq.trans ?_ (restrict h1 h2 ti χ p t g hg _ (by
    convert r
    refine Set.ext fun t' => ⟨fun (a : t'.comp f = t) => ?_, ?_⟩
    · obtain ⟨x', hx'⟩ := ((h.rules N).2.2.2 p).1.ex t'
      have b : (emb p (x * y₁⁻¹)).comp ((M.gal ((x * y₁⁻¹)⁻¹ * x') : Qbar →+* Qbar).comp (M.ε N)) = t' := RingHom.ext fun z => by simp [ArtinTransfer.emb, hx' z]
      exact ⟨⟨_, RingHom.ext fun z => (emb p (x * y₁⁻¹)).injective ((RingHom.congr_fun b _).trans (RingHom.congr_fun (a.trans (emb_comp hy₁ hx).symm) z))⟩, b⟩
    · rintro ⟨j, rfl⟩
      exact (congrArg _ j.2).trans (emb_comp hy₁ hx))).symm
  change (χ (∏ j, k y j (c u)) : ℂ) = _
  rw [pr, Finset.prod_image inj.injOn, map_prod]
  refine (map_prod Circle.coeHom ..).trans (Finset.prod_congr rfl fun j _ => ?_)
  obtain ⟨a, b⟩ := k_fixed B hy (fx j)
  rw [b, ← e]
  exact (m _).2 N j.1 χ (e _ ▸ a)

end GeneralLinearForms.WeilForms
