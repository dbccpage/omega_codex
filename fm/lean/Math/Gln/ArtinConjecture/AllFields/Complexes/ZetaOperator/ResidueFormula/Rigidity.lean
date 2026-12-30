import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ResidueFormula.AbstractPairing
import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.Zeta.ResidueFormula
open Ch
attribute [-simp] Subgroup.coe_subtype

open Submodule in
theorem projective_span {k R W : Type} [Field k] [CommRing R] (ρ : k →+* R) (T : Set (W → k)) (Z : Set W) (M : Submodule R (W → R))
    (hM : M = span R ((ρ ∘ ·) '' T)) : Module.Projective R (M ⧸ (vanish R R Z).comap M.subtype) := by
  let _ := ρ.toAlgebra
  let c : (Z → k) →ₗ[k] Z → R := (Algebra.linearMap k R).compLeft Z
  let r : M →ₗ[R] Z → R := LinearMap.funLeft R R Subtype.val ∘ₗ M.subtype
  obtain ⟨b, -, sp, li⟩ := exists_linearIndependent k ((fun (f : W → k) (z : Z) => f z) '' T)
  have li' : LinearIndependent R fun x : b => c x := linearIndependent_iff'.2 fun s g e i hi =>
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => linearIndependent_iff'.1 li s (fun i => l (g i)) (funext fun z => by
      have h (x : R) (a : k) : l (x * algebraMap k R a) = l x * a := by rw [mul_comm, ← Algebra.smul_def, l.map_smul, smul_eq_mul, mul_comm]
      simpa [c, h] using congrArg l (congrFun e z)) i hi
  have e1 : LinearMap.range r = span R (.range fun x : b => c x) := by
    rw [← Set.image_eq_range, ← span_span_of_tower k R (c '' b), span_image, sp, ← span_image, span_span_of_tower, LinearMap.range_comp, range_subtype, hM,
      map_span, Set.image_image, Set.image_image]
    rfl
  have e2 : (vanish R R Z).comap M.subtype = LinearMap.ker r := by ext f; simp [vanish, r, funext_iff]
  exact .of_basis ((Module.Basis.span li').map (quotEquivOfEq _ _ e2 ≪≫ₗ r.quotKerEquivRange ≪≫ₗ .ofEq _ _ e1).symm)

variable {G Y R Γ Γ' I A : Type} [CommRing R] [CommGroup G] [AddCommGroup Y] [Fintype Y] {q g : ℕ} [NeZero q] [Group Γ] [Group Γ'] [AddCommGroup A]
  [Module (Cyc R q) A] {Φ : Sys (Cyc R q) Γ I A} {Ψ : Sys (Cyc R q) Γ' I A} {un : Γ →* G} {t : Additive G →+ ZMod q} {κ : Additive G →+ Y}

theorem IsFam.rigid {c} (h : IsFam Φ (fun γ => Additive.ofMul (un γ)) t κ (g + 1) c) (v : Φ.Valid) (w : Ψ.Valid)
    (pr : ∀ s, Module.Projective (Cyc R q) (Φ.Stalk s)) {f f'} (i : (Φ.res un.ker.subtype).IsMap Ψ f id id) (j : Ψ.IsMap (Φ.res un.ker.subtype) f' id id)
    {c₀ : List I → A → Cyc R q} (tr : Ψ.IsTrace (g + 1) c₀ ⊤) (co : ∀ y, Ψ.IsCo (c y)) (cl : ∀ y s, ∀ a ∈ Φ.sub s, cob (c y · a) s = 0)
    (dg : ∀ y s a, s.length ≠ g + 2 → c y s a = 0) (z : ∀ y x, d x = 0 → Ψ.desc (c y) x = 0) :
    ∃ b, IsFam Φ (fun γ => Additive.ofMul (un γ)) t κ g b ∧ ∀ y s, s.length = g + 2 → ∀ a ∈ Φ.sub s, cob (b y · a) s = c y s a := by
  have g0 : gr R (0 : ZMod q) = 1 := map_one (MonoidAlgebra.of R _)
  obtain ⟨σ, hσ⟩ : ∃ σ : Representation (Cyc R q) Γ (Y → Cyc R q), ∀ γ b y, σ γ b y = gr R (t (.ofMul (un γ))) * b (y - κ (.ofMul (un γ))) :=
    ⟨⟨⟨fun γ => gr R (t (.ofMul (un γ))) • LinearMap.funLeft _ _ (· - κ (.ofMul (un γ))), LinearMap.ext fun _ => funext fun _ => by simp [g0]⟩,
      fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [gr_add, sub_sub]; ring⟩, fun _ _ _ => rfl⟩
  have v' := v.res un.ker.subtype Subtype.val_injective
  have co' y : (Φ.res un.ker.subtype).IsCo (c y) := by simpa using i.isCo (co y)
  have all : (Φ.res un.ker.subtype).IsCo fun s a y => c y s a :=
    .of_comb v' (fun a => funext fun y => (co' y).nil a) fun s _ γ r a b x k => funext fun y => (co' y).comb v' k (List.Subset.refl _)
  have cyc {x : (Φ.res un.ker.subtype).Ch} (h : d x = 0) : d (Sys.map _ Ψ id id x) = 0 := by rw [(i.isHom v' w).comm, h, map_zero]
  have cc : Φ.IsCocycle ⟨Φ.act, fun γ => σ γ, fun _ => ⊤, ⊥⟩ id id (g + 1) fun s a y => c y s a := by
    refine ⟨⟨fun _ _ => rfl, fun s _ => all.lin s, fun γ s l a m => funext fun y => ?_, fun _ _ _ _ _ _ => trivial, fun s u le l a m n => ?_⟩, fun s u le l a m => ?_⟩
    · simpa [hσ] using h (y - κ (.ofMul (un γ))) s γ 0 a a (Φ.ρ γ a) ⟨m, m, 0, zero_mem _, zero_mem _, by simp⟩ l
    · have ne := List.ne_nil_of_length_eq_add_one l
      exact all.null u a (v.sub_anti ne le m) (v.null_anti ne le n)
    · exact (Submodule.mem_bot (Cyc R q)).2 (funext fun y => (ArtinSoluble.Z.K.cob_apply ..).trans (cl y u a (v.sub_anti (List.ne_nil_of_length_eq_add_one l) le m)))
  obtain ⟨b, hb, e⟩ := cc.rigid (σ := σ) (S := ⊤) (fun _ _ _ => trivial) v (fun s _ => pr s) un.ker (fun γ (k : un γ = 1) b _ => funext fun y => by simp [hσ, k, g0])
    (fun n le x m k => by
      obtain ⟨y, hy⟩ := tr.inj _ (cyc k) (Sys.mem_of_deg (S := ⊥) (Ψ.desc c₀) (fun s a m l => (tr.desc_of m).trans (tr.deg s (by omega) a m))
        ((i.isHom v' w).deg m))
      refine ⟨Sys.map _ _ id id y, ?_⟩
      rw [(j.isHom w v').comm, hy]
      refine LinearMap.congr_fun (f := Sys.map Ψ _ id id ∘ₗ Sys.map _ Ψ id id) (g := .id) (Sys.hom_ext fun s ne a m => ?_) x
      rw [LinearMap.comp_apply, i.map_of m, j.map_of (i.sub s ne a m)]; simp)
    (fun x k => funext fun y => by
      have this s a : (if s.length = g + 2 then fun y => c y s a else 0) = fun y => c y s a := ite_eq_left_iff.2 fun l => funext fun y => (dg y s a l).symm
      simp only [this]
      refine .trans ?_ (z y _ (cyc k))
      refine LinearMap.congr_fun (f := .proj y ∘ₗ Sys.desc _ fun s a y => c y s a) (g := Ψ.desc (c y) ∘ₗ Sys.map _ Ψ id id) (Sys.hom_ext fun s ne a m => ?_) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, i.map_of m, (co y).desc_of (i.sub s ne a m), all.desc_of m]; simp)
  refine ⟨fun y s a => b s a y, fun y s γ r a a' x k l => ?_, fun y s l a m => ((congrFun (e s l a m) y).trans (ArtinSoluble.Z.K.cob_apply ..)).symm⟩
  obtain ⟨z, -, z0 : z = 0, k⟩ := (hb.comb v k (List.Subset.refl _) l).eq
  simp [k, z0, hσ]

end ArtinAllFields.Zeta.ResidueFormula
