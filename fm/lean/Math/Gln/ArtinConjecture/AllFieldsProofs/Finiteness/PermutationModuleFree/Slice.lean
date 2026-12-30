import Mathlib
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.FreeComplex
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.AllFields.Chains.ToCochainComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.FreeActionSlice

def HasSlice {A P : Type} [Ring A] [Group P] [Fintype P] (a : P → A) : Prop :=
  ∃ φ : A, (∀ q r, φ * a r⁻¹ * a q * φ = if q = r then φ else 0) ∧ ∑ q, a q * φ * a q⁻¹ = 1

theorem HasSlice.map {A B P : Type} [Ring A] [Ring B] [Group P] [Fintype P] {a : P → A} {b : P → B} (h : HasSlice a)
    (f : A →+* B) (e : ∀ q, f (a q) = b q) : HasSlice b := by
  obtain ⟨φ, o, s⟩ := h
  refine ⟨f φ, fun q r => ?_, ?_⟩
  · rw [← e, ← e, ← map_mul, ← map_mul, ← map_mul, o, apply_ite f, map_zero]
  · simpa [e] using congrArg f s

variable {R P V W : Type} [CommRing R] [Group P] [Fintype P] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem hasSlice_mulRight : HasSlice fun q : P => (LinearMap.mulRight R (MonoidAlgebra.single q (1 : R)) : Module.End R (MonoidAlgebra R P)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.End R (MonoidAlgebra R P), ∀ x, φ x = MonoidAlgebra.single (1 : P) (x.coeff 1) :=
    ⟨{ toFun := fun x => MonoidAlgebra.single (1 : P) (x.coeff 1), map_add' := fun x y => by simp [MonoidAlgebra.single_add],
       map_smul' := fun c x => by simp }, fun _ => rfl⟩
  refine ⟨φ, fun q r => ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    split_ifs with e
    · simp [e, hφ, MonoidAlgebra.single_mul_single]
    · simp [hφ, MonoidAlgebra.single_mul_single, mul_inv_eq_one, e]
  · refine LinearMap.ext fun x => ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | single r c =>
      simp only [LinearMap.coe_sum, Finset.sum_apply, Module.End.mul_apply, Module.End.one_apply, hφ,
        LinearMap.mulRight_apply, MonoidAlgebra.single_mul_single]
      rw [Finset.sum_eq_single r]
      · simp
      · intro q _ n; simp [mul_inv_eq_one, Ne.symm n]
      · simp

theorem HasSlice.conj {a : P → Module.End R V} {b : P → Module.End R W} (h : HasSlice a) (e : V ≃ₗ[R] W)
    (k : ∀ q x, e (a q x) = b q (e x)) : HasSlice b :=
  h.map e.conjRingEquiv.toRingHom fun q => LinearMap.ext fun x => by
    simpa [LinearEquiv.conjRingEquiv] using k q (e.symm x)

variable (R V)

def mapRangeHom (L : Type) : Module.End R V →+* Module.End R (L →₀ V) where
  toFun ψ := Finsupp.mapRange.linearMap ψ
  map_one' := Finsupp.mapRange.linearMap_id
  map_mul' f g := Finsupp.mapRange.linearMap_comp f g
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

def localHom (C : Type) [TopologicalSpace C] : Module.End R V →+* Module.End R (LocallyConstant C V) where
  toFun ψ := ⟨⟨fun f => f.map ψ, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := LinearMap.ext fun f => by ext; simp
  map_add' f g := LinearMap.ext fun f => by ext; simp

def tensorHom (T : Type) [AddCommGroup T] [Module R T] : Module.End R V →+* Module.End R (TensorProduct R V T) where
  toFun ψ := ψ.rTensor T
  map_one' := LinearMap.rTensor_id T V
  map_mul' f g := LinearMap.rTensor_comp T f g
  map_zero' := LinearMap.rTensor_zero T
  map_add' f g := LinearMap.rTensor_add T f g

variable {R V}

theorem HasSlice.exists_basis [IsLocalRing R] [IsArtinianRing R] [Module.Free R V] {a : P → Module.End R V}
    (h : HasSlice a) (one : a 1 = 1) :
    ∃ (ι : Type) (bas : Module.Basis (ι × P) R V), ∀ j q, bas (j, q) = a q (bas (j, 1)) := by
  obtain ⟨φ, o, s⟩ := h
  have idem (x) : φ (φ x) = φ x := by simpa [one] using LinearMap.congr_fun (o 1 1) x
  have : Module.Flat R (LinearMap.range φ) := .of_retract (LinearMap.range φ).subtype φ.rangeRestrict
    (LinearMap.ext fun ⟨_, x, e⟩ => Subtype.ext (by subst e; exact idem x))
  have : Module.Free R (LinearMap.range φ) := by apply ArtinAllFields.Top.HomotopyCayleyHamilton.free_of_flat
  let L : (P → LinearMap.range φ) ≃ₗ[R] V :=
    { toFun := fun z => ∑ q, a q (z q).1
      map_add' := fun z z' => by simp [Finset.sum_add_distrib]
      map_smul' := fun c z => by simp [Finset.smul_sum]
      invFun := fun y q => φ.rangeRestrict (a q⁻¹ y)
      left_inv := fun z => funext fun r => Subtype.ext <| by
        show φ (a r⁻¹ (∑ q, a q (z q).1)) = (z r).1
        have fx (q) : φ (z q).1 = (z q).1 := by obtain ⟨x, e⟩ := (z q).2; rw [← e, idem]
        rw [map_sum, map_sum, Finset.sum_eq_single r]
        · have := LinearMap.congr_fun (o r r) (z r).1
          simpa [fx] using this
        · intro q _ n
          have := LinearMap.congr_fun (o q r) (z q).1
          simpa [fx, n] using this
        · simp
      right_inv := fun y => by simpa using LinearMap.congr_fun s y }
  let b := Module.Free.chooseBasis R (LinearMap.range φ)
  let bas := ((Pi.basis fun _ : P => b).map L).reindex ((Equiv.sigmaEquivProd P _).trans (Equiv.prodComm _ _))
  have val (j q) : bas (j, q) = a q (b j).1 := by
    simp only [bas, Module.Basis.reindex_apply, Module.Basis.map_apply]
    rw [show ((Equiv.sigmaEquivProd P _).trans (Equiv.prodComm _ _)).symm (j, q) = ⟨q, j⟩ from rfl, Pi.basis_apply]
    show ∑ r, a r ((Pi.single q (b j) : P → LinearMap.range φ) r).1 = _
    rw [Finset.sum_eq_single q]
    · rw [Pi.single_eq_same]
    · intro r _ n; simp [Pi.single_eq_of_ne n]
    · simp
  exact ⟨_, bas, fun j q => by rw [val, val, one]; rfl⟩

section sys
open ArtinAllFields.Ch
variable {Γ I A : Type} [AddCommGroup A] [Module R A] [Group Γ] {Φ : Sys R Γ I A} (S : Submodule R A)

theorem exists_orbitHom (v : Φ.Valid) (sub : ∀ s, Φ.sub s = S) (nul : ∀ s, s ≠ [] → S ≤ Φ.null s ∨ Φ.null s = ⊥) :
    ∃ M : Module.End R S →+* Module.End R Φ.Ch, (∀ ψ, Deg 0 (M ψ)) ∧
      ∀ (ψ : Module.End R S) (f : A → A), Φ.IsMap Φ id id f → (∀ x, (ψ x).1 = f x.1) → M ψ = Φ.map Φ id f := by
  have st (γ : Γ) (a) (m : a ∈ S) : Φ.ρ γ a ∈ S := by simpa [sub] using v.sub_act γ [] a (by simpa [sub] using m)
  let r (γ : Γ) : Module.End R S := ((v.lin γ).mk' _).restrict fun a m => st γ a m
  have hr (γ) (x : S) : (r γ x).1 = Φ.ρ γ x.1 := rfl
  have m1 (s : List I) : s.map (Φ.act 1) = s := by rw [show Φ.act 1 = id from funext v.act_one, List.map_id]
  let rel : Setoid (List I) := ⟨fun s t => ∃ γ, s.map (Φ.act γ) = t, fun s => ⟨1, m1 s⟩,
    fun {s t} ⟨γ, e⟩ => ⟨γ⁻¹, by subst e; simp [Function.comp_def, ← v.act_mul, v.act_one]⟩,
    fun {s t u} ⟨γ, e⟩ ⟨δ, e'⟩ => ⟨δ * γ, by subst e; subst e'; simp [Function.comp_def, v.act_mul]⟩⟩
  let rep (s : List I) : List I := (Quotient.mk rel s).out
  have rep_rel (s) : ∃ γ, (rep s).map (Φ.act γ) = s := Quotient.exact (s := rel) (Quotient.out_eq (Quotient.mk rel s))
  choose g hg using rep_rel
  have uniq {s : List I} (hs : s ≠ []) {γ δ} (e : s.map (Φ.act γ) = s.map (Φ.act δ)) : γ = δ := by
    obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hs
    have e' : Φ.act γ i = Φ.act δ i := (List.cons.inj e).1
    exact inv_mul_eq_one.1 (v.free (δ⁻¹ * γ) i (by rw [v.act_mul, e', ← v.act_mul, inv_mul_cancel, v.act_one])) |>.symm
  have rep_ne {s : List I} (hs : s ≠ []) : rep s ≠ [] := fun e => hs (by rw [← hg s, e, List.map_nil])
  have rep_map (δ s) : rep (s.map (Φ.act δ)) = rep s :=
    congrArg Quotient.out (Quotient.sound (s := rel) (show ∃ _, _ from ⟨δ⁻¹, by simp [Function.comp_def, ← v.act_mul, v.act_one]⟩))
  have rep_rep (s) : rep (rep s) = rep s := congrArg Quotient.out (Quotient.out_eq (Quotient.mk rel s))
  have g_rep {s : List I} (hs : s ≠ []) : g (rep s) = 1 := uniq (rep_ne hs) (by
    have := hg (rep s); rw [rep_rep] at this; exact this.trans (m1 _).symm)
  have g_map {s : List I} (hs : s ≠ []) (δ) : g (s.map (Φ.act δ)) = δ * g s := uniq (rep_ne hs) (by
    have := hg (s.map (Φ.act δ)); rw [rep_map] at this
    rw [this]; conv_lhs => rw [← hg s]
    simp [Function.comp_def, v.act_mul])
  let η (ψ : Module.End R S) (s : List I) (a : A) : Φ.Ch :=
    if h : s ≠ [] ∧ a ∈ S then Φ.of (rep s) (ψ (r (g s)⁻¹ ⟨a, h.2⟩)).1 else 0
  have ev (ψ) {s : List I} (hs : s ≠ []) (x : S) : η ψ s x.1 = Φ.of (rep s) (ψ (r (g s)⁻¹ x)).1 := dif_pos ⟨hs, x.2⟩
  have lin (s : List I) := Φ.isCo_of.lin s
  have co (ψ) : Φ.IsCo (η ψ) := by
    refine ⟨fun a => dif_neg (by simp), fun s => ⟨fun a ha b hb => ?_, fun c a ha => ?_⟩, fun s a ha z => ?_, fun γ s a ha _ => ?_⟩
    all_goals rw [sub] at ha
    all_goals by_cases hs : s = []
    all_goals first | (simp [η, hs]; done) | skip
    · rw [sub] at hb
      rw [ev ψ hs ⟨a, ha⟩, ev ψ hs ⟨b, hb⟩, show a + b = (⟨a, ha⟩ + ⟨b, hb⟩ : S).1 from rfl, ev ψ hs, map_add, map_add, Submodule.coe_add]
      exact (lin _).add _ (by rw [sub]; exact Subtype.prop _) _ (by rw [sub]; exact Subtype.prop _)
    · rw [ev ψ hs ⟨a, ha⟩, show c • a = (c • ⟨a, ha⟩ : S).1 from rfl, ev ψ hs, map_smul, map_smul, Submodule.coe_smul]
      exact (lin _).smul _ _ (by rw [sub]; exact Subtype.prop _)
    · rw [ev ψ hs ⟨a, ha⟩]
      rcases nul (rep s) (rep_ne hs) with top | bot
      · exact Sys.of_null (top (Subtype.prop _))
      · have m := v.null_act (g s)⁻¹ s a z
        rw [show s.map (Φ.act (g s)⁻¹) = rep s by conv_lhs => arg 2; rw [← hg s]
                                                  simp [Function.comp_def, ← v.act_mul, v.act_one], bot, Submodule.mem_bot] at m
        rw [show r (g s)⁻¹ ⟨a, ha⟩ = 0 from Subtype.ext m, map_zero, Submodule.coe_zero, Sys.of_zero]
    · rw [show Φ.ρ γ a = (r γ ⟨a, ha⟩).1 from rfl, ev ψ (by simpa using hs), ev ψ hs ⟨a, ha⟩, rep_map, g_map hs]
      congr 3
      exact Subtype.ext (by simp only [hr, ← v.ρ_mul]; simp)
  have key (ψ) {s : List I} (hs : s ≠ []) (x : S) : Φ.desc (η ψ) (Φ.of s x.1) = Φ.of (rep s) (ψ (r (g s)⁻¹ x)).1 :=
    ((co ψ).desc_of (by rw [sub]; exact x.2)).trans (ev ψ hs x)
  have ext' {f f' : Φ.Ch →ₗ[R] Φ.Ch} (h : ∀ s, s ≠ [] → ∀ x : S, f (Φ.of s x.1) = f' (Φ.of s x.1)) : f = f' :=
    Sys.hom_ext fun s hs a ha => h s hs ⟨a, sub s ▸ ha⟩
  have back {s : List I} (_ : s ≠ []) (x : S) : Φ.of (rep s) (r (g s)⁻¹ x).1 = Φ.of s x.1 := by
    have hb : Φ.ρ (g s) (r (g s)⁻¹ x).1 = x.1 := by rw [hr, ← v.ρ_mul, mul_inv_cancel, v.ρ_one]
    have := Φ.isCo_of.inv (g s) (rep s) (r (g s)⁻¹ x).1 (by rw [sub]; exact Subtype.prop _) (by rw [sub, hb]; exact x.2)
    rw [hg, hb] at this
    exact this.symm
  refine ⟨{ toFun := fun ψ => Φ.desc (η ψ), map_one' := ext' fun s hs x => (key 1 hs x).trans (back hs x),
            map_mul' := fun ψ χ => ext' fun s hs x => ?_, map_zero' := ext' fun s hs x => by simp [key 0 hs x],
            map_add' := fun ψ χ => ext' fun s hs x => ?_ }, fun ψ n x => Sys.mem_of_deg _ fun s a ha l => ?_, fun ψ f h e => ext' fun s hs x => ?_⟩
  · rw [Module.End.mul_apply (Φ.desc (η ψ)), key (ψ * χ) hs, key χ hs, key ψ (rep_ne hs), rep_rep, g_rep hs, inv_one]
    congr 2
    exact congrArg ψ (Subtype.ext (by rw [hr, v.ρ_one])).symm
  · rw [LinearMap.add_apply, key, key, key] <;> try exact hs
    exact (lin _).add _ (by rw [sub]; exact Subtype.prop _) _ (by rw [sub]; exact Subtype.prop _)
  · show Φ.desc (η ψ) (Φ.of s a) ∈ _
    rw [(co ψ).desc_of ha, add_zero]
    simp only [η]
    split_ifs with k
    · exact Sys.of_mem (by rw [← l]; conv_rhs => rw [← hg s]
                           simp)
    · exact zero_mem _
  · show Φ.desc (η ψ) _ = _
    have m (s : List I) {a} (ha : a ∈ S) : a ∈ Φ.sub s := by rw [sub]; exact ha
    rw [key ψ hs, e, h.map_of (m s x.2), List.map_id, hr, h.eqv _ _ hs _ (m s x.2)]
    have fx : f x.1 ∈ S := e x ▸ (ψ x).2
    exact back hs ⟨f x.1, fx⟩

end sys
end ArtinAllFieldsProofs.FreeActionSlice
