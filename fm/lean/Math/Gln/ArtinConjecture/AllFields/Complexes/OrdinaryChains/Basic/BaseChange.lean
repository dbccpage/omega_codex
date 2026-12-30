import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.CompactInduction
noncomputable section
open scoped Classical TensorProduct
open Function
namespace ArtinAllFields.Cx.BorelIwasawa
open Ch Ind
variable {Γ I Y R R' W ι : Type} [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] [Module R' W]

structure IsBas (e : ι → Y → R) (S Z : Submodule R' (Y → W)) : Prop where
  inj : ∀ w, comb e w ∈ Z → w = 0
  surj : ∀ f ∈ S, ∃ w, comb e w - f ∈ Z

theorem IsBas.free {e : ι → Y → R} {S Z : Submodule R (Y → R)} (h : IsBas e S Z) (m : ∀ k, e k ∈ S) : Module.Free R (S ⧸ Z.comap S.subtype) := by
  have mem (w : ι →₀ R) : comb e w ∈ S := S.sum_mem fun k _ => (congrArg (· ∈ S) (funext fun y => mul_comm _ _)).mp (S.smul_mem (w k) (m k))
  refine .of_equiv (.ofBijective ((Z.comap S.subtype).mkQ ∘ₗ (comb e).codRestrict S mem)
    ⟨(injective_iff_map_eq_zero _).2 fun w z => h.inj w ((Submodule.Quotient.mk_eq_zero (Z.comap S.subtype)).1 z), ?_⟩)
  rintro ⟨f⟩
  exact (h.surj f f.2).imp fun w k => (Submodule.Quotient.eq _).2 k

theorem exists_tensor [Group Γ] [Algebra R R'] [IsScalarTower R R' W] {Φ : Sys R Γ I (Y → R)} {Ψ : Sys R' Γ I (Y → W)} (v : Φ.Valid) (v' : Ψ.Valid)
    (act : Φ.act = Ψ.act) (eqv : ∀ (w : W) γ f, (Φ.ρ γ f · • w) = Ψ.ρ γ (f · • w)) (sub : ∀ (w : W) s, ∀ f ∈ Φ.sub s, (f · • w) ∈ Ψ.sub s)
    (null : ∀ (w : W) s, ∀ f ∈ Φ.null s, (f · • w) ∈ Ψ.null s)
    (bas : ∀ s, ∃ (ι : Type) (e : ι → Y → R), (∀ k, e k ∈ Φ.sub s) ∧ IsBas e (Φ.sub s) (Φ.null s) ∧ IsBas e (Ψ.sub s) (Ψ.null s)) :
    ∃ E : W ⊗[R] Φ.Ch ≃ₗ[R'] Ψ.Ch, ∀ w s, ∀ f ∈ Φ.sub s, E (w ⊗ₜ Φ.of s f) = Ψ.of s (f · • w) := by
  obtain ⟨E, hE⟩ : ∃ E : W ⊗[R] Φ.Ch →ₗ[R'] Ψ.Ch, ∀ w s, ∀ f ∈ Φ.sub s, E (w ⊗ₜ Φ.of s f) = Ψ.of s (f · • w) := by
    let := Module.compHom Ψ.Ch (algebraMap R R')
    have : IsScalarTower R R' Ψ.Ch := .of_algebraMap_smul fun _ _ => rfl
    have ex (w : W) : ∃ F : Φ.Ch →ₗ[R] Ψ.Ch, ∀ s, ∀ f ∈ Φ.sub s, F (Φ.of s f) = Ψ.of s (f · • w) :=
      let ⟨F, h⟩ := exists_change (φ := algebraMap R R') ⟨⟨fun r : R => r • w, by simp [add_smul]⟩, by simp [mul_smul]⟩ act (eqv w) (sub w) (null w)
      ⟨⟨F.1, F.2⟩, h⟩
    choose F h using ex
    refine ⟨TensorProduct.AlgebraTensorModule.lift ⟨⟨F, fun a b => Sys.hom_ext fun s _ f m => ?_⟩, fun r a => Sys.hom_ext fun s _ f m => ?_⟩, h⟩
    · simp only [LinearMap.add_apply, h _ s f m, smul_add]
      exact (Ψ.isCo_of.lin s).add _ (sub a s f m) _ (sub b s f m)
    · simp only [LinearMap.smul_apply, h _ s f m, smul_comm (f _) r]
      exact (Ψ.isCo_of.lin s).smul r _ (sub a s f m)
  choose ι e m b b' using bas
  let T (s) : (ι s →₀ W) →+ W ⊗[R] Φ.Ch := Finsupp.liftAddHom fun k => ((TensorProduct.mk R W _).flip (Φ.of s (e s k))).toAddMonoidHom
  have hT (s k w) : T s (.single k w) = w ⊗ₜ Φ.of s (e s k) := Finsupp.liftAddHom_apply_single ..
  clear_value T
  have mem (s) (w : ι s →₀ W) : comb (e s) w ∈ Ψ.sub s := (Ψ.sub s).sum_mem fun k _ => sub _ s _ (m s k)
  have ET (s w) : E (T s w) = Ψ.of s (comb (e s) w) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, (Ψ.isCo_of.lin s).add _ (mem s a) _ (mem s b)]
    | single k w => rw [hT, hE _ _ _ (m s k), comb_single]
  have eq {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A} {s f g} (a : f ∈ Φ.sub s) (b : g ∈ Φ.sub s)
      (z : f - g ∈ Φ.null s) : Φ.of s f = Φ.of s g :=
    sub_eq_zero.1 (((Φ.isCo_of.lin s).lm.map_sub ⟨f, a⟩ ⟨g, b⟩).symm.trans (Sys.of_null z))
  refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero _).2 fun x => ?_, fun y => ?_⟩, hE⟩
  swap
  · induction y using Sys.Ch.ind with
    | of s f a => exact ((b' s).surj f a).elim fun w z => ⟨T s w, (ET s w).trans (eq (mem s w) a z)⟩
    | add _ _ a b => exact (LinearMap.range E).add_mem a b
  obtain ⟨O, ne, rep⟩ := v.exists_reps
  have gen (s) (w : W) (c : ι s →₀ R) : comb (e s) c ∈ Φ.sub s ∧ w ⊗ₜ Φ.of s (comb (e s) c) ∈ (T s).range := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, Sys.of_zero, TensorProduct.tmul_zero, zero_mem, and_self]
    | add _ _ a b =>
      rw [map_add, (Φ.isCo_of.lin s).add _ a.1 _ b.1, TensorProduct.tmul_add]
      exact ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
    | single k r =>
      rw [show comb (e s) (.single k r) = r • e s k by ext; simp [mul_comm], (Φ.isCo_of.lin s).smul r _ (m s k), ← TensorProduct.smul_tmul]
      exact ⟨Submodule.smul_mem _ _ (m s k), _, hT ..⟩
  obtain ⟨c, rfl⟩ : x ∈ (DFinsupp.sumAddHom fun s : O => T s).range := by
    induction x with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | tmul w y =>
      induction y using Sys.Ch.ind' with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add _ _ a b => rw [TensorProduct.tmul_add]; exact add_mem a b
      | of s n f a =>
        obtain ⟨γ, o, -⟩ := rep s n
        obtain ⟨c, z⟩ := (b _).surj _ (v.sub_act γ s f a)
        obtain ⟨k, u, h⟩ := gen _ w c
        exact ⟨.single ⟨_, o⟩ u, by rw [DFinsupp.sumAddHom_single, h, eq k (v.sub_act γ s f a) z, v.of_act γ a]⟩
  simp only [DFinsupp.sumAddHom_apply, DFinsupp.sum, map_sum, ET]
  refine fun z => Finset.sum_eq_zero fun s k => ?_
  have n (s : O) : s.1 ≠ [] := fun h => ne (h ▸ s.2)
  rw [(b' s).inj (c s) (v'.null_of_sum z k (n s) (mem ..) fun t _ γ h => ?_), map_zero]
  rw [← act] at h
  obtain rfl : γ = 1 := (rep t (n t)).unique (h ▸ s.2) (by rw [v.list_one]; exact t.2)
  exact Subtype.ext ((v.list_one _).symm.trans h)

end ArtinAllFields.Cx.BorelIwasawa
