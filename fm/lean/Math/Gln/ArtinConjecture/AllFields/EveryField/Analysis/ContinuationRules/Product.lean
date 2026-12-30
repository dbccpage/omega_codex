import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Twist
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Two.Aux
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op (mu adic)
open scoped MC
open MC (𝕆)
variable {p N M : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] [NeZero M] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R Λ Y : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [TopologicalSpace Y] {𝒯 : Torus K} {F : Model 𝔈 K} {s : Bool}

structure AtInf (m : Two.Maps 𝒯.E R 𝒯.d) (j : R →+* Λ) [IsLocalHom j] (η : 𝒯.G →* Λˣ) (ψ : 𝒯.E.𝔸 Λ →+* MC.𝔸 R 𝒯.G) : Prop where
  small : ∀ g, (η g).1 - 1 ∈ maximalIdeal Λ
  le : 𝒯.E.𝕀 Λ ≤ (maximalIdeal _).comap ψ
  const : ∀ g a, ψ (algebraMap Λ _ (η g * j a)) = of _ g * algebraMap (𝕆 R) _ (algebraMap R _ a)
  plain : ∀ a, ψ (𝒯.E.spec j a) = algebraMap _ _ (MC.evAt 1 (m.mc (m.here a)))
  twist : ∀ a, ψ (𝒯.E.twist η small (𝒯.E.spec j a)) = m.mc (m.here a)

theorem exists_atInf (m : Two.Maps 𝒯.E R 𝒯.d) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : PComplete p Λ) (j : R →+* Λ) (_ : IsLocalHom j) (η : _) (ψ : _), AtInf m j η ψ := by
  have chr {A B : Type} [CommRing A] [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] [PComplete p B] (ι : A →+* B) (η : 𝒯.G →* Bˣ) (h : ∀ g, (η g).1 - 1 ∈ maximalIdeal B) :
      ∃ f : Iwasawa A 𝒯.G →+* B, (∀ a, f (algebraMap _ _ a) = ι a) ∧ ∀ g, f (of _ g) = η g :=
    ⟨eval ι _ η (.of_sub_one_mem (PComplete.mem_maximalIdeal p B) h), by simp, by simp⟩
  have sm (g) : algebraMap _ (MC.𝕀 R 𝒯.G) (MC.onePow R (𝒯.d g)).1 - 1 ∈ maximalIdeal _ := by
    simpa only [map_sub, map_one] using map_nonunit (algebraMap _ (MC.𝕀 R 𝒯.G)) _ (onePow_mem R (𝒯.d g))
  obtain ⟨f, fa, fo : ∀ g, _ = algebraMap _ (MC.𝕀 R 𝒯.G) (MC.onePow R (𝒯.d g)).1⟩ := chr (mapCoeff 𝒯.G (PowerSeries.C (R := R)))
    ((Units.map (algebraMap (PowerSeries R) (MC.𝕀 R 𝒯.G)).toMonoidHom).comp ((MC.onePow R).comp 𝒯.d)) sm
  obtain ⟨ε, εa, εo⟩ := chr (.id (PowerSeries R)) 1 (by simp)
  have ic := RingHom.congr_fun (inc_comp (G := 𝒯.G) R)
  have le : (𝒯.E.I _).map ((MC.inc R _).comp f) ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.2 <| 𝒯.E.I_le
    (fun a i => by rw [Ideal.mem_comap, RingHom.comp_apply, fa, ← RingHom.comp_apply, ic]; exact map_nonunit _ a i)
    fun g _ e => by simp [fo, (Two.Aux.d_eq 𝒯.d_eq).2 e]
  obtain ⟨ψ, e⟩ := Bdry.exists_lift (T := 𝒯.E.T _) _ _ le (by
    simpa only [RingHom.comp_apply, Edge.T, map_sub, map_one, fo, MC.inc, mapCoeff_algebraMap] using
      (onePow_ne R (mt (Two.Aux.d_eq 𝒯.d_eq).1 𝒯.E.ℓ_γ)).map (algebraMap _ (MC.𝔸 R 𝒯.G)))
  have le : 𝒯.E.𝕀 _ ≤ (maximalIdeal _).comap ψ := Ideal.map_le_iff_le_comap.2 fun a i => by
    rw [Ideal.mem_comap, Ideal.mem_comap, e]; exact le (Ideal.mem_map_of_mem _ i)
  have mc (a) : m.mc (m.here (algebraMap _ _ a)) = MC.inc R _ (tw R 𝒯.d (mapCoeff _ PowerSeries.C a)) := (congrArg _ (m.here_of a)).trans (m.mc_of _)
  have : IsCNL (Iwasawa R 𝒯.G) := {}
  have sp := 𝒯.E.extends_spec (algebraMap R (Iwasawa R 𝒯.G))
  refine ⟨Iwasawa R 𝒯.G, _, inferInstance, inferInstance, algebraMap R _, inferInstance, univChar _ _, ψ, of_mem, le, fun g a => ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply _ (Iwasawa (Iwasawa R 𝒯.G) 𝒯.G) (𝒯.E.𝔸 _), e, RingHom.comp_apply, fa, ← RingHom.comp_apply, ic]; simp
  · refine RingHom.congr_fun (Bdry.hom_ext (F := ψ.comp (𝒯.E.spec _)) (F' := (algebraMap (𝕆 R) _).comp ((MC.evAt 1).comp (m.mc.comp m.here))) (maximalIdeal _)
      (fun a i => le (sp.mem (Ideal.mem_map_of_mem _ i))) fun a => ?_)
    have x : (MC.evAt 1).comp (MC.inc R 𝒯.G) = (MC.𝕆.of R).comp ε := by
      refine ringHom_ext' _ (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_ <;> simp [MC.inc, evAt_one_of, evAt_one_algebraMap, εa, εo]
    have y : f.comp (mapCoeff _ (algebraMap R _)) = (algebraMap _ _).comp (ε.comp ((tw R 𝒯.d).comp (mapCoeff _ PowerSeries.C))) := by
      refine ringHom_ext' _ (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_ <;> simp [-mem_maximalIdeal, fa, fo, tw_of, tw_alg, εa, εo, sm]
    simp only [RingHom.ext_iff, RingHom.comp_apply] at x y
    simp only [RingHom.comp_apply, sp.eq, e, mc, x, y]
    exact mapCoeff_algebraMap ..
  · have tws := 𝒯.E.extends_twist (univChar R _) of_mem
    refine RingHom.congr_fun (Bdry.hom_ext (F := ψ.comp ((𝒯.E.twist (univChar R _) of_mem).comp (𝒯.E.spec _))) (F' := m.mc.comp m.here) (maximalIdeal _)
      (fun a i => le (tws.mem (sp.mem (Ideal.mem_map_of_mem _ i)))) fun a => ?_)
    have y : f.comp ((Edge.twist₀ (univChar R 𝒯.G) of_mem).comp (mapCoeff _ (algebraMap R _))) = (tw R 𝒯.d).comp (mapCoeff _ PowerSeries.C) := by
      refine ringHom_ext' _ (PComplete.mem_maximalIdeal p _) ?_ ?_ ?_ <;> simp [-mem_maximalIdeal, Edge.twist₀, fa, fo, tw_of, tw_alg, mul_comm (of _ _), Two.Aux.small]
    simp only [RingHom.ext_iff, RingHom.comp_apply] at y
    simp only [RingHom.comp_apply, sp.eq, tws.eq, e, mc, y]

variable [Algebra (Z2 p) R] [Algebra (Z2 p) Λ] {j : R →+* Λ} [IsLocalHom j]
section
variable {μ : Set Y → 𝒯.E.𝔸 R} {μ' : Set Y → 𝒯.E.𝔸 Λ} (d : Kron.IsDist .univ μ) (e : ∀ U, 𝒯.E.spec j (μ U) = μ' U) {φ : Y → R} (c : EF.Op.IsCont (maximalIdeal R) φ)
include d e c
theorem spec_adic {φ' : Y → Λ} (k : ∀ y, j (φ y) = φ' y) :
    𝒯.E.spec j (adic (𝒯.E.𝕀 R) μ fun y => algebraMap R _ (φ y)) = adic (𝒯.E.𝕀 Λ) μ' fun y => algebraMap Λ _ (φ' y) := by
  rw [EF.Op.map_adic (J := 𝒯.E.𝕀 Λ) d (c.map _ le_comap) _ fun _ => (𝒯.E.extends_spec j).mem]
  simp only [e, Edge.spec_algebraMap, k]

theorem AtInf.adic_eq {m η ψ} (h : AtInf (𝒯 := 𝒯) m j η ψ) {z : Y → Kˣ} (cz : Continuous z) {φ' : Y → Λ} (k : ∀ y, φ' y = η (𝒯.S.π (z y))⁻¹ * j (φ y)) :
    ψ (adic (𝒯.E.𝕀 Λ) μ' fun y => algebraMap Λ _ (φ' y)) = 𝒯.atInf m μ φ z := by
  have d' : Kron.IsDist .univ μ' := funext e ▸ d.map (𝒯.E.spec j).toAddMonoidHom
  simp only [k]
  rw [EF.Op.map_adic d' ((isCont_twist (c.map j (map_nonunit j)) η h.small cz).map _ le_comap) _ h.le, atInf_eq]
  simp only [← e, h.plain, h.const, RingHom.comp_apply]
end

variable [Algebra (Witt p) R] [EF.Op.Agree p R] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
  {φ : GL (Fin N) K → R} {φ' : GL (Fin M) K → R} {Φ : GL (Fin (N + M)) K → R} {Θ Θ' Θ'' : MC.𝔸 R 𝒯.G}

theorem exists_witt (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ Λ z) :
    ∃ _ : Algebra (Witt p) Λ, EF.Op.Agree p Λ ∧ ∀ z : Witt p, j (algebraMap _ R z) = algebraMap _ Λ z :=
  let a := (j.comp (algebraMap (Witt p) R)).toAlgebra
  ⟨a, ⟨fun x y e => (hj x).symm.trans (congrArg j (EF.Op.Agree.out x y e))⟩, fun _ => rfl⟩

include Q root
theorem specialization_product_comm [Algebra (Witt p) Λ] [EF.Op.Agree p Λ] (hw : ∀ z : Witt p, j (algebraMap _ R z) = algebraMap _ Λ z) (a : Cen F φ) (b : Cen F φ') :
    𝒯.E.spec j (kp F s 𝒯.S φ φ') = kp F s 𝒯.S (j ∘ φ) (j ∘ φ') :=
  spec_adic (EF.Op.isKappa F s N M 𝒯.S R Q root).dist (EF.Op.kappa_map F s N M 𝒯.S R Q root 𝒯.S 𝒯.E.isHom_id j (fun _ _ => rfl) hw) (a.cont₂ b) fun _ => map_mul ..

theorem u_mul (t : Term F φ φ' Φ) (T : ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] (j : R →+* Λ),
      (∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ Λ z) → Term F (j ∘ φ) (j ∘ φ') (j ∘ Φ))
    (x : 𝒯.Ext F s φ Θ) (y : 𝒯.Ext F s φ' Θ') (w : 𝒯.Ext F s Φ Θ'') (m : Two.Maps 𝒯.E R 𝒯.d) {α β γ} (ua : IsUnit (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α))
    (ub : IsUnit (mu F s 𝒯.S R (algebraMap R _ ∘ φ') β)) (uc : IsUnit (mu F s 𝒯.S R (algebraMap R _ ∘ Φ) γ)) :
    𝒯.atInf m (EF.Op.kappa F s N M 𝒯.S R) (fun z => φ (Vec.cen N F z.1) * φ' (Vec.cen M F z.2)) (fun z => (Vec.cen N F z.1).det * (Vec.cen M F z.2).det) * x.u * y.u =
      w.u * m.mc (m.here (kp F s 𝒯.S φ φ')) := by
  obtain ⟨Λ, _, _, _, j, _, η, ψ, h⟩ := exists_atInf m
  obtain ⟨_, hj⟩ : ∃ _ : Algebra (Z2 p) Λ, ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ Λ z := ⟨(j.comp (algebraMap _ R)).toAlgebra, fun _ => rfl⟩
  obtain ⟨_, _, hw⟩ := exists_witt hj
  have T := T Λ j hj
  have key {N} [NeZero N] {φ : GL (Fin N) K → R} {Θ} (c : Cen F φ) (x : 𝒯.Ext F s φ Θ) (α) :
      mu F s 𝒯.S Λ (algebraMap Λ _ ∘ j ∘ φ) α = 𝒯.E.spec j (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) ∧
      ψ (mu F s 𝒯.S Λ (algebraMap Λ _ ∘ twistByDetCharacter 𝒯.S (j ∘ φ) η) α) = x.u * m.mc (m.here (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) := by
    have d := (EF.Op.isMeas F s N 𝒯.S R).dist α
    have e U := EF.Op.meas_map F s 𝒯.S R 𝒯.S 𝒯.E.isHom_id j (fun _ _ => rfl) hj (U := U) (fun _ _ => rfl) α
    exact ⟨(spec_adic d e c.cont fun _ => rfl).symm, (h.adic_eq d e c.cont Matrix.GeneralLinearGroup.continuous_det fun _ => rfl).trans (maps_eq x.m m ▸ x.vec α)⟩
  obtain ⟨v, -, e⟩ := T.all.exists_twist s 𝒯.S h.small
  have E := congrArg ψ (T.twist_eq s 𝒯.S h.small Q root e α β)
  have e := congrArg ψ (e γ)
  simp only [RingHom.map_mul, key t.fst x, key t.snd y, key t.all w, ← specialization_product_comm Q root hw t.fst t.snd, h.twist] at E e
  have e := ((uc.map m.here).map m.mc).mul_eq_right.1 ((mul_assoc ..).trans e.symm)
  have := cen_cont (N := N) (F := F); have := cen_cont (N := M) (F := F)
  have κ : ψ (kp F s 𝒯.S (twistByDetCharacter 𝒯.S (j ∘ φ) η) (twistByDetCharacter 𝒯.S (j ∘ φ') η)) = _ := h.adic_eq (EF.Op.isKappa F s N M 𝒯.S R Q root).dist
    (EF.Op.kappa_map F s N M 𝒯.S R Q root 𝒯.S 𝒯.E.isHom_id j (fun _ _ => rfl) hw) (t.fst.cont₂ t.snd)
    (z := fun z => (Vec.cen N F z.1).det * (Vec.cen M F z.2).det) (by fun_prop) fun z => by
      simp only [twistByDetCharacter, Function.comp_apply, map_mul, mul_inv, Units.val_mul]; ring
  rw [← κ]
  have alg {k k' a b v x y w : MC.𝔸 R 𝒯.G} (E : k * (b * a) = v * (k' * (y * b * (x * a)))) (e : v * w = 1) (u : IsUnit (a * b)) : k' * x * y = w * k :=
    u.mul_right_cancel (by linear_combination -w * E - k' * x * y * a * b * e)
  exact alg E e (((ua.map _).map _).mul ((ub.map _).map _))

end ArtinAllFields.EF.An.ContinuationRules
