import Gln.AlgebraicGeometry.BlowUps.Defs

open CategoryTheory AlgebraicGeometry TopologicalSpace FlatteningTheory

universe u

namespace BlowUps
namespace RatioCharts
section Alg
variable {A : Type u} [CommRing A] (J : Ideal A) (a : A)

theorem ne0 [Nontrivial (blowupAlg J a)] : a ≠ 0 := by
  rintro rfl
  have : Subsingleton (Localization.Away (0 : A)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) (Submonoid.mem_powers _)
  exact not_subsingleton (blowupAlg J (0 : A)) inferInstance

theorem inj [IsDomain A] (h : a ≠ 0) : Function.Injective (algebraMap A (blowupAlg J a)) :=
  fun _ _ e => IsLocalization.injective (Localization.Away a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors h) (congrArg Subtype.val e)

theorem dom [IsDomain A] (h : a ≠ 0) : IsDomain (blowupAlg J a) :=
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h)
  inferInstance

theorem gens {σ : Type u} (s : σ → A) (hs : Ideal.span (Set.range s) = J) :
    ∃ q : σ → blowupAlg J a, (∀ l, algebraMap A _ a * q l = algebraMap A _ (s l)) ∧
      ∀ S : Subring (blowupAlg J a), (∀ r, algebraMap A _ r ∈ S) → (∀ l, q l ∈ S) → ∀ z, z ∈ S := by
  obtain ⟨v, hv⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).exists_right_inv
  have e : ∀ j, algebraMap A _ a * (algebraMap A _ j * v) = algebraMap A _ j := fun j => by
    rw [mul_left_comm, hv, mul_one]
  refine ⟨fun l => ⟨algebraMap A _ (s l) * v, Algebra.subset_adjoin
    ⟨s l, hs ▸ Ideal.subset_span ⟨l, rfl⟩, e _⟩⟩, fun l => Subtype.ext (e _), fun S h1 h2 z => ?_⟩
  have k1 : ∀ r, algebraMap A _ r ∈ S.map (blowupAlg J a).val.toRingHom := fun r => ⟨_, h1 r, rfl⟩
  have k2 : ∀ j ∈ Ideal.span (Set.range s),
      algebraMap A _ j * v ∈ S.map (blowupAlg J a).val.toRingHom := fun j hj => by
    induction hj using Submodule.span_induction with
    | mem _ h => obtain ⟨l, rfl⟩ := h; exact ⟨_, h2 l, rfl⟩
    | zero => rw [map_zero, zero_mul]; exact zero_mem _
    | add _ _ _ _ h h' => rw [map_add, add_mul]; exact add_mem h h'
    | smul r _ _ h => rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem (k1 r) h
  have k3 : ∀ w ∈ blowupAlg J a, w ∈ S.map (blowupAlg J a).val.toRingHom := fun w hw => by
    induction hw using Algebra.adjoin_induction with
    | mem w h =>
      obtain ⟨j, hj, h⟩ := h
      have := k2 j (hs ▸ hj)
      rwa [← h, mul_right_comm, hv, one_mul] at this
    | algebraMap r => exact k1 r
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'
  obtain ⟨w, hw, e⟩ := k3 z.1 z.2
  exact (Subtype.ext e : w = z) ▸ hw

theorem top {K B C τ σ : Type u} [CommRing B] [CommRing C] (ι : K → A) (κ : K → C) (f : A →+* B)
    (ψ : B →+* C) (hs : Function.Surjective ψ) (hκ : ∀ a, ψ (f (ι a)) = κ a) (t : τ → A) (q : σ → B)
    (c : τ) (m : σ) (tc : t c = 1) (qm : q m = 1)
    (hA : Subring.closure (Set.range ι ∪ Set.range t) = ⊤)
    (hB : ∀ S : Subring B, (∀ r, f r ∈ S) → (∀ l, q l ∈ S) → ∀ z, z ∈ S) :
    Subring.closure (Set.range κ ∪ Set.range fun e : τ × σ => ψ (f (t e.1) * q e.2)) = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨w, rfl⟩ := hs w
  refine Subring.mem_comap.1 (hB _ (fun r => ?_) (fun l => ?_) w)
  swap
  · exact Subring.mem_comap.2 (Subring.subset_closure (Or.inr ⟨(c, l), by simp [tc]⟩))
  refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (hA.ge (Subring.mem_top r)))
  rintro _ (⟨a, rfl⟩ | ⟨e, rfl⟩)
  · exact Subring.mem_comap.2 (Subring.mem_comap.2
      (Subring.subset_closure (Or.inl ⟨a, (hκ a).symm⟩)))
  · exact Subring.mem_comap.2 (Subring.mem_comap.2
      (Subring.subset_closure (Or.inr ⟨(e, m), by simp [qm]⟩)))
end Alg

variable {X X' : Scheme.{u}}

theorem chart (b : X' ⟶ X) (V : X.affineOpens) {B : CommRingCat.{u}} (f : Γ(X, V.1) ⟶ B)
    (ch : Spec B ⟶ X') [IsOpenImmersion ch] (h : ch ≫ b = Spec.map f ≫ V.2.fromSpec) :
    ∃ (hle : ch ''ᵁ ⊤ ≤ b ⁻¹ᵁ V.1) (ψ : B ≅ Γ(X', ch ''ᵁ ⊤)), f ≫ ψ.hom = b.appLE V.1 _ hle := by
  have h0 : (⊤ : (Spec B).Opens) ≤ (ch ≫ b) ⁻¹ᵁ V.1 := by
    rw [h, Scheme.Hom.comp_preimage, V.2.fromSpec_preimage_self]; exact le_rfl
  have hle : ch ''ᵁ ⊤ ≤ b ⁻¹ᵁ V.1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact h0 hz
  refine ⟨hle, (Scheme.ΓSpecIso B).symm ≪≫ (ch.appIso ⊤).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq,
    Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  have : ∀ (F : Spec B ⟶ X) (_ : F = Spec.map f ≫ V.2.fromSpec) e,
      f ≫ (Scheme.ΓSpecIso B).inv = F.appLE V.1 ⊤ e := by
    rintro _ rfl e
    rw [Scheme.Hom.comp_appLE, V.2.fromSpec_app_self, Category.assoc,
      Scheme.ΓSpecIso_inv_naturality]
    exact congrArg _ ((Spec.map f).app_eq_appLE.trans ((Spec.map f).map_appLE _ _).symm)
  exact this _ h _

theorem pull [IsIntegral X] [IsIntegral X'] (b : X' ⟶ X)
    (h : b (genericPoint X') ⤳ genericPoint X) :
    ∃ φ : X.functionField →+* X'.functionField, ∀ (V : X.Opens) (U : X'.Opens) [Nonempty V]
      [Nonempty U] (e : U ≤ b ⁻¹ᵁ V) (r : Γ(X, V)),
      φ (X.germToFunctionField V r) = X'.germToFunctionField U (b.appLE V U e r) := by
  refine ⟨(X.presheaf.stalkSpecializes h ≫ b.stalkMap _).hom, fun V U _ _ e r => ?_⟩
  have : X.germToFunctionField V ≫ X.presheaf.stalkSpecializes h ≫ b.stalkMap _ =
      b.appLE V U e ≫ X'.germToFunctionField U := by
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE,
      Category.assoc, TopCat.Presheaf.germ_res]
  exact congrArg (fun F => F.hom r) this

theorem gen [IsIntegral X] (J : X.IdealSheafData) (V : X.affineOpens) [Nonempty V.1]
    (a : Γ(X, V.1)) (h : a ≠ 0) : ∃ z, chartMap J V a z = genericPoint X := by
  have := dom (J.ideal V) a h
  have := IsAffineOpen.isOpenImmersion_fromSpec V.2
  refine ⟨(⊥ : PrimeSpectrum (blowupAlg (J.ideal V) a)), ?_⟩
  rw [← genericPoint_eq_of_isOpenImmersion V.2.fromSpec, genericPoint_eq_bot_of_affine]
  exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg _ (PrimeSpectrum.ext
    (Ideal.comap_bot_of_injective _ (inj (J.ideal V) a h))))

theorem const {Y : Scheme.{u}} (b : X' ⟶ X) (g : X ⟶ Y) (V : X.Opens) (U : X'.Opens)
    (e : U ≤ b ⁻¹ᵁ V) (a : Γ(Y, ⊤)) : b.appLE V U e ((g.appLE ⊤ V le_top).hom a) =
      ((b ≫ g).appLE ⊤ U le_top).hom a :=
  congrArg (fun F => F.hom a) (Scheme.Hom.appLE_comp_appLE b g ⊤ V U le_top e)

end RatioCharts
open RatioCharts

theorem up : ChartsOfBlowUp.{u} := by
  intro k _ X X' _ _ g τ x W t hS J σ d G hG b hb
  have key : ∀ p : X', ∃ (c : τ) (_ : Nonempty (W c).1) (s : σ → Γ(X, (W c).1)) (m : σ)
      (ch : Spec (.of (blowupAlg (J.ideal (W c)) (s m))) ⟶ X'), IsOpenImmersion ch ∧
      ch ≫ b = chartMap J (W c) (s m) ∧ p ∈ Set.range ch ∧ s m ≠ 0 ∧
      (∀ l, X.germToFunctionField (W c).1 (s l) * x c ^ d = G l) ∧
      Ideal.span (Set.range s) = J.ideal (W c) := fun p => by
    obtain ⟨c, hc⟩ := hS.cover (b p)
    have : Nonempty (W c).1 := ⟨⟨_, hc⟩⟩
    obtain ⟨s, h1, h2⟩ := hG c
    obtain ⟨ch, h3, h4⟩ := hb (W c)
    obtain ⟨⟨_, ha⟩, ⟨m, rfl⟩, z, hz⟩ := h4 _ h2 p hc
    have : Nontrivial (blowupAlg (J.ideal (W c)) (s m)) :=
      PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨z⟩
    exact ⟨c, ⟨⟨_, hc⟩⟩, s, m, ch ⟨_, ha⟩, (h3 _).1, (h3 _).2, ⟨z, hz⟩, ne0 (J.ideal (W c)) _, h1, h2⟩
  have hd : b (genericPoint X') ⤳ genericPoint X := by
    obtain ⟨c, _, s, m, ch, -, h, -, h0, -⟩ := key (genericPoint X')
    obtain ⟨z, hz⟩ := gen J (W c) (s m) h0
    rw [← hz, ← h, Scheme.Hom.comp_apply]
    exact (genericPoint_specializes (ch z)).map b.continuous
  obtain ⟨φ, hφ⟩ := pull b hd
  refine ⟨fun e => φ (x e.1 * G e.2), fun p => ?_⟩
  obtain ⟨c, _, s, m, ch, _, h, ⟨z, rfl⟩, h0, h1, h2⟩ := key p
  obtain ⟨hle, ψ0, hψ⟩ := chart b (W c) _ ch h
  obtain ⟨q, q1, q2⟩ := gens (J.ideal (W c)) (s m) s h2
  obtain ⟨r1, r2⟩ := hS.ratio c
  have hz : ch z ∈ ch ''ᵁ ⊤ := ⟨z, trivial, rfl⟩
  have : Nonempty (ch ''ᵁ ⊤) := ⟨⟨_, hz⟩⟩
  have := dom (J.ideal (W c)) (s m) h0
  obtain ⟨ψ, hs, e1⟩ : ∃ ψ : blowupAlg (J.ideal (W c)) (s m) →+* Γ(X', ch ''ᵁ ⊤),
      Function.Surjective ψ ∧ ∀ r, ψ (algebraMap _ _ r) = b.appLE (W c).1 _ hle r :=
    ⟨ψ0.hom.hom, ψ0.commRingCatIsoToRingEquiv.surjective, fun r => congrArg (fun F => F.hom r) hψ⟩
  have e2 : ∀ r, φ (X.germToFunctionField (W c).1 r) =
      X'.germToFunctionField _ (ψ (algebraMap _ _ r)) := fun r => by rw [e1, hφ _ _ hle]
  have i1 := X.germToFunctionField_injective (W c).1
  have tc : t c c = 1 := i1 (mul_right_cancel₀ r1 (by rw [r2, map_one, one_mul]))
  have qm : q m = 1 := mul_left_cancel₀
    ((map_ne_zero_iff _ (inj (J.ideal (W c)) (s m) h0)).2 h0) (by rw [q1, mul_one])
  refine ⟨(c, m), ch ''ᵁ ⊤, inferInstance, fun e => ψ (algebraMap _ _ (t c e.1) * q e.2), hz,
    (isAffineOpen_top _).image_of_isOpenImmersion ch, ⟨?_, fun e => ?_⟩, ?_⟩
  · refine (map_ne_zero φ).2 (mul_ne_zero r1 ?_)
    rw [← h1]
    exact mul_ne_zero ((map_ne_zero_iff _ i1).2 h0) (pow_ne_zero _ r1)
  · have e3 := congrArg (fun w => X'.germToFunctionField _ (ψ w)) (q1 e.2)
    simp only [map_mul, ← e2] at e3
    simp only [← h1, ← r2 e.1, map_mul, ← e2, ← e3]
    ring
  · exact top _ _ _ ψ hs (fun a => (e1 _).trans (const b g _ _ hle a)) (t c) q c m tc qm
      (hS.gen c) q2

end BlowUps
