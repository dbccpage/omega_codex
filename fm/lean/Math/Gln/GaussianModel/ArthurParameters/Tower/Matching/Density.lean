import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre.Main

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Function Variety Filter Average

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ : Type} [Group Γ] {π : P.Covering Γ}

theorem exists_euler_le (d : P.Point → P.Mod → ℝ) (W : π.Compact) (a : P.G) :
    ∃ M : ℝ, ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : P.Sheaf C} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω}
      [𝒞.Invariant Γ] (c : E.Colouring π 𝒞) {t : ℝ}, P.FlatOn π.Z E.el → (∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, c.cls x V A ≤ t * d x V * 𝒞.mass A) →
      ∀ A, c.euler W A a ≤ t * M * 𝒞.mass A := by
  obtain @⟨T, V, fin, l⟩ := W
  have map {γ : Γ} {V W : π.Compact} (u : V.V →ₗ[P.A] W.V) (l : γ • V.piece ≤ W.piece) : V.IsMap γ W u :=
    Covering.Compact.isMap_of_supp u (by simpa [inf_of_le_left l] using V.supp_le)
  refine V.devissage (P := fun V => ∀ (_ : Module.Finite P.A V) (l : P.supp V ⊆ T.base), ∃ M : ℝ, ∀ {C : Type} [SmallCategory C] [Abelian C]
    [SemiLength C] {E : P.Sheaf C} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞) {t : ℝ},
    P.FlatOn π.Z E.el → (∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, c.cls x V A ≤ t * d x V * 𝒞.mass A) → ∀ A, c.euler ⟨T, V, l⟩ A a ≤ t * M * 𝒞.mass A)
    (fun N _ n _ l => ⟨0, fun c _ _ _ A => by simp [c.euler_null (V := ⟨T, N, l⟩) A n]⟩) (fun x m g fin l' => ?_)
    (fun U N Q _ _ _ u v i s e p q _ l => ?_) fin l
  · obtain ⟨γ, m⟩ := l m
    have o : ((P.O.quot x.ideal).twist g).Over x := ⟨fin, fun a h => (Submodule.Quotient.mk_surjective x.ideal).forall.2 fun b =>
      (Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right b h)⟩
    refine ⟨d x (((P.O.quot x.ideal).twist g).twist a), fun c _ _ h A => ?_⟩
    have := h x (T.mem_Z m) (((P.O.quot x.ideal).twist g).twist a) ⟨o.1, o.2⟩ (γ⁻¹ • A)
    rwa [c.cls_twist (T.mem_Z m) o, c.euler_congr (V := π.onClosure (T.mem_Z m) o) (W := ⟨T, _, l'⟩) (u := .id) (g := 0) (γ := γ) _
      (fun _ _ h => by rwa [add_zero]) (map _ (by simpa)) (.of_bijective bijective_id), smul_inv_smul, add_zero, Colours.mass_smul] at this
  · have lU := (supp_subset_of_injective u.hom i).trans l
    have lQ := (supp_subset_of_surjective v.hom s).trans l
    obtain ⟨⟨M, p⟩, M', q⟩ := And.intro (p ‹_› lU) (q ‹_› lQ)
    refine ⟨M + M', fun c _ flat h A => ?_⟩
    rw [c.euler_add (U := ⟨T, U, lU⟩) (V := ⟨T, N, l⟩) (W := ⟨T, Q, lQ⟩) A flat (map _ (one_smul Γ _).le) (map _ (one_smul Γ _).le)
      (.of_injective i) (.of_exact e) (.of_surjective s), mul_add, add_mul]
    exact add_le_add (p c flat h A) (q c flat h A)

theorem exists_density_le {B : P.Params} [B.Good π.I] (β : B.generic.CMBound) (d : P.Point → P.Mod → ℝ) (W : π.Compact) (b : P.G) :
    ∃ M : ℝ, ∀ {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : P.Sheaf C} {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω}
      [𝒞.Invariant Γ] (c : E.Colouring π 𝒞) {t : ℝ}, E.OnGeneric B β → (∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, |c.cls x V A| ≤ t * d x V * 𝒞.mass A) →
      (c.space W b).density ≤ t * M := by
  obtain ⟨H, hH⟩ := Projective.exists_polarises (X := P)
  obtain ⟨A, good⟩ := GrMod.exists_good_sec W.V
  obtain ⟨n, gen, zero⟩ := ((hH.ample.eventually_generated 0).and <| A.eventually_all.2 fun a _ =>
    Mod.eventually_H_eq_bot β.polarises (B.polarises hH).ample β.g (b + a : P.G)).exists
  obtain ⟨m, S, e⟩ := gen.system
  obtain ⟨M, le⟩ := exists_euler_le d W (S.deg + b)
  refine ⟨Fintype.card (Fin m) * M, fun {C _ _ _ E Ω _ _ 𝒞 _} c t h l => (c.density_le W S rfl).trans
    ((mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans_eq (mul_left_comm ..))⟩
  have := c.regular
  refine c.density_le_of_euler (good E (fun x m => h.flatOn π.I x (W.supp_subset m)) _ fun a m i => ?_)
    (le c (h.flatOn π.I) fun x z V o A => le_of_abs_le (l x z V o A))
  obtain ⟨N, h, rfl⟩ := h
  rw [show S.deg + b + a = b + a + n • H by rw [e]; abel]
  exact (B.same N).H_eq_bot.1 (zero a m _ h.regular i)

end ArthurParameters.Tower.Match
