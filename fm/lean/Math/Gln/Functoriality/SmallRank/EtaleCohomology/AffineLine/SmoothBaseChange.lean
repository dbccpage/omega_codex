import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleLocal
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X X₁ X₂ Y S S₁ S₂ T : SmallScheme₂}

theorem isBC_paste {p : X ⟶ S} {p₁ : X₁ ⟶ S₁} {p₂ : X₂ ⟶ S₂} {a : X₁ ⟶ X} {b : S₁ ⟶ S} {a' : X₂ ⟶ X₁}
    {b' : S₂ ⟶ S₁} {n : ℤ} {K : D Λ X} {L : D Λ S} {K₁ : D Λ X₁} {L₁ : D Λ S₁} {K₂ : D Λ X₂} {L₂ : D Λ S₂}
    {φ : DerivedArrowOver p n K L} {φ₁ : DerivedArrowOver p₁ n K₁ L₁} {φ₂ : DerivedArrowOver p₂ n K₂ L₂} {ψ : DerivedArrowOver a 0 K₁ K} {χ : DerivedArrowOver b 0 L₁ L}
    {ψ' : DerivedArrowOver a' 0 K₂ K₁} {χ' : DerivedArrowOver b' 0 L₂ L₁} (h : IsBC φ₁ φ ψ χ) (h' : IsBC φ₂ φ₁ ψ' χ') :
    IsBC φ₂ φ (ψ'.comp ψ (a' ≫ a) 0) (χ'.comp χ (b' ≫ b) 0) := by
  refine ⟨h'.sq.paste_horiz h.sq, h'.c₁.comp h.c₁ _ _, h'.c₂.comp h.c₂ _ _, ?_⟩
  have e2 : (a' ≫ p₁) ≫ b = (a' ≫ a) ≫ p := by
    rw [Category.assoc, ← h.sq.w, Category.assoc]
  have e3 : a' ≫ a ≫ p = (a' ≫ a) ≫ p := (Category.assoc _ _ _).symm
  have A1 := DerivedArrowOver.comp_assoc φ₂ χ' χ h'.sq.w.symm rfl e2 (add_zero n) (add_zero 0) (add_zero n)
  have A2 := DerivedArrowOver.comp_assoc ψ' φ₁ χ rfl h.sq.w.symm e2 (zero_add n) (add_zero n) (add_zero n)
  have A3 := DerivedArrowOver.comp_assoc ψ' ψ φ rfl rfl rfl (add_zero 0) (zero_add n) (zero_add n)
  rw [← A1, h'.w, A2, h.w]
  rw [A3]

theorem bcAlong_comp_of_isPullback {p : X ⟶ S} {p₁ : X₁ ⟶ S₁} {a : X₁ ⟶ X} {b : S₁ ⟶ S} (sq : IsPullback a p₁ p b)
    {b' : S₂ ⟶ S₁} (h : BCAlong Λ p b) (h' : BCAlong Λ p₁ b') : BCAlong Λ p (b' ≫ b) := by
  intro X' p' g' n K L K' L' φ' φ ψ χ hbc hK hφ
  obtain ⟨φ₁, h1⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow a K) (DerivedArrowOver.cartesianArrow b L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p1 : φ₁.IsPush := h _ _ _ _ h1 hK hφ
  have hw : g' ≫ p = (p' ≫ b') ≫ b := by rw [hbc.sq.w, Category.assoc]
  let a' : X' ⟶ X₁ := sq.lift g' (p' ≫ b') hw
  have ha : a' ≫ a = g' := sq.lift_fst _ _ _
  have hp : a' ≫ p₁ = p' ≫ b' := sq.lift_snd _ _ _
  have sq' : IsPullback a' p' p₁ b' := by
    refine IsPullback.of_right ?_ hp sq
    rw [ha]; exact hbc.sq
  obtain ⟨ψ', hψ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a K).bij a' g' ha 0 0 (add_zero 0) K').2 ψ
  obtain ⟨χ', hχ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree b L).bij b' (b' ≫ b) rfl 0 0 (add_zero 0) L').2 χ
  dsimp only at hψ' hχ'
  have c1 : ψ'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hψ' ▸ hbc.c₁) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have c2 : χ'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hχ' ▸ hbc.c₂) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have e1 : (a' ≫ p₁) ≫ b = g' ≫ p := by rw [hp, hw, Category.assoc]
  have e2 : a' ≫ a ≫ p = g' ≫ p := by rw [← Category.assoc, ha]
  have e3 : a ≫ p = p₁ ≫ b := sq.w
  have w : φ'.comp χ' (a' ≫ p₁) n hp.symm = ψ'.comp φ₁ (a' ≫ p₁) n := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree b L).bij (a' ≫ p₁) (g' ≫ p) e1 n n (add_zero n) K').1
    beta_reduce
    have A1 := DerivedArrowOver.comp_assoc φ' χ' (DerivedArrowOver.cartesianArrow b L) hp.symm rfl e1 (add_zero n) (add_zero 0) (add_zero n)
    have A2 := DerivedArrowOver.comp_assoc ψ' φ₁ (DerivedArrowOver.cartesianArrow b L) rfl e3.symm e1 (zero_add n) (add_zero n) (add_zero n)
    have A3 := DerivedArrowOver.comp_assoc ψ' (DerivedArrowOver.cartesianArrow a K) φ ha rfl rfl (add_zero 0) (zero_add n) (zero_add n)
    rw [A1, hχ', hbc.w, A2, h1.w, ← A3, hψ']
  exact h' φ' φ₁ ψ' χ' ⟨sq', c1, c2, w⟩ ((DerivedArrowOver.cart_isCartesianOfDegree a K).bdd hK) p1

theorem bcAlong_of_etale_local {p : Y ⟶ S} {g : T ⟶ S}
    (h : ∀ t : T, ∃ (U : SmallScheme₂) (u : U ⟶ T) (_ : Etale u), t ∈ Set.range u ∧ BCAlong Λ p (u ≫ g)) : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ hbc hK hφ
  refine DerivedArrowOver.isPush_of_cover φ' (hbc.c₁.bdd hK) fun t => ?_
  obtain ⟨U, u, hu, ht, hU⟩ := h t
  have sq2 := IsPullback.of_hasPullback p' u
  obtain ⟨φ'', h2⟩ := exists_isBC sq2 φ' (DerivedArrowOver.cartesianArrow (pullback.fst p' u) K') (DerivedArrowOver.cartesianArrow u L') (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact ⟨U, _, u, hu, _, _, _, _, φ'', _, _, ht, h2, hU φ'' φ _ _ (isBC_paste hbc h2) hK hφ⟩

theorem bcAlong_of_isPullback {p : Y ⟶ S} {g : T ⟶ S} {p₀ : X ⟶ T} {g₀ : X ⟶ Y} (sq : IsPullback g₀ p₀ p g)
    (h : ∀ ⦃n : ℤ⦄ ⦃K : D Λ Y⦄ ⦃L : D Λ S⦄ ⦃K' : D Λ X⦄ ⦃L' : D Λ T⦄
      (φ' : DerivedArrowOver p₀ n K' L') (φ : DerivedArrowOver p n K L) (ψ : DerivedArrowOver g₀ 0 K' K) (χ : DerivedArrowOver g 0 L' L),
      IsBC φ' φ ψ χ → Bdd K → φ.IsPush → φ'.IsPush) : BCAlong Λ p g := by
  intro X' p' g' n K L K' L' φ' φ ψ χ hbc hK hφ
  obtain ⟨φ₀, h0⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g₀ K) χ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hbc.c₂
  have p0 : φ₀.IsPush := h φ₀ φ _ χ h0 hK hφ
  let e : X' ⟶ X := sq.lift g' p' hbc.sq.w
  have he₁ : e ≫ g₀ = g' := sq.lift_fst _ _ _
  have he₂ : e ≫ p₀ = p' := sq.lift_snd _ _ _
  have hiso : IsIso e := by
    let e' : X ⟶ X' := hbc.sq.lift g₀ p₀ sq.w
    refine ⟨e', hbc.sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩ <;> simp [e', e]
  obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g₀ K).bij e g' he₁ 0 0 (add_zero 0) K').2 ψ
  dsimp only at hε
  have cε : ε.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hε ▸ hbc.c₁) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pε : ε.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ε).2 cε
  have key : ε.comp φ₀ p' n he₂ = φ' := by
    apply (hbc.c₂.bij p' (g' ≫ p) hbc.sq.w.symm n n (add_zero n) K').1
    beta_reduce
    have e1 : p' ≫ g = g' ≫ p := hbc.sq.w.symm
    have A1 := DerivedArrowOver.comp_assoc ε φ₀ χ he₂ sq.w.symm e1 (zero_add n) (add_zero n) (add_zero n)
    have A3 := DerivedArrowOver.comp_assoc ε (DerivedArrowOver.cartesianArrow g₀ K) φ he₁ rfl rfl (add_zero 0) (zero_add n) (zero_add n)
    rw [A1, h0.w, ← A3, hε, hbc.w]
  rw [← key]
  exact pε.comp p0 _ _

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X S S' : SmallScheme₂} {l k : ℕ}

theorem isIso_map_homOfLE_op {P C : Type*} [Preorder P] [Category* C] {a b : P} (h : a ≤ b) (h' : b ≤ a) (F : Pᵒᵖ ⥤ C) :
    IsIso (F.map (homOfLE h).op) := by
  have : IsIso (homOfLE h) := ⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  infer_instance

theorem exists_open_smoothOfRelativeDimension (f : X ⟶ S) [Smooth f] (x : X) :
    ∃ (V : X.Opens) (d : ℕ), x ∈ V ∧ SmoothOfRelativeDimension d (V.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := Smooth.exists_isStandardSmooth f x
  have hd : ∃ d, (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d := by
    let _ := (f.appLE U V e).hom.toAlgebra
    have h' : Algebra.IsStandardSmooth _ _ := h
    obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h'.out
    exact ⟨P.dimension, P.isStandardSmoothOfRelativeDimension rfl⟩
  obtain ⟨d, hd⟩ := hd
  refine ⟨V, d, hx, ⟨fun y => ?_⟩⟩
  have hV' : IsAffine V.toScheme := hV
  have e' : (⊤ : V.toScheme.Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ U := by
    intro z _
    exact e z.2
  have e₁ : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  refine ⟨U, hU, ⊤, isAffineOpen_top _, trivial, e', ?_⟩
  have hc : (V.ι ≫ f).appLE U ⊤ e' = f.appLE U V e ≫ V.ι.appLE V ⊤ e₁ := by
    rw [Scheme.Hom.appLE_comp_appLE]
  have hi : IsIso (V.ι.appLE V ⊤ e₁) := by
    rw [Scheme.Opens.ι_appLE]
    have : V ≤ V.ι ''ᵁ ⊤ := by simp
    exact isIso_map_homOfLE_op _ this _
  rw [hc, CommRingCat.hom_comp]
  have := RingHom.IsStandardSmoothOfRelativeDimension.comp
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv (asIso (V.ι.appLE V ⊤ e₁)).commRingCatIsoToRingEquiv) hd
  rw [zero_add] at this
  exact this

def SmoothBaseChangeAffineLine (Λ : Type) [CommRing Λ] (l k : ℕ) : Prop :=
  ∀ ⦃S S' : SmallScheme₂⦄ [IsQuasiCompactSeparated S] [IsQuasiCompactSeparated S'], Inv l S → ∀ (Q : P1 S) {ζ : Γ(S, ⊤)}, Prim (l ^ k) ζ → ∀ g : S' ⟶ S,
    BCAlong Λ g (Q.j ≫ Q.p)

theorem exists_isAff_bcAlong (H : SmoothBaseChangeAffineLine Λ l k) (d : ℕ) : ∀ (S : SmallScheme₂) [IsQuasiCompactSeparated S], Inv l S → ∀ {ζ : Γ(S, ⊤)}, Prim (l ^ k) ζ →
    ∃ (A : SmallScheme₂) (a : A ⟶ S) (t : Fin d → Γ(A, ⊤)), IsAff a t ∧ ∀ (S' : SmallScheme₂) [IsQuasiCompactSeparated S'] (g : S' ⟶ S), BCAlong Λ g a := by
  induction d with
  | zero =>
    intro S _ _ ζ _
    refine ⟨S, 𝟙 S, Fin.elim0, fun T g s => ?_, fun S' _ g => baseChangeAlong_etale g (𝟙 S)⟩
    exact ⟨g, ⟨Category.comp_id _, fun i => i.elim0⟩, fun y hy => by simpa using hy.1⟩
  | succ d ih =>
    intro S _ hl ζ hζ
    obtain ⟨A, a, t, ha, hb⟩ := ih S hl hζ
    have := ha.isAffineHom
    have qa : IsQuasiCompactSeparated A := IsQuasiCompactSeparated.of_hom a
    obtain ⟨Q⟩ := P1.nonempty A
    refine ⟨Q.A, (Q.j ≫ Q.p) ≫ a, _, ha.succ Q.a1, fun S' _ g => ?_⟩
    have sq := IsPullback.of_hasPullback g a
    have : IsQuasiCompactSeparated (pullback g a) := IsQuasiCompactSeparated.of_hom (pullback.fst g a)
    exact bcAlong_comp_of_isPullback sq (hb S' g) (H (hl.pull a) Q (hζ.fn a) (pullback.snd g a))

theorem smooth_prim (H : SmoothBaseChangeAffineLine Λ l k) [IsQuasiCompactSeparated S] [IsQuasiCompactSeparated S'] (hl : Inv l S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ)
    (g : S' ⟶ S) (f : X ⟶ S) [Smooth f] : BCAlong Λ g f := by
  apply bcAlong_of_etale_local
  intro x
  obtain ⟨V, d, hx, hV⟩ := exists_open_smoothOfRelativeDimension f x
  obtain ⟨A, a, t, ha, hb⟩ := exists_isAff_bcAlong H d S hl hζ
  obtain ⟨U, e, hxU, -, he, hea⟩ := exists_chart (V.ι ≫ f) ha (⟨x, hx⟩ : V)
  refine ⟨U, U.ι ≫ V.ι, inferInstance, ⟨⟨⟨x, hx⟩, hxU⟩, rfl⟩, ?_⟩
  have e₁ : (U.ι ≫ V.ι) ≫ f = e ≫ a := by rw [hea, Category.assoc]
  rw [e₁]
  exact bcAlong_comp_of_isPullback (IsPullback.of_hasPullback g a) (hb S' g) (baseChangeAlong_etale _ e)

end EtaleCohomologyTheory
end
end
