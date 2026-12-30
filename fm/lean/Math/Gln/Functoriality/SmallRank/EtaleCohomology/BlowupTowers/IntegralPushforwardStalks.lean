import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.DegreeZero
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.IntegralPushforwardStalks
variable {Λ : Type} [CommRing Λ] {S S' : SmallScheme₂}
theorem arrowHom_comp_eq_comp_of_eq {X Y Y' Z : SmallScheme₂} {f : X ⟶ Y} {f' : X ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z} {fg : X ⟶ Z} {K : D Λ X} {L : D Λ Y}
    {L' : D Λ Y'} {M : D Λ Z} {φ : DerivedArrowOver f 0 K L} {ψ : DerivedArrowOver g 0 L M} {φ' : DerivedArrowOver f' 0 K L'} {ψ' : DerivedArrowOver g' 0 L' M} {h h'}
    (e : φ.comp ψ fg 0 h = φ'.comp ψ' fg 0 h') : φ.ce ≫ ψ.ce = φ'.ce ≫ ψ'.ce := by
  rw [← DerivedArrowOver.comp_ce _ _ h (add_zero 0), ← DerivedArrowOver.comp_ce _ _ h' (add_zero 0), e]
theorem paste5 {C : Type*} [Category C] {a b c d e f h i : C} {φA : a ⟶ b} {ρy : b ⟶ c} {cM : c ⟶ d} {ρa : a ⟶ e}
    {φM : e ⟶ c} {cM' : e ⟶ f} {ψM : f ⟶ d} {cA' : a ⟶ i} {ρ' : i ⟶ f} {cA : b ⟶ h} {ψA : i ⟶ h} {ρ : h ⟶ d}
    (e1 : φA ≫ ρy = ρa ≫ φM) (e2 : φM ≫ cM = cM' ≫ ψM) (e3 : ρa ≫ cM' = cA' ≫ ρ') (e4 : φA ≫ cA = cA' ≫ ψA)
    (e5 : ψA ≫ ρ = ρ' ≫ ψM) : φA ≫ ρy ≫ cM = φA ≫ cA ≫ ρ := by
  rw [reassoc_of% e1, e2, reassoc_of% e3, reassoc_of% e4, e5]
theorem pt_push {g : S' ⟶ S} [IsIntegralHom g] {K : D Λ S'} {Q : D Λ S} {ψ : DerivedArrowOver g 0 K Q} (hψ : ψ.IsPush)
    (hK : Bdd K) {T : SmallScheme₂} (y : T ⟶ S) :
    ∃ ψy : DerivedArrowOver (pullback.snd g y) 0 ((derivedEtalePullback Λ (pullback.fst g y)).obj K) ((derivedEtalePullback Λ y).obj Q),
      IsBC ψy ψ (DerivedArrowOver.cartesianArrow (pullback.fst g y) K) (DerivedArrowOver.cartesianArrow y Q) ∧ ψy.IsPush := by
  obtain ⟨ψy, hb⟩ := exists_isBC (IsPullback.of_hasPullback g y) ψ (DerivedArrowOver.cartesianArrow _ K) (DerivedArrowOver.cartesianArrow y Q)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact ⟨ψy, hb, baseChangeAlong_integral g y _ _ _ _ hb hK hψ⟩
theorem fib_pt {g : S' ⟶ S} (y : GPt S) (x : ↥(pullback g y.x)) : g (pullback.fst g y.x x) = y.pt := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  show y.x _ = y.x _
  rw [spec_field_eq_closedPoint (pullback.snd g y.x x)]
theorem van_push {g : S' ⟶ S} [IsIntegralHom g] {K : D Λ S'} {Q : D Λ S} {ψ : DerivedArrowOver g 0 K Q} (hψ : ψ.IsPush)
    (hK : Bdd K) {T : Set S} (h : VanOn K (g ⁻¹' T)) : VanOn Q T := by
  intro y hy
  obtain ⟨ψy, -, hp⟩ := pt_push hψ hK y.x
  refine cpt_isZero_of_push hp ?_
  have hv := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst g y.x) K) h
  refine isZero_of_small _ fun x _ => hv x ?_
  show g (pullback.fst g y.x x.pt) ∈ T
  rw [fib_pt]; exact hy
theorem res_push {g : S' ⟶ S} [IsIntegralHom g] {M' A' : D Λ S'} {QM QA : D Λ S} {ψM : DerivedArrowOver g 0 M' QM}
    {ψA : DerivedArrowOver g 0 A' QA} (hM : ψM.IsPush) (hA : ψA.IsPush) (bM : Bdd M') (bA : Bdd A')
    {ρ' : DerivedArrowOver (𝟙 S') 0 A' M'} {ρ : DerivedArrowOver (𝟙 S) 0 QA QM} (w : ψA.comp ρ g 0 = ρ'.comp ψM g 0) {T : Set S}
    (h : IsRes (g ⁻¹' T) ρ') : IsRes T ρ := by
  refine ⟨van_push hA bA (by simpa [Set.preimage_compl] using h.1), fun y hy => ?_⟩
  obtain ⟨φM, coefficientChangeMap₂, pM⟩ := pt_push hM bM y.x
  obtain ⟨φA, bcA, pA⟩ := pt_push hA bA y.x
  have ca := DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst g y.x) M'
  have ca' := DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst g y.x) A'
  obtain ⟨ρa, hρa⟩ := (ca.bij (𝟙 _) (pullback.fst g y.x) (Category.id_comp _) 0 0 rfl _).2 ((DerivedArrowOver.cartesianArrow (pullback.fst g y.x) A').comp ρ' _ 0)
  have hρa' : ρa.comp (DerivedArrowOver.cartesianArrow (pullback.fst g y.x) M') (pullback.fst g y.x) 0 =
      (DerivedArrowOver.cartesianArrow (pullback.fst g y.x) A').comp ρ' (pullback.fst g y.x) 0 := hρa
  have r1 := IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.cartesianArrow (pullback.fst g y.x) M') h ca ca' hρa'.symm
  have cρ : ρa.IsCartesianOfDegree := by
    refine isCartesianOfDegree_of_isRes_univ (fun x => ?_) r1
    show g (pullback.fst g y.x x) ∈ T
    rw [fib_pt]; exact hy
  have pc : (ρa.comp φM (pullback.snd g y.x) 0).IsPush :=
    DerivedArrowOver.IsPush.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 cρ) pM _ _
  obtain ⟨ρy, hρy⟩ := (pA.bij (𝟙 _) (pullback.snd g y.x) (Category.comp_id _) 0 0 rfl _).2 (ρa.comp φM _ 0)
  have hρy' : φA.comp ρy (pullback.snd g y.x) 0 = ρa.comp φM (pullback.snd g y.x) 0 := hρy
  have cy : ρy.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp _ _ (hρy' ▸ pc) pA)
  have key : ρy.comp (DerivedArrowOver.cartesianArrow y.x QM) y.x 0 = (DerivedArrowOver.cartesianArrow y.x QA).comp ρ y.x 0 := by
    refine (pA.bij y.x _ rfl 0 0 rfl _).1 (DerivedArrowOver.eq_of_ce_eq ?_)
    have e1 := arrowHom_comp_eq_comp_of_eq hρy'
    have e2 := arrowHom_comp_eq_comp_of_eq coefficientChangeMap₂.w
    have e3 := arrowHom_comp_eq_comp_of_eq hρa'
    have e4 := arrowHom_comp_eq_comp_of_eq bcA.w
    have e5 := arrowHom_comp_eq_comp_of_eq w
    simp only [DerivedArrowOver.comp_ce]
    exact paste5 e1 e2 e3 e4 e5
  rw [← key]
  exact DerivedArrowOver.IsCartesianOfDegree.comp cy (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
end EtaleDuality.IntegralPushforwardStalks
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.PrimeToEllEtaleDegree
variable {T' T S' S : SmallScheme₂} {a' : T' ⟶ S'} {g' : T' ⟶ T} {g : S' ⟶ S} {a : T ⟶ S}
theorem pt_map (y : GPt T) (a : T ⟶ S) : (y.map a).pt = a y.pt := by
  show (y.x ≫ a) (IsLocalRing.closedPoint y.Ω) = a (y.x (IsLocalRing.closedPoint y.Ω))
  exact Scheme.Hom.comp_apply _ _ _
theorem card_fib (sq : IsPullback a' g' g a) {Ω : Type} [Field Ω] (y : Sp Ω ⟶ T) :
    Nat.card {z : Sp Ω ⟶ T' // z ≫ g' = y} = Nat.card {z : Sp Ω ⟶ S' // z ≫ g = y ≫ a} := by
  refine Nat.card_congr
    { toFun := fun z => ⟨z.1 ≫ a', by rw [Category.assoc, sq.w, ← Category.assoc, z.2]⟩
      invFun := fun z => ⟨sq.lift z.1 y z.2, sq.lift_snd _ _ _⟩
      left_inv := fun z => Subtype.ext (sq.hom_ext (by simp) (by simp [z.2]))
      right_inv := fun z => Subtype.ext (by simp) }
theorem etale_sub (sq : IsPullback a' g' g a) (U : S.Opens) (hE : Etale (g ∣_ U)) (W : T.Opens)
    (hW : ∀ x : T, x ∈ W → a x ∈ U) : Etale (g' ∣_ W) := by
  have hr : Set.range (W.ι ≫ a) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    refine hW _ ?_
    have : W.ι x ∈ Set.range W.ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have hm : IsOpenImmersion.lift U.ι (W.ι ≫ a) hr ≫ U.ι = W.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have o := (isPullback_morphismRestrict g' W).flip.paste_horiz sq
  rw [← hm] at o
  have pb := (isPullback_morphismRestrict g U).flip
  have cond : ((g' ⁻¹ᵁ W).ι ≫ a') ≫ g = ((g' ∣_ W) ≫ IsOpenImmersion.lift U.ι (W.ι ≫ a) hr) ≫ U.ι := by
    rw [o.w, Category.assoc]
  have left : IsPullback (pb.lift _ _ cond) (g' ∣_ W) (g ∣_ U) (IsOpenImmersion.lift U.ι (W.ι ≫ a) hr) := by
    refine IsPullback.of_right ?_ (pb.lift_snd _ _ cond) pb
    rw [pb.lift_fst]
    exact o
  exact MorphismProperty.of_isPullback (P := @Etale) left hE
theorem etp_baseChange (l : ℕ) (sq : IsPullback a' g' g a) (U : Set S) (hU : IsOpen U) (h : EtP l g U) :
    EtP l g' (a ⁻¹' U) := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨hE, hc⟩ := h₂ ⟨U, hU⟩ rfl
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq h₁, fun W hW => ⟨?_, fun y hy => ?_⟩⟩
  · refine etale_sub sq ⟨U, hU⟩ hE W fun x hx => ?_
    have : x ∈ (W : Set T) := hx
    rw [hW] at this
    exact this
  · rw [card_fib sq]
    have hy' : y.pt ∈ (W : Set T) := hy
    rw [hW] at hy'
    refine hc (y.map a) ?_
    rw [pt_map]
    exact hy'
theorem isUnit_natCast_of_not_dvd₅ {Λ : Type} [Field Λ] {l : ℕ} [hΛ : Coef Λ l 1] {n : ℕ} (h : ¬ l ∣ n) : IsUnit (n : Λ) := by
  refine IsUnit.mk0 _ fun h0 => h ?_
  obtain ⟨e⟩ := hΛ.iso
  have := congrArg e h0
  rw [map_natCast, map_zero, ZMod.natCast_eq_zero_iff, pow_one] at this
  exact this
end EtaleDuality.PrimeToEllEtaleDegree
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.TraceDegreeCartesian
open EtaleDuality.IntegralPushforwardStalks
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem arrowHom_comp_eq_of_eq {Z X' Y' : SmallScheme₂} {f : Z ⟶ X'} {g : X' ⟶ Y'} {fg : Z ⟶ Y'} {K : D Λ Z} {L : D Λ X'} {M : D Λ Y'}
    {φ : DerivedArrowOver f 0 K L} {ψ : DerivedArrowOver g 0 L M} {χ : DerivedArrowOver fg 0 K M} {h hk} (e : φ.comp ψ fg 0 h hk = χ) : φ.ce ≫ ψ.ce = χ.ce := by
  rw [← DerivedArrowOver.comp_ce _ _ h (add_zero 0), e]
theorem paste1 {C : Type*} [Category C] {a b c d : C} {t' : a ⟶ b} {t : b ⟶ a} {cc : a ⟶ c} {ξ : b ⟶ c} {w : c ⟶ d}
    (e1 : t' ≫ t = 𝟙 _) (e2 : t ≫ cc = ξ) : cc ≫ w = t' ≫ ξ ≫ w := by
  rw [← e2, Category.assoc, reassoc_of% e1]
theorem isCartesianOfDegree_of_points {K L : D Λ Y} (w : DerivedArrowOver (𝟙 Y) 0 K L)
    (h : ∀ x : GPt Y, ∃ (Kx : D Λ (Sp x.Ω)) (ξ : DerivedArrowOver x.x 0 Kx K), ξ.IsCartesianOfDegree ∧ (ξ.comp w x.x 0).IsCartesianOfDegree) : w.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small w fun x _ => ?_
  obtain ⟨Kx, ξ, c1, c2⟩ := h x
  have cc := DerivedArrowOver.cart_isCartesianOfDegree x.x K
  obtain ⟨θ, hθ⟩ := (cc.bij (𝟙 _) x.x (Category.id_comp _) 0 0 rfl _).2 ξ
  have hθ' : θ.comp (DerivedArrowOver.cartesianArrow x.x K) x.x 0 = ξ := hθ
  have cθ : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ'.symm ▸ c1) cc
  obtain ⟨θ', hθ₂⟩ := (cθ.bij (𝟙 _) (𝟙 _) (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.id _)
  have hθ₂' : θ'.comp θ (𝟙 _) 0 = DerivedArrowOver.id _ := hθ₂
  have cθ' : θ'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ₂'.symm ▸ DerivedArrowOver.id_isCartesianOfDegree _) cθ
  have e : (DerivedArrowOver.cartesianArrow x.x K).comp w (x.x ≫ 𝟙 Y) 0 = θ'.comp (ξ.comp w x.x 0) (x.x ≫ 𝟙 Y) 0 := by
    refine DerivedArrowOver.eq_of_ce_eq ?_
    simp only [DerivedArrowOver.comp_ce]
    exact paste1 (by rw [arrowHom_comp_eq_of_eq hθ₂', DerivedArrowOver.ce_id_eq_id]) (arrowHom_comp_eq_of_eq hθ')
  rw [e]
  exact DerivedArrowOver.IsCartesianOfDegree.comp cθ' c2 _ _
theorem isCartesianOfDegree_smul_of_isUnit {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {r : Λ} (hr : IsUnit r) {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) :
    (r • φ).IsCartesianOfDegree := by
  obtain ⟨u, rfl⟩ := hr
  refine DerivedArrowOver.isCartesianOfDegree_of_bij _ fun m k hk J => ?_
  have b := hφ.bij (𝟙 X) f (Category.id_comp f) m k hk J
  have e : (fun α : DerivedArrowOver (𝟙 X) m J K => α.comp ((u : Λ) • φ) f k) =
      (fun y => u • y) ∘ fun α : DerivedArrowOver (𝟙 X) m J K => α.comp φ f k := by
    funext α
    simp only [Function.comp, DerivedArrowOver.comp_smul, Units.smul_def]
  rw [e]
  exact (MulAction.bijective u).comp b
theorem paste2 {C : Type*} [Category C] {a b c d : C} {u : a ⟶ b} {t : b ⟶ c} {ε : c ⟶ b} {t1 : a ⟶ d} {χ : d ⟶ c}
    {ε1 : d ⟶ a} (e1 : t1 ≫ χ = u ≫ t) (e2 : ε1 ≫ u = χ ≫ ε) : u ≫ t ≫ ε = (t1 ≫ ε1) ≫ u := by
  rw [Category.assoc, e2, reassoc_of% e1]
theorem paste4 {C : Type*} [Category C] {a b c d e f : C} {φ1 : a ⟶ b} {ε1 : b ⟶ c} {uy : c ⟶ d} {χ : b ⟶ e}
    {ε : e ⟶ d} {uf : a ⟶ f} {φ : f ⟶ e} {uc : f ⟶ d} {u1 : a ⟶ c}
    (e1 : ε1 ≫ uy = χ ≫ ε) (e2 : φ1 ≫ χ = uf ≫ φ) (e3 : φ ≫ ε = uc) (e4 : uf ≫ uc = u1 ≫ uy) :
    (φ1 ≫ ε1) ≫ uy = u1 ≫ uy := by
  rw [Category.assoc, e1, reassoc_of% e2, e3, e4]
variable {c : X ⟶ Y} [IsFinite c] [Etale c] {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P} {τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P}
theorem isCartesianOfDegree_of_isUnit_card_fiber (hτ : IsTr φ τ) (ε : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)) (hε : φ.comp ε c 0 = DerivedArrowOver.u c)
    (hd : ∀ y : GPt Y, IsUnit ((Nat.card {z : Sp y.Ω ⟶ X // z ≫ c = y.x} : ℕ) : Λ)) :
    (τ.comp ε (𝟙 Y) 0).IsCartesianOfDegree := by
  refine isCartesianOfDegree_of_points _ fun y => ⟨done Λ _, DerivedArrowOver.u y.x, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩
  obtain ⟨φ1, hb1⟩ := exists_isBC_pullback_cart φ y.x
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ
  have sq := IsPullback.of_hasPullback c y.x
  have uy : (DerivedArrowOver.u (Λ := Λ) y.x).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
  obtain ⟨ε1, hε1⟩ := (uy.bij (𝟙 _) y.x (Category.id_comp _) 0 0 rfl ((derivedEtalePullback Λ y.x).obj P)).2
    ((DerivedArrowOver.cartesianArrow y.x P).comp ε y.x 0)
  have hε1' : ε1.comp (DerivedArrowOver.u y.x) y.x 0 = (DerivedArrowOver.cartesianArrow y.x P).comp ε y.x 0 := hε1
  have hφ1 : φ1.comp ε1 (pullback.snd c y.x) 0 = DerivedArrowOver.u (pullback.snd c y.x) := by
    refine (uy.bij (pullback.snd c y.x) (pullback.snd c y.x ≫ y.x) rfl 0 0 rfl _).1 (DerivedArrowOver.eq_of_ce_eq ?_)
    simp only [DerivedArrowOver.comp_ce]
    exact paste4 (arrowHom_comp_eq_comp_of_eq hε1') (arrowHom_comp_eq_comp_of_eq hb1.w) (arrowHom_comp_eq_of_eq hε)
      ((DerivedArrowOver.ce_u_comp_eq _ _ pullback.condition).trans (DerivedArrowOver.ce_u_comp_eq _ _ rfl).symm)
  have id1 : φ1.act ε1 0 = DerivedArrowOver.id _ := by
    apply comp_u_injective (pullback.snd c y.x)
    rw [DerivedArrowOver.act_comp_u, hφ1, DerivedArrowOver.id_comp]
  have ida : ∀ a : Sp y.Ω ⟶ pullback c y.x, (DerivedArrowOver.u a).act (DerivedArrowOver.id (done Λ _)) 0 = DerivedArrowOver.id _ := fun a => by
    apply comp_u_injective a
    rw [DerivedArrowOver.act_comp_u, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  have hw := (IsTr.isWt hτ y.x) φ1 _ hb1 τ1 hτ1 0 ε1
  have fin := (HH_finite_scheme_bijective_points (pullback.snd c y.x) (done Λ _) 0).1
  have : Fintype {a : Sp y.Ω ⟶ pullback c y.x // a ≫ pullback.snd c y.x = 𝟙 _} := Fintype.ofFinite _
  let eq : {a : Sp y.Ω ⟶ pullback c y.x // a ≫ pullback.snd c y.x = 𝟙 _} ≃ {z : Sp y.Ω ⟶ X // z ≫ c = y.x} :=
    { toFun := fun a => ⟨a.1 ≫ pullback.fst c y.x, by
        rw [Category.assoc, sq.w, ← Category.assoc, a.2, Category.id_comp]⟩
      invFun := fun z => ⟨sq.lift z.1 (𝟙 _) (by simpa using z.2), sq.lift_snd _ _ _⟩
      left_inv := fun a => Subtype.ext (sq.hom_ext (by simp) (by simp [a.2]))
      right_inv := fun z => Subtype.ext (by simp) }
  have hs : τ1.comp ε1 (𝟙 _) 0 = ((Nat.card {z : Sp y.Ω ⟶ X // z ≫ c = y.x} : ℕ) : Λ) • DerivedArrowOver.id _ := by
    rw [← DerivedArrowOver.act_id_map τ1 ε1 (zero_add 0), hw, ← Nat.card_congr eq]
    simp only [id1, ida, one_smul]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
  have e : (DerivedArrowOver.u y.x).comp (τ.comp ε (𝟙 Y) 0) y.x 0 = (τ1.comp ε1 (𝟙 _) 0).comp (DerivedArrowOver.u y.x) y.x 0 := by
    refine DerivedArrowOver.eq_of_ce_eq ?_
    simp only [DerivedArrowOver.comp_ce]
    exact paste2 (arrowHom_comp_eq_comp_of_eq hτ1) (arrowHom_comp_eq_comp_of_eq hε1')
  rw [e, hs, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp]
  exact isCartesianOfDegree_smul_of_isUnit (hd y) uy
end EtaleDuality.TraceDegreeCartesian
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.OpenRetractionPasting
open EtaleDuality.IntegralPushforwardStalks EtaleDuality.TraceDegreeCartesian
variable {Λ : Type} [CommRing Λ]
theorem paste6 {C : Type*} [Category C] {a b c d e : C} {ua : a ⟶ b} {ι : b ⟶ c} {θ : e ⟶ d}
    {cc : e ⟶ a} {cx : d ⟶ b} (e1 : θ ≫ cx = cc ≫ ua) :
    cc ≫ ua ≫ ι = θ ≫ cx ≫ ι := by
  rw [reassoc_of% e1]
theorem isCartesianOfDegree_of_isSub_open {E V : SmallScheme₂} {j : E ⟶ V} {T : Set V} (hj : ∀ x, j x ∉ T) {J : D Λ V}
    {ι : DerivedArrowOver (𝟙 V) 0 (done Λ V) J} (hι : IsSub T ι) : ((DerivedArrowOver.u j).comp ι j 0).IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
  have c1 := hι.2 (x.map j) (hj _)
  have c0 : ((DerivedArrowOver.cartesianArrow x.x (done Λ E)).comp (DerivedArrowOver.u j) (x.x ≫ j) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cst_isCartesianOfDegree _) _ _
  have cc := DerivedArrowOver.cart_isCartesianOfDegree (x.x ≫ j) (done Λ V)
  obtain ⟨θ, hθ⟩ := (cc.bij (𝟙 _) (x.x ≫ j) (Category.id_comp _) 0 0 rfl _).2
    ((DerivedArrowOver.cartesianArrow x.x (done Λ E)).comp (DerivedArrowOver.u j) (x.x ≫ j) 0)
  have hθ' : θ.comp (DerivedArrowOver.cartesianArrow (x.x ≫ j) (done Λ V)) (x.x ≫ j) 0 =
    (DerivedArrowOver.cartesianArrow x.x (done Λ E)).comp (DerivedArrowOver.u j) (x.x ≫ j) 0 := hθ
  have cθ : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ'.symm ▸ c0) cc
  have e : (DerivedArrowOver.cartesianArrow x.x (done Λ E)).comp ((DerivedArrowOver.u j).comp ι j 0) (x.x ≫ j) 0 =
      θ.comp ((DerivedArrowOver.cartesianArrow (x.x ≫ j) (done Λ V)).comp ι (x.x ≫ j) 0) (x.x ≫ j) 0 := by
    refine DerivedArrowOver.eq_of_ce_eq ?_
    simp only [DerivedArrowOver.comp_ce]
    exact paste6 (arrowHom_comp_eq_comp_of_eq hθ')
  rw [e]
  exact DerivedArrowOver.IsCartesianOfDegree.comp cθ c1 _ _
theorem paste7 {C : Type*} [Category C] {a b c d f h i j : C} {φE : a ⟶ b} {εu : b ⟶ c} {ε : c ⟶ d} {cG : b ⟶ f}
    {a₁ : f ⟶ d} {ε' : a ⟶ h} {ψ : h ⟶ f} {ue' : a ⟶ i} {ι' : i ⟶ h} {ag : h ⟶ d} {ug0 : i ⟶ j} {ι : j ⟶ d}
    {ug1 : a ⟶ c} {ue : c ⟶ j} (e1 : εu ≫ ε = cG ≫ a₁) (e2 : φE ≫ cG = ε' ≫ ψ) (e3 : ψ ≫ a₁ = ag)
    (e4 : ε' = ue' ≫ ι') (e5 : ι' ≫ ag = ug0 ≫ ι) (e6 : ue' ≫ ug0 = ug1 ≫ ue) (e7 : ε = ue ≫ ι) :
    φE ≫ εu ≫ ε = ug1 ≫ ε := by
  rw [e1, reassoc_of% e2, e3, e4, Category.assoc, e5, reassoc_of% e6, ← e7]
theorem paste8 {C : Type*} [Category C] {a b d f : C} {τ : a ⟶ b} {εu : b ⟶ a} {ε : a ⟶ d} {t₀ : d ⟶ f} {a₁ : f ⟶ d}
    {cG : b ⟶ f} (e1 : ε ≫ t₀ = τ ≫ cG) (e2 : εu ≫ ε = cG ≫ a₁) : ε ≫ t₀ ≫ a₁ = (τ ≫ εu) ≫ ε := by
  rw [reassoc_of% e1, Category.assoc, e2]
theorem ret_open {V V' E E' : SmallScheme₂} {g₀ : V' ⟶ V} [IsIntegralHom g₀] {e : E ⟶ V} [IsOpenImmersion e] {e' : E' ⟶ V'}
    {g₁ : E' ⟶ E} [IsFinite g₁] [Etale g₁] (sq : IsPullback e' g₁ g₀ e) {T : Set V} (hT : Set.range e = Tᶜ)
    {J : D Λ V} {J' : D Λ V'} {ι : DerivedArrowOver (𝟙 V) 0 (done Λ V) J} {ι' : DerivedArrowOver (𝟙 V') 0 (done Λ V') J'}
    (hι : IsSub T ι) (hι' : IsSub (g₀ ⁻¹' T) ι') {a : DerivedArrowOver g₀ 0 J' J} (ha : ι'.comp a g₀ 0 = (DerivedArrowOver.u g₀).comp ι g₀ 0)
    (hd : ∀ y : GPt E, IsUnit ((Nat.card {z : Sp y.Ω ⟶ E' // z ≫ g₁ = y.x} : ℕ) : Λ))
    {G : D Λ V} {ψ : DerivedArrowOver g₀ 0 J' G} (hψ : ψ.IsPush) {a₁ : DerivedArrowOver (𝟙 V) 0 G J} (h₁ : ψ.comp a₁ g₀ 0 = a) :
    ∃ t : DerivedArrowOver (𝟙 V) 0 J G, t.comp a₁ (𝟙 V) 0 = DerivedArrowOver.id J := by
  have hnT : ∀ x, e x ∉ T := fun x h => (hT ▸ Set.mem_range_self x : e x ∈ Tᶜ) h
  have hnT' : ∀ x, e' x ∉ g₀ ⁻¹' T := fun x h => hnT (g₁ x) (by
    have : e (g₁ x) = g₀ (e' x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
    rw [this]; exact h)
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = (DerivedArrowOver.u e).comp ι e 0 := ⟨_, rfl⟩
  obtain ⟨ε', hεd'⟩ : ∃ ε', ε' = (DerivedArrowOver.u e').comp ι' e' 0 := ⟨_, rfl⟩
  have cε : ε.IsCartesianOfDegree := hεd ▸ isCartesianOfDegree_of_isSub_open hnT hι
  have cε' : ε'.IsCartesianOfDegree := hεd' ▸ isCartesianOfDegree_of_isSub_open hnT' hι'
  have bJ' : Bdd J' := by
    obtain ⟨n, hn⟩ := bounded_single₂ (one Λ V')
    exact ⟨n, hι'.isGE n⟩
  have hvG : VanOn G T := van_push hψ bJ' hι'.1
  have hrc : (Set.range e)ᶜ = T := by rw [hT, compl_compl]
  obtain ⟨φE, hb⟩ := exists_isBC sq ψ ε' (DerivedArrowOver.cartesianArrow e G) cε' (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have pE : φE.IsPush := baseChangeAlong_integral g₀ e _ _ _ _ hb bJ' hψ
  obtain ⟨τ, hτ, -⟩ := exists_isTr g₁ pE
  obtain ⟨t₀, ht₀⟩ := (key_bij_3g e G (hrc ▸ hvG) ε cε 0).2 (τ.comp (DerivedArrowOver.cartesianArrow e G) e 0)
  have ht₀' : ε.comp t₀ e 0 = τ.comp (DerivedArrowOver.cartesianArrow e G) e 0 := ht₀
  obtain ⟨εu, hεu⟩ := (cε.bij (𝟙 _) e (Category.id_comp _) 0 0 rfl _).2 ((DerivedArrowOver.cartesianArrow e G).comp a₁ e 0)
  have hεu' : εu.comp ε e 0 = (DerivedArrowOver.cartesianArrow e G).comp a₁ e 0 := hεu
  have hε : φE.comp εu g₁ 0 = DerivedArrowOver.u g₁ := by
    refine (cε.bij g₁ (g₁ ≫ e) rfl 0 0 rfl _).1 (DerivedArrowOver.eq_of_ce_eq ?_)
    simp only [DerivedArrowOver.comp_ce]
    have e7 : ε.ce = (DerivedArrowOver.u e).ce ≫ ι.ce := by rw [hεd, DerivedArrowOver.comp_ce]
    have e4 : ε'.ce = (DerivedArrowOver.u e').ce ≫ ι'.ce := by rw [hεd', DerivedArrowOver.comp_ce]
    rw [Category.assoc]
    exact paste7 (arrowHom_comp_eq_comp_of_eq hεu') (arrowHom_comp_eq_comp_of_eq hb.w) (arrowHom_comp_eq_of_eq h₁) e4 (arrowHom_comp_eq_comp_of_eq ha)
      ((DerivedArrowOver.ce_u_comp_eq _ _ sq.w).trans (DerivedArrowOver.ce_u_comp_eq _ _ rfl).symm) e7
  have cD : (τ.comp εu (𝟙 E) 0).IsCartesianOfDegree := isCartesianOfDegree_of_isUnit_card_fiber hτ εu hε hd
  have eu : ε.comp (t₀.comp a₁ (𝟙 V) 0) (e ≫ 𝟙 V) 0 = (τ.comp εu (𝟙 E) 0).comp ε (e ≫ 𝟙 V) 0 (by simp) := by
    refine DerivedArrowOver.eq_of_ce_eq ?_
    simp only [DerivedArrowOver.comp_ce]
    exact paste8 (arrowHom_comp_eq_comp_of_eq ht₀') (arrowHom_comp_eq_comp_of_eq hεu')
  have cu : (t₀.comp a₁ (𝟙 V) 0).IsCartesianOfDegree := by
    refine isCartesianOfDegree_of_open_of_vanOn _ e ε cε ?_ (hrc ▸ hι.1) hι.1 (T := T) fun x hx => ?_
    · rw [eu]
      exact DerivedArrowOver.IsCartesianOfDegree.comp cD cε _ _
    · have h : x ∈ T := hrc ▸ hx
      simpa using h
  obtain ⟨v, hv⟩ := (cu.bij (𝟙 _) (𝟙 _) (Category.id_comp _) 0 0 rfl _).2 (DerivedArrowOver.id J)
  have hv' : v.comp (t₀.comp a₁ (𝟙 V) 0) (𝟙 V) 0 = DerivedArrowOver.id J := hv
  refine ⟨v.comp t₀ (𝟙 V) 0, DerivedArrowOver.eq_of_ce_eq ?_⟩
  have := arrowHom_comp_eq_of_eq hv'
  simp only [DerivedArrowOver.comp_ce] at this ⊢
  rw [Category.assoc, this]
end EtaleDuality.OpenRetractionPasting
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.InjectiveOfRetraction
open EtaleDuality.IntegralPushforwardStalks EtaleDuality.TraceDegreeCartesian
section cat
variable {C : Type*} [Category C] {a b c d e f : C}
theorem paste_a {ψ : a ⟶ b} {φG : b ⟶ c} {bq : c ⟶ d} {φ' : a ⟶ e} {ψM : e ⟶ c} {ag : a ⟶ f} {φ : f ⟶ d} {a₁ : b ⟶ f}
    {bb : e ⟶ d} (e1 : ψ ≫ φG = φ' ≫ ψM) (e2 : ψM ≫ bq = bb) (e3 : φ' ≫ bb = ag ≫ φ) (e4 : ψ ≫ a₁ = ag) :
    ψ ≫ φG ≫ bq = ψ ≫ a₁ ≫ φ := by
  rw [reassoc_of% e1, e2, e3, reassoc_of% e4]
theorem paste_b {φ : a ⟶ b} {tM : b ⟶ c} {bq : c ⟶ b} {t : a ⟶ d} {φG : d ⟶ c} {a₁ : d ⟶ a}
    (e1 : φ ≫ tM = t ≫ φG) (e2 : φG ≫ bq = a₁ ≫ φ) (e3 : t ≫ a₁ = 𝟙 _) : φ ≫ tM ≫ bq = φ ≫ 𝟙 _ := by
  rw [reassoc_of% e1, e2, reassoc_of% e3, Category.comp_id]
theorem paste_c {ψA : a ⟶ b} {β : b ⟶ c} {ρ : c ⟶ d} {ρQ : b ⟶ e} {bq : e ⟶ d} {α : a ⟶ c} {ρ' : a ⟶ f} {ψM : f ⟶ e}
    {bb : f ⟶ d} (e1 : ψA ≫ β = α) (e2 : α ≫ ρ = ρ' ≫ bb) (e3 : ψA ≫ ρQ = ρ' ≫ ψM) (e4 : ψM ≫ bq = bb) :
    ψA ≫ β ≫ ρ = ψA ≫ ρQ ≫ bq := by
  rw [reassoc_of% e1, e2, reassoc_of% e3, e4]
theorem paste_d {tA : a ⟶ b} {β : b ⟶ a} {ρ : a ⟶ c} {ρQ : b ⟶ d} {bq : d ⟶ c} {tM : c ⟶ d}
    (e1 : tA ≫ ρQ = ρ ≫ tM) (e2 : β ≫ ρ = ρQ ≫ bq) (e3 : tM ≫ bq = 𝟙 _) : tA ≫ β ≫ ρ = ρ ≫ 𝟙 _ := by
  rw [e2, reassoc_of% e1, e3]
end cat
variable {Λ : Type} [CommRing Λ] {S S' : SmallScheme₂}
theorem isClosed_of_mixedExtension {P N : Set S} (x : MixedExtension Λ S P N) : IsClosed P := by
  have : IsOpen (Pᶜ) := x.hk ▸ x.k.isOpenEmbedding.isOpen_range
  exact isOpen_compl_iff.1 this
theorem inj_of_ret {P N : Set S} {g : S' ⟶ S} [IsIntegralHom g] (x' : MixedExtension Λ S' (g ⁻¹' P) (g ⁻¹' N)) (x : MixedExtension Λ S P N)
    (hN : IsClosed N) {α : DerivedArrowOver g 0 x'.A x.A} {g₀ : x'.V ⟶ x.V} (w : g₀ ≫ x.k = x'.k ≫ g) {a : DerivedArrowOver g₀ 0 x'.J x.J}
    {b : DerivedArrowOver g 0 x'.M x.M} (e2 : x'.φ.comp b (x'.k ≫ g) 0 = a.comp x.φ (x'.k ≫ g) 0 w)
    (e3 : α.comp x.ρ g 0 = x'.ρ.comp b g 0) (bJ : Bdd x'.J) {G : D Λ x.V} {ψ : DerivedArrowOver g₀ 0 x'.J G} (hψ : ψ.IsPush)
    {a₁ : DerivedArrowOver (𝟙 x.V) 0 G x.J} (h₁ : ψ.comp a₁ g₀ 0 = a) {t : DerivedArrowOver (𝟙 x.V) 0 x.J G} (ht : t.comp a₁ (𝟙 x.V) 0 = DerivedArrowOver.id _)
    {B : SmallScheme₂} (p : S ⟶ B) (L : D Λ B) (m : ℤ) (c : DerivedArrowOver p m x.A L) (hc : α.comp c (g ≫ p) m = 0) : c = 0 := by
  have bM : Bdd x'.M := x'.hφ.bdd bJ
  have bA : Bdd x'.A := by
    obtain ⟨n, hn⟩ := bM
    exact ⟨n, x'.hρ.isGE n⟩
  obtain ⟨QM, ψM, hM, -, -⟩ := exists_push_integral (Λ := Λ) g x'.M
  obtain ⟨QA, ψA, hA, -, -⟩ := exists_push_integral (Λ := Λ) g x'.A
  obtain ⟨φG, hφG⟩ := (hψ.bij x.k (g₀ ≫ x.k) rfl 0 0 rfl QM).2 (x'.φ.comp ψM (g₀ ≫ x.k) 0 w.symm)
  have hφG' : ψ.comp φG (g₀ ≫ x.k) 0 = x'.φ.comp ψM (g₀ ≫ x.k) 0 w.symm := hφG
  obtain ⟨bq, hbq⟩ := (hM.bij (𝟙 S) g (Category.comp_id _) 0 0 rfl x.M).2 b
  have hbq' : ψM.comp bq g 0 = b := hbq
  obtain ⟨tM, htM⟩ := (x.hφ.bij (𝟙 S) x.k (Category.comp_id _) 0 0 rfl QM).2 (t.comp φG x.k 0)
  have htM' : x.φ.comp tM x.k 0 = t.comp φG x.k 0 := htM
  have sA : φG.comp bq x.k 0 = a₁.comp x.φ x.k 0 := by
    refine (hψ.bij x.k (g₀ ≫ x.k) rfl 0 0 rfl x.M).1 (DerivedArrowOver.eq_of_ce_eq ?_)
    simp only [DerivedArrowOver.comp_ce]
    exact paste_a (arrowHom_comp_eq_comp_of_eq hφG') (arrowHom_comp_eq_of_eq hbq') (arrowHom_comp_eq_comp_of_eq e2) (arrowHom_comp_eq_of_eq h₁)
  have ht' : t.ce ≫ a₁.ce = 𝟙 _ := by rw [arrowHom_comp_eq_of_eq ht, DerivedArrowOver.ce_id_eq_id]
  have sB : tM.comp bq (𝟙 S) 0 = DerivedArrowOver.id x.M := by
    refine (x.hφ.bij (𝟙 S) x.k (Category.comp_id _) 0 0 rfl x.M).1 (DerivedArrowOver.eq_of_ce_eq ?_)
    simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id]
    exact paste_b (arrowHom_comp_eq_comp_of_eq htM') (arrowHom_comp_eq_comp_of_eq sA) ht'
  obtain ⟨ρQ, hρQ⟩ := (hA.bij (𝟙 S) g (Category.comp_id _) 0 0 rfl QM).2 (x'.ρ.comp ψM g 0)
  have hρQ' : ψA.comp ρQ g 0 = x'.ρ.comp ψM g 0 := hρQ
  obtain ⟨β, hβ⟩ := (hA.bij (𝟙 S) g (Category.comp_id _) 0 0 rfl x.A).2 α
  have hβ' : ψA.comp β g 0 = α := hβ
  have sC : β.comp x.ρ (𝟙 S) 0 = ρQ.comp bq (𝟙 S) 0 := by
    refine (hA.bij (𝟙 S) g (Category.comp_id _) 0 0 rfl x.M).1 (DerivedArrowOver.eq_of_ce_eq ?_)
    simp only [DerivedArrowOver.comp_ce]
    exact paste_c (arrowHom_comp_eq_of_eq hβ') (arrowHom_comp_eq_comp_of_eq e3) (arrowHom_comp_eq_comp_of_eq hρQ') (arrowHom_comp_eq_of_eq hbq')
  have hres : IsRes (P ∩ N) ρQ := res_push hM hA bM bA hρQ' x'.hρ
  have hT : IsClosed (P ∩ N) := (isClosed_of_mixedExtension x).inter hN
  obtain ⟨tA, htA, -⟩ := IsRes.lift tM x.hρ hres hT (fun _ h => h)
  have sD : tA.comp β (𝟙 S) 0 = DerivedArrowOver.id x.A := by
    refine (IsRes.lift (DerivedArrowOver.id x.M) x.hρ x.hρ hT (fun _ h => h)).unique (DerivedArrowOver.eq_of_ce_eq ?_) ?_
    · simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id]
      rw [Category.assoc]
      exact paste_d (arrowHom_comp_eq_comp_of_eq htA) (arrowHom_comp_eq_comp_of_eq sC) (by rw [arrowHom_comp_eq_of_eq sB, DerivedArrowOver.ce_id_eq_id])
    · rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  have sE : β.comp c p m = 0 := by
    refine (hA.bij p (g ≫ p) rfl m m (zero_add m) L).1 ?_
    show ψA.comp (β.comp c p m) (g ≫ p) m = ψA.comp 0 (g ≫ p) m
    rw [DerivedArrowOver.comp_zero, ← hc, ← hβ', ← DerivedArrowOver.comp_assoc ψA β c (Category.comp_id _) (Category.id_comp _) rfl (add_zero 0) (zero_add m) (zero_add m)]
  have := DerivedArrowOver.comp_assoc tA β c (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (zero_add m) (zero_add m)
  rw [sD, sE, DerivedArrowOver.id_comp, DerivedArrowOver.comp_zero] at this
  exact this
end EtaleDuality.InjectiveOfRetraction
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
theorem stInj (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] : StInj Λ l := by
  refine ⟨?_, fun S S' T T' g g' a' a U sq hU h => PrimeToEllEtaleDegree.etp_baseChange l sq U hU h⟩
  intro S S' P N P' N' x' x g α U hN hP' hN' hα hU hsub hE B p L m c hc
  subst hP' hN'
  obtain ⟨g₀, w, a, b, e1, e2, e3⟩ := hα
  have sqV : IsPullback x'.k g₀ g x.k := by
    refine (IsOpenImmersion.isPullback g₀ x'.k x.k g w.symm ?_).flip
    refine SetLike.coe_injective ?_
    show g ⁻¹' Set.range x.k = Set.range x'.k
    rw [x.hk, x'.hk, Set.preimage_compl]
  have fg : IsFinite g := hE.1
  have fg₀ : IsFinite g₀ := MorphismProperty.of_isPullback (P := @IsFinite) sqV fg
  obtain ⟨hEt, hcnt⟩ := hE.2 ⟨U, hU⟩ rfl
  let W₁ : x.V.Opens := ⟨(x.k ⁻¹' N)ᶜ, (hN.preimage x.k.continuous).isOpen_compl⟩
  have hW : ∀ v : x.V, v ∈ W₁ → x.k v ∈ U := fun v hv => by
    refine hsub fun h => ?_
    rcases h with h | h
    · have : x.k v ∈ Pᶜ := x.hk ▸ Set.mem_range_self v
      exact this h
    · exact hv h
  have etg : Etale (g₀ ∣_ W₁) := PrimeToEllEtaleDegree.etale_sub sqV ⟨U, hU⟩ hEt W₁ hW
  have sq1 := (isPullback_morphismRestrict g₀ W₁).flip
  have fg₁ : IsFinite (g₀ ∣_ W₁) := MorphismProperty.of_isPullback (P := @IsFinite) sq1 fg₀
  have hT : Set.range W₁.ι = (x.k ⁻¹' N)ᶜ := Scheme.Opens.range_ι _
  have hs : g₀ ⁻¹' (x.k ⁻¹' N) = x'.k ⁻¹' (g ⁻¹' N) := by
    ext v
    show x.k (g₀ v) ∈ N ↔ g (x'.k v) ∈ N
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, w]
  have hι' : IsSub (g₀ ⁻¹' (x.k ⁻¹' N)) x'.ι := hs ▸ x'.hι
  have hd : ∀ y : GPt W₁, IsUnit ((Nat.card {z : Sp y.Ω ⟶ (g₀ ⁻¹ᵁ W₁ : SmallScheme₂) // z ≫ (g₀ ∣_ W₁) = y.x} : ℕ) : Λ) := by
    intro y
    rw [PrimeToEllEtaleDegree.card_fib sq1, PrimeToEllEtaleDegree.card_fib sqV]
    refine PrimeToEllEtaleDegree.isUnit_natCast_of_not_dvd₅ (l := l) (hcnt ((y.map W₁.ι).map x.k) ?_)
    rw [PrimeToEllEtaleDegree.pt_map, PrimeToEllEtaleDegree.pt_map]
    refine hW _ ?_
    have : W₁.ι y.pt ∈ Set.range W₁.ι := Set.mem_range_self _
    rwa [Scheme.Opens.range_ι] at this
  have bJ : Bdd x'.J := by
    obtain ⟨n, hn⟩ := bounded_single₂ (one Λ x'.V)
    exact ⟨n, x'.hι.isGE n⟩
  obtain ⟨G, ψ, hψ, -, -⟩ := exists_push_integral (Λ := Λ) g₀ x'.J
  obtain ⟨a₁, h₁⟩ := (hψ.bij (𝟙 _) g₀ (Category.comp_id _) 0 0 rfl x.J).2 a
  obtain ⟨t, ht⟩ := OpenRetractionPasting.ret_open sq1 hT x.hι hι' e1 hd hψ h₁
  exact InjectiveOfRetraction.inj_of_ret x' x hN w e2 e3 bJ hψ h₁ ht p L m c hc
end EtaleDuality
end
end
