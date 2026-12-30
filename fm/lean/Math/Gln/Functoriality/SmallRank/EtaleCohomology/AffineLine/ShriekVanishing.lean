import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekFunctoriality
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.Sections
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.GysinMap
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.RootOfUnityCover
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.SmoothBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.InductionLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CoordinateIndependence
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.SelfInjectivity
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ZeroDual
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.EtaleTransfer
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S S' : SmallScheme₂}

theorem Prim.isUnit_prime_pow_of_prim {R : Type} [CommRing R] {l k : ℕ} (hl : l.Prime) (hk : 0 < k) {ζ : R} (h : Prim (l ^ k) ζ) :
    IsUnit ((l ^ k : ℕ) : R) := by
  rw [Nat.cast_pow]
  refine IsUnit.pow _ ?_
  by_contra hn
  obtain ⟨m, hm, hlm⟩ := exists_max_ideal_of_mem_nonunits hn
  have := Fact.mk hl
  have : Nontrivial (R ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  have : CharP (R ⧸ m) l := (CharP.charP_iff_prime_eq_zero hl).2 (by
    rw [← map_natCast (Ideal.Quotient.mk m)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hlm)
  have h' := h.map (Ideal.Quotient.mk m)
  have h1 := (h'.2 1 one_pos (Nat.one_lt_pow hk.ne' hl.one_lt)).pow (l ^ k)
  rw [pow_one, sub_pow_char_pow, h'.1, one_pow, sub_self] at h1
  exact not_isUnit_zero h1

theorem fn_neg₂ (a : X ⟶ Y) (x : Γ(Y, ⊤)) : fn a (-x) = -fn a x := by simp [fn]
theorem basicOpen_neg_section (t : Γ(X, ⊤)) : X.basicOpen (-t) = X.basicOpen t := by
  rw [← neg_one_mul, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ isUnit_one.neg, top_inf_eq]
theorem IsAffineLineOver.affineLine_neg {A : SmallScheme₂} {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) : IsAffineLineOver f (-t) := fun T g s => by
  simpa only [fn_neg₂, neg_eq_iff_eq_neg] using h T g fun i => -s i
def P1.affineLine_neg (Q : P1 S) : P1 S :=
  { Q with
    t := -Q.t
    t' := -Q.t'
    a1 := Q.a1.affineLine_neg
    a1' := Q.a1'.affineLine_neg
    ov := by simpa only [basicOpen_neg_section] using Q.ov
    ov' := by simpa only [basicOpen_neg_section] using Q.ov'
    inv := by simpa only [fn_neg₂, neg_mul_neg] using Q.inv }
theorem P1.isQuasiCompactSeparated_projLine [IsQuasiCompactSeparated S] (Q : P1 S) : IsQuasiCompactSeparated Q.P := IsQuasiCompactSeparated.of_hom Q.p
theorem P1.isQuasiCompactSeparated_affineLine [IsQuasiCompactSeparated S] (Q : P1 S) : IsQuasiCompactSeparated Q.A := have := IsAff.isAffineHom Q.a1; IsQuasiCompactSeparated.of_hom (Q.j ≫ Q.p)
theorem IsAffineLineOver.hom_ext_of_isA1 {A T : SmallScheme₂} {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) {a b : T ⟶ A} (h₁ : a ≫ f = b ≫ f)
    (h₂ : fn a t = fn b t) : a = b :=
  (h T (b ≫ f) fun _ => fn b t).unique ⟨h₁, fun _ => h₂⟩ ⟨rfl, fun _ => rfl⟩

theorem zero_src {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree)
    (hL : IsZero ((derivedEtalePullback Λ f).obj L)) : IsZero K := by
  have : IsIso φ.hom := hφ
  exact hL.of_iso (asIso φ.hom ≪≫ (shiftFunctorZero _ ℤ).app K).symm

theorem vanOn_shriekPushforward [IsQuasiCompactSeparated Y] (R : P1 Y) (hp : UniversalPushforwardBaseChange Λ R.p) {C : D Λ R.A} (hC : Bdd C) (x : ShriekPushforward R C) {T : Set Y}
    (h : VanOn C ((R.j ≫ R.p) ⁻¹' T)) : VanOn x.L T := by
  intro z hz
  obtain ⟨Q, -, d, -⟩ := exists_projLineCartesianSquare_of_isPullback R (IsPullback.of_hasPullback R.p z.x)
  have h0 : IsZero ((derivedEtalePullback Λ d.a).obj C) := isZero_of_small _ fun y _ => by
    refine zero_src ((DerivedArrowOver.cart_isCartesianOfDegree y.x _).comp (DerivedArrowOver.cart_isCartesianOfDegree d.a C) rfl (add_zero 0)) (h (y.map d.a) ?_)
    have e : (R.j ≫ R.p) (y.map d.a).pt = z.x ((Q.j ≫ Q.p) y.pt) :=
      congrArg (fun φ : Q.A ⟶ Y => φ y.pt) d.wA
    rw [Set.mem_preimage, e, Subsingleton.elim ((Q.j ≫ Q.p) y.pt) (IsLocalRing.closedPoint z.Ω)]
    exact hz
  obtain ⟨x₀⟩ := nonempty_shriekPushforward_of_bdd Q ((DerivedArrowOver.cart_isCartesianOfDegree d.a C).bdd hC)
  have hc : DerivedArrowOver.cartesianArrow d.a C = 0 := (Functor.map_isZero (shiftFunctor _ (0 : ℤ)) h0).eq_of_tgt _ _
  have h1 := d.isCartesianOfDegree_of_map_baseChange (hp.baseChangeAlong_of_properBaseChange z.x) x₀ x hC (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hc ▸ d.map_zero x₀ x 0)
  have : IsIso (DerivedArrowOver.hom (0 : DerivedArrowOver z.x 0 x₀.L x.L)) := h1
  exact IsZero.of_mono_eq_zero (DerivedArrowOver.hom (0 : DerivedArrowOver z.x 0 x₀.L x.L)) rfl

theorem ext0_comp {i : X ⟶ Y} {j : Y ⟶ Z} [IsOpenImmersion j] {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    {a : DerivedArrowOver i 0 K L} {b : DerivedArrowOver j 0 L M} (ha : a.IsExt0) (hb : b.IsExt0) : (a.comp b (i ≫ j) 0).IsExt0 := by
  refine ⟨ha.1.comp hb.1 _ _, fun z hz => ?_⟩
  by_cases hj : z.pt ∈ Set.range j
  · obtain ⟨y₀, hy₀⟩ := exists_lift_geomPoint_of_isOpenImmersion z hj
    refine isZero_dpb_of_isCartesianOfDegree_zero ((DerivedArrowOver.cart_isCartesianOfDegree y₀ L).comp hb.1 hy₀ (add_zero 0))
      (ha.2 ⟨z.Ω, y₀⟩ fun ⟨s, hs⟩ => hz ⟨s, ?_⟩)
    exact (congrArg j hs).trans (congrArg (fun φ : Sp z.Ω ⟶ Z => φ (IsLocalRing.closedPoint z.Ω)) hy₀)
  · exact hb.2 z hj

theorem isPush_comp_transport {U₁ U₂ Y₁ Y₂ : SmallScheme₂} {i₁ : U₁ ⟶ Y₁} {i₂ : U₂ ⟶ Y₂} [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    {τ₀ : U₁ ⟶ U₂} {τ : Y₁ ⟶ Y₂} [IsIso τ₀] [IsIso τ] (w : i₁ ≫ τ = τ₀ ≫ i₂) {π₁ : Y₁ ⟶ S} {π₂ : Y₂ ⟶ S}
    (hπ : τ ≫ π₂ = π₁) {C₁ C₁' : D Λ U₁} {C₂ C₂' : D Λ U₂} {m : ℤ} {v₁ : DerivedArrowOver (𝟙 U₁) m C₁ C₁'}
    {v₂ : DerivedArrowOver (𝟙 U₂) m C₂ C₂'} {c : DerivedArrowOver τ₀ 0 C₁ C₂} {c' : DerivedArrowOver τ₀ 0 C₁' C₂'} (hc : c.IsCartesianOfDegree) (hc' : c'.IsCartesianOfDegree)
    (h : toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom c' = toSchemeWithComplexHom c ≫ toSchemeWithComplexHom v₂) {E₁ E₁' : D Λ Y₁} {E₂ E₂' : D Λ Y₂} {ε₁ : DerivedArrowOver i₁ 0 C₁ E₁}
    {ε₁' : DerivedArrowOver i₁ 0 C₁' E₁'} {ε₂ : DerivedArrowOver i₂ 0 C₂ E₂} {ε₂' : DerivedArrowOver i₂ 0 C₂' E₂'} (e₁ : ε₁.IsExt0) (e₁' : ε₁'.IsExt0)
    (e₂ : ε₂.IsExt0) (e₂' : ε₂'.IsExt0) {V₁ : DerivedArrowOver (𝟙 Y₁) m E₁ E₁'} {V₂ : DerivedArrowOver (𝟙 Y₂) m E₂ E₂'}
    (h₁ : toSchemeWithComplexHom ε₁ ≫ toSchemeWithComplexHom V₁ = toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom ε₁') (h₂ : toSchemeWithComplexHom ε₂ ≫ toSchemeWithComplexHom V₂ = toSchemeWithComplexHom v₂ ≫ toSchemeWithComplexHom ε₂') {L₁ L₂ : D Λ S}
    {φ₁ : DerivedArrowOver π₁ 0 E₁' L₁} {φ₂ : DerivedArrowOver π₂ 0 E₂' L₂} (p₁ : φ₁.IsPush) (p₂ : φ₂.IsPush)
    (H : (V₁.comp φ₁ π₁ m).IsPush) : (V₂.comp φ₂ π₂ m).IsPush := by
  have sq : IsPullback i₁ τ₀ τ i₂ := IsPullback.of_vert_isIso ⟨w⟩
  obtain ⟨a, ha, -⟩ := toSchemeWithComplexHom_ext0 e₂ sq e₁.1 c
  obtain ⟨a', ha', -⟩ := toSchemeWithComplexHom_ext0 e₂' sq e₁'.1 c'
  have ca : a.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq sq rfl w.symm e₁ e₂ hc (toSchemeWithComplexHom_inj (by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, ha]))
  have ca' : a'.IsCartesianOfDegree := isCartesianOfDegree_of_isExt0_comp_eq sq rfl w.symm e₁' e₂' hc' (toSchemeWithComplexHom_inj (by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, ha']))
  have hV : V₁.comp a' τ m = a.comp V₂ τ m := toSchemeWithComplexHom_ext0_cancel e₂' sq e₁.1
    (by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, reassoc_of% h₁, ha', reassoc_of% ha, h₂, reassoc_of% h])
  rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at hV
  obtain ⟨κ, hκ⟩ := p₁.exists_toSchemeWithComplexHom_comp_eq (𝟙 S) 0 (a'.comp φ₂ π₁ 0) (Category.comp_id _) (add_zero 0)
  have pκ := toSchemeWithComplexHom_push_right hκ (ca'.isPush_of_isIso_of_isCartesianOfDegree.comp p₂ _ _) p₁
  rw [toSchemeWithComplexHom_comp] at hκ
  refine toSchemeWithComplexHom_push_right (χ := (V₁.comp φ₁ π₁ m).comp κ π₁ m) ?_ (H.comp pκ _ _) ca.isPush_of_isIso_of_isCartesianOfDegree
  rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, hκ, reassoc_of% hV]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S S' : SmallScheme₂} {Q : P1 S} {Q' : P1 S'} {g : S' ⟶ S}

theorem DerivedArrowOver.IsCartesianOfDegree.isIso_toSchemeWithComplexHom {n : ℤ} {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) n K L} (h : φ.IsCartesianOfDegree) : IsIso (toSchemeWithComplexHom φ) := by
  obtain ⟨α, hα⟩ := h.exists_comp_toSchemeWithComplexHom_eq (𝟙 X) (-n) (DerivedArrowOver.id L) (Category.id_comp _) (by omega)
  rw [toSchemeWithComplexHom_id] at hα
  have : φ.comp α (𝟙 X) 0 = DerivedArrowOver.id K := h.shiftedHom_cancel (by rw [toSchemeWithComplexHom_comp, Category.assoc, hα, toSchemeWithComplexHom_id]; simp)
  rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_id] at this
  exact ⟨toSchemeWithComplexHom α, this, hα⟩
theorem ShriekPushforward.map_iff {C B : D Λ Q.A} (x : ShriekPushforward Q C) (y : ShriekPushforward Q B) {m : ℤ}
    (v : DerivedArrowOver (𝟙 Q.A) m C B) (w : DerivedArrowOver (𝟙 S) m x.L y.L) : x.Map y v w ↔ ∃ v' : DerivedArrowOver (𝟙 Q.P) m x.B' y.B',
      toSchemeWithComplexHom x.e ≫ toSchemeWithComplexHom v' = toSchemeWithComplexHom v ≫ toSchemeWithComplexHom y.e ∧ toSchemeWithComplexHom x.φ ≫ toSchemeWithComplexHom w = toSchemeWithComplexHom v' ≫ toSchemeWithComplexHom y.φ := (ProjLineCartesianSquare.id Q).map_iff x y v w
theorem ShriekPushforward.exists_map {C B : D Λ Q.A} (x : ShriekPushforward Q C) (y : ShriekPushforward Q B) {m : ℤ} (v : DerivedArrowOver (𝟙 Q.A) m C B) :
    ∃ w : DerivedArrowOver (𝟙 S) m x.L y.L, x.Map y v w := ((ProjLineCartesianSquare.id Q).exists_map x y v).exists
theorem ShriekPushforward.map_sq {C₁ C₂ C₃ C₄ : D Λ Q.A} {x₁ : ShriekPushforward Q C₁} {x₂ : ShriekPushforward Q C₂} {x₃ : ShriekPushforward Q C₃} {x₄ : ShriekPushforward Q C₄}
    {m₁ m₂ m₃ m₄ : ℤ} (hm : m₁ + m₂ = m₃ + m₄) {v₁ : DerivedArrowOver (𝟙 _) m₁ _ _} {v₂ : DerivedArrowOver (𝟙 _) m₂ _ _} {v₃ : DerivedArrowOver (𝟙 _) m₃ _ _}
    {v₄ : DerivedArrowOver (𝟙 _) m₄ _ _} {w₁ w₂ w₃ w₄} (h₁ : x₁.Map x₂ v₁ w₁) (h₂ : x₂.Map x₄ v₂ w₂) (h₃ : x₁.Map x₃ v₃ w₃)
    (h₄ : x₃.Map x₄ v₄ w₄) (h : toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom v₂ = toSchemeWithComplexHom v₃ ≫ toSchemeWithComplexHom v₄) : toSchemeWithComplexHom w₁ ≫ toSchemeWithComplexHom w₂ = toSchemeWithComplexHom w₃ ≫ toSchemeWithComplexHom w₄ :=
  ProjLineCartesianSquare.map_sq (ProjLineCartesianSquare.id Q) (ProjLineCartesianSquare.id Q) (ProjLineCartesianSquare.id Q) (ProjLineCartesianSquare.id Q) rfl rfl hm h₁ h₂ h₃ h₄ h
theorem ShriekPushforward.map_tri {C₁ C₂ C₃ : D Λ Q.A} {x₁ : ShriekPushforward Q C₁} {x₂ : ShriekPushforward Q C₂} {x₃ : ShriekPushforward Q C₃}
    {m₁ m₂ m₃ : ℤ} (hm : m₁ + m₂ = m₃) {v₁ : DerivedArrowOver (𝟙 _) m₁ _ _} {v₂ : DerivedArrowOver (𝟙 _) m₂ _ _} {v₃ : DerivedArrowOver (𝟙 _) m₃ _ _}
    {w₁ w₂ w₃} (h₁ : x₁.Map x₂ v₁ w₁) (h₂ : x₂.Map x₃ v₂ w₂) (h₃ : x₁.Map x₃ v₃ w₃)
    (h : toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom v₂ = toSchemeWithComplexHom v₃) : toSchemeWithComplexHom w₁ ≫ toSchemeWithComplexHom w₂ = toSchemeWithComplexHom w₃ := by
  have := ShriekPushforward.map_sq (by omega) h₁ h₂ h₃ (ShriekPushforward.map_id x₃) (by rw [h, toSchemeWithComplexHom_id, Category.comp_id])
  rwa [toSchemeWithComplexHom_id, Category.comp_id] at this
theorem ProjLineCartesianSquare.map_nat (d : ProjLineCartesianSquare Q' Q g) {C₁ C₃ : D Λ Q'.A} {C₂ C₄ : D Λ Q.A} {x₁ : ShriekPushforward Q' C₁} {x₂ : ShriekPushforward Q C₂}
    {x₃ : ShriekPushforward Q' C₃} {x₄ : ShriekPushforward Q C₄} {m₁ m₂ m₃ m₄ : ℤ} (hm : m₁ + m₂ = m₃ + m₄) {v₁ : DerivedArrowOver d.a m₁ C₁ C₂}
    {v₂ : DerivedArrowOver (𝟙 Q.A) m₂ C₂ C₄} {v₃ : DerivedArrowOver (𝟙 Q'.A) m₃ C₁ C₃} {v₄ : DerivedArrowOver d.a m₄ C₃ C₄} {w₁ w₂ w₃ w₄}
    (h₁ : d.Map x₁ x₂ v₁ w₁) (h₂ : x₂.Map x₄ v₂ w₂) (h₃ : x₁.Map x₃ v₃ w₃) (h₄ : d.Map x₃ x₄ v₄ w₄)
    (h : toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom v₂ = toSchemeWithComplexHom v₃ ≫ toSchemeWithComplexHom v₄) : toSchemeWithComplexHom w₁ ≫ toSchemeWithComplexHom w₂ = toSchemeWithComplexHom w₃ ≫ toSchemeWithComplexHom w₄ :=
  ProjLineCartesianSquare.map_sq d (ProjLineCartesianSquare.id Q) (ProjLineCartesianSquare.id Q') d ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hm h₁ h₂ h₃ h₄ h

theorem isClosed_sectionZeroSet_global (u : Γ(X, ⊤)) : IsClosed (SectionZeroSet u) := (X.basicOpen u).2.isClosed_compl

variable (n : ℕ) [Tor Λ n]
structure ShriekGysinData (Q : P1 S) {ζ : Γ(Q.A, ⊤)} (hζ : Prim n ζ) (u : Γ(Q.A, ⊤)) {σ : S ⟶ Q.A} {N : D Λ S} {K : D Λ Q.A}
    (ξ : DerivedArrowOver σ 0 N K) (x : ShriekPushforward Q K) where
  b : DerivedArrowOver (𝟙 S) 2 x.L N
  P : D Λ Q.A
  bP : Bdd P
  ρ : DerivedArrowOver (𝟙 Q.A) 0 P K
  hρ : IsRes (SectionZeroSet u) ρ
  ψ : DerivedArrowOver σ 0 N P
  cψ : ψ.IsCartesianOfDegree
  hξ : toSchemeWithComplexHom ψ ≫ toSchemeWithComplexHom ρ = toSchemeWithComplexHom ξ
  y : ShriekPushforward Q P
  ι : DerivedArrowOver (𝟙 S) 0 N y.L
  cι : ι.IsCartesianOfDegree
  hι : toSchemeWithComplexHom ι = toSchemeWithComplexHom ψ ≫ toSchemeWithComplexHom y.e ≫ toSchemeWithComplexHom y.φ
  w : DerivedArrowOver (𝟙 S) 2 x.L y.L
  hw : x.Map y (kummerGysinArrow n hζ u hρ) w
  hb : toSchemeWithComplexHom b ≫ toSchemeWithComplexHom ι = toSchemeWithComplexHom w
variable {n} {ζ : Γ(Q.A, ⊤)} (hζ : Prim n ζ) {u : Γ(Q.A, ⊤)} {σ : S ⟶ Q.A} {N N' : D Λ S} {K K' : D Λ Q.A}
  {ξ : DerivedArrowOver σ 0 N K} {ξ' : DerivedArrowOver σ 0 N' K'}
theorem ShriekGysinData.nonempty (hσ : σ ≫ Q.j ≫ Q.p = 𝟙 S) (hu : SectionZeroSet u = Set.range σ) (hξ : ξ.IsCartesianOfDegree) (hK : Bdd K)
    (x : ShriekPushforward Q K) : Nonempty (ShriekGysinData n Q hζ u ξ x) := by
  have : IsClosedImmersion ((σ ≫ Q.j) ≫ Q.p) := by rw [Category.assoc, hσ]; infer_instance
  have h1 : IsClosedImmersion (σ ≫ Q.j) := IsClosedImmersion.of_comp (σ ≫ Q.j) Q.p
  have h2 : IsClosedImmersion σ := IsClosedImmersion.of_comp σ Q.j
  obtain ⟨J, P, R, -, hρ, hge, -⟩ := exists_res_tri (isClosed_sectionZeroSet_global u) K
  have bP : Bdd P := hK.imp fun a ha => (hge a ha).2
  obtain ⟨ψ, pψ, cψ, hψ⟩ := IsRes.exists_push σ (hu ▸ hρ) hξ
  obtain ⟨y⟩ := nonempty_shriekPushforward_of_bdd Q bP
  obtain ⟨w, hw⟩ := x.exists_map y (kummerGysinArrow n hζ u hρ)
  have cι := isCartesianOfDegree_shriek_of_section Q hσ pψ y
  obtain ⟨b, hb⟩ := cι.exists_comp_toSchemeWithComplexHom_eq (𝟙 S) 2 w (Category.id_comp _) (add_zero 2)
  exact ⟨⟨b, P, bP, R.b, hρ, ψ, cψ, by rw [← hψ, toSchemeWithComplexHom_comp], y, _, cι, by rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc],
    w, hw, hb⟩⟩
variable {hζ}
theorem ShriekGysinData.nat {x : ShriekPushforward Q K} {x' : ShriekPushforward Q K'} (β : ShriekGysinData n Q hζ u ξ x) (β' : ShriekGysinData n Q hζ u ξ' x') (hξ' : ξ'.IsCartesianOfDegree)
    {m : ℤ} {φ : DerivedArrowOver (𝟙 Q.A) m K K'} {v : DerivedArrowOver (𝟙 S) m N N'} (h : toSchemeWithComplexHom ξ ≫ toSchemeWithComplexHom φ = toSchemeWithComplexHom v ≫ toSchemeWithComplexHom ξ')
    {w : DerivedArrowOver (𝟙 S) m x.L x'.L} (hw : x.Map x' φ w) : toSchemeWithComplexHom β.b ≫ toSchemeWithComplexHom v = toSchemeWithComplexHom w ≫ toSchemeWithComplexHom β'.b := by
  obtain ⟨π, hπ, -⟩ := IsRes.lift φ β.hρ β'.hρ (isClosed_sectionZeroSet_global u) (fun z hz => by simpa using hz)
  have hb := bet_naturality hζ φ π hπ hζ (fn_id_eq_self _).symm (fn_id_eq_self _).symm β.hρ β'.hρ
  rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at hπ hb
  obtain ⟨Wπ, hW⟩ := β.y.exists_map β'.y π
  have h1 := ShriekPushforward.map_sq (by omega) β.hw hW hw β'.hw hb
  obtain ⟨α, hα⟩ := β'.cψ.exists_comp_toSchemeWithComplexHom_eq (𝟙 S) m (β.ψ.comp π σ m) (Category.id_comp _) (add_zero m)
  rw [toSchemeWithComplexHom_comp] at hα
  obtain rfl : α = v := hξ'.shiftedHom_cancel (by rw [← h, ← β'.hξ, reassoc_of% hα, hπ, ← β.hξ, Category.assoc])
  obtain ⟨π', e1, e2⟩ := (ShriekPushforward.map_iff _ _ _ _).1 hW
  have h2 : toSchemeWithComplexHom β.ι ≫ toSchemeWithComplexHom Wπ = toSchemeWithComplexHom α ≫ toSchemeWithComplexHom β'.ι := by
    rw [β.hι, β'.hι, reassoc_of% hα, Category.assoc, Category.assoc, e2, reassoc_of% e1]
  have := β'.cι.isIso_toSchemeWithComplexHom
  rw [← cancel_mono (toSchemeWithComplexHom β'.ι), Category.assoc, Category.assoc, ← h2, β'.hb, ← h1, ← β.hb, Category.assoc]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {S : SmallScheme₂} {Q : P1 S}

theorem ShriekPushforward.isCartesianOfDegree_map_indep {C C' : D Λ Q.A} (hC : Bdd C) (hC' : Bdd C') {m : ℤ} {v : DerivedArrowOver (𝟙 Q.A) m C C'}
    {x y : ShriekPushforward Q C} {x' y' : ShriekPushforward Q C'} {w : DerivedArrowOver (𝟙 S) m x.L x'.L} {W : DerivedArrowOver (𝟙 S) m y.L y'.L} (hw : x.Map x' v w)
    (hW : y.Map y' v W) (h : w.IsCartesianOfDegree) : W.IsCartesianOfDegree := by
  obtain ⟨κ, hκ⟩ := y.exists_map x (DerivedArrowOver.id C)
  obtain ⟨κ', hκ'⟩ := y'.exists_map x' (DerivedArrowOver.id C')
  have e := ShriekPushforward.map_sq (by omega) hW hκ' hκ hw (by simp [toSchemeWithComplexHom_id])
  exact isCartesianOfDegree_left_of_composite (e.trans (toSchemeWithComplexHom_comp κ w rfl rfl).symm) ((y.isCartesianOfDegree_of_map x hC (DerivedArrowOver.id_isCartesianOfDegree _) hκ).comp h _ _)
    (y'.isCartesianOfDegree_of_map x' hC' (DerivedArrowOver.id_isCartesianOfDegree _) hκ')

variable {R : P1 Q.P} {Q₁ : P1 Q.A} (d : ProjLineCartesianSquare Q₁ R Q.j)
theorem open_a : IsOpenImmersion d.a :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) d.sq
    (MorphismProperty.of_isPullback (P := @IsOpenImmersion) d.sqP.flip inferInstance)
variable [IsQuasiCompactSeparated S] (hp : UniversalPushforwardBaseChange Λ R.p)
include hp
theorem fubini_exists_isExt0_map_shriekPushforward {C : D Λ Q₁.A} (hC : Bdd C) (x : ShriekPushforward Q₁ C) : ∃ (C' : D Λ R.A) (ε : DerivedArrowOver d.a 0 C C') (x' : ShriekPushforward R C')
    (ν : DerivedArrowOver Q.j 0 x.L x'.L), ε.IsExt0 ∧ Bdd C' ∧ d.Map x x' ε ν ∧ ν.IsExt0 := by
  have := Q.isQuasiCompactSeparated_projLine; have := Q.isQuasiCompactSeparated_affineLine; have := open_a d
  obtain ⟨C', ε, hε, -⟩ := exists_isExt0 d.a C
  have hC' := ext0_bdd hε hC
  obtain ⟨x'⟩ := nonempty_shriekPushforward_of_bdd R hC'
  obtain ⟨ν, hν, -⟩ := d.exists_map x x' ε
  refine ⟨C', ε, x', ν, hε, hC', hν, d.isCartesianOfDegree_of_map_baseChange (hp.baseChangeAlong_of_properBaseChange Q.j) x x' hC' hε.1 hν, vanOn_shriekPushforward R hp hC' x' ?_⟩
  refine fun z hz => hε.2 z fun ⟨s, hs⟩ => hz ⟨(Q₁.j ≫ Q₁.p) s, ?_⟩
  rw [← hs]
  exact (congrArg (fun φ : Q₁.A ⟶ Q.P => φ s) d.wA).symm

theorem fubini_exists_isCartesianOfDegree_iff_isPush_comp {C C' : D Λ Q₁.A} (hC : Bdd C) (hC' : Bdd C') {m : ℤ} {v : DerivedArrowOver (𝟙 Q₁.A) m C C'} {x : ShriekPushforward Q₁ C}
    {x' : ShriekPushforward Q₁ C'} {w₁ : DerivedArrowOver (𝟙 Q.A) m x.L x'.L} (h₁ : x.Map x' v w₁) {y : ShriekPushforward Q x.L} {y' : ShriekPushforward Q x'.L}
    {w₂ : DerivedArrowOver (𝟙 S) m y.L y'.L} (h₂ : y.Map y' w₁ w₂) : ∃ (E E' : D Λ R.P) (ε : DerivedArrowOver (d.a ≫ R.j) 0 C E)
      (ε' : DerivedArrowOver (d.a ≫ R.j) 0 C' E') (V : DerivedArrowOver (𝟙 R.P) m E E') (L : D Λ S) (φ : DerivedArrowOver (R.p ≫ Q.p) 0 E' L),
      ε.IsExt0 ∧ ε'.IsExt0 ∧ toSchemeWithComplexHom ε ≫ toSchemeWithComplexHom V = toSchemeWithComplexHom v ≫ toSchemeWithComplexHom ε' ∧ φ.IsPush ∧
        (w₂.IsCartesianOfDegree ↔ (V.comp φ (R.p ≫ Q.p) m).IsPush) := by
  have := open_a d
  obtain ⟨B, ε, z, ν, hε, hB, hν, eν⟩ := fubini_exists_isExt0_map_shriekPushforward d hp hC x
  obtain ⟨B', ε', z', ν', hε', hB', hν', eν'⟩ := fubini_exists_isExt0_map_shriekPushforward d hp hC' x'
  obtain ⟨u, hu, -⟩ := toSchemeWithComplexHom_ext0 hε' IsPullback.of_id_snd hε.1 v
  obtain ⟨u₁, hu₁⟩ := z.exists_map z' u
  have e1 := d.map_nat (by omega) hν hu₁ h₁ hν' hu
  obtain ⟨V, hV, hV'⟩ := (ShriekPushforward.map_iff _ _ _ _).1 hu₁
  obtain ⟨a, ha⟩ := bdd_shriekPushforward z hB
  obtain ⟨a', ha'⟩ := bdd_shriekPushforward z' hB'
  obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push Q.p z.L a
  obtain ⟨L', φ', -, hφ'⟩ := DerivedArrowOver.exists_push Q.p z'.L a'
  obtain ⟨W, hW⟩ := hφ.exists_toSchemeWithComplexHom_comp_eq (𝟙 S) m (u₁.comp φ' Q.p m) (Category.comp_id _) (zero_add m)
  rw [toSchemeWithComplexHom_comp] at hW
  have hM : ShriekPushforward.Map ⟨z.L, ν, eν, L, φ, hφ⟩ ⟨z'.L, ν', eν', L', φ', hφ'⟩ w₁ W :=
    (ShriekPushforward.map_iff _ _ _ _).2 ⟨u₁, e1, hW⟩
  have e2 : toSchemeWithComplexHom (z.φ.comp φ _ 0 rfl) ≫ toSchemeWithComplexHom W = toSchemeWithComplexHom (V.comp (z'.φ.comp φ' _ 0 rfl) (R.p ≫ Q.p) m) := by
    rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, hW, reassoc_of% hV']
  have bx := bdd_shriekPushforward x hC
  have bx' := bdd_shriekPushforward x' hC'
  refine ⟨z.B', z'.B', ε.comp z.e _ 0 rfl, ε'.comp z'.e _ 0 rfl, V, L', z'.φ.comp φ' _ 0 rfl, ext0_comp hε z.he,
    ext0_comp hε' z'.he, ?_, z'.hφ.comp hφ' _ _, fun h => ?_, fun h => ?_⟩
  · rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, hV, reassoc_of% hu]
  · exact toSchemeWithComplexHom_push_comp e2 (z.hφ.comp hφ _ _) (ShriekPushforward.isCartesianOfDegree_map_indep bx bx' h₂ hM h).isPush_of_isIso_of_isCartesianOfDegree
  · exact ShriekPushforward.isCartesianOfDegree_map_indep bx bx' hM h₂ (toSchemeWithComplexHom_push_right e2 h (z.hφ.comp hφ _ _)).isCartesianOfDegree_of_isPush_of_isIso

theorem fubini_isCartesianOfDegree (dR : ProjLineCartesianSquare R Q Q.p) {τ₀ : Q₁.A ⟶ Q₁.A} (t₁ : τ₀ ≫ Q₁.j ≫ Q₁.p = d.a ≫ dR.a)
    (t₂ : τ₀ ≫ d.a ≫ dR.a = Q₁.j ≫ Q₁.p) {C C' C₁ C₁' : D Λ Q₁.A} (hC : Bdd C) (hC' : Bdd C') {m : ℤ}
    {v : DerivedArrowOver (𝟙 Q₁.A) m C C'} {v₁ : DerivedArrowOver (𝟙 Q₁.A) m C₁ C₁'} {c : DerivedArrowOver τ₀ 0 C₁ C} {c' : DerivedArrowOver τ₀ 0 C₁' C'} (hc : c.IsCartesianOfDegree)
    (hc' : c'.IsCartesianOfDegree) (h : toSchemeWithComplexHom v₁ ≫ toSchemeWithComplexHom c' = toSchemeWithComplexHom c ≫ toSchemeWithComplexHom v) {z : ShriekPushforward Q₁ C₁} {z' : ShriekPushforward Q₁ C₁'} {u} (hu : z.Map z' v₁ u)
    (cu : u.IsCartesianOfDegree) {x : ShriekPushforward Q₁ C} {x' : ShriekPushforward Q₁ C'} {w₁ : DerivedArrowOver (𝟙 Q.A) m x.L x'.L} (h₁ : x.Map x' v w₁)
    {y : ShriekPushforward Q x.L} {y' : ShriekPushforward Q x'.L} {w₂ : DerivedArrowOver (𝟙 S) m y.L y'.L} (h₂ : y.Map y' w₁ w₂) : w₂.IsCartesianOfDegree := by
  have := open_a d
  have b₁ := hc.bdd hC
  have b₁' := hc'.bdd hC'
  obtain ⟨s⟩ := nonempty_shriekPushforward_of_bdd Q (bdd_shriekPushforward z b₁)
  obtain ⟨s'⟩ := nonempty_shriekPushforward_of_bdd Q (bdd_shriekPushforward z' b₁')
  obtain ⟨u₂, hu₂⟩ := s.exists_map s' u
  obtain ⟨E₁, E₁', ε₁, ε₁', V₁, L₁, φ₁, e₁, e₁', k₁, p₁, H₁⟩ := fubini_exists_isCartesianOfDegree_iff_isPush_comp d hp b₁ b₁' hu hu₂
  obtain ⟨E₂, E₂', ε₂, ε₂', V₂, L₂, φ₂, e₂, e₂', k₂, p₂, H₂⟩ := fubini_exists_isCartesianOfDegree_iff_isPush_comp d hp hC hC' h₁ h₂
  let τ : R.P ⟶ R.P := dR.sqP.lift R.p dR.G dR.sqP.w.symm
  have τ₁ : τ ≫ dR.G = R.p := dR.sqP.lift_fst _ _ _
  have τ₂ : τ ≫ R.p = dR.G := dR.sqP.lift_snd _ _ _
  have ττ : τ ≫ τ = 𝟙 _ := dR.sqP.hom_ext (by simp [τ₁, τ₂]) (by simp [τ₁, τ₂])
  have : IsIso τ := ⟨τ, ττ, ττ⟩
  have ττ₀ : τ₀ ≫ τ₀ = 𝟙 _ := (d.sqA.paste_horiz dR.sqA |>.hom_ext (by rw [Category.assoc, t₂, t₁, Category.id_comp])
    (by rw [Category.assoc, t₁, t₂, Category.id_comp]))
  have : IsIso τ₀ := ⟨τ₀, ττ₀, ττ₀⟩
  have g₁ : (d.a ≫ R.j) ≫ dR.G = (d.a ≫ dR.a) ≫ Q.j := by simp [dR.sq.w]
  have g₂ : (d.a ≫ R.j) ≫ R.p = (Q₁.j ≫ Q₁.p) ≫ Q.j := by rw [Category.assoc, d.wA]
  have w : (d.a ≫ R.j) ≫ τ = τ₀ ≫ d.a ≫ R.j := dR.sqP.hom_ext
    (by rw [Category.assoc, τ₁, g₂, Category.assoc τ₀, g₁, ← Category.assoc τ₀, t₂])
    (by rw [Category.assoc, τ₂, g₁, Category.assoc τ₀, g₂, ← Category.assoc τ₀, t₁])
  exact H₂.2 (isPush_comp_transport w (by rw [reassoc_of% τ₂, dR.sqP.w]) hc hc' h e₁ e₁' e₂ e₂' k₁ k₂ p₁ p₂
    (H₁.1 (s.isCartesianOfDegree_of_map s' (bdd_shriekPushforward z' b₁') cu hu₂)))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem cpt_isZero_of_push {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush)
    (hK : IsZero K) : IsZero L := by
  have hs := cpt_subsingleton (f := f) (n := n) (L := L) hK
  apply cpt_isZero_of_id
  apply (hφ.bij (𝟙 Y) f (Category.comp_id _) 0 n (by omega) L).1
  exact Subsingleton.elim _ _

theorem vanOn_push_of_properBaseChange {p : X ⟶ Y} [IsQuasiCompactSeparated Y] (hp : UniversalPushforwardBaseChange Λ p) {B : D Λ X} {C : D Λ Y} {Φ : DerivedArrowOver p 0 B C}
    (hB : Bdd B) (hΦ : Φ.IsPush) {T : Set X} (hvan : VanOn B T) {U : Set Y} (hU : ∀ z, p z ∈ U → z ∈ T) :
    VanOn C U := by
  intro x hx
  have hbc := hp.baseChangeAlong_of_properBaseChange x.x
  obtain ⟨φ', hφ'⟩ := exists_isBC (IsPullback.of_hasPullback p x.x) Φ (DerivedArrowOver.cartesianArrow (pullback.fst p x.x) B)
    (DerivedArrowOver.cartesianArrow x.x C) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hpush : φ'.IsPush := hbc φ' Φ _ _ hφ' hB hΦ
  have hz : IsZero ((derivedEtalePullback Λ (pullback.fst p x.x)).obj B) := by
    apply isZero_of_small
    intro z _
    apply VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree (pullback.fst p x.x) B) hvan z
    apply hU
    have e : (z.x ≫ pullback.fst p x.x ≫ p) (IsLocalRing.closedPoint z.Ω) = x.pt := by
      rw [pullback.condition]
      show x.x ((z.x ≫ pullback.snd p x.x) (IsLocalRing.closedPoint z.Ω)) = x.x (IsLocalRing.closedPoint x.Ω)
      congr 1; exact Subsingleton.elim _ _
    rw [show p ((pullback.fst p x.x) z.pt) = x.pt from e]
    exact hx
  exact cpt_isZero_of_push hpush hz

theorem cpt_restrict {A' QA QP : SmallScheme₂} (k : A' ⟶ QA) [IsOpenImmersion k] (jq : QA ⟶ QP) [IsOpenImmersion jq]
    {J : D Λ QP} {e : DerivedArrowOver (k ≫ jq) 0 (done Λ A') J} (he : e.IsExt0) :
    ∃ ε : DerivedArrowOver k 0 (done Λ A') ((derivedEtalePullback Λ jq).obj J), ε.IsCartesianOfDegree ∧ ε.comp (DerivedArrowOver.cartesianArrow jq J) (k ≫ jq) 0 = e ∧
      VanOn ((derivedEtalePullback Λ jq).obj J) (Set.range k)ᶜ ∧ (DerivedArrowOver.cartesianArrow jq J).IsExt0 := by
  obtain ⟨ε, hε⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree jq J).bij k (k ≫ jq) rfl 0 0 (by omega) (done Λ A')).2 e
  refine ⟨ε, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hε ▸ he.1) (DerivedArrowOver.cart_isCartesianOfDegree _ _), hε, ?_, DerivedArrowOver.cart_isCartesianOfDegree _ _, ?_⟩
  · refine cpt_vanOn_mono (VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree jq J) he.2) ?_
    intro x hx hx'
    obtain ⟨a, ha⟩ := hx'
    exact hx ⟨a, jq.isOpenEmbedding.injective ha⟩
  · refine cpt_vanOn_mono he.2 ?_
    rintro x hx ⟨a, rfl⟩
    exact hx ⟨k a, rfl⟩

theorem isExt0_baseChange_comparison {A A' QA : SmallScheme₂} {j : A ⟶ Y} [IsOpenImmersion j] {M : D Λ Y}
    {e : DerivedArrowOver j 0 (done Λ A) M} (he : e.IsExt0) {f : QA ⟶ Y} {k : A' ⟶ QA} [IsOpenImmersion k] {g : A' ⟶ A}
    (sq : IsPullback k g f j) {K : D Λ QA} {ε : DerivedArrowOver k 0 (done Λ A') K} (hε : ε.IsCartesianOfDegree)
    (hK : VanOn K (Set.range k)ᶜ) :
    ∃ χ : DerivedArrowOver f 0 K M, χ.IsCartesianOfDegree ∧ ε.comp χ (k ≫ f) 0 = (DerivedArrowOver.u g).comp e (k ≫ f) 0 sq.w.symm := by
  obtain ⟨χ, hχ, -⟩ := DerivedArrowOver.IsExt0.bij he sq ε hε 0 (DerivedArrowOver.u g)
  refine ⟨χ, ?_, hχ⟩
  refine isCartesianOfDegree_of_open_of_vanOn χ k ε hε (by rw [hχ]; exact (DerivedArrowOver.cst_isCartesianOfDegree _).comp he.1 _ _) hK he.2 ?_
  intro x hx hfx
  obtain ⟨y, hy⟩ := hfx
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
  exact hx ⟨z, hz⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}

structure ShriekUnitData (n : ℕ) [Tor Λ n] {Q : P1 S} {Q₁ : P1 Q.A} (d : ProjLineCartesianSquare Q₁ Q (Q.j ≫ Q.p)) (Δ : Q.A ⟶ Q₁.A)
    {ζ : Γ(Q₁.A, ⊤)} (hζ : Prim n ζ) (u : Γ(Q₁.A, ⊤)) {B : D Λ Q.A} (y : ShriekPushforward Q B) where
  x : ShriekPushforward Q₁ ((derivedEtalePullback Λ d.a).obj B)
  ξ : DerivedArrowOver Δ 0 B ((derivedEtalePullback Λ d.a).obj B)
  cξ : ξ.IsCartesianOfDegree
  hξ : toSchemeWithComplexHom ξ ≫ toSchemeWithComplexHom (DerivedArrowOver.cartesianArrow d.a B) = 𝟙 _
  β : ShriekGysinData n Q₁ hζ u ξ x
  ω : DerivedArrowOver (Q.j ≫ Q.p) 0 x.L y.L
  cω : ω.IsCartesianOfDegree
  hω : d.Map x y (DerivedArrowOver.cartesianArrow d.a B) ω
section eta
variable {n : ℕ} [Tor Λ n] {Q : P1 S} {Q₁ : P1 Q.A} {d : ProjLineCartesianSquare Q₁ Q (Q.j ≫ Q.p)} {Δ : Q.A ⟶ Q₁.A}
  {ζ : Γ(Q₁.A, ⊤)} {hζ : Prim n ζ} {u : Γ(Q₁.A, ⊤)} {B K : D Λ Q.A}
theorem ShriekUnitData.nonempty (hbc : BCAlong Λ Q.p (Q.j ≫ Q.p)) (h₁ : Δ ≫ Q₁.j ≫ Q₁.p = 𝟙 _) (h₂ : Δ ≫ d.a = 𝟙 _)
    (hu : SectionZeroSet u = Set.range Δ) (hB : Bdd B) (y : ShriekPushforward Q B) : Nonempty (ShriekUnitData n d Δ hζ u y) := by
  have c := DerivedArrowOver.cart_isCartesianOfDegree d.a B
  obtain ⟨x⟩ := nonempty_shriekPushforward_of_bdd Q₁ (c.bdd hB)
  obtain ⟨ξ, hξ⟩ := c.exists_comp_toSchemeWithComplexHom_eq Δ 0 (DerivedArrowOver.id B) h₂ (add_zero 0)
  have cξ := isCartesianOfDegree_left_of_composite hξ (DerivedArrowOver.id_isCartesianOfDegree B) c
  obtain ⟨β⟩ := ShriekGysinData.nonempty hζ h₁ hu cξ (c.bdd hB) x
  obtain ⟨ω, hω, -⟩ := d.exists_map x y (DerivedArrowOver.cartesianArrow d.a B)
  exact ⟨⟨x, ξ, cξ, hξ, β, ω, d.isCartesianOfDegree_of_map_baseChange hbc x y hB c hω, hω⟩⟩
theorem ShriekUnitData.nat {x : ShriekPushforward Q K} {y : ShriekPushforward Q B} (a : ShriekUnitData n d Δ hζ u x) (b : ShriekUnitData n d Δ hζ u y) {m : ℤ}
    {v : DerivedArrowOver (𝟙 Q.A) m K B} {w : DerivedArrowOver (𝟙 S) m x.L y.L} (h : x.Map y v w) : ∃ W : DerivedArrowOver (𝟙 Q.A) m a.x.L b.x.L,
      toSchemeWithComplexHom a.ω ≫ toSchemeWithComplexHom w = toSchemeWithComplexHom W ≫ toSchemeWithComplexHom b.ω ∧ toSchemeWithComplexHom a.β.b ≫ toSchemeWithComplexHom v = toSchemeWithComplexHom W ≫ toSchemeWithComplexHom b.β.b := by
  have c := DerivedArrowOver.cart_isCartesianOfDegree d.a B
  obtain ⟨φ, hφ⟩ := c.exists_comp_toSchemeWithComplexHom_eq (𝟙 _) m ((DerivedArrowOver.cartesianArrow d.a K).comp v d.a m) (Category.id_comp _) (add_zero m)
  rw [toSchemeWithComplexHom_comp] at hφ
  obtain ⟨W, hW⟩ := a.x.exists_map b.x φ
  refine ⟨W, d.map_nat (by omega) a.hω h hW b.hω hφ.symm, a.β.nat b.β b.cξ ?_ hW⟩
  have : a.ξ.comp φ Δ m = v.comp b.ξ Δ m := c.shiftedHom_cancel (by
    rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, Category.assoc, hφ, b.hξ, reassoc_of% a.hξ, Category.comp_id])
  rwa [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at this
end eta

variable [hΛ : Coef Λ l k]
include hΛ
theorem isCartesianOfDegree_map_kummerGysinArrow [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) (s : Γ(S, ⊤)) {M : D Λ S} (hM : Bdd M)
    {K P : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {ρ : DerivedArrowOver (𝟙 Q.A) 0 P K} {u : Γ(Q.A, ⊤)}
    (hu : u = Q.t - fn (Q.j ≫ Q.p) s) (hρ : IsRes (SectionZeroSet u) ρ) (x : ShriekPushforward Q K) (y : ShriekPushforward Q P) (w : DerivedArrowOver (𝟙 S) 2 x.L y.L)
    (hw : x.Map y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) u hρ) w) : w.IsCartesianOfDegree := by
  subst hu; exact gamma_isCartesianOfDegree Q hζ s hM hχ hρ x y w hw
theorem gamma_neg [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) (s : Γ(S, ⊤)) {M : D Λ S} (hM : Bdd M)
    {K P : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {ρ : DerivedArrowOver (𝟙 Q.A) 0 P K} {u : Γ(Q.A, ⊤)}
    (hu : u = fn (Q.j ≫ Q.p) s - Q.t) (hρ : IsRes (SectionZeroSet u) ρ) (x : ShriekPushforward Q K) (y : ShriekPushforward Q P) (w : DerivedArrowOver (𝟙 S) 2 x.L y.L)
    (hw : x.Map y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) u hρ) w) : w.IsCartesianOfDegree :=
  isCartesianOfDegree_map_kummerGysinArrow Q.affineLine_neg hζ (-s) hM hχ
    (show u = -Q.t - fn (Q.j ≫ Q.p) (-s) by rw [hu, fn_neg₂]; ring) hρ
    ⟨x.B', x.e, x.he, x.L, x.φ, x.hφ⟩ ⟨y.B', y.e, y.he, y.L, y.φ, y.hφ⟩ w hw
theorem shriekGysinData_isCartesianOfDegree [IsQuasiCompactSeparated S] {Q : P1 S} {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {s : Γ(S, ⊤)} {M N : D Λ S} (hM : Bdd M)
    {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {σ : S ⟶ Q.A} {ξ : DerivedArrowOver σ 0 N K} {x : ShriekPushforward Q K}
    (β : ShriekGysinData (l ^ k) Q (hζ.fn (Q.j ≫ Q.p)) (Q.t - fn (Q.j ≫ Q.p) s) ξ x) : β.b.IsCartesianOfDegree :=
  isCartesianOfDegree_left_of_composite β.hb (gamma_isCartesianOfDegree Q hζ s hM hχ β.hρ x β.y β.w β.hw) β.cι

theorem isCartesianOfDegree_shriek_eta [IsQuasiCompactSeparated S] {Q : P1 S} {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {R : P1 Q.P} {Q₁ : P1 Q.A}
    (d₀ : ProjLineCartesianSquare Q₁ R Q.j) (dR : ProjLineCartesianSquare R Q Q.p) (hp : UniversalPushforwardBaseChange Λ R.p) {d : ProjLineCartesianSquare Q₁ Q (Q.j ≫ Q.p)} (ha : d.a = d₀.a ≫ dR.a)
    (ht : fn d.a Q.t = Q₁.t) {Δ : Q.A ⟶ Q₁.A} {B : D Λ Q.A} (hB : Bdd B) {y : ShriekPushforward Q B}
    (η : ShriekUnitData (l ^ k) d Δ ((hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p)) (Q₁.t - fn (Q₁.j ≫ Q₁.p) Q.t) y) {z : ShriekPushforward Q η.x.L}
    {θ : DerivedArrowOver (𝟙 S) 2 z.L y.L} (hθ : z.Map y η.β.b θ) : θ.IsCartesianOfDegree := by
  have := Q.isQuasiCompactSeparated_affineLine
  have c := DerivedArrowOver.cart_isCartesianOfDegree d.a B
  have bP := bdd_shriekPushforward η.β.y η.β.bP
  obtain ⟨y'⟩ := nonempty_shriekPushforward_of_bdd Q bP
  obtain ⟨w₂, hw₂⟩ := z.exists_map y' η.β.w
  obtain ⟨i, hi⟩ := y.exists_map y' η.β.ι
  refine isCartesianOfDegree_left_of_composite (ShriekPushforward.map_tri (add_zero 2) hθ hi hw₂ η.β.hb) ?_ (y.isCartesianOfDegree_of_map y' bP η.β.cι hi)
  obtain ⟨τ, t₂, t₁⟩ : ∃ τ : Q₁.A ⟶ Q₁.A, τ ≫ d.a = Q₁.j ≫ Q₁.p ∧ τ ≫ Q₁.j ≫ Q₁.p = d.a :=
    ⟨d.sqA.lift _ _ d.wA.symm, d.sqA.lift_fst _ _ _, d.sqA.lift_snd _ _ _⟩
  have c₁ := DerivedArrowOver.cart_isCartesianOfDegree τ ((derivedEtalePullback Λ d.a).obj B)
  have c₂ := DerivedArrowOver.cart_isCartesianOfDegree τ η.β.P
  obtain ⟨ρ, hρ⟩ := c₁.exists_comp_toSchemeWithComplexHom_eq (𝟙 _) 0 ((DerivedArrowOver.cartesianArrow τ η.β.P).comp η.β.ρ τ 0) (Category.id_comp _) (add_zero 0)
  have e : (DerivedArrowOver.cartesianArrow τ η.β.P).comp η.β.ρ τ 0 = ρ.comp (DerivedArrowOver.cartesianArrow τ _) τ 0 := toSchemeWithComplexHom_inj (by rw [← hρ, toSchemeWithComplexHom_comp])
  have hr : IsRes (SectionZeroSet (fn τ (Q₁.t - fn (Q₁.j ≫ Q₁.p) Q.t))) ρ := by
    have := IsRes.isRes_preimage_of_isCartesianOfDegree _ η.β.hρ c₁ c₂ e
    rwa [SectionZeroSet, Set.preimage_compl, ← TopologicalSpace.Opens.map_coe, Scheme.preimage_basicOpen_top] at this
  have hb := bet_naturality ((hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p)) _ _ e ((hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p))
    (by rw [← fn_comp_eq_fn_fn₂ τ, t₁, ← fn_comp_eq_fn_fn₂, ← fn_comp_eq_fn_fn₂, d.wA]) rfl hr η.β.hρ
  rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at hb
  obtain ⟨s⟩ := nonempty_shriekPushforward_of_bdd Q₁ (c₁.bdd (c.bdd hB))
  obtain ⟨s'⟩ := nonempty_shriekPushforward_of_bdd Q₁ (c₂.bdd η.β.bP)
  obtain ⟨u, hu⟩ := s.exists_map s' (kummerGysinArrow (l ^ k) ((hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p)) _ hr)
  have cu := gamma_neg Q₁ (hζ.fn (Q.j ≫ Q.p)) Q.t hB (c₁.comp c t₂ (add_zero 0))
    (by rw [fn_sub₂, ← fn_comp_eq_fn_fn₂ τ, t₁, ht, ← ht, ← fn_comp_eq_fn_fn₂ τ, t₂, ht]) hr s s' u hu
  exact fubini_isCartesianOfDegree d₀ hp dR (ha ▸ t₁) (ha ▸ t₂) (c.bdd hB) η.β.bP c₁ c₂ hb hu cu η.β.hw hw₂

theorem existsUnique_map_shriekPushforward [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {M : D Λ S} (hM : Bdd M) {K B : D Λ Q.A}
    {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) (hB : Bdd B) (x : ShriekPushforward Q K) (y : ShriekPushforward Q B) {m : ℤ}
    (w : DerivedArrowOver (𝟙 S) m x.L y.L) : ∃! v : DerivedArrowOver (𝟙 Q.A) m K B, x.Map y v w := by
  have := Q.isQuasiCompactSeparated_affineLine; have := Q.isQuasiCompactSeparated_projLine
  have hI : Inv (l ^ k) S := hζ.isUnit_prime_pow_of_prim hΛ.pr hΛ.pos
  have hK := hχ.bdd hM
  obtain ⟨R, -, dR, -, -, tR⟩ := exists_projLineCartesianSquare_of_isPullback Q (IsPullback.of_hasPullback Q.p Q.p)
  obtain ⟨Q₁, -, d₀, -, -, t₀⟩ := exists_projLineCartesianSquare_of_isPullback R (IsPullback.of_hasPullback R.p Q.j)
  obtain ⟨d, ha⟩ : ∃ d : ProjLineCartesianSquare Q₁ Q (Q.j ≫ Q.p), d.a = d₀.a ≫ dR.a := ⟨d₀.comp dR, rfl⟩
  have ht : fn d.a Q.t = Q₁.t := by rw [ha, fn_comp_eq_fn_fn₂, tR, t₀]
  obtain ⟨Δ, h₁, hΔ, hu⟩ := exists_section_sectionZeroSet_eq_range₂ Q₁.a1 Q.t
  have h₂ : Δ ≫ d.a = 𝟙 _ := Q.a1.hom_ext_of_isA1 (by rw [Category.assoc, d.wA, ← Category.assoc, h₁])
    (by rw [fn_comp_eq_fn_fn₂, ht, hΔ, fn_id_eq_self])
  have hbc : BCAlong Λ Q.p (Q.j ≫ Q.p) := (properBaseChange_projLine hI Q).baseChangeAlong_of_properBaseChange _
  obtain ⟨η⟩ := ShriekUnitData.nonempty (hζ := (hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p)) hbc h₁ h₂ hu hB y
  refine existsUnique_of_exists_of_unique ?_ fun v v' hv hv' => ?_
  · have bL := bdd_shriekPushforward y hB
    have bE := η.cω.bdd bL
    obtain ⟨z⟩ := nonempty_shriekPushforward_of_bdd Q bE
    obtain ⟨θ, hθ⟩ := z.exists_map y η.β.b
    have cθ := isCartesianOfDegree_shriek_eta hζ d₀ dR (properBaseChange_projLine (hI.pull Q.p) R) ha ht hB η hθ
    obtain ⟨σ, s₁, -, s₂⟩ := exists_section_sectionZeroSet_eq_range₂ Q.a1 0
    obtain ⟨ξ, hξ⟩ := hχ.exists_comp_toSchemeWithComplexHom_eq σ 0 (DerivedArrowOver.id M) s₁ (add_zero 0)
    obtain ⟨ξ', hξ'⟩ := η.cω.exists_comp_toSchemeWithComplexHom_eq σ 0 (DerivedArrowOver.id y.L) s₁ (add_zero 0)
    have cξ' := isCartesianOfDegree_left_of_composite hξ' (DerivedArrowOver.id_isCartesianOfDegree _) η.cω
    obtain ⟨γ⟩ := ShriekGysinData.nonempty (hζ.fn (Q.j ≫ Q.p)) s₁ s₂ (isCartesianOfDegree_left_of_composite hξ (DerivedArrowOver.id_isCartesianOfDegree _) hχ) hK x
    obtain ⟨γ'⟩ := ShriekGysinData.nonempty (hζ.fn (Q.j ≫ Q.p)) s₁ s₂ cξ' bE z
    obtain ⟨W₀, hW₀⟩ := cθ.exists_comp_toSchemeWithComplexHom_eq (𝟙 S) (m - 2) w (Category.id_comp _) (by omega)
    obtain ⟨u, hu⟩ := (shriekGysinData_isCartesianOfDegree hζ hM hχ γ).isPush_of_isIso_of_isCartesianOfDegree.exists_toSchemeWithComplexHom_comp_eq (𝟙 S) (m - 2) (W₀.comp γ'.b (𝟙 S) m) (Category.id_comp _)
      (by omega)
    obtain ⟨V, hV⟩ := η.cω.exists_comp_toSchemeWithComplexHom_eq (𝟙 _) (m - 2) (χ.comp u (Q.j ≫ Q.p) (m - 2)) (Category.id_comp _) (add_zero _)
    rw [toSchemeWithComplexHom_comp] at hu hV
    rw [toSchemeWithComplexHom_id] at hξ hξ'
    obtain ⟨W, hW⟩ := x.exists_map z V
    have e : ξ.comp V σ (m - 2) = u.comp ξ' σ (m - 2) := η.cω.shiftedHom_cancel (by
      rw [toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp, Category.assoc, Category.assoc, hV, hξ', reassoc_of% hξ, Category.comp_id])
    rw [toSchemeWithComplexHom_eq, toSchemeWithComplexHom_comp, toSchemeWithComplexHom_comp] at e
    obtain rfl : W = W₀ := (shriekGysinData_isCartesianOfDegree hζ bL η.cω γ').shiftedHom_cancel ((γ.nat γ' cξ' e hW).symm.trans hu)
    obtain ⟨w', hw'⟩ := x.exists_map y (V.comp η.β.b (𝟙 _) m)
    obtain rfl : w = w' := toSchemeWithComplexHom_inj (hW₀.symm.trans (ShriekPushforward.map_tri (by omega) hW hθ hw' (toSchemeWithComplexHom_comp _ _ _ _).symm))
    exact ⟨_, hw'⟩
  · obtain ⟨η'⟩ := ShriekUnitData.nonempty (hζ := (hζ.fn (Q.j ≫ Q.p)).fn (Q₁.j ≫ Q₁.p)) hbc h₁ h₂ hu hK x
    obtain ⟨W, a₁, a₂⟩ := η'.nat η hv
    obtain ⟨W', b₁, b₂⟩ := η'.nat η hv'
    obtain rfl : W = W' := η.cω.shiftedHom_cancel (a₁.symm.trans b₁)
    obtain ⟨χ₁, hχ₁⟩ := hχ.exists_comp_toSchemeWithComplexHom_eq (Q₁.j ≫ Q₁.p) 0 ((DerivedArrowOver.cartesianArrow d.a K).comp χ _ 0 d.wA) rfl (add_zero 0)
    have c₁ := isCartesianOfDegree_left_of_composite hχ₁ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hχ _ _) hχ
    exact (shriekGysinData_isCartesianOfDegree (hζ.fn (Q.j ≫ Q.p)) hK c₁ η'.β).isPush_of_isIso_of_isCartesianOfDegree.shiftedHom_cancel (a₂.trans b₂.symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {S S' S'' : SmallScheme₂} {l k : ℕ}

theorem shriek_map_comp {Q'' : P1 S''} {Q' : P1 S'} {Q : P1 S} {g₁ : S'' ⟶ S'} {g₂ : S' ⟶ S} {g₃ : S'' ⟶ S}
    (d₁ : ProjLineCartesianSquare Q'' Q' g₁) (d₂ : ProjLineCartesianSquare Q' Q g₂)
    (d : ProjLineCartesianSquare Q'' Q g₃) (hG : d₁.G ≫ d₂.G = d.G) (ha : d₁.a ≫ d₂.a = d.a) (hg : g₁ ≫ g₂ = g₃) {C₁ : D Λ Q''.A}
    {C₂ : D Λ Q'.A} {C₃ : D Λ Q.A} {x : ShriekPushforward Q'' C₁} {y : ShriekPushforward Q' C₂} {z : ShriekPushforward Q C₃} {m₁ m₂ : ℤ}
    {v₁ : DerivedArrowOver d₁.a m₁ C₁ C₂} {v₂ : DerivedArrowOver d₂.a m₂ C₂ C₃} {w₁ : DerivedArrowOver g₁ m₁ x.L y.L} {w₂ : DerivedArrowOver g₂ m₂ y.L z.L}
    (h₁ : d₁.Map x y v₁ w₁) (h₂ : d₂.Map y z v₂ w₂) (c : ℤ) (hc : m₁ + m₂ = c) :
    d.Map x z (v₁.comp v₂ d.a c ha hc) (w₁.comp w₂ g₃ c hg hc) := by
  subst hc; exact ProjLineCartesianSquare.map_comp d₁ d₂ d hG ha hg h₁ h₂

variable [hΛ : Coef Λ l k]
include hΛ

theorem bijective_comp_affineLine_baseChange [IsQuasiCompactSeparated S] [IsQuasiCompactSeparated S'] {Q' : P1 S'} {Q : P1 S} {g : S' ⟶ S} (d : ProjLineCartesianSquare Q' Q g) (hbc : BCAlong Λ Q.p g)
    {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {ζ' : Γ(S', ⊤)} (hζ' : Prim (l ^ k) ζ') {n : ℤ} {K : D Λ S'} {L : D Λ S}
    {K' : D Λ Q'.A} {L' : D Λ Q.A} (hK : Bdd K) (hL : Bdd L) {φ : DerivedArrowOver g n K L} (hφ : φ.IsPush)
    {ψ : DerivedArrowOver (Q'.j ≫ Q'.p) 0 K' K} (hψ : ψ.IsCartesianOfDegree) {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 L' L} (hχ : χ.IsCartesianOfDegree)
    {φ' : DerivedArrowOver d.a n K' L'} (x' : ShriekPushforward Q' K') (x : ShriekPushforward Q L') {γ' : DerivedArrowOver (𝟙 S') 2 x'.L K} (hγ' : γ'.IsCartesianOfDegree)
    {γ : DerivedArrowOver (𝟙 S) 2 x.L L} (hγ : γ.IsCartesianOfDegree) {wφ : DerivedArrowOver g n x'.L x.L} (hw : d.Map x' x φ' wφ)
    (hnat : γ'.comp φ g (n + 2) (Category.id_comp g) (add_comm 2 n) = wφ.comp γ g (n + 2) (Category.comp_id g) rfl)
    {B : D Λ Q.A} (hB : Bdd B) (m c : ℤ) (hc : n + m = c) :
    Function.Bijective fun v : DerivedArrowOver (𝟙 Q.A) m L' B => φ'.comp v d.a c (Category.comp_id _) hc := by
  have hcc := DerivedArrowOver.cart_isCartesianOfDegree d.a B
  obtain ⟨y⟩ := nonempty_shriekPushforward_of_bdd Q hB
  obtain ⟨y'⟩ := nonempty_shriekPushforward_of_bdd Q' (hcc.bdd hB)
  obtain ⟨w₀, hw₀, -⟩ := d.exists_map y' y (DerivedArrowOver.cartesianArrow d.a B)
  have cw₀ : w₀.IsCartesianOfDegree := d.isCartesianOfDegree_of_map_baseChange hbc y' y hB hcc hw₀
  have pγ : γ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree γ).2 hγ
  have pγ' : γ'.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree γ').2 hγ'
  have ff' := fun w => existsUnique_map_shriekPushforward Q' hζ' hK hψ (hcc.bdd hB) x' y' (m := c) w
  have ff := fun w => existsUnique_map_shriekPushforward Q hζ hL hχ hB x y (m := m) w
  have hid' : (ProjLineCartesianSquare.id Q').G ≫ d.G = d.G := Category.id_comp _
  have hida' : (ProjLineCartesianSquare.id Q').a ≫ d.a = d.a := Category.id_comp _
  have hid : d.G ≫ (ProjLineCartesianSquare.id Q).G = d.G := Category.comp_id _
  have hida : d.a ≫ (ProjLineCartesianSquare.id Q).a = d.a := Category.comp_id _
  have fA : ∀ {u : DerivedArrowOver (𝟙 Q'.A) c K' ((derivedEtalePullback Λ d.a).obj B)} {w' : DerivedArrowOver (𝟙 S') c x'.L y'.L}, x'.Map y' u w' →
      d.Map x' y (u.comp (DerivedArrowOver.cartesianArrow d.a B) d.a c (Category.id_comp _) (add_zero c))
        (w'.comp w₀ g c (Category.id_comp _) (add_zero c)) :=
    fun {u w'} h => shriek_map_comp (ProjLineCartesianSquare.id Q') d d hid' hida' (Category.id_comp g) h hw₀ c (add_zero c)
  have fB : ∀ {v : DerivedArrowOver (𝟙 Q.A) m L' B} {w : DerivedArrowOver (𝟙 S) m x.L y.L}, x.Map y v w →
      d.Map x' y (φ'.comp v d.a c (Category.comp_id _) hc) (wφ.comp w g c (Category.comp_id _) hc) :=
    fun {v w} h => shriek_map_comp d (ProjLineCartesianSquare.id Q) d hid hida (Category.comp_id g) hw h c hc
  have fC : ∀ {r₁ r₂ : DerivedArrowOver d.a c K' B} {w : DerivedArrowOver g c x'.L y.L}, d.Map x' y r₁ w → d.Map x' y r₂ w → r₁ = r₂ := by
    intro r₁ r₂ w h₁ h₂
    obtain ⟨u₁, rfl⟩ := (hcc.bij (𝟙 _) d.a (Category.id_comp _) c c (add_zero c) K').2 r₁
    obtain ⟨u₂, rfl⟩ := (hcc.bij (𝟙 _) d.a (Category.id_comp _) c c (add_zero c) K').2 r₂
    obtain ⟨w₁, hw₁, -⟩ := (ProjLineCartesianSquare.id Q').exists_map x' y' u₁
    obtain ⟨w₂, hw₂, -⟩ := (ProjLineCartesianSquare.id Q').exists_map x' y' u₂
    have e₁ := d.map_unique h₁ (fA hw₁)
    have e₂ := d.map_unique h₂ (fA hw₂)
    have e₃ : w₁ = w₂ := (cw₀.bij (𝟙 _) g (Category.id_comp _) c c (add_zero c) x'.L).1 (e₁.symm.trans e₂)
    subst e₃
    have : u₁ = u₂ := (ff' w₁).unique hw₁ hw₂
    rw [this]
  have hq : n + (m - 2) + 2 = c := by omega
  have key : ∀ e : DerivedArrowOver (𝟙 S) (m - 2) L y.L,
      wφ.comp (γ.comp e (𝟙 S) m (Category.comp_id _) (by omega)) g c (Category.comp_id _) hc =
        γ'.comp (φ.comp e g (n + (m - 2)) (Category.comp_id _) rfl) g c (Category.id_comp _) (by omega) := by
    intro e
    have A1 := DerivedArrowOver.comp_assoc wφ γ e (Category.comp_id g) (Category.comp_id (𝟙 S)) (Category.comp_id g)
      rfl (show 2 + (m - 2) = m by omega) (show n + 2 + (m - 2) = c by omega)
    have A2 := DerivedArrowOver.comp_assoc γ' φ e (Category.id_comp g) (Category.comp_id g) (Category.comp_id g)
      (add_comm 2 n) rfl (show n + 2 + (m - 2) = c by omega)
    rw [← A1, ← hnat, A2]
  constructor
  · intro v₁ v₂ h
    dsimp only at h
    obtain ⟨w₁, hw₁, -⟩ := (ProjLineCartesianSquare.id Q).exists_map x y v₁
    obtain ⟨w₂, hw₂, -⟩ := (ProjLineCartesianSquare.id Q).exists_map x y v₂
    obtain ⟨e₁, he₁⟩ := (pγ.bij (𝟙 S) (𝟙 S) (Category.comp_id _) (m - 2) m (by omega) y.L).2 w₁
    obtain ⟨e₂, he₂⟩ := (pγ.bij (𝟙 S) (𝟙 S) (Category.comp_id _) (m - 2) m (by omega) y.L).2 w₂
    dsimp only at he₁ he₂
    have b₁ := fB hw₁
    have b₂ := fB hw₂
    rw [h] at b₁
    have e3 := d.map_unique b₁ b₂
    rw [← he₁, ← he₂, key, key] at e3
    have e4 := (pγ'.bij g g (Category.id_comp _) (n + (m - 2)) c (by omega) y.L).1 e3
    have e5 := (hφ.bij (𝟙 S) g (Category.comp_id _) (m - 2) (n + (m - 2)) rfl y.L).1 e4
    subst e5
    have : w₁ = w₂ := he₁.symm.trans he₂
    subst this
    exact (ff w₁).unique hw₁ hw₂
  · intro r
    obtain ⟨u, rfl⟩ := (hcc.bij (𝟙 _) d.a (Category.id_comp _) c c (add_zero c) K').2 r
    obtain ⟨w', hw', -⟩ := (ProjLineCartesianSquare.id Q').exists_map x' y' u
    obtain ⟨e', he'⟩ := (pγ'.bij (𝟙 S') (𝟙 S') (Category.comp_id _) (n + (m - 2)) c (by omega) y'.L).2 w'
    dsimp only at he'
    obtain ⟨e, he⟩ := (hφ.bij (𝟙 S) g (Category.comp_id _) (m - 2) (n + (m - 2)) rfl y.L).2
      (e'.comp w₀ g (n + (m - 2)) (Category.id_comp _) (add_zero _))
    dsimp only at he
    obtain ⟨v, hv, -⟩ := ff (γ.comp e (𝟙 S) m (Category.comp_id _) (by omega))
    refine ⟨v, ?_⟩
    apply fC (fB hv)
    have : wφ.comp (γ.comp e (𝟙 S) m (Category.comp_id _) (by omega)) g c (Category.comp_id _) hc =
        w'.comp w₀ g c (Category.id_comp _) (add_zero c) := by
      rw [key, he, ← he']
      exact (DerivedArrowOver.comp_assoc γ' e' w₀ (Category.comp_id _) (Category.id_comp g) (Category.id_comp g)
        (by omega) (add_zero _) (add_zero c)).symm
    rw [this]
    exact fA hw'

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}

theorem isZero_of_id_eq_zero {K : D Λ X} (h : DerivedArrowOver.id K = 0) : IsZero K := by
  have h1 : (DerivedArrowOver.id K).IsCartesianOfDegree := DerivedArrowOver.id_isCartesianOfDegree K
  rw [h] at h1
  have h2 : IsIso ((0 : DerivedArrowOver (𝟙 X) 0 K K).hom) := h1
  have h3 : IsZero (K⟦(0 : ℤ)⟧) := IsZero.of_epi_eq_zero ((0 : DerivedArrowOver (𝟙 X) 0 K K).hom) rfl
  exact h3.of_iso ((shiftFunctorZero (D Λ X) ℤ).app K).symm

theorem push_of_bdd {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hK : Bdd K) (hL : Bdd L)
    (H : ∀ (m : ℤ) (M : D Λ Y), Bdd M → Function.Bijective fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f m) : φ.IsPush := by
  obtain ⟨a, ha⟩ := id hK
  obtain ⟨L', φ', -, hp⟩ := DerivedArrowOver.exists_push f K a
  obtain ⟨ι, hι⟩ := (hp.bij (𝟙 Y) f (Category.comp_id _) 0 0 rfl L).2 φ
  simp only at hι
  have hL' : Bdd L' := hp.bdd hK
  obtain ⟨C, T, rfl⟩ := Tri.exists_cone ι
  have hC : Bdd C := T.bdd₃ hL hL'
  have q1 : f ≫ 𝟙 Y = f := Category.comp_id _
  have q2 : 𝟙 Y ≫ 𝟙 Y = 𝟙 Y := Category.comp_id _
  have ass : ∀ (m : ℤ) (ψ : DerivedArrowOver (𝟙 Y) m L C), φ'.comp (T.a.comp ψ (𝟙 Y) m) f m = φ.comp ψ f m := fun m ψ => by
    rw [← hι]; exact (DerivedArrowOver.comp_assoc _ _ _ q1 q2 q1 _ _ _).symm
  have inj : ∀ (m : ℤ) (ψ₁ ψ₂ : DerivedArrowOver (𝟙 Y) m L C), T.a.comp ψ₁ (𝟙 Y) m = T.a.comp ψ₂ (𝟙 Y) m → ψ₁ = ψ₂ :=
    fun m ψ₁ ψ₂ e => (H m C hC).1 (by
      show φ.comp ψ₁ f m = φ.comp ψ₂ f m
      rw [← ass, ← ass, e])
  have sur : ∀ (m : ℤ) (ψ' : DerivedArrowOver (𝟙 Y) m L' C), ∃ ψ : DerivedArrowOver (𝟙 Y) m L C, T.a.comp ψ (𝟙 Y) m = ψ' := fun m ψ' => by
    obtain ⟨ψ, hψ⟩ := (H m C hC).2 (φ'.comp ψ' f m)
    simp only at hψ
    exact ⟨ψ, (hp.bij (𝟙 Y) f q1 m m (zero_add m) C).1 (by
      show φ'.comp _ f m = φ'.comp ψ' f m
      rw [ass, hψ])⟩
  have hc : T.c = 0 := inj 1 _ _ (by rw [T.a_c, DerivedArrowOver.comp_zero])
  obtain ⟨y, hy⟩ := T.ex₃ 0 1 (add_zero 1) C (DerivedArrowOver.id C) (by rw [DerivedArrowOver.comp_id, hc])
  obtain ⟨z, rfl⟩ := sur 0 y
  have hid : DerivedArrowOver.id C = 0 := by
    rw [← hy, ← DerivedArrowOver.comp_assoc _ _ _ q2 q2 q2 (add_zero 0) (add_zero 0) (add_zero 0), T.b_a, DerivedArrowOver.zero_comp]
  have hcart : T.a.IsCartesianOfDegree := T.isCartesianOfDegree_a_iff.2 (isZero_of_id_eq_zero hid)
  have hpush : T.a.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 hcart
  rw [← hι]
  exact hp.comp hpush _ _

variable [hΛ : Coef Λ l k]
include hΛ

theorem gam_nat_id {Q : P1 S} {ζ : Γ(S, ⊤)} {hζ : Prim (l ^ k) ζ} {s : Γ(S, ⊤)} {M M' : D Λ S}
    {K K' : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} {χ' : DerivedArrowOver (Q.j ≫ Q.p) 0 K' M'} {x : ShriekPushforward Q K} {x' : ShriekPushforward Q K'}
    (G : sectionGysinData Q hζ s χ x) (G' : sectionGysinData Q hζ s χ' x') {m : ℤ} (u : DerivedArrowOver (𝟙 S) m M' M) (v : DerivedArrowOver (𝟙 Q.A) m K' K)
    (hv : χ'.comp u (Q.j ≫ Q.p) m = v.comp χ (Q.j ≫ Q.p) m) (w : DerivedArrowOver (𝟙 S) m x'.L x.L) (hw : x'.Map x v w) :
    G'.γ.comp u (𝟙 S) (m + 2) = w.comp G.γ (𝟙 S) (m + 2) :=
  gysin_naturality (ProjLineCartesianSquare.id Q) (fn_id_eq_self _) (fn_id_eq_self _).symm G G' (fn_id_eq_self _).symm u v
    (comp_eq_comp_of_base_congr (Category.comp_id _).symm _ _ _ _ _ _ hv) w hw

theorem isPush_projLine_chart_of_prim [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {K : D Λ Q.A} {L : D Λ S}
    {φ : DerivedArrowOver (Q.j ≫ Q.p) 0 K L} (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : φ.IsPush := by
  have hK : Bdd K := hφ.bdd hL
  refine push_of_bdd hK hL fun m N hN => ?_
  have hcN := DerivedArrowOver.cart_isCartesianOfDegree (Q.j ≫ Q.p) N
  have hB : Bdd ((derivedEtalePullback Λ (Q.j ≫ Q.p)).obj N) := hcN.bdd hN
  obtain ⟨x⟩ := nonempty_shriekPushforward_of_bdd Q hK
  obtain ⟨y⟩ := nonempty_shriekPushforward_of_bdd Q hB
  obtain ⟨GA⟩ := gam_exists Q hζ 0 hL hφ x
  obtain ⟨GB⟩ := gam_exists Q hζ 0 hN hcN y
  have hpL : GA.γ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 GA.cart
  have q1 : 𝟙 S ≫ 𝟙 S = 𝟙 S := Category.comp_id _
  have q2 : (Q.j ≫ Q.p) ≫ 𝟙 S = Q.j ≫ Q.p := Category.comp_id _
  have q3 : 𝟙 Q.A ≫ Q.j ≫ Q.p = Q.j ≫ Q.p := Category.id_comp _
  constructor
  · intro u₁ u₂ e
    simp only at e
    obtain ⟨v, hv⟩ := (hcN.bij (𝟙 _) (Q.j ≫ Q.p) q3 m m (add_zero m) K).2 (φ.comp u₁ (Q.j ≫ Q.p) m)
    simp only at hv
    obtain ⟨w, hw, -⟩ := (ProjLineCartesianSquare.id Q).exists_map x y v
    have n1 := gam_nat_id GB GA u₁ v hv.symm w hw
    have n2 := gam_nat_id GB GA u₂ v (by rw [← e]; exact hv.symm) w hw
    exact (hpL.bij (𝟙 S) (𝟙 S) q1 m (m + 2) (by omega) N).1 (n1.trans n2.symm)
  · intro v₀
    obtain ⟨v, hv⟩ := (hcN.bij (𝟙 _) (Q.j ≫ Q.p) q3 m m (add_zero m) K).2 v₀
    simp only at hv
    obtain ⟨w, hw, -⟩ := (ProjLineCartesianSquare.id Q).exists_map x y v
    obtain ⟨u, hu⟩ := (hpL.bij (𝟙 S) (𝟙 S) q1 m (m + 2) (by omega) N).2 (w.comp GB.γ (𝟙 S) (m + 2))
    simp only at hu
    refine ⟨u, ?_⟩
    simp only
    obtain ⟨v', hv'⟩ := (hcN.bij (𝟙 _) (Q.j ≫ Q.p) q3 m m (add_zero m) K).2 (φ.comp u (Q.j ≫ Q.p) m)
    simp only at hv'
    obtain ⟨w', hw', -⟩ := (ProjLineCartesianSquare.id Q).exists_map x y v'
    have n1 := gam_nat_id GB GA u v' hv'.symm w' hw'
    have hww : w' = w := (GB.cart.bij (𝟙 S) (𝟙 S) q1 m (m + 2) (by omega) x.L).1 (n1.symm.trans hu)
    subst hww
    obtain ⟨vv, -, hvv⟩ := existsUnique_map_shriekPushforward Q hζ hL hφ hB x y w'
    have e1 : v' = v := (hvv _ hw').trans (hvv _ hw).symm
    rw [← hv', e1, hv]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}

theorem prim_cover (hp : 0 < l) (k : ℕ) (hl : Inv l S) :
    ∃ (S' : SmallScheme₂) (π : S' ⟶ S) (ζ : Γ(S', ⊤)), IsFinite π ∧ Etale π ∧ Surjective π ∧ Prim (l ^ k) ζ :=
  prim_cover' (pow_pos hp k) (by
    have h : IsUnit ((l : Γ(S, ⊤)) ^ k) := IsUnit.pow k hl
    rw [Inv, Nat.cast_pow]; exact h)

variable [hΛ : Coef Λ l k]
include hΛ

theorem push_a1 [IsQuasiCompactSeparated S] {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {A : SmallScheme₂} {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t)
    {K : D Λ A} {L : D Λ S} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : φ.IsPush := by
  obtain ⟨Q⟩ := P1.nonempty S
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := Q.a1 A f fun _ => t
  obtain ⟨b, ⟨b1, b2⟩, -⟩ := h Q.A (Q.j ≫ Q.p) fun _ => Q.t
  have a2 : fn a Q.t = t := a2 ()
  have b2 : fn b t = Q.t := b2 ()
  have hab : a ≫ b = 𝟙 A := (h A f fun _ => t).unique
    ⟨by rw [Category.assoc, b1, a1], fun _ => by rw [fn_comp_eq_fn_fn₂, b2, a2]⟩
    ⟨Category.id_comp _, fun _ => fn_id_eq_self _⟩
  have hba : b ≫ a = 𝟙 Q.A := (Q.a1 Q.A (Q.j ≫ Q.p) fun _ => Q.t).unique
    ⟨by rw [Category.assoc, a1, b1], fun _ => by rw [fn_comp_eq_fn_fn₂, a2, b2]⟩
    ⟨Category.id_comp _, fun _ => fn_id_eq_self _⟩
  have : IsIso a := ⟨b, hab, hba⟩
  have hc := DerivedArrowOver.cart_isCartesianOfDegree b K
  have hc1 : ((DerivedArrowOver.cartesianArrow b K).comp φ (Q.j ≫ Q.p) 0 b1).IsCartesianOfDegree := hc.comp hφ _ _
  have hp := isPush_projLine_chart_of_prim Q hζ hc1 hL
  obtain ⟨c', hc'⟩ := (hc.bij a (𝟙 A) hab 0 0 (add_zero 0) K).2 (DerivedArrowOver.id K)
  simp only at hc'
  have hcc : c'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hc' ▸ DerivedArrowOver.id_isCartesianOfDegree K) hc
  have hcp : c'.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree c').2 hcc
  have e : c'.comp ((DerivedArrowOver.cartesianArrow b K).comp φ (Q.j ≫ Q.p) 0 b1) f 0 a1 = φ := by
    rw [← DerivedArrowOver.comp_assoc c' (DerivedArrowOver.cartesianArrow b K) φ hab b1 (Category.id_comp f) (add_zero 0) (add_zero 0) (add_zero 0), hc',
      DerivedArrowOver.id_comp]
  rw [← e]
  exact hcp.comp hp _ _

theorem homotopyInvariance_isPush_affineLine {A : SmallScheme₂} [IsQuasiCompactSeparated S] (hl : Inv l S) {f : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t) {K : D Λ A} {L : D Λ S}
    {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) (hL : Bdd L) : φ.IsPush := by
  obtain ⟨S', π, ζ, h1, h2, h3, hζ⟩ := prim_cover hΛ.pr.pos k hl
  have : IsQuasiCompactSeparated S' := IsQuasiCompactSeparated.of_hom π
  have sq := IsPullback.of_hasPullback f π
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.fst f π) K) (DerivedArrowOver.cartesianArrow π L) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hc' : φ'.IsCartesianOfDegree := by
    have hc2 : (φ'.comp (DerivedArrowOver.cartesianArrow π L) (pullback.fst f π ≫ f) 0 hb.sq.w.symm (add_zero 0)).IsCartesianOfDegree := by
      rw [hb.w]; exact hb.c₁.comp hφ _ _
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc2 hb.c₂
  have ha : IsAffineLineOver (pullback.snd f π) (fn (pullback.fst f π) t) := IsAff.bc h sq
  have hp : φ'.IsPush := push_a1 hζ ha hc' ((DerivedArrowOver.cart_isCartesianOfDegree π L).bdd hL)
  refine DerivedArrowOver.isPush_of_cover φ (hφ.bdd hL) fun s => ?_
  exact ⟨S', _, π, h2, _, _, _, _, φ', _, _, h3.surj s, hb, hp⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}

theorem inv_pow_of_inv (hl : Inv l S) : Inv (l ^ k) S := by
  have h : IsUnit ((l : Γ(S, ⊤)) ^ k) := IsUnit.pow k hl
  unfold Inv
  rwa [Nat.cast_pow]

theorem ofD_isCartesianOfDegree_of_isIso₂ {K L : D Λ X} {n : ℤ} (a : L ⟶ K⟦n⟧) [IsIso a] : (DerivedArrowOver.ofD (n := n) (show ShiftedHom L K n from a)).IsCartesianOfDegree := by
  show IsIso ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app L)).comp (show ShiftedHom L K n from a) (add_zero n))
  rw [ShiftedHom.mk₀_comp]
  infer_instance

theorem isPush_of_bijective_comp_bdd {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hK : Bdd K) (hL : Bdd L)
    (H : ∀ (m c : ℤ) (hc : n + m = c) (M : D Λ Y), Bdd M →
      Function.Bijective fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f c (Category.comp_id _) hc) : φ.IsPush := by
  let σ : DerivedArrowOver (𝟙 X) n K (K⟦n⟧) := DerivedArrowOver.ofD (n := n) (show ShiftedHom (K⟦n⟧) K n from 𝟙 (K⟦n⟧))
  have cσ : σ.IsCartesianOfDegree := ofD_isCartesianOfDegree_of_isIso₂ (𝟙 (K⟦n⟧))
  have pσ : σ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree σ).2 cσ
  obtain ⟨φ₁, rfl⟩ := (pσ.bij f f (Category.id_comp _) 0 n (add_zero n) L).2 φ
  have p₁ : φ₁.IsPush := by
    refine push_of_bdd (pσ.bdd hK) hL fun m M hM => ?_
    have h1 := H m (n + m) rfl M hM
    have h2 := pσ.bij f f (Category.id_comp _) m (n + m) rfl M
    refine (Function.Bijective.of_comp_iff' h2 _).1 ?_
    convert h1 using 1
    funext ψ
    exact (DerivedArrowOver.comp_assoc σ φ₁ ψ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero n) (zero_add m) rfl).symm
  exact pσ.comp p₁ _ _

variable [hΛ : Coef Λ l k]
include hΛ

theorem smoothBaseChange_affineLine : SmoothBaseChangeAffineLine Λ l k := by
  intro S S' _ _ hl Q ζ hζ g
  obtain ⟨Q', -, d, -, -, ht⟩ := exists_projLineCartesianSquare_of_isPullback Q (IsPullback.of_hasPullback Q.p g)
  have sq₀ : IsPullback (Q'.j ≫ Q'.p) d.a g (Q.j ≫ Q.p) := (d.sq.flip.paste_vert d.sqP).flip
  have hbc : BCAlong Λ Q.p g := (properBaseChange_projLine (inv_pow_of_inv (k := k) hl) Q).baseChangeAlong_of_properBaseChange g
  refine bcAlong_of_isPullback sq₀ fun n K L K' L' φ' φ ψ χ h hK hφ => ?_
  have hL : Bdd L := hφ.bdd hK
  have hK' : Bdd K' := h.c₁.bdd hK
  have hL' : Bdd L' := h.c₂.bdd hL
  obtain ⟨x'⟩ := nonempty_shriekPushforward_of_bdd Q' hK'
  obtain ⟨x⟩ := nonempty_shriekPushforward_of_bdd Q hL'
  obtain ⟨G⟩ := gam_exists Q hζ 0 hL h.c₂ x
  obtain ⟨G'⟩ := gam_exists Q' (hζ.fn g) 0 hK h.c₁ x'
  obtain ⟨w, hw, -⟩ := d.exists_map x' x φ'
  have hnat := gysin_naturality d ht (map_zero _).symm G G' rfl φ φ' h.w.symm w hw
  refine isPush_of_bijective_comp_bdd hK' hL' fun m c hc M hM => ?_
  exact bijective_comp_affineLine_baseChange d hbc hζ (hζ.fn g) hK hL hφ h.c₁ h.c₂ x' x G'.cart G.cart hw hnat hM m c hc

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k]
include hΛ
theorem baseChangeAlong_of_smooth [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated S] [IsQuasiCompactSeparated S'] (hl : Inv l S) (g : S' ⟶ S) (f : X ⟶ S) [Smooth f] : BCAlong Λ g f := by
  obtain ⟨T, π, ζ, hf, he, hs, hζ⟩ := prim_cover' (pow_pos hΛ.pr.pos k) (inv_pow_of_inv (k := k) hl)
  have qT : IsQuasiCompactSeparated T := IsQuasiCompactSeparated.of_hom π
  have qP : IsQuasiCompactSeparated (pullback g π) := IsQuasiCompactSeparated.of_hom (pullback.fst g π)
  apply bcAlong_of_etale_local
  intro x
  obtain ⟨t, ht⟩ := hs.surj (f x)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := π) x t ht.symm
  refine ⟨pullback f π, pullback.fst f π, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [pullback.condition]
  exact bcAlong_comp_of_isPullback (IsPullback.of_hasPullback g π) (baseChangeAlong_etale g π)
    (smooth_prim (smoothBaseChange_affineLine (Λ := Λ)) (hl.pull π) hζ (pullback.snd g π) (pullback.snd f π))
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias existsUnique_map_shriek := existsUnique_map_shriekPushforward
alias IsAffineLineOver.isPush' := homotopyInvariance_isPush_affineLine
alias smooth_base_change := baseChangeAlong_of_smooth
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {S : SmallScheme₂} {l k : ℕ}

def cpt_Gam.Ψ {n : ℕ} [Tor Λ n] {Q : P1 S} {ζ : Γ(S, ⊤)} {hζ : Prim n ζ} {M : D Λ S} {K : D Λ Q.A}
    {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} {B' : D Λ Q.P} {e : DerivedArrowOver Q.j 0 K B'} (G : cpt_Gam n Q hζ χ e) : DerivedArrowOver Q.p 2 B' M :=
  G.φ.comp G.w Q.p 2

theorem cpt_Gam.push {n : ℕ} [Tor Λ n] {Q : P1 S} {ζ : Γ(S, ⊤)} {hζ : Prim n ζ} {M : D Λ S} {K : D Λ Q.A}
    {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} {B' : D Λ Q.P} {e : DerivedArrowOver Q.j 0 K B'} (G : cpt_Gam n Q hζ χ e) : G.Ψ.IsPush :=
  G.hφ.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 G.hw) _ _

theorem cancel_ce_of_isExt0 {X Y : SmallScheme₂} {j : X ⟶ Y} [IsOpenImmersion j] {K K' : D Λ X} {L M : D Λ Y} {φ : DerivedArrowOver j 0 K L}
    (h : φ.IsExt0) {χ : DerivedArrowOver j 0 K' M} (hχ : χ.IsCartesianOfDegree) {m : ℤ} {a a' : DerivedArrowOver (𝟙 Y) m M L}
    (w : χ.ce ≫ a.ce = χ.ce ≫ a'.ce) : a = a' := by
  obtain ⟨b, hb⟩ := h.1.ex (𝟙 X) m (χ.comp a j m) (by simp)
  rw [DerivedArrowOver.comp_ce] at hb
  refine (h.bij (IsPullback.of_id_snd (f := j)) χ hχ m b).unique (DerivedArrowOver.eq_of_ce_eq ?_) (DerivedArrowOver.eq_of_ce_eq ?_)
  · simp only [DerivedArrowOver.comp_ce, hb]
  · simp only [DerivedArrowOver.comp_ce, hb, w]

variable [hΛ : Coef Λ l k]
include hΛ

theorem cpt_psi_bij [IsQuasiCompactSeparated S] {Q : P1 S} {ζ : Γ(S, ⊤)} {hζ : Prim (l ^ k) ζ} {M : D Λ S} (hM : Bdd M)
    {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {B' : D Λ Q.P} {e : DerivedArrowOver Q.j 0 K B'}
    (he : e.IsExt0) (G : cpt_Gam (l ^ k) Q hζ χ e) {B : D Λ Q.P} (hB : Bdd B) (hv : VanOn B (Set.range Q.j)ᶜ)
    {C : D Λ S} {Φ : DerivedArrowOver Q.p 0 B C} (hΦ : Φ.IsPush) (m m' : ℤ) (hm : 2 + m' = m) :
    ∃ β : DerivedArrowOver (𝟙 Q.P) m B' B → DerivedArrowOver (𝟙 S) m' M C, Function.Bijective β ∧
      ∀ v, G.Ψ.ce ≫ (β v).ce = v.ce ≫ Φ.ce := by
  have hc : (DerivedArrowOver.cartesianArrow Q.j B).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree _ _, hv⟩
  let x : ShriekPushforward Q K := ⟨B', e, he, G.L, G.φ, G.hφ⟩
  let y : ShriekPushforward Q ((derivedEtalePullback Λ Q.j).obj B) := ⟨B, DerivedArrowOver.cartesianArrow Q.j B, hc, C, Φ, hΦ⟩
  have key := fun w : DerivedArrowOver (𝟙 S) m G.L C => existsUnique_map_shriek Q hζ hM hχ (hc.1.bdd hB) x y w
  have ex : ∀ v : DerivedArrowOver (𝟙 Q.P) m B' B, ∃ w : DerivedArrowOver (𝟙 S) m' M C, G.Ψ.ce ≫ w.ce = v.ce ≫ Φ.ce := fun v => by
    obtain ⟨w, hw⟩ := G.push.ex (𝟙 S) m' (v.comp Φ Q.p m) (by simp)
    exact ⟨w, by rw [hw, DerivedArrowOver.comp_ce]⟩
  choose β hβ using ex
  refine ⟨β, ⟨fun v₁ v₂ h => ?_, fun w => ?_⟩, hβ⟩
  · obtain ⟨a₁, h₁⟩ := hc.1.ex (𝟙 _) m (e.comp v₁ Q.j m) (by simp)
    obtain ⟨a₂, h₂⟩ := hc.1.ex (𝟙 _) m (e.comp v₂ Q.j m) (by simp)
    have mp : ∀ v a, a.ce ≫ (DerivedArrowOver.cartesianArrow Q.j B).ce = (e.comp v Q.j m).ce → β v = β v₁ →
        x.Map y a (G.w.comp (β v₁) (𝟙 S) m) := fun v a ha hv => ⟨v, DerivedArrowOver.eq_of_ce_eq (by rw [← ha, DerivedArrowOver.comp_ce]),
      DerivedArrowOver.eq_of_ce_eq (by
        have := hβ v
        rw [hv, cpt_Gam.Ψ, DerivedArrowOver.comp_ce, Category.assoc] at this
        simpa only [DerivedArrowOver.comp_ce] using this)⟩
    have := (key _).unique (mp v₁ a₁ h₁ rfl) (mp v₂ a₂ h₂ h.symm)
    subst this
    exact cancel_ce_of_isExt0 hc he.1 (by rw [← DerivedArrowOver.comp_ce _ _ (Category.comp_id _) (zero_add m), ← h₁, h₂, DerivedArrowOver.comp_ce])
  · obtain ⟨a, ⟨v, -, hv⟩, -⟩ := key (G.w.comp w (𝟙 S) m)
    refine ⟨v, G.push.cancel ?_⟩
    have := congrArg DerivedArrowOver.ce hv
    simp only [DerivedArrowOver.comp_ce] at this
    rw [hβ, cpt_Gam.Ψ, DerivedArrowOver.comp_ce, Category.assoc]
    exact this.symm

theorem cpt_push_isLE [IsQuasiCompactSeparated S] {Q : P1 S} {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) {B : D Λ Q.P} (hB : Bdd B)
    (hv : VanOn B (Set.range Q.j)ᶜ) {C : D Λ S} {Φ : DerivedArrowOver Q.p 0 B C} (hΦ : Φ.IsPush) (b : ℤ) [B.IsLE b] :
    C.IsLE (b + 2) := by
  refine cpt_isLE_of_hom _ _ fun M hM w => ?_
  obtain ⟨B', e, he, h1, -⟩ := exists_isExt0 Q.j ((derivedEtalePullback Λ (Q.j ≫ Q.p)).obj M)
  have := h1 _ (IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree (Q.j ≫ Q.p) M) (b + 2 + 1) _ (add_zero _))
  obtain ⟨G⟩ := cpt_gam_exists Q hζ ⟨_, hM⟩ (DerivedArrowOver.cart_isCartesianOfDegree _ M) he
  obtain ⟨β, hβ, w'⟩ := cpt_psi_bij ⟨_, hM⟩ (DerivedArrowOver.cart_isCartesianOfDegree _ M) he G hB hv hΦ 2 0 rfl
  obtain ⟨v, rfl⟩ := hβ.2 w
  have h0 : v = 0 := DerivedArrowOver.eq_zero_of_le v (b + 2 + 1) b (by omega)
  refine G.push.cancel ?_
  rw [w', h0, ← DerivedArrowOver.comp_ce _ _ (Category.id_comp Q.p) (add_zero 2),
    ← DerivedArrowOver.comp_ce _ _ (Category.comp_id Q.p) (add_zero 2), DerivedArrowOver.zero_comp, DerivedArrowOver.comp_zero]

theorem cpt_perf_step [IsQuasiCompactSeparated S] {Q : P1 S} {ζ : Γ(S, ⊤)} {hζ : Prim (l ^ k) ζ} (hl : Inv (l ^ k) S) {M : D Λ S}
    (hM : Bdd M) {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) {J : D Λ Q.P} {e : DerivedArrowOver Q.j 0 K J}
    (he : e.IsExt0) (G : cpt_Gam (l ^ k) Q hζ χ e) {T : Set S} {T' : Set Q.P} (h₁ : T' ⊆ Set.range Q.j)
    (h₂ : ∀ z ∈ T', Q.p z ∈ T) {n n' : ℤ} (hn : 2 + n = n') {t : EtaleHypercohomology M n →ₗ[Λ] Λ} (ht : PerfOn T t) :
    ∃ t' : EtaleHypercohomology J n' →ₗ[Λ] Λ, PerfOn T' t' ∧ ∀ c, t' (G.Ψ.act c n') = t c := by
  let E := LinearEquiv.ofBijective (G.Ψ.actLinearMap n n' hn) (G.push.acyc n n' hn)
  have hE : ∀ c, (t ∘ₗ E.symm.toLinearMap) (G.Ψ.act c n') = t c := fun c => congrArg t (E.symm_apply_apply c)
  refine ⟨t ∘ₗ E.symm.toLinearMap, fun B a b _ _ hv i m h => ?_, hE⟩
  obtain ⟨C, Φ, hC, hΦ⟩ := DerivedArrowOver.exists_push Q.p B a
  have hv' := cpt_vanOn_mono hv (Set.compl_subset_compl.2 h₁)
  have := cpt_push_isLE hζ ⟨a, ‹_›⟩ hv' hΦ b
  have hvC : VanOn C Tᶜ := vanOn_push_of_properBaseChange (properBaseChange_projLine hl Q) ⟨a, ‹_›⟩ hΦ hv fun z hz hz' => hz (h₂ z hz')
  obtain ⟨β, hβ, w⟩ := cpt_psi_bij hM hχ he G ⟨a, ‹_›⟩ hv' hΦ m (m - 2) (by omega)
  refine (cpt_transfer _ _ β hβ (Φ.actLinearMap i i (zero_add i)) (hΦ.acyc i i (zero_add i)) fun v c => ?_).2
    (ht C a (b + 2) hvC i (m - 2) (by omega))
  have e1 : v.act (Φ.act c i (zero_add i)) n' h = G.Ψ.act ((β v).act c n (by omega)) n' hn :=
    DerivedArrowOver.act_eq_cpt hn (by
      rw [DerivedArrowOver.ce_act_eq_ce_comp v, DerivedArrowOver.ce_act_eq_ce_comp (β v), Category.assoc, DerivedArrowOver.ce_act_comp_ce_u Φ, reassoc_of% w])
  exact (congrArg (t ∘ₗ E.symm.toLinearMap) e1).trans (hE _)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Y' V : SmallScheme₂}

theorem indep_thom_nat {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ) {g : Y' ⟶ Y} {K' P' : D Λ Y'} {K P : D Λ Y}
    {ρ' : DerivedArrowOver (𝟙 Y') 0 P' K'} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (φ : DerivedArrowOver g 0 K' K) (ψ : DerivedArrowOver g 0 P' P)
    (w : ψ.comp ρ g 0 = ρ'.comp φ g 0) {ζ' : Γ(Y', ⊤)} (hζ' : Prim n ζ') (e₁ : ζ' = fn g ζ) {d : ℕ}
    {t : Fin d → Γ(Y, ⊤)} {t' : Fin d → Γ(Y', ⊤)} (e₂ : ∀ i, t' i = fn g (t i))
    (hρ' : IsRes (Zer t') ρ') (hρ : IsRes (Zer t) ρ) :
    (thom n hζ' t' hρ').comp ψ g (2 * d) = φ.comp (thom n hζ t hρ) g (2 * d) :=
  ind_comp_congr _ _ _ _ rfl (zero_add _) _ _ _ _ _ _ _ _ (thom_nat hζ φ ψ w hζ' e₁ e₂ hρ' hρ)

theorem zeroSet_eq_preimage_of_eq_fn {ι : Type} (g : Y' ⟶ Y) (t : ι → Γ(Y, ⊤)) {t' : ι → Γ(Y', ⊤)} (e : ∀ i, t' i = fn g (t i)) :
    Zer t' = g ⁻¹' Zer t := by
  ext y
  simp only [Zer, Set.mem_setOf_eq, Set.mem_preimage, e, ← Scheme.preimage_basicOpen_top]
  rfl

theorem indep_pull (g : Y' ⟶ Y) {T : Set Y} {P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)} (hρ : IsRes T ρ) :
    ∃ ρ' : DerivedArrowOver (𝟙 Y') 0 ((derivedEtalePullback Λ g).obj P) (done Λ Y'), IsRes (g ⁻¹' T) ρ' ∧
      (DerivedArrowOver.cartesianArrow g P).comp ρ g 0 = ρ'.comp (DerivedArrowOver.u g) g 0 := by
  obtain ⟨ρ', h⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := g) (ModuleCat.of Λ Λ)).bij (𝟙 Y') g (by simp) 0 0 (by simp) _).2
    ((DerivedArrowOver.cartesianArrow g P).comp ρ g 0)
  exact ⟨ρ', IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.u g) hρ (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) h.symm, h.symm⟩

variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem indep_homotopy [IsQuasiCompactSeparated V] (hl : Inv l V) {A W V₀ : SmallScheme₂} {p : A ⟶ V} {t : Γ(A, ⊤)} (hA : IsAffineLineOver p t) (j : W ⟶ A)
    [Etale j] {T : Set V} (hT : IsClosed T) (hg : ∀ x : GPt A, x.pt ∈ p ⁻¹' T → ∃! y : Sp x.Ω ⟶ W, y ≫ j = x.x)
    {d : ℕ} (H : Fin d → Γ(W, ⊤)) (hH : Zer H = (j ≫ p) ⁻¹' T) {ζ : Γ(V, ⊤)} (hζ : Prim (l ^ k) ζ) {v : V₀ ⟶ V}
    {ζ₀ : Γ(V₀, ⊤)} (hζ₀ : Prim (l ^ k) ζ₀) (eζ : ζ₀ = fn v ζ) (s₀ s₁ : V₀ ⟶ W) (w₀ : s₀ ≫ j ≫ p = v)
    (w₁ : s₁ ≫ j ≫ p = v) {h₀ h₁ : Fin d → Γ(V₀, ⊤)} (e₀ : ∀ i, h₀ i = fn s₀ (H i)) (e₁ : ∀ i, h₁ i = fn s₁ (H i))
    {P₀ : D Λ V₀} {ρ₀ : DerivedArrowOver (𝟙 V₀) 0 P₀ (done Λ V₀)} (r₀ : IsRes (Zer h₀) ρ₀) (r₁ : IsRes (Zer h₁) ρ₀) :
    thom (l ^ k) hζ₀ h₀ r₀ = thom (l ^ k) hζ₀ h₁ r₁ := by
  obtain ⟨J, P, R, -, hρ, -⟩ := exists_res_tri hT (done Λ V)
  obtain ⟨ρW, hW, wW⟩ := indep_pull (j ≫ p) hρ
  have hW' : IsRes (Zer H) ρW := hH ▸ hW
  let θW := thom (l ^ k) (hζ.fn (j ≫ p)) H hW'
  have hcA := DerivedArrowOver.cart_isCartesianOfDegree p P
  obtain ⟨y, hy⟩ := (hcA.bij j (j ≫ p) rfl (2 * d) (2 * d) (by simp) (done Λ W)).2
    (θW.comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) (j ≫ p) (2 * d))
  obtain ⟨θA, hθA, -⟩ := res_excision (hT.preimage p.continuous) hg (VanOn.pull hcA hρ.1) (K := done Λ A)
    ⟨0, inferInstance⟩ (φ := DerivedArrowOver.u j) (DerivedArrowOver.cst_isCartesianOfDegree _) (2 * d) y
  have hp : (DerivedArrowOver.u (Λ := Λ) p).IsPush := hA.isPush' hl (DerivedArrowOver.cst_isCartesianOfDegree _) ⟨0, inferInstance⟩
  obtain ⟨θ, hθ⟩ := (hp (2 * d) (2 * d) (by simp) P).2 (θA.comp (DerivedArrowOver.cartesianArrow p P) p (2 * d))
  beta_reduce at hy hθ
  have key : θW.comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) (j ≫ p) (2 * d) = (DerivedArrowOver.u (j ≫ p)).comp θ (j ≫ p) (2 * d) :=
    calc _ = y.comp (DerivedArrowOver.cartesianArrow p P) (j ≫ p) (2 * d) := hy.symm
      _ = ((DerivedArrowOver.u j).comp θA j (2 * d)).comp (DerivedArrowOver.cartesianArrow p P) (j ≫ p) (2 * d) := by rw [hθA]
      _ = (DerivedArrowOver.u j).comp (θA.comp (DerivedArrowOver.cartesianArrow p P) p (2 * d)) (j ≫ p) (2 * d) := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = (DerivedArrowOver.u j).comp ((DerivedArrowOver.u p).comp θ p (2 * d)) (j ≫ p) (2 * d) := by rw [hθ]
      _ = ((DerivedArrowOver.u j).comp (DerivedArrowOver.u p) (j ≫ p) 0).comp θ (j ≫ p) (2 * d) := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = _ := by rw [DerivedArrowOver.cst_comp _ rfl]
  have hz : ∀ (s : V₀ ⟶ W) (w : s ≫ j ≫ p = v) (h : Fin d → Γ(V₀, ⊤)) (e : ∀ i, h i = fn s (H i)),
      Zer h = v ⁻¹' T := fun s w h e => by
    rw [zeroSet_eq_preimage_of_eq_fn s H e, hH, ← w]; ext; simp
  have r₀' : IsRes (v ⁻¹' T) ρ₀ := hz s₀ w₀ h₀ e₀ ▸ r₀
  obtain ⟨ψ₀, hψ₀, hu⟩ := IsRes.lift (DerivedArrowOver.u v) r₀' hρ (hT.preimage v.continuous) (fun _ h => h)
  have hc₀ : ψ₀.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree (DerivedArrowOver.u v) r₀' hρ (DerivedArrowOver.cst_isCartesianOfDegree _) hψ₀
  have main : ∀ (s : V₀ ⟶ W) (w : s ≫ j ≫ p = v) (h : Fin d → Γ(V₀, ⊤)) (e : ∀ i, h i = fn s (H i))
      (r : IsRes (Zer h) ρ₀), (thom (l ^ k) hζ₀ h r).comp ψ₀ v (2 * d) = (DerivedArrowOver.u v).comp θ v (2 * d) := by
    intro s w h e r
    obtain ⟨ψ, hψ, -⟩ := IsRes.lift (DerivedArrowOver.u s) r hW' (isClosed_zer₂ _) (zeroSet_eq_preimage_of_eq_fn s H e).le
    have a1 : ψ.comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) v 0 = ψ₀ := hu _ (
      calc (ψ.comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) v 0).comp R.b v 0
          = ψ.comp ((DerivedArrowOver.cartesianArrow (j ≫ p) P).comp R.b (j ≫ p) 0) v 0 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = ψ.comp (ρW.comp (DerivedArrowOver.u (j ≫ p)) (j ≫ p) 0) v 0 := by rw [wW]
        _ = (ψ.comp ρW s 0).comp (DerivedArrowOver.u (j ≫ p)) v 0 := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
        _ = (ρ₀.comp (DerivedArrowOver.u s) s 0).comp (DerivedArrowOver.u (j ≫ p)) v 0 := by rw [hψ]
        _ = ρ₀.comp ((DerivedArrowOver.u s).comp (DerivedArrowOver.u (j ≫ p)) v 0) v 0 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
        _ = _ := by rw [DerivedArrowOver.cst_comp _ w])
    have a2 := indep_thom_nat (hζ.fn (j ≫ p)) (DerivedArrowOver.u s) ψ hψ hζ₀ (by rw [eζ, ← fn_comp_apply_kummer, w]) e r hW'
    calc _ = (thom (l ^ k) hζ₀ h r).comp (ψ.comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) v 0) v (2 * d) := by rw [a1]
      _ = ((thom (l ^ k) hζ₀ h r).comp ψ s (2 * d)).comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) v (2 * d) :=
        (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = ((DerivedArrowOver.u s).comp θW s (2 * d)).comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) v (2 * d) := by rw [a2]
      _ = (DerivedArrowOver.u s).comp (θW.comp (DerivedArrowOver.cartesianArrow (j ≫ p) P) (j ≫ p) (2 * d)) v (2 * d) := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = (DerivedArrowOver.u s).comp ((DerivedArrowOver.u (j ≫ p)).comp θ (j ≫ p) (2 * d)) v (2 * d) := by rw [key]
      _ = ((DerivedArrowOver.u s).comp (DerivedArrowOver.u (j ≫ p)) v 0).comp θ v (2 * d) := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = _ := by rw [DerivedArrowOver.cst_comp _ w]
  exact (hc₀.bij (𝟙 V₀) v (by simp) (2 * d) (2 * d) (by simp) _).1
    ((main s₀ w₀ h₀ e₀ r₀).trans (main s₁ w₁ h₁ e₁ r₁).symm)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
open Matrix
variable {Λ : Type} [CommRing Λ] {X Y Y' V : SmallScheme₂}

def indep_fr (a : X ⟶ Y) : Γ(Y, ⊤) →+* Γ(X, ⊤) := a.appTop.hom
theorem indep_fr_apply (a : X ⟶ Y) (t : Γ(Y, ⊤)) : indep_fr a t = fn a t := rfl
theorem indep_fr_comp (a : Y' ⟶ X) (b : X ⟶ Y) : indep_fr (a ≫ b) = (indep_fr a).comp (indep_fr b) :=
  RingHom.ext fun t => fn_comp_apply_kummer a b t
theorem indep_mem (a : X ⟶ Y) (t : Γ(Y, ⊤)) (x : X) : x ∈ X.basicOpen (indep_fr a t) ↔ a x ∈ Y.basicOpen t := by
  rw [indep_fr_apply, ← Scheme.preimage_basicOpen_top]; rfl
def indep_ev (y : Y) : Γ(Y, ⊤) →+* Y.residueField y := (Y.Γevaluation y).hom
theorem indep_ev_eq (y : Y) (t : Γ(Y, ⊤)) : indep_ev y t = 0 ↔ y ∉ Y.basicOpen t :=
  Y.evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) y trivial t

theorem mem_zeroSet_mulVec_iff_of_mem_basicOpen_det {d : ℕ} (G : Matrix (Fin d) (Fin d) Γ(Y, ⊤)) (h : Fin d → Γ(Y, ⊤)) {y : Y}
    (hy : y ∈ Y.basicOpen G.det) : y ∈ Zer (G *ᵥ h) ↔ y ∈ Zer h := by
  have z : ∀ t : Fin d → Γ(Y, ⊤), y ∈ Zer t ↔ indep_ev y ∘ t = 0 := fun t => by
    rw [funext_iff]; exact forall_congr' fun i => (indep_ev_eq y (t i)).symm
  have e : indep_ev y ∘ (G *ᵥ h) = G.map (indep_ev y) *ᵥ (indep_ev y ∘ h) :=
    funext fun i => RingHom.map_mulVec _ _ _ _
  have hd : (G.map (indep_ev y)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact fun c => (indep_ev_eq y _).1 c hy
  rw [z, z, e]
  exact ⟨Matrix.eq_zero_of_mulVec_eq_zero hd, fun c => by rw [c, mulVec_zero]⟩

theorem basicOpen_eq_of_eq_mul_unit_pow {t t' u : Γ(Y, ⊤)} {n : ℕ} (hu : IsUnit u) (e : t' = t * u ^ n) : Y.basicOpen t' = Y.basicOpen t := by
  rw [e, Scheme.basicOpen_mul, Y.basicOpen_of_isUnit (hu.pow n), inf_top_eq]

section
variable {n : ℕ} [Tor Λ n] {ζ : Γ(Y, ⊤)} (hζ : Prim n ζ)
theorem bet_eq_of_eq_mul_pow {t t' u : Γ(Y, ⊤)} (hu : IsUnit u) (e : t' = t * u ^ n) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K}
    (r : IsRes (SectionZeroSet t) ρ) (r' : IsRes (SectionZeroSet t') ρ) : kummerGysinArrow n hζ t r = kummerGysinArrow n hζ t' r' := by
  refine isKummerGysinMap.unique ?_ (isKummerGysinMap_bet n hζ t' r')
  obtain ⟨J, R, U, j, _, hv, A, c, k, h1, -, hj, hc, hk, hb⟩ := isKummerGysinMap_bet n hζ t r
  have e' : fn j t' = fn j t * fn j u ^ n := by
    rw [e, ← indep_fr_apply, map_mul, map_pow]; rfl
  have hv' : IsUnit (fn j t') := e' ▸ hv.mul ((hu.map (indep_fr j)).pow n)
  exact ⟨J, R, U, j, inferInstance, hv', A, c, k, h1, r', by rw [hj, basicOpen_eq_of_eq_mul_unit_pow hu e], hc,
    by rw [kap_mul_pow (hζ.fn j) hv e' hv', hk], hb⟩

theorem zeroSet_eq_of_eq_mul_unit_pow {ι : Type} {t t' : ι → Γ(Y, ⊤)} (e : ∀ i, ∃ u, IsUnit u ∧ t' i = t i * u ^ n) :
    Zer t' = Zer t := by
  ext y
  refine forall_congr' fun i => ?_
  obtain ⟨u, hu, e⟩ := e i
  rw [basicOpen_eq_of_eq_mul_unit_pow hu e]

theorem indep_thom_diag {d : ℕ} {t t' : Fin d → Γ(Y, ⊤)} (e : ∀ i, ∃ u, IsUnit u ∧ t' i = t i * u ^ n)
    {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (r : IsRes (Zer t) ρ) (r' : IsRes (Zer t') ρ) :
    thom n hζ t r = thom n hζ t' r' := by
  induction d generalizing K P ρ with
  | zero =>
    obtain rfl : t = t' := Subsingleton.elim _ _
    rfl
  | succ d ih =>
    obtain ⟨⟨P₁, ρ₁, ρ₂, h₁, h₂, rfl⟩⟩ := nonempty_zeroSetRestrictionSteps t r
    obtain ⟨u, hu, e0⟩ := e 0
    have et : ∀ i, ∃ u, IsUnit u ∧ Fin.tail t' i = Fin.tail t i * u ^ n := fun i => e i.succ
    have h₁' : IsRes (SectionZeroSet (t' 0)) ρ₁ := by unfold SectionZeroSet; rw [basicOpen_eq_of_eq_mul_unit_pow hu e0]; exact h₁
    have h₂' : IsRes (Zer (Fin.tail t')) ρ₂ := by rw [zeroSet_eq_of_eq_mul_unit_pow et]; exact h₂
    rw [thom_succ hζ t h₁ h₂ r, thom_succ hζ t' h₁' h₂' r', bet_eq_of_eq_mul_pow hζ hu e0 h₁ h₁', ih et h₂ h₂']

variable (Λ) in
def indep_E {d : ℕ} (h h' : Fin d → Γ(Y, ⊤)) : Prop := Zer h = Zer h' ∧
  ∀ (P : D Λ Y) (ρ : DerivedArrowOver (𝟙 Y) 0 P (done Λ Y)) (r : IsRes (Zer h) ρ) (r' : IsRes (Zer h') ρ),
    thom n hζ h r = thom n hζ h' r'
variable {hζ} {d : ℕ} {h h' h'' : Fin d → Γ(Y, ⊤)}
theorem indep_E.symm (a : indep_E Λ hζ h h') : indep_E Λ hζ h' h := ⟨a.1.symm, fun P ρ r r' => (a.2 P ρ r' r).symm⟩
theorem indep_E.trans (a : indep_E Λ hζ h h') (b : indep_E Λ hζ h' h'') : indep_E Λ hζ h h'' :=
  ⟨a.1.trans b.1, fun P ρ r r' => (a.2 P ρ r (a.1 ▸ r)).trans (b.2 P ρ _ r')⟩
theorem indep_E.diag (e : ∀ i, ∃ u, IsUnit u ∧ h' i = h i * u ^ n) : indep_E Λ hζ h h' :=
  ⟨(zeroSet_eq_of_eq_mul_unit_pow e).symm, fun _ _ r r' => indep_thom_diag hζ e r r'⟩
end

variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem indep_unip [IsQuasiCompactSeparated V] (hl : Inv l V) {d : ℕ} (h : Fin d → Γ(V, ⊤)) (N : Matrix (Fin d) (Fin d) Γ(V, ⊤))
    (hN : ∀ (A : SmallScheme₂) (p : A ⟶ V) (t : Γ(A, ⊤)) (a : A), p a ∈ Zer h →
      a ∈ A.basicOpen (1 + t • N.map (indep_fr p)).det) {ζ : Γ(V, ⊤)} (hζ : Prim (l ^ k) ζ) {V₀ : SmallScheme₂} (v : V₀ ⟶ V)
    (hv : IsUnit (indep_fr v (1 + N).det)) :
    indep_E Λ (hζ.fn v) (indep_fr v ∘ h) (indep_fr v ∘ ((1 + N) *ᵥ h)) := by
  obtain ⟨A, p, t, hA⟩ := exists_isAff V Unit
  let G := 1 + t () • N.map (indep_fr p)
  let j := (A.basicOpen G.det).ι
  have hj : ∀ a, a ∈ Set.range j ↔ a ∈ A.basicOpen G.det := fun a => by simp [j]
  let H : Fin d → Γ((A.basicOpen G.det).toScheme, ⊤) := indep_fr j ∘ (G *ᵥ (indep_fr p ∘ h))
  have hH : Zer H = (j ≫ p) ⁻¹' Zer h := by
    rw [zeroSet_eq_preimage_of_eq_fn j (G *ᵥ (indep_fr p ∘ h)) (t' := H) fun _ => rfl]
    ext w
    rw [Set.mem_preimage, mem_zeroSet_mulVec_iff_of_mem_basicOpen_det G _ ((hj _).1 ⟨w, rfl⟩), zeroSet_eq_preimage_of_eq_fn p h (t' := indep_fr p ∘ h) fun _ => rfl]
    simp
  have sec : ∀ (c : Γ(V, ⊤)), IsUnit (indep_fr v (1 + c • N).det) → ∃ s : V₀ ⟶ (A.basicOpen G.det).toScheme,
      s ≫ j ≫ p = v ∧ ∀ i, (indep_fr v ∘ ((1 + c • N) *ᵥ h)) i = fn s (H i) := by
    intro c hc
    obtain ⟨σ, ⟨h1, h2⟩, -⟩ := hA V₀ v fun _ => indep_fr v c
    have h3 : ∀ z, indep_fr σ (indep_fr p z) = indep_fr v z := fun z => by rw [← h1, indep_fr_comp]; rfl
    have hG : G.map (indep_fr σ) = (1 + c • N).map (indep_fr v) := by
      ext a b
      simp only [G, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, h3,
        Matrix.one_apply]
      rw [indep_fr_apply σ (t ()), h2]
      split_ifs <;> simp
    have hd : indep_fr σ G.det = indep_fr v (1 + c • N).det := by
      rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hG]
    have hr : Set.range σ ⊆ Set.range j := by
      rintro _ ⟨y, rfl⟩
      rw [hj, ← indep_mem, hd, V₀.basicOpen_of_isUnit hc]; trivial
    have hs := IsOpenImmersion.lift_fac j σ hr
    refine ⟨IsOpenImmersion.lift j σ hr, by rw [reassoc_of% hs, h1], fun i => ?_⟩
    change _ = fn _ (fn j _)
    rw [← fn_comp_apply_kummer, hs, ← indep_fr_apply, RingHom.map_mulVec, hG, Function.comp_apply, RingHom.map_mulVec]
    congr 1
    exact funext fun i => (h3 _).symm
  obtain ⟨s₀, w₀, e₀⟩ := sec 0 (by simp)
  obtain ⟨s₁, w₁, e₁⟩ := sec 1 (by simpa using hv)
  simp only [zero_smul, add_zero, one_mulVec, one_smul] at e₀ e₁
  refine ⟨?_, fun P ρ r r' => indep_homotopy hl (t := t ()) hA j (isClosed_zer₂ h)
    (fun x hx => ind_lift_open j x ((hj _).2 (hN A p (t ()) _ hx))) H hH hζ _ rfl s₀ s₁ w₀ w₁ e₀ e₁ r r'⟩
  rw [zeroSet_eq_preimage_of_eq_fn s₀ H e₀, zeroSet_eq_preimage_of_eq_fn s₁ H e₁, hH, ← Set.preimage_comp, ← Set.preimage_comp]
  congr 1
  ext y
  simp only [Function.comp_apply, ← Scheme.Hom.comp_apply, w₀, w₁]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
open Matrix
variable {Λ : Type} [CommRing Λ] {X Y Y' V : SmallScheme₂} {κ : Type} [Field κ]

def indep_c (f : V ⟶ Sp κ) : κ →+* Γ(V, ⊤) := (indep_fr f).comp (Scheme.ΓSpecIso (.of κ)).inv.hom
def indep_e (x : Sp κ ⟶ V) : Γ(V, ⊤) →+* κ := (Scheme.ΓSpecIso (.of κ)).hom.hom.comp (indep_fr x)
theorem indep_e_c {f : V ⟶ Sp κ} {x : Sp κ ⟶ V} (hx : x ≫ f = 𝟙 _) (a : κ) : indep_e x (indep_c f a) = a := by
  change (Scheme.ΓSpecIso (.of κ)).hom.hom (fn x (fn f _)) = a
  rw [← fn_comp_apply_kummer, hx]
  simp [fn]
theorem indep_e_eq (x : Sp κ ⟶ V) (t : Γ(V, ⊤)) (p : Sp κ) : indep_e x t = 0 ↔ x p ∉ V.basicOpen t := by
  rw [← indep_mem]
  have e : indep_fr x t = (Scheme.ΓSpecIso (.of κ)).inv.hom (indep_e x t) := by simp [indep_e]
  rw [e]
  refine ⟨fun h => by rw [h, map_zero, Scheme.basicOpen_zero]; exact id, fun h => ?_⟩
  by_contra h'
  exact h (by rw [Scheme.basicOpen_of_isUnit _ ((IsUnit.mk0 _ h').map _)]; trivial)

theorem indep_exists_map {Z : SmallScheme₂} [IsAffine Z] {B : Type} [CommRing B] (ψ : Γ(Z, ⊤) →+* B) :
    ∃ a : Sp B ⟶ Z, ∀ t, fn a t = (Scheme.ΓSpecIso (.of B)).inv (ψ t) := by
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ Z.isoSpec.inv, fun t => ?_⟩
  have h1 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)
  have h2 : Z.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso Γ(Z, ⊤)).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
      ← Scheme.Hom.comp_appTop, ← Scheme.isoSpec_hom, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [fn_comp_apply_kummer]
  unfold fn
  rw [h2]
  exact (congrArg (fun φ => φ.hom t) h1).symm

theorem indep_unr [IsAffine V] {f : V ⟶ Sp κ} {x : Sp κ ⟶ V} (hx : x ≫ f = 𝟙 _) {d : ℕ} {h : Fin d → Γ(V, ⊤)}
    (hh : IsChart f h) (m : ∀ i, indep_e x (h i) = 0) :
    RingHom.ker (indep_e x) ≤ Ideal.span (Set.range h) ⊔ RingHom.ker (indep_e x) ^ 2 := by
  obtain ⟨A, a, t, c, hA, _, hc, ht⟩ := hh
  have := hA.isAffineHom
  have : IsAffine A := isAffine_of_isAffineHom a
  set I := Ideal.span (Set.range h) ⊔ RingHom.ker (indep_e x) ^ 2
  let q := Ideal.Quotient.mk I
  let q' := (q.comp (indep_c f)).comp (indep_e x)
  obtain ⟨g₁, h₁⟩ := indep_exists_map q
  obtain ⟨g₂, h₂⟩ := indep_exists_map q'
  have hf : g₁ ≫ f = g₂ ≫ f := by
    refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun z => ?_))
    obtain ⟨y, rfl⟩ : ∃ y : κ, (Scheme.ΓSpecIso (.of κ)).inv.hom y = z :=
      ⟨(Scheme.ΓSpecIso (.of κ)).hom.hom z, by simp⟩
    change fn _ _ = fn _ _
    rw [fn_comp_apply_kummer, fn_comp_apply_kummer, h₁, h₂]
    congr 1
    change q (indep_c f y) = q (indep_c f (indep_e x (indep_c f y)))
    rw [indep_e_c hx]
  have hq : ∀ i, q (h i) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  have hg : g₁ ≫ c = g₂ ≫ c := (hA _ (g₁ ≫ f) fun _ => 0).unique
    ⟨by rw [Category.assoc, hc], fun i => by rw [fn_comp_apply_kummer, ht, h₁, hq, map_zero]⟩
    ⟨by rw [Category.assoc, hc, hf], fun i => by
      rw [fn_comp_apply_kummer, ht, h₂]; simp only [q', RingHom.comp_apply, m, map_zero]⟩
  have hφ : ∀ z, q (indep_fr c z) = q' (indep_fr c z) := fun z => by
    have : fn g₁ (fn c z) = fn g₂ (fn c z) := by rw [← fn_comp_apply_kummer, ← fn_comp_apply_kummer, hg]
    rw [h₁, h₂] at this
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Γ(V, ⊤) ⧸ I))).inv).1 this
  have hu : (indep_fr c).FormallyUnramified :=
    HasRingHomProperty.appTop (P := @AlgebraicGeometry.FormallyUnramified) c inferInstance
  let := (indep_fr c).toAlgebra
  let : Algebra Γ(A, ⊤) (Γ(V, ⊤) ⧸ I) := (q.comp (indep_fr c)).toAlgebra
  have : Algebra.FormallyUnramified Γ(A, ⊤) Γ(V, ⊤) := hu
  let Q : Γ(V, ⊤) →ₐ[Γ(A, ⊤)] (Γ(V, ⊤) ⧸ I) := { q with commutes' := fun _ => rfl }
  let Q' : Γ(V, ⊤) →ₐ[Γ(A, ⊤)] (Γ(V, ⊤) ⧸ I) := { q' with commutes' := fun z => (hφ z).symm }
  have hn : IsNilpotent ((RingHom.ker (indep_e x)).map q) := ⟨2, by
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right⟩
  have hQ : Q = Q' := Algebra.FormallyUnramified.ext _ hn fun z => by
    rw [Ideal.Quotient.eq]
    change q z - q (indep_c f (indep_e x z)) ∈ _
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, map_sub, indep_e_c hx, sub_self])
  intro r hr
  have : q r = q (indep_c f (indep_e x r)) := AlgHom.congr_fun hQ r
  rw [(RingHom.mem_ker).1 hr, map_zero, map_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

theorem indep_noeth [IsAffine V] {f : V ⟶ Sp κ} {d : ℕ} {h : Fin d → Γ(V, ⊤)} (hh : IsChart f h) :
    IsNoetherianRing Γ(V, ⊤) := by
  obtain ⟨A, a, t, c, hA, _, hc, ht⟩ := hh
  have := hA.smooth
  have : Smooth a := SmoothOfRelativeDimension.smooth d a
  have : LocallyOfFiniteType f := by rw [← hc]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top V⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
open Matrix
variable {Λ : Type} [CommRing Λ] {X Y Y' V : SmallScheme₂} {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

theorem indep_const [IsQuasiCompactSeparated V] (hl : Inv l V) (f : V ⟶ Sp κ) {ζ : Γ(V, ⊤)} (hζ : Prim (l ^ k) ζ) {V₀ : SmallScheme₂} (v : V₀ ⟶ V)
    {d : ℕ} (g : Matrix (Fin d) (Fin d) κ) (hg : g.det ≠ 0) (h : Fin d → Γ(V, ⊤)) :
    indep_E Λ (hζ.fn v) (indep_fr v ∘ h) (indep_fr v ∘ (g.map (indep_c f) *ᵥ h)) := by
  revert h
  refine diagonal_transvection_induction_of_det_ne_zero (fun g => ∀ h : Fin d → Γ(V, ⊤),
    indep_E Λ (hζ.fn v) (indep_fr v ∘ h) (indep_fr v ∘ (g.map (indep_c f) *ᵥ h))) g hg ?_ ?_ ?_
  · intro D hD h
    refine indep_E.diag fun i => ?_
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (D i) (pow_pos hΛ.pr.pos k)
    have h0 : μ ≠ 0 := fun c => hD i (Finset.mem_univ _) (by rw [← hμ, c, zero_pow (pow_pos hΛ.pr.pos k).ne'])
    refine ⟨indep_fr v (indep_c f μ), ((IsUnit.mk0 _ h0).map _).map _, ?_⟩
    rw [diagonal_map (map_zero _), Function.comp_apply, mulVec_diagonal, ← hμ, map_pow, map_mul, map_pow, mul_comm]
    rfl
  · rintro ⟨i, j, hij, a⟩ h
    have e : (TransvectionStruct.toMatrix ⟨i, j, hij, a⟩).map (indep_c f) = 1 + single i j (indep_c f a) := by
      rw [TransvectionStruct.toMatrix, transvection, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
        map_single]
    rw [e]
    refine indep_unip hl h _ (fun A p t y _ => ?_) hζ v ?_
    · rw [map_single, smul_single]
      change y ∈ A.basicOpen (transvection _ _ _).det
      rw [det_transvection_of_ne _ _ hij, A.basicOpen_of_isUnit isUnit_one]; trivial
    · change IsUnit (indep_fr v (transvection _ _ _).det)
      rw [det_transvection_of_ne _ _ hij, map_one]; exact isUnit_one
  · intro A B _ _ hA hB h
    rw [Matrix.map_mul, ← mulVec_mulVec]
    exact (hB h).trans (hA _)

omit [IsAlgClosed κ] in
theorem indep_unip' [IsQuasiCompactSeparated V] (hl : Inv l V) {d : ℕ} (h : Fin d → Γ(V, ⊤)) (N : Matrix (Fin d) (Fin d) Γ(V, ⊤))
    (x : Sp κ ⟶ V) (hz : Zer h = Set.range x) (hN : ∀ i j, indep_e x (N i j) = 0) {ζ : Γ(V, ⊤)}
    (hζ : Prim (l ^ k) ζ) {V₀ : SmallScheme₂} (v : V₀ ⟶ V) (hv : IsUnit (indep_fr v (1 + N).det)) :
    indep_E Λ (hζ.fn v) (indep_fr v ∘ h) (indep_fr v ∘ ((1 + N) *ᵥ h)) := by
  refine indep_unip hl h N (fun A p t a ha => ?_) hζ v hv
  rw [hz] at ha
  obtain ⟨y, hy⟩ := ha
  by_contra c
  rw [← indep_ev_eq, RingHom.map_det] at c
  have : (indep_ev a).mapMatrix (1 + t • N.map (indep_fr p)) = 1 := by
    rw [map_add, map_one, add_eq_left]
    ext i j
    have : indep_ev a (indep_fr p (N i j)) = 0 := by
      rw [indep_ev_eq, indep_mem, ← hy, ← indep_e_eq]; exact hN i j
    simp [this]
  rw [this, det_one] at c
  exact one_ne_zero c

theorem indep_local [IsAffine V] (hl : Inv l V) {f : V ⟶ Sp κ} {x : Sp κ ⟶ V} (hx : x ≫ f = 𝟙 _) {d : ℕ}
    {h h' : Fin d → Γ(V, ⊤)} (hh : IsChart f h) (hh' : IsChart f h') (hz : Zer h = Set.range x)
    (hz' : Zer h' = Set.range x) {ζ : Γ(V, ⊤)} (hζ : Prim (l ^ k) ζ) :
    ∃ (V₀ : SmallScheme₂) (v : V₀ ⟶ V) (_ : IsOpenImmersion v), Set.range x ⊆ Set.range v ∧
      indep_E Λ (hζ.fn v) (indep_fr v ∘ h) (indep_fr v ∘ h') := by
  have : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_isAffine
  have := indep_noeth hh
  have m : ∀ {h : Fin d → Γ(V, ⊤)}, Zer h = Set.range x → ∀ i, indep_e x (h i) = 0 := fun hz i =>
    (indep_e_eq x _ (IsLocalRing.closedPoint κ)).2 ((hz.ge ⟨_, rfl⟩) i)
  obtain ⟨g, hg, e⟩ := exists_det_ne_zero_mulVec_sub_mem_ker_sq _ _ (indep_e_c hx) h h' (m hz) (m hz') (indep_unr hx hh (m hz))
    (indep_unr hx hh' (m hz'))
  obtain ⟨N, N', hN, hN', e'⟩ := exists_one_add_mulVec_eq (indep_e x) (IsNoetherian.noetherian _) _ h' (indep_unr hx hh' (m hz')) e
  have hz₂ : Zer (g.map (indep_c f) *ᵥ h) = Set.range x := by
    rw [← hz]
    ext y
    refine mem_zeroSet_mulVec_iff_of_mem_basicOpen_det _ _ ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, V.basicOpen_of_isUnit ((IsUnit.mk0 _ hg).map _)]; trivial
  have d1 : ∀ N : Matrix (Fin d) (Fin d) Γ(V, ⊤), (∀ i j, indep_e x (N i j) = 0) → indep_e x (1 + N).det = 1 := by
    intro N hN
    have : (indep_e x).mapMatrix N = 0 := by ext i j; exact hN i j
    rw [RingHom.map_det, map_add, map_one, this, add_zero, det_one]
  let δ := (1 + N).det * (1 + N').det
  have hr : ∀ a, a ∈ Set.range (V.basicOpen δ).ι ↔ a ∈ V.basicOpen δ := fun a => by simp
  have hu : IsUnit (indep_fr (V.basicOpen δ).ι δ) := isUnit_fn_of_mem_basicOpen _ _ fun y => (hr _).1 ⟨y, rfl⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  refine ⟨_, (V.basicOpen δ).ι, inferInstance, ?_, (indep_const hl f hζ _ g hg h).trans
    ((indep_unip' hl _ N x hz₂ hN hζ _ hu.1).trans ?_)⟩
  · rintro _ ⟨y, rfl⟩
    rw [hr]
    by_contra c
    rw [← indep_e_eq, map_mul, d1 N hN, d1 N' hN', mul_one] at c
    exact one_ne_zero c
  · rw [e']
    exact (indep_unip' hl _ N' x hz' hN' hζ _ hu.2).symm

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section
variable {Λ : Type} [CommRing Λ] {X V V₀ : SmallScheme₂}
theorem indep_restrict {n : ℕ} [Tor Λ n] (o : V₀ ⟶ V) {G : V ⟶ X} {g : V₀ ⟶ X} (hg : o ≫ G = g) {J : D Λ X}
    {E : DerivedArrowOver G 0 (done Λ V) J} {E₀ : DerivedArrowOver g 0 (done Λ V₀) J} (hE : (DerivedArrowOver.u o).comp E g 0 = E₀) {ζ : Γ(V, ⊤)}
    {hζ : Prim n ζ} {ζ₀ : Γ(V₀, ⊤)} (hζ₀ : Prim n ζ₀) (eζ : ζ₀ = fn o ζ) {d : ℕ} {h : Fin d → Γ(V, ⊤)}
    {h₀ : Fin d → Γ(V₀, ⊤)} (eh : ∀ i, h₀ i = fn o (h i)) {P : D Λ V} {ρ : DerivedArrowOver (𝟙 V) 0 P (done Λ V)}
    {hρ : IsRes (Zer h) ρ} {P' : D Λ X} {e' : DerivedArrowOver G 0 P P'} {b : DerivedArrowOver (𝟙 X) (2 * d) J P'} {c : EtaleHypercohomology P' 0}
    (he' : e'.IsCartesianOfDegree) (hb : E.comp b G (2 * d) = (thom n hζ h hρ).comp e' G (2 * d)) (hc : e'.act c 0 = ρ) :
    ∃ (P₀ : D Λ V₀) (ρ₀ : DerivedArrowOver (𝟙 V₀) 0 P₀ (done Λ V₀)) (r₀ : IsRes (Zer h₀) ρ₀) (e₀ : DerivedArrowOver g 0 P₀ P'), e₀.IsCartesianOfDegree ∧
      E₀.comp b g (2 * d) = (thom n hζ₀ h₀ r₀).comp e₀ g (2 * d) ∧ e₀.act c 0 = ρ₀ := by
  obtain ⟨ρ₀, r, w⟩ := indep_pull o hρ
  have r₀ : IsRes (Zer h₀) ρ₀ := by rw [zeroSet_eq_preimage_of_eq_fn o h eh]; exact r
  refine ⟨_, ρ₀, r₀, (DerivedArrowOver.cartesianArrow o P).comp e' g 0, (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he' _ _, ?_, ?_⟩
  · calc _ = ((DerivedArrowOver.u o).comp E g 0).comp b g (2 * d) := by rw [hE]
      _ = (DerivedArrowOver.u o).comp (E.comp b G (2 * d)) g (2 * d) := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = (DerivedArrowOver.u o).comp ((thom n hζ h hρ).comp e' G (2 * d)) g (2 * d) := by rw [hb]
      _ = ((DerivedArrowOver.u o).comp (thom n hζ h hρ) o (2 * d)).comp e' g (2 * d) := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = ((thom n hζ₀ h₀ r₀).comp (DerivedArrowOver.cartesianArrow o P) o (2 * d)).comp e' g (2 * d) := by
        rw [indep_thom_nat hζ (DerivedArrowOver.u o) (DerivedArrowOver.cartesianArrow o P) w hζ₀ eζ eh r₀ hρ]
      _ = _ := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
  · rw [← DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow o P) e' c (a := 0) (b := 0) (d := 0) hg (by simp) (by simp) (by simp), hc]
    apply ((DerivedArrowOver.cst_isCartesianOfDegree (f := o) (ModuleCat.of Λ Λ)).bij (𝟙 V₀) o (by simp) 0 0 (by simp) _).1
    exact (DerivedArrowOver.act_comp_u _ ρ (by simp)).trans w

theorem indep_chart {S : SmallScheme₂} (o : V₀ ⟶ V) [Etale o] {F : V ⟶ S} {d : ℕ} {h : Fin d → Γ(V, ⊤)} (hh : IsChart F h) :
    IsChart (o ≫ F) (indep_fr o ∘ h) := by
  obtain ⟨A, a, t, c, hA, _, hc, ht⟩ := hh
  exact ⟨A, a, t, o ≫ c, hA, inferInstance, by rw [Category.assoc, hc], fun i => by rw [fn_comp_apply_kummer, ht]; rfl⟩

theorem zeroSet_restrict_eq_range {T : SmallScheme₂} (o : V₀ ⟶ V) [IsOpenImmersion o] {x₀ : T ⟶ V₀} {x : T ⟶ V} (hx : x₀ ≫ o = x)
    {d : ℕ} {h : Fin d → Γ(V, ⊤)} (hz : Zer h = Set.range x) : Zer (indep_fr o ∘ h) = Set.range x₀ := by
  rw [zeroSet_eq_preimage_of_eq_fn o h (t' := indep_fr o ∘ h) fun _ => rfl, hz, ← hx]
  ext y
  simp only [Set.mem_preimage, Set.mem_range, Scheme.Hom.comp_apply, o.isOpenEmbedding.injective.eq_iff]

theorem indep_inv {κ : Type} [Field κ] {l k : ℕ} [hΛ : Coef Λ l k] {ζ : κ} (hζ : Prim (l ^ k) ζ) (f : V ⟶ Sp κ) :
    Inv l V := by
  have h1 : IsPrimitiveRoot ζ (l ^ k) := IsPrimitiveRoot.mk_of_lt ζ (pow_pos hΛ.pr.pos k) hζ.1
    fun i a b c => (hζ.2 i a b).ne_zero (by rw [c, sub_self])
  have : NeZero (l ^ k) := ⟨(pow_pos hΛ.pr.pos k).ne'⟩
  have h2 : ((l ^ k : ℕ) : κ) ≠ 0 := h1.neZero'.out
  have h3 : (l : κ) ≠ 0 := fun c => h2 (by rw [Nat.cast_pow, c, zero_pow hΛ.pos.ne'])
  have := (IsUnit.mk0 _ h3).map (indep_c f)
  rwa [map_natCast] at this
end

variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ
theorem indep_main [IsSeparated f] (he : e.IsExt0) {V V' : SmallScheme₂} {v : V ⟶ U} {v' : V' ⟶ U} {h : Fin d → Γ(V, ⊤)}
    {h' : Fin d → Γ(V', ⊤)} {x : Sp κ ⟶ V} {x' : Sp κ ⟶ V'} {w w' : EtaleHypercohomology J (2 * d)}
    (H : IsPtCl (l ^ k) hζ f e v h x w) (H' : IsPtCl (l ^ k) hζ f e v' h' x' w') (hx : x ≫ v = x' ≫ v') : w = w' := by
  obtain ⟨_, s, hh, hz, P, ρ, hρ, Q, a, b, c, ha, hv, hb, hc, rfl⟩ := H
  obtain ⟨_, s', hh', hz', P', ρ', hρ', Q', a', b', c', ha', hv', hb', hc', rfl⟩ := H'
  let p := pullback.lift x x' hx
  obtain ⟨W, hW, hp, -⟩ := exists_isAffineOpen_mem_and_subset (X := pullback v v') (U := ⊤)
    (x := p (IsLocalRing.closedPoint κ)) trivial
  have : IsAffine W.toScheme := hW
  have hr : Set.range p ⊆ Set.range W.ι := by
    rintro _ ⟨y, rfl⟩
    obtain rfl : y = IsLocalRing.closedPoint κ := Subsingleton.elim _ _
    rwa [Scheme.Opens.range_ι]
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ ≫ W.ι = p := ⟨_, IsOpenImmersion.lift_fac W.ι p hr⟩
  obtain ⟨o, ho⟩ : ∃ o, o = W.ι ≫ pullback.fst v v' := ⟨_, rfl⟩
  obtain ⟨o', ho'⟩ : ∃ o', o' = W.ι ≫ pullback.snd v v' := ⟨_, rfl⟩
  have : IsOpenImmersion o := ho ▸ inferInstance
  have : IsOpenImmersion o' := ho' ▸ inferInstance
  have x1 : x₁ ≫ o = x := by rw [ho, reassoc_of% hx₁, pullback.lift_fst]
  have x2 : x₁ ≫ o' = x' := by rw [ho', reassoc_of% hx₁, pullback.lift_snd]
  have oo : o' ≫ v' = o ≫ v := by rw [ho, ho', Category.assoc, Category.assoc, pullback.condition]
  have c2 : IsChart (o ≫ v ≫ j ≫ f) (indep_fr o' ∘ h') := by
    have := indep_chart o' hh'
    rwa [reassoc_of% oo] at this
  obtain ⟨V₀, q, _, hq, E⟩ := indep_local (Λ := Λ) (indep_inv (Λ := Λ) hζ (o ≫ v ≫ j ≫ f)) (x := x₁)
    (by rw [reassoc_of% x1, s]) (indep_chart o hh) c2 (zeroSet_restrict_eq_range o x1 hz) (zeroSet_restrict_eq_range o' x2 hz')
    (hζ.cn (o ≫ v ≫ j ≫ f))
  have uE : ∀ {A B : SmallScheme₂} (m : A ⟶ B) (n : B ⟶ U) (g : A ⟶ X) (r : A ⟶ U) (h₁ : m ≫ n ≫ j = g) (h₂ : m ≫ n = r)
      (h₃ : r ≫ j = g), (DerivedArrowOver.u m).comp ((DerivedArrowOver.u n).comp e (n ≫ j) 0) g 0 = (DerivedArrowOver.u r).comp e g 0 := by
    intro A B m n g r h₁ h₂ h₃
    calc _ = ((DerivedArrowOver.u m).comp (DerivedArrowOver.u n) r 0).comp e g 0 := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
      _ = _ := by rw [DerivedArrowOver.cst_comp _ h₂]
  obtain ⟨P₁, ρ₁, r₁, e₁, k₁, b₁, d₁⟩ := indep_restrict (q ≫ o) (g := (q ≫ o ≫ v) ≫ j) (by simp)
    (uE (q ≫ o) v _ (q ≫ o ≫ v) (by simp) (by simp) rfl) ((hζ.cn (o ≫ v ≫ j ≫ f)).fn q)
    (by simp only [cn, ← fn_comp_apply_kummer, Category.assoc]) (h₀ := indep_fr q ∘ indep_fr o ∘ h)
    (fun i => (fn_comp_apply_kummer q o _).symm) ha hb hc
  obtain ⟨P₂, ρ₂, r₂, e₂, k₂, b₂, d₂⟩ := indep_restrict (q ≫ o') (g := (q ≫ o ≫ v) ≫ j) (by simp [reassoc_of% oo])
    (uE (q ≫ o') v' _ (q ≫ o ≫ v) (by simp [reassoc_of% oo]) (by simp [oo]) rfl) ((hζ.cn (o ≫ v ≫ j ≫ f)).fn q)
    (by simp only [cn, ← fn_comp_apply_kummer, Category.assoc, reassoc_of% oo]) (h₀ := indep_fr q ∘ indep_fr o' ∘ h')
    (fun i => (fn_comp_apply_kummer q o' _).symm) ha' hb' hc'
  have : IsClosedImmersion (x ≫ v ≫ j) :=
    isClosedImmersion_of_comp_eq_id f (x ≫ v ≫ j) (by simp only [Category.assoc]; exact s)
  have r₂' : IsRes (Zer (indep_fr q ∘ indep_fr o ∘ h)) ρ₂ := E.1 ▸ r₂
  refine ind_uniq ((q ≫ o ≫ v) ≫ j) (isClosed_zer₂ _) (x ≫ v ≫ j).isClosedEmbedding.isClosed_range ?_ _
    (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cst_isCartesianOfDegree _) he.1 rfl (by simp)) (bdd_of_isExt0 he) r₁ r₂' _ _ (fun ψ hψ => ?_) k₁ k₂ hv
    (by rwa [← reassoc_of% hx] at hv') b₁ b₂ d₁ d₂
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hq ⟨y, rfl⟩
    exact ⟨z, by simp only [← x1, Scheme.Hom.comp_apply, hz]⟩
  · rw [← E.2 _ _ r₂' r₂]
    exact ind_thom_comp _ _ r₂' r₁ ψ hψ

end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias exists_ptCl := ind_exists_ptCl
alias exists_chart_at := ind_exists_chart_at
alias IsPtCl.indep := indep_main
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z A : SmallScheme₂} {l k : ℕ}

theorem DerivedArrowOver.IsCartesianOfDegree.cancel' {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree)
    {J : D Λ W} {x y : (⟨W, J⟩ : schemeComplexPair Λ) ⟶ ⟨X, K⟩} (hf : x.f = y.f) (h : x ≫ φ.ce = y ≫ φ.ce) : x = y := by
  have hn : x.n + n = y.n + n := congrArg schemeComplexArrow.n h
  obtain ⟨f₁, n₁, α⟩ := x
  obtain ⟨f₂, n₂, β⟩ := y
  obtain rfl : f₁ = f₂ := hf
  obtain rfl : n₁ = n₂ := add_right_cancel hn
  exact congrArg DerivedArrowOver.ce (hφ.cancel (α := α) (α' := β) h)

theorem DerivedArrowOver.IsPush.cancel' {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush)
    {M : D Λ Z} {x y : (⟨Y, L⟩ : schemeComplexPair Λ) ⟶ ⟨Z, M⟩} (hf : x.f = y.f) (h : φ.ce ≫ x = φ.ce ≫ y) : x = y := by
  have hn : n + x.n = n + y.n := congrArg schemeComplexArrow.n h
  obtain ⟨f₁, n₁, α⟩ := x
  obtain ⟨f₂, n₂, β⟩ := y
  obtain rfl : f₁ = f₂ := hf
  obtain rfl : n₁ = n₂ := add_left_cancel hn
  exact congrArg DerivedArrowOver.ce (hφ.cancel (ψ := α) (ψ' := β) h)

theorem cpt_comp_f {a b c : schemeComplexPair Λ} (x : a ⟶ b) (y : b ⟶ c) : (x ≫ y).f = x.f ≫ y.f := rfl
theorem ce_f {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L) : φ.ce.f = f := rfl

theorem cpt_fn_mul (p : X ⟶ Y) (a b : Γ(Y, ⊤)) : fn p (a * b) = fn p a * fn p b := map_mul p.appTop.hom a b
theorem cpt_fn_add (p : X ⟶ Y) (a b : Γ(Y, ⊤)) : fn p (a + b) = fn p a + fn p b := map_add p.appTop.hom a b
theorem cpt_fn_id (a : Γ(Y, ⊤)) : fn (𝟙 Y) a = a := by simp [fn]
theorem fn_cn {κ : Type} [Field κ] (p : X ⟶ Y) (f : Y ⟶ Sp κ) (a : κ) {g : X ⟶ Sp κ} (h : p ≫ f = g) :
    fn p (cn f a) = cn g a := by subst h; rfl
theorem cn_mul₂ {κ : Type} [Field κ] (f : Y ⟶ Sp κ) (a b : κ) : cn f (a * b) = cn f a * cn f b := by
  rw [cn, cn, cn, ← cpt_fn_mul]; exact congrArg _ (map_mul (Scheme.ΓSpecIso (.of κ)).inv.hom a b)
theorem cn_zero₂ {κ : Type} [Field κ] (f : Y ⟶ Sp κ) : cn f 0 = 0 := by
  rw [cn, ← cpt_fn_zero f]; exact congrArg _ (map_zero (Scheme.ΓSpecIso (.of κ)).inv.hom)

theorem zeroSet_pullback_eq_preimage {ι : Type} (g : X ⟶ Y) {h : ι → Γ(X, ⊤)} {H : ι → Γ(Y, ⊤)} (e : ∀ i, h i = fn g (H i)) :
    Zer h = g ⁻¹' Zer H := by
  ext x
  refine forall_congr' fun i => not_congr ?_
  rw [e i, fn, ← Scheme.preimage_basicOpen_top]; rfl

variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
include hΛ

theorem cpt_family {j : A ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} [IsProper f] (hl : Inv l X) {d : ℕ}
    {t : Fin d → Γ(A, ⊤)} (ht : IsAff (j ≫ f) t) {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ A) J} (he : e.IsExt0)
    (a : Fin d → κ) : ∃ w₀ : EtaleHypercohomology J (2 * d), ∀ (c : κ) (a' : Fin d → κ) (_ : ∀ i, a' i = c * a i) (x : Sp κ ⟶ A),
      x ≫ 𝟙 A ≫ j ≫ f = 𝟙 _ → IsChart (𝟙 A ≫ j ≫ f) (fun i => t i - cn (j ≫ f) (a' i)) →
      Zer (fun i => t i - cn (j ≫ f) (a' i)) = Set.range x →
      IsPtCl (l ^ k) hζ f e (𝟙 A) (fun i => t i - cn (j ≫ f) (a' i)) x w₀ := by
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  obtain ⟨L, q, u, hq⟩ := exists_isAff (Sp κ) Unit
  obtain ⟨Y, π, r, sY⟩ : ∃ (Y : SmallScheme₂) (π : Y ⟶ X) (r : Y ⟶ L), IsPullback π r f q := ⟨_, _, _, .of_hasPullback f q⟩
  obtain ⟨B, p, jY, sA⟩ : ∃ (B : SmallScheme₂) (p : B ⟶ A) (jY : B ⟶ Y), IsPullback p jY j π :=
    ⟨_, _, _, .of_hasPullback j π⟩
  have : IsOpenImmersion jY := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sA ‹_›
  have : IsSeparated r := MorphismProperty.of_isPullback (P := @IsSeparated) sY inferInstance
  have hB := ht.bc (sA.paste_vert sY)
  have hπ : IsAffineLineOver π (fn r (u ())) := hq.bc sY.flip
  obtain ⟨τ, hτ, hτ'⟩ := cpt_section hB fun i => u () * cn q (a i)
  have hZ := zer_sub_fn_eq_range hB τ hτ _ hτ'
  generalize hH : (fun i => fn p (t i) - fn (jY ≫ r) (u () * cn q (a i))) = H at hZ
  have : IsClosedImmersion ((τ ≫ jY) ≫ r) := by rw [Category.assoc, hτ]; infer_instance
  have : IsClosedImmersion (τ ≫ jY) := .of_comp _ r
  have hT : IsClosed (Set.range (τ ≫ jY)) := (τ ≫ jY).isClosedEmbedding.isClosed_range
  have hTZ : jY ⁻¹' Set.range (τ ≫ jY) = Zer H := by
    rw [hZ]; ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, jY.isOpenEmbedding.injective hz⟩, fun ⟨z, hz⟩ => ⟨z, hz ▸ rfl⟩⟩
  obtain ⟨_, P', R, -, hR, -, -⟩ := exists_res_tri hT (done Λ Y)
  have hJ : Bdd J := bdd_of_isExt0_of_bdd he (bounded_single₂ _)
  have cπ := DerivedArrowOver.cart_isCartesianOfDegree π J
  obtain ⟨eY, heY⟩ := cπ.ex jY 0 ((DerivedArrowOver.u p).comp e (p ≫ j) 0) sA.w.symm
  have ceY : eY.IsCartesianOfDegree := ((DerivedArrowOver.cst_isCartesianOfDegree _).comp he.1 _ _).isCartesianOfDegree_of_ce_comp cπ heY
  rw [DerivedArrowOver.comp_ce] at heY
  have hρw := DerivedArrowOver.ce_act_comp_ce_u (DerivedArrowOver.cartesianArrow jY P') R.b (add_zero 0)
  generalize (DerivedArrowOver.cartesianArrow jY P').act R.b 0 (add_zero 0) = ρ at hρw
  have hρ : IsRes (Zer H) ρ := hTZ ▸ IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.u jY) hR (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree jY P')
    (DerivedArrowOver.eq_of_ce_eq (by simp only [DerivedArrowOver.comp_ce, hρw]))
  obtain ⟨b, hb, -⟩ := excision (g := jY) hT (fun x ⟨z, hz⟩ => by
      obtain ⟨y, hy⟩ := cpt_lift_pt jY x ⟨τ z, hz⟩
      exact ⟨y, hy, fun y' hy' => (cancel_mono jY).1 (hy'.trans hy.symm)⟩) hR.1 (cπ.bdd hJ)
    (DerivedArrowOver.cart_isCartesianOfDegree jY P') ceY (2 * d) (thom (l ^ k) (hζ.cn (jY ≫ π ≫ f)) H hρ)
  replace hb := congrArg DerivedArrowOver.ce hb
  simp only [DerivedArrowOver.comp_ce] at hb
  obtain ⟨w₀, hw₀⟩ := ((hπ.isPush' hl cπ hJ).acyc (2 * d) (2 * d) (zero_add _)).2 (b.act R.b (2 * d))
  have hw : b.ce ≫ R.b.ce ≫ (DerivedArrowOver.u π).ce = (DerivedArrowOver.cartesianArrow π J).ce ≫ w₀.ce := by
    rw [← DerivedArrowOver.ce_act_comp_ce_u _ _ (zero_add _), show (DerivedArrowOver.cartesianArrow π J).act w₀ (2 * d) (zero_add _) = _ from hw₀,
      DerivedArrowOver.ce_act_eq_ce_comp b, Category.assoc]
  refine ⟨w₀, fun c a' ha' x h1 h2 h3 => ⟨inferInstance, h1, h2, h3, ?_⟩⟩
  obtain ⟨i, hi, hi'⟩ := cpt_section hπ fun _ => cn f c
  let iA : A ⟶ B := sA.lift (𝟙 A) (j ≫ i) (by simp [hi])
  have w1 : iA ≫ p = 𝟙 A := sA.lift_fst _ _ _
  have w2 : iA ≫ jY = j ≫ i := sA.lift_snd _ _ _
  have hh : ∀ n, t n - cn (j ≫ f) (a' n) = fn iA (H n) := fun n => by
    rw [← hH, cpt_fn_sub, ← cpt_fn_comp, ← cpt_fn_comp, w1, cpt_fn_id, reassoc_of% w2, cpt_fn_mul, ha', cn_mul₂,
      fn_cn _ q _ (g := j ≫ f) (by simp [← sY.w, reassoc_of% hi]), cpt_fn_comp, cpt_fn_comp, hi' (),
      fn_cn j f c rfl]
  have hz := zeroSet_pullback_eq_preimage iA hh
  obtain ⟨φ, hφ⟩ := cπ.ex i 0 (DerivedArrowOver.id J) hi
  have cφ : φ.IsCartesianOfDegree := (DerivedArrowOver.id_isCartesianOfDegree J).isCartesianOfDegree_of_ce_comp cπ hφ
  rw [DerivedArrowOver.ce_id_eq_id] at hφ
  have ci := DerivedArrowOver.cart_isCartesianOfDegree i P'
  obtain ⟨b', hb'⟩ := ci.ex (𝟙 X) (2 * d) (φ.comp b i (2 * d)) (by simp)
  rw [DerivedArrowOver.comp_ce] at hb'
  have hc' := DerivedArrowOver.ce_act_comp_ce_u (DerivedArrowOver.cartesianArrow i P') R.b (add_zero 0)
  generalize (DerivedArrowOver.cartesianArrow i P').act R.b 0 (add_zero 0) = c' at hc'
  have ce' := DerivedArrowOver.cart_isCartesianOfDegree (𝟙 A ≫ j) ((derivedEtalePullback Λ i).obj P')
  generalize DerivedArrowOver.cartesianArrow (𝟙 A ≫ j) ((derivedEtalePullback Λ i).obj P') = e' at ce'
  have hρ' := DerivedArrowOver.ce_act_comp_ce_u e' c' (add_zero 0)
  obtain ⟨ψ, hψ⟩ := (DerivedArrowOver.cart_isCartesianOfDegree jY P').ex iA 0 (e'.comp (DerivedArrowOver.cartesianArrow i P') (j ≫ i) 0) w2
  have cψ : ψ.IsCartesianOfDegree := (ce'.comp ci _ _).isCartesianOfDegree_of_ce_comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) hψ
  rw [DerivedArrowOver.comp_ce] at hψ
  have w : ψ.comp ρ iA 0 = (e'.act c' 0).comp (DerivedArrowOver.u iA) iA 0 := (DerivedArrowOver.cst_isCartesianOfDegree (f := jY) _).cancel (by
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [hρw, reassoc_of% hψ, ← hc', ← reassoc_of% hρ', DerivedArrowOver.ce_u_comp_eq _ _ w2, DerivedArrowOver.ce_u_comp_eq _ i (fg := j ≫ i) (by simp)])
  have hr : IsRes (Zer fun i => t i - cn (j ≫ f) (a' i)) (e'.act c' 0) :=
    hz ▸ IsRes.isRes_preimage_of_isCartesianOfDegree (DerivedArrowOver.u iA) hρ (DerivedArrowOver.cst_isCartesianOfDegree _) cψ w
  have hn := congrArg DerivedArrowOver.ce (thom_nat (hζ.cn (jY ≫ π ≫ f)) (DerivedArrowOver.u iA) ψ w (hζ.cn (𝟙 A ≫ j ≫ f))
    (fn_cn _ _ _ (by simp [reassoc_of% w2, reassoc_of% hi])).symm hh hr hρ)
  simp only [DerivedArrowOver.comp_ce] at hn
  have h4 : e.ce ≫ φ.ce = (DerivedArrowOver.u iA).ce ≫ eY.ce := cπ.cancel' w2.symm (by
    rw [Category.assoc, Category.assoc, hφ, heY, ← Category.assoc (DerivedArrowOver.u iA).ce, DerivedArrowOver.ce_u_comp_eq _ _ w1, DerivedArrowOver.ce_u_id_eq]; simp)
  refine ⟨_, e'.act c' 0, hr, _, e', b', c', ce', ?_, ci.cancel ?_, rfl, DerivedArrowOver.eq_of_ce_eq ?_⟩
  · refine cpt_vanOn_mono (VanOn.pull ci hR.1) fun z hz' ⟨y, hy⟩ => hz' ?_
    have e1 : j (p (τ y)) = z := by
      have e2 : (τ ≫ p ≫ j) y = π ((τ ≫ jY) y) := by rw [sA.w]; rfl
      have e3 : (i ≫ π) z = z := by rw [hi]; rfl
      exact e2.trans ((congrArg π hy).trans e3)
    have e4 : p (τ y) ∈ Set.range x := by
      rw [← h3, hz, ← hTZ]
      refine ⟨y, hy.trans ?_⟩
      show _ = (iA ≫ jY) _
      rw [w2, ← e1]; rfl
    obtain ⟨s, hs⟩ := e4
    exact ⟨s, by rw [← e1, ← hs]; rfl⟩
  · simp only [DerivedArrowOver.comp_ce, Category.assoc, DerivedArrowOver.ce_u_id_eq, Category.id_comp]
    rw [hb', reassoc_of% h4, hb, ← reassoc_of% hn, hψ]
  · have e5 : c'.ce = (DerivedArrowOver.cartesianArrow i P').ce ≫ R.b.ce ≫ (DerivedArrowOver.u π).ce := by
      rw [← reassoc_of% hc', DerivedArrowOver.ce_u_comp_eq _ _ hi, DerivedArrowOver.ce_u_id_eq, Category.comp_id]
    rw [DerivedArrowOver.ce_act_eq_ce_comp b', e5, reassoc_of% hb', hw, reassoc_of% hφ]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {S A A' : SmallScheme₂} {n : ℕ} [Tor Λ n] {κ : Type} [Field κ] {ζ : κ} (hζ : Prim n ζ)

theorem zeroSet_succ_eq_inter_tail {d : ℕ} (h : Fin (d + 1) → Γ(A, ⊤)) : Zer h = SectionZeroSet (h 0) ∩ Zer (Fin.tail h) := by
  ext y; exact Fin.forall_fin_succ

theorem cpt_norm_step {f : S ⟶ Sp κ} {j : A ⟶ S} {M : D Λ S} {eM : DerivedArrowOver j 0 (done Λ A) M} (ceM : eM.IsCartesianOfDegree)
    {Q : P1 S} {k : A' ⟶ Q.A} {g : A' ⟶ A} (sq : IsPullback k g (Q.j ≫ Q.p) j) {J : D Λ Q.P}
    {e : DerivedArrowOver (k ≫ Q.j) 0 (done Λ A') J} {K : D Λ Q.A} {c₁ : DerivedArrowOver Q.j 0 K J} {ε : DerivedArrowOver k 0 (done Λ A') K} (cε : ε.IsCartesianOfDegree)
    (hε : ε.ce ≫ c₁.ce = e.ce) {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (cχ : χ.IsCartesianOfDegree) (hχ : ε.ce ≫ χ.ce = (DerivedArrowOver.u g).ce ≫ eM.ce)
    (G : cpt_Gam n Q (hζ.cn f) χ c₁) {d : ℕ} {h : Fin d → Γ(A, ⊤)} {h' : Fin (d + 1) → Γ(A', ⊤)}
    (h0 : h' 0 = fn k Q.t) (hs : ∀ i, Fin.tail h' i = fn g (h i)) {x : Sp κ ⟶ A} {w : EtaleHypercohomology M (2 * d)}
    (H : IsPtCl n hζ f eM (𝟙 A) h x w) {x' : Sp κ ⟶ A'} (h1 : x' ≫ 𝟙 A' ≫ (k ≫ Q.j) ≫ Q.p ≫ f = 𝟙 _)
    (h2 : IsChart (𝟙 A' ≫ (k ≫ Q.j) ≫ Q.p ≫ f) h') (h3 : Zer h' = Set.range x') :
    IsPtCl n hζ (Q.p ≫ f) e (𝟙 A') h' x' (G.Ψ.act w (2 * (d + 1 : ℕ)) (by push_cast; ring)) := by
  obtain ⟨-, -, -, hx, P, ρ, hρ, P', e', b, c, ce', hv, heq, hc, rfl⟩ := H
  refine ⟨inferInstance, h1, h2, h3, ?_⟩
  have hσ := G.hσ
  let s : A ⟶ A' := sq.lift (j ≫ G.σ) (𝟙 A) (by simp [hσ])
  have w1 : s ≫ k = j ≫ G.σ := sq.lift_fst _ _ _
  have w2 : s ≫ g = 𝟙 A := sq.lift_snd _ _ _
  have hA' := IsAff.bc Q.a1 sq
  have hst : ∀ _ : Unit, fn s (fn k Q.t) = 0 := fun _ => by
    rw [← cpt_fn_comp, w1, cpt_fn_comp, G.ht, cpt_fn_zero]
  have ls := cpt_lift_section hA' s w2 (fun _ => 0) hst
  have zs : SectionZeroSet (h' 0) = Set.range s := by
    rw [← zer_sub_fn_eq_range hA' s w2 (fun _ => 0) hst, cpt_sectionZeroSet, h0, cpt_fn_zero, sub_zero]
  have zσ : SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0) = Set.range G.σ := by
    rw [cpt_sectionZeroSet]; exact zer_sub_fn_eq_range Q.a1 G.σ hσ (fun _ => 0) fun _ => G.ht
  have h0' : h' 0 = fn k (Q.t - fn (Q.j ≫ Q.p) 0) := by rw [cpt_fn_zero, sub_zero, h0]
  have zk : SectionZeroSet (h' 0) = k ⁻¹' SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0) := by
    rw [cpt_sectionZeroSet, cpt_sectionZeroSet]; exact zeroSet_pullback_eq_preimage k fun _ => h0'
  have hh : ∀ i, h i = fn s (Fin.tail h' i) := fun i => by rw [hs, ← cpt_fn_comp, w2, cpt_fn_id]
  have zh := zeroSet_pullback_eq_preimage s hh
  have : IsClosedImmersion ((G.σ ≫ Q.j) ≫ Q.p) := by rw [Category.assoc, hσ]; infer_instance
  have : IsClosedImmersion (G.σ ≫ Q.j) := .of_comp _ Q.p
  have : IsSeparated g := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have : IsClosedImmersion (s ≫ g) := by rw [w2]; infer_instance
  have : IsClosedImmersion s := .of_comp _ g
  have lσ : ∀ y : GPt Q.P, y.pt ∈ Set.range (G.σ ≫ Q.j) → ∃ z : Sp y.Ω ⟶ S, z ≫ G.σ ≫ Q.j = y.x := by
    rintro y ⟨a, ha⟩
    obtain ⟨z, hz⟩ := cpt_lift_pt Q.j y ⟨G.σ a, ha⟩
    have e1 : (z ≫ Q.j) (IsLocalRing.closedPoint y.Ω) = y.pt := by rw [hz]; rfl
    obtain ⟨z', hz'⟩ := cpt_lift_section Q.a1 G.σ hσ (fun _ => 0) (fun _ => G.ht) ⟨y.Ω, z⟩
      ⟨a, Q.j.isOpenEmbedding.injective (ha.trans e1.symm)⟩
    exact ⟨z', by rw [← hz, ← Category.assoc]; exact congrArg (· ≫ Q.j) hz'⟩
  have hρc := DerivedArrowOver.ce_act_comp_ce_u e' c (add_zero 0)
  rw [hc] at hρc
  replace heq := congrArg DerivedArrowOver.ce heq
  generalize hth : thom n (hζ.cn (𝟙 A ≫ j ≫ f)) h hρ = th at heq
  have wψ := congrArg DerivedArrowOver.ce G.wψ
  have wv := congrArg DerivedArrowOver.ce G.wv
  generalize hbq : kummerGysinArrow n ((hζ.cn f).fn (Q.j ≫ Q.p)) _ G.hρ = bq at wv
  have ww := congrArg DerivedArrowOver.ce G.ww
  have wσ := congrArg DerivedArrowOver.ce G.wσ
  have hα := congrArg DerivedArrowOver.ce G.hα
  simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id, DerivedArrowOver.ce_u_id_eq, Category.id_comp, Category.assoc] at heq wψ wv ww wσ hα
  obtain ⟨P'', θ, pθ, -, -⟩ := exists_push_integral (G.σ ≫ Q.j) P'
  have cθ := pθ.isCartesianOfDegree_closed
  obtain ⟨ψ, hψ⟩ := pθ.ex Q.p 0 (DerivedArrowOver.id P') (by simp [hσ])
  obtain ⟨B, hB⟩ := G.hθ.ex (𝟙 _) (2 * d) (b.comp θ (G.σ ≫ Q.j) (2 * d)) (by simp)
  simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_id_eq_id, Category.assoc] at hψ hB
  have hB' : G.ψ.ce ≫ b.ce = B.ce ≫ ψ.ce := G.hθ.cancel' (by simp [cpt_comp_f, ce_f]) (by
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [reassoc_of% wψ, reassoc_of% hB, hψ, Category.comp_id])
  have hc'' := DerivedArrowOver.ce_act_comp_ce_u ψ c (add_zero 0)
  generalize ψ.act c 0 (add_zero 0) = c'' at hc''
  have ce'' := DerivedArrowOver.cart_isCartesianOfDegree (𝟙 A' ≫ k ≫ Q.j) P''
  generalize DerivedArrowOver.cartesianArrow (𝟙 A' ≫ k ≫ Q.j) P'' = e'' at ce''
  have cψk := DerivedArrowOver.cart_isCartesianOfDegree k G.P
  generalize DerivedArrowOver.cartesianArrow k G.P = ψk at cψk
  obtain ⟨ρ₁, wρ₁⟩ := cε.ex (𝟙 _) 0 (ψk.comp G.ρ k 0) (by simp)
  have wρ₁' : ψk.comp G.ρ k 0 = ρ₁.comp ε k 0 := DerivedArrowOver.eq_of_ce_eq (by rw [← wρ₁, DerivedArrowOver.comp_ce])
  rw [DerivedArrowOver.comp_ce] at wρ₁
  have hρ₁ : IsRes (SectionZeroSet (h' 0)) ρ₁ := zk ▸ IsRes.isRes_preimage_of_isCartesianOfDegree ε G.hρ cε cψk wρ₁'
  obtain ⟨φ₁, hφ₁⟩ := cψk.ex s 0 (eM.comp G.φσ (j ≫ G.σ) 0) w1
  have cφ₁ : φ₁.IsCartesianOfDegree := (ceM.comp G.hφσc _ _).isCartesianOfDegree_of_ce_comp cψk hφ₁
  rw [DerivedArrowOver.comp_ce] at hφ₁
  have v₁ := hρ₁.1
  rw [zs] at v₁
  have pφ₁ := cφ₁.isPush_closed v₁
  have hφρ : φ₁.ce ≫ ρ₁.ce = (DerivedArrowOver.u s).ce := cε.cancel' (by simp [cpt_comp_f, ce_f])
    (cχ.cancel' (by simp [cpt_comp_f, ce_f]) (by
      simp only [Category.assoc]
      rw [reassoc_of% wρ₁, reassoc_of% hφ₁, reassoc_of% wσ, hα, hχ, ← Category.assoc (DerivedArrowOver.u s).ce,
        DerivedArrowOver.ce_u_comp_eq _ _ w2, DerivedArrowOver.ce_u_id_eq, Category.id_comp, Category.comp_id]))
  obtain ⟨ψn, hψn⟩ := ce''.ex s 0 (e'.comp θ (j ≫ G.σ ≫ Q.j) 0) (by simp [reassoc_of% w1])
  have cψn : ψn.IsCartesianOfDegree := (ce'.comp cθ _ _).isCartesianOfDegree_of_ce_comp ce'' hψn
  rw [DerivedArrowOver.comp_ce] at hψn
  have vn := cpt_vanOn_mono (VanOn.pull ce'' pθ.vanOn_closed) (T' := (Set.range s)ᶜ) fun y hy ⟨a, ha⟩ => hy (by
    rw [← zs, zk, zσ]; exact ⟨a, Q.j.isOpenEmbedding.injective ha⟩)
  have pψn := cψn.isPush_closed vn
  obtain ⟨ρ₂, wρ₂⟩ := pψn.ex (𝟙 _) 0 (ρ.comp φ₁ s 0) (by simp)
  have wρ₂' : ψn.comp ρ₂ s 0 = ρ.comp φ₁ s 0 := DerivedArrowOver.eq_of_ce_eq (by rw [← wρ₂, DerivedArrowOver.comp_ce])
  rw [DerivedArrowOver.comp_ce] at wρ₂
  have hρ₂ : IsRes (Zer (Fin.tail h')) ρ₂ := cpt_isRes_push ls cφ₁ cψn v₁ vn wρ₂ (zh ▸ hρ)
  have hρn : IsRes (Zer h') (ρ₂.comp ρ₁ (𝟙 _) 0) := zeroSet_succ_eq_inter_tail h' ▸ cpt_isRes_comp hρ₁ hρ₂
  let hζ' := hζ.cn (𝟙 A' ≫ (k ≫ Q.j) ≫ Q.p ≫ f)
  have n₁ := congrArg DerivedArrowOver.ce (bet_naturality ((hζ.cn f).fn (Q.j ≫ Q.p)) ε ψk wρ₁' hζ'
    (by rw [fn_cn _ _ _ rfl]; exact (fn_cn _ _ _ (by simp)).symm) h0' hρ₁ G.hρ)
  have n₂ := congrArg DerivedArrowOver.ce (thom_nat hζ' φ₁ ψn wρ₂' (hζ.cn (𝟙 A ≫ j ≫ f))
    (fn_cn _ _ _ (by simp [reassoc_of% w1, reassoc_of% hσ])).symm hh hρ hρ₂)
  have n₀ := thom_succ hζ' h' hρ₁ hρ₂ hρn
  rw [hth] at n₂
  rw [hbq] at n₁
  generalize thom n hζ' _ hρ₂ = th' at n₀ n₂
  generalize kummerGysinArrow n hζ' _ hρ₁ = bt at n₀ n₁
  simp only [DerivedArrowOver.comp_ce] at n₁ n₂
  have n₃ : ψk.ce ≫ G.eP.ce ≫ B.ce = th'.ce ≫ e''.ce :=
    pφ₁.cancel' (by simp [cpt_comp_f, ce_f]) (by
      rw [reassoc_of% hφ₁, hB, reassoc_of% heq, ← reassoc_of% n₂, hψn])
  refine ⟨_, _, hρn, P'', e'', G.v.comp B (𝟙 _) _ (by simp) (by push_cast; ring), c'', ce'', ?_, DerivedArrowOver.eq_of_ce_eq ?_,
    pψn.cancel ?_, (DerivedArrowOver.act_eq_cpt _ ?_).symm⟩
  · refine cpt_vanOn_mono (cpt_van_lift lσ cθ pθ.vanOn_closed hv (G.σ ≫ Q.j).isClosedEmbedding.injective) ?_
    intro z hz
    by_cases hr : z ∈ Set.range (G.σ ≫ Q.j)
    · obtain ⟨y, rfl⟩ := hr
      refine Or.inl ⟨y, fun ⟨a, ha⟩ => hz ?_, rfl⟩
      have e1 : s (x a) ∈ Set.range x' := by
        rw [← h3, zeroSet_succ_eq_inter_tail, zs]
        refine ⟨⟨_, rfl⟩, ?_⟩
        show x a ∈ s ⁻¹' Zer (Fin.tail h')
        rw [← zh, hx]; exact ⟨a, rfl⟩
      obtain ⟨a', ha'⟩ := e1
      refine ⟨a', ?_⟩
      show Q.j (k (x' a')) = _
      rw [ha', ← ha]
      show (s ≫ k ≫ Q.j) (x a) = _
      rw [reassoc_of% w1]; rfl
    · exact Or.inr hr
  · rw [n₀]
    simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_u_id_eq, Category.id_comp, Category.assoc]
    rw [← hε, Category.assoc, reassoc_of% wv, ← reassoc_of% n₁, n₃]
  · rw [DerivedArrowOver.comp_ce, reassoc_of% wρ₂, hφρ]
    refine (DerivedArrowOver.cst_isCartesianOfDegree (f := 𝟙 A' ≫ k ≫ Q.j) _).cancel' (by simp [cpt_comp_f, ce_f])
      ((DerivedArrowOver.cst_isCartesianOfDegree (f := Q.p) _).cancel' (by simp [cpt_comp_f, ce_f]) ?_)
    have r := DerivedArrowOver.ce_act_comp_ce_u e'' c'' (add_zero 0)
    simp only [Category.assoc]
    rw [reassoc_of% r, hc'', reassoc_of% hψn, reassoc_of% hψ, ← hρc, DerivedArrowOver.ce_u_comp_eq _ Q.p rfl,
      DerivedArrowOver.ce_u_comp_eq s _ (fg := 𝟙 A ≫ j) (by simp [reassoc_of% w1, hσ])]
  · rw [DerivedArrowOver.ce_act_eq_ce_comp b, DerivedArrowOver.ce_act_eq_ce_comp (G.v.comp B _ _ _ _), cpt_Gam.Ψ]
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [hc'', reassoc_of% ww, reassoc_of% hB']

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}

theorem exists_origin_isChart_zer_eq_range {κ : Type} [Field κ] {A : SmallScheme₂} {j : A ⟶ X} {f : X ⟶ Sp κ} {d : ℕ} {t : Fin d → Γ(A, ⊤)}
    (ht : IsAff (j ≫ f) t) : ∃ x : Sp κ ⟶ A, x ≫ 𝟙 A ≫ j ≫ f = 𝟙 _ ∧
      IsChart (𝟙 A ≫ j ≫ f) (fun i => t i - cn (j ≫ f) 0) ∧ Zer (fun i => t i - cn (j ≫ f) 0) = Set.range x := by
  obtain ⟨x, hx, hx'⟩ := cpt_section ht fun _ => 0
  refine ⟨x, by simpa using hx, ⟨A, j ≫ f, t, 𝟙 A, ht, inferInstance, rfl, fun i => ?_⟩, ?_⟩
  · simp only [cpt_fn_id, cn_zero₂, sub_zero]
  · rw [← zer_sub_fn_eq_range ht x hx _ hx']; simp only [cn_zero₂, cpt_fn_zero]

theorem cpt_inv {κ : Type} [Field κ] {n : ℕ} (h : (n : κ) ≠ 0) (f : X ⟶ Sp κ) : Inv n X := by
  refine Inv.pull ?_ f
  have := (Ne.isUnit h).map (Scheme.ΓSpecIso (.of κ)).inv.hom
  rwa [map_natCast] at this

variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ

omit [IsAlgClosed κ] in
include hζ in
theorem cpt_ne_zero : (l : κ) ≠ 0 := by
  intro h
  have hp : Fact l.Prime := ⟨hΛ.pr⟩
  have : CharP κ l := (CharP.charP_iff_prime_eq_zero hΛ.pr).2 h
  have h1 : (ζ - 1) ^ l ^ k = 0 := by rw [sub_pow_char_pow, hζ.1, one_pow, sub_self]
  have h2 := hζ.2 1 one_pos (Nat.one_lt_pow hΛ.pos.ne' hΛ.pr.one_lt)
  rw [pow_one] at h2
  exact h2.ne_zero (pow_eq_zero_iff (pow_ne_zero _ hΛ.pr.ne_zero) |>.1 h1)

theorem exists_cpt (d : ℕ) : ∃ (X A : SmallScheme₂) (f : X ⟶ Sp κ) (j : A ⟶ X) (_ : IsOpenImmersion j) (t : Fin d → Γ(A, ⊤)),
    IsProper f ∧ UniversalPushforwardBaseChange Λ f ∧ IsAff (j ≫ f) t ∧ ∀ ⦃J : D Λ X⦄ (e : DerivedArrowOver j 0 (done Λ A) J), e.IsExt0 →
      ∃ tr : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ, PerfOn (Set.range j) tr ∧ ∀ (a : Fin d → κ) (x : Sp κ ⟶ A) (w : EtaleHypercohomology J (2 * d)),
        IsPtCl (l ^ k) hζ f e (𝟙 A) (fun i => t i - cn (j ≫ f) (a i)) x w → tr w = 1 := by
  have hl := cpt_ne_zero (Λ := Λ) hζ
  have hl' : ((l ^ k : ℕ) : κ) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hl
  induction d with
  | zero =>
    refine ⟨Sp κ, Sp κ, 𝟙 _, 𝟙 _, inferInstance, Fin.elim0, inferInstance, universalPushforwardBaseChange_integral _,
      fun T g s => ⟨g, ⟨by simp, fun i => i.elim0⟩, fun y hy => by simpa using hy.1⟩, fun J e he =>
      ⟨cpt_ev κ (ModuleCat.of Λ Λ) ∘ₗ e.actLinearMap (2 * (0 : ℕ)) 0 (by simp), cpt_perf_pt he.1 _, ?_⟩⟩
    rintro a x _ ⟨-, -, -, -, P, ρ, hρ, P', e', b, c, -, -, heq, hc, rfl⟩
    have h1 := DerivedArrowOver.ce_act_comp_ce_u e' c (add_zero 0)
    have h2 := congrArg DerivedArrowOver.ce (thom_zero (hζ.cn (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _)) _ hρ).1
    replace heq := congrArg DerivedArrowOver.ce heq
    rw [hc, ← DerivedArrowOver.ce_u_comp_eq _ _ rfl] at h1
    simp only [DerivedArrowOver.comp_ce, DerivedArrowOver.ce_u_id_eq, DerivedArrowOver.ce_id_eq_id, Category.id_comp, Category.comp_id] at h1 h2 heq
    have h3 : e.act (b.act c (2 * (0 : ℕ))) 0 (by simp) = DerivedArrowOver.id _ := DerivedArrowOver.eq_of_ce_eq (by
      rw [DerivedArrowOver.ce_act_eq_ce_comp e, DerivedArrowOver.ce_id_eq_id, ← h2, h1, ← reassoc_of% heq]
      exact congrArg (e.ce ≫ ·) (DerivedArrowOver.ce_act_eq_ce_comp b c _))
    exact (congrArg (cpt_ev κ (ModuleCat.of Λ Λ)) h3).trans (lcEquiv_id _)
  | succ d ih =>
    obtain ⟨S, A, f, j, _, t, _, hp, ht, H⟩ := ih
    have : IsQuasiCompactSeparated S := IsQuasiCompactSeparated.of_hom f
    obtain ⟨Q⟩ := P1.nonempty S
    obtain ⟨A', i, g, sq⟩ : ∃ (A' : SmallScheme₂) (i : A' ⟶ Q.A) (g : A' ⟶ A), IsPullback i g (Q.j ≫ Q.p) j :=
      ⟨_, _, _, .of_hasPullback _ _⟩
    have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip ‹_›
    have hw : g ≫ j ≫ f = (i ≫ Q.j) ≫ Q.p ≫ f := by simp [← reassoc_of% sq.w]
    have ht' : IsAff ((i ≫ Q.j) ≫ Q.p ≫ f) (Fin.cons (fn i Q.t) fun n => fn g (t n) : Fin (d + 1) → _) :=
      hw ▸ ht.succ (IsAff.bc Q.a1 sq)
    refine ⟨Q.P, A', Q.p ≫ f, i ≫ Q.j, inferInstance, _, inferInstance, (properBaseChange_projLine (cpt_inv hl' f) Q).comp hp, ht',
      fun J e he => ?_⟩
    obtain ⟨M, eM, heM, -, -⟩ := exists_isExt0 j (done Λ A)
    have hM : Bdd M := bdd_of_isExt0_of_bdd heM (bounded_single₂ _)
    obtain ⟨tr, h₁, h₂⟩ := H eM heM
    obtain ⟨ε, cε, hε, vK, hc⟩ := cpt_restrict i Q.j he
    obtain ⟨χ, cχ, hχ⟩ := isExt0_baseChange_comparison heM sq cε vK
    obtain ⟨G⟩ := cpt_gam_exists Q (hζ.cn f) hM cχ hc
    obtain ⟨tr', h₃, h₄⟩ := cpt_perf_step (cpt_inv hl' f) hM cχ hc G (T := Set.range j) (T' := Set.range (i ≫ Q.j))
      (fun _ ⟨y, hy⟩ => ⟨i y, hy⟩) (fun _ ⟨y, hy⟩ => ⟨g y, by
        rw [← hy]; show (g ≫ j) y = _; rw [← sq.w]; rfl⟩) (n' := 2 * (d + 1 : ℕ)) (by push_cast; ring) h₁
    refine ⟨tr', h₃, fun a x w hw' => ?_⟩
    obtain ⟨w₀, hw₀⟩ := cpt_family hζ (cpt_inv hl (Q.p ≫ f)) ht' he a
    have hx := hw'
    obtain ⟨-, x1, x2, x3, -⟩ := hx
    obtain rfl := (exists_ptCl hζ he (𝟙 A') _ x x1 x2 x3).unique hw' (hw₀ 1 a (fun _ => (one_mul _).symm) x x1 x2 x3)
    obtain ⟨y, y1, y2, y3⟩ := exists_origin_isChart_zer_eq_range ht
    obtain ⟨z, z1, z2, z3⟩ := exists_origin_isChart_zer_eq_range ht'
    obtain ⟨v, hv, -⟩ := exists_ptCl hζ heM (𝟙 A) _ y y1 y2 y3
    have := cpt_norm_step hζ heM.1 sq (e := e) cε (by rw [← hε, DerivedArrowOver.comp_ce])
      cχ (by simpa only [DerivedArrowOver.comp_ce] using congrArg DerivedArrowOver.ce hχ) G (by simp [cn_zero₂])
      (fun n => by simp [Fin.tail, cn_zero₂]) hv z1 z2 z3
    rw [(exists_ptCl hζ he (𝟙 A') _ z z1 z2 z3).unique
      (hw₀ 0 (fun _ => 0) (fun _ => (zero_mul _).symm) z z1 z2 z3) this, h₄]
    exact h₂ (fun _ => 0) y v hv

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem fn_comp_eq_fn_fn {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := rfl
theorem fn_id_apply {X : SmallScheme₂} (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by
  simp [fn]
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ]
include hΛ
theorem subsingleton_cohomology_isExt0_of_two_mul_add_lt (hl : (l : κ) ≠ 0) {Z : SmallScheme₂} {g : Z ⟶ Sp κ} [IsProper g] (hg : UniversalPushforwardBaseChange Λ g) {R : Type} [CommRing R]
    (w : Sp R ⟶ Z) [IsOpenImmersion w] {s : ℕ} (c₀ : Sp R ⟶ Sp (MvPolynomial (Fin s) κ)) [IsFinite c₀]
    (hc : c₀ ≫ specMapOfRingHom₂ (algebraMap κ _) = w ≫ g) {B' : D Λ (Sp R)} {B : D Λ Z} (a b : ℤ) [B'.IsGE a] [B'.IsLE b]
    {ε : DerivedArrowOver w 0 B' B} (hε : ε.IsExt0) (n : ℤ) (hn : 2 * s + b < n) : Subsingleton (EtaleHypercohomology B n) := by
  obtain ⟨ζ, hζ⟩ := exists_prim_pow_of_isAlgClosed (k := k) hl
  obtain ⟨Y, A, h, j, hj, t, hh, hpbc, hA, hdual⟩ := exists_cpt (Λ := Λ) hζ s
  have := hh
  have hS := isAff_spec κ (Fin s)
  obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ := hA _ (specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin s) κ))) fun i =>
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin s) κ))).inv (MvPolynomial.X i)
  obtain ⟨u, ⟨hu₁, hu₂⟩, -⟩ := hS A (j ≫ h) t
  have e₁ : v ≫ u = 𝟙 _ := by
    refine (hS (Sp (MvPolynomial (Fin s) κ)) (specMapOfRingHom₂ (algebraMap κ (MvPolynomial (Fin s) κ))) (fun i => (Scheme.ΓSpecIso (.of (MvPolynomial (Fin s) κ))).inv (MvPolynomial.X i))).unique
      ⟨?_, fun i => ?_⟩ ⟨by simp, fun i => fn_id_apply _⟩
    · rw [Category.assoc, hu₁, hv₁]
    · exact (fn_comp_eq_fn_fn _ _ _).trans ((congrArg (fn v) (hu₂ i)).trans (hv₂ i))
  have e₂ : u ≫ v = 𝟙 _ := by
    refine (hA A (j ≫ h) t).unique ⟨?_, fun i => ?_⟩ ⟨by simp, fun i => fn_id_apply _⟩
    · rw [Category.assoc, hv₁, hu₁]
    · exact (fn_comp_eq_fn_fn _ _ _).trans ((congrArg (fn u) (hv₂ i)).trans (hu₂ i))
  have : IsIso v := ⟨u, e₁, e₂⟩
  set c : Sp R ⟶ A := c₀ ≫ v with hcdef
  have hw : w ≫ g = c ≫ j ≫ h := by rw [hcdef, Category.assoc, hv₁, hc]
  have : QuasiCompact (w ≫ g) := by infer_instance
  have : QuasiCompact w := .of_comp w g
  obtain ⟨Zb, j', p, q, h1, h2, sq₁, sq₂, hp, hq, -, -⟩ := exists_isPullback_isProper_closure hg hpbc w j c hw
  have : IsQuasiCompactSeparated Z := IsQuasiCompactSeparated.of_hom g
  have : IsQuasiCompactSeparated Y := IsQuasiCompactSeparated.of_hom h
  obtain ⟨L, hga, hle, hv, hs⟩ := exists_vanOn_subsingleton_cohomology_of_isExt0 sq₁ sq₂ hp hq a b hε
  apply hs
  obtain ⟨J, e, he, hJ, -⟩ := exists_isExt0 j (done Λ A)
  have : J.IsGE 0 := hJ 0 inferInstance
  obtain ⟨tr, hperf, -⟩ := hdual e he
  exact subsingleton_cohomology_of_perfOn_of_vanOn hperf L a b hv n hn
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {l k : ℕ}
theorem isZero_dpb_of_isCartesianOfDegree {Y : SmallScheme₂} {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree)
    (hK : IsZero K) : IsZero ((derivedEtalePullback Λ f).obj L) := by
  have h' : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := h
  exact ((shiftFunctor (D Λ X) n).map_isZero hK).of_iso (asIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧))
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {f : X ⟶ Sp κ} {d : ℕ}
include hΛ
theorem cohomology_vanishing_on_stratum (hl : (l : κ) ≠ 0) [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) (S : Closeds X) (hd : TrLe f (S : Set X) d)
    (hne : (S : Set X).Nonempty) : ∃ S' : Closeds X, S' < S ∧ ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b],
      VanOn B (S : Set X)ᶜ → VanOn B (S' : Set X) → ∀ n : ℤ, 2 * d + b < n → Subsingleton (EtaleHypercohomology B n) := by
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let i : I.subscheme ⟶ X := I.subschemeι
  have hi : Set.range i = S := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I, Scheme.IdealSheafData.vanishingIdeal]
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨z, rfl⟩ : x₀ ∈ Set.range i := by rwa [hi]
  obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨z, hz⟩⟩
  have hg : UniversalPushforwardBaseChange Λ (i ≫ f) := UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral i) hf
  let w : Sp Γ(I.subscheme, U) ⟶ I.subscheme := hU.fromSpec
  have hw : Set.range w = U := hU.range_fromSpec
  have : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  obtain ⟨s, c₀, Ω, _, _, x, hfin, hc, hpre, hx, htr⟩ := exists_finite_isPreimmersion_le_trdeg (i ≫ f) w
  have hsd : s ≤ d := by
    have h1 : (x ≫ w ≫ i) ≫ f = specMapOfRingHom₂ (algebraMap κ Ω) := by simpa using hx
    have h2 : Set.range (x ≫ w ≫ i) ⊆ S := by
      rw [← hi]; rintro _ ⟨y, rfl⟩; exact ⟨_, by simp; rfl⟩
    have h3 := hd Ω (x ≫ w ≫ i) h1 inferInstance h2
    exact_mod_cast htr.trans h3
  refine ⟨⟨i '' (U : Set I.subscheme)ᶜ, i.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine lt_of_le_of_ne ?_ fun e => ?_
    · rintro _ ⟨y, -, rfl⟩; show i y ∈ (S : Set X); rw [← hi]; exact ⟨y, rfl⟩
    · have : i z ∈ (S : Set X) := by rw [← hi]; exact ⟨z, rfl⟩
      rw [← e] at this
      obtain ⟨y, hy, hyz⟩ := this
      exact hy (i.isClosedEmbedding.injective hyz ▸ hz)
  · intro B a b _ _ hB hB' n hn
    have hcart := DerivedArrowOver.cart_isCartesianOfDegree i B
    have hv : VanOn B (Set.range i)ᶜ := by rwa [hi]
    have hpush := DerivedArrowOver.IsCartesianOfDegree.isPush_closed hcart hv
    have hK' : VanOn ((derivedEtalePullback Λ i).obj B) (Set.range w)ᶜ := by
      have := VanOn.pull hcart hB'
      rw [hw]
      refine fun x hx => this x ?_
      exact ⟨_, hx, rfl⟩
    have : ((derivedEtalePullback Λ i).obj B).IsGE a := IsCartesianOfDegree.isGE hcart a a (by simp)
    have : ((derivedEtalePullback Λ i).obj B).IsLE b := IsCartesianOfDegree.isLE hcart b b (by simp)
    have hcw := DerivedArrowOver.cart_isCartesianOfDegree w ((derivedEtalePullback Λ i).obj B)
    have : ((derivedEtalePullback Λ w).obj ((derivedEtalePullback Λ i).obj B)).IsGE a := IsCartesianOfDegree.isGE hcw a a (by simp)
    have : ((derivedEtalePullback Λ w).obj ((derivedEtalePullback Λ i).obj B)).IsLE b := IsCartesianOfDegree.isLE hcw b b (by simp)
    have := subsingleton_cohomology_isExt0_of_two_mul_add_lt hl hg w c₀ hc a b (ε := DerivedArrowOver.cartesianArrow w _) ⟨hcw, hK'⟩ n (by
      have : (s : ℤ) ≤ d := by exact_mod_cast hsd
      omega)
    exact ⟨fun u v => (hpush.acyc n n (by simp)).1 (Subsingleton.elim _ _)⟩
omit hΛ [IsAlgClosed κ] in
theorem noetherianSpace_of_isProper [IsProper f] : NoetherianSpace X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := (IsQuasiCompactSeparated.of_hom f).qc
  have : IsNoetherian X := {}
  infer_instance
theorem cohomology_vanishing_of_trdeg_le (hl : (l : κ) ≠ 0) [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) {T : Set X} (hT : IsClosed T) (hd : TrLe f T d)
    (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b] (hB : VanOn B Tᶜ) (n : ℤ) (hn : 2 * d + b < n) :
    Subsingleton (EtaleHypercohomology B n) := by
  have := noetherianSpace_of_isProper (f := f)
  have key : ∀ S : Closeds X, TrLe f (S : Set X) d → ∀ (B : D Λ X) (a b : ℤ) [B.IsGE a] [B.IsLE b],
      VanOn B (S : Set X)ᶜ → 2 * d + b < n → Subsingleton (EtaleHypercohomology B n) := by
    intro S
    induction S using WellFoundedLT.induction with
    | ind S ih =>
      intro hd B a b _ _ hB hn
      by_cases hne : (S : Set X).Nonempty
      · obtain ⟨S', hlt, hS'⟩ := cohomology_vanishing_on_stratum hl hf S hd hne
        obtain ⟨J, P, R, hsub, hres, hge, hle⟩ := exists_res_tri S'.isClosed B
        obtain ⟨h1, h2⟩ := hge a inferInstance
        obtain ⟨h3, h4⟩ := hle b inferInstance
        have hP := ih S' hlt (fun Ω _ _ x e₁ e₂ e₃ => hd Ω x e₁ e₂ (e₃.trans hlt.le)) P a b hres.1 hn
        have hJ : VanOn J (S : Set X)ᶜ := fun x hx =>
          isZero_dpb_of_isCartesianOfDegree (hsub.2 x fun h => hx (hlt.le h)) (hB x hx)
        have hJ' := hS' J a b hJ hsub.1 n hn
        refine ⟨fun u v => ?_⟩
        have z : ∀ u : EtaleHypercohomology B n, u = 0 := fun u => by
          obtain ⟨y, rfl⟩ := R.ex₂ n _ u (Subsingleton.elim _ _)
          rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
        rw [z u, z v]
      · have : IsZero B := isZero_of_vanOn_univ fun x _ => hB x fun h => hne ⟨_, h⟩
        exact DerivedArrowOver.subsingleton_derivedArrowOver_of_isZero₂ this _
  exact key ⟨T, hT⟩ hd B a b hB hn
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {ζ : κ} (hζ : Prim (l ^ k) ζ)
  {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Sp κ} {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} {d : ℕ}
include hΛ
theorem exists_perfOn_norm_of_isChart [IsProper f] (hf : UniversalPushforwardBaseChange Λ f) (he : e.IsExt0) [CompactSpace U] (h : Fin d → Γ(U, ⊤))
    (hh : IsChart (j ≫ f) h) : ∃ tr : EtaleHypercohomology J (2 * d) →ₗ[Λ] Λ, PerfOn (Set.range j) tr ∧ Norm (l ^ k) hζ f e d tr := by
  obtain ⟨Y, A, fd, jd, _, t, _, hfd, isAffineOpen_coverInter, H⟩ := exists_cpt (Λ := Λ) hζ d
  obtain ⟨Jd, ed, hed, -⟩ := exists_isExt0 jd (done Λ A)
  obtain ⟨trd, hperf, hnorm⟩ := H ed hed
  obtain ⟨c, _, hc⟩ := exists_etale_of_isChart isAffineOpen_coverInter hh
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsQuasiCompactSeparated Y := IsQuasiCompactSeparated.of_hom fd
  obtain ⟨Z, j', p, q, _, _, sq, hq', hp, hq, _⟩ := exists_isProper_isPullback_baseChange hf hfd j (c ≫ jd) (by rw [Category.assoc, hc])
  have hjp : j' ≫ p = j := by simpa using sq.w
  have : Etale (j' ≫ q) := by rw [hq']; infer_instance
  obtain ⟨dJ⟩ := nonempty_extensionByZeroPushData hp sq hq hjp (bounded_single₂ _) he
  have hχ : ((DerivedArrowOver.u c).comp ed (j' ≫ q) 0 hq'.symm).IsCartesianOfDegree := (DerivedArrowOver.cst_isCartesianOfDegree _).comp hed.1 _ _
  obtain ⟨ε, hε⟩ := (IsEtaleShriek.bij dJ.hη hχ 0).2 (DerivedArrowOver.id _)
  beta_reduce at hε
  refine ⟨transferredTrace dJ ε trd, perfOn_transferredTrace hp sq hq hjp c hq'.symm he hed trd hperf dJ ε hε, ?_⟩
  intro V v h' x w Hw
  have hy : (x ≫ v) ≫ j ≫ f = 𝟙 _ := by rw [Category.assoc]; exact Hw.2.1
  generalize hyd : x ≫ v = y at hy
  have hyc : (y ≫ c) ≫ jd ≫ fd = 𝟙 _ := by rw [Category.assoc, hc, hy]
  have hyq : (y ≫ j' ≫ q) ≫ fd = 𝟙 _ := by rw [hq', ← hyc]; simp
  have := isClosedImmersion_of_section (y ≫ c) (jd ≫ fd) hyc
  have := isClosedImmersion_of_section (y ≫ j) f (by rw [Category.assoc, hy])
  have := isClosedImmersion_of_section (y ≫ j') (q ≫ fd) (by rw [← hyq]; simp)
  have := isClosedImmersion_of_section (y ≫ j' ≫ q) fd hyq
  obtain ⟨V₀, v₀, _, y₀, hy₀, exists_place_above₆⟩ := exists_nhds_isolated_in_fibre_of_etale c y
  let a : Fin d → κ := fun i => (Scheme.ΓSpecIso (.of κ)).hom (fn (y ≫ c) (t i))
  have ht : (fun i => t i - cn (jd ≫ fd) (a i)) = fun i => t i - fn (jd ≫ fd) (fn (y ≫ c) (t i)) := by
    funext i; simp only [cn, a, Iso.hom_inv_id_apply]
  have hn := hnorm a (y ≫ c)
  have haff' : IsAff (jd ≫ fd) fun i => t i - cn (jd ≫ fd) (a i) := by rw [ht]; exact isAff_sub_fn isAffineOpen_coverInter _
  have hz : Zer (fun i => t i - cn (jd ≫ fd) (a i)) = Set.range (y ≫ c) := by
    rw [ht]; exact zeroSet_sub_fn_eq_range_section isAffineOpen_coverInter _ hyc _ fun _ => rfl
  generalize (fun i => t i - cn (jd ≫ fd) (a i)) = t' at hn haff' hz
  have hs : (v₀ ≫ c) ≫ jd ≫ fd = v₀ ≫ j ≫ f := by rw [Category.assoc, hc]
  obtain ⟨wd, Hd, -⟩ := exists_ptCl hζ (f := fd) hed (𝟙 A) t' (y ≫ c) (by rw [Category.id_comp, hyc])
    ⟨A, jd ≫ fd, t', 𝟙 A, haff', inferInstance, rfl, fun _ => fn_id_apply₂ _⟩ hz
  obtain ⟨w₀, H₀, -⟩ := exists_ptCl hζ (f := f) he v₀ (fun i => fn (v₀ ≫ c) (t' i)) y₀
    (by rw [← Category.assoc, hy₀, hy]) ⟨A, jd ≫ fd, t', v₀ ≫ c, haff', inferInstance, hs, fun _ => rfl⟩
    (by rw [zeroSet_fn_eq_preimage, hz, exists_place_above₆])
  rw [IsPtCl.indep hζ he Hw H₀ (hyd.trans hy₀.symm), ← hn wd Hd]
  obtain ⟨-, -, -, -, P, ρ, hρ, P', e', b, c₀, he', hv', E1, hc₀, rfl⟩ := H₀
  obtain ⟨-, -, -, -, Pd, ρd, hρd, Pd', ed', bd, cd, hed', hvd, E1d, hcd, rfl⟩ := Hd
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift (DerivedArrowOver.u (v₀ ≫ c)) hρ hρd (isClosed_zeroSet_family _) (zeroSet_fn_eq_preimage _ _).le
  have cψ : ψ.IsCartesianOfDegree := IsRes.lift_isCartesianOfDegree _ (zeroSet_fn_eq_preimage (v₀ ≫ c) t' ▸ hρ) hρd (DerivedArrowOver.cst_isCartesianOfDegree _) hψ
  have w1 : (v₀ ≫ c) ≫ 𝟙 A ≫ jd = v₀ ≫ j' ≫ q := by rw [hq']; simp
  have w2 : (v₀ ≫ c) ≫ jd = v₀ ≫ j' ≫ q := by rw [hq']; simp
  have r1 : y₀ ≫ v₀ ≫ j = y ≫ j := by rw [← hy₀, Category.assoc]
  have r2 : (y ≫ c) ≫ 𝟙 A ≫ jd = y ≫ j' ≫ q := by rw [hq']; simp
  rw [r1] at hv'
  rw [r2] at hvd
  refine pd1_norm_core hp sq hq hjp he hχ trd dJ ε hε v₀ y₀ y hy₀ ⟨0, IsRes.isGE hρ 0⟩ he' hv' b c₀
    (θ := ψ.comp ed' (v₀ ≫ j' ≫ q) 0 w1) (cψ.comp hed' _ _) hvd bd cd _ E1 ?_ ?_
  · have T : ∀ (N : ℤ) (h1 : 2 * (d : ℤ) + 0 = N) (h2 : 0 + 2 * (d : ℤ) = N),
        (thom (l ^ k) (hζ.cn (v₀ ≫ j ≫ f)) _ hρ).comp ψ (v₀ ≫ c) N (Category.id_comp _) h1 =
        (DerivedArrowOver.u (v₀ ≫ c)).comp (thom (l ^ k) (hζ.cn (𝟙 A ≫ jd ≫ fd)) _ hρd) (v₀ ≫ c) N (Category.comp_id _) h2 := by
      intro N h1 h2; subst h2
      refine thom_nat _ (DerivedArrowOver.u (v₀ ≫ c)) ψ hψ _ ?_ (fun _ => rfl) hρ hρd
      rw [cn, cn, ← fn_comp_apply, Category.id_comp, hs]
    rw [derivedArrow_comp_comp_assoc_symm _ ψ ed' (v₀ ≫ c) (2 * d), T _ _ (zero_add _), derivedArrow_comp_comp_assoc (DerivedArrowOver.u (v₀ ≫ c)) _ ed' (𝟙 A ≫ jd) (2 * d), ← E1d,
      derivedArrow_comp_comp_assoc_symm (DerivedArrowOver.u (v₀ ≫ c)) _ bd (v₀ ≫ j' ≫ q) 0 w1, derivedArrow_comp_comp_assoc_symm (DerivedArrowOver.u (v₀ ≫ c)) (DerivedArrowOver.u (𝟙 A)) ed (v₀ ≫ c) 0 (Category.comp_id _),
      derivedArrow_comp_comp_assoc_symm (DerivedArrowOver.u v₀) (DerivedArrowOver.u c) ed (v₀ ≫ c) 0 rfl, DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  · rw [derivedArrow_comp_act_eq_act_act ψ ed' cd 0, hcd, hc₀]
    apply comp_cancel_of_isCartesianOfDegree (DerivedArrowOver.cst_isCartesianOfDegree (f := v₀ ≫ c) _) (v₀ ≫ c) (Category.id_comp _)
    rw [DerivedArrowOver.act_comp_u ψ ρd (by simp), hψ]
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias exists_poincareDuality_of_isChart := exists_perfOn_norm_of_isChart
alias cohomologicalDimension_le_of_trdeg := cohomology_vanishing_of_trdeg_le
end EtaleCohomologyTheory
end
