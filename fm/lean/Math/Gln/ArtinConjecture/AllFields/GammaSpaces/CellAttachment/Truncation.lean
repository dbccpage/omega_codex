import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.MappingCylinder
import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.Telescope
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

variable {Γ κ : Type} [Group Γ] [Field κ] {Y T : SimplicialGSet (Γ × κˣ)} {m : ℕ}
local notation "χ" => Units.coeHom κ

@[ext] structure Fr (T : SimplicialGSet (Γ × κˣ)) (n : SimplexCategory) where
  x : T.S n
  e : Fin (n.len + 1) → Γ

instance (n) : SMul (Γ × κˣ) (Fr T n) := ⟨fun g y => ⟨g • y.x, fun i => g.1 * y.e i⟩⟩
@[simp] lemma Fr.smul_def {n} (g : Γ × κˣ) (y : Fr T n) : g • y = ⟨g • y.x, fun i => g.1 * y.e i⟩ := rfl
instance (n) : MulAction (Γ × κˣ) (Fr T n) := { one_smul _ := by simp, mul_smul _ _ _ := by simp [mul_smul, mul_assoc] }

abbrev fr (T : SimplicialGSet (Γ × κˣ)) : SimplicialGSet (Γ × κˣ) := { S := Fr T, face θ y := ⟨T.face θ y.x, fun i => y.e (θ.toOrderHom i)⟩ }
abbrev frProj (T : SimplicialGSet (Γ × κˣ)) : fr T ⟶ T := { f := Fr.x }

lemma quasiIso_frProj (T : SimplicialGSet (Γ × κˣ)) : QuasiIso ((C χ).map (frProj T)) :=
  quasiIso_of_retract χ _ (fun _ x => ⟨x, fun _ => 1⟩) (fun _ α y => ⟨y.x, fun i => bif α.1 i then y.e i else 1⟩) (fun _ _ _ _ => rfl) (by simp)
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (by simp) (fun _ _ => rfl) fun _ _ => rfl

theorem exists_relFree (f : Y ⟶ T) : ∃ (T' : _) (u : Y ⟶ T') (r : T' ⟶ T), u ≫ r = f ∧ RelFree u ∧ QuasiIso ((C χ).map r) := by
  let t : fr Y ⟶ fr T := { f y := ⟨f.f y.x, y.e⟩ }
  refine ⟨_, inl (frProj Y) t, cylinderDesc f (frProj T) fun _ _ => rfl, rfl, ⟨fun _ _ _ => DoubleCylinderSimplex.l.inj, fun g y hg e => ?_⟩, ?_⟩
  · cases y using DoubleCylinderSimplex.ind with
    | l v => exact .inr ⟨v, rfl⟩
    | r v => simp [Fr.ext_iff, funext_iff, hg] at e
    | mk u α h₁ h₂ => rw [DoubleCylinderSimplex.smul_mk, DoubleCylinderSimplex.mk_mid h₁ h₂, DoubleCylinderSimplex.mk_mid h₁ h₂] at e; simp [Fr.ext_iff, funext_iff, hg] at e
  · have := quasiIso_inr χ _ t (quasiIso_frProj Y)
    rw [← quasiIso_iff_comp_left ((C χ).map (inr (frProj Y) t)), ← Functor.map_comp]
    exact quasiIso_frProj T

def freePart (G S : Type) [Group G] [MulAction G S] : SubMulAction G S where
  carrier := {x | ∀ g : G, g • x = x → g = 1}
  smul_mem' c x h g e := by simpa [mul_assoc, inv_mul_eq_one] using h (c⁻¹ * g * c) (by simp [mul_smul, e])

variable [Nontriv (Units.coeHom κ)]

lemma RelFree.of_not_free {u : Y ⟶ T} (hu : RelFree u) {x : T.S ⦋m⦌} (h : x ∉ freePart (Γ × κˣ) _) : gen χ T x = 0 ∨ ∃ y, u.f y = x := by
  obtain ⟨⟨g, a⟩, e, h⟩ := not_forall₂.1 h
  by_cases hg : g = 1
  · subst hg
    have : (χ a - 1) • gen χ T x = 0 := by rw [sub_smul, ← gen_smul, e, one_smul, sub_self]
    exact .inl ((smul_eq_zero.1 this).resolve_left (by simpa [sub_eq_zero] using h))
  · exact (hu.free _ x hg e).imp (IsScalarFixedSimplex.gen χ) id

def Split (T : SimplicialGSet (Γ × κˣ)) (m : ℕ) : Prop := ∃ e : Module.End κ (((C χ).obj T).X (m + 1)),
  (∀ g z, e ((twistedChainAction χ T g).f _ z) = (twistedChainAction χ T g).f _ (e z)) ∧ (∀ z, ∃ w, (P χ T).f _ (((C χ).obj T).d (m + 2) _ w) = e z) ∧
    ∀ w, e (((C χ).obj T).d (m + 2) _ w) = (P χ T).f _ (((C χ).obj T).d (m + 2) _ w)

lemma trim_algebra {U K V : ChainComplex (ModuleCat.{0} κ) ℕ} (ι : U ⟶ K) (q : U ⟶ V) (hι : ∀ i ≤ m + 1, Function.Bijective (ι.f i))
    (hV : ∀ i, i ≠ m + 1 → IsZero (V.homology i))
    (h₁ : ∀ y, ∃ z, (∃ w, K.d (m + 2) (m + 1) w = ι.f _ z) ∧ ∃ w, V.d (m + 2) (m + 1) w = q.f _ z - y)
    (h₂ : ∀ z h, Cls U z h → (∃ w, K.d (m + 2) (m + 1) w = ι.f _ z) → (∃ w, V.d (m + 2) (m + 1) w = q.f _ z) → h = 0) (i : ℕ) :
    (∀ y, ∃ x, homologyMap ι i x = 0 ∧ homologyMap q i x = y) ∧
      (i ≤ m + 1 → Function.Surjective (homologyMap ι i) ∧ ∀ x, homologyMap ι i x = 0 → homologyMap q i x = 0 → x = 0) := by
  have cyc (hi : i ≤ m + 1) (z : U.X i) (h : ∀ j, K.d i j (ι.f i z) = 0) : ∃ h, Cls U z h :=
    exists_cls fun j hj => (hι j (by omega)).1 (by rw [← d_map, h, map_zero])
  refine ⟨fun y => ?_, fun hi => ⟨fun y => ?_, fun x e e' => ?_⟩⟩
  · rcases ne_or_eq i (m + 1) with h | rfl
    · exact ⟨0, map_zero _, (ModuleCat.subsingleton_of_isZero (hV i h)).elim _ _⟩
    obtain ⟨v, hv⟩ := exists_cycle y
    obtain ⟨z, ⟨w, hw⟩, h⟩ := h₁ v
    obtain ⟨x, hx⟩ := cyc le_rfl z fun j => by rw [← hw, d_d]
    exact ⟨x, (hx.map ι).zero_iff.2 ⟨w, hw⟩, sub_eq_zero.1 (((hx.map q).sub hv).zero_iff.2 h)⟩
  · obtain ⟨z, hz⟩ := exists_cycle y
    obtain ⟨z, rfl⟩ := (hι i hi).2 z
    exact (cyc hi z fun j => hz.d j).imp fun x hx => (hx.map ι).unique hz
  · obtain ⟨z, hz⟩ := exists_cycle x
    obtain ⟨w, hw⟩ := (hz.map ι).zero_iff.1 e
    rcases hi.eq_or_lt with rfl | h
    · exact h₂ z x hz ⟨w, hw⟩ ((hz.map q).zero_iff.1 e')
    obtain ⟨w, rfl⟩ := (hι (i + 1) h).2 w
    exact hz.zero_iff.2 ⟨w, (hι i hi).1 (by rw [← d_map, hw])⟩

theorem RelFree.trim {u : Y ⟶ T} (hu : RelFree u) (hY : Dim Y m) (h : Split T m) : ∃ (B : _) (j : unreducedSuspension Y ⟶ B) (b : B ⟶ unreducedSuspension T),
    Dim B (m + 2) ∧ RelFree j ∧ ∀ i ≤ m + 2, IsIso (homologyMap ((C χ).map b) i) := by
  obtain ⟨e, e₁, e₂, e₃⟩ := h
  have e₄ (w) : e ((P χ T).f _ (((C χ).obj T).d (m + 2) _ w)) = (P χ T).f _ (((C χ).obj T).d (m + 2) _ w) := by
    rw [← d_map, e₃, d_map, P_P]
  obtain ⟨V, q, b, v, dim, hb, low, hV, v₁, v₂⟩ := exists_telescope₂ T m (e ∘ₗ ((P χ T).f _).hom)
    (fun z => by obtain ⟨w, hw⟩ := e₂ ((P χ T).f _ z); simp only [LinearMap.comp_apply, ← hw, P_P, e₄])
    (fun g z => by simp only [LinearMap.comp_apply, P_cact_comm, e₁])
    ⟨{x | ¬ Low T m x ∧ x ∈ freePart (Γ × κˣ) _}, fun g x h => ⟨fun h' => h.1 (by simpa using h'.smul g⁻¹), SubMulAction.smul_mem _ g h.2⟩⟩
    (fun g x h => x.2.2 g (congrArg Subtype.val h)) (fun x h h' => h'.1 h) fun x hx => by
      by_cases h : Low T m x
      · simp [P_low χ h]
      obtain h' | ⟨y, rfl⟩ := hu.of_not_free fun h' => hx ⟨h, h'⟩
      exacts [by rw [h', map_zero], absurd ((hY _ y).map u) h]
  simp only [LinearMap.comp_apply] at v₁ v₂
  have hι (i) (hi : i ≤ m + 1) : Function.Bijective (((C χ).map (skelι T (m + 1))).f i) :=
    ⟨map_injective χ _ Subtype.val_injective, map_surjective χ _ fun y => .inr ⟨⟨y, Low.self y hi⟩, rfl⟩⟩
  have H := trim_algebra _ ((C χ).map q) hι hV (fun y => by
    obtain ⟨w, hw⟩ := e₂ ((P χ T).f _ (v y))
    obtain ⟨z, hz⟩ := (hι _ le_rfl).2 (((C χ).obj T).d (m + 2) _ w)
    exact ⟨z, ⟨w, hz.symm⟩, by rw [← v₂, map_sub, map_sub, map_sub, v₁, hz, sub_eq_zero]; exact (e₄ w).trans hw⟩)
    fun z h c ⟨w, hw⟩ h' => c.P.zero ((hι _ le_rfl).1 (by rw [← v₂, v₁, ← hw] at h'; rw [← P_map, ← hw, ← e₄, map_zero]; exact h'))
  obtain ⟨k₀, k⟩ := cone_kernel χ q fun i y => ((H i).1 y).imp fun _ h => h.2
  let a : Y ⟶ skel T (m + 1) := { f y := ⟨u.f y, ((hY _ y).map u).mono m.le_succ⟩
                                  face θ y := Subtype.ext (u.face θ y), smul g y := Subtype.ext (u.smul g y) }
  have ha : RelFree a := ⟨fun n _ _ h => hu.inj n (congrArg Subtype.val h), fun g y hg e =>
    (hu.free g y.1 hg (congrArg Subtype.val e)).imp (fun h a => Subtype.ext (h a)) (.imp fun _ h => Subtype.ext h)⟩
  clear_value a
  have w (n) (y : Y.S n) : q.f (a.f y) = b.f ((toPt Y).f y) := by
    obtain ⟨θ, y, rfl⟩ := (hY n y).exact
    rw [a.face, q.face, low (q.f _) (b.f ()), ← b.face]
  refine ⟨cone q, _, coneToSuspension q (skelι T _), dim_mappingCylinder_succ _ _ (dim_skel T _) (dim_pt _) dim,
    ha.cylinderMap (b := 𝟙 pt) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => .inl fun _ => rfl⟩ hb (fun _ _ => rfl) w, ?_⟩
  rintro (_ | i) hi
  · exact k₀.isIso (suspension_homology χ T).1 _
  obtain ⟨H₁, H₂⟩ := (H i).2 (by omega)
  have := (ConcreteCategory.isIso_iff_bijective _).2 ((suspension_homology χ T).2 i)
  rw [← isIso_comp_right_iff _ (coneδ χ (toPt T) i), ← coneδ_natural, ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => (k i).1 ?_, fun y => ?_⟩
  · rw [ModuleCat.comp_apply] at hx; rw [map_zero]; exact H₂ _ hx ((k i).2.apply_apply_eq_zero x)
  · obtain ⟨x, rfl⟩ := H₁ y
    obtain ⟨x', h, h'⟩ := (H i).1 (homologyMap ((C χ).map q) i x)
    obtain ⟨z, hz⟩ := ((k i).2 (x - x')).1 (by rw [map_sub, h', sub_self])
    exact ⟨z, by rw [ModuleCat.comp_apply, hz, map_sub, h, sub_zero]⟩

end ArtinAllFields.GammaSpaceModel.Cell
