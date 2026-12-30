import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SpecialFibreModel
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.ClosedPointObjects
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
section hom
variable {T : Type} [CommRing T] {g : ℕ}
theorem inv_hom {X Y : AbS T g} (θ : Hom X Y) (h : IsIso (Hom.m θ)) : ∃ ψ : Hom Y X, Hom.comp ψ θ = Hom.id X ∧
    Hom.comp θ ψ = Hom.id Y := by
  let ψ₀ : X.Pt Y.f := ⟨inv (Hom.m θ), by rw [IsIso.inv_comp_eq, Hom.over]⟩
  have inj : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (a b : X.Pt t), Hom.app θ t a = Hom.app θ t b → a = b := fun a b e =>
    Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val e))
  have key : ∀ {S : SmallScheme₄} {t : S ⟶ Sp T} (y : Y.Pt t), Hom.app θ t (Pt.res X y.1 y.2 ψ₀) = y := fun y =>
    Subtype.ext (by show (y.1 ≫ inv (Hom.m θ)) ≫ Hom.m θ = y.1; simp)
  refine ⟨⟨ψ₀, fun t x y => inj _ _ ?_⟩, Hom.ext' (IsIso.hom_inv_id _), Hom.ext' (IsIso.inv_hom_id _)⟩
  rw [map_add, key, key, key]
end hom
theorem specMap_id₇ (R : Type) [CommRing R] : spm (RingHom.id R) = 𝟙 _ := by
  rw [spm, CommRingCat.ofHom_id, Spec.map_id]
variable (c : Cy)
instance algk : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
theorem lz : (c.L.l : c.κ) = 0 := by
  have h1 : ((c.L.l : ℕ) : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  simpa using h3
theorem pt_over (x : c.A.Pts) : (x.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := by
  have e1 : c.a ≫ c.S.f = c.A.f ≫ spm c.r := c.sq.w
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  have e3 : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  simp only [Cy.ia, Category.assoc, e1]
  rw [reassoc_of% e2, reassoc_of% e3, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem pts_inj {x y : c.A.Pts} (h : x.1 ≫ c.ia = y.1 ≫ c.ia) : x = y := by
  have e2 : c.A.i ≫ c.A.f = c.A.fs ≫ spm (residue c.𝒪) := c.A.sqs.w
  have ex : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  have ey : y.1 ≫ c.A.fs = 𝟙 _ := y.2
  refine Subtype.ext (c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) (ex.trans ey.symm))
  · simpa [Cy.ia] using h
  · rw [Category.assoc, Category.assoc, e2, reassoc_of% ex, reassoc_of% ey]
variable {c}
theorem ex_at (ho : ObjAt) (x : c.A.Pts) : ∃ u, c.AtK x u := (ho c.toCx).1 _ c.sκ _ (pt_over c x)
theorem iso_at (ho : ObjAt) {x : Sp c.κ ⟶ c.S.X} {u u' : NaiveModuliObject₃ c.i c.κ} (h : c.toCx.At c.sκ x u) (h' : c.toCx.At c.sκ x u') :
    ∃ θ : Hom u'.X u.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom u'.ι u.ι θ ∧ Mult (pcl u') (pcl u) θ 1 ∧ Lvl 1 u' u θ := by
  have e : c.toCx.At ((RingHom.id c.κ).comp c.sκ) (spm (RingHom.id c.κ) ≫ x) u' := by
    rw [RingHom.id_comp, specMap_id₇, Category.id_comp]; exact h'
  obtain ⟨g, hg⟩ := ((ho c.toCx).2.2.1 _ _ c.sκ (RingHom.id c.κ) x u u' h).1 e
  obtain ⟨θ, rfl, h1, h2, h3, h4⟩ := (ho c.toCx).2.2.2.2.2.1 _ u u' c.sκ g hg
  exact ⟨θ, h1, h2, h3, h4⟩
theorem unitAt_one₄ {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) (w : W) : L.IsUnitAtPlace₂ w 1 := fun b => by
  rw [one_mul]; exact L.e_ne w b
theorem iso_q {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {T : Type} [CommRing T] {g : ℕ}
    {X Y : AbelianSchemeWithAction₂ O T g} (θ : Hom X.X Y.X) (h : IsIso (Hom.m θ)) (hl : IsOrderLinearHom X.i Y.i θ) (w : W) :
    IsLinearWithQuasiInverse θ ∧ L.DividesAtPlace₂ w θ (Hom.id X.X) := by
  obtain ⟨ψ, h1, -⟩ := inv_hom θ h
  refine ⟨⟨hl, ψ, 1, one_pos, by rw [h1, one_smul]⟩, 1, ψ, unitAt_one₄ L w, ?_⟩
  rw [h1, map_one]; exact Hom.ext' (by simp; rfl)
theorem pol_at (ho : ObjAt) {x : c.A.Pts} {u} (h : c.AtK x u) : IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t :=
  ((ho c.toCx).2.2.2.1 _ c.sκ _ u h).2.2
theorem rk_at (ho : ObjAt) {x : c.A.Pts} {u} (h : c.AtK x u) : c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u) :=
  (ho c.toCx).2.2.2.2.2.2 _ c.sκ _ u h
theorem str_iff (ho : ObjAt) (hn : NilCalc) {x : c.A.Pts} {u u'} (h : c.AtK x u) (h' : c.AtK x u') (w : c.D.I) :
    (c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u') ↔ c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction u)) ∧ (c.L.Bas w (underlyingSchemeWithAction u') ↔ c.L.Bas w (underlyingSchemeWithAction u)) ∧
      (c.L.SSp w (underlyingSchemeWithAction u') ↔ c.L.SSp w (underlyingSchemeWithAction u)) := by
  obtain ⟨θ, h1, h2, -, -⟩ := iso_at ho h h'
  have q := iso_q (X := underlyingSchemeWithAction u') (Y := underlyingSchemeWithAction u) c.L θ h1 h2 w
  have a := (hn _ _ c.L _ _ (lz c) w (underlyingSchemeWithAction u') (rk_at ho h')).2.2.2.2.2.1 (underlyingSchemeWithAction u) θ q.1
  have b := (hn _ _ c.L _ _ (lz c) (c.L.c w) (underlyingSchemeWithAction u') (rk_at ho h')).2.2.2.2.2.1 (underlyingSchemeWithAction u) θ q.1
  exact ⟨a.2.1, and_congr a.1 b.1, a.2.2 q.2⟩
theorem mem_closure_iff_of_ptClosed₂ (hc : ClosedPointsClosure) {P : Set (RationalPointOver c.A.fs)} (h : PtClosed P) (x : c.A.Pts) : x.pt ∈ c.clo P ↔ (x : RationalPointOver c.A.fs) ∈ P := by
  have := SpecialFibreSmooth.locallyOfFiniteType_specialFibre c.A
  exact (hc c.κ c.A.Xs c.A.fs).1 P h x
theorem has_iff (Q : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g → Prop) {x : c.A.Pts} {u} (h : c.AtK x u)
    (hQ : ∀ u', c.AtK x u' → (Q (underlyingSchemeWithAction u') ↔ Q (underlyingSchemeWithAction u))) : (x : RationalPointOver c.A.fs) ∈ c.Has Q ↔ Q (underlyingSchemeWithAction u) :=
  ⟨fun ⟨u', h1, h2⟩ => (hQ u' h1).1 h2, fun h2 => ⟨u, h, h2⟩⟩
end DerivedPatching.ClosedPointObjects
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.ClosedPointObjects
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
section pts
variable {T : Type} [CommRing T] {g : ℕ} {X Y Z : AbS T g} {S : SmallScheme₄} {t : S ⟶ Sp T}
theorem pt_comp {l n m N₁ N₂ : ℕ} {f : Hom X Y} {f' : Hom Y Z} {a : X.Pt t} {b : Y.Pt t} {d : Z.Pt t}
    (h₁ : Hom.app (l ^ N₁ • f) t a = l ^ (N₁ + n) • b) (h₂ : Hom.app (l ^ N₂ • f') t b = l ^ (N₂ + m) • d) :
    Hom.app (l ^ (N₁ + N₂) • Hom.comp f' f) t a = l ^ (N₁ + N₂ + (n + m)) • d := by
  rw [_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul] at h₁ h₂ ⊢
  rw [Hom.comp_app]
  calc l ^ (N₁ + N₂) • Hom.app f' t (Hom.app f t a) = l ^ N₂ • Hom.app f' t (l ^ N₁ • Hom.app f t a) := by
        rw [map_nsmul, smul_smul, ← pow_add, add_comm]
    _ = l ^ (N₁ + n) • (l ^ N₂ • Hom.app f' t b) := by rw [h₁, map_nsmul, smul_comm]
    _ = _ := by rw [h₂, smul_smul, ← pow_add, show N₁ + n + (N₂ + m) = N₁ + N₂ + (n + m) by omega]
theorem pt_inv {l : ℕ} {φ : Hom X Y} {φ' : Hom Y X} {a : X.Pt t} {b : Y.Pt t} (e : Hom.comp φ' φ = l ^ (2 * 1) • Hom.id X)
    (h : Hom.app φ t a = l • b) : Hom.app (l ^ 1 • φ') t b = l ^ (1 + 1) • a := by
  have := congrArg (fun ψ => Hom.app ψ t a) e
  simp only [Hom.comp_app, h, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_id, map_nsmul] at this
  rw [_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, pow_one, this]
theorem pt_smul {l n N : ℕ} {f : Hom X Y} {a : X.Pt t} {b : Y.Pt t} (h : Hom.app (l ^ N • f) t a = l ^ (N + n) • b) :
    Hom.app (l ^ N • l ^ 1 • f) t a = l ^ (N + (n + 1)) • b := by
  rw [smul_comm, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, h, smul_smul, ← pow_add, show 1 + (N + n) = N + (n + 1) by omega]
theorem pt_iso {l n N₁ N₂ : ℕ} {f₁ : Hom X Y} {f₂ : Hom X Z} {θ : Hom Y Z} {a : X.Pt t} {b₁ : Y.Pt t} {b₂ : Z.Pt t}
    (e : Hom.comp θ f₁ = f₂) (h₁ : Hom.app (l ^ N₁ • f₁) t a = l ^ (N₁ + n) • b₁)
    (h₂ : Hom.app (l ^ N₂ • f₂) t a = l ^ (N₂ + n) • b₂) :
    Hom.app (l ^ (N₁ + N₂ + n) • θ) t b₁ = l ^ (N₁ + N₂ + n) • b₂ := by
  rw [_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul] at h₁ h₂ ⊢
  subst e
  rw [Hom.comp_app] at h₂
  calc l ^ (N₁ + N₂ + n) • Hom.app θ t b₁ = l ^ N₂ • Hom.app θ t (l ^ (N₁ + n) • b₁) := by
        rw [map_nsmul, smul_smul, ← pow_add, show N₂ + (N₁ + n) = N₁ + N₂ + n by omega]
    _ = l ^ N₁ • (l ^ N₂ • Hom.app θ t (Hom.app f₁ t a)) := by rw [← h₁, map_nsmul, smul_comm]
    _ = _ := by rw [h₂, smul_smul, ← pow_add, show N₁ + (N₂ + n) = N₁ + N₂ + n by omega]
theorem pt_tgt {l : ℕ} {φ₁ : Hom Y X} {φ₂ : Hom Z X} {φ' : Hom X Z} {θ : Hom Y Z} {a : X.Pt t} {b₁ : Y.Pt t} {b₂ : Z.Pt t}
    (e : Hom.comp φ₂ θ = φ₁) (q : Hom.comp φ' φ₂ = l ^ (2 * 1) • Hom.id Z) (h₁ : Hom.app φ₁ t b₁ = l • a)
    (h₂ : Hom.app φ₂ t b₂ = l • a) : Hom.app (l ^ 2 • θ) t b₁ = l ^ 2 • b₂ := by
  have e₁ := congrArg (fun ψ => Hom.app ψ t (Hom.app θ t b₁)) q
  have e₂ := congrArg (fun ψ => Hom.app ψ t b₂) q
  subst e
  rw [Hom.comp_app] at h₁
  simp only [Hom.comp_app, h₁, h₂, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_id] at e₁ e₂
  rw [_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_nsmul, ← e₁, e₂]
end pts
section lvl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]
def ScalesLevelUpToPower (l n : ℕ) (u u' : NaiveModuliObject₃ i T) (f : Hom u.X u'.X) : Prop := ∃ N, Lvl (l ^ (N + n)) u u' (l ^ N • f)
variable {u u' u'' : NaiveModuliObject₃ i T} {l n m : ℕ}
theorem ScalesLevelUpToPower.of {f : Hom u.X u'.X} (h : Lvl (l ^ n) u u' f) : ScalesLevelUpToPower l n u u' f :=
  ⟨0, by simpa using h⟩
theorem ScalesLevelUpToPower.comp {f : Hom u.X u'.X} {f' : Hom u'.X u''.X} (h : ScalesLevelUpToPower l n u u' f) (h' : ScalesLevelUpToPower l m u' u'' f') :
    ScalesLevelUpToPower l (n + m) u u'' (Hom.comp f' f) := by
  obtain ⟨N₁, a₁, b₁⟩ := h
  obtain ⟨N₂, a₂, b₂⟩ := h'
  exact ⟨N₁ + N₂, fun j => pt_comp (a₁ j) (a₂ j), fun s => pt_comp (b₁ s) (b₂ s)⟩
theorem ScalesLevelUpToPower.inv {φ : Hom u.X u'.X} {φ' : Hom u'.X u.X} (h : Lvl l u u' φ) (e : Hom.comp φ' φ = l ^ (2 * 1) • Hom.id u.X) :
    ScalesLevelUpToPower l 1 u' u φ' :=
  ⟨1, fun j => pt_inv e (h.1 j), fun s => pt_inv e (h.2 s)⟩
theorem ScalesLevelUpToPower.smul {f : Hom u.X u'.X} (h : ScalesLevelUpToPower l n u u' f) : ScalesLevelUpToPower l (n + 1) u u' (l ^ 1 • f) := by
  obtain ⟨N, a, b⟩ := h
  exact ⟨N, fun j => pt_smul (a j), fun s => pt_smul (b s)⟩
theorem ScalesLevelUpToPower.iso {f₁ : Hom u.X u'.X} {f₂ : Hom u.X u''.X} {θ : Hom u'.X u''.X} (h₁ : ScalesLevelUpToPower l n u u' f₁) (h₂ : ScalesLevelUpToPower l n u u'' f₂)
    (e : Hom.comp θ f₁ = f₂) : ∃ m, Lvl (l ^ m) u' u'' (l ^ m • θ) := by
  obtain ⟨N₁, a₁, b₁⟩ := h₁
  obtain ⟨N₂, a₂, b₂⟩ := h₂
  exact ⟨N₁ + N₂ + n, fun j => pt_iso e (a₁ j) (a₂ j), fun s => pt_iso e (b₁ s) (b₂ s)⟩
theorem lvl_tgt {φ₁ : Hom u'.X u.X} {φ₂ : Hom u''.X u.X} {φ' : Hom u.X u''.X} {θ : Hom u'.X u''.X}
    (e : Hom.comp φ₂ θ = φ₁) (q : Hom.comp φ' φ₂ = l ^ (2 * 1) • Hom.id u''.X) (h₁ : Lvl l u' u φ₁) (h₂ : Lvl l u'' u φ₂) :
    Lvl (l ^ 2) u' u'' (l ^ 2 • θ) :=
  ⟨fun j => pt_tgt e q (h₁.1 j) (h₂.1 j), fun s => pt_tgt e q (h₁.2 s) (h₂.2 s)⟩
theorem lvl_one (l : ℕ) : Lvl (l ^ 0) u u (l ^ 0 • Hom.id u.X) :=
  ⟨fun j => by simp; exact (_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_id (𝟙 _) _).trans (one_smul ℕ (show u.X.Pt (𝟙 _) from u.u.P j)).symm,
    fun s => by simp; exact _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_id (𝟙 _) _⟩
end lvl
section reach
variable {α : Type} {R : α → α → Prop}
theorem reach_add {m n : ℕ} {x y z : α} (h : Reach R m x y) (h' : Reach R n y z) : Reach R (m + n) x z := by
  induction n generalizing z with
  | zero => cases h'; exact h
  | succ n ih =>
    obtain ⟨z', a, b⟩ := h'
    exact ⟨z', ih a, b⟩
theorem reach_symm {n : ℕ} {x y : α} (h : Reach R n x y) : Reach R n y x := by
  induction n generalizing y with
  | zero => exact (h : x = y).symm
  | succ n ih =>
    obtain ⟨z, a, b⟩ := h
    have s : Reach R 1 y z := ⟨y, rfl, by
      rcases b with b | b | b
      · exact Or.inr (Or.inl b)
      · exact Or.inl b
      · exact Or.inr (Or.inr b.symm)⟩
    rw [add_comm]; exact reach_add s (ih a)
end reach
end DerivedPatching.ClosedPointObjects
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ClosedPointStrata
open HeckeCorrespondence HeckeCorrespondence.GroundPointFibreDim
section dims
variable {κ : Type} [Field κ]
theorem tr_pt {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (x : RationalPointOver f) (d : ℕ) : TrLe f {x.pt} d := by
  rw [trLe_dim]
  rintro _ rfl
  rw [(pt_closed f x).closure_eq]
  refine (topologicalKrullDim_zero_of_discreteTopology _).trans ?_
  exact_mod_cast Nat.zero_le d
theorem tr_base : TrLe (𝟙 (Sp κ)) Set.univ 0 := by
  have h := tr_pt (𝟙 (Sp κ)) ⟨𝟙 _, by simp⟩ 0
  convert h using 1
  ext q
  simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
  exact Subsingleton.elim _ _
variable [IsAlgClosed κ]
theorem tr_line1 (Q : P1 (Sp κ)) : TrLe Q.p Set.univ 1 := by
  have tr := trCalc κ
  have hA : TrLe (Q.j ≫ Q.p) Set.univ 1 := by
    simpa using tr.2.2.1 (Sp κ) Q.A (𝟙 _) (Q.j ≫ Q.p) Q.t Set.univ 0 Q.a1 tr_base
  have hA' : TrLe (Q.j' ≫ Q.p) Set.univ 1 := by
    simpa using tr.2.2.1 (Sp κ) Q.A' (𝟙 _) (Q.j' ≫ Q.p) Q.t' Set.univ 0 Q.a1' tr_base
  refine tr.2.1 Q.P Q.p Set.univ 1 fun x _ => ?_
  rcases Q.cov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨Q.j '' Set.univ, ⟨a, trivial, rfl⟩, tr.1 _ _ _ _ _ _ hA⟩
  · exact ⟨Q.j' '' Set.univ, ⟨a, trivial, rfl⟩, tr.1 _ _ _ _ _ _ hA'⟩
theorem tr_img {X G : SmallScheme₂} (fs : X ⟶ Sp κ) [LocallyOfFiniteType fs] (Q : P1 (Sp κ)) (a : G ⟶ X) (b : G ⟶ Q.P)
    (h : a ≫ fs = b ≫ Q.p) (hc : IsClosedImmersion (pullback.lift a b h))
    (inj : ∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) :
    IsClosed (a '' Set.univ) ∧ TrLe fs (a '' Set.univ) 1 := by
  have ea : pullback.lift a b h ≫ pullback.fst fs Q.p = a := pullback.lift_fst _ _ _
  have eb : pullback.lift a b h ≫ pullback.snd fs Q.p = b := pullback.lift_snd _ _ _
  have pa : IsProper a := by rw [← ea]; infer_instance
  have pb : LocallyOfFiniteType b := by rw [← eb]; infer_instance
  refine ⟨a.isClosedMap _ isClosed_univ, (trCalc κ).1 G X fs a Set.univ 1 ?_⟩
  rw [h]
  refine qFin κ G Q.P Q.p b Set.univ Set.univ 1 isClosed_univ (tr_line1 Q) (Set.subset_univ _) fun x _ => ?_
  refine (Set.finite_singleton x).subset ?_
  rintro y ⟨-, e⟩
  have h1 : (x.1 ≫ b) ≫ Q.p = 𝟙 _ := by rw [Category.assoc]; exact x.2
  exact Subtype.ext ((inj _ h1).unique e rfl)
end dims
section geo
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
abbrev Letter (G : Geo A w) (a b : A.Pts) : Prop := ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (G.T j).Rel a b
theorem letter_or_eq_of_relG (G : Geo A w) {a b : A.Pts} (h : HeckeFrobeniusStep G a b) : Letter G a b ∨ a = b := by
  rcases h with h | h | h
  · exact Or.inl h
  · have e : a = b.map G.F G.F_over := Subtype.ext h
    rw [e]
    exact Or.inl ⟨2, by norm_num, by norm_num, G.F_rel b⟩
  · exact Or.inr h
theorem reach_letter_of_reach_relG (G : Geo A w) {k : ℕ} {a b : A.Pts} (h : Reach (HeckeFrobeniusStep G) k a b) : Reach (Letter G) k a b := by
  induction k generalizing b with
  | zero => exact h
  | succ k ih =>
    obtain ⟨z, hz, hs⟩ := h
    refine ⟨z, ih hz, ?_⟩
    rcases hs with hs | hs | hs
    · exact (letter_or_eq_of_relG G hs).elim Or.inl (fun e => Or.inr (Or.inr e))
    · exact (letter_or_eq_of_relG G hs).elim (fun l => Or.inr (Or.inl l)) (fun e => Or.inr (Or.inr e.symm))
    · exact Or.inr (Or.inr hs)
theorem reach_basic (G : Geo A w) (st : Stab (fun _ : Unit => G)) {k : ℕ} {a b : A.Pts} (h : Reach (Letter G) k a b) :
    a.pt ∈ G.B ↔ b.pt ∈ G.B := by
  induction k generalizing b with
  | zero => rw [show a = b from h]
  | succ k ih =>
    obtain ⟨z, hz, hs⟩ := h
    refine (ih hz).trans ?_
    rcases hs with ⟨j, h1, h4, hr⟩ | ⟨j, h1, h4, hr⟩ | e
    · exact (st () () j h1 h4 _ _ hr).2
    · exact (st () () j h1 h4 _ _ hr).2.symm
    · rw [e]
theorem superspecial_neighbours_mem_closed_curve [IsAlgClosed (ResidueField O)] (G : Geo A w) (s : A.Pts) : ∃ C : Set A.Xs, IsClosed C ∧ TrLe A.fs C 1 ∧
    (s.pt ∈ G.SS → ∀ y : A.Pts, (G.T 1).Rel y s → y.pt ∉ G.SS → y.pt ∈ C) := by
  have := SpecialFibreSmooth.locallyOfFiniteType_specialFibre A
  by_cases hs : s.pt ∈ G.SS
  · rcases G.fibre s hs with h1 | ⟨Q, Fr, Gs, a, b, h, -, hc, -, ht, hy, -⟩
    · exact ⟨∅, isClosed_empty, (trCalc _).2.1 _ _ _ _ fun _ h => h.elim, fun _ y hy hn => absurd (h1 y hy) hn⟩
    · obtain ⟨c1, c2⟩ := tr_img A.fs Q a b h hc ht
      refine ⟨_, c1, c2, fun _ y hr _ => ?_⟩
      obtain ⟨z, hz⟩ := (hy y).1 hr
      refine ⟨z (closedPoint _), trivial, ?_⟩
      rw [SmoothAmbientOverTrait.Pts.pt, ← hz, Scheme.Hom.comp_apply]
  · exact ⟨∅, isClosed_empty, (trCalc _).2.1 _ _ _ _ fun _ h => h.elim, fun h => absurd h hs⟩
end geo
end ClosedPointStrata
open ClosedPointStrata HeckeCorrespondence HeckeCorrespondence.GroundPointFibreDim
theorem rCurve_holds : RCurve := by
  intro O K _ _ _ _ n A E _ _ w G st _ r x hx
  have := SpecialFibreSmooth.locallyOfFiniteType_specialFibre A
  have tr := trCalc (ResidueField O)
  have hf := G.supersingularFinite (r + 1) x
  choose C hCc hCt hCm using fun s => superspecial_neighbours_mem_closed_curve G s
  refine ⟨⋃ s ∈ {x' : A.Pts | x'.pt ∈ G.SS ∧ Reach (Letter G) (r + 1) x x'}, ({s.pt} ∪ C s),
    hf.isClosed_biUnion fun s _ => (pt_closed A.fs (show RationalPointOver A.fs from s)).union (hCc s), ?_, ?_⟩
  · refine tr.2.1 _ _ _ _ fun y hy => ?_
    simp only [Set.mem_iUnion] at hy
    obtain ⟨s, -, hy | hy⟩ := hy
    · exact ⟨_, hy, tr_pt A.fs (show RationalPointOver A.fs from s) 1⟩
    · exact ⟨_, hy, hCt s⟩
  · intro x' h
    have h0 : Reach (Letter G) r x x' := DerivedPatching.ClosedPointObjects.reach_symm (reach_letter_of_reach_relG G h)
    have hB : x'.pt ∈ G.B := (reach_basic G st h0).1 hx
    simp only [Set.mem_iUnion]
    by_cases hS : x'.pt ∈ G.SS
    · exact ⟨x', ⟨hS, x', h0, Or.inr (Or.inr rfl)⟩, Or.inl rfl⟩
    · obtain ⟨s, ⟨hsS, hrel⟩, -⟩ := G.w_uniq x' hB hS
      exact ⟨s, ⟨hsS, x', h0, Or.inl ⟨1, le_rfl, by norm_num, hrel⟩⟩, Or.inr (hCm s hsS x' hrel hS)⟩
end MiddleDegreeVanishing
end
end
