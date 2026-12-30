import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.Strata
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.ClosedPointObjects
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
theorem isQ_of_atW {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents₂ O W} {T : Type} [CommRing T] {g : ℕ}
    {X Y : AbelianSchemeWithAction₂ O T g} {a : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {b : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} {w : W} {r : ℕ} {f : Hom X.X Y.X}
    (h : L.AtW w r a b f) : IsLinearWithQuasiInverse f :=
  ⟨h.lin, let ⟨f', e⟩ := h.qi; ⟨f', L.l ^ (2 * r), pow_pos L.prime.pos _, e⟩⟩
section pt
variable {c : Cy}
theorem pol_at' (ho : ObjAt) {a : Sp c.κ ⟶ c.S.X} {u} (h : c.toCx.At c.sκ a u) : IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t :=
  ((ho c.toCx).2.2.2.1 _ c.sκ _ u h).2.2
theorem baseChange_id_refl (ho : ObjAt) {a : Sp c.κ ⟶ c.S.X} {u} (h : c.toCx.At c.sκ a u) : IsBaseChangeUpToBundles (RingHom.id c.κ) u u (𝟙 _) :=
  ((ho c.toCx).2.2.2.2.1 _ c.sκ _ _ u u (Hom.id u.X) 0 h h (by show IsIso (𝟙 _); infer_instance)
    (fun b => Hom.ext' ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun T s x y => by rw [_root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_id, _root_.UnitaryShimuraModels.LevelGroupActionPolarization.app_id, one_smul]) (lvl_one _)).2
theorem eq_of_iso (ho : ObjAt) {x₁ x₂ : c.A.Pts} {u₁ u₂ : NaiveModuliObject₃ c.i c.κ} (h₁ : c.AtK x₁ u₁) (h₂ : c.AtK x₂ u₂)
    (θ : Hom u₁.X u₂.X) (hi : IsIso (Hom.m θ)) (hl : IsOrderLinearHom u₁.ι u₂.ι θ) (hm : Mult (pcl u₁) (pcl u₂) θ 1) {m : ℕ}
    (hv : Lvl (c.L.l ^ m) u₁ u₂ (c.L.l ^ m • θ)) : x₁ = x₂ :=
  pts_inj c ((ho c.toCx).2.2.2.2.1 _ c.sκ _ _ u₁ u₂ θ m h₁ h₂ hi hl hm hv).1
theorem fin_set (ho : ObjAt) {u₀ : NaiveModuliObject₃ c.i c.κ} {n : ℕ} {S : Set c.A.Pts} {A : Tgt (underlyingSchemeWithAction u₀) c.i.t → Prop} (hF : FinCl A)
    (pick : ∀ x ∈ S, ∃ (u' : NaiveModuliObject₃ c.i c.κ) (φ : Hom u₀.X u'.X), c.AtK x u' ∧ ScalesLevelUpToPower c.L.l n u₀ u' φ ∧
      ∀ hp, A ⟨underlyingSchemeWithAction u', pcl u', hp, φ⟩) : S.Finite := by
  obtain ⟨ι, _, lab, hl⟩ := hF
  choose u' φ h₁ h₂ h₃ using pick
  let F : S → ι := fun x => lab ⟨underlyingSchemeWithAction (u' x.1 x.2), pcl _, pol_at ho (h₁ x.1 x.2), φ x.1 x.2⟩
  have hi : Function.Injective F := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨θ, i₁, i₂, i₃, i₄⟩ := hl _ _ (h₃ a ha _) (h₃ b hb _) e
    obtain ⟨m, hm⟩ := (h₂ a ha).iso (h₂ b hb) i₄
    exact Subtype.ext (eq_of_iso ho (h₁ a ha) (h₁ b hb) θ i₁ i₂ i₃ hm)
  have := Finite.of_injective F hi
  exact Set.toFinite S
theorem neighbour_of_basic_not_superspecial (ho : ObjAt) (hNb : NonSuperspecialNeighbour) {w : c.D.I} {a a₁ a₂ : Sp c.κ ⟶ c.S.X} {u u₁ u₂ : NaiveModuliObject₃ c.i c.κ}
    (hu : c.toCx.At c.sκ a u) (h₁ : c.toCx.At c.sκ a₁ u₁) (h₂ : c.toCx.At c.sκ a₂ u₂) (hr : c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u))
    (hb : c.L.Bas w (underlyingSchemeWithAction u)) (hs : ¬ c.L.SSp w (underlyingSchemeWithAction u)) {φ₁ : Hom u₁.X u.X} {φ₂ : Hom u₂.X u.X}
    (t₁ : TyL c.L w 1 u₁ u φ₁) (t₂ : TyL c.L w 1 u₂ u φ₂) : c.L.SSp w (underlyingSchemeWithAction u₁) ∧ ∃ θ : Hom u₁.X u₂.X, IsIso (Hom.m θ) ∧
      IsOrderLinearHom u₁.ι u₂.ι θ ∧ Mult (pcl u₁) (pcl u₂) θ 1 ∧ Hom.comp φ₂ θ = φ₁ :=
  have H := hNb _ _ c.L _ _ (lz c) w c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction u₁) (pcl u) (pcl u₁) φ₁ c.ht hr (pol_at' ho hu) (pol_at' ho h₁) hb hs t₁.1
  ⟨H.1, H.2 (underlyingSchemeWithAction u₂) (pcl u₂) φ₂ (pol_at' ho h₂) t₂.1⟩
end pt
section
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem exists_mem_heckeDoubleCoset {l : ℕ} (h : Valued.v (l : DefiniteUnitaryGroup.Ew E v) = WithZero.exp (-1 : ℤ)) (j : ℕ) : ∃ δ : LocalGL4 v, δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j := by
  have h0 : (l : DefiniteUnitaryGroup.Ew E v) ≠ 0 := fun e => by rw [e, map_zero] at h; exact WithZero.zero_ne_coe h
  let d : Fin 4 → DefiniteUnitaryGroup.Ew E v := fun i => if i.val < j then (l : DefiniteUnitaryGroup.Ew E v) else 1
  have hd : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    simp only [d]; split_ifs
    · exact h0
    · exact one_ne_zero
  have h1 : (1 : LocalGL4 v) ∈ UnitarySimilitudeShimura.IntegralGLSet v 4 := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩ <;> simp [Matrix.one_apply] <;> split_ifs <;> simp
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, 1, h1, 1, h1, _, h, by simp [d]⟩
variable {c : Cy} {w : c.D.I} (G : GD₀ c w v)
theorem exists_isogenyType_of_heckeRel (ha : ClosedPointLiftsAndCounts) {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ 4) {x' x : c.A.Pts} {u u'} (hr : (G.T j).Rel x' x)
    (h : c.AtK x u) (h' : c.AtK x' u') : ∃ φ, TyL c.L w j u u' φ :=
  let ⟨_, φ, _, t⟩ := (((ha c w E v G).2.2.2 j h₁ h₂).2.2.2 x' x u u' h h').1 hr; ⟨φ, t⟩
theorem cl₁ (ho : ObjAt) (hm : StrMem) (hL : HeckeTypeLattices) (he : RSysEq) (p δ δ') (hB : (G.R.pt p).red.pt ∉ c.clo (c.BasicStratum₂ w))
    (hS : SameInv (G.R.sys.W₁ p) (G.R.sys.W₂ p) δ δ') : (G.R.pt (G.R.act p δ)).red = (G.R.pt (G.R.act p δ')).red := by
  obtain ⟨r₁, a₁⟩ := (hL E v _ G.lw.deg).1 δ
  obtain ⟨r₂, a₂⟩ := (hL E v _ G.lw.deg).1 δ'
  have b₁ := a₁ (max r₁ r₂) (le_max_left _ _)
  have b₂ := a₂ (max r₁ r₂) (le_max_right _ _)
  obtain ⟨φ, e₁, l₁⟩ := G.R.isog p δ _ b₁
  obtain ⟨φ', e₂, l₂⟩ := G.R.isog p δ' _ b₂
  have nb : ¬ c.L.Bas w (underlyingSchemeWithAction (G.R.u p)) := fun h => hB (((hm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.2.1.2 h)
  obtain ⟨θ, i₁, i₂, i₃, i₄⟩ := (he _ _ c.L _ _ E v w c.i.t G.R.sys (lz c) G.lw.deg c.ht p δ δ' _ φ φ' b₁ b₂ e₁ e₂).1 nb hS
  obtain ⟨m, hv⟩ := (ScalesLevelUpToPower.of l₁).iso (ScalesLevelUpToPower.of l₂) i₄
  exact eq_of_iso ho (G.R.holds_at_field _) (G.R.holds_at_field _) θ i₁ i₂ i₃ hv
theorem cl₂ (ho : ObjAt) (hm : StrMem) (ha : ClosedPointLiftsAndCounts) (hF : FiniteIsogenyType) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 4) (x : c.A.Pts)
    (hx : x.pt ∉ c.clo (c.BasicStratum₂ w)) : {x' | (G.T j).Rel x' x}.Finite := by
  obtain ⟨u, hu⟩ := ex_at ho x
  have s := (hm c w).2.2.2 x u hu
  refine fin_set (n := 1) ho (hF _ _ c.L _ _ (lz c) w 1 c.i.t (underlyingSchemeWithAction u) (pcl u) c.ht s.2.1 s.1 fun h => hx (s.2.2.2.1.2 h))
    fun x' hr => ?_
  obtain ⟨u', hu'⟩ := ex_at ho x'
  obtain ⟨φ, hφ⟩ := exists_isogenyType_of_heckeRel G ha h₁ h₂ hr hu hu'
  exact ⟨u', φ, hu', ScalesLevelUpToPower.of (by simpa using hφ.2), fun _ => hφ.1.toAtW⟩
theorem cl₃ (ho : ObjAt) (hm : StrMem) (hn : NilCalc) (ha : ClosedPointLiftsAndCounts) (w' : c.D.I) (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 4)
    (x' x : c.A.Pts) (hr : (G.T j).Rel x' x) : (x'.pt ∈ c.clo (c.NonordinaryStratum w') ↔ x.pt ∈ c.clo (c.NonordinaryStratum w')) ∧
      (x'.pt ∈ c.clo (c.BasicStratum₂ w') ↔ x.pt ∈ c.clo (c.BasicStratum₂ w')) := by
  obtain ⟨u, hu⟩ := ex_at ho x
  obtain ⟨u', hu'⟩ := ex_at ho x'
  obtain ⟨φ, hφ⟩ := exists_isogenyType_of_heckeRel G ha h₁ h₂ hr hu hu'
  have s := (hm c w').2.2.2 x u hu
  have s' := (hm c w').2.2.2 x' u' hu'
  have q := isQ_of_atW hφ.1.toAtW
  have a := (hn _ _ c.L _ _ (lz c) w' (underlyingSchemeWithAction u) s.2.1).2.2.2.2.2.1 (underlyingSchemeWithAction u') φ q
  have b := (hn _ _ c.L _ _ (lz c) (c.L.c w') (underlyingSchemeWithAction u) s.2.1).2.2.2.2.2.1 (underlyingSchemeWithAction u') φ q
  refine ⟨?_, ?_⟩
  · rw [s.2.2.1, s'.2.2.1]; exact not_congr a.2.1.symm
  · rw [s.2.2.2.1, s'.2.2.2.1]; exact (and_congr a.1 b.1).symm
theorem chain (ho : ObjAt) (hAt : AtCalc) (ha : ClosedPointLiftsAndCounts) {x₀ : c.A.Pts} {u₀ : NaiveModuliObject₃ c.i c.κ} (h₀ : c.AtK x₀ u₀) (n : ℕ) {x' : c.A.Pts}
    (hr : Reach (fun a b => ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (G.T j).Rel a b) n x₀ x') : ∃ (u' : NaiveModuliObject₃ c.i c.κ) (f : Hom u₀.X u'.X),
      c.AtK x' u' ∧ c.L.AtW w n (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u') (pcl u₀) (pcl u') f ∧ ScalesLevelUpToPower c.L.l n u₀ u' f := by
  have C := fun (a b d : NaiveModuliObject₃ c.i c.κ) => hAt _ _ c.L _ _ w (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) (underlyingSchemeWithAction d) (pcl a) (pcl b) (pcl d)
  induction n generalizing x' with
  | zero =>
    cases (hr : x₀ = x')
    exact ⟨u₀, c.L.mul (underlyingSchemeWithAction u₀) 0, h₀, (C u₀ u₀ u₀).1 0, ScalesLevelUpToPower.of (lvl_one _)⟩
  | succ n ih =>
    obtain ⟨z, hz, st⟩ := hr
    obtain ⟨uz, f, az, hw, hl⟩ := ih hz
    rcases st with ⟨j, h₁, h₂, r⟩ | ⟨j, h₁, h₂, r⟩ | rfl
    · obtain ⟨uy, ay⟩ := ex_at ho x'
      obtain ⟨φ, t⟩ := exists_isogenyType_of_heckeRel G ha h₁ h₂ r ay az
      obtain ⟨φ', e⟩ := t.1.qi
      have hi := ((C uy uz uz).2 1 φ t.1.toAtW).2.2.2.2.2.1 φ' e
      exact ⟨uy, _, ay, ((C u₀ uz uy).2 n f hw).2.2.2.1 1 φ' hi, hl.comp (ScalesLevelUpToPower.inv t.2 e)⟩
    · obtain ⟨uy, ay⟩ := ex_at ho x'
      obtain ⟨φ, t⟩ := exists_isogenyType_of_heckeRel G ha h₁ h₂ r az ay
      exact ⟨uy, _, ay, ((C u₀ uz uy).2 n f hw).2.2.2.1 1 φ t.1.toAtW, hl.comp (ScalesLevelUpToPower.of (by simpa using t.2))⟩
    · exact ⟨uz, c.L.l ^ 1 • f, az, by rw [add_comm]; exact ((C u₀ uz uz).2 n f hw).2.2.1 1, hl.smul⟩
theorem cl₅ (ho : ObjAt) (hm : StrMem) (hAt : AtCalc) (ha : ClosedPointLiftsAndCounts) (hF : SuperspecialFinite) (r : ℕ) (x : c.A.Pts) :
    {x' : c.A.Pts | x'.pt ∈ c.clo (c.PS w) ∧
      Reach (fun a b => ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (G.T j).Rel a b) r x x'}.Finite := by
  rcases Set.eq_empty_or_nonempty {x' : c.A.Pts | x'.pt ∈ c.clo (c.PS w) ∧
      Reach (fun a b => ∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (G.T j).Rel a b) r x x'} with h | ⟨x₀, h₀, r₀⟩
  · rw [h]; exact Set.finite_empty
  obtain ⟨u₀, a₀⟩ := ex_at ho x₀
  have s := (hm c w).2.2.2 x₀ u₀ a₀
  refine fin_set (n := r + r) ho (hF _ _ c.L _ _ (lz c) w (r + r) c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) c.ht s.2.1 s.1 (s.2.2.2.2.1.1 h₀))
    fun x' ⟨h', r'⟩ => ?_
  obtain ⟨u', f, a, hw, hl⟩ := chain G ho hAt ha a₀ (r + r) (reach_add (reach_symm r₀) r')
  exact ⟨u', f, a, hl, fun _ => ⟨hw, ((hm c w).2.2.2 x' u' a).2.2.2.2.1.1 h'⟩⟩
theorem cl₄ (ho : ObjAt) (hm : StrMem) (ha : ClosedPointLiftsAndCounts) (hNb : NonSuperspecialNeighbour) (y : c.A.Pts) (hy : y.pt ∈ c.clo (c.BasicStratum₂ w))
    (hs : y.pt ∉ c.clo (c.PS w)) : (∃! x' : c.A.Pts, x'.pt ∈ c.clo (c.PS w) ∧ (G.T 1).Rel y x') ∧
    ∀ z z' : Sp c.κ ⟶ (G.J 1 le_rfl (by omega)).C, z ≫ (G.J 1 le_rfl (by omega)).c₁ = y.1 ≫ c.ia →
      z' ≫ (G.J 1 le_rfl (by omega)).c₁ = y.1 ≫ c.ia → z = z' := by
  obtain ⟨u, hu⟩ := ex_at ho y
  have s := (hm c w).2.2.2 y u hu
  have hb := s.2.2.2.1.1 hy
  have hn : ¬ c.L.SSp w (underlyingSchemeWithAction u) := fun h => hs (s.2.2.2.2.1.2 h)
  have N := fun {a₁ a₂ u₁ u₂} h₁ h₂ {φ₁ φ₂} t₁ t₂ => @neighbour_of_basic_not_superspecial c ho hNb w _ a₁ a₂ u u₁ u₂ hu h₁ h₂ s.2.1 hb hn φ₁ φ₂ t₁ t₂
  have A := (ha c w E v G).2.2.2 1 le_rfl (by omega)
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := (ha c w E v G).2.2.1 y
    obtain ⟨δ, hδ⟩ := exists_mem_heckeDoubleCoset (v := v) G.lw.deg.2 1
    have e : G.R.act (G.R.act p δ⁻¹) δ = p := by rw [← G.R.act_mul, inv_mul_cancel, G.R.act_one]
    have r₀ : (G.T 1).Rel y (G.R.pt (G.R.act p δ⁻¹)).red := (A.2.2.1 _ _).2 ⟨_, δ, hδ, rfl, by rw [e, hp]⟩
    obtain ⟨u₀, a₀⟩ := ex_at ho (G.R.pt (G.R.act p δ⁻¹)).red
    obtain ⟨φ₀, t₀⟩ := exists_isogenyType_of_heckeRel G ha le_rfl (by omega) r₀ a₀ hu
    refine ⟨_, ⟨((hm c w).2.2.2 _ u₀ a₀).2.2.2.2.1.2 (N a₀ a₀ t₀ t₀).1, r₀⟩, fun x₁ ⟨_, r₁⟩ => ?_⟩
    obtain ⟨u₁, a₁⟩ := ex_at ho x₁
    obtain ⟨φ₁, t₁⟩ := exists_isogenyType_of_heckeRel G ha le_rfl (by omega) r₁ a₁ hu
    obtain ⟨θ, i₁, i₂, i₃, i₄⟩ := (N a₁ a₀ t₁ t₀).2
    obtain ⟨φ', q⟩ := t₀.1.qi
    exact eq_of_iso ho a₁ a₀ θ i₁ i₂ i₃ (lvl_tgt i₄ q t₁.2 t₀.2)
  · clear A
    generalize G.J 1 le_rfl (by omega) = J
    intro z z' hz hz'
    have oz : ∀ z : Sp c.κ ⟶ J.C, z ≫ J.c₁ = y.1 ≫ c.ia → (z ≫ J.c₂) ≫ c.S.f = spm c.sκ := fun z h => by
      rw [Category.assoc, ← J.ov, ← Category.assoc, h]; exact pt_over c y
    obtain ⟨u₁, a₁⟩ := (ho c.toCx).1 _ c.sκ _ (oz z hz)
    obtain ⟨u₂, a₂⟩ := (ho c.toCx).1 _ c.sκ _ (oz z' hz')
    obtain ⟨φ₁, R₁⟩ := J.ex c.sκ z u₁ u a₁ (by rw [hz]; exact hu)
    obtain ⟨φ₂, R₂⟩ := J.ex c.sκ z' u₂ u a₂ (by rw [hz']; exact hu)
    have t₁ := J.typ R₁
    have t₂ := J.typ R₂
    obtain ⟨θ, i₁, i₂, i₃, i₄⟩ := (N a₁ a₂ t₁ t₂).2
    obtain ⟨φ', q⟩ := t₂.1.qi
    have nb := ((ho c.toCx).2.2.2.2.1 _ c.sκ _ _ u₁ u₂ θ 2 a₁ a₂ i₁ i₂ i₃ (lvl_tgt i₄ q t₁.2 t₂.2)).2
    have R₃ := J.bc (RingHom.id c.κ) u₁ u φ₁ (Hom.m θ) (𝟙 _) R₂ nb (baseChange_id_refl ho hu) (by rw [Category.comp_id, ← i₄, Hom.comp_m])
    rw [RingHom.id_comp, specMap_id₇, Category.id_comp] at R₃
    exact (J.eq_iff R₁ R₃).2 rfl
end
end DerivedPatching.ClosedPointObjects
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open DerivedPatching.ClosedPointObjects _root_.UnitaryShimuraModels.AbS
theorem strMem (ho : ObjAt) (hc : ClosedPointsClosure) (hs : StrEq) (hn : NilCalc) (hj : OrdSymC) : StrMem := by
  intro c w
  have nil : ∀ {x : c.A.Pts} {u}, c.AtK x u → ∀ w, _ := fun {x u} h w => hn _ _ c.L _ _ (lz c) w (underlyingSchemeWithAction u) (rk_at ho h)
  obtain ⟨sY, sB, sS, -⟩ := hs c w
  refine ⟨ex_at ho, closure_mono (Set.image_mono ?_), closure_mono (Set.image_mono ?_), fun x u h => ⟨pol_at ho h, rk_at ho h, ?_, ?_, ?_, ?_⟩⟩
  · rintro x ⟨u, h, hb⟩
    exact ⟨u, h, (nil h w).2.2.2.2.1 hb.1⟩
  · rintro x ⟨u, h, hb⟩
    have e := ((nil h w).2.2.2.2.2.2.2 _ _ c.ht (pol_at ho h)).1
    exact ⟨u, h, (nil h w).2.2.2.1 hb, (nil h (c.L.c w)).2.2.2.1 (e.1 hb)⟩
  · rw [mem_closure_iff_of_ptClosed₂ hc sY]
    exact has_iff _ h fun u' h' => not_congr (str_iff ho hn h h' w).1
  · rw [mem_closure_iff_of_ptClosed₂ hc sB]
    exact has_iff _ h fun u' h' => (str_iff ho hn h h' w).2.1
  · rw [mem_closure_iff_of_ptClosed₂ hc sS]
    exact has_iff _ h fun u' h' => (str_iff ho hn h h' w).2.2
  · exact hj c w x u h
theorem basicLocusGeometry_of_superspecialFinite (ho : ObjAt) (hc : ClosedPointsClosure) (hs : StrEq) (hn : NilCalc) (hj : OrdSymC) (ha : ClosedPointLiftsAndCounts) (hL : HeckeTypeLattices) (he : RSysEq)
    (hF : FiniteIsogenyType) (hS : SuperspecialFinite) (hNb : NonSuperspecialNeighbour) (hAt : AtCalc) : StrataStabilityOffBasicLocus :=
  have hm := strMem ho hc hs hn hj
  fun _ _ _ _ _ _ G => ⟨cl₁ G ho hm hL he, cl₂ G ho hm ha hF, cl₃ G ho hm hn ha, fun y h₁ h₂ => cl₄ G ho hm ha hNb y h₁ h₂,
    cl₅ G ho hm hAt ha hS⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
