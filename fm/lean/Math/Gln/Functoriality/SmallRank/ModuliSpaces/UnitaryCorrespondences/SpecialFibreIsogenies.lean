import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.FrobeniusClosedPointReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse lieEx_holds)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence _root_.UnitaryShimuraModels.LevelGroupActionPolarization _root_.UnitaryShimuraModels.HeckeRelationCalculus
section hom
variable {T : Type} [CommRing T] {g : ℕ} {X Y A B : AbS T g}
theorem cancel_pt [IsNoetherianRing T] {l M N : ℕ} (hc : Nat.Coprime M N) {a₁ : Hom X A} {a₂ : Hom A B} {s : Hom Y B} {h : Hom X Y} {s' : Hom B Y}
    (hs : Hom.comp s' s = M • Hom.id Y) (e : Hom.comp s h = Hom.comp a₂ a₁) {S : SmallScheme₄} {t : S ⟶ Sp T} {x : X.Pt t} {y : Y.Pt t}
    {a : A.Pt t} {b : B.Pt t} (h1 : Hom.app a₁ t x = l • a) (h2 : Hom.app a₂ t a = l • b) (h3 : Hom.app s t y = l • b)
    (nx : N • x = 0) (ny : N • y = 0) : Hom.app h t x = l • y := by
  have k : Hom.app s t (Hom.app h t x - l • y) = 0 := by
    rw [map_sub, map_nsmul, ← Hom.comp_app, e, Hom.comp_app, h1, map_nsmul, h2, h3, sub_self]
  have k2 : M • (Hom.app h t x - l • y) = 0 := by
    rw [← AbelianSchemeProduct.app_of_comp hs t, k, map_zero]
  have k3 : N • (Hom.app h t x - l • y) = 0 := by
    rw [smul_sub, ← map_nsmul, nx, map_zero, smul_comm, ny, smul_zero, sub_zero]
  exact sub_eq_zero.1 (AbelianSchemeProduct.eq_zero_of_coprime hc k2 k3)
theorem two_pt {l : ℕ} {C D : AbS T g} {a : Hom X A} {s₁ : Hom A B} {s₂ : Hom X C} {b : Hom C D} {θ : Hom B D}
    (e : Hom.comp θ (Hom.comp s₁ a) = Hom.comp b s₂) {S : SmallScheme₄} {t : S ⟶ Sp T} {x : X.Pt t} {p : A.Pt t} {q : B.Pt t}
    {r : C.Pt t} {y : D.Pt t} (h1 : Hom.app a t x = l • p) (h2 : Hom.app s₁ t p = l • q) (h3 : Hom.app s₂ t x = l • r)
    (h4 : Hom.app b t r = l • y) : Hom.app (l ^ 2 • θ) t q = l ^ 2 • y := by
  have k := congrArg (fun f => Hom.app f t x) e
  simp only [Hom.comp_app, h1, h3, map_nsmul, h2, h4] at k
  rw [app_nsmul, pow_two, mul_smul, mul_smul]
  exact k
end hom
variable {c : Cy} {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem lvl_cancel {u u' u₁ u₂ : NaiveModuliObject₃ c.i c.κ} {a₁ a₂ s h} {s' : Hom u₂.X u'.X} {M : ℕ} (hM : M = c.L.l ^ (2 * 1))
    (h1 : Lvl c.L.l u u₁ a₁) (h2 : Lvl c.L.l u₁ u₂ a₂) (h3 : Lvl c.L.l u' u₂ s) (hs : Hom.comp s' s = M • Hom.id u'.X)
    (e : Hom.comp s h = Hom.comp a₂ a₁) : Lvl c.L.l u u' h := by
  have cop : ∀ {N : ℕ}, ¬ c.L.l ∣ N → Nat.Coprime M N := fun hN => by
    rw [hM]; exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd c.L.prime).2 hN)
  exact ⟨fun j => cancel_pt (cop c.hn) hs e (h1.1 j) (h2.1 j) (h3.1 j) (u.u.P_torsion j) (u'.u.P_torsion j),
    fun r => cancel_pt (cop c.hm) hs e (h1.2 r) (h2.2 r) (h3.2 r) (u.Q_tors r) (u'.Q_tors r)⟩
theorem lvl_two {u u₁ u₂ u₃ u₄ : NaiveModuliObject₃ c.i c.κ} {a s₁ s₂ b} {θ : Hom u₂.X u₄.X} (h1 : Lvl c.L.l u u₁ a) (h2 : Lvl c.L.l u₁ u₂ s₁)
    (h3 : Lvl c.L.l u u₃ s₂) (h4 : Lvl c.L.l u₃ u₄ b) (e : Hom.comp θ (Hom.comp s₁ a) = Hom.comp b s₂) :
    Lvl (c.L.l ^ 2) u₂ u₄ (c.L.l ^ 2 • θ) :=
  ⟨fun j => two_pt e (h1.1 j) (h2.1 j) (h3.1 j) (h4.1 j), fun r => two_pt e (h1.2 r) (h2.2 r) (h3.2 r) (h4.2 r)⟩
section ob
variable {X Y : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g}
theorem at_q (hk : LocalIsogenyCalculus₂) {r : ℕ} {a b} {f : Hom X.X Y.X} (h : c.L.AtW w r a b f) : IsLinearWithQuasiInverse f :=
  ((hk.atPlace₃ _ _ c.L _ _ w X Y Y a b b).2 r f h).1
theorem ssp_iff_of_frobenius_isogeny (hk : LocalIsogenyCalculus₂) (hn : NilCalc) (hr : RkCalc) {a b} {f : Hom X.X Y.X} (h : c.L.IsFrobeniusType₂ w a b f) (rk : c.L.HasHeightFourDimensionTwo X) :
    c.L.SSp w X ↔ c.L.SSp w Y := by
  obtain ⟨X', ⟨τ⟩⟩ := (hk.tw _ _ c.L _ c.κ (lz c)).1 1 X
  obtain ⟨d⟩ := (lieEx_holds _ _ X'.X).1
  have T := (hk.tw _ _ c.L _ c.κ (lz c)).2.2 1 X X' τ
  have tw := (((hn _ _ c.L _ _ (lz c) w X rk).2.1 X' τ d).2.2.1)
  have rk' : c.L.HasHeightFourDimensionTwo X' := ((hr _ _ c.L _ _ (lz c) X).2 rk).1 X' τ.F T.1
  obtain ⟨⟨b', ρ', hb', e'⟩, ⟨b₁, ρ, hb₁, e⟩⟩ := h.2 X' τ
  have D := hk.dv _ _ c.L c.D.g c.κ
  have hqf : IsLinearWithQuasiInverse f := at_q hk h.1.toAtW
  have q₁ : IsLinearWithQuasiInverse (Hom.comp ρ τ.F) := by
    rw [← e]
    exact D.2.2.1 X X Y _ f (D.2.1 X b₁ ((D.1 w).2.2.2.2.1 b₁ hb₁)) hqf
  have qρ : IsLinearWithQuasiInverse ρ := ((D.2.2.2.2.1 X X' Y τ.F ρ ρ T.1).2.2.1 q₁)
  have hd : c.L.DividesAtPlace₂ w ρ (Hom.id X'.X) := by
    refine ⟨b' * b₁, ρ', (D.1 w).2.2.1 b' b₁ hb' hb₁, ?_⟩
    refine ((D.2.2.2.2.1 X X' X' τ.F _ _ T.1).1 ?_)
    have k : End.h (X.i (b' * b₁)) = Hom.comp (End.h (X.i b')) (End.h (X.i b₁)) := by rw [map_mul]; rfl
    rw [Hom.id_comp, ← T.1.1 (b' * b₁), k, ← Hom.comp_assoc, e', Hom.comp_assoc, e, Hom.comp_assoc]
  exact tw.trans (((hn _ _ c.L _ _ (lz c) w X' rk').2.2.2.2.2.1 Y ρ qρ).2.2 hd)
end ob
end DerivedPatching.FrobeniusClosedPointReduction
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace DerivedPatching.FrobeniusClosedPointReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence _root_.UnitaryShimuraModels.HeckeRelationCalculus
variable {c : Cy} {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
section ob
variable {X Y Y₁ Y₂ X₃ Y₄ : AbelianSchemeWithAction₂ c.D.O c.κ c.D.g}
theorem superspecial_iff_of_type_four_isogeny (hk : LocalIsogenyCalculus₂) (hn : NilCalc) {a b} {s : Hom X.X Y.X} (h : c.L.IsHeckeTypeIsogeny w 4 a b s) (rk : c.L.HasHeightFourDimensionTwo X) :
    c.L.SSp w X ↔ c.L.SSp w Y := by
  have q := at_q hk h.toAtW
  have d := ((hk.dg _ _ c.L c.D.g c.κ w X Y Y s q).2.2.2.2.1).1 h.dg
  exact ((hn _ _ c.L _ _ (lz c) w X rk).2.2.2.2.2.1 Y s q).2.2 d
theorem eqv_sq (hk : LocalIsogenyCalculus₂) {c₀ c₁ c₂ c₃ c₄} {a : Hom X.X Y₁.X} {s₁ : Hom Y₁.X Y₂.X} {s₂ : Hom X.X X₃.X} {b : Hom X₃.X Y₄.X}
    (ha : c.L.IsFrobeniusType₂ w c₀ c₁ a) (h₁ : c.L.IsHeckeTypeIsogeny w 4 c₁ c₂ s₁) (h₂ : c.L.IsHeckeTypeIsogeny w 4 c₀ c₃ s₂) (hb : c.L.IsFrobeniusType₂ w c₃ c₄ b) :
    c.L.Eqv w (Hom.comp s₁ a) (Hom.comp b s₂) := by
  have tw := hk.tw _ _ c.L c.D.g c.κ (lz c)
  obtain ⟨X', ⟨τ⟩⟩ := tw.1 1 X
  obtain ⟨X₃', ⟨τ₃⟩⟩ := tw.1 1 X₃
  have T := tw.2.2 1 X X' τ
  have T₃ := tw.2.2 1 X₃ X₃' τ₃
  have D := hk.dv _ _ c.L c.D.g c.κ
  have qa := at_q hk ha.1.toAtW
  have qb := at_q hk hb.1.toAtW
  have q₁ := at_q hk h₁.toAtW
  have q₂ := at_q hk h₂.toAtW
  obtain ⟨s', hs'⟩ := (T.2.2.2.2.2.2.2 X₃ X₃' τ₃).1 s₂
  have sq := ((T.2.2.2.2.2.2.2 X₃ X₃' τ₃).2.2 s₂ s' hs').1
  have d₁ : c.L.DividesAtPlace₂ w s₁ (Hom.id Y₁.X) := ((hk.dg _ _ c.L c.D.g c.κ w Y₁ Y₂ Y₂ s₁ q₁).2.2.2.2.1).1 h₁.dg
  have v1 : c.L.DividesAtPlace₂ w (Hom.comp s₁ a) a := by
    have := ((D.2.2.2.2.2 w Y₁ Y₂ Y₁ s₁ (Hom.id _) q₁ (oLinear_id _)).2.1 X a qa).2 d₁
    rwa [Hom.id_comp] at this
  have v3 : c.L.DividesAtPlace₂ w τ.F (Hom.comp s' τ.F) := ⟨1, s', (D.1 w).1, by rw [map_one]; exact Hom.comp_id _⟩
  have v5 : c.L.DividesAtPlace₂ w (Hom.comp s' τ.F) (Hom.comp b s₂) := by
    rw [← sq]
    exact ((D.2.2.2.2.2 w X₃ X₃' Y₄ τ₃.F b T₃.1 hb.1.lin).2.1 X s₂ q₂).2 (hb.2 X₃' τ₃).2
  have v := AbelianSchemeProduct.dividesAt_trans_of_calculus hk.dv (AbelianSchemeProduct.dividesAt_trans_of_calculus hk.dv (AbelianSchemeProduct.dividesAt_trans_of_calculus hk.dv v1 (ha.2 X' τ).1) v3) v5
  have g₁ := (hk.dg _ _ c.L c.D.g c.κ w X Y₁ Y₂ a qa).2.2.1 s₁ _ _ q₁ ha.1.dg h₁.dg
  have g₂ := (hk.dg _ _ c.L c.D.g c.κ w X X₃ Y₄ s₂ q₂).2.2.1 b _ _ qb h₂.dg hb.1.dg
  have q₃ := D.2.2.1 X Y₁ Y₂ a s₁ qa q₁
  have q₄ := D.2.2.1 X X₃ Y₄ s₂ b q₂ qb
  exact ⟨v, ((hk.dg _ _ c.L c.D.g c.κ w X Y₂ Y₄ _ q₃).2.2.2.1 _ _ _ q₄ g₁ g₂ v).2 rfl⟩
end ob
theorem at_F (G : LocalCorrespondenceData c w v) (x : c.A.Pts) {u u'} (hu : c.AtK x u) (hu' : c.AtK (x.map G.Φ.F G.Φ.ov) u') :
    ∃ φ, FTy c.toCx w u u' φ ∧ Lvl c.L.l u u' φ := by
  have e2 : (x.1 ≫ G.Φ.sF) ≫ (G.J 2 (by omega) (by omega)).c₂ = x.1 ≫ c.ia := by rw [Category.assoc, G.Φ.s₂]
  have e1 : (x.1 ≫ G.Φ.sF) ≫ (G.J 2 (by omega) (by omega)).c₁ = (x.map G.Φ.F G.Φ.ov).1 ≫ c.ia := by
    rw [Category.assoc, G.Φ.s₁]; exact (Category.assoc _ _ _).symm
  obtain ⟨φ, h⟩ := (G.J 2 (by omega) (by omega)).ex c.sκ (x.1 ≫ G.Φ.sF) u u' (by rw [e2]; exact hu) (by rw [e1]; exact hu')
  exact ⟨φ, G.Φ.ft c.κ x.1 u u' φ h, ((G.J 2 (by omega) (by omega)).typ h).2⟩
theorem at_S (hA : ClosedPointLiftsAndCounts) (G : LocalCorrespondenceData c w v) (x : c.A.Pts) {u u'} (hu : c.AtK x u) (hu' : c.AtK (x.map G.S.hom G.S_over₂) u') :
    ∃ s, TyL c.L w 4 u u' s := by
  obtain ⟨z, φ, -, h⟩ := (((hA c w E v G.toGD₀).2.2.2 4 (by omega) le_rfl).2.2.2 _ x u u' hu hu').1 ((G.S_rel _ x).2 rfl)
  exact ⟨φ, h⟩
theorem heckeTwo_rel_frobenius (hc : HeckeCorrIntegralPoints) (G : LocalCorrespondenceData c w v) (x : c.A.Pts) : (G.T 2).Rel (x.map G.Φ.F G.Φ.ov) x :=
  (rel_iff hc G.toGD₀ 2 (by omega) (by omega) _ _).2 ⟨x.1 ≫ G.Φ.sF,
    by rw [Category.assoc, G.Φ.s₁]; exact (Category.assoc _ _ _).symm, by rw [Category.assoc, G.Φ.s₂]⟩
theorem reduction_act_frobeniusLattice (hs : ReductionSystemSubspaces₂) (he : RSysEq) (hl : HeckeTypeLattices) (hm : StrMem) (hA : ClosedPointLiftsAndCounts) (G : LocalCorrespondenceData c w v) (p : G.R.P) (δ : LocalGL4 v)
    (hp : (G.R.pt p).red.pt ∉ c.clo (c.NonordinaryStratum w)) (hδ : IsFLat (G.R.sys.W₁ p) 1 δ) :
    (G.R.pt (G.R.act p δ)).red = (G.R.pt p).red.map G.Φ.F G.Φ.ov := by
  have ho : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u p)) := by
    by_contra h
    exact hp (((hm c w).2.2.2 _ _ (G.R.holds_at_field p)).2.2.1.2 h)
  obtain ⟨z, φ, h1, h2, h3, h4⟩ := ord_pt hs he hl hA G.toGD₀ p δ ho hδ
  have e := G.Φ.uniq c.κ (G.R.pt p).red.1 z _ _ φ h1 h2 h3
  refine pts_inj ?_
  rw [← h4, e, Category.assoc, G.Φ.s₁]
  exact (Category.assoc _ _ _).symm
theorem exists_isPhi_of_frobenius_sq (hft : FrobeniusAtPlaceCalculus) (hm : StrMem) (hA : ClosedPointLiftsAndCounts) (G : LocalCorrespondenceData c w v) (y y' : c.A.Pts) (u u') (e : y'.1 = y.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv)
    (hu : c.AtK y u) (hu' : c.AtK y' u') : ∃ h, c.L.IsPhi w (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') h ∧ Lvl c.L.l u u' h := by
  have pol : ∀ {x : c.A.Pts} {u}, c.AtK x u → IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t := fun h => ((hm c w).2.2.2 _ _ h).1
  obtain ⟨u₁, h₁⟩ := (hm c w).1 (y.map G.Φ.F G.Φ.ov)
  obtain ⟨u₂, h₂⟩ := (hm c w).1 ((y.map G.Φ.F G.Φ.ov).map G.Φ.F G.Φ.ov)
  have e₂ : (y.map G.Φ.F G.Φ.ov).map G.Φ.F G.Φ.ov = y'.map G.S.hom G.S_over₂ := Subtype.ext (by
    show (y.1 ≫ G.Φ.F) ≫ G.Φ.F = y'.1 ≫ G.S.hom
    rw [e]; simp)
  obtain ⟨a₁, f₁, l₁⟩ := at_F G y hu h₁
  obtain ⟨a₂, f₂, l₂⟩ := at_F G _ h₁ h₂
  obtain ⟨s, hs, ls⟩ := at_S hA G y' hu' (e₂ ▸ h₂)
  obtain ⟨h, hp, hc⟩ := (hft _ _ c.L _ c.κ (lz c) w c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction u₁) (underlyingSchemeWithAction u₂) (pcl u) (pcl u₁) (pcl u₂) c.ht (pol hu)
    (pol h₁) (pol h₂)).2.2.2 inferInstance (underlyingSchemeWithAction u') (pcl u') a₁ a₂ s (pol hu') f₁ f₂ hs
  obtain ⟨s', hs'⟩ := hs.qi
  exact ⟨h, hp, lvl_cancel rfl l₁ l₂ ls hs' hc⟩
theorem frobenius_sq_eq_central_on_closure (hft : FrobeniusAtPlaceCalculus) (hff : FrobeniusAtPlaceRecognition) (ho : ObjAt) (hm : StrMem) (hA : ClosedPointLiftsAndCounts) (G : LocalCorrespondenceData c w v) (x : c.A.Pts)
    (hx : x.pt ∈ c.clo (c.PS w)) : x.1 ≫ G.Φ.F ≫ G.Φ.F = x.1 ≫ G.S.hom := by
  have hi : G.S.inv ≫ c.A.fs = c.A.fs := by rw [Iso.inv_comp_eq, G.S_over₂]
  let y' : c.A.Pts := ((x.map G.Φ.F G.Φ.ov).map G.Φ.F G.Φ.ov).map G.S.inv hi
  have e : y'.1 = x.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv := by simp [y', SmoothAmbientOverTrait.Pts.map]
  obtain ⟨u, hu⟩ := (hm c w).1 x
  obtain ⟨u', hu'⟩ := (hm c w).1 y'
  obtain ⟨h, hp, hl⟩ := exists_isPhi_of_frobenius_sq hft hm hA G x y' u u' e hu hu'
  have m := (hm c w).2.2.2 x u hu
  obtain ⟨θ, i, l, mu, eθ⟩ := (hff _ _ c.L _ c.κ (lz c) w c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') (pcl u) (pcl u') c.ht m.2.1 m.1
    ((hm c w).2.2.2 _ _ hu').1).2.2.1 h hp (m.2.2.2.2.1.1 hx)
  have e' : c.L.l ^ 1 • θ = h := by rw [← eθ, Hom.comp_nsmul_id]
  have hlv : Lvl (c.L.l ^ 1) u u' (c.L.l ^ 1 • θ) := by rw [e', pow_one]; exact hl
  have k := ((ho c.toCx).2.2.2.2.1 c.κ c.sκ _ _ u u' θ 1 hu hu' i l mu hlv).1
  have k' : x.1 = x.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv := (congrArg (fun q : c.A.Pts => q.1) (pts_inj (x := x) (y := y') k)).trans e
  calc x.1 ≫ G.Φ.F ≫ G.Φ.F = (x.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv) ≫ G.S.hom := by simp
    _ = x.1 ≫ G.S.hom := by rw [← k']
theorem mem_closure_iff_frobenius_and_central (hk : LocalIsogenyCalculus₂) (hn : NilCalc) (hr : RkCalc) (hm : StrMem) (hA : ClosedPointLiftsAndCounts) (G : LocalCorrespondenceData c w v) (x : c.A.Pts) :
    (x.pt ∈ c.clo (c.PS w) ↔ (x.map G.Φ.F G.Φ.ov).pt ∈ c.clo (c.PS w)) ∧
    (x.pt ∈ c.clo (c.PS w) ↔ (x.map G.S.hom G.S_over₂).pt ∈ c.clo (c.PS w)) := by
  obtain ⟨u, hu⟩ := (hm c w).1 x
  obtain ⟨u₁, h₁⟩ := (hm c w).1 (x.map G.Φ.F G.Φ.ov)
  obtain ⟨u₂, h₂⟩ := (hm c w).1 (x.map G.S.hom G.S_over₂)
  have m := (hm c w).2.2.2 x u hu
  have m₁ := (hm c w).2.2.2 _ u₁ h₁
  have m₂ := (hm c w).2.2.2 _ u₂ h₂
  obtain ⟨a, fa, -⟩ := at_F G x hu h₁
  obtain ⟨s, hs, -⟩ := at_S hA G x hu h₂
  exact ⟨m.2.2.2.2.1.trans ((ssp_iff_of_frobenius_isogeny hk hn hr fa m.2.1).trans m₁.2.2.2.2.1.symm),
    m.2.2.2.2.1.trans ((superspecial_iff_of_type_four_isogeny hk hn hs m.2.1).trans m₂.2.2.2.2.1.symm)⟩
theorem frobenius_comm_central (hk : LocalIsogenyCalculus₂) (ho : ObjAt) (hm : StrMem) (hA : ClosedPointLiftsAndCounts) (G : LocalCorrespondenceData c w v) (x : c.A.Pts) :
    x.1 ≫ G.Φ.F ≫ G.S.hom = x.1 ≫ G.S.hom ≫ G.Φ.F := by
  have pol : ∀ {x : c.A.Pts} {u}, c.AtK x u → IsPol (underlyingSchemeWithAction u) (pcl u) c.i.t := fun h => ((hm c w).2.2.2 _ _ h).1
  obtain ⟨u, hu⟩ := (hm c w).1 x
  obtain ⟨u₁, h₁⟩ := (hm c w).1 (x.map G.Φ.F G.Φ.ov)
  obtain ⟨u₂, h₂⟩ := (hm c w).1 ((x.map G.Φ.F G.Φ.ov).map G.S.hom G.S_over₂)
  obtain ⟨u₃, h₃⟩ := (hm c w).1 (x.map G.S.hom G.S_over₂)
  obtain ⟨u₄, h₄⟩ := (hm c w).1 ((x.map G.S.hom G.S_over₂).map G.Φ.F G.Φ.ov)
  obtain ⟨a, fa, la⟩ := at_F G x hu h₁
  obtain ⟨b, fb, lb⟩ := at_F G _ h₃ h₄
  obtain ⟨s₁, t₁, l₁⟩ := at_S hA G _ h₁ h₂
  obtain ⟨s₂, t₂, l₂⟩ := at_S hA G _ hu h₃
  have eq := eqv_sq hk fa t₁ t₂ fb
  have a₁ := ((hk.atPlace₃ _ _ c.L _ c.κ w (underlyingSchemeWithAction u) (underlyingSchemeWithAction u₁) (underlyingSchemeWithAction u₂) (pcl u) (pcl u₁) (pcl u₂)).2 1 a fa.1.toAtW).2.2.2.1 1 s₁ t₁.toAtW
  have a₂ := ((hk.atPlace₃ _ _ c.L _ c.κ w (underlyingSchemeWithAction u) (underlyingSchemeWithAction u₃) (underlyingSchemeWithAction u₄) (pcl u) (pcl u₃) (pcl u₄)).2 1 s₂ t₂.toAtW).2.2.2.1 1 b fb.1.toAtW
  obtain ⟨θ, i, l, mu, e⟩ := (hk.fw _ _ c.L _ c.κ w (1 + 1) c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction u₂) (underlyingSchemeWithAction u₄) (pcl u) (pcl u₂) (pcl u₄) _ _ c.ht
    (pol h₂) (pol h₄)).2 a₁ a₂ (Or.inl eq)
  have k := ((ho c.toCx).2.2.2.2.1 c.κ c.sκ _ _ u₂ u₄ θ 2 h₂ h₄ i l mu (lvl_two la l₁ l₂ lb e)).1
  have k' := congrArg (fun q : c.A.Pts => q.1) (pts_inj k)
  simpa [SmoothAmbientOverTrait.Pts.map] using k'
theorem ext_pts (f g : c.A.Xs ⟶ c.A.Xs) (hf : f ≫ c.A.fs = c.A.fs) (hg : g ≫ c.A.fs = c.A.fs)
    (h : ∀ x : c.A.Pts, x.1 ≫ f = x.1 ≫ g) : f = g := by
  have := SpecialFibreSmooth.smooth_fs c.A
  have := SpecialFibreSmooth.locallyOfFiniteType_specialFibre c.A
  have := SpecialFibreSmooth.sep_fs c.A
  have : IsReduced c.A.Xs := red_smooth c.A.fs (SmoothOfRelativeDimension.smooth c.D.g c.A.fs)
  exact congrArg (fun q => q.1) (SchemeHomOver.ext_of_forall_point_of_isReduced_of_isAlgClosed c.κ (gX := c.A.fs) (gY := c.A.fs)
    ⟨f, hf⟩ ⟨g, hg⟩ fun x => h ⟨x.1, x.2⟩)
end DerivedPatching.FrobeniusClosedPointReduction
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open DerivedPatching.FrobeniusClosedPointReduction _root_.UnitaryShimuraModels.AbS
theorem frobeniusCentralElementExist_of (hs : ReductionSystemSubspaces₂) (he : RSysEq) (hl : HeckeTypeLattices) (hA : ClosedPointLiftsAndCounts) (hf : FEx) (hc : HeckeCorrIntegralPoints) (h4 : HeckeCorrTopLegsIso) : FrobeniusCentralElementExist := by
  intro c w E _ _ v G hd
  have hsub : (c.NonordinaryStratum w)ᶜ ⊆ {x : RationalPointOver c.A.fs | ∃ z u u' φ, (G.J 2 (by omega) (by omega)).Rep c.sκ z u u' φ ∧ FTy c.toCx w u u' φ ∧
      z ≫ (G.J 2 (by omega) (by omega)).c₂ = x.1 ≫ c.ia} := by
    intro x hx
    obtain ⟨p, rfl⟩ := (hA c w E v G).2.2.1 x
    have ho : c.L.IsOrdinaryAt₂ w (underlyingSchemeWithAction (G.R.u p)) := by
      by_contra h
      exact hx ⟨_, G.R.holds_at_field p, h⟩
    have hW := (hs _ _ c.L _ c.κ E v w _ G.R.sys (lz c) G.lw.deg c.ht p).2.2.2.2.1 ho
    obtain ⟨δ, hδ⟩ := ((hl E v _ G.lw.deg).2.2 _ hW.2).2.1
    obtain ⟨z, φ, h1, h2, h3, -⟩ := ord_pt hs he hl hA G p δ ho hδ
    exact ⟨z, _, _, φ, h1, h2, h3⟩
  obtain ⟨Φ⟩ := hf c w (G.J 2 (by omega) (by omega)) (hd.mono (Set.image_mono hsub))
  obtain ⟨S, h, hS⟩ := ex_S hc h4 G
  exact ⟨{ toGD₀ := G, Φ := Φ, S := S, S_over₂ := h, S_rel := hS }, rfl⟩
theorem frobeniusGeometry_of_recognition (hk : LocalIsogenyCalculus₂) (hn : NilCalc) (hr : RkCalc) (hft : FrobeniusAtPlaceCalculus) (hff : FrobeniusAtPlaceRecognition) (hs : ReductionSystemSubspaces₂) (he : RSysEq) (hl : HeckeTypeLattices)
    (ho : ObjAt) (hm : StrMem) (hA : ClosedPointLiftsAndCounts) (hc : HeckeCorrIntegralPoints) : CorrespondenceClosedPointProperties := fun c w _ _ _ _ G =>
  ⟨heckeTwo_rel_frobenius hc G, reduction_act_frobeniusLattice hs he hl hm hA G, frobenius_sq_eq_central_on_closure hft hff ho hm hA G, exists_isPhi_of_frobenius_sq hft hm hA G, mem_closure_iff_frobenius_and_central hk hn hr hm hA G,
    ext_pts _ _ (by simp [G.S_over₂, G.Φ.ov]) (by simp [G.S_over₂, G.Φ.ov]) fun x => by simpa using frobenius_comm_central hk ho hm hA G x⟩
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
