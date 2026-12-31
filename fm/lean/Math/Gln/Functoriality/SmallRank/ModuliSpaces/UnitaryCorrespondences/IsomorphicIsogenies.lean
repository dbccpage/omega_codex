import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusFinite
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace IsomorphicIsogenyLines
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
section iso
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ]
theorem linear_of_comp_eq_prime_smul [IsAlgClosed κ] (k : LocalIsogenyCalculus₂) {w : W} {X Y : AbelianSchemeWithAction₂ O κ g} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c₁ : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f f₀ : Hom X.X Y.X} {b : O} (hf : L.IsHeckeTypeIsogeny w 1 c₀ c₁ f) (hb : L.IsUnitAtPlace₂ (L.c w) b)
    (e : Hom.comp f (End.h (X.i b)) = L.l • f₀) : IsOrderLinearHom X.i Y.i f₀ := by
  have dv := k.dv O W L g κ
  have at1 := k.atPlace₃ O W L g κ w X Y Y c₀ c₁ c₁
  have at0 := k.atPlace₃ O W L g κ w X X Y c₀ c₀ c₁
  have q1 : IsLinearWithQuasiInverse (X := X) (Y := X) (L.mul X 1) := ((at0.2 1 _ (at0.1 1))).1
  have q2 : IsLinearWithQuasiInverse (X := X) (Y := Y) f := (at1.2 1 f hf.toAtW).1
  have hne : b ≠ 0 := ((dv.1 (L.c w)).2.2.2.2.1 b hb)
  have q3 : IsLinearWithQuasiInverse (X := X) (Y := X) (End.h (X.i b)) := dv.2.1 X b hne
  have q4 := dv.2.2.1 X X Y _ _ q3 q2
  have e2 : Hom.comp f₀ (L.mul X 1) = Hom.comp f (End.h (X.i b)) := by
    rw [e, Hom.comp_nsmul_id, pow_one]
  exact ((dv.2.2.2.2.1 X X Y (L.mul X 1) f₀ f₀ q1).2.1 (e2 ▸ q4.1))
theorem isLine_iso [IsAlgClosed κ] (k : LocalIsogenyCalculus₂) (hl : (L.l : κ) = 0) {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O κ g} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X.X.A}
    {c₁ : _root_.UnitaryShimuraModels.Cl.Pic Y₁.X.A} {c₂ : _root_.UnitaryShimuraModels.Cl.Pic Y₂.X.A} (d : X.X.Lie) {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    {ℓ : Submodule κ d.V} (hf : L.IsHeckeTypeIsogeny w 1 c₀ c₁ f₁) (hI : IsoBy c₁ c₂ f₁ f₂) (h : L.IsLine w d f₁ ℓ) :
    L.IsLine w d f₂ ℓ := by
  obtain ⟨θ, hi, hθ, -, rfl⟩ := hI
  obtain ⟨b, f₀, hb, e, rfl⟩ := h
  have l0 := linear_of_comp_eq_prime_smul L k hf hb e
  have l1 : IsOrderLinearHom X.i Y₂.i (Hom.comp θ f₀) := fun a => by
    have h1 := hθ a
    have h2 := l0 a
    apply Hom.ext'
    have h1' := congrArg Hom.m h1
    have h2' := congrArg Hom.m h2
    simp only [Hom.comp_m] at h1' h2' ⊢
    rw [← Category.assoc, h2', Category.assoc, h1', Category.assoc]
  obtain ⟨X', ⟨τ⟩⟩ := (k.tw O W L g κ hl).1 1 X
  have D := k.dz O W L g κ hl (L.c w) X X' τ d
  refine ⟨b, Hom.comp θ f₀, hb, ?_, ?_⟩
  · have := congrArg (Hom.comp θ) e
    rw [Hom.comp_nsmul] at this
    exact this
  · have hK : L.KernelAtPlace₂ (L.c w) (Hom.comp θ f₀) = L.KernelAtPlace₂ (L.c w) f₀ := by
      funext T _ _ x
      apply propext
      simp only [SplitPlaceIdempotents₂.KernelAtPlace₂, Hom.comp_app]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨_root_.UnitaryShimuraModels.Lvc.app_inj θ _ (by rw [h1, map_zero]), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h1, map_zero], h2⟩
    ext v
    rw [(D.2.1 Y₁ f₀ l0).1 v, (D.2.1 Y₂ _ l1).1 v, hK]
end iso
section rep
variable {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T}
omit [IsNoetherianRing T] in
theorem specMap_ringHom_id₇ : spm (RingHom.id T) = 𝟙 _ := by simp
omit [IsNoetherianRing T] in
theorem at_id {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (h : c.At s x u) : c.At ((RingHom.id T).comp s) (spm (RingHom.id T) ≫ x) u := by
  rw [specMap_ringHom_id₇, Category.id_comp, RingHom.id_comp]; exact h
theorem baseChange_id_self_of_at (ho : ObjAt) {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (h : c.At s x u) : IsBaseChangeUpToBundles (RingHom.id T) u u (𝟙 _) := by
  have hi : IsIso (Hom.m (Hom.id u.X)) := inferInstanceAs (IsIso (𝟙 _))
  have := ((ho c).2.2.2.2.1 T s x x u u (Hom.id _) 0 h h hi (fun b => Hom.ext' (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp))
    (fun _ _ a b => by simp [Hom.app_id]) (by refine ⟨fun j => ?_, fun r => ?_⟩ <;> rw [pow_zero, one_smul, one_smul] <;> exact Subtype.ext (Category.comp_id _))).2
  exact this
theorem rep_iso (ho : ObjAt) (bh : _root_.UnitaryShimuraModels.HomBaseChange) {z : Sp T ⟶ J.C} {u u₁ u₂ : NaiveModuliObject₃ c.i T} {φ₁ : Hom u.X u₁.X} {φ₂ : Hom u.X u₂.X}
    (h₁ : J.Rep s z u u₁ φ₁) (h₂ : J.Rep s z u u₂ φ₂) : IsoBy (X := underlyingSchemeWithAction u) (Y₁ := underlyingSchemeWithAction u₁) (Y₂ := underlyingSchemeWithAction u₂) (pcl u₁) (pcl u₂) φ₁ φ₂ := by
  obtain ⟨g, hg⟩ := ((ho c).2.2.1 T T s (RingHom.id T) _ u₂ u₁ (J.at₁ h₂)).1 (at_id (J.at₁ h₁))
  obtain ⟨θ, rfl, hi, hθ, hm, -⟩ := (ho c).2.2.2.2.2.1 T u₂ u₁ s g hg
  have n0 := baseChange_id_self_of_at ho (J.at₂ h₁)
  obtain ⟨b, hb⟩ := bh T T (RingHom.id T) _ _ u.X u.X (𝟙 _) u₂.X u₁.X (Hom.m θ) n0.1 hg.1
  have r := J.bc (RingHom.id T) u u₁ (b φ₂) (𝟙 _) (Hom.m θ) h₂ n0 hg (hb φ₂).1
  rw [specMap_ringHom_id₇, Category.id_comp, RingHom.id_comp] at r
  have e := (J.eq_iff r h₁).1 rfl
  refine ⟨θ, hi, hθ, hm, Hom.ext' ?_⟩
  rw [← e, Hom.comp_m, (hb φ₂).1, Category.id_comp]
theorem rep_eq (ho : ObjAt) {z z' : Sp T ⟶ J.C} {u u₁ u₂ : NaiveModuliObject₃ c.i T} {φ₁ : Hom u.X u₁.X} {φ₂ : Hom u.X u₂.X} (θ : Hom u₁.X u₂.X)
    (h₁ : J.Rep s z u u₁ φ₁) (h₂ : J.Rep s z' u u₂ φ₂) (hi : IsIso (Hom.m θ)) (hθ : IsOrderLinearHom u₁.ι u₂.ι θ) (hm : Mult (pcl u₁) (pcl u₂) θ 1)
    (hc : Hom.comp θ φ₁ = φ₂) (m : ℕ) (hv : Lvl (c.L.l ^ m) u₁ u₂ (c.L.l ^ m • θ)) : z = z' := by
  obtain ⟨-, hg⟩ := (ho c).2.2.2.2.1 T s _ _ u₁ u₂ θ m (J.at₁ h₁) (J.at₁ h₂) hi hθ hm hv
  have r := J.bc (RingHom.id T) u u₁ φ₁ (𝟙 _) (Hom.m θ) h₂ (baseChange_id_self_of_at ho (J.at₂ h₁)) hg
    (by rw [Category.id_comp, ← hc, Hom.comp_m])
  rw [specMap_ringHom_id₇, Category.id_comp, RingHom.id_comp] at r
  exact (J.eq_iff h₁ r).2 rfl
end rep
section lvl
variable {R : Type} [CommRing R] {g : ℕ} {X Y Z V : AbS R g} {S : SmallScheme₄} {t : S ⟶ Sp R}
theorem pt_one {n : ℕ} {θ : Hom Y Z} {f₁ : Hom X Y} {f₂ : Hom X Z} {a : X.Pt t} {b : Y.Pt t} {e : Z.Pt t}
    (hc : Hom.comp θ f₁ = f₂) (h₁ : Hom.app f₁ t a = n • b) (h₂ : Hom.app f₂ t a = n • e) :
    Hom.app (n ^ 1 • θ) t b = n ^ 1 • e := by
  rw [Hom.app_nsmul, pow_one, ← map_nsmul, ← h₁, ← Hom.comp_app, hc, h₂]
theorem pt_two {n : ℕ} {θ : Hom Y Z} {f₁ : Hom X Y} {f₃ : Hom X Z} {f : Hom X V} {h : Hom V Z} {a : X.Pt t} {b : Y.Pt t} {e : Z.Pt t}
    {e' : V.Pt t} (hc : Hom.comp θ f₁ = f₃) (h₃ : n • f₃ = Hom.comp h f) (h₁ : Hom.app f₁ t a = n • b) (h₂ : Hom.app f t a = n • e')
    (h₄ : Hom.app h t e' = n • e) : Hom.app (n ^ 2 • θ) t b = n ^ 2 • e := by
  rw [Hom.app_nsmul, pow_two, mul_smul, ← map_nsmul, ← h₁, ← Hom.comp_app, hc, ← Hom.app_nsmul, h₃, Hom.comp_app, h₂, map_nsmul, h₄,
    mul_smul]
end lvl
theorem lvl_one {c : Cx} {T : Type} [CommRing T] {u u₁ u₂ : NaiveModuliObject₃ c.i T} {φ₁ : Hom u.X u₁.X} {φ₂ : Hom u.X u₂.X} {θ : Hom u₁.X u₂.X}
    (hc : Hom.comp θ φ₁ = φ₂) (h₁ : Lvl c.L.l u u₁ φ₁) (h₂ : Lvl c.L.l u u₂ φ₂) : Lvl (c.L.l ^ 1) u₁ u₂ (c.L.l ^ 1 • θ) :=
  ⟨fun j => pt_one hc (h₁.1 j) (h₂.1 j), fun s => pt_one hc (h₁.2 s) (h₂.2 s)⟩
theorem lvl_two {c : Cx} {T : Type} [CommRing T] {u u₁ u₂ u₃ : NaiveModuliObject₃ c.i T} {φ₁ : Hom u.X u₁.X} {φ₃ : Hom u.X u₂.X} {φ : Hom u.X u₃.X}
    {h : Hom u₃.X u₂.X} {θ : Hom u₁.X u₂.X} (hc : Hom.comp θ φ₁ = φ₃) (h₃ : c.L.l • φ₃ = Hom.comp h φ) (h₁ : Lvl c.L.l u u₁ φ₁)
    (h₂ : Lvl c.L.l u u₃ φ) (h₄ : Lvl c.L.l u₃ u₂ h) : Lvl (c.L.l ^ 2) u₁ u₂ (c.L.l ^ 2 • θ) :=
  ⟨fun j => pt_two hc h₃ (h₁.1 j) (h₂.1 j) (h₄.1 j), fun s => pt_two hc h₃ (h₁.2 s) (h₂.2 s) (h₄.2 s)⟩
end IsomorphicIsogenyLines
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace IsogenyLineCoordinates
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
open SpecialFibrePullbackSquares IsomorphicIsogenyLines
section lin
variable {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] {b : Fin 2 → V}
theorem span_smul {v v' : Fin 2 → κ} {a : κ} (ha : a ≠ 0) (h : v' = a • v) :
    Submodule.span κ {v' 0 • b 0 + v' 1 • b 1} = Submodule.span κ {v 0 • b 0 + v 1 • b 1} := by
  have : v' 0 • b 0 + v' 1 • b 1 = (Units.mk0 a ha) • (v 0 • b 0 + v 1 • b 1) := by
    subst h; simp [Units.smul_def, smul_add, smul_smul]
  rw [this]; exact Submodule.span_singleton_smul_eq (Units.isUnit _) _
theorem coord {v v' : Fin 2 → κ} (hb : LinearIndependent κ b)
    (h : Submodule.span κ {v 0 • b 0 + v 1 • b 1} = Submodule.span κ {v' 0 • b 0 + v' 1 • b 1}) : ∃ a : κ, v' = a • v := by
  have h1 : v' 0 • b 0 + v' 1 • b 1 ∈ Submodule.span κ {v 0 • b 0 + v 1 • b 1} := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  refine ⟨a, ?_⟩
  have h2 := Fintype.linearIndependent_iff.1 hb (a • v - v') (by
    simp only [Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul]
    rw [smul_add] at ha; rw [sub_add_sub_comm, ha, sub_self])
  funext i
  have := h2 i
  simp only [Pi.sub_apply, Pi.smul_apply] at this ⊢
  exact (sub_eq_zero.1 this).symm
theorem ex_coord {ℓ : Submodule κ V} (h1 : Module.finrank κ ℓ = 1) (h2 : ℓ ≤ Submodule.span κ (Set.range b)) :
    ∃ v : Fin 2 → κ, v ≠ 0 ∧ ℓ = Submodule.span κ {v 0 • b 0 + v 1 • b 1} := by
  obtain ⟨x, hx, hs⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨v, hv⟩ := Submodule.mem_span_range_iff_exists_fun κ |>.1 (h2 x.2)
  rw [Fin.sum_univ_two] at hv
  refine ⟨v, fun h0 => hx (Subtype.ext (by rw [← hv, h0]; simp)), ?_⟩
  rw [hv]
  apply le_antisymm
  · intro y hy
    obtain ⟨a, ha⟩ := hs ⟨y, hy⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨a, congrArg Subtype.val ha⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 x.2
end lin
variable {c : Cy} {w : c.D.I}
structure SuperspecialPointData (c : Cy) (w : c.D.I) (x' : c.A.Pts) (u₀ : NaiveModuliObject₃ c.i c.κ) (d : u₀.X.Lie) (b : Fin 2 → d.V) : Prop where
  at0 : c.AtK x' u₀
  ss : c.L.SSp w (underlyingSchemeWithAction u₀)
  rk : c.L.HasHeightFourDimensionTwo (underlyingSchemeWithAction u₀)
  pol : IsPol (underlyingSchemeWithAction u₀) (pcl u₀) c.i.t
  li : LinearIndependent c.κ b
  sp : Submodule.span c.κ (Set.range b) = c.L.LieAtPlace (c.L.c w) (underlyingSchemeWithAction u₀) d
  fr : ∀ (y z : Tgt (underlyingSchemeWithAction u₀) c.i.t) (h : Hom y.Y.X z.Y.X) (s u : c.κ), c.L.IsHeckeTypeIsogeny w 1 (pcl u₀) y.c y.f → c.L.IsHeckeTypeIsogeny w 1 (pcl u₀) z.c z.f →
    c.L.IsPhi w y.c z.c h → c.L.l • z.f = Hom.comp h y.f → c.L.IsLine w d y.f (Submodule.span c.κ {s • b 0 + u • b 1}) →
    c.L.IsLine w d z.f (Submodule.span c.κ {s ^ c.L.l ^ 2 • b 0 + u ^ c.L.l ^ 2 • b 1})
theorem exists_superspecialPointData (hL : Lines) (hM : StrMem) {x' : c.A.Pts} (hx : x'.pt ∈ c.clo (c.PS w)) : ∃ u₀ d b, SuperspecialPointData c w x' u₀ d b := by
  have := alg_closed c
  obtain ⟨u₀, hu⟩ := (hM c w).1 x'
  obtain ⟨hp, hr, -, -, hs, -⟩ := (hM c w).2.2.2 x' u₀ hu
  have hs := hs.1 hx
  obtain ⟨d⟩ := (_root_.UnitaryShimuraModels.lieEx_holds c.κ c.D.g u₀.X).1
  obtain ⟨b, h1, h2, h3⟩ := (hL c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) d c.ht hr hp hs).2.2
  exact ⟨u₀, d, b, hu, hs, hr, hp, h1, h2, h3⟩
theorem over_pt {j : ℕ} (J : HeckeCorrespondenceScheme₂ c.toCx w j) {x' : c.A.Pts} {z : Sp c.κ ⟶ J.C} (hz : z ≫ J.c₂ = x'.1 ≫ c.ia) :
    (z ≫ J.c₁) ≫ c.S.f = spm c.sκ := by
  rw [Category.assoc, J.ov, ← Category.assoc, hz, Category.assoc, (isPullback_specialFibre₄ c).w, ← Category.assoc, x'.2, Category.id_comp]
variable {x' : c.A.Pts} {u₀ : NaiveModuliObject₃ c.i c.κ} {d : u₀.X.Lie} {b : Fin 2 → d.V} {J : HeckeCorrespondenceScheme₂ c.toCx w 1}
theorem exists_isLine_of_correspondence_point (hK : LocalIsogenyCalculus₂) (hL : Lines) (ho : ObjAt) (hcf : SuperspecialPointData c w x' u₀ d b) (z : Sp c.κ ⟶ J.C) (hz : z ≫ J.c₂ = x'.1 ≫ c.ia) :
    ∃ v : Fin 2 → c.κ, v ≠ 0 ∧ ∀ u' φ, J.Rep c.sκ z u₀ u' φ →
      c.L.IsLine w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u') d φ (Submodule.span c.κ {v 0 • b 0 + v 1 • b 1}) := by
  have := alg_closed c
  obtain ⟨u₁, h₁⟩ := (ho c.toCx).1 c.κ c.sκ (z ≫ J.c₁) (over_pt J hz)
  have h₂ : c.toCx.At c.sκ (z ≫ J.c₂) u₀ := by rw [hz]; exact hcf.at0
  obtain ⟨φ₁, r⟩ := J.ex c.sκ z u₀ u₁ h₂ h₁
  have hp := ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u₁ h₁).2.2
  have ht := (J.typ r).1
  obtain ⟨ℓ, l1, l2, l3, -⟩ := (hL c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) d c.ht hcf.rk hcf.pol hcf.ss).1
    ⟨underlyingSchemeWithAction u₁, pcl u₁, hp, φ₁⟩ ht
  obtain ⟨v, hv, rfl⟩ := ex_coord l2 (hcf.sp ▸ l3)
  exact ⟨v, hv, fun u' φ r' => IsomorphicIsogenyLines.isLine_iso c.L hK (l_zero c) d ht (rep_iso J ho _root_.UnitaryShimuraModels.bcHom_holds r r') l1⟩
abbrev CorrespondenceFibrePoints (J : HeckeCorrespondenceScheme₂ c.toCx w 1) (x' : c.A.Pts) : Type := {z : Sp c.κ ⟶ J.C // z ≫ J.c₂ = x'.1 ≫ c.ia}
structure GivesIsogenyLines (J : HeckeCorrespondenceScheme₂ c.toCx w 1) (d : u₀.X.Lie) (b : Fin 2 → d.V) (ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ) : Prop where
  ne : ∀ z, ln z ≠ 0
  line : ∀ (z : CorrespondenceFibrePoints J x') u' φ, J.Rep c.sκ z.1 u₀ u' φ →
      c.L.IsLine w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u') d φ (Submodule.span c.κ {ln z 0 • b 0 + ln z 1 • b 1})
theorem givesIsogenyLines_ex (hK : LocalIsogenyCalculus₂) (hL : Lines) (ho : ObjAt) (hcf : SuperspecialPointData c w x' u₀ d b) : ∃ ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ, GivesIsogenyLines J d b ln := by
  choose ln h1 h2 using fun z : CorrespondenceFibrePoints J x' => exists_isLine_of_correspondence_point hK hL ho hcf z.1 z.2
  exact ⟨ln, h1, h2⟩
theorem isogenyLine_injective (hL : Lines) (ho : ObjAt) (hcf : SuperspecialPointData c w x' u₀ d b) {ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ} (hn : GivesIsogenyLines J d b ln)
    {z z' : CorrespondenceFibrePoints J x'} {a : c.κ} (h : ln z' = a • ln z) : z = z' := by
  have := alg_closed c
  have ha : a ≠ 0 := fun e => hn.ne z' (by rw [h, e, zero_smul])
  obtain ⟨u₁, h₁⟩ := (ho c.toCx).1 c.κ c.sκ (z.1 ≫ J.c₁) (over_pt J z.2)
  obtain ⟨u₂, h₂⟩ := (ho c.toCx).1 c.κ c.sκ (z'.1 ≫ J.c₁) (over_pt J z'.2)
  have a₁ : c.toCx.At c.sκ (z.1 ≫ J.c₂) u₀ := by rw [z.2]; exact hcf.at0
  have a₂ : c.toCx.At c.sκ (z'.1 ≫ J.c₂) u₀ := by rw [z'.2]; exact hcf.at0
  obtain ⟨φ₁, r₁⟩ := J.ex c.sκ z.1 u₀ u₁ a₁ h₁
  obtain ⟨φ₂, r₂⟩ := J.ex c.sκ z'.1 u₀ u₂ a₂ h₂
  have l₁ := hn.line z u₁ φ₁ r₁
  have l₂ := hn.line z' u₂ φ₂ r₂
  rw [span_smul ha h] at l₂
  obtain ⟨θ, hi, hθ, hm, hc⟩ := (hL c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) d c.ht hcf.rk hcf.pol hcf.ss).2.1
    ⟨underlyingSchemeWithAction u₁, pcl u₁, ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u₁ h₁).2.2, φ₁⟩ ⟨underlyingSchemeWithAction u₂, pcl u₂, ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u₂ h₂).2.2, φ₂⟩
    _ (J.typ r₁).1 (J.typ r₂).1 l₁ l₂
  exact Subtype.ext (rep_eq J ho θ r₁ r₂ hi hθ hm hc 1 (lvl_one hc (J.atPlace₃ r₁).2.1 (J.atPlace₃ r₂).2.1))
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem fr_step (hF : FrobeniusAtPlaceRecognition) (hG : CorrespondenceClosedPointProperties) (ho : ObjAt) (G : LocalCorrespondenceData c w v) (hcf : SuperspecialPointData c w x' u₀ d b) {y y' : c.A.Pts}
    {u u' : NaiveModuliObject₃ c.i c.κ} {φ : Hom u₀.X u.X} (hy : y'.1 = y.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv) (hu : c.AtK y u) (hu' : c.AtK y' u')
    (ht : c.L.IsHeckeTypeIsogeny w 1 (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u) (pcl u₀) (pcl u) φ) {s t : c.κ}
    (hl : c.L.IsLine w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u) d φ (Submodule.span c.κ {s • b 0 + t • b 1})) :
    ∃ h φ₃, c.L.IsPhi w (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') h ∧ Lvl c.L.l u u' h ∧
      c.L.IsHeckeTypeIsogeny w 1 (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u') (pcl u₀) (pcl u') φ₃ ∧ c.L.l • φ₃ = Hom.comp h φ ∧
      c.L.IsLine w (X := underlyingSchemeWithAction u₀) (Y := underlyingSchemeWithAction u') d φ₃ (Submodule.span c.κ {s ^ c.L.l ^ 2 • b 0 + t ^ c.L.l ^ 2 • b 1}) := by
  have := alg_closed c
  have p₁ := ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u hu).2.2
  have p₂ := ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u' hu').2.2
  obtain ⟨h, h1, h2⟩ := (hG c w E v G).2.2.2.1 y y' u u' hy hu hu'
  obtain ⟨φ₃, t₃, e₃⟩ := (hF c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction u) (pcl u₀) (pcl u) c.ht hcf.rk hcf.pol p₁).2.2.2
    (underlyingSchemeWithAction u') (pcl u') φ h p₂ hcf.ss ht h1
  exact ⟨h, φ₃, h1, h2, t₃, e₃, hcf.fr ⟨underlyingSchemeWithAction u, pcl u, p₁, φ⟩ ⟨underlyingSchemeWithAction u', pcl u', p₂, φ₃⟩ h s t ht t₃ h1 e₃ hl⟩
theorem isogenyLine_frobenius_comp (hF : FrobeniusAtPlaceRecognition) (hG : CorrespondenceClosedPointProperties) (hL : Lines) (ho : ObjAt) (hM : StrMem) (G : LocalCorrespondenceData c w v) (hcf : SuperspecialPointData c w x' u₀ d b)
    {ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ} (hn : GivesIsogenyLines J d b ln) {z z' : CorrespondenceFibrePoints J x'} {y y' : c.A.Pts} {a : c.κ} (hz : z.1 ≫ J.c₁ = y.1 ≫ c.ia)
    (hy : y'.1 = y.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv) (h : ln z' = a • fun i => ln z i ^ c.L.l ^ 2) : z'.1 ≫ J.c₁ = y'.1 ≫ c.ia := by
  have := alg_closed c
  have ha : a ≠ 0 := fun e => hn.ne z' (by rw [h, e, zero_smul])
  obtain ⟨u, hu⟩ := (hM c w).1 y
  obtain ⟨u', hu'⟩ := (hM c w).1 y'
  obtain ⟨u₃, h₃⟩ := (ho c.toCx).1 c.κ c.sκ (z'.1 ≫ J.c₁) (over_pt J z'.2)
  have a₁ : c.toCx.At c.sκ (z.1 ≫ J.c₂) u₀ := by rw [z.2]; exact hcf.at0
  have a₂ : c.toCx.At c.sκ (z'.1 ≫ J.c₂) u₀ := by rw [z'.2]; exact hcf.at0
  have hu₁ : c.toCx.At c.sκ (z.1 ≫ J.c₁) u := by rw [hz]; exact hu
  obtain ⟨φ, r⟩ := J.ex c.sκ z.1 u₀ u a₁ hu₁
  obtain ⟨φ', r'⟩ := J.ex c.sκ z'.1 u₀ u₃ a₂ h₃
  obtain ⟨k, φ₃, k1, k2, t₃, e₃, l₃⟩ := fr_step hF hG ho G hcf hy hu hu' (J.typ r).1 (hn.line z u φ r)
  have l' := hn.line z' u₃ φ' r'
  rw [span_smul (v := fun i => ln z i ^ c.L.l ^ 2) ha h] at l'
  obtain ⟨θ, hi, hθ, hm, hc⟩ := (hL c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) d c.ht hcf.rk hcf.pol hcf.ss).2.1
    ⟨underlyingSchemeWithAction u₃, pcl u₃, ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u₃ h₃).2.2, φ'⟩ ⟨underlyingSchemeWithAction u', pcl u', ((ho c.toCx).2.2.2.1 c.κ c.sκ _ u' hu').2.2, φ₃⟩
    _ (J.typ r').1 t₃ l' l₃
  exact ((ho c.toCx).2.2.2.2.1 c.κ c.sκ _ _ u₃ u' θ 2 h₃ hu' hi hθ hm
    (lvl_two hc e₃ (J.atPlace₃ r').2.1 (J.atPlace₃ r).2.1 k2)).1
theorem isogenyLine_frobenius_fixed_of_mem_closure (hK : LocalIsogenyCalculus₂) (hF : FrobeniusAtPlaceRecognition) (hG : CorrespondenceClosedPointProperties) (hL : Lines) (ho : ObjAt) (hM : StrMem) (G : LocalCorrespondenceData c w v) (hcf : SuperspecialPointData c w x' u₀ d b)
    {ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ} (hn : GivesIsogenyLines J d b ln) {z : CorrespondenceFibrePoints J x'} {y : c.A.Pts} (hz : z.1 ≫ J.c₁ = y.1 ≫ c.ia)
    (hs : y.pt ∈ c.clo (c.PS w)) : ∃ a : c.κ, (fun i => ln z i ^ c.L.l ^ 2) = a • ln z := by
  have := alg_closed c
  obtain ⟨u, hu⟩ := (hM c w).1 y
  have a₁ : c.toCx.At c.sκ (z.1 ≫ J.c₂) u₀ := by rw [z.2]; exact hcf.at0
  have hu₁ : c.toCx.At c.sκ (z.1 ≫ J.c₁) u := by rw [hz]; exact hu
  obtain ⟨φ, r⟩ := J.ex c.sκ z.1 u₀ u a₁ hu₁
  have hy : y.1 = y.1 ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv := by
    have := (hG c w E v G).2.2.1 y hs
    rw [← Category.assoc, ← Category.assoc, Category.assoc y.1, this, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have ht := (J.typ r).1
  obtain ⟨k, φ₃, k1, k2, t₃, e₃, l₃⟩ := fr_step hF hG ho G hcf hy hu hu ht (hn.line z u φ r)
  obtain ⟨hp, hr, -, -, hS, -⟩ := (hM c w).2.2.2 y u hu
  obtain ⟨θ, hi, hθ, hm, hc⟩ := (hF c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction u) (pcl u) (pcl u) c.ht hr hp hp).2.2.1 k k1 (hS.1 hs)
  have at0 := hK.atPlace₃ c.D.O c.D.I c.L c.D.g c.κ w (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction u₀) (pcl u₀) (pcl u₀) (pcl u₀)
  have q := (at0.2 1 _ (at0.1 1)).1
  have e : φ₃ = Hom.comp θ φ := by
    refine (((hK.dv c.D.O c.D.I c.L c.D.g c.κ).2.2.2.2.1 (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction u₀) (underlyingSchemeWithAction u) _ φ₃ (Hom.comp θ φ) q).2.2.2) c.L.l c.L.prime.pos ?_
    rw [e₃, ← hc]
    simp [SplitPlaceIdempotents₂.mul]
  have l₁ := IsomorphicIsogenyLines.isLine_iso c.L hK (l_zero c) d ht (c₂ := pcl u) (f₂ := φ₃) ⟨θ, hi, hθ, hm, e.symm⟩ (hn.line z u φ r)
  obtain ⟨ℓ, -, -, -, hU⟩ := (hL c.D.O c.D.I c.L c.D.g c.κ (l_zero c) w c.i.t (underlyingSchemeWithAction u₀) (pcl u₀) d c.ht hcf.rk hcf.pol hcf.ss).1
    ⟨underlyingSchemeWithAction u, pcl u, hp, φ₃⟩ t₃
  have e2 := (hU _ l₁).trans (hU _ l₃).symm
  obtain ⟨a, ha⟩ := coord (v' := fun i => ln z i ^ c.L.l ^ 2) hcf.li e2
  exact ⟨a, ha⟩
end IsogenyLineCoordinates
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace CorrespondencePoints
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
open SpecialFibrePullbackSquares IsomorphicIsogenyLines IsogenyLineCoordinates
variable {c : Cy} {w : c.D.I} {x' : c.A.Pts} {u₀ : NaiveModuliObject₃ c.i c.κ} {d : u₀.X.Lie} {b : Fin 2 → d.V} {J : HeckeCorrespondenceScheme₂ c.toCx w 1}
theorem hom_specialFibre_ext {V : SmallScheme₄} {a a' : V ⟶ c.A.Xs} (h₁ : a ≫ c.ia = a' ≫ c.ia) (h₂ : a ≫ c.A.fs = a' ≫ c.A.fs) : a = a' :=
  (isPullback_specialFibre₄ c).hom_ext h₁ h₂
section pts
variable {G₀ : SmallScheme₄} {e : G₀ ⟶ J.C} {p₀ : G₀ ⟶ Sp c.κ} (hs : IsPullback e p₀ J.c₂ (x'.1 ≫ c.ia))
include hs
def toJ (z : RationalPointOver p₀) : CorrespondenceFibrePoints J x' := ⟨z.1 ≫ e, by rw [Category.assoc, hs.w, ← Category.assoc, z.2, Category.id_comp]⟩
theorem toCorrespondence_injective : Function.Injective (toJ hs) := fun z z' h =>
  Subtype.ext (hs.hom_ext (congrArg Subtype.val h) (by rw [z.2, z'.2]))
theorem toCorrespondence_surjective : Function.Surjective (toJ hs) := fun z =>
  ⟨⟨hs.lift z.1 (𝟙 _) (by rw [z.2, Category.id_comp]), hs.lift_snd _ _ _⟩, Subtype.ext (hs.lift_fst _ _ _)⟩
theorem mat (hLM : LineMat) (hcf : SuperspecialPointData c w x' u₀ d b) {ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ} (hn : GivesIsogenyLines J d b ln) (z₀ : RationalPointOver p₀) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra c.κ T) (u : Sp T ⟶ G₀) (_ : IsOpenImmersion u)
    (r : ℕ) (N : Matrix (Fin r) (Fin 2) T), z₀.pt ∈ Set.range u ∧ u ≫ p₀ = spm (algebraMap c.κ T) ∧
    ∀ (σ : T →ₐ[c.κ] c.κ) (z : RationalPointOver p₀), z.1 = spm σ.toRingHom ≫ u → ∀ v : Fin 2 → c.κ,
      (N.map σ).mulVec v = 0 ↔ ∃ a : c.κ, v = a • ln (toJ hs z) :=
  hLM c w J x' u₀ d b G₀ e p₀ (fun z => ln (toJ hs z)) hcf.at0 hcf.ss hcf.li hcf.sp hs (fun z u' φ r => hn.line (toJ hs z) u' φ r) z₀
theorem fib_dim (hLM : LineMat) (hLD : LineDim) (hL : Lines) (ho : ObjAt) (hcf : SuperspecialPointData c w x' u₀ d b) {ln : CorrespondenceFibrePoints J x' → Fin 2 → c.κ}
    (hn : GivesIsogenyLines J d b ln) [LocallyOfFiniteType p₀] : EtaleCohomologyTheory.TrLe p₀ Set.univ 1 := by
  have := alg_closed c
  exact hLD c.κ G₀ p₀ (fun z => ln (toJ hs z)) (fun z => hn.ne _) (fun z z' a h => toCorrespondence_injective hs (isogenyLine_injective hL ho hcf hn h)) (mat hs hLM hcf hn)
end pts
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem rel_iff (hC : HeckeCorrIntegralPoints) (G : LocalCorrespondenceData c w v) {y x : c.A.Pts} :
    (G.T 1).Rel y x ↔ ∃ z : CorrespondenceFibrePoints (G.J 1 le_rfl (by omega)) x, z.1 ≫ (G.J 1 le_rfl (by omega)).c₁ = y.1 ≫ c.ia := by
  exact (((hC c w 1 (G.J 1 le_rfl (by omega)) E v G.lw le_rfl (by omega)).2.1 (G.T 1) (G.hT 1 le_rfl (by omega))).1 y x).trans
    ⟨fun ⟨z, h₁, h₂⟩ => ⟨⟨z, h₂⟩, h₁⟩, fun ⟨z, h⟩ => ⟨z.1, h, z.2⟩⟩
theorem exists_specialFibre_point_of_heckeRel (hC : HeckeCorrIntegralPoints) (G : LocalCorrespondenceData c w v) {y x : c.A.Pts} (hr : (G.T 1).Rel y x) :
    ∃ ω : RationalPointOver (d₁ (G.J 1 le_rfl (by omega)) ≫ c.A.fs), ω.1 ≫ d₁ _ = y.1 ∧ ω.1 ≫ d₂ _ = x.1 := by
  obtain ⟨z, hz⟩ := (rel_iff hC G).1 hr
  have S := sq₁ (G.J 1 le_rfl (by omega))
  have y2 : y.1 ≫ c.A.fs = 𝟙 _ := y.2
  have x2 : x.1 ≫ c.A.fs = 𝟙 _ := x.2
  refine ⟨⟨S.lift z.1 y.1 (by rw [hz]), ?_⟩, S.lift_snd _ _ _, ?_⟩
  · rw [← Category.assoc, S.lift_snd, y2]
  · refine hom_specialFibre_ext ?_ ?_
    · rw [Category.assoc, ← (sq₂ _).w, ← Category.assoc, S.lift_fst]; exact z.2
    · rw [Category.assoc, ← d₁_fs, ← Category.assoc, S.lift_snd, y2, x2]
theorem exists_specialFibre_point_mem_closure (hC : HeckeCorrIntegralPoints) (hB : StrataStabilityOffBasicLocus) (G : LocalCorrespondenceData c w v) {y : c.A.Pts} (h₁ : y.pt ∈ c.clo (c.BasicStratum₂ w)) (h₂ : y.pt ∉ c.clo (c.PS w)) :
    ∃ ω : RationalPointOver (d₁ (G.J 1 le_rfl (by omega)) ≫ c.A.fs), ω.1 ≫ d₁ _ = y.1 ∧ d₂ (G.J 1 le_rfl (by omega)) ω.pt ∈ c.clo (c.PS w) := by
  obtain ⟨⟨x, ⟨hx, hr⟩, -⟩, -⟩ := (hB c w E v G.toGD₀).2.2.2.1 y h₁ h₂
  obtain ⟨ω, h, e⟩ := exists_specialFibre_point_of_heckeRel hC G hr
  refine ⟨ω, h, ?_⟩
  show (ω.1 ≫ d₂ _) _ ∈ _
  rw [e]; exact hx
end CorrespondencePoints
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace CorrespondenceDimension
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
open SpecialFibrePullbackSquares IsomorphicIsogenyLines IsogenyLineCoordinates CorrespondencePoints
variable {c : Cy} {w : c.D.I} {x' : c.A.Pts} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
abbrev J1 (G : LocalCorrespondenceData c w v) : HeckeCorrespondenceScheme₂ c.toCx w 1 := G.J 1 le_rfl (by omega)
theorem tr_mono {X : SmallScheme₄} {κ : Type} [Field κ] {f : X ⟶ Sp κ} {S : Set X} {m : ℕ} (h : EtaleCohomologyTheory.TrLe f S m) : EtaleCohomologyTheory.TrLe f S (m + 1) :=
  fun Ω _ _ x h1 h2 h3 => (h Ω x h1 h2 h3).trans (Nat.cast_le.2 (Nat.le_succ m))
theorem bas_dim (hK : LocalIsogenyCalculus₂) (hC : HeckeCorrIntegralPoints) (hB : StrataStabilityOffBasicLocus) (hP : HeckeCorrLegsProper) (hM : StrMem) (hLM : LineMat) (hLD : LineDim) (hL : Lines) (ho : ObjAt)
    (hFD : FibDim) (hTr : TrCalc) (G : LocalCorrespondenceData c w v) {m : ℕ} (hS : EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.PS w)) m) :
    EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.BasicStratum₂ w)) (m + 1) := by
  have := alg_closed c
  have := specialFibre_locallyOfFiniteType₃ c
  obtain ⟨p₁, p₂⟩ := hP c.toCx w 1 (J1 G)
  have q₁ : IsProper (d₁ (J1 G)) := MorphismProperty.of_isPullback (sq₁ _) p₁
  have q₂ : IsProper (d₂ (J1 G)) := MorphismProperty.of_isPullback (sq₂ _) p₂
  have cS : IsClosed (c.clo (c.PS w)) := isClosed_closure
  have cB : IsClosed (c.clo (c.BasicStratum₂ w)) := isClosed_closure
  have hZ : IsClosed (d₂ (J1 G) ⁻¹' c.clo (c.PS w)) := cS.preimage (Scheme.Hom.continuous _)
  have h₁ := hFD c.κ _ _ c.A.fs (d₂ (J1 G)) (c.clo (c.PS w)) _ m 1 hZ hS (Set.image_preimage_subset _ _) (by
    rintro x G₀ e p₀ ⟨q, hq, hx⟩ hp
    have : LocallyOfFiniteType p₀ := MorphismProperty.of_isPullback hp inferInstance
    have hx' : (show c.A.Pts from x).pt ∈ c.clo (c.PS w) := by
      show x.pt ∈ _
      rw [← hx]; exact hq
    obtain ⟨u₀, d, b, hcf⟩ := exists_superspecialPointData (w := w) hL hM hx'
    obtain ⟨ln, hn⟩ := givesIsogenyLines_ex (J := J1 G) hK hL ho hcf
    exact fib_dim (hp.paste_horiz (sq₂ _)) hLM hLD hL ho hcf hn)
  rw [← d₁_fs] at h₁
  have h₂ := (hTr c.κ).1 _ _ c.A.fs _ _ _ h₁
  have h₃ := (hTr c.κ).2.2.2 _ _ c.A.fs (d₁ (J1 G)) _ (c.clo (c.BasicStratum₂ w)) (c.clo (c.PS w)) hZ cB cS (fun y a b => by
    obtain ⟨ω, e, f⟩ := exists_specialFibre_point_mem_closure hC hB G (y := y) a b
    exact ⟨ω, f, e⟩)
  refine (hTr c.κ).2.1 _ c.A.fs _ _ fun x hx => ?_
  by_cases hxS : x ∈ c.clo (c.PS w)
  · exact ⟨_, hxS, tr_mono hS⟩
  · exact ⟨_, h₃ ⟨hx, hxS⟩, h₂⟩
theorem inf_pts (hI : InfFib) (hSE : StrEq) (hCP : ClosedPointsClosure) (hC : HeckeCorrIntegralPoints) (hB : StrataStabilityOffBasicLocus) (hP : HeckeCorrLegsProper) (hM : StrMem) (G : LocalCorrespondenceData c w v) {m : ℕ}
    (hm : m + 4 = c.D.g) (hS : EtaleCohomologyTheory.TrLe c.A.fs (c.clo (c.PS w)) m) (hx : x'.pt ∈ c.clo (c.PS w)) {y : c.A.Pts} (hr : (G.T 1).Rel y x')
    (hy : y.pt ∉ c.clo (c.PS w)) : Infinite (CorrespondenceFibrePoints (J1 G) x') := by
  have := alg_closed c
  have := specialFibre_locallyOfFiniteType₃ c
  have := fs_smooth c
  have := fs_qc c
  obtain ⟨p₁, p₂⟩ := hP c.toCx w 1 (J1 G)
  have q₁ : IsProper (d₁ (J1 G)) := MorphismProperty.of_isPullback (sq₁ _) p₁
  have hyB : y.pt ∈ c.clo (c.BasicStratum₂ w) :=
    ((hB c w E v G.toGD₀).2.2.1 w 1 le_rfl (by omega) y x' hr).2.2 ((hM c w).2.2.1 hx)
  obtain ⟨ω, e₁, e₂⟩ := exists_specialFibre_point_of_heckeRel hC G hr
  have hPB : (show RationalPointOver c.A.fs from y) ∈ c.BasicStratum₂ w := (((hCP c.κ _ c.A.fs).1 _ (hSE c w).2.1) y).1 hyB
  have hPS : (show RationalPointOver c.A.fs from y) ∉ c.PS w := fun h => hy ((((hCP c.κ _ c.A.fs).1 _ (hSE c w).2.2.1) y).2 h)
  have hinf := hI c.κ c.D.g 3 m c.A.Xs _ c.A.fs (d₁ (J1 G)) (d₂ _) (c.clo (c.BasicStratum₂ w)) (c.clo (c.PS w)) y ω
    (d₁_fs _).symm isClosed_closure isClosed_closure hyB hy ((hSE c w).2.2.2 y hPB hPS) hS (by omega)
    (fun y' a b => exists_specialFibre_point_mem_closure hC hB G (y := y') a b) e₁ (fun ω' h₁ _ => by
      refine Subtype.ext ((sq₁ _).hom_ext ?_ (h₁.trans e₁.symm))
      refine ((hB c w E v G.toGD₀).2.2.2.1 y hyB hy).2 _ _ ?_ ?_
      · rw [Category.assoc, ← firstLeg_comp_inclusion, ← Category.assoc, h₁]
      · rw [Category.assoc, ← firstLeg_comp_inclusion, ← Category.assoc, e₁])
  have : Infinite {ω' : RationalPointOver (d₁ (J1 G) ≫ c.A.fs) // ω'.1 ≫ d₂ (J1 G) = ω.1 ≫ d₂ (J1 G)} := hinf.to_subtype
  refine Infinite.of_injective (fun ω' : {ω' : RationalPointOver (d₁ (J1 G) ≫ c.A.fs) // ω'.1 ≫ d₂ (J1 G) = ω.1 ≫ d₂ (J1 G)} => (⟨ω'.1.1 ≫ correspondenceFibreFst _, ?_⟩ : CorrespondenceFibrePoints (J1 G) x')) ?_
  · rw [Category.assoc, (sq₂ _).w, ← Category.assoc, ω'.2, e₂]
  · intro a b h
    have h' : a.1.1 ≫ correspondenceFibreFst _ = b.1.1 ≫ correspondenceFibreFst _ := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext ((sq₂ _).hom_ext h' (a.2.trans b.2.symm)))
end CorrespondenceDimension
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace CorrespondenceFibres
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
open SpecialFibrePullbackSquares IsomorphicIsogenyLines IsogenyLineCoordinates CorrespondencePoints CorrespondenceDimension
variable {c : Cy} {w : c.D.I} {x' : c.A.Pts} {u₀ : NaiveModuliObject₃ c.i c.κ} {d : u₀.X.Lie} {b : Fin 2 → d.V}
  {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem fibre_ex (J : HeckeCorrespondenceScheme₂ c.toCx w 1) (x' : c.A.Pts) : ∃ (G₀ : SmallScheme₄) (e : G₀ ⟶ J.C) (a₀ : G₀ ⟶ c.A.Xs),
    IsPullback e (a₀ ≫ c.A.fs) J.c₂ (x'.1 ≫ c.ia) ∧ a₀ ≫ c.ia = e ≫ J.c₁ := by
  have s := IsPullback.of_hasPullback J.c₂ (x'.1 ≫ c.ia)
  have w₁ : (pullback.fst J.c₂ (x'.1 ≫ c.ia) ≫ J.c₁) ≫ c.S.f = pullback.snd J.c₂ (x'.1 ≫ c.ia) ≫ spm c.sκ := by
    have x2 : x'.1 ≫ c.A.fs = 𝟙 _ := x'.2
    have hq : (x'.1 ≫ c.ia) ≫ c.S.f = spm c.sκ := calc
      _ = x'.1 ≫ (c.ia ≫ c.S.f) := Category.assoc _ _ _
      _ = x'.1 ≫ (c.A.fs ≫ spm c.sκ) := by rw [(isPullback_specialFibre₄ c).w]
      _ = _ := by rw [← Category.assoc, x2, Category.id_comp]
    calc _ = pullback.fst J.c₂ (x'.1 ≫ c.ia) ≫ (J.c₁ ≫ c.S.f) := Category.assoc _ _ _
      _ = pullback.fst J.c₂ (x'.1 ≫ c.ia) ≫ (J.c₂ ≫ c.S.f) := by rw [J.ov]
      _ = (pullback.fst J.c₂ (x'.1 ≫ c.ia) ≫ J.c₂) ≫ c.S.f := (Category.assoc _ _ _).symm
      _ = (pullback.snd J.c₂ (x'.1 ≫ c.ia) ≫ (x'.1 ≫ c.ia)) ≫ c.S.f := by rw [s.w]
      _ = pullback.snd J.c₂ (x'.1 ≫ c.ia) ≫ ((x'.1 ≫ c.ia) ≫ c.S.f) := Category.assoc _ _ _
      _ = _ := by rw [hq]
  refine ⟨_, pullback.fst _ _, (isPullback_specialFibre₄ c).lift _ _ w₁, ?_, (isPullback_specialFibre₄ c).lift_fst _ _ _⟩
  rw [(isPullback_specialFibre₄ c).lift_snd]; exact s
theorem frob_ne {κ : Type} [Field κ] {n : ℕ} {v : Fin 2 → κ} (h : v ≠ 0) : (fun i => v i ^ n) ≠ 0 := by
  intro e
  exact h (funext fun i => by
    by_contra hi
    exact pow_ne_zero n hi (congrFun e i))
theorem central_inv_comp_structure (G : LocalCorrespondenceData c w v) : G.S.inv ≫ c.A.fs = c.A.fs := by
  calc _ = G.S.inv ≫ G.S.hom ≫ c.A.fs := by rw [G.S_over₂]
    _ = _ := Iso.inv_hom_id_assoc _ _
theorem exists_neighbour_cover_injective_off_closure (hK : LocalIsogenyCalculus₂) (hF : FrobeniusAtPlaceRecognition) (hG : CorrespondenceClosedPointProperties) (hL : Lines) (ho : ObjAt) (hM : StrMem) (hLM : LineMat) (hLC : LineCurve)
    (hC : HeckeCorrIntegralPoints) (hB : StrataStabilityOffBasicLocus) (hP : HeckeCorrLegsProper) (G : LocalCorrespondenceData c w v) (hx : x'.pt ∈ c.clo (c.PS w)) (hcf : SuperspecialPointData c w x' u₀ d b)
    {ln : CorrespondenceFibrePoints (J1 G) x' → Fin 2 → c.κ} (hn : GivesIsogenyLines (J1 G) d b ln) (hinf : Infinite (CorrespondenceFibrePoints (J1 G) x')) :
    ∃ (Q : EtaleCohomologyTheory.P1 (Sp c.κ)) (Fr : Q.P ⟶ Q.P) (G' : SmallScheme₄) (a : G' ⟶ c.A.Xs) (b : G' ⟶ Q.P) (h : a ≫ c.A.fs = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q (UnitarySimilitudeShimura.qw v ^ 2) Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G' ∧
      (∀ t : Sp c.κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp c.κ ⟶ G', z ≫ b = t) ∧
      (∀ y : c.A.Pts, (G.T 1).Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp c.κ ⟶ G', z ≫ a ≫ c.A.fs = 𝟙 _ →
        ∃ z', z' ≫ a = z ≫ a ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : c.A.Pts) (z z' : Sp c.κ ⟶ G'), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ c.clo (c.PS w) → z = z') ∧
      ∀ (y : c.A.Pts) (z : Sp c.κ ⟶ G'), z ≫ a = y.1 → y.pt ∈ c.clo (c.PS w) → z ≫ b ≫ Fr = z ≫ b := by
  have := alg_closed c
  have := specialFibre_locallyOfFiniteType₃ c
  have := fs_sep c
  have : Fact c.L.l.Prime := ⟨c.L.prime⟩
  have : CharP c.κ c.L.l := (CharP.charP_iff_prime_eq_zero c.L.prime).2 (l_zero c)
  obtain ⟨Q, Fr, hFr, o1, -, o3, o4, cv⟩ := hLC c.κ c.L.l 2
  obtain ⟨p₁, p₂⟩ := hP c.toCx w 1 (J1 G)
  obtain ⟨G₀, e, a₀, hs, ha₀⟩ := fibre_ex (J1 G) x'
  have pr : IsProper (a₀ ≫ c.A.fs) := MorphismProperty.of_isPullback hs p₂
  obtain ⟨⟨G', a, b', h, ci, red, pts⟩, inf⟩ := cv c.A.Xs G₀ c.A.fs a₀ (fun z => ln (toJ hs z)) (fun z => hn.ne _) (mat hs hLM hcf hn)
  have hinj : ∀ (t : RationalPointOver Q.p) (w₁ w₂ : RationalPointOver (a₀ ≫ c.A.fs)), IsHomogeneousCoordinate Q t.1 (ln (toJ hs w₁)) → IsHomogeneousCoordinate Q t.1 (ln (toJ hs w₂)) → w₁ = w₂ :=
    fun t w₁ w₂ m₁ m₂ => by
      obtain ⟨k, hk⟩ := (o3 t _ _ m₁ (hn.ne _)).1 m₂
      exact toCorrespondence_injective hs (isogenyLine_injective hL ho hcf hn hk)
  have allL : ∀ t : RationalPointOver Q.p, ∃ z, IsHomogeneousCoordinate Q t.1 (ln (toJ hs z)) := by
    refine inf ?_
    have : Infinite (RationalPointOver (a₀ ≫ c.A.fs)) := Infinite.of_surjective (toJ hs) (toCorrespondence_surjective hs)
    choose tt htt using fun z : RationalPointOver (a₀ ≫ c.A.fs) => (o1 (ln (toJ hs z)) (hn.ne _)).exists
    refine Set.infinite_of_injective_forall_mem (f := tt) (fun z z' hz => ?_) (fun z => ⟨z, htt z⟩)
    have := htt z'
    rw [← hz] at this
    exact hinj _ _ _ (htt z) this
  have P : ∀ (z : Sp c.κ ⟶ G') (hz : z ≫ a ≫ c.A.fs = 𝟙 _), ∃ w₀ : RationalPointOver (a₀ ≫ c.A.fs), w₀.1 ≫ a₀ = z ≫ a ∧ IsHomogeneousCoordinate Q (z ≫ b') (ln (toJ hs w₀)) :=
    fun z hz => (pts ⟨z ≫ a, by rw [Category.assoc]; exact hz⟩ ⟨z ≫ b', by rw [Category.assoc, ← h]; exact hz⟩).1 ⟨z, rfl, rfl⟩
  have R : ∀ (w₀ : RationalPointOver (a₀ ≫ c.A.fs)) (t : RationalPointOver Q.p), IsHomogeneousCoordinate Q t.1 (ln (toJ hs w₀)) → ∃ z, z ≫ a = w₀.1 ≫ a₀ ∧ z ≫ b' = t.1 :=
    fun w₀ t m => (pts ⟨w₀.1 ≫ a₀, by rw [Category.assoc]; exact w₀.2⟩ t).2 ⟨w₀, rfl, m⟩
  have Ext : ∀ z z' : Sp c.κ ⟶ G', z ≫ a = z' ≫ a → z ≫ b' = z' ≫ b' → z = z' := fun z z' h₁ h₂ =>
    (cancel_mono (pullback.lift a b' h)).1 (pullback.hom_ext (by rw [Category.assoc, Category.assoc, pullback.lift_fst]; exact h₁) (by rw [Category.assoc, Category.assoc, pullback.lift_snd]; exact h₂))
  have hwc : ∀ w₀ : RationalPointOver (a₀ ≫ c.A.fs), (toJ hs w₀).1 ≫ (J1 G).c₁ = (w₀.1 ≫ a₀) ≫ c.ia := fun w₀ => by
    show (w₀.1 ≫ e) ≫ _ = _
    rw [Category.assoc, Category.assoc, ha₀]
  have hwf : ∀ w₀ : RationalPointOver (a₀ ≫ c.A.fs), (w₀.1 ≫ a₀) ≫ c.A.fs = 𝟙 _ := fun w₀ => by rw [Category.assoc]; exact w₀.2
  have tqf : ∀ z : Sp c.κ ⟶ G', z ≫ a ≫ c.A.fs = 𝟙 _ → (z ≫ b') ≫ Q.p = 𝟙 _ := fun z hz => by rw [Category.assoc, ← h]; exact hz
  have hrel : ∀ y : c.A.Pts, (G.T 1).Rel y x' ↔ ∃ z, z ≫ a = y.1 := by
    intro y
    have y2 : y.1 ≫ c.A.fs = 𝟙 _ := y.2
    constructor
    · intro hr
      obtain ⟨zJ, hzJ⟩ := (rel_iff hC G).1 hr
      obtain ⟨w₀, rfl⟩ := toCorrespondence_surjective hs zJ
      obtain ⟨t, ht, -⟩ := o1 _ (hn.ne (toJ hs w₀))
      obtain ⟨z, k, -⟩ := R w₀ t ht
      exact ⟨z, k.trans (hom_specialFibre_ext ((hwc w₀).symm.trans hzJ) ((hwf w₀).trans y2.symm))⟩
    · rintro ⟨z, hz⟩
      have e₁ : z ≫ a ≫ c.A.fs = 𝟙 _ := by rw [← Category.assoc, hz]; exact y2
      obtain ⟨w₀, k, -⟩ := P z e₁
      exact (rel_iff hC G).2 ⟨toJ hs w₀, by rw [hwc, k, hz]⟩
  refine ⟨Q, Fr, G', a, b', h, by rw [G.lw.deg.1]; exact hFr, ci, red, ?_, hrel, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨w₀, h₀⟩ := allL ⟨t, ht⟩
    obtain ⟨z, -, hz₂⟩ := R w₀ ⟨t, ht⟩ h₀
    have ef : ∀ z₁ : Sp c.κ ⟶ G', z₁ ≫ b' = t → z₁ ≫ a ≫ c.A.fs = 𝟙 _ := fun z₁ hz₁ => by rw [h, ← Category.assoc, hz₁]; exact ht
    refine ⟨z, hz₂, fun z' hz' => ?_⟩
    obtain ⟨w₁, k₁, m₁⟩ := P z (ef z hz₂)
    obtain ⟨w₂, k₂, m₂⟩ := P z' (ef z' hz')
    rw [hz₂] at m₁
    rw [hz'] at m₂
    have e' := hinj ⟨t, ht⟩ w₁ w₂ m₁ m₂
    subst e'
    exact Ext z' z (k₂.symm.trans k₁) (hz'.trans hz₂.symm)
  · intro z hz
    obtain ⟨w₀, k, m₀⟩ := P z hz
    have tq := tqf z hz
    have tq' : (z ≫ b' ≫ Fr) ≫ Q.p = 𝟙 _ := by rw [Category.assoc, Category.assoc, hFr.1, ← Category.assoc]; exact tq
    obtain ⟨w₁, m₁⟩ := allL ⟨z ≫ b' ≫ Fr, tq'⟩
    have f₀ : IsHomogeneousCoordinate Q ((z ≫ b') ≫ Fr) fun i => ln (toJ hs w₀) i ^ c.L.l ^ 2 := o4 ⟨_, tq⟩ _ m₀
    rw [Category.assoc] at f₀
    obtain ⟨k₁, hk₁⟩ := (o3 ⟨z ≫ b' ≫ Fr, tq'⟩ _ _ f₀ (hn.ne _)).1 m₁
    have yq : (z ≫ a ≫ G.Φ.F ≫ G.Φ.F ≫ G.S.inv) ≫ c.A.fs = 𝟙 _ := by
      simp only [Category.assoc]
      rw [central_inv_comp_structure, G.Φ.ov, G.Φ.ov]; exact hz
    have := isogenyLine_frobenius_comp hF hG hL ho hM G hcf hn (z := toJ hs w₀) (z' := toJ hs w₁) (y := ⟨z ≫ a, by rw [Category.assoc]; exact hz⟩)
      (y' := ⟨_, yq⟩) ((hwc w₀).trans (by rw [k])) (by simp only [Category.assoc]) hk₁
    obtain ⟨z', j₁, j₂⟩ := R w₁ ⟨_, tq'⟩ m₁
    exact ⟨z', j₁.trans (hom_specialFibre_ext ((hwc w₁).symm.trans this) ((hwf w₁).trans yq.symm)), j₂⟩
  · intro y z z' h₁ h₂ hy
    have y2 : y.1 ≫ c.A.fs = 𝟙 _ := y.2
    have e₁ : z ≫ a ≫ c.A.fs = 𝟙 _ := by rw [← Category.assoc, h₁]; exact y2
    have e₂ : z' ≫ a ≫ c.A.fs = 𝟙 _ := by rw [← Category.assoc, h₂]; exact y2
    obtain ⟨w₁, k₁, m₁⟩ := P z e₁
    obtain ⟨w₂, k₂, m₂⟩ := P z' e₂
    have hr := (hrel y).2 ⟨z, h₁⟩
    have hyB : y.pt ∈ c.clo (c.BasicStratum₂ w) :=
      ((hB c w E v G.toGD₀).2.2.1 w 1 le_rfl (by omega) y x' hr).2.2 ((hM c w).2.2.1 hx)
    have u := ((hB c w E v G.toGD₀).2.2.2.1 y hyB hy).2 (toJ hs w₁).1 (toJ hs w₂).1 ((hwc w₁).trans (by rw [k₁, h₁]))
      ((hwc w₂).trans (by rw [k₂, h₂]))
    have e' : w₁ = w₂ := toCorrespondence_injective hs (Subtype.ext u)
    subst e'
    have := (o1 _ (hn.ne (toJ hs w₁))).unique (y₁ := ⟨z ≫ b', tqf z e₁⟩) (y₂ := ⟨z' ≫ b', tqf z' e₂⟩) m₁ m₂
    exact Ext z z' (h₁.trans h₂.symm) (congrArg Subtype.val this)
  · intro y z h₁ hy
    have y2 : y.1 ≫ c.A.fs = 𝟙 _ := y.2
    have hz : z ≫ a ≫ c.A.fs = 𝟙 _ := by rw [← Category.assoc, h₁]; exact y2
    obtain ⟨w₀, k, m₀⟩ := P z hz
    obtain ⟨a₁, ha₁⟩ := isogenyLine_frobenius_fixed_of_mem_closure hK hF hG hL ho hM G hcf hn (z := toJ hs w₀) (y := y) ((hwc w₀).trans (by rw [k, h₁])) hy
    have tq := tqf z hz
    have tq' : (z ≫ b' ≫ Fr) ≫ Q.p = 𝟙 _ := by rw [Category.assoc, Category.assoc, hFr.1, ← Category.assoc]; exact tq
    have f₀ : IsHomogeneousCoordinate Q ((z ≫ b') ≫ Fr) fun i => ln (toJ hs w₀) i ^ c.L.l ^ 2 := o4 ⟨_, tq⟩ _ m₀
    rw [Category.assoc] at f₀
    have fne := frob_ne (n := c.L.l ^ 2) (hn.ne (toJ hs w₀))
    have f₁ : IsHomogeneousCoordinate Q (z ≫ b') fun i => ln (toJ hs w₀) i ^ c.L.l ^ 2 := (o3 ⟨_, tq⟩ _ _ m₀ fne).2 ⟨a₁, ha₁⟩
    exact congrArg Subtype.val ((o1 _ fne).unique (y₁ := ⟨_, tq'⟩) (y₂ := ⟨_, tq⟩) f₀ f₁)
end CorrespondenceFibres
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open IsogenyLineCoordinates CorrespondenceDimension CorrespondenceFibres
theorem geoL (hK : MiddleDegreeVanishing.LocalIsogenyCalculus₂) (hF : MiddleDegreeVanishing.FrobeniusAtPlaceRecognition) (hL : MiddleDegreeVanishing.Lines) (hG : CorrespondenceClosedPointProperties) (ho : ObjAt) (hM : StrMem) (hLM : LineMat) (hLC : LineCurve)
    (hLD : LineDim) (hC : HeckeCorrIntegralPoints) (hB : StrataStabilityOffBasicLocus) (hP : HeckeCorrLegsProper) (hFD : FibDim) (hTr : TrCalc) (hI : InfFib) (hSE : StrEq) (hCP : ClosedPointsClosure) :
    SuperspecialNeighboursBasicDimension := by
  intro c w E _ _ v G m hm hS
  refine ⟨bas_dim hK hC hB hP hM hLM hLD hL ho hFD hTr G hS, fun x' hx => ?_⟩
  by_cases hall : ∀ y : c.A.Pts, (G.T 1).Rel y x' → y.pt ∈ c.clo (c.PS w)
  · exact Or.inl hall
  · push_neg at hall
    obtain ⟨y, hr, hy⟩ := hall
    obtain ⟨u₀, d, b, hcf⟩ := exists_superspecialPointData (w := w) hL hM hx
    obtain ⟨ln, hn⟩ := givesIsogenyLines_ex (J := J1 G) hK hL ho hcf
    exact Or.inr (exists_neighbour_cover_injective_off_closure hK hF hG hL ho hM hLM hLC hC hB hP G hx hcf hn (inf_pts hI hSE hCP hC hB hP hM G hm hS hx hr hy))
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
