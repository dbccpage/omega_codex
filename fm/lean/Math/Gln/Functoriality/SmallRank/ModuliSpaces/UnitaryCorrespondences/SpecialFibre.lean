import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.FrobeniusSymmetricTensors
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section
variable {R : Type} [CommRing R] {g : ℕ}

theorem comp_assoc' {X Y Z V : AbS R g} (h : Hom Z V) (f : Hom Y Z) (e : Hom X Y) :
    Hom.comp h (Hom.comp f e) = Hom.comp (Hom.comp h f) e := Hom.ext' (by simp)

theorem comp_id' {X Y : AbS R g} (f : Hom X Y) : Hom.comp f (Hom.id X) = f := Hom.ext' (Category.id_comp _)

theorem id_comp' {X Y : AbS R g} (f : Hom X Y) : Hom.comp (Hom.id Y) f = f := Hom.ext' (Category.comp_id _)

theorem app_zero' {X Y : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (0 : Hom X Y) t x = 0 :=
  map_zero (Pt.res Y x.1 x.2)

theorem app_nsmul {X Y : AbS R g} (n : ℕ) (f : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) :
    Hom.app (n • f) t x = n • Hom.app f t x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Hom.add_app, ih, succ_nsmul]

theorem app_id {X : AbS R g} {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (Hom.id X) t x = x :=
  Subtype.ext (Category.comp_id _)

theorem comp_nsmul {X Y Z : AbS R g} (n : ℕ) (h : Hom Y Z) (f : Hom X Y) :
    Hom.comp h (n • f) = n • Hom.comp h f := by
  induction n with
  | zero => exact Subtype.ext (map_zero (Hom.app h X.f))
  | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; exact Subtype.ext (map_add (Hom.app h X.f) _ _)

theorem nsmul_comp {X Y Z : AbS R g} (n : ℕ) (h : Hom Y Z) (f : Hom X Y) :
    Hom.comp (n • h) f = n • Hom.comp h f := by
  apply Subtype.ext
  show Hom.app (n • h) X.f f.1 = (n • Hom.comp h f).1
  rw [app_nsmul]
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, succ_nsmul, AddSubgroup.coe_add, ← ih]; rfl

end

theorem specMap_comp_specMap₁₄ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm ψ ≫ spm φ = spm (ψ.comp φ) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

section dv
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {R : Type} [CommRing R] {g : ℕ}

theorem unitAt_mul₄ (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {b b' : O} (h : L.IsUnitAtPlace₂ w b) (h' : L.IsUnitAtPlace₂ w b') :
    L.IsUnitAtPlace₂ w (b * b') := ((K.dv O W L 0 ℤ).1 w).2.2.1 b b' h h'

theorem dividesAt_trans₄ (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X} (h : L.DividesAtPlace₂ w f₁ f₂) (h' : L.DividesAtPlace₂ w f₂ f₃) : L.DividesAtPlace₂ w f₁ f₃ := by
  obtain ⟨b, ρ, hb, e⟩ := h
  obtain ⟨b', ρ', hb', e'⟩ := h'
  refine ⟨b' * b, Hom.comp ρ' ρ, unitAt_mul₄ K L w hb' hb, ?_⟩
  have : End.h (X.i (b' * b)) = Hom.comp (End.h (X.i b')) (End.h (X.i b)) := by rw [map_mul]; rfl
  rw [this, comp_assoc', e', ← comp_assoc', e, comp_assoc']

theorem eqv_trans (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} {f₃ : Hom X.X Y₃.X} (h : L.Eqv w f₁ f₂) (h' : L.Eqv w f₂ f₃) : L.Eqv w f₁ f₃ :=
  ⟨dividesAt_trans₄ K L w h.1 h'.1, dividesAt_trans₄ K L w h'.2 h.2⟩

theorem eqv_symm {L : SplitPlaceIdempotents₂ O W} {w : W} {X Y₁ Y₂ : AbelianSchemeWithAction₂ O R g} {f₁ : Hom X.X Y₁.X}
    {f₂ : Hom X.X Y₂.X} (h : L.Eqv w f₁ f₂) : L.Eqv w f₂ f₁ := ⟨h.2, h.1⟩

end dv

section cy
variable (c : Cy)

theorem l_zero : (c.L.l : c.κ) = 0 := by
  rw [← map_natCast c.sκ, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
  exact map_nonunit c.r _ c.ov.1

theorem specialFibre_inclusion_comp_structure₃ : c.ia ≫ c.S.f = c.A.fs ≫ spm c.sκ := by
  rw [Cy.ia, Category.assoc, c.sq.w, ← Category.assoc, c.A.sqs.w, Category.assoc, specMap_comp_specMap₁₄]

theorem specialFibre_hom_ext₃ {Z : SmallScheme₄} (y y' : Z ⟶ c.A.Xs) (h : y ≫ c.ia = y' ≫ c.ia) (h' : y ≫ c.A.fs = y' ≫ c.A.fs) :
    y = y' := by
  refine c.A.sqs.hom_ext (c.sq.hom_ext ?_ ?_) h'
  · simpa [Cy.ia] using h
  · rw [Category.assoc, Category.assoc, c.A.sqs.w, ← Category.assoc, h', Category.assoc]

theorem pt_f {T : Type} [CommRing T] [Algebra c.κ T] (x : Sp T ⟶ c.A.Xs) (h : x ≫ c.A.fs = spm (algebraMap c.κ T)) :
    x ≫ c.ia ≫ c.S.f = spm (c.sT T) := by
  rw [specialFibre_inclusion_comp_structure₃, ← Category.assoc, h, specMap_comp_specMap₁₄]

end cy
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section gen
variable {R : Type} [CommRing R] {g : ℕ}

theorem specMap_algebraMap_self₇ : spm (algebraMap R R) = 𝟙 (Sp R) := by
  rw [Algebra.algebraMap_self]; exact Spec.map_id _

theorem frob_sec {X X' : AbS R g} {σ : R →+* R} {Q : ℕ} {gA : X'.A ⟶ X.A} {F : Hom X X'} (hF : IsFrob gA Q F)
    (hB : _root_.UnitaryShimuraModels.AbS.IsBC σ X X' gA) (hσ : ∀ a, σ a = a ^ Q) (x : X.Pt (𝟙 _)) (x' : X'.Pt (𝟙 _))
    (h : x'.1 ≫ gA = spm σ ≫ x.1) : Hom.app F _ x = x' := by
  have e : 𝟙 (Sp R) ≫ 𝟙 (Sp R) = spm (algebraMap R R) := by rw [specMap_algebraMap_self₇, Category.comp_id]
  have k := hF R σ (Pt.res X (𝟙 _) e x) hσ
  rw [Hom.app_res, Pt.res_val, Pt.res_val, Category.id_comp, Category.id_comp] at k
  apply Subtype.ext
  refine hB.pb.hom_ext (k.trans h.symm) ?_
  rw [(Hom.app F _ x).2, x'.2]

theorem mult_comp {X Y Z : AbS R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.A}
    {c'' : _root_.UnitaryShimuraModels.Cl.Pic Z.A} {f : Hom X Y} {h : Hom Y Z} {m n : ℕ} (hf : Mult c c' f m) (hh : Mult c' c'' h n) :
    Mult c c'' (Hom.comp h f) (n * m) := by
  intro T s x y
  rw [Hom.comp_app, Hom.comp_app, hh, hf, smul_smul]

theorem mult_tr {X Y : AbS R g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.A} {c₁ c₂ : _root_.UnitaryShimuraModels.Cl.Pic Y.A} {f : Hom X Y} {m : ℕ}
    (hf : Mult c c₁ f m) (h : ∀ (T : SmallScheme₄) (s : T ⟶ Sp R) (x y : Y.Pt s), _root_.UnitaryShimuraModels.Cl.bil c₁ x y = _root_.UnitaryShimuraModels.Cl.bil c₂ x y) :
    Mult c c₂ f m := fun T s x y => by rw [← h, hf]

end gen

section obj
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D}

theorem pairing_baseChange_class {T : Type} [CommRing T] [IsNoetherianRing T] {σ : T →+* T} {u v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T}
    {gv : v.X.A ⟶ u.X.A} (hN : IsBaseChangeUpToBundles σ u v gv) (S : SmallScheme₄) (s : S ⟶ Sp T) (x y : v.X.Pt s) :
    _root_.UnitaryShimuraModels.Cl.bil (_root_.UnitaryShimuraModels.Cl.pbc gv (pcl u)) x y = _root_.UnitaryShimuraModels.Cl.bil (pcl v) x y := by
  have h1 := (_root_.UnitaryShimuraModels.Done.clCalc T D.g D.g v.X v.X).2.1 _ _ (_root_.UnitaryShimuraModels.Cl.invertible_pullback gv u.u.pol_isInvertible)
    v.u.pol_isInvertible hN.2.2.1
  rw [_root_.UnitaryShimuraModels.Cl.sameCl_iff (_root_.UnitaryShimuraModels.Cl.invertible_pullback gv u.u.pol_isInvertible) v.u.pol_isInvertible] at h1
  rw [pcl, pcl, ← _root_.UnitaryShimuraModels.Cl.cl_pullback₂ gv u.u.pol_isInvertible (_root_.UnitaryShimuraModels.Cl.invertible_pullback gv u.u.pol_isInvertible)]
  exact h1 S s x y

end obj
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section gen
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {R : Type} [CommRing R] {g : ℕ}

omit [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem mul_add' (L : SplitPlaceIdempotents₂ O W) (X : AbelianSchemeWithAction₂ O R g) (a b : ℕ) :
    L.mul X (a + b) = Hom.comp (L.mul X a) (L.mul X b) := by
  rw [SplitPlaceIdempotents₂.mul, SplitPlaceIdempotents₂.mul, nsmul_comp, comp_nsmul, comp_id', smul_smul, pow_add]

omit [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] in
theorem isQ_mul (L : SplitPlaceIdempotents₂ O W) (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : IsLinearWithQuasiInverse (X := X) (Y := X) (L.mul X r) :=
  ⟨fun b => by rw [SplitPlaceIdempotents₂.mul, nsmul_comp, comp_nsmul, comp_id', id_comp'],
    Hom.id X.X, L.l ^ r, pow_pos L.prime.pos r, id_comp' _⟩

theorem dividesAt_refl₃ (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y : AbelianSchemeWithAction₂ O R g} (f : Hom X.X Y.X) (K : LocalIsogenyCalculus₂) : L.DividesAtPlace₂ w f f :=
  ⟨1, Hom.id Y.X, ((K.dv O W L 0 ℤ).1 w).1, by
    rw [map_one]; exact (comp_id' f).trans (id_comp' f).symm⟩

variable [IsNoetherianRing R] [IsLocalRing R]

theorem degreeAt_of_equivAt₂ (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom X.X Z.X}
    (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f') (h : L.Eqv w f f') {d : ℕ} (hd : L.HasDegreeAtPlace w f d) : L.HasDegreeAtPlace w f' d := by
  obtain ⟨d', hd'⟩ := (K.dg O W L g R w X Z Y f' hf').1
  have a := ((K.dg O W L g R w X Y Z f hf).2.2.2.1 f' d d' hf' hd hd' h.1).1
  have b := ((K.dg O W L g R w X Z Y f' hf').2.2.2.1 f d' d hf hd' hd h.2).1
  rwa [le_antisymm a b]

theorem degreeAt_cancel_of_comp (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f') {d d' : ℕ} (hd : L.HasDegreeAtPlace w f d) (h : L.HasDegreeAtPlace w (Hom.comp f' f) (d + d')) : L.HasDegreeAtPlace w f' d' := by
  obtain ⟨e, he⟩ := (K.dg O W L g R w Y Z X f' hf').1
  have k := (K.dg O W L g R w X Y Z f hf).2.2.1 f' d e hf' hd he
  have := (K.dg O W L g R w X Z Z _ ((K.dv O W L g R).2.2.1 X Y Z f f' hf hf')).2.1 _ _ k h
  rwa [show e = d' by omega] at he

theorem degreeAt_comp₄ (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom Y.X Z.X}
    (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f') {d d' : ℕ} (hd : L.HasDegreeAtPlace w f d) (hd' : L.HasDegreeAtPlace w f' d') : L.HasDegreeAtPlace w (Hom.comp f' f) (d + d') :=
  (K.dg O W L g R w X Y Z f hf).2.2.1 f' d d' hf' hd hd'

theorem equivAt_of_degreeAt_eq_of_dividesAt (K : LocalIsogenyCalculus₂) (L : SplitPlaceIdempotents₂ O W) (w : W) {X Y Z : AbelianSchemeWithAction₂ O R g} {f : Hom X.X Y.X} {f' : Hom X.X Z.X}
    (hf : IsLinearWithQuasiInverse f) (hf' : IsLinearWithQuasiInverse f') {d : ℕ} (hd : L.HasDegreeAtPlace w f d) (hd' : L.HasDegreeAtPlace w f' d) (h : L.DividesAtPlace₂ w f f') : L.Eqv w f f' :=
  ⟨h, ((K.dg O W L g R w X Y Z f hf).2.2.2.1 f' d d hf' hd hd' h).2 rfl⟩

theorem degreeAt_mul_two_eq_eight (K : LocalIsogenyCalculus₂) (Ht : Height) (L : SplitPlaceIdempotents₂ O W) (w : W) (X : AbelianSchemeWithAction₂ O R g) (hg : 0 < g)
    (hr : 2 * Module.finrank ℤ O = g) : L.HasDegreeAtPlace w (L.mul X 2) 8 := by
  have h1 := Ht O W L g R w X hg hr
  rw [show (2 : ℕ) = 1 + 1 from rfl, mul_add']
  exact degreeAt_comp₄ K L w (isQ_mul L X 1) (isQ_mul L X 1) h1 h1

end gen
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.SG

section side
variable (K : LocalIsogenyCalculus₂) (c : Cx) (w : c.D.I) {T : Type} [CommRing T] [IsNoetherianRing T]

theorem exTw (hl : (c.L.l : T) = 0) {σ : T →+* T} (hσ : ∀ a, σ a = a ^ c.L.l) {u v : NaiveModuliObject₃ c.i T}
    {gv : v.X.A ⟶ u.X.A} (hN : IsBaseChangeUpToBundles σ u v gv) : ∃ τ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) (underlyingSchemeWithAction v), τ.gA = gv ∧ τ.σ = σ := by
  have hσ' : ∀ a, σ a = a ^ c.L.l ^ 1 := fun a => by rw [hσ, pow_one]
  obtain ⟨F, hF, -, ⟨V, hV⟩, -⟩ := _root_.UnitaryShimuraModels.frob_holds T c.L.l 1 c.D.g σ u.X v.X gv c.L.prime hl hσ' hN.1
  exact ⟨⟨σ, hσ', gv, hN.1, hN.2.1, F, V, hF, hV⟩, rfl, rfl⟩

end side
section side2
variable (c : Cx) (w : c.D.I) {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]

theorem side (K : LocalIsogenyCalculus₂) (Ht : Height) (hl : (c.L.l : T) = 0) {σ : T →+* T} (hσ : ∀ a, σ a = a ^ c.L.l) {u u' v : NaiveModuliObject₃ c.i T}
    {φ : Hom u.X u'.X} (hFT : FTy c w u u' φ) (hLv : Lvl c.L.l u u' φ) {gv : v.X.A ⟶ u.X.A} (hN : IsBaseChangeUpToBundles σ u v gv)
    {Z' : AbelianSchemeWithAction₂ c.D.O T c.D.g} (τ' : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u') Z') (hτ' : τ'.σ = σ) :
    ∃ f : Hom u'.X v.X, IsLinearWithQuasiInverse (X := underlyingSchemeWithAction u') (Y := underlyingSchemeWithAction v) f ∧
      (∃ g' : Hom v.X u'.X, Hom.comp g' f = c.L.mul (underlyingSchemeWithAction u') 3) ∧ Mult (pcl u') (pcl v) f (c.L.l ^ 3) ∧
      c.L.Eqv w (X := underlyingSchemeWithAction u') (Y₁ := underlyingSchemeWithAction v) (Y₂ := underlyingSchemeWithAction u') f (c.L.mul (underlyingSchemeWithAction u') 2) ∧
      (∀ a, a ≠ w → a ≠ c.L.c w →
        c.L.Eqv a (X := underlyingSchemeWithAction u') (Y₁ := underlyingSchemeWithAction v) (Y₂ := Z') f (Hom.comp (c.L.mul Z' 1) τ'.F)) ∧
      (∀ j, c.L.l • Hom.app f _ (show u'.X.Pt (𝟙 _) from u'.u.P j) = c.L.l ^ 2 • (show v.X.Pt (𝟙 _) from v.u.P j)) ∧
      ∀ s, c.L.l • Hom.app f _ (u'.Q s) = c.L.l ^ 2 • v.Q s := by
  obtain ⟨τ, hτ, hτσ⟩ := exTw c hl hσ hN
  have hTy := hFT.1
  have hAt := hTy.toAtW
  obtain ⟨ψ, hψφ⟩ := hAt.qi
  have hψφ' : Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := hψφ
  have A := (K.atPlace₃ _ _ c.L c.D.g T w (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') (underlyingSchemeWithAction u) (pcl u) (pcl u') (pcl u)).2 1 φ hAt
  have hAψ := A.2.2.2.2.2.1 ψ hψφ
  have hQψ := ((K.atPlace₃ _ _ c.L c.D.g T w (underlyingSchemeWithAction u') (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') (pcl u') (pcl u) (pcl u')).2 1 ψ hAψ).1
  have TW := (K.tw _ _ c.L c.D.g T hl).2.2 1 (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) τ
  have hQF := TW.1
  have hφψ : Hom.comp φ ψ = c.L.l ^ 2 • Hom.id u'.X :=
    ((K.dv _ _ c.L c.D.g T).2.2.2.1 (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') φ ψ (c.L.l ^ 2) (pow_pos c.L.prime.pos 2) hAt.lin hψφ').2
  have hEq := hFT.2 (underlyingSchemeWithAction v) τ
  have hFP : ∀ (x : u.X.Pt (𝟙 _)) (x' : v.X.Pt (𝟙 _)), x'.1 ≫ gv = spm σ ≫ x.1 → Hom.app τ.F _ x = x' :=
    fun x x' h => frob_sec τ.frob τ.bc τ.hσ x x' (by rw [hτ, hτσ]; exact h)
  have lv : ∀ (x : u.X.Pt (𝟙 _)) (q : u'.X.Pt (𝟙 _)) (x' : v.X.Pt (𝟙 _)), Hom.app φ _ x = c.L.l • q →
      x'.1 ≫ gv = spm σ ≫ x.1 → c.L.l • Hom.app (Hom.comp τ.F ψ) _ q = c.L.l ^ 2 • x' := by
    intro x q x' h1 h2
    rw [← map_nsmul, ← h1, Hom.comp_app, ← Hom.comp_app ψ φ, hψφ', app_nsmul, app_id, map_nsmul, hFP x x' h2]
  refine ⟨Hom.comp τ.F ψ, (K.dv _ _ c.L c.D.g T).2.2.1 (underlyingSchemeWithAction u') (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) ψ τ.F hQψ hQF, ?_, ?_, ?_, ?_,
    fun j => lv _ _ _ (hLv.1 j) (hN.2.2.2.1 j), fun s => lv _ _ _ (hLv.2 s) (hN.2.2.2.2 s)⟩
  · refine ⟨Hom.comp φ τ.V, ?_⟩
    rw [← comp_assoc', comp_assoc' τ.V, τ.VF, SplitPlaceIdempotents₂.mul, nsmul_comp, id_comp', comp_nsmul, hφψ, smul_smul,
      SplitPlaceIdempotents₂.mul, ← pow_add]
  · have hm := (TW.2.2.2.1 (pcl u)).1
    rw [hτ] at hm
    have := mult_comp hAψ.mult (mult_tr hm (pairing_baseChange_class hN))
    rw [show c.L.l ^ 3 = c.L.l ^ 1 * c.L.l ^ (2 * 1) by ring]
    exact this
  · have hQφ := A.1
    have hφ2 : c.L.HasDegreeAtPlace w (X := underlyingSchemeWithAction u) φ 2 := hTy.dg
    have hF2 := degreeAt_of_equivAt₂ K c.L w hQφ hQF hEq hφ2
    have h8 : c.L.HasDegreeAtPlace w (X := underlyingSchemeWithAction u) (Hom.comp ψ φ) (2 + 6) := by
      rw [hψφ]; exact degreeAt_mul_two_eq_eight K Ht c.L w (underlyingSchemeWithAction u) c.D.g_pos c.D.rk
    have hψ6 := degreeAt_cancel_of_comp K c.L w hQφ hQψ hφ2 h8
    have hf8 := degreeAt_comp₄ K c.L w hQψ hQF hψ6 hF2
    obtain ⟨b, ρ, hb, e⟩ := hEq.1
    have hdv : c.L.DividesAtPlace₂ w (X := underlyingSchemeWithAction u') (Y₁ := underlyingSchemeWithAction u') (Y₂ := underlyingSchemeWithAction v) (c.L.mul (underlyingSchemeWithAction u') 2) (Hom.comp τ.F ψ) :=
      ⟨b, ρ, hb, by rw [← comp_assoc', hQψ.1 b, comp_assoc', e, ← comp_assoc', hφψ]⟩
    exact eqv_symm (equivAt_of_degreeAt_eq_of_dividesAt K c.L w (isQ_mul c.L (underlyingSchemeWithAction u') 2)
      ((K.dv _ _ c.L c.D.g T).2.2.1 (underlyingSchemeWithAction u') (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) ψ τ.F hQψ hQF)
      (degreeAt_mul_two_eq_eight K Ht c.L w (underlyingSchemeWithAction u') c.D.g_pos c.D.rk) hf8 hdv)
  · intro a ha hc
    have TW' := (K.tw _ _ c.L c.D.g T hl).2.2 1 (underlyingSchemeWithAction u') Z' τ'
    have M8 := TW'.2.2.2.2.2.2.2 (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) τ
    obtain ⟨ψ', hM⟩ := M8.1 ψ
    have hC := (M8.2.2 ψ ψ' hM).1
    have hO' : IsActionBaseChange₂ σ (underlyingSchemeWithAction u') Z' τ'.gA := ⟨hτ' ▸ τ'.bc, τ'.lin⟩
    have hO : IsActionBaseChange₂ σ (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) gv := ⟨hN.1, hN.2.1⟩
    have BC := ((K.bc _ _ c.L c.D.g T T σ).2 (underlyingSchemeWithAction u') (underlyingSchemeWithAction u) (underlyingSchemeWithAction u') Z' (underlyingSchemeWithAction v) Z' τ'.gA gv τ'.gA
      hO' hO hO').2.2 ψ ψ' (by rw [← hτ]; exact hM)
    have hQψ' := BC.2.1 hQψ
    have hoff := (BC.2.2.2.2.1 w 1 _ _ hAψ).off a ha hc
    have DV := (K.dv _ _ c.L c.D.g T).2.2.2.2.2
    have hQm := isQ_mul c.L Z' 1
    rw [hC]
    exact ⟨((DV a Z' (underlyingSchemeWithAction v) Z' ψ' _ hQψ' hQm.1).2.1 (underlyingSchemeWithAction u') τ'.F TW'.1).2 hoff.1,
      ((DV a Z' Z' (underlyingSchemeWithAction v) _ ψ' hQm hQψ'.1).2.1 (underlyingSchemeWithAction u') τ'.F TW'.1).2 hoff.2⟩
end side2
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.SG

theorem combine (K : LocalIsogenyCalculus₂) (Ht : Height) (c : Cx) (w : c.D.I) {T : Type} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] (hl : (c.L.l : T) = 0) {σ : T →+* T} (hσ : ∀ a, σ a = a ^ c.L.l) {u₁ u₂ u' v₁ v₂ : NaiveModuliObject₃ c.i T}
    {φ₁ : Hom u₁.X u'.X} {φ₂ : Hom u₂.X u'.X} (h₁ : FTy c w u₁ u' φ₁) (h₂ : FTy c w u₂ u' φ₂)
    (hL₁ : Lvl c.L.l u₁ u' φ₁) (hL₂ : Lvl c.L.l u₂ u' φ₂) {g₁ : v₁.X.A ⟶ u₁.X.A} {g₂ : v₂.X.A ⟶ u₂.X.A}
    (hN₁ : IsBaseChangeUpToBundles σ u₁ v₁ g₁) (hN₂ : IsBaseChangeUpToBundles σ u₂ v₂ g₂) (hP₁ : IsPol (underlyingSchemeWithAction v₁) (pcl v₁) c.i.t)
    (hP₂ : IsPol (underlyingSchemeWithAction v₂) (pcl v₂) c.i.t) :
    ∃ θ : Hom v₁.X v₂.X, IsIso (Hom.m θ) ∧ IsOrderLinearHom v₁.ι v₂.ι θ ∧ Mult (pcl v₁) (pcl v₂) θ 1 ∧
      Lvl (c.L.l ^ 2) v₁ v₂ (c.L.l ^ 2 • θ) := by
  obtain ⟨Z', ⟨τ'⟩⟩ := (K.tw _ _ c.L c.D.g T hl).1 1 (underlyingSchemeWithAction u')
  have hτ' : τ'.σ = σ := RingHom.ext fun a => by rw [τ'.hσ, hσ, pow_one]
  obtain ⟨f₁, hQ₁, ⟨k₁, hk₁⟩, hM₁, hw₁, ho₁, hj₁, hs₁⟩ := side c w K Ht hl hσ h₁ hL₁ hN₁ τ' hτ'
  obtain ⟨f₂, hQ₂, ⟨k₂, hk₂⟩, hM₂, hw₂, ho₂, hj₂, hs₂⟩ := side c w K Ht hl hσ h₂ hL₂ hN₂ τ' hτ'
  have hIso := ((K.fw _ _ c.L c.D.g T w 3 c.i.t (underlyingSchemeWithAction u') (underlyingSchemeWithAction v₁) (underlyingSchemeWithAction v₂) (pcl u') (pcl v₁) (pcl v₂) f₁ f₂
    c.ht hP₁ hP₂).1 k₁ k₂ hQ₁.1 hQ₂.1 hk₁ hk₂ hM₁ hM₂).2 (fun a => by
      by_cases ha : a = w
      · subst ha; exact Or.inl (eqv_trans K c.L a hw₁ (eqv_symm hw₂))
      by_cases hc : a = c.L.c w
      · subst hc; rw [c.L.cc]; exact Or.inr (eqv_trans K c.L w hw₁ (eqv_symm hw₂))
      · exact Or.inl (eqv_trans K c.L a (ho₁ a ha hc) (eqv_symm (ho₂ a ha hc))))
  obtain ⟨θ, hI, hO, hM, hC⟩ := hIso
  refine ⟨θ, hI, hO, hM, fun j => ?_, fun s => ?_⟩
  · rw [app_nsmul, ← map_nsmul, ← hj₁ j, ← hj₂ j, map_nsmul, ← Hom.comp_app, hC]
  · rw [app_nsmul, ← map_nsmul, ← hs₁ s, ← hs₂ s, map_nsmul, ← Hom.comp_app, hC]

end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section cor
variable {κ : Type} [Field κ] {T : Type} [CommRing T] [Algebra κ T] (π : T →ₐ[κ] κ) {g : ℕ}
  {X : AbS T g} {X₀ : AbS κ g} {a : X₀.A ⟶ X.A} (hB : IsBC π.toRingHom X X₀ a)
  {A : Type} [CommRing A] [Algebra κ A] [Algebra T A] (hA : algebraMap T A = (algebraMap κ A).comp π.toRingHom)
include hA

theorem specMap_algebraMap_comp_algHom₂ : spm (algebraMap κ A) ≫ spm π.toRingHom = spm (algebraMap T A) := by rw [specMap_comp_specMap₁₄, hA]

include hB
theorem cor_ex (x : X.P A) : ∃ x₀ : X₀.P A, x₀.1 ≫ a = x.1 :=
  ⟨⟨hB.pb.lift x.1 (spm (algebraMap κ A)) (by rw [x.2, specMap_algebraMap_comp_algHom₂ π hA]), hB.pb.lift_snd _ _ _⟩, hB.pb.lift_fst _ _ _⟩

omit hA in
theorem cor_inj {x₀ y₀ : X₀.P A} {x : X.P A} (h : x₀.1 ≫ a = x.1) (h' : y₀.1 ≫ a = x.1) : x₀ = y₀ :=
  Subtype.ext (hB.pb.hom_ext (h.trans h'.symm) (x₀.2.trans y₀.2.symm))

theorem cor_zero : (0 : X₀.P A).1 ≫ a = (0 : X.P A).1 := by
  obtain ⟨e, he⟩ := _root_.UnitaryShimuraModels.bcPt_holds T κ π.toRingHom g X X₀ a hB (Sp A) (spm (algebraMap κ A))
  have h1 := he 0
  rw [map_zero] at h1
  rw [← h1, _root_.UnitaryShimuraModels.Cl.zero_val, _root_.UnitaryShimuraModels.Cl.zero_val, specMap_algebraMap_comp_algHom₂ π hA]

theorem cor_eq_zero {x₀ : X₀.P A} {x : X.P A} (h : x₀.1 ≫ a = x.1) : x₀ = 0 ↔ x = 0 :=
  ⟨fun h0 => Subtype.ext (by rw [← h, h0, cor_zero π hB hA]),
    fun h0 => cor_inj π hB h (by rw [cor_zero π hB hA, h0])⟩

omit hA in
theorem cor_nsmul (n : ℕ) {x₀ : X₀.P A} {x : X.P A} (h : x₀.1 ≫ a = x.1) : (n • x₀).1 ≫ a = (n • x).1 := by
  obtain ⟨bh, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T κ π.toRingHom g g X X₀ a X X₀ a hB hB
  have hid : bh (Hom.id X) = Hom.id X₀ :=
    ((hb (Hom.id X)).2 (Hom.id X₀) (show 𝟙 _ ≫ a = a ≫ 𝟙 _ by rw [Category.id_comp, Category.comp_id])).symm
  have key := (hb (n • Hom.id X)).1
  rw [map_nsmul, hid] at key
  rw [← app_id _ x₀, ← app_nsmul, ← app_id _ x, ← app_nsmul, Hom.app_val, Hom.app_val, Category.assoc, key,
    ← Category.assoc, h]

end cor
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

theorem frob_ker_field {κ : Type} [Field κ] [IsAlgClosed κ] {l : ℕ} (hp : l.Prime) (hl : (l : κ) = 0) {g : ℕ}
    {X X' : AbS κ g} {gA : X'.A ⟶ X.A} {F : Hom X X'} (hF : IsFrob gA (l ^ 1) F)
    (K : Type) [Field K] [Algebra κ K] [Algebra.IsIntegral κ K] (x : X.P K) (h : Hom.app F _ x = 0) : x = 0 := by
  haveI : CharP K l := (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (algebraMap κ K), hl, map_zero])
  haveI : ExpChar K l := ExpChar.prime hp
  have hσ : ∀ y : K, frobenius K l y = y ^ l ^ 1 := fun y => by rw [frobenius_def, pow_one]
  have hb : Function.Bijective (frobenius K l) := ⟨frobenius_inj K l, fun y => by
    obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ) (K := K)).2 y
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    exact ⟨algebraMap κ K d, by rw [frobenius_def, ← map_pow, hd]⟩⟩
  have hI : IsIso (spm (frobenius K l)) := by
    have e : CommRingCat.ofHom (frobenius K l) = (RingEquiv.ofBijective _ hb).toCommRingCatIso.hom := rfl
    show IsIso (Spec.map (CommRingCat.ofHom (frobenius K l)))
    rw [e]; infer_instance
  have k1 := hF K (frobenius K l) x hσ
  have k0 := hF K (frobenius K l) 0 hσ
  rw [h] at k1
  rw [map_zero] at k0
  exact Subtype.ext ((cancel_epi (spm (frobenius K l))).1 (k1.symm.trans k0))

end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section ring
variable {κ : Type} [Field κ] {T : Type} [CommRing T] [Algebra κ T] (π : T →ₐ[κ] κ)

theorem noeth_T [Module.Finite κ T] : IsNoetherianRing T := isNoetherian_of_isNoetherianRing_of_finite κ T |> fun h =>
  isNoetherian_of_tower κ h

theorem pi_alg (c : κ) : π (algebraMap κ T c) = c := π.commutes c

theorem pi_surj : Function.Surjective π := fun c => ⟨algebraMap κ T c, pi_alg π c⟩

variable [IsLocalRing T]

theorem ker_pi (t : T) : π t = 0 ↔ t ∈ maximalIdeal T := by
  have : (RingHom.ker π.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (pi_surj π)
  rw [← IsLocalRing.eq_maximalIdeal this]; rfl

theorem unit_of_pi {t : T} (h : π t ≠ 0) : IsUnit t := by
  by_contra k
  exact h ((ker_pi π t).2 k)

theorem nil_T [Module.Finite κ T] : ∃ N : ℕ, maximalIdeal T ^ N = ⊥ := by
  have : IsArtinianRing T := IsArtinianRing.of_finite κ T
  have h := IsArtinianRing.isNilpotent_jacobson_bot (R := T)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h

theorem alg_eq {A : Type} [CommRing A] [Algebra κ A] [Algebra T A] [IsScalarTower κ T A]
    (hk : ∀ t ∈ maximalIdeal T, algebraMap T A t = 0) :
    algebraMap T A = (algebraMap κ A).comp π.toRingHom := by
  ext t
  have h : t - algebraMap κ T (π t) ∈ maximalIdeal T := (ker_pi π _).1 (by simp [pi_alg])
  have := hk _ h
  rw [map_sub, sub_eq_zero] at this
  rw [this, ← IsScalarTower.algebraMap_apply]; rfl

end ring

section kw
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {κ : Type} [Field κ] {T : Type}
  [CommRing T] [Algebra κ T] (π : T →ₐ[κ] κ) {g : ℕ} {A : Type} [CommRing A] [Algebra κ A] [Algebra T A]
  (hA : algebraMap T A = (algebraMap κ A).comp π.toRingHom)
include hA

theorem primaryAt_of_baseChange {X : AbelianSchemeWithAction₂ O T g} {X₀ : AbelianSchemeWithAction₂ O κ g} {a : X₀.X.A ⟶ X.X.A} (hX : IsActionBaseChange₂ π.toRingHom X X₀ a) (w : W)
    {x₀ : X₀.X.P A} {x : X.X.P A} (h : x₀.1 ≫ a = x.1) (hp : L.IsPrimaryPoint₂ X w x) : L.IsPrimaryPoint₂ X₀ w x₀ := by
  obtain ⟨n, h1, h2⟩ := hp
  refine ⟨n, (cor_eq_zero π hX.bc hA (cor_nsmul π hX.bc _ h)).2 h1, (cor_eq_zero π hX.bc hA ?_).2 h2⟩
  show (x₀.1 ≫ Hom.m (End.h (X₀.i _))) ≫ a = x.1 ≫ Hom.m _
  rw [Category.assoc, hX.lin, ← Category.assoc, h]

theorem kernelAt_of_baseChange₂ {X Y : AbelianSchemeWithAction₂ O T g} {X₀ Y₀ : AbelianSchemeWithAction₂ O κ g} {a : X₀.X.A ⟶ X.X.A} {b : Y₀.X.A ⟶ Y.X.A}
    (hX : IsActionBaseChange₂ π.toRingHom X X₀ a) (hY : IsActionBaseChange₂ π.toRingHom Y Y₀ b) {f : Hom X.X Y.X} {f₀ : Hom X₀.X Y₀.X}
    (hf : Hom.m f₀ ≫ b = a ≫ Hom.m f) (w : W) {x₀ : X₀.X.P A} {x : X.X.P A} (h : x₀.1 ≫ a = x.1)
    (hk : L.KernelAtPlace₂ w f A x) : L.KernelAtPlace₂ w f₀ A x₀ :=
  ⟨(cor_eq_zero π hY.bc hA (by rw [Hom.app_val, Hom.app_val, Category.assoc, hf, ← Category.assoc, h])).2 hk.1,
    primaryAt_of_baseChange L π hA hX w h hk.2⟩

theorem kernelAt_mul_one_of_baseChange₂ {X : AbelianSchemeWithAction₂ O T g} {X₀ : AbelianSchemeWithAction₂ O κ g} {a : X₀.X.A ⟶ X.X.A} (hX : IsActionBaseChange₂ π.toRingHom X X₀ a) (w : W)
    {x₀ : X₀.X.P A} {x : X.X.P A} (h : x₀.1 ≫ a = x.1) (hk : L.KernelAtPlace₂ w (L.mul X 1) A x) :
    L.KernelAtPlace₂ w (L.mul X₀ 1) A x₀ := by
  refine ⟨?_, primaryAt_of_baseChange L π hA hX w h hk.2⟩
  have := hk.1
  rw [SplitPlaceIdempotents₂.mul, app_nsmul, app_id] at this ⊢
  exact (cor_eq_zero π hX.bc hA (cor_nsmul π hX.bc _ h)).2 this

end kw
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section pmap
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {A B C : Type} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]

theorem pmap_val (h : A →ₐ[R] B) (x : X.P A) : (P.map X h x).1 = spm h.toRingHom ≫ x.1 := rfl

theorem pmap_id (x : X.P A) : P.map X (AlgHom.id R A) x = x := by
  apply Subtype.ext
  rw [pmap_val]
  have : spm (AlgHom.id R A).toRingHom = 𝟙 _ := Spec.map_id _
  rw [this, Category.id_comp]

theorem pmap_comp (h₂ : B →ₐ[R] C) (h₁ : A →ₐ[R] B) (x : X.P A) :
    P.map X (h₂.comp h₁) x = P.map X h₂ (P.map X h₁ x) := by
  apply Subtype.ext
  rw [pmap_val, pmap_val, pmap_val, ← Category.assoc, DerivedPatching.IsogenyCompositionLemmas.specMap_comp_specMap₁₄]
  rfl

theorem app_pmap {g' : ℕ} {Y : AbS R g'} (f : Hom X Y) (h : A →ₐ[R] B) (x : X.P A) :
    Hom.app f _ (P.map X h x) = P.map Y h (Hom.app f _ x) := Hom.app_res _ _ _ _

theorem surj_of_univ {xw : X.P A} {xF : X.P B} [Module.Finite R B] (q : A →ₐ[R] B)
    (inj : ∀ (Z : Type) [CommRing Z] [Algebra R Z] (h h' : B →ₐ[R] Z), P.map X h xF = P.map X h' xF → h = h')
    (hq : P.map X q xw = xF) : Function.Surjective q := by
  have hE : Epi (CommRingCat.ofHom q.toRingHom) := ⟨fun {Z} g₁ g₂ e => by
    let _ : Algebra R Z := (g₁.hom.comp (algebraMap R B)).toAlgebra
    have e' : ∀ y, g₁.hom (q y) = g₂.hom (q y) := fun y => congr(($e).hom y)
    let a₁ : B →ₐ[R] Z := { g₁.hom with commutes' := fun r => rfl }
    have c₂ : ∀ r, g₂.hom (algebraMap R B r) = algebraMap R Z r := fun r => by
      show g₂.hom (algebraMap R B r) = g₁.hom (algebraMap R B r)
      rw [← q.commutes r]; exact (e' _).symm
    let a₂ : B →ₐ[R] Z := { g₂.hom with commutes' := c₂ }
    have hc : a₁.comp q = a₂.comp q := AlgHom.ext e'
    have h12 : a₁ = a₂ := inj Z a₁ a₂ (by rw [← hq, ← pmap_comp, ← pmap_comp, hc])
    ext y
    exact congr($h12 y)⟩
  have hf : (CommRingCat.ofHom q.toRingHom).hom.Finite := by
    refine RingHom.Finite.of_comp_finite (f := algebraMap R A) ?_
    have : (CommRingCat.ofHom q.toRingHom).hom.comp (algebraMap R A) = algebraMap R B := q.comp_algebraMap
    rw [this]
    exact RingHom.finite_algebraMap.2 inferInstance
  exact RingHom.surjective_of_epi_of_finite _ hf

theorem inf_le_mul (q : A →ₐ[R] B) (hs : Function.Surjective q) [Module.Projective R B] (m : Ideal R) :
    m.map (algebraMap R A) ⊓ RingHom.ker q ≤ m.map (algebraMap R A) * RingHom.ker q := by
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property q.toLinearMap LinearMap.id hs
  have hq : ∀ z, q (s z) = z := fun z => congr($hs' z)
  let Pj : A →ₗ[R] A := LinearMap.id - s ∘ₗ q.toLinearMap
  have hPI : ∀ z, Pj z ∈ RingHom.ker q := fun z => by
    simp [Pj, RingHom.mem_ker, hq]
  rintro y ⟨hyJ, hyI⟩
  have hy : y ∈ m • (⊤ : Submodule R A) := by rw [Ideal.smul_top_eq_map]; exact hyJ
  have h2 : Pj y ∈ (m • (⊤ : Submodule R A)).map Pj := Submodule.mem_map_of_mem hy
  rw [Submodule.map_smul''] at h2
  have hPy : Pj y = y := by
    have : q y = 0 := hyI
    simp [Pj, this]
  rw [hPy] at h2
  have h3 : m • (⊤ : Submodule R A).map Pj ≤ (m.map (algebraMap R A) * RingHom.ker q).restrictScalars R := by
    refine Submodule.smul_le.2 fun c hc z hz => ?_
    obtain ⟨z', -, rfl⟩ := hz
    rw [Submodule.restrictScalars_mem, Algebra.smul_def]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hc) (hPI z')
  exact h3 h2

end pmap
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

theorem exists_kill {κ B : Type} [Field κ] [CommRing B] [IsNoetherianRing B] (χ : B →+* κ) (I J : Ideal B) (N : ℕ)
    (hJN : J ^ N = ⊥) (hIJ : J ⊓ I ≤ J * I) (h : ∀ y ∈ I, ∃ t, χ t ≠ 0 ∧ t * y ∈ J) :
    ∃ t, χ t ≠ 0 ∧ ∀ y ∈ I, t * y = 0 := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! tf htf using h
  have hSI : ∀ y ∈ S, y ∈ I := fun y hy => hS ▸ Submodule.subset_span hy
  set t₀ := ∏ y ∈ S, tf y with ht₀
  have h0 : χ t₀ ≠ 0 := by
    rw [ht₀, map_prod, Finset.prod_ne_zero_iff]
    exact fun y hy => (htf y (hSI y hy)).1
  have hgen : ∀ y ∈ S, t₀ * y ∈ J * I := fun y hy => by
    rw [ht₀, ← Finset.mul_prod_erase S tf hy, mul_comm (tf y), mul_assoc]
    exact Ideal.mul_mem_left _ _ (hIJ ⟨(htf y (hSI y hy)).2, Ideal.mul_mem_left _ _ (hSI y hy)⟩)
  have hall : ∀ y ∈ I, t₀ * y ∈ J * I := fun y hy => by
    rw [← hS] at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
  have hY : Ideal.span {t₀} * I ≤ J * I := by
    refine Ideal.mul_le.2 fun r hr s hs => ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hall s hs)
  have hn : ∀ n : ℕ, Ideal.span {t₀} ^ n * I ≤ J ^ n * I := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      calc Ideal.span {t₀} ^ (n + 1) * I = Ideal.span {t₀} ^ n * (Ideal.span {t₀} * I) := by ring
        _ ≤ Ideal.span {t₀} ^ n * (J * I) := Ideal.mul_mono_right hY
        _ = J * (Ideal.span {t₀} ^ n * I) := by ring
        _ ≤ J * (J ^ n * I) := Ideal.mul_mono_right ih
        _ = J ^ (n + 1) * I := by ring
  refine ⟨t₀ ^ N, by rw [map_pow]; exact pow_ne_zero _ h0, fun y hy => ?_⟩
  have := hn N (Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t₀) N) hy)
  rw [hJN, Submodule.bot_mul] at this
  exact (Ideal.mem_bot).1 this

end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {T : Type} [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ)

theorem loc_kill (K : LocalIsogenyCalculus₂) (NC : NilCalc) (w : W) (X X' : AbelianSchemeWithAction₂ O T g) (X₀ : AbelianSchemeWithAction₂ O κ g) (a : X₀.X.A ⟶ X.X.A)
    (τ : L.FrobeniusTwist₂ 1 X X') (hl : (L.l : κ) = 0) (hX : IsActionBaseChange₂ π.toRingHom X X₀ a) (hRk : L.HasHeightFourDimensionTwo X₀) (hOrd : L.IsOrdinaryAt₂ w X₀)
    {Bw BF : Type} [CommRing Bw] [Algebra T Bw] [Module.Finite T Bw] [CommRing BF] [Algebra T BF]
    (xw : X.X.P Bw) (xF : X.X.P BF)
    (Uw : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace₂ w (L.mul X 1) A x ↔ ∃ h : Bw →ₐ[T] A, P.map X.X h xw = x)
    (Iw : ∀ (A : Type) [CommRing A] [Algebra T A] (h h' : Bw →ₐ[T] A), P.map X.X h xw = P.map X.X h' xw → h = h')
    (UF : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace₂ w τ.F A x ↔ ∃ h : BF →ₐ[T] A, P.map X.X h xF = x)
    (q : Bw →ₐ[T] BF) (hq : P.map X.X q xw = xF) (ε : Bw →ₐ[T] T) (hε : P.map X.X ε xw = 0) (y : Bw) (hy : q y = 0) :
    ∃ t : Bw, π (ε t) ≠ 0 ∧ t * y ∈ (maximalIdeal T).map (algebraMap T Bw) := by
  have hlT : (L.l : T) = 0 := by rw [← map_natCast (algebraMap κ T), hl, map_zero]
  haveI := noeth_T (κ := κ) (T := T)
  letI iκ : Algebra κ Bw := ((algebraMap T Bw).comp (algebraMap κ T)).toAlgebra
  haveI : IsScalarTower κ T Bw := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite κ Bw := Module.Finite.trans T Bw
  set J : Ideal Bw := (maximalIdeal T).map (algebraMap T Bw) with hJ
  let χ : Bw →+* κ := π.toRingHom.comp ε.toRingHom
  have hχ1 : ∀ c : T, χ (algebraMap T Bw c) = π c := fun c => by
    show π (ε (algebraMap T Bw c)) = π c
    rw [ε.commutes]; rfl
  have hχJ : ∀ b ∈ J, χ b = 0 := by
    have : J ≤ RingHom.ker χ := Ideal.map_le_iff_le_comap.2 fun c hc => by
      show χ (algebraMap T Bw c) = 0
      rw [hχ1]; exact (ker_pi π c).2 hc
    exact fun b hb => this hb
  let χb : (Bw ⧸ J) →+* κ := Ideal.Quotient.lift J χ hχJ
  have hχb : ∀ b, χb (Ideal.Quotient.mk J b) = χ b := fun b => Ideal.Quotient.lift_mk J χ hχJ
  have hχs : Function.Surjective χb := fun c => ⟨Ideal.Quotient.mk J (algebraMap T Bw (algebraMap κ T c)), by
    rw [hχb, hχ1, pi_alg]⟩
  let 𝔫 : Ideal (Bw ⧸ J) := RingHom.ker χb
  haveI h𝔫 : 𝔫.IsMaximal := RingHom.ker_isMaximal_of_surjective χb hχs
  haveI : 𝔫.IsPrime := h𝔫.isPrime
  let A₀ := Localization.AtPrime 𝔫
  haveI : IsArtinianRing (Bw ⧸ J) := IsArtinianRing.of_finite κ _
  have hsurj : Function.Surjective (algebraMap (Bw ⧸ J) A₀) := IsArtinianRing.localization_surjective 𝔫.primeCompl A₀
  haveI : Module.Finite κ A₀ :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom κ (Bw ⧸ J) A₀).toLinearMap hsurj
  have hk : ∀ t ∈ maximalIdeal T, algebraMap T A₀ t = 0 := fun t ht => by
    have e : algebraMap T (Bw ⧸ J) t = Ideal.Quotient.mk J (algebraMap T Bw t) := rfl
    rw [IsScalarTower.algebraMap_apply T (Bw ⧸ J) A₀, e,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ht), map_zero]
  have hA := alg_eq π hk
  let ι₀ : Bw →ₐ[T] A₀ := (IsScalarTower.toAlgHom T (Bw ⧸ J) A₀).comp (Ideal.Quotient.mkₐ T J)
  have hι : ∀ b, ι₀ b = algebraMap (Bw ⧸ J) A₀ (Ideal.Quotient.mk J b) := fun b => rfl
  let xA : X.X.P A₀ := P.map X.X ι₀ xw
  have hKW : L.KernelAtPlace₂ w (L.mul X 1) A₀ xA := (Uw A₀ xA).2 ⟨ι₀, rfl⟩
  obtain ⟨x₀, hx₀⟩ := cor_ex π hX.bc hA xA
  have hK₀ := kernelAt_mul_one_of_baseChange₂ L π hA hX w hx₀ hKW
  have hun : ∀ s : 𝔫.primeCompl, IsUnit (χb s) := fun s => isUnit_iff_ne_zero.2 s.2
  let ρr : A₀ →+* κ := IsLocalization.lift hun
  have hρ : ∀ b, ρr (algebraMap (Bw ⧸ J) A₀ b) = χb b := fun b => IsLocalization.lift_eq hun b
  have hρc : ∀ c : κ, ρr (algebraMap κ A₀ c) = c := fun c => by
    rw [IsScalarTower.algebraMap_apply κ (Bw ⧸ J) A₀, hρ]
    have e : algebraMap κ (Bw ⧸ J) c = Ideal.Quotient.mk J (algebraMap T Bw (algebraMap κ T c)) := rfl
    rw [e, hχb, hχ1, pi_alg]
  let ρ : A₀ →ₐ[κ] κ := { ρr with commutes' := hρc }
  letI iT : Algebra T κ := π.toRingHom.toAlgebra
  have hAκ : algebraMap T κ = (algebraMap κ κ).comp π.toRingHom := rfl
  let πA : T →ₐ[T] κ := Algebra.ofId T κ
  have hred : P.map X₀.X ρ x₀ = 0 := by
    refine (cor_eq_zero π hX.bc hAκ (x := P.map X.X (πA.comp ε) xw) ?_).2 ?_
    · have e : ρ.toRingHom.comp ι₀.toRingHom = (πA.comp ε).toRingHom := RingHom.ext fun b => by
        show ρr (ι₀ b) = π (ε b)
        rw [hι, hρ, hχb]; rfl
      rw [pmap_val, Category.assoc, hx₀, pmap_val, pmap_val, ← Category.assoc, DerivedPatching.IsogenyCompositionLemmas.specMap_comp_specMap₁₄, e]
    · rw [pmap_comp, hε, map_zero]
  obtain ⟨X₀'', ⟨τ₀⟩⟩ := (K.tw O W L g κ hl).1 1 X₀
  obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds κ g X₀''.X
  have hF₀ := ((NC O W L g κ hl w X₀ hRk).2.1 X₀'' τ₀ d).2.2.2 hOrd A₀ x₀ ρ hK₀ hred
  have BC := K.bc O W L g T κ π.toRingHom
  obtain ⟨X'₀, b', hb'⟩ := BC.1 X'
  obtain ⟨e', he', -, hFe, -⟩ := (BC.2 X X' X X₀ X'₀ X₀ a b' a hX hb' hX).2.1 hlT 1 τ X₀'' τ₀
  have hFx : Hom.app τ.F _ xA = 0 := (cor_eq_zero π he'.bc hA (by
    rw [Hom.app_val, Hom.app_val, Category.assoc, hFe, ← Category.assoc, hx₀])).1 hF₀
  obtain ⟨k, hk'⟩ := (UF A₀ xA).1 ⟨hFx, hKW.2⟩
  have hι' : ι₀ = k.comp q := Iw A₀ _ _ (by
    show xA = P.map X.X (k.comp q) xw
    rw [pmap_comp k q, hq, hk'])
  have hy0 : algebraMap (Bw ⧸ J) A₀ (Ideal.Quotient.mk J y) = 0 := by
    rw [← hι, hι']
    show k (q y) = 0
    rw [hy, map_zero]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff 𝔫.primeCompl A₀ _).1 hy0
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective m
  refine ⟨t, fun h => hm ?_, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_mul]; exact hm0)⟩
  show χb _ = 0
  rw [hχb]; exact h

end
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {T : Type} [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ)

theorem ordConn (K : LocalIsogenyCalculus₂) (NC : NilCalc) (w : W) (X X' : AbelianSchemeWithAction₂ O T g) (X₀ : AbelianSchemeWithAction₂ O κ g) (a : X₀.X.A ⟶ X.X.A)
    (τ : L.FrobeniusTwist₂ 1 X X') (hl : (L.l : κ) = 0) (hX : IsActionBaseChange₂ π.toRingHom X X₀ a) (hRk : L.HasHeightFourDimensionTwo X₀) (hOrd : L.IsOrdinaryAt₂ w X₀)
    (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A) (hx : L.KernelAtPlace₂ w (L.mul X 1) A x)
    (hred : ∀ M : Ideal A, M.IsMaximal → P.map X.X (Ideal.Quotient.mkₐ T M) x = 0) : Hom.app τ.F _ x = 0 := by
  have hlT : (L.l : T) = 0 := by rw [← map_natCast (algebraMap κ T), hl, map_zero]
  have := noeth_T (κ := κ) (T := T)
  have hQF := ((K.tw O W L g T hlT).2.2 1 X X' τ).1
  obtain ⟨d, hd⟩ := (K.dg O W L g T w X X X (L.mul X 1) (isQ_mul L X 1)).1
  obtain ⟨d', hd'⟩ := (K.dg O W L g T w X X' X τ.F hQF).1
  obtain ⟨Bw, _, _, xw, finw, freew, -, U⟩ := hd
  obtain ⟨BF, _, _, xF, finF, freeF, -, V⟩ := hd'
  have Uw : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace₂ w (L.mul X 1) A x ↔ ∃ h : Bw →ₐ[T] A, P.map X.X h xw = x := fun A _ _ x => (U A x).1
  have Iw : ∀ (A : Type) [CommRing A] [Algebra T A] (h h' : Bw →ₐ[T] A), P.map X.X h xw = P.map X.X h' xw → h = h' :=
    fun A _ _ => (U A 0).2
  have UF : ∀ (A : Type) [CommRing A] [Algebra T A] (x : X.X.P A),
      L.KernelAtPlace₂ w τ.F A x ↔ ∃ h : BF →ₐ[T] A, P.map X.X h xF = x := fun A _ _ x => (V A x).1
  have hFK : L.KernelAtPlace₂ w τ.F BF xF := (UF BF xF).2 ⟨AlgHom.id T BF, pmap_id xF⟩
  have hM1 : L.KernelAtPlace₂ w (L.mul X 1) BF xF := ⟨by rw [← τ.VF, Hom.comp_app, hFK.1, map_zero], hFK.2⟩
  obtain ⟨q, hq⟩ := (Uw BF xF).1 hM1
  have hs : Function.Surjective q := surj_of_univ q (fun Z _ _ => (V Z 0).2) hq
  have hIJ := inf_le_mul q hs (maximalIdeal T)
  have : IsNoetherianRing Bw := isNoetherian_of_tower T (isNoetherian_of_isNoetherianRing_of_finite T Bw)
  have h0 : L.KernelAtPlace₂ w (L.mul X 1) T (0 : X.X.P T) := ⟨map_zero _, 0, by simp, map_zero _⟩
  obtain ⟨ε, hε⟩ := (Uw T 0).1 h0
  obtain ⟨N, hN⟩ := nil_T (κ := κ) (T := T)
  have hJN : ((maximalIdeal T).map (algebraMap T Bw)) ^ N = ⊥ := by rw [← Ideal.map_pow, hN, Ideal.map_bot]
  obtain ⟨t, ht, hkill⟩ := exists_kill (π.toRingHom.comp ε.toRingHom) (RingHom.ker q) _ N hJN hIJ
    (fun y hy => loc_kill L π K NC w X X' X₀ a τ hl hX hRk hOrd xw xF Uw Iw UF q hq ε hε y hy)
  obtain ⟨h, hh⟩ := (Uw A x).1 hx
  have hu : IsUnit (h t) := by
    by_contra hn
    obtain ⟨M, hM, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    have e : (Ideal.Quotient.mkₐ T M).comp h = (Algebra.ofId T (A ⧸ M)).comp ε :=
      Iw _ _ _ (by rw [pmap_comp, hh, hred M hM, pmap_comp, hε, map_zero])
    have e1 : Ideal.Quotient.mk M (h t) = algebraMap T (A ⧸ M) (ε t) := congr($e t)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem] at e1
    have hu' : IsUnit (algebraMap T (A ⧸ M) (ε t)) := (unit_of_pi π ht).map (algebraMap T (A ⧸ M))
    rw [← e1] at hu'
    haveI := Ideal.Quotient.nontrivial_iff.2 hM.ne_top
    exact not_isUnit_zero hu'
  have hk : ∀ y ∈ RingHom.ker q, h y = 0 := fun y hy => by
    have e : h t * h y = 0 := by rw [← map_mul, hkill y hy, map_zero]
    exact (hu.mul_right_eq_zero).1 e
  let k : BF →ₐ[T] A := (Ideal.Quotient.liftₐ (RingHom.ker q) h hk).comp
    (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toAlgHom
  have hkq : k.comp q = h := AlgHom.ext fun y => by
    show Ideal.Quotient.liftₐ (RingHom.ker q) h hk ((Ideal.quotientKerAlgEquivOfSurjective hs).symm (q y)) = h y
    rw [show (Ideal.quotientKerAlgEquivOfSurjective hs).symm (q y) = Ideal.Quotient.mk _ y from
      (AlgEquiv.symm_apply_eq _).2 rfl]
    rfl
  rw [← hh, ← hkq, pmap_comp, hq, app_pmap, hFK.1, map_zero]

end
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.IsogenyCompositionLemmas
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {T : Type} [CommRing T] [IsLocalRing T] [Algebra κ T]
  [Module.Finite κ T] (π : T →ₐ[κ] κ)

theorem field_zero (K : LocalIsogenyCalculus₂) (w : W) {X Y : AbelianSchemeWithAction₂ O T g} {X₀ Y₀ X₂ : AbelianSchemeWithAction₂ O κ g} {a : X₀.X.A ⟶ X.X.A}
    {b : Y₀.X.A ⟶ Y.X.A} {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {c₁ : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A} {φ : Hom X.X Y.X}
    {φ₀ : Hom X₀.X Y₀.X} (τ₀ : L.FrobeniusTwist₂ 1 X₀ X₂) (hl : (L.l : κ) = 0) (hX : IsActionBaseChange₂ π.toRingHom X X₀ a)
    (hY : IsActionBaseChange₂ π.toRingHom Y Y₀ b) (hφ : Hom.m φ₀ ≫ b = a ≫ Hom.m φ) (hFT : L.IsFrobeniusType₂ w c₀ c₁ φ₀)
    (F : Type) [Field F] [Algebra T F] [Algebra κ F] [IsScalarTower κ T F] [Algebra.IsIntegral κ F]
    (x : X.X.P F) (hk : L.KernelAtPlace₂ w φ F x) : x = 0 := by
  have hkm : ∀ t ∈ maximalIdeal T, algebraMap T F t = 0 := fun t ht => by
    obtain ⟨N, hN⟩ := nil_T (κ := κ) (T := T)
    have h1 : t ^ N ∈ maximalIdeal T ^ N := Ideal.pow_mem_pow ht N
    rw [hN, Ideal.mem_bot] at h1
    have h2 : (algebraMap T F t) ^ N = 0 := by rw [← map_pow, h1, map_zero]
    exact IsReduced.eq_zero _ ⟨N, h2⟩
  have hA := alg_eq π hkm
  obtain ⟨x₀, hx₀⟩ := cor_ex π hX.bc hA x
  have hk₀ := kernelAt_of_baseChange₂ L π hA hX hY hφ w hx₀ hk
  have hQφ₀ : IsLinearWithQuasiInverse φ₀ := ((K.atPlace₃ O W L g κ w X₀ Y₀ X₀ c₀ c₁ c₀).2 1 φ₀ hFT.1.toAtW).1
  have hQF₀ := ((K.tw O W L g κ hl).2.2 1 X₀ X₂ τ₀).1
  have hDV := ((K.dv O W L g κ).2.2.2.2.2 w X₀ Y₀ X₂ φ₀ τ₀.F hQφ₀ hQF₀.1).1.1 (hFT.2 X₂ τ₀).1
  have h0 := frob_ker_field L.prime hl τ₀.frob F x₀ (hDV F x₀ hk₀).1
  exact (cor_eq_zero π hX.bc hA hx₀).1 h0

end
end DerivedPatching.IsogenyCompositionLemmas
end
end
section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.SG DerivedPatching.IsogenyCompositionLemmas

theorem MiddleDegreeVanishing.HeckeCorrespondence.frF (K : LocalIsogenyCalculus₂) (Ht : Height) (OA : ObjAt) : FrobeniusRadicial₂ := by
  intro c w J Φ T _ _ _ _ σ x₁ x₂ hσ h₁ h₂ hF
  have hl : (c.L.l : T) = 0 := by rw [← map_natCast (algebraMap c.κ T), l_zero, map_zero]
  have hT := OA c.toCx
  have hx' : (x₁ ≫ Φ.F) ≫ c.A.fs = spm (algebraMap c.κ T) := by rw [Category.assoc, Φ.ov, h₁]
  obtain ⟨u₁, hu₁⟩ := hT.1 T (c.sT T) (x₁ ≫ c.ia) (by rw [Category.assoc]; exact pt_f c x₁ h₁)
  obtain ⟨u₂, hu₂⟩ := hT.1 T (c.sT T) (x₂ ≫ c.ia) (by rw [Category.assoc]; exact pt_f c x₂ h₂)
  obtain ⟨u', hu'⟩ := hT.1 T (c.sT T) ((x₁ ≫ Φ.F) ≫ c.ia) (by rw [Category.assoc]; exact pt_f c _ hx')
  have e₂ : ∀ x : Sp T ⟶ c.A.Xs, (x ≫ Φ.sF) ≫ J.c₂ = x ≫ c.ia := fun x => by rw [Category.assoc, Φ.s₂]
  have e₁ : ∀ x : Sp T ⟶ c.A.Xs, (x ≫ Φ.sF) ≫ J.c₁ = (x ≫ Φ.F) ≫ c.ia := fun x => by
    rw [Category.assoc, Φ.s₁, Category.assoc]
  obtain ⟨φ₁, hR₁⟩ := J.ex (c.sT T) (x₁ ≫ Φ.sF) u₁ u' (by rw [e₂]; exact hu₁) (by rw [e₁]; exact hu')
  obtain ⟨φ₂, hR₂⟩ := J.ex (c.sT T) (x₂ ≫ Φ.sF) u₂ u' (by rw [e₂]; exact hu₂) (by rw [e₁, ← hF]; exact hu')
  have hy : ∀ x : Sp T ⟶ c.A.Xs, x ≫ c.A.fs = spm (algebraMap c.κ T) →
      (spm σ ≫ x ≫ c.ia) ≫ c.S.f = spm (σ.comp (c.sT T)) := fun x h => by
    rw [Category.assoc, Category.assoc, pt_f c x h, DerivedPatching.IsogenyCompositionLemmas.specMap_comp_specMap₁₄]
  obtain ⟨v₁, hv₁⟩ := hT.1 T (σ.comp (c.sT T)) _ (hy x₁ h₁)
  obtain ⟨v₂, hv₂⟩ := hT.1 T (σ.comp (c.sT T)) _ (hy x₂ h₂)
  obtain ⟨g₁, hN₁⟩ := (hT.2.2.1 T T (c.sT T) σ _ u₁ v₁ hu₁).1 hv₁
  obtain ⟨g₂, hN₂⟩ := (hT.2.2.1 T T (c.sT T) σ _ u₂ v₂ hu₂).1 hv₂
  obtain ⟨θ, hI, hO, hM, hLv⟩ := combine K Ht c.toCx w hl hσ (Φ.ft T x₁ u₁ u' φ₁ hR₁) (Φ.ft T x₂ u₂ u' φ₂ hR₂)
    (J.atPlace₃ hR₁).2.1 (J.atPlace₃ hR₂).2.1 hN₁ hN₂ (hT.2.2.2.1 T _ _ v₁ hv₁).2.2 (hT.2.2.2.1 T _ _ v₂ hv₂).2.2
  have := (hT.2.2.2.2.1 T _ _ _ v₁ v₂ θ 2 hv₁ hv₂ hI hO hM hLv).1
  exact specialFibre_hom_ext₃ c _ _ (by simpa only [Category.assoc] using this) (by rw [Category.assoc, Category.assoc, h₁, h₂])

theorem MiddleDegreeVanishing.HeckeCorrespondence.fOpen (K : LocalIsogenyCalculus₂) (NC : NilCalc) (RC : RkCalc) : KernelConditionOpenAtOrdinary := by
  intro O _ _ _ _ _ W _ L g κ _ _ T _ _ _ _ π w X Y X₀ Y₀ a b c c' φ φ₀ hl hX hY hφ hRk hOrd hTy hFT
  refine ⟨hTy, fun X' τ => ?_⟩
  have hlT : (L.l : T) = 0 := by rw [← map_natCast (algebraMap κ T), hl, map_zero]
  have := noeth_T (κ := κ) (T := T)
  have hQφ : IsLinearWithQuasiInverse φ := ((K.atPlace₃ O W L g T w X Y X c c' c).2 1 φ hTy.toAtW).1
  have hQF := ((K.tw O W L g T hlT).2.2 1 X X' τ).1
  obtain ⟨X₂, ⟨τ₀⟩⟩ := (K.tw O W L g κ hl).1 1 X₀
  have hQF₀ := ((K.tw O W L g κ hl).2.2 1 X₀ X₂ τ₀).1
  have BC := K.bc O W L g T κ π.toRingHom
  obtain ⟨X'₀, b', hb'⟩ := BC.1 X'
  obtain ⟨e', he', -, hFe, -⟩ := (BC.2 X X' X X₀ X'₀ X₀ a b' a hX hb' hX).2.1 hlT 1 τ X₂ τ₀
  have hφ2 : L.HasDegreeAtPlace w φ 2 := hTy.dg
  obtain ⟨d, hd⟩ := (K.dg O W L g T w X X' X τ.F hQF).1
  have hd₀ := ((BC.2 X X' X X₀ X₂ X₀ a e' a hX he' hX).2.2 τ.F τ₀.F hFe).2.2.2.1 w d inferInstance hd
  have hR := ((RC O W L g κ hl X₀).2 hRk).2.2 w 1 X₂ τ₀
  have hd2 : d = 2 * 1 := (K.dg O W L g κ w X₀ X₂ X₀ τ₀.F hQF₀).2.1 d (2 * 1) hd₀ hR.1
  have hF2 : L.HasDegreeAtPlace w τ.F 2 := by
    subst hd2
    exact hd
  have hKW1 := ((K.dv O W L g T).2.2.2.2.2 w X Y X φ (L.mul X 1) hQφ (isQ_mul L X 1).1).1.1 hTy.dv
  obtain ⟨B, _, _, xφ, finφ, freeφ, -, U⟩ := id hφ2
  have hxφ : L.KernelAtPlace₂ w φ B xφ := ((U B xφ).1).2 ⟨AlgHom.id T B, pmap_id xφ⟩
  have hred : ∀ M : Ideal B, M.IsMaximal → P.map X.X (Ideal.Quotient.mkₐ T M) xφ = 0 := fun M hM => by
    letI iκ : Algebra κ B := ((algebraMap T B).comp (algebraMap κ T)).toAlgebra
    haveI : IsScalarTower κ T B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Module.Finite κ B := Module.Finite.trans T B
    letI : Field (B ⧸ M) := Ideal.Quotient.field M
    haveI : Module.Finite κ (B ⧸ M) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ M).toLinearMap
      Ideal.Quotient.mk_surjective
    exact field_zero L π K w τ₀ hl hX hY hφ hFT (B ⧸ M) _ ((U _ _).1.2 ⟨_, rfl⟩)
  have hF0 := ordConn L π K NC w X X' X₀ a τ hl hX hRk hOrd B xφ (hKW1 B xφ hxφ) hred
  have hle : (L.KernelAtPlace₂ w φ).le (L.KernelAtPlace₂ w τ.F) := fun A _ _ x hx => by
    obtain ⟨h, rfl⟩ := (U A x).1.1 hx
    exact ⟨by rw [app_pmap, hF0, map_zero], hx.2⟩
  exact equivAt_of_degreeAt_eq_of_dividesAt K L w hQφ hQF hφ2 hF2
    (((K.dv O W L g T).2.2.2.2.2 w X Y X' φ τ.F hQφ hQF.1).1.2 hle)

end
end
