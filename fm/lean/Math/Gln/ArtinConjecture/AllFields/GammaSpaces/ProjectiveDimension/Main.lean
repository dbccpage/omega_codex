import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.PermutationLattice
import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.Sequences
import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.BorelHomotopyOrbits
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
open FiniteProjectiveDimension₂

section
variable {R I : Type} [CommRing R] [SmallCategory I] {S T : ShortComplex (I ⥤ ChainComplex (ModuleCat.{0} R) ℕ)}
  {P Q : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {f : P ⟶ Q}

scoped instance : (pack R I (.down ℕ)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

theorem shortExact_pack (hS : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact) : (S.map (pack R I _)).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => shortExact_of_app fun i => (hS i).map_of_exact (eval _ _ n)

theorem finPd_shortExact (hS : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact)
    (hT : ∀ i, (T.map ((evaluation _ _).obj i)).ShortExact) (u : S ⟶ T) :
    (ConeFiniteProjDim u.τ₂ → ConeFiniteProjDim u.τ₃ → ConeFiniteProjDim u.τ₁) ∧ (ConeFiniteProjDim u.τ₁ → ConeFiniteProjDim u.τ₃ → ConeFiniteProjDim u.τ₂) ∧ (ConeFiniteProjDim u.τ₁ → ConeFiniteProjDim u.τ₂ → ConeFiniteProjDim u.τ₃) :=
  derivedConeFiniteProjDim_shortExact (shortExact_pack hS) (shortExact_pack hT) ((pack R I _).mapShortComplex.map u)

lemma quasiIsoAt_pack (n : ℕ) : QuasiIsoAt ((pack R I _).map f) n ↔ ∀ i, QuasiIsoAt (f.app i) n := quasiIsoAt_iff_evaluation _ n

theorem quasiIsoAt_of_finPd (h : ConeFiniteProjDim f) : ∃ d, ∀ n, d < n → ∀ i, QuasiIsoAt (f.app i) n := by
  obtain ⟨N, hN⟩ := exists_isCone ((pack R I _).map f)
  obtain ⟨d, hd⟩ := (cone_derivedConeFiniteProjDim_iff hN).1 h
  exact ⟨d, fun n hn => (quasiIsoAt_pack n).1 (cone_quasiIsoAt hN n (exactAt_of_extZero (hd n hn)) (exactAt_of_extZero (hd _ (by omega))))⟩
end

section
variable {A B : Type 1} [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B] {K L : ChainComplex A ℕ} {f : K ⟶ L} {Z : A} {b a : ℕ}

def IsConeSyzygy (b a : ℕ) (Z : A) (f : K ⟶ L) : Prop := ∃ N, IsCone f N ∧ Red b a Z N

lemma IsConeSyzygy.map (h : IsConeSyzygy b a Z f) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ P, Projective P → Projective (F.obj P)) : IsConeSyzygy b a (F.obj Z) ((F.mapHomologicalComplex _).map f) :=
  let ⟨_, h1, h2⟩ := h; ⟨_, (good_map F).isCone h1, h2.map F hF⟩

lemma IsConeSyzygy.iff [HasDerivedCategory.{1} A] (h : IsConeSyzygy b a Z f) : DerivedConeFiniteProjDim (der.map f) ↔ ∃ r, HasProjectiveDimensionLT Z (r + 1) :=
  let ⟨_, h1, h2⟩ := h; (cone_derivedConeFiniteProjDim_iff h1).trans h2.exists_projDimLE_iff_hasProjectiveDimensionLT
end

variable {k : Type} [Field k] {Γ : Type} [Group Γ] {I : Type} [SmallCategory I] {b a : ℕ}

lemma exists_syzygy_of_quasiIsoAt {P Q : I ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q) (hab : b ≤ a + 1) (hb : ∀ n < b, ∀ i, QuasiIsoAt (f.app i) n)
    (ha : ∀ n, a < n → ∀ i, QuasiIsoAt (f.app i) n) : ∃ Z, IsConeSyzygy b (a + 1) Z ((pack k I _).map f) := by
  simp only [← quasiIsoAt_pack] at ha hb
  obtain ⟨N, hN⟩ := exists_isCone ((pack k I _).map f)
  obtain ⟨Z, hZ⟩ := exists_red hab N (fun n hn => cone_exactAt hN n (hb n hn) fun m e => hb m (by omega))
    fun n hn => cone_exactAt hN n (ha n (by omega)) fun m e => ha m (by omega)
  exact ⟨Z, N, hN, hZ⟩

def ActsFreely (u : SingleObj Γ ⥤ I) : Prop := ∀ j (a : j ⟶ u.obj (.star Γ)) g g', a ≫ u.map (arr g) = a ≫ u.map (arr g') → g = g'

lemma actsFreely {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Injective u) : ActsFreely u.toFunctor :=
  fun _ _ _ _ h => hu (mul_right_cancel (G := Γ) h)

lemma actsFreely_cyc (c : Γ) : ActsFreely (cyc c) := actsFreely _ Subtype.val_injective

lemma IsConeSyzygy.res {P Q : I ⥤ ChainComplex (ModuleCat.{0} k) ℕ} {f : P ⟶ Q} {Z} (h : IsConeSyzygy b a Z ((pack k I _).map f)) {u : SingleObj Γ ⥤ I}
    (hu : ActsFreely u) : IsConeSyzygy b a (u ⋙ Z) ((pack k _ _).map (Functor.whiskerLeft u f)) :=
  h.map ((Functor.whiskeringLeft _ _ _).obj u) (projective_res u hu)

variable {P Q : SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ} {f : P ⟶ Q}

lemma IsConeSyzygy.finPd {Z} (h : IsConeSyzygy b a Z ((pack k _ _).map f)) (_ : Projective Z) : ConeFiniteProjDim f := h.iff.2 ⟨0, inferInstanceAs (HasProjectiveDimensionLT Z 1)⟩

lemma IsConeSyzygy.projective [Finite Γ] {Z} (h : IsConeSyzygy b a Z ((pack k _ _).map f)) (hf : ConeFiniteProjDim f) : Projective Z :=
  let ⟨_, h⟩ := h.iff.1 hf; projective_of_dim h

lemma exists_syzygy_zero_of_quasiIsoAt (f : P ⟶ Q) (ha : ∀ n, a < n → QuasiIsoAt (f.app (.star _)) n) : ∃ Z, IsConeSyzygy 0 (a + 1) Z ((pack k _ _).map f) :=
  exists_syzygy_of_quasiIsoAt f (Nat.zero_le _) (by simp) fun n h _ => ha n h

theorem finPd_res {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Injective u) (h : ConeFiniteProjDim f) : ConeFiniteProjDim (Functor.whiskerLeft u.toFunctor f) := by
  obtain ⟨N, hN⟩ := exists_isCone ((pack k _ _).map f)
  obtain ⟨d, hd⟩ := (cone_derivedConeFiniteProjDim_iff hN).1 h
  obtain ⟨Z, hZ⟩ := exists_red d.zero_le N (by simp) fun n hn => exactAt_of_extZero (hd n hn)
  exact (IsConeSyzygy.res ⟨N, hN, hZ⟩ (actsFreely u hu)).finPd
    (projective_res _ (actsFreely u hu) Z ((projective_iff_hasProjectiveDimensionLT_one (X := Z)).2 ((hZ.projectiveDimension_le_iff_hasProjectiveDimensionLT 0).1 hd)))

theorem finPd_res_iff {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Bijective u) (f : P ⟶ Q) :
    ConeFiniteProjDim (Functor.whiskerLeft u.toFunctor f) ↔ ConeFiniteProjDim f := by
  let e := MulEquiv.ofBijective u hu
  have key (v : Γ →* Γ) (hv : v = .id _) (h : ConeFiniteProjDim (Functor.whiskerLeft v.toFunctor f)) : ConeFiniteProjDim f := by subst hv; exact h
  exact ⟨fun h => key (u.comp e.symm.toMonoidHom) (MonoidHom.ext e.apply_symm_apply) (finPd_res e.symm.toMonoidHom e.symm.injective h :),
    finPd_res u hu.1⟩

theorem finPd_of_subsingleton [Subsingleton Γ] (f : P ⟶ Q) (h : ∃ d, ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n) : ConeFiniteProjDim f := by
  obtain ⟨d, h⟩ := h
  obtain ⟨Z, hZ⟩ := exists_syzygy_zero_of_quasiIsoAt f h
  have := uniqueOfSubsingleton (1 : Γ)
  exact hZ.finPd (projective_iff_higman.2 ⟨.id, by simp⟩)

lemma projDimLE_of_higman [Fintype Γ] (K : ChainComplex (RepresentationDiagram k Γ) ℕ) (θ : ∀ i, und (K.X i) →ₗ[k] und (K.X i))
    (hd : ∀ i j x, lm (K.d i j) (θ i x) = θ j (lm (K.d i j) x)) (hθ : ∀ i v, ∑ g, rho _ g (θ i (rho _ g⁻¹ v)) = v) {d : ℕ}
    (h : ∀ n, d < n → K.ExactAt n) : ProjectiveDimensionLE₂ K d := by
  have this (i) : Projective (K.X i) := projective_iff_higman.2 ⟨θ i, hθ i⟩
  refine projectiveDimension_le_of_projective_opcycles h fun n _ => projective_iff_higman.2 ?_
  have ex : Function.Exact (lm (K.d (n + 1) n)) (lm (K.pOpcycles n)) := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 <|
    ((ShortComplex.mk _ _ (K.d_pOpcycles (n + 1) n)).exact_of_g_is_cokernel (K.opcyclesIsCokernel _ _ (by simp))).map ((evaluation _ _).obj (.star Γ))
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ .id (lm_surjective (K.pOpcycles n))
  have key (x) : lm (K.pOpcycles n) (θ n (s (lm (K.pOpcycles n) x))) = lm (K.pOpcycles n) (θ n x) := by
    obtain ⟨y, hy⟩ := (ex (s (lm (K.pOpcycles n) x) - x)).1 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs _)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hy, ← hd, ex.apply_apply_eq_zero]
  refine ⟨lm (K.pOpcycles n) ∘ₗ θ n ∘ₗ s, (lm_surjective (K.pOpcycles n)).forall.2 fun x => ?_⟩
  simp only [LinearMap.comp_apply, ← lm_rho, key, ← map_sum, hθ]

theorem projectiveDimension_le_of_trace_eq_id [Fintype Γ] (θ : P.obj (.star _) ⟶ P.obj (.star _)) (hθ : ∑ g : Γ, P.map (arr g⁻¹) ≫ θ ≫ P.map (arr g) = 𝟙 _) {d : ℕ}
    (h : ∀ n, d < n → (P.obj (.star _)).ExactAt n) : ProjectiveDimensionLE₂ ((pack k _ _).obj P) d := by
  refine projDimLE_of_higman _ (fun i => (θ.f i).hom) (fun i j => ConcreteCategory.congr_hom (θ.comm i j)) (fun i (v : (P.obj (.star _)).X i) => ?_) fun n hn => ?_
  · let e : (P.obj (.star _) ⟶ P.obj (.star _)) →+ (P.obj (.star _)).X i := AddMonoidHom.mk' (fun u => u.f i v) fun _ _ => rfl
    exact ((map_sum e _ _).symm.trans (congrArg e hθ) :)
  · exact (JointlyReflectIsomorphisms.exact_iff (F := (evaluation (SingleObj Γ) (ModuleCat.{0} k)).obj)
      ⟨fun f h => (NatTrans.isIso_iff_isIso_app f).2 h⟩ _).2 fun _ => h n hn

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem finPd_restrictScalars [Finite Γ] (hΓ : IsPGroup p Γ) {k₀ : Type} [Field k₀] (ι : k₀ →+* k) (f : P ⟶ Q) :
    ConeFiniteProjDim (Functor.whiskerRight f ((ModuleCat.restrictScalars ι).mapHomologicalComplex _)) ↔ ConeFiniteProjDim f := by
  have := Fintype.ofFinite Γ
  by_cases h : ∃ d, ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n
  · obtain ⟨d, h⟩ := h
    obtain ⟨Z, hZ⟩ := exists_syzygy_zero_of_quasiIsoAt f h
    let F := each (SingleObj Γ) (ModuleCat.restrictScalars.{0} ι)
    have : PreservesFiniteLimits F := ⟨fun _ _ _ => inferInstance⟩
    have : PreservesFiniteColimits F := ⟨fun _ _ _ => inferInstance⟩
    have h' : IsConeSyzygy 0 (d + 1) (Z ⋙ ModuleCat.restrictScalars ι)
        ((pack k₀ _ _).map (Functor.whiskerRight f ((ModuleCat.restrictScalars ι).mapHomologicalComplex _))) :=
      hZ.map F fun P => (projective_restrictScalars hΓ ι P).2
    exact ⟨fun h => hZ.finPd ((projective_restrictScalars hΓ ι Z).1 (h'.projective h)),
      fun h => h'.finPd ((projective_restrictScalars hΓ ι Z).2 (hZ.projective h))⟩
  · refine iff_of_false (fun H => h ?_) (fun H => h ?_) <;> refine (quasiIsoAt_of_finPd H).imp fun d H n hn => ?_
    exacts [(quasiIsoAt_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars ι) n).1 (H n hn _), H n hn _]

theorem finPd_iff_trivial [Finite Γ] (hΓ : IsPGroup p Γ) (f : P ⟶ Q) :
    ConeFiniteProjDim f ↔ (∃ d, ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n) ∧
      ∃ d : ℤ, ∀ j ≤ d, Bij (der.map ((pack k _ _).map f)) (sg j ((Functor.const _).obj (.of k k))) := by
  refine ⟨fun h => ⟨(quasiIsoAt_of_finPd h).imp fun d H n hn => H n hn _, h.imp fun d H j hj => H j hj _⟩, fun ⟨⟨a, ha⟩, d, hd⟩ => ?_⟩
  have := Fintype.ofFinite Γ
  obtain ⟨Z, hZ⟩ := exists_syzygy_zero_of_quasiIsoAt (a := a + d.natAbs) f fun n hn => ha n (by omega)
  refine hZ.finPd (projective_of_trivial hΓ Z ?_)
  obtain ⟨N, hN, hZ⟩ := hZ
  obtain ⟨g, δ, hT⟩ := cone_triangle hN
  exact (hZ.extZero_iff 0 _).1 (orth_of_bij hT (hd _ (by omega)) (hd _ (by omega)))

theorem finPd_iff_borel (g : Γ) (hg : orderOf g = p) (gen : ∀ x, x ∈ Subgroup.zpowers g) (f : P ⟶ Q) {d : ℕ}
    (h : ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n) :
    ConeFiniteProjDim f ↔ BorelHomologyInjective p (P.map (arr g)) (Q.map (arr g)) d (f.app _) ∧ BorelHomologySurjective p (P.map (arr g)) (Q.map (arr g)) (d + 1) (f.app _) := by
  have : Finite Γ := Nat.finite_of_card_ne_zero (by rw [← orderOf_eq_card_of_forall_mem_zpowers gen, hg]; exact NeZero.ne p)
  have := Fintype.ofFinite Γ
  exact derivedConeFiniteProjDim_iff_bd hg gen ((pack k _ _).map f) fun n hn => (quasiIsoAt_pack n).2 fun _ => h n hn

lemma finPd_of_injDim (c : Γ) [Finite (Subgroup.zpowers c)] {r : ℕ}
    (hr : ∀ Z : RepresentationDiagram k Γ, Projective (cyc c ⋙ Z) → HasInjectiveDimensionLT Z (r + 1)) (h : ConeFiniteProjDim (Functor.whiskerLeft (cyc c) f)) : ConeFiniteProjDim f := by
  obtain ⟨d, hd⟩ := quasiIsoAt_of_finPd h
  obtain ⟨Z, hZ⟩ := exists_syzygy_zero_of_quasiIsoAt f fun n hn => hd n hn (.star _)
  refine hZ.iff.2 ⟨r, projDim_of_class (fun Z : RepresentationDiagram k Γ => Projective (cyc c ⋙ Z)) (fun S hS h2 h3 => ?_) r Z
    ((hZ.res (actsFreely_cyc c)).projective h) fun M hM => ?_⟩
  · exact projective_X₁ (hS.map_of_exact ((Functor.whiskeringLeft _ _ _).obj (cyc c))) (projective_res _ (actsFreely_cyc c) _ h2) h3
  · have := hr M hM
    exact HasInjectiveDimensionLT.subsingleton M (r + 1) _ le_rfl Z

lemma bijective_of_injDim (c : Γ) (_ : Finite (Subgroup.zpowers c)) {r : ℕ}
    (hr : ∀ Z : RepresentationDiagram k Γ, Projective (cyc c ⋙ Z) → HasInjectiveDimensionLT Z (r + 1)) (J : Type) [SmallCategory J]
    (hJ : Nonempty (J ≌ Discrete Unit) ∨ Nonempty (J ≌ ℕ)) (P Q : J × SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ) (f : P ⟶ Q)
    (ha : ∃ a, ∀ m, a < m → ∀ i, QuasiIsoAt (f.app i) m) (h : ∀ j, ConeFiniteProjDim (Functor.whiskerLeft (cyc c ⋙ Prod.sectR j _) f))
    (d : ℕ) (T : D k (J × SingleObj Γ)) (hT : T.IsGE (-d)) (hb : ∀ i, ∀ m ≤ d + (r + 2), QuasiIsoAt (f.app i) m) :
    Function.Bijective fun g : T ⟶ (complexToDerived k _).obj P => g ≫ (complexToDerived k _).map f := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨Z, hZ⟩ := exists_syzygy_of_quasiIsoAt (b := d + r + 3) (a := a + d + r + 3) f (by omega) (fun n hn i => hb i n (by omega)) fun n hn => ha n (by omega)
  have fr (j : J) : ActsFreely (cyc c ⋙ Prod.sectR j _) := fun i a g g' e => actsFreely_cyc c i.2 a.2 g g' (congrArg Prod.snd e)
  have dim (Z : J × SingleObj Γ ⥤ ModuleCat.{0} k) (h : ∀ j, Projective ((cyc c ⋙ Prod.sectR j _) ⋙ Z)) :=
    injDim_prod hJ r Z fun j => hr _ (h j)
  have dZ := dim Z fun j => (hZ.res (fr j)).projective (h j)
  obtain ⟨N, hN, hZ⟩ := hZ
  exact cone_bijective hN (hZ.perp (by omega) (r := r + 1) dZ (fun P hP => dim P fun j => projective_res _ (fr j) P hP) _ (by omega)) hT

lemma injDim_lat (p : ℕ) [Fact p.Prime] (S : Type) [Finite S] (a n : ℕ) [NeZero a] (u : Multiplicative (ZMod (p ^ n)) →* Multiplicative (ZMod a)) :
    ∃ r, ∀ (k : Type) [Field k] [CharP k p] (Z : RepresentationDiagram k (Lat S a ⋊[(Lat.rot S a).comp u] _)),
      Projective (cyc (SemidirectProduct.inr (.ofAdd ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)))) ⋙ Z) → HasInjectiveDimensionLT Z (r + 1) := by
  classical
  have := Fintype.ofFinite S
  let t (x : ZMod a × S) : Lat S a := fun y s => if (y, s) = x then .ofAdd 1 else 1
  have e : (fun m : ZMod a × S → ℤ => ∏ x, t x ^ m x) = fun m y s => .ofAdd (m (y, s)) := by
    funext m y s
    simp [t, ← ofAdd_zsmul]
  refine ⟨_, fun k _ _ => injDim_of_cyc (t := t) _ (by rw [e]; exact (Equiv.curry (ZMod a) S ℤ).bijective) fun g x => ⟨(x.1 + (u g).toAdd, x.2), ?_⟩⟩
  funext y s
  simp [t, Prod.ext_iff, sub_eq_iff_eq_add]

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
