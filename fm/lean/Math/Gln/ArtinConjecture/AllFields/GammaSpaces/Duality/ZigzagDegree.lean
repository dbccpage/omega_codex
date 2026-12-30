import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.DualityEquivalence
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Lefschetz
open CategoryTheory Limits Opposite Simplicial MonoidalCategory AlgebraicTopology ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A 𝕜 Λ W V : Type} [CommGroup A] [CommRing 𝕜] [CommRing Λ] [CommRing W] [AddCommGroup V] {N : ℕ}

section rep
open Moore
variable {P T : SimplicialModule₂ 𝕜} {x x' : P _⦋N⦌} {h : (hg N).obj P}

def Cls (x : P _⦋N⦌) (h : (hg N).obj P) : Prop := ∃ z, (AlternatingFaceComplex.obj P).iCycles N z = x ∧ (AlternatingFaceComplex.obj P).homologyπ N z = h

lemma exists_cycle (h : (hg N).obj P) : ∃ x, Cls x h := (homologyπ_surj (AlternatingFaceComplex.obj P) N h).elim fun z e => ⟨_, z, rfl, e⟩

lemma exists_cls (h : ∀ j, j + 1 = N → dd P N j x = 0) : ∃ h, Cls x h := (exists_cycles (AlternatingFaceComplex.obj P) x h).elim fun z e => ⟨_, z, e, rfl⟩

lemma Cls.cycle (e : Cls x h) (j : ℕ) : dd P N j x = 0 := by obtain ⟨z, rfl, -⟩ := e; exact d_iCycles _ _ _ z

lemma Cls.map (e : Cls x h) (f : P ⟶ T) : Cls (f.app _ x) ((hg N).map f h) := by
  obtain ⟨z, rfl, rfl⟩ := e
  exact ⟨_, iCycles_map (AlternatingFaceComplex.map f) z, (map_homologyπ (AlternatingFaceComplex.map f) z).symm⟩

lemma Cls.unique (e : Cls x h) (e' : Cls x' h) : ∃ y, x = dd P (N + 1) N y + x' := by
  obtain ⟨⟨z, rfl, rfl⟩, z', rfl, e⟩ := e, e'
  exact ((homologyπ_eq_zero _ (z - z')).1 (by rw [map_sub, e, sub_self])).imp fun y h => eq_add_of_sub_eq (h.trans (map_sub _ _ _)).symm

lemma exists_onCls (l : P _⦋N⦌ →+ V) (hl : ∀ y, l (dd P (N + 1) N y) = 0) : ∃ l' : (hg N).obj P →+ V, ∀ x h, Cls x h → l' h = l x := by
  choose s hs using exists_cycle (P := P) (N := N)
  have key (x h) (e : Cls x h) : l (s h) = l x := by obtain ⟨y, e⟩ := (hs h).unique e; rw [e, map_add, hl, zero_add]
  refine ⟨.mk' (l ∘ s) fun a b => (key _ _ ?_).trans (map_add l _ _), key⟩
  obtain ⟨⟨z, h1, h2⟩, z', h3, h4⟩ := hs a, hs b
  exact ⟨z + z', (map_add _ _ _).trans (congrArg₂ _ h1 h3), (map_add _ _ _).trans (congrArg₂ _ h2 h4)⟩

lemma differential_eq_alternating_sum (y : P _⦋N + 1⦌) : dd P (N + 1) N y = ∑ i : Fin (N + 2), (-1 : ℤ) ^ i.1 • P.map (SimplexCategory.δ i).op y := by
  rw [show dd P (N + 1) N = ∑ i : Fin (N + 2), (-1 : ℤ) ^ i.1 • P.δ i from AlternatingFaceMapComplex.obj_d_eq P N]
  simp [SimplicialObject.δ]

lemma differential_restrictScalars (σ : 𝕜 →+* Λ) (L : SimplicialModule₂ Λ) (i j : ℕ) (x) : dd ((Res σ).obj L) i j x = dd L i j x :=
  ConcreteCategory.congr_hom (((alternatingFaceMapComplexMapIso (ModuleCat.restrictScalars σ)).hom.app L).comm i j) x

end rep

lemma Fib.extends (Q : Fib) (χ : A →* Λ) : Q.Extends χ := fun E L w hw => by
  have : IsIso ((sl Λ).map (Q.into E).hom) := (NatTrans.isIso_iff_isIso_app _).2 fun n => (NatIso.isIso_map_iff (H0Iso Λ) _).1 <|
    (isEqv_iff_isIso Λ _).1 (Formal.isEqv_ringHom ℤ (Int.castRingHom Λ) (Q.terms E.V n)) 0
  refine ⟨inv ((sl Λ).map (Q.into E).hom) ≫ w, fun n a x => ?_, by simp⟩
  have : (sl Λ).map ((un.obj (Q.on.obj E)).ρ a) ≫ inv ((sl Λ).map (Q.into E).hom) ≫ w = χ a • (inv ((sl Λ).map (Q.into E).hom) ≫ w) := by
    rw [← cancel_epi ((sl Λ).map (Q.into E).hom), ← Functor.map_comp_assoc, ← (Q.into E).comm, Functor.map_comp_assoc, Linear.comp_smul,
      IsIso.hom_inv_id_assoc]
    exact sl_ext fun n x => (congrArg (w.app n) (app_lm _ x)).trans (hw n a x)
  exact (congrArg _ (app_lm _ x).symm).trans (congrArg (·.app n (lm Λ x)) this)

theorem dom_of_finiteCoh [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] {χ : A →* W}
    (hχ : Faithful χ) {X : Space A} (hX : FiniteCoh ((chains χ).obj X)) (F : X ⟶ X) {π : W} (hπ : Irreducible π) (a : ℕ) (q : W →+* Λ)
    (hq : Function.Surjective q) (hk : RingHom.ker q = .span {π ^ (a + 1)}) :
    Dom ((linearize ((q : W →* Λ).comp χ)).map F) (q (lefschetzNumber ((chains χ).map F))) := by
  have : ∀ i, Module.Free W (((chains χ).obj X).X i) := fun i => hχ.free (X.V _⦋i⦌)
  obtain ⟨P, u, hP, hu, h⟩ := hX.exists_model
  obtain ⟨g, ⟨T⟩⟩ := h ((chains χ).map F)
  have := hP.free
  have := hP.finite
  have h1 := (Formal.over_iff u _ IsLocalRing.residue_surjective).2 ((cohIso_iff IsLocalRing.residue_surjective u).1 hu)
  rw [IsLocalRing.ker_residue, hπ.maximalIdeal_eq] at h1
  have h2 := h1.pow u (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero) a
  rw [← hk, Formal.over_iff u q hq] at h2
  let _ := q.toAlgebra
  have fr (C : ChainComplex (ModuleCat.{0} W) ℕ) (i) [Module.Free W (C.X i)] : Module.Free Λ (((red q).obj C).X i) :=
    inferInstanceAs (Module.Free Λ (TensorProduct W Λ (C.X i)))
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective ((red q).map u)).1 h2
  obtain ⟨ι⟩ := chains_red χ q
  obtain ⟨d, hd⟩ := hP.bounded
  have hS : FiniteFree ((red q).obj P) := ⟨fun i => fr P i, fun i => inferInstanceAs (Module.Finite Λ (TensorProduct W Λ (P.X i))),
    d, fun i h => have := hd i h; inferInstanceAs (Subsingleton (TensorProduct W Λ (P.X i)))⟩
  have z (i) (h : d ≤ i) : g.f i = 0 := (@ModuleCat.isZero_of_subsingleton _ _ _ (hd i h)).eq_of_src _ _
  have : q (alternatingTrace g) = alternatingTrace ((red q).map g) := by
    rw [alternatingTrace_eq g z, alternatingTrace_eq _ fun i h => (congrArg (ModuleCat.extendScalars q).map (z i h)).trans (Functor.map_zero ..), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_neg, map_one]
    exact congrArg _ (LinearMap.trace_baseChange (g.f i).hom Λ).symm
  rw [hu.lefschetzNumber_eq_of_homotopy T, show lefschetzNumber g = alternatingTrace g from hP.lefschetzNumber_eq_alternating_trace g, this]
  have T := ((ModuleCat.extendScalars q).mapHomotopy T).compLeft (ι.inv.app X)
  change Homotopy (_ ≫ (red q).map _) (_ ≫ (red q).map _) at T
  rw [Functor.map_comp, Functor.map_comp, ← he] at T
  exact Dom.of_complex _ hS ((HomotopyEquiv.ofIso (ι.app X).symm).trans e) _ ((Homotopy.ofEq (ι.inv.naturality_assoc F e.hom)).trans T)

variable (𝕜) in
lemma exists_cocycle [Module 𝕜 V] {E : GSp} (c : (sl W).obj E _⦋N⦌ →+ V) (hc : ∀ y, c (dd _ (N + 1) N y) = 0) :
    ∃ l : (sl 𝕜).obj E _⦋N⦌ →ₗ[𝕜] V, (∀ x, l (lm 𝕜 x) = c (lm W x)) ∧ ∀ y, l (dd _ (N + 1) N y) = 0 := by
  obtain ⟨l, hl⟩ := exists_lm 𝕜 (fun x => c (lm W x)) (by simp)
  exact ⟨l, hl, LinearMap.congr_fun (f := l ∘ₗ (dd _ (N + 1) N).hom) (g := 0) (lm_ext fun x => by simpa [differential_eq_alternating_sum, hl] using hc (lm W x))⟩

lemma exists_zigzag_lift_of_roof_relation {F G G' : GSp ⥤ ModuleCat.{0} 𝕜} (α : F ⟶ G) (β : G ⟶ G') {R M T Z : GSp} {f : R ⟶ M} {μ : T ⟶ M} {e : T ⟶ R} {g : M ⟶ Z}
    {s : R ⟶ Z} (hμ : Function.Bijective (G.map μ)) (hs : Function.Bijective (G.map s)) (w : G.map (μ ≫ g) = G.map (e ≫ s)) {m : ℕ}
    (hm : ∀ y : G.obj Z, m • y = 0) {r r' y} (h : F.map (f ≫ g) r = F.map s r' + m • y) :
    ∃ z, G'.map μ z = G'.map f (β.app _ (α.app _ r)) ∧ G'.map e z = β.app _ (α.app _ r') := by
  obtain ⟨z, hz⟩ := hμ.2 (G.map f (α.app _ r))
  have h := congrArg (α.app _) h
  rw [map_add, map_nsmul, hm, add_zero, NatTrans.naturality_apply, NatTrans.naturality_apply, G.map_comp, ModuleCat.comp_apply, ← hz,
    ← ModuleCat.comp_apply, ← G.map_comp, w, G.map_comp, ModuleCat.comp_apply] at h
  exact ⟨β.app _ z, by rw [← NatTrans.naturality_apply, hz, NatTrans.naturality_apply], by rw [← NatTrans.naturality_apply, hs.1 h]⟩

variable (𝕜) in
def toLin : stableSimplicialChains 𝕜 ⟶ sl 𝕜 := resolvedToUnderivedChains 𝕜

theorem degree_eq [Module 𝕜 W] (σ : 𝕜 →+* Λ) (q : W →+* Λ) (hσ : ∀ (k : 𝕜) (x : W), q (k • x) = σ k * q x) {m : ℕ} (hm : 0 < m) (h0 : (m : Λ) = 0)
    {χ : A →* W} (hχ : Faithful χ) (Q : Fib) {R : Action SimplicialGammaGroup A} {X : Space A} {F : X ⟶ X} {t : Λ}
    (hF : Dom ((linearize ((q : W →* Λ).comp χ)).map F) t) (c : (sl 𝕜).obj (un.obj R).V _⦋N⦌ →ₗ[𝕜] W) (hc : ∀ y, c (dd _ (N + 1) N y) = 0)
    (ha : ∀ (a : A) x, c (lm 𝕜 (a • x)) = χ a * c (lm 𝕜 x)) {Z : GSp} {g : MM X X R Q ⟶ Z} {s} (hμ : IsEqv Λ (mu X X R Q)) (hs : IsEqv Λ s)
    (w : ∀ k : GSp ⥤ ModuleCat.{0} 𝕜, (∀ X Y (f : X ⟶ Y), IsEqv ℤ f → IsIso (k.map f)) → k.map (mu X X R Q ≫ g) = k.map (eval R F ≫ s))
    (l : (H 𝕜 N).obj (un.obj R).V → W) (hl : ∀ x h, Cls x h → l h = c (((toLin 𝕜).app _).app _ x)) {r r' y}
    (h : (H 𝕜 N).map (unit X R Q ≫ g) r = (H 𝕜 N).map s r' + m • y) : q (l r') = t * q (l r) := by
  let α : stableSimplicialChains 𝕜 ⟶ stableSimplicialChains Λ ⋙ Res σ := stableChainRestrictScalars σ
  let β : stableSimplicialChains Λ ⋙ Res σ ⟶ sl Λ ⋙ Res σ := Functor.whiskerRight (toLin Λ) _
  have bij {X Y : GSp} {f : X ⟶ Y} (h : IsEqv Λ f) : Function.Bijective (((stableSimplicialChains Λ ⋙ Res σ) ⋙ hg N).map f) :=
    (quasiIso_iff_bijective_homology _).1 (ConnMap.quasiIso fun _ => Formal.connMap_each (ModuleCat.restrictScalars σ) (f := (stableSimplicialChains Λ).map f) (.of_quasiIso h)) N
  have tor (L : SimplicialModule₂ Λ) (y : (hg N).obj ((Res σ).obj L)) : m • y = 0 := by
    obtain ⟨z, rfl⟩ := Moore.homologyπ_surj (AlternatingFaceComplex.obj ((Res σ).obj L)) N y
    have (x : L _⦋N⦌) : m • x = 0 := by rw [← Nat.cast_smul_eq_nsmul Λ, h0, zero_smul]
    have : m • z = 0 := Moore.iCycles_inj _ N (by rw [map_nsmul, map_zero]; exact this _)
    have e : m • (AlternatingFaceComplex.obj ((Res σ).obj L)).homologyπ N z = 0 := by rw [← map_nsmul, this, map_zero]
    exact e
  obtain ⟨ζ, h1, h2⟩ := exists_zigzag_lift_of_roof_relation (F := H 𝕜 N) (Functor.whiskerRight α (hg N)) (Functor.whiskerRight β (hg N)) (bij hμ) (bij hs)
    (w _ fun X Y f h => (ConcreteCategory.isIso_iff_bijective _).2 (bij (Formal.isEqv_ringHom ℤ (Int.castRingHom Λ) h))) (tor _) h
  obtain ⟨c', c1, c2⟩ := exists_cocycle Λ (q.toAddMonoidHom.comp c.toAddMonoidHom) (by simp [hc])
  have val (r : (H 𝕜 N).obj (un.obj R).V) : ∃ x, Cls x ((hg N).map (β.app _) ((hg N).map (α.app _) r)) ∧ q (l r) = c' x := by
    obtain ⟨x, hx⟩ := exists_cycle (P := (stableSimplicialChains 𝕜).obj _) r
    refine ⟨_, (hx.map _).map _, (congrArg q (hl x r hx)).trans ?_⟩
    let q' : W →ₛₗ[σ] Λ := ⟨q.toAddMonoidHom, hσ⟩
    have : q'.comp c = c'.comp ((ModuleCat.semilinearMapAddEquiv σ _ _).symm ((linRestrict σ).app _)) :=
      lin_ext fun x => (c1 x).symm.trans (congrArg c' (linRestrict_mk σ x).symm)
    exact (LinearMap.congr_fun this _).trans (congrArg c' (NatTrans.naturality_apply (linRestrict σ) (barEval ((un.obj R).V _⦋N⦌) (op ⦋N⦌)) x))
  obtain ⟨⟨x, hx, e⟩, ⟨x', hx', e'⟩, z, hz⟩ := val r, val r', exists_cycle ζ
  have uniq {L : SimplicialModule₂ Λ} {x x' : L _⦋N⦌} {h h'} (a : Cls (P := (Res σ).obj L) x h) (b : Cls (P := (Res σ).obj L) x' h') (e : h = h') :
      ∃ y, x = dd L (N + 1) N y + x' := (a.unique (e ▸ b)).imp fun y h => h.trans (congrArg (· + x') (α := L _⦋N⦌) (differential_restrictScalars σ L _ _ y))
  obtain ⟨y, hy⟩ := uniq (hz.map ((sl Λ ⋙ Res σ).map (mu X X R Q))) (hx.map ((sl Λ ⋙ Res σ).map (unit X R Q))) h1
  obtain ⟨y', hy'⟩ := uniq (hz.map ((sl Λ ⋙ Res σ).map (eval R F))) hx' h2
  rw [e, e']
  refine Eq.trans ?_ (lefschetz_cocycle_eval_eq_mul Q hm h0 (fun a h => by simpa using (hχ a h).map q) (Q.extends _) hF z x y
    (fun j => (differential_restrictScalars σ _ _ _ z).symm.trans (hz.cycle j)) (fun j => (differential_restrictScalars σ _ _ _ x).symm.trans (hx.cycle j)) hy c' c2 (by simp [c1, ha]))
  exact ((congrArg c' hy').trans ((c'.map_add _ _).trans (add_eq_right.2 (c2 y')))).symm

end ArtinAllFields.GammaSpaceModel.Dual
