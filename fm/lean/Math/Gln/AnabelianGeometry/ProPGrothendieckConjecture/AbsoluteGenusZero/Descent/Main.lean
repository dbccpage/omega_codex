import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Descent.NormalisedCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Descent.SmoothAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverNumberField

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [Field F] [Algebra k F]
theorem exists_tp_of_gz {O : Subgroup P} (g : IsGenusZeroSubgroup S O) : ∃ a b c : Cusp₂ S, ThreeDistinctCuspClasses O a b c := by
  obtain ⟨-, b, -⟩ := g.2
  obtain ⟨a, x, -⟩ := g.third b b
  obtain ⟨c, y⟩ := g.third a b
  exact ⟨a, b, c, x, y⟩
variable {M : IntermediateField k F}
theorem geometricGroup_fixes_constants (s : Ge M) (c : k) : s.1 (algebraMap k F c) = algebraMap k F c := s.1.commutes ⟨_, M.algebraMap_mem c⟩
theorem xr_of_eq_conj (h : Ge M →* P) (s : Ge M) (α : CuspidalAut S) (e : ∀ q, α.1.1 q = h s * q * (h s)⁻¹) : ActsByCuspidalAut h s.1.toRingEquiv α :=
  ⟨fun z => ⟨fun m => (s.1.injective (s.1.commutes ⟨_, m⟩) : s.1 z = z) ▸ m, fun m => (s.1.commutes ⟨z, m⟩).symm ▸ m⟩, fun t t' q => by
    have : t' * s = s * t := Subtype.ext (AlgEquiv.ext q)
    rw [e, ← map_mul, ← this, map_mul, mul_inv_cancel_right]⟩
variable {h : Ge M →* P} {u : Subgroup P → Cusp₂ S → k} {w : Subgroup P → F} {ζ : ℕ → k} (fm : IsLayerCoordinateSystem h u w ζ)
include fm
theorem algebraMap_cusp_ne_of_not_sameCuspClass {O : Subgroup P} (l : IsLayer₂ S O) {a b : Cusp₂ S} (n : ¬ SameCuspClass O a b) : algebraMap k F (u O a) ≠ algebraMap k F (u O b) :=
  fun e => n ((fm.1.sep O a b l).1 ((algebraMap k F).injective e))
theorem normalisedCoordinate_mem_iff (L : Subfield F) (hL : ∀ c, algebraMap k F c ∈ L) {O : Subgroup P} (l : IsLayer₂ S O) {a b c : Cusp₂ S} (t : ThreeDistinctCuspClasses O a b c) : wn u w O a b c ∈ L ↔ w O ∈ L :=
  ⟨mem_of_crossRatio_mem L (hL _) (hL _) (hL _) (algebraMap_cusp_ne_of_not_sameCuspClass fm l t.1) (algebraMap_cusp_ne_of_not_sameCuspClass fm l t.2.1) (algebraMap_cusp_ne_of_not_sameCuspClass fm l t.2.2), crossRatio_mem_subfield L (hL _) (hL _) (hL _)⟩
theorem apply_normalisedCoordinate_eq_iff (s : Ge M) {O : Subgroup P} (l : IsLayer₂ S O) {a b c : Cusp₂ S} (t : ThreeDistinctCuspClasses O a b c) : s.1 (wn u w O a b c) = wn u w O a b c ↔ h s ∈ O :=
  (normalisedCoordinate_mem_iff fm (RingHom.eqLocusField (s.1 : F →+* F) (.id F)) (geometricGroup_fixes_constants s) l t).trans ((fm.2 O l).1.2.1 s).symm
theorem normalisedCoordinate_mem_of_root_closed (H : AllLayersGenusZero S) (L : Subfield F) (h1 : ∀ O a b c d, IsLayer₂ S O → algebraMap k F (cr u O a b c d) ∈ L) {a b c : Cusp₂ S} (t : ThreeDistinctCuspClasses ⊤ a b c) (h2 : wn u w ⊤ a b c ∈ L)
    (h3 : ∀ O a b c n, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → wn u w O a b c ^ p ^ n ∈ L → wn u w O a b c ∈ L) {O : Subgroup P} (l : IsLayer₂ S O) : ∀ a b c, wn u w O a b c ∈ L := by
  have g : ∀ O a b c, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → wn u w O a b c ∈ L → ∀ a b c, wn u w O a b c ∈ L := fun O a b c l t m =>
    crossRatio_mem_of_crossRatio_mem L (fun a => algebraMap k F (u O a)) (w O) (fun a b c d => by simpa [cr, xr] using h1 O a b c d l) (algebraMap_cusp_ne_of_not_sameCuspClass fm l t.1) (algebraMap_cusp_ne_of_not_sameCuspClass fm l t.2.1) (algebraMap_cusp_ne_of_not_sameCuspClass fm l t.2.2) m
  induction l with
  | top => exact g _ a b c .top t h2
  | @step N a b n l x ih =>
    obtain ⟨c, y⟩ := (H N l).1.third a b
    have t : ThreeDistinctCuspClasses N a b c := ⟨x, y⟩
    exact g _ a b c (.step n l x) (t.mono (coveringSubgroup_le n)) (h3 _ a b c n (.step n l x) (t.mono (coveringSubgroup_le n)) ((fm.2 N l).2.2 a b c n t ▸ ih a b c))
end
theorem coordinateSystemDescent_of_layers (ly : LayersGenusZero) (tl : LayerTowerIntersection) (ex : SubfieldMapExtension) (xa : FieldMapsMoveCrossRatios) : CoordinateSystemDescent := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka _ F _ _ _ M C h w mc fm al lf
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have H : AllLayersGenusZero X.S := ly p n P X.S
  let A : Ω →+* F := (algebraMap _ F).comp ι
  let R := fun e (γ : RingAut F) => (∀ y, γ (A y) = A (X.π e y)) ∧ ∀ O a b c, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c →
    γ (wn u w O a b c) = wn u w (CuspidalAut.mp (κ e) O) ((κ e).1.2.2 a) ((κ e).1.2.2 b) ((κ e).1.2.2 c)
  have r0 : ∀ e γ (g : RingAut (PadicAlgCl p)), ExtendsGaloisImage X ι e g → Og γ g → ActsByCuspidalAut h γ (κ e) → R e γ := fun e γ g a o x =>
    ⟨fun y => (o _).trans (congrArg _ (a y).symm), (xa p n P X.S F M C h p2 mc u w ζ γ g fm o _ x).2⟩
  have r1 : ∀ e, ∃ γ, R e γ := fun e => by
    let := ι.toAlgebra
    obtain ⟨g, a⟩ := (ex Ω (PadicAlgCl p) (X.π e).toRingEquiv).1
    obtain ⟨γ, o, x⟩ := lf e g fun y => (a y).symm
    exact ⟨γ, r0 e γ g (fun y => (a y).symm) o x⟩
  have r2 : ∀ s : Ge M, R (X.j (h s)) s.1.toRingEquiv := fun s => r0 _ _ 1 (fun y => by rw [(X.ex _).2 ⟨_, rfl⟩]; rfl) (geometricGroup_fixes_constants s)
    (xr_of_eq_conj h s _ fun q => X.inj (by rw [(ka.1 _).1, map_mul, map_mul, map_inv]))
  choose γ hγ using r1
  have mv : ∀ e O a b c, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → IsLayer₂ X.S (CuspidalAut.mp (κ e) O) ∧ ThreeDistinctCuspClasses (CuspidalAut.mp (κ e) O) ((κ e).1.2.2 a) ((κ e).1.2.2 b) ((κ e).1.2.2 c) := fun e O a b c l t =>
    have x := (H O l).2.2.2 (κ e)
    ⟨x.1, mt (x.2 _ _).1.1 t.1, mt (x.2 _ _).1.1 t.2.1, mt (x.2 _ _).1.1 t.2.2⟩
  let S : Set F := Set.range A ∪ {z | ∃ O a b c, IsLayer₂ X.S O ∧ ThreeDistinctCuspClasses O a b c ∧ wn u w O a b c = z}
  obtain ⟨Φ, f1, f2⟩ := exists_action_on_closure γ S (by
      rintro e _ (⟨y, rfl⟩ | ⟨O, a, b, c, l, t, rfl⟩)
      · exact .inl ⟨_, ((hγ e).1 y).symm⟩
      · exact .inr ⟨_, _, _, _, (mv e O a b c l t).1, (mv e O a b c l t).2, ((hγ e).2 O a b c l t).symm⟩) (by
      rintro e e' _ (⟨y, rfl⟩ | ⟨O, a, b, c, l, t, rfl⟩)
      · rw [(hγ _).1, (hγ _).1, (hγ _).1, map_mul]; rfl
      · rw [(hγ _).2 O a b c l t, (hγ _).2 O a b c l t, (hγ _).2 _ _ _ _ (mv e' O a b c l t).1 (mv e' O a b c l t).2, map_mul, CuspidalAut.mp_mul]; rfl) (by
      rintro _ (⟨y, rfl⟩ | ⟨O, a, b, c, l, t, rfl⟩)
      · filter_upwards [((stabilizer_isOpen_of_isIntegral (K := K) y).preimage X.π.continuous).mem_nhds (by simp)] with e he
        exact ((hγ e).1 y).trans (congrArg A he)
      · filter_upwards [(ka.2 O l).mem_nhds (show CuspidalAut.PreservesLayerAndCuspClasses (κ 1) O by rw [map_one]; exact ⟨O.map_id, fun _ => .rfl⟩)] with e he
        rw [(hγ _).2 O a b c l t, he.1]
        simp only [wn, fun a => (fm.1.sep O _ a l).2 (he.2 a)])
  let N := Subfield.closure S
  let : Algebra Ω N := (A.codRestrict N fun y => Subfield.subset_closure (.inl ⟨y, rfl⟩)).toAlgebra
  have mw : ∀ O a b c, IsLayer₂ X.S O → ThreeDistinctCuspClasses O a b c → wn u w O a b c ∈ N := fun O a b c l t => Subfield.subset_closure (.inr ⟨O, a, b, c, l, t, rfl⟩)
  have he : ∀ (s : Ge M) (z : N), (Φ (X.j (h s)) z).1 = s.1 z := fun s z => (f1 _ z).trans
    ((Subfield.closure_le (t := RingHom.eqLocusField (γ (X.j (h s)) : F →+* F) (s.1 : F →+* F))).2 (by
      rintro _ (⟨y, rfl⟩ | ⟨O, a, b, c, l, t, rfl⟩)
      · exact ((hγ _).1 y).trans ((r2 s).1 y).symm
      · exact ((hγ _).2 O a b c l t).trans ((r2 s).2 O a b c l t).symm) z.2)
  obtain ⟨a, b, c, t⟩ := exists_tp_of_gz (H ⊤ .top).1
  let x : N := ⟨_, mw ⊤ a b c .top t⟩
  refine curve_group_of_smooth_action (κ := ((MonoidHom.fst _ _).comp (CuspidalAut X.S).subtype).comp κ) p2 (sp_of_numberField p K) ⟨X.j.continuous, X.inj, X.π.continuous, ?_, Subgroup.ext X.ex, fun e => (ka.1 e).1⟩ X.surj mc ι N.subtype Φ x
    ⟨fun e y => Subtype.ext ((f1 e _).trans ((hγ e).1 y)), f2⟩ (fun _ => rfl) he ((injective_iff_map_eq_one _).2 fun d hd => ?_)
    ((fm.2 ⊤ .top).1.1.trans (adjoin_simple_le_iff.2 ((normalisedCoordinate_mem_iff fm (PadicAlgCl p)⟮x.1⟯.toSubfield (PadicAlgCl p)⟮x.1⟯.algebraMap_mem .top t).1 (mem_adjoin_simple_self (PadicAlgCl p) x.1))))
    (fun s => (apply_normalisedCoordinate_eq_iff fm s .top t).2 trivial) ⟨fun z => ?_⟩
  · rw [MonoidHom.range_eq_top.2 X.surj]; exact isOpen_univ
  · obtain ⟨s, rfl⟩ := mc.2.2.1 d
    refine tl p n P X.S _ a {O | IsLayer₂ X.S O} ⟨⊤, IsLayer₂.top⟩ fun O l => ⟨?_, l, fun _ m => IsLayer₂.step 1 l m⟩
    obtain ⟨a, b, c, t⟩ := exists_tp_of_gz (H O l).1
    exact (apply_normalisedCoordinate_eq_iff fm s l t).1 ((he s ⟨_, mw O a b c l t⟩).symm.trans (congrArg Subtype.val (RingEquiv.congr_fun hd _)))
  · let L := (algebraicClosure Ω⟮x⟯ N).toSubfield.map N.subtype
    have m : ∀ y : N, y.1 ∈ L ↔ IsAlgebraic Ω⟮x⟯ y := fun y => ⟨fun ⟨y', a, b⟩ => Subtype.ext b ▸ mem_algebraicClosure_iff.1 a, fun a => ⟨y, mem_algebraicClosure_iff.2 a, rfl⟩⟩
    have mA : ∀ y, A y ∈ L := fun y => (m (algebraMap Ω N y)).2 (isAlgebraic_algebraMap (⟨_, IntermediateField.algebraMap_mem _ y⟩ : Ω⟮x⟯))
    refine (m z).1 ((Subfield.closure_le (t := L)).2 ?_ z.2)
    rintro _ (⟨y, rfl⟩ | ⟨O, a', b', c', l, -, rfl⟩)
    · exact mA y
    · refine normalisedCoordinate_mem_of_root_closed fm H L (fun O a b c d l => ?_) t ((m x).2 (isAlgebraic_algebraMap (⟨_, mem_adjoin_simple_self Ω x⟩ : Ω⟮x⟯))) (fun O a b c i l t q => ?_) l a' b' c'
      · obtain ⟨y, e⟩ := al O a b c d l
        exact e ▸ mA y
      · exact (m ⟨_, mw O a b c l t⟩).2 (.of_pow (pow_pos (Fact.out : p.Prime).pos i) ((m (⟨_, mw O a b c l t⟩ ^ p ^ i)).1 q))
theorem coordinateSystemDescent_of_embeddingInActions (ly : LayersGenusZero) (tl : LayerTowerIntersection) (ex : SubfieldMapExtension) (em : EmbeddingInActions) (xa : FieldMapsMoveCrossRatios) : CoordinateSystemDescent := (fun _ : EmbeddingInActions => coordinateSystemDescent_of_layers ly tl ex xa) em
end ProPGrothendieck.AbsoluteGenusZero
