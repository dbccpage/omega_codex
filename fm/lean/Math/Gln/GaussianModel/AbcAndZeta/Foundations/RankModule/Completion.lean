import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Continuity
later_mathlib

open Filter Topology ValuedModule MetricLattice UniformSpace

variable {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

namespace Premodule

variable {C : Premodule R} {A : C.Obj ι} {B : C.Obj κ} {t : Matrix κ ι R}

open Classical

attribute [local instance] preorder pseudoMetricSpace

open Completion

variable {X X' : Completion (C.Obj ι)} {Y : Completion (C.Obj κ)} {Z : Completion (C.Obj μ)}

local notation "sup" X:max t:max Y:max => Completion.map₂ (mapSup C · t ·) X Y
local notation "inf" X:max t:max Y:max => Completion.map₂ (infComap C · t ·) X Y
local notation "v" => Completion.extension (val C)
local notation "closed" => isClosed_eq (by fun_prop) (by fun_prop)

attribute [local fun_prop] continuous_map₂ continuous_extension
attribute [local simp] map₂_coe_coe extension_coe uniformContinuous_mapSup
  uniformContinuous_infComap uniformContinuous_val

@[local simp] theorem coe_mapSup (ht : t ∈ C.hom A B) :
    (C.mapSup A t B : Completion (C.Obj κ)) = B := by
  have le : C.mapSup A t B ≤ B := C.mem_mapSup.2 ⟨by simpa, le_refl B⟩
  have ge : B ≤ C.mapSup A t B := (mem_mapSup_self ..).2
  rw [← dist_le_zero, Completion.dist_eq, dist_def]
  linarith [val_mapSup_le le le_rfl, val_mapSup_le le_rfl ge]

theorem completion_dist : dist X X' = 2 * v (sup X 1 X') - v X - v X' :=
  induction_on₂ X X' closed (by simp [dist_def])

@[elab_as_elim]
theorem induction_on_maps {p : _ → _ → _ → Prop} {a b c} (ha : sup X a Y = Y) (hb : sup Y b Z = Z)
    (hc : sup X c Z = Z) (isClosed : IsClosed {x : _ × _ × _ | p x.1 x.2.1 x.2.2})
    (objects : ∀ A B D, a ∈ C.hom A B → b ∈ C.hom B D → c ∈ C.hom A D → p ↑A ↑B ↑D) : p X Y Z := by
  let f : _ × _ × _ → _ := fun (X, Y, Z) => (X, sup X a Y, sup (sup X a Y) b (sup X c Z))
  suffices f (X, Y, Z) ∈ {x | p x.1 x.2.1 x.2.2} by simpa only [f, ha, hb, hc] using! this
  refine induction_on₃ X Y Z (isClosed.preimage (f := f) (by fun_prop)) fun A B D => ?_
  let B' := C.mapSup A a B
  let D' := C.mapSup B' b (C.mapSup A c D)
  obtain ⟨from_B, from_sum⟩ : b ∈ C.hom B' D' ∧ 1 ∈ C.hom (C.mapSup A c D) D' := mem_mapSup_self ..
  have from_A : c ∈ C.hom A D' := by simpa using (C.mem_mapSup.1 from_sum).1
  simpa [f] using objects A B' D' (mem_mapSup_self ..).1 from_B from_A

theorem sup_zero : sup X 0 Y = Y := induction_on₂ X Y closed (by simp)

theorem sup_one [DecidableEq ι] : sup X 1 X = X := induction_on X closed (by simp [C.one_mem])

variable (X Y) in
def completionHom : Submodule R (Matrix κ ι R) := by
  refine .ofLinearComb {t | sup X t Y = Y} ⟨0, sup_zero⟩ fun s hs t ht a b => ?_
  show sup X (a • s + b • t) Y = Y
  refine induction_on_maps hs sup_one ht closed fun A B D hs le ht => ?_
  replace hs : s ∈ C.hom A D := by simpa using C.mul_mem le hs
  simp [add_mem (Submodule.smul_mem _ a hs) (Submodule.smul_mem _ b ht)]

theorem mul_mem_completionHom {s : Matrix μ κ R} (hs : s ∈ completionHom Y Z)
    (ht : t ∈ completionHom X Y) : s * t ∈ completionHom X Z := by
  show sup X (s * t) Z = Z
  exact induction_on_maps ht hs sup_zero closed fun A B D ht hs _ => by simp [C.mul_mem hs ht]

theorem mem_completionHom_mapSup {s : Matrix μ κ R} :
    s ∈ completionHom (sup X t Y) Z ↔ s * t ∈ completionHom X Z ∧ s ∈ completionHom Y Z := by
  refine ⟨fun hs => ?_, fun ⟨from_X, from_Y⟩ => ?_⟩
  ·
    have into : sup X t (sup X t Y) = sup X t Y ∧ sup Y 1 (sup X t Y) = sup X t Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_mapSup_self])
    simpa using into.imp (mul_mem_completionHom hs) (mul_mem_completionHom hs)
  ·
    show sup (sup X t Y) s Z = Z
    refine induction_on_maps sup_zero from_Y from_X closed fun A B D _ from_B from_A => ?_
    simp [C.mem_mapSup.2 ⟨from_A, from_B⟩]

theorem mem_completionHom_infComap {s : Matrix ι μ R} :
    s ∈ completionHom Z (inf X t Y) ↔ s ∈ completionHom Z X ∧ t * s ∈ completionHom Z Y := by
  refine ⟨fun hs => ?_, fun ⟨to_X, to_Y⟩ => ?_⟩
  ·
    have out : sup (inf X t Y) 1 X = X ∧ sup (inf X t Y) t Y = Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_infComap_self])
    simpa using out.imp (mul_mem_completionHom · hs) (mul_mem_completionHom · hs)
  ·
    show sup Z s (inf X t Y) = inf X t Y
    refine induction_on_maps to_X sup_zero to_Y closed fun D A B to_A _ to_B => ?_
    simp [C.mem_infComap.2 ⟨to_A, to_B⟩]

theorem dist_of_mem_completionHom [DecidableEq ι] (le : 1 ∈ completionHom X X') :
    dist X X' = v X' - v X := by
  rw [completion_dist, show sup X _ X' = X' by convert (show _ = X' from le)]
  ring

variable (C) in
noncomputable def completion : ValuedModule R where
  Obj ι _ := Completion (C.Obj ι)
  hom := completionHom
  mapSup X t Y := sup X t Y
  infComap X t Y := inf X t Y
  val := v
  nonempty ι _ := (C.nonempty ι).map (↑)
  one_mem _ := sup_one
  mul_mem := mul_mem_completionHom
  mem_mapSup := mem_completionHom_mapSup
  mem_infComap := mem_completionHom_infComap
  val_mono le := sub_nonneg.1 (dist_nonneg.trans_eq (dist_of_mem_completionHom le))
  modular X t Y := induction_on₂ X Y closed (by simp [C.modular])
  eq_of_val_le le ge := dist_le_zero.1 ((dist_of_mem_completionHom le).trans_le (sub_nonpos.2 ge))

variable (ι) in
noncomputable def completionEquiv : Completion (C.Obj ι) ≃ᵢ C.completion.Sub ι :=
  ⟨.refl _, .of_dist_eq fun _ _ => completion_dist.symm⟩

instance : CompleteSpace (C.completion.Sub ι) := (completionEquiv ι).symm.completeSpace

variable (C) in
noncomputable def toSub (A : C.Obj ι) : C.completion.Sub ι := completionEquiv ι A

variable (C ι) in
theorem denseRange_toSub : DenseRange (C.toSub (ι := ι)) :=
  (completionEquiv ι).surjective.denseRange.comp denseRange_coe (completionEquiv ι).continuous

theorem mem_toSub_hom (ht : t ∈ C.hom A B) : t ∈ (C.toSub A).hom (C.toSub B) :=
  mem_hom_iff_mapsTo_points.1 (show sup ↑A t ↑B = B by simp [ht])

variable (A t B)

theorem toSub_mapSup : C.toSub (C.mapSup A t B) = (C.toSub A).mapSup t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_mapSup).symm

theorem toSub_infComap : C.toSub (C.infComap A t B) = (C.toSub A).infComap t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_infComap).symm

theorem val_toSub : MetricLattice.val (C.toSub A) = C.val A := extension_coe uniformContinuous_val A

attribute [irreducible] completion

end Premodule

theorem ValuedModule.exists_extension_of_denseRange {O K T : Type} [CommRing O] [CommRing K]
    [Algebra O K] (σ : O →+* R) {M : ValuedModule K} {N : ValuedModule R}
    [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)]
    {φ : ∀ {ι} [Fintype ι], PositivePrimitiveFormula O T ι → M.Sub ι}
    {ψ : ∀ {ι} [Fintype ι], PositivePrimitiveFormula O T ι → N.Sub ι}
    (dense : ∀ ι [Fintype ι], DenseRange (φ (ι := ι)))
    (infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      φ (w.infComap t w') = (φ w).infComap (t.mapAlgebraMap K) (φ w') ∧
        ψ (w.infComap t w') = (ψ w).infComap (t.map σ) (ψ w'))
    (val_sub : ∀ {ι} [Fintype ι] (w w' : PositivePrimitiveFormula O T ι),
      val (ψ w) - val (ψ w') = val (φ w) - val (φ w')) :
    ∃ r : M.Reduction σ N, (∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
      r.app (A.infComap (t.mapAlgebraMap K) B) = (r.app A).infComap (t.map σ) (r.app B)) ∧
      ∀ {ι} [Fintype ι] (w : PositivePrimitiveFormula O T ι), r.app (φ w) = ψ w := by
  classical
  have dist_le (ι : Type) [Fintype ι] (w w' : PositivePrimitiveFormula O T ι) :
      dist (ψ w) (ψ w') ≤ (1 : NNReal) * dist (φ w) (φ w') := by
    let meet := w.infComap 1 w'
    obtain ⟨hφ, hψ⟩ : φ meet = φ w ⊓ φ w' ∧ ψ meet = ψ w ⊓ ψ w' := by simpa using infComap w 1 w'
    simp only [dist_eq_val_add_sub, ← hφ, ← hψ, NNReal.coe_one]
    linarith [val_sub w meet, val_sub w' meet]
  choose f lipschitz agree using fun ι [Fintype ι] =>
    (dense ι).exists_lipschitzWith_extension (dist_le ι)
  have continuous (ι : Type) [Fintype ι] : Continuous (f ι) := (lipschitz ι).continuous
  have val_f {ι : Type} [Fintype ι] (X Y) : val (f ι X) - val (f ι Y) = val X - val Y :=
    (dense ι).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (by simp [agree, val_sub]) X Y
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] (X) (t : Matrix κ ι O) (Y) :
      f ι (X.infComap (t.mapAlgebraMap K) Y) = (f ι X).infComap (t.map σ) (f κ Y) := by
    refine (dense ι).induction_on X (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
    refine (dense κ).induction_on Y (isClosed_eq (by fun_prop) (by fun_prop)) fun w' => ?_
    simp only [← (infComap w t w').1, ← (infComap w t w').2, agree]
  exact ⟨⟨f _, .of_le_infComap fun X t Y => (exact X t Y).le, val_f⟩, exact, agree _⟩
