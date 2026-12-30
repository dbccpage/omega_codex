import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.WeightOnePlaces
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateConditions
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.SurfaceType
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
open Filter Topology Weights Layers.Existence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicInertiaSubgroup)
open AbsoluteGrothendieck.L0 (chi)

variable {K : Type} [Field K] {X : Extension K} {Y Z : X.Level} {p : ℕ} [Fact p.Prime]
  {ι κ : AlgebraicClosure K →+* PadicAlgCl p}

scoped instance isTopologicalGroup_level : IsTopologicalGroup Y.R := Y.toExtension.isTopologicalGroup

scoped instance compactSpace_ker : CompactSpace Y.proj.ker := Y.toExtension.compactSpace_Δ

variable (Y) in
abbrev cusps : Set Y.proj.ker := {x | x.1.1 ∈ X.cuspidal}

variable (Y) in
theorem nonempty_presentation (hX : X.IsHyperbolic) : Nonempty (Presentation (cusps Y)) := by
  obtain ⟨g, n, hg, a, b, c, h, hc⟩ := hX.type
  have P : Presentation {x : X.Δ | x.1 ∈ X.cuspidal} := by
    refine ⟨a, b, c, h, hg, fun x => ⟨fun ⟨I, hI, hx⟩ => ?_,
      fun ⟨i, d, hx⟩ => ⟨_, hc.ge ⟨i, d, rfl⟩, (Filling.coe_mem_cyc _ _).2 hx⟩⟩⟩
    obtain ⟨i, d, rfl⟩ := hc.le hI
    exact ⟨i, d, (Filling.coe_mem_cyc _ _).1 hx⟩
  exact (P.exists_cover 2 _ (isOpenEmbedding_toGeometric Y)).nonempty

theorem IsClass.conj (hX : X.IsHyperbolic) {f : Y.proj.ker → ℚ_[p]} (hf : IsClass (cusps Y) f)
    (r : Y.R) : IsClass (cusps Y) (f ∘ MulAut.conjNormal r) :=
  (hf.comp (MulAut.conjNormal (H := Y.proj.ker) r).toMonoidHom
    ((continuous_conjNormal Y).comp (.prodMk_right r))).mono fun _ => hX.conj_mem r _

variable (κ) in
def MultiplierWeightOne (P : Presentation (cusps Y)) : Prop :=
  ∃ z : ℂ_[p], z ≠ 0 ∧ ∀ᶠ e : localGroup X κ in 𝓝 1, e.1.2 ∈ padicInertiaSubgroup p →
    ∀ (he : e.1.1 ∈ Y.R) (f f' : Y.proj.ker → ℚ_[p]), IsClass (cusps Y) f → IsClass (cusps Y) f' →
      algebraMap _ _ (P.form (f ∘ MulAut.conjNormal ⟨_, he⟩) (f' ∘ MulAut.conjNormal ⟨_, he⟩)) * z =
        chi p e.1.2 * e.1.2 • z * algebraMap _ _ (P.form f f')

variable (P : Presentation (cusps Y)) {ψ : Y.proj.ker → ℂ_[p]}

theorem multiplierWeightOne_of_cusp (hX : X.IsHyperbolic) (hψ : IsWeightOneClass κ Y ψ) {i : Fin P.n}
    (hi : ψ (P.c i) ≠ 0) : MultiplierWeightOne κ P := by
  have kept (j) : ∀ᶠ r : Y.R in 𝓝 1, MulAut.conjNormal r (P.c j) ∈ cusp (P.c j) :=
    ((((continuous_conjNormal Y).comp (.prodMk_left (P.c j))).tendsto' 1 _ (by simp)).eventually
      (P.eventually_mem_cusp j)).mono fun r h => h (hX.conj_mem r _ (P.loop_mem j))
  obtain ⟨W, hW, h⟩ := (mem_nhds_induced _ _ _).1 (eventually_all.2 kept)
  refine ⟨_, hi, ?_⟩
  filter_upwards [(continuous_localInclusion X κ).tendsto 1 hW] with e hW _ he f f' hf hf'
  rw [← hψ.conj e he]
  exact P.form_comp_mul hf hf' (MulAut.conjNormal (H := Y.proj.ker) ⟨_, he⟩).toMonoidHom
    (h (a := ⟨_, he⟩) hW) hψ.isClass i

section filling
variable {X' : Extension Y.L} (F : Y.Filling X')

def fill : Y.proj.ker →* X'.Δ :=
  (F.map.comp Y.proj.ker.subtype).codRestrict _ fun x => (F.proj_map x).trans x.2

theorem continuous_fill : Continuous (fill F) :=
  (F.continuous.comp continuous_subtype_val).subtype_mk _

theorem fill_surjective : Function.Surjective (fill F) := by
  rintro ⟨x, hx⟩
  obtain ⟨r, rfl⟩ := F.surjective x
  exact ⟨⟨r, (F.proj_map r).symm.trans hx⟩, rfl⟩

theorem ker_fill_le (N : Subgroup Y.proj.ker) (hN : IsClosed (N : Set Y.proj.ker))
    (h : cusps Y ⊆ N) : (fill F).ker ≤ N := fun x hx => by
  obtain ⟨y, hy, e⟩ := Filling.mem_of_map_eq_one F (N.map (X.Δ.subtype.comp (toGeometric Y)))
    ((continuous_subtype_val.comp (isOpenEmbedding_toGeometric Y).continuous).isClosedMap _ hN)
    (fun r hr => ⟨⟨r, by simp [← F.proj_map, Filling.map_cuspidal F r hr]⟩, h hr, rfl⟩)
    x (congrArg Subtype.val hx)
  obtain rfl : y = x := Subtype.ext (Subtype.ext e)
  exact hy

theorem presents_fill : ∃ c : Fin 0 → X'.Δ, IsSurfacePresentation (fill F ∘ P.a) (fill F ∘ P.b) c :=
  Filling.presentation_of_kill (isSurfacePresentation_iff.1 P.presents)
    ⟨continuous_fill F, fill_surjective F,
      Set.forall_mem_range.2 fun i => Subtype.ext (Filling.map_cuspidal F _ (P.loop_mem i)),
      fun _ _ _ t ht h => ker_fill_le F t.ker (ht.isClosed_fiber 1)
        (P.subset_normal (ht.isClosed_fiber 1) fun i => h _ ⟨i, rfl⟩)⟩

theorem IsClass.exists_fill {M : Type} [NormedAddCommGroup M] {f : Y.proj.ker → M}
    (hf : IsClass (cusps Y) f) : ∃ φ : X'.Δ → M, IsClass ∅ φ ∧ φ ∘ fill F = f := by
  let φ := (fill F).liftOfSurjective (fill_surjective F) ⟨_, ker_fill_le F _ hf.isClosed_ker hf.3⟩
  have h : (fun x => (φ x).toAdd) ∘ fill F = f := funext fun x =>
    show φ (fill F x) = hf.hom x from (fill F).liftOfRightInverse_comp_apply _ _ _ x
  exact ⟨_, ⟨((continuous_fill F).isClosedMap.isQuotientMap (continuous_fill F)
    (fill_surjective F)).continuous_iff.2 (h.symm ▸ hf.1), φ.map_mul, by simp⟩, h⟩

theorem fill_conj (r : Y.R) (x : Y.proj.ker) :
    fill F (MulAut.conjNormal r x) = MulAut.conjNormal (F.map r) (fill F x) :=
  Subtype.ext (show F.map (r * x * r⁻¹) = F.map r * F.map x * (F.map r)⁻¹ by simp)

theorem map_mem_localGroup (r : Y.R) (s) :
    (F.map r, s) ∈ localGroup X' (κ.comp Y.τ.toRingHom) ↔ (r.1, s) ∈ localGroup X κ :=
  (forall_congr' fun y => by simp [F.proj_map, Y.proj_apply]).trans Y.τ.surjective.forall.symm

include F

theorem weightOne_filling (hψ : IsWeightOneClass κ Y ψ) (h : IsClass (cusps Y) ψ) :
    AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X' (κ.comp Y.τ.toRingHom)) := by
  obtain ⟨φ, hφ, rfl⟩ := h.exists_fill F
  let k := localKerEquiv X' (κ.comp Y.τ.toRingHom)
  refine ⟨⊤, fun u => φ (k u), ⊤, isOpen_univ, isOpen_univ,
    fun e => hψ.ne_zero (funext fun x => congrFun e ⟨k.symm (fill F x), trivial⟩),
    ⟨hφ.1.comp (k.continuous.comp continuous_subtype_val), fun u v => hφ.2 (k u) (k v)⟩, ?_⟩
  rintro ⟨⟨e, s⟩, he⟩ - u y hy
  obtain ⟨r, rfl⟩ := F.surjective e
  obtain ⟨x, hx⟩ := fill_surjective F (k u)
  have := hψ.conj ⟨_, (map_mem_localGroup F r s).1 he⟩ r.2 x
  simp only [Function.comp_apply, fill_conj, hx] at this
  exact ⟨trivial, (congrArg φ (Subtype.ext (congrArg (·.1.1) hy))).trans this⟩

theorem multiplierWeightOne_of_filling (hX : X.IsHyperbolic) (hX' : X'.IsClosedSurface) (odd : p ≠ 2)
    (hT : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X κ)) (h1 : AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X' (κ.comp Y.τ.toRingHom))) :
    MultiplierWeightOne κ P := by
  obtain ⟨g, hg, hX'⟩ := hX'
  obtain ⟨c, hc⟩ := presents_fill P F
  obtain ⟨rfl, -⟩ := hX'.unique ⟨_, _, c, hc, by simp [F.cuspGroups]⟩
  let k := localKerEquiv X' (κ.comp Y.τ.toRingHom)
  replace hc := preAll_of_isSurfacePresentation k.symm hc
  rw [Subsingleton.elim (_ ∘ c) (AbsoluteGrothendieck.NodalSurfaceGroup.nl _)] at hc
  obtain ⟨U, hU, h⟩ := (AbsoluteGrothendieck.CharacterOnH2FromWeights.profiniteInertiaChiOnH2Iff_holds p odd _ _ _ _ _ _
    ⟨isOpen_decomposition _, continuous_localProj _ _, localProj_surjective _ _, hg, hc⟩
    (PullBack.local_of_hodgeTate hX'.isFinitelyGenerated F.cuspGroups fun _ V =>
      PullBack.hodgeTate_layer (Filling.pullbackLayer F V) hX.type hT)).1 h1
  refine ⟨1, one_ne_zero, ?_⟩
  filter_upwards [(hU.preimage continuous_subtype_val.snd).mem_nhds U.one_mem]
    with e hU hI he f f' hf hf'
  obtain ⟨φ, hφ, rfl⟩ := hf.exists_fill F
  obtain ⟨φ', hφ', rfl⟩ := hf'.exists_fill F
  let e' : localGroup X' (κ.comp Y.τ.toRingHom) := ⟨_, (map_mem_localGroup F ⟨_, he⟩ e.1.2).2 e.2⟩
  let a := k.symm ∘ fill F ∘ P.a
  let b := k.symm ∘ fill F ∘ P.b
  have := intersectionForm_eq_of_integral (MulAut.conjNormal e' ∘ a) (MulAut.conjNormal e' ∘ b) a b
    (h e' hU hI) (hφ.comp k.toMonoidHom k.continuous) (hφ'.comp k.toMonoidHom k.continuous)
  rw [show e.1.2 • (1 : ℂ_[p]) = 1 from smul_one e.1.2]
  simp only [mul_one, Function.comp_def, fill_conj]
  exact (congrArg (algebraMap _ ℂ_[p]) this).trans (map_mul ..)

end filling

theorem multiplierWeightOne_of_le (hX : X.IsHyperbolic) (hZ : Z.R ≤ Y.R)
    (h : ∀ Q : Presentation (cusps Z), MultiplierWeightOne κ Q) : MultiplierWeightOne κ P := by
  let j : Z.proj.ker →* Y.proj.ker := .mk'
    (fun x => ⟨⟨x.1.1, hZ x.1.2⟩, (Y.mem_ker_proj _).2 (toGeometric Z x).2⟩) fun _ _ => rfl
  have hj := (isOpenEmbedding_toGeometric Y).of_comp j (isOpenEmbedding_toGeometric Z)
  have cover := P.exists_cover p j hj
  rw [show j ⁻¹' cusps Y = cusps Z from rfl] at cover
  obtain ⟨Q, d, hd, hQ⟩ := cover
  obtain ⟨z, hz, h⟩ := h Q
  refine ⟨z, hz, ?_⟩
  filter_upwards [h, (eventually_localGroup X κ).2 ⟨Z.R, fun _ => id⟩] with e h hZ hI he f f' hf hf'
  have comm (f : Y.proj.ker → ℚ_[p]) : (f ∘ j) ∘ MulAut.conjNormal (H := Z.proj.ker) ⟨_, hZ⟩ =
      (f ∘ MulAut.conjNormal (H := Y.proj.ker) ⟨_, he⟩) ∘ j :=
    funext fun x => congrArg f (Subtype.ext (Subtype.ext rfl))
  replace h := h hI hZ (f ∘ j) (f' ∘ j) (hf.comp j hj.continuous) (hf'.comp j hj.continuous)
  rw [comm, comm, hQ _ _ (hf.conj hX _) (hf'.conj hX _), hQ f f' hf hf', map_mul, map_mul,
    map_natCast] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hd) (by linear_combination h)

theorem multiplierWeightOne [NumberField K] (hX : X.IsHyperbolic) (odd : p ≠ 2) {v : Place K}
    (hι : Induces ι v) (hκ : Induces κ v) (hT : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X κ))
    (h1 : AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X ι)) : MultiplierWeightOne κ P := by
  obtain ⟨R, hR⟩ := exists_isWeightOneClass hι hκ h1
  obtain ⟨Z, X', hZ, ⟨F⟩, hX'⟩ := fillingsExist K X hX (R ⊓ Y.R)
  obtain ⟨ψ, hψ⟩ := hR Z (hZ.trans inf_le_left)
  refine multiplierWeightOne_of_le P hX (hZ.trans inf_le_right) fun Q => ?_
  obtain h | ⟨i, hi⟩ := forall_or_exists_not fun i => ψ (Q.c i) = 0
  · exact multiplierWeightOne_of_filling Q F hX hX' odd hT
      (weightOne_filling F hψ (Q.isClass hψ.isClass h))
  · exact multiplierWeightOne_of_cusp Q hX hψ hi

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
