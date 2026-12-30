import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open HomotopyCategory (quotient)
open Filter Topology
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}
  {E F H : ∀ i, 𝔸.Large (R i)} {X Y : FamHomotopyCategory 𝒜 R}

theorem eventually_big {p : ℕ → Lim R U c → Prop} (h : ∀ k, ∀ᶠ L in big R U c, p k L) : ∀ᶠ L in big R U c, ∀ k, p k L := by
  choose κ _ h using fun k => (atTop_basis.comap Lim.κ).eventually_iff.1 (h k)
  obtain ⟨b, le⟩ := Cardinal.bddAbove_of_small (s := .range κ)
  exact ((eventually_ge_atTop b).comap Lim.κ).mono fun L l k => h k ((le ⟨k, rfl⟩).trans l)

namespace HasZeroLimit

theorem of_le (e : HasZeroLimit U c E) (h : HasZeroLimit U c H) (le : ∀ a j, ∃ b k b' k', ∀ i, (F i).hl a j ≤ (E i).hl b k + (H i).hl b' k') : HasZeroLimit U c F := fun a j =>
  have ⟨b, k, b', k', le⟩ := le a j
  tendsto_nhds_bot_mono' (by simpa using (e b k).add (h b' k') : Tendsto (fun i => c i * (E i).hl b k + c i * (H i).hl b' k') U (𝓝 0))
    fun i => by grw [le, mul_add]

theorem of_zero (h : ∀ᶠ i in U, IsZero (E i)) : HasZeroLimit U c E := fun _ _ => tendsto_const_nhds.congr' (h.mono fun _ z => by simp [Large.isZero_iff.1 z])

theorem iso (h : HasZeroLimit U c E) (e : ∀ i, E i ≅ F i) : HasZeroLimit U c F := fun a j => by simpa only [cohomologyLength_congr₂ (e _)] using h a j

theorem twist (h : HasZeroLimit U c E) (g) : HasZeroLimit U c fun i => (𝔸.twist _ g).obj (E i) := fun a j => by simpa using h (a + g) j

theorem ext₂ (t : ∀ i, IsExt (E i) (F i) (H i)) (e : HasZeroLimit U c E) (h : HasZeroLimit U c H) : HasZeroLimit U c F := e.of_le h fun a j => ⟨a, j, a, j, fun i => cohomologyLength_le_add (t i) a j⟩

theorem shift (h : HasZeroLimit U c E) (n : ℤ) : HasZeroLimit U c fun i => (E i)⟦n⟧ := fun a j => by simpa using h a (j + n)

theorem ext₁ (t : ∀ i, IsExt (E i) (F i) (H i)) (f : HasZeroLimit U c F) (h : HasZeroLimit U c H) : HasZeroLimit U c E := ext₂ (fun i => (t i).inv) (h.shift _) f

theorem cone (h : HasZeroLimit U c E) (z) : HasZeroLimit U c fun i => on z (E i) := ext₂ (fun _ => (ext_cone _).rot) (h.twist z.g) (h.shift 1)

theorem of_norm {E : ∀ i, 𝔸.Mod (R i)} (h : Tendsto (fun i => c i * ‖E i‖) U (𝓝 0)) : HasZeroLimit U c fun i => (E i).obj := fun a j => by
  obtain ⟨C, le⟩ := 𝔸.exists_tsum_cohomologyLength_le a
  refine tendsto_nhds_bot_mono' (f := fun i => C * ENNReal.ofReal (c i * ‖E i‖))
    (by simpa using ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_ofReal h) (by simp)) fun i => ?_
  dsimp only
  grw [ENNReal.le_tsum (f := (E i).obj.hl a) j, le, ENNReal.ofReal_mul (c i).coe_nonneg, FinPart.ofReal_norm]; simp [mul_left_comm]

theorem isZero (h : HasZeroLimit U c E) (l : IsLocal 𝔸 X) (e : ∀ i, (value 𝔸 (ev R i)).obj X ≅ E i) : ∀ᶠ L in big R U c, IsZero ((value 𝔸 L.Φ).obj X) :=
  (l.tends e).hl.mono fun _ t => Large.isZero_iff.2 fun a j => tendsto_nhds_unique (t a j 1 (by simp) ((h a j).eventually (ge_mem_nhds one_pos))) (h a j)

end HasZeroLimit

theorem exists_map (f : ∀ i, (value 𝔸 (ev R i)).obj X ⟶ E i) :
    ∃ (Y : _) (u : X ⟶ Y), IsLocal 𝔸 Y ∧ ∀ i, ∃ e : E i ≅ (value 𝔸 (ev R i)).obj Y, (value 𝔸 (ev R i)).map u = f i ≫ e.hom := by
  choose K u s o w _ using fun i => exists_left_fraction (K := (mapFamCochainComplex (ev R i)).obj X.as) (f i ≫ (E i).complexIso.hom)
  obtain ⟨P, v, p, k⟩ := exists_strict 𝔸 X u
  choose j k using k
  exact ⟨P, _, p, fun i => ⟨(E i).complexIso ≪≫ asIso ((𝔸.Q _).map (s i)) ≪≫ j i, (k i).trans (by rw [← w]; simp)⟩⟩

theorem map_zero (l : IsLocal 𝔸 Y) {f : X ⟶ Y} (h : ∀ i, (value 𝔸 (ev R i)).map f = 0) : ∀ᶠ L in big R U c, (value 𝔸 L.Φ).map f = 0 := by
  obtain ⟨m : X.as ⟶ Y.as, rfl⟩ := (quotient ..).map_surjective f
  choose K s o z using fun i => exists_homotopy (𝔸 := 𝔸) (u := (mapFamCochainComplex (ev R i)).map m) (h i)
  obtain ⟨P, v, p, k⟩ := exists_strict 𝔸 Y s
  let u : Y ⟶ P := (quotient ..).map (toPi (X := Y.as) s) ≫ v
  have zero : (quotient ..).map m ≫ u = 0 := ((quotient ..).map_comp_assoc m _ v).symm.trans <| by
    rw [HomotopyCategory.eq_of_homotopy _ _ (piHomotopy (f := m ≫ toPi (X := Y.as) s) fun i => (z i).some), Functor.map_zero, zero_comp]
  have loc : IsLocal 𝔸 (cone u) := localClass.ext₃ (ext_cone u) l p
  filter_upwards [(loc.tends fun _ => .refl _).isZero fun i => ((tri_cone u).map (value 𝔸 (ev R i))).isIso_left.1
    (let ⟨j, e⟩ := k i; Eq.subst (motive := IsIso) e.symm (IsIso.comp_isIso' (o i) j.isIso_hom))] with L z
  have := ((tri_cone u).map (value 𝔸 L.Φ)).isIso_left.2 z
  exact zero_of_comp_mono ((value 𝔸 L.Φ).map u) (((value 𝔸 L.Φ).map_comp ..).symm.trans ((congrArg _ zero).trans (Functor.map_zero ..)))

theorem HasZeroLimit.map_zero (z : HasZeroLimit U c E) (l : IsLocal 𝔸 Y) {f : X ⟶ Y}
    (h : ∀ i, ∃ (u : _ ⟶ E i) (v : _), u ≫ v = (value 𝔸 (ev R i)).map f) : ∀ᶠ L in big R U c, (value 𝔸 L.Φ).map f = 0 := by
  choose a b h using h
  obtain ⟨P, u, p, e⟩ := exists_map a
  choose j e using e
  obtain ⟨W, w, t⟩ := IsTri.cocone u
  filter_upwards [z.isZero p fun i => (j i).symm, Tower.map_zero l (f := w ≫ f) fun i => by
    rw [Functor.map_comp, ← h, ← (Iso.comp_inv_eq _).2 (e i), Category.assoc, (t.map _).zero_assoc, zero_comp]] with L z e
  have := (t.map (value 𝔸 L.Φ)).isIso_left.2 z
  exact zero_of_epi_comp ((value 𝔸 L.Φ).map w) ((Functor.map_comp ..).symm.trans e)

theorem exists_tower {Q : ℕ → ∀ i, 𝔸.Large (R i)} (ι : ∀ k i, Q k i ⟶ Q (k + 1) i) : ∃ (X : ℕ → FamCochainComplex 𝒜 R) (f : ∀ k, X k ⟶ X (k + 1))
    (e : ∀ k i, Q k i ≅ (𝔸.Q _).obj ((mapFamCochainComplex (ev R i)).obj (X k))), (∀ k, IsLocal 𝔸 ((quotient ..).obj (X k))) ∧
      ∀ k i, Strict (e k i) (e (k + 1) i) (ι k i) ((mapFamCochainComplex (ev R i)).map (f k)) := by
  let State (k) := Σ X : {X : FamHomotopyCategory 𝒜 R // IsLocal 𝔸 X}, ∀ i, Q k i ≅ (value 𝔸 (ev R i)).obj X.1
  have step (k) (s : State k) : ∃ (t : State (k + 1)) (f : s.1.1.as ⟶ t.1.1.as),
      ∀ i, ι k i ≫ (t.2 i).hom = (s.2 i).hom ≫ (value 𝔸 (ev R i)).map ((quotient ..).map f) := by
    obtain ⟨Y, u, l, e⟩ := exists_map fun i => (s.2 i).inv ≫ ι k i
    choose j e using e
    obtain ⟨f : s.1.1.as ⟶ Y.as, rfl⟩ := (quotient ..).map_surjective u
    exact ⟨⟨⟨Y, l⟩, j⟩, f, fun i => (Iso.inv_comp_eq _).1 ((e i).trans (Category.assoc ..)).symm⟩
  choose next f e using step
  obtain ⟨P, u, l, o⟩ := exists_isLocal 𝔸 ((quotient ..).obj (piComplex fun i => (Q 0 i).cx))
  let s (k) : State k := k.rec ⟨⟨P, l⟩, fun i => (Q 0 i).complexIso ≪≫ @asIso _ _ _ _ _ (o i)⟩ next
  exact ⟨fun k => (s k).1.1.as, fun k => f k (s k), fun k => (s k).2, fun k => (s k).1.2, fun k => e k (s k)⟩

end FormsAsCovers.Boundary.Tower
