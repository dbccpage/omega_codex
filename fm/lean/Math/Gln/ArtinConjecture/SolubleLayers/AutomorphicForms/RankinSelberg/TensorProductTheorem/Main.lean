import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.TensorProductTheorem.SphericalFactors
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.TensorProductTheorem.SumOfProducts
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.TensorProductTheorem.WhittakerModel
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Tens
open ArtinGalois.SliceCentralCharacter ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mz RankinSelbergTheory.WhittakerModels.XArch
open ArtinGalois.PW (conjOf places)
open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv)
open RankinSelbergTheory (PartialWhittakerCoefficient pW χb)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N n : ℕ} {Tw : Tower2 k} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}
  {f : RamanujanSelberg.G k (2 * n + 1) → ℂ} {π : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1))} {E₀ : Finset (places k).V} {g : GlobalChoices k} {d : RankinSelbergTheory.G k (2 * n + 1)}

def above (E₀ : Finset (places k).V) : Finset (RamanujanSelberg.Pl k) := E₀.image (·.1) ∪ E₀.image fun v => conjOf v.1

theorem notMem_above {w} : w ∉ above E₀ ↔ ∀ v ∈ E₀, w ≠ v.1 ∧ w ≠ conjOf v.1 := by
  simp only [above, Finset.mem_union, Finset.mem_image]; grind

theorem sat_eq (l : RamanujanSelberg.Link f π) {w a} (h : RamanujanSelberg.Sat w f a) : (π.loc w).Sph ∧ RamanujanSelberg.satR π w = a := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ f π w l).1 a h

theorem fix_iff {φ : RankinSelbergTheory.G k N → ℂ} {w u} : (∀ x, φ (e (x * RamanujanSelberg.finitePlaceEmbedding w u)) = φ (e x)) ↔ ∀ x, φ (x * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w u) = φ x := by
  simp only [(e (K := k) (n := N)).surjective.forall, map_mul, (RamanujanSelberg.isoB k _ e isAdelicModelComparison_productModelEquiv).2.1]

theorem exists_bounded_of_mem_space (l : RamanujanSelberg.Link f π) {φ} (h : φ ∈ ArtinGalois.Aut.SatakeSpan f) : ∃ ψ ∈ π.1, (∃ C, ∀ x, ‖ψ x‖ ≤ C) ∧ φ = fun x => ψ (e x) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, ⟨0, fun _ => norm_zero.le⟩, rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨x, mx, ⟨_, hx⟩, rfl⟩ := a
    obtain ⟨y, my, ⟨_, hy⟩, rfl⟩ := b
    exact ⟨_, add_mem mx my, ⟨_, fun z => norm_add_le_of_le (hx z) (hy z)⟩, rfl⟩
  | smul c _ _ a =>
    obtain ⟨x, mx, ⟨C, hx⟩, rfl⟩ := a
    exact ⟨_, π.1.smul_mem c mx, ⟨‖c‖ * C, fun z => norm_mul_le_of_le le_rfl (hx z)⟩, rfl⟩
  | mem φ h =>
    obtain ⟨ψ, rfl⟩ : ∃ ψ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, φ = fun x => ψ (e x) := ⟨φ ∘ e.symm, by simp⟩
    exact ⟨ψ, RamanujanSelberg.CuspFormDictionary.mem_of_sat isAdelicModelComparison_productModelEquiv (Nat.succ_pos _) h.2.1 ((h.2.2.and h.1).mono fun w ⟨k, a, s⟩ => (sat_eq l s).2 ▸ k a s),
      (Norm.cb_of_isCuspForm_comp h.2.1).bdd, rfl⟩

theorem mem_space_of_eventually_spherical (hu : π.Unitary) (l : RamanujanSelberg.Link f π) (s : ArtinGalois.Aut.Sph f) {φ} (m : φ ∈ π.fin)
    (fix : ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w u) φ = φ) : (fun x => φ (e x)) ∈ ArtinGalois.Aut.SatakeSpan f := by
  obtain rfl | ne := eq_or_ne φ 0
  · exact zero_mem _
  refine Submodule.subset_span ⟨s, RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom k _ e φ isAdelicModelComparison_productModelEquiv (RamanujanSelberg.bdd k _ π (Nat.succ_pos _) hu φ m ne), fix.mono fun w fix a h => ?_⟩
  obtain ⟨-, -, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k _ π w
  obtain ⟨α, p⟩ := s.1 (sat_eq l h).1
  rw [← (sat_eq l h).2, t α p]
  refine ⟨by simp [AutomorphicRepresentationsGL.ms], ?_⟩
  simp only [RamanujanSelberg.hecke, map_mul, (RamanujanSelberg.isoB k _ e isAdelicModelComparison_productModelEquiv).2.1]
  exact ⟨fun u h x => congrFun (fix u ((RamanujanSelberg.hkL k _ w).1.le h)) (e x), fun ϖ u j le x => RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ π w α p φ m fix ϖ u j le (e x)⟩

variable (g τ π d) in
structure Model : Prop where
  un : π.Unitary
  ex : ∃ f : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ f
  link : ∀ f, IsFormOfMember τ f → RamanujanSelberg.Link f π
  inf : ∀ σ, π.inf σ = (Tw.l σ).map fun m : ℤ => (m : ℂ)
  wc : ∀ φ ∈ π.1, ∀ x, (g.Z _).WhittakerCoefficientAt (fun y => φ (e y)) x = PartialWhittakerCoefficient (χb k true) 1 φ (d * e x)
  wh : ∀ (v : RamanujanSelberg.Pl k) W, (W ∈ AutomorphicRepresentationsGL.Wh (π.loc v) (RankinSelbergTheory.ψb true v) → (fun x => W (cp v d.2 * x)) ∈ AutomorphicRepresentationsGL.Wh (π.loc v) ((g.Z (2 * n + 1)).ψl v)) ∧
    (W ∈ AutomorphicRepresentationsGL.Wh (π.loc v) ((g.Z (2 * n + 1)).ψl v) → (fun x => W ((cp v d.2)⁻¹ * x)) ∈ AutomorphicRepresentationsGL.Wh (π.loc v) (RankinSelbergTheory.ψb true v))

variable (g τ) in
theorem exists_model (hN : Tw.N = 2 * n + 1) : ∃ π, Model τ π g (diag (g.Z (2 * n + 1))) := by
  obtain ⟨f, m⟩ : ∃ f : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ f := by
    obtain ⟨t, -, h⟩ := i.2.2
    obtain ⟨⟨m, _, f, c⟩, h⟩ := (h.subset τ.2.1).1
    obtain rfl : m = 2 * n + 1 := h.1.1.trans hN
    exact ⟨f, c, h⟩
  have dn (f) (m : IsFormOfMember τ f) : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)), π.Unitary ∧ RamanujanSelberg.Link f π := RamanujanSelberg.down k ⟨2 * n + 1, Nat.succ_pos _, f, m.1⟩
  obtain ⟨π, hu, l⟩ := dn f m
  obtain ⟨φ, mem, -, eq⟩ := exists_bounded_of_mem_space l (Submodule.subset_span ⟨m.2.1.2.2.1, m.1, .of_forall fun _ _ => id⟩)
  have cb : RamanujanSelberg.Cb φ := Norm.cb_of_isCuspForm_comp (eq ▸ m.1)
  obtain ⟨wc, wh⟩ := diag_spec (g.Z (2 * n + 1)) (Nat.succ_pos _) mem (Norm.cuspFunction_of_cb cb) cb.ne
  refine ⟨π, hu, ⟨f, m⟩, fun f' m' => ?_, fun σ => l.2 _ _ (m.2.2.1 σ), wc, wh⟩
  obtain ⟨π', -, l'⟩ := dn f' m'
  rwa [RamanujanSelberg.CuspFormDictionary.eq_of_eventually_satake_eq (Nat.succ_pos _) (Tw.S.eventually_cofinite_notMem.mono fun w o =>
    (sat_eq l (m.2.2.2.1 ⟨w, o⟩)).2.trans (sat_eq l' (m'.2.2.2.1 ⟨w, o⟩)).2.symm)]

def ar (x : RankinSelbergTheory.ArchimedeanGL₃ k N) (w : InfinitePlace k) : Matrix (Fin N) (Fin N) ℂ := (x.2 ⟨w, IsTotallyComplex.isComplex w⟩).val

theorem injective_ar : Function.Injective (ar (k := k) (N := N)) := fun _ _ h => Prod.ext
  (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))) (funext fun w => Units.ext (congrFun h w.1))

namespace Model
variable (M : Model τ π g d)
include M

theorem lift {φ} (h : IsVectorOfMember τ φ) : ∃ ψ ∈ π.1, (∃ C, ∀ x, ‖ψ x‖ ≤ C) ∧ φ = fun x => ψ (e x) := h.elim fun f h => exists_bounded_of_mem_space (M.link f h.1) h.2

theorem fac_iff {φ} (m : φ ∈ π.1) {Wi W} : WhittakerFactorsOverFinitePlaces g (fun x => φ (e x)) Wi W ↔ ∀ x, PartialWhittakerCoefficient (χb k true) 1 φ (d * x) = pW (Wi ∘ ar) W x := by
  simp only [(e (K := k) (n := 2 * n + 1)).surjective.forall, WhittakerFactorsOverFinitePlaces, M.wc φ m]; rfl

theorem mod_iff {W} : InMod2 g E₀ τ W ↔ SphOff E₀ W ∧ ∀ w, W w ∈ AutomorphicRepresentationsGL.Wh (π.loc w) ((g.Z (2 * n + 1)).ψl w) :=
  M.ex.elim fun _ m => inMod2_iff g m M.link E₀ W

theorem realise {w W} (o : Occurs π w) (h : InMod2 g E₀ τ W) : ∃ φ : π.1, IsVectorOfMember τ (fun x => φ.1 (e x)) ∧ IsKFiniteUnramifiedOff E₀ (fun x => φ.1 (e x)) ∧
    ∀ x, PartialWhittakerCoefficient (χb k true) 1 φ.1 (d * x) = pW (fun y => w (d.1 * y)) W x := by
  obtain ⟨sp, wh⟩ := M.mod_iff.1 h
  have ae : RankinSelbergTheory.AeS W := (above E₀).eventually_cofinite_notMem.mono fun v o =>
    (sp v (notMem_above.1 o)).imp_right fun h u m => h u ((RamanujanSelberg.hkL k _ v).1.ge m)
  obtain ⟨φ, m, wk⟩ := o (fun v x => W v ((cp v d.2)⁻¹ * x))
    ⟨fun v => (M.wh v _).2 (wh v), by simpa only [map_one, mul_one, map_inv] using almostEverywhereSpherical_translate ae d.2⁻¹ 1⟩
  have fix {v : RamanujanSelberg.Pl k} {u} (h : ∀ x, W v (x * u) = W v x) : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v u) φ = φ :=
    sph_of (V := fun v x => W v ((cp v d.2)⁻¹ * x)) (Nat.succ_pos _) M.un ⟨φ, m.1⟩ wk fun x => by rw [← mul_assoc, h]
  refine ⟨⟨φ, m.1⟩, M.ex.imp fun f hf => ⟨hf, mem_space_of_eventually_spherical M.un (M.link f hf) hf.2.1.2.2.1 m (ae.mono fun v h u m => fix (h.2 u m))⟩,
    ⟨(Arch.kFin_iff φ).2 (rightFinite_mono m.2 (Set.forall_mem_image.2 fun _ h => LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨h, one_mem _⟩)),
      fun v o u m => fix_iff.2 (congrFun (fix ((sp v o).2 u m))), fun _ _ v _ => ?_⟩, fun x => ?_⟩
  · obtain ⟨L, -, y, eq⟩ := wh v
    obtain ⟨r, sm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (((RamanujanSelberg.satakeLocalComponentProperties_holds k _ π v).1.1 y).mem_nhds (by simp))
    exact ⟨_, SymplecticTransfer.principalCongruenceSubgroupGL_open r, fun u m => fix_iff.2 (congrFun (fix fun x => by simp only [eq, map_mul, Module.End.mul_apply, (sm u m).out]))⟩
  · simp only [wk, pW, Prod.fst_mul, Prod.snd_mul, map_mul, inv_mul_cancel_left]

theorem mem_pureTensorSpan (un : (g.Z (2 * n + 1)).Unr (above E₀)) {φ} (m : φ ∈ π.1) (good : IsKFiniteUnramifiedOff E₀ fun x => φ (e x)) :
    (fun x => PartialWhittakerCoefficient (χb k true) 1 φ (d * x)) ∈ pureTensorSpan π (g.Z (2 * n + 1)).ψl {fun y => w (d.1 * y) | (w) (_ : Occurs π w)} (above E₀) := by
  have sp (v) (o : v ∉ above E₀) (u) (m : u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * n + 1))) := fix_iff.1 (good.2.1 v (notMem_above.1 o) u ((RamanujanSelberg.hkL k _ v).1.ge m))
  obtain ⟨U, o, fix⟩ := exists_level (π.cont m) (above E₀) (fun w m => by
    obtain ⟨v, hv, h⟩ := not_forall₂.1 (notMem_above.not_right.1 m)
    obtain ⟨U, o, h⟩ := good.2.2 v hv w (by rwa [Finset.mem_insert, Finset.mem_singleton, or_iff_not_and_not])
    exact eventually_of_mem (o.mem_nhds U.one_mem) fun u m => fix_iff.1 (h u m)) sp
  refine pureTensorSpan_down ((Submodule.mem_comap (f := .funLeft ℂ ℂ (d * ·))).1 (whittaker_mem_of_products_mem RamanujanSelberg.bdd (Nat.succ_pos _) M.un ⟨φ, m⟩ ((Arch.kFin_iff φ).1 good.1) o fix
    fun w V o a => ?_)) (fun v => Norm.unram_of_unr un) fun v o u m x => by simp only [PartialWhittakerCoefficient, ← mul_assoc, sp v o u m]
  have ae := almostEverywhereSpherical_translate a.2 d.2 1
  simp only [map_one, mul_one] at ae
  exact Submodule.mem_iSup_of_mem (eventually_cofinite.1 ae).toFinset (Submodule.subset_span ⟨_, ⟨w, o, rfl⟩, _, fun v => (M.wh v _).1 (a.1 v),
    fun v o => not_not.1 ((Set.Finite.mem_toFinset _).not.1 o), funext fun x => by simp only [LinearMap.funLeft_apply, pW, Prod.fst_mul, Prod.snd_mul, map_mul]⟩)

theorem dec (un : (g.Z (2 * n + 1)).Unr (above E₀)) {φ} (h : IsVectorOfMember τ φ) (good : IsKFiniteUnramifiedOff E₀ φ) :
    ∃ (m : ℕ) (φs : Fin m → RamanujanSelberg.G k (2 * n + 1) → ℂ) (Ws : Fin m → ArF k (2 * n + 1))
      (Wfs : Fin m → ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), φ = ∑ j, φs j ∧
      ∀ j, IsVectorOfMember τ (φs j) ∧ IsKFiniteUnramifiedOff E₀ (φs j) ∧ InMod2 g E₀ τ (Wfs j) ∧ WhittakerFactorsOverFinitePlaces g (φs j) (Ws j) (Wfs j) := by
  obtain ⟨φ, m, -, rfl⟩ := M.lift h
  obtain ⟨r, c, F, sum⟩ := Submodule.mem_span_set'.1 (M.mem_pureTensorSpan un m good)
  choose L hL using exists_linear_partialWhittakerCoefficient (Nat.succ_pos _) M.un true
  have key (j) : ∃ (ψ : π.1) (Wi W : _), (IsVectorOfMember τ (fun x => ψ.1 (e x)) ∧ IsKFiniteUnramifiedOff E₀ (fun x => ψ.1 (e x)) ∧ InMod2 g E₀ τ W ∧
      WhittakerFactorsOverFinitePlaces g (fun x => ψ.1 (e x)) Wi W) ∧ ∀ x, L (d * x) ψ = c j * (F j).1 x := by
    obtain ⟨_, ⟨w, o, rfl⟩, W, wh, sp, eq⟩ := (F j).2
    have md : InMod2 g E₀ τ W := M.mod_iff.2 ⟨fun v o => (sp v (notMem_above.2 o)).imp_right fun h u m => h u ((RamanujanSelberg.hkL k _ v).1.le m), wh⟩
    obtain ⟨ψ, a, b, wk⟩ := M.realise (w := c j • w) (fun V a => (o V a).elim fun ψ h =>
      ⟨c j • ψ, ⟨π.1.smul_mem _ h.1.1, (finSub _).smul_mem _ h.1.2⟩, fun x => (hL x (c j • ⟨ψ, h.1.1⟩)).trans (by
        rw [map_smul, ← hL, h.2]; exact (mul_assoc ..).symm)⟩) md
    refine ⟨ψ, Function.extend ar (fun y => (c j • w) (d.1 * y)) 0, W, ⟨a, b, md, ?_⟩, fun x => ?_⟩
    · rwa [M.fac_iff ψ.2, Function.extend_comp injective_ar]
    · rw [← hL, wk, eq]; exact mul_assoc ..
  choose ψ Wi W ok wk using key
  obtain rfl : φ = (∑ j, ψ j).1 := sub_eq_zero.1 (RankinSelbergTheory.WhittakerModels.eq_zero_of_WK_eq_zero (Nat.succ_pos _) (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) (⟨φ, m⟩ - ∑ j, ψ j).2 ((mul_left_surjective d).forall.2 fun x => by
    refine (hL _ (⟨φ, m⟩ - ∑ j, ψ j)).trans ?_
    rw [map_sub, map_sum, ← hL, ← congrFun sum x]
    simp only [wk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_self]))
  exact ⟨r, _, Wi, W, funext fun x => by simp only [Submodule.coe_sum, Finset.sum_apply], ok⟩
end Model

theorem tensor_product_decomposition : ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces.GoodVectorFactorisableSum := by
  intro _ k _ _ _ _ _ _ _ _ _ _ _ g n _ _ κ Tw hN S y i τ φ
  obtain ⟨π, M⟩ := exists_model τ g hN
  refine M.dec ?_
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.E0, dif_pos y.2]; exact y.2.choose_spec.2.2.2.2.2.1 _

theorem TransY_holds : ArtinGalois.AutomorphicHeckeAnalysis.TensorDecompositionPieces.TransY := by
  intro _ k _ _ _ _ _ _ _ _ _ _ _ g n _ _ κ Tw hN S _ i' τ' φ Wi W' h good ne _ fac i τ W md
  obtain ⟨π', M'⟩ := exists_model τ' g hN
  obtain ⟨π, M⟩ := exists_model τ g hN
  generalize diag (g.Z (2 * n + 1)) = d at M M'
  obtain ⟨φ, m, bd, rfl⟩ := M'.lift h
  obtain ⟨ψ, a, b, wk⟩ := M.realise (w := fun y => Wi (ar (d.1⁻¹ * y))) (fun V => transfer RamanujanSelberg.bdd (Nat.succ_pos _) M'.un M.un
    (RankinSelbergTheory.Main.h2 k _ π' π M'.un M.un fun σ => (M'.inf σ).trans (M.inf σ).symm) ⟨φ, m⟩ bd (fun z => ne (funext fun x => congrFun z (e x)))
    ((Arch.kFin_iff φ).1 good.1) (w := fun y => Wi (ar (d.1⁻¹ * y))) (c := fun y => ∏ᶠ v, W' v (cp v (d.2⁻¹ * y))) fun x =>
      (congrArg _ (mul_inv_cancel_left d x).symm).trans ((M'.fac_iff m).1 fac _)) md
  simp only [inv_mul_cancel_left] at wk
  exact ⟨_, a, b, (M.fac_iff ψ.2).2 wk⟩

end ArtinSoluble.X.A12.Tens
