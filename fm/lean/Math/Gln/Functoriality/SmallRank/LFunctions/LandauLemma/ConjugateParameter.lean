import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
open scoped TensorProduct
open PiTensorProduct
noncomputable section
namespace AutomorphicRepresentationsGL.Ex
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymmetricPowerDeduction.Loc WeilDeligneTheory SymplecticTransfer Lc
set_option backward.isDefEq.respectTransparency false
def ConjugateModule (Y : Type) : Type := Y
instance (Y : Type) [h : AddCommGroup Y] : AddCommGroup (ConjugateModule Y) := h
instance (Y : Type) [AddCommGroup Y] [Module ℂ Y] : Module ℂ (ConjugateModule Y) := Module.compHom Y (starRingEnd ℂ)
section gen
variable {H : Type} [Group H]
def toC (Y : Type) [AddCommGroup Y] [Module ℂ Y] : Y →ₛₗ[starRingEnd ℂ] ConjugateModule Y where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' c y := show c • y = starRingEnd ℂ (starRingEnd ℂ c) • y by simp
def ofC (Y : Type) [AddCommGroup Y] [Module ℂ Y] : ConjugateModule Y →ₛₗ[starRingEnd ℂ] Y where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def cj (ρ : Rp H) : Rp H where
  Y := ConjugateModule ρ.Y
  π := { toFun := fun g => (toC ρ.Y).comp ((ρ.π g).comp (ofC ρ.Y))
         map_one' := by rw [map_one]; rfl
         map_mul' := fun g h => by rw [map_mul]; rfl }
def IsComplexConjugateRep (ρ ρ' : Rp H) : Prop := ∃ (e : ρ.Y →ₛₗ[starRingEnd ℂ] ρ'.Y) (d : ρ'.Y →ₛₗ[starRingEnd ℂ] ρ.Y),
  (∀ y, d (e y) = y) ∧ (∀ y, e (d y) = y) ∧ ∀ g y, e (ρ.π g y) = ρ'.π g (e y)
theorem isComplexConjugateRep_conj (ρ : Rp H) : IsComplexConjugateRep ρ (cj ρ) := ⟨toC ρ.Y, ofC ρ.Y, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem IsComplexConjugateRep.good [TopologicalSpace H] [IsTopologicalGroup H] {ρ ρ' : Rp H} (h : IsComplexConjugateRep ρ ρ') (g : ρ.Good) : ρ'.Good :=
  let ⟨e, _, a, b, c⟩ := h
  Loc.good_of g e ⟨Function.LeftInverse.injective a, Function.RightInverse.surjective b⟩ id continuous_id
    Function.surjective_id rfl 1 (by simp) (by simp) fun g y => by simp [c]
theorem IsComplexConjugateRep.iso {ρ ρ' σ : Rp H} (h : IsComplexConjugateRep ρ ρ') (i : IsIsomorphicRep σ ρ) : IsComplexConjugateRep σ ρ' :=
  let ⟨e, d, a, b, c⟩ := h
  let ⟨f, k⟩ := i
  ⟨e.comp f.toLinearMap, f.symm.toLinearMap.comp d, fun y => by simp [a], fun y => by simp [b],
    fun g y => by simp [k, c]⟩
end gen
theorem exists_conjSemilinear_piTensorProduct_map {ι : Type} [Fintype ι] {Y Z : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)] (e : ∀ i, Y i →ₛₗ[starRingEnd ℂ] Z i) :
    ∃ E : (⨂[ℂ] i, Y i) →ₛₗ[starRingEnd ℂ] ⨂[ℂ] i, Z i, ∀ y, E (tprod ℂ y) = tprod ℂ fun i => e i (y i) := by
  have k : ∀ [DecidableEq ι] (y : ∀ i, Y i) i x, (fun j => e j (Function.update y i x j)) =
      Function.update (fun j => e j (y j)) i (e i x) := fun y i x => funext fun j =>
    Function.apply_update (fun j => e j) y i x j
  let M : MultilinearMap ℂ Y (ConjugateModule (⨂[ℂ] i, Z i)) :=
    { toFun := fun y => toC _ (tprod ℂ fun i => e i (y i))
      map_update_add' := fun y i a b => by simp only [k, map_add, MultilinearMap.map_update_add]
      map_update_smul' := fun y i a b => by
        simp only [k, LinearMap.map_smulₛₗ, MultilinearMap.map_update_smul, Complex.conj_conj] }
  exact ⟨(ofC _).comp (lift M), fun y => by rw [LinearMap.comp_apply, lift.tprod]; rfl⟩
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem IsComplexConjugateRep.tw {ι : Type} [Fintype ι] [DecidableEq ι] {ρ ρ' : Rp (GLv ι v)} (h : IsComplexConjugateRep ρ ρ') (t : ℝ) :
    IsComplexConjugateRep (ρ.tw t) (ρ'.tw t) :=
  let ⟨e, d, a, b, c⟩ := h
  ⟨e, d, a, b, fun g (y : ρ.Y) => by
    show e (((‖g.val.det‖ : ℂ) ^ (t : ℂ)) • ρ.π g y) = ((‖g.val.det‖ : ℂ) ^ (t : ℂ)) • ρ'.π g (e y)
    rw [LinearMap.map_smulₛₗ, c, ← Complex.ofReal_cpow (norm_nonneg _), Complex.conj_ofReal]⟩
theorem ind_map {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) v)} (e : ∀ i, (π i).Y →ₛₗ[starRingEnd ℂ] (π' i).Y)
    (c : ∀ i g y, e i ((π i).π g y) = (π' i).π g (e i y))
    {E : (⨂[ℂ] i, (π i).Y) →ₛₗ[starRingEnd ℂ] ⨂[ℂ] i, (π' i).Y} (hE : ∀ y, E (tprod ℂ y) = tprod ℂ fun i => e i (y i))
    {f} (hf : f ∈ ParabolicInducedSpace β π 0) : E ∘ f ∈ ParabolicInducedSpace β π' 0 := by
  obtain ⟨s, h⟩ := mem_I.1 hf
  refine mem_I.2 ⟨s.comp E, fun l p g q => ?_⟩
  · have r : ∀ i, starRingEnd ℂ ((‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i)) =
        (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) := fun i => by
      obtain ⟨t, ht⟩ : ∃ t : ℝ, (0 : Fin β.r → ℂ) i + β.rho i = t :=
        ⟨_, by rw [Pi.zero_apply, zero_add, Blocks.rho]; norm_cast⟩
      rw [ht, ← Complex.ofReal_cpow (norm_nonneg _), Complex.conj_ofReal]
    simp only [Function.comp, h l p g q, act, LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_prod, r]
    congr 1
    induction f g using PiTensorProduct.induction_on with
    | smul_tprod a y => simp only [LinearMap.map_smulₛₗ, map_tprod, hE, c, RingHom.id_apply]
    | add x y a b => simp only [map_add, a, b]
theorem quotient_induced_complexConjugate {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) v)} {ρ ρ' : Rp (GLv (Fin n) v)}
    (h : ∀ i, IsComplexConjugateRep (π i) (π' i)) (h' : IsComplexConjugateRep ρ ρ') (q : Quo (ParabolicInducedSpace β π 0) ρ) : Quo (ParabolicInducedSpace β π' 0) ρ' := by
  choose e d a b c using h
  obtain ⟨e', d', a', b', c'⟩ := h'
  obtain ⟨T, t1, t2⟩ := q
  obtain ⟨E, hE⟩ := exists_conjSemilinear_piTensorProduct_map e
  obtain ⟨D, hD⟩ := exists_conjSemilinear_piTensorProduct_map d
  have c2 : ∀ i g y, d i ((π' i).π g y) = (π i).π g (d i y) := fun i g y => by
    conv_lhs => rw [← b i y, ← c, a]
  have DE : ∀ y, D (E y) = y := fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod a y => simp only [LinearMap.map_smulₛₗ, *, Complex.conj_conj]
    | add x y a b => simp only [map_add, a, b]
  let D' : (GLv (Fin n) v → ⨂[ℂ] i, (π' i).Y) →ₛₗ[starRingEnd ℂ] (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) :=
    ⟨⟨fun f => D ∘ f, fun f g => funext fun x => map_add D _ _⟩, fun c f => funext fun x => D.map_smulₛₗ _ _⟩
  refine ⟨e'.comp (T.comp D' : _ →ₛₗ[starRingEnd ℂ] _), eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, hf, k⟩ : d' y ∈ (ParabolicInducedSpace β π 0).map T := t1 ▸ trivial
    refine ⟨E ∘ f, ind_map e c hE hf, ?_⟩
    show e' (T (D ∘ E ∘ f)) = y
    rw [show D ∘ E ∘ f = f from funext fun x => DE _, k, b']
  · show e' (T (rt g (D ∘ f))) = ρ'.π g (e' (T (D ∘ f)))
    rw [t2 g _ (ind_map d c2 hD hf), c']
variable {x : Pt} (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z' : ZelevinskySquareIntegrable)
theorem twistParam_ofReal (t : ℝ) (φ : Par x) : twP (t : ℂ) φ = shift t φ :=
  Multiset.map_congr rfl fun a _ => by simp [tw1, twistIrr_zero]
include W P Z'
theorem langlandsParam_complexConjugate_singleton {ι : Type} [Fintype ι] [DecidableEq ι] {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (h : IsComplexConjugateRep ρ ρ')
    (ne : Nonempty ι) {a : IrrF x × ℝ} (e : rec' x ι ρ = {a}) : rec' x ι ρ' = {((locOf x).dual a.1, a.2)} := by
  have e1 : rec' x ι (ρ.tw ((-a.2 : ℝ) : ℂ)) = {(a.1, 0)} := by
    rw [Red.rec_tw W P g, e, twistParam_ofReal]; simp [SymmetricPowerDeduction.Loc.shift]
  obtain ⟨δ, i⟩ := (Z' x ι _ ne (good_tw g _)).2 ⟨_, e1⟩
  have g' := h.good g
  obtain ⟨e', d, k1, k2, k3⟩ := (h.tw (-a.2)).iso (RIso.symm i)
  have du : IsDual (AutomorphicComparison.squareIntegrableRep δ) (ρ'.tw ((-a.2 : ℝ) : ℂ)) := by
    refine ⟨(δ.ip.comp d).flip, fun z => ?_, fun g y y' => ?_⟩
    · obtain ⟨y, hy⟩ := @exists_ne _ δ.irr.1 0
      have := δ.ip_pos y hy
      rw [show δ.ip y y = δ.ip (d (e' y)) y by rw [k1], show δ.ip (d (e' y)) y = 0 from
        LinearMap.congr_fun (LinearMap.congr_fun z y) (e' y)] at this
      simp at this
    · show δ.ip (d _) _ = δ.ip (d y') y
      conv_lhs => rw [← k2 y', ← k3, k1]
      exact δ.ip_inv _ _ _
  have e2 := (isRec P x).dual ι _ _ (AutomorphicComparison.sq_good δ) (good_tw g' _) du
  rw [← Red.rec_iso P (good_tw g _) i, e1, Red.rec_tw W P g', twistParam_ofReal] at e2
  have := congrArg (shift (l := locOf x) a.2) e2
  simpa [SymmetricPowerDeduction.Loc.shift, SymmetricPowerDeduction.Loc.dualP] using this
include Z
theorem langlandsParam_complexConjugate {ρ ρ' : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (h : IsComplexConjugateRep ρ ρ') :
    rec' x _ ρ' = (rec' x _ ρ).map fun a => ((locOf x).dual a.1, a.2) := by
  have R := isRec P x
  obtain ⟨β, a, π, e, k, m⟩ := Red.std W P ((R.dim _ ρ g).trans (Fintype.card_fin n))
  obtain ⟨σ, gσ, q⟩ := ((Z x _ β π).2 a k (noPrec m)).1
  have i := R.inj _ _ _ gσ g ((R.lang _ β π a σ k (noPrec m) gσ q).trans e.symm)
  rw [e, R.lang _ β (fun i => cj (π i)) (fun i => ((locOf x).dual (a i).1, (a i).2)) ρ'
    (fun i => ⟨(isComplexConjugateRep_conj _).good (k i).1, langlandsParam_complexConjugate_singleton W P Z' (k i).1 (isComplexConjugateRep_conj _) (ne_B β i) (k i).2⟩) (noPrec m) (h.good g)
    (quotient_induced_complexConjugate (fun i => isComplexConjugateRep_conj _) (h.iso i) q), AutomorphicComparison.sum_sing, AutomorphicComparison.sum_sing, Multiset.map_map]
  rfl
end AutomorphicRepresentationsGL.Ex
