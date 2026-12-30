import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.UnitarySupportCriterion
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepBdS
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction (Chr ov ch IsSplitCompletionIso pull cN ip tw nu lch)

section pull
variable {x y : WeilDeligneTheory.Pt} {c : y.K ≃+* x.K}

theorem ex_pull' (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {a : Cl x} (ha : 0 < dm a) {t : ℝ} (h : AutomorphicTensorProduct.Ex a t) :
    AutomorphicTensorProduct.Ex (pull c.toRingHom a) t := fun u => by
  rw [BaseChangeAndInduction.cc_pull tp ha, BaseChangeAndInduction.rank_pull_class tp]
  have e := h (Units.map c.toRingHom.toMonoidHom u)
  have n : ‖((Units.map c.toRingHom.toMonoidHom u : x.Kˣ) : x.K)‖ = ‖(u : y.K)‖ := tp.nrm _
  rw [n] at e
  exact e

theorem pull_iff (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (S : Multiset (Cl y)) (hS : ∀ a ∈ S, Cu a)
    (hS' : ∀ a ∈ S.map (pull c.symm.toRingHom), Cu a) :
    (∀ a ∈ S, nx a = 0) ↔ ∀ a ∈ S.map (pull c.symm.toRingHom), nx a = 0 := by
  constructor
  · intro h a' ha'
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ha'
    have e0 := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (hS a ha)
    rw [h a ha] at e0
    exact AutomorphicTensorProduct.Ex.nx (by rw [BaseChangeAndInduction.rank_pull_class tp.symm]; exact (hS a ha).pos) (ex_pull' tp.symm (hS a ha).pos e0)
  · intro h a ha
    have hm := Multiset.mem_map_of_mem (pull c.symm.toRingHom) ha
    have e0 := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (hS' _ hm)
    rw [h _ hm] at e0
    have e1 := ex_pull' tp (hS' _ hm).pos e0
    rw [BaseChangeAndInduction.pull_symm'] at e1
    exact AutomorphicTensorProduct.Ex.nx (hS a ha).pos e1

end pull

variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem lift (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsTotallyComplex k) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) :
    ∃ L : Isob k', AutomorphicTensorProduct.Unit L ∧ WBC C.le A L ∧ BaseChangeAndInduction.IsExactAtSplitPlaces C.le A L := by
  have hbc := (CyclicBaseChange.C.arthurClozel_totallyComplex k k' d s σ η C hd
    (fun φ => InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk φ)))).2.1
  induction A using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun π h => by simp at h, Filter.Eventually.of_forall fun w => by simp [AutomorphicTensorProduct.satI], fun v w e _ => by
      simp [AutomorphicTensorProduct.isobaricSupport]⟩
  | cons a A ih =>
    obtain ⟨L0, u0, w0, x0⟩ := ih (fun π h => uA π (Multiset.mem_cons_of_mem h))
    obtain ⟨L1, u1, w1, x1⟩ := hbc a (uA a (by simp))
    refine ⟨L1 + L0, ?_, ?_, ?_⟩
    · intro π h
      rcases Multiset.mem_add.1 h with h | h
      exacts [u1 π h, u0 π h]
    · rw [← Multiset.singleton_add]
      exact ((BaseChangeAndInduction.Main.wOps k k' C.le {a} A L1 L0).2 w1).1 w0
    · intro v w e he
      have e1 := x1 v w e he
      have e0 := x0 v w e he
      unfold AutomorphicTensorProduct.isobaricSupport at e1 e0 ⊢
      rw [← Multiset.singleton_add, Multiset.add_bind, Multiset.add_bind, Multiset.map_add, e1, e0]

theorem split_case (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsTotallyComplex k) {w : AutomorphicTensorProduct.Pl k'} {A : Isob k}
    {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') (sv : SplitIn C.le (und C.le w)) :
    (∀ c ∈ isobaricSupport A (und C.le w), nx c = 0) ↔ ∀ c ∈ isobaricSupport A' w, nx c = 0 := by
  obtain ⟨L, uL, wL, xL⟩ := lift C hd hk A uA
  obtain rfl : L = A' := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k' L A' uL uA' (by filter_upwards [wL, hW] with u a b; rw [a, b])
  obtain ⟨e, he⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd rfl sv
  have hf : fd C.le w = 1 := (((AutomorphicTensorProduct.places k k' d s σ η C hd (und C.le w)).2.2.2.2.2.1 w rfl).2.2.2 sv).1
  have tp := BaseChangeAndInduction.splE_incl he hf
  have hS' : ∀ a ∈ (isobaricSupport A (und C.le w)).map (pull e.symm.toRingHom), Cu a := fun a ha =>
    cuspidal_of_mem_isobaricSupport (by rw [xL _ w e he]; exact ha)
  rw [xL _ w e he]
  exact pull_iff tp _ (fun a ha => cuspidal_of_mem_isobaricSupport ha) hS'

theorem support_exponent_zero_iff_of_not_split (C : CycExt k k' d s σ η) (hd : d.Prime) {w : AutomorphicTensorProduct.Pl k'} {A : Isob k}
    {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') (sv : ¬ SplitIn C.le (und C.le w)) :
    (∀ c ∈ isobaricSupport A (und C.le w), nx c = 0) ↔ ∀ c ∈ isobaricSupport A' w, nx c = 0 := by
  set v := und C.le w with hv
  obtain ⟨w0, h0⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 sv
  have hm : w ∈ ov C.le v := BaseChangeAndInduction.mem_placesOver₆.2 hv.symm
  rw [h0, Finset.mem_singleton] at hm
  rw [← hm] at h0
  have L := (BaseChangeAndInduction.Main.locN k k' d s σ η C hd v w h0).1 A A' uA uA' hW
  have P := AutomorphicTensorProduct.places k k' d s σ η C hd v
  have hcN : ∀ r : ℝ, cN C.le w (nu (ptV k v) (r : ℂ)) = nu (ptV k' w) (r : ℂ) := fun r =>
    (P.2.2.2.2.2.1 w hv.symm).2.2.1 r
  have key : ∀ r : ℝ, ip (isobaricSupport A' w) ((isobaricSupport A' w).map (tw (nu _ (r : ℂ)))) =
      ∑ j ∈ Finset.range d, ip (isobaricSupport A v) ((isobaricSupport A v).map (tw (nu _ (r : ℂ) * lch η v ^ j))) := fun r => by
    have := (L.2.2 A A' (nu _ (r : ℂ)) uA uA' (BaseChangeAndInduction.nu_cont _) hW).1
    rwa [hcN] at this
  have hηd : lch η v ^ d = 1 := P.2.2.2.2.1
  have hnorm : ∀ (j : ℕ) (u : (ptV k v).Kˣ), ‖((lch η v ^ j) u : ℂ)‖ = 1 := by
    intro j u
    have hu : (lch η v u) ^ d = 1 := by rw [← MonoidHom.pow_apply, hηd, MonoidHom.one_apply]
    have h1 : ‖((lch η v u : ℂˣ) : ℂ)‖ = 1 := by
      have := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hu
      simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne_zero).1 this
    rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, norm_pow, h1, one_pow]
  constructor
  · intro hS
    refine (orth uA' w).2 fun r hr => ?_
    rw [key r]
    refine Finset.sum_eq_zero fun j _ => ip_eq_zero_of_disjoint fun a ha hm => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hm
    have hc : Continuous (nu (ptV k v) (r : ℂ) * lch η v ^ j) := by
      have e : ⇑(nu (ptV k v) (r : ℂ) * lch η v ^ j) = fun u => nu (ptV k v) (r : ℂ) u * (lch η v u) ^ j :=
        funext fun u => by rw [MonoidHom.mul_apply, MonoidHom.pow_apply]
      rw [e]
      exact (BaseChangeAndInduction.nu_cont _).mul ((BaseChangeAndInduction.continuous_heckeChar_localChar η v).pow j)
    have := nx_tw_eq_of_norm_eq_rpow (cuspidal_of_mem_isobaricSupport hb) (hS b hb) hc (r := r) fun u => by
      rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_nu_re, hnorm, mul_one]
    rw [hS _ ha] at this
    exact hr this.symm
  · intro hS'
    refine (orth uA v).2 fun r hr => ?_
    have h0 := (orth uA' w).1 hS' r hr
    rw [key r] at h0
    have := Finset.sum_eq_zero_iff.1 h0 0 (Finset.mem_range.2 hd.pos)
    rwa [show nu (ptV k v) (r : ℂ) * lch η v ^ 0 = nu (ptV k v) (r : ℂ) from by rw [pow_zero, mul_one]] at this
