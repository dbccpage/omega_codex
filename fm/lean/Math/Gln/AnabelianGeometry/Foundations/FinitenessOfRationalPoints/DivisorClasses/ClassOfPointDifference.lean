import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismAction

open Matrix

namespace PadicSections
namespace B
namespace TranslateDifferenceClass

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def constantAutComp (t s : ConstantPreservingAut₃ K F) : ConstantPreservingAut₃ K F :=
  ⟨s.σ.trans t.σ, fun c => by
      obtain ⟨c₁, h₁⟩ := s.keep c
      obtain ⟨c₂, h₂⟩ := t.keep c₁
      exact ⟨c₂, by rw [RingEquiv.trans_apply, h₁, h₂]⟩,
    fun c => by
      obtain ⟨c₁, h₁⟩ := t.keep_symm c
      obtain ⟨c₂, h₂⟩ := s.keep_symm c₁
      exact ⟨c₂, by rw [RingEquiv.symm_trans_apply, h₁, h₂]⟩⟩

theorem place_comm (t s : ConstantPreservingAut₃ K F) (h : ∀ f, t.σ (s.σ f) = s.σ (t.σ f)) (V : HPlace K F) :
    HPlace.push t (HPlace.push s V) = HPlace.push s (HPlace.push t V) := by
  rw [← ConstantAutPlaceAction.place_comp (constantAutComp t s) t s (fun f => rfl),
    ConstantAutPlaceAction.place_comp (constantAutComp t s) s t (fun f => (h f))]

theorem pic_comm (t s : ConstantPreservingAut₃ K F) (h : ∀ f, t.σ (s.σ f) = s.σ (t.σ f)) (x : PicardZero K F) :
    PicardZero.push placeDegreeAutInvariant_holds t (PicardZero.push placeDegreeAutInvariant_holds s x) =
      PicardZero.push placeDegreeAutInvariant_holds s (PicardZero.push placeDegreeAutInvariant_holds t x) := by
  rw [← ConstantAutPlaceAction.pic_comp (constantAutComp t s) t s (fun f => rfl),
    ConstantAutPlaceAction.pic_comp (constantAutComp t s) s t (fun f => (h f))]

theorem deg_single (V : HPlace K F) : degHom K F (Finsupp.single V 1) = (V.deg : ℤ) := by
  show HDiv.deg (Finsupp.single V 1) = _
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem exists_degreeZeroDivisor_push_sub (s : ConstantPreservingAut₃ K F) (P : HPlace K F) :
    ∃ D : DegreeZeroDivisors K F, (D : HDiv K F) = Finsupp.single (HPlace.push s P) 1 - Finsupp.single P 1 := by
  refine ⟨⟨Finsupp.single (HPlace.push s P) 1 - Finsupp.single P 1, ?_⟩, rfl⟩
  show degHom K F _ = 0
  rw [map_sub, deg_single, deg_single, placeDegreeAutInvariant_holds K F s P, sub_self]

theorem div_single (s : ConstantPreservingAut₃ K F) (V : HPlace K F) :
    HDiv.push s (Finsupp.single V 1) = Finsupp.single (HPlace.push s V) 1 := by
  simp [HDiv.push, Finsupp.mapDomain_single]

theorem mk_fixed (t s : ConstantPreservingAut₃ K F) (h : ∀ f, t.σ (s.σ f) = s.σ (t.σ f)) (P : HPlace K F)
    (hP : HPlace.push t P = P) (D : DegreeZeroDivisors K F)
    (hD : (D : HDiv K F) = Finsupp.single (HPlace.push s P) 1 - Finsupp.single P 1) :
    PicardZero.push placeDegreeAutInvariant_holds t (QuotientAddGroup.mk D : PicardZero K F) = QuotientAddGroup.mk D := by
  show (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds t D) : PicardZero K F) = QuotientAddGroup.mk D
  congr 1
  apply Subtype.ext
  show HDiv.push t (D : HDiv K F) = D
  rw [hD, map_sub, div_single, div_single, place_comm t s h, hP]

theorem sum_push_pow_eq_zero (s : ConstantPreservingAut₃ K F) (hs : ∀ z : K, s.σ (algebraMap K F z) = algebraMap K F z) (q : ℕ)
    (hq : s.σ ^ q = 1) (P : HPlace K F) (D : DegreeZeroDivisors K F)
    (hD : (D : HDiv K F) = Finsupp.single (HPlace.push s P) 1 - Finsupp.single P 1) :
    ∑ j ∈ Finset.range q, PicardZero.push placeDegreeAutInvariant_holds (ConstantAutPlaceAction.constantFixingPow s hs j)
      (QuotientAddGroup.mk D : PicardZero K F) = 0 := by
  have h1 : ∀ j, HDiv.push (ConstantAutPlaceAction.constantFixingPow s hs j) (D : HDiv K F) =
      Finsupp.single (HPlace.push (ConstantAutPlaceAction.constantFixingPow s hs (j + 1)) P) 1 -
        Finsupp.single (HPlace.push (ConstantAutPlaceAction.constantFixingPow s hs j) P) 1 := by
    intro j
    rw [hD, map_sub, div_single, div_single,
      ConstantAutPlaceAction.place_comp (ConstantAutPlaceAction.constantFixingPow s hs (j + 1)) (ConstantAutPlaceAction.constantFixingPow s hs j) s (fun f => ConstantAutPlaceAction.pow_apply _ _ _)]
  have h2 : ∑ j ∈ Finset.range q, DegreeZeroDivisors.push placeDegreeAutInvariant_holds (ConstantAutPlaceAction.constantFixingPow s hs j) D = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.val_finsetSum]
    show ∑ j ∈ Finset.range q, HDiv.push (ConstantAutPlaceAction.constantFixingPow s hs j) (D : HDiv K F) = 0
    simp_rw [h1]
    rw [Finset.sum_range_sub (fun j => Finsupp.single (HPlace.push (ConstantAutPlaceAction.constantFixingPow s hs j) P) (1 : ℤ)),
      ConstantAutPlaceAction.place_id (ConstantAutPlaceAction.constantFixingPow s hs q) (fun f => by rw [ConstantAutPlaceAction.kpow_sigma_eq_pow, hq]; rfl),
      ConstantAutPlaceAction.place_id (ConstantAutPlaceAction.constantFixingPow s hs 0) (fun f => by rw [ConstantAutPlaceAction.kpow_sigma_eq_pow, pow_zero]; rfl), sub_self]
  show ∑ j ∈ Finset.range q,
    (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds (ConstantAutPlaceAction.constantFixingPow s hs j) D) : PicardZero K F) = 0
  rw [← QuotientAddGroup.mk_sum, h2]
  rfl

theorem actsBy_kpow {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ : TateMod K F p ≃+ (ι → ℤ_[p])} (s : ConstantPreservingAut₃ K F)
    (hs : ∀ z : K, s.σ (algebraMap K F z) = algebraMap K F z) (M : Matrix ι ι ℤ_[p])
    (hM : ActsBy p φ s M) (n : ℕ) : ActsBy p φ (ConstantAutPlaceAction.constantFixingPow s hs n) (M ^ n) := by
  induction n with
  | zero =>
    intro x
    have : TateMod.push p (ConstantAutPlaceAction.constantFixingPow s hs 0) x = x := by
      apply Subtype.ext; funext j
      exact ConstantAutPlaceAction.pic_id _ (fun f => by rw [ConstantAutPlaceAction.kpow_sigma_eq_pow, pow_zero]; rfl) _
    rw [this, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    intro x
    have : TateMod.push p (ConstantAutPlaceAction.constantFixingPow s hs (n + 1)) x = TateMod.push p (ConstantAutPlaceAction.constantFixingPow s hs n) (TateMod.push p s x) := by
      apply Subtype.ext; funext j
      exact ConstantAutPlaceAction.pic_comp _ _ _ (fun f => ConstantAutPlaceAction.pow_apply _ _ _) _
    rw [this, ih, hM, Matrix.mulVec_mulVec, pow_succ]

theorem stab_ev {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (act : Γ → ConstantPreservingAut₃ K F)
    (hopen : ∀ V : HPlace K F, ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ γ ∈ U, HPlace.push (act γ) V = V)
    (β : PicardZero K F) (γ₀ : Γ) :
    ∀ᶠ γ in nhds γ₀, PicardZero.push placeDegreeAutInvariant_holds (act (γ₀⁻¹ * γ)) β = β := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective β
  choose U hUo hU using hopen
  have hc : Filter.Tendsto (fun γ => γ₀⁻¹ * γ) (nhds γ₀) (nhds 1) := by
    have := (continuous_const_mul γ₀⁻¹).tendsto γ₀
    rwa [inv_mul_cancel] at this
  have hev : ∀ᶠ γ in nhds γ₀, ∀ V ∈ (D : HDiv K F).support, γ₀⁻¹ * γ ∈ U V :=
    (Filter.eventually_all_finset _).2 fun V _ => hc.eventually_mem ((hUo V).mem_nhds (U V).one_mem)
  filter_upwards [hev] with γ hγ
  show (QuotientAddGroup.mk (DegreeZeroDivisors.push placeDegreeAutInvariant_holds (act (γ₀⁻¹ * γ)) D) : PicardZero K F) =
    QuotientAddGroup.mk D
  congr 1
  apply Subtype.ext
  show HDiv.push (act (γ₀⁻¹ * γ)) (D : HDiv K F) = D
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [Finsupp.mapDomain_congr (g := id) fun V hV => hU V _ (hγ V hV), Finsupp.mapDomain_id]

end TranslateDifferenceClass
end B
end PadicSections
