import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def degreeZeroMonomialHom : S.PolydiscTateAlgebra ⊤ →+* S.Ainf where
  toFun f := S.mono 0 (f : S.PS)
  map_one' := by
    show S.mono 0 1 = 1
    unfold W4Base.mono
    rw [← AddMonoidAlgebra.one_def, map_one]
  map_mul' f g := by
    show S.mono 0 ((f : S.PS) * g) = S.mono 0 f * S.mono 0 g
    rw [mono_mul_mono_eq, add_zero]
  map_zero' := by
    show S.mono 0 0 = 0
    unfold W4Base.mono
    rw [AddMonoidAlgebra.single_zero, map_zero]
  map_add' f g := by
    show S.mono 0 ((f : S.PS) + g) = S.mono 0 f + S.mono 0 g
    unfold W4Base.mono
    rw [AddMonoidAlgebra.single_add, map_add]

theorem degreeZeroMonomialHom_apply (f : S.PolydiscTateAlgebra ⊤) : degreeZeroMonomialHom S f = S.mono 0 (f : S.PS) := rfl

theorem mono_zero_right₂ (a : padicRationalSpace p S.h) : S.mono a 0 = 0 := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_zero, map_zero]

theorem mono_add_right₂ (a : padicRationalSpace p S.h) (f g : S.PS) : S.mono a (f + g) = S.mono a f + S.mono a g := by
  unfold W4Base.mono
  rw [AddMonoidAlgebra.single_add, map_add]

theorem mono_neg_right (a : padicRationalSpace p S.h) (f : S.PS) : S.mono a (-f) = -S.mono a f := by
  rw [eq_neg_iff_add_eq_zero, ← mono_add_right₂, neg_add_cancel, mono_zero_right₂]

theorem exists_finset_representatives_lat (n : ℕ) : ∃ F : Finset (padicRationalSpace p S.h), (∀ a ∈ F, a ∈ S.lat n) ∧
    ∀ a ∈ S.lat n, ∃ a₀ ∈ F, a - a₀ ∈ S.T := by
  classical
  have hfin := finite_lat_quotient_closure_small S n
  let H := (AddSubgroup.closure S.T).addSubgroupOf (S.lat n)
  have : Fintype (↥(S.lat n) ⧸ H) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun q : ↥(S.lat n) ⧸ H => ((Quotient.out q : ↥(S.lat n)) : padicRationalSpace p S.h)),
    ?_, ?_⟩
  · intro a ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ha
    exact (Quotient.out q).2
  · intro a ha
    let q : ↥(S.lat n) ⧸ H := QuotientAddGroup.mk ⟨a, ha⟩
    refine ⟨((Quotient.out q : ↥(S.lat n)) : padicRationalSpace p S.h), Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
    have h1 : (QuotientAddGroup.mk (Quotient.out q) : ↥(S.lat n) ⧸ H) = QuotientAddGroup.mk ⟨a, ha⟩ :=
      Quotient.out_eq q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h1
    have h2 : ((-(Quotient.out q) + ⟨a, ha⟩ : ↥(S.lat n)) : padicRationalSpace p S.h) ∈ S.T :=
      (mem_closure_T S).1 h1
    have h3 : ((-(Quotient.out q) + ⟨a, ha⟩ : ↥(S.lat n)) : padicRationalSpace p S.h) =
        a - ((Quotient.out q : ↥(S.lat n)) : padicRationalSpace p S.h) := by
      push_cast; abel
    rwa [h3] at h2

theorem exists_eq_sum_mono_of_mem_OP (n : ℕ) (F : Finset (padicRationalSpace p S.h)) (hF : ∀ a ∈ F, a ∈ S.lat n)
    (hrep : ∀ a ∈ S.lat n, ∃ a₀ ∈ F, a - a₀ ∈ S.T) :
    ∀ x ∈ S.A n ⊤, ∃ c : padicRationalSpace p S.h → S.PS, (∀ a, c a ∈ S.PolydiscTateAlgebra ⊤) ∧ x = ∑ a ∈ F, S.mono a (c a) := by
  classical
  let P : S.Ainf → Prop := fun x =>
    ∃ c : padicRationalSpace p S.h → S.PS, (∀ a, c a ∈ S.PolydiscTateAlgebra ⊤) ∧ x = ∑ a ∈ F, S.mono a (c a)
  have hzero : P 0 := ⟨0, fun _ => (S.PolydiscTateAlgebra ⊤).zero_mem, by simp [mono_zero_right₂]⟩
  have hadd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine ⟨c + c', fun a => (S.PolydiscTateAlgebra ⊤).add_mem (hc a) (hc' a), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (mono_add_right₂ S a _ _).symm
  have hneg : ∀ x, P x → P (-x) := by
    rintro x ⟨c, hc, rfl⟩
    refine ⟨-c, fun a => (S.PolydiscTateAlgebra ⊤).neg_mem (hc a), ?_⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => (mono_neg_right S a _).symm
  have hgen : ∀ a ∈ S.lat n, ∀ f ∈ S.PolydiscTateAlgebra ⊤, P (S.mono a f) := by
    intro a ha f hf
    obtain ⟨a₀, ha₀, ht⟩ := hrep a ha
    refine ⟨fun b => if b = a₀ then f * S.expLin (S.lin (a - a₀)) else 0, fun b => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact (S.PolydiscTateAlgebra ⊤).mul_mem hf (expLin_mem S ht)
      · exact (S.PolydiscTateAlgebra ⊤).zero_mem
    · have h1 : S.mono a f = S.mono a₀ (f * S.expLin (S.lin (a - a₀))) := by
        rw [← mono_add_T S ht, add_sub_cancel]
      rw [h1]
      rw [Finset.sum_eq_single a₀]
      · dsimp only; rw [if_pos rfl]
      · intro b _ hb
        dsimp only; rw [if_neg hb, mono_zero_right₂]
      · intro h; exact absurd ha₀ h
  have hsum : ∀ (s : Finset (padicRationalSpace p S.h × padicRationalSpace p S.h)) (u : padicRationalSpace p S.h × padicRationalSpace p S.h → S.Ainf),
      (∀ z ∈ s, P (u z)) → P (∑ z ∈ s, u z) := by
    intro s u hu
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert z s hz ih =>
      rw [Finset.sum_insert hz]
      exact hadd _ _ (hu z (Finset.mem_insert_self _ _)) (ih fun w hw => hu w (Finset.mem_insert_of_mem hw))
  have hmul : ∀ x y, P x → P y → P (x * y) := by
    rintro x y ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine hsum _ _ fun z hz => ?_
    rw [mono_mul_mono_eq]
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
    exact hgen _ ((S.lat n).add_mem (hF _ hz1) (hF _ hz2)) _ ((S.PolydiscTateAlgebra ⊤).mul_mem (hc _) (hc' _))
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hx
    exact hgen a ha f hf
  | zero => exact hzero
  | one =>
    have h1 : (1 : S.Ainf) = S.mono 0 1 := ((degreeZeroMonomialHom S).map_one).symm
    rw [h1]
    exact hgen 0 (S.lat n).zero_mem 1 (S.PolydiscTateAlgebra ⊤).one_mem
  | add x y _ _ hx hy => exact hadd x y hx hy
  | neg x _ hx => exact hneg x hx
  | mul x y _ _ hx hy => exact hmul x y hx hy

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
