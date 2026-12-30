import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.Genus

noncomputable section

namespace PadicSections
namespace V

open B

def TowGenUp_IsPole {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) (B : HDiv k F) :
    Prop :=
  ∀ (V : HPlace k F) (t : F), IsUnif V t →
    (B V = 0 ∧ x ∈ V.1) ∨ (0 < B V ∧ V.1.valuation x = V.1.valuation t ^ (-(B V)))

def RiemannInequalityCharZero : Prop :=
  ∀ (k F : Type) [Field k] [CharZero k] [Field F] [Algebra k F], IsFunField k F →
    (∀ D : HDiv k F, FiniteDimensional k (LSp D)) ∧
    ∀ x : F, Transcendental k x → ∀ B : HDiv k F, TowGenUp_IsPole x B → ∀ c : ℤ,
      (∀ m : ℕ, (m • B).deg + 1 - c ≤ (Module.finrank k (LSp (m • B)) : ℤ)) →
      ∀ D : HDiv k F, D.deg + 1 - c ≤ (Module.finrank k (LSp D) : ℤ)

def PoleDivisorConstExt : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ x : FK, Transcendental K x →
    ∃ (B : HDiv K FK) (B' : HDiv E' FE'), TowGenUp_IsPole (j x) B' ∧ B'.deg ≤ B.deg ∧
      ∀ (m : ℕ) (f : FK), InL (m • B) f → InL (m • B') (j f)

def TranscendentalConstExt : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'),
    IsConstExtAlong K FK E' FE' ι j → ∀ x : FK, Transcendental K x → Transcendental E' (j x)

theorem TowGenUp_deg_smul {k F : Type} [Field k] [Field F] [Algebra k F] (m : ℕ)
    (D : HDiv k F) : (m • D).deg = (m : ℤ) * D.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_smul_index' (fun V => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun V _ => ?_
  rw [nsmul_eq_mul]
  ring


theorem TowGenUp_finrank_le {K FK E' FE' : Type} [Field K] [Field FK] [Field E'] [Field FE']
    [Algebra K FK] [Algebra E' FE'] {ι : K →+* E'} {j : FK →+* FE'}
    (hBC : IsConstExtAlong K FK E' FE' ι j) {D : HDiv K FK} {D' : HDiv E' FE'}
    (hfd : FiniteDimensional K (LSp D)) (hfd' : FiniteDimensional E' (LSp D'))
    (hin : ∀ f, InL D f → InL D' (j f)) :
    Module.finrank K (LSp D) ≤ Module.finrank E' (LSp D') := by
  classical
  have hmem : ∀ f ∈ LSp D, j f ∈ LSp D' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hin x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, map_mul, hBC.1, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  let b := Module.finBasis K (LSp D)
  let f : Fin (Module.finrank K (LSp D)) → FK := fun i => (b i : FK)
  have hli : LinearIndependent K f := b.linearIndependent.map' (LSp D).subtype (Submodule.ker_subtype _)
  have hinj : Function.Injective f := hli.injective
  let s : Finset FK := Finset.univ.image f
  let e : Fin (Module.finrank K (LSp D)) ≃ s := Equiv.ofBijective
    (fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun a c h => hinj (by simpa using congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨i, rfl⟩⟩
  have hs : LinearIndependent K (fun x : s => (x : FK)) := (linearIndependent_equiv e).1 hli
  have hv : LinearIndependent E' (fun i => j (f i)) := (linearIndependent_equiv e).2 (hBC.2.2 s hs)
  let v : Fin (Module.finrank K (LSp D)) → LSp D' := fun i => ⟨j (f i), hmem _ (b i).2⟩
  have hv' : LinearIndependent E' v := LinearIndependent.of_comp (LSp D').subtype hv
  simpa using hv'.fintype_card_le_finrank

theorem TowGenUp_up (hR : RiemannInequalityCharZero) (hP : PoleDivisorConstExt) (hT : TranscendentalConstExt) :
    RiemannInequalityConstExt := by
  intro K FK E' FE' _ _ _ _ _ _ _ ι j hF hFE hBC g hg D'
  have : CharZero E' := (RingHom.charZero_iff ι.injective).mp inferInstance
  obtain ⟨hfd', hR'⟩ := hR E' FE' hFE
  refine ⟨hfd' D', ?_⟩
  obtain ⟨x, hx, -⟩ := hF.2.1
  obtain ⟨B, B', hB', hdeg, hin⟩ := hP K FK E' FE' ι j hF hFE hBC x hx
  refine hR' (j x) (hT K FK E' FE' ι j hBC x hx) B' hB' g (fun m => ?_) D'
  have h1 := (hg.1 (m • B)).2
  have h2 : (m • B').deg ≤ (m • B).deg := by
    rw [TowGenUp_deg_smul, TowGenUp_deg_smul]
    exact mul_le_mul_of_nonneg_left hdeg (by positivity)
  have h3 := TowGenUp_finrank_le hBC (hg.1 (m • B)).1 (hfd' (m • B')) (hin m)
  have h3' : (Module.finrank K (LSp (m • B)) : ℤ) ≤ Module.finrank E' (LSp (m • B')) := by
    exact_mod_cast h3
  linarith

end V
end PadicSections
