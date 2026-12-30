import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerCharts
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Goldman

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing Matrix

variable {S V O : Type} [CommRing S] [CommRing V] [Algebra S V] [Ring O] [Algebra S O] {n : ℕ}
  {tr : O →ₗ[S] S} {ρ : O →ₐ[S] Matrix (Fin n) (Fin n) V} {t f g : S} {X Y : Matrix (Fin n) (Fin n) V}

theorem trace_vecMulVec_mul (w l : Fin n → V) (Y : Matrix (Fin n) (Fin n) V) :
    (vecMulVec w l * Y).trace = l ⬝ᵥ Y *ᵥ w := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

theorem dotProduct_mul_vecMulVec_mul (x y w l : Fin n → V) (X Y : Matrix (Fin n) (Fin n) V) :
    y ⬝ᵥ (X * vecMulVec w l * Y) *ᵥ x = (y ⬝ᵥ X *ᵥ w) * (l ⬝ᵥ Y *ᵥ x) := by
  simp [← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, mul_comm]

theorem IsSplitting.exists_goldman (hρ : IsSplitting tr ρ) (hf : f ∈ goldmanIdeal tr) :
    ∃ (κ : Type) (_ : Fintype κ) (z z' : κ → O), ∀ X,
      ∑ i, ρ (z i) * X * ρ (z' i) = (algebraMap S V f * X.trace) • 1 ∧
        ∑ i, (X * ρ (z' i)).trace • ρ (z i) = algebraMap S V f • X := by
  obtain ⟨κ, _, z, z', h⟩ := hf
  refine ⟨κ, inferInstance, z, z', fun X => ?_⟩
  induction hρ.span.ge (Submodule.mem_top (x := X)) using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨w, rfl⟩ := hX
    simp only [trace_mul_comm (ρ w)]
    simp only [← map_mul, hρ.trace, algebraMap_smul]
    exact ⟨by simpa using congrArg ρ (h w).1, by simpa using congrArg ρ (h w).2⟩
  | zero => simp
  | add X Y _ _ hX hY => simp [mul_add, add_mul, add_smul, Finset.sum_add_distrib, hX, hY]
  | smul a X _ hX =>
    simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_assoc, ← Finset.smul_sum, hX, true_and]
    exact smul_comm _ _ _

variable (ρ t f) in
def IsFormal (X : Matrix (Fin n) (Fin n) V) : Prop := ∀ z, (X * ρ z).trace ∈ chart V t f

theorem IsFormal.mono (hX : IsFormal ρ t f X) (h : f ∣ g) : IsFormal ρ t g X :=
  fun z => chart_mono h (hX z)

theorem IsFormal.smul (hX : IsFormal ρ t f X) {a : V} (ha : a ∈ chart V t f) : IsFormal ρ t f (a • X) :=
  fun z => by simpa using mul_mem ha (hX z)

theorem IsFormal.trace (hX : IsFormal ρ t f X) : X.trace ∈ chart V t f := by simpa using hX 1

theorem IsSplitting.isFormal (hρ : IsSplitting tr ρ) (z : O) : IsFormal ρ t f (ρ z) := fun z' => by
  rw [← map_mul, hρ.trace]
  exact Subalgebra.algebraMap_mem _ _

theorem IsFormal.mul (hρ : IsSplitting tr ρ) (hf : f ∈ goldmanIdeal tr) (hX : IsFormal ρ t f X)
    (hY : IsFormal ρ t f Y) : IsFormal ρ t f (X * Y) := fun w => by
  obtain ⟨κ, _, z, z', h⟩ := hρ.exists_goldman hf
  have := congrArg (fun Z => (X * Z * ρ w).trace) (h Y).2
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul,
    smul_eq_mul] at this
  refine mem_chart_of_pow_mul 1 dvd_rfl ?_
  rw [pow_one, ← this]
  exact sum_mem fun i _ => mul_mem (hY _) (by simpa [mul_assoc] using hX (z i * w))

variable [IsLocalRing V]

theorem residue_dotProduct_mulVec {w l w' l' : Fin n → V} (hw : ∀ k, residue V (w' k) = residue V (w k))
    (hl : ∀ k, residue V (l' k) = residue V (l k)) (Y : Matrix (Fin n) (Fin n) V) :
    residue V (l' ⬝ᵥ Y *ᵥ w') = residue V (l ⬝ᵥ Y *ᵥ w) := by
  simp [dotProduct, mulVec, hw, hl]

theorem residue_dotProduct {w l w' l' : Fin n → V} (hw : ∀ k, residue V (w' k) = residue V (w k))
    (hl : ∀ k, residue V (l' k) = residue V (l k)) : residue V (l' ⬝ᵥ w') = residue V (l ⬝ᵥ w) := by
  simp [dotProduct, hw, hl]

variable (hV : IsCompletion V t) (hρ : IsSplitting tr ρ)
include hV hρ

section Chart

variable (hf : IsUnit (algebraMap S V f)) (hg : f ∈ goldmanIdeal tr) {w l : Fin n → V}
include hf hg

theorem exists_isFormal_add (h : ∀ z, ∃ s : S, residue V (l ⬝ᵥ ρ z *ᵥ w) = algebraMap S _ s) :
    ∃ C, IsFormal ρ t f (vecMulVec w l + algebraMap S V t • C) := by
  obtain ⟨κ, _, z, z', hz⟩ := hρ.exists_goldman hg
  choose s hs using h
  choose r hr using fun i =>
    hf.mul_right_dvd.2 ((hV.dvd_sub_iff (v := algebraMap S V _)).2 (hs (z' i)).symm)
  obtain ⟨u, hu, hfu⟩ := exists_inverse (t := t) hf
  refine ⟨∑ i, r i • ρ (z i), ?_⟩
  convert (hρ.isFormal (∑ i, s (z' i) • z i)).smul hu using 1
  apply hf.smul_left_cancel.1
  rw [smul_smul, hfu, one_smul, smul_add, ← (hz _).2]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul, map_sum, map_smul,
    trace_vecMulVec_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul V (s _)]
  congr 1
  linear_combination -hr i

theorem exists_isFormal_sq (hw : residue V (l ⬝ᵥ w) = algebraMap S _ f) {τ : V} (hτ : residue V τ = 0)
    {C : Matrix (Fin n) (Fin n) V} (h : IsFormal ρ t f (vecMulVec w l + τ • C)) :
    ∃ w' l' C', IsFormal ρ t f (vecMulVec (w + τ • w') (l + τ • l') + τ ^ 2 • C') := by
  have htr : (vecMulVec w l + τ • C).trace = l ⬝ᵥ w + τ * C.trace := by simp [dotProduct_comm]
  obtain ⟨u, hu, e⟩ := hV.exists_inverse hf (htr ▸ h.trace) (by simp [hw, hτ])
  refine ⟨u • (C *ᵥ w - C.trace • w), u • l ᵥ* C,
    u • (C * C) - vecMulVec (u • (C *ᵥ w - C.trace • w)) (u • l ᵥ* C), ?_⟩
  convert (h.mul hρ hg h).smul hu using 1
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, vecMulVec_mul_vecMulVec]
  rw [mul_vecMulVec, vecMulVec_mul]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(w a * l b)) * e

theorem exists_isFormal_vecMulVec (hw : residue V (l ⬝ᵥ w) = algebraMap S _ f)
    (h : ∀ z, ∃ s : S, residue V (l ⬝ᵥ ρ z *ᵥ w) = algebraMap S _ s) :
    ∃ w' l' : Fin n → V, (∀ k, residue V (w' k) = residue V (w k)) ∧
      (∀ k, residue V (l' k) = residue V (l k)) ∧ l' ⬝ᵥ w' = algebraMap S V f ∧
        IsFormal ρ t f (vecMulVec w' l') := by
  have hdiag {x : Fin n ⊕ Fin n → V} (hx : ∀ k, residue V (x k) = residue V (Sum.elim w l k)) :
      residue V (x ∘ .inr ⬝ᵥ x ∘ .inl) = algebraMap S _ f :=
    (residue_dotProduct (fun k => hx (.inl k)) fun k => hx (.inr k)).trans hw
  obtain ⟨x, hx⟩ := exists_limit hV.isPrecomplete (fun j (x : Fin n ⊕ Fin n → V) =>
      (∀ k, residue V (x k) = residue V (Sum.elim w l k)) ∧
        ∃ C, IsFormal ρ t f (vecMulVec (x ∘ .inl) (x ∘ .inr) + algebraMap S V t ^ (j + 1) • C))
    ⟨Sum.elim w l, fun _ => rfl, by rw [pow_one]; exact exists_isFormal_add hV hρ hf hg h⟩
    fun j x ⟨hx, C, hC⟩ => by
      obtain ⟨w', l', C', h'⟩ :=
        exists_isFormal_sq hV hρ hf hg (hdiag hx) (by simp [hV.algebraMap_eq_zero]) hC
      refine ⟨x + algebraMap S V t ^ (j + 1) • Sum.elim w' l',
        ⟨fun k => by simp [hV.algebraMap_eq_zero, hx], algebraMap S V t ^ j • C', ?_⟩, fun k => by simp⟩
      rw [smul_smul, ← pow_add, show j + 1 + 1 + j = (j + 1) * 2 by ring, pow_mul]
      exact h'
  have hres (k) : residue V (x k) = residue V (Sum.elim w l k) := by
    obtain ⟨y, hy, hxy⟩ := hx 0
    rw [hV.residue_eq (hxy k), hy.1]
  have hE : IsFormal ρ t f (vecMulVec (x ∘ .inl) (x ∘ .inr)) := fun z => mem_chart_of_approx fun j => by
    obtain ⟨y, ⟨-, C, hC⟩, hxy⟩ := hx j
    refine ⟨_, hC z, ?_⟩
    rw [← trace_sub, ← sub_mul, ← sub_sub]
    refine Finset.dvd_sum fun a _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    exact Finset.dvd_sum fun b _ =>
      ((dvd_mul_sub_mul (hxy (.inl a)) (hxy (.inr b))).sub (dvd_mul_right _ (C a b))).mul_right _
  obtain ⟨u, hu, e⟩ := hV.exists_inverse hf (by simpa [dotProduct_comm] using hE.trace) (hdiag hres)
  refine ⟨x ∘ .inl, (algebraMap S V f * u) • x ∘ .inr, fun k => hres (.inl k), fun k => ?_, ?_, ?_⟩
  · have := congrArg (residue V) e
    rw [map_mul, hdiag hres] at this
    simp [this, hres]
  · rw [smul_dotProduct, smul_eq_mul, mul_assoc, mul_comm u, e, mul_one]
  · rw [vecMulVec_smul]
    exact hE.smul (mul_mem (Subalgebra.algebraMap_mem _ _) hu)

end Chart

variable {ι : Type} {f : ι → S} {w l : ι → Fin n → V} (hf : IsCover V f)
  (hg : ∀ α, f α ∈ goldmanIdeal tr)
include hf hg

theorem IsResidualFrame.exists_transition (hw : IsResidualFrame ρ f w l) (α β : ι) :
    ∃ X, IsFormal ρ t (f α * f β) X ∧ residue V (l α ⬝ᵥ X *ᵥ w β) = 1 := by
  obtain ⟨C, hC⟩ := exists_isFormal_add hV hρ (hf.isUnit α) (hg α) (hw.coefficient β α)
  obtain ⟨u, hu, e⟩ := exists_inverse (V := V) (t := t) (f := f α * f β)
    (by simpa using ⟨hf.isUnit α, hf.isUnit β⟩)
  refine ⟨_, (hC.mono (dvd_mul_right _ _)).smul hu, ?_⟩
  have := congrArg (residue V) e
  simp only [smul_mulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_add,
    smul_eq_mul, map_mul, map_add, map_one, hw.diagonal, residue_algebraMap,
    hV.algebraMap_eq_zero] at this ⊢
  linear_combination this

theorem IsResidualFrame.exists_lift [IsDomain V] (hw : IsResidualFrame ρ f w l) :
    ∃ w' l' : ι → Fin n → V, IsResidualFrame ρ f w' l' ∧ (∀ α, l' α ⬝ᵥ w' α = algebraMap S V (f α)) ∧
      ∀ α β z, l' α ⬝ᵥ ρ z *ᵥ w' β ∈ chart V t (f α * f β) := by
  have frame {w' l' : ι → Fin n → V} (h : ∀ α k, residue V (w' α k) = residue V (w α k))
      (h' : ∀ α k, residue V (l' α k) = residue V (l α k)) : IsResidualFrame ρ f w' l' :=
    ⟨fun α => (residue_dotProduct (h α) (h' α)).trans (hw.diagonal α),
      fun α β z => residue_dotProduct_mulVec (h β) (h' α) _ ▸ hw.coefficient α β z⟩
  choose w' l' hw' hl' hd hE using fun α =>
    exists_isFormal_vecMulVec hV hρ (hf.isUnit α) (hg α) (hw.diagonal α) (hw.coefficient α α)
  choose X hX hu using (frame hw' hl').exists_transition hV hρ hf hg
  have through {β g Y Z} (hβ : f β ∣ g) (hY : IsFormal ρ t g Y) (hZ : IsFormal ρ t g Z) :
      IsFormal ρ t g (Y * vecMulVec (w' β) (l' β) * Z) :=
    have := Ideal.mem_of_dvd _ hβ (hg β)
    (hY.mul hρ this ((hE β).mono hβ)).mul hρ this hZ
  have key {α β g Y} (h : f α * f β ∣ g) (hY : IsFormal ρ t g Y) :
      ∃ a ∈ chart V t g, l' α ⬝ᵥ Y *ᵥ w' β = a * (l' α ⬝ᵥ X α β *ᵥ w' β) := by
    have hα := dvd_of_mul_right_dvd h
    have loop {Y} (hY : IsFormal ρ t g Y) :
        (l' α ⬝ᵥ Y *ᵥ w' β) * (l' β ⬝ᵥ X β α *ᵥ w' α) ∈ chart V t g := by
      rw [← dotProduct_mul_vecMulVec_mul, ← trace_vecMulVec_mul]
      exact (((hE α).mono hα).mul hρ (Ideal.mem_of_dvd _ hα (hg α))
        (through (dvd_of_mul_left_dvd h) hY ((hX β α).mono (by rwa [mul_comm])))).trace
    obtain ⟨a, ha⟩ := (isUnit_of_residue_eq (a := 1) (hu α β) isUnit_one).dvd (a := l' α ⬝ᵥ Y *ᵥ w' β)
    refine ⟨a, hV.mem_chart_of_mul (loop ((hX α β).mono h)) (by simp [hu]) ?_, ha.trans (mul_comm _ _)⟩
    rw [mul_right_comm, ← ha]
    exact loop hY
  obtain ⟨v, v', hv, hvv, hm⟩ := hV.exists_cochain hf hu fun α β γ => by
    rw [← dotProduct_mul_vecMulVec_mul]
    exact key ⟨f β, by ring⟩ (through ⟨f α * f γ, by ring⟩ ((hX α β).mono ⟨f γ, rfl⟩)
      ((hX β γ).mono ⟨f α, by ring⟩))
  have hv' (α) : residue V (v' α) = 1 := by simpa [hv] using congrArg (residue V) (hvv α)
  refine ⟨fun α => v α • w' α, fun α => v' α • l' α, frame (by simp [hv, hw']) (by simp [hv', hl']),
    fun α => ?_, fun α β z => ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_smul, hvv, one_smul, hd]
  · obtain ⟨a, ha, e⟩ := key (dvd_refl (f α * f β)) (hρ.isFormal z)
    convert mul_mem ha (hm α β) using 1
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, e]
    ring

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
