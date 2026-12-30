import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Matrix
noncomputable section
namespace ArtinAllFieldsProofs.HalfRankRegularityAtPoints
open ArtinSoluble ArtinAllFields.EF.MC

variable {G ι Λ A B : Type} [CommRing Λ] [CommRing A] [CommRing B]

theorem val_map (a : A →+* B) (c : Form G ι A) (z : G → ι → B) :
    (c.map a).val z = c.sum fun x r => a r * z x.1 x.2 :=
  Finsupp.sum_mapRange_index (fun _ => zero_mul _)

theorem val_map_comp (a : A →+* B) (c : Form G ι A) (z : G → ι → A) :
    (c.map a).val (fun g i => a (z g i)) = a (c.val z) := by
  rw [val_map, Form.val, map_finsuppSum]; simp only [map_mul]

theorem val_add (c : Form G ι A) (z w : G → ι → A) : c.val (z + w) = c.val z + c.val w := by
  simp [Form.val, mul_add, Finsupp.sum_add]

theorem val_smul (c : Form G ι A) (r : A) (z : G → ι → A) : c.val (r • z) = r * c.val z := by
  simp [Form.val, Finsupp.mul_sum, mul_left_comm]

variable [Fintype ι] [DecidableEq ι]

theorem cycle_map (a : A →+* B) (c : Form G ι A) (M : G → Matrix ι ι A)
    (h : ∀ v, c.val (fun g => M g *ᵥ v - v) = 0) (v : ι → B) :
    (c.map a).val (fun g => (M g).map a *ᵥ v - v) = 0 := by
  let L : (ι → B) →ₗ[B] B :=
    { toFun := fun v => (c.map a).val (fun g => (M g).map a *ᵥ v - v)
      map_add' := fun v w => by
        rw [← val_add]; congr 1; funext g i; simp [Matrix.mulVec_add]; ring
      map_smul' := fun r v => by
        rw [RingHom.id_apply, smul_eq_mul, ← val_smul]; congr 1; funext g i; simp [Matrix.mulVec_smul, mul_sub] }
  have : L = 0 := (Pi.basisFun B ι).ext fun j => by
    have e : (fun g => (M g).map a *ᵥ (Pi.single j 1 : ι → B) - Pi.single j 1) =
        fun g i => a ((M g *ᵥ (Pi.single j 1 : ι → A) - (Pi.single j 1 : ι → A)) i) := by
      funext g i
      by_cases hi : i = j <;> simp [Matrix.mulVec_single, hi]
    have l : L (Pi.single j 1) = 0 := by
      show (c.map a).val (fun g => (M g).map a *ᵥ (Pi.single j 1 : ι → B) - Pi.single j 1) = 0
      rw [e, val_map_comp a c (fun g => M g *ᵥ (Pi.single j 1 : ι → A) - (Pi.single j 1 : ι → A)), h, map_zero]
    simpa using l
  exact LinearMap.congr_fun this v

theorem isCond_map [Group G] [TopologicalSpace G] {σ : Type} [Fintype σ] [DecidableEq σ] {f : Λ →+* A}
    {r : MatRep G ι Λ} {c : σ → Form G ι A} (h : IsCond f r c) (a : A →+* B) :
    IsCond (a.comp f) r fun i => (c i).map a := by
  refine ⟨fun i v => ?_, ?_⟩
  · have := cycle_map a (c i) (fun g => (r g).map f) (h.cycle i) v
    simpa [Matrix.map_map, Function.comp_def] using this
  · obtain ⟨z, hz⟩ := h.indep
    refine ⟨z, ?_⟩
    have e : (Matrix.of fun i k => ((c i).map a).on (a.comp f) r (z k)) =
        a.mapMatrix (Matrix.of fun i k => (c i).on f r (z k)) :=
      Matrix.ext fun i k => val_map_comp a (c i) fun g i => f ((z k).1 g i)
    rw [e, ← RingHom.map_det]
    exact hz.map a

theorem injective_at [IsLocalRing A] {Γ k : Type} [Field k] (N : Γ → Matrix ι ι A)
    (h : ∀ v : ι → A, (∀ g i, (N g *ᵥ v) i ∈ nonunits A) → ∀ i, v i ∈ nonunits A)
    (a : A →+* k) (v : ι → k) (hv : ∀ g, (N g).map a *ᵥ v = 0) : v = 0 := by
  let π := IsLocalRing.residue A
  have nu (x : A) : π x = 0 ↔ x ∈ nonunits A := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
  let row : Γ × ι → (ι → IsLocalRing.ResidueField A) := fun l j => π (N l.1 l.2 j)
  have top : Submodule.span (IsLocalRing.ResidueField A) (Set.range row) = ⊤ := by
    refine Subspace.dualAnnihilator_inj.1 ?_
    rw [Submodule.dualAnnihilator_top]
    refine (Submodule.eq_bot_iff _).2 fun φ hφ => (Pi.basisFun _ ι).ext fun j => ?_
    choose w hw using fun j => IsLocalRing.residue_surjective (φ (Pi.single j 1))
    have hk : ∀ g i, (N g *ᵥ w) i ∈ nonunits A := fun g i => by
      rw [← nu]
      have h0 := (Submodule.mem_dualAnnihilator φ).1 hφ _ (Submodule.subset_span ⟨(g, i), rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ φ] at h0
      refine Eq.trans ?_ h0
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, smul_eq_mul, π]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw]
      congr 2
      funext l
      simp [Pi.single_apply, eq_comm]
    have := (nu _).2 (h w hk j)
    simp only [π] at this
    simpa [← hw] using this
  have hc : ∀ i, ∃ c : Γ × ι →₀ A, ∀ j, π (c.sum fun l x => x * N l.1 l.2 j) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (top.ge (x := Pi.single i 1) Submodule.mem_top)
    classical
    choose s hs using fun x : IsLocalRing.ResidueField A => IsLocalRing.residue_surjective x
    refine ⟨Finsupp.onFinset c.support (fun l => if c l = 0 then 0 else s (c l)) (fun l hl => by
      by_contra n; simp [Finsupp.notMem_support_iff.1 n] at hl), fun j => ?_⟩
    rw [Finsupp.onFinset_sum _ (fun l => zero_mul _), map_sum]
    have := congrFun hc j
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Pi.single_apply] at this
    simp only [eq_comm (a := i)]
    rw [← this]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [if_neg (Finsupp.mem_support_iff.1 hl), map_mul]
    show π _ * _ = _
    rw [show π (s (c l)) = c l from hs _]
  choose c hc using hc
  let Q : Matrix ι ι A := .of fun i j => (c i).sum fun l x => x * N l.1 l.2 j
  have hQ : IsUnit Q.det := by
    by_contra n
    have h0 := (nu _).2 n
    rw [RingHom.map_det, show π.mapMatrix Q = 1 from Matrix.ext fun i j => (hc i j).trans Matrix.one_apply.symm,
      Matrix.det_one] at h0
    exact one_ne_zero h0
  have hQv : Q.map a *ᵥ v = 0 := funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Q, Matrix.of_apply, Pi.zero_apply, Finsupp.sum, map_sum,
      map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    have := congrFun (hv l.1) l.2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
    rw [this, mul_zero]
  refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hQv
  have := hQ.map a
  rw [RingHom.map_det] at this
  exact this.ne_zero

theorem regular_map [IsLocalRing A] {k : Type} [Field k] [Group G] [TopologicalSpace G] {f : Λ →+* A}
    {r : MatRep G ι Λ} {ε : G → Λ} (h : Regular f r ε) (a : A →+* k) : Regular (a.comp f) r ε := by
  refine ⟨fun v hv i => ?_, fun v hv i => ?_⟩
  · have : v = 0 := injective_at (fun g => (r g).map f - 1) (fun w hw => h.zero w fun g i => by
      simpa [Matrix.sub_mulVec] using hw g i) a v fun g => funext fun i => by
        have := hv g i
        simp only [mem_nonunits_iff, isUnit_iff_ne_zero, ne_eq, not_not] at this
        rw [Matrix.map_sub _ (map_sub a), Matrix.map_one _ (map_zero a) (map_one a)]
        simpa [Matrix.sub_mulVec, Matrix.map_map, Function.comp_def] using this
    simp [this]
  · have : v = 0 := injective_at (fun g => ((r g).map f - f (ε g) • 1)ᵀ) (fun w hw => h.two w fun g i => by
      simpa [Matrix.sub_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.smul_mulVec, Matrix.transpose_sub, Matrix.transpose_smul] using hw g i) a v fun g => funext fun i => by
        have := hv g i
        simp only [mem_nonunits_iff, isUnit_iff_ne_zero, ne_eq, not_not] at this
        rw [show (((r g).map f - f (ε g) • 1)ᵀ).map a = ((r g).map (a.comp f) - a (f (ε g)) • 1)ᵀ by
          ext i j; by_cases e : j = i <;> simp [e, Ne.symm]]
        simpa [Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.transpose_sub, Matrix.transpose_smul] using this
    simp [this]

end ArtinAllFieldsProofs.HalfRankRegularityAtPoints
