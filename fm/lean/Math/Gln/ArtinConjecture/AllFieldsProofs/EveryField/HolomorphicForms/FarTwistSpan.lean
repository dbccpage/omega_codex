import Gln.ArtinConjecture.AllFields.EveryField.Companions.RigidExponentials
import Gln.ArtinConjecture.AllFields.EveryField.Companions.PositionLimit
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.FarTwists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.CochainLinearForms.FarHelp
open ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open LocalAtP (OfType IsOrd IsFar)

section Link
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R ν α : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Fintype ν] [DecidableEq ν] [Fintype α]

theorem exists_rel {r : K.fixingSubgroup → Matrix ν ν R} {ρ : Blk.ContinuousWeilRep K R ν} (L : RigidExponentials.Link r ρ) {z : α → K.fixingSubgroup → ν → R}
    (m : ∀ b, z b ∈ Blk.cocycles r) {a : α → R} (e : ∑ b, a b • Blk.ofGal ρ (z b) = 0) : ∃ v, ∀ g, ∑ b, a b • z b g = r g *ᵥ v - v := by
  obtain ⟨y, hy⟩ := (RigidExponentials.rel_cls fun b => L.mem (m b)).1 e
  obtain ⟨v, -, hv⟩ := L.const (z := ∑ b, a b • z b) (x := y) (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (m b))
    (fun w i => by rw [hy]; simp [Algebra.smul_def])
  exact ⟨v, fun g => by simpa using hv g⟩

end Link

set_option linter.unusedSectionVars false
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {m : Emb p K → ℤ}

theorem pi_eq : (onUnits 𝒯.π : Kˣ → 𝒯.G) = 𝒯.S.π :=
  funext (Blk.recip_surjective.forall.2 fun s => by rw [Blk.onUnits_recip, Torus.π_recip])

variable (𝔈 𝒯 t C m) in
theorem eventually_isFar : ∀ᶠ y in 𝒯.far 𝔈 t C m, y.2 ∈ 𝒯.hyp t C m ∧ IsFar (y.2.comp 𝒯.S.π) := by
  obtain ⟨c, hc⟩ := LocalAtP.exists_isFar (C := C) K RigidExponentials.odd
  obtain ⟨ζ, hζ⟩ := 𝒯.far_far (C := C) (t := t) (m := m) (𝔈 := 𝔈)
  have L : 𝒯.E.Far fun n (χ : Chars 𝒯.G C) => IsFar ((𝒯.E.θ ζ n * χ).comp 𝒯.S.π) :=
    (𝒯.isLocal.level RigidExponentials.odd ζ (η := (1 : Kˣ →ₜ* (C : Type)ˣ)) (by simp [Blk.StrictBoundaryNorm.tOf_eq]) c).mono fun n χ ev h => by
      obtain ⟨k, rfl⟩ := ev
      obtain ⟨a, b⟩ := h ((𝒯.E.θ ζ (k + k) * χ).comp 𝒯.S.π) fun u _ => by rw [congrFun pi_eq u]; simp
      exact hc _ k a (by rwa [two_mul])
  have hm : ∀ᶠ y in 𝒯.far 𝔈 t C m, y.2 ∈ 𝒯.hyp t C m := by
    refine Filter.Eventually.filter_mono inf_le_right ?_
    exact eventually_principal.2 fun y hy => hy.2.1
  filter_upwards [hm, hζ.eventually (𝒯.E.far_iff.1 L)] with y a b
  exact ⟨a, by simpa [mul_div_cancel] using b⟩

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Fr : Blk.Frame K} {V : MatRep K.fixingSubgroup ν C} {w : ν → ℤ}
    {e : Chars 𝒯.G C → cmType K t × ν → K.fixingSubgroup → ν → C}

theorem exists_comb (he : IsExps t m V Fr w e) (o : IsOrd V w) (hi : High t m w) {χ : Chars 𝒯.G C} (hχ : χ ∈ 𝒯.hyp t C m)
    (far : IsFar (χ.comp 𝒯.S.π)) {z : K.fixingSubgroup → ν → C} (hz : InPos t V χ z) :
    ∃ (a : cmType K t × ν → C) (v : ν → C), ∀ g i, z g i = ∑ b, a b * e χ b g i + (((χ (𝒯.π g) : C) • V g) *ᵥ v - v) i := by
  obtain ⟨η, rfl'⟩ : ∃ η, η = χ.comp 𝒯.S.π := ⟨_, rfl⟩
  rw [← rfl'] at far
  have hr (s) : (χ (𝒯.π (weilToGalois s)) : C) = η (recip s) := by rw [rfl', ← Torus.π_recip]; rfl
  have cχ : Continuous fun g => (χ (𝒯.π g) : C) := Units.continuous_val.comp ((map_continuous χ).comp (map_continuous 𝒯.π))
  have L := RigidExponentials.link o (η := η) cχ hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = LocalAtP.twist (RigidExponentials.twistRepresentation o) η := ⟨_, rfl⟩
  rw [← hρ] at L
  have me (b) : e χ b ∈ Blk.cocycles (fun g => (χ (𝒯.π g) : C) • V g) ∧ Blk.ofGal ρ (e χ b) ∈ Blk.pos ρ 0 t :=
    ⟨(he.pos χ hχ b).1, (he.pos χ hχ b).2 ρ L.2⟩
  have ind : LinearIndependent C fun b => Blk.ofGal ρ (e χ b) := by
    refine Fintype.linearIndependent_iff.2 fun a ea => ?_
    obtain ⟨v, hv⟩ := exists_rel L (fun b => (me b).1) ea
    suffices key : ∀ j, (∀ σ, a (σ, j) = 0) ∧ v j = 0 from fun b => (key b.2).1 b.1
    refine RigidExponentials.ind w fun j ih => ?_
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = LocalAtP.CriticalPoints₂.ch o j * η := ⟨_, rfl⟩
    have hf (s) : (χ (𝒯.π (weilToGalois s)) : C) * V (weilToGalois s) j j = δ (recip s) := by rw [hδ, hr, LocalAtP.CriticalPoints₂.diag_galK_eq_ch o, mul_comm]; rfl
    have cf : Continuous fun g => (χ (𝒯.π g) : C) * V g j j := cχ.mul (o.cont.matrix_elem j j)
    have L1 := RigidExponentials.Link.char cf hf (δ := δ)
    have low (g) (σ) (l) (lt : w l < w j) : e χ (σ, j) g l = 0 := he.tri χ (σ, j) g l lt
    have mz (σ) : (fun g (_ : Unit) => e χ (σ, j) g j) ∈ Blk.cocycles (RigidExponentials.one fun g => (χ (𝒯.π g) : C) * V g j j) := by
      refine ⟨continuous_pi fun _ => (continuous_apply j).comp (me (σ, j)).1.1, fun g h => funext fun _ => ?_⟩
      have := congrFun ((me (σ, j)).1.2 g h) j
      rw [Pi.add_apply, RigidExponentials.one_vec]
      have r := RigidExponentials.sum_lead o (fun l => e χ (σ, j) h l) (low h σ) (χ (𝒯.π g) : C) g
      simp [Matrix.mulVec, dotProduct] at this r ⊢
      rw [this, r]
    have eq (g) : ∑ σ, a (σ, j) • e χ (σ, j) g j = (χ (𝒯.π g) : C) * V g j j * v j - v j := by
      have := congrFun (hv g) j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Fintype.sum_prod_type] at this
      have r := RigidExponentials.sum_lead o v (fun l lt => (ih l lt).2) (χ (𝒯.π g) : C) g (i := j)
      simp only [smul_eq_mul] at r
      rw [← r]
      refine (Finset.sum_congr rfl fun σ _ => ?_).trans (this.trans (by simp [Matrix.mulVec, dotProduct]))
      refine (Fintype.sum_eq_single (f := fun l => a (σ, l) • e χ (σ, l) g j) j fun l ne => ?_).symm
      obtain lt | lt := (LocalAtP.CriticalPoints₂.ord_inj o).ne ne |>.lt_or_gt
      · rw [(ih l lt).1 σ, zero_smul]
      · rw [he.tri χ (σ, l) g j lt, smul_zero]
    have rel := L1.rel mz (a := fun σ => a (σ, j)) (v := fun _ => v j) fun g => funext fun _ => by
      simpa [Finset.sum_apply] using eq g
    have pos (σ : Emb p K) (hσ : σ ∈ cmType K t) : Blk.Pos δ σ := by
      obtain ⟨h0, h1⟩ := RigidExponentials.wt_hyp (σ := ⟨σ, hσ⟩) (RigidExponentials.weight_ordinary_character o j σ) (hi σ hσ j) hχ
      exact ⟨_, h0, by rw [hδ, rfl']; exact h1⟩
    have ex (σ : cmType K t) : Blk.ofGal (Blk.ofChar δ) (fun g (_ : Unit) => e χ (σ, j) g j) = Fr.exp δ σ :=
      he.diag χ hχ (σ, j) δ fun s => (hf s).symm
    simp only [ex] at rel
    have li := (Fr.exp_independent RigidExponentials.odd (I := (cmType K t : Set (Emb p K))) (Finset.coe_nonempty.2 ⟨_, (RigidExponentials.rigid (K := K) (t := t)).some.2⟩) pos).2
      fun k _ => hδ ▸ (far.avoids RigidExponentials.odd (LocalAtP.CriticalPoints₂.ofType_ch o j)).2 k
    have za := Fintype.linearIndependent_iff.1 li _ rel
    refine ⟨za, by_contra fun ne => ?_⟩
    have one : δ = 1 := ContinuousMonoidHom.ext (Blk.recip_surjective.forall.2 fun s => Units.ext <| by
      have h := eq (weilToGalois s)
      simp only [za, zero_smul, Finset.sum_const_zero] at h
      rw [← hf s]
      exact (mul_eq_right₀ ne).1 (sub_eq_zero.1 h.symm))
    exact LocalAtP.LinearDevissage.not_ofType far (LocalAtP.CriticalPoints₂.ofType_ch o j) (m' := 0) fun u _ => by rw [← hδ, one]; simp [Blk.mono]
  have hrk := LocalAtP.IsAlg.rank_pos RigidExponentials.odd (t := t) ((fun ⟨W, X, u, ⟨b, t, d⟩, k⟩ => ⟨W, X, u, ⟨b, t, fun i => (d i).imp fun δ ⟨⟨_, h⟩, l⟩ => ⟨⟨_, h⟩, l⟩⟩, k⟩ : _ → LocalAtP.IsAlg _) (IsOrd.solv o (W := RigidExponentials.twistRepresentation o) fun _ => rfl)) far
  rw [← hρ] at hrk
  have : Module.Finite C (Blk.pos ρ 0 t) := Module.finite_of_rank_eq_nat hrk
  have sp : Submodule.span C (Set.range fun b => Blk.ofGal ρ (e χ b)) = Blk.pos ρ 0 t := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => (me b).2)) ?_
    rw [finrank_span_eq_card ind, Module.finrank_eq_of_rank_eq hrk]
    simp
  obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun C |>.1 (sp ▸ hz.2 ρ L.2)
  obtain ⟨v, hv⟩ := exists_rel L (α := Option (cmType K t × ν)) (z := fun b => b.elim z (e χ)) (by rintro (_ | b); exacts [hz.1, (me b).1])
    (a := fun b => b.elim 1 fun b => -a b) (by simp [Fintype.sum_option, ha])
  refine ⟨a, v, fun g i => ?_⟩
  have := congrFun (hv g) i
  simp [Fintype.sum_option, Finset.sum_apply] at this ⊢
  linear_combination this

theorem val_comb {G ι A α : Type} [CommRing A] [Fintype α] (c : Form G ι A) (a : α → A) (x : α → G → ι → A) (y z : G → ι → A)
    (h : ∀ g i, z g i = ∑ b, a b * x b g i + y g i) : c.val z = ∑ b, a b * c.val (x b) + c.val y := by
  simp only [Form.val, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, mul_add, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun b _ => by ring)

end ArtinAllFieldsProofs.CochainLinearForms.FarHelp
