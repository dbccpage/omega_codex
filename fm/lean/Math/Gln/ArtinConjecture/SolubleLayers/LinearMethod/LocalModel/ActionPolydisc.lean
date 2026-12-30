import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.L.Loc.LocalModelAction
open C.Rec C.Rec.Disc
open scoped C.Rec.Symb
variable {p : ℕ} [Fact p.Prime] {ι κ X Y : Type} {ε ρ : ℝ}

def poleCongr (e : κ ≃ ι) : Pole p ι ≃ Pole p κ where
  toFun := subPole e
  invFun := subPole e.symm
  left_inv a := Pole.ext (funext fun i => by simp [subPole])
  right_inv a := Pole.ext (funext fun i => by simp [subPole])

def renameVariables (e : κ ≃ ι) : M p κ →L[ℂ_[p]] M p ι :=
  LinearMap.mkContinuous ⟨⟨fun α => ⟨⟨fun b => α (subPole e b), continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite]; exact α.tendsto.comp (poleCongr e).injective.tendsto_cofinite⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1
    fun α => by rw [one_mul]; exact M.norm_le_iff.2 fun b => Symb.apply_le α _

@[simp] theorem rename_apply₂ (e : κ ≃ ι) (α : M p κ) (b) : renameVariables e α b = α (subPole e b) := rfl

theorem rename_single (e : κ ≃ ι) (a : Pole p κ) : renameVariables e (.single a) = .single (subPole e.symm a) := by
  classical
  ext b
  rw [rename_apply₂, M.single_apply, M.single_apply]
  exact if_congr (poleCongr e).eq_symm_apply.symm rfl rfl

variable [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y}

theorem isMor_of_coordinates_eq {R : Subring ℂ_[p]} {e : κ → ι} {φ : X → Y} (h : ∀ x k, E.T (φ x) k = D.T x (e k)) : D.IsMor E R φ :=
  fun k a => by simp only [h]; exact T_mem _ _

theorem renameVariables_mul {e : κ ≃ ι} {φ : X → Y} (h : ∀ x k, E.T (φ x) k = D.T x (e k)) {g : Y → ℂ_[p]} (hg : g ∈ E.int) (α) :
    renameVariables e (E.mul g α) = D.mul (g ∘ φ) (renameVariables e α) := by
  refine Symb.semilinear (isMor_of_coordinates_eq h) _ (fun b a => ?_) hg α
  rw [show E.mon b ∘ φ = D.mon (b ∘ e.symm) from funext fun x => Fintype.prod_equiv e _ _ (by simp [h]), Symb.mul_mon]
  ext c
  simp only [rename_apply₂, Symb.shift_apply]
  congr 1
  exact Pole.ext (funext fun i => by simp [subPole])

theorem tendsto_sub {f : X → ℂ_[p]} (hf : f ∈ D.hol) (hρ : ρ < 1) {S : Type} {l : Filter S} {x y : S → X}
    (hx : ∀ᶠ s in l, D.rad (x s) ≤ ρ) (hy : ∀ᶠ s in l, D.rad (y s) ≤ ρ)
    (h : ∀ i a, Tendsto (fun s => D.T (x s) i a - D.T (y s) i a) l (𝓝 0)) : Tendsto (fun s => f (x s) - f (y s)) l (𝓝 0) := by
  have hm (a) : D.mon a ∈ D.int ∧ Tendsto (fun s => D.mon a (x s) - D.mon a (y s)) l (𝓝 0) := by
    rw [← Symb.prod_pows]
    refine Finset.prod_induction _ (fun g : X → ℂ_[p] => g ∈ D.int ∧ Tendsto (fun s => g (x s) - g (y s)) l (𝓝 0))
      (fun u v hu hv => ⟨mul_mem hu.1 hv.1, ?_⟩) ⟨one_mem _, by simpa using tendsto_const_nhds⟩ fun i _ => ⟨T_mem _ _, h _ _⟩
    have := (squeeze_zero_norm (fun s => Symb.mul_le (Symb.le_one hu.1 (x s)) le_rfl) (tendsto_zero_iff_norm_tendsto_zero.1 hv.2)).add
      (squeeze_zero_norm (fun s => Symb.mul_le (Symb.le_one hv.1 (y s)) le_rfl) (tendsto_zero_iff_norm_tendsto_zero.1 hu.2))
    rw [add_zero] at this
    exact this.congr fun s => by simp only [Pi.mul_apply]; ring
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨g, hg, k⟩ := mem_holIn.1 hf ρ hρ _ (half_pos hε)
  have : Tendsto (fun s => g (x s) - g (y s)) l (𝓝 0) :=
    Ser.poly_ind (P := fun g => Tendsto (fun s => g (x s) - g (y s)) l (𝓝 0))
      (fun r _ a => by simpa [mul_sub] using (hm a).2.const_mul r) (fun u v hu hv => by simpa [add_sub_add_comm] using hu.add hv) hg
  filter_upwards [hx, hy, NormedAddGroup.tendsto_nhds_zero.1 this ε hε] with s h1 h2 h3
  simpa using Ser.sub_lt' (Ser.add_lt' ((k _ h1).trans_lt (half_lt_self hε)) h3) ((k _ h2).trans_lt (half_lt_self hε))

variable [DecidableEq ι] [DecidableEq κ]

theorem renameVariables_inv {e : κ ≃ ι} {φ : X → Y} (h : ∀ x k, E.T (φ x) k = D.T x (e k)) {P : κ → Y → ℂ_[p]} (hP : E.IsSys P) :
    renameVariables e (E.inv P) = D.inv fun i => P (e.symm i) ∘ φ := by
  have near {ε a A} (k : E.Near P ε a A) :
      D.Near (fun i => P (e.symm i) ∘ φ) ε (subPole e.symm a) ((A.map (· ∘ φ)).submatrix e.symm e.symm) :=
    ⟨k.1, fun i j => (isMor_of_coordinates_eq h).comp_mem (k.2.1 _ _), fun i x => by
      simpa [Matrix.mulVec, dotProduct, pows, h, subPole, ← e.sum_comp] using k.2.2 (e.symm i) (φ x)⟩
  have sys : D.IsSys fun i => P (e.symm i) ∘ φ := by
    obtain ⟨h1, ε, hε, a, A, k⟩ := hP
    exact ⟨fun i => (isMor_of_coordinates_eq h).comp_mem (h1 _), ε, hε, _, _, near k⟩
  refine Symb.eq_of_close fun ε hε => M.norm_le_iff.2 fun b => ?_
  obtain ⟨a, A, k⟩ := hP.exists_near hε
  have := sys.norm_inv_sub (near k)
  rw [Matrix.det_submatrix_equiv_self, Symb.det_comp, ← rename_single, ← renameVariables_mul h (Symb.det_mem k.2.1)] at this
  simpa using Symb.ultra_sub (M.norm_le_iff.1 (hP.norm_inv_sub k) (subPole e b)) (M.norm_le_iff.1 this b)

theorem inv_perm (e : Equiv.Perm ι) {P : ι → X → ℂ_[p]} (hP : D.IsSys P) :
    D.inv (P ∘ e) = ((Equiv.Perm.sign e : ℤ) : ℂ_[p]) • D.inv P := by
  have k : e⁻¹.permMatrix (X → ℂ_[p]) *ᵥ (P ∘ e) = P := by rw [Matrix.permMatrix_mulVec]; ext; simp
  rw [inv_eq_mul_det (P := P ∘ e) (A := e⁻¹.permMatrix _) (fun i => hP.1 _) (fun i j => by
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; split_ifs <;> simp) (by rwa [k]), k,
    Matrix.det_permutation, Equiv.Perm.sign_inv]
  exact mul_const _ _

variable (D) in
theorem exists_inv_close (h0 : 0 < ρ) (h1 : ρ < 1) (hε : 0 < ε) (a : Pole p ι) : ∃ δ > 0, ∀ P, D.IsSys P →
    (∀ i x, D.rad x ≤ ρ → ‖P i x - D.pows a.e i x‖ ≤ δ) → ‖D.inv P - .single a‖ ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (Symb.norm_p (p := p))
  let t i : D.int := D.var _ i (a.e i)
  let I : Ideal D.int := .span (insert ((p : D.int) ^ N) (Set.range fun i => t i ^ 2))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Symb.defIdeal_le (I := I) (a := a.e)
    ⟨N, Ideal.subset_span (.inl rfl)⟩ fun i => ⟨2, Ideal.subset_span (.inr ⟨i, rfl⟩)⟩)
    (Submodule.fg_span ((Set.finite_range _).insert _))
  obtain ⟨δ, hδ, H⟩ := Ser.exists_mem_pow (D := D) (R := padicComplexIntegers₄ p) h0 h1 n
  refine ⟨δ, hδ, fun P hP h => ?_⟩
  have this (i) : ∃ (u : D.int) (c : ι → D.int), ⟨P i, hP.1 i⟩ - t i = u * (p : D.int) ^ N + ∑ j, c j * t j ^ 2 := by
    obtain ⟨u, z, hz, e⟩ := Ideal.mem_span_insert.1 (hn (H (⟨P i, hP.1 i⟩ - t i) (h i)))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
    exact ⟨u, c, e⟩
  choose u c e using this
  let A : Matrix ι ι D.int := 1 + .of fun i j => c i j * t j
  have hA (J : Ideal D.int) (hJ : ∀ i, t i ∈ J) : A.det - 1 ∈ J := by
    rw [← Ideal.Quotient.eq, RingHom.map_det, map_add, map_one, map_one, add_eq_left.2, Matrix.det_one]
    exact Matrix.ext fun i j => Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_left _ (hJ j))
  have k1 := Symb.inv_close (A := A.map D.int.subtype) (isSys_pows a) hP (fun i j => (A i j).2) hε fun i x => by
    have : ⟨P i, hP.1 i⟩ - (A *ᵥ t) i = u i * (p : D.int) ^ N := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, ← sub_sub, e]
      simp [Matrix.mulVec, dotProduct, sq, mul_assoc]
    have := congrFun (congrArg D.int.subtype this) x
    rw [map_sub, RingHom.map_mulVec] at this
    exact (congrArg norm this).le.trans (Symb.mul_le (Symb.le_one (u i).2 x) (by simpa using hN.le))
  rw [inv_pows, show (A.map D.int.subtype).det = A.det.1 from (D.int.subtype.map_det A).symm] at k1
  have k2 : ‖Symb.act D (A.det - 1) (.single a)‖ ≤ ε := hA _ (Symb.var_mem_ann a hε.le)
  have hu : IsUnit A.det := IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ <| by
    refine sub_mem_comm_iff.1 (hA (IsLocalRing.maximalIdeal _) fun i hi => ?_)
    refine ((Disc.isUnit_iff _ D.nonempty.some).1 hi).not_lt ((norm_addChar _ _).trans_lt ?_)
    exact Real.rpow_lt_one (norm_nonneg _) (D.lt _ _) (Rat.cast_pos.2 (a.pos i))
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have k3 (β : M p ι) : ‖β‖ ≤ ‖Symb.act D A.det β‖ := by
    have : ‖(Symb.act D v * Symb.act D A.det) β‖ ≤ ‖Symb.act D A.det β‖ := Symb.norm_mul_int v.2 _
    rwa [← map_mul, hv, map_one] at this
  rw [map_sub, map_one] at k2
  rw [norm_sub_rev]
  refine (k3 _).trans (le_of_eq_of_le (congrArg norm ?_) (Symb.ultra k2 k1))
  rw [map_sub]
  exact (sub_add_sub_cancel _ (M.single a) _).symm

end ArtinSoluble.L.Loc.LocalModelAction
