import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Polydisc
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {N : ℕ} {J : Type} [Fintype J] {Ω : Geo p}
open PerfectoidCovers

namespace IsSec
open Disc
variable {ι κ X Y B : Type} [Fintype ι] [Fintype κ] [Nonempty X] [AddCommGroup Y] [NormedCommRing B] [Algebra K B] {D : Disc p ι X} {E : Disc p κ Y}
  {sm : K → Y → Y} {s : (Hol E →ₐ[ℂ_[p]] Ω) → B} {W : Submodule K B} (h : IsSec E sm s W) (add : (E.prod E).IsMor E ⊤ fun y => y.1 + y.2)
  {φ : Hol D →ₐ[ℂ_[p]] Ω} (hφ : .of φ ∈ spec D) {f g : X → Y}
include h hφ
theorem pull_smul {k} (m : E.IsMor E ⊤ (sm k)) (hf : D.IsMor E ⊤ f) : s (φ.comp (Hol.pull D E fun x => sm k (f x))) = k • s (φ.comp (Hol.pull D E f)) := by
  rw [← PerfectoidCovers.pull_comp hf m]; exact h.smul (φ.comp _) (PerfectoidCovers.comp_mem (Hol.mapsTo_pull hf) hφ) k
include add
theorem pull_add (hf : D.IsMor E ⊤ f) (hg : D.IsMor E ⊤ g) :
    s (φ.comp (Hol.pull D E fun x => f x + g x)) = s (φ.comp (Hol.pull D E f)) + s (φ.comp (Hol.pull D E g)) := by
  have m := hf.prod hg
  simpa only [AlgHom.comp_assoc, PerfectoidCovers.pull_comp m add, PerfectoidCovers.pull_comp m isMor_fst, PerfectoidCovers.pull_comp m isMor_snd] using h.add (φ.comp _) (PerfectoidCovers.comp_mem (Hol.mapsTo_pull m) hφ)
theorem pull_sum {I : Type} (t : Finset I) {f : I → X → Y} (hf : ∀ i, D.IsMor E ⊤ (f i)) :
    s (φ.comp (Hol.pull D E fun x => ∑ i ∈ t, f i x)) = ∑ i ∈ t, s (φ.comp (Hol.pull D E (f i))) := by
  refine And.right (a := D.IsMor E ⊤ fun x => ∑ i ∈ t, f i x) ?_
  induction t using Finset.cons_induction with
  | empty => exact ⟨mor_const 0, by simpa using h.pull_add add hφ (mor_const 0) (mor_const 0)⟩
  | cons i t _ ih => simp only [Finset.sum_cons]; exact ⟨add.comp ((hf i).prod ih.1), by rw [h.pull_add add hφ (hf i) ih.1, ih.2]⟩
omit hφ in
theorem eq_zero_iff (zero : E.rad 0 = 0) {φ : Hol E →ₐ[ℂ_[p]] Ω} (hφ : .of φ ∈ spec E) : s φ = 0 ↔ ∀ i, φ (Hol.coord E i 1) = 0 := by
  have z : s (φ.comp (Hol.pull E E fun _ => 0)) = 0 := by simpa using h.pull_add add hφ (mor_const 0) (mor_const 0)
  have e : Hol.pull E E (fun _ => 0) = (Algebra.ofId _ _).comp (Hol.ev E 0) := by ext; simp [Hol.ev_pull (mor_const _)]
  rw [← point_eq_origin zero hφ, ← z, h.bij.injOn.eq_iff hφ (PerfectoidCovers.comp_mem (Hol.mapsTo_pull (mor_const 0)) hφ), e, ← AlgHom.comp_assoc, Algebra.comp_ofId]
end IsSec

namespace FarguesFontaineRing
variable (𝔅 : FarguesFontaineRing Λ)
instance FarguesFontaineCovers.isDomain : IsDomain (𝔅.B Ω) := haveI := NormOneClass.nontrivial (G := 𝔅.B Ω); NoZeroDivisors.to_isDomain _

section
variable {φ φ' : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω} (hφ : .of φ ∈ spec (MatrixDisc F N))
include hφ
theorem mat_mem (i j) : 𝔅.mat φ i j ∈ 𝔅.W Ω ^ F.a := (𝔅.isSec_ent Ω).bij.mapsTo (PerfectoidCovers.comp_mem (mapsTo_entry i j) hφ)
theorem det_mem : (𝔅.mat φ).det ∈ 𝔅.W Ω ^ Fintype.card (LegIndex F N) := by
  rw [Matrix.det_apply]
  refine sum_mem fun w _ => zsmul_mem ?_ _
  simpa using SetLike.prod_mem_graded (fun n : ℕ => 𝔅.W Ω ^ n) (F := .univ) (fun _ => F.a) _ fun i _ => 𝔅.mat_mem hφ (w i) i
theorem mat_inj (hφ' : .of φ' ∈ spec (MatrixDisc F N)) (e : 𝔅.mat φ = 𝔅.mat φ') : φ = φ' := point_ext hφ hφ' fun ⟨b, i, j⟩ a => by
  rw [← entry_coord]
  exact DFunLike.congr_fun ((𝔅.isSec_ent Ω).bij.injOn (x₁ := φ.comp _) (x₂ := φ'.comp _) (PerfectoidCovers.comp_mem (mapsTo_entry i j) hφ) (PerfectoidCovers.comp_mem (mapsTo_entry i j) hφ') (congrFun₂ e i j)) _
theorem mat_eq_zero {i j} : 𝔅.mat φ i j = 0 ↔ ∀ b, φ (Hol.coord _ (b, i, j) 1) = 0 :=
  ((𝔅.isSec_ent Ω).eq_zero_iff isMor_add_disc disc_rad_zero (PerfectoidCovers.comp_mem (mapsTo_entry i j) hφ)).trans (by simp)
theorem of_mem_tri : .of φ ∈ Tri F N ↔ (𝔅.mat φ).BlockTriangular id :=
  ⟨fun h i j lt => (𝔅.mat_eq_zero hφ).2 fun b => norm_eq_zero.1 (h (b, i, j) lt), fun h i lt => norm_eq_zero.2 ((𝔅.mat_eq_zero hφ).1 (h lt) i.1)⟩
theorem l_mat (σ i j) : Λ.c σ • 𝔅.l Ω σ (𝔅.mat φ i j) = φ (lY F N σ i j) := 𝔅.l_ent σ _ (PerfectoidCovers.comp_mem (mapsTo_entry i j) hφ)
theorem l_det (σ) : Λ.c σ ^ N • 𝔅.l Ω σ (𝔅.mat φ).det = φ (lY F N σ).det := by
  rw [φ.map_det, ← show Λ.c σ • (𝔅.l Ω σ).mapMatrix (𝔅.mat φ) = φ.mapMatrix (lY F N σ) from Matrix.ext (𝔅.l_mat hφ σ),
    Matrix.det_smul_of_tower, Fintype.card_fin, RingHom.map_det]
theorem of_mem_invertibleLocus : .of φ ∈ InvertibleLocus F N ↔ ∀ σ, 𝔅.l Ω σ (𝔅.mat φ).det ≠ 0 := by simp [InvertibleLocus, hφ, ← 𝔅.l_det hφ, Λ.c_ne]
theorem mat_comp_actY (g h : GL (Fin N) K) : 𝔅.mat (φ.comp (twoSidedMulPullback F g h)) = g.1.map (algebraMap K _) * 𝔅.mat φ * h.1.map (algebraMap K _) := by
  ext i j
  have S := 𝔅.isSec_ent Ω
  have := S.pull_sum isMor_add_disc hφ .univ fun e : Fin N × Fin N =>
    (mor_lin (.of fun b b' => F.repr (g i e.1 * h e.2 j * F.b b') b)).comp (mor_entry e.1 e.2)
  refine Eq.trans ?_ (this.trans ?_)
  · refine congrArg (fun f => 𝔅.ent (φ.comp f)) ((PerfectoidCovers.pull_comp (mor_lin _) (mor_entry i j)).trans (congrArg _ (funext₂ fun x b => ?_)))
    simp only [Curve.lin, Finset.sum_apply, Function.comp_apply, Matrix.of_apply, Model.mulMat]
    rw [Fintype.sum_prod_type_right]; simp only [mul_right_comm _ (F.b _)]
  · simp only [Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => (S.pull_smul hφ (k := g i r * h c j) (mor_lin _) (mor_entry r c)).trans ?_
    rw [Algebra.smul_def, map_mul, mul_right_comm]; rfl
theorem det_mat_comp_actY (g h : GL (Fin N) K) : (𝔅.mat (φ.comp (twoSidedMulPullback F g h))).det = (g.det * h.det).1 • (𝔅.mat φ).det := by
  simp only [𝔅.mat_comp_actY hφ, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [mul_right_comm, ← map_mul, Algebra.smul_def]; rfl
end
theorem exists_mat (x : Matrix (Fin N) (Fin N) (𝔅.B Ω)) (h : ∀ i j, x i j ∈ 𝔅.W Ω ^ F.a) :
    ∃ φ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω, .of φ ∈ spec _ ∧ 𝔅.mat φ = x := by
  choose ψ m e using fun i j => (𝔅.isSec_ent Ω).bij.surjOn (h i j)
  obtain ⟨φ, ⟨hφ, H⟩, -⟩ := existsUnique_point (MatrixDisc F N) (fun i => PerfectoidCovers.chr (ψ i.2.1 i.2.2) i.1) fun i => coord_lt_one (m _ _) _
  exact ⟨φ, hφ, Matrix.ext fun i j => (congrArg 𝔅.ent (point_ext (PerfectoidCovers.comp_mem (mapsTo_entry i j) hφ) (m i j) fun b a => by
    rw [AlgHom.comp_apply, entry_coord, H]; rfl)).trans (e i j)⟩

section
variable {φ φ' : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] Ω} (hφ : .of φ ∈ spec (LegDisc Λ J))
include hφ
theorem legs_mem (j) : 𝔅.legs φ j ∈ 𝔅.W Ω := (𝔅.isSec_one Ω).bij.mapsTo (PerfectoidCovers.comp_mem (mapsTo_legAt j) hφ)
theorem legs_inj (hφ' : .of φ' ∈ spec (LegDisc Λ J)) (e : 𝔅.legs φ = 𝔅.legs φ') : φ = φ' := point_ext hφ hφ' fun j a => by
  rw [← legAt_coord]
  exact DFunLike.congr_fun ((𝔅.isSec_one Ω).bij.injOn (x₁ := φ.comp _) (x₂ := φ'.comp _) (PerfectoidCovers.comp_mem (mapsTo_legAt j) hφ) (PerfectoidCovers.comp_mem (mapsTo_legAt j) hφ') (congrFun e j)) _
theorem l_legs (σ j) : 𝔅.l Ω σ (𝔅.legs φ j) = φ (legAt Λ j (lE Λ σ)) := 𝔅.l_one σ _ (PerfectoidCovers.comp_mem (mapsTo_legAt j) hφ)
theorem legs_comp_actP (u : J → Kˣ) (w j) : 𝔅.legs (φ.comp (monomialPullback Λ u w)) j = (u j : K) • 𝔅.legs φ (w j) := by
  rw [legs, AlgHom.comp_assoc, actP_comp_legAt]; exact (𝔅.isSec_one Ω).smul (φ.comp _) (PerfectoidCovers.comp_mem (mapsTo_legAt (w j)) hφ) _
theorem gap_eq_zero {i j} {k : K} : φ (gap Λ i j k) = 0 ↔ 𝔅.legs φ i = k • 𝔅.legs φ j := by
  have S := 𝔅.isSec_one Ω
  have add := Λ.B1.add_mor.mono le_top
  have e := S.pull_add add hφ (mor_gap i j k) (mor_smul k (mor_legAt j))
  simp only [sub_add_cancel, S.pull_smul hφ (k := k) (mor_smul k Disc.isMor_id) (mor_legAt j)] at e
  simp only [legs, legAt]
  rw [e, add_eq_right, S.eq_zero_iff add Λ.B1.rad_zero (PerfectoidCovers.comp_mem (Hol.mapsTo_pull (mor_gap i j k)) hφ), Fin.forall_fin_one]
  refine Eq.congr_left (congrArg φ ?_)
  ext; simp [Hol.ev_pull (mor_gap i j k)]
theorem of_mem_legged : .of φ ∈ NonzeroLegsLocus Λ J ↔ ∀ j, 𝔅.legs φ j ≠ 0 :=
  (and_iff_right hφ).trans (forall_congr' fun j => not_congr (by rw [← gap_zero j j, Pt.of_apply, norm_eq_zero, 𝔅.gap_eq_zero hφ, zero_smul]))
theorem of_mem_apart : .of φ ∈ Apart Λ J ↔ (∀ j, 𝔅.legs φ j ≠ 0) ∧ ∀ i j, i ≠ j → ∀ u : Kˣ, 𝔅.legs φ i ≠ (u : K) • 𝔅.legs φ j :=
  and_congr (𝔅.of_mem_legged hφ) (by simp only [Pt.of_apply, ne_eq, norm_eq_zero, 𝔅.gap_eq_zero hφ])
end
theorem exists_legs (y : J → 𝔅.B Ω) (h : ∀ j, y j ∈ 𝔅.W Ω) : ∃ φ : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] Ω, .of φ ∈ spec _ ∧ 𝔅.legs φ = y := by
  choose ψ m e using fun j => (𝔅.isSec_one Ω).bij.surjOn (h j)
  obtain ⟨φ, ⟨hφ, H⟩, -⟩ := existsUnique_point (LegDisc Λ J) (fun j => PerfectoidCovers.chr (ψ j) 0) fun j => coord_lt_one (m _) _
  exact ⟨φ, hφ, funext fun j => (congrArg 𝔅.one (point_ext (PerfectoidCovers.comp_mem (mapsTo_legAt j) hφ) (m j) (Fin.forall_fin_one.2 fun a => by
    rw [AlgHom.comp_apply, legAt_coord, H]; rfl))).trans (e j)⟩

theorem leg_dvd_prod {I : Type} {y : 𝔅.B Ω} (hy : y ∈ 𝔅.W Ω) (y0 : y ≠ 0) {s : Finset I} {c : I → 𝔅.B Ω} (h : y ∣ ∏ i ∈ s, c i) :
    ∃ i ∈ s, ∀ n, c i ∈ 𝔅.W Ω ^ (n + 1) → ∃ r ∈ 𝔅.W Ω ^ n, c i = y * r := by
  have pos := norm_pos_iff.2 y0
  obtain ⟨M, H⟩ := 𝔅.eval (max ‖y‖ ‖y‖⁻¹) (lt_max_of_lt_left pos)
  obtain ⟨θ, z, H⟩ := H Ω y hy (inv_le_of_inv_le₀ pos (le_max_right _ _)) (le_max_left _ _)
  have := map_dvd θ h
  rw [z, zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at this
  exact this.imp fun i e => ⟨e.1, fun n m => by simpa only [e.2, mul_zero, norm_le_zero_iff, sub_eq_zero] using (H n).2.1 _ m⟩

theorem legs_unique {y y' : J → 𝔅.B Ω} (hy : ∀ j, y j ∈ 𝔅.W Ω) (hy' : ∀ j, y' j ∈ 𝔅.W Ω) (y0 : ∀ j, y j ≠ 0) (h : ∏ j, y' j ∣ ∏ j, y j) :
    ∃ (u : J → Kˣ) (w : Equiv.Perm J), ∀ j, y' j = (u j : K) • y (w j) := by
  classical
  have y0' (j) := Finset.prod_ne_zero_iff.1 (ne_zero_of_dvd_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => y0 j) h) j (Finset.mem_univ _)
  suffices ∀ (s : Finset J) (w : Equiv.Perm J), ∏ j ∈ s, y' j ∣ ∏ j ∈ s, y (w j) → (∀ j ∉ s, ∃ u : Kˣ, y' j = (u : K) • y (w j)) →
    ∃ (u : J → Kˣ) (w : Equiv.Perm J), ∀ j, y' j = (u j : K) • y (w j) from this .univ 1 h (by simp)
  intro s
  induction s using Finset.induction with
  | empty => intro w _ H; choose u hu using fun j => H j (by simp); exact ⟨u, w, hu⟩
  | insert a s ha ih =>
    intro w d H
    obtain ⟨b, hb, e⟩ := 𝔅.leg_dvd_prod (hy' a) (y0' a) ((Finset.dvd_prod_of_mem y' (Finset.mem_insert_self a s)).trans d)
    obtain ⟨r, hr, e⟩ := e 0 (by simpa using hy _)
    obtain ⟨k, rfl⟩ := Submodule.mem_one.1 (pow_zero (𝔅.W Ω) ▸ hr)
    have fix (j) (hj : j ∉ insert a s) : Equiv.swap a b j = j := Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at hj) (by rintro rfl; exact hj hb)
    rw [← Equiv.Perm.prod_comp (.swap a b) _ (fun j => y (w j)) fun j => not_imp_comm.1 (fix j), Finset.prod_insert ha, Finset.prod_insert ha,
      Equiv.swap_apply_left, e, mul_assoc, mul_dvd_mul_iff_left (y0' a)] at d
    have k0 : k ≠ 0 := fun z => y0 (w b) (by simp [e, z])
    refine ih (w * .swap a b) ((k0.isUnit.map _).dvd_mul_left.1 d) fun j hj => ?_
    by_cases ja : j = a
    · exact ⟨.mk0 k⁻¹ (inv_ne_zero k0), by rw [ja, Equiv.Perm.mul_apply, Equiv.swap_apply_left, e, mul_comm, ← Algebra.smul_def, Units.val_mk0, inv_smul_smul₀ k0]⟩
    · have : j ∉ insert a s := by simp [ja, hj]
      rw [Equiv.Perm.mul_apply, fix j this]; exact H j this

theorem exists_factor [Nonempty J] {c : 𝔅.B Ω} (hc : c ∈ 𝔅.W Ω ^ Fintype.card J) :
    ∃ y : J → 𝔅.B Ω, (∀ j, y j ∈ 𝔅.W Ω ∧ ‖y j‖ ≤ max ‖c‖ p) ∧ ∏ j, y j = c := by
  classical
  by_cases c0 : c = 0
  · exact ⟨0, by simp, by simp [c0]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := J))
  suffices ∃ y : Fin (n + 1) → 𝔅.B Ω, (∀ j, y j ∈ 𝔅.W Ω ∧ ‖y j‖ ≤ max ‖c‖ p) ∧ ∏ j, y j = c from
    have ⟨y, a, b⟩ := this; ⟨fun j => y (Fintype.equivFinOfCardEq hn j), fun _ => a _, (Equiv.prod_comp _ y).trans b⟩
  obtain ⟨y, m, e⟩ := 𝔅.factor Ω n c (hn ▸ hc)
  have p1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have np : ‖(p : K)⁻¹‖ = p := by rw [norm_inv, LF.norm_p p K, inv_inv]
  choose k k0 lt ge _ using fun j : Fin n => CompatibilityTheory.rescale_to_shell (p1.trans_eq np.symm) (one_pos.trans p1)
    (Finset.prod_ne_zero_iff.1 (e.trans_ne c0) j.succ (Finset.mem_univ _))
  rw [np, div_self (one_pos.trans p1).ne'] at ge
  have E : ((∏ j, k j)⁻¹ • y 0) * ∏ j, k j • y j.succ = c := by
    rw [Finset.prod_smul, smul_mul_smul_comm, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => k0 j), one_smul, ← e, Fin.prod_univ_succ]
  refine ⟨Fin.cons _ _, Fin.cases ⟨Submodule.smul_mem _ _ (m _), le_max_of_le_left ?_⟩ fun j => ⟨?_, le_max_of_le_right ?_⟩, (Fin.prod_cons _ _).trans E⟩
  · rw [← E, norm_mul, norm_prod]; exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun j _ => ge j)
  exacts [Submodule.smul_mem _ _ (m _), (lt j).le]

variable {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)} {s t : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → 𝔅.B Ω}
variable (Z s) in
def IsPoly : Prop := ∃ P : MvPolynomial ({y : Hol Λ.B1.D →ₐ[ℂ_[p]] R // Set.MapsTo (Pt.comap y) Z (spec _)} ⊕
    {x : Hol (EntryDisc F) →ₐ[ℂ_[p]] R // Set.MapsTo (Pt.comap x) Z (spec _)}) K,
  ∀ Ω φ, s Ω φ = MvPolynomial.aeval (Sum.elim (fun y => 𝔅.one (φ.comp y.1)) fun x => 𝔅.ent (φ.comp x.1)) P
variable (s) in
def nrm (z : Pt p R) : ℝ := ‖s _ z.exists_geo.choose_spec.choose‖

theorem isPoly_const (k : K) : 𝔅.IsPoly Z fun _ _ => algebraMap K _ k := ⟨.C k, fun _ _ => (MvPolynomial.aeval_C _ _).symm⟩
theorem isPoly_one {y : Hol Λ.B1.D →ₐ[ℂ_[p]] R} (h : Set.MapsTo (Pt.comap y) Z (spec _)) : 𝔅.IsPoly Z fun _ φ => 𝔅.one (φ.comp y) :=
  ⟨.X (.inl ⟨y, h⟩), fun _ _ => by rw [MvPolynomial.aeval_X]; rfl⟩
theorem isPoly_ent {x : Hol (EntryDisc F) →ₐ[ℂ_[p]] R} (h : Set.MapsTo (Pt.comap x) Z (spec _)) : 𝔅.IsPoly Z fun _ φ => 𝔅.ent (φ.comp x) :=
  ⟨.X (.inr ⟨x, h⟩), fun _ _ => by rw [MvPolynomial.aeval_X]; rfl⟩
theorem isPoly_legs {f : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] R} (h : Set.MapsTo (Pt.comap f) Z (spec _)) (j) : 𝔅.IsPoly Z fun _ φ => 𝔅.legs (φ.comp f) j :=
  𝔅.isPoly_one (y := f.comp (legAt Λ j)) fun _ hz => mapsTo_legAt j (h hz)
theorem isPoly_mat {f : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] R} (h : Set.MapsTo (Pt.comap f) Z (spec _)) (i j) : 𝔅.IsPoly Z fun _ φ => 𝔅.mat (φ.comp f) i j :=
  𝔅.isPoly_ent (x := f.comp (entry F i j)) fun _ hz => mapsTo_entry i j (h hz)

namespace IsPoly
variable {𝔅}
theorem add : 𝔅.IsPoly Z s → 𝔅.IsPoly Z t → 𝔅.IsPoly Z fun Ω φ => s Ω φ + t Ω φ := fun ⟨P, h⟩ ⟨Q, k⟩ => ⟨P + Q, fun _ _ => by rw [map_add, ← h, ← k]⟩
theorem sub : 𝔅.IsPoly Z s → 𝔅.IsPoly Z t → 𝔅.IsPoly Z fun Ω φ => s Ω φ - t Ω φ := fun ⟨P, h⟩ ⟨Q, k⟩ => ⟨P - Q, fun _ _ => by rw [map_sub, ← h, ← k]⟩
theorem mul : 𝔅.IsPoly Z s → 𝔅.IsPoly Z t → 𝔅.IsPoly Z fun Ω φ => s Ω φ * t Ω φ := fun ⟨P, h⟩ ⟨Q, k⟩ => ⟨P * Q, fun _ _ => by rw [map_mul, ← h, ← k]⟩
theorem smul (h : 𝔅.IsPoly Z s) (k : K) : 𝔅.IsPoly Z fun Ω φ => k • s Ω φ := by simpa only [Algebra.smul_def] using (𝔅.isPoly_const k).mul h
theorem sum {I : Type} (T : Finset I) {s : I → _} (h : ∀ i, 𝔅.IsPoly Z (s i)) : 𝔅.IsPoly Z fun Ω φ => ∑ i ∈ T, s i Ω φ := by
  choose P h using h; exact ⟨∑ i ∈ T, P i, fun _ _ => by simp only [map_sum, h]⟩
theorem prod {I : Type} (T : Finset I) {s : I → _} (h : ∀ i, 𝔅.IsPoly Z (s i)) : 𝔅.IsPoly Z fun Ω φ => ∏ i ∈ T, s i Ω φ := by
  choose P h using h; exact ⟨∏ i ∈ T, P i, fun _ _ => by simp only [map_prod, h]⟩
theorem det [DecidableEq J] {s : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → Matrix J J (𝔅.B Ω)} (h : ∀ i j, 𝔅.IsPoly Z fun Ω φ => s Ω φ i j) :
    𝔅.IsPoly Z fun Ω φ => (s Ω φ).det := by
  choose P h using h; exact ⟨(Matrix.of P).det, fun Ω φ => by rw [AlgHom.map_det]; exact congrArg _ (Matrix.ext fun i j => h i j Ω φ)⟩
theorem nrm_spec (h : 𝔅.IsPoly Z s) : ContinuousOn (𝔅.nrm s) Z ∧ ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ Z → ‖s Ω φ‖ = 𝔅.nrm s (.of φ) := by
  obtain ⟨P, h⟩ := h
  obtain ⟨n, c, e⟩ := 𝔅.cont R _ _ Subtype.val Subtype.val P Z Subtype.prop Subtype.prop
  simp only [← h] at e
  have E (z) (hz : z ∈ Z) : 𝔅.nrm s z = n z :=
    have k := z.exists_geo.choose_spec.choose_spec
    (e _ _ (Set.mem_of_eq_of_mem k hz)).symm.trans (congrArg n k)
  exact ⟨c.congr E, fun Ω φ m => by rw [E _ m, e _ _ m]⟩
theorem continuousOn (h : 𝔅.IsPoly Z s) : ContinuousOn (𝔅.nrm s) Z := h.nrm_spec.1
theorem nrm_of (h : 𝔅.IsPoly Z s) {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) : 𝔅.nrm s (.of φ) = ‖s Ω φ‖ := (h.nrm_spec.2 Ω φ m).symm
theorem forall_iff (h : 𝔅.IsPoly Z s) (k : 𝔅.IsPoly Z t) {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) :
    (∀ (Ω' : Geo p) (φ' : R →ₐ[ℂ_[p]] Ω'), Pt.of φ' = .of φ → s Ω' φ' = t Ω' φ') ↔ s Ω φ = t Ω φ := ⟨fun H => H _ _ rfl, fun H Ω' φ' e => by
  rw [← norm_sub_eq_zero_iff] at H ⊢
  rwa [← (h.sub k).nrm_of (e ▸ m), e, (h.sub k).nrm_of m]⟩
end IsPoly
end FarguesFontaineRing
end ArtinSoluble.L.BerkovichSpaces
