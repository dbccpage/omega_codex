import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.BlockDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.ScalarExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.DimensionCount
open Filter Topology
namespace ArtinSoluble.L.Crys
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

variable (ρ) in
structure Induct (B : S.Blocks) (Q : Lift p A ν → Matrix ν ν A → Ideal A → Prop) : Prop where
  rep : S.IsRep ρ
  laws : B.Laws
  special : ∀ i ∈ S.up, ∃ χ, S.Special i χ
  out : ∀ {L π I}, Q L π I → L.Adapted S ∧ (∀ i ∉ S.up, π i = 0) ∧ ∀ (g : S.H S.v) i j, (π * ρ g - L.U g * π) i j ∈ I
  start : ∀ L, L.Adapted S → Q L (.diagonal (S.up.indicator 1)) (RingHom.ker (IsJet.r (C := C) (A := A)))
  congr : ∀ {L L' : Lift p A ν} {π π' I}, Q L π I → L'.Adapted S → L'.l = L.l → (∀ (g : S.H S.v) i j, L'.U g i j - L.U g i j ∈ I) →
    (∀ i j, L'.X i j - L.X i j ∈ I.map (algebraMap A (Blk.Per p A))) → (∀ i j, π' i j - π i j ∈ I) → (∀ i ∉ S.up, π' i = 0) → Q L' π' I
  obstruction : ∀ {L} (T : Stage C A ν), Q L T.π T.I → ∀ i χ, S.Special i χ → ∀ j,
    letI x (g : S.H S.v) := T.μ ((T.π * ρ g - L.U g * T.π) i j)
    S.IsExt i j x ∧ (j = i ∨ j ∉ S.up → ∀ k ∈ S.Z₀ (S.v, j) χ, ∃ e, S.Lifts i x χ k e) ∧
      ∀ (P : BallNeighbourhood χ) w, P.Sec (B.hi (S.v, j)) w → ∃ e, S.Lifts i x χ (red C (w χ)) e
  next : ∀ {L} (T : Stage C A ν), Q L T.π T.I → (∀ (g : S.H S.v) i j, T.μ ((T.π * ρ g - L.U g * T.π) i j) = 0) →
    ∀ J : Ideal A, (∀ x ∈ T.I, T.μ x = 0 → x ∈ J) → Q L T.π J

open CrystallineLifts Matrix
open PadicHodge (Qp)

theorem Induct.quotient {B Q} (h : Induct (S := S) ρ B Q) {A₀ D : Type} [CommRing A₀] [Algebra (Qp p) A₀] [Module.Finite (Qp p) A₀] [R : Aug (Qp p) A₀]
    [CommRing D] [Algebra (Qp p) D] {f : A₀ →ₐ[Qp p] A} (bc : IsBaseChange C f.toLinearMap) (hr : ∀ a, IsJet.r (C := C) (f a) = algebraMap _ C (R.r a))
    {F : Fund (Qp p) D (S.H S.v) ν} (he : (fund F.χ).ExponentialImage = F.ExponentialImage) (c : ∀ j, Column f F j (S.gap (S.v, j))) {ρ₀ : S.H S.v → Matrix ν ν A₀} (rep : F.Rep ρ₀)
    (hρ : ∀ g : S.H S.v, ρ g = f.mapMatrix (ρ₀ g)) {ψ : S.H S.v → ν → A₀} (hψ : ∀ g j, f (ψ g j) = S.ψ (S.v, j) g) (r : ∀ g j, R.r (ψ g j) = F.χ j g)
    (cr : F.Const (diagonal <| ψ ·)) (alg : ∀ U, F.Rep U → Algebraic p C {a | ∃ g i j, f (U g i j) = a}) :
    ∃ U Y T, F.IsAdaptedLift S.up U Y ψ ∧ R.r.mapMatrix T = 1 ∧ ∀ g, Fund.df S.up U ρ₀ T g = 0 := by
  have hχ (j g) : S.ψ₀ (S.v, j) g = algebraMap (Qp p) C (F.χ j g) := by rw [Site.ψ₀, ← hψ, hr, r]
  have ad {U Y} (a : F.IsAdaptedLift S.up U Y ψ) := a.adapted hr c (a.iso.const cr).rep hψ r (alg _ (a.iso.const cr).rep)
  obtain ⟨π, hπ⟩ : ∃ π : Matrix ν ν A₀ → Matrix ν ν A, ∀ T, π T = f.mapMatrix (pr A₀ S.up * T) := ⟨_, fun _ => rfl⟩
  have d (U Y T) (g : S.H S.v) (i j) : (π T * ρ g - (toLift c U Y).U g * π T) i j = f (Fund.df S.up U ρ₀ T g i j) := by
    rw [hπ, hρ, toLift_U, ← map_mul, ← map_mul, ← map_sub]; rfl
  choose φ hφ using exists_form bc
  let st (T) {I J μ ϑ} (k : Cut (k := Qp p) (A := A₀) I J μ ϑ) : Stage C A ν :=
    ⟨π T, I.map f, φ μ, fun _ m => (k.map bc hr (hφ μ) m).1, f ϑ, Ideal.mem_map_of_mem _ k.mem, by rw [hφ, k.one, map_one]⟩
  suffices ∃ U Y T, F.IsAdaptedLift S.up U Y ψ ∧ R.r.mapMatrix T = 1 ∧ Q (toLift c U Y) (π T) (.map f ⊥) by
    obtain ⟨U, Y, T, a, t, q⟩ := this
    rw [Ideal.map_bot] at q
    exact ⟨U, Y, T, a, t, fun g => Matrix.ext fun i j => (map_eq_zero_iff f (injective bc)).1 ((d ..).symm.trans ((h.out q).2.2 g i j))⟩
  refine Fund.exists_quotient rep cr (fun U Y T I => Q (toLift c U Y) (π T) (I.map f)) ?_ (fun U Y T I q ϑ m u y t a => ?_) (fun i hi j => ?_)
    fun U Y T I J μ ϑ q k z => h.next (st T k) q (by simp only [st, d, hφ, z, map_zero, implies_true]) _ fun _ m => (k.map bc hr (hφ μ) m).2
  · convert h.start _ (ad Fund.ad_one) using 1
    · ext i j; by_cases m : i ∈ S.up <;> simp [hπ, pr, diagonal_apply, m]
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a z => by simpa [hr] using z) fun a z => ?_
    suffices a - IsJet.r (C := C) a • 1 ∈ (RingHom.ker R.r).map f by simpa [RingHom.mem_ker.1 z]
    clear z
    induction a using bc.inductionOn with
    | add a b u v => rw [map_add, add_smul, add_sub_add_comm]; exact add_mem u v
    | smul c a u => simpa [smul_sub, mul_smul] using Submodule.smul_of_tower_mem _ c u
    | tmul a => simpa [hr] using Ideal.mem_map_of_mem f (I := RingHom.ker R.r) (x := a - R.r a • 1) (by simp)
  · have m := Ideal.mem_map_of_mem f m
    refine h.congr q (ad a) rfl (fun g i j => by simpa [toLift_U] using Ideal.mul_mem_right _ _ m) (fun i j => ?_)
      (fun i j => by simpa [hπ, mul_add] using Ideal.mul_mem_right _ _ m) fun i m => by ext; simp [hπ, pr, m]
    change (c j).Ψ (Y i j + ϑ • y i j) - (c j).Ψ (Y i j) ∈ _
    rw [map_add, add_sub_cancel_left, (c j).smul, Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ m)
  obtain ⟨ξ, sp⟩ := h.special i hi
  obtain ⟨n, k, hk, le⟩ := seed_ann hχ h.laws sp j
  refine ⟨_, fun U Y T I J μ ϑ q K => ?_, he ▸ le⟩
  have o := h.obstruction (st T K) q i ξ sp j
  simp only [st, d, hφ] at o
  refine ⟨(algebraMap_isometry (Qp p) C).isEmbedding.continuous_iff.2 o.1.cont,
    fun a b => (algebraMap (Qp p) C).injective (by simpa only [hχ, map_add, map_mul] using o.1.mul a b), fun l => ?_⟩
  simp only [← hχ]
  obtain ⟨a, b⟩ | ⟨P, w, a, b⟩ := hk l
  · exact (o.2.1 a _ b).imp fun _ e => ⟨e.cont, e.mul⟩
  · rw [b]; exact (o.2.2 P w a).imp fun _ e => ⟨e.cont, e.mul⟩

set_option linter.unusedVariables false in
theorem Induct.isCrys {B Q} (h : Induct (S := S) ρ B Q) {A₀ : Type} [CommRing A₀] [Algebra (PadicAlgCl p) A₀]
    [Module.Finite (PadicAlgCl p) A₀] (f : A₀ →ₐ[PadicAlgCl p] A) (bc : IsBaseChange C f.toLinearMap) {ρ₀ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A₀}
    (hρ : ∀ g : S.H S.v, ρ g = (ρ₀ g).map f) (alg : Algebraic p C {a | ∃ (g : S.H S.v) (i j : ν), ρ g i j = a})
    (hψ : ∀ j g, (S.ψ (S.v, j) g : A) ∈ f.range) (det : ∀ g : S.H S.v, HasDeg g.1 0 → ∃ c, (ρ g).det = algebraMap C A c) :
    P.IsCrys (S.K S.v).fixingSubgroup (P.ofMatrix ρ₀) := by
  obtain ⟨R, hr⟩ := exists_aug bc
  obtain ⟨ψ, hψ⟩ : ∃ ψ : S.H S.v → ν → A₀, ∀ g j, f (ψ g j) = S.ψ (S.v, j) g := ⟨_, fun g j => (hψ j g).choose_spec⟩
  have cont {d : S.H S.v → A₀} (c : Continuous (f <| d ·)) (μ : A₀ →ₗ[Qp p] Qp p) : Continuous (μ <| d ·) := (exists_form bc μ).elim fun φ e =>
    (algebraMap_isometry (Qp p) C).isEmbedding.continuous_iff.2 (((S.continuous_linear φ).comp c).congr fun _ => e _)
  have const {a c} (e : f a = algebraMap C A c) : a = R.r a • 1 := injective bc <| by
    rw [map_smul, map_one, ← algebraMap_smul C, ← hr, e]; simp [Algebra.smul_def]
  have cψ (j) := cont (d := (ψ · j)) (by simp only [hψ]; exact Units.continuous_val.comp (S.ψ (S.v, j)).continuous)
  have mψ (j a b) : ψ (a * b) j = ψ a j * ψ b j := injective bc (by simp [hψ])
  obtain ⟨χ, r⟩ : ∃ χ : ν → S.H S.v →ₜ* (Qp p)ˣ, ∀ g j, R.r (ψ g j) = χ j g :=
    let u (j : ν) := MonoidHom.toHomUnits (R.r.toMonoidHom.comp ⟨⟨(ψ · j), injective bc (by simp [hψ])⟩, mψ j⟩)
    ⟨fun j => ⟨u j, Continuous.of_coeHom_comp (f := u j) (cψ j R.r.toLinearMap)⟩, fun _ _ => rfl⟩
  have hχ (j g) : S.ψ₀ (S.v, j) g = algebraMap (Qp p) C (χ j g) := by rw [Site.ψ₀, ← hψ, hr, r]
  have e (g : S.H S.v) (i j) : f (ρ₀ g i j) = ρ g i j := by rw [hρ]; rfl
  have rep : (fund χ).Rep (ρ₀ ·.1) := ⟨fun a b => Matrix.ext fun i j => injective bc (by rw [e, Subgroup.coe_mul, h.rep.mul]; simp only [mul_apply, map_sum, map_mul, e]),
    fun μ i j => cont (by simp only [e]; exact h.rep.cont.matrix_elem i j) μ, fun g => Matrix.ext fun i j => (algebraMap (Qp p) C).injective <|
      (hr _).symm.trans (by rw [e, h.rep.red_eq, hχ, diagonal_apply, apply_ite (algebraMap (Qp p) C), map_zero]; rfl)⟩
  have cr : (fund χ).Const (diagonal <| ψ ·) := Fund.const_diag fun j => exists_triv (r · j) (fun _ => Units.ne_zero _) (mψ j) (cψ j) fun g d => by
    obtain ⟨u, n, e⟩ := exists_artin_eq d
    have := S.crys (S.v, j) u ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 n)
    rw [onUnits_eq _ e, ← hψ] at this; exact (const this).trans (by rw [r]; rfl)
  have c (j) := (exists_column f S.odd (seed_type hχ) j (S.gap (S.v, j)) fun i σ => by
    have := (abs_le.1 (S.wt_le (S.v, i) (side σ))).2; simp only [Site.gap]; omega).some
  obtain ⟨U, Y, T, a, t, z⟩ := h.quotient bc hr (F := fund χ) rfl c rep hρ hψ r cr fun _ h => h.algebraic f
  obtain ⟨u, V, hV, k⟩ := rep.conj t
  refine Fund.Const.isCrys (χ := χ) ?_ (fun j => (seed_type hχ j).crys.period) u fun g => (k g).1
  refine (a.iso.const cr).of_quotient (fun i hi j hj => seed_pos hχ hi hj) hV S.big_unique a.comm
    (fun g => u.mul_right_cancel (by rw [← a.comm, mul_assoc, (k g).1, ← mul_assoc, mul_assoc (U g)]; exact sub_eq_zero.1 (z g))) ?_
  simp only [(k _).2]
  have e (g : S.H S.v) : f (ρ₀ g).det = (ρ g).det := by rw [hρ]; exact f.map_det _
  exact exists_triv rep.det (fun _ => Finset.prod_ne_zero_iff.2 fun _ _ => Units.ne_zero _) (fun a b => by rw [← det_mul, ← rep.mul])
    (cont (by simp only [e]; exact h.rep.cont.matrix_det)) fun g d => (det g d).elim fun _ h => by rw [← rep.det]; exact const ((e g).trans h)

end ArtinSoluble.L.Crys
