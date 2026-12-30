import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.BoundaryTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Basic
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk Matrix
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S G C A Λ n m : Type} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S]

variable (p R) in
def zp : ℤ_[p] →+* R := (algebraMap (Unr p) R).comp ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (Unr p) fun a => Subalgebra.algebraMap_mem _ a)

omit [Coef p R] in
theorem map_padicIntHom₃ {f : R →+* S} (h : IsHom p f) (a) : f (zp p R a) = zp p S a := h.comm _

theorem norm_zp_le_of_dvd {a b : ℤ_[p]} (h : a ∣ b) : ‖zp p R b‖ ≤ ‖zp p R a‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul]; exact (norm_mul_le_of_le le_rfl (Coef.norm_le _)).trans_eq (mul_one _)

theorem eventually_dvd (k : ℕ) : ∀ᶠ a in 𝓝 0, (p : ℤ_[p]) ^ k ∣ a :=
  (tendsto_norm_zero.eventually_le_const (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) _)).mono fun a h =>
    Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow a k).1 h)

variable (p R) in
theorem continuous_padicIntHom : Continuous (zp p R) := continuous_of_tendsto_nhds_zero _ <| Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨k, h⟩ := (Metric.tendsto_nhds.1 (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Coef.norm_p (p := p) (R := R))) ε e).exists
  exact (eventually_dvd k).mono fun a d => (dist_zero_right _).trans_lt ((norm_zp_le_of_dvd d).trans_lt (by simpa using h))

theorem exists_mul {r : K.fixingSubgroup →ₜ* Matrix n n R} {V : K.fixingSubgroup →ₜ* Matrix m m R} {Y : Matrix n m R} (e : ∀ g, r g * Y = Y * V g) :
    ∃ a : IsPeriod (Y.map (algebraMap R _)) (V.comp weilToGalois) (r.comp weilToGalois), ∀ z ∈ cocycles V,
      (fun g => Y *ᵥ z g) ∈ cocycles r ∧ a.mul (ofGal _ z) = ofGal _ fun g => Y *ᵥ z g := by
  refine ⟨fun w i k => ?_, fun z h => ⟨⟨continuous_const.matrix_mulVec h.1, fun _ _ => by simp [h.2, mulVec_add, e]⟩, ?_⟩⟩
  · simp only [map_apply, smul_algebraMap]
    simpa [mul_apply, Algebra.smul_def, mul_comm] using congr(algebraMap R (Per p R) ($(e (weilToGalois w)) i k)).symm
  refine (IsPeriod.mul_cls _ (gal_mem (r := V) (ρ := V.comp weilToGalois) (fun _ => rfl) h)).trans (congrArg (cls _) ?_)
  ext; simp [mulVec, dotProduct]

variable [HasQuad K] [CommGroup G] [TopologicalSpace G] [T2Space G] [IsFiniteZpModule p G] [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] [NormedCommRing A] [Algebra (Unr p) A] [Coef p A] [NormedAlgebra C A]
  [NormOneClass A] {E : Edge p G} {π : K.fixingSubgroup →ₜ* G} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {ι : Λ →+* C}

theorem exists_classes (odd : p ≠ 2) (h : IsLocal E (onUnits π)) (pt : IsPoint ι) (j : Unr p →+* Λ) (hj : ∀ a, ι (j a) = algebraMap _ C a)
    (hom : IsHom p (algebraMap C A)) (r : K.fixingSubgroup →ₜ* Matrix n n A) (V : K.fixingSubgroup →ₜ* Matrix m m ℤ_[p]) {Y : Matrix n m A}
    (surj : Function.Surjective Y.mulVec) (comm : ∀ g, r g * Y = Y * (V g).map (zp p A)) (t : Bool) :
    ∃ (N : ℕ) (u : Fin N → weil K → m → Chars G C → C), (∀ k w l, u k w l ∈ E.valAlg C ι) ∧ ∀ᶠ χ : Chars G C in E.near C,
      ∃ z : Fin N → K.fixingSubgroup → n → A, (∀ k, z k ∈ cocycles (tws (χ.comp π) r)) ∧
        Submodule.span A (.range fun k => ofGal _ (z k)) = pos ((tws (χ.comp π) r).comp weilToGalois) (StrictBoundaryNorm.ctr (χ.comp (onUnits π))) t ∧
        ∀ k w, z k (weilToGalois w) = Y *ᵥ fun l => algebraMap C A (u k w l χ) := by
  obtain ⟨U, tip⟩ := exists_near_and_centre_eq m odd (P := fun w : weil K => ∀ i j, (p : ℤ_[p]) ^ 1 ∣ (V (weilToGalois w) - 1) i j) <| eventually_all.2 fun i => eventually_all.2 fun j =>
    ((((map_continuous (V.comp weilToGalois)).sub (continuous_const (y := 1))).matrix_elem i j).tendsto' 1 0 (by simp)).eventually (eventually_dvd 1)
  obtain ⟨⟨c₁, cut⟩, c₂, model⟩ := And.intro (U.exists_cut odd) (U.exists_split_model odd)
  obtain ⟨⟨d₁, t₁⟩, d₂, t₂⟩ := And.intro (tip c₁) (tip c₂)
  obtain ⟨R, _, _, _, _, δ, val, st, weak, mem, point⟩ := exists_univ odd h pt j hj (max d₁ d₂)
  let W := matrixRepBaseChange _ (continuous_padicIntHom p R) V
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ContinuousWeilRep K R m, ∀ w, ρ w = (δ (recip w) : R) • W (weilToGalois w) := ⟨tws (δ.comp recip) (W.comp weilToGalois), fun _ => rfl⟩
  have small (w : weil K) (k : ∀ i j, (p : ℤ_[p]) ^ 1 ∣ (V (weilToGalois w) - 1) i j) (i j) : ‖(W (weilToGalois w) - 1) i j‖ ≤ ‖(p : R)‖ := by
    simpa [W, one_apply] using norm_zp_le_of_dvd (R := R) (k i j)
  obtain ⟨T, near, ctr⟩ := t₁ (st.mono (le_max_left _ _)) _ small hρ
  replace cut := ctr ▸ cut R m ρ T near
  obtain ⟨T', near', -⟩ := t₂ (st.mono (le_max_right _ _)) _ small hρ
  obtain ⟨N, g, _, -, gen⟩ := model R m ρ T' near'
  choose x hx x' hx' sum using fun k => Submodule.mem_sup.1 (show g k ∈ pos ρ (StrictBoundaryNorm.ctr δ) t ⊔ pos ρ (StrictBoundaryNorm.ctr δ) !t by
    cases t; exacts [cut.isCompl.symm.sup_eq_top.ge trivial, cut.isCompl.sup_eq_top.ge trivial])
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  choose u hu using fun k => exists_values C (δ := fun w => (δ (recip w) : R)) hΦ W (fun _ _ _ => Coef.norm_le _) hρ (weak _) (x k)
  refine ⟨N, fun k w l => val (u k w l), fun _ _ _ => mem _, ?_⟩
  filter_upwards [point, h.strict C 0, cut_at C odd h (r.comp weilToGalois), cut_at C odd h ((matrixRepBaseChange _ (continuous_padicIntHom p A) V).comp weilToGalois)]
    with χ ⟨f, sp, ev⟩ sχ cU cA
  let VC := tws (χ.comp π) (matrixRepBaseChange _ (continuous_padicIntHom p C) V)
  let VA := tws (χ.comp π) (matrixRepBaseChange _ (continuous_padicIntHom p A) V)
  replace cU := cU ((tws (χ.comp π) r).comp weilToGalois) fun w => by rw [onUnits_recip]; rfl
  replace cA := cA (VA.comp weilToGalois) fun w => by rw [onUnits_recip]; rfl
  have k₁ : Over f ρ (VC.comp weilToGalois) := ⟨sp.hom, fun w i j => by simp [hρ, VC, W, sp.eq, onUnits_recip, map_padicIntHom₃ sp.hom]⟩
  have e₂ (g i j) : algebraMap C A (VC g i j) = VA g i j := by
    simp only [VC, VA, twistedMatRep_apply, Matrix.smul_apply, matrixRepBaseChange_apply]; simp [map_padicIntHom₃ hom, Algebra.smul_def]
  have k₂ : Over (algebraMap C A) (VC.comp weilToGalois) (VA.comp weilToGalois) := ⟨hom, fun _ => e₂ _⟩
  obtain ⟨a, ha⟩ := exists_mul (r := tws (χ.comp π) r) (V := VA) (Y := Y) fun g => by
    rw [twistedMatRep_apply, twistedMatRep_apply, Matrix.smul_mul, Matrix.mul_smul, comm]; rfl
  choose y coc cl vl using fun k => hu k k₁ (r := VC) (fun _ => rfl) (by rw [map_sub, map_one, sp.eq]; exact Chars.norm_sub_one_lt χ _)
  replace ha (k) := ha _ (map_mem hom.cont e₂ (coc k))
  refine ⟨_, fun k => (ha k).1, ?_, fun k w => by simp only [vl, ev]⟩
  simp only [← (ha _).2, ← map_ofGal (r := VC) (fun _ => rfl) k₂ (coc _), cl]
  have := NormOneClass.nontrivial (G := A)
  have ps {x t} (m : x ∈ pos ρ (StrictBoundaryNorm.ctr δ) t) : a.mul (k₂.map (k₁.map x)) ∈ pos _ (StrictBoundaryNorm.ctr (χ.comp (onUnits π))) t :=
    a.mul_pos ((strict_push A sχ).2 ▸ map_pos odd sχ (strict_push A sχ).1 (hom.spec _) k₂ (map_pos odd st sχ sp k₁ m))
  refine eq_of_le_of_inf_le_of_le_sup (z := pos _ (StrictBoundaryNorm.ctr (χ.comp (onUnits π))) !t) (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ps (hx k)))
    (le_trans (by cases t; exacts [cU.isCompl.symm.inf_eq_bot.le, cU.isCompl.inf_eq_bot.le]) bot_le) (le_top.trans ?_)
  rw [← LinearMap.range_eq_top.2 (cA.mul_surjective odd cU a surj), ← Submodule.map_top, ← (gen A _ _ (k₂.comp k₁)).1, Submodule.map_span_le]
  rintro _ ⟨k, rfl⟩
  rw [Function.comp_apply, ← k₂.map_map k₁ _ fun _ => rfl, ← sum, map_add, map_add, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (ps (hx' k))

end ArtinSoluble.L.Crys.CrystallineNaturality
