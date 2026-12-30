import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TransportOfConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Filtration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.VertexGroupConjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.TateWeights

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem cv_congr_of_eqOn₂ (S : NodalCurveWithGroup p Y.Q Y.g) (N : OpenSubgroup Y.Q) {c c' : Y.Q → ℂ_[p]} (h : Set.EqOn c c' N) (f v V) : S.cv 1 c f v V = S.cv 1 c' f v V := by
  obtain ⟨T, t1, t2⟩ := exists_finite_fx_conj_mem S N f v
  exact congrFun₂ (th_congr_of_eqOn_fixing S.X S.t _ _ V T t1 fun γ hγ => by simp only [h (t2 γ hγ).2]) 0 1
theorem zc_galois_smul_comp_kappa (Z : Ac Y) (O : Subgroup Y.Q) (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) (e : Z.E) (he : ∀ u ∈ O, Z.κ e u ∈ O) {l : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 fun u => σ • l (Z.κ e u) := by
  refine ⟨continuousOn_const, (z.2.1.comp (continuous_kappa_mulAut Z e).continuousOn he).const_smul σ, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩
  have := (z.2.2.2 _ (he a ha) _ (he b hb)).2
  simp only [Pi.one_apply, one_mul] at this
  simp only [map_mul, this, padicGalois_smul_add₂, Pi.one_apply, one_mul]
theorem zc_hm_and_hm_comp_of_sy (sy' : SystemsCocyclesSecondHomology) {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (α : Ix h → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (NodalCurveWithGroup.hm O x α) ∧ NodalCurveWithGroup.hm O x α ∘ x = α := by
  obtain ⟨-, a, b, -⟩ := (sy' p Y O).2 h x hx
  obtain ⟨ψ, c, z, e, e'⟩ := (a 1 0 (by simp) α).1 (by simp [sy])
  have z0 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  exact Classical.epsilon_spec (p := fun l => NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ l ∘ x = α) ⟨c, zc_mono_of_eqOn le_rfl z fun u hu => ((b _ _ _ _ z z0 e).1 hu).symm, e'⟩
theorem map_smul_mulVec_smul {m n : Type} [Fintype n] (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) (M : Matrix m n ℂ_[p]) (w : n → ℂ_[p]) (i : m) : (M.map (σ • ·) *ᵥ fun j => σ • w j) i = σ • (M *ᵥ w) i :=
  (RingHom.map_mulVec (MulSemiringAction.toRingHom _ ℂ_[p] σ) M w i).symm
theorem galois_smul_sum {n : Type} [Fintype n] (σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) (w : n → ℂ_[p]) : σ • ∑ i, w i = ∑ i, σ • w i := Finset.smul_sum
theorem smoothFibreTransport_of : SenTheoryCharts.PlaceValuesAndConjugacy → SurfaceActionWeightCriterion.CurveGroupComparison → PadicSimpsonCocycles.CornerIsLinearForm → PadicSimpsonCocycles.CocycleSpanRankAndBound → SurfaceActionWeightCriterion.SystemsCocyclesSecondHomology → SurfaceActionWeightCriterion.FibreTransport → DeepLayerFormTransport := by
  intro _ _ _ _ sy' ts p _ Y Z A lo G _ h r x X t S e κ' ω ρ F M ly fi hr cz am
  obtain ⟨s, S', i, ν, fi', -, rs, st, it, hB, hL, hv⟩ := ts p Y Z A lo X t S e fi
  let φ : S.X.Ω ≃ₐ[ℚ_[p]] S'.X.Ω := s.trans (i.restrictScalars ℚ_[p])
  have c (a) : φ (S.X.c a) = S'.X.c (Z.pr e a) := by
    show i (s (S.X.c a)) = _
    rw [← c_res_eq_apply_c, rs]; exact i.commutes _
  have ht : φ S.t = S'.t := by
    show i (s S.t) = _
    rw [st, it]
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨ly.2.1, ly.2.2.1⟩
  have k0 (u) : Z.κ e u ∈ r.ker ↔ u ∈ r.ker := by simp only [MonoidHom.mem_ker, hr, EmbeddingLike.map_eq_one_iff]
  have iv (u) : Z.κ e⁻¹ (Z.κ e u) = u := by simp
  have iw (u) : Z.κ e (Z.κ e⁻¹ u) = u := by simp
  have k1 : r.ker.map (Z.κ e).toMonoidHom = r.ker := by
    ext u
    exact ⟨by rintro ⟨w, a, rfl⟩; exact (k0 w).2 a, fun a => ⟨Z.κ e⁻¹ u, (k0 _).1 (by rwa [iw]), iw u⟩⟩
  have xm (j) : x j ∈ r.ker := by obtain ⟨-, z, a, -⟩ := hx; rw [a]; exact (z j).2
  obtain ⟨-, -, s3, s4⟩ := (sy' p Y r.ker).2 h x hx
  choose n hn using fun j => s4 _ ((k0 _).2 (xm j))
  let N : Matrix (Ix h) (Ix h) ℂ_[p] := Matrix.of fun j k => zC p (n j k)
  have hN (l) (z : NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l) : N *ᵥ (l ∘ x) = fun j => l (Z.κ e (x j)) := funext fun j => (hn j l z).symm
  have c0 : zC p (S.X.χ s) ≠ 0 := ((S.X.χ s).isUnit.map (zC p)).ne_zero
  have fin (l) (z : NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l) (i) : (((zC p (S.X.χ s))⁻¹ • (M.map (Z.pr e • ·) * N)) *ᵥ fun j => Z.pr e • l (Z.κ e⁻¹ (x j))) i = (zC p (S.X.χ s))⁻¹ * Z.pr e • (M *ᵥ (l ∘ x)) i := by
    have := hN _ (zc_galois_smul_comp_kappa Z r.ker (Z.pr e) e⁻¹ (fun u a => (k0 _).1 (by rwa [iw])) z)
    simp only [iv] at this
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    exact congrArg _ ((congrArg (fun w => (M.map (Z.pr e • ·) *ᵥ w) i) this).trans (map_smul_mulVec_smul _ M (l ∘ x) i))
  let ω' : Fin h → Y.Q → _ → _ := fun j f v => φ (ω j (Z.κ e⁻¹ f) (ν.symm v))
  have hω (j f v) : ω' j (Z.κ e f) (ν v) = φ (ω j f v) := by simp only [ω', iv, Equiv.symm_apply_apply]
  let ρ' : G →* Matrix (Fin h) (Fin h) (Qb p) := ((Z.pr e : Qb p →+* Qb p).mapMatrix.toMonoidHom.comp ρ).comp κ'.symm.toMonoidHom
  have hρ (q) : ρ' (κ' q) = (ρ q).map (Z.pr e) := by simp [ρ']
  refine ⟨S', ω', ρ', _, _, inv_ne_zero c0, fi', hρ, cz_map₂ c ht hB (Z.κ e) κ' hr ν (fun H H' a => by simpa only [k1] using hL r.ker H H' a) (fun v => (hv v).1) (fun v => (hv v).2.1)
    (fun v V V' R => ((hv v).2.2 V V' R).1) hω hρ cz, fun α f v V' hV => ?_, fin⟩
  obtain ⟨f, rfl⟩ := (Z.κ e).surjective f
  obtain ⟨v, rfl⟩ := ν.surjective v
  have R (z) : φ z ∈ V' ↔ z ∈ V'.comap (φ : S.X.Ω →+* S'.X.Ω) := Iff.rfl
  have P := (mem_pp_map_iff c R S.t S.B).1 (by rw [ht, ← hB]; exact hV)
  obtain ⟨z, a⟩ := zc_hm_and_hm_comp_of_sy sy' hx α
  have z' := zc_galois_smul_comp_kappa Z r.ker (Z.pr e)⁻¹ e (fun u => (k0 u).2) z
  generalize hl : (fun u => (Z.pr e)⁻¹ • NodalCurveWithGroup.hm r.ker x α (Z.κ e u)) = l at z'
  have b : (fun u => Z.pr e • l (Z.κ e⁻¹ u)) = NodalCurveWithGroup.hm r.ker x α := by
    funext u; simp only [← hl, iw, padicGalois_smul_inv_smul]
  have q := ((hv v).2.2 _ V' R).2 ⟨r.ker, ly.2.1⟩ l f z' P
  obtain ⟨y, y'⟩ := zc_hm_and_hm_comp_of_sy sy' hx (l ∘ x)
  rw [b, cv_congr_of_eqOn₂ S ⟨r.ker, ly.2.1⟩ ((s3 _ _ _ _ z' y rfl).2 y'.symm), am _ f v _ P, galois_smul_sum, ← eq_inv_mul_iff_mul_eq₀ c0, Finset.mul_sum] at q
  rw [q]
  refine Finset.sum_congr rfl fun j _ => ?_
  have d : α = fun j => Z.pr e • l (Z.κ e⁻¹ (x j)) := by rw [← a, ← b]; rfl
  rw [hω, ev_map_eq c R P.1 ((((cz.sp _).2 (Submodule.subset_span ⟨j, rfl⟩)).1 f v).2.2.1 _ P), d, fin l z', padicGalois_smul_mul₂, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGalois_smul_coe, mul_assoc]
end ProPGrothendieck.SurfaceActionLimitTower.J
