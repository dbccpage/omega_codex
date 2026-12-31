import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Kummer

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {s : X.Au} {c c' : AnnulusChart X} {t f : X.Ω} {V : X.ValuationRings}
theorem automorphism_apply_inv_apply (s : X.Au) (x : X.Ω) : s (s⁻¹ x) = x := s.apply_symm_apply x
theorem hf2_ii' (s : X.Au) (x : X.Ω) : s⁻¹ (s x) = x := s.symm_apply_apply x
theorem hf2_tr (s : X.Au) (h : Transcendental (Qb p) t) : Transcendental (Qb p) (s t) := fun k => h <| by
  obtain ⟨a, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 k
  exact isAlgebraic_Qb_iff_mem_Cs.2 ⟨X.res s⁻¹ a, by rw [c_res_eq_apply_c, e, hf2_ii']⟩
theorem smul_mem_placesOver_of_res_mem (s : X.Au) {Z Z' : Set (Qb p)} (h : V ∈ X.PP t Z) (k : ∀ z ∈ Z, X.res s z ∈ Z') : s • V ∈ X.PP (s t) Z' :=
  ⟨Pl_smul_valuationSubring h.1 s, apply_mem_smul_valuationSubring_iff.2 h.2.1, by rw [ev_smul_apply_eq_res_ev h.1 s h.2.1]; exact k _ h.2.2⟩
theorem conj_mem_fixer_of_maps_to {S T : Set X.Ω} {g : X.Au} (h : g ∈ X.PointwiseFixingSubgroup T) (k : ∀ x ∈ S, s x ∈ T) : s⁻¹ * g * s ∈ X.PointwiseFixingSubgroup S := mem_Fx_iff_forall_apply_eq.2 fun x hx => by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 h _ (k x hx), hf2_ii']
theorem hf2_cs (s : X.Au) {x : X.Ω} (h : x ∈ X.ConstantField₃) : s x ∈ X.ConstantField₃ := h.elim fun a e => ⟨X.res s a, by rw [c_res_eq_apply_c, e]⟩
theorem conj_mem_fixer_insert_constants {g : X.Au} (h : g ∈ X.PointwiseFixingSubgroup (insert (s t) X.ConstantField₃)) : s⁻¹ * g * s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) :=
  conj_mem_fixer_of_maps_to h fun _ hx => hx.elim (fun e => .inl (congrArg s e)) fun e => .inr (hf2_cs s e)
theorem conj_mem_fixer_union_constants {S : Set X.Ω} {g : X.Au} (h : g ∈ X.PointwiseFixingSubgroup (s '' S ∪ X.ConstantField₃)) : s⁻¹ * g * s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) :=
  conj_mem_fixer_of_maps_to h fun _ hx => hx.elim (fun e => .inl ⟨_, e, rfl⟩) fun e => .inr (hf2_cs s e)
def IsImageChart (s : X.Au) (c c' : AnnulusChart X) : Prop := (∀ m, c'.τ m = s (c.τ m)) ∧ c'.Z = c.Z
theorem hf2_ex (s : X.Au) (c : AnnulusChart X) : ∃ c', IsImageChart s c c' :=
  ⟨{ c with τ := fun m => s (c.τ m), tr := hf2_tr s c.tr, rt := fun m => by rw [← map_pow, c.rt] }, fun _ => rfl, rfl⟩
variable (h : IsImageChart s c c')
include h
theorem hf2_symm : IsImageChart s⁻¹ c' c := ⟨fun m => by rw [h.1, hf2_ii'], h.2.symm⟩
theorem hf2_y (k : V ∈ c.Y) : s • V ∈ c'.Y := by
  rw [AnnulusChart.Y, h.1, h.2]; exact smul_mem_placesOver_of_res_mem s k fun z => galois_apply_mem_Z _
theorem hf2_y0 (k : V ∈ c.Y0) : s • V ∈ c'.Y0 := by
  rw [AnnulusChart.Y0, h.1, h.2]; exact smul_mem_placesOver_of_res_mem s k fun z hz => ⟨galois_apply_mem_Z _ hz.1, fun e => hz.2 ((map_eq_zero _).1 e)⟩
theorem map_mem_chartFunctions_of_isImageChart (k : f ∈ c.Rb) : s f ∈ c'.Rb := by
  refine ⟨fun V hV g hg e => ?_, k.2.imp fun M hM V hV => ?_⟩
  · rw [h.1] at hg
    have := k.1 _ (hf2_y0 (hf2_symm h) hV) _ (conj_mem_fixer_insert_constants hg) (by simp [mul_smul, e])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
    rw [← automorphism_apply_inv_apply s (g _), this]
  · have a := hf2_y (hf2_symm h) hV
    have b := ev_smul_apply_eq_res_ev a.1 s (hM _ a).1
    rw [smul_inv_smul] at b
    exact ⟨by simpa using (apply_mem_smul_valuationSubring_iff (s := s)).2 (hM _ a).1, by rw [b, norm_padicAbsGaloisGroup_apply]; exact (hM _ a).2⟩
def hf2_g : c'.G →* c.G where
  toFun g := ⟨s⁻¹ * g * s, conj_mem_fixer_of_maps_to g.2 fun _ hx => (congrArg s hx).trans (h.1 0).symm⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
theorem kummerCocycle_of_isImageChart (g : c'.G) : c'.κ g = X.χ s * c.κ (hf2_g h g) := kummerCocycle_unique c' <| (Km_iff_apply_tau_eq_rootOfUnity_mul c').2 fun m => by
  have := congrArg s ((Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (kummerCocycle_spec c (hf2_g h g).2) m)
  have e := rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m 0 (c.κ (hf2_g h g)) (X.res s)
  rw [zero_add, rootOfUnityPadicPow_zero, mul_one] at e
  rw [map_mul, ← c_res_eq_apply_c, ← e] at this
  rw [h.1]
  exact (automorphism_apply_inv_apply s _).symm.trans this
def hf2_pt (W : c'.Y) : c.Y := ⟨s⁻¹ • W.1, hf2_y (hf2_symm h) W.2⟩
def imageChartRing (M : CompletedChartRing c) : CompletedChartRing c' where
  A := M.A
  ac := MulSemiringAction.compHom M.A (hf2_g h)
  e W := (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (X.res s)).comp (M.e (hf2_pt h W))
  k := M.k.comp (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (X.res s)⁻¹)
  j f := M.j (s⁻¹ f)
  nm a N := (M.nm a N).trans ⟨fun k W => (norm_padicAbsGalois_smul _ _).trans_le (k _), fun k W => by
    have := (norm_padicAbsGalois_smul _ _).symm.trans_le (k ⟨s • W.1, hf2_y h W.2⟩)
    rwa [show hf2_pt h ⟨s • W.1, hf2_y h W.2⟩ = W from Subtype.ext (inv_smul_smul _ _)] at this⟩
  eq g V W a e := by
    change X.res s • M.e (hf2_pt h W) (hf2_g h g • a) = X.res g • X.res s • M.e (hf2_pt h V) a
    rw [M.eq (hf2_g h g) (hf2_pt h V) (hf2_pt h W) a (by simp [hf2_pt, hf2_g, e, mul_smul])]
    refine (mul_smul (X.res s) _ _).symm.trans (Eq.trans ?_ (mul_smul (X.res g) _ _))
    rw [← map_mul, ← map_mul]
    simp [hf2_g, mul_assoc]
  ek V z := by
    change X.res s • M.e _ (M.k ((X.res s)⁻¹ • z)) = z
    rw [M.ek]; exact smul_inv_smul (X.res s) z
  ej f k V := by
    change X.res s • M.e _ (M.j _) = _
    have a := map_mem_chartFunctions_of_isImageChart (hf2_symm h) k
    rw [M.ej _ a, padicAbsGalois_smul_coe, ← ev_smul_apply_eq_res_ev (hf2_pt h V).2.1 s (a.2.choose_spec _ (hf2_pt h V).2).1, automorphism_apply_inv_apply]
    simp [hf2_pt]
  de := by
    refine M.de.mono ?_
    rintro _ ⟨f, k, rfl⟩
    exact ⟨s f, map_mem_chartFunctions_of_isImageChart h k, congrArg M.j (hf2_ii' s f)⟩
omit h
def hf2_D (s : X.Au) (D : Derivation (Qb p) X.Ω X.Ω) : Derivation (Qb p) X.Ω X.Ω where
  toFun x := s (D (s⁻¹ x))
  map_add' x y := by simp
  map_smul' a x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, ← c_eq_algebraMap₂, ← c_res_eq_apply_c, c_eq_algebraMap₂, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, ← c_eq_algebraMap₂, c_res_eq_apply_c, automorphism_apply_inv_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp
theorem hf2_D_apply (D : Derivation (Qb p) X.Ω X.Ω) (x : X.Ω) : hf2_D s D (s x) = s (D x) := congrArg (fun y => s (D y)) (hf2_ii' s x)
theorem hf2_mem {D : Derivation (Qb p) X.Ω X.Ω} (hV : V ∈ c.Y0) (hD : D t = 1) {a b : Qb p} (e : t = X.c a + X.c b * c.τ 0 ∨ t = X.c a + X.c b / c.τ 0) : D (c.τ 0) / c.τ 0 ∈ V := by
  have i := (inv_mem_and_ev_inv hV.1 hV.2.1 hV.2.2.2).1
  have n := tower_tau_ne_zero c 0
  have z : ∀ a, D (X.c a) = 0 := fun a => D.map_algebraMap a
  have b0 : X.c b ≠ 0 := fun k => by rcases e with e | e <;> simp [e, k, z] at hD
  have hb := c_mem_valuationSubring hV.1 b⁻¹
  rw [map_inv₀] at hb
  rcases e with e | e
  · rw [e] at hD
    simp only [map_add, z, Derivation.leibniz, smul_eq_mul, mul_zero, add_zero, zero_add] at hD
    convert mul_mem hb i using 1
    field_simp; linear_combination hD
  · rw [e] at hD
    simp only [map_add, z, Derivation.leibniz_div, smul_eq_mul, mul_zero, zero_add, zero_sub] at hD
    convert neg_mem (mul_mem hb hV.2.1) using 1
    field_simp at hD ⊢; linear_combination -hD
theorem hf2_hg (s : X.Au) {n : ℕ} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} {θ} (H : IsHiggsFieldAt X t ρ V θ) :
    IsHiggsFieldAt X (s t) (fun g => (ρ (s⁻¹ * g * s)).map (X.res s • ·)) (s • V) (zC p ((X.χ s)⁻¹ : ℤ_[p]ˣ) • θ.map (X.res s • ·)) := by
  obtain ⟨c, M, W, S, d, η, D, rfl, a2, a3, a4, ⟨a, b, a5⟩, a6, a7, a8⟩ := H
  obtain ⟨c', h⟩ := hf2_ex s c
  let σ := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (X.res s)
  have w : (imageChartRing h M).e ⟨s • W.1, hf2_y h W.2⟩ = σ.comp (M.e W) := congrArg (fun y => σ.comp (M.e y)) (Subtype.ext (inv_smul_smul _ _))
  refine ⟨c', imageChartRing h M, ⟨s • W.1, hf2_y h W.2⟩, s '' S, d, ((((X.χ s)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • η, hf2_D s D, rfl, hf2_y0 h a2, a3.image _, by rw [hf2_D_apply, a4, map_one],
    ⟨X.res s a, X.res s b, a5.imp (fun e => by rw [e, h.1, c_res_eq_apply_c, c_res_eq_apply_c, map_add, map_mul]) fun e => by rw [e, h.1, c_res_eq_apply_c, c_res_eq_apply_c, map_add, map_div₀]⟩, ?_, ?_, fun g hg => ?_⟩
  · rw [w]
    exact fun e => a6 ((map_eq_zero σ).1 ((RingHom.map_det σ _).trans e))
  · rw [w, h.1, hf2_D_apply, ← map_div₀, ev_smul_apply_eq_res_ev W.2.1 s (hf2_mem a2 a4 a5), ← padicAbsGalois_smul_coe]
    have := congrArg (fun A => A.map σ) a7
    simp only [Matrix.map_mul] at this
    refine (Matrix.smul_mul _ _ _).trans ((congrArg _ this).trans ?_)
    ext i j
    change _ * σ (_ * (d.map (M.e W) * η.map (M.e W)) i j) = σ _ * σ (M.e W ((d * (((((X.χ s)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) • η)) i j))
    rw [Matrix.mul_smul, Matrix.smul_apply, padicInt_smul_eq_k_zC_mul, map_mul (M.e W), M.ek, map_mul, map_mul, ← Matrix.map_mul, show σ (zC p _) = _ from galois_smul_zC _ _, Matrix.map_apply]
    ring
  · obtain ⟨b1, b2, b3⟩ := a8 (hf2_g h g) (conj_mem_fixer_union_constants hg)
    have k : (c'.κ g : ℚ_[p]) * (((X.χ s)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = c.κ (hf2_g h g) := by
      rw [kummerCocycle_of_isImageChart h g, ← PadicInt.coe_mul, mul_right_comm, Units.mul_inv, one_mul]
    refine ⟨?_, fun i j => ?_, ?_⟩
    · ext i j
      change hf2_g h g • ((_ : ℚ_[p]) • η i j) = (_ : ℚ_[p]) • η i j
      rw [padicInt_smul_eq_k_zC_mul, smul_mul', smul_k_eq_of_mem_fx_Cs M (Fx_le_Fx_of_subset Set.subset_union_right (conj_mem_fixer_union_constants hg))]
      exact congrArg _ (congrFun (congrFun b1 i) j)
    · refine le_of_eq_of_le (congrArg norm ?_) (b2 i j)
      rw [← k]; exact (mul_smul _ _ (η i j)).symm
    · rw [← k, mul_smul] at b3
      refine Eq.trans (congrArg (fun A : Matrix (Fin n) (Fin n) M.A => A * d.map (hf2_g h g • ·)) ?_) b3
      ext i j
      exact congrArg M.k (inv_smul_smul (X.res s) _)
theorem hf2_rc (s : X.Au) {B J n} {ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (H : IsUnramifiedContinuousRep X t B J ρ) :
    IsUnramifiedContinuousRep X (s t) (X.res s '' B) (J.comap (MulAut.conj s⁻¹).toMonoidHom) fun g => (ρ (s⁻¹ * g * s)).map (X.res s • ·) := by
  let σ := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (X.res s)
  have m : ∀ g, g ∈ J.comap (MulAut.conj s⁻¹).toMonoidHom ↔ s⁻¹ * g * s ∈ J := fun g => by simp
  have o : (1 : Matrix (Fin n) (Fin n) ℂ_[p]).map (X.res s • ·) = 1 := σ.mapMatrix.map_one
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  refine ⟨hf2_tr s a1, a2.image _, fun g hg => ?_, by simp only [mul_one, inv_mul_cancel, a4, o], fun g hg g' hg' => ?_, fun ε he => ?_, fun W hW g hg e => ?_⟩
  · simpa [mul_assoc] using Fx_Cs_normal.conj_mem _ (a3 ((m g).1 hg)) s
  · have := a5 _ ((m g).1 hg) _ ((m g').1 hg')
    rw [show s⁻¹ * g * s * (s⁻¹ * g' * s) = s⁻¹ * (g * g') * s by group] at this
    exact (congrArg σ.mapMatrix this).trans (map_mul _ _ _)
  · obtain ⟨S, hS, k⟩ := a6 ε he
    refine ⟨s '' S, hS.image _, fun g hg => ⟨(m g).2 (k _ (conj_mem_fixer_union_constants hg)).1, fun i j => ?_⟩⟩
    refine le_of_eq_of_le (Eq.trans (congrArg norm ?_) (norm_padicAbsGalois_smul (X.res s) _)) ((k _ (conj_mem_fixer_union_constants hg)).2 i j)
    have := σ.mapMatrix.map_sub (ρ (s⁻¹ * g * s)) 1
    rw [map_one] at this
    exact congrFun (congrFun this.symm i) j
  · have := smul_mem_placesOver_of_res_mem s⁻¹ (Z' := Bᶜ) hW fun z hz k => hz ⟨_, k, by simp⟩
    rw [hf2_ii'] at this
    obtain ⟨b1, b2⟩ := a7 _ this _ (conj_mem_fixer_insert_constants hg) (by simp [mul_smul, e])
    exact ⟨(m g).2 b1, by simp only [b2, o]⟩
theorem hf2_of' (hu : FirstAuxiliaryReduction) : ChartValueAutomorphismProperty := fun p _ X hp t B J n ρ H V hV s => by
  have a : IsHiggsFieldAt X t ρ V (th X t ρ V) := Classical.epsilon_spec (hu p X hp t B J n ρ H V hV).exists
  have b := hu p X hp _ _ _ n _ (hf2_rc s H) _ (smul_mem_placesOver_of_res_mem s hV fun z hz ⟨y, k, e⟩ => hz ((X.res s).injective e ▸ k))
  rw [th, b.unique (Classical.epsilon_spec b.exists) (hf2_hg s a), smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul]
theorem hf2_of : W0 → FirstAuxiliaryReduction → ChartValueAutomorphismProperty := fun _ => hf2_of'
end ProPGrothendieck.PadicSimpsonCocycles
