import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.RightTranslation
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.PoincareSeries
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BumpFunctions
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ArtinSoluble.X.A12.P3.SmoothApproximation
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' β : RamanujanSelberg.G k r → ℂ}
open scoped Classical

theorem emb_mul {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (ρ : B →+* A) (h : ∀ y b, ι (y * ρ b) = ι y * b) (x) (a : GL (Fin r) B) :
    RamanujanSelberg.emb ι x * a = a * RamanujanSelberg.emb ι ((Matrix.GeneralLinearGroup.map ρ a)⁻¹ * x * Matrix.GeneralLinearGroup.map ρ a) := by
  have r₁ (m : Matrix (Fin r) (Fin r) A) : m.map ι * a.1 = (m * (Matrix.GeneralLinearGroup.map ρ a).1).map ι := by
    ext; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← h]; rfl
  have r₂ (m : Matrix (Fin r) (Fin r) A) : a.1 * m.map ι = ((Matrix.GeneralLinearGroup.map ρ a).1 * m).map ι := by
    ext; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, mul_comm _ (ι _), mul_comm _ (m _ _), ← h]; rfl
  have e (x : GL (Fin r) A) : (RamanujanSelberg.emb ι x).1 = 1 + (x.1 - 1).map ι := rfl
  refine Units.ext ?_
  simp only [Units.val_mul, e, add_mul, mul_add, r₁, r₂, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left, one_mul, mul_one]

theorem jFin_mul (v : RamanujanSelberg.Pl k) (x) (a : RamanujanSelberg.G k r) : RamanujanSelberg.finitePlaceEmbedding v x * a = a * RamanujanSelberg.finitePlaceEmbedding v ((cpt v a)⁻¹ * x * cpt v a) := by
  refine emb_mul _ _ (fun y b => ?_) x a
  exact Prod.ext (zero_mul b.1).symm (RestrictedProduct.single_mul (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v y b.2)

instance countGQ : Countable (RationalGeneralLinear k r) :=
  have : Countable k := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (_ → _ → k))
  have : Countable (GL (Fin r) k) := Units.val_injective.countable
  (MonoidHom.rangeRestrict_surjective _).countable

attribute [local instance] Fix.h

theorem exists_orbit (hw : Z.L2 Sg w) : ∃ T : RamanujanSelberg.G k r → Lp ℂ 2 (Z.μ.restrict Z.D), Continuous T ∧ (∀ h, T h =ᵐ[Z.μ.restrict Z.D] fun g => w (g * h)) ∧
    ∀ β, Continuous β → HasCompactSupport β → ⇑(∫ h, β h • T h ∂Z.μ) =ᵐ[Z.μ.restrict Z.D] Z.R β w :=
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have : T2Space (RamanujanSelberg.G k r) := by
    first
      | exact Units.instT2Space
      | exact
          have : T2Space (InfiniteAdeleRing k) := Pi.t2Space
          have : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := RestrictedProduct.instT2Space
          have : T2Space (AdeleRing (𝓞 k) k) := Prod.t2Space
          have : T2Space (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 k) k)) := Pi.t2Space
          Units.instT2Space
  have : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  exists_orbit' Z.fd hw.1 hw.2.1 hw.2.2.2

theorem r_cont (c : Continuous β) (s : HasCompactSupport β) (hw : Continuous w) : Continuous (Z.R β w) :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support s ((c.comp continuous_snd).mul (hw.comp continuous_mul)).continuousOn
    fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h])

theorem near (hw : Z.L2 Sg w) {m : RamanujanSelberg.G k r → ℂ} (hm : Continuous m) {e : ℝ} (he : 0 < e) : ∃ V ∈ 𝓝 (1 : RamanujanSelberg.G k r), ∀ α, Continuous α → HasCompactSupport α →
    ∫ g, α g ∂Z.μ = 1 → ∫ g, ‖α g‖ ∂Z.μ = 1 → (∀ g, α g ≠ 0 → ∃ a ∈ V, m g = m a ∧ ∀ x, w (x * g) = w (x * a)) →
      eLpNorm (Z.R (α * m) w - m 1 • w) 2 (Z.μ.restrict Z.D) ≤ .ofReal e := by
  obtain ⟨T, cT, hT, int⟩ := exists_orbit hw
  refine ⟨_, (hm.smul cT).continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (m 1 • T 1) he), fun α c s i1 i2 H => ?_⟩
  have : T2Space (RamanujanSelberg.G k r) := by
    first
      | exact Units.instT2Space
      | exact
          have : T2Space (InfiniteAdeleRing k) := Pi.t2Space
          have : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := RestrictedProduct.instT2Space
          have : T2Space (AdeleRing (𝓞 k) k) := Prod.t2Space
          have : T2Space (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 k) k)) := Pi.t2Space
          Units.instT2Space
  have : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  have := norm_average (μ := Z.μ) c s i1 i2 (T := fun g => m g • T g) (hm.smul cT) (m 1 • T 1) (e := e) fun g hg => by
    obtain ⟨a, ha, e1, e2⟩ := H g hg
    rw [e1, Lp.ext ((hT g).trans (funext e2 ▸ (hT a).symm))]; exact mem_closedBall_iff_norm.1 ha
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal this)
  rw [ofReal_norm, Lp.enorm_def]
  simp only [smul_smul]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((int _ (c.mul hm) s.mul_right).sub
    ((Lp.coeFn_smul _ _).trans ((hT 1).mono fun g h => by simp [h])))).symm

variable (Z Sg) in
theorem exists_space : ∃ H : Submodule ℂ (Lp ℂ 2 (Z.μ.restrict Z.D)), IsClosed H.carrier ∧
    ∀ w (v : Lp ℂ 2 (Z.μ.restrict Z.D)), Z.L2 Sg w → v =ᵐ[Z.μ.restrict Z.D] w → (v ∈ H ↔ Z.InPoincareClosure Sg w) := by
  let S : Submodule ℂ (Lp ℂ 2 (Z.μ.restrict Z.D)) :=
    { carrier := {u | ∃ h : RamanujanSelberg.G k r → ℂ, Continuous h ∧ HasCompactSupport h ∧
        (∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, h (g * RamanujanSelberg.finitePlaceEmbedding v x) = h g ∧ h (RamanujanSelberg.finitePlaceEmbedding v x * g) = h g) ∧ u =ᵐ[Z.μ.restrict Z.D] Z.P h}
      zero_mem' := ⟨0, continuous_const, .zero, by simp, (Lp.coeFn_zero ..).trans (.of_forall fun g => by simp [Fix.P])⟩
      add_mem' := fun ⟨h, c, s, i, e⟩ ⟨h', c', s', i', e'⟩ => ⟨h + h', c.add c', s.add s', fun v a x b g => by simp [i v a x b g, i' v a x b g],
        p_add Z c s c' s' ▸ (Lp.coeFn_add ..).trans (e.add e')⟩
      smul_mem' := fun t _ ⟨h, c, s, i, e⟩ => ⟨fun g => t * h g, continuous_const.mul c, s.mul_left, fun v a x b g => by simp [i v a x b g],
        (Lp.coeFn_smul ..).trans (e.mono fun g e => by simp only [Pi.smul_apply, smul_eq_mul, e, Fix.P, tsum_mul_left, mul_assoc t, integral_const_mul])⟩ }
  refine ⟨S.topologicalClosure, isClosed_closure, fun w v hw ev => (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).trans ?_⟩
  have ball {u : Lp ℂ 2 (Z.μ.restrict Z.D)} {f} (eu : u =ᵐ[Z.μ.restrict Z.D] f) {e : ℝ} (he : 0 < e) :
      u ∈ Metric.closedBall v e ↔ eLpNorm (w - f) 2 (Z.μ.restrict Z.D) ≤ .ofReal e := by
    rw [Metric.mem_closedBall', ← edist_le_ofReal he.le, Lp.edist_def, eLpNorm_congr_ae (ev.sub eu)]
  refine ⟨fun H => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, fun e he => ?_⟩, fun H e he => ?_⟩
  · obtain ⟨u, ⟨h, c, s, i, eu⟩, b⟩ := H e he
    exact ⟨h, c, s, i, (ball eu he).1 b⟩
  · obtain ⟨h, c, s, i, b⟩ := H.2.2.2.2 e he
    have eu := (p_l2 Z c s fun v a x b g => (i v a x b g).1).2.2.2.coeFn_toLp
    exact ⟨_, ⟨h, c, s, i, eu⟩, (ball eu he).2 b⟩

theorem l2 (h : Z.InPoincareClosure Sg w) : Z.L2 Sg w := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem inH_rightTranslate_archimedean (hw : Z.InPoincareClosure Sg w) {a : RamanujanSelberg.G k r} (ha : IsArchimedeanElement a) : Z.InPoincareClosure Sg fun g => w (g * a) := by
  have comm (v x g) : g * RamanujanSelberg.finitePlaceEmbedding v x * a = g * a * RamanujanSelberg.finitePlaceEmbedding v x := by
    rw [mul_assoc, jFin_mul, ha v, inv_one, one_mul, mul_one, mul_assoc]
  obtain ⟨T, -, hT, -⟩ := exists_orbit (l2 hw)
  refine ⟨hw.1.comp (continuous_mul_const a), fun γ g => by simp only [mul_assoc, hw.2.1], fun v p x q g => by simp only [comm, hw.2.2.1 v p x q],
    (Lp.memLp _).ae_eq (hT a), fun e he => ?_⟩
  obtain ⟨h, c, s, i, b⟩ := hw.2.2.2.2 e he
  refine ⟨fun g => h (g * a), c.comp (continuous_mul_const a), s.comp_homeomorph (.mulRight a),
    fun v p x q g => ⟨by simp only [comm, i v p x q], by simp only [mul_assoc, i v p x q]⟩, le_of_eq_of_le ?_ b⟩
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  rw [← eLpNorm_mul Z.fd (w := w - Z.P h) (fun γ g => congrArg₂ (· - ·) (hw.2.1 γ g) ((p_l2 Z c s fun v a x b g => (i v a x b g).1).2.1 γ g)) a]
  simp only [Pi.sub_def, Fix.P, mul_assoc]

variable [IsTotallyComplex k]

def evC (p : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).toRingHom.comp (RamanujanSelberg.evI p)

abbrev pr (p : InfinitePlace k) : RamanujanSelberg.G k r →* GL (Fin r) ℂ := Matrix.GeneralLinearGroup.map (evC p)

theorem continuous_archimedeanProjection (p : InfinitePlace k) : Continuous (pr (r := r) p) :=
  have : Continuous (evC p) := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).continuous.comp
    ((continuous_apply p).comp continuous_fst)
  Continuous.units_map _ (continuous_id.matrix_map this)

theorem proj_congr₂ {g a : RamanujanSelberg.G k r} (h : ∀ i j, (g.val i j).1 = (a.val i j).1) (p) : pr p g = pr p a := Units.ext (Matrix.ext fun i j =>
  congrArg (fun x : InfiniteAdeleRing k => InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p) (x p)) (h i j))

theorem archimedeanEmbedding_mul (p : InfinitePlace k) (x) (a : RamanujanSelberg.G k r) : complexPlaceInclusion₂ p x * a = a * complexPlaceInclusion₂ p ((pr p a)⁻¹ * x * pr p a) := by
  have (e : p.Completion ≃+* ℂ) (y) (b : ∀ p : InfinitePlace k, p.Completion) : Pi.single p (e.symm (y * e (b p))) = Pi.single p (e.symm y) * b := by
    rw [map_mul, e.symm_apply_apply, Pi.single_mul_left]
  exact emb_mul _ (evC p) (fun y b => Prod.ext (this _ y b.1) (zero_mul b.2).symm) x a

theorem continuous_archimedeanEmbedding (p : InfinitePlace k) : Continuous (complexPlaceInclusion₂ (r := r) p) := by
  have (ι : ℂ →ₙ+* RamanujanSelberg.Ad k) (c : Continuous ι) : Continuous (RamanujanSelberg.emb (n := r) ι) :=
    Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map c))
  exact this _ (((continuous_single (A := fun p : InfinitePlace k => p.Completion) p).comp
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)).symm.continuous).prodMk continuous_const)

theorem archimedean_jC (p : InfinitePlace k) (x : GL (Fin r) ℂ) : IsArchimedeanElement (complexPlaceInclusion₂ p x) := fun v =>
  (Units.ext (Matrix.ext fun i j => add_zero ((cpt v (1 : RamanujanSelberg.G k r)).1 i j))).trans (map_one (cpt v))

abbrev flow (a : LieAlgebraBasisIndex k r) (t : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (ex a.X t)
abbrev dr (a : LieAlgebraBasisIndex k r) (w : RamanujanSelberg.G k r → ℂ) := RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X w
def HasLieDerivative (a : LieAlgebraBasisIndex k r) (w w' : RamanujanSelberg.G k r → ℂ) : Prop := ∀ g, HasDerivAt (fun t => w (g * flow a t)) (w' g) 0

theorem flow_cont (a : LieAlgebraBasisIndex k r) : Continuous (flow a) := (continuous_archimedeanEmbedding _).comp (ex_cont _)
theorem HasLieDerivative.eq {a : LieAlgebraBasisIndex k r} (h : HasLieDerivative a w w') : dr a w = w' := funext fun g => (h g).deriv

theorem HasLieDerivative.all {a : LieAlgebraBasisIndex k r} (h : HasLieDerivative a w w') (g t) : HasDerivAt (fun t => w (g * flow a t)) (w' (g * flow a t)) t := by
  have := HasDerivAt.comp_sub_const t t (sub_self t ▸ h (g * flow a t))
  simpa only [flow, mul_assoc, ← map_mul, ← ex_add, add_sub_cancel] using this

theorem dr_mul_eq_of_invariant {u : RamanujanSelberg.G k r} (hu : ∀ i j, (u.val i j).1 = ((1 : RamanujanSelberg.G k r).val i j).1) (h : ∀ g, w (g * u) = w g) (a g) : dr a w (g * u) = dr a w g := by
  have (x : GL (Fin r) ℂ) : g * u * complexPlaceInclusion₂ a.1 x = g * complexPlaceInclusion₂ a.1 x * u := by rw [mul_assoc, mul_assoc, archimedeanEmbedding_mul, proj_congr₂ hu, map_one, inv_one, one_mul, mul_one]
  simp only [dr, RamanujanSelberg.lie, this, h]

variable {j : ℕ} {B B' : ℝ}

theorem sobolev_zero_iff : Z.Sob 0 B w ↔ Continuous w ∧ eLpNorm w 2 (Z.μ.restrict Z.D) ≤ .ofReal B := by simp [Fix.Sob, der]
theorem continuous_eLpNorm_le_of_sobolev (h : Z.Sob j B w) : Continuous w ∧ eLpNorm w 2 (Z.μ.restrict Z.D) ≤ .ofReal B := (h [] j.zero_le).imp id And.left
theorem der_snoc (l) (a : LieAlgebraBasisIndex k r) : der (l ++ [a]) w = der l (dr a w) := List.foldr_append ..

theorem hasD_and_sobolev_dr (h : Z.Sob (j + 1) B w) (a) : HasLieDerivative a w (dr a w) ∧ Z.Sob j B (dr a w) :=
  ⟨fun g => ((h [] (Nat.zero_le _)).2.2 j.succ_pos a g).hasDerivAt, fun l hl => by
    simpa only [der_snoc, List.length_append, List.length_singleton, add_lt_add_iff_right] using h (l ++ [a]) (by simpa)⟩

theorem sobolev_succ (h : Continuous w ∧ eLpNorm w 2 (Z.μ.restrict Z.D) ≤ .ofReal B) (H : ∀ a, ∃ w', HasLieDerivative a w w' ∧ Z.Sob j B w') : Z.Sob (j + 1) B w := by
  choose w' d s using H
  intro l hl
  obtain rfl | ⟨l, a, rfl⟩ := l.eq_nil_or_concat'
  · exact ⟨h.1, h.2, fun _ a g => (d a g).differentiableAt⟩
  · simpa only [der_snoc, (d a).eq, List.length_append, List.length_singleton, add_lt_add_iff_right] using s a l (by simpa using hl)

theorem sobolev_sum {ι : Type} [Fintype ι] {w : ι → RamanujanSelberg.G k r → ℂ} (h : ∀ i, Z.Sob j B (w i)) : Z.Sob j (Fintype.card ι * B) (∑ i, w i) := by
  have base {j} {w : ι → RamanujanSelberg.G k r → ℂ} (h : ∀ i, Z.Sob j B (w i)) :
      Continuous (∑ i, w i) ∧ eLpNorm (∑ i, w i) 2 (Z.μ.restrict Z.D) ≤ .ofReal (Fintype.card ι * B) :=
    ⟨by rw [Finset.sum_fn]; exact continuous_finset_sum _ fun i _ => (continuous_eLpNorm_le_of_sobolev (h i)).1,
      (CompatibilityTheory.MeasureTheory.eLpNorm_sum_le (fun i _ => (continuous_eLpNorm_le_of_sobolev (h i)).1.aestronglyMeasurable) one_le_two).trans
        ((Finset.sum_le_sum fun i _ => (continuous_eLpNorm_le_of_sobolev (h i)).2).trans (by simp [ENNReal.ofReal_mul]))⟩
  induction j generalizing w with
  | zero => exact sobolev_zero_iff.2 (base h)
  | succ j ih =>
    refine sobolev_succ (base h) fun a => ⟨_, fun g => ?_, ih fun i => (hasD_and_sobolev_dr (h i) a).2⟩
    simp only [Finset.sum_apply]; exact .fun_sum fun i _ => (hasD_and_sobolev_dr (h i) a).1 g

theorem l2_lieDerivative (hw : Z.L2 Sg w) (s : Z.Sob (j + 1) B w) (a) : Z.L2 Sg (dr a w) :=
  have b := continuous_eLpNorm_le_of_sobolev (hasD_and_sobolev_dr s a).2
  ⟨b.1, fun γ g => by simp only [dr, RamanujanSelberg.lie, mul_assoc, hw.2.1],
    fun v p x q => dr_mul_eq_of_invariant (u := RamanujanSelberg.finitePlaceEmbedding v x) (fun i j => add_zero ((1 : RamanujanSelberg.G k r).val i j).1) (hw.2.2.1 v p x q) a,
    memLp_iff.2 (b.2.trans_lt ENNReal.ofReal_lt_top)⟩

theorem inH_lieDerivative (hw : Z.InPoincareClosure Sg w) (s : Z.Sob (j + 1) B w) (a) : Z.InPoincareClosure Sg (dr a w) := by
  have l := l2_lieDerivative (l2 hw) s a
  obtain ⟨H, cl, mem⟩ := exists_space Z Sg
  obtain ⟨T, -, hT, -⟩ := exists_orbit (l2 hw)
  obtain ⟨S, cS, hS, -⟩ := exists_orbit l
  refine (mem _ (S (flow a 0)) l ((hS _).mono fun g e => by rw [e]; simp only [flow, ex_zero, map_one, mul_one])).1 ?_
  have : T2Space (RamanujanSelberg.G k r) := by
    first
      | exact Units.instT2Space
      | exact
          have : T2Space (InfiniteAdeleRing k) := Pi.t2Space
          have : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := RestrictedProduct.instT2Space
          have : T2Space (AdeleRing (𝓞 k) k) := Prod.t2Space
          have : T2Space (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 k) k)) := Pi.t2Space
          Units.instT2Space
  have : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  exact deriv_mem (T := fun t => T (flow a t)) (S := fun t => S (flow a t)) (cS.comp (flow_cont a)) (fun _ => hT _) (fun _ => hS _)
    (l.1.comp (continuous_snd.mul ((flow_cont a).comp continuous_fst))) (hasD_and_sobolev_dr s a).1.all H cl
    fun t => have h := inH_rightTranslate_archimedean hw (archimedean_jC a.1 (ex a.X t)); (mem _ _ (l2 h) (hT _)).2 h

theorem l2_R (hw : Z.L2 Sg w) (t : IsAdelicTestFunction₂ Sg β) : Z.L2 Sg (Z.R β w) := by
  obtain ⟨T, -, -, int⟩ := exists_orbit hw
  refine ⟨r_cont (t.1 []).1 t.2.2.1 hw.1, fun γ g => by simp only [Fix.R, mul_assoc, hw.2.1], fun v p x q g => ?_,
    (Lp.memLp _).ae_eq (int β (t.1 []).1 t.2.2.1)⟩
  refine integral_congr_ae (.of_forall fun h => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => ?_))
  have m := (t.2.2.2.2 v p).1 h ne
  rw [mul_assoc, jFin_mul, ← mul_assoc, hw.2.2.1 v p _ (mul_mem (mul_mem (inv_mem m) q) m)]

def ad (a : LieAlgebraBasisIndex k r) (b : Fin r × Fin r × Bool) (h : RamanujanSelberg.G k r) : ℂ := coord b ((pr a.1 h)⁻¹.1 * gen a.2 * (pr a.1 h).1)

theorem ad_cont (a : LieAlgebraBasisIndex k r) (b) : Continuous (ad a b) := Complex.continuous_ofReal.comp ((coord b).continuous_of_finiteDimensional.comp
  (((Units.continuous_coe_inv.mul continuous_const).mul Units.continuous_val).comp (continuous_archimedeanProjection _)))

theorem hasLieDerivative_rightTranslate (s : Z.Sob (j + 1) B w) (a h) : HasLieDerivative a (fun g => w (g * h)) fun g => ∑ b, ad a b h * dr (a.1, b) w (g * h) := fun g => by
  have := hasDerivAt_conj (fun u => w (g * h * complexPlaceInclusion₂ a.1 u)) (fun b u => dr (a.1, b) w (g * h * complexPlaceInclusion₂ a.1 u))
    (fun b => (continuous_eLpNorm_le_of_sobolev (hasD_and_sobolev_dr s _).2).1.comp (continuous_const.mul (continuous_archimedeanEmbedding _)))
    (fun b u t => by simp only [map_mul, ← mul_assoc]; exact (hasD_and_sobolev_dr s (a.1, b)).1.all _ t) (pr a.1 h) (gen a.2)
  simp only [map_one, mul_one, mul_assoc g, ← archimedeanEmbedding_mul] at this ⊢
  exact this

theorem hasLieDerivative_convolution (s : Z.Sob (j + 1) B w) (c : Continuous β) (cs : HasCompactSupport β) (a) :
    HasLieDerivative a (Z.R β w) fun g => ∑ b, Z.R (β * ad a b) (dr (a.1, b) w) g := fun g => by
  have c0 := (continuous_eLpNorm_le_of_sobolev s).1
  have c1 (b) := (continuous_eLpNorm_le_of_sobolev (hasD_and_sobolev_dr s (a.1, b)).2).1
  have c2 : Continuous fun x : ℝ × RamanujanSelberg.G k r => g * flow a x.1 * x.2 := (continuous_const.mul ((flow_cont a).comp continuous_fst)).mul continuous_snd
  have : T2Space (RamanujanSelberg.G k r) := by
    first
      | exact Units.instT2Space
      | exact
          have : T2Space (InfiniteAdeleRing k) := Pi.t2Space
          have : T2Space (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := RestrictedProduct.instT2Space
          have : T2Space (AdeleRing (𝓞 k) k) := Prod.t2Space
          have : T2Space (Matrix (Fin r) (Fin r) (AdeleRing (𝓞 k) k)) := Pi.t2Space
          Units.instT2Space
  have : LocallyCompactSpace (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.lcG
  have : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
  refine (hasDerivAt_int (μ := Z.μ) c cs (F := fun t h => w (g * flow a t * h)) (D := fun t h => ∑ b, ad a b h * dr (a.1, b) w (g * flow a t * h))
    (c0.comp c2) (continuous_finset_sum _ fun b _ => ((ad_cont a b).comp continuous_snd).mul ((c1 b).comp c2))
    fun h => (hasLieDerivative_rightTranslate s a h).all g).congr_deriv ?_
  simp only [flow, ex_zero, map_one, mul_one, Finset.mul_sum, Fix.R, Pi.mul_apply, mul_assoc]
  exact integral_finset_sum _ fun b _ => (c.mul ((ad_cont a b).mul ((c1 b).comp (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport cs.mul_right

theorem eventually_sobolev_approximateIdentity {L : ℕ} {α : ℕ → RamanujanSelberg.G k r → ℂ} (c : ∀ i, Continuous (α i)) (cs : ∀ i, HasCompactSupport (α i)) (i1 : ∀ i, ∫ g, α i g ∂Z.μ = 1)
    (i2 : ∀ i, ∫ g, ‖α i g‖ ∂Z.μ = 1) (H : ∀ V ∈ 𝓝 (1 : RamanujanSelberg.G k r), ∀ᶠ i in atTop, ∀ g, α i g ≠ 0 →
      ∃ a ∈ V, (∀ p, pr p g = pr p a) ∧ ∀ w, Z.L2 Sg w → ArtinGalois.AdelicMeasuresSpectralDensities.Lev L w → ∀ x, w (x * g) = w (x * a))
    (hw : Z.L2 Sg w) (lev : ArtinGalois.AdelicMeasuresSpectralDensities.Lev L w) (s : Z.Sob j B w) (m : RamanujanSelberg.G k r → ℂ) (cm : Continuous m) (hm : ∀ g a, (∀ p, pr p g = pr p a) → m g = m a)
    {e : ℝ} (he : 0 < e) (hr : 0 < r) : ∀ᶠ i in atTop, Z.Sob j e (Z.R (α i * m) w - m 1 • w) := by
  induction j using Nat.strong_induction_on generalizing w m e with | _ j ih
  obtain ⟨V, hV, nr⟩ := near hw cm he
  have base := (H V hV).mono fun i h => And.intro ((r_cont (Z := Z) ((c i).mul cm) (cs i).mul_right hw.1).sub (hw.1.const_smul (m 1)))
    (nr _ (c i) (cs i) (i1 i) (i2 i) fun g ne => (h g ne).imp fun a x => ⟨x.1, hm _ _ x.2.1, x.2.2 w hw lev⟩)
  obtain _ | j := j
  · exact base.mono fun _ => sobolev_zero_iff.2
  have pos : (0 : ℝ) < Fintype.card (Fin r × Fin r × Bool) := Nat.cast_pos.2 (by simp [hr])
  have I (a : LieAlgebraBasisIndex k r) (b) := ih j j.lt_succ_self (l2_lieDerivative hw s (a.1, b))
    (fun u p q => dr_mul_eq_of_invariant (fun i j => (p i j).trans (apply_ite Prod.fst (i = j) (1 : RamanujanSelberg.Ad k) 0).symm) (lev u p q) _) (hasD_and_sobolev_dr s _).2
    (m * ad a b) (cm.mul (ad_cont a b)) (fun g h e => by simp only [Pi.mul_apply, ad, hm g h e, e]) (div_pos he pos)
  filter_upwards [base, eventually_all.2 fun a => eventually_all.2 (I a)] with i b h
  refine sobolev_succ b fun a => ?_
  have := sobolev_sum (h a)
  rw [mul_div_cancel₀ _ pos.ne'] at this
  refine ⟨_, fun g => ?_, this⟩
  have := (hasLieDerivative_convolution s (β := α i * m) ((c i).mul cm) (cs i).mul_right a g).fun_sub ((hasLieDerivative_rightTranslate s a 1 g).const_mul (m 1))
  simpa only [mul_one, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] using this

end SmoothApproximation
open SmoothApproximation
attribute [local instance] Fix.h

theorem stableUnderDerivativesClaim_holds : ArtinGalois.BaseChangeLemmaOfInputs.StableUnderDerivativesClaim := fun k _ _ _ r Z _ Sg w l B hw s => by
  induction l using List.reverseRecOn generalizing w with
  | nil => exact hw
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton] at s
    rw [der_snoc]; exact ih _ (inH_lieDerivative hw s a) (hasD_and_sobolev_dr s a).2

theorem CAppr0_holds : ArtinGalois.BaseChangeLemmaOfInputs.CAppr0 := fun k _ _ _ r Z _ Sg w hw => ⟨fun _ => l2_R hw, fun e he => by
  obtain ⟨V, hV, nr⟩ := near hw (m := 1) continuous_const he
  obtain ⟨α, t, i1, i2, H⟩ := exists_bump₀ Z Sg hV
  exact ⟨α, t, by simpa using nr α (t.1 []).1 t.2.2.1 i1 i2 fun g ne => (H g ne).imp fun a x => ⟨x.1, rfl, x.2 w hw⟩⟩⟩

theorem Appr_holds : Appr := fun k _ _ _ r Z hr Sg L hL _ => by
  have := (ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)) |> @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _
  have := FirstCountableTopology.nhds_generated_countable (1 : RamanujanSelberg.G k r)
  obtain ⟨V, hV⟩ := (𝓝 (1 : RamanujanSelberg.G k r)).exists_antitone_basis
  choose α t i1 i2 lev H using fun i => exists_bump Z Sg (hV.mem i) hL
  have c (i) : Continuous (α i) := ((t i).1 []).1
  have cs (i) := (t i).2.2.1
  refine ⟨α, fun i => ⟨t i, lev i, _, p_l2 Z (c i).star ((cs i).comp_left (star_zero ℂ)) fun v p x q g => congrArg star (((t i).2.2.2.2 v p).2 x q g),
    fun w => p_adj Z (c i) (cs i)⟩, fun w j B hw lv s e he => ?_⟩
  refine (eventually_sobolev_approximateIdentity c cs i1 i2 (fun W hW => (hV.eventually_subset hW).mono fun i sub g ne => (H i g ne).imp fun a x => ⟨sub x.1, proj_congr₂ x.2.2.1, x.2.2.2⟩)
    hw lv s 1 continuous_const (fun _ _ _ => rfl) he hr).mono fun i h => ⟨by simpa using h, fun inH => ?_⟩
  obtain ⟨S, cl, mem⟩ := exists_space Z Sg
  obtain ⟨T, -, hT, int⟩ := exists_orbit hw
  refine (mem _ _ (l2_R hw (t i)) (int _ (c i) (cs i))).1 (integral_mem S cl fun g => ?_)
  by_cases ne : α i g = 0
  · rw [ne, zero_smul]; exact S.zero_mem
  obtain ⟨a, -, ha, -, e⟩ := H i g ne
  have h := inH_rightTranslate_archimedean inH ha
  simp only [← e w hw lv] at h
  exact S.smul_mem _ ((mem _ _ (l2 h) (hT g)).2 h)

theorem approximate_identities : ArtinGalois.BaseChangeLemmaOfInputs.ApproximationOfKernel := fun _ _ => Appr_holds

end ArtinSoluble.X.A12.P3
