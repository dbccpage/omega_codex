import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.PlaneWave

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum.Induce
open NumberField IsDedekindDomain MeasureTheory Matrix Chevalley Cartan
open scoped AdeleRing
variable {ι n m R S E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R] [CommRing S]
  [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n) (F : Chevalley C m) {v : HeightOneSpectrum (𝓞 E)} {g : ι → ℂˣ}

def sum : Chevalley C (n ⊕ m) where
  wt := Sum.elim G.wt F.wt
  span_wt := top_le_iff.1 (F.span_wt.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)))
  e i := fromBlocks (G.e i) 0 0 (F.e i)
  f i := fromBlocks (G.f i) 0 0 (F.f i)
  wt_e i := by simpa using ⟨G.wt_e i, F.wt_e i⟩
  wt_f i := by simpa using ⟨G.wt_f i, F.wt_f i⟩
  lie i j := by
    simp only [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [← sub_eq_add_neg, G.lie, F.lie]
    split_ifs <;> ext (a | a) (b | b) <;> simp [diagonal_apply]
  dvd_e i := ((G.divided_e i).blocks (F.divided_e i)).dvd
  dvd_f i := ((G.divided_f i).blocks (F.divided_f i)).dvd
  exists_form := by
    obtain ⟨⟨B, p, h⟩, B', p', h'⟩ := And.intro G.exists_form F.exists_form
    exact ⟨_, posDef_blocks p p', by simp [fromBlocks_transpose, fromBlocks_multiply, h, h']⟩

def IsCorner (j : n → m) (Y : Matrix n n R) (X : Matrix m m R) : Prop := X.submatrix j j = Y ∧ ∀ a, ∀ b ∉ Set.range j, X (j a) b = 0

structure IsSummand (j : n → m) : Prop where
  injective : j.Injective
  wt (a) : F.wt (j a) = G.wt a
  exp {R : Type} [CommRing R] (i) (c : R) : IsCorner j (exp (G.e i) c) (exp (F.e i) c) ∧ IsCorner j (exp (G.f i) c) (exp (F.f i) c)

theorem isSummand_inl : IsSummand G (sum G F) .inl :=
  ⟨Sum.inl_injective, fun _ => rfl, by simp [sum, exp_blocks, divided_e, divided_f, IsCorner, ← Matrix.ext_iff]⟩

theorem isSummand_inr : IsSummand F (sum G F) .inr :=
  ⟨Sum.inr_injective, fun _ => rfl, by simp [sum, exp_blocks, divided_e, divided_f, IsCorner, ← Matrix.ext_iff]⟩

variable {G F}

theorem cosetSum_equiv {A B : Type} [Group A] [Group B] {I : Subgroup A} {J : Subgroup B} (e : A ≃* B) (mem : ∀ x, e x ∈ J ↔ x ∈ I) (x)
    {f : B → ℂ} (h : ∀ y, ∀ k ∈ J, f (y * k) = f y) : cosetSum J (e x) f = cosetSum I x fun y => f (e y) := by
  let ε : A ⧸ I ≃ B ⧸ J := Quotient.congr e (by simp [QuotientGroup.leftRel_apply, ← mem])
  have mk (y : A) : ε y = e y := rfl
  have : MulAction.orbit J (e x : B ⧸ J) = ε '' MulAction.orbit I (x : A ⧸ I) := by
    ext
    simp [MulAction.orbit, e.surjective.exists, mem, ε.eq_symm_apply, mk]
  rw [cosetSum, this, finsum_mem_image ε.injective.injOn]
  exact finsum_mem_congr rfl fun y _ => .trans (by rw [← mk, QuotientGroup.out_eq']) (apply_out (h (e y.out)))

theorem inSpectrum_of_hom (α : G.points 𝔸[E] ≃* F.points 𝔸[E]) (β : G.points (v.adicCompletion E) ≃* F.points (v.adicCompletion E)) (meas : Measurable α)
    (rational : ∀ x, α x ∈ F.rational E ↔ x ∈ G.rational E) (integral : ∀ x, β x ∈ F.integral v ↔ x ∈ G.integral v)
    (place : ∀ x, α (G.place v x) = F.place v (β x)) (busemann : ∀ x, F.busemann v (β x) = G.busemann v x) (h : F.InSpectrum v g) : G.InSpectrum v g := by
  obtain ⟨ε, mε, equi⟩ : ∃ ε : G.Space E → F.Space E, Measurable ε ∧ ∀ x ω, ε (x • ω) = α x • ε ω := by
    refine ⟨fun ω => α (Arithmetic.sec _ ω), QuotientGroup.continuous_mk.measurable.comp (meas.comp Arithmetic.measurable_sec), fun x ω => ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← map_inv, ← map_mul, ← map_mul, rational, ← QuotientGroup.eq, ← smul_eq_mul,
      ← MulAction.Quotient.smul_mk, Arithmetic.mk_sec, Arithmetic.mk_sec]
  have : SMulInvariantMeasure (F.points 𝔸[E]) _ ((G.measure E).map ε) := ⟨α.surjective.forall.2 fun x s ms => by
    rw [Measure.map_apply mε ms, Measure.map_apply mε (measurable_const_smul _ ms), ← measure_preimage_smul _ x (ε ⁻¹' s)]
    simp only [Set.preimage_preimage, equi]⟩
  have : IsProbabilityMeasure ((G.measure E).map ε) := ⟨by simp [Measure.map_apply mε]⟩
  have pres : MeasurePreserving ε (G.measure E) (F.measure E) := ⟨mε, F.eq_measure _⟩
  obtain ⟨μ, f, _, _, wave, h⟩ := h
  obtain rfl := F.eq_measure μ
  obtain rfl := wave.eq
  refine ⟨G.measure E, _, inferInstance, inferInstance, G.isPlaneWave v g, fun S δ pos => ?_⟩
  obtain ⟨φ, mφ, one, fixed, near⟩ := h (S.map ⟨β, β.injective⟩) δ pos
  refine ⟨φ ∘ ε, mφ.comp mε, (eLpNorm_comp_measurePreserving mφ.aestronglyMeasurable pres).trans one,
    fun k p ω => by simp only [Function.comp_apply, equi, place, fixed _ ((integral k).2 p)], fun x p => ?_⟩
  refine lt_of_eq_of_lt (.trans (congrArg (eLpNorm · 2 _) (funext fun ω => ?_))
    (eLpNorm_comp_measurePreserving (measurable_error F v (F.planeWave v g) mφ (β x)).aestronglyMeasurable pres)) (near _ (Finset.mem_map_of_mem _ p))
  simp only [Function.comp_apply, error, show G.hecke v = cosetSum (G.integral v) from rfl, show F.hecke v = cosetSum (F.integral v) from rfl]
  rw [cosetSum_equiv β integral x (F.planeWave_mul_integral v g), cosetSum_equiv β integral x fun y k q => ?_]
  · simp only [equi, place, map_inv β, planeWave, busemann]
    rfl
  · rw [_root_.mul_inv_rev, map_mul, mul_smul, fixed _ (inv_mem q)]

instance instIsReducedAdeleRingRingOfIntegers : IsReduced 𝔸[E] := ⟨fun _ h => Prod.ext (funext fun w => (h.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))).eq_zero)
  (Subtype.ext (funext fun v => (h.map (GaussianFoundations.Ideles.ev v)).eq_zero))⟩

namespace IsSummand
variable {j : n → m} (h : IsSummand G F j)
include h

theorem mul {Y Y' X} {X' : Matrix m m R} (p : IsCorner j Y X) (q : IsCorner j Y' X') : IsCorner j (Y * Y') (X * X') := by
  have e (a b) : ∑ c, X (j a) (j c) * X' (j c) b = (X * X') (j a) b :=
    Fintype.sum_of_injective j h.injective _ _ (fun c no => by simp [p.2 a c no]) fun _ => rfl
  exact ⟨p.1 ▸ q.1 ▸ Matrix.ext fun a b => (e a (j b)).symm, fun a b no => by simp [← e, q.2 _ b no]⟩

theorem exists_corner : (∀ x ∈ F.points R, ∃ y ∈ G.points R, IsCorner j y.1 x.1) ∧ ∀ y ∈ G.points R, ∃ x ∈ F.points R, IsCorner j y.1 x.1 := by
  have one : IsCorner j 1 (1 : Matrix m m R) := ⟨submatrix_one _ h.injective, fun a b no => one_apply_ne fun e => no ⟨a, e⟩⟩
  have x (i) (c : R) : IsCorner j (G.x (C.simple i) c).1 (F.x (C.simple i) c).1 := by simpa only [coe_x, E_simple] using (h.exp i c).1
  have N (i) : IsCorner j (G.N i : GL n R).1 (F.N i).1 := h.mul (h.mul (h.exp i 1).1 (h.exp i (-1)).2) (h.exp i 1).1
  constructor <;> exact fun _ p => points_induction _ p ⟨1, one_mem _, one⟩ (fun _ i c ⟨_, p, q⟩ => ⟨_, mul_mem p (x_mem _ (C.simple i) c), h.mul q (x i c)⟩)
    fun _ i ⟨_, p, q⟩ => ⟨_, mul_mem p (N_mem _ i), h.mul q (N i)⟩

variable (R) in
theorem exists_proj : ∃ φ : F.points R →* G.points R, ∀ x, (φ x).1.1 = x.1.1.submatrix j j := by
  choose y mem p using fun x : F.points R => h.exists_corner.1 x.1 x.2
  exact ⟨.mk' (fun x => ⟨y x, mem x⟩) fun a b => Subtype.ext (Units.ext ((p _).1.symm.trans (h.mul (p a) (p b)).1)), fun x => (p x).1.symm⟩

variable (R) in
def proj : F.points R →* G.points R := (h.exists_proj R).choose

theorem proj_apply (x a b) : (h.proj R x).1.1 a b = x.1.1 (j a) (j b) := congr($((h.exists_proj R).choose_spec x) a b)

theorem proj_map (f : R →+* S) (x) : h.proj S (F.mapPoints f x) = G.mapPoints f (h.proj R x) := by ext; simp [proj_apply]

theorem eq_one {K : Type} [Field K] {x} (e : h.proj K x = 1) : x = 1 := by
  suffices ∀ ν, C.IsRegular ν → x.1 ∈ F.U K ν from
    Subtype.ext (F.eq_one_of_mem _ (this _ C.isRegular_reg.neg) (F.U_le_P _ (this _ C.isRegular_reg)))
  intro ν r
  obtain ⟨u, p, w, z, u', q, eq⟩ := F.bruhat r r x.2
  have diag (a) : (F.lift w * F.torus z).1 (j a) (j a) = 1 := by
    let s : F.points K := ⟨_, F.U_le_points _ (inv_mem p)⟩
    let t : F.points K := ⟨_, F.U_le_points _ (inv_mem q)⟩
    have := congr($(show h.proj K (s * x * t) = h.proj K (s * t) by simp [e]).1.1 a a)
    rw [proj_apply, proj_apply, show (s * x * t).1 = F.lift w * F.torus z by simp [s, t, eq, mul_assoc]] at this
    exact this.trans (((F.mem_U _).1 (mul_mem (inv_mem p) (inv_mem q))).2.diag _)
  obtain rfl : w = 1 := Weyl.ext (G.mem_of_wt (w.wt.toAddMonoidHom.eqLocus (.id _)) fun a =>
    h.wt a ▸ (F.wt_lift (R := K) w _ _ fun e => by simpa [coe_torus, e] using diag a).symm)
  obtain ⟨y, l⟩ := F.lift_one (R := K)
  rw [l, ← map_mul] at diag
  have : y * z = 1 := G.torus_injective (Units.ext (by simpa [-map_mul, coe_torus, h.wt, funext_iff] using diag))
  rw [eq, l, mul_assoc u, ← map_mul, this, map_one, mul_one]
  exact mul_mem p q

variable (R) in
def equiv [IsReduced R] : F.points R ≃* G.points R := .ofBijective (h.proj R) <| by
  refine ⟨(injective_iff_map_eq_one _).2 fun x e => ?_, fun y => ?_⟩
  · ext a b
    refine sub_eq_zero.1 (nilpotent_iff_mem_prime.2 fun P _ => Ideal.algebraMap_residueField_eq_zero.1 ?_).eq_zero
    have := (h.eq_one (x := F.mapPoints (algebraMap R P.ResidueField) x) (by simp [proj_map, e])).trans (F.mapPoints (algebraMap R _)).map_one.symm
    exact (map_sub _ _ _).trans (sub_eq_zero.2 congr($this.1.1 a b))
  · obtain ⟨x, p, q⟩ := h.exists_corner.2 y.1 y.2
    exact ⟨⟨x, p⟩, by ext; simp [proj_apply, ← q.1]⟩

theorem proj_mem [IsReduced R] [IsReduced S] (f : R →+* S) (x) :
    (h.proj S x).1 ∈ (G.points R).map (GeneralLinearGroup.map f) ↔ x.1 ∈ (F.points R).map (GeneralLinearGroup.map f) := by
  refine ⟨fun ⟨y, p, e⟩ => ?_, fun ⟨y, p, e⟩ => ?_⟩
  · obtain ⟨z, q : h.proj R z = _⟩ := (h.equiv R).surjective ⟨y, p⟩
    exact ⟨z, z.2, congr($((h.equiv S).injective ((h.proj_map f z).trans (q ▸ Subtype.ext e))).1)⟩
  · obtain rfl : F.mapPoints f ⟨y, p⟩ = x := Subtype.ext e
    exact h.proj_map f _ ▸ ⟨_, Subtype.prop _, rfl⟩

theorem inSpectrum_iff : G.InSpectrum v g ↔ F.InSpectrum v g := by
  have meas : MeasurableEmbedding (h.equiv 𝔸[E]) := by
    have := Maass.Adelic.AdelicHaarMeasure.polish (G := F.points 𝔸[E])
    refine Continuous.measurableEmbedding (G.isClosedEmbedding_points.continuous_iff.2 ?_) (h.equiv _).injective
    exact (F.isClosedEmbedding_points.continuous.matrix_submatrix j j).congr fun x => (Matrix.ext (h.proj_apply x)).symm
  have rational (x) : h.equiv _ x ∈ G.rational E ↔ x ∈ F.rational E := h.proj_mem _ x
  have integral (x) : h.equiv _ x ∈ G.integral v ↔ x ∈ F.integral v := h.proj_mem _ x
  have place (x) : h.equiv _ (F.place v x) = G.place v (h.equiv _ x) := Subtype.ext (Units.ext (Matrix.ext fun a b => by
    simp only [equiv, MulEquiv.ofBijective_apply, proj_apply, coe_place, Arithmetic.matrixAt_apply, h.injective.eq_iff]))
  have busemann (x) : G.busemann v (h.equiv _ x) = F.busemann v x := by
    obtain ⟨u, p, k, q, e⟩ := F.busemann_spec v x
    generalize F.busemann v x = μ at *
    refine busemann_eq ((integral k).2 q) ((G.mem_U _).2 ⟨G.points_le_scheme (h.proj _ u).2, fun a b lt => ?_⟩) (valued_disc v) ?_
    · simpa [proj_apply, one_apply, h.injective.eq_iff] using ((F.mem_U _).1 p).2 (j a) (j b) (by rwa [h.wt, h.wt])
    · rw [e, map_mul, map_mul, show h.equiv _ (F.transl v μ) = G.transl v μ from Subtype.ext (Units.ext (Matrix.ext fun a b =>
        (h.proj_apply _ a b).trans (by simp only [coe_transl, coe_cochar, diagonal_apply, h.injective.eq_iff, h.wt])))]
      rfl
  have back : Measurable (h.equiv 𝔸[E]).symm := fun s ms => (h.equiv 𝔸[E]).image_eq_preimage_symm s ▸ meas.measurableSet_image.2 ms
  generalize h.equiv 𝔸[E] = α at *
  generalize h.equiv (v.adicCompletion E) = β at *
  exact ⟨inSpectrum_of_hom α β meas.measurable rational integral place busemann, inSpectrum_of_hom α.symm β.symm back (by simp [← rational])
    (by simp [← integral]) (by simp [α.symm_apply_eq, place]) (by simp [← busemann])⟩

end IsSummand

theorem _root_.ArthurParameters.Chevalley.InSpectrum.congr (h : G.InSpectrum v g) (F : Chevalley C m) : F.InSpectrum v g :=
  (isSummand_inr G F).inSpectrum_iff.2 ((isSummand_inl G F).inSpectrum_iff.1 h)

end ArthurParameters.Spectrum.Induce
