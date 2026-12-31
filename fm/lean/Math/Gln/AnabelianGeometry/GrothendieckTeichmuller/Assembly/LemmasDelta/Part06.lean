import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01

noncomputable section
open Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.X.D

theorem rep_unique_of_eq {X J : Type} [TopologicalSpace X] {l l' : C(X, M J)} {h h' : X → J → ℂ} (a : Rep l h) (b : Rep l' h')
    (e : ∀ x j, h x j = h' x j) : l = l' := by
  ext x
  obtain ⟨n, h1, h2⟩ := a x
  obtain ⟨n', h3, h4⟩ := b x
  rw [h2, h4, show n = n' from Subtype.ext (by rw [h1, h3]; exact funext (e x))]

theorem exists_rep_of_continuous_injective {X J : Type} [TopologicalSpace X] {h : X → J → ℂ} (c : Continuous h)
    (i : ∀ x, Function.Injective (h x)) : ∃ l : C(X, M J), Rep l h :=
  ⟨mk.comp ⟨fun x => ⟨h x, i x⟩, c.subtype_mk _⟩, fun x => ⟨⟨h x, i x⟩, rfl, rfl⟩⟩

theorem cv_congr₂ {J : Type} {h h' : ℝ → J → ℂ} {g} (a : Cv h g) (e : ∀ x j, h x j = h' x j) : Cv h' g := by
  rwa [← show h = h' from funext fun x => funext (e x)]

section
variable {K : Type} [Field K]

theorem fv_sub₂ {R : Type} [Field R] (ι : K →+* R) (g g' : SurfaceForm₂ K) (z) :
    fv ι (g - g') z = fv ι g z - fv ι g' z := by
  simp only [fv, Prod.fst_sub, Prod.snd_sub, map_sub, eval₂_sub]; ring

theorem map_fv_eq_fv_comp {R R' : Type} [Field R] [Field R'] (ι : K →+* R) (ρ : R →+* R') (g : SurfaceForm₂ K) (z) :
    ρ (fv ι g z) = fv (ρ.comp ι) g (ρ z.1, ρ z.2) := by
  simp [fv, hom_eval₂]

theorem continuous_fv (ι : K →+* ℂ) (g : SurfaceForm₂ K) : Continuous (fv ι g) := by
  unfold fv
  have := (g.2.2.continuous_eval₂ ι).comp (continuous_fst (X := ℂ) (Y := ℂ))
  exact Continuous.add (by fun_prop) this

theorem continuous_arc (a r : ℂ) (d : ℕ) : Continuous (arc a r d) := by unfold arc; fun_prop

theorem injective_fv_of_li {R I : Type} [Field R] {ι : K →+* R} {d Fo} {g : I → SurfaceForm₂ K} (h : IsFormTuple d Fo g) {z}
    (hz : ∀ g ∈ Fo, fv ι g z ≠ 0) : Function.Injective fun i => fv ι (g i) z := by
  intro i j e
  by_contra n
  exact hz _ (h.2 i j n) (by rw [fv_sub₂]; exact sub_eq_zero.2 e)

theorem hasDerivAt_fv_arc_zero (ι : K →+* ℂ) (g : SurfaceForm₂ K) (a r : ℂ) (d : ℕ) : HasDerivAt (fun z => fv ι g (arc a r d z))
    (r * (ι g.1 * a ^ d + (derivative g.2.2).eval₂ ι a)) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => a + r * z) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul r).const_add a
  have h2 := ((g.2.2.map ι).hasDerivAt (a + r * 0)).comp 0 h1
  have h3 := (((h1.const_mul (ι g.1)).add_const (ι g.2.1)).mul_const (a ^ d)).add h2
  convert h3 using 1 <;> try rfl
  · funext z; simp [fv, arc, eval_map]
  · simp [eval_map]; ring

variable {T J : Type} (ι : K →+* ℂ) {d : ℕ} {Fo : Set (SurfaceForm₂ K)} {τ : T → SurfaceForm₂ K}

def formTupleConf (h : IsFormTuple d Fo τ) : C(FormSurface ι Fo, PlaneConfiguration T) :=
  ⟨fun z => ⟨fun t => fv ι (τ t) z.1, injective_fv_of_li h z.2⟩,
    (continuous_pi fun t => (continuous_fv ι (τ t)).comp continuous_subtype_val).subtype_mk _⟩

def formTupleFibreSection (h : IsFormTuple d Fo τ) {c : SurfaceForm₂ K} (hc : IsFormTuple d Fo fun o : Option T => o.elim c τ) : C(FormSurface ι Fo, PuncturedLineFamily (formTupleConf ι h)) :=
  ⟨fun z => ⟨(z, fv ι c z.1), fun ⟨t, e⟩ => Option.some_ne_none t (injective_fv_of_li hc z.2 e)⟩,
    (continuous_id.prodMk ((continuous_fv ι c).comp continuous_subtype_val)).subtype_mk _⟩

def formTupleLinePoint (h : IsFormTuple d Fo τ) {c : SurfaceForm₂ K} (hc : IsFormTuple d Fo fun o : Option T => o.elim c τ) (z : FormSurface ι Fo) :
    PuncturedLine (formTupleConf ι h z) := ⟨fv ι c z.1, (formTupleFibreSection ι h hc z).2⟩

theorem rep_up_comp_formTupleFibreSection (h : IsFormTuple d Fo τ) {c : SurfaceForm₂ K} (hc : IsFormTuple d Fo fun o : Option T => o.elim c τ) :
    Rep ((PuncturedLineFamily.up _).comp (formTupleFibreSection ι h hc)) fun z o => fv ι (Option.elim o c τ) z.1 :=
  fun z => ⟨lineToConf _ (formTupleLinePoint ι h hc z), funext fun o => by cases o <;> rfl, rfl⟩

theorem exists_rep_on_formTupleConf (h : IsFormTuple d Fo τ) {A : J → K[X]} {β : J → SurfaceForm₂ K}
    (H : ∀ z : ℂ × ℂ, (∀ g ∈ Fo, fv ι g z ≠ 0) → ∀ r, (∀ t, r ≠ fv ι (τ t) z) →
      Function.Injective fun j => (A j).eval₂ ι z.1 * r + fv ι (β j) z) :
    ∃ φ : C(PuncturedLineFamily (formTupleConf ι h), M J), Rep φ fun w j => (A j).eval₂ ι w.1.1.1.1 * w.1.2 + fv ι (β j) w.1.1.1 := by
  refine exists_rep_of_continuous_injective (continuous_pi fun j => ?_) fun w => H _ w.1.1.2 _ fun t e => w.2 ⟨t, e.symm⟩
  exact ((((A j).continuous_eval₂ ι).comp (by fun_prop)).mul (by fun_prop)).add ((continuous_fv ι _).comp (by fun_prop))
end

variable {m : ProfiniteInt₃} {B : Fam} {K L : Type} [Field K] [Field L] [Algebra K L]

theorem rr_of_eq_pt (hb : Base) (pa : EquivariantTuples.PartnersExist) (s : InductionStepSetting m B K L) {T J : Type} [Finite T] [Finite J] [Nontrivial T]
    (F : T ↪ K) (a a' : PlaneConfiguration T) (ha : a = cf s.i F) (ha' : a' = cf s.σ F) (h : J → K[X])
    (hd : ∀ j, (h j).natDegree ≤ s.d) (l : C(PuncturedLine a, M J)) (l' : C(PuncturedLine a', M J))
    (hl : Rep l fun z j => (h j).eval₂ s.i z.1) (hl' : Rep l' fun z j => (h j).eval₂ s.σ z.1)
    (u v : K) (x y : PuncturedLine a) (x' y' : PuncturedLine a') (hx : x.1 = s.i u) (hy : y.1 = s.i v) (hx' : x'.1 = s.σ u)
    (hy' : y'.1 = s.σ v) (a1 a2 : Option T ↪ K) (a3 a4 : J ↪ K) (h1 : inc a x = pt s.i a1) (h2 : inc a y = pt s.i a2)
    (h3 : l x = pt s.i a3) (h4 : l y = pt s.i a4) :
    LinePathsCarriedTogether B l l' x y x' y' (s.γ _ a1) (s.γ _ a2) (s.γ _ a3) (s.γ _ a4) := by
  subst ha ha'
  intro p hp
  obtain ⟨p', ⟨hp', e⟩, -⟩ := (pa hb B K s.i s.σ s.E s.pre T F x y x' y' ⟨u, hx, hx'⟩ ⟨v, hy, hy'⟩).1 p hp
  refine ⟨p', hp', ?_, ?_⟩
  · rw [← e]; exact (s.gau.2 _ a1 a2 _ (h1 ▸ h2 ▸ P.map _ hp)).symm
  · rw [← s.qd T J F h hd l l' hl hl' u v x y x' y' hx hy hx' hy' p hp p' hp' e]
    exact (s.gau.2 _ a3 a4 _ (h3 ▸ h4 ▸ P.map _ hp)).symm

theorem formValue_arc_zero (s : InductionStepSetting m B K L) {ι : K →+* ℂ} {ρ : L →+* ℂ} (e : ρ.comp (algebraMap K L) = ι) (r : ℂ) (g : SurfaceForm₂ K) :
    fv ι g (arc (ρ s.α) r s.d 0) = ρ (val s g) := by
  rw [val, map_fv_eq_fv_comp, e]; simp [arc]

theorem ac_fv_arc (al : StandardLiftsSimpleZeros) (s : InductionStepSetting m B K L) {ι : K →+* ℂ} {ρ : L →+* ℂ} (e : ρ.comp (algebraMap K L) = ι) {r : ℂ}
    (hr : r ≠ 0) {Fo} (fi : IsFiniteFormSet s.d Fo)
    (hz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → ∀ g ∈ Fo, fv ι g (arc (ρ s.α) r s.d z) ≠ 0)
    {I T : Type} {k : I ↪ T} {S : I ↪ L} {τ : T → SurfaceForm₂ K} {c : SurfaceForm₂ K} (hc : IsFormTuple s.d Fo fun o : Option T => o.elim c τ)
    (h1 : val s c ∉ Set.range S) (h2 : ∀ i, val s (τ (k i)) = S i) (h3 : ∀ t, val s (τ t) ∈ Set.range S) :
    Ac k (fun z t => fv ι (τ t) (arc (ρ s.α) r s.d z)) (fun z => fv ι c (arc (ρ s.α) r s.d z)) := by
  refine ⟨⟨continuous_pi fun t => (continuous_fv _ _).comp (continuous_arc _ _ _), (continuous_fv _ _).comp (continuous_arc _ _ _)⟩,
    fun z a b => ?_, ?_, fun t => ?_, fun t t' n h => ?_⟩
  · convert injective_fv_of_li hc (hz z a b) using 2 with o
    cases o <;> rfl
  · rintro (_ | i) (_ | j) h <;>
      simp only [Option.elim, Function.comp, formValue_arc_zero s e, h2, ρ.injective.eq_iff, S.injective.eq_iff] at h
    · rfl
    · exact (h1 ⟨_, h.symm⟩).elim
    · exact (h1 ⟨_, h⟩).elim
    · rw [h]
  · obtain ⟨i, hi⟩ := h3 t
    exact ⟨i, by simp only [formValue_arc_zero s e, h2, hi]⟩
  · have hg := fi.2 _ (hc.2 (some t) (some t') (by simpa using n))
    simp only [formValue_arc_zero s e, ρ.injective.eq_iff] at h
    have := (al m B K L s).2.1 (τ t - τ t') hg.1 hg.2 (by rw [val, fv_sub₂]; exact sub_eq_zero.2 h)
    refine ⟨_, ?_, by simpa only [fv_sub₂] using hasDerivAt_fv_arc_zero ι (τ t - τ t') (ρ s.α) r s.d⟩
    refine mul_ne_zero hr ?_
    have h5 := (map_ne_zero ρ).2 this
    rw [map_add, map_mul, map_pow, aeval_def, hom_eval₂, e] at h5
    subst e
    exact h5

theorem exists_curve_circle_option {I T : Type} {k : I ↪ T} {τ w} (h : Ac k τ w) :
    ∃ z, Cv (fun s (o : Option T) => o.elim (w (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s))) z := by
  have c : Continuous fun s : unitInterval => unitCirclePoint₂ s := by unfold unitCirclePoint₂; fun_prop
  obtain ⟨l, hl⟩ := exists_rep_of_continuous_injective (h := fun (s : unitInterval) (o : Option T) => o.elim (w (unitCirclePoint₂ s)) (τ (unitCirclePoint₂ s)))
    (continuous_pi fun o => by
      cases o with
      | none => exact h.ct.2.comp c
      | some t => exact (continuous_apply t).comp (h.ct.1.comp c))
    fun s => h.inj _ (by simp [unitCirclePoint₂, Complex.norm_exp]) (Complex.exp_ne_zero _)
  exact ⟨_, l, hl, rfl⟩


structure AffineFormFamilyData (s : InductionStepSetting m B K L) (Fo : Set (SurfaceForm₂ K)) {I T J : Type} (k : I ↪ T) (S : I ↪ L) (h : J → L[X])
    (τ : T → SurfaceForm₂ K) (A : J → K[X]) (β : J → SurfaceForm₂ K) (c : Bool → SurfaceForm₂ K) (ν : Bool → J → SurfaceForm₂ K) : Prop where
  fi : IsFiniteFormSet s.d Fo
  lt : IsFormTuple s.d Fo τ
  lc : ∀ n, IsFormTuple s.d Fo fun o : Option T => o.elim (c n) τ
  h1 : ∀ n, val s (c n) ∉ Set.range S
  h2 : ∀ i, val s (τ (k i)) = S i
  h3 : ∀ t, val s (τ t) ∈ Set.range S
  h4 : ∀ j, h j = C (aeval s.α (A j)) * X + C (val s (β j))
  h5 : ∀ (ι : K →+* ℂ) z n j, fv ι (ν n j) z = (A j).eval₂ ι z.1 * fv ι (c n) z + fv ι (β j) z
  h6 : ∀ (ι : K →+* ℂ) z, (∀ g ∈ Fo, fv ι g z ≠ 0) → ∀ r, (∀ t, r ≠ fv ι (τ t) z) →
    Function.Injective fun j => (A j).eval₂ ι z.1 * r + fv ι (β j) z

variable {s : InductionStepSetting m B K L} {Fo : Set (SurfaceForm₂ K)} {I T J : Type} {k : I ↪ T} {S : I ↪ L} {h : J → L[X]}
  {τ : T → SurfaceForm₂ K} {A : J → K[X]} {β : J → SurfaceForm₂ K} {c : Bool → SurfaceForm₂ K} {ν : Bool → J → SurfaceForm₂ K}

theorem eval_eq_eval_mul_add_fv_arc_zero (D : AffineFormFamilyData s Fo k S h τ A β c ν) {ι : K →+* ℂ} {ρ : L →+* ℂ} (e : ρ.comp (algebraMap K L) = ι)
    (r x : ℂ) : (fun j => (h j).eval₂ ρ x) =
      fun j => (A j).eval₂ ι (arc (ρ s.α) r s.d 0).1 * x + fv ι (β j) (arc (ρ s.α) r s.d 0) := by
  funext j
  rw [formValue_arc_zero s e, D.h4, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, aeval_def, hom_eval₂, e]
  simp [arc]

def affineFormArcData (al : StandardLiftsSimpleZeros) (D : AffineFormFamilyData s Fo k S h τ A β c ν) {ι : K →+* ℂ} {ρ : L →+* ℂ}
    (e : ρ.comp (algebraMap K L) = ι) {r : ℂ} (hr : r ≠ 0)
    (hz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → ∀ g ∈ Fo, fv ι g (arc (ρ s.α) r s.d z) ≠ 0)
    (b : FormSurface ι Fo) (hb : b.1 = arc (ρ s.α) r s.d 1) (φ : C(PuncturedLineFamily (formTupleConf ι D.lt), M J))
    (hφ : Rep φ fun w j => (A j).eval₂ ι w.1.1.1.1 * w.1.2 + fv ι (β j) w.1.1.1)
    (l : C(PuncturedLine (cf ρ S), M J)) (hl : Rep l fun z j => (h j).eval₂ ρ z.1) (x y : PuncturedLine (cf ρ S))
    (hx : x.1 = ρ (val s (c true))) (hy : y.1 = ρ (val s (c false))) (ρ1 ρ2 ρ3 ρ4)
    (r1 : Cv (fun t i => fv ι (Option.elim (k.optionMap i) (c true) τ) (arc (ρ s.α) r s.d (1 - t))) ρ1)
    (r2 : Cv (fun t i => fv ι (Option.elim (k.optionMap i) (c false) τ) (arc (ρ s.α) r s.d (1 - t))) ρ2)
    (r3 : Cv (fun t j => fv ι (ν true j) (arc (ρ s.α) r s.d (1 - t))) ρ3)
    (r4 : Cv (fun t j => fv ι (ν false j) (arc (ρ s.α) r s.d (1 - t))) ρ4) : LimitSideData k J where
  τ z t := fv ι (τ t) (arc (ρ s.α) r s.d z)
  w z := fv ι (c true) (arc (ρ s.α) r s.d z)
  v z := fv ι (c false) (arc (ρ s.α) r s.d z)
  φ p j := (A j).eval₂ ι (arc (ρ s.α) r s.d p.1).1 * p.2 + fv ι (β j) (arc (ρ s.α) r s.d p.1)
  a1 := formTupleConf ι D.lt b
  a0 := cf ρ S
  x1 := formTupleLinePoint ι D.lt (D.lc true) b
  y1 := formTupleLinePoint ι D.lt (D.lc false) b
  x0 := x
  y0 := y
  l1 := φ.comp (PuncturedLineFamily.fib _ b)
  l0 := l
  z1 := (exists_curve_circle_option (ac_fv_arc al s e hr D.fi hz (D.lc true) (D.h1 _) D.h2 D.h3)).choose
  z2 := (exists_curve_circle_option (ac_fv_arc al s e hr D.fi hz (D.lc false) (D.h1 _) D.h2 D.h3)).choose
  ρ1 := ρ1
  ρ2 := ρ2
  ρ3 := ρ3
  ρ4 := ρ4
  ac := ⟨ac_fv_arc al s e hr D.fi hz (D.lc true) (D.h1 _) D.h2 D.h3,
    ac_fv_arc al s e hr D.fi hz (D.lc false) (D.h1 _) D.h2 D.h3⟩
  cφ := by
    have ca := (continuous_arc (ρ s.α) r s.d).comp (continuous_fst (X := ℂ) (Y := ℂ))
    refine ⟨continuous_pi fun j => ((((A j).continuous_eval₂ ι).comp ca.fst).mul continuous_snd).add
      ((continuous_fv ι _).comp ca), fun z a p hp => ?_⟩
    by_cases z0 : z = 0
    · subst z0
      obtain ⟨n, hn, -⟩ := hl ⟨p, fun ⟨i, hi⟩ => hp ⟨k i, by rw [← hi]; simp only [formValue_arc_zero s e, D.h2]; rfl⟩⟩
      have := n.2
      rw [hn] at this
      exact eval_eq_eval_mul_add_fv_arc_zero D e r p ▸ this
    · exact D.h6 ι _ (hz z a z0) p fun t ht => hp ⟨t, ht.symm⟩
  ha := by
    rw [← hb]
    refine ⟨rfl, funext fun i => ?_, rfl, rfl, by rw [formValue_arc_zero s e, hx], by rw [formValue_arc_zero s e, hy]⟩
    simp only [Function.comp, formValue_arc_zero s e, D.h2]; rfl
  hl := by
    refine ⟨fun p => ?_, fun p => ?_⟩
    · simp only [← hb]; exact hφ (PuncturedLineFamily.fib _ b p)
    · obtain ⟨n, h1, h2⟩ := hl p
      exact ⟨n, h1.trans (eval_eq_eval_mul_add_fv_arc_zero D e r p.1), h2⟩
  hz := ⟨(exists_curve_circle_option (ac_fv_arc al s e hr D.fi hz (D.lc true) (D.h1 _) D.h2 D.h3)).choose_spec,
    (exists_curve_circle_option (ac_fv_arc al s e hr D.fi hz (D.lc false) (D.h1 _) D.h2 D.h3)).choose_spec⟩
  hρ := ⟨cv_congr₂ r1 fun _ o => by cases o <;> rfl, cv_congr₂ r2 fun _ o => by cases o <;> rfl,
    cv_congr₂ r3 fun _ _ => D.h5 _ _ _ _, cv_congr₂ r4 fun _ _ => D.h5 _ _ _ _⟩

theorem formTupleLinePoint_square (hb : Base) (pa : EquivariantTuples.PartnersExist) (ts : TransportedSquare) (sq : EquivariantTuples.PartnerSquare) [Finite T] [Finite J] [Nontrivial T]
    (D : AffineFormFamilyData s Fo k S h τ A β c ν) (a : At s Fo)
    (φ : C(PuncturedLineFamily (formTupleConf s.i D.lt), M J)) (hφ : Rep φ fun w j => (A j).eval₂ s.i w.1.1.1.1 * w.1.2 + fv s.i (β j) w.1.1.1)
    (φ' : C(PuncturedLineFamily (formTupleConf s.σ D.lt), M J))
    (hφ' : Rep φ' fun w j => (A j).eval₂ s.σ w.1.1.1.1 * w.1.2 + fv s.σ (β j) w.1.1.1) {c1 c2 c3 c4}
    (m1 : s.IsMovedFormGauge a.y a.π a.π' (fun o : Option T => o.elim (c true) τ) c1)
    (m2 : s.IsMovedFormGauge a.y a.π a.π' (fun o : Option T => o.elim (c false) τ) c2)
    (m3 : s.IsMovedFormGauge a.y a.π a.π' (ν true) c3) (m4 : s.IsMovedFormGauge a.y a.π a.π' (ν false) c4) :
    LinePathsCarriedTogether B (φ.comp (PuncturedLineFamily.fib _ a.b)) (φ'.comp (PuncturedLineFamily.fib _ a.b')) (formTupleLinePoint _ D.lt (D.lc true) a.b)
      (formTupleLinePoint _ D.lt (D.lc false) a.b) (formTupleLinePoint _ D.lt (D.lc true) a.b') (formTupleLinePoint _ D.lt (D.lc false) a.b')
      c1 c2 c3 c4 := by
  obtain ⟨a1, f1, f1', e1, g1, g1', rfl⟩ := m1
  obtain ⟨a2, f2, f2', e2, g2, g2', rfl⟩ := m2
  obtain ⟨a3, f3, f3', e3, g3, g3', rfl⟩ := m3
  obtain ⟨a4, f4, f4', e4, g4, g4', rfl⟩ := m4
  obtain rfl := rep_unique_of_eq (rep_up_comp_formTupleFibreSection s.i D.lt (D.lc true)) g1 fun _ _ => rfl
  obtain rfl := rep_unique_of_eq (rep_up_comp_formTupleFibreSection s.σ D.lt (D.lc true)) g1' fun _ _ => rfl
  obtain rfl := rep_unique_of_eq (rep_up_comp_formTupleFibreSection s.i D.lt (D.lc false)) g2 fun _ _ => rfl
  obtain rfl := rep_unique_of_eq (rep_up_comp_formTupleFibreSection s.σ D.lt (D.lc false)) g2' fun _ _ => rfl
  obtain rfl : φ.comp (formTupleFibreSection s.i D.lt (D.lc true)) = f3 :=
    rep_unique_of_eq (fun z => hφ (formTupleFibreSection s.i D.lt (D.lc true) z)) g3 fun _ _ => (D.h5 _ _ _ _).symm
  obtain rfl : φ'.comp (formTupleFibreSection s.σ D.lt (D.lc true)) = f3' :=
    rep_unique_of_eq (fun z => hφ' (formTupleFibreSection s.σ D.lt (D.lc true) z)) g3' fun _ _ => (D.h5 _ _ _ _).symm
  obtain rfl : φ.comp (formTupleFibreSection s.i D.lt (D.lc false)) = f4 :=
    rep_unique_of_eq (fun z => hφ (formTupleFibreSection s.i D.lt (D.lc false) z)) g4 fun _ _ => (D.h5 _ _ _ _).symm
  obtain rfl : φ'.comp (formTupleFibreSection s.σ D.lt (D.lc false)) = f4' :=
    rep_unique_of_eq (fun z => hφ' (formTupleFibreSection s.σ D.lt (D.lc false) z)) g4' fun _ _ => (D.h5 _ _ _ _).symm
  have k1 : ∀ g, fv s.i g a.y1.1 = s.i (fv (RingHom.id K) g a.y) := fun g => by rw [map_fv_eq_fv_comp, a.hy.1]; rfl
  have k2 : ∀ g, fv s.σ g a.y2.1 = s.σ (fv (RingHom.id K) g a.y) := fun g => by rw [map_fv_eq_fv_comp, a.hy.2.1]; rfl
  have k3 : ∀ {U : Type} {f : C(FormSurface s.i Fo, M U)} {g : U → SurfaceForm₂ K} {n : U ↪ K}, (∀ i, n i = fv (RingHom.id K) (g i) a.y) →
      Rep f (fun z i => fv s.i (g i) z.1) → f a.y1 = pt s.i n := by
    intro U f g n h1 h2
    obtain ⟨n', h3, h4⟩ := h2 a.y1
    rw [h4]
    exact congrArg mk (Subtype.ext (h3.trans (funext fun i => (k1 _).trans (congrArg s.i (h1 i).symm))))
  refine ts hb sq B _ _ T J _ _ _ _ _ _ φ φ' (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) a.y1 a.b a.y2 a.b'
    _ a.hp.1 _ a.hp.2 _ _ _ _ (formTupleLinePoint _ D.lt (D.lc true) a.y1) (formTupleLinePoint _ D.lt (D.lc false) a.y1)
    (formTupleLinePoint _ D.lt (D.lc true) a.y2) (formTupleLinePoint _ D.lt (D.lc false) a.y2) _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine rr_of_eq_pt hb pa s (Function.Embedding.some.trans a1) _ _
    (Subtype.ext (funext fun t => (k1 _).trans (congrArg s.i (e1 (some t)).symm)))
    (Subtype.ext (funext fun t => (k2 _).trans (congrArg s.σ (e1 (some t)).symm)))
    (fun j => C ((A j).eval a.y.1) * X + C (fv (RingHom.id K) (β j) a.y))
    (fun j => natDegree_linear_le.trans s.hd.1) _ _ (fun p => ?_) (fun p => ?_) _ _ _ _ _ _ (k1 _) (k1 _) (k2 _) (k2 _)
    _ _ _ _ (k3 e1 g1) (k3 e2 g2) (k3 e3 g3) (k3 e4 g4)
  · obtain ⟨n, h1, h2⟩ := hφ (PuncturedLineFamily.fib _ a.y1 p)
    refine ⟨n, h1.trans (funext fun j => ?_), h2⟩
    show (A j).eval₂ s.i a.y1.1.1 * p.1 + fv s.i (β j) a.y1.1 = eval₂ _ _ _
    rw [k1, a.hy.1, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_hom]
  · obtain ⟨n, h1, h2⟩ := hφ' (PuncturedLineFamily.fib _ a.y2 p)
    refine ⟨n, h1.trans (funext fun j => ?_), h2⟩
    show (A j).eval₂ s.σ a.y2.1.1 * p.1 + fv s.σ (β j) a.y2.1 = eval₂ _ _ _
    rw [k2, a.hy.2.1, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_hom]

theorem fi_union {d : ℕ} {F F' : Set (SurfaceForm₂ K)} (a : IsFiniteFormSet d F) (b : IsFiniteFormSet d F') : IsFiniteFormSet d (F ∪ F') :=
  ⟨a.1.union b.1, fun g hg => hg.elim (a.2 g) (b.2 g)⟩

theorem polynomialFamily_h3 : H3 := by
  intro hb p3 kit pu lu ts fa l0 l1 al mv df d1 m B K L _ _ _ s I J _ _ _ S h u v hu hv hh huv hhu
  by_cases hc : Col S h
  swap
  · exact ⟨∅, ⟨Set.finite_empty, fun _ h => h.elim⟩, fun Fo _ _ a l l' hl =>
      (hc ((kit.rp L s.ι I J S h).2 ⟨l, hl⟩)).elim⟩
  have hn : ∀ n : Bool, cond n (u none) (v none) ∉ Set.range S := by
    rintro (_ | _) ⟨i, hi⟩
    · exact Option.some_ne_none i (v.injective ((huv i).2.trans hi))
    · exact Option.some_ne_none i (u.injective ((huv i).1.trans hi))
  obtain ⟨T, _, k, τ, A, β, c, ν, F0, fi, q1, q2, q3, q4, q5⟩ := df al m B K L s I J S h _ hh hc hn
  have : Nontrivial T := k.injective.nontrivial
  have q6 : ∀ n j, (h j).eval (cond n (u none) (v none)) = fv (algebraMap K L) (ν n j) (s.α, s.α ^ s.d) := by
    intro n j
    rw [(q5 L _ _).1, q4, ← (q1 n).2.2]
    simp [val, aeval_def]
  obtain ⟨F1, f1, E1⟩ := (d1 m B K L s _ u).2.2 ((fun o : Option T => o.elim (c true) τ) ∘ k.optionMap) fun o =>
    ⟨(q1 true).1.1 _, by cases o; exacts [(q1 true).2.2.symm, (huv _).1.trans (q2 _).symm]⟩
  obtain ⟨F2, f2, E2⟩ := (d1 m B K L s _ v).2.2 ((fun o : Option T => o.elim (c false) τ) ∘ k.optionMap) fun o =>
    ⟨(q1 false).1.1 _, by cases o; exacts [(q1 false).2.2.symm, (huv _).2.trans (q2 _).symm]⟩
  obtain ⟨F3, f3, E3⟩ := (d1 m B K L s _ hu).2.2 (ν true) fun j => ⟨(q1 true).2.1.1 _, (hhu j).1.trans (q6 true j)⟩
  obtain ⟨F4, f4, E4⟩ := (d1 m B K L s _ hv).2.2 (ν false) fun j => ⟨(q1 false).2.1.1 _, (hhu j).2.trans (q6 false j)⟩
  refine ⟨F0 ∪ (F1 ∪ (F2 ∪ (F3 ∪ F4))), fi_union fi (fi_union f1 (fi_union f2 (fi_union f3 f4))), ?_⟩
  intro Fo fo sub a l l' hl hl' x y x' y' hx hy hx' hy' e1 e2 e3 e4 g1 g2 g3 g4
  simp only [Set.union_subset_iff] at sub
  obtain ⟨i1, -, d1, ρ1, ρ1', n1, r1, r1', rfl⟩ := (E1 Fo fo sub.2.1 a e1).1 g1
  obtain ⟨i2, -, d2, ρ2, ρ2', n2, r2, r2', rfl⟩ := (E2 Fo fo sub.2.2.1 a e2).1 g2
  obtain ⟨-, -, c3, ρ3, ρ3', m3, r3, r3', rfl⟩ := (E3 Fo fo sub.2.2.2.1 a e3).1 g3
  obtain ⟨-, -, c4, ρ4, ρ4', m4, r4, r4', rfl⟩ := (E4 Fo fo sub.2.2.2.2 a e4).1 g4
  have D : AffineFormFamilyData s Fo k S h τ A β c ν :=
    ⟨fo, ⟨fun t => (q1 true).1.1 (some t), fun t t' n => sub.1 ((q1 true).1.2 (some t) (some t') (by simpa using n))⟩,
      fun n => ⟨(q1 n).1.1, fun i j e => sub.1 ((q1 n).1.2 i j e)⟩, fun n => (q1 n).2.2 ▸ hn n, q2, q3, q4,
      fun ι z => (q5 ℂ ι z).1, fun ι z H => (q5 ℂ ι z).2 fun g hg => H g (sub.1 hg)⟩
  obtain ⟨φ, hφ⟩ := exists_rep_on_formTupleConf s.i D.lt (D.h6 _)
  obtain ⟨φ', hφ'⟩ := exists_rep_on_formTupleConf s.σ D.lt (D.h6 _)
  have M1 := mv m B K L s Fo a
  obtain ⟨c1, m1, -⟩ := (M1 _ _ (D.lc true)).1
  obtain ⟨c2, m2, -⟩ := (M1 _ _ (D.lc false)).1
  have o1 := (M1 _ _ (D.lc true)).2.1 c1 (lineToConf _ (formTupleLinePoint _ D.lt (D.lc true) a.b))
    (lineToConf _ (formTupleLinePoint _ D.lt (D.lc true) a.b')) m1 (funext fun o => by cases o <;> rfl) (funext fun o => by cases o <;> rfl)
  have o2 := (M1 _ _ (D.lc false)).2.1 c2 (lineToConf _ (formTupleLinePoint _ D.lt (D.lc false) a.b))
    (lineToConf _ (formTupleLinePoint _ D.lt (D.lc false) a.b')) m2 (funext fun o => by cases o <;> rfl) (funext fun o => by cases o <;> rfl)
  have o3 := ((M1 _ _ i1).2.1 d1 (forgetConfiguration k.optionMap (lineToConf _ (formTupleLinePoint _ D.lt (D.lc true) a.b)))
    (forgetConfiguration k.optionMap (lineToConf _ (formTupleLinePoint _ D.lt (D.lc true) a.b'))) n1 (funext fun o => by cases o <;> rfl)
    (funext fun o => by cases o <;> rfl)).1
  have o4 := ((M1 _ _ i2).2.1 d2 (forgetConfiguration k.optionMap (lineToConf _ (formTupleLinePoint _ D.lt (D.lc false) a.b)))
    (forgetConfiguration k.optionMap (lineToConf _ (formTupleLinePoint _ D.lt (D.lc false) a.b'))) n2 (funext fun o => by cases o <;> rfl)
    (funext fun o => by cases o <;> rfl)).1
  let V := affineFormArcData al D (ρ := s.ι) rfl a.hr.1 (fun z p q g e => (a.hr.2.2 z p q g e).1) a.b a.hy.2.2.1 φ hφ l hl x y
    (by rw [hx, (q1 true).2.2]; rfl) (by rw [hy, (q1 false).2.2]; rfl) ρ1 ρ2 ρ3 ρ4 r1 r2 r3 r4
  let V' := affineFormArcData al D a.ext a.hr.2.1 (fun z p q g e => (a.hr.2.2 z p q g e).2) a.b' a.hy.2.2.2 φ' hφ' l' hl' x' y'
    (by rw [hx', (q1 true).2.2]; rfl) (by rw [hy', (q1 false).2.2]; rfl) ρ1' ρ2' ρ3' ρ4' r1' r2' r3' r4'
  exact l1 hb p3 kit.sq pu lu fa l0 m B s.sys I T J k V V' c1 o1.1 c2 o2.1 c3 c4 d1 o3 d2 o4
    (o1.2 _ _ _ n1) (o2.2 _ _ _ n2)
    (a.fix _ _ _ _ _ (D.lc true) m1 (cv_congr₂ V.hz.1 fun _ o => by cases o <;> rfl)
      (cv_congr₂ V'.hz.1 fun _ o => by cases o <;> rfl))
    (a.fix _ _ _ _ _ (D.lc false) m2 (cv_congr₂ V.hz.2 fun _ o => by cases o <;> rfl)
      (cv_congr₂ V'.hz.2 fun _ o => by cases o <;> rfl))
    (formTupleLinePoint_square hb kit.pa ts kit.sq D a φ hφ φ' hφ' m1 m2 m3 m4)

end PadicSections.GrothendieckTeichmullerTheory.X.D
