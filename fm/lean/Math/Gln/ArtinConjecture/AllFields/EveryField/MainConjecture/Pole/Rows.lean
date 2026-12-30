import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Limit
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}
namespace GeneratorProjection
open Submodule
variable [HasQuad K] {σ τ Λ' : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [CommRing Λ'] [IsCNL Λ']
  {d : Form K.fixingSubgroup ι A} {c c' : σ → Form K.fixingSubgroup ι A}

theorem on_eq (z) : d.on f r z = pair d (cm f z.1) := val_eq ..

theorem exchange (k : IsCond f r c) (h : ∀ i, Spanned f r c' (c i)) (s : Spanned f r c' d) : Spanned f r c d := by
  choose M hM using h
  obtain ⟨z, u⟩ := k.indep
  rw [show (Matrix.of fun i k => (c i).on f r (z k)) = .of M * .of fun i k => (c' i).on f r (z k) by ext; simp [hM, Matrix.mul_apply], Matrix.det_mul] at u
  obtain ⟨a, e⟩ := s
  obtain ⟨b, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left u)) a
  refine ⟨b, e.trans ?_⟩
  simp only [hM, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm

theorem exists_data (hp : p ≠ 2) (h : AtEdge f r) : ∃ T, Nonempty (Data f r T) :=
  have ⟨g⟩ := nonempty_gens hp h
  have ⟨γ, u⟩ := exists_det h
  (exists_par h).imp fun _ P => ⟨⟨g, hp, h.cont, h.char, P.unit hp h, P, γ, u⟩⟩

theorem cont_map (φ : Λ →+* Λ') [IsLocalHom φ] {z : K.fixingSubgroup → Λ} (h : IsCont Λ z) : IsCont Λ' fun g => φ (z g) := by
  let _ := φ.toAlgebra
  exact (h.map (Algebra.linearMap Λ Λ')).extend (IsCont.jacobson_le φ)

theorem point_comp {R : Type} [NormedCommRing R] {e : Λ' →+* R} (h : IsPoint e) (φ : Λ →+* Λ') [IsLocalHom φ] : IsPoint (e.comp φ) :=
  have ⟨M, ρ, a, b, le⟩ := h
  ⟨M, ρ, a, b, fun k x m => le k (φ x) (Ideal.le_comap_pow φ (K := maximalIdeal Λ') k (Ideal.pow_right_mono (fun y => map_nonunit φ y) k m))⟩

namespace Data

def map {φ : Λ →+* Λ'} [IsLocalHom φ] {f : Λ' →+* A} (D : Data (f.comp φ) r T) : Data f (r.map φ) (φ T) where
  N := D.N
  Δ := φ D.Δ
  y l := ⟨cm φ (D.y l).1, fun g h => by ext; simp [(D.y l).2.mul, Matrix.mulVec, dotProduct], .pi fun i => cont_map φ ((D.y l).2.cont.map (.proj i)), nofun⟩
  L l := (D.L l).map φ
  unit := D.unit
  eq R _ _ e pt z m g i := (D.eq R (e.comp φ) (point_comp pt φ) z m g i).trans (Finset.sum_congr rfl fun l _ => by
    rw [show (D.L l).map (e.comp φ) = ((D.L l).map φ).map e from Finsupp.ext fun _ => rfl]; rfl)
  odd := D.odd
  cts := D.cts.localHom φ
  char := D.char
  elementT := D.elementT
  par := by
    obtain ⟨χ, a, b, c, d, e, g⟩ := D.par
    refine ⟨φ.toMonoidHom.comp χ, fun w h => by simp [← a w h], cont_map φ b, fun g => by simpa using map_nonunit φ _ (c g), fun g i k => ?_, by simpa using e, by simpa using g⟩
    rw [show r.map φ g - φ.toMonoidHom.comp χ g • 1 = φ.mapMatrix (r g - χ g • 1) by ext; simp [Matrix.one_apply, apply_ite φ], ← map_pow]; exact d g i k
  γ := D.γ
  det := by have := D.det; rwa [RingHom.comp_apply, φ.map_det, map_sub, map_one] at this

variable (D : Data f r T)

def vec : Form K.fixingSubgroup ι A →ₗ[A] Fin D.N → A := .pi fun l => pair.flip (D.Y f l)
theorem vec_apply (l) : D.vec d l = pair d (D.Y f l) := rfl

theorem on_vec (j : Unr p →+* Λ) (z) : f D.Δ * d.on f r z = D.co f (cm f z.1) ⬝ᵥ D.vec d := by
  have : f D.Δ • cm f z.1 = ∑ l, D.co f (cm f z.1) l • D.Y f l := funext₂ fun g i => red_ext fun n => Ideal.Quotient.eq.2 <| by
    simpa [co, Y, map_pair] using separate (j := j) (n := n) D.char D.par.mem D.elementT 0 (a := D.Δ * z.1 g i - ∑ l, pair (D.L l) z.1 * (D.y l).1 g i)
      fun x _ _ => by simpa [co, Y, map_pair, sub_eq_zero] using congrFun₂ (expand (D := D) (cm_mem x z)) g i
  simpa [on_eq, dotProduct, vec_apply] using congrArg (pair d) this

theorem spanned (j : Unr p →+* Λ) : Spanned f r c d ↔ D.vec d ∈ span A (.range fun i => D.vec (c i)) := by
  rw [mem_span_range_iff_exists_fun]
  refine exists_congr fun a => ⟨fun h => funext fun l => ?_, fun h => funext fun z => D.unit.mul_left_cancel ?_⟩
  · simpa [on_eq, vec_apply, Y] using (congrFun h (D.y l)).symm
  · simp [Finset.mul_sum, mul_left_comm (f D.Δ), D.on_vec j, ← h, dotProduct_sum]

theorem indep (j : Unr p →+* Λ) : (∃ z : σ → _, IsUnit (Matrix.of fun i k => (c i).on f r (z k)).det) ↔ span A (.range fun l i => D.vec (c i) l) = ⊤ := by
  refine ⟨fun ⟨z, u⟩ => top_unique ((span_of_det (w := fun z i => (c i).on f r z) u).ge.trans (span_le.2 ?_)), fun h => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (smul_mem_iff_of_isUnit _ D.unit).1 ((mem_span_range_iff_exists_fun A).2 ⟨D.co f (cm f z.1), by ext; simp [D.on_vec j, dotProduct]⟩)
  · obtain ⟨m, u⟩ := exists_minor h; exact ⟨fun k => D.y (m k), by simp only [on_eq]; exact u⟩

theorem isForm_of_vec (h : D.vec d = 0) : d ∈ formsAt t j f r T := by
  suffices ∀ d, f D.Δ • d - D.form f (D.vec d) ∈ formsAt t j f r T by simpa [h, form, smul_mem_iff_of_isUnit _ D.unit] using this d
  refine fun d => (span_le (p := (formsAt t j f r T).comap (f D.Δ • LinearMap.id (R := A) (M := Form K.fixingSubgroup ι A) - Fintype.linearCombination A (fun l => (D.L l).map f) ∘ₗ D.vec))).2 ?_
    (Finsupp.basisSingleOne.mem_span d)
  rintro _ ⟨a, rfl⟩
  refine mem_comap.2 ((Submodule.mem_iInf _).2 fun n => mem_sup_left (subset_span ⟨.single a D.Δ - D.form (.id Λ) fun l => (D.y l).1 a.1 a.2,
    Eventually.of_forall fun k x _ _ z hz => ?_, ?_⟩)) <;> rw [Form.map, Finsupp.mapRange_sub (map_sub _), Finsupp.mapRange_single, ← Form.map, map_form]
  · simpa [val_eq, pair_form, sub_eq_zero, dotProduct, Y, mul_comm] using congrFun₂ (expand (D := D) hz.1) a.1 a.2
  · simp [form, Fintype.linearCombination_apply, vec_apply, Y]

include D in
theorem isForm_of_spanned (k : ∀ i, IsForm t j f r (c i)) (h : Spanned f r c d) : IsForm t j f r d := by
  obtain ⟨a, e⟩ := (mem_span_range_iff_exists_fun A).1 ((D.spanned j).1 h)
  exact D.isForm.2 ((Submodule.sub_mem_iff_left _ (sum_mem (t := .univ) fun i _ => smul_mem _ (a i) (D.isForm.1 (k i)))).1 (D.isForm_of_vec (by simp [e])))

include D in
theorem cycle (h : IsForm t j f r d) (v) : d.val (fun g => (r g).map f *ᵥ v - v) = 0 := by
  have k (v : ι → Λ) := D.pair_sect h (w := cm f (bd r (.id Λ) v)) fun n => ⟨1, _, isUnit_one, by rw [one_smul], fun x _ => by rw [cm_bd, D.in_iff]; exact bd_mem _⟩
  have : pair d ∘ₗ bd r f = 0 := (Pi.basisFun A ι).ext fun i => .trans (by
    rw [cm_bd, show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply]]; simp) (k (Pi.single i 1))
  exact (val_eq ..).trans (LinearMap.congr_fun this v)

variable {Q : Fin D.N → K.fixingSubgroup → ι → A}

theorem mem_rows (d : Form K.fixingSubgroup ι A) : (fun l => pair d (Q l)) ∈ span A (.range (tab Q).row) :=
  Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨d, by ext; simp [← val_eq, Form.val, Finsupp.sum, tab]⟩

theorem vec_eq (s : ∀ l, Sect t j f r T (D.Y f l - Q l)) (h : IsForm t j f r d) : D.vec d = fun l => pair d (Q l) :=
  funext fun l => sub_eq_zero.1 ((map_sub ..).symm.trans (D.pair_sect h (s l)))

namespace Sol
variable {D} (s : D.Sol t j Q) {a : σ → K.fixingSubgroup × ι} {m : σ → Fin D.N}
include s

theorem vec_form (a) : D.vec (D.form f (tab Q a)) = f D.Δ • tab Q a := funext (s.on_gen a)

theorem exists_isPivotMinor : ∃ n, 2 * n = Module.finrank ℚ_[p] K * Fintype.card ι ∧
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], Fintype.card σ = n → ∃ (a : σ → _) (m : _), IsPivotMinor (tab Q) a m := by
  obtain ⟨u, hu⟩ := D.unit.exists_left_inv
  obtain ⟨n, h⟩ := exists_piv_of_mem_span_rows (tab Q) (u • .of fun k l => D.co f (Q l) k) (fun a => by
    have := congrArg (u • ·) (D.vec_eq s.left (s.isForm a))
    simp only [s.vec_form, smul_smul, hu, one_smul, pair_form] at this
    rw [Matrix.vecMul_smul]; exact this.symm) fun k => smul_mem _ u (D.mem_rows _)
  obtain ⟨a, m, P⟩ := h (Fin n) (by simp)
  exact ⟨n, by simpa using s.card P, h⟩

theorem isPos (P : IsPivotMinor (tab Q) a m) : IsPos t j f r fun i => D.form f (tab Q (a i)) := by
  refine ⟨⟨fun i => D.cycle (s.isForm _), fun k => D.y (m k), ?_⟩, s.card P, fun i => s.isForm _⟩
  have := (D.unit.pow (Fintype.card σ)).mul P.unit
  rw [← Matrix.det_smul] at this
  convert this using 2; exact Matrix.ext fun i k => (on_eq _).trans (s.on_gen ..)

theorem mem_span (P : IsPivotMinor (tab Q) a m) (d) : (fun l => pair d (Q l)) ∈ span A (.range fun i => D.vec (D.form f (tab Q (a i)))) := by
  refine span_le.2 (Set.range_subset_iff.2 fun b => ?_) (D.mem_rows d)
  obtain ⟨B, e⟩ := P.rows
  rw [show (tab Q).row b = _ from (congrFun e b).symm.trans (Matrix.vecMul_eq_sum (B b) _)]
  exact sum_mem fun i _ => smul_mem _ _ ((smul_mem_iff_of_isUnit _ D.unit).1 (subset_span ⟨i, s.vec_form _⟩))

theorem expand (l) : f D.Δ • Q l = ∑ k, D.co f (Q l) k • D.Y f k := funext₂ fun g i => red_ext fun n => by
  obtain ⟨X, -⟩ := D.exists_good j s.edge n
  obtain ⟨q, d, e⟩ := s.dec n X
  have (k : Fin D.N) : X.π (D.co X.x.e (q l) k) = red n (D.co f (Q l) k) := by
    simp only [co, LinearMap.pi_apply, map_pair]; exact congrArg₂ (pair · ·) (Finsupp.ext fun _ => X.eq _) (funext₂ (e l))
  simpa [Y, X.eq, e, this] using congrArg X.π (congrFun₂ (Data.expand (mem_sub.1 (d l).2.1).1) g i)

end Sol

theorem compl (left : ∀ l, Sect t j f r T (D.Y f l - Q l)) (right : ∀ l, Sect (!t) j f r T (Q l)) (mem : ∀ l, Q l ∈ span A (.range (D.Y f)))
    (k : IsPos t j f r c) (k' : IsPos (!t) j f r c') : IsCond f r (Sum.elim c c') := by
  refine ⟨Sum.forall.2 ⟨k.cycle, k'.cycle⟩, (D.indep j).2 ?_⟩
  let W := (span A (.range (D.Y f))).map ((LinearMap.pi fun i => pair (c i)).prod (.pi fun i => pair (c' i)))
  have a (l) : (fun i => D.vec (c i) l, 0) ∈ W :=
    ⟨_, mem l, Prod.ext (funext fun i => (congrFun (D.vec_eq left (k.form i)) l).symm) (funext fun i => D.pair_sect (k'.form i) (right l))⟩
  have b (l) : (fun i => D.vec (c i) l, fun i => D.vec (c' i) l) ∈ W := ⟨_, subset_span ⟨l, rfl⟩, rfl⟩
  have ha : ⊤ ≤ W.comap (.inl ..) := ((D.indep j).1 k.indep).ge.trans (span_le.2 (Set.range_subset_iff.2 a))
  have hb : ⊤ ≤ W.comap (.inr ..) := ((D.indep j).1 k'.indep).ge.trans (span_le.2 (Set.range_subset_iff.2 fun l => by simpa using W.sub_mem (b l) (a l)))
  refine eq_top_iff'.2 fun v => ?_
  obtain ⟨z, m, e⟩ : (v ∘ .inl, v ∘ .inr) ∈ W := by simpa using W.add_mem (ha (x := v ∘ .inl) trivial) (hb (x := v ∘ .inr) trivial)
  have := apply_mem_span_image_of_mem_span (LinearMap.pi fun i => pair (Sum.elim c c' i)) m
  rwa [← Set.range_comp, show (LinearMap.pi fun i => pair (Sum.elim c c' i)) z = v from
    funext (Sum.forall.2 ⟨fun i => congrArg (·.1 i) e, fun i => congrArg (·.2 i) e⟩)] at this

end Data

theorem far {D : Data f r T} {x y : BanachPoint j T} (g : D.Good x) {q : Fin D.N → _} (d : ∀ l, D.Dec x t (D.Y x.e l) (q l)) (φ : x.R →+* y.R) (c : Continuous φ)
    (e : ∀ a, φ (x.e a) = y.e a) {a : σ → _} {m} (P : IsPivotMinor ((tab q).map φ) a m) {n : ℕ} (ev : Even n) (ctr : y.ctr K = -n)
    {s : K.fixingSubgroup → Matrix ι ι y.R} (hs : (fun g => (r g).map y.e) = s) (cut : ∀ ρ : ContinuousWeilRep K y.R ι, (∀ w, s (weilToGalois w) = ρ w) → Cut ρ 0) :
    Set.SurjOn (fun z i => ((D.form x.e (tab q (a i))).map φ).val z) (Blk.cocycles s) .univ ∧ ∀ ρ : ContinuousWeilRep K y.R ι, (∀ w, s (weilToGalois w) = ρ w) →
      Cut ρ 0 ∧ ∀ z ∈ Blk.cocycles s, ofGal ρ z ∈ pos ρ 0 t ↔ (fun i => ((D.form x.e (tab q (a i))).map φ).val z) = 0 := by
  subst hs
  have g' : D.Good y := ⟨fun k => by simpa [ctr] using cut (D.rep y) (fun _ => rfl) (-n + k), e _ ▸ g.two.map φ, e _ ▸ g.zero.map φ⟩
  have d' (l) := (d l).map c e
  simp only [D.map_form, show φ.comp x.e = _ from RingHom.ext e, val_eq, D.pair_form]
  refine ⟨fun v _ => g'.surj d' P v, fun ρ h => ⟨cut ρ h, fun z hz => .trans ?_ (g'.ker d' P hz)⟩⟩
  obtain rfl : D.rep y = ρ := DFunLike.ext _ _ h
  obtain ⟨k, rfl⟩ := ev
  rw [show (0 : ℝ) = y.ctr K + (k + k : ℤ) by simp only [ctr, Nat.cast_add, Int.cast_add, Int.cast_natCast, neg_add_cancel], pos_add]; simp

variable (t j σ) in
theorem exists_pos (h : AtEdge f r) (hp : p ≠ 2) (e : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι) : ∃ c : σ → _, IsPos t j f r c := by
  obtain ⟨T, ⟨D⟩⟩ := exists_data hp h
  obtain ⟨Q, s⟩ := D.exists_sol t j h
  obtain ⟨n, e, k⟩ := s.exists_isPivotMinor
  obtain ⟨a, m, P⟩ := k σ (by omega)
  exact ⟨_, s.isPos P⟩

theorem spanned (k : IsCond f r c) (hp : p ≠ 2) (j : Unr p →+* Λ) (h : AtEdge f r) (e : Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι)
    (cyc : ∀ v, d.val (fun g => (r g).map f *ᵥ v - v) = 0) : Spanned f r c d := by
  obtain ⟨T, ⟨D⟩⟩ := exists_data hp h
  choose Q s using fun t => D.exists_sol t j h
  choose n hn ex using fun t => (s t).exists_isPivotMinor
  choose a m P using fun t => ex t (Fin (n t)) (by simp)
  have q : σ ≃ Σ t, Fin (n t) := Fintype.equivOfCardEq (by have := hn true; have := hn false; simp; omega)
  suffices ∀ d : Form _ ι A, (∀ v, d.val (bd r f v) = 0) → Spanned f r ((fun i : Σ t, Fin (n t) => D.form f (tab (Q i.1) (a i.1 i.2))) ∘ q) d from
    exchange k (fun i => this _ (k.cycle i)) (this d cyc)
  intro d cyc
  rw [D.spanned j, show D.vec d = ∑ t, fun l => pair d (Q t l) from funext fun l => by
    simpa [sub_sub, sub_eq_zero, D.vec_apply] using (s true).split (s false) (by simpa only [val_eq] using cyc) l]
  refine sum_mem fun t _ => span_mono (Set.range_subset_iff.2 fun i => ?_) ((s t).mem_span (P t) d)
  exact ⟨q.symm ⟨t, i⟩, by dsimp only [Function.comp_apply]; rw [q.apply_symm_apply]⟩

variable (φ : Λ →+* Λ') [IsLocalHom φ] {f : Λ' →+* A}

theorem Sect.map {w} (s : Sect t j (f.comp φ) r T w) : Sect t (φ.comp j) f (r.map φ) (φ T) w := fun n =>
  have ⟨u, z, un, e, k⟩ := s n
  ⟨u, cm φ z, un, e, fun x o => k ⟨x.R, x.e.comp φ, point_comp x.point φ, x.unr, x.scale⟩ fun a => o (φ a)⟩

variable (h : AtEdge (f.comp φ) r) (hp : p ≠ 2) (k : IsPos t (φ.comp j) f (r.map φ) c)
include h hp k

theorem isForm_iff : IsForm t (φ.comp j) f (r.map φ) d ↔ Spanned f (r.map φ) c d := by
  obtain ⟨T, ⟨D⟩⟩ := exists_data hp h
  obtain ⟨Q, s⟩ := D.exists_sol t j h
  obtain ⟨n, e, ex⟩ := s.exists_isPivotMinor
  obtain ⟨a, m, P⟩ := ex σ (by have := k.card; omega)
  have (d) (h : IsForm t (φ.comp j) f (r.map φ) d) : Spanned f (r.map φ) (fun i => D.form (f.comp φ) (tab Q (a i))) d := by
    rw [D.map.spanned (φ.comp j), D.map.vec_eq (Q := Q) (fun l => (s.left l).map φ) h]; exact s.mem_span P d
  exact ⟨fun h => exchange k.toIsCond (fun i => this _ (k.form i)) (this d h), D.map.isForm_of_spanned k.form⟩

theorem compl (k' : IsPos (!t) (φ.comp j) f (r.map φ) c') : IsCond f (r.map φ) (Sum.elim c c') := by
  obtain ⟨T, ⟨D⟩⟩ := exists_data hp h
  obtain ⟨Q, s⟩ := D.exists_sol t j h
  exact D.map.compl (Q := Q) (fun l => (s.left l).map φ) (fun l => (s.right l).map φ)
    (fun l => (smul_mem_iff_of_isUnit _ D.unit).1 ((mem_span_range_iff_exists_fun A).2 ⟨_, (s.expand l).symm⟩)) k k'

end GeneratorProjection
end ArtinAllFields.EF.MC.CohomologyPosition
