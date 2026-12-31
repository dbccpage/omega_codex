import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.CharacterCorrespondence
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open FiniteCoverTheory.Statement (GaloisGroup)
open GaussianFoundations.Motives (Qbar GalQ InInertia)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
open scoped Kronecker
open CharacterCorrespondence

namespace Closed
variable {C : Chart K} {j : PadicAlgCl ℓ ≃+* ℂ} {d n : ℕ} {f f' : GalQ → ℂ}

theorem cycloPow_add (ι : ℚ_[ℓ] →+* ℂ) (a b : ℤ) : ⇑(cycloPow ι (a + b)) = ⇑(cycloPow ι a) * ⇑(cycloPow ι b) :=
  funext fun σ => by simp only [Pi.mul_apply, cycloPow_apply, zpow_add₀ cyclo_ne_zero]

theorem good_left (c : IsChar C.H f) (c' : IsChar C.H f') (h : C.Good j (f + f')) : C.Good j f :=
  ⟨c, fun u m => h.2 u (by rw [c.pieces_add c']; exact Multiset.mem_add.2 (.inl m))⟩

theorem good_mul (h : C.Good j f) (h' : C.Good j f') : C.Good j (f * f') := by
  refine ⟨h.1.mul h'.1, fun w m => ?_⟩
  simp only [h.1.pieces_mul h'.1, Multiset.mem_bind] at m
  obtain ⟨u, mu, v, mv, m⟩ := m
  exact (h.2 u mu).of_mul (h'.2 v mv) m

theorem motive_dual {u : GalQ → ℂ} (h : IsMotive (emb j) C.H u) : ∀ᶠ M : ℤ in atTop, IsMotive (emb j) C.H (⇑(cycloPow (emb j) M) * dual u) := by
  have P := FiniteCoverTheory.Join.sections.2.motives (emb j)
  obtain ⟨w, -, hw⟩ := PureMotives.exists_weight h
  obtain ⟨F, hF, m⟩ := h
  have : IsMotive (emb j) C.H (dual u * cyclo (emb j) ^ w) := ⟨F, hF, mult_pos.1 (PureMotives.mult_dual hF m hw ▸ mult_pos.2 m)⟩
  filter_upwards [eventually_ge_atTop w] with M l
  obtain ⟨i, rfl⟩ := Int.le.dest l
  rw [add_comm, cycloPow_add, mul_assoc, mul_comm _ (dual u)]
  exact this.twist i

theorem good_dual (h : C.Good j f) : ∃ M : ℤ, C.Good j (⇑(cycloPow (emb j) M) * dual f) := by
  obtain ⟨M, hM⟩ := ((eventually_all_finite (Multiset.finite_toSet (pieces C.H f))).2 fun u m => motive_dual (h.2 u m)).exists
  refine ⟨M, h.1.dual.twist _, fun w m => ?_⟩
  rw [h.1.dual.pieces_twist, h.1.pieces_dual, Multiset.map_map, Multiset.mem_map] at m
  obtain ⟨u, mu, rfl⟩ := m
  exact hM u mu

theorem unramified (h : St_chart C j) {e : ℕ} {r : LAdicRep K ℓ d} {s : LAdicRep K ℓ n} {t : LAdicRep K ℓ e} (k : ∀ σ, r σ = 1 → s σ = 1 → t σ = 1)
    (hr : Unramified r) (hs : Unramified s) : Unramified t := by
  rw [h.unr] at *
  filter_upwards [hr, hs] with p a b pp σ i using k σ (a pp σ i) (b pp σ i)

def ofHom (ρ : GaloisGroup K →* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) (h : Continuous ρ) : LAdicRep K ℓ n :=
  ⟨ρ.toHomUnits, Units.continuous_iff.2 ⟨h, h.comp continuous_inv⟩⟩

def tensor (r : LAdicRep K ℓ d) (s : LAdicRep K ℓ n) : LAdicRep K ℓ (d * n) := ofHom
  { toFun σ := reindex finProdFinEquiv finProdFinEquiv ((r σ).val ⊗ₖ (s σ).val)
    map_one' := by simp
    map_mul' σ τ := by simp [submatrix_mul_equiv, mul_kronecker_mul] }
  (continuous_matrix fun a b => ((Units.continuous_val.comp r.continuous).matrix_elem _ _).mul ((Units.continuous_val.comp s.continuous).matrix_elem _ _))

theorem tensor_val (r : LAdicRep K ℓ d) (s : LAdicRep K ℓ n) (σ) : (tensor r s σ).val = reindex finProdFinEquiv finProdFinEquiv ((r σ).val ⊗ₖ (s σ).val) := rfl

def contra (r : LAdicRep K ℓ n) : LAdicRep K ℓ n := ofHom
  { toFun σ := (r σ⁻¹).valᵀ
    map_one' := by simp
    map_mul' σ τ := by rw [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul] }
  (Units.continuous_val.comp (r.continuous.comp continuous_inv)).matrix_transpose

theorem contra_val (r : LAdicRep K ℓ n) (σ) : (contra r σ).val = (r σ⁻¹).valᵀ := rfl

end Closed
open Closed

theorem s_closed (B : Base K ℓ) : ClosedUnder K ℓ := by
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  have h := B.chart C j
  have D := B.dict C j
  refine ⟨fun n m r a => ⟨_, isTwist m r, arithmetic_tw m a⟩, fun d n r s a q => ?_, fun n r a => ?_, fun d n r s a b => ?_, fun n r a => ?_⟩
  · obtain ⟨ker, d', r', tr⟩ := B.lin.sub _ _ d n r.toMonoidHom s.toMonoidHom q
    have c' j := isChar_char (Back.carry j C.g r')
    have sum j : C.ch j s = C.ch j r + char (Back.carry j C.g r') := CharacterCorrespondence.ext C (isChar C j s) ((isChar C j r).add (c' j)) fun σ => by
      rw [Pi.add_apply, chart_character_eq_trace, chart_character_eq_trace, carry_val, ← map_add]; exact congrArg j (tr σ)
    have u : Unramified r := unramified h (fun σ x _ => ker σ x) a.1 a.1
    obtain ⟨-, m, g⟩ := (D.ari n s).1 a
    rw [sum, mul_add] at g
    refine ⟨(D.ari d r).2 ⟨u, m, good_left ((isChar C j r).twist _) ((c' j).twist _) g⟩, fun j w a p => ?_⟩
    have h := B.chart C j
    refine (h.purity₄ d r w).2 ⟨u, ((h.purity₄ n s w).1 ⟨a, p⟩).2.mono fun v hv σ F z m => hv σ F z ?_⟩
    rw [← (h.val n s σ).2, sum, (isChar C j r).eigen_add (C.g σ).2 (c' j), (h.val d r σ).2]
    exact Multiset.mem_add.2 (.inl m)
  · obtain ⟨-, m, g⟩ := (D.ari n r).1 a
    rw [← (h.twist n m r _ (isTwist m r)).2.1] at g
    obtain ⟨t, ss, i, e⟩ := D.rep n _ g ((dim_char _).trans (Fintype.card_fin n))
    have hs := Tate.stable_iff (fun σ => zpow_ne_zero (-m) (Tate.chi K ℓ (PadicAlgCl ℓ) σ).ne_zero) (Tate.tw_val (ℓ := ℓ) (-m) t)
    refine ⟨Tate.tw ℓ (-m) t, fun V hV => (ss V ((hs V).1 hV)).imp fun W x => ⟨(hs W).2 x.1, x.2⟩, arithmetic_tw _ ⟨i.1, 0, i.2⟩, fun σ => ?_⟩
    have : C.ch j (Tate.tw ℓ (-m) t) = C.ch j r := by
      rw [(h.twist n _ t _ (isTwist _ t)).2.1, e, ← (h.twist n _ _ _ (isTwist _ _)).2.1, tw_tw]
    have := (h.val n _ σ).2.symm.trans ((congrArg (eigen · (C.g σ).1) this).trans (h.val n r σ).2)
    rw [MotiveRepresentation.charpoly_eq j, MotiveRepresentation.charpoly_eq j (r σ).val]
    exact congrArg (fun x => (LanglandsGroupStatements.pol x).map _) this
  · obtain ⟨u, m, g⟩ := (D.ari d r).1 a
    obtain ⟨u', m', g'⟩ := (D.ari n s).1 b
    refine ⟨Closed.tensor r s, tensor_val r s, (D.ari _ _).2 ⟨unramified h (fun σ x y => Units.ext ?_) u u', m + m', ?_⟩⟩
    · simp [tensor_val, x, y]
    · have : C.ch j (Closed.tensor r s) = C.ch j r * C.ch j s := CharacterCorrespondence.ext C (isChar C j _) ((isChar C j r).mul (isChar C j s)) fun σ => by
        rw [Pi.mul_apply, chart_character_eq_trace, chart_character_eq_trace, chart_character_eq_trace, ← map_mul, ← trace_kronecker, tensor_val]
        exact congrArg j (finProdFinEquiv.symm.sum_comp fun i => ((r σ).val ⊗ₖ (s σ).val) i i)
      rw [this, cycloPow_add, mul_mul_mul_comm]
      exact good_mul g g'
  · obtain ⟨u, m, g⟩ := (D.ari n r).1 a
    obtain ⟨M, g⟩ := good_dual g
    refine ⟨contra r, contra_val r, (D.ari _ _).2 ⟨unramified h (fun σ x _ => Units.ext ?_) u u, M + -m, ?_⟩⟩
    · simp [contra_val, x]
    · have : C.ch j (contra r) = dual (C.ch j r) := CharacterCorrespondence.ext C (isChar C j _) (isChar C j r).dual fun σ => by
        rw [chart_character_eq_trace, contra_val, trace_transpose, ← chart_character_eq_trace C, map_inv]; rfl
      rw [this, cycloPow_add, mul_assoc]
      convert g using 2
      funext σ
      simp only [dual, Pi.mul_apply, map_inv, cycloPow_apply, _root_.zpow_neg]

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
