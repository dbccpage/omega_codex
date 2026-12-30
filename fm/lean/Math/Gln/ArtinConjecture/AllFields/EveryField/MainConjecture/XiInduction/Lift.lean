import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Basic
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open ArtinAllFields.EF.MC.Det (moduleFormValue mval_mvec_eq_sum_smul)
variable {G N ι σ Λ A M M' : Type} [CommRing Λ] [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

theorem moduleValue_eq_linearCombination (c : Form G ι A) (z : G → ι → M) : moduleFormValue c z = Finsupp.linearCombination A z.uncurry c := rfl
theorem map_mval_eq_mval_map (l : M →ₗ[A] M') (c : Form G ι A) (z) : l (moduleFormValue c z) = moduleFormValue c fun g i => l (z g i) := by simp [moduleFormValue, map_finsuppSum]
theorem mval_push_eq_mval_comp (c : Form N ι A) (φ : N → G) (z : G → ι → M) : moduleFormValue (c.push φ) z = moduleFormValue c fun g => z (φ g) :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

theorem moduleValue_comp (c : Form G ι A) (X : Matrix ι ι A) (z : G → ι → M) : moduleFormValue (c.comp X) z = moduleFormValue c fun g => mvec X (z g) := by
  rw [moduleValue_eq_linearCombination]; simp [-Finsupp.single_mul, Form.comp, map_finsuppSum, moduleFormValue, mvec, Finset.smul_sum, mul_smul]
theorem mval_sum_smul (a : σ → A) (c : σ → Form G ι A) (z : G → ι → M) : moduleFormValue (∑ i, a i • c i) z = ∑ i, a i • moduleFormValue (c i) z := by simp [moduleValue_eq_linearCombination]

theorem comb_row (r : Matrix ι ι A) (x : ι → M) (i) : Fintype.linearCombination A x ((r - 1) i) = (mvec r x - x) i := by
  simp [Fintype.linearCombination_apply, sub_smul, one_apply, mvec]
theorem mval_coboundary_eq_linearCombination (c : Form G ι A) (r : G → Matrix ι ι A) (x : ι → M) :
    (moduleFormValue c fun g => mvec (r g) x - x) = Fintype.linearCombination A x (moduleFormValue c fun g i => (r g - 1) i) := by simp only [map_mval_eq_mval_map, comb_row]

theorem mval_coboundary_eq_zero {c : Form G ι A} {r : G → Matrix ι ι A} (h : ∀ v, c.val (fun g => r g *ᵥ v - v) = 0) (x : ι → M) :
    (moduleFormValue c fun g => mvec (r g) x - x) = 0 := by
  rw [mval_coboundary_eq_linearCombination, show (moduleFormValue c fun g i => (r g - 1) i) = 0 from funext fun i => by simpa [Fintype.linearCombination_apply, Pi.single_apply] using (mval_coboundary_eq_linearCombination c r _).symm.trans (h (Pi.single i 1)), map_zero]

variable [Group G]

theorem exists_cob (r : MatRep G ι A) (φ : N → G) (nor : ∀ n g, ∃ k, φ n * g = g * φ k)
    (zero : ∀ v : ι → A, (∀ g i, (r (φ g) *ᵥ v - v) i ∈ nonunits A) → ∀ i, v i ∈ nonunits A) [IsLocalRing A] {U : G → ι → M}
    (mul : ∀ g k, U (g * k) = U g + r.tensor M g (U k))
    (h : ∀ c : Form N ι A, (∀ v, c.val (fun g => r (φ g) *ᵥ v - v) = 0) → (moduleFormValue c fun g => U (φ g)) = 0) : ∃ x, ∀ g, U g = r.tensor M g x - x := by
  obtain ⟨d, hd⟩ : ∃ d : Form N ι A →ₗ[A] ι → A, ∀ c, (moduleFormValue c fun g i => (r (φ g) - 1) i) = d c := ⟨_, fun c => moduleValue_eq_linearCombination c _⟩
  have one (g i) : (r (φ g) - 1) i = d (.single (g, i) 1) := by simp [← hd, moduleValue_eq_linearCombination]
  have surj : d.range = ⊤ := by
    by_contra n
    have := Submodule.Quotient.nontrivial_iff.2 n
    obtain ⟨I, l, ne, s⟩ := Module.exists_surjective_quotient_of_finite A ((ι → A) ⧸ d.range)
    choose v hv using fun i => I.mkQ_surjective (l (d.range.mkQ (Pi.single i 1)))
    have e : I.mkQ ∘ₗ Fintype.linearCombination A v = l ∘ₗ d.range.mkQ := by ext i; simpa using hv i
    have z := zero v fun g i => le_maximalIdeal ne (by
      rw [show (r (φ g) *ᵥ v - v) i = _ from (comb_row (r (φ g)) v i).symm, one, ← Submodule.Quotient.mk_eq_zero]
      exact congr($e _).trans ((congrArg l ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)).trans l.map_zero))
    obtain ⟨y, k⟩ := s.comp d.range.mkQ_surjective (I.mkQ 1)
    exact (Submodule.sub_mem_iff_right _ (sum_mem fun i _ => (maximalIdeal A).mul_mem_left _ (z i))).1
      (le_maximalIdeal ne ((Submodule.Quotient.eq _).1 (congr($e y).trans k))) isUnit_one
  choose e he using fun i => LinearMap.range_eq_top.1 surj (Pi.single i 1)
  obtain ⟨x, hx⟩ : ∃ x, ∀ n, U (φ n) = r.tensor M (φ n) x - x := ⟨fun i => moduleFormValue (e i) fun g => U (φ g), fun n => funext fun i => by
    rw [MatRep.tensor_apply, ← comb_row, one]
    simpa [moduleValue_eq_linearCombination, sub_eq_zero, Fintype.linearCombination_apply] using h (.single (n, i) 1 - ∑ k, d (.single (n, i) 1) k • e k) fun v =>
      (mval_coboundary_eq_linearCombination _ (fun g => r (φ g)) v).trans (by rw [hd]; simp [he]; exact sub_self _)⟩
  refine ⟨x, fun g => sub_eq_zero.1 ?_⟩
  have inv (n) : r.tensor M (φ n) (U g - (r.tensor M g x - x)) = U g - (r.tensor M g x - x) := by
    obtain ⟨k, e⟩ := nor n g
    have := congr(U $e - r.tensor M $e x)
    simp only [mul, hx, map_mul, Module.End.mul_apply, map_sub] at this ⊢
    linear_combination (norm := abel) this
  generalize U g - _ = y at inv ⊢
  ext i
  have := mval_coboundary_eq_linearCombination (e i) (fun g => r (φ g)) y
  simp only [← MatRep.tensor_apply, inv, hd, he] at this
  simpa [moduleFormValue] using this.symm

theorem on_eq [TopologicalSpace G] (f : Λ →+* A) (r : MatRep G ι Λ) (c : Form G ι A) :
    c.on f r = moduleFormValue c fun g i (z : contCocycles Λ r.lin ∅) => f (z.1 g i) := by ext; simp [Form.on, Form.val, moduleFormValue, Finsupp.sum]

variable {p : ℕ} [Fact p.Prime] {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] [HasQuad K] [HasQuad K']
  [IsCNL Λ] [PComplete p Λ] [IsCNL A] {t : Bool} {j : Blk.Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ}

theorem exists_lift {c : σ → Form K.fixingSubgroup ι A} (k : IsPos t j f r c) (hp : p ≠ 2) (h : AtEdge f r)
    (φ : K'.fixingSubgroup →* K.fixingSubgroup) (e : ∀ g, (φ g).1 = g) (nor : ∀ n g, ∃ k, φ n * g = g * φ k) (i) :
    ∃ d, IsForm t j f (r.pull φ) d ∧ (Form.push φ d).on f r = (c i).on f r := by
  have h' := h.pull (φ := φ) (s := 1) (by simp [e])
  obtain ⟨n, hn⟩ : 2 ∣ Module.finrank ℚ_[p] K' * Fintype.card ι := by
    obtain ⟨Φ, F⟩ := Blk.exists_isFrob K'
    exact (Int.natCast_dvd_natCast.1 (F.card 0 ▸ (Blk.even_deg Φ).two_dvd.mul_left _)).mul_right _
  choose b hb using fun t => h'.exists_pos (Fin n) t j hp (by simp [hn])
  obtain ⟨c', k'⟩ := h.exists_pos σ (!t) j hp k.card
  have mem : (c i).on f r ∈ Submodule.span A (.range fun s => (Form.push φ (Sum.elim (b t) (b !t) s)).on f r) := by
    generalize hP : Submodule.span A (.range fun s => (Form.push φ (Sum.elim (b t) (b !t) s)).on f r) = P
    have E (c : Form _ ι A) : c.on f r ∈ P ↔ (moduleFormValue c fun g i => P.mkQ fun z => f (z.1 g i)) = 0 := by
      rw [← map_mval_eq_mval_map, ← on_eq]; exact (Submodule.Quotient.mk_eq_zero _).symm
    obtain ⟨x, hx⟩ := exists_cob (U := fun g i => P.mkQ fun z => f (z.1 g i)) (r.map f) φ nor h'.regular.zero
      (fun g k => funext fun i => by
        simp only [Pi.add_apply, MatRep.tensor_apply, mvec, ← map_smul, ← map_sum, ← map_add]
        congr 1; ext z; rw [z.2.1]; simp [mvec, mulVec, dotProduct])
      fun d cyc => (mval_push_eq_mval_comp d φ _).symm.trans ((E _).1 (by
        obtain ⟨a, s⟩ := ((hb t).compl (hb !t) hp h').spanned (d := d) hp j h' (by simp [hn, two_mul]) cyc
        rw [← hP, Submodule.mem_span_range_iff_exists_fun]
        refine ⟨a, funext fun z => ?_⟩
        simpa [Form.on, Det.val_push] using congrFun s.symm ⟨fun g => z.1 (φ g), fun g k => by simp only [map_mul]; exact z.2.1 _ _,
          z.2.2.comp (continuous_induced_rng.2 (continuous_subtype_val.congr fun g => (e g).symm)), by simp⟩))
    exact (E _).2 ((congrArg (moduleFormValue (c i)) (funext hx)).trans (mval_coboundary_eq_zero (k.cycle i) x))
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  have form (t) (a : Fin n → A) : ∃ d, IsForm t j f (r.pull φ) d ∧ IsForm t j f r (Form.push φ d) ∧
      ∑ s, a s • (Form.push φ (b t s)).on f r = (Form.push φ d).on f r := by
    have F := ((hb t).isForm_iff (d := ∑ s, a s • b t s) hp h').2 ⟨a, by simp only [on_eq, mval_sum_smul]⟩
    exact ⟨_, F, .push (s := 1) (by simpa using F) hp h (by simp [e]), by simp only [on_eq, mval_push_eq_mval_comp, mval_sum_smul]⟩
  obtain ⟨d, F, F₁, e₁⟩ := form t fun s => a (.inl s)
  obtain ⟨d', -, F₂, e₂⟩ := form (!t) fun s => a (.inr s)
  obtain ⟨x, hx⟩ := (k.isForm_iff hp h).1 F₁
  obtain ⟨y, hy⟩ := (k'.isForm_iff hp h).1 F₂
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, e₁, e₂, hy] at ha
  obtain ⟨z, u⟩ := (k.compl k' hp h).indep
  have : Sum.elim x y = Pi.single (.inl i) 1 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun s => by
    simpa [vecMul, dotProduct, hx, Pi.single_apply] using congrFun ha (z s))
  obtain rfl : y = 0 := funext fun s => by simpa using congrFun this (.inr s)
  exact ⟨d, F, by simpa using ha⟩

end ArtinAllFields.EF.MC.XiInduction
