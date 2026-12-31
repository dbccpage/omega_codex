import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianConeTopology
noncomputable section
open scoped Classical ComplexConjugate
open NumberField Matrix Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch.PD HermitianFamily
variable {K Γ : Type} [Field K] [NumberField K] [Group Γ] {N : ℕ}

theorem exists_hf (φ : K →+* ℂ) {A : Matrix (Fin N) (Fin N) ℂ} (h : A.IsHermitian) :
    ∃ Q : HermitianFamily K N, ∀ x, ev x Q = (star (φ ∘ x) ⬝ᵥ A *ᵥ (φ ∘ x)).re := by
  have key (w : InfinitePlace K) {A : Matrix (Fin N) (Fin N) ℂ} (h : A.IsHermitian) :
      ∃ Q : HermitianFamily K N, ∀ x, ev x Q = (star (w.embedding ∘ x) ⬝ᵥ A *ᵥ (w.embedding ∘ x)).re := by
    refine ⟨.mk (fun v => if v = w then A else 0) fun v => by split_ifs <;> simp [h], fun x => ?_⟩
    rw [ev, evC_apply, Fintype.sum_eq_single w fun v ne => by simp [ne]]; simp; rfl
  obtain e | e := InfinitePlace.embedding_mk_eq φ
  · exact e ▸ key _ h
  · refine (key (.mk φ) h.transpose).imp fun Q k x => ?_
    rw [k, e, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    exact congrArg (fun z => (star (φ ∘ x) ⬝ᵥ A *ᵥ z).re) (star_star (φ ∘ x))

variable (K N) in
def semi : Submonoid (Function.End (Fin N → K)) where
  carrier := {f | ∃ (A : Matrix (Fin N) (Fin N) K) (σ : K →+* K), ∀ x, f x = A *ᵥ (σ ∘ x)}
  one_mem' := ⟨1, .id K, fun x => (one_mulVec x).symm⟩
  mul_mem' := fun {f g} ⟨A, σ, a⟩ ⟨B, τ, b⟩ => ⟨A * B.map σ, σ.comp τ, fun x => (a (g x)).trans (by
    rw [b, ← mulVec_mulVec]; exact congrArg _ (funext (σ.map_mulVec _ _)))⟩

theorem exists_semi (f : semi K N) (Q : HermitianFamily K N) : ∃ Q' : HermitianFamily K N, ∀ x, ev x Q' = ev (f.1 x) Q := by
  obtain ⟨A, σ, e⟩ := f.2
  choose P h using fun w : InfinitePlace K => exists_hf (w.embedding.comp σ) ((pull A Q).herm w)
  exact ⟨∑ w, P w, fun x => by simp only [map_sum, h, e, ← ev_pull]; rfl⟩

def hermitianLieAction : (InfinitePlace K → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] HermitianFamily K N →ₗ[ℝ] HermitianFamily K N :=
  .mk₂ ℝ (fun A Q => .mk (fun w => Q.mat w * A w + (Q.mat w * A w)ᴴ) fun _ => isHermitian_add_transpose_self _)
    (by intros; ext1; simp [mul_add]; abel) (by intros; ext1; simp) (by intros; ext1; simp [add_mul]; abel) (by intros; ext1; simp)

theorem mat_hermitianLieAction (A) (Q : HermitianFamily K N) (w) : (hermitianLieAction A Q).mat w = Q.mat w * A w + (Q.mat w * A w)ᴴ := rfl

def lie : Matrix (Fin N) (Fin N) K →+ HermitianFamily K N →ₗ[ℝ] HermitianFamily K N :=
  .mk' (fun a => hermitianLieAction fun w => a.map w.embedding) fun a b => by rw [← map_add]; congr 1; ext; simp

theorem ev_lie (a x) (Q : HermitianFamily K N) : ev x (lie a Q) = ev (x + a *ᵥ x) Q - ev x Q - ev (a *ᵥ x) Q := by
  have : lie a Q = pull (1 + a) Q - Q - pull a Q := eq_sub_of_add_eq (eq_sub_of_add_eq (HermitianFamily.ext fun w => by
    simp [lie, mat_hermitianLieAction, pull, Matrix.map_add, (Q.herm w).eq]; noncomm_ring))
  simp [this, ev_pull, add_mulVec]

def lie₂ (j : K) : Matrix (Fin N) (Fin N) K →+ HermitianFamily K N →ₗ[ℝ] HermitianFamily K N × HermitianFamily K N :=
  .mk' (fun a => (lie a).prod (lie (j • a))) fun a b => by ext1; simp

variable [IsTotallyComplex K]

theorem exists_hfRep (r : Γ →* semi K N) : ∃ ρ : Representation ℝ Γ (HermitianFamily K N), ∀ γ x Q, ev x (ρ γ Q) = ev ((r γ⁻¹).1 x) Q := by
  choose P h using fun γ => exists_semi (r γ⁻¹)
  exact ⟨⟨⟨fun γ => ⟨⟨P γ, fun _ _ => ev_ext _ _ (by simp [h])⟩, fun _ _ => ev_ext _ _ (by simp [h])⟩,
    LinearMap.ext fun _ => ev_ext _ _ fun x => by simp [h]; rfl⟩, fun _ _ => LinearMap.ext fun _ => ev_ext _ _ fun x => by simp [h]; rfl⟩,
    fun γ x Q => h γ Q x⟩

def hfRep (r : Γ →* semi K N) : Representation ℝ Γ (HermitianFamily K N) := (exists_hfRep r).choose

variable (r : Γ →* semi K N) (γ : Γ)

theorem ev_hfRep (x Q) : ev x (hfRep r γ Q) = ev ((r γ⁻¹).1 x) Q := (exists_hfRep r).choose_spec γ x Q

omit [IsTotallyComplex K] in
theorem semi_inv (x) : (r γ⁻¹).1 ((r γ).1 x) = x := congrArg (·.1 x) (map_mul_eq_one r (inv_mul_cancel γ))

theorem ev_hfRep' (x Q) : ev ((r γ).1 x) (hfRep r γ Q) = ev x Q := by rw [ev_hfRep, semi_inv]

theorem hfRep_comp {Δ : Type} [Group Δ] (q : Δ →* Γ) : hfRep (r.comp q) = (hfRep r).comp q :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => ev_ext _ _ (by simp [ev_hfRep])

theorem hfRep_pos {Q} (h : Q ∈ pos K N) : hfRep r γ Q ∈ pos K N := fun z ne => by
  have : ∀ᶠ t : ℝ in nhds 0, Q - t • hfRep r γ⁻¹ 1 ∈ pos K N :=
    (Continuous.continuousAt (by fun_prop)).eventually_mem (isOpen_pos.mem_nhds (by simpa))
  obtain ⟨t, t0, m⟩ := this.exists_gt
  have := evalComplex_nonneg_of_eval_nonneg (Q := hfRep r γ (Q - t • hfRep r γ⁻¹ 1)) (fun x => by rw [ev_hfRep]; exact evalComplex_nonneg_of_mem_pos m _) z
  exact (mul_pos t0 (one_mem_pos z ne)).trans_le (by simpa using this)

theorem lie_hfRep {a a'} (h : ∀ x, a' *ᵥ (r γ).1 x = (r γ).1 (a *ᵥ x)) (Q) : lie a' (hfRep r γ Q) = hfRep r γ (lie a Q) := ev_ext _ _ fun x => by
  obtain ⟨x, rfl⟩ : ∃ y, (r γ).1 y = x := ⟨_, by simpa using semi_inv r γ⁻¹ x⟩
  have this (y) : (r γ).1 x + (r γ).1 y = (r γ).1 (x + y) := by obtain ⟨A, σ, e⟩ := (r γ).2; simp [e, mulVec_add]
  simp only [ev_lie, h, this, ev_hfRep']

theorem span_lie₂ {j : K} (hj : ∀ φ : K →+* ℂ, conj (φ j) ≠ φ j) {Q} (h : Q ∈ pos K N) : Submodule.span ℝ (Set.range (lie₂ j · Q)) = ⊤ := by
  set S := Submodule.span ℝ (Set.range (lie₂ j · Q))
  have all (A) : (hermitianLieAction A Q, hermitianLieAction (fun w => w.embedding j • A w) Q) ∈ S := by
    have c := (hermitianLieAction.flip Q).continuous_of_finiteDimensional
    refine (DenseRange.piMap fun _ : Fin N => dense_emb (K := K) (N := N)).induction_on
      (p := fun z => (hermitianLieAction (fun w => of (z · w)) Q, hermitianLieAction (fun w => w.embedding j • of (z · w)) Q) ∈ S) (fun i w => A w i)
      (S.closed_of_finiteDimensional.preimage (.prodMk (c.comp ?_) (c.comp ?_))) fun a => Submodule.subset_span ⟨of a, Prod.ext rfl ?_⟩
    iterate 2 exact continuous_pi fun w => continuous_matrix fun _ _ => by simp only [Matrix.smul_apply, of_apply]; fun_prop
    exact congrArg (hermitianLieAction · Q) (funext fun w => Matrix.ext fun _ _ => w.embedding.map_mul _ _)
  have un (w) : IsUnit (Q.mat w) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
    obtain ⟨x, ne, e⟩ := exists_mulVec_eq_zero_iff.2 z
    refine (h (Pi.single w x) (by simpa)).ne' (Finset.sum_eq_zero fun v _ => ?_)
    rcases eq_or_ne v w with rfl | n; exacts [by simp [e], by simp [n]])
  refine eq_top_iff.2 fun P _ => ?_
  choose A e using fun w => (un w).dvd (a := (w.embedding j - conj (w.embedding j))⁻¹ • (P.2.mat w - conj (w.embedding j) • P.1.mat w))
  convert all A
  all_goals
    ext w a b
    have n1 := sub_ne_zero.2 (hj w.embedding)
    have n2 := sub_ne_zero.2 (hj w.embedding).symm
    simp only [mat_hermitianLieAction, Matrix.mul_smul, ← e, conjTranspose_smul, conjTranspose_sub, (herm _ w).eq]
    simp; field_simp; ring

theorem finrank_hf₂ : Module.finrank ℚ (Matrix (Fin N) (Fin N) K) = Module.finrank ℝ (HermitianFamily K N × HermitianFamily K N) := by
  simp [Module.finrank_matrix, HermitianFamily.finrank_eq, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.finrank]; ring

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
