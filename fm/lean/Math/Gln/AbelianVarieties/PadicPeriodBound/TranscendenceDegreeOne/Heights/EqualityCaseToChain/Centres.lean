import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.CentresStep
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.CompletionOfField

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.FC
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt MumfordTateTateForms.LU.S

theorem sec (hS : TruncatedSeriesAuxProperty) (hV : ValuesAtPointStatement) : AllF fun {_ n g} Φ K _ _ => ∀ (p d δ B : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ) (i : Fin n)
    (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x))), z ∈ Φ.T → Φ.fld z ≤ K → Φ.PointDegOne io K z x → Transcendental ℚ (x i) → (∀ t, Φ.deRhamFormOfTensor e t z ∈ K) →
    (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
    ∃ (m C : ℕ) (c : Fin d × Fin (Module.finrank (Φ.Kx io K z x) U) → ℂ_[p]) (φ : RegK Φ K →+* ℂ_[p]), (∀ f, φ f = Φ.val io z x (ext Φ f)) ∧
      (∀ i, ‖x i‖ ≤ 1 ∧ Φ.val io z x (ext Φ (yy Φ i)) = x i) ∧ (∀ a, c a ∈ closure (io '' K)) ∧ ∀ᶠ κ : ℕ in atTop, ∀ M, C * (M + 1) * Nat.log 2 (M + 2) ≤ κ ^ B →
      ∃ (w : Fin m → _) (S : (Uz δ).σ g δ → _ → _) (T : _ → _), Rat Φ K io φ (C * κ ^ B) w ∧ (∀ α a, Low (κ ^ 5) (S α a)) ∧ (∀ α, Shows d x w {i} (∑ a, c a • zi _ (S α a)) (T α)) ∧
        ∀ α (β : Fin n →₀ ℕ), β.degree < M → (T α).coeff β = MvPowerSeries.coeff β
          (tn (S := PadicSeriesRing p n) (fun t β => Φ.val io z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) / (∏ i, (β i).factorial : ℕ)) α) := by
  intro K₀ n g l _ Φ K hF hK fin ee p d δ B _ io z x e i U zT zK pt tr eK mem
  obtain ⟨-, x1, -, φ₀, hφ, -⟩ := hV K₀ n g l Φ K hF hK fin ee p io z x zT zK ⟨pt.1, pt.2.1, pt.2.2.1, pt.2.2.2.trans_ne one_ne_zero⟩
  have fe : ∀ t, MumfordTateTateForms.LU.S.fl Φ (fun s => (2 * Real.pi * Complex.I : ℂ) ^ δ * e s) t = Φ.deRhamFormOfTensor e t := fun t => funext fun τ => by
    simp only [MumfordTateTateForms.LU.S.fl, deRhamFormOfTensor, MumfordTateTateForms.slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
  obtain ⟨m, Cs, cc, hcc, hsec⟩ := hS K₀ n g l Φ K hF hK fin ee p δ io ⟨z, x, i, _, φ₀, fun i => ⟨_, zK (le_sup_right (α := IntermediateField ℚ ℂ)
    (IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)))⟩, U, ⟨zT, zK, pt, tr⟩, ⟨fun f => (hφ f).2.1, fun _ => rfl, fun t => by rw [fe]; exact eK t⟩, by simpa only [fe] using mem⟩ d B
  simp only [fe] at hsec
  choose tα htα using exists_tensor_coordinate_eq (g := g) (δ := δ)
  refine ⟨m, Cs, cc, φ₀, fun f => (hφ f).2.1, fun i => ⟨x1 i, (hφ ⟨_, Subring.subset_closure (.inl (Subring.subset_closure (.inr ⟨i, rfl⟩)))⟩).2.1.symm.trans
    ((hφ _).2.2.2 i rfl)⟩, hcc, hsec.mono fun κ h M l => ?_⟩
  obtain ⟨w, rt, h⟩ := h M l
  choose S T lo sh hT using h
  refine ⟨w, _, _, rt, fun α => lo (tα α), fun α => sh (tα α), fun α β h => ?_⟩
  refine (hT _ β h).trans (Eq.trans ?_ (congrArg (MvPowerSeries.coeff β) (htα α (PadicSeriesRing p n) _)).symm)
  refine (eq_div_of_mul_eq (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)) ?_)
  rw [val_iteratedDerivative_eq_tsum hF io zT x (fe _ ▸ flatSection_mem_analytic hF _ _)]; exact mul_comm _ _

section
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} (s : Bse c p) {J : Type} [Fintype J] (U : Fin ((card (Fin n) + 2) * (3 * s.b + 1) + 3) ↪ Ax) (C : ℕ)
def oo : BoxSides c.b (Fin n) := sub s.e (⟨Sum.inl, Sum.inl_injective⟩ : Fin n ↪ c.V) (· = s.i)
def aa : BoxSides c.b Ax := sub s.e (⟨Sum.inr, Sum.inr_injective⟩ : Ax ↪ c.V) fun _ => False
def Key (j : ℕ) (y : (Ax → PadicSeriesRing p n) × (Ax → PadicSeriesRing p n) × Matrix ((Uz δ).σ g δ) J (PolynomialsIn c.V) × (J → PolynomialsIn c.V) × 𝓞 K × (c.V → MvPolynomial (Fin n) (𝓞 K))) : Prop :=
      (y.2.2.2.2.1 ≠ 0 ∧ ∀ u, (y.2.2.2.2.2 u).totalDegree * c.Q₀ j ≤ C * c.Q j ∧ ∀ t ∈ insert y.2.2.2.2.1 (Set.range (y.2.2.2.2.2 u).coeff), ∀ σ : K →+* ℂ,
        ‖σ t‖ ≤ Real.exp (C * c.Q j / c.Q₀ j)) ∧ InC s.π.io (c.Q₀ j ^ 3) y.1 ∧
      (∃ (t : ℕ) (d : (c.X j).S), (∀ u, t * (aa s).e j u * c.τ j ≤ c.Q₀ j ^ 4) ∧ s.π.φ j d ≠ 0 ∧ ∀ u β, ∃ f : (c.X j).S,
        (∀ x ∈ [d, f], x.1 ∈ RegK Φ K ∧ (c.X j).HasIntegralSize t x) ∧ s.π.φ j d * MvPowerSeries.coeff β (y.1 u) = s.π.φ j f) ∧
      (∀ u ∈ s.W, y.2.1 u = s.T.pr.w j u) ∧ (∀ u, y.2.1 u = y.1 u ∨ ∀ α m, (y.2.2.1 α m).degreeOf (Sum.inr u) = 0) ∧
      InC (V := c.V) s.π.io (c.Q₀ j ^ 3) (Sum.elim (s.π.xs j) y.2.1) ∧
      Nr' (V := c.V) s.π.io (s.π.r j) ((oo s).e j) (Sum.elim (s.π.xs j) y.2.1) (fun u => .C (y.2.2.2.2.1 : K)⁻¹ * (y.2.2.2.2.2 u).map (algebraMap _ _)) ∧
      (∀ m, Low (c.κ j ^ 5) (y.2.2.2.1 m) ∧ Ord (fun u => .C (y.2.2.2.2.1 : K)⁻¹ * (y.2.2.2.2.2 u).map (algebraMap _ K)) true (2 * k) (y.2.2.2.1 m) ∧ ∀ α, Low (c.κ j ^ 5) (y.2.2.1 α m)) ∧
      ∀ α, (∀ i, ((s.T.pr.F j - y.2.2.1 *ᵥ y.2.2.2.1) α).degreeOf (Sum.inr (U i)) = 0) ∧ Tiny (V := c.V) (fun u => setVariableZero s.i (Sum.elim (s.π.xs j) y.2.1 u)) (2 * k)
        (fun _ => 4 * k * c.Q₀ j) ((p : ℝ) ^ (c.τ j * s.π.r j))⁻¹ ((s.T.pr.F j - y.2.2.1 *ᵥ y.2.2.2.1) α)
theorem bo (J : Type) [Fintype J] : ∃ ξ : c.BoxesWithCopies J, ξ.Off s.N.I ∧ ξ.Off (Base (c := c)) ∧ ∀ᶠ j in c.UU, ξ.m j = c.Q j ^ (2 * k + 2) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℕ × J)
  obtain ⟨ξ, ξ₁, ξ₂, -⟩ := (s.hul.1.new _ fun j => s.N.I j ∪ Base (c := c) j).2 ⟨(c.Q · ^ (2 * k + 2)), fun _ => ⟨f, hf⟩,
    (c.Q_top.eventually_ge_atTop 2).mono fun j h => h.trans (Nat.le_self_pow (by omega) _)⟩
  obtain ⟨ξ', a, b⟩ : ∃ ξ' : c.BoxesWithCopies J, ξ'.m = ξ.m ∧ ∀ i, ξ'.I i = ξ.I (2 * i + 1) :=
    ⟨⟨ξ.m, fun j => (Function.Embedding.prodMap ⟨fun i => 2 * i + 1, fun _ _ h => by simpa using h⟩ (.refl _)).trans (ξ.e j), ξ.ok⟩, rfl, fun _ => by unfold BoxesWithCopies.I; rfl⟩
  exact ⟨ξ', fun i => b i ▸ (ξ₂ i).mono fun j h => (Finset.disjoint_union_right.1 h).1, fun i => b i ▸ (ξ₂ i).mono fun j h => (Finset.disjoint_union_right.1 h).2,
    .of_forall fun j => congrFun (a.trans ξ₁) j⟩
theorem build (Z : ℕ → (Ax → PadicSeriesRing p n) → Prop) (nu : ∀ᶠ j in c.UU, (∀ u, (aa s).e j u ≤ c.Q₀ j) ∧ (∀ u, (oo s).e j u ≤ c.Q₀ j) ∧ c.τ j ^ 3 ≤ c.Q₀ j ∧ (c.Q₀ j ^ 3 + 1) * c.Q₀ j * c.κ j ≤ s.π.r j)
    (key : ∀ᶠ j in c.UU, ∃ y, Key (J := J) s U C j y ∧ Z j y.1) : ∃ χ : s.Cut, card χ.J = card J ∧ ∀ᶠ j in c.UU, Z j (χ.Λ.w j) := by
  obtain ⟨C₁, num⟩ := s.num
  obtain ⟨y, key⟩ := key.choice
  obtain ⟨key, hZ⟩ := eventually_and.1 key
  have tm : ∀ u, Lil c.b (fun j => ((c.Q₀ j ^ 3 : ℕ) + 1) * (aa s).e j u) (s.π.r ·) := fun u => squeeze_zero' (.of_forall fun _ => by positivity)
    ((nu.and c.κ_pos).mono fun j h => div_le_of_le_mul₀ (by positivity) (inv_nonneg.2 (Nat.cast_nonneg _)) (by
      rw [le_inv_mul_iff₀' (Nat.cast_pos.2 h.2)]
      beta_reduce
      exact_mod_cast le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.1.1 u))) h.1.2.2.2)) (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp c.κ_top))
  have loc : ∀ w : ℕ → Ax → PadicSeriesRing p n, (∀ᶠ j in c.UU, InC s.π.io (c.Q₀ j ^ 3) (w j)) → ∃ Λ : s.π.Loc, Λ.o = oo s ∧ Λ.a = aa s ∧ Λ.w = w ∧ Λ.N = (c.Q₀ · ^ 3) ∧
      ∀ j, Function.Surjective (Λ.sh j) := fun w h => by
    obtain ⟨ψ, q, Λ, e⟩ := s.loc.1 c.Gx (fun j => (c.eG j).toEmbedding) (oo s) (aa s) w (c.Q₀ · ^ 3) ⟨1, .of_forall fun j => by rw [one_mul, card_congr (c.eG j)]⟩ tm
      (h.mono fun j h u β => pow_mul_mem_integers_of_mem_closure _ _ _ (h u β))
    refine ⟨Λ, ?_⟩
    subst e
    exact ⟨rfl, rfl, rfl, rfl, fun j => (c.eG j).surjective⟩
  obtain ⟨Λ, a₁, a₂, a₃, -, a₅⟩ := loc (fun j => (y j).1) (key.mono fun j h => h.2.1)
  obtain ⟨Λ', b₁, b₂, b₃, b₄, b₅⟩ := loc (fun j => (y j).2.1) (key.mono fun j h u => h.2.2.2.2.2.1 (.inr u))
  obtain ⟨ξ, ξ₁⟩ := bo s J
  refine ⟨⟨J, ξ, Λ, Λ', fun j => (y j).2.2.1, fun j => (y j).2.2.2.1, ⟨fun j => (y j).2.2.2.2.1, fun j => (y j).2.2.2.2.2, C, key.mono fun j h => h.1⟩,
    fun j u => setVariableZero s.i (Sum.elim (s.π.xs j) (y j).2.1 u), U.trans ⟨Sum.inr, Sum.inr_injective⟩, ξ₁, ⟨⟨c.good _ ?_, ?_⟩, b₁.trans a₁.symm, b₂.trans a₂.symm, ?_,
    fun j => ⟨a₅ j, b₅ j⟩⟩, ?_, fun C => ?_⟩, rfl, show ∀ᶠ j in c.UU, Z j (Λ.w j) by rw [a₃]; exact hZ⟩
  · filter_upwards [nu, num] with j h h' i using h.2.2.1.trans (h'.2.2.2.1 (.inl i)).ge
  · rw [a₁, a₂]; exact .of_forall fun j => ⟨fun u => if_neg id, fun _ => rfl⟩
  · rw [Loc.Rat, a₂, a₃]; exact key.mono fun j h => h.2.2.1
  · rw [a₃, b₁, b₃, b₄]
    filter_upwards [key] with j ⟨_, _, _, h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨h₁, h₂, le_rfl, List.forall_mem_cons.2 ⟨⟨InC.kil h₃ _, fun u β l => ?_⟩, List.forall_mem_singleton.2 ⟨h₃, h₄⟩⟩, h₅, fun α => (h₆ α).1⟩
    rw [coeff_setVariableZero, if_pos (Nat.lt_one_iff.1 ((l s.i).trans_eq (if_pos rfl)))]; exact h₄ u β l
  · rw [b₁]
    filter_upwards [key, nu, c.τ_top.eventually_ge_atTop (2 * C)] with j h u t α a β l l'
    exact ((h.2.2.2.2.2.2.2.2 α).2 a β l fun i => (l' i).trans_le (Nat.mul_le_mul_left _ (u.2.1 i))).trans
      (inv_anti₀ (pow_pos (one_pos.trans_le p1) _) (pow_le_pow_right₀ p1 (ar'' t (s.π.o.fin j).2.1)))
end

theorem cutTail (hP : TruncatedSeriesPolynomial) (hM : GeneratorAndPrimePowerElement) (hO : OrdStmt) : AllF fun {_ n g} Φ K l _ => ∀ [NumberField K] (p k δ E b : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ) (i : Fin n)
    (J : Type) [Fintype J] (m C : ℕ) (cc : J → ℂ_[p]) (φ : RegK Φ K →+* ℂ_[p]) (Z : ℕ → (Fin m → MvPolynomial (Fin n) ℂ_[p]) → Prop), Φ.Point io K z x →
    (∀ f, φ f = Φ.val io z x (ext Φ f)) → (∀ i, ‖x i‖ ≤ 1 ∧ Φ.val io z x (ext Φ (yy Φ i)) = x i) → (∀ a, cc a ∈ closure (io '' K)) →
    (∀ᶠ κ : ℕ in atTop, ∀ M, C * (M + 1) * Nat.log 2 (M + 2) ≤ κ ^ (E * 17) →
      ∃ (w : Fin m → MvPolynomial (Fin n) ℂ_[p]) (S : (Uz δ).σ g δ → J → MvPolynomial (Fin n ⊕ Fin m) ℤ) (T : (Uz δ).σ g δ → MvPolynomial (Fin n) ℂ_[p]),
        Z κ w ∧ Rat Φ K io φ (C * κ ^ (E * 17)) w ∧ (∀ α a, Low (κ ^ 5) (S α a)) ∧ (∀ α, Shows (2 * k) x w {i} (∑ a, cc a • zi _ (S α a)) (T α)) ∧
        ∀ α (β : Fin n →₀ ℕ), β.degree < M → (T α).coeff β = MvPowerSeries.coeff β
          (tn (S := PadicSeriesRing p n) (fun t β => Φ.val io z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) / (∏ i, (β i).factorial : ℕ)) α)) →
    ∃ m', ∀ A (Ax : Type) [Fintype Ax] [DecidableEq Ax] (c : Cx A Φ K l k δ Ax) (s : Bse c p) (W : Fin m' ↪ Ax), c.E = E → s.b = b → s.i = i → s.π.Over io z x →
      (∀ u, W u ∉ s.W) → s.f = tn (fun t β => Φ.val io z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) / (∏ i, (β i).factorial : ℕ)) →
      ∃ χ : s.Cut, card χ.J = card J ∧ ∀ᶠ j in c.UU, ∃ w, Z (c.κ j) w ∧ ∀ u, χ.Λ.w j u = 0 ∨ ∃ a, χ.Λ.w j u = (w a : PadicSeriesRing p n) := by
  intro K₀ n g l _ Φ K hF hK fin ee _ p k δ E b _ io z x e i J _ m Cs cc φ₀ Z pt hφ x1 hcc hsec
  refine ⟨card (Fin m ⊕ MumfordTateTateForms.LU.S.Ax (Option Empty) Empty (b + 4) ⊕ Fin ((card (Fin n) + 2) * (3 * b + 1) + 3)), fun A Ax _ _ c s W hE hb hi ov dj hf => ?_⟩
  subst hE hb hi
  obtain ⟨ι, dj⟩ : ∃ ι : (Fin m ⊕ MumfordTateTateForms.LU.S.Ax (Option Empty) Empty (s.b + 4) ⊕ Fin ((card (Fin n) + 2) * (3 * s.b + 1) + 3)) ↪ Ax, ∀ u, ι u ∉ s.W :=
    ⟨(equivFin _).toEmbedding.trans W, fun _ => dj _⟩
  obtain ⟨_, _, _, Cm, _, -, -, -, -, -, -, int, -, -, apx⟩ := hM K p s.π.io
  obtain ⟨cE, pol⟩ := hP K p s.π.io Empty Empty.elim (2 * k) (s.b + 4) fun i => i.elim
  have rg : closure (io '' K) ⊆ closure (Set.range s.π.io) := closure_mono (by rintro _ ⟨w, h, rfl⟩; exact ⟨⟨w, h⟩, ov.2.2.2.1 _⟩)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ i, ‖cc i‖) (Nat.one_lt_cast (α := ℝ).2 (Fact.out : p.Prime).one_lt)
  have con := con apx int (c := cc) (L := L) fun a => ⟨rg (hcc a), (Finset.single_le_sum (f := fun i => ‖cc i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans hL.le⟩
  obtain ⟨a₀, aC⟩ := ar Cs cE Cm n k p L
  obtain ⟨C₁, num⟩ := s.num
  have nu : ∀ᶠ j in c.UU, (∀ u, (aa s).e j u ≤ c.Q₀ j) ∧ (∀ u, (oo s).e j u ≤ c.Q₀ j) ∧ c.τ j ^ 3 ≤ c.Q₀ j ∧
      CentresNumericalCondition (c.κ j) (c.κ j ^ c.E) (c.Q₀ j) (c.τ j) (s.π.r j) (c.Q j) s.b a₀ := by
    obtain ⟨C, t, ρ, -, fr⟩ := s.fre.1.2.2
    filter_upwards [num, fr, c.κ_top.eventually_ge_atTop (a₀ + 2), (c.τ_κ 3).le 1] with j u fr k₁ k₂
    have t₁ : c.Q₀ j ^ 4 ≤ t j := (Nat.le_self_pow (by omega) _).trans fr.2.1
    have := nums k₁ (Nat.le_self_pow c.CE.2.1.ne' _) (u.1.trans (pow_mul' _ _ _)) (by simpa using k₂) (le_trans (by
      rw [show 8 = 4 + 4 from rfl, pow_add]; exact Nat.mul_le_mul t₁ (t₁.trans (Nat.le_add_left _ _))) fr.2.2.1) u.2.1.2.1 u.2.1.1 u.2.1.2.2
    refine ⟨fun v => ((if_neg id).trans (u.2.2.2.1 _)).trans_le (Nat.div_le_self _ _), fun v => ?_, le_trans (by simpa using k₂) this.2.1, this⟩
    by_cases h : v = s.i
    exacts [(if_pos h).trans_le this.1, (if_neg h).trans_le (u.2.2.2.1 _).le]
  refine build s (J := J) ((Function.Embedding.inr.trans Function.Embedding.inr).trans ι) (n + (cE + p + Cm) * 4)
    (fun j v => ∃ w, Z (c.κ j) w ∧ ∀ u, v u = 0 ∨ ∃ a, v u = (w a : PadicSeriesRing p n))
    (nu.mono fun j h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩) ?_
  · filter_upwards [nu, c.κ_top.eventually hsec, c.κ_top.eventually pol, s.T.pr.ok, ov.2.2.2.2, c.κ_pos] with j ⟨n₁, n₂, _, q1, _, n₃, n₄, n₅, n₆, n₇, _, n₈, n₉, n₁₀, n₁₁⟩ sec pol pr ov' κ0
    rw [← pow_mul] at n₄ n₅ n₇
    have xs : s.π.xs j = fun i => .C (x i) + .X i := funext fun i => congrArg (MvPowerSeries.C · + _) ((ov' _).trans (x1 i).2)
    obtain ⟨w₁, S, T, hZ, rt, lo, sh, hT⟩ := sec (n * (4 * k * c.Q₀ j) + 2 * k) ((aC.2.2.2.1 _ q1).trans n₄)
    obtain ⟨c', bd, hc⟩ := con (c.τ j * s.π.r j + c.Q₀ j ^ 3 * c.κ j ^ 5)
    obtain ⟨w₃, b₃, hG⟩ := pol _ _ _ _ ((aC.2.2.2.2 _).trans n₁₀) bd
    choose G lG sG using hG
    have x2 := fun i => And.intro (rg (pt.2.2.1.1 i)) (x1 i).1
    rw [xs] at pr
    have st := step (N := c.Q₀ j ^ 3) (w' := s.T.pr.w j) (F := s.T.pr.F j) (f := s.f) (D := 4 * k * c.Q₀ j) hO apx ι dj x2
      (fun u β => ⟨mem_cl.1 (cl_div (fun i => C_add_X_mem_closure (x2 i).1 i) pr.1 (pr.2.1 u).1) β, le_trans (by
        have := (mem_admissible_iff.1 ((pr.2.1 u).2.2.1 β)).2
        rwa [norm_mul, np, inv_mul_le_iff₀ (pow_pos (one_pos.trans_le p1) _), mul_one] at this) (pow_le_pow_right₀ p1 n₃)⟩)
      (fun u β => ⟨rg (rt.choose_spec.2 u β).1, (rt.choose_spec.2 u β).2.1.trans (pow_le_pow_right₀ p1 ((Nat.mul_le_mul_right _ aC.1).trans n₅))⟩)
      lo sh b₃ (aC.2.1.trans n₆) (fun m => low_of_le₂ (lG m) (Nat.pow_le_pow_right κ0 (Nat.le_succ _))) sG
      (fun α => (pr.2.2 α).2.1) hc (fun α β h => (hT α β h).trans (congrArg (MvPowerSeries.coeff β) (congrFun hf α).symm))
      (fun α γ γ' β h h' => by
        have := (pr.2.2 α).2.2 γ γ' β h (h'.trans ((mul_assoc _ _ _).ge.trans ((Nat.mul_le_mul_right _ aC.2.2.1).trans n₈)))
        by_cases u : γ' = 0
        · rw [if_pos u] at this ⊢; exact this
        · rw [if_neg u] at this ⊢; exact this) ((oo s).e j) (s.π.r j)
    obtain ⟨v₁, w, S', G', N', a', z₁, z₂, z₃, c₁, z₄⟩ := st
    rw [← xs] at z₄
    refine ⟨(v₁, w, S', G', N', a'), ⟨⟨z₁, fun u => ⟨?_, fun t h σ => ((z₂ u).2 t h σ).trans ?_⟩⟩, z₃, ?_, z₄⟩, w₁, hZ, c₁⟩
    · calc _ ≤ n * c.Q₀ j * c.Q₀ j := Nat.mul_le_mul_right _ ((z₂ u).1.trans ((Finset.sum_le_sum fun i _ => n₂ i).trans_eq (by simp)))
        _ ≤ _ := (mul_assoc _ _ _).le.trans (Nat.mul_le_mul (Nat.le_add_right _ _) n₉)
    · exact ar' q1 n₁₁
    · obtain ⟨d, d0, h⟩ := rat ⟨hF, hK, fin⟩ rt
      have e : ∀ f : RegK Φ K, s.π.φ j ⟨f, (c.X j).le f.2⟩ = φ₀ f := fun f => (ov' _).trans (hφ f).symm
      refine ⟨_, ⟨d, (c.X j).le d.2⟩, fun u => (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ aC.1) (n₁ u))).trans n₇, by rwa [e], fun u β => ?_⟩
      obtain ⟨f, h₁, h₂⟩ := h (MvPowerSeries.coeff β (v₁ u)) ((c₁ u).imp (fun h => by rw [h, map_zero]) fun ⟨y, h⟩ => ⟨y, β, by rw [h]; rfl⟩)
      exact ⟨⟨f, (c.X j).le f.2⟩, List.forall_mem_cons.2 ⟨⟨d.2, (h₂ _ _).1⟩, List.forall_mem_singleton.2 ⟨f.2, (h₂ _ _).2⟩⟩, by rwa [e, e]⟩

theorem _root_.TranscendenceDegreeOne.E.tieToChainCutStatement_holds : TieToChainCutStatement := fun hS hP hM hO hV K₀ n g l _ Φ K hF hK fin ee _ p k δ E b _ io z x e i U zT zK pt tr eK mem => by
  obtain ⟨m, Cs, cc, φ₀, hφ, x1, hcc, hsec⟩ := sec hS hV K₀ n g l Φ K hF hK fin ee p (2 * k) δ (E * 17) io z x e i U zT zK pt tr eK mem
  obtain ⟨m', h⟩ := cutTail hP hM hO K₀ n g l Φ K hF hK fin ee p k δ E b io z x e i _ m Cs cc φ₀ (fun _ _ => True) ⟨pt.1, pt.2.1, pt.2.2.1, pt.2.2.2.trans_ne one_ne_zero⟩ hφ x1 hcc
    (hsec.mono fun κ h M u => (h M u).imp fun _ h => h.imp fun _ h => h.imp fun _ h => ⟨trivial, h⟩)
  exact ⟨m', fun A Ax _ _ c s W hE hb hi ov dj hf => (h A Ax c s W hE hb hi ov dj hf).imp fun χ h => h.1.trans (by simp)⟩

end TranscendenceDegreeOne.E.FC
