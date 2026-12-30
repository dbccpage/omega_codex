import Gln.GaussianModel.TensorProducts.CuspForms.SmoothVector
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Main
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace UnramifiedPlaces
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def TemperedOffLevel : Prop := ∀ {n M q : ℕ} {A : GaussianFoundations.Ideles.Place ℚ → Fin n → ℂ} {F : GL (Fin n) Grand.𝔸 → ℂ},
  GaussianTensorProducts.IsVector M A F → q.Prime → ¬q ∣ 6 * M → ∀ i, ‖A (GaussianTensorProducts.place q) i‖ = 1

variable (E) in
def RamanujanAt : Prop := ∀ (n : ℕ) (v : Pl E) (φ : G E n → ℂ) (α : Fin n → ℂ),
  RamanujanBound.Statement.IsCuspForm φ → RamanujanBound.Statement.HasSatake v φ α → ∀ i, ‖α i‖ = 1

theorem isCuspK_iff {φ : G E n → ℂ} : IsCuspK φ ↔ RamanujanBound.Statement.IsCuspForm φ := by
  have e : IsCuspidalK φ ↔ RamanujanBound.Statement.IsCuspidal φ := by
    simp only [IsCuspidalK, RamanujanBound.Statement.IsCuspidal, GeneralLinearForms.Main.SatakeParameterComparison.unipotent_eq]
  exact ⟨fun h => ⟨h.ne, h.cont, h.bdd, h.inv, e.1 h.cusp⟩, fun h => ⟨h.ne_zero, h.continuous, h.bounded, h.left, e.2 h.cuspidal⟩⟩

theorem hasSatakeK_iff {v : Pl E} {φ : G E n → ℂ} {α : Fin n → ℂ} : HasSatakeK v φ α ↔ RamanujanBound.Statement.HasSatake v φ α := by
  have e (ϖ : (v.adicCompletion E)ˣ) (j : ℕ) : (RamanujanBound.Statement.heckeMatrix ϖ j : GL (Fin n) _) = blockScalarDiagonal j ϖ := by
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    exact apply_ite Units.val _ _ _
  refine ⟨fun h => ⟨h.unr, fun ϖ hϖ j h1 hj g => ?_⟩, fun h => ⟨h.unramified, fun ϖ hϖ j h1 hj g => ?_⟩⟩
  · rw [e]; exact h.eig ϖ hϖ j h1 hj g
  · have := h.hecke ϖ hϖ j h1 hj g
    rw [e] at this; exact this

def toRelease (f : EigenformK n E) : FormsOfAllRanks.Statement.Eigenform n E :=
  ⟨f.φ, f.S, f.α, isCuspK_iff.1 f.cusp, fun v hv => hasSatakeK_iff.1 (f.sat v hv)⟩

def ofRelease (f : FormsOfAllRanks.Statement.Eigenform n E) : EigenformK n E :=
  ⟨f.φ, f.S, f.α, isCuspK_iff.2 f.cusp, fun v hv => hasSatakeK_iff.2 (f.satake v hv)⟩

theorem mem_params (f : EigenformK n E) (v : Pl E) (i : Fin n) : f.α v i ∈ f.params v :=
  Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem eigen_of_par {f : Form E} {S : Finset (Pl E)} {a : Sys E} (h : Par f S a) : Eigen f :=
  S.eventually_cofinite_notMem.mono fun v hv => ⟨a v, h v hv⟩

theorem exists_place (v : Pl ℚ) : ∃ q : ℕ, q.Prime ∧ GaussianTensorProducts.place q = v := by
  obtain ⟨⟨q, p⟩, rfl⟩ := Rat.HeightOneSpectrum.primesEquiv.symm.surjective v
  refine ⟨q, p, ?_⟩
  unfold GaussianTensorProducts.place
  first
    | exact congrArg _ (dite_eq_left p)
    | exact congrArg _ (Subtype.ext (by simp [p]))

theorem eigenform_rat (h : TemperedOffLevel) (f : FormsOfAllRanks.Statement.Eigenform n ℚ) : ∀ᶠ v in cofinite, ∀ i, ‖f.α v i‖ = 1 := by
  obtain ⟨N, F, hF⟩ := GaussianTensorProducts.exists_vector f
  have ne : 6 * N ≠ 0 := mul_ne_zero (by norm_num) hF.level_ne
  obtain ⟨S, -, mem⟩ := (hF.mono (dvd_mul_left N 6) ne).exists_isForm
  refine S.eventually_cofinite_notMem.mono fun v o => ?_
  obtain ⟨q, p, rfl⟩ := exists_place v
  exact h hF p fun d => o ((mem _).2 ((GaussianTensorProducts.Cusp.Smooth.mem_place p).2 d))

theorem temperedAE_rat (h : TemperedOffLevel) (n : ℕ) : TemperedAlmostEverywhereInRank ℚ n := by
  intro f _ hf
  obtain ⟨S, a, ha⟩ := GeneralLinearForms.Proofs₂.TemperedEverywhere_ends.par f hf
  obtain ⟨X, hX⟩ := (s_eig ℚ).1 f S a ha
  refine ((eigenform_rat h (toRelease X)).and S.eventually_cofinite_notMem).mono fun v t => ?_
  refine ⟨a v, ha v t.2, fun z hz => ?_⟩
  rw [← hX v t.2] at hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  exact t.1 i

theorem exists_eigenform {v : Pl E} {φ : G E n → ℂ} {α : Fin n → ℂ} (c : RamanujanBound.Statement.IsCuspForm φ) (s : RamanujanBound.Statement.HasSatake v φ α) :
    ∃ X : EigenformK n E, v ∉ X.S ∧ X.α v = α := by
  obtain ⟨ψ, c, s, -, all⟩ := RamanujanBound.Cusp.exists_central c s
  have fin := eventually_cofinite.1 all
  have : ∀ u : Pl E, ∃ β : Fin n → ℂ, (u = v → β = α) ∧ (u ∉ fin.toFinset → RamanujanBound.Statement.HasSatake u ψ β) := fun u => by
    by_cases e : u = v
    · subst e
      exact ⟨α, fun _ => rfl, fun _ => s⟩
    by_cases o : u ∈ fin.toFinset
    · exact ⟨α, fun _ => rfl, fun o' => absurd o o'⟩
    · obtain ⟨β, hβ⟩ := not_not.1 fun k => o (fin.mem_toFinset.2 k)
      exact ⟨β, fun e' => absurd e' e, fun _ => hβ⟩
  choose β b1 b2 using this
  refine ⟨⟨ψ, fin.toFinset, β, isCuspK_iff.2 c, fun u o => hasSatakeK_iff.2 (b2 u o)⟩, fun o => ?_, b1 v rfl⟩
  exact fin.mem_toFinset.1 o ⟨α, s⟩

theorem ramanujan_at (U : ∀ f : Form E, Eigen f → ∀ v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ = 1) : RamanujanAt E := by
  intro n v φ α c s i
  obtain ⟨X, o, rfl⟩ := exists_eigenform c s
  obtain ⟨f, hf⟩ := (s_eig E).2 n i.pos X
  exact U f (eigen_of_par hf) v _ (hf v o) _ (mem_params X v i)

theorem ramanujan_at_of_tempered (T : ∀ f : Form E, Eigen f → f.Tempered) : RamanujanAt E :=
  ramanujan_at fun f hf => (T f hf).2.2.2.1

theorem ramanujan_at_of_unramified (U : GeneralLinearForms.Main.Unramified E) : RamanujanAt E :=
  ramanujan_at fun f _ => U f

theorem eigenform_of_temperedAE (T : ∀ n, TemperedAlmostEverywhereInRank E n) (f : FormsOfAllRanks.Statement.Eigenform n E) : ∀ᶠ v in cofinite, ∀ i, ‖f.α v i‖ = 1 := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨g, hg⟩ := (s_eig E).2 n i.pos (ofRelease f)
  have t : ∀ᶠ v in cofinite, ∃ a, Sat v g.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := T _ g rfl (eigen_of_par hg)
  refine (t.and f.S.eventually_cofinite_notMem).mono ?_
  rintro v ⟨⟨a, ha, one⟩, o⟩
  refine one _ ?_
  rw [satake_uniqueness E g v a _ ha (hg v o)]
  exact mem_params (ofRelease f) v i

theorem temperedAE_of_induction (h : TemperedOffLevel) (w : WeakInduction ℚ E) : ∀ n, TemperedAlmostEverywhereInRank E n :=
  (unit_moduli_pass_along_extensions ℚ E).1 w (temperedAE_rat h)

theorem ramanujan_at_of_induction (h : TemperedOffLevel) (p : LiftsAndProducts) (x : HalfIntegralExponents) (m : WPr E) (w : WeakInduction ℚ E) :
    RamanujanAt E :=
  ramanujan_at_of_tempered fun f _ => (s_TemperedEverywhere_St_EvI p x ℚ E m w).2 (temperedAE_rat h) f

theorem ramanujan_at_of_theoremC [IsTotallyReal E] (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (T : ∀ n, TemperedAlmostEverywhereInRank E n) : RamanujanAt E :=
  ramanujan_at_of_tempered fun f hf =>
    have := (numberFieldPlaces_residueCard_holds E).2.1
    (hC E).2.1 f (Or.inl (T _ f rfl hf).exists)

theorem ramanujan_rat_of_theoremC (h : TemperedOffLevel) (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) : RamanujanAt ℚ :=
  ramanujan_at_of_theoremC hC (temperedAE_rat h)

theorem ramanujan_of_weakTransfers (h : TemperedOffLevel) (p : LiftsAndProducts) (w : AllWeakTransfers) (n : ℕ) : RamanujanBound.Statement.Ramanujan n :=
  fun k _ _ => ramanujan_at_of_tempered (fun f _ => ((s_GammaPoleCount_St_W2 p w).2 ℚ (temperedAE_rat h) k).1 f) n

theorem ramanujan_of_transfers (h : TemperedOffLevel) (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (n : ℕ) : RamanujanBound.Statement.Ramanujan n :=
  ramanujan_of_weakTransfers h (GeneralLinearForms.AdelicTransferComparison.toBoth t).1 (GeneralLinearForms.AdelicTransferComparison.toBoth t).2 n

end UnramifiedPlaces
