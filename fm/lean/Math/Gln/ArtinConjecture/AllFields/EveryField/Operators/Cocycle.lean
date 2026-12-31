import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Fourier
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.EquivariantCochains
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartzBasic
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

theorem Stage.isJ (𝔰 : Stage Q K F) (N : ℕ) [NeZero N] : 𝔰.IsMatrixCocycle₂ (𝔰.J N) := by
  have : NeZero 𝔰.j := ⟨𝔰.prime.ne_zero⟩
  obtain ⟨ρ, hρ⟩ := 𝔰.exists_act N
  let : DistribMulAction (GeneralLinearOver K N × GeneralLinearOver K N) (Dual F N) := .compHom _ ρ
  let : MulAction (GeneralLinearOver K N × GeneralLinearOver K N) (Mat K N N) := { smul := move (wild p K)ᶜ, one_smul _ := MayerVietoris₅.move_one, mul_smul _ _ _ := MayerVietoris₅.move_mul .. }
  let : MulAction (GeneralLinearOver K N × GeneralLinearOver K N) (Submodule k (SquareMatrix₁₃ N K)) :=
    { smul γ U := U.map (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val))
      one_smul U := show U.map _ = U by ext; simp
      mul_smul γ δ U := show U.map _ = (U.map _).map _ by ext; simp [-coe_units_inv, mul_assoc] }
  have : ContinuousConstSMul (GeneralLinearOver K N × GeneralLinearOver K N) (Mat K N N) := ⟨MayerVietoris₅.continuous_move⟩
  have : CovariantClass (GeneralLinearOver K N × GeneralLinearOver K N) (Submodule k (SquareMatrix₁₃ N K)) (· • ·) (· ≤ ·) := ⟨fun _ _ _ => Submodule.map_mono⟩
  let S := {y : Mat K N N | idem (wild p K) • (y - 1) ≠ 0}
  let A (U : Submodule k (SquareMatrix₁₃ N K)) := {y ∈ dom p 𝔰.j K N | ¬ Has p 𝔰.j U y}
  let B (U : Submodule k (SquareMatrix₁₃ N K)) := {y ∈ dom p 𝔰.j K N | ¬ Kills 𝔰.j U y}
  have back {R : Submodule k (SquareMatrix₁₃ N K) → Mat K N N → Prop} (h : ∀ (γ : GeneralLinearOver K N × GeneralLinearOver K N) U y, R U y → R (γ • U) (γ • y)) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (U y)
      (m : y ∈ dom p 𝔰.j K N ∧ ¬ R U y) : γ • y ∈ dom p 𝔰.j K N ∧ ¬ R (γ • U) (γ • y) :=
    ⟨MayerVietoris₅.move_mem_dom γ m.1, fun r => m.2 (by simpa only [inv_smul_smul] using h γ⁻¹ _ _ r)⟩
  have h : MayerVietoris₅.IsSetting (GeneralLinearOver K N × GeneralLinearOver K N) S (dom p 𝔰.j K N) A B :=
    { dom _ := ⟨MayerVietoris₅.isOpen_dom, fun γ _ => MayerVietoris₅.move_mem_dom γ⟩
      off _ := ⟨isOpen_ne_fun (by fun_prop) continuous_const, fun γ y m => show _ • (move _ γ y - 1) ≠ 0 by rwa [smul_sub, MayerVietoris₅.smul_move_compl, ← smul_sub]⟩
      openA _ := MayerVietoris₅.isOpen_dom.sdiff MayerVietoris₅.isClosed_near
      openB _ := MayerVietoris₅.isOpen_not_kills
      smulA := back (R := Has p 𝔰.j) fun γ _ _ => MayerVietoris₅.has_move γ (by simp [MayerVietoris₅.wild_mul])
      smulB := back (R := Kills 𝔰.j) fun γ _ _ => MayerVietoris₅.kills_move γ (MayerVietoris₅.wild_coprime ((Fact.out : p.Prime).coprime_iff_not_dvd.2 𝔰.coprime))
      anti _ _ l _ := And.imp_right (mt (MayerVietoris₅.near_mono l))
      mono _ _ l _ := And.imp_right (mt (MayerVietoris₅.kills_anti l))
      botA := Set.sep_eq_self_iff_mem_true.2 fun _ => MayerVietoris₅.not_has_bot
      topA := Set.eq_empty_of_forall_notMem fun _ m => m.2 MayerVietoris₅.near_univ }
  have dm {s : List (MatrixSiteVertex k K N)} {Y} (t : Kron.IsTest (MayerVietoris₅.goodAt (dom p 𝔰.j K N) A B s) Y) : Kron.IsTest (dom p 𝔰.j K N) Y := t.mono fun _ => And.left
  have gd {s : List (MatrixSiteVertex k K N)} {Y} (t : Kron.IsTest (MayerVietoris₅.goodAt (dom p 𝔰.j K N) A B s) Y) : Good 𝔰.cut (ArtinSoluble.L.Op.subs Prod.snd s) (𝔰.fourier Y) := by
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y, m⟩
    · rw [(𝔰.isDist_fourier N).empty]; exact .zero
    refine 𝔰.good_fourier (dm t) ?_ ?_
    · rintro _ ⟨v, a, rfl⟩ _ ⟨w, b, rfl⟩ -
      exact List.Pairwise.forall_of_forall_of_flip (R := fun v w : MatrixSiteVertex k K N => v.2 ≤ w.2 ∨ w.2 ≤ v.2) (by simp) ((t.3 m).2.1.imp .inl) ((t.3 m).2.1.imp Or.inr) a b
    · rintro _ ⟨v, a, rfl⟩
      exact or_iff_not_imp_left.2 fun n y m => (((t.3 m).2.2 v a).resolve_left n).imp And.right And.right
  have : LocallyCompactSpace (Mat K N N) := inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → Af K))
  have : TotallyDisconnectedSpace (Mat K N N) := inferInstanceAs (TotallyDisconnectedSpace (Fin N → Fin N → Af K))
  obtain ⟨J, co, deg, e⟩ := h.exists_susp (x := fun s Y => 𝔰.curveCocycle s (𝔰.fourier Y)) (g := dimX K N)
    ⟨fun s Y Z a b d => by simpa [𝔰.isDist_fourier N Y Z (dm a) (dm b) d] using 𝔰.curveCocycle_lin (gd a) (gd b) 1,
      fun s Y t l => by simpa [𝔰.fourier_zero l] using 𝔰.curveCocycle_lin (gd t) (gd t) 1, fun γ s Y t => by
        refine .trans (congrArg _ (funext fun l => ?_)) ((𝔰.curveCocycle_act (gd t) γ).trans (congrFun (hρ γ) _).symm)
        rw [← 𝔰.fourier_move (dm t) γ]; simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]; rfl⟩
    (fun s Y t => 𝔰.curveCocycle_closed (gd t)) (by simp [dimX, NeZero.ne N]) (fun s Y t => 𝔰.curveCocycle_zero (gd t))
    (Set.eq_empty_of_forall_notMem fun _ m => m.2 MayerVietoris₅.kills_bot)
  refine Classical.epsilon_spec ⟨J, deg, co.dist, fun s Y t z => (e s Y t).2.1 fun y m => ?_,
    fun γ s Y t => (co.eqv γ s Y t).trans (congrFun (hρ γ) _), fun s Y t => (e s Y t).1, fun s Y t i g =>
    (e s Y t).2.2 i fun v a => (g v a).imp_right (.imp_right fun g y m => ⟨⟨t.3 m, (g y m).1⟩, t.3 m, (g y m).2⟩)⟩
  by_cases a : Has p 𝔰.j (MayerVietoris₅.hi s) y; swap; exact .inl (.inr ⟨t.3 m, a⟩)
  by_cases b : Kills 𝔰.j (MayerVietoris₅.lo s) y; swap; exact .inr ⟨t.3 m, b⟩
  have : idem (∅ : Set (Pl K)) = 0 := ArtinSoluble.Z.K.Ad.ev_ext (by simp [ArtinSoluble.Z.K.Ad.ev_idem])
  exact .inl (.inl (z y ⟨m, a, b, fun F _ => subset_closure ⟨0, by simp [parab], by simp [this]⟩⟩))

end ArtinAllFields.EF.Op
