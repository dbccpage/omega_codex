import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Value
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  [Nonempty J] {𝔈 : Curve p} {Q : Quad p k 𝔈} {s : Bool} {r : ℕ} {𝔠 : Cut p} {Ω : ℂ_[p]} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]}
  {κ κ' : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]}

def lift (h : Q.IsCochain 𝔠 r κ) (t : List (FramedVertex k J)) (φ : (J → k) → ℤ) : Dual Q J := .mk _ (h.witt t φ)

theorem eqv_lift (h : Q.IsCochain 𝔠 r κ) : Eqv 𝔠 (.id (GL J k)) FramedVertex.U (lift h) where
  add t φ ψ a b := Dual.inj (h.add t φ ψ a b)
  smul γ t φ a := Dual.ext fun α => by rw [Dual.ev_smul]; exact h.smul γ t φ a α
  rel t φ _ b := Dual.inj (congrFun (h.rel t b) φ)

theorem lift_deg (h : Q.IsCochain 𝔠 r κ) {t : List (FramedVertex k J)} (l : t.length ≠ r) (φ) : lift h t φ = 0 := Dual.inj (congrFun (h.deg t l) φ)

theorem Eqv.isCochain {f : List (FramedVertex k J) → ((J → k) → ℤ) → Dual Q J} (h : Eqv 𝔠 (.id (GL J k)) FramedVertex.U f) (r : ℕ) :
    Q.IsCochain 𝔠 r fun t φ => Dual.val (Ker.trunc FramedVertex.U f r t φ) where
  witt _ _ := Dual.mem _
  deg t l := funext fun _ => by simp [Ker.trunc, l]
  rel t l := funext fun _ => by simp [Ker.trunc, l]
  add t φ ψ a b := by rw [(h.trunc moves r).add t φ ψ a b, map_add]
  smul γ t φ a α := by rw [(h.trunc moves r).smul γ t φ a]; exact Dual.ev_smul γ _ α

theorem exists_kernel (hμ : Q.IsEis s Ω μ) (𝔠 : Cut p) : ∃ κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p], Q.IsKernel 𝔠 μ κ := by
  have h := eqv_sczechCocycle (J := J) (𝔠 := 𝔠) hμ
  obtain ⟨g, hg, H⟩ := h.d.exact_framedVertex (Dual.bijective 𝔠) (fun _ _ _ => Z.K.cob_cob) (sczechCocycle_closed hμ)
  refine ⟨_, (h.sub hg).isCochain _, fun t φ a => ?_, fun γ φ a b => ?_⟩
  · rw [← Z.K.map_cob, (h.sub hg).cob_trunc a, Z.K.cob_sub, (H t φ a).1, sub_self, ite_self, map_zero]
  have g : Good 𝔠 (subs (FramedVertex.U (k := k) (J := J)) (tup fun i => ⟨γ i, LinearMap.ker (LinearMap.proj i)⟩)) fun x => ∏ i, φ i (x i) := by
    rw [subs_tup_eq_range]; exact good_prod a
  rw [(h.sub hg).trunc_eq g (length_tup_eq_card _), (H _ _ g).2, sub_zero, sczechCocycle_prod hμ γ a]
  intro v hv
  obtain ⟨j, rfl⟩ := mem_tuple_iff.1 hv
  exact ⟨_, (ker_dotProduct_single j).symm⟩

theorem lift_closed (h : Q.IsKernel 𝔠 μ κ) {t φ} (a : Good 𝔠 (subs FramedVertex.U t) φ) : cob (lift h.1 · φ) t = 0 :=
  Dual.inj ((Z.K.map_cob _ _ _).trans (h.closed t φ a))

theorem unique (h : Q.IsKernel 𝔠 μ κ) (h' : Q.IsKernel 𝔠 μ κ') :
    ∃ β, Q.IsCochain 𝔠 (Fintype.card J - 1) β ∧ ∀ t φ, Good 𝔠 (subs FramedVertex.U t) φ → κ' t φ - κ t φ = cob (β · φ) t := by
  have E := (eqv_lift h'.1).sub (eqv_lift h.1)
  obtain ⟨g, hg, H⟩ := E.exact_framedVertex (Dual.bijective 𝔠) (fun t φ a => by rw [Z.K.cob_sub, lift_closed h a, lift_closed h' a, sub_self])
    (E.hyper (fun t φ l => by simp only [lift_deg _ l, sub_self]) fun γ φ a =>
      sub_eq_zero.2 (Dual.inj (funext fun b => (h'.prod γ φ a b).trans (h.prod γ φ a b).symm)))
  refine ⟨_, hg.isCochain _, fun t φ a => ?_⟩
  rw [← Z.K.map_cob, hg.cob_trunc a, ← (H t φ a).1, Nat.sub_add_cancel Fintype.card_pos]
  split_ifs with l
  exacts [rfl, by simp [h.deg t l, h'.deg t l]]

theorem lift_eq (h : Q.IsKernel 𝔠 μ κ) (hμ : Q.IsEis s Ω μ) {t φ} (a : Good 𝔠 (subs FramedVertex.U t) φ) (b : Hyper t) :
    lift h.1 t φ = sczechCocycle Q s Ω t φ := sub_eq_zero.1 <|
  ((eqv_lift h.1).sub (eqv_sczechCocycle hμ)).hyper (fun t φ l => by rw [lift_deg _ l, sczechCocycle, ofTup_ne l, sub_self])
    (fun γ φ a => sub_eq_zero.2 (Dual.inj (funext fun b => (h.prod γ φ a b).trans (sczechCocycle_prod hμ γ a b).symm))) t φ a b

theorem dil_eq {φ : (J → k) → ℤ} (h : IsTame p φ) {b : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k} {x n}
    (e : ∀ᶠ y : k in (𝓝 b).comap (algebraMap k _), φ (y • x) = n) : dil b φ x = n :=
  ((h.eventually_dil b x).and e).exists.elim fun _ h => h.1.symm.trans h.2

theorem isKernel_dil (h : Q.IsKernel 𝔠 μ κ) (hμ : ∀ φ a, μ φ a ∈ Witt p)
    (b : (IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers k) k)ˣ) {u : Q2 p} (hu : u ≠ 0) :
    Q.IsKernel 𝔠 (fun φ a => M.pair (μ (dil b.val φ)) (𝔈.pull (.diagonal fun _ => u) (.single a)))
      fun t φ a => M.pair (κ t (dil b.val φ)) (𝔈.pull (.diagonal fun _ => u) (.single a)) := by
  have U (J : Type) [Fintype J] [DecidableEq J] := LocalModelAction.isUnit_diagonal fun _ : J => hu
  have P (t φ α) (A : Matrix J J (Q2 p)) : M.pair (fun a => M.pair (κ t φ) (𝔈.pull A (.single a))) α = M.pair (κ t φ) (𝔈.pull A α) := by
    obtain ⟨F, e⟩ := exists_pair (h.witt t φ)
    rw [e]
    simpa [M.pair, mul_comm] using ((F ∘L 𝔈.pull A).hasSum α.hasSum_single).tsum_eq
  refine ⟨⟨fun t φ a => ?_, fun t l => ?_, fun t l => ?_, fun t φ ψ f g => ?_, fun γ t φ f α => ?_⟩, fun t φ f => ?_, fun γ φ f a => ?_⟩
  · exact tsum_mem (s := Witt p) isClosed_closure fun c => mul_mem (h.witt _ _ c)
      (W2_le_witt ((𝔈.isAdic_lin (U J)).isOver (𝔈.isMor_lin _) a c))
  · ext; simp [h.deg t l, M.pair]
  · ext; simp [h.rel t l, M.pair]
  · rw [show dil b.val (φ + ψ) = dil b.val φ + dil b.val ψ from funext fun x => dil_eq (f.add g).tame
      (EventuallyEq.add (f.tame.eventually_dil b.val x) (g.tame.eventually_dil b.val x)), h.add t _ _ (f.dil b) (g.dil b)]
    exact funext fun a => map_add (Dual.ev _) (lift h.1 t _) (lift h.1 t _)
  · have e : dil b.val (φ ∘ γ.val.mulVec) = dil b.val φ ∘ γ.val.mulVec := by ext; simp only [dil, Function.comp_apply, mulVec_smul]
    have c := congrArg 𝔈.pull (scalar_commute u (.all u) (γ.val.map Q.e)).eq
    rw [scalar_apply, 𝔈.pull_mul (U J) (isUnit_map _ γ), 𝔈.pull_mul (isUnit_map _ γ) (U J)] at c
    rw [P, P, h.smul γ t _ (f.dil b), e]
    exact congrArg _ (DFunLike.congr_fun c α)
  · ext a
    rw [Z.K.cob_apply]
    exact (Z.K.map_cob (Dual.ev _) (lift h.1 · _) t).symm.trans (by rw [lift_closed h (f.dil b), map_zero]; rfl)
  · rw [show dil b.val (fun x : J → k => ∏ i, φ i (x i)) = fun x => ∏ i, dil b.val (φ i) (x i) from funext fun x => dil_eq (good_prod f).tame
      ((eventually_all.2 fun i => (f i).tame.eventually_dil b.val (x i)).mono fun y e => Fintype.prod_congr _ _ e),
      show κ _ _ = _ from funext (h.prod γ _ fun i => (f i).dil b)]
    refine pair_prod (fun i => hμ _) fun c => ?_
    simp only [← LocalModelAction.toC_mat 𝔈 (U _), ← map_prod]
    rw [𝔈.mat_diagonal fun _ => hu]

end ArtinSoluble.L.Op.Ker
