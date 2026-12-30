import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Algebra.Koszul
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.Site
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ χ₀ : S.X} {i : ν} {b c : S.β}
  {ρ U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {M : S.Comp ρ} {N : S.Comp U} {T : Stage C A ν}

def basis (h : χ ∈ S.gen) (b : S.β) : S.Basis b χ := (exists_basis h.1 (h.2 b.1).ne).some

theorem Basis.mem (x : S.Basis b χ) (k) : x.κ k χ ∈ S.Z b χ := BallNeighbourhood.self (x.sec Classical.ofNonempty k).2

theorem exists_red (h : χ ∈ S.gen) {k} (hk : k ∈ S.Z₀ b χ) : ∃ w ∈ S.Z b χ, red C w = k :=
  have x := basis h b
  ⟨∑ l, k (x.g l) • x.κ l χ, sum_mem fun l _ => Submodule.smul_of_tower_mem _ _ (x.mem l),
    by simpa using (BallNeighbourhood.self (x.span₀ Classical.ofNonempty) k hk).symm⟩

theorem single_mem {w} (h : w ∈ S.Z b χ) (c) : (Pi.single b w : S.V A) c ∈ S.Z c χ := by
  rcases eq_or_ne c b with rfl | e <;> simp [*]

theorem red_single (w) (c) : red C ((Pi.single b w : S.V A) c) = (Pi.single b (red C w) : S.V C) c := by
  rcases eq_or_ne c b with rfl | e <;> simp [*]

theorem act_apply (π) (w : S.V A) (b g) : S.act π w b g = ∑ j, (if b.1 = S.v then π b.2 j else 0) * w (b.1, j) g := by
  simp only [act, LinearMap.pi_apply, LinearMap.sum_apply, Finset.sum_apply]; rfl

theorem diff_apply (π u) (w : S.V A) : M.diff N π χ u w = S.act π (M.m χ w) - N.m χ fun b => u b • w b := rfl

theorem diff_single (π u w) : M.diff N π χ u (Pi.single b w) = S.act π (M.m χ (Pi.single b w)) - u b • N.m χ (Pi.single b w) := by
  rw [diff_apply, ← map_smul]; congr 2; funext c
  rcases eq_or_ne c b with rfl | e <;> simp [*]

variable (S ρ U T) in
def obs (i j : ν) (g : S.H S.v) : C := T.μ ((T.π * ρ g - U g * T.π) i j)

theorem Comp.Std.isExt (h : M.Std N T.π T.I) (hρ : S.IsRep ρ) (hU : S.IsRep U) (i j) : S.IsExt i j (S.obs ρ U T i j) where
  cont := (S.continuous_linear T.μ).comp (((continuous_const.mul hρ.cont).sub (hU.cont.mul continuous_const)).matrix_elem i j)
  mul g k := by
    have : T.π * ρ ↑(g * k) - U ↑(g * k) * T.π = U g * (T.π * ρ k - U k * T.π) + (T.π * ρ g - U g * T.π) * ρ k := by
      rw [Subgroup.coe_mul, hρ.mul, hU.mul]; noncomm_ring
    rw [obs, this, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [map_add, map_sum, mul_comm _ (ρ k _ j), T.small _ (h.comm ..), hρ.red_eq, hU.red_eq]
    simp [obs, mul_comm]

variable (M N T) in
structure Err where
  std : M.Std N T.π T.I
  u : S.X → S.β → A
  e : S.X → ∀ b c : S.β, (S.H b.1 → C) →ₗ[C] S.H c.1 → C
  gauge : ∀ χ ∈ S.gen, M.Gauge N T.π T.I χ (u χ)
  eq : ∀ χ ∈ S.gen, ∀ b c, ∀ w ∈ S.Z b χ, ∀ g, e χ b c (red C w) g = T.μ (M.diff N T.π χ (u χ) (Pi.single b w) c g)

theorem Comp.Std.err (h : M.Std N T.π T.I) : Nonempty (Err M N T) := by
  choose! u hu using h.gauge
  have (χ : S.X) (hχ : χ ∈ S.gen) (b c : S.β) : ∃ e : (S.H b.1 → C) →ₗ[C] S.H c.1 → C,
      ∀ w ∈ S.Z b χ, ∀ g, e (red C w) g = T.μ (M.diff N T.π χ (u χ) (Pi.single b w) c g) := by
    have x := basis hχ b
    let D := M.diff N T.π χ (u χ) ∘ₗ LinearMap.single A (fun b : S.β => S.H b.1 → A) b
    have hD (l g) : D (x.κ l χ) c g ∈ T.I := (hu χ hχ).mem _ (single_mem (x.mem l)) c g
    refine ⟨∑ l, (LinearMap.proj (x.g l) : (S.H b.1 → C) →ₗ[C] C).smulRight fun g => T.μ (D (x.κ l χ) c g), fun w hw g => ?_⟩
    show _ = T.μ (D w c g)
    conv_rhs => rw [BallNeighbourhood.self (x.span Classical.ofNonempty) w hw]
    simp [T.small _ (hD ..)]
  choose! e he using this
  exact ⟨h, u, e, hu, he⟩

namespace Err
variable (E : Err M N T)

theorem sum (h : χ ∈ S.gen) {w : S.V A} (hw : ∀ b, w b ∈ S.Z b χ) (c g) :
    T.μ (M.diff N T.π χ (E.u χ) w c g) = ∑ b, E.e χ b c (red C (w b)) g := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  simp [E.eq χ h _ _ _ (hw _)]

theorem error_cocycle_identity (hU : S.IsRep U) (h : χ ∈ S.gen) {k} (hk : k ∈ S.Z₀ b χ) (i) :
    Continuous (E.e χ b (S.v, i) k) ∧ E.e χ b (S.v, i) k (S.base S.v) = 0 ∧ ∀ g g' : S.H S.v,
      E.e χ b (S.v, i) k (g * g') = E.e χ b (S.v, i) k g + χ (S.π S.v g) * (S.ψ₀ (S.v, i) g * E.e χ b (S.v, i) k g' +
        ∑ j, S.obs ρ U T i j g * (Pi.single b k : S.V C) (S.v, j) g') := by
  obtain ⟨w, hw, rfl⟩ := exists_red h hk
  have hs := single_mem hw
  have a := M.coc χ h _ hs
  have a' := N.coc χ h _ hs
  let y (g : S.H S.v) (j) := M.m χ (Pi.single b w) (S.v, j) g
  let z (g : S.H S.v) (j) := N.m χ (Pi.single b w) (S.v, j) g
  let D (g) := T.π.mulVec (y g) - E.u χ b • z g
  have eD (j g) : M.diff N T.π χ (E.u χ) (Pi.single b w) (S.v, j) g = D g j := by
    simp [diff_single, act_apply, D, y, z, Matrix.mulVec, dotProduct]
  have hD (g j) : D g j ∈ T.I := eD j g ▸ (E.gauge χ h).mem _ hs _ _
  rw [show E.e χ b (S.v, i) (red C w) = fun g => T.μ (D g i) from funext fun g => by rw [E.eq χ h _ _ _ hw, eD]]
  refine ⟨(S.continuous_linear T.μ).comp ((continuous_finsetSum _ fun j _ => continuous_const.mul (a j).1).sub
    (continuous_const.mul (a' i).1)), by simp [D, y, z, (a _).2.1, (a' _).2.1, Matrix.mulVec], fun g g' => ?_⟩
  have hy : y (g * g') = y g + (χ (S.π S.v g) : C) • (ρ g).mulVec (y g') := funext fun j => (a j).2.2 g g'
  have hz : z (g * g') = z g + (χ (S.π S.v g) : C) • (U g).mulVec (z g') := funext fun j => (a' j).2.2 g g'
  have key : D (g * g') = D g + (χ (S.π S.v g) : C) • ((U g).mulVec (D g') + (T.π * ρ g - U g * T.π).mulVec (y g')) := by
    simp only [D, hy, hz, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      smul_add, smul_sub, smul_comm (E.u χ b) (χ _ : C)]
    abel
  have ry (j) : IsJet.r (C := C) (y g' j) = (Pi.single b (red C w) : S.V C) (S.v, j) g' :=
    congrFun ((M.red_eq χ h _ hs (S.v, j)).trans (red_single ..)) g'
  simp only [key, Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, map_add, map_smul, map_sum, T.small _ (hD ..),
    mul_comm _ (y g' _), T.small _ (E.std.comm ..), ry, hU.red_eq]
  simp [obs, mul_comm, mul_add]

theorem lifts (hU : S.IsRep U) (h : χ ∈ S.gen) {j k} (hk : k ∈ S.Z₀ (S.v, j) χ) (i) :
    S.Lifts i (S.obs ρ U T i j) χ k (E.e χ (S.v, j) (S.v, i) k) := by
  obtain ⟨a, b, c⟩ := E.error_cocycle_identity hU h hk i
  exact ⟨a, b, fun g g' => by rw [c, Finset.sum_eq_single j (fun l _ e => by simp [e]) (by simp)]; simp⟩

theorem mem (hU : S.IsRep U) (z : ∀ g i j, S.obs ρ U T i j g = 0) (h : χ ∈ S.gen) {k} (hk : k ∈ S.Z₀ b χ) (i) :
    E.e χ b (S.v, i) k ∈ S.Z₀ (S.v, i) χ := by
  obtain ⟨a, b, c⟩ := E.error_cocycle_identity hU h hk i
  exact ⟨a, b, fun g g' => by simp [c, z, mul_assoc]⟩

end Err

variable {P : BallNeighbourhood χ₀} {ℱ : Filter S.X} {s : S.X → C} {R R' Λ : Type} [NormedCommRing R] [NormedAlgebra C R] [NormedCommRing R']
  [NormedAlgebra C R'] [CommRing Λ] [IsLocalRing Λ] {ι : Λ →+* C} {B : S.Blocks}

variable (P ℱ R) in
def germs : Subring (Germ ℱ R) := (P.regularFunctions₂ R).map (Germ.coeRingHom ℱ)

variable (ℱ) in
def germ {f : S.X → R} (h : P.Reg f) : germs P ℱ R := ⟨f, f, h, rfl⟩

variable (ℱ R) in
abbrev aw (hs : P.Reg s) : Subring (Germ ℱ R) := away (germ ℱ (hs.map (algebraMapCLM C R)))

theorem mem_awayGerms {hs : P.Reg s} {f : S.X → R} :
    (f : Germ ℱ R) ∈ aw ℱ R hs ↔ ∃ (n : ℕ) (g : S.X → R), P.Reg g ∧ ∀ᶠ χ in ℱ, g χ = s χ ^ n • f χ :=
  exists₂_congr fun n g => and_congr_right fun _ => Germ.coe_eq.trans (by simp [EventuallyEq, Algebra.smul_def])

theorem map_mem_awayGerms {hs : P.Reg s} (L : R →L[C] R') {x} (h : x ∈ aw ℱ R hs) : x.map L ∈ aw ℱ R' hs := by
  induction x using Germ.inductionOn
  obtain ⟨n, g, a, b⟩ := mem_awayGerms.1 h
  exact mem_awayGerms.2 ⟨n, _, a.map L, b.mono fun χ h => by simp [h]⟩

variable (ℱ) in
theorem exists_germ_form {α : S.X → (S.H c.1 → C) →ₗ[C] C} (h : P.Form α) (hs : P.Reg s) :
    ∃ β ∈ forms (Σ b : S.β, S.H b.1) (aw ℱ C hs), ∀ k : S.X → S.V C,
      β (fun j => Germ.ofFun fun χ => k χ j.1 j.2) = Germ.ofFun fun χ => α χ (k χ c) := by
  induction h with
  | zero => exact ⟨0, zero_mem _, fun _ => rfl⟩
  | coord a j => exact ⟨_, smul_mem_forms (le_away _ (germ ℱ a).2) (proj_mem_forms ⟨c, j⟩), fun _ => rfl⟩
  | add _ _ a b =>
    obtain ⟨⟨x, hx, a⟩, y, hy, b⟩ := And.intro a b
    exact ⟨x + y, add_mem hx hy, fun k => by rw [LinearMap.add_apply, a, b]; rfl⟩

variable (B P ℱ s b) in
structure Blocks.Frame (n : Type) [DecidableEq n] where
  w : n → S.X → S.H b.1 → A
  ξ : n → S.X → (S.H b.1 → C) →ₗ[C] C
  sec : ∀ k, P.Sec (B.hi b) (w k)
  form : ∀ l, P.Form (ξ l)
  dual : ∀ l k, ∀ᶠ χ in ℱ, ξ l χ (red C (w k χ)) = if l = k then s χ else 0

def Blocks.Frame.comp {n m : Type} [DecidableEq n] [DecidableEq m] (F : B.Frame b P ℱ s n) (f : m ↪ n) : B.Frame b P ℱ s m :=
  ⟨fun k => F.w (f k), fun k => F.ξ (f k), fun _ => F.sec _, fun _ => F.form _, fun l k => by simpa using F.dual (f l) (f k)⟩

variable (B M N P ℱ s ι) in
structure Blocks.Hyp : Prop where
  test : B.IsTest ι M
  nat : B.IsNat ι N
  centre : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀
  le : ℱ ≤ P.ballZariskiNhds
  gen : ∀ᶠ χ in ℱ, χ ∈ S.gen
  reg : P.Reg s
  ne : ∀ᶠ χ in ℱ, s χ ≠ 0

namespace Err
variable (E : Err M N T) (H : B.Hyp M N P ℱ s ι) {α : S.X → (S.H c.1 → C) →ₗ[C] C}

theorem frame_mem (F : ∀ b, B.Frame b P ℱ s (Fin (S.a b.1))) (hα : P.Form α)
    (kill : ∀ b k, ∀ᶠ χ in ℱ, α χ ((Pi.single b (red C ((F b).w k χ)) : S.V C) c) = 0) (b k) :
    (Germ.ofFun fun χ => α χ (E.e χ b c (red C ((F b).w k χ)))) ∈ aw ℱ C H.reg := by
  let r : Germ ℱ A →+* Germ ℱ C := .mk' ⟨⟨Germ.map (IsJet.r (C := C)), Germ.coe_eq.2 (.of_forall fun _ => map_one _)⟩,
    by rintro ⟨x⟩ ⟨y⟩; exact Germ.coe_eq.2 (.of_forall fun _ => map_mul ..)⟩
    (by rintro ⟨x⟩ ⟨y⟩; exact Germ.coe_eq.2 (.of_forall fun _ => map_add ..))
  let μ : Germ ℱ A →+ Germ ℱ C := .mk' (Germ.map T.μ) (by rintro ⟨x⟩ ⟨y⟩; exact Germ.coe_eq.2 (.of_forall fun _ => map_add ..))
  have on {f : S.X → A} (h : P.RegOn S.gen f) : Germ.ofFun f ∈ aw ℱ A H.reg :=
    let ⟨g, a, b⟩ := h; mem_awayGerms.2 ⟨0, g, a, (H.gen.mp (H.le b)).mono fun χ h => by simp [h]⟩
  obtain ⟨u, hu, hol⟩ := H.test.hol χ₀ H.centre P (fun b => (F b).w) fun b => (F b).sec
  obtain ⟨β, hβ, eβ⟩ := exists_germ_form ℱ hα H.reg
  choose ζ hζ eζ using fun l : Σ b : S.β, Fin (S.a b.1) => exists_germ_form ℱ ((F l.1).form l.2) H.reg
  have ok (k : Σ b : S.β, Fin (S.a b.1)) : ∀ᶠ χ in ℱ, χ ∈ S.gen ∧ (F k.1).w k.2 χ ∈ S.Z k.1 χ :=
    H.gen.and (H.le (((F k.1).sec k.2).2.mono fun _ h => B.hi_le _ _ h))
  have rd {ρ} (M : S.Comp ρ) (k : Σ b : S.β, Fin (S.a b.1)) (j : Σ b : S.β, S.H b.1) :
      r (Germ.ofFun fun χ => M.m χ (Pi.single k.1 ((F k.1).w k.2 χ)) j.1 j.2) =
        Germ.ofFun fun χ => (Pi.single k.1 (red C ((F k.1).w k.2 χ)) : S.V C) j.1 j.2 :=
    Germ.coe_eq.2 ((ok k).mono fun χ h => congrFun ((M.red_eq χ h.1 _ (single_mem h.2) j.1).trans (red_single ..)) j.2)
  have inv : (Germ.ofFun fun χ => (s χ)⁻¹) ∈ aw ℱ C H.reg := mem_awayGerms.2 ⟨1, _, .const 1, H.ne.mono fun χ h => by simp [h]⟩
  rw [← eβ fun χ c => E.e χ b c (red C ((F b).w k χ))]
  refine error_mem (P := aw ℱ A H.reg) r (fun x h => ⟨_, map_mem_awayGerms (algebraMapCLM C A) h, ?_⟩) μ
    (fun x => map_mem_awayGerms ⟨T.μ, S.continuous_linear _⟩) (u := Germ.ofFun u) (Germ.coe_eq.2 (.of_forall hu)) (rd M) (rd N)
    (E := fun (k : Σ b : S.β, Fin (S.a b.1)) (j : Σ b : S.β, S.H b.1) => Germ.ofFun fun χ => E.e χ k.1 j.1 (red C ((F k.1).w k.2 χ)) j.2)
    (fun k j => on (H.nat.hol χ₀ H.centre P _ _ ((F k.1).sec k.2) _ _)) (fun x => ?_)
    (.pi fun x => ∑ j, (Germ.ofFun fun _ => if x.1.1 = S.v then T.π x.1.2 j else 0 : Germ ℱ A) • .proj ⟨(x.1.1, j), x.2⟩) (fun x => ?_)
    (fun k => Germ.ofFun (E.u · k.1)) (fun k j a => ?_) (fun l => smul_mem_forms inv (hζ l)) (fun l k => ?_) hβ
    (fun k => (eβ _).trans (Germ.coe_eq.2 (kill k.1 k.2))) ⟨b, k⟩
  · induction x using Germ.inductionOn
    exact Germ.coe_eq.2 (.of_forall fun _ => (IsJet.r (C := C) (A := A)).commutes _)
  · have (n : Type) [Fintype n] [DecidableEq n] (Y : n → n → S.X → A) :
        (Matrix.of fun l k => (Germ.ofFun (Y l k) : Germ ℱ A)).det = Germ.ofFun fun χ => (Matrix.of fun l k => Y l k χ).det :=
      ((Germ.coeRingHom ℱ).map_det (.of Y)).symm.trans (congrArg _ (funext fun χ => (Pi.evalRingHom _ χ).map_det (.of Y)))
    rw [this]; exact on (hol x)
  · rw [LinearMap.proj_pi]
    exact sum_mem fun j _ => smul_mem_forms (le_away _ (germ ℱ (.const _)).2) (proj_mem_forms _)
  · induction a using Germ.inductionOn
    have (f : ν → S.X → A) : ∑ j, (Germ.ofFun (f j) : Germ ℱ A) = Germ.ofFun (∑ j, f j) := (map_sum (Germ.coeRingHom ℱ) ..).symm
    simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, ← Germ.coe_mul, this, ← Germ.coe_sub]
    refine Germ.coe_eq.2 ((ok k).mono fun χ h => ?_)
    simp only [Function.comp_apply]
    rw [E.eq χ h.1 _ _ _ h.2, ← T.small _ ((E.gauge χ h.1).mem _ (single_mem h.2) _ _)]
    simp only [diff_single, act_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [LinearMap.smul_apply, eζ]
    obtain ⟨⟨c, l⟩, b, k⟩ := l, k
    rcases ne_or_eq c b with e | rfl
    · rw [if_neg (by simp [e])]; exact Germ.coe_eq.2 (.of_forall fun χ => by simp [e])
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      split_ifs with e <;> exact Germ.coe_eq.2 ((((F c).dual l k).and H.ne).mono fun χ h => by
        simp only [Pi.single_eq_same, h.1]; simp [e, h.2])

theorem sec_mem (F : ∀ b, B.Frame b P ℱ s (Fin (S.a b.1))) (hα : P.Form α) (kill : ∀ k, ∀ᶠ χ in ℱ, α χ (red C ((F c).w k χ)) = 0)
    {w} (hw : P.Sec (B.hi b) w) (z : ∀ᶠ χ in ℱ, α χ ((Pi.single b (red C (w χ)) : S.V C) c) = 0) :
    (Germ.ofFun fun χ => α χ (E.e χ b c (red C (w χ)))) ∈ aw ℱ C H.reg := by
  have kill' (b k) : ∀ᶠ χ in ℱ, α χ ((Pi.single b (red C ((F b).w k χ)) : S.V C) c) = 0 := by
    rcases eq_or_ne c b with rfl | e
    · simpa using kill k
    · simp [e]
  have k₀ : Fin (S.a b.1) := ⟨1, S.two_le _⟩
  have rx (l) := ((F b).form l).reg (reg_red hw)
  let F' : B.Frame b P ℱ s (Fin (S.a b.1)) :=
    ⟨_, _, fun k => ((F b).sec k).add ((hw.smul H.reg).sub (.sum .univ fun l _ => ((F b).sec l).smul (rx l))), (F b).form,
      fun l k => (eventually_all.2 ((F b).dual l)).mono fun χ h => by simp [h, mul_comm]⟩
  have h1 := E.frame_mem H F hα kill' b
  have h2 := E.frame_mem H (Function.update F b F') hα (fun d k => by
    rcases ne_or_eq d b with e | rfl
    · simpa [e] using kill' d k
    rcases ne_or_eq c d with e | rfl
    · simp [e]
    filter_upwards [z, eventually_all.2 kill] with χ x y
    rw [Pi.single_eq_same] at x
    simp [F', x, y]) b k₀
  refine away_cancel dvd_rfl ?_
  let O := (aw ℱ C H.reg).comap (Germ.coeRingHom ℱ)
  have := O.add_mem (O.sub_mem h2 (h1 k₀)) (O.sum_mem (t := .univ) fun l _ => O.mul_mem (le_away _ (germ ℱ (rx l)).2) (h1 l))
  show (fun χ => s χ * α χ (E.e χ b c (red C (w χ)))) ∈ O
  convert this using 1
  ext χ; simp [F']

theorem entries {n : Type} [Fintype n] [DecidableEq n] (Y : B.Frame c P ℱ s n) (hn : Fintype.card n = 2 * S.a c.1)
    (F : ∀ b ≠ c, Nonempty (B.Frame b P ℱ s (Fin (S.a b.1)))) :
    (∀ b ≠ c, ∀ w, P.Sec (B.hi b) w → ∀ j, (Germ.ofFun fun χ => Y.ξ j χ (E.e χ b c (red C (w χ)))) ∈ aw ℱ C H.reg) ∧
    ∀ j k, j ≠ k → (Germ.ofFun fun χ => Y.ξ j χ (E.e χ c c (red C (Y.w k χ)))) ∈ aw ℱ C H.reg ∧
      (Germ.ofFun fun χ => Y.ξ j χ (E.e χ c c (red C (Y.w j χ))) - Y.ξ k χ (E.e χ c c (red C (Y.w k χ)))) ∈ aw ℱ C H.reg := by
  have ex (j k : n) : ∃ F : ∀ b, B.Frame b P ℱ s (Fin (S.a b.1)),
      ∀ x ∈ ({j, k} : Finset n), ∀ l, ∀ᶠ χ in ℱ, Y.ξ x χ (red C ((F c).w l χ)) = 0 := by
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (S.a c.1)) (s := ({j, k} : Finset n)ᶜ) (by
      have := S.two_le c.1
      have := Finset.card_le_two (a := j) (b := k)
      rw [Finset.card_compl, hn, Fintype.card_fin]; omega)
    have G (b) : Nonempty (B.Frame b P ℱ s (Fin (S.a b.1))) := by
      rcases ne_or_eq b c with e | rfl; exacts [F b e, ⟨Y.comp f⟩]
    refine ⟨Function.update (fun b => (G b).some) c (Y.comp f), fun x hx l => ?_⟩
    have : x ≠ f l := fun e => Finset.mem_compl.1 (hf ⟨l, rfl⟩) (e ▸ hx)
    simpa [this, Blocks.Frame.comp] using Y.dual x (f l)
  refine ⟨fun b e w hw j => ?_, fun j k e => ?_⟩
  · obtain ⟨F, h⟩ := ex j j
    exact E.sec_mem H F (Y.form j) (h j (by simp)) hw (by simp [e.symm])
  obtain ⟨F, h⟩ := ex j k
  have a := E.sec_mem H F (Y.form j) (h j (by simp)) (Y.sec k) (by simpa [e] using Y.dual j k)
  have b := E.sec_mem H F (Y.form k) (h k (by simp)) (Y.sec j) (by simpa [e.symm] using Y.dual k j)
  have d := E.sec_mem H F ((Y.form j).sub (Y.form k)) (fun l => ((h j (by simp) l).and (h k (by simp) l)).mono fun χ h => by simp [h])
    ((Y.sec j).add (Y.sec k)) ((eventually_all.2 fun l => eventually_all.2 (Y.dual l)).mono fun χ h => by simp [h, e, e.symm])
  refine ⟨a, ?_⟩
  convert add_mem (sub_mem d a) b using 1
  exact Germ.coe_eq.2 (.of_forall fun χ => by simp; ring)

end Err
end ArtinSoluble.L.Crys.Site
