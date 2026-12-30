import Gln.GaussianModel.Arakelov.Transfer.LatticeTermRanks
import Gln.GaussianModel.Arakelov.MatrixModules.Realisation
import Gln.GaussianModel.Arakelov.MatrixModules.MatrixRank

noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties Discrete
open GaussianVarieties.Transfer (Term Formula subst Definable apply_eq)
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
variable {τ : Scale} {𝔽 Λ G α β : Type} [Ring 𝔽] [Fintype Λ] [Fintype α] [Fintype β] {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
  (ρ : Action 𝔽 (Adm (τ := τ))) (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W)

def share (n : ℕ) (Y : ∀ i, Submodule Qbar (V i → Qbar)) : ℝ := limUnder τ.𝒰 fun i => dim (Y i) / τ.N i ^ n

include P in
theorem tendsto_share (Y : ∀ i, Submodule Qbar (V i → Qbar)) : Tendsto (fun i => dim (Y i) / τ.N i ^ card Λ) τ.𝒰 (𝓝 (share (card Λ) Y)) := by
  obtain ⟨C, h⟩ := P.fits
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds' (τ.𝒰.map _) (h.mono fun i h => ?_)).imp fun _ => And.right)
  refine ⟨div_nonneg dim_nonneg (by simp), div_le_of_le_mul₀ (by simp) (by simp) ?_⟩
  unfold dim; exact mod_cast (Y i).finrank_le.trans (by simpa)

include P in
theorem shares : Dimension (share (V := V) (card Λ)) where
  mono Y Z l := le_of_tendsto_of_tendsto' (tendsto_share P Y) (tendsto_share P Z) fun i => by grw [dim_mono (l i)]
  add Y Z := tendsto_nhds_unique ((tendsto_share P _).add (tendsto_share P _)) (((tendsto_share P Y).add (tendsto_share P Z)).congr (by simp [← add_div, dimension.add]))

include P in
theorem tendsto_gap (Y Z : ∀ i, Submodule Qbar (V i → Qbar)) : Tendsto (fun i => gap dim (Y i) (Z i) / τ.N i ^ card Λ) τ.𝒰 (𝓝 (gap (share (card Λ)) Y Z)) :=
  ((((tendsto_share P (Y ⊔ Z)).const_mul 2).sub (tendsto_share P Y)).sub (tendsto_share P Z)).congr fun i => by simp [gap]; ring

theorem mat_comp [DecidableEq α] [DecidableEq β] (A : Matrix α β (∀ i, Matrix (V i) (W i) Qbar)) :
    ρ.mat l (P.copies α) (Q.copies β) (fun i => comp _ _ _ _ _ (A.map (· i))) = comp _ _ _ _ _ (A.map (ρ.mat l P Q)) := by
  ext ⟨a, p⟩ ⟨b, q⟩
  refine congrArg ρ.op (Legs.mk_congr fun i => ?_)
  rw [Place.stage_apply, Place.stage_apply]
  simp [Fintype.sum_prod_type, ite_and]

theorem adm_comp {A : Matrix α β (∀ i, Matrix (V i) (W i) Qbar)} (h : ∀ a b, Entries Adm (A a b)) : Entries Adm fun i => comp _ _ _ _ _ (A.map (· i)) :=
  Entries.cases (fun p : α × β => h p.1 p.2) fun _ u v => ⟨(u.1, v.1), _, _, rfl⟩

variable [Norm 𝔽] [Neumann 𝔽] [∀ i, DecidableEq (V i)] (X : G → ∀ i, Matrix (V i) (V i) Qbar)

def NoGain : Prop := ∀ {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (P : Place Λ V) (Q : Place Λ W) {f : ∀ i, Matrix (V i) (W i) Qbar},
  Entries Adm f → mrank (ρ.mat l P Q f) ≤ share (card Λ) fun i => (f i).vecMulLinear.range

theorem _root_.Arakelov.Realisation.noGain {F R : Type} [GaussianFoundations.Laurent.OpField F] [GaussianFoundations.Laurent.OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R} (ρ : Realisation τ γ 𝔽) :
    NoGain ρ.legs l := fun P Q _ h => le_of_forall_gt_imp_ge_of_dense fun _ lt => ρ.rank_le l P Q h <| ((tendsto_share Q _).eventually_le_const lt).mono fun i h => by
  have := τ.N_pos i
  rwa [GaussianVarieties.Transfer.rank_rows, ← div_le_iff₀ (by positivity)]

structure Generic : Prop where
  noGain : NoGain ρ l
  one : ρ.mat l P P (fun _ => 1) = 1
  adm (g) : Entries Adm (X g)
  rank {α β : Type} [Fintype α] [Fintype β] (A : Formula G α β) : Tendsto (fun i => frank (X · i) A / τ.N i ^ card Λ) τ.𝒰 (𝓝 (frank (ρ.mat l P P <| X ·) A))

def Val (Y : ∀ i, Submodule Qbar (V i → Qbar)) (Y' : Submodule 𝔽 (P.κ → 𝔽)) : Prop := ∀ ε > 0, ∃ t : Term G,
  gap (share (card Λ)) Y (fun i => t.eval (X · i |>.vecMulLinear)) + gap size Y' (t.eval fun g => (ρ.mat l P P (X g)).vecMulLinear) ≤ ε

variable {ρ l P X} {Y Z : ∀ i, Submodule Qbar (V i → Qbar)} {Y' Z' : Submodule 𝔽 (P.κ → 𝔽)}

namespace Val
theorem term (t : Term G) : Val ρ l P X (fun i => t.eval (X · i |>.vecMulLinear)) (t.eval fun g => (ρ.mat l P P (X g)).vecMulLinear) := fun _ p => ⟨t, by simpa using p.le⟩
theorem sup (a : Val ρ l P X Y Y') (b : Val ρ l P X Z Z') : Val ρ l P X (Y ⊔ Z) (Y' ⊔ Z') := fun ε p =>
  have ⟨s, a⟩ := a _ (half_pos p); have ⟨t, b⟩ := b _ (half_pos p)
  ⟨s.sup t, (add_le_add ((shares P).sup Y Z (fun _ => s.eval _) fun _ => t.eval _) (sizes.sup ..)).trans (by linarith)⟩
theorem inf (a : Val ρ l P X Y Y') (b : Val ρ l P X Z Z') : Val ρ l P X (Y ⊓ Z) (Y' ⊓ Z') := fun ε p =>
  have ⟨s, a⟩ := a _ (half_pos p); have ⟨t, b⟩ := b _ (half_pos p)
  ⟨s.inf t, (add_le_add ((shares P).inf Y Z (fun _ => s.eval _) fun _ => t.eval _) (sizes.inf ..)).trans (by linarith)⟩
theorem limit (h : ∀ ε > 0, ∃ Z Z', Val ρ l P X Z Z' ∧ gap (share (card Λ)) Y Z + gap size Y' Z' ≤ ε) : Val ρ l P X Y Y' := fun ε p =>
  have ⟨Z, Z', v, a⟩ := h _ (half_pos p); have ⟨t, b⟩ := v _ (half_pos p)
  ⟨t, (add_le_add ((shares P).triangle _ Z _) (sizes.triangle _ Z' _)).trans (by linarith)⟩
end Val

theorem mat_subst (one : ρ.mat l P P (fun _ => 1) = 1) (adm : ∀ g, Entries Adm (X g)) (A : Formula G α β) [DecidableEq α] [DecidableEq β] :
    Entries Adm (fun i => comp _ _ _ _ _ (subst (X · i) A)) ∧
      ρ.mat l (P.copies α) (P.copies β) (fun i => comp _ _ _ _ _ (subst (X · i) A)) = comp _ _ _ _ _ (subst (ρ.mat l P P <| X ·) A) := by
  have a (n : ℤ) : Entries Adm fun i => (n : Matrix (V i) (V i) Qbar) := .const (Adm.const n) fun _ u v => by by_cases h : u = v <;> simp [← diagonal_intCast, h]
  have b (n : ℤ) : ρ.mat l P P (fun _ => n) = n :=
    eq_intCast' (AddMonoidHom.mk' (fun n : ℤ => ρ.mat l P P fun _ => n) fun m n => by simpa using ρ.mat_add P P (a m) (a n)) (by simpa) n
  refine ⟨adm_comp (A := of fun p q i => subst (X · i) A p q) fun p q => ?_, (mat_comp ρ l P P (of fun p q i => subst (X · i) A p q)).trans (congrArg _ (Matrix.ext fun p q => ?_))⟩ <;>
    dsimp [subst] <;> cases A p q
  exacts [adm _, a _, rfl, b _]

namespace Generic
variable (h : Generic ρ l P X)
include h

theorem tendsto_card : Tendsto (fun i => (card (V i) / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (card P.κ)) := by
  have {R κ : Type} [Ring R] [Fintype κ] [DecidableEq κ] (X : G → Matrix κ κ R) : comp _ _ _ _ _ (subst X (of fun _ _ : Unit => .inr 1)) = 1 := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [subst, one_apply]
  simpa [frank, this] using h.rank (of fun _ _ : Unit => .inr 1)

theorem size_term (t : Term G) : size (t.eval fun g => (ρ.mat l P P (X g)).vecMulLinear) = share (card Λ) fun i => t.eval (X · i |>.vecMulLinear) := by
  obtain ⟨β, γ, _, _, A, B, e⟩ := Definable.term t ()
  have k {𝔽 κ : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [Fintype κ] [DecidableEq κ] (X : G → Matrix κ κ 𝔽) :
      size (t.eval (X · |>.vecMulLinear)) = card κ - (frank X (fromRows A B) - frank X B) := by
    simpa [size_pi] using size_formula X (A := A) (B := B) (Y := .pi .univ fun _ => t.eval (X · |>.vecMulLinear)) (by simp [← e, Unique.forall_iff])
  rw [k]
  exact tendsto_nhds_unique (h.tendsto_card.sub ((h.rank _).sub (h.rank _))) ((tendsto_share P _).congr fun i => by rw [dim_eq, ← size, k]; ring)

theorem size_eq (v : Val ρ l P X Y Y') : size Y' = share (card Λ) Y := eq_of_forall_dist_le fun ε p => (v ε p).elim fun t e => by
  grw [← (shares P).abs_le, ← sizes.abs_le, h.size_term, add_comm] at e
  exact (dist_triangle_right ..).trans e

theorem gap_eq (a : Val ρ l P X Y Y') (b : Val ρ l P X Z Z') : gap size Y' Z' = gap (share (card Λ)) Y Z := by rw [gap, gap, h.size_eq a, h.size_eq b, h.size_eq (a.sup b)]

theorem share_le {K : ∀ i, Matrix (V i) (V i) Qbar} (adm : Entries Adm K) (t : Term G) :
    share (card Λ) ((K · |>.vecMulLinear.ker) ⊓ fun i => t.eval (X · i |>.vecMulLinear)) ≤ size ((ρ.mat l P P K).vecMulLinear.ker ⊓ t.eval fun g => (ρ.mat l P P (X g)).vecMulLinear) := by
  classical
  obtain ⟨β, γ, _, _, A, B, e⟩ := Definable.term t ()
  let A' : Formula (Option G) Unit (γ ⊕ Unit) := fromCols (A.map (.map some id)) (of fun _ _ => .inl none)
  let B' : Formula G β (γ ⊕ Unit) := fromCols B (of fun _ _ => .inr 0)
  have k {𝔽 κ : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [Fintype κ] [DecidableEq κ] (X : Option G → Matrix κ κ 𝔽) :
      size ((X none).vecMulLinear.ker ⊓ t.eval fun g => (X (some g)).vecMulLinear) = card κ - (frank X (fromRows A' (B'.map (.map some id))) - frank (X <| some ·) B') := by
    rw [show frank (X <| some ·) B' = frank X (B'.map (.map some id)) by simp [frank, subst, Sum.elim_comp_map]; rfl]
    simpa [size_pi] using size_formula X (A := A') (B := B'.map (.map some id)) (Y := .pi .univ fun _ => (X none).vecMulLinear.ker ⊓ t.eval fun g => (X (some g)).vecMulLinear) fun v => by
      simp only [funext_iff (α := γ ⊕ Unit), apply_eq]
      simp [Unique.forall_iff, e, funext_iff (α := γ), apply_eq, A', B', Sum.elim_map, Function.comp_def, and_comm, eq_comm (a := (0 : κ → 𝔽))]
  let Z (g : Option G) := g.elim K X
  obtain ⟨a, b⟩ := mat_subst (X := Z) h.one (Option.forall.2 ⟨adm, h.adm⟩) (fromRows A' (B'.map (.map some id)))
  refine le_trans ?_ (k (ρ.mat l P P <| Z ·)).ge
  grw [frank, ← b, h.noGain _ _ a]
  refine (tendsto_nhds_unique (tendsto_share P _) ((h.tendsto_card.sub ((tendsto_share (P.copies (γ ⊕ Unit)) _).sub (h.rank B'))).congr fun i => ?_)).le
  rw [← sub_div, ← sub_div, dim_eq, dim_eq]; exact congrArg (· / _) (k (Z · i)).symm

theorem val_ker {K : ∀ i, Matrix (V i) (V i) Qbar} (adm : Entries Adm K) (idem : ∀ i, K i * K i = K i)
    (near : ∀ ε > 0, ∃ t : Term G, gap (share (card Λ)) (K · |>.vecMulLinear.ker) (fun i => t.eval (X · i |>.vecMulLinear)) ≤ ε) :
    Val ρ l P X (K · |>.vecMulLinear.ker) (ρ.mat l P P K).vecMulLinear.ker := fun ε p => (near _ (half_pos p)).imp fun t e => by
  have c := (Entries.one (Adm.const 1)).sub adm
  have s := ρ.mat_add (l := l) P P c adm
  simp only [sub_add_cancel, h.one] at s
  have le : size (ρ.mat l P P K).vecMulLinear.ker ≤ share (card Λ) (K · |>.vecMulLinear.ker) :=
    (sizes.mono (b := (ρ.mat l P P fun i => 1 - K i).vecMulLinear.range) fun x (m : x ᵥ* _ = 0) => ⟨x, by simp [eq_sub_of_add_eq s.symm, vecMul_sub, m]⟩).trans ((h.noGain P P c).trans
      ((shares P).mono (by rintro i _ ⟨x, rfl⟩; simp [vecMul_sub, sub_vecMul, idem])))
  unfold gap at *
  linarith [h.share_le adm t, h.size_term t, (shares P).add (K · |>.vecMulLinear.ker) fun i => t.eval (X · i |>.vecMulLinear),
    sizes.add (ρ.mat l P P K).vecMulLinear.ker (t.eval fun g => (ρ.mat l P P (X g)).vecMulLinear)]

end Generic
end Arakelov.Transfer
