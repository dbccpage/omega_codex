import Gln.GaussianModel.Arakelov.Transfer.PascalLines
import Gln.GaussianModel.Arakelov.Transfer.FibreExpansion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties Discrete GaussianFoundations.Laurent
open GaussianVarieties.Transfer (Term)
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open scoped Kronecker
variable {τ : Scale} {U : Ruler} {𝔽 F R σ μ ν Φ α β : Type} [Ring 𝔽] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  [Fintype Φ] [DecidableEq Φ] [Fintype α] [Fintype β] [DecidableEq β] {b w : ℕ}

theorem range_eq_ker {A : Matrix α β 𝔽} {B : Matrix β α 𝔽} (h : A * B * A = A) : (1 - B * A).vecMulLinear.ker = A.vecMulLinear.range :=
  le_antisymm (fun x m => ⟨x ᵥ* B, by simpa [vecMul_sub, sub_eq_zero, eq_comm] using m⟩) (by rintro _ ⟨x, rfl⟩; simp [Matrix.mul_sub, ← Matrix.mul_assoc, h])

theorem range_mul (A : Matrix α β 𝔽) (B : Matrix β μ 𝔽) : (A * B).vecMulLinear.range = A.vecMulLinear.range.map B.vecMulLinear := by ext; simp

theorem map_idem {e : Matrix β β 𝔽} (h : e * e = e) (Y : Submodule 𝔽 (β → 𝔽)) : e.vecMulLinear.range ⊓ (Y ⊔ (1 - e).vecMulLinear.range) = Y.map e.vecMulLinear := by
  rw [← range_eq_ker (A := 1 - e) (B := 1) (by simp [mul_sub, sub_mul, h]), Matrix.one_mul, sub_sub_cancel, ← Submodule.comap_map_eq]
  ext; constructor
  · rintro ⟨⟨x, rfl⟩, m⟩; simpa [h] using m
  · rintro ⟨x, m, rfl⟩; exact ⟨⟨x, rfl⟩, x, m, by simp [h]⟩

def constant (w : ℕ) (c : Matrix μ ν Qbar) := c ⊗ₖ (1 : Matrix (σ → Fin w) (σ → Fin w) Qbar)

theorem vecMul_constant (x : μ × (σ → Fin w) → Qbar) (c : Matrix μ ν Qbar) (p) : (x ᵥ* constant w c) p = ∑ v, x (v, p.2) * c v p.1 := by
  simp [vecMul, dotProduct, constant, Fintype.sum_prod_type, one_apply]

theorem constant_mem (c : Matrix ν ν Qbar) (h : ∀ a b, U.free ∨ c a b = 0 ∨ c a b = 1) : (rational Qbar σ ν U).Mem fun _ => (constant _ c).vecMulLinear.range :=
  mem_rational.2 <| (value_mem (.range (.of fun a b => .inr (c a b))) (by simpa [Allowed])).of_eq fun i => by
    rw [← range_spread]
    exact congrArg (fun A : Matrix _ _ Qbar => A.vecMulLinear.range) (ext_iff_vecMul.2 fun x => (sliced _ _).injective <| funext₂ fun p q => by
      rw [sliced_spread, vecMul_constant]; exact vecMul_scalars ..)

def sheets (V : Type) : ((Φ × ν) × V → Qbar) ≃ₗ[Qbar] Φ → ν × V → Qbar := .trans (.funCongrLeft _ _ (Equiv.prodAssoc ..).symm) (.curry ..)

theorem copies_mem {Y} (h : (rational Qbar σ ν U).Mem Y) : (rational Qbar σ (Φ × ν) U).Mem fun i => (Submodule.pi .univ fun _ => Y i).comap (sheets _).toLinearMap := by
  let up {V} (Y : Submodule Qbar (ν × V → Qbar)) := (Submodule.pi .univ fun _ : Φ => Y).comap (sheets V).toLinearMap
  have sup {V} (Y Z : Submodule Qbar (ν × V → Qbar)) : up Y ⊔ up Z = up (Y ⊔ Z) := by simp [up, Submodule.comap_equiv_eq_map_symm, ← Submodule.iSup_map_single, iSup_sup_eq]
  have size {V} [Fintype V] (Y : Submodule Qbar (ν × V → Qbar)) : dim (up Y) = card Φ * dim Y := by
    unfold up; rw [Submodule.comap_equiv_eq_map_symm, dim_map _ (by simp), dim_pi]; simp
  let lift (s : Letter Qbar ν (Spare ⊕ σ)) : Letter Qbar (Φ × ν) (Spare ⊕ σ) := of fun p q => if p.1 = q.1 then s p.2 q.2 else .inr 0
  have act {w} (s x p) : sheets _ (x ᵥ* letter w (lift s)) p = sheets _ x p ᵥ* letter w s := by
    ext q; refine ((Equiv.prodAssoc ..).symm.sum_comp _).symm.trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single p] <;> simp +contextual [letter, lift]; rfl
  have keep (t) : Allowed U.free t → Allowed U.free (Term.map lift t) := by
    induction t <;> simp only [Term.map, Allowed, lift, of_apply] <;> grind
  have term (t w) : value (Term.map lift t) w = up (value t w) := by
    unfold value
    induction t with
    | top => simp [up, Term.map]
    | bot => simp [up, Term.map]
    | ker s => ext x; refine (sheets _).map_eq_zero_iff.symm.trans (funext_iff.trans ?_); simp [up, act]
    | range s =>
      ext x; simp only [Term.map, Term.eval, LinearMap.mem_range, ← (sheets _).injective.eq_iff, funext_iff (α := Φ), vecMulLinear_apply, act]
      simp [up, Classical.skolem, (sheets (Φ := Φ) (ν := ν) _).surjective.exists]
    | sup _ _ a b => exact congr($a ⊔ $b).trans (sup ..)
    | inf _ _ a b => exact congr($a ⊓ $b).trans (by ext; simp [up, forall_and])
  refine mem_rational.2 (Closed.Mem.of_eq (Z := fun i => up (widen (Y i))) (fun ε p => (mem_rational.1 h ε p).elim fun t h => ⟨t.map lift, keep t h.1, h.2.mono fun i h => ?_⟩)
    fun i => Submodule.ext fun _ => ⟨fun h p _ q _ => h q trivial p trivial, fun h p _ q _ => h q trivial p trivial⟩)
  rw [term, show ⊤ = up (⊤ : Submodule _ (ν × (Spare ⊕ σ → Fin (U.w i)) → _)) from term .top _]
  simp only [gap, sup, size] at h ⊢; linarith [mul_le_mul_of_nonneg_left h (card Φ).cast_nonneg]

theorem copies_inf (a : Φ → Qbar) (Y : Submodule Qbar (ν × (σ → Fin w) → Qbar)) : (Submodule.pi .univ fun _ => Y).comap (sheets _).toLinearMap ⊓
    (constant w (of fun p q : Φ × ν => if p.2 = q.2 then a q.1 else 0)).vecMulLinear.range = Y.map (.pi fun q => a q.1.1 • .proj (q.1.2, q.2)) := by
  obtain rfl | h := eq_or_ne a 0
  · simp [constant, show (of fun _ _ => 0 : Matrix (Φ × ν) (Φ × ν) Qbar) = 0 from rfl]; exact (Submodule.map_zero Y).symm
  obtain ⟨p, (h : _ ≠ 0)⟩ := Function.ne_iff.1 h
  ext; constructor
  · rintro ⟨m, x, rfl⟩
    exact ⟨_, Y.smul_mem (a p)⁻¹ (m p trivial), funext fun q => by simp [sheets, vecMul_constant, Fintype.sum_prod_type, ← Finset.sum_mul]; field_simp⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨fun q _ => Y.smul_mem (a q) m, fun q => if q.1.1 = p then y (q.1.2, q.2) else 0, funext fun q => by simp [vecMul_constant, Fintype.sum_prod_type, mul_comm]⟩

def jets (w : ℕ) : (α → MvPowerSeries σ Qbar) →ₗ[Qbar] α × (σ → Fin w) → Qbar := .pi fun p => MvPowerSeries.coeff (GaussianVarieties.Transfer.cube w p.2) ∘ₗ .proj p.1
def toeplitz (w : ℕ) (M : Matrix α β (MvPowerSeries σ Qbar)) : Matrix (α × (σ → Fin w)) (β × (σ → Fin w)) Qbar :=
  of fun p => jets w (MvPowerSeries.monomial (GaussianVarieties.Transfer.cube w p.2) 1 * M p.1 ·)

theorem jet_eq (f : Germ Qbar σ ν) : jet w f = jets w (branch · f) := rfl
theorem jets_surjective : Function.Surjective (jets (α := ν) (σ := σ) w) := .of_comp (g := fun f v => branch v f) jet_surjective

theorem jets_vecMul (f : α → MvPowerSeries σ Qbar) (M : Matrix α β _) : jets w f ᵥ* toeplitz w M = jets w (f ᵥ* M) := by
  ext q; change ∑ p, _ = MvPowerSeries.coeff _ (∑ a, f a * M a q.1)
  rw [Fintype.sum_prod_type, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  have := congr($((cut_eq (k := Qbar)).2 (coords_poly (coords Qbar w (f a)))) * cut Qbar w (M a q.1))
  rw [← map_mul, ← map_mul, cut_eq] at this
  simp only [Fintype.linearCombination_apply, map_sum, Finset.sum_mul, map_smul, smul_mul_assoc] at this
  simpa [series, jets, toeplitz] using congrFun this q.2

theorem toeplitz_mul (M : Matrix α β (MvPowerSeries σ Qbar)) (N : Matrix β ν _) : toeplitz w M * toeplitz w N = toeplitz w (M * N) :=
  by classical exact ext_iff_vecMul.2 (jets_surjective.forall.2 fun _ => by simp only [← vecMul_vecMul, jets_vecMul])

theorem toeplitz_smul (c : Qbar) (M : Matrix α β (MvPowerSeries σ Qbar)) : toeplitz w (c • M) = c • toeplitz w M := by ext; simp [toeplitz, jets]
theorem toeplitz_one : toeplitz w (1 : Matrix ν ν (MvPowerSeries σ Qbar)) = 1 := ext_iff_vecMul.2 (jets_surjective.forall.2 (by simp [jets_vecMul]))

section
variable {A B I : Type} [CommRing A] [CommRing B] {x y : τ → A}

theorem IsTame.map {f : MvPowerSeries σ A} (h : IsTame f) (φ : A →+* B) : IsTame (f.map φ) := by
  classical
  obtain ⟨n, h⟩ := h
  obtain ⟨p, h⟩ := eventually_atTop.1 h
  exact Majorant.isTame (S := p.1.image φ) ((h p le_rfl).imp fun _ h => ⟨fun m => (h.1 m).image φ fun _ => Finset.mem_image_of_mem _, h.2⟩) (by simp)

theorem _root_.Arakelov.Digits.germ {u : I → ℕ} {f : I → A} (h : Digits u f) {e : τ → I} (s : RankTwoForms.Planes.Short (u <| e ·)) : Admissible (f <| e ·) := by
  obtain ⟨C, s⟩ := s
  obtain ⟨j, l⟩ := s.exists
  exact ⟨_, (h.comp fun i => if u (e i) ≤ C * τ.N i then e i else e j).unit (((Short.times C).add (.const (u (e j)))).mono fun i => by split_ifs <;> omega), s.mono (by simp +contextual)⟩

variable (τ A) in
def admissibleSubmonoid : Submonoid (τ → A) := ⟨⟨{x | Admissible x}, fun ⟨_, h, e⟩ ⟨_, k, f⟩ => ⟨_, h.mul k, EventuallyEq.mul e f⟩⟩, (Digits.const 1).admissible .refl⟩

variable (τ σ A) in
def mild : Submonoid (τ → MvPowerSeries σ A) := (admissibleSubmonoid τ (tame A σ)).map ((tame A σ).subtype.toMonoidHom.compLeft τ)

theorem pow_mem_mild {f : MvPowerSeries σ A} (h : f ∈ tame A σ) {n : τ → ℕ} (s : RankTwoForms.Planes.Short n) : (f ^ n ·) ∈ mild τ σ A := ⟨_, (Digits.power (u := id) ⟨f, h⟩ .refl).germ s, rfl⟩
theorem const_mem_mild {f : MvPowerSeries σ A} (h : f ∈ tame A σ) : (fun _ => f) ∈ mild τ σ A := by simpa using pow_mem_mild h (.const 1)
theorem branch_mem_mild {f : τ → Germ Qbar σ ν} (v) : f ∈ mild τ σ _ → (branch v <| f ·) ∈ mild τ σ _
  | ⟨_, h, e⟩ => ⟨_, Admissible.map ((branch v).toRingHom.restrict _ _ fun _ h => IsTame.map h _) h, e ▸ rfl⟩

theorem adm_coeff {f : τ → MvPowerSeries σ Qbar} {w : τ → ℕ} (h : f ∈ mild τ σ _) (s : RankTwoForms.Planes.Short w) {m : τ → σ →₀ ℕ} (l : ∀ᶠ i in τ.𝒰, ∀ j, m i j ≤ w i) :
    Adm fun i => (f i).coeff (m i) := by
  obtain ⟨_, ⟨f, d, e⟩, rfl⟩ := h
  obtain ⟨C, s⟩ := (s.mul (card σ)).mono (m := (m · |>.degree)) (l.mono fun i l => (Finsupp.degree_eq_sum _).trans_le (Finset.sum_le_card_nsmul _ _ _ fun j _ => l j))
  exact admissible_iff_adm.1 ⟨_, d.series (m := fun i => if (m i).degree ≤ C * τ.N i then m i else 0) ((Short.times C).mono fun _ => by split_ifs <;> simp [*]),
    (e.and s).mono (by simp +contextual)⟩

theorem adm_jets {V : τ → Type} {f : ∀ i, V i → α → MvPowerSeries σ Qbar} {w : τ → ℕ} (s : RankTwoForms.Planes.Short w)
    (h : ∀ a, Each (fun x => ∃ y ∈ mild τ σ Qbar, y =ᶠ[τ.𝒰] x) (f · · a)) : Entries Adm fun i => of fun v => jets (w i) (f i v) := fun x e => by
  obtain ⟨a, e⟩ := (Ultrafilter.eventually_exists_iff (P := fun a i => ∃ z : _ × (σ →₀ ℕ), (∃ v, f i v a = z.1) ∧ (∀ j, z.2 j ≤ w i) ∧ z.1.coeff z.2 = x i)).1
    (e.mono fun i ⟨v, p, e⟩ => ⟨p.1, (_, _), ⟨v, rfl⟩, fun j => (p.2 j).2.le, e⟩)
  obtain ⟨z, e⟩ := e.choice
  obtain ⟨y, m, k⟩ := h a _ (e.mono fun _ => And.left)
  exact (adm_coeff m s (e.mono fun _ h => h.2.1)).congr ((e.and k).mono fun _ h => h.2 ▸ h.1.2.2)

theorem adm_toeplitz {M : τ → Matrix α β (MvPowerSeries σ Qbar)} {w : τ → ℕ} (s : RankTwoForms.Planes.Short w) (h : ∀ a b, (M · a b) ∈ mild τ σ _) :
    Entries Adm fun i => toeplitz (w i) (M i) := adm_jets s fun b x e => by
  obtain ⟨a, e⟩ := (Ultrafilter.eventually_exists_iff (P := fun a i => ∃ m : σ →₀ ℕ, m.degree ≤ card σ * w i ∧ .monomial m 1 * M i a b = x i)).1
    (e.mono fun i ⟨p, e⟩ => ⟨p.1, _, (Finsupp.degree_eq_sum _).trans_le (Finset.sum_le_card_nsmul _ _ _ fun j _ => (p.2 j).2.le), e⟩)
  obtain ⟨m, e⟩ := e.choice
  exact ⟨_, mul_mem ⟨_, ((Digits.monomial (m := id) .refl (.const 1)).map (MvPolynomial.coeToMvPowerSeries.ringHom.codRestrict _ coe_mem_tame)).germ
    ((s.mul _).mono (e.mono fun _ => And.left)), rfl⟩ (h a b), e.mono fun _ h => by simpa using h.2⟩
end

variable [Norm 𝔽] [Neumann 𝔽] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R} (ι : Link τ U b) (ρ : Realisation τ γ 𝔽) (l : Spare ⊕ σ ↪ Site)

structure Link.Pair (Y : ∀ i, Submodule Qbar (ν × (σ → Fin (U.w i)) → Qbar)) (Y' : Submodule 𝔽 (ν × (σ → Fin b) → 𝔽)) : Prop where
  mem : (rational Qbar σ ν U).Mem Y
  val : Val ρ.legs l (ι.place _ ν) (fun s _ => letter _ s) (fun i => widen (Y (ι i))) (widen Y')

variable {Y Z : ∀ i, Submodule Qbar (ν × (σ → Fin (U.w i)) → Qbar)} {Y' Z' : Submodule 𝔽 (ν × (σ → Fin b) → 𝔽)}

namespace Link

theorem short : RankTwoForms.Planes.Short (U.w <| ι ·) := ⟨b, by simp [ι.eq]⟩
theorem short_of_rate {n t} (h : U.Rate n t) : RankTwoForms.Planes.Short (n <| ι ·) := (exists_nat_gt t).elim fun C l =>
  (ι.short.mul C).mono (ι.tendsto.eventually ((h.lt (Ruler.Rate.self.mul C) (by simpa)).mono fun _ => le_of_lt))

theorem share_widen (Y : ∀ i, Submodule Qbar (ν × (σ → Fin (U.w (ι i))) → Qbar)) : share (card (Spare ⊕ σ)) (widen <| Y ·) = b ^ 3 * share (card σ) Y :=
  tendsto_nhds_unique (tendsto_share (ι.place _ ν) _) (((tendsto_share (ι.place _ ν) Y).const_mul _).congr fun i => by
    have := τ.N_pos i; have e : (U.w (ι i) : ℝ) = b * τ.N i := mod_cast ι.eq i
    rw [dim_eq, dim_eq, ← size, ← size, size_widen, e]; simp [pow_add]; field_simp)

theorem gap_le {L : Type} [Fintype L] [DecidableEq L] {Y Z : ∀ i, Submodule Qbar (ν × (L → Fin (U.w i)) → Qbar)} {ε}
    (h : ∀ᶠ i in U.l, gap dim (Y i) (Z i) ≤ ε * U.w i ^ card L) : gap (share (card L)) (Y <| ι ·) (Z <| ι ·) ≤ b ^ card L * ε :=
  le_of_tendsto (tendsto_gap (ι.place L ν) ..) ((ι.tendsto.eventually h).mono fun i h => by
    have := τ.N_pos i
    grw [h, ι.eq]; simp [mul_pow]; field_simp; rfl)

theorem _root_.Arakelov.Transfer.exists_term (h : (rational Qbar σ ν U).Mem Y) {ε : ℝ} (pos : 0 < ε) :
    ∃ t, ∀ᶠ i in U.l, gap dim (widen (Y i)) (value t _) ≤ ε * U.w i ^ card (Spare ⊕ σ) := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (card ν)
  exact (mem_rational.1 h δ p).imp fun t h => h.2.mono fun i h => by grw [h, ← small]; simp [dim]; linarith

theorem adm_constant (e : Matrix ν ν Qbar) : Entries Adm fun i => constant (σ := σ) (U.w (ι i)) e := adm_comp fun a b => (Entries.one (Adm.const 1)).smul (Adm.const (e a b)).mul

variable {ι ρ l}

theorem Pair.congr (h : ι.Pair ρ l Z Y') (e : ∀ᶠ i in U.l, Y i = Z i) : ι.Pair ρ l Y Y' := ⟨Closed.congr _ h.1 (by simp) e, .limit fun _ p => ⟨_, _, h.2, by
  grw [ι.gap_le (ε := 0) (Y := (widen <| Y ·)) (Z := (widen <| Z ·)) (e.mono (by simp +contextual))]; simpa using p.le⟩⟩

theorem Pair.size_eq (h : ι.Pair ρ l Y Y') : size Y' = share (card σ) (Y <| ι ·) := by
  have := (ι.generic ρ l).size_eq h.val
  rwa [share_widen, size_widen, mul_right_inj' (by simp [ι.pos.ne'])] at this

theorem Pair.sup (a : ι.Pair ρ l Y Y') (c : ι.Pair ρ l Z Z') : ι.Pair ρ l (fun i => Y i ⊔ Z i) (Y' ⊔ Z') := ⟨Closed.sup _ a.1 c.1, by simpa only [widen_sup] using! a.2.sup c.2⟩
theorem Pair.inf (a : ι.Pair ρ l Y Y') (c : ι.Pair ρ l Z Z') : ι.Pair ρ l (fun i => Y i ⊓ Z i) (Y' ⊓ Z') := ⟨Closed.inf _ a.1 c.1, by simpa only [widen_inf] using! a.2.inf c.2⟩

theorem Pair.iSup {Y : α → ∀ i, Submodule Qbar (ν × _ → _)} {Y' : α → _} (h : ∀ a, ι.Pair ρ l (Y a) (Y' a)) : ι.Pair ρ l (fun i => ⨆ a, Y a i) (⨆ a, Y' a) := by
  simp only [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨Closed.bot _, by simpa [widen] using Val.term (ρ := ρ.legs) (l := l) (P := ι.place _ ν) (X := fun s _ => letter _ s) .bot⟩
  | cons a _ _ ih => simpa only [Finset.sup_cons] using (h a).sup ih

theorem Pair.iInf {Y : α → ∀ i, Submodule Qbar (ν × _ → _)} {Y' : α → _} (h : ∀ a, ι.Pair ρ l (Y a) (Y' a)) : ι.Pair ρ l (fun i => ⨅ a, Y a i) (⨅ a, Y' a) := by
  simp only [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨Closed.top _, by simpa [widen] using Val.term (ρ := ρ.legs) (l := l) (P := ι.place _ ν) (X := fun s _ => letter _ s) .top⟩
  | cons a _ _ ih => simpa only [Finset.inf_cons] using (h a).inf ih

theorem Pair.limit (le : size Y' ≤ share (card σ) (Y <| ι ·))
    (h : ∀ ε > 0, ∃ Z Z', ι.Pair ρ l Z Z' ∧ Z' ≤ Y' ∧ ∀ᶠ i in U.l, Z i ≤ Y i ∧ dim (Y i) - dim (Z i) ≤ ε * U.w i ^ card σ) : ι.Pair ρ l Y Y' := by
  refine ⟨Closed.limit _ (fun _ => le_top) fun ε p => ?_, .limit fun ε p => ?_⟩
  · obtain ⟨Z, _, m, -, e⟩ := h ε p
    refine ⟨Z, m.1, e.mono fun i e => ?_⟩
    obtain _ | _ := isEmpty_or_nonempty ν
    · simp [Subsingleton.elim (Y i) (Z i), dim]
    · grw [gap_comm, gap_of_le e.1, e.2]; gcongr; simpa [dim] using le_mul_of_one_le_left (by simp) (Nat.one_le_cast.2 Fintype.card_pos)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (2 * b ^ 3 * b ^ card σ)
  obtain ⟨Z, Z', m, sub, e⟩ := h δ p
  have near := ι.gap_le (Y := Z) (Z := Y) (e.mono fun _ e => (gap_of_le e.1).trans_le e.2)
  refine ⟨_, _, m.2, ?_⟩
  have := (abs_sub_le_iff.1 (((shares (ι.place σ ν)).abs_le ..).trans near)).2
  rw [gap_comm, gap_comm (x := widen Y'), gap_widen, gap_of_le sub, m.size_eq]
  simp only [gap, Pi.sup_def, ← widen_sup, share_widen] at near ⊢
  nlinarith only [near, this, le, small, show (0 : ℝ) ≤ b ^ 3 by simp]

theorem Pair.of_split {A : ∀ i, Matrix (μ × (σ → Fin (U.w i))) (ν × (σ → Fin (U.w i))) Qbar} {B} (ha : Entries Adm (A <| ι ·)) (hb : Entries Adm B)
    (split : ∀ i, A (ι i) * (B i : Matrix (ν × (σ → Fin (U.w (ι i)))) (μ × (σ → Fin (U.w (ι i)))) Qbar) * A (ι i) = A (ι i))
    (mem : (rational Qbar σ ν U).Mem (A · |>.vecMulLinear.range)) : ι.Pair ρ l (A · |>.vecMulLinear.range) (ι.mat ρ (.trans .inr l) (A <| ι ·)).vecMulLinear.range := by
  have hp := hb.mul ha (ι.place σ μ).poly Adm.mul
  have hk := (Entries.one (Adm.const 1)).sub hp
  have e := ρ.legs.mat_add (l := .trans .inr l) (ι.place σ ν) (ι.place σ ν) hk hp
  simp only [sub_add_cancel, ι.mat_one, ← ρ.legs.mat_mul _ (ι.place σ μ) _ hb ha] at e
  have := (ι.generic ρ l).val_ker (K := fun i => spread (1 - B i * A (ι i))) (((Entries.one (Adm.const 1)).kronecker hk Adm.mul).submatrix _ _) fun i => by
    rw [spread_mul]; exact congrArg _ (IsIdempotentElem.one_sub (by rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc (A _), split]))
  simp only [ι.mat_spread, ker_spread, range_eq_ker (split _), eq_sub_of_add_eq e.symm] at this
  rw [range_eq_ker (by rw [ρ.legs.mat_mul _ _ _ ha hb, ρ.legs.mat_mul _ _ _ (ha.mul hb (ι.place σ ν).poly Adm.mul) ha]; simp only [split])] at this
  refine ⟨mem, this fun ε p => ?_⟩
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (b ^ card (Spare ⊕ σ))
  obtain ⟨t, h⟩ := exists_term mem p
  have := (ι.gap_le h).trans small.le
  exact ⟨t, this⟩

theorem Pair.constant {e : Matrix ν ν Qbar} (idem : IsIdempotentElem e) (diag : e.IsDiag) (h : ι.Pair ρ l Y Y') :
    ι.Pair ρ l (fun i => (Y i).map (constant _ e).vecMulLinear) (Y'.map (ι.mat ρ (.trans .inr l) fun _ => constant _ e).vecMulLinear) := by
  have adm := ι.adm_constant (σ := σ) (ν := ν)
  have sq {e : Matrix ν ν Qbar} (h : e * e = e) (w) : IsIdempotentElem (Transfer.constant (σ := σ) w e) := by simp [IsIdempotentElem, Transfer.constant, ← mul_kronecker_mul, h]
  have pair {e} (h : IsIdempotentElem e) (d : Matrix.IsDiag e) := Pair.of_split (ρ := ρ) (l := l) (A := fun _ => Transfer.constant _ e) (adm e) (adm e) (fun _ => by rw [sq h _, sq h _]) <| constant_mem e fun a b => .inr <|
    (eq_or_ne a b).symm.elim (.inl <| d ·) fun k => IsIdempotentElem.iff_eq_zero_or_one.1 (by rw [← d.diagonal_diag] at h; unfold IsIdempotentElem; simpa [k, IsIdempotentElem] using! congrFun₂ h b b)
  have s (w) : Transfer.constant (σ := σ) w (1 - e) + Transfer.constant w e = 1 := by simp [Transfer.constant, ← add_kronecker]
  have k := ρ.legs.mat_add (l := .trans .inr l) (ι.place σ ν) (ι.place σ ν) (adm (1 - e)) (adm e)
  simp only [s, ι.mat_one] at k
  have := (pair idem diag).inf (h.sup (pair idem.one_sub (isDiag_one.sub diag)))
  rw [mat, mat, eq_sub_of_add_eq k.symm, map_idem ((ρ.legs.mat_mul _ _ _ (adm e) (adm e)).trans (congrArg _ (funext fun _ => sq idem _)))] at this
  simpa only [eq_sub_of_add_eq (s _), map_idem (sq idem _)] using this

end Link
end Arakelov.Transfer
