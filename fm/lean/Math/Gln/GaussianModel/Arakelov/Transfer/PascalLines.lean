import Gln.GaussianModel.Arakelov.Transfer.LatticeLimitValue
import Gln.GaussianModel.Arakelov.Transfer.CellsAsLatticeLimits
import Gln.GaussianModel.Arakelov.Transfer.RankConvergence
import Gln.GaussianModel.Arakelov.Digits.AdmissibleNumbers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties Discrete GaussianFoundations.Laurent
open GaussianVarieties.Transfer (Term Formula subst)
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open scoped Kronecker
variable {τ : Scale} {U : Ruler} {𝔽 F R L σ ν G α β κ : Type} [Ring 𝔽] [Fintype L] [DecidableEq L] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ] {b w : ℕ}

section
variable {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {l : L ↪ Site}

theorem mat_exact (P : Place L V) (e : ∀ i, P.κ × (L → Fin (τ.N i)) ≃ V i) (h : ∀ i p, P.block i (e i p) = p.1 ∧ P.conf i (e i p) = p.2) (f : ∀ i, Matrix (V i) (V i) Qbar) (k k') :
    P.mat l P f k k' = Legs.ofMatrix l fun i => (f i).submatrix (fun p => e i (k, p)) fun p => e i (k', p) := by
  rw [← Legs.mat_full l () ()]
  refine Legs.mk_congr fun i => ?_
  rw [Place.stage_apply, Place.stage_apply]
  simp [← (e i).sum_comp, h, Fintype.sum_prod_type, ite_and]
end

variable (U τ) in
structure Link (b : ℕ) where
  map : τ → U
  tendsto : Tendsto map τ.𝒰 U.l
  eq (i) : U.w (map i) = b * τ.N i

instance : CoeFun (Link τ U b) fun _ => τ → U := ⟨Link.map⟩

def spareSplitEquiv (n : Type) : ν × (Spare ⊕ σ → n) ≃ (Spare → n) × ν × (σ → n) := ⟨fun p => (p.2 ∘ .inl, p.1, p.2 ∘ .inr), fun p => (p.2.1, Sum.elim p.1 p.2.2), fun _ => by simp, fun _ => rfl⟩
def spread (K : Matrix (ν × (σ → Fin w)) (ν × (σ → Fin w)) 𝔽) := ((1 : Matrix (Spare → Fin w) _ 𝔽) ⊗ₖ K).submatrix (spareSplitEquiv (Fin w)) (spareSplitEquiv (Fin w))
variable (𝔽) in
def sliced (w : ℕ) : (ν × (Spare ⊕ σ → Fin w) → 𝔽) ≃ₗ[𝔽] (Spare → Fin w) → ν × (σ → Fin w) → 𝔽 := .trans (.funCongrLeft _ _ (spareSplitEquiv _).symm) (.curry ..)
def widen (Y : Submodule 𝔽 (ν × (σ → Fin w) → 𝔽)) := (Submodule.pi .univ fun _ => Y).comap (sliced 𝔽 w).toLinearMap

section
variable {Y Z : Submodule 𝔽 (ν × (σ → Fin w) → 𝔽)} (K K' : Matrix (ν × (σ → Fin w)) (ν × (σ → Fin w)) 𝔽)

theorem sliced_spread (x p) : sliced 𝔽 w (x ᵥ* spread K) p = sliced 𝔽 w x p ᵥ* K := by
  ext q; refine (Equiv.sum_comp (spareSplitEquiv _).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single p] <;> simp +contextual [spread]; rfl
theorem ker_spread : (spread K).vecMulLinear.ker = widen K.vecMulLinear.ker := by
  ext x; rw [LinearMap.mem_ker, ← (sliced 𝔽 w).map_eq_zero_iff, funext_iff]; simp [widen, sliced_spread]
theorem range_spread : (spread K).vecMulLinear.range = widen K.vecMulLinear.range := by
  ext x; simp only [LinearMap.mem_range, ← (sliced 𝔽 w).injective.eq_iff, funext_iff (α := Spare → _), vecMulLinear_apply, sliced_spread]
  simp [widen, Classical.skolem, (sliced 𝔽 w).surjective.exists]
theorem spread_mul : spread K * spread K' = spread (K * K') := ext_iff_vecMul.2 fun x => (sliced 𝔽 w).injective (funext (by simp only [← vecMul_vecMul, sliced_spread, implies_true]))
theorem widen_inf : widen (Y ⊓ Z) = widen Y ⊓ widen Z := by ext; simp [widen, forall_and]
theorem widen_sup : widen (Y ⊔ Z) = widen Y ⊔ widen Z := by simp [widen, Submodule.comap_equiv_eq_map_symm, ← Submodule.iSup_map_single, iSup_sup_eq]
theorem size_widen [Norm 𝔽] [Neumann 𝔽] : size (widen Y) = w ^ 3 * size Y := by
  rw [widen, Submodule.comap_equiv_eq_map_symm, size_map (by simp), size_pi]; simp
theorem gap_widen [Norm 𝔽] [Neumann 𝔽] : gap size (widen Y) (widen Z) = w ^ 3 * gap size Y Z := by simp only [gap, ← widen_sup, size_widen]; ring
end

theorem mem_rational {Y} : (rational Qbar σ ν U).Mem Y ↔ (pascal Qbar ν _ U).Mem fun i => widen (Y i) :=
  ⟨fun h => h.2.of_eq fun _ => top_inf_eq _, fun h => ⟨fun _ => le_top, h.of_eq fun _ => (top_inf_eq _).symm⟩⟩

theorem adm_jet {w : τ → ℕ} (h : RankTwoForms.Planes.Short w) (s : L × Qbar × ℝ) : Entries Adm fun i => Line.jet (fun _ => w i) s := by
  refine Entries.mono (f := fun i => Line.rem (w i) s.2.1 s.2.2) (RankTwoForms.Planes.Entries.of_nat (fun i p q => (.X ^ p %ₘ (.X - .C s.2.1) ^ ⌈s.2.2 * w i⌉₊).coeff q) fun p q l _ => ?_) fun i p q => ?_
  · obtain ⟨C, h⟩ := h.mono (l.mono fun _ => le_of_lt)
    choose z le e using fun i => coeff_rem s.2.1 ⌈s.2.2 * w i⌉₊ (min (p i) (C * τ.N i)) (q i)
    have short : Short τ.N fun i => min (p i) (C * τ.N i) := (Short.times C).mono (by simp)
    exact (admissible_iff_adm.1 (((Digits.intCast (((short.pow 2).mul ((short.pow 2).mul (short.pow 2))).mono le)).mul
      (.power s.2.1 (short.mono fun i => Nat.sub_le _ (q i)))).admissible .refl)).congr (h.mono fun i h => by rw [← e, min_eq_left h])
  · obtain ⟨l, a, b⟩ | h := em (∃ l ≠ s.1, p l ≠ q l)
    · exact .inl (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [a, b])).symm
    · exact .inr ⟨p s.1, q s.1, ((Fintype.prod_eq_single s.1 fun l n => by simp [n, one_apply, not_not.1 fun k => h ⟨l, n, k⟩]).trans (by simp)).symm⟩

def realise (x : L × Qbar × ℝ → Matrix κ κ 𝔽) (c : F → 𝔽) (A : Matrix α β (L × Qbar × ℝ ⊕ F)) := comp _ _ _ _ _ (A.map (Sum.elim x (c · • 1)))
def flatten (Z : G → Matrix ν ν (L × Qbar × ℝ ⊕ F)) (z : ℤ → F) (A : Formula G α β) := comp _ _ _ _ _ (A.map (Sum.elim Z fun n => of fun a b => .inr (z (if a = b then n else 0))))

theorem realise_apply (x : L × Qbar × ℝ → Matrix κ κ 𝔽) (c : F → 𝔽) (A : Matrix α β _) (p q) :
    realise x c A p q = (A p.1 q.1).elim (x · p.2 q.2) fun e => if p.2 = q.2 then c e else 0 := by rw [realise, comp_apply, map_apply]; cases A p.1 q.1 <;> simp [one_apply]

theorem map_realise (x : L × Qbar × ℝ → Matrix κ κ Qbar) (c : Qbar →+* 𝔽) (A : Matrix α β _) : (realise x id A).map c = realise (x · |>.map c) c A := by
  ext p q; rw [map_apply, realise_apply, realise_apply]; cases A p.1 q.1 <;> simp [apply_ite c]

theorem realise_map {E : Type} (x : L × Qbar × ℝ → Matrix κ κ 𝔽) (c : F → 𝔽) (e : E → F) (A : Matrix α β _) : realise x c (A.map (Sum.map id e)) = realise x (c <| e ·) A := by
  ext; simp [realise, Sum.elim_map, Function.comp_def]

variable [Norm 𝔽] [Neumann 𝔽]

theorem frank_realise (x : L × Qbar × ℝ → Matrix κ κ 𝔽) {c : F → 𝔽} (z : ℤ → F) (h : ∀ n, c (z n) = n) (Z : G → Matrix ν ν _) (A : Formula G α β) :
    frank (realise x c <| Z ·) A = mrank (realise x c (flatten Z z A)) := by
  rw [frank, ← mrank_submatrix _ (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)]
  congr 1; ext ⟨⟨a, u⟩, p⟩ ⟨⟨b, v⟩, q⟩
  simp only [realise, flatten, subst, submatrix_apply, comp_apply, map_apply, Equiv.prodAssoc_apply]
  cases A a b
  · rfl
  · by_cases u = v <;> by_cases p = q <;> simp [← diagonal_intCast, *]

variable [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R} (ρ : Realisation τ γ 𝔽)

variable (γ) in
theorem tendsto_lineRank {E : Type} {b : ℝ} (pos : 0 < b) (c : E → F) (y : E → ℕ → R) (h : ∀ e, ultraMk Qbar R γ.filter (y e) = γ.emb (c e)) (A : Matrix α β (L × Qbar × ℝ ⊕ E)) :
    Tendsto (fun i => mrank (realise (fun s => (Line.jet (fun _ => ⌈b * γ.n i⌉₊) s).map (algebraMap Qbar R)) (y · i) A) / ⌈b * γ.n i⌉₊ ^ card L) γ.filter
      (𝓝 (γ.lineRank b (A.map (Sum.map id c)))) := by
  let X (y : E → ℕ → R) (i) := realise (fun s => (Line.jet (fun _ : L => ⌈b * γ.n i⌉₊) s).map (algebraMap Qbar R)) (y · i) A
  have lim : Tendsto (fun i => mrank (X (γ.lift <| c ·) i) / ⌈b * γ.n i⌉₊ ^ card L) γ.filter (𝓝 (γ.lineRank b (A.map (Sum.map id c)))) := by
    convert Neumann.tendsto_limUnder γ.filter (c := card α) fun i => _ using 2
    · unfold Germs.lineRank; congr! 4 with i; ext p q; simp only [X, realise_apply]; dsimp; cases A p.1 q.1 <;> rfl
    · exact ⟨div_nonneg (by simp) (by simp), div_le_of_le_mul₀ (by simp) (by simp) ((mrank_le_height _).trans (by simp))⟩
  let D (i) := A.map (Sum.elim 0 fun e => γ.lift (c e) i - y e i)
  refine lim.congr_dist (squeeze_zero (g := fun i => ∑ p, ∑ q, ‖D i p q‖) (fun _ => dist_nonneg) (fun i => ?_) ?_)
  · rw [Real.dist_eq, ← sub_div, abs_div]
    refine div_le_of_le_mul₀ (by simp) (by positivity) ((abs_mrank_sub_le ..).trans ?_)
    rw [← mrank_submatrix _ (.prodComm ..) (.prodComm ..), show submatrix _ _ _ = GaussianVarieties.Transfer.stack fun _ => D i from Matrix.ext fun p q => by
      dsimp [X, D, GaussianVarieties.Transfer.stack]; simp only [realise_apply]; dsimp; cases A p.2 q.2 <;> split_ifs <;> simp [*], GaussianVarieties.Transfer.mrank_stack]
    grw [← mrank_le_sum]; simp [mul_comm]
  · simpa using tendsto_finsetSum (a := 0) .univ fun p _ => show Tendsto (fun i => ∑ q, ‖D i p q‖) γ.filter _ by
      simpa using tendsto_finsetSum (a := 0) .univ fun q _ => show Tendsto (‖D · p q‖) γ.filter _ by
        dsimp [D]; obtain _ | e := A p q
        · simp
        · exact (UltraPower.mk_eq_mk γ.filter).1 ((γ.mk_lift _).trans (h e).symm)

namespace Link
variable (ι : Link τ U b)

include ι in
theorem pos : 0 < b := ((U.tendsto.comp ι.tendsto).eventually_gt_atTop 0).exists.elim fun i h => Nat.pos_of_mul_pos_right (h.trans_eq (ι.eq i))

def split (i) : Fin (U.w (ι i)) ≃ Fin b × Fin (τ.N i) := (finCongr (ι.eq i)).trans finProdFinEquiv.symm
def equiv (i) : (ν × (L → Fin b)) × (L → Fin (τ.N i)) ≃ ν × (L → Fin (U.w (ι i))) :=
  ⟨fun p => (p.1.1, fun l => (ι.split i).symm (p.1.2 l, p.2 l)), fun p => ((p.1, fun l => (ι.split i (p.2 l)).1), fun l => (ι.split i (p.2 l)).2), fun _ => by simp, fun _ => by simp⟩

variable (ν L) in
abbrev place : Place L fun i => ν × (L → Fin (U.w (ι i))) := ⟨ν × (L → Fin b), fun i p => ((ι.equiv i).symm p).1, fun i p => ((ι.equiv i).symm p).2,
  .of_forall fun i _ _ a b => (ι.equiv i).symm.injective (Prod.ext a b)⟩

abbrev mat {μ : Type} [Fintype μ] [DecidableEq μ] (l : L ↪ Site) (f : ∀ i, Matrix (μ × (L → Fin (U.w (ι i)))) (ν × (L → Fin (U.w (ι i)))) Qbar) :
    Matrix (μ × (L → Fin b)) (ν × (L → Fin b)) 𝔽 := ρ.legs.mat l (ι.place L μ) (ι.place L ν) f

theorem mat_apply (l : L ↪ Site) (f) (k k' : ν × _) : ι.mat ρ l f k k' = ρ.legs.op (.ofMatrix l fun i => (f i).submatrix (fun p => ι.equiv i (k, p)) fun p => ι.equiv i (k', p)) :=
  congrArg ρ.legs.op (mat_exact (ι.place L ν) ι.equiv (by simp) ..)

theorem mat_one (l : L ↪ Site) : ι.mat (ν := ν) (μ := ν) ρ l (fun _ => 1) = 1 := by
  ext k k'; rw [mat_apply]
  trans ρ.legs.op (.ofMatrix l (if k = k' then 1 else 0))
  · congr 2; ext; split_ifs <;> simp [one_apply, *]
  · rw [one_apply]; split_ifs <;> simp

theorem mat_spread (l : Spare ⊕ σ ↪ Site) (K : ∀ i, Matrix (ν × (σ → Fin (U.w (ι i)))) _ Qbar) : ι.mat ρ l (spread <| K ·) = spread (ι.mat ρ (.trans .inr l) K) := by
  ext k k'
  rw [spread, submatrix_apply, kroneckerMap_apply, mat_apply, mat_apply, one_apply]
  split_ifs with e
  · rw [one_mul, Legs.ofMatrix_apply, Legs.ofMatrix_apply]
    refine congrArg _ (Legs.mk_congr fun i => ?_)
    rw [← Rows.shift_shift]; congr 1; ext p q
    rw [Rows.shift, Rows.Lens.hom_apply]
    refine (ite_zero_mul ..).trans (@if_congr _ _ _ _ (_) _ _ _ _ ?_ (one_mul _) rfl)
    replace e (s) : k.2 (.inl s) = k'.2 (.inl s) := congr($e s)
    simp [funext_iff, spareSplitEquiv, equiv, e]
    exact fun _ _ => Sum.inr_injective.extend_apply ..
  · rw [zero_mul, ← ρ.legs.op_zero, ← (Legs.ofMatrix l).map_zero]
    congr 2; ext i p q
    exact mul_eq_zero_of_left (one_apply_ne fun h => e (funext fun s => congrArg Prod.fst ((ι.split i).symm.injective (congrFun h s)))) _

theorem exists_lines (l : L ↪ Site) : ∃ x : _ → Matrix (L → Fin b) (L → Fin b) 𝔽,
    (∀ s : Letter Qbar ν L, Entries Adm (fun i => letter (U.w (ι i)) s) ∧ ι.mat ρ l (fun _ => letter _ s) = realise x (ρ.coef <| algebraMap Qbar F ·) s) ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β _), mrank (realise x ρ.coef A) = b ^ card L * γ.lineRank (L := L) b A := by
  let P : Place L fun i => L → Fin (U.w (ι i)) := ⟨L → Fin b, fun i p l => (ι.split i (p l)).1, fun i p l => (ι.split i (p l)).2,
    .of_forall fun i _ _ a b => funext fun l => (ι.split i).injective (Prod.ext congr($a l) congr($b l))⟩
  have one : ρ.legs.mat l P P (fun _ => 1) = 1 := by
    have := (mat_comp ρ.legs l P P (1 : Matrix Unit Unit _)).symm.trans (.trans (congrArg _ (by ext; simp [one_apply, Prod.ext_iff])) (ι.mat_one (ν := Unit) ρ l))
    ext k k'; simpa [one_apply] using! congr($this ((), k) ((), k'))
  have adm (s : L × Qbar × ℝ ⊕ Qbar) : Entries Adm fun i => s.elim (Line.jet fun _ => U.w (ι i)) (· • 1) :=
    s.rec (adm_jet ⟨b, by simp [ι.eq]⟩) fun c => (Entries.one (Adm.const 1)).smul (Adm.const c).mul
  refine ⟨fun s => ρ.legs.mat l P P fun _ => Line.jet _ s, fun s => ⟨adm_comp fun a b => adm (s a b), ?_⟩, fun A => ?_⟩
  · refine (mat_comp ρ.legs l P P (of fun a b i => (s a b).elim (Line.jet _) (· • 1))).trans (congrArg _ (Matrix.ext fun a b => ?_))
    dsimp; obtain _ | c := s a b
    · rfl
    ext k k'
    rw [Sum.elim_inr, ← one, ← ρ.scalars]
    exact (congrArg ρ.legs.op congr($(Place.mat_smul (l := l) (f := fun _ => 1) P P fun _ => c) k k')).trans
      (ρ.legs.op_mul (Legs.const_mem (Adm.const c)) (Place.mat_mem _ _ (.one (Adm.const 1)) ..))
  · have (w : τ → ℕ) (e : w = fun i => ⌈(b : ℝ) * τ.N i⌉₊) (P : Place L fun i => L → Fin (w i)) : mrank (comp _ _ _ _ _ <| A.map <|
        Sum.elim (fun m => ρ.legs.mat l P P fun _ => Line.jet _ m) fun x => ρ.coef x • ρ.legs.mat l P P fun _ => 1) = b ^ card L * γ.lineRank b A := by
      subst e; exact ρ.lines A l P (Nat.cast_pos.2 ι.pos)
    simpa only [one, realise] using this _ (funext fun i => by rw [ι.eq, ← Nat.cast_mul, Nat.ceil_natCast]) P

theorem generic (l : L ↪ Site) : Generic ρ.legs l (ι.place L ν) fun s _ => letter _ s := by
  obtain ⟨x, a, e⟩ := ι.exists_lines (ν := ν) ρ l
  refine ⟨ρ.noGain l, ι.mat_one ρ l, (a · |>.1), fun A => ?_⟩
  simp only [(a _).2]
  rw [frank_realise x Int.cast (by simp) (fun s => s), ← realise_map, e]
  have k (w) := frank_realise (Line.jet fun _ : L => w) (c := id) Int.cast (by simp) (fun s : Letter Qbar ν L => s) A
  generalize flatten (F := Qbar) (fun s => s) Int.cast A = B at *
  obtain ⟨r, h⟩ := steady B
  have pos := Nat.cast_pos (α := ℝ) |>.2 ι.pos
  rw [← tendsto_nhds_unique (h.comp (tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.comp γ.tendsto).const_mul_atTop pos)))
    ((tendsto_lineRank γ pos (algebraMap Qbar F) (fun c _ => algebraMap Qbar R c) (fun c => (AlgHomClass.commutes _ c).trans (AlgHomClass.commutes γ.emb c).symm) B).congr fun i => by
      rw [← map_realise, GaussianVarieties.Transfer.mrank_scalar]; rfl)]
  refine ((h.comp (U.tendsto.comp ι.tendsto)).const_mul _).congr fun i => .trans ?_ (congrArg (· / _) ((k _).trans (mrank_eq _))).symm
  have : (U.w (ι i) : ℝ) = b * τ.N i := mod_cast ι.eq i
  dsimp [realise]; rw [this, mul_pow]; field_simp

end Link

end Arakelov.Transfer
