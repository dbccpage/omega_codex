import Gln.GaussianModel.Arakelov.InfinitePlaces.GeneralPlace
import Gln.GaussianModel.Arakelov.InfinitePlaces.LatticeDescent
import Gln.GaussianModel.Arakelov.Eigenspaces.RationalSubspaces
import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.CompleteRing
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Main
import Gln.GaussianModel.QuaternionForms.Length.Matrix.ChangeOfField

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix GaussianFoundations.Laurent Filter Topology GaussianVarieties Setting Ground MulOpposite
open GaussianCohomology (mrank)
open QuaternionForms (VField rks 𝒪 Len Within)
open GaussianFoundations (Site)
open Arakelov.Places (Over powers)
open Arakelov.Transfer (gap sizes)
open Arakelov.Transfer (Link Ruler size letter)
open Arakelov.Eigen (ops im IsSub)
open RankTwoForms.Planes (Adm)
open Fintype (card)
open scoped Kronecker GaussianCohomology
variable {K E ι ν Λ J : Type} [VField E] [Algebra Qbar ℂ] [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype Λ] [DecidableEq Λ] [Fintype J] {s t ε : ℝ} {U : Ruler} {b : ℕ}

open QuaternionForms in
theorem level_scales [VField K] (a : Matrix ι ι K) (A t) : ∃ c, ∀ {q} {φ : K →ₒ E}, Scales q φ → level (im (aᵀ.map (op <| φ ·))) A (q * t) = .ofReal q * c := by
  classical
  obtain ⟨p, idem, e⟩ := Mx.saturated_iff_img.1 ((saturated_rows (Submodule.fg_range (aᵀ.map op).vecMulLinear)).comap (⟨⟨fun x i => op (x i : K), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (ι → 𝒪 K) →ₗ[(𝒪 K)ᵐᵒᵖ] ι → Kᵐᵒᵖ))
  obtain ⟨w, right⟩ : ∃ w : Matrix ι ι K, a * w = Mx.val p := by
    choose w h using fun j => e.ge ⟨Pi.single j 1, rfl⟩
    exact ⟨of fun i j => (w j i).unop, Matrix.ext fun i j => by simpa [vecMul, dotProduct, mul_apply, Mx.val] using congr(($(h j) i).unop)⟩
  have left : Mx.val p * a = a := Matrix.ext fun i j => by
    obtain ⟨d, unit, int⟩ := Current.exists_denominator (a · j)
    obtain ⟨x, (k : p *ᵥ x = _)⟩ := e.le (x := fun i => .mk _ (int i)) ⟨Pi.single j (op d), by ext; simp⟩
    have fix := (mulVec_mulVec x p p).trans congr($idem *ᵥ x); rw [k] at fix
    exact unit.mul_right_cancel (by simpa [mulVec, dotProduct, mul_apply, Finset.sum_mul, mul_assoc, Mx.val] using congr(($fix i : K)))
  refine ⟨Len (Mx.img (diagonal (A.indicator 1) * p)) (mulϖ t ⊤), fun {q φ} h => ?_⟩
  let f : (ι → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] ι → Eᵐᵒᵖ := ⟨⟨fun x i => op (x i : E), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have mul (a b : Matrix ι ι K) : (a * b)ᵀ.map (op <| φ ·) = bᵀ.map (op <| φ ·) * aᵀ.map (op <| φ ·) := by ext; simp [mul_apply]
  have act (x) : f (Mx.lin (p.map h.int) x) = f x ᵥ* (Mx.val p)ᵀ.map (op <| φ ·) := by ext; simp [f, mulVec, vecMul, dotProduct, Mx.val]
  rw [level, show whole _ = (Mx.img (p.map h.int)).map f from le_antisymm ?_ ?_, ← Mx.Len_push _ h.depth_int h.pos]
  · trans Len ((Mx.img (p.map h.int)).map (Mx.lin (diagonal (A.indicator 1)))) (mulϖ (q * t) ⊤)
    · rw [Len.map_left, Len.map_left]; congr 1; ext x; simp only [Submodule.mem_comap, mem_mulϖ_top_pi]
      exact forall_congr' fun i => by by_cases m : i ∈ A <;> simp [m, f, mulVec_diagonal]
    rw [show Submodule.map _ _ = Mx.push h.int (Mx.img (diagonal (A.indicator 1) * p)) by
      erw [Mx.push_img, ← LinearMap.range_comp]; congr 1; refine LinearMap.ext fun x => (mulVec_mulVec ..).trans (congrArg (· *ᵥ x) ?_); ext; simp [Set.indicator, apply_ite h.int], ← Mx.push_top h.int]
    exact (Len.anti_right (Mx.push_mulϖ_le _ h.depth_int h.pos)).antisymm ((Len.triangle _ (mulϖ (q * t) (Mx.push h.int ⊤)) _).trans (by rw [Mx.Len_mulϖ_push _ h.depth_int h.pos, add_zero]))
  · exact fun x ⟨⟨y, e⟩, m⟩ => ⟨_, ⟨fun i => .mk _ (m i trivial), rfl⟩, (act _).trans (show x ᵥ* _ = x by simp only [← e, vecMulLinear_apply, vecMul_vecMul, ← mul, left])⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨⟨_, (vecMul_vecMul ..).trans (by rw [act, ← right, mul])⟩, fun i _ => (Mx.lin _ x i).2⟩

theorem eventually_near {X : ℕ → Matrix ι ι Eᵐᵒᵖ} (p : 0 < ε) (h : ∀ p q, Tendsto (fun n => rks (-ε) (X n p q).unop) atTop (𝓝 0)) : ∀ᶠ n in atTop, Near ε (X n) := by
  filter_upwards [(tendsto_finsetSum .univ fun p _ => tendsto_finsetSum .univ fun q _ => h p q).eventually_le_const (u := ε) (by simpa)] with n l
  choose Y le _ e using fun p q => QuaternionForms.exists_le_v_rank (-ε) (X n p q).unop
  exact ⟨of fun p q => op (Y p q), le, (GaussianCohomology.mrank_le_sum _).trans (by simpa only [← e] using! l)⟩

variable [Ground] [Plain] [Current.Divisible τ] {v : L.Place} {o : Over none v} (𝔏 : Local o E) (h : General o) {z : Z} {q : ℕ+}

def Local.emb (z : Z) : F →+* Eᵐᵒᵖ := (𝔏.hom.comp h.incl).comp (actOp z : F →+* F)

theorem Local.le_v_iff (fix : Fixes z v) (mod : modulus z = q) {y} : (q * s : ℝ) ≤ QuaternionForms.v (𝔏.emb h z y).unop ↔ ∀ t < s, depth o t (toOps y) ≤ 0 := by
  have m : Kbar.HasMap (toMap (toOps y)) := show Kbar _ from graph_toOps y ▸ graphIn_mem y
  have k := h.measures.multiplies fix ⟨q, by simpa⟩ m
  rw [mod, show (act z).onMap _ = toMap (toOps (actOp z y)) from GaussianFoundations.Lin.Map.graph_injective (by rw [GaussianFoundations.PHom.graph_onMap _ m]; simp [graphIn_actOp])] at k
  have p : (0 : ℝ) < q := by simp
  have low (s) : depth o s (toOps (actOp z y)) ≤ rks s (𝔏.emb h z y).unop := 𝔏.le (h.incl (actOp z y)) s
  have high {s t} : s < t → rks s (𝔏.emb h z y).unop ≤ depth o t (toOps (actOp z y)) := 𝔏.ge (h.incl (actOp z y))
  simp only [depth] at low high ⊢; generalize (𝔏.emb h z y).unop = x, toMap (toOps (actOp z y)) = a at *
  refine ⟨fun e t l => (exists_between l).elim fun r l => (k l.1).1.trans ((low _).trans (QuaternionForms.rks_eq_zero_of_le e (by gcongr; exact l.2)).le), fun e => QuaternionForms.le_v_iff_rks.2 fun r l => ?_⟩
  obtain ⟨a, x, l⟩ := exists_between ((div_lt_iff₀' p).2 l)
  obtain ⟨b, y, l⟩ := exists_between l
  exact ((high ((div_lt_iff₀' p).1 x)).trans ((k y).2.trans (e b l))).antisymm (QuaternionForms.rks_nonneg ..)

theorem Local.exists_scale (l : s < t) (e : Site ↪ Site) : ∃ y, ∀ {z} {q : ℕ+}, Fixes z v → modulus z = q → Within (q * s) (q * t) (𝔏.emb h z (RamanujanBound.copyAlong e y)).unop := by
  obtain ⟨u, m, a, b⟩ := h.measures.hasScale l
  have ex {u : L.Map Unit Unit} (m : Kbar.HasMap u) : ∃ y, toMap (toOps y) = u :=
    let ⟨y, e⟩ := (range_graph_iff Kbar.incl (y := GaussianCohomology.Mirror.of.symm (toMap.symm u))).1 (by simpa [← graph_toMap] using! m)
    ⟨GaussianCohomology.Mirror.of y, GaussianFoundations.Lin.Map.graph_injective ((graph_toOps _).trans ((graph_ofFEmb ..).symm.trans (by simp [e, ← graph_toMap])))⟩
  obtain ⟨⟨x, p⟩, y, q⟩ := And.intro (ex m) (ex (inv_mem m))
  let w : Fˣ := ⟨x, y, toOps.injective (toMap.injective (by simp [p, q])), toOps.injective (toMap.injective (by simp [p, q]))⟩
  have copy (s y) : depth o s (toOps (RamanujanBound.copyAlong e y)) = depth o s (toOps y) := by
    obtain ⟨T, c, l⟩ := exists_lies y
    obtain ⟨g, k⟩ := Site.exists_extend c e.injective.injOn
    rw [RamanujanBound.copyAlong_eq l k]; exact (congrArg _ (toOps.map_smul' ..)).trans (depth_smul ..)
  refine ⟨x, fun {z _} fix mod => ?_⟩
  let W := (Units.opEquiv ((w.map (RamanujanBound.copyAlong (R := F) e)).map (𝔏.emb h z).1)).unop
  exact ⟨W.isUnit, (𝔏.le_v_iff h fix mod).2 fun r l => (copy ..).trans_le ((depth_mono o _ l.le).trans (by rwa [depth, p])), le_of_le_of_eq
    (mul_neg (α := ℝ) .. ▸ (𝔏.le_v_iff h fix mod).2 fun r l => (copy _ y).trans_le ((depth_mono o _ l.le).trans (by rwa [depth, q]))) (congrArg _ (Ring.inverse_unit W).symm)⟩

theorem exists_mirror : ∃ (K : Type) (_ : QuaternionForms.CField K) (e : K ≃+* Fᵐᵒᵖ), (∀ (g : GaussianFoundations.Laurent.Sym) a, (e (g • a)).unop = g • (e a).unop) ∧ (∀ a, ‖(e a).unop‖ = ‖a‖) ∧
    ∀ c ∈ QuaternionForms.consts K, GaussianFoundations.Neutral (graphIn (e c).unop) := by
  let K := QuaternionForms.Global.ops Kbar constants_le
  let ψ := OpHom.ofFEmb Kbar.incl
  choose f eq using fun a => show ∃ y, ψ y = K.incl a from (range_graph_iff Kbar.incl).1 (by simpa using show Kbar _ from K.incl_mem a)
  have onto : f.Surjective := fun y => (K.exists_incl (a := ψ y) (by simpa [K, ψ] using Kbar.incl_mem _)).imp fun a e => ψ.injective ((eq a).trans e)
  refine ⟨K.Field, _, ⟨(Equiv.ofBijective f ⟨fun a b e => K.incl.injective (by rw [← eq, e, eq]), onto⟩).trans ((GaussianCohomology.Mirror.of : _ ≃+ F).toEquiv.trans opEquiv),
    fun a b => congrArg (op <| GaussianCohomology.Mirror.of ·) (ψ.injective (a₂ := f a * f b) (by simp [eq])), fun a b => congrArg (op <| GaussianCohomology.Mirror.of ·) (ψ.injective (a₂ := f a + f b) (by simp [eq]))⟩,
    fun g a => congrArg GaussianCohomology.Mirror.of (ψ.injective (a₂ := g • f a) (by simp [eq])), fun a => (ψ.rank_map (f a)).symm.trans (by rw [eq, K.incl.rank_map]), fun c m => ?_⟩
  have := K.incl_mem_consts.2 m; rw [← eq] at this; change GaussianFoundations.Neutral (OpHom.ofFEmb _ _).graph at this; rwa [graph_ofFEmb] at this

theorem Local.exists_level (y : Matrix ι ι F) (A t) : ∃ c, ∀ {z} {q : ℕ+}, Fixes z v → modulus z = q → level (im (y.map (𝔏.emb h z))) A (q * t) = q * c := by
  obtain ⟨K, _, e, smul, norm, const⟩ := exists_mirror
  have move (z) (g : GaussianFoundations.Laurent.Sym) (y) : g • (𝔏.emb h z y).unop = (𝔏.emb h z (g • y)).unop :=
    𝔏.smul (x := h.incl (actOp z y)) (y := h.incl (actOp z (g • y))) ((congrArg toOps ((actOp z).map_smul' ..)).trans (toOps.map_smul' ..)).symm
  obtain ⟨Φ, eq⟩ : ∃ Φ : Z → K →ₒ E, ∀ z a, Φ z a = (𝔏.emb h z (e a).unop).unop :=
    ⟨fun z => ⟨((RingEquiv.opOp E).symm.toRingHom.comp (𝔏.emb h z).op).comp e, fun g a => by simp [smul, move], fun a => (GaussianCohomology.Neumann.norm_map (𝔏.emb h z) _).trans (norm a)⟩, fun _ _ => rfl⟩
  have fix : Fixes 1 v := fun _ _ _ m => by rw [act_one m]
  have one : modulus 1 = (1 : ℕ+) := by simp
  have base {s y} := 𝔏.le_v_iff h (s := s) fix one (y := y)
  simp only [PNat.one_coe, Nat.cast_one, one_mul] at base
  have valued := QuaternionForms.ValuedSub.isValuation (Φ 1) (fun c m => eq .. ▸ (base (s := 0)).2 fun _ l => (depth_mono o _ l.le).trans
      (depth_neutral o (GaussianFoundations.Lin.Map.mor_zero_iff.2 (show GaussianFoundations.Neutral _ by rw [graph_toOps]; exact const c m))))
    fun ε p => have ⟨y, w⟩ := 𝔏.exists_scale h (show ε / 3 < ε / 2 by linarith) (.refl _)
      ⟨e.symm (op (RamanujanBound.copyAlong (.refl _) y)), ε / 3, ε / 2, by linarith, by linarith, by simpa [eq] using w fix one⟩
  let : VField K := { v a := QuaternionForms.v (Φ 1 a), isValuation := valued }
  refine (level_scales (E := E) (yᵀ.map (e.symm <| op ·)) A t).imp fun c H z q fix mod => ?_
  have k {s y} := (𝔏.le_v_iff h (s := s) fix mod (y := y)).trans base.symm
  have p : (0 : ℝ) < q := by simp
  convert H (φ := Φ z) ⟨p, fun a => le_antisymm (QuaternionForms.Special.Place.le_of_reals fun s l => ?_) (QuaternionForms.Special.Place.le_of_reals fun s l => ?_)⟩
  · ext; simp [eq]
  · simp
  all_goals rw [← mul_div_cancel₀ s p.ne'] at l ⊢; simp only [show QuaternionForms.v a = QuaternionForms.v (Φ 1 a) from rfl, eq] at l ⊢
  exacts [mul_le_mul_of_nonneg_left (k.1 l.le) (EReal.coe_nonneg.2 p.le), k.2 (lt_of_mul_lt_mul_left l (EReal.coe_nonneg.2 p.le)).le]

def twist {A : Type} [Ring A] (ρ : Action A (Adm (τ := τ))) (σ : Qbar →+* Qbar) : Action A (Adm (τ := τ)) :=
  ρ.hom.comp ((Arakelov.Legs.mapRing fun _ => σ).restrict _ _ fun _ h => Arakelov.Legs.map_mem h _ fun h => admissible_iff_adm.1 ((admissible_iff_adm.2 h).map σ))

theorem commute_twist (ρ : Realisation τ germs Eᵐᵒᵖ) (σ m y) : (twist ρ.legs σ).op m * ρ.coef y = ρ.coef y * (twist ρ.legs σ).op m := by
  by_cases k : m ∈ Arakelov.Legs.sized Adm; swap; simp [Action.op, k]
  rw [Action.op_eq _ k]; exact ρ.legs.op_eq _ ▸ ρ.commute _ y

theorem mat_map {B : Type} [CommRing B] (σ : Qbar →+* B) {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l) (P : Place Λ V) (Q : Place Λ W) (f : ∀ i, Matrix _ _ Qbar) (p q) :
    Place.mat l P Q (f · |>.map σ) p q = Arakelov.Legs.mapRing (fun _ => σ) (Place.mat l P Q f p q) := by
  rw [Current.mat_eq, Current.mat_eq, Arakelov.Legs.mapRing_eq, map_ofMatrix]; congr 1; ext; simp [mul_apply, Current.select, apply_ite σ]

theorem twist_mat {A : Type} [Ring A] (ρ : Action A (Adm (τ := τ))) (σ) {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l) (P : Place Λ V) (Q : Place Λ W) {f} (h : Entries Adm f) :
    (twist ρ σ).mat l P Q f = ρ.mat l P Q (f · |>.map σ) := Matrix.ext fun p q =>
  (Action.op_eq _ (Place.mat_mem P Q h ..)).trans ((ρ.op_eq _).symm.trans (congrArg ρ.op (mat_map ..).symm))

theorem size_value (𝔓 : Current.Infinite τ germs E) (φ l) (ι : Link τ U b) (Y) : size (value 𝔓 φ l (ι.place Λ ν) Y) = Transfer.share (card Λ) Y := by
  have m := moderate_proj φ Y
  have n : Entries Current.Moderate fun i => (1 - proj φ (Y i)).map φ := by simpa [Matrix.map_sub] using (Entries.one RingClosed.one).sub m
  have a := mrank_map_le (𝔓 := 𝔓) (l := l) (P := ι.place Λ ν) (Q := ι.place Λ ν) m; have c := mrank_map_le (𝔓 := 𝔓) (l := l) (P := ι.place Λ ν) (Q := ι.place Λ ν) n
  simp only [im_proj] at a
  refine a.antisymm (le_of_add_le_add_right (le_trans ?_ ((GaussianCohomology.mrank_add_le ..).trans (add_le_add_right c _))))
  rw [← 𝔓.mat_add m n, show 𝔓.mat l _ _ _ = 1 by
    simpa [Matrix.map_sub, Action.mat, Eigen.place_one] using (𝔓.real_mat (l := l) (P := ι.place Λ ν) (Q := ι.place Λ ν) (.one (Adm.const 1))).symm]
  refine le_of_tendsto' ((Transfer.tendsto_share (ι.place Λ ν) _).add (Transfer.tendsto_share (ι.place Λ ν) _)) fun i => ?_
  have := τ.N_pos i
  grw [← add_div, Transfer.dim, Transfer.dim, Submodule.finrank_mono (show Y i ≤ (1 - proj φ (Y i)).vecMulLinear.ker from fun _ m => by simp [vecMul_sub, vecMul_proj φ m]), add_comm,
    ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker, div_le_iff₀ (by positivity)]
  simp [ι.eq, mul_pow, mul_assoc]

theorem eq_of_size {Y Z : Submodule Eᵐᵒᵖ (ι → Eᵐᵒᵖ)} (g : Y.FG) (l : Y ≤ Z) (e : size Y = size Z) : Y = Z :=
  l.antisymm (saturated_rows g (X := Z.restrictScalars _) (by simp [rk_sub, l, e]))

theorem gap_value (𝔓 : Current.Infinite τ germs E) (φ l) (ι : Link τ U b) (Y Z) :
    gap size (value 𝔓 φ l (ι.place Λ ν) Y) (value 𝔓 φ l (ι.place Λ ν) Z) ≤ gap (Transfer.share (card Λ)) Y Z := by
  simp only [gap, ← size_value 𝔓 φ l]
  grw [sizes.mono (sup_le (value_mono (Z := Y ⊔ Z) (by simp)) (value_mono (by simp)))]

set_option maxHeartbeats 400000 in
theorem value_term {𝔓 : Current.Infinite τ germs E} {σ l} {ι : Link τ U b} (h : Transfer.Generic (twist 𝔓.real.legs σ) l (ι.place Λ ν) fun s _ => letter _ s) (t) :
    value 𝔓 ((algebraMap Qbar ℂ).comp σ) l (ι.place Λ ν) (fun _ => Transfer.value t _) = t.eval fun s => ((twist 𝔓.real.legs σ).mat l (ι.place Λ ν) (ι.place Λ ν) fun _ => letter _ s).vecMulLinear := by
  have mat (s) := (twist_mat 𝔓.real.legs σ l (ι.place Λ ν) (ι.place Λ ν) (h.adm s)).trans (𝔓.real_mat (Eigen.entries_map (h.adm s) _))
  have e (t) := (size_value 𝔓 ((algebraMap Qbar ℂ).comp σ) l ι fun _ => Transfer.value t _).trans (h.size_eq (.term t)).symm
  have eq {Y Z} := eq_of_size (E := E) (ι := ν × (Λ → Fin b)) (Y := Y) (Z := Z)
  induction t with
  | top => exact eq (Submodule.fg_range _) le_top (e _)
  | bot => exact (eq Submodule.fg_bot bot_le (e .bot).symm).symm
  | sup s t a c =>
    refine (eq ?_ ?_ (e _).symm).symm <;> rw [GaussianVarieties.Transfer.Term.eval, ← a, ← c]
    exacts [(Submodule.fg_range _).sup (Submodule.fg_range _), sup_le (value_mono (.of_forall fun _ => le_sup_left)) (value_mono (.of_forall fun _ => le_sup_right))]
  | inf s t a c => exact eq (Submodule.fg_range _) (le_inf (a ▸ value_mono (.of_forall fun _ => inf_le_left)) (c ▸ value_mono (.of_forall fun _ => inf_le_right))) (e _)
  | ker s =>
    refine eq (Submodule.fg_range _) (fun x m => ?_) (e _)
    have := value_congr (𝔓 := 𝔓) (l := l) (P := ι.place Λ ν) (Q := ι.place Λ ν) (Y := fun _ => Transfer.value (.ker s) _) (moderate_map (h.adm s) σ) (moderate_map (A := 0) .zero σ) (.of_forall fun _ _ z => (LinearMap.mem_ker.1 z).trans (by simp)) x m
    rw [GaussianVarieties.Transfer.Term.eval, mat]; refine this.trans ?_
    simp [by simpa using 𝔓.mat_add (l := l) (P := ι.place Λ ν) (Q := ι.place Λ ν) .zero .zero]
  | range s =>
    refine (eq (Submodule.fg_range _) ?_ (e (.range s)).symm).symm
    have := range_le_value 𝔓 l (ι.place Λ ν) (ι.place Λ ν) (moderate_map (h.adm s) σ)
    simpa only [mat, Matrix.map_map, RingHom.coe_comp, Transfer.value, GaussianVarieties.Transfer.Term.eval] using this

theorem mat_letter {A : Type} [Ring A] (ρ : Action A (Adm (τ := τ))) (σ : Qbar →+* Qbar) (l) (ι : Link τ U b) (s : Transfer.Letter Qbar ν Λ) (u w) :
    (ρ.mat l (ι.place Λ ν) (ι.place Λ ν) fun _ => (letter _ s).map σ).submatrix (fun p : Unit × _ => (u, p.2)) (fun p : Unit × _ => (w, p.2)) =
      (s u w).elim (fun m : Λ × Qbar × ℝ => ρ.mat l (ι.place Λ Unit) (ι.place Λ Unit) fun i => slot m.1 (of fun p q => rest (σ m.2.1) ⌈max m.2.2 0 * U.w (ι i)⌉₊ p.1 q.1)) fun c => scalar _ (ρ.op (.const fun _ => σ c)) := by
  trans ρ.mat l (ι.place Λ Unit) (ι.place Λ Unit) fun i => of fun p q => σ ((s u w).elim (Line.jet _) (· • 1) p.2 q.2)
  · ext; simp only [Action.mat, submatrix_apply, map_apply, Transfer.mat_exact (ι.place Λ ν) ι.equiv (by simp), Transfer.mat_exact (ι.place Λ Unit) ι.equiv (by simp)]; rfl
  obtain m | c := s u w
  · refine congrArg _ (funext fun i => Matrix.ext fun p q => ?_)
    simp [slot_apply, Eigen.jet_apply, max_mul_of_nonneg, Nat.ceil_mono.map_max, apply_ite σ, Line.rem, rest, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ ((Polynomial.monic_X_sub_C _).pow _)]
  ext p q; simp only [Action.mat, map_apply, Transfer.mat_exact (ι.place Λ Unit) ι.equiv (by simp), Sum.elim_inr, scalar_apply, diagonal_apply]
  have e (i x y) : (ι.equiv (L := Λ) (ν := Unit) i x).2 = (ι.equiv (ν := Unit) i y).2 ↔ x = y := .trans (by simp only [Prod.ext_iff, true_and]) (ι.equiv i).injective.eq_iff
  split_ifs with k
  · exact congrArg _ (.trans (congrArg _ (by ext; simp [one_apply, e, k, apply_ite σ])) ((Arakelov.Legs.ofMatrix_smul (f := 1) l fun _ => σ c).trans (by simp)))
  · exact .trans (congrArg _ (.trans (congrArg _ (by ext; simp [e, k])) (map_zero _))) (by simp)

theorem ratio_ceil (ι : Link τ U b) (t : ℝ) : Tendsto (fun i => (⌈max t 0 * U.w (ι i)⌉₊ / U.w (ι i) : ℝ)) τ.𝒰 (𝓝 (max t 0)) :=
  (tendsto_nat_ceil_mul_div_atTop le_sup_right).comp (U.big.comp ι.tendsto)

set_option maxHeartbeats 800000 in
theorem Local.generic (σ l) (ι : Link τ U b) : Transfer.Generic (twist (𝔏.real h).legs σ) l (ι.place Λ ν) fun s _ => letter _ s := by
  have one : (twist (𝔏.real h).legs σ).mat l (ι.place Λ ν) (ι.place Λ ν) (fun _ => 1) = 1 := by simp [Action.mat, Eigen.place_one]
  have adm := (ι.generic (ν := ν) (𝔏.real h) l).adm
  refine ⟨fun P Q _ k => ?_, one, adm, fun {α β} _ _ A => ?_⟩
  · rw [twist_mat _ _ _ _ _ k]
    exact ((ι.generic (ν := ν) (𝔏.real h) l).noGain P Q (Eigen.entries_map k σ)).trans (tendsto_nhds_unique (Transfer.tendsto_share Q _)
      ((Transfer.tendsto_share Q _).congr fun _ => by simp only [Transfer.dim, ← GaussianVarieties.Transfer.rank_rows, GaussianVarieties.Transfer.rank_map])).le
  classical
  obtain ⟨𝒬, coef, rests, loss⟩ := h.exists_ring 𝔏 l ι
  have mem (s u w) : (((legs o).shift evens).mat l (ι.place Λ ν) (ι.place Λ ν) fun _ => (letter _ s).map σ).submatrix (fun p : Unit × _ => (u, p.2)) (fun p : Unit × _ => (w, p.2)) ∈ 𝒬 := by
    rw [mat_letter]; obtain m | c := s u w
    · rw [Sum.elim_inl]; exact rests m.1 (σ m.2.1) (ratio_ceil ι m.2.2)
    · rw [Sum.elim_inr, h.scalars]; exact coef _
  let π : Matrix ν ν 𝒬 →+* Matrix (ν × (Λ → Fin b)) _ (tight o) := (compRingEquiv ..).toRingHom.comp ((reindexRingEquiv _ (.punitProd _)).toRingHom.comp 𝒬.subtype).mapMatrix
  let B := GaussianVarieties.Transfer.subst (fun s => of fun u w => (⟨_, mem s u w⟩ : 𝒬)) A
  have eq {N : Type} [Ring N] [Norm N] [GaussianCohomology.Neumann N] (φ : tight o →+* N) :
      Transfer.frank (fun s => (twist (((legs o).shift evens).map φ) σ).mat l (ι.place Λ ν) (ι.place Λ ν) fun _ => letter _ s) A = mrank ((comp _ _ _ _ _ ((comp _ _ _ _ _ B).map (·.1))).map φ) := by
    let e (α) : α × ν × (Λ → Fin b) ≃ (α × ν) × Unit × (Λ → Fin b) := (Equiv.prodAssoc ..).symm.trans (.prodCongr (.refl _) (Equiv.punitProd _).symm)
    rw [← GaussianCohomology.mrank_submatrix _ (e α) (e β), Transfer.frank]; congr 1; ext p q : 1
    change _ = φ.mapMatrix (π (B p.1 q.1)) p.2 q.2
    simp only [B, GaussianVarieties.Transfer.subst, comp_apply, map_apply]; obtain s | n := A p.1 q.1
    · rw [Sum.elim_inl, twist_mat _ _ _ _ _ (adm s)]; exact Action.op_map ..
    · simp only [Sum.elim_inr, map_intCast]
  erw [eq 𝔏.hom, ← sub_eq_zero.1 (loss _ fun _ _ => Subtype.prop _), ← eq]
  have same (s : Transfer.Letter Qbar ν Λ) : ((twist (((legs o).shift evens).map (tight o).subtype) σ).mat l (ι.place Λ ν) (ι.place Λ ν) fun _ => letter _ s) =
      (Eigen.twist σ).mat (l.trans evens) (ι.place Λ ν) (ι.place Λ ν) fun _ => letter _ s := by
    rw [twist_mat _ _ _ _ _ (adm s), Eigen.twist_mat _ _ _ _ (adm s), ← Action.mat_shift _ _ _ (Eigen.entries_map (adm s) σ)]; rfl
  have map {G G' B : Type} [Ring B] (x : G' → B) (f : G → G') (A : GaussianVarieties.Transfer.Formula G α β) : GaussianVarieties.Transfer.subst x (A.map (.map f id)) = GaussianVarieties.Transfer.subst (x <| f ·) A :=
    Matrix.ext fun p q => by simp only [GaussianVarieties.Transfer.subst, map_apply]; cases A p q <;> rfl
  simpa only [Transfer.frank, map, same] using (Eigen.generic σ (l.trans evens) ι).rank (A.map (.map (fun s => ⟨_, adm s⟩) id))

set_option maxHeartbeats 800000 in
theorem Local.exists_placeSymmetryFamily {𝔓 : Current.Infinite τ germs E} (real : 𝔓.real = 𝔏.real h) {z : J → Z} {q : J → ℕ+} (fix : ∀ j, Fixes (z j) v) (mod : ∀ j, modulus (z j) = q j) :
    ∃ 𝕊 : PlaceSymmetryFamily 𝔓 J, 𝕊.q = q ∧ 𝕊.gal = (gal <| z ·) ∧ 𝕊.act = fun j => (actOp (z j)).toOpHom := by
  have coef (j y) : 𝔓.real.coef (actOp (z j) y) = 𝔏.emb h (z j) (RamanujanBound.copyAlong odds y) := real ▸ congrArg (𝔏.hom <| h.incl ·) (LegsAndSites.map_copy (actOp (z j)).toOpHom ..).symm
  refine ⟨⟨q, (gal <| z ·), fun j => (actOp (z j)).toOpHom, fun _ _ => by rw [germs_const]; exact Eigen.actOp_const .., (𝔏.emb h <| z ·), fun y A t => (𝔏.exists_level h y A t).imp fun _ k j => k (fix j) (mod j), fun l e => ?_,
    fun ν _ _ _ Λ _ _ l U β ι _ => ?_⟩, rfl, rfl, rfl⟩
  · obtain ⟨y, k⟩ := 𝔏.exists_scale h l (e.trans odds)
    exact ⟨_, RamanujanBound.lies_copyAlong e y, fun j => by erw [coef, Integral.copy_copy]; exact k (fix j) (mod j)⟩
  obtain ⟨X, still, mem⟩ := h.exists_base (l.trans evens) (uncountable evens) (by simp) β mod
  let Y (n j) := (X j).map ((reindexRingEquiv Eᵐᵒᵖ (.punitProd (Λ → Fin (β * q j)) : Unit × _ ≃ _)).toRingHom.comp (𝔏.hom.comp ((term o n).codRestrict (tight o) (·.2.1 n))).mapMatrix).1
  let r (n j) := ((MulSemiringAction.toRingHom _ (Matrix _ _ Eᵐᵒᵖ) (ConjAct.toConjAct (Y n j))).comp (scalar (Λ → Fin (β * q j)))).comp (𝔏.emb h (z j))
  have close (n j y) (x : tight o) (p q) : ‖𝔏.hom x - r n j y p q‖ ≤ ‖x.1 - rep o (X j) n (toOps (actOp (z j) y)) ((), p) ((), q)‖ := by
    let t := (term o n).codRestrict (tight o) (·.2.1 n)
    simpa [-coe_units_inv, r, Y, ConjAct.units_smul_def, rep_eq, mul_apply, diagonal_apply, Fintype.sum_prod_type] using!
      𝔏.norm_le (x - ∑ k, t ((X j).1 ((), p) ((), k)) * h.incl (actOp (z j) y) * t ((X j)⁻¹.1 ((), k) ((), q)))
  have scalars (y) : (fun j => scalar _ (𝔓.real.coef (actOp (z j) y))) ∈ ops (atTop.map r) := by
    refine fun ε p => eventually_map.2 (.of_forall fun n => ⟨RamanujanBound.copyAlong odds y, fun j => ?_⟩)
    have move : actOp (z j) (RamanujanBound.copyAlong odds y) = RamanujanBound.copyAlong odds (actOp (z j) y) := LegsAndSites.map_copy (actOp (z j)).toOpHom ..
    have fixed := still j n (toOps (RamanujanBound.copyAlong odds (actOp (z j) y))) (h.lies_odd _)
    refine (GaussianCohomology.mrank_le_sum _).trans (p.le.trans' (Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun c _ => ?_))
    have := close n j (RamanujanBound.copyAlong odds y) (scalar _ (h.incl (actOp (z j) (RamanujanBound.copyAlong odds y))) a c) a c
    rw [← move] at fixed; rw [fixed] at this; rw [Matrix.sub_apply]; simp only [coef, scalar_apply, diagonal_apply, Prod.mk.injEq, true_and] at this ⊢
    generalize r n j _ a c = x at this
    split_ifs at this ⊢
    · exact this.trans (norm_le_zero_iff.2 (sub_self _))
    · simpa only [map_zero, ZeroMemClass.coe_zero, sub_self, norm_zero] using this
  have blocks {x : ∀ j, Matrix (ν × (Λ → Fin (β * q j))) _ Eᵐᵒᵖ} (m : ∀ u w, (x · |>.submatrix (u, ·) (w, ·)) ∈ ops (atTop.map r)) : x ∈ ops ((atTop.map r).map (lift ν)) := fun _ p =>
    (Maps.near (f := (x · |>.vecMulLinear)) ⟨of fun u w => ⟨_, m u w⟩, fun _ => rfl⟩ p).mono fun _ => .imp fun _ h j => (Eigen.lrank_sub ..).ge.trans (h j)
  refine ⟨⟨(atTop.map r).map (lift ν), inferInstance, fun ε p => eventually_all.2 fun j => ?_⟩, fun y => blocks fun u w => ?_, fun Z rat => .limit fun ε pos => ?_⟩
  · have k (x : Matrix (Unit × (Λ → Fin (β * q j))) _ (vanishingPoleSequences o)) := eventually_near (X := fun n => (1 : Matrix ν ν _) ⊗ₖ of fun a c => 𝔏.hom ⟨_, (x ((), a) ((), c)).2.1 n⟩) p fun a c =>
      squeeze_zero (by simp) (fun n => by
        have := 𝔏.ge (s := -ε) (t := -ε / 2) ⟨_, (x ((), a.2) ((), c.2)).2.1 n⟩ (by linarith)
        rw [kroneckerMap_apply, one_apply]; split_ifs; exacts [by rw [one_mul]; exact this, by simpa using depth_nonneg ..]) ((x ((), a.2) ((), c.2)).2.2 (-ε / 2) (by linarith))
    refine ((k (X j).1).and (k (X j)⁻¹.1)).mono fun n k => ⟨⟨1 ⊗ₖ (Y n j).1, 1 ⊗ₖ (Y n j)⁻¹.1, by simp [-coe_units_inv, one_kronecker_mul], by simp [-coe_units_inv, one_kronecker_mul]⟩, k.1, k.2, fun y => ?_⟩
    ext a c; simpa [lift, mul_apply, Fintype.sum_prod_type, one_apply, diagonal_apply] using congrFun₂ (show r n j (y a.1 c.1) * (Y n j).1 = _ from Units.inv_mul_cancel_right ..) a.2 c.2
  · by_cases e : u = w; convert scalars y; swap; convert zero_mem (ops (atTop.map r))
    all_goals ext; simp [diagonal_apply, e]
  have gen (j) := real ▸ 𝔏.generic h (ν := ν) (gal (z j)) l (ι j)
  have letters (s : Transfer.Letter Qbar ν Λ) (small : ∀ a b c, s a b = .inr c → U.free ∨ c = 0 ∨ c = 1) :
      (fun j => (twist 𝔓.real.legs (gal (z j))).mat l ((ι j).place Λ ν) ((ι j).place Λ ν) fun _ => letter _ s) ∈ ops ((atTop.map r).map (lift ν)) := blocks fun u w => by
    have e (j) := congrArg (submatrix · ((), ·) ((), ·)) (mat_letter 𝔓.real.legs (gal (z j)) l (ι j) s u w)
    simp only [submatrix_submatrix, Function.comp_def] at e; simp only [twist_mat _ _ _ _ _ ((gen _).adm s), e]
    rcases eq : s u w with m | c; swap
    · convert scalars (algebraMap _ _ c) using 2 with j
      ext; obtain rfl | rfl := (small _ _ _ eq).resolve_left ‹_› <;> simp [𝔓.real.scalars, diagonal_apply, one_apply]
    intro ε pos
    obtain ⟨δ, p, small⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => GaussianVarieties.Transfer.Setup.small pos (card (Λ → Fin (β * q j)) * card (Λ → Fin (β * q j))))).exists
    refine (eventually_map.1 (mem ι m.1 m.2.1 (fun j => ratio_ceil (ι j) m.2.2) δ p)).mono fun n => .imp fun y k j => ?_
    grw [GaussianCohomology.mrank_le_sum, Finset.sum_le_sum fun a _ => Finset.sum_le_sum (g := fun _ => δ) fun c _ => le_trans ?_ ((GaussianCohomology.norm_le_mrank _ ((), a) ((), c)).trans (k j)), ← small j]
    · simp [mul_assoc]
    rw [real]; simp only [Matrix.sub_apply, submatrix_apply, Sum.elim_inl]; rw [show ∀ f, (𝔏.real h).legs.mat l _ _ f = (((legs o).shift evens).mat l ((ι j).place Λ Unit) ((ι j).place Λ Unit) f).map 𝔏.hom from
      fun _ => Matrix.ext fun _ _ => Action.op_map _ _, map_apply]
    exact (close ..).trans (congrArg (‖· - _‖) ((Action.op_map ((legs o).shift evens) (tight o).subtype).symm.trans
      (congrFun₂ (Action.mat_shift _ _ _ (adm_slot (adm_rest _ (ι j).short) _) ..) _ _))).le
  obtain ⟨δ, p, small⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun j => GaussianVarieties.Transfer.Setup.small pos ((β * q j : ℕ) ^ card Λ * card ν))).exists
  obtain ⟨t, allowed, near⟩ := rat δ p
  have : IsSub ((atTop.map r).map (lift ν)) fun j => t.eval fun s => ((twist 𝔓.real.legs (gal (z j))).mat l ((ι j).place Λ ν) ((ι j).place Λ ν) fun _ => letter _ s).vecMulLinear := by
    clear near
    induction t with
    | top => exact .top
    | bot => exact .bot
    | ker s => exact .term (fun _ => letters s allowed) (.ker ())
    | range s => exact .term (fun _ => letters s allowed) (.range ())
    | sup _ _ a b => exact (a allowed.1).sup (b allowed.2)
    | inf _ _ a b => exact (a allowed.1).inf (b allowed.2)
  refine ⟨_, this, fun j => ?_⟩
  rw [← value_term (gen j)]
  grw [gap_value, (ι j).gap_le (ε := card ν * δ) (near.mono fun _ l => l.trans_eq (by simp [Transfer.dim]; ring))]; linarith [small j]

end Arakelov.Arch
