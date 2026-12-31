import Gln.GaussianModel.Arakelov.Transfer.Branches

set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Transfer
open Topology GaussianVarieties
open MvPolynomial hiding funext funext_iff
open Filter hiding map
open Function hiding eval graph
open GaussianVarieties.Transfer (box mem_box box_mono cube poly Term remOn)
open Fintype (card)
open scoped Polynomial Matrix
variable {k σ ν L : Type} [Field k] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L] [DecidableEq L] {n w : ℕ} {U : Ruler}

variable (k ν L) in
abbrev Letter := Matrix ν ν (L × k × ℝ ⊕ k)

def letter (w : ℕ) (s : Letter k ν L) : Matrix (ν × (L → Fin w)) (ν × (L → Fin w)) k := .comp _ _ _ _ _ (s.map (Sum.elim (Line.jet _) (· • 1)))
def value (t : Term (Letter k ν L)) (w : ℕ) : Submodule k (ν × (L → Fin w) → k) := t.eval fun s => (letter w s).vecMulLinear

def Allowed (free : Prop) : Term (Letter k ν L) → Prop
  | .top | .bot => True
  | .ker s | .range s => ∀ a b c, s a b = .inr c → free ∨ c = 0 ∨ c = 1
  | .sup s t | .inf s t => Allowed free s ∧ Allowed free t

variable (k ν L U) in
def pascal : Closed U.l fun i => (⊤ : Submodule k (ν × (L → Fin (U.w i)) → k)) where
  Mem Y := ∀ ε > 0, ∃ t, Allowed U.free t ∧ ∀ᶠ i in U.l, gap dim (Y i) (value t _) ≤ ε * dim (⊤ : Submodule k (ν × (L → Fin (U.w i)) → k))
  finite _ := inferInstance
  le _ _ := le_top
  top _ p := ⟨.top, trivial, .of_forall fun _ => gap_self.trans_le (mul_nonneg p.le dim_nonneg)⟩
  bot _ p := ⟨.bot, trivial, .of_forall fun _ => gap_self.trans_le (mul_nonneg p.le dim_nonneg)⟩
  sup x y ε p := have ⟨s, a, x⟩ := x _ (half_pos p); have ⟨t, b, y⟩ := y _ (half_pos p)
    ⟨s.sup t, ⟨a, b⟩, (x.and y).mono fun _ h => (dimension.sup _ _ (value s _) (value t _)).trans (by linarith)⟩
  inf x y ε p := have ⟨s, a, x⟩ := x _ (half_pos p); have ⟨t, b, y⟩ := y _ (half_pos p)
    ⟨s.inf t, ⟨a, b⟩, (x.and y).mono fun _ h => (dimension.inf _ _ (value s _) (value t _)).trans (by linarith)⟩
  limit _ h ε p := have ⟨T, m, x⟩ := h _ (half_pos p); have ⟨t, a, y⟩ := m _ (half_pos p)
    ⟨t, a, (x.and y).mono fun i h => (dimension.triangle _ (T i) _).trans (by linarith)⟩

theorem value_mem (t : Term (Letter k ν L)) (h : Allowed U.free t) : (pascal k ν L U).Mem fun _ => value t _ := fun _ p => ⟨t, h, .of_forall fun _ => gap_self.trans_le (mul_nonneg p.le dim_nonneg)⟩

def Letter.rem (l : L) (c : ν → k) (t : ℝ) : Letter k ν L := .of fun a b => if a = b then .inl (l, c a, t) else .inr 0

theorem Letter.allowed (l : L) (x : ν → k) (t) {free : Prop} (a b c) (h : Letter.rem l x t a b = .inr c) : free ∨ c = 0 ∨ c = 1 := by
  rw [rem, Matrix.of_apply] at h; split_ifs at h; cases h; simp

theorem inter_mem {α : Type} [Fintype α] (t : α → Term (Letter k ν L)) (h : ∀ a, Allowed U.free (t a)) : (pascal k ν L U).Mem fun _ => value (.inter t) _ :=
  (InfClosed.iInf_mem (s := {Y | (pascal k ν L U).Mem Y}) (fun _ a _ b => (pascal k ν L U).inf a b) (pascal k ν L U).top fun a => value_mem (t a) (h a)) |> Closed.Mem.of_eq (e := by simp [value, Term.eval_inter])

theorem vecMul_rem (x : ν × (L → Fin w) → k) (l c t v p) : (x ᵥ* letter w (.rem l c t)) (v, p) = ((fun p => x (v, p)) ᵥ* Line.jet _ (l, c v, t)) p := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single v] <;> simp +contextual [letter, Letter.rem]

theorem vecMul_scalars (x : ν × (L → Fin w) → k) (c : ν → ν → k) (p) : (x ᵥ* letter w (.of fun a b => .inr (c a b))) p = ∑ v, x (v, p.2) * c v p.1 := by
  simp [Matrix.vecMul, dotProduct, letter, Fintype.sum_prod_type, Matrix.one_apply]

theorem vecMul_zero (x : ν × (L → Fin w) → k) (l t p) : (x ᵥ* letter w (.rem l 0 t)) p = if p.2 l < ⌈t * w⌉₊ then x p else 0 := by
  have r (p q : Fin w) : Line.rem w (0 : k) t p q = if p = q ∧ p < ⌈t * w⌉₊ then 1 else 0 := by
    obtain l | l := lt_or_ge p.1 ⌈t * w⌉₊
    · simp [Line.rem, l, (Polynomial.modByMonic_eq_self_iff (p := (.X ^ p.1 : k[X])) (Polynomial.monic_X_pow ⌈t * w⌉₊)).2 (by simpa), Fin.val_inj, eq_comm]
    · simp [Line.rem, l.not_gt, (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow (R := k) _)).2 (pow_dvd_pow _ l)]
  rw [vecMul_rem, Matrix.vecMul, dotProduct, Fintype.sum_eq_single p.2, Line.jet, Matrix.of_apply, Fintype.prod_eq_single l]
  · simp [r]
  · simp +contextual
  · exact fun q ne => (ne_iff.1 ne).elim fun j ne => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by split_ifs <;> simp [r, ne]))

variable (k) in
def gather (w : ℕ) : (ν × (L → Fin w) → k) →ₗ[k] MvPolynomial L (ν → k) := (poly _ (cube w)).restrictScalars k ∘ₗ .pi fun p => .pi fun v => .proj (v, p)

@[simp] theorem coeff_gather (x : ν × (L → Fin w) → k) (p v) : (gather k w x).coeff (cube w p) v = x (v, p) := congrFun (coeff_poly (A := ν → k) _ p) v
theorem range_gather : (gather k w).range = brick k (ν → k) fun _ : L => w :=
  le_antisymm (fun _ ⟨_, e⟩ => e ▸ poly_mem _) fun _ b => (range_cube.ge b).elim fun x e => ⟨fun p => x p.2 p.1, e⟩

theorem gather_mem_graph (x : ν × (L → Fin w) → k) (l c t) : gather k w x ∈ graph l (C c) ⌈(t * w : ℝ)⌉₊ ↔ x ᵥ* letter w (.rem l c t) = 0 := by
  have e (v) : map (Pi.evalRingHom _ v) (gather k w x) = poly k (cube w) fun p => x (v, p) := by simp [gather, Fintype.linearCombination_apply, smul_monomial]
  trans ∀ v, (X l - C (c v)) ^ ⌈(t * w : ℝ)⌉₊ ∣ map (Pi.evalRingHom _ v) (gather k w x)
  · refine mem_graph.trans ⟨fun h v => by simpa using map_dvd (map (Pi.evalRingHom _ v)) h, fun h => ?_⟩
    choose H h using h
    refine ⟨∑ v, C (Pi.single v 1) * map (algebraMap ..) (H v), ext _ _ fun m => funext fun v => ?_⟩
    refine (coeff_map (Pi.evalRingHom (fun _ => k) v) _ m).symm.trans (.trans ?_ (coeff_map (Pi.evalRingHom (fun _ => k) v) _ m))
    rw [h, map_mul, map_sum, Fintype.sum_eq_single v]
    · simp [MvPolynomial.map_map, show (Pi.evalRingHom _ v).comp (algebraMap k (ν → k)) = .id _ from rfl, MvPolynomial.map_id]
    · exact fun _ ne => by simp [ne]
  simp only [funext_iff, Prod.forall, vecMul_rem, e]
  refine forall_congr' fun v => .trans ?_ ((map_eq_zero_iff (poly k (cube w)) (GaussianVarieties.Transfer.poly_injective (B := k) GaussianVarieties.Transfer.cube_injective)).trans funext_iff)
  rw [show poly k (cube w) (_ ᵥ* _) = _ from congr($(GaussianVarieties.Transfer.poly_jet (l, c v, t)) _), LinearMap.comp_apply, GaussianVarieties.Transfer.remOn_eq_zero (monic_pow ..)]; simp

variable (k ν L U) in
theorem exists_lines : ∃ 𝒟 : Closed U.l fun i => brick k (ν → k) fun _ : L => U.w i, 𝒟.Lines ∧ ∀ {Y}, 𝒟.Mem Y → (pascal k ν L U).Mem fun i => (Y i).comap (gather k _) := by
  obtain ⟨𝒟, map, back⟩ := (pascal k ν L U).exists_map (fun _ => gather k _) (fun _ => (Submodule.map_top _).trans range_gather)
    ((Closed.bot _).of_eq fun i => (le_bot_iff.1 fun x m => funext fun p => by rw [← coeff_gather x, m.2]; rfl).symm)
  have mem {Y : U → Submodule k _} {T} (m : (pascal k ν L U).Mem T) (e : ∀ i x, gather k _ x ∈ Y i ↔ x ∈ T i) : 𝒟.Mem fun i => (brick k _ fun _ => U.w i) ⊓ Y i :=
    (map m).of_eq fun i => by rw [← range_gather, ← Submodule.map_comap_eq, ← Submodule.ext (p := (Y i).comap _) (e i)]
  refine ⟨𝒟, ⟨fun l c t => mem (value_mem (.ker (.rem l c t)) (Letter.allowed _ _ _)) fun _ _ => gather_mem_graph .., fun t => ?_, ?_⟩, fun m => (back m).of_eq (by simp)⟩
  · refine (mem (inter_mem (fun l => .range (.rem l 0 (t l))) fun _ => Letter.allowed _ _ _) fun i x => ?_).of_eq fun _ => brick_inf
    simp only [value, Term.eval_inter, Submodule.mem_iInf]
    refine mem_box.trans ⟨fun h l => ⟨x, funext fun p => (vecMul_zero ..).trans (ite_eq_left_iff.2 fun e => ?_)⟩, fun h m s l => ?_⟩
    · rw [← coeff_gather x, notMem_support_iff.1 fun m => e (h (cube _ p.2) m l)]; rfl
    · obtain ⟨p, rfl⟩ := exists_cube (mem_box.1 (poly_mem _) m s)
      obtain ⟨x, rfl⟩ := h l
      by_contra e
      exact mem_support_iff.1 s (funext fun v => (coeff_gather ..).trans ((vecMul_zero ..).trans (ite_eq_right_iff.2 (absurd · e))))
  · refine mem (value_mem (.range (.of fun _ _ => .inr 1)) (by simp [Allowed])) fun i x => (forall_cube (poly_mem _) (Submodule.zero_mem _)).symm.trans ?_
    have e (y : ν × (L → Fin (U.w i)) → k) (p) : (y ᵥ* letter _ (.of fun _ _ => .inr 1)) p = ∑ v, y (v, p.2) := by
      simp [vecMul_scalars]
    simp only [Submodule.mem_one, coeff_poly]
    refine ⟨fun h => ?_, fun ⟨y, h⟩ p => ⟨∑ v, y (v, p), funext fun v => (e y (v, p)).symm.trans congr($h _)⟩⟩
    obtain _ | ⟨⟨v⟩⟩ := isEmpty_or_nonempty ν
    · exact ⟨0, by subsingleton⟩
    choose c h using h
    exact ⟨fun p => if p.1 = v then c p.2 else 0, funext fun p => (e ..).trans (by simpa using congr($(h p.2) p.1))⟩

variable (k) in
def slices (w : ℕ) : (ν × (Spare ⊕ σ → Fin w) → k) →ₗ[k] (Spare → Fin w) → ν × (σ → Fin w) → k := .pi fun p => .funLeft _ _ fun q => (q.1, Sum.elim p q.2)

theorem slices_bijective : Bijective (slices (σ := σ) (ν := ν) k w) :=
  bijective_iff_has_inverse.2 ⟨fun x p => x (p.2 ∘ .inl) (p.1, p.2 ∘ .inr), fun _ => by simp [slices], fun _ => rfl⟩

variable (k σ ν U) in
def rational : Closed U.l fun i => (⊤ : Submodule k (ν × (σ → Fin (U.w i)) → k)) := (pascal k ν (Spare ⊕ σ) U).comap (fun _ => slices k _) _
  (fun _ => by simp [LinearMap.range_eq_top, slices_bijective.2]) ((Closed.bot _).of_eq fun i => by simp [(slices k (U.w i)).ker_eq_bot.2 slices_bijective.1])

def jet (w : ℕ) : Germ k σ ν →ₗ[k] ν × (σ → Fin w) → k := .pi fun p => .proj p.1 ∘ₗ .proj p.2 ∘ₗ coords k w

variable {f g : Germ k σ ν}

theorem jet_apply (p) : jet w f p = f.coeff (cube w p.2) p.1 := rfl
theorem jet_eq_zero : jet w f = 0 ↔ f ∈ deep _ σ w := by simp [← coords_eq_zero (k := k), funext_iff, jet_apply]; tauto
theorem jet_surjective : Surjective (jet (k := k) (σ := σ) (ν := ν) w) := fun x => ⟨series k (gather k w x), funext fun _ => coeff_gather x ..⟩

theorem high_mem (t : σ → ℝ) : (rational k σ ν U).Mem fun i => .pi {p | ∃ j, p.2 j < U.part (t j) i} fun _ => ⊥ :=
  ⟨fun _ => le_top, (inter_mem (fun j => .ker (.rem (.inr j) 0 (t j))) fun _ => Letter.allowed _ _ _).of_eq fun i => Submodule.ext fun x => by
    simp only [value, Term.eval_inter, Submodule.mem_iInf, Term.eval, LinearMap.mem_ker, Matrix.vecMulLinear_apply, funext_iff, vecMul_zero, Pi.zero_apply, ite_eq_right_iff]
    exact ⟨fun h => ⟨trivial, fun p _ q ⟨j, l⟩ => h j _ l⟩, fun h j p l => by simpa [slices] using h.2 (p.2 ∘ .inl) trivial (p.1, p.2 ∘ .inr) ⟨j, l⟩⟩⟩

theorem comap_lift (l : n ≤ w) (Y : Submodule k (Germ k σ ν)) :
    (lift k w n Y).comap (gather k w) = ⊤ ⊓ (Submodule.pi .univ fun _ => (Y ⊔ (deep _ σ n).restrictScalars k).map (jet w)).comap (slices k w) := by
  ext x
  have b : gather k w x ∈ brick k (ν → k) fun _ => w := range_gather.le ⟨x, rfl⟩
  simp only [lift, Submodule.mem_comap, Submodule.mem_inf, b, true_and, Submodule.mem_top, Submodule.mem_pi, Set.mem_univ, forall_const, mem_coeffsIn]
  refine (forall_cube ((map_brick (k := k) (N := fun _ => w) fun _ => l).le ⟨_, b, rfl⟩) (Y.map (cut k n).toLinearMap).zero_mem).symm.trans (forall_congr' fun p => ?_)
  have : slices k w x p = jet w (series k ((sumAlgEquiv _ _ _ (gather k w x)).coeff (cube w p))) := funext fun q => by
    rw [jet_apply, coeff_series, coeff_sumAlgEquiv, show (cube w p).sumElim (cube w q.2) = cube w (Sum.elim p q.2) by ext (_ | _) <;> rfl, coeff_gather]; rfl
  change (reduce k n (gather k w x)).coeff _ ∈ _ ↔ slices k w x p ∈ Submodule.map ..
  rw [this, coeff_reduce, ← AlgHom.toLinearMap_apply, ← Submodule.mem_comap, ← Submodule.mem_comap, Submodule.comap_map_eq, Submodule.comap_map_eq_self,
    show (cut k n).toLinearMap.ker = (deep (ν → k) σ n).restrictScalars k from Submodule.ext fun _ => cut_eq_zero (k := k)]
  exact fun _ h => Submodule.mem_sup_right (deep_anti l (jet_eq_zero.1 h))

theorem lift_plain (l : n ≤ w) (b : σ → ℕ) : (brick k (ν → k) fun _ => w) ⊓ coeffsIn _ (1 : Submodule k _) ⊓ brick k _ (Sum.elim (fun _ : Spare => w) fun j => min w (b j)) ⊔
    (brick k _ fun _ => w) ⊓ (reduce k n).toLinearMap.ker = lift k w n ((box k b).map plain.toLinearMap) := by
  rw [inf_comm _ (LinearMap.ker _), ← sup_inf_assoc_of_le _ (inf_le_left.trans inf_le_left), ← Submodule.comap_map_eq, inf_comm]
  refine Submodule.ext fun G => and_congr_right fun m => ⟨fun ⟨H, ⟨⟨_, c⟩, s⟩, e⟩ p => ?_, fun h => ?_⟩
  · choose x hx using fun q : σ →₀ ℕ => Submodule.mem_one.1 (c (p.sumElim q))
    rw [← e, AlgHom.toLinearMap_apply, coeff_reduce, ((sumAlgEquiv _ _ _ H).coeff p).as_sum, map_sum, map_sum]
    refine sum_mem fun q z => ⟨_, ⟨monomial q (x q), GaussianVarieties.Transfer.monomial_mem_box _ fun j => ?_, rfl⟩, by simp [plain, coeff_sumAlgEquiv, ← hx]⟩
    exact (mem_box.1 s (p.sumElim q) (by simpa [coeff_sumAlgEquiv] using z) (.inr j)).trans_le (min_le_right ..)
  have r := (map_brick (k := k) (N := fun _ => w) fun _ => l).le ⟨G, m, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ((reduce k n).toLinearMap G).as_sum]
  refine sum_mem fun p z => ?_
  obtain ⟨_, ⟨F, s, rfl⟩, e⟩ := h p
  rw [← e, F.as_sum, map_sum, map_sum, map_sum]
  refine sum_mem fun q y => ?_
  by_cases x : ∀ j, q j < w
  · refine ⟨monomial (p.sumElim q) (algebraMap k _ (F.coeff q)), ⟨⟨GaussianVarieties.Transfer.monomial_mem_box _ (Sum.forall.2 ⟨mem_box.1 r p z, x⟩), monomial_mem_coeffsIn.2 (Submodule.algebraMap_mem _)⟩,
      GaussianVarieties.Transfer.monomial_mem_box _ (Sum.forall.2 ⟨mem_box.1 r p z, fun j => lt_min (x j) (mem_box.1 s q y j)⟩)⟩, ?_⟩
    simp [monomial_eq, plain, mul_assoc, mul_comm, mul_left_comm]
  · convert Submodule.zero_mem _
    exact monomial_eq_zero.2 ((cut_eq_zero (k := k)).2 fun m h => funext fun v => by simp; rintro rfl; exact (x fun j => (h j).trans_le l).elim)

theorem dim_jet : dim (⊤ : Submodule k (Jet (ν → k) σ n)) = card ν * n ^ card σ := by
  have e : (cut k n).toLinearMap.ker = (jet (k := k) (σ := σ) (ν := ν) n).ker := Submodule.ext fun _ => (cut_eq_zero (k := k)).trans jet_eq_zero.symm
  rw [dim, finrank_top, ← (LinearMap.quotKerEquivOfSurjective (cut k n).toLinearMap (cut_surjective (k := k))).finrank_eq, e, (LinearMap.quotKerEquivOfSurjective _ jet_surjective).finrank_eq]; simp

theorem Ruler.Rate.prod {b : σ → U → ℕ} {t : σ → ℝ} (h : ∀ j, U.Rate (b j) (t j)) : Tendsto (fun i => (∏ j, (b j i : ℝ)) / U.w i ^ card σ) U.l (𝓝 (∏ j, t j)) := by
  simpa using tendsto_finsetProd .univ fun j _ => h j

theorem mem_of_deep {Y : U → Submodule k (Germ k σ ν)} (h : ∀ c > 0, c < 1 → (rational k σ ν U).Mem fun i => (Y i ⊔ (deep _ σ (U.part c i)).restrictScalars k).map (jet _)) :
    (rational k σ ν U).Mem fun i => (Y i).map (jet _) := Closed.limit _ (fun _ => le_top) fun ε pos => by
  obtain ⟨c, near, p, l⟩ := ((((continuous_pow (card σ)).tendsto (1 : ℝ)).eventually_const_lt (u := 1 - ε) (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsLT one_pos)).exists
  refine ⟨_, h c p l, ?_⟩
  filter_upwards [(Tendsto.pow (Ruler.Rate.part p.le) (card σ)).eventually_const_le near, U.big.eventually_gt_atTop 0] with i e z
  rw [div_pow, le_div_iff₀ (by positivity)] at e
  have le := U.part_le l.le i
  let r := LinearMap.funLeft k k (Prod.map (id : ν → ν) fun p : σ → _ => Fin.castLE le ∘ p)
  have x := dim_map_add ⊤ r
  rw [Submodule.map_top, LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ (injective_id.prodMap (Fin.castLE_injective le).comp_left)), top_inf_eq] at x
  have y : ((deep _ σ (U.part c i)).restrictScalars k).map (jet _) ≤ r.ker := Submodule.map_le_iff_le_comap.2 fun f m => jet_eq_zero (w := U.part c i).2 m
  have := dimension.sup ((Y i).map (jet (U.w i))) ⊥ ((Y i).map (jet _)) (((deep _ σ (U.part c i)).restrictScalars k).map (jet _))
  rw [sup_bot_eq, gap_self, gap_of_le bot_le] at this
  grw [Submodule.map_sup, this, dim_mono y]
  simp [dim] at x ⊢; nlinarith only [x, e, (card ν).cast_nonneg (α := ℝ)]

variable [CharZero k] (Φ : Fibre k σ ν) {b : σ → ℝ}

def times (n : ℕ) (u : Germ k σ ν) : Germ k σ ν →ₗ[k] Jet (ν → k) σ n := (cut k n).toLinearMap ∘ₗ .mulRight k u

theorem Fibre.eventually_hull (m : g ∈ Φ.regular) (hb : ∀ j, 0 ≤ b j) (D : ℕ) {c ε : ℝ} (hc : 0 < c) (pos : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ i in U.l, ∀ (u) (M : ℕ), IsUnit (g ^ M) → letI Y := (Φ.cell fun j => U.part (b j) i).map (times (U.part c i) (u * g ^ M))
      ∃ Z ≥ Y, dim Z ≤ dim Y + ε * dim (⊤ : Submodule k (Jet (ν → k) σ (U.part c i))) ∧
        ∀ j ≤ M + D * U.part η i, M ≤ j + U.part η i → ∀ f ∈ Φ.cell fun j => U.part (b j) i, times _ (u * g ^ j) f ∈ Z := by
  obtain ⟨e, hull⟩ := Φ.exists_hull m
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <| ((show Continuous fun η : ℝ => ∏ j, (b j + e * ((D + 1 : ℕ) * η)) - ∏ j, b j by fun_prop).tendsto' 0 0
    (by simp)).eventually_lt_const (u := ε * c ^ card σ) (by positivity)] with η (p : 0 < η) small
  filter_upwards [((Ruler.Rate.prod fun j => (Ruler.Rate.part (hb j)).add (((Ruler.Rate.part p.le).mul _).mul e)).sub (Ruler.Rate.prod fun j => .part (hb j))).eventually_lt
    ((Tendsto.pow (Ruler.Rate.part hc.le) _).const_mul ε) small, U.big.eventually_gt_atTop 0] with i l z u M unit
  rw [div_pow, ← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)] at l
  generalize U.part η i = n at *
  obtain ⟨Z, _, size, mem⟩ := hull ((D + 1) * n) fun j => U.part (b j) i
  have split {j} (l : M - n ≤ j) : times (U.part c i) (u * g ^ j) = times _ (u * g ^ (M - n)) ∘ₗ .mulRight k (g ^ (j - (M - n))) :=
    LinearMap.ext fun f => congrArg (cut k _) (by obtain ⟨j, rfl⟩ := exists_add_of_le l; simp; ring)
  have le : (Φ.cell fun j => U.part (b j) i).map (.mulRight k (g ^ (M - (M - n)))) ≤ Z := Submodule.map_le_iff_le_comap.2 (mem _ (by rw [add_mul]; omega))
  rw [split (Nat.sub_le ..), Submodule.map_comp]
  refine ⟨_, Submodule.map_mono le, ?_, fun j a b f m => ⟨_, mem (j - (M - n)) (by rw [add_mul]; omega) f m, by rw [split (j := j) (by omega)]; rfl⟩⟩
  have x := dim_map_sub le (times (U.part c i) (u * g ^ (M - n)))
  rw [dim_map (.mulRight k (g ^ (M - (M - n)))) fun _ _ => (isUnit_of_dvd_unit (pow_dvd_pow g (Nat.sub_le ..)) unit).mul_left_eq_zero.1, size] at x
  grw [Φ.dim_cell (by simp), l.le] at x
  rw [dim_jet]; linarith

theorem Fibre.cell_mem (hb : ∀ j, 0 ≤ b j) {α : Type} (s : Finset α) {g : α → Germ k σ ν} (mem : ∀ a, g a ∈ Φ.regular) (unit : ∀ a, IsUnit (g a))
    {M : α → U → ℕ} (rate : ∀ a, ∃ t ≥ 0, U.Rate (M a) t) :
    (rational k σ ν U).Mem fun i => ((Φ.cell fun j => U.part (b j) i).map (.mulRight k (∏ a ∈ s, g a ^ M a i))).map (jet _) := mem_of_deep fun c pos lt => by
  classical
  obtain ⟨𝒟, lines, back⟩ := exists_lines k ν (Spare ⊕ σ) U
  obtain ⟨ℒ, short, nat, marks, iff⟩ := lines.exists_line pos lt
  let P (u : U → Germ k σ ν) := ℒ.Mem fun i => polyDegreeLTCoeffIn ((Φ.cell fun j => U.part (b j) i).map (times _ (u i))) (U.w i)
  suffices P fun i => ∏ a ∈ s, g a ^ M a i from
    ⟨fun _ => le_top, (back ((iff _).1 (this.of_eq fun _ => by rw [times, Submodule.map_comp]))).of_eq fun i => comap_lift (U.part_le lt.le i) _⟩
  induction s using Finset.induction with
  | empty =>
    have first := (iff fun i => (box k fun j => U.part (b j) i).map plain.toLinearMap).2 <|
      (𝒟.sup (𝒟.inf lines.const (lines.short (Sum.elim 1 b))) (𝒟.iSup fun j => lines.marks (.inr j) 0 c)).of_eq fun i => by
        rw [ker_reduce, ← lift_plain (U.part_le lt.le i)]; congr 3; ext (_ | _) <;> simp
    have zero {i f} (m : f ∈ box k fun j => U.part (b j) i) : plain f ∈ Φ.cell fun j => U.part (b j) i := by
      obtain _ | _ := isEmpty_or_nonempty ν
      · exact (MvPowerSeries.ext fun _ => by subsingleton : 0 = plain (ν := ν) f) ▸ zero_mem _
      · exact ⟨Pi.single 0 f, fun j _ => by obtain rfl | e := eq_or_ne j 0 <;> simp [*], by simp [frame_single]⟩
    refine polyDegreeLTCoeffIn_mem (D := card ν) short nat (marks Φ.y) (by linarith) first (.const 0) le_rfl one_pos
      (fun i n F m d => Φ.eq_zero_of_dvd (polyDegreeLTCoeffIn_mono (by rintro _ ⟨_, ⟨G, -, rfl⟩, rfl⟩; exact ⟨G, rfl⟩) le_rfl m) (by simpa using d)) (fun i => ?_) fun ε p => ?_
    · set B := ((box k fun j => U.part (b j) i).map (plain (ν := ν)).toLinearMap).map (cut k (U.part c i)).toLinearMap
      let f : (Fin (card ν) → _) →ₗ[k] _ := ∑ j : Fin (card ν), LinearMap.mulRight k (cut k (U.part c i) Φ.y ^ j.1) ∘ₗ .proj j
      refine (dim_mono (Z := (Submodule.pi .univ fun _ => B).map f) ?_).trans ((le_add_of_nonneg_right dim_nonneg).trans ((dim_map_add ..).le.trans (by simp [dim_pi])))
      rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
      exact ⟨fun j => cut k _ (plain (p j)), fun j t => ⟨_, ⟨_, m j t, rfl⟩, rfl⟩, by simp [f, times, frame_apply]⟩
    · refine (Φ.eventually_hull (U := U) (Φ.order_le (pow_one Φ.y ▸ Φ.pow_mem 1)) hb (card ν) pos p).mono fun η h => h.mono fun i h => ?_
      obtain ⟨Z, x, y, z⟩ := h 1 0 (by simp)
      exact ⟨Z, by simpa using x, by simpa using y, by rintro j a e _ ⟨_, ⟨G, m, rfl⟩, rfl⟩; simpa [times] using z j a e _ (zero m)⟩
  | insert a s ne ih =>
    have step {u M t} (h : P u) (r : U.Rate M t) (p : 0 ≤ t) (l : t < 1) : P fun i => u i * g a ^ M i := by
      refine polyDegreeLTCoeffIn_mem (D := 1) short nat (marks (g a)) (by linarith) h r p l (fun i n F m d => ?_) (fun i => ?_) fun ε p =>
        (Φ.eventually_hull (U := U) (mem a) hb 1 pos p).mono fun η h => h.mono fun i h => (h (u i) (M i) ((unit a).pow _)).imp fun Z ⟨x, y, z⟩ =>
          ⟨x, y, by rintro j a e _ ⟨f, m, rfl⟩; simpa [times, mul_assoc] using z j a e f m⟩
      · obtain _ | _ := subsingleton_or_nontrivial (Jet (ν → k) σ (U.part c i))
        · subsingleton
        have := (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := cut k (U.part c i) (g a)) (b := 0) (by simpa using (unit a).map (cut k (U.part c i)))).pow (m := n) (n := M i)
        exact by_contra fun z => (monic_pow _ n).not_dvd_of_natDegree_lt z
          (by simpa [Polynomial.natDegree_lt_iff_degree_lt z] using mem_coeffSubspace_top.1 (polyDegreeLTCoeffIn_mono le_top le_rfl m)) (this.dvd_of_dvd_mul_left (by simpa using d))
      · rw [Nat.cast_one, one_mul, show times (U.part c i) (u i * g a ^ M i) = .mulRight k (cut k _ (g a ^ M i)) ∘ₗ times _ (u i) from LinearMap.ext (by simp [times, mul_assoc]), Submodule.map_comp]
        exact (le_add_of_nonneg_right dim_nonneg).trans (dim_map_add ..).le
    obtain ⟨t, p, r⟩ := rate a
    simp only [Finset.prod_insert ne, mul_comm (g a ^ _)]
    generalize M a = N at r
    obtain ⟨K, l⟩ := exists_nat_gt (2 * (t - 1))
    induction K generalizing t N with
    | zero => exact step ih r p (by push_cast at l; linarith)
    | succ K next =>
      obtain x | x := lt_or_ge t 1
      · exact step ih r p x
      have h := Ruler.Rate.part (U := U) (c := 2⁻¹) (by simp)
      have e := h.lt r (by linarith)
      refine ℒ.congr (step (next (t - 2⁻¹) (by linarith) (fun i => N i - U.part 2⁻¹ i) ((Tendsto.sub r h).congr' (e.mono fun i l => by simp [l.le, sub_div]))
        (by push_cast at l; linarith)) h (by simp) (by norm_num)) (fun _ => polyDegreeLTCoeffIn_mono le_top le_rfl) (e.mono fun i l => by simp only [mul_assoc, ← pow_add, Nat.sub_add_cancel l.le])

end Arakelov.Transfer
