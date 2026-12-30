import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.AffineGroup
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
set_option linter.unusedSectionVars false
open scoped Topology Classical
namespace ArtinAllFields.Cx.BruhatCochains
open Matrix Filter Lc
open HeckeOperators (put)
open BorelIwasawa (borel₂ standardFlagStabilizer chi dg)
variable {N : ℕ} {i j : Fin N}

section Block
variable {F : Type} [NormedField F]

variable (i j) in
def blk (a b c d : F) : Matrix (Fin N) (Fin N) F := 1 + single i i (a - 1) + single i j b + single j i c + single j j (d - 1)

theorem blk_mul (ne : i ≠ j) (a b c d : F) (M : Matrix (Fin N) (Fin N) F) (r s) :
    (blk i j a b c d * M) r s = if r = i then a * M i s + b * M j s else if r = j then c * M i s + d * M j s else M r s := by
  have := ne.symm
  split_ifs <;> simp [blk, add_mul, *] <;> ring

theorem mul_blk (ne : i ≠ j) (a b c d : F) (M : Matrix (Fin N) (Fin N) F) (r s) :
    (M * blk i j a b c d) r s = if s = i then M r i * a + M r j * c else if s = j then M r i * b + M r j * d else M r s := by
  have := ne.symm
  split_ifs <;> simp [blk, mul_add, *] <;> ring

def sl (ne : i ≠ j) (a b c d : F) (h : a * d - b * c = 1) : GL (Fin N) F :=
  have e : blk i j a b c d * blk i j d (-b) (-c) a = 1 := by
    ext r s
    rw [← mul_one (blk i j d _ _ _)]
    simp only [blk_mul ne, if_true, if_neg ne.symm]
    grind
  ⟨blk i j a b c d, blk i j d (-b) (-c) a, e, mul_eq_one_comm.1 e⟩

theorem continuous_sl (ne : i ≠ j) {a b c d : F → F} (h : ∀ y, a y * d y - b y * c y = 1) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hd : Continuous d) : Continuous fun y => sl ne (a y) (b y) (c y) (d y) (h y) := by
  have s : ∀ (i j : Fin N) {a : F → F}, Continuous a → Continuous fun y => single i j (a y) := fun i j a h =>
    continuous_matrix fun _ _ => continuous_if_const _ (fun _ => h) fun _ => continuous_const
  have : ∀ {a b c d : F → F}, Continuous a → Continuous b → Continuous c → Continuous d → Continuous fun y => blk i j (a y) (b y) (c y) (d y) :=
    fun a b c d => (((continuous_const.add (s _ _ (a.sub continuous_const))).add (s _ _ b)).add (s _ _ c)).add (s _ _ (d.sub continuous_const))
  exact Units.continuous_iff.2 ⟨this ha hb hc hd, this hd hb.neg hc.neg ha⟩

def big (ne : i ≠ j) (y : F) : GL (Fin N) F := sl ne y (-1) 1 0 (by ring)
def low (ne : i ≠ j) (z : F) : GL (Fin N) F := sl ne 1 0 z 1 (by ring)

structure Tri (g : Matrix (Fin N) (Fin N) F) (t : Fin N → Fˣ) : Prop where
  low : ∀ r s : Fin N, s.1 < r.1 → g r s = 0
  diagonalEqTorus : ∀ r, g r r = t r

theorem Tri.conj (ne : i ≠ j) (ij : i.1 + 1 = j) {b : GL (Fin N) F} {t} (h : Tri b.val t) {y z : F} (e : z * t j = b.val i j + t i * y) :
    Tri ((big ne z)⁻¹ * (b * big ne y)).val fun l => t (Equiv.swap i j l) := by
  show Tri (blk i j _ _ _ _ * (b.val * blk i j _ _ _ _)) _
  have ji := h.low j i (by omega)
  refine ⟨fun r s lt => ?_, fun r => ?_⟩ <;> simp only [blk_mul ne] <;> simp only [mul_blk ne, h.diagonalEqTorus, ji]
  · have := h.low r s; have := h.low i s; have := h.low j s; have := h.low r i; have := h.low r j
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | grind
  · rw [Equiv.swap_apply_def]; split_ifs <;> simp

theorem tri_far (ne : i ≠ j) (ij : i.1 + 1 = j) (y : Fˣ) :
    Tri ((low ne (y : F)⁻¹)⁻¹ * big ne (y : F)).val fun l => if l = i then y else if l = j then y⁻¹ else 1 := by
  show Tri (blk i j _ _ _ _ * blk i j (y : F) _ _ _) _
  rw [← mul_one (blk i j (y : F) _ _ _)]
  refine ⟨fun r s lt => ?_, fun r => ?_⟩ <;> simp only [blk_mul ne, if_true, if_neg ne.symm, one_apply] <;> split_ifs <;> first | omega | simp
end Block

theorem prod_two {G : Type} [CommGroup G] (ne : i ≠ j) {a b : Fin N → G} {c : G} (h : ∀ l, l ≠ i → l ≠ j → a l = b l)
    (e : a i * a j = b i * b j * c) : ∏ l, a l = (∏ l, b l) * c := by
  rwa [← div_eq_iff_eq_mul', ← Finset.prod_div_distrib, Fintype.prod_eq_mul i j ne fun l k => by rw [h l k.1 k.2, div_self'], div_mul_div_comm,
    div_eq_iff_eq_mul']

variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)} (v : Pl K)

theorem continuous_at {Y : Type} [TopologicalSpace Y] {a : Y → Af K} (a₀ : Af K) (h : Continuous fun y => ev v (a y))
    (k : ∀ y, ∀ w ≠ v, ev w (a y) = ev w a₀) : Continuous a := by
  let f : Y → RestrictedProduct (fun w : Pl K => w.adicCompletion K) (fun w => w.adicCompletionIntegers K) (𝓟 {v}ᶜ) := fun y =>
    ⟨fun w => ev w (a y) - ev w a₀, fun w hw => by simp [k y w hw]⟩
  have c : Continuous f := RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun w => by
    show Continuous fun y => ev w (a y) - ev w a₀
    obtain rfl | n := eq_or_ne w v
    · exact h.sub continuous_const
    · simp only [k _ w n]; exact continuous_const)
  have : Continuous fun y => a y - a₀ :=
    (RestrictedProduct.continuous_inclusion (le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite)).comp c
  simpa using this.add_const a₀

theorem continuous_localEmbedding₄ : Continuous (put (N := N) v) := continuous_of_val <| continuous_matrix fun r s =>
  continuous_at v ((1 : GA K N).val r s) ((Units.continuous_val.matrix_elem r s).congr fun g => (congrArg (·.val r s) (HeckeOperators.evG_put_self (g := g))).symm)
    fun g w n => congrArg (·.val r s) ((HeckeOperators.evG_put_of_ne (g := g) n).trans (map_one (evG w)).symm)

theorem exists_localIdele : ∃ u : (v.adicCompletion K)ˣ →* (Af K)ˣ, ∀ x, evU v (u x) = x ∧ ∀ w ≠ v, evU w (u x) = 1 := by
  choose u h k using HeckeOperators.exists_update v 1
  have a : u 1 = 1 := ArtinSoluble.Z.K.Ad.ev_ext fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]
  have b : ∀ x y, u (x * y) = u x * u y := fun x y => ArtinSoluble.Z.K.Ad.ev_ext fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]
  exact ⟨Units.map ⟨⟨u, a⟩, b⟩, fun x => ⟨Units.ext (h x), fun w n => Units.ext (k x w n)⟩⟩

def localIdele : (v.adicCompletion K)ˣ →* (Af K)ˣ := (exists_localIdele v).choose
@[simp] theorem evU_localIdele (x) : evU v (localIdele v x) = x := ((exists_localIdele v).choose_spec x).1
@[simp] theorem evU_localIdele_ne (x) {w} (n : w ≠ v) : evU w (localIdele v x) = 1 := ((exists_localIdele v).choose_spec x).2 w n

attribute [irreducible] localIdele

theorem continuous_localIdele₅ : Continuous (localIdele v) := continuous_of_val <|
  continuous_at v 1 (by simp only [← val_evalUnits, evU_localIdele]; exact Units.continuous_val) fun x w n => by simp [← val_evalUnits, n]

theorem part_localIdele (T : Set (Pl K)) (x) : part T (localIdele v x) = if v ∈ T then localIdele v x else 1 :=
  idele_ext fun w => by split_ifs <;> obtain rfl | n := eq_or_ne w v <;> simp [*]

theorem localIdele_evU (x) : localIdele v (evU v x) = part {v} x := idele_ext fun w => by obtain rfl | n := eq_or_ne w v <;> simp [*]

variable (p R) in
def epsAt : (v.adicCompletion K)ˣ →* Rˣ := (eps p {v} R).comp (localIdele v)

theorem eps_localIdele (T : Set (Pl K)) (x) : eps p T R (localIdele v x) = if v ∈ T then epsAt p R v x else 1 := by
  split_ifs with h <;> simp only [epsAt, eps, MonoidHom.comp_apply, part_localIdele, h, Set.mem_singleton, if_true, if_false, map_one]

def mu (δ : Fin N → (Af K)ˣ →* Rˣ) (l : Fin N) : (v.adicCompletion K)ˣ →* Rˣ :=
  if v ∈ X.P then (δ l).comp (localIdele v) * epsAt p R v ^ l.1 else ((δ l).comp (localIdele v) * epsAt p R v ^ l.rev.1)⁻¹

variable (i j) in
def aff (b : borel₂ N K) : v.adicCompletion K × (v.adicCompletion K)ˣ :=
  (ev v (b.1.val i j) / evU v (dg j b), evU v (dg i b) / evU v (dg j b))

theorem triangular_eval_borel (b : borel₂ N K) : Tri (evG v b.1).val fun l => evU v (dg l b) :=
  ⟨fun r s lt => (congrArg (ev v) (b.2 (i := r) (j := s) lt)).trans (map_zero _), fun _ => rfl⟩

theorem exists_frames (ij : i.1 + 1 = j) : ∃ fr : GA K N → _, Continuous fr ∧ ∀ (b : borel₂ N K) g, fr (b * g) = affineMul (aff i j v b) (fr g) := by
  have cl : IsClosed (borel₂ N K : Set (GA K N)) := by
    convert BorelIwasawa.isClosed_stb_coe (p := 2) (N := N) (S := (.univ : Set (Pl K))); ext; simp [BorelIwasawa.mem_stb_iff_part_mem]
  obtain ⟨σ, h⟩ := BorelIwasawa.tower.exists_sec cl
  have m : ∀ g : GA K N, g * σ g⁻¹ ∈ borel₂ N K := fun g => by simpa using inv_mem (h.mem g⁻¹)
  have e : ∀ r s, Continuous fun b : borel₂ N K => ev v (b.1.val r s) := fun r s =>
    (Units.continuous_val.comp ((continuous_evalGL v).comp continuous_subtype_val)).matrix_elem r s
  have d : ∀ l, Continuous fun b : borel₂ N K => evU v (dg l b) := fun l => continuous_of_val (f := (evU v).comp (dg l)) (e l l)
  have c : Continuous (aff i j v) := ((e i j).div (Units.continuous_val.comp (d j)) fun _ => Units.ne_zero _).prodMk ((d i).div' (d j))
  have mul : ∀ a b, aff i j v (a * b) = affineMul (aff i j v a) (aff i j v b) := fun a b => by
    have : (a * b).1.val i j = (dg i a).val * b.1.val i j + a.1.val i j * (dg j b).val :=
      Fintype.sum_eq_add (f := fun l => a.1.val i l * b.1.val l j) i j (by omega) fun l k => by
        obtain k | k : l < i ∨ j < l := by omega
        exacts [mul_eq_zero_of_left (a.2 k) _, mul_eq_zero_of_right _ (b.2 k)]
    simp only [aff, affineMul, this, map_mul, map_add, ← val_evalUnits, Units.val_mul, Units.val_div_eq_div_val]
    exact Prod.ext (by dsimp only; field_simp; ring) (mul_div_mul_comm _ _ _ _)
  refine ⟨fun g => aff i j v ⟨_, m g⟩, c.comp ((continuous_id.mul (h.cont.comp continuous_inv)).subtype_mk _), fun b g => ?_⟩
  rw [← mul]
  exact congrArg _ (Subtype.ext (by simp only [_root_.mul_inv_rev, h.inv _ _ (inv_mem b.2), Subgroup.coe_mul, mul_assoc]))

variable {v} {δ δ' : Fin N → (Af K)ˣ →* Rˣ} (hv : v ∈ S) {f : GA K N → R}

variable (v) in
def line (ne : i ≠ j) (f : GA K N → R) (x : GA K N) : (v.adicCompletion K → R) × R := (fun y => f (x * put v (big ne y)), f x)

variable (v δ i j) in
def beta : (v.adicCompletion K)ˣ →* R := (Units.coeHom R).comp (mu X v δ i / mu X v δ j)

theorem mu_div (ij : i.1 + 1 = j) (x) : mu X v δ i x / mu X v δ j x * epsAt p R v x =
    if v ∈ X.P then δ i (localIdele v x) / δ j (localIdele v x) else δ j (localIdele v x) / δ i (localIdele v x) := by
  have rev : i.rev.1 = j.rev.1 + 1 := by simp only [Fin.val_rev]; omega
  unfold mu
  apply Additive.ofMul.injective
  split_ifs <;> simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, rev, ← ij, pow_succ, ofMul_mul, ofMul_div, ofMul_inv] <;> abel

include hv

theorem character_localEmbedding {g : GL (Fin N) (v.adicCompletion K)} {t} (h : Tri g.val t) :
    ∃ m : put v g ∈ standardFlagStabilizer p N S, ∀ δ : Fin N → (Af K)ˣ →* Rˣ, chi X S δ ⟨_, m⟩ = ∏ l, mu X v δ l (t l) := by
  have e : ∀ w r s, ev w ((put v g).val r s) = (evG w (put v g)).val r s := fun _ _ _ => rfl
  have tri : X.IsTri (part S (put v g)) fun l => localIdele v (if v ∈ X.P then (t l)⁻¹ else t l) := by
    rw [HeckeOperators.part_singleAt₂, if_pos hv, BorelIwasawa.isTri_iff]
    refine ⟨fun r s lt => ?_, fun l => ?_⟩ <;> refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_ <;> rw [e] <;> obtain rfl | n := eq_or_ne w v
    · simp [h.low r s lt]
    · simp [n, (show s < r from lt).ne']
    · by_cases k : w ∈ X.P <;> simp [← val_evalUnits, k, h.diagonalEqTorus]
    · simp [← val_evalUnits, n]
  have m : put v g ∈ standardFlagStabilizer p N S := BorelIwasawa.mem_stb_iff_part_mem.2 ⟨((BorelIwasawa.isTri_iff X).1 tri).1, by simp [HeckeOperators.part_singleAt₂, hv]⟩
  refine ⟨m, fun δ => ?_⟩
  rw [BorelIwasawa.chi_eq X (h := ⟨put v g, m⟩) tri, BorelIwasawa.wt_apply]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases k : v ∈ X.P <;> simp [part_localIdele, hv, eps_localIdele, mu, k, mul_comm]

theorem principalSeries_mul_localEmbedding (hf : f ∈ X.ps R S δ) {a b : GL (Fin N) (v.adicCompletion K)} {t} (h : Tri (a⁻¹ * b).val t) (x) :
    f (x * put v b) = (∏ l, mu X v δ l (t l) : Rˣ) * f (x * put v a) := by
  obtain ⟨m, e⟩ := character_localEmbedding (R := R) X hv h
  have := ((BorelIwasawa.mem_ps X).1 hf).eqv (x * put v a) ⟨_, m⟩
  rwa [e, mul_assoc, ← map_mul, mul_inv_cancel_left] at this

theorem beta_lc (h : IsChar p S δ) : IsLocallyConstant (beta i j X v δ) := by
  have : ∀ l, IsLocallyConstant (mu X v δ l) := fun l => by
    have := X.totallyComplex
    have es : IsLocallyConstant (eps p {v} R) := eps_smooth {v} h.nil
    convert (((h.smooth l).prodMk es).comp_continuous (continuous_localIdele₅ v)).comp
      fun z => if v ∈ X.P then z.1 * z.2 ^ l.1 else (z.1 * z.2 ^ l.rev.1)⁻¹
    funext x
    by_cases k : v ∈ X.P <;> simp [mu, k, part_localIdele, hv, epsAt]
  exact ((this i).div (this j)).comp Units.val

theorem line_mem (ne : i ≠ j) (ij : i.1 + 1 = j) (hf : f ∈ X.ps R S δ) (x) : line v ne f x ∈ Line (beta i j X v δ) := by
  have lc : IsLocallyConstant fun g => f (x * put v g) := ((BorelIwasawa.mem_ps X).1 hf).lc.comp_continuous ((continuous_localEmbedding₄ v).const_mul x)
  have c1 : Continuous (big (F := v.adicCompletion K) ne) := continuous_sl ne _ continuous_id continuous_const continuous_const continuous_const
  have c2 : Continuous (low (F := v.adicCompletion K) ne) := continuous_sl ne _ continuous_const continuous_const continuous_id continuous_const
  refine ⟨lc.comp_continuous c1, ?_⟩
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [tendsto_inv₀_cobounded.eventually ((lc.comp_continuous c2).eventually_eq 0), Bornology.eventually_ne_cobounded 0] with y h y0
  obtain ⟨y, rfl⟩ := y0.isUnit
  simp only [Function.comp_apply, show low ne (0 : v.adicCompletion K) = 1 from Units.ext (by simp [low, sl, blk]), map_one, mul_one] at h
  dsimp only [line]
  rw [principalSeries_mul_localEmbedding X hv hf (tri_far ne ij y), h, tail_unit, mul_comm, Fintype.prod_eq_mul i j ne fun l k => by simp [k.1, k.2]]
  simp [beta, ne.symm, div_eq_mul_inv]

theorem line_mul (ne : i ≠ j) (ij : i.1 + 1 = j) (rf : IsReflect S δ δ' v i j) (hf : f ∈ X.ps R S δ) (h : standardFlagStabilizer p N S) :
    ∃ (r : Rˣ) (b : borel₂ N K), part S h.1 = b ∧ chi X S δ' h = r * (epsAt p R v (aff i j v b).2)⁻¹ ∧ ∀ x,
      line v ne f (x * h) = (r : R) • (fun y => (line v ne f x).1 (frame (aff i j v b) y), beta i j X v δ (aff i j v b).2 * f x) := by
  obtain ⟨b, hb⟩ : ∃ b : borel₂ N K, part S h.1 = b := ⟨⟨_, h.2.1⟩, rfl⟩
  have ind := (BorelIwasawa.mem_ps X).1 hf
  obtain ⟨m, e⟩ := character_localEmbedding (R := R) X hv (triangular_eval_borel v b)
  obtain ⟨k, k1, hk⟩ : ∃ k : standardFlagStabilizer p N S, evG v k.1 = 1 ∧ h = ⟨_, m⟩ * k := ⟨⟨_, m⟩⁻¹ * h, by simp [← hb, hv], by simp⟩
  have ck : chi X S δ' k = chi X S δ k := by
    have := BorelIwasawa.isTri_part X (BorelIwasawa.isTri_tor X ⟨_, k.2.1⟩) (S \ {v})
    generalize BorelIwasawa.tor X ⟨_, k.2.1⟩ = t at this
    rw [show part (S \ {v}) (part S k.1) = part S k.1 from HeckeOperators.ext_at v (by simp [k1]) (by simp +contextual)] at this
    simp only [BorelIwasawa.chi_eq X this, BorelIwasawa.wt_apply, part_part, Set.inter_eq_right.2 (Set.diff_subset (s := S)), rf.away]
  have here : ∀ l x, δ' l (localIdele v x) = δ (Equiv.swap i j l) (localIdele v x) := fun l x => by simpa [part_localIdele] using rf.here l (localIdele v x)
  refine ⟨chi X S δ k * ∏ l, mu X v δ l (evU v (dg (Equiv.swap i j l) b)), b, hb, ?_, fun x => Prod.ext (funext fun y => ?_) ?_⟩
  · rw [hk, map_mul, e, ck, mul_comm, mul_assoc]
    refine congrArg _ (prod_two ne (fun l a b => ?_) ?_)
    · unfold mu; split_ifs <;> simp [here, Equiv.swap_apply_of_ne_of_ne a b]
    have rev : i.rev.1 = j.rev.1 + 1 := by simp only [Fin.val_rev]; omega
    unfold mu
    apply Additive.ofMul.injective
    split_ifs <;> simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, rev, ← ij, pow_succ, ofMul_mul, ofMul_div, ofMul_inv,
      here, Equiv.swap_apply_left, Equiv.swap_apply_right, aff, map_div] <;> abel
  · have : x * h * put v (big ne y) = x * put v (evG v b.1 * big ne y) * k := by
      simp only [hk, Subgroup.coe_mul, map_mul, mul_assoc, HeckeOperators.mul_singleAt_comm k1]
    simp only [line, Prod.smul_fst, Pi.smul_apply]
    rw [this, ind.eqv, principalSeries_mul_localEmbedding X hv hf ((triangular_eval_borel v b).conj ne ij (z := frame (aff i j v b) y) ?_)]
    · exact (mul_assoc _ _ _).symm
    · simp only [frame_apply, aff, val_evalGL, map_apply, Units.val_div_eq_div_val]; field_simp
  · simp only [line, Prod.smul_snd]
    rw [ind.eqv, hk, map_mul, e, prod_two ne (b := fun l => mu X v δ l (evU v (dg (Equiv.swap i j l) b)))
      (c := (mu X v δ i / mu X v δ j) (aff i j v b).2) fun l a b => by rw [Equiv.swap_apply_of_ne_of_ne a b]]
    · simp only [Units.smul_def, Units.val_mul, smul_eq_mul, beta, MonoidHom.comp_apply, Units.coeHom_apply]; ring
    · apply Additive.ofMul.injective
      simp only [MonoidHom.div_apply, ofMul_mul, ofMul_div, Equiv.swap_apply_left, Equiv.swap_apply_right, aff, map_div]; abel
end ArtinAllFields.Cx.BruhatCochains
