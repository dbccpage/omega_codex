import Gln.GaussianModel.Arakelov.Digits.GlobalGeneration

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open GaussianVarieties.Jets (evalFst)
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k}

section
variable {h : X.G} {𝒜 : Atlas X h} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V]

theorem lin_mem {V W : Type} [Fintype V] {f : Matrix V W X.A} {α} {K : Submodule (𝒜.R α) _} (h : ∀ p, 𝒜.π α ∘ f p ∈ K) (v) : 𝒜.lin α f v ∈ K := by
  rw [vecMulLinear_apply, vecMul_eq_sum]; exact sum_mem fun p _ => K.smul_mem _ (h p)

variable (n) in
structure Onto (f : ∀ i, Matrix (V i) (W i) X.A) (K : ∀ i, 𝒜.Sub (V i)) (N L : ∀ i, 𝒜.Sub (W i)) : Prop where
  le (i) : N i ≤ L i
  mem (i) : K i ≤ 𝒜.comap (f i) (L i)
  out (α) : ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i, ∀ y ∈ L i α, s i y ∈ K i α ∧ 𝒜.lin α (f i) (s i y) - y ∈ N i α

theorem Onto.bundle {f g} {K : ∀ i, 𝒜.Sub (V i)} {N L : ∀ i, 𝒜.Sub (W i)} (o : Onto n f K N L) (m : Maps X n g f) (a : IsBundle n K) (b : IsBundle n N) :
    IsBundle n fun i => K i ⊓ 𝒜.comap (f i) (N i) := ⟨fun i => (a.1 i).inf ((b.1 i).comap (m.2 i)), fun α => have ⟨_, t, e⟩ := o.out α
  (a.2 α).inf (b.2 α) (f := fun i => 𝒜.lin α (f i)) (.vecMul (m.1.map _)) t fun i _ p _ q => e i _ (((L i α).sub_mem_iff_left (o.mem i α p)).1 (o.le i α q))⟩

variable (𝒜) in
def Atlas.const {Z : Type} (N : Submodule k (Z → k)) : 𝒜.Sub Z := fun α => .span _ ((algebraMap k (𝒜.R α) ∘ ·) '' N)
end

def second (φ : X.A →ₗ[k] k) : (X.prod X).A →ₗ[k] X.A := evalFst φ ∘ₗ turn.toLinearMap

@[simp] theorem second_left (φ : X.A →ₗ[k] k) (f a) : second φ (f * left a) = second φ f * a := by simp [second]

namespace Frame
variable (F : Frame X d) {g g' : X.G}

theorem second_gather (φ) (v : F.V g → X.A) : second φ (F.gather v) = ∑ q, φ (v q) • F.vec g q := by simp [gather_eq, second, mul_comm (right _), Algebra.smul_def]

include F
theorem eq_of_cov {a b} (p : a ∈ X.deg g) (q : b ∈ X.deg g) (h : ∀ φ : X.A →ₗ[k] k, φ a = φ b) : a = b := by rw [← F.sum p, ← F.sum q]; simp only [h]

theorem eq_of_second {a b} (p : a ∈ (X.prod X).deg (g, g')) (q : b ∈ (X.prod X).deg (g, g')) (h : ∀ φ, second φ a = second φ b) : a = b := by
  rw [← turn_turn (f := a), ← F.gather_coords (turn_deg p), show F.coords g' (turn a) = F.coords g' (turn b) from funext fun _ => h _, F.gather_coords (turn_deg q), turn_turn]
end Frame

theorem second_deg {g g' f} (m : f ∈ (X.prod X).deg (g, g')) (φ) : second φ f ∈ X.deg g := GaussianVarieties.Jets.evalFst_mem φ (turn_deg m)

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

section
variable {V W : Type} (α : S.𝒜.ι) (t : ℕ) (a b : X.G)

def tay : (V × S.F.V a → S.R α) →ₗ[S.R α] V × Mono d t → S.R α := .pi fun q => .proj q.2 ∘ₗ cut t ∘ₗ S.expand α a ∘ₗ .funLeft _ _ (q.1, ·)

def near (K : S.𝒜.Sub V) : S.𝒜.Sub (V × S.F.V a) := fun α => ((S.T α).jets t (K α)).comap (S.tay α t a)

def spread (f : Matrix V W X.A) : Matrix (V × S.F.V a) (W × S.F.V b) X.A := .of fun p q => S.F.push a b (left (f p.1 q.1)) p.2 q.2

def lin (K : S.𝒜.Sub V) := (sec K a).map (S.F.coord a)

def omega (K : S.𝒜.Sub V) := S.𝒜.const (S.lin a K) ⊓ S.near t a ⊥

variable {S α t a b} {K : S.𝒜.Sub V} {f : Matrix V W X.A}

theorem spread_apply (p q) : S.spread a b f p q = algebraMap k _ (S.F.coord b (S.F.vec a p.2 • f p.1) q) := (congrArg (evalFst _) (map_mul left ..).symm).trans (eval_left _)

theorem mem_near_bot {v} : v ∈ S.near t a (⊥ : S.𝒜.Sub V) α ↔ ∀ p, (v ⟨p, ·⟩) ∈ S.row t a α := by
  simp only [near, Pi.bot_apply, Shift.jets_bot]
  exact ⟨fun h p => funext fun γ => congrFun h (p, γ), fun h => funext fun q => congrFun (h q.1) q.2⟩

theorem twist_tay (v γ) (p : V) : (S.T α).twist (S.tay α t a v) γ p = MvPowerSeries.coeff γ.1 ((S.T α).σ (S.expand α a (v ⟨p, ·⟩))) :=
  (S.T α).twist_cut (fun p => S.expand α a (v ⟨p, ·⟩)) γ p

theorem const_le_near : S.𝒜.const (S.lin a K) ≤ S.near t a K := fun α => Submodule.span_le.2 <| by
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩ γ
  convert Submodule.smul_mem _ (MvPowerSeries.coeff γ.1 1) ((mem_sec.1 m).2 α)
  ext p
  rw [twist_tay, show S.expand α a _ = S.jet α (left (v p)) by
    rw [← S.F.sum ((mem_sec.1 m).1 p), map_sum, map_sum]; exact sum_congr rfl fun q _ => by simp [Frame.coord]]
  simp [MvPowerSeries.coeff_C, MvPowerSeries.coeff_one]

variable [Fintype V]

theorem tay_spread (m : Pure X (b - a) f) (v) : S.tay α t b (S.𝒜.lin α (S.spread a b f) v) = (S.T α).map t (S.𝒜.lin α f) (S.tay α t a v) :=
  (S.T α).twist_ext fun γ => funext fun w => by
    rw [twist_tay, Shift.twist_map, show (S.𝒜.lin α (S.spread a b f) v ⟨w, ·⟩) = ∑ p, S.𝒜.lin α (S.F.push a b (left (f p w))) (v ⟨p, ·⟩) from
      funext fun _ => (Fintype.sum_prod_type _).trans (.symm (by exact Finset.sum_apply ..))]
    simp only [map_sum, S.expand_push α (left_deg (m _ w))]
    exact sum_congr rfl fun p _ => by simp [twist_tay]

theorem near_comap (m : Pure X (b - a) f) (N) : S.near t a (S.𝒜.comap f N) = S.𝒜.comap (S.spread a b f) (S.near t b N) := by
  ext α v; simp only [near, Submodule.mem_comap, tay_spread m, Shift.mem_jets, Shift.twist_map]

theorem mem_sec_const {N : Submodule k (V → k)} (P : Module.End k (V → k)) (mem : ∀ v, P v ∈ N) (fix : ∀ v ∈ N, P v = v) {v} :
    v ∈ sec (S.𝒜.const N) a ↔ (∀ p, v p ∈ X.deg a) ∧ ∀ φ : X.A →ₗ[k] k, φ ∘ v ∈ N := by
  classical
  refine mem_sec.trans (and_congr_right fun m => ⟨fun h φ => ?_, fun h α => ?_⟩)
  · obtain ⟨Q, eq⟩ : ∃ Q : Matrix V V k, ∀ v, v ᵥ* Q = v - P v := ⟨_, LinearMap.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply (1 - P))⟩
    have := (ker_iff (𝒜 := S.𝒜.1) (f := Q.map (algebraMap k X.A)) (fun _ _ => SetLike.algebraMap_mem_graded X.deg _) m).1 fun α =>
      (Submodule.span_le (p := S.𝒜.ker (Q.map (algebraMap k X.A)) α)).2 (Set.image_subset_iff.2 fun y z => funext fun p => by
        simpa [eq, fix y z, Function.comp_def] using ((algebraMap k (S.R α)).map_vecMul Q y p).symm) (h α)
    rw [sub_eq_zero.1 ((eq (φ ∘ v)).symm.trans (funext fun p => by simpa [vecMul, dotProduct, mul_comm (v _), ← Algebra.smul_def, mul_comm (φ _)] using congr(φ ($this p))))]
    exact mem _
  · convert sum_mem fun q (_ : q ∈ univ) => Submodule.smul_mem (S.𝒜.const N α) (S.π α (S.F.vec a q)) (Submodule.subset_span ⟨_, h (S.F.cov a q), rfl⟩)
    ext p; simpa [Algebra.smul_def, mul_comm] using congr(S.π α $(S.F.sum (m p))).symm
end

variable {S} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] {K : ∀ i, S.𝒜.Sub (V i)} {t : I → ℕ} {a b : I → X.G} {f : ∀ i, Matrix (V i) (W i) X.A}

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem maps_spread (ha : ShortDeg (n ·) a) (hb : ShortDeg (n ·) b) (h : Digits₂ (n ·) f) : Maps X n (fun _ => 0) fun i => S.spread (a i) (b i) (f i) :=
  ⟨.of fun _ _ _ => S.F.push_digits _ _ (ha.comp _) (hb.comp _) ((h.seq ..).map _), fun _ _ _ => spread_apply (S := S) .. ▸ SetLike.algebraMap_mem_graded X.deg _⟩

theorem exists_projections (h : IsBundle n K) (j) : ∃ (c : ℕ) (P : ∀ i, Matrix (V i) (V i) X.A), Maps X n (fun i => (n i : ℕ) • c • S.x.deg) P ∧
    (∀ i α v, S.π α ∘ (v ᵥ* P i) ∈ K i α) ∧ ∀ i g, ∀ v ∈ sec (K i) g, v ᵥ* P i = S.x.val j ^ (c * n i) • v := by
  classical
  obtain ⟨r, g, maps, split, ker⟩ := (h.eventually_ker (.const 0)).exists
  obtain ⟨c, inv⟩ := (split.inverses (e := r • S.x.deg) maps.cast S.irr).exists
  obtain ⟨H, maps', eq⟩ := inv.out j
  refine ⟨c, fun i => S.x.val j ^ (c * n i) • 1 - g i * H i, ((Maps.scalar (.power _ (.times c)) fun _ => X.pow_mem (S.x.mem j) (c * n _)).cast).sub (maps.mul maps'), fun i α v => ker i ▸ (Chart.vecMul ..).symm.trans ?_, fun i _ v m => ?_⟩
  · simp [Matrix.sub_mul, eq]
  rw [mem_sec, ← ker] at m
  simp [vecMul_sub, vecMul_smul, ← vecMul_vecMul, (ker_iff (maps.2 i) m.1).1 m.2]

section
variable (ht : Short (n ·) t) (ha : ShortDeg (n ·) a)
include ht ha

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem tidy_tay (α) : Tidy (n ·) fun i => S.tay (V := V i) α (t i) (a i) := (S.tidy_expand α ht ha).each V

variable (big : ∀ i, S.Big (t i) (a i))
include big

omit [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V] in
theorem exists_tay (α) : ∃ s : ∀ i, _ →ₗ[S.R α] _, Tidy (n ·) (s ·) ∧ ∀ i y, S.tay (V := V i) α (t i) (a i) (s i y) = y :=
  have ⟨s, tidy, eq⟩ := S.exists_jet α ht ha big
  ⟨fun i => each _ (s i), tidy.each V, fun i y => funext fun q => congrFun (eq i (y ⟨q.1, ·⟩)) q.2⟩

theorem bundle_near (h : IsBundle n K) : IsBundle n fun i => S.near (t i) (a i) (K i) := by
  have := S.F.cardHasFewDigits_of_shortDeg ha
  obtain ⟨r, g, maps, -, ker⟩ := (h.eventually_ker (.const 0)).exists
  refine ⟨fun i => ?_, fun α => ?_⟩
  · have up : S.Big (t i) (a i + (n i : ℕ) • r • S.x.deg) := (big i).mono le_rfl le_rfl fun j => by have := S.pos j; simp; positivity
    rw [← ker, near_comap (b := a i + (n i : ℕ) • r • S.x.deg) (by simpa using maps.2 i)]
    refine .comap (fun α β g v m h => ?_) ((maps_spread ha (ha.add (.smul .refl _)) maps.1).2 i)
    simp only [mem_near_bot] at h ⊢
    exact eventually_all.2 fun p => up.sheaf α β g _ (fun _ => m _) (h p)
  · obtain ⟨s, tidy, eq⟩ := exists_tay (V := V) ht ha big α
    obtain ⟨P, p, mem, fix⟩ := ((S.T α).framed_jets ht (h.2 α)).proj
    exact (Framed.top.inf ((S.T α).framed_jets ht (h.2 α)) (tidy_tay ht ha α) tidy (by simp [eq])).congr fun _ => top_inf_eq _

theorem onto_near {N L : ∀ i, S.𝒜.Sub (W i)} (hb : ShortDeg (n ·) b) (m : ∀ i, Pure X (b i - a i) (f i)) (o : Onto n f K N L) :
    Onto n (fun i => S.spread (a i) (b i) (f i)) (fun i => S.near (t i) _ (K i)) (fun i => S.near (t i) _ (N i)) fun i => S.near (t i) _ (L i) := by
  refine ⟨fun i α _ h γ => o.le i α (h γ), fun i => near_comap (S := S) (m i) _ ▸ fun α _ h γ => o.mem i α (h γ), fun α => ?_⟩
  obtain ⟨s, tidy, eq⟩ := exists_tay (V := V) ht ha big α
  obtain ⟨r, tidy', p⟩ := o.out α
  refine ⟨fun i => s i ∘ₗ (S.T α).map _ (r i) ∘ₗ S.tay α (t i) (b i), tidy.comp (((S.T α).tidy_map ht tidy').comp (tidy_tay ht hb α)), fun i y h => ?_⟩
  simpa only [near, Submodule.mem_comap, LinearMap.comp_apply, map_sub, tay_spread (m i), eq, Shift.mem_jets, Pi.sub_apply, Shift.twist_map, forall_and] using fun γ => p i _ (h γ)
end

theorem bundle_const (ha : ShortDeg (n ·) a) (h : Framed (n ·) fun i => sec (K i) (a i)) : IsBundle n fun i => S.𝒜.const (S.lin (a i) (K i)) := by
  classical
  have := S.F.cardHasFewDigits_of_shortDeg ha
  obtain ⟨P, tidy, mem, fix⟩ := h.proj
  obtain ⟨Q, hQ, eq⟩ := Tidy.matrix (f := fun i => S.F.coord _ ∘ₗ P i ∘ₗ S.F.form _) ((S.F.tidy_coord ha).comp (tidy.comp (S.F.tidy_form ha)))
  have maps : Maps X n (fun _ => 0) fun i => (Q i).map (algebraMap k X.A) := ⟨hQ.map _, fun _ _ _ => SetLike.algebraMap_mem_graded X.deg _⟩
  have into (i α v) : S.𝒜.lin α ((Q i).map (algebraMap k X.A)) v ∈ S.𝒜.const (S.lin _ (K i)) α :=
    lin_mem (fun p => Submodule.subset_span (by exact ⟨Q i p, ⟨_, mem i _, (eq i _).symm.trans (single_one_vecMul ..)⟩, by ext; simp⟩)) v
  have same (i α) : S.𝒜.const (S.lin _ (K i)) α ≤ LinearMap.eqLocus (S.𝒜.lin α ((Q i).map (algebraMap k X.A))) .id := Submodule.span_le.2 <| by
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    exact funext fun p => by simpa [eq, S.F.form_coord _ (mem_sec.1 m).1, fix i v m, Function.comp_def] using ((algebraMap k (S.R α)).map_vecMul (Q i) (S.F.coord _ v) p).symm
  refine ⟨fun i => ?_, fun α => Framed.top.retract _ (fun _ => .id) (maps.tidy α) .id (fun i v _ => into i α v) fun i v m => ⟨trivial, same i α m⟩⟩
  convert IsSheaf.range (𝒜 := S.𝒜.1) (maps.2 i)
  exact le_antisymm (fun α v m => ⟨v, same i α m⟩) fun α _ ⟨v, e⟩ => e ▸ into i α v

theorem onto_const [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {L : ∀ i, S.𝒜.Sub (W i)} (ht : Short (n ·) t) (ha : ShortDeg (n ·) a) (hb : ShortDeg (n ·) b)
    (big : ∀ i, S.Big (t i) (a i)) (hf : Digits₂ (n ·) f) (rows : ∀ i p, f i p ∈ sec (L i) (b i - a i)) (h : IsBundle n L)
    (cover : ∀ α, Covers (n ·) (fun i => S.𝒜.lin α (f i)) (fun _ => .univ) (L · α)) :
    Onto n (fun _ => 1) (fun i => S.𝒜.const (S.lin (b i) (L i))) (fun i => S.near (t i) (b i) ⊥) fun i => S.near (t i) (b i) (L i) := by
  have o := onto_near (K := fun _ => ⊤) (N := fun _ => ⊥) ht ha big hb (fun i p => (mem_sec.1 (rows i p)).1) ⟨by simp, fun i α v _ => lin_mem (fun p => (mem_sec.1 (rows i p)).2 α) v,
    fun α => by simpa [sub_eq_zero] using (h.2 α).lift (L := fun _ => ⊤) (g := fun _ => .id) (cover α) .id fun _ _ => id⟩
  have := S.F.cardHasFewDigits_of_shortDeg ha
  refine ⟨o.le, fun i α v m => by simpa using const_le_near α m, fun α => ?_⟩
  obtain ⟨s, tidy, p⟩ := o.out α
  exact ⟨fun i => S.𝒜.lin α (S.spread _ _ (f i)) ∘ₗ s i, (Tidy.vecMul ((maps_spread ha hb hf).1.map _)).comp tidy, fun i y m => ⟨lin_mem
    (fun q => Submodule.subset_span (by exact ⟨_, ⟨_, smul_mem_sec (rows i q.1) (S.F.vec_mem _ q.2), rfl⟩, by ext; simp [spread_apply]⟩)) (s i y), by simpa using (p i y m).2⟩⟩

omit base in
theorem Above.smul {m t : ℕ} {a : X.G} (h : Above m t a) (n : ℕ+) : Above m (t * n) ((n : ℕ) • a) := fun i => by
  have := h i; have : (1 : ℤ) ≤ (n : ℕ) := mod_cast n.pos
  simp; nlinarith

theorem Above.add {m t : ℕ} {a : X.G} (h : Above m t a) (S : Setup d X) (c : ℕ) : Above m t (a + c • S.x.deg) := h.mono le_rfl le_rfl fun j => by have := S.pos j; simp; positivity

variable {V : ℕ+ → Type} [∀ n, Fintype (V n)] [slim : CardHasFewDigits (fun n : ℕ+ => n) V] {E : ∀ n, S.𝒜.Sub (V n)} {a b : X.G} {t : ℕ}

theorem Positive.onto [∀ n, DecidableEq (V n)] (h : S.Positive E a) {c : ℕ} (big : S.Big t (-(Fintype.card S.σ • S.x.deg) + c • S.x.deg)) :
    Onto (fun n => n) (fun _ => 1) (fun n => S.𝒜.const (S.lin ((n : ℕ) • (a + c • S.x.deg)) (E n))) 
      (fun n => S.near (V := V n) (t * n) ((n : ℕ) • (a + c • S.x.deg)) ⊥) fun n => S.near (t * n) _ (E n) :=
  have ⟨_, _, _, _, hf, rows, cover⟩ := h.generated
  onto_const (.times t) (.smul .refl _) (.smul .refl _) big.smul hf (fun n p => by convert rows n p using 2; module) h.bundle cover

theorem bundle_omega {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [CardHasFewDigits (n ·) V] {K N L : ∀ i, S.𝒜.Sub (V i)} (o : Onto n (fun _ => 1) K N L)
    (a : IsBundle n K) (b : IsBundle n N) : IsBundle n fun i => K i ⊓ N i := by
  convert o.bundle .one a b; ext; simp

end Setup
end Arakelov.Digit
