import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMapDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary

noncomputable section
open Matrix Function
namespace ArtinSoluble.L.Op.Slant
open Z.K
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
variable {K : Type} [Field K] [NumberField K] {N r : ℕ} {R δ δ' δ'' A B I I' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] [Fintype δ''] [DecidableEq δ'']
  {L : Level K N R δ} {L' : Level K N R δ'} {L'' : Level K N R δ''} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} {k : Ker K N R δ δ'} {η : AdelicCochain K N R δ'}

@[simp] theorem eilenbergZilber_nil_left (c : List (I × I') → A) (t) : ez c [] t = 0 := by rw [ez]
@[simp] theorem eilenbergZilber_nil_right (c : List (I × I') → A) (s) : ez c s [] = 0 := by cases s <;> rw [ez]

def len (n : ℕ) (s : List I) : ℤ := if s.length = n then 1 else 0

theorem eilenbergZilber_cons_cons (c : List (I × I') → A) (x s y t) : ez c (x :: s) (y :: t) = len 0 s • len 0 t • c [(x, y)] +
    ez (fun r => c ((x, y) :: r)) s (y :: t) + (-1 : ℤ) ^ s.length • ez (fun r => c ((x, y) :: r)) (x :: s) t := by
  rw [ez]; cases s <;> cases t <;> simp [len]

theorem cob_len (a : A) (s : List I) : cob (fun u => len 0 u • a) s = len 1 s • a := by cases s <;> simp [cob_cons, len]

theorem cob_sign (c : List I → A) (s) : cob (fun u => (-1 : ℤ) ^ u.length • c u) s = -(-1 : ℤ) ^ s.length • cob c s :=
  (cob_congr fun t _ e => by simp [← e, pow_succ]).trans (cob_smul _)

theorem exists_ez_eq_sum_zsmul (s : List I) (t : List I') : ∃ (J : Type) (_ : Fintype J) (m : J → ℤ) (r : J → List (I × I')),
    (∀ j, t ≠ [] ∧ (r j).map Prod.snd ⊆ t) ∧ ∀ (A : Type) [AddCommGroup A] (c : _ → A), ez c s t = ∑ j, m j • c (r j) := by
  induction s generalizing t with
  | nil => exact ⟨Empty, inferInstance, 0, nofun, nofun, by simp⟩
  | cons x s ih =>
    induction t with
    | nil => exact ⟨Empty, inferInstance, 0, nofun, nofun, by simp⟩
    | cons y t ih' =>
      obtain ⟨J, _, m, r, h, e⟩ := ih (y :: t)
      obtain ⟨J', _, m', r', h', e'⟩ := ih'
      refine ⟨Unit ⊕ J ⊕ J', inferInstance, Sum.elim (fun _ => len 0 s * len 0 t) (Sum.elim m fun j => (-1) ^ s.length * m' j),
        fun j => (x, y) :: Sum.elim (fun _ => []) (Sum.elim r r') j, ?_, by simp [eilenbergZilber_cons_cons, e, e', mul_smul, Finset.smul_sum, add_assoc]⟩
      rintro (_ | j | j)
      exacts [by simp, by simp [(h j).2], by simp [(h' j).2]]

theorem eilenbergZilber_sub (c c' : List (I × I') → A) (s t) : ez (fun r => c r - c' r) s t = ez c s t - ez c' s t := by
  obtain ⟨J, _, m, r, -, e⟩ := exists_ez_eq_sum_zsmul s t; simp [e, smul_sub]

theorem map_eilenbergZilber (g : A →+ B) (c : List (I × I') → A) (s t) : g (ez c s t) = ez (fun r => g (c r)) s t := by
  obtain ⟨J, _, m, r, -, e⟩ := exists_ez_eq_sum_zsmul s t; simp [e]

theorem ez_eq_zero_of_vanish_on_subset {c : List (I × I') → A} {s t} (h : ∀ r, .map Prod.snd r ⊆ t → c r = 0) : ez c s t = 0 := by
  obtain ⟨J, _, m, r, l, e⟩ := exists_ez_eq_sum_zsmul s t; simp [e, h _ (l _).2]

theorem eilenbergZilber_sum {X : Type} (S : Finset X) (c : X → List (I × I') → A) (s t) : ez (fun r => ∑ x ∈ S, c x r) s t = ∑ x ∈ S, ez (c x) s t := by
  obtain ⟨J, _, m, r, -, e⟩ := exists_ez_eq_sum_zsmul s t
  simp only [e, Finset.smul_sum]; exact Finset.sum_comm

theorem eilenbergZilber_coboundary₂ (c : List (I × I') → A) (s t) :
    ez (cob c) s t = len 1 s • len 1 t • c [] + cob (ez c · t) s - (-1 : ℤ) ^ s.length • cob (ez c s ·) t := by
  induction s generalizing t c with
  | nil => simp [len]
  | cons x s ih =>
    induction t generalizing c with
    | nil => simp [len]
    | cons y t ih' =>
      have l : ∀ {I : Type} (x : I) s, len 1 (x :: s) = len 0 s := by simp [len]
      simp only [eilenbergZilber_cons_cons, cob_cons, eilenbergZilber_sub, ih, ih', cob_add, cob_smul, cob_len, cob_sign, cob_nil, l, List.length_cons]
      module

theorem eilenbergZilber_map_map (f : I → I) (g : I' → I') (c : List (I × I') → A) (s t) :
    ez c (.map f s) (.map g t) = ez (fun r => c (r.map (Prod.map f g))) s t := by
  induction s generalizing t c with
  | nil => simp
  | cons x s ih =>
    induction t generalizing c with
    | nil => simp
    | cons y t ih' =>
      rw [List.map_cons, List.map_cons, eilenbergZilber_cons_cons, ← List.map_cons (f := f), ← List.map_cons (f := g), ih, ih', eilenbergZilber_cons_cons]; simp [len]

theorem cob_cut (b : List I → List I → A) (h : ∀ u, b u [] = 0) (m : ℕ) (t) : cob (fun t => b (t.take (m + 1)) (t.drop m)) t =
    cob (b · (t.drop (m + 1))) (t.take (m + 2)) + (-1 : ℤ) ^ m • cob (b (t.take (m + 1))) (t.drop m) := by
  induction m generalizing b t with
  | zero => rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [cob_cons, h]
  | succ m ih =>
    rcases t with _ | ⟨x, t⟩
    · simp
    simp only [cob_cons, List.take_succ_cons, List.drop_succ_cons, ih (fun u => b (x :: u)) fun _ => h _]
    module

theorem cob_vec (e : List I → δ' → R) (M : Matrix δ' δ R) (s) : cob (fun u => e u ᵥ* M) s = cob e s ᵥ* M := (map_cob M.vecMulLinear e s).symm

def q (m : ℕ) (k : Ker K N R δ δ') (e : List (GL (Fin N) K) → δ' → R) (s t : List (GL (Fin N) K)) (a a' : FiniteAdelicGeneralLinear₂ K N) : δ → R :=
  e (t.take (m + 1)) ᵥ* ez k s (t.drop m) a a'

theorem vecMul_eilenbergZilber (v : δ' → R) (s t a a') : v ᵥ* ez k s t a a' = ez (fun r => v ᵥ* k r a a') s t :=
  map_eilenbergZilber (.mk' (fun M : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ R => v ᵥ* M a a') fun _ _ => vecMul_add ..) k s t

theorem ez_vecMul (c : List (I × I') → δ' → R) (M : Matrix δ' δ R) (s t) : ez c s t ᵥ* M = ez (c · ᵥ* M) s t := map_eilenbergZilber M.vecMulLinear.toAddMonoidHom c s t

@[simp] theorem q_nil (m e t a a') : q m k e [] t a a' = 0 := by simp [q]
@[simp] theorem q_zero (m e s t a a') : q m (0 : Ker K N R δ δ') e s t a a' = 0 := by simp [q, ez_eq_zero_of_vanish_on_subset (c := (0 : Ker K N R δ δ')) fun _ _ => rfl]

theorem leibniz (h : k [] = 0) (m e s t a a') : cob (q m k e s · a a') t = q (m + 1) k (cob e) s t a a' +
    (-1 : ℤ) ^ (m + s.length) • (cob (q m k e · t a a') s - q m (cob k) e s t a a') := by
  have d : ∀ v r, v ᵥ* cob k r a a' = cob (v ᵥ* k · a a') r := fun v =>
    map_cob (AddMonoidHom.mk' (fun M : FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ R => v ᵥ* M a a') fun _ _ => vecMul_add ..) k
  unfold q
  rw [cob_cut (fun u t => e u ᵥ* ez k s t a a') (by simp), cob_vec]
  simp only [vecMul_eilenbergZilber, d]
  simp only [eilenbergZilber_coboundary₂, h, Pi.zero_apply, vecMul_zero, pow_add]
  rcases neg_one_pow_eq_or ℤ s.length with e | e <;> rw [e] <;> module

theorem map_integ (g : A →+ B) (f : Chain K N) (c) : g (integ f c) = integ f fun t a => g (c t a) := by simp [integ, Finsupp.sum]

theorem cap_eq (f : Chain K N) (k : Ker K N R δ δ') (η s a) :
    cap f k η s a = (-1 : ℤ) ^ s.length • integ f fun t a' => q (s.length - 1) k (η · a') s t a a' := by
  cases s
  · simp [cap]
  · rfl

variable (L) in
def co : Submodule R (AdelicCochain K N R δ) where
  carrier := {η | L.IsCo η}
  zero_mem' := ⟨rfl, by simp, by simp⟩
  add_mem' a b := ⟨by simp [a.nil, b.nil], by simp [a.left, b.left], fun u => by simp [a.right, b.right, add_vecMul]⟩
  smul_mem' c _ a := ⟨by simp [a.nil], by simp [a.left], fun u => by simp [a.right, smul_vecMul]⟩

variable (L L') in
def null : AddSubgroup (AdelicCochain K N R δ' → AdelicCochain K N R δ) := .ofSub {F | NullHtpy L L' F}
  ⟨0, 0, fun _ _ => ⟨(co L).zero_mem, by simp only [LinearMap.zero_apply, ← cobHom_apply, map_zero, add_zero]; rfl⟩⟩ fun F ⟨D, h⟩ F' ⟨D', h'⟩ =>
    ⟨D - D', fun η m => ⟨(co L).sub_mem (h η m).1 (h' η m).1, by
      simp only [Pi.add_apply, Pi.neg_apply, (h η m).2, (h' η m).2, LinearMap.sub_apply, ← cobHom_apply, map_sub]; abel⟩⟩

theorem null_congr {F F'} (h : F ∈ null L L') (e : ∀ η, L'.IsCo η → ∀ s a, F' η s a = F η s a) : NullHtpy L L' F' :=
  let ⟨D, h⟩ := h; ⟨D, fun η m => ⟨(h η m).1, (funext₂ (e η m)).trans (h η m).2⟩⟩

variable (hk : IsKer L L' r k)
include hk

theorem q_co (m : ℕ → ℕ) (e t a') : L.IsCo fun s a => (-1 : ℤ) ^ s.length • q (m s.length) k e s t a a' where
  nil := by simp [Pi.zero_def]
  left γ s a := by
    simp only [List.length_map, q, vecMul_eilenbergZilber]
    conv_lhs => rw [← (t.drop _).map_id, eilenbergZilber_map_map]
    congr! 4 with r
    rw [← hk.left (γ, 1) r a a']; simp [Prod.map_def, Prod.mul_def]
  right u s a := by simp only [q, vecMul_eilenbergZilber, smul_vecMul, ez_vecMul, vecMul_vecMul, ← hk.right u 1, map_one, Matrix.one_mul, OneMemClass.coe_one, mul_one]

theorem q_rel {t} (h : ¬ Spans t) (m e s a a') : q m k e s t a a' = 0 := by
  rw [q, ez_eq_zero_of_vanish_on_subset fun r le => hk.rel r fun sp => h fun x hx => sp x fun γ m => hx γ (List.mem_of_mem_drop (le m))]; exact vecMul_zero _

theorem q_inv {e e'} (γ) (u : L'.U) (h : ∀ t, e' (.map (γ * ·) t) = e t ᵥ* L'.σ u) (m s t a a') :
    q m k e' s (.map (γ * ·) t) a (iK K N γ * a' * u) = q m k e s t a a' := by
  rw [q, q, vecMul_eilenbergZilber, vecMul_eilenbergZilber, ← List.map_take, ← List.map_drop, h]
  conv_lhs => rw [← s.map_id, eilenbergZilber_map_map]
  simp only [vecMul_vecMul]
  congr! 3 with r
  have := hk.right 1 u
  simp only [map_one, Matrix.mul_one, OneMemClass.coe_one, mul_one] at this
  rw [this, ← hk.left (1, γ) r a a']; simp [Prod.map_def, Prod.mul_def]

theorem isCo_cap (f : Chain K N) (η) : L.IsCo (cap f k η) := by
  refine (congrArg L.IsCo (funext₂ fun s a => ?_)).mp
    ((co L).sum_mem (t := f.support) fun x _ => zsmul_mem (q_co hk (· - 1) (η · x.2) x.1 x.2) (f x))
  simp only [cap_eq, integ, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_comm (f _)]

theorem stokes (hf : IsFund f) (hη : L'.IsCo η) (m s a) : (integ (f L'.U) fun t a' => cob (q m k (η · a') s · a a') t) = 0 := by
  simpa only [integ, cob_apply] using hf.stokes _ L'.neat _ (fun t a' => q m k (η · a') s t a a') (fun t h => funext fun _ => q_rel hk h ..)
    fun γ t a' u hu => q_inv hk γ ⟨u, hu⟩ (fun t => (hη.right ⟨u, hu⟩ ..).trans (by rw [hη.left])) ..

theorem cob_cap (closed : cob k = 0) (hf : IsFund f) (hη : L'.IsCo η) : cob (cap (f L'.U) k η) = cap (f L'.U) k (cob η) := by
  have k0 : k [] = 0 := by simpa [cob_cons] using congrFun closed [1]
  funext s a
  obtain rfl | ⟨x, rfl⟩ | ⟨m, e⟩ : s = [] ∨ (∃ x, s = [x]) ∨ ∃ m, s.length = m + 2 := by rcases s with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp
  · simp [cap, integ]
  · have : ∀ t, cob η (.take 1 t) = 0 := fun t => by cases t <;> simp [cob_cons, hη.nil]
    simp [cob_cons, cap, integ, this]
  have st := stokes hk hf hη m s a
  simp only [leibniz k0, closed, q_zero, sub_zero, (show Even (m + s.length) from ⟨m + 1, by omega⟩).neg_one_pow, one_smul, integ, Finsupp.sum,
    smul_add, Finset.sum_add_distrib] at st
  rw [cob_apply, cob_congr fun t _ l => (cap_eq ..).trans (congrArg (fun n => (-1 : ℤ) ^ n • integ (f L'.U) fun u a' => q (n - 1) k (η · a') t u a a')
    (show t.length = m + 1 by omega))]
  simp only [cap_eq, e, integ, Finsupp.sum, cob_smul, cob_sum, cob_apply, Nat.add_one_sub_one]
  linear_combination (norm := module) (-1 : ℤ) ^ (m + 1) • st

theorem atom (k0 : k [] = 0) (M : Matrix δ'' δ' R) (t a' a'') : (fun η s a => (-1 : ℤ) ^ s.length •
    (cob (q (s.length - 1) k (η · a'' ᵥ* M) s · a a') t - q (s.length - 1) (cob k) (η · a'' ᵥ* M) s t a a')) ∈ null L L'' := by
  refine ⟨⟨⟨fun η s a => (-1 : ℤ) ^ s.length • q s.length k (η · a'' ᵥ* M) s t a a', fun _ _ => funext₂ fun s a => ?_⟩, fun c _ => funext₂ fun s a => ?_⟩,
    fun η _ => ⟨q_co hk id (η · a'' ᵥ* M) t a', funext₂ fun s a => ?_⟩⟩
  · simp only [q, Pi.add_apply, add_vecMul, smul_add]
  · simp only [q, Pi.smul_apply, smul_vecMul, RingHom.id_apply, smul_comm c]
  rcases s with _ | ⟨x, s⟩
  · simp
  have e : cob (fun u => q u.length k (η · a'' ᵥ* M) u t a a') (x :: s) = cob (q s.length k (η · a'' ᵥ* M) · t a a') (x :: s) :=
    cob_congr fun _ _ l => by rw [Nat.succ_injective l]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, cob_apply, cob_sign, e, leibniz k0, List.length_cons, Nat.add_sub_cancel, ← cob_vec,
    (show Odd (s.length + (s.length + 1)) from ⟨s.length, by omega⟩).neg_one_pow]
  module

theorem nullHtpy [NeZero N] (hf : IsFund f) : NullHtpy L L' (cap (f L'.U) (cob k)) := by
  have k0 : k [] = 0 := hk.rel _ fun h => one_ne_zero (h 1 (by simp))
  refine null_congr (neg_mem (sum_mem (t := (f L'.U).support) fun x _ => zsmul_mem (atom hk k0 1 x.1 x.2 x.2) (f L'.U x))) fun η hη s a => ?_
  have st := stokes hk hf hη (s.length - 1) s a
  simp only [cap_eq, integ, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, ← Finset.smul_sum, smul_comm (f _ _), vecMul_one,
    smul_sub, Finset.sum_sub_distrib] at st ⊢
  rw [st]; module

end ArtinSoluble.L.Op.Slant
