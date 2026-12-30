import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneChains.Wang
open Ch
variable {k Γ I W W' ι : Type} [Field k] [CommGroup Γ] [MulAction Γ I] [AddCommGroup W] [AddCommGroup W']

theorem map_cob {F : Type} [FunLike F W W'] [AddMonoidHomClass F W W'] (φ : F) (f : List I → W) (s) : φ (cob f s) = cob (fun s => φ (f s)) s := by
  induction s generalizing f <;> simp [ArtinSoluble.Z.K.cob, *]

def δ : (List I → W) →+ List I → W := .mk' cob fun f g => funext fun s => by
  induction s generalizing f g with
  | nil => simp [ArtinSoluble.Z.K.cob]
  | cons x s ih => exact (congrArg (_ - ·) (ih (fun s => f (x :: s)) fun s => g (x :: s))).trans (add_sub_add_comm ..)
@[simp] theorem δ_nil (f : List I → W) : δ f [] = 0 := rfl
theorem δ_cons (f : List I → W) (x s) : δ f (x :: s) = f s - δ (fun s => f (x :: s)) s := rfl
@[simp] theorem δδ (f : List I → W) : δ (δ f) = 0 := funext fun s => by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => show δ f s - δ (f - δ fun s => f (x :: s)) s = 0; simp [ih]
theorem δ_len {f : List I → W} {s : List I} (h : ∀ t, t.length + 1 = s.length → f t = 0) : δ f s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => rw [δ_cons, h s rfl, ih fun t e => h _ (by simpa using e), sub_zero]

def sh (γ : Γ) : (List I → W) →+ List I → W := .mk' (fun f s => f (s.map (γ • ·))) fun _ _ => rfl
theorem sh_apply (γ : Γ) (f : List I → W) (s) : sh γ f s = f (s.map (γ • ·)) := rfl
theorem sh_one (f : List I → W) : sh (1 : Γ) f = f := by ext; simp [sh_apply]
theorem sh_sh (a b : Γ) (f : List I → W) : sh a (sh b f) = sh (a * b) f := by rw [mul_comm]; ext; simp [sh_apply, mul_smul, Function.comp_def]
theorem sh_δ (γ : Γ) (f : List I → W) : sh γ (δ f) = δ (sh γ f) := funext fun s => by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => exact congrArg (_ - ·) (ih fun s => f (γ • x :: s))

variable (Γ) in
def cochainStabiliser (f : List I → W) : Subgroup Γ where
  carrier := {γ | sh γ f = f}
  one_mem' := sh_one f
  mul_mem' {a b} (h : _ = _) (k : _ = _) := show _ = _ by rw [← sh_sh, k, h]
  inv_mem' {a} (h : _ = _) := (congrArg (sh a⁻¹) h).symm.trans (by rw [sh_sh, inv_mul_cancel, sh_one])

def Inv (V : Subgroup Γ) : AddSubgroup (List I → W) where
  carrier := {f | f [] = 0 ∧ ∀ γ ∈ V, sh γ f = f}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  neg_mem' := by simp +contextual

variable {V V' : Subgroup Γ} {f : List I → W}
theorem inv_anti (h : V ≤ V') (m : f ∈ Inv V') : f ∈ Inv V := ⟨m.1, fun γ k => m.2 γ (h k)⟩
theorem inv_δ (m : f ∈ Inv V) : δ f ∈ Inv V := ⟨rfl, fun γ k => by rw [sh_δ, m.2 γ k]⟩
theorem inv_sh (u : Γ) (m : f ∈ Inv V) : sh u f ∈ Inv V := ⟨m.1, fun γ k => by rw [sh_sh, mul_comm, ← sh_sh, m.2 γ k]⟩

def IsFrame (fr : List I → Γ) : Prop := ∀ (γ : Γ) s, s ≠ [] → fr (s.map (γ • ·)) = γ * fr s

theorem exists_prim {fr : List I → Γ} (F : IsFrame fr) {u : Γ} (free : ∀ n : ℤ, u ^ n ∈ V → n = 0) (m : f ∈ Inv V) : ∃ g ∈ Inv V, sh u g = g + f := by
  obtain ⟨N, hN⟩ : ∃ N : Γ → ℤ, ∀ v ∈ V, ∀ (n : ℤ) γ, N (v * u ^ n * γ) = N γ + n := by
    have (γ : Γ) : ∃ n : ℤ, (γ : Γ ⧸ V) = (u : Γ ⧸ V) ^ n * ((γ : Γ ⧸ V) : _ ⧸ Subgroup.zpowers (u : Γ ⧸ V)).out := by
      obtain ⟨⟨_, n, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers (u : Γ ⧸ V)) γ
      exact ⟨-n, by rw [e]; simp⟩
    choose N hN using this
    refine ⟨N, fun v hv n γ => sub_eq_zero.1 (free _ ((QuotientGroup.eq_one_iff _).1 ?_))⟩
    have a := hN (v * u ^ n * γ)
    have e : ((v * u ^ n * γ : Γ) : Γ ⧸ V) = γ * (u : Γ ⧸ V) ^ n := by simp [(QuotientGroup.eq_one_iff v).2 hv, mul_comm]
    rw [e, QuotientGroup.mk_mul_of_mem _ (Subgroup.zpow_mem_zpowers _ n)] at a
    nth_rw 1 [hN γ] at a
    rw [mul_right_comm, mul_left_inj, ← zpow_add] at a
    rw [QuotientGroup.mk_zpow, zpow_sub, a, mul_inv_cancel]
  obtain ⟨A, A0, hA⟩ : ∃ A : (ℤ → W) → ℤ → W, (∀ n, A (fun _ => 0) n = 0) ∧ ∀ g n, A g (n + 1) = A g n + g n := by
    refine ⟨fun g n => ∑ i ∈ .range n.toNat, g i - ∑ i ∈ .range (-n).toNat, g (-i - 1), by simp, fun g n => ?_⟩
    beta_reduce
    rcases le_or_gt 0 n with h | h
    · rw [show (n + 1).toNat = n.toNat + 1 by omega, show (-(n + 1)).toNat = (-n).toNat by omega, Finset.sum_range_succ, Int.toNat_of_nonneg h]; abel
    · rw [show (n + 1).toNat = n.toNat by omega, show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Finset.sum_range_succ,
        show -((-(n + 1)).toNat : ℤ) - 1 = n by omega]; abel
  let g (s) := A (fun i => sh (u ^ (i - N (fr s))) f s) (N (fr s))
  have key (v) (hv : v ∈ V) (n : ℤ) (s) : sh (v * u ^ n) g s = A (fun i => sh (u ^ (i - N (fr s))) f s) (N (fr s) + n) := by
    by_cases e : s = []
    · simp [g, sh_apply, e, m.1, A0]
    rw [sh_apply]; simp only [g]
    rw [F _ _ e, hN v hv]
    congr 1; ext i
    rw [← sh_apply _ (sh _ f), sh_sh, mul_assoc, ← zpow_add, mul_comm, ← sh_sh, m.2 v hv]
    congr 3; ring_nf
  exact ⟨g, ⟨by simp [g, sh_apply, m.1, A0], fun v hv => funext fun s => by simpa using key v hv 0 s⟩,
    funext fun s => by simpa [hA, sh_one] using key 1 V.one_mem 1 s⟩

variable [Module k W] (fr : List I → Γ) (t : ι → Γ →* Multiplicative k)

def T (a : ι) : (List I → W) →+ List I → W := .mk' (fun f s => (t a (fr s)).toAdd • f s) fun _ _ => funext fun _ => smul_add ..

def cl : List ι → List I → k
  | [] => fun s => if s.length = 1 then 1 else 0
  | a :: η => δ (T fr t a (cl η))

def comb (L : List ι) (w : List ι → W) : List I → W := (L.sublists'.map fun η s => cl fr t η s • w η).sum

variable {fr t} {L : List ι}

theorem δ_tens (c : List I → k) (w : W) : δ (fun s => c s • w) = fun s => δ c s • w :=
  funext fun s => (map_cob (LinearMap.toSpanSingleton k W w) c s).symm
theorem δ_smul (c : k) (f : List I → W) : δ (c • f) = c • δ f := funext fun s => (map_cob (LinearMap.lsmul k W c) f s).symm
theorem T_smul (a) (c : k) (f : List I → W) : T fr t a (c • f) = c • T fr t a f := funext fun s => smul_comm _ c (f s)

theorem cl_nil : cl fr t [] = δ fun s => if s = [] then 1 else 0 := funext fun
  | [] => rfl
  | x :: s => by rw [δ_cons, δ_len (by simp)]; simp [cl]
@[simp] theorem δ_cl : ∀ η, δ (cl fr t η) = 0
  | [] => by rw [cl_nil, δδ]
  | _ :: _ => δδ _
theorem cl_len {η s} (h : s.length ≠ η.length + 1) : cl fr t η s = 0 := by
  induction η generalizing s with
  | nil => exact if_neg h
  | cons a η ih => exact δ_len fun t e => smul_eq_zero_of_right _ (ih (by simp at h; omega))

theorem comb_nil (w : List ι → W) : comb fr t [] w = fun s => cl fr t [] s • w [] := by simp [comb]
theorem comb_cons (a) (w : List ι → W) : comb fr t (a :: L) w = comb fr t L w + δ (T fr t a (comb fr t L fun η => w (a :: η))) := by
  simp only [comb, List.sublists'_cons, List.map_append, List.sum_append, map_list_sum, List.map_map]
  congr 3; ext1 η
  exact (δ_tens _ _).symm.trans (congrArg δ (funext fun _ => smul_assoc ..))
theorem comb_congr {w w' : List ι → W} (h : ∀ η, η.Sublist L → w η = w' η) : comb fr t L w = comb fr t L w' :=
  congrArg List.sum (List.map_congr_left fun η m => by rw [h η (List.mem_sublists'.1 m)])
@[simp] theorem δ_comb (w : List ι → W) : δ (comb fr t L w) = 0 := by
  induction L with
  | nil => ext; simp [comb_nil, δ_tens]
  | cons a L ih => simp [comb_cons, ih]

variable (fr t W) in
structure IsBase (V : Subgroup Γ) (L : List ι) : Prop where
  span : ∀ f : List I → W, f ∈ Inv V → δ f = 0 → ∃ w, ∃ b ∈ Inv V, δ b = f - comb fr t L w
  indep : ∀ (w : List ι → W), ∀ b ∈ Inv V, δ b = comb fr t L w → ∀ η, η.Sublist L → w η = 0

variable (F : IsFrame fr)
include F

theorem sh_T (a) (γ : Γ) (h : f [] = 0) : sh γ (T fr t a f) = T fr t a (sh γ f) + (t a γ).toAdd • sh γ f := funext fun s => by
  by_cases e : s = []
  · simp [T, sh_apply, e, h]
  · simp [T, sh_apply, F γ s e, add_smul, add_comm]

theorem inv_δT (a) (m : f ∈ Inv V) (c : δ f = 0) : δ (T fr t a f) ∈ Inv V :=
  ⟨rfl, fun γ h => by simp [sh_δ, sh_T F a γ m.1, m.2 γ h, δ_smul, c]⟩
theorem inv_cl (V : Subgroup Γ) : ∀ η, cl fr t η ∈ Inv V
  | [] => ⟨rfl, fun _ _ => by ext; simp [sh_apply, cl]⟩
  | a :: η => inv_δT F a (inv_cl V η) (δ_cl η)
theorem inv_comb (V : Subgroup Γ) (w : List ι → W) : comb fr t L w ∈ Inv V := by
  induction L generalizing w with
  | nil => exact ⟨by simp [comb_nil, cl], fun _ _ => by ext; simp [comb_nil, sh_apply, cl]⟩
  | cons a L ih => rw [comb_cons]; exact add_mem (ih _) (inv_δT F a (ih _) (δ_comb _))

theorem cl_swap (V : Subgroup Γ) (a b η) : ∃ z ∈ Inv V, δ z = cl fr t (a :: b :: η) + cl fr t (b :: a :: η) := by
  have m := inv_cl (t := t) F V η
  refine ⟨T fr t a (δ (T fr t b (cl fr t η))) + T fr t b (δ (T fr t a (cl fr t η))) - δ (T fr t a (T fr t b (cl fr t η))),
    ⟨by simp [T], fun γ h => ?_⟩, by simp [cl]⟩
  simp only [map_add, map_sub, sh_δ, sh_T F _ _ (δ_nil _), sh_T F _ _ m.1, sh_T F _ _ (show T fr t b (cl fr t η) [] = 0 by simp [T, m.1]), m.2 γ h,
    δ_smul, T_smul, δ_cl, smul_zero, add_zero]
  abel

theorem isBase_bot [Inhabited I] : IsBase W fr t ⊥ [] where
  span f _ c := by
    refine ⟨fun _ => f [default], (fun s => f (default :: s)) - fun s => (if s = [] then 1 else 0 : k) • f [default],
      ⟨by simp, fun γ h => by rw [Subgroup.mem_bot.1 h, sh_one]⟩, ?_⟩
    rw [map_sub, δ_tens, comb_nil, cl_nil]
    exact congrArg (· - _) (funext fun s => (sub_eq_zero.1 (congrFun c (default :: s))).symm)
  indep w b m e η h := by
    simpa [List.sublist_nil.1 h, comb_nil, cl, δ_cons, m.1] using (congrFun e [default]).symm

theorem IsBase.cons (h : IsBase W fr t V L) {a} (ha : a ∉ L) {u : Γ} (free : ∀ n : ℤ, u ^ n ∈ V → n = 0) (t0 : ∀ γ ∈ V, t a γ = 1)
    (t1 : (t a u).toAdd = 1) : IsBase W fr t (.zpowers u ⊔ V) (a :: L) := by
  have mu : u ∈ Subgroup.zpowers u ⊔ V := Subgroup.mem_sup_left (Subgroup.mem_zpowers u)
  have cu (γ : Γ) (w : List ι → W) := (inv_comb (t := t) (L := L) F ⊤ w).2 γ trivial
  have c0 (w : List ι → W) := (inv_comb (t := t) (L := L) F ⊤ w).1
  have iT (w : List ι → W) : T fr t a (comb fr t L w) ∈ Inv V := ⟨by simp [T, c0], fun γ m => by simp [sh_T F a γ (c0 w), cu, t0 γ m]⟩
  constructor
  · intro f m c
    obtain ⟨w, b, mb, e⟩ := h.span f (inv_anti le_sup_right m) c
    obtain ⟨w', b', mb', e'⟩ := h.span (sh u b - b) (sub_mem (inv_sh u mb) mb) (by simp [← sh_δ, e, cu, m.2 u mu])
    obtain ⟨g, mg, hg⟩ := exists_prim F free mb'
    have i := sub_mem (sub_mem mb (iT w')) (inv_δ mg)
    refine ⟨fun η => if a ∈ η then w' η.tail else w η, _, ⟨i.1, sup_le (c := cochainStabiliser Γ _) (Subgroup.zpowers_le.2 (show _ = _ from ?_)) i.2⟩, ?_⟩
    · simp only [map_sub, sh_T F a u (c0 _), cu, t1, one_smul, sh_δ, hg, map_add, e']; abel
    · rw [comb_cons, comb_congr (w := fun η => if a ∈ η then w' η.tail else w η) (w' := w) fun η s => if_neg fun c => ha (s.subset c)]
      simp [e, sub_sub]
  · intro w b m e
    rw [comb_cons] at e
    have i := sub_mem (inv_anti le_sup_right m) (iT fun η => w (a :: η))
    have z := h.indep w _ i (by simp [e])
    have z' : comb fr t L w = 0 := by rw [comb_congr z]; simp [comb, ← Pi.zero_def]
    obtain ⟨w', b', mb', e'⟩ := h.span _ i (by simp [e, z'])
    have := h.indep (fun η => w (a :: η)) _ (sub_mem mb' (inv_sh u mb')) (by
      simp only [map_sub, ← sh_δ, e', sh_T F a u (c0 _), cu, t1, one_smul, m.2 u mu]; abel)
    intro η s
    obtain s | ⟨η, rfl, s'⟩ := List.sublist_cons_iff.1 s
    exacts [z η s, this η s']

theorem IsBase.index (h : IsBase W fr t V' L) (le : V' ≤ V) (ix : (V'.relIndex V : k) ≠ 0) : IsBase W fr t V L := by
  refine ⟨fun f m c => ?_, fun w b m => h.indep w b (inv_anti le m)⟩
  obtain ⟨w, b, mb, e⟩ := h.span f (inv_anti le m) c
  have : Fintype (V ⧸ V'.subgroupOf V) := Subgroup.fintypeOfIndexNeZero fun e => ix (by rw [Subgroup.relIndex, e, Nat.cast_zero])
  refine ⟨w, (V'.relIndex V : k)⁻¹ • ∑ c : V ⧸ V'.subgroupOf V, sh c.out.1 b, ⟨by simp [sh_apply, mb.1], fun γ hγ => ?_⟩, ?_⟩
  · refine congrArg ((V'.relIndex V : k)⁻¹ • ·) ((map_sum (sh (I := I) (W := W) γ) _ _).trans (Fintype.sum_equiv (.mulLeft (QuotientGroup.mk ⟨γ, hγ⟩)) _ _ fun c => ?_))
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (V'.subgroupOf V) (⟨γ, hγ⟩ * c.out)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hv
    simp only [Equiv.coe_mulLeft, hv, Subgroup.coe_mul, ← sh_sh, mb.2 v.1.1 v.2]
  · rw [δ_smul, map_sum, Finset.sum_congr rfl (g := fun _ => f - comb fr t L w) fun c _ => by
      rw [← sh_δ, e]; exact (sub_mem m (inv_comb F V w)).2 _ c.out.2, Finset.sum_const, inv_smul_eq_iff₀ ix, Nat.cast_smul_eq_nsmul,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl

omit F in
structure IsDual (V : Subgroup Γ) (u : ι → Γ) (t : ι → Γ →* Multiplicative k) : Prop where
  mem : ∀ a, u a ∈ V
  one : ∀ a, (t a (u a)).toAdd = 1
  zero : ∀ a b, a ≠ b → t a (u b) = 1
  free : ∀ a (n : ℤ), u a ^ n ∈ Subgroup.closure (u '' {a}ᶜ) → n = 0
  index : ((Subgroup.closure (.range u)).relIndex V : k) ≠ 0

theorem IsDual.isBase [Inhabited I] {u : ι → Γ} (h : IsDual V u t) (nd : L.Nodup) (all : ∀ a, a ∈ L) : IsBase W fr t V L := by
  refine .index F ?_ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 h.mem)) h.index
  suffices IsBase W fr t (.closure (u '' {a | a ∈ L})) L by simpa [all] using this
  clear all
  induction L with
  | nil => simpa using isBase_bot F
  | cons a L ih =>
    obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
    have := (ih nd).cons F ha (u := u a) (fun n m => h.free a n (Subgroup.closure_mono (Set.image_mono (by simpa using ha)) m))
      ((Subgroup.closure_le (t a).ker).2 (Set.image_subset_iff.2 fun b hb => h.zero a b fun e => ha (e ▸ hb))) (h.one a)
    rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union, ← Set.image_singleton, ← Set.image_union] at this
    convert this using 3; ext; simp

end ArtinAllFields.Zeta.RankOneChains.Wang
