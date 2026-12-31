import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Basic
namespace ArtinSoluble.L.Purity₂.WreathDefect
open PreBlocks
variable {k Γ ι W : Type} [Field k] [Group Γ] [AddCommGroup W] [Module k W] {B : Blocks k Γ} {N M L : Subgroup Γ} {χ ν ψ : Γ → kˣ}
  {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {h : B.S} {x e e' : B.Pt} {f : B.Pt → k} {φ φ' : B.X → k} {l m : Γ}

def hom (h : IsChar L χ) : L →* kˣ := .mk' (fun g => χ g) fun a b => h _ a.2 _ b.2

theorem char_conj (h : IsChar L χ) (hl : l ∈ L) (hm : m ∈ L) : χ (l * m * l⁻¹) = χ m := by
  change hom h (⟨l, hl⟩ * ⟨m, hm⟩ * ⟨l, hl⟩⁻¹) = hom h ⟨m, hm⟩
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem charOf_one : CharOf N M (1 : Γ → kˣ) := ⟨fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩

theorem reach_top [Group.IsNilpotent Γ] (H : Subgroup Γ) : Reach ⊤ H := by
  obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent Γ
  rw [← sup_top_eq H, ← hn]; clear hn
  induction n with
  | zero => rw [Subgroup.upperCentralSeries_zero, sup_bot_eq]; exact .refl
  | succ n ih =>
    refine .head ⟨sup_le_sup_left (Subgroup.upperCentralSeries_mono Γ n.le_succ) _, Subgroup.commutator_le.2 fun x hx y hy => ?_⟩ ih
    obtain ⟨a, ha, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    obtain ⟨b, hb, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hy
    have hz := Subgroup.mem_sup_right (S := H) (Subgroup.mem_upperCentralSeries_succ_iff.1 hz (b * w))
    have hw := Subgroup.mem_sup_right (S := H) (Subgroup.mem_upperCentralSeries_succ_iff.1 hw a⁻¹)
    have ha := Subgroup.mem_sup_left (T := Subgroup.upperCentralSeries Γ n) ha
    have hb := Subgroup.mem_sup_left (T := Subgroup.upperCentralSeries Γ n) hb
    convert mul_mem (mul_mem (mul_mem ha hz) (mul_mem hb hw)) (inv_mem (mul_mem hb ha)) using 1
    simp only [commutatorElement_def]; group

theorem reach_of_pow {p : ℕ} (hp : p.Prime) (gal : Galois N L) (pg : ∃ n, N.relIndex L = p ^ n) (h1 : N ≤ M) (h2 : M ≤ L) : Reach L M := by
  obtain ⟨n, e⟩ := pg
  have := Fact.mk hp
  have : (N.subgroupOf L).Normal := ⟨fun x h g => gal.2 g g.2 x h⟩
  have : Finite (L ⧸ N.subgroupOf L) := Nat.finite_of_card_ne_zero (e.trans_ne (NeZero.ne _))
  have := (IsPGroup.of_card (G := L ⧸ N.subgroupOf L) e).isNilpotent
  suffices ∀ H : Subgroup _, Reach L ((H.comap (QuotientGroup.mk' (N.subgroupOf L))).map L.subtype) by
    have := this ((M.subgroupOf L).map (QuotientGroup.mk' _))
    rwa [Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact fun _ h => h1 h), Subgroup.map_subgroupOf_eq_of_le h2] at this
  intro H
  induction reach_top H with
  | refl => rw [Subgroup.comap_top, ← MonoidHom.range_eq_map, L.range_subtype]; exact .refl
  | tail _ s ih =>
    refine .tail ih ⟨Subgroup.map_mono (Subgroup.comap_mono s.1), Subgroup.commutator_le.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b * a⁻¹ * b⁻¹, Subgroup.commutator_le.1 s.2 _ ha _ hb, rfl⟩

theorem exists_lists [CharZero k] [IsAlgClosed k] [N.FiniteIndex] (le : N ≤ M) (ab : ⁅M, M⁆ ≤ N) (ν : Γ → kˣ) : ∃ (ι : Type) (_ : Fintype ι) (θ : ι → Γ → kˣ),
    Lists N M θ ∧ (∀ i, ∀ g ∉ M, θ i g = ν g) ∧ ∀ η, CharOf N M η → ∃ i, ∀ g ∈ M, θ i g = η g := by
  classical
  have cm (a b : M) : a * b * a⁻¹ * b⁻¹ ∈ N.subgroupOf M := Subgroup.commutator_le.1 ab _ a.2 _ b.2
  have : (N.subgroupOf M).Normal := ⟨fun x h g => by simpa using mul_mem (cm g x) h⟩
  let : CommGroup (M ⧸ N.subgroupOf M) := { mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun a b =>
    (QuotientGroup.eq (a := a * b) (b := b * a)).2 (by simpa [mul_assoc] using cm b⁻¹ a⁻¹) }
  have := Fintype.ofFinite (M ⧸ N.subgroupOf M →* kˣ)
  refine ⟨M ⧸ N.subgroupOf M →* kˣ, this, fun i g => if h : g ∈ M then i (⟨g, h⟩ : M) else ν g, ⟨le, fun i => ⟨fun a ha b hb => ?_, fun g hg => ?_⟩,
    fun i j h => MonoidHom.ext (QuotientGroup.mk_surjective.forall.2 fun g => by simpa using h g g.2), ?_⟩, fun _ _ h => dif_neg h,
    fun η h => ⟨QuotientGroup.lift _ (hom h.1) fun g => h.2 g, fun g hg => dif_pos hg⟩⟩
  · simp only [ha, hb, mul_mem ha hb, dite_true, ← map_mul]; rfl
  · rw [dif_pos (le hg), (QuotientGroup.eq_one_iff (N := N.subgroupOf M) ⟨g, le hg⟩).2 hg, map_one]
  · exact Fintype.card_eq_nat_card.trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (M ⧸ N.subgroupOf M) k)

variable (W N χ h) in
def vecs : Submodule k (B.X → W) where
  carrier := {u | Eig N χ u ∧ B.VanishesOutsideSlots (orb N h) u}
  zero_mem' := ⟨fun _ _ _ => (smul_zero _).symm, fun _ _ => rfl⟩
  add_mem' a b := ⟨fun l m r => by simp [a.1 l m r, b.1 l m r], fun r n => by simp [a.2 r n, b.2 r n]⟩
  smul_mem' c _ a := ⟨fun l m r => (congrArg (c • ·) (a.1 l m r)).trans (smul_comm _ _ _), fun r n => by simp [a.2 r n]⟩

theorem row_iff : B.IsRow N χ h φ ↔ φ ∈ vecs k N χ⁻¹ h := ⟨fun a => ⟨a.1, a.2⟩, fun a => ⟨a.1, a.2⟩⟩
theorem col_iff : B.IsCol N χ h e ↔ e ∈ B.cols ⊓ vecs B.V N χ h := ⟨fun a => ⟨a.1, a.2, a.3⟩, fun a => ⟨a.1, a.2.1, a.2.2⟩⟩
theorem smul_mem_directions_singleton (a : B.IsRow N χ h φ) (b : B.IsCol N χ h e) : φ • e ∈ B.dirs N χ {h} := Submodule.subset_span ⟨h, rfl, φ, e, a, b, rfl⟩
theorem inv_add (hx : Inv N x) {T} (m : e ∈ B.dirs N χ T) : Inv N (x + e) := (pts B N).add_mem hx (dirs_le_pts m)

theorem row_sum [Fintype ι] {φ : ι → B.X → k} (H : ∀ i, B.IsRow N χ h (φ i)) (a : ι → k) : B.IsRow N χ h (∑ i, a i • φ i) :=
  row_iff.2 (sum_mem fun i _ => Submodule.smul_mem _ _ (row_iff.1 (H i)))
theorem col_sum [Fintype ι] {e : ι → B.Pt} (H : ∀ i, B.IsCol N χ h (e i)) (a : ι → k) : B.IsCol N χ h (∑ i, a i • e i) :=
  col_iff.2 (sum_mem fun i _ => Submodule.smul_mem _ _ (col_iff.1 (H i)))

def ActsByScalar₄ (l : Γ) (c : k) (u : B.X → W) : Prop := ∀ r, u (l • r) = c • u r

def stab (φ : B.X → k) (e : B.Pt) : Subgroup Γ where
  carrier := {l | ∃ c : kˣ, ActsByScalar₄ l c⁻¹.1 φ ∧ ActsByScalar₄ l c.1 e}
  one_mem' := ⟨1, by simp [ActsByScalar₄]⟩
  mul_mem' := fun ⟨c, a, b⟩ ⟨d, a', b'⟩ => ⟨c * d, fun r => by rw [mul_smul, a, a', mul_inv, smul_smul]; rfl, fun r => by rw [mul_smul, b, b', smul_smul]; rfl⟩
  inv_mem' := fun {l} ⟨c, a, b⟩ => ⟨c⁻¹, (MulAction.surjective l).forall.2 fun r => by simp [a r], (MulAction.surjective l).forall.2 fun r => by simp [b r]⟩

theorem ev_unique {c d : k} (ne : e ≠ 0) (a : ActsByScalar₄ l c e) (b : ActsByScalar₄ l d e) : c = d :=
  let ⟨r, n⟩ := Function.ne_iff.1 ne; smul_left_injective k n ((a r).symm.trans (b r))

variable [CharZero k]

theorem affine_sum [Fintype ι] (U : Submodule k W) (g : W → k) (H : ∀ a ∈ U, ∀ b ∈ U, ∀ t : k, g (a + t • b) = g a + t * (g (a + b) - g a))
    {u : ι → W} (m : ∀ i, u i ∈ U) (c : ι → k) : g (∑ i, c i • u i) - g 0 = ∑ i, c i * (g (u i) - g 0) := by
  have H0 := H 0 U.zero_mem
  simp only [zero_add] at H0
  let Λ : U →ₗ[k] k := ⟨⟨fun a => g a - g 0, fun a b => by
    have := H a a.2 _ (sub_mem b.2 a.2) 2⁻¹
    rw [show a.1 + (2⁻¹ : k) • (b.1 - a.1) = (2⁻¹ : k) • (a.1 + b.1) by module, H0 _ (add_mem a.2 b.2), add_sub_cancel] at this
    push_cast; linear_combination 2 * this⟩, fun t a => by simp [H0]⟩
  have := map_sum Λ (fun i => c i • ⟨u i, m i⟩) .univ
  simp only [Λ.map_smul] at this
  simpa [Λ, -map_sum] using this

def lin (f : B.Pt → k) (x : B.Pt) (φ : B.X → k) (e : B.Pt) : k := f (x + φ • e) - f x

theorem lin_sum [Fintype ι] (hf : B.IsForm N χ f) (hx : Inv N x) {φ : ι → B.X → k} {e : ι → B.Pt} (r : ∀ i, B.IsRow N χ h (φ i)) (c : ∀ i, B.IsCol N χ h (e i))
    (a b : ι → k) : lin f x (∑ i, a i • φ i) (∑ i, b i • e i) = ∑ i, ∑ j, a i * b j * lin f x (φ i) (e j) := by
  have h1 := affine_sum _ (fun u : B.X → k => f (x + u • ∑ i, b i • e i)) (fun u hu v hv t => by
    simpa only [add_smul, add_assoc, smul_assoc] using hf.affine _ h _ _ (inv_add hx (smul_mem_directions_singleton (row_iff.2 hu) (col_sum c b))) (row_iff.2 hv) (col_sum c b) t)
    (fun i => row_iff.1 (r i)) a
  have h2 (i) := affine_sum _ (fun u : B.Pt => f (x + φ i • u)) (fun u hu v hv t => by
    simpa only [smul_add, add_assoc, smul_comm t (φ i)] using hf.affine _ h _ _ (inv_add hx (smul_mem_directions_singleton (r i) (col_iff.2 hu))) (r i) (col_iff.2 hv) t)
    (fun i => col_iff.1 (c i)) b
  simp only [zero_smul, smul_zero, add_zero] at h1 h2
  simp only [lin, h1, h2, Finset.mul_sum, mul_assoc]

omit [CharZero k] in
theorem defect_symm : defect f x φ φ' e e' = defect f x φ' φ e' e := by simp only [defect, mix, add_right_comm x (φ • e)]; ring

theorem defect_sum [Fintype ι] [Inhabited ι] (hf : B.IsForm N χ f) (hx : Inv N x) {φ φ' : ι → B.X → k} {e e' : ι → B.Pt} (r : ∀ i, B.IsRow N χ h (φ i))
    (c : ∀ i, B.IsCol N χ h (e i)) (r' : ∀ i, B.IsRow N χ h (φ' i)) (c' : ∀ i, B.IsCol N χ h (e' i)) (a b a' b' : ι → k) :
    defect f x (∑ i, a i • φ i) (∑ i, a' i • φ' i) (∑ i, b i • e i) (∑ i, b' i • e' i) =
      ∑ i, ∑ j, a i * b j * ∑ i', ∑ j', a' i' * b' j' * defect f x (φ i) (φ' i') (e j) (e' j') := by
  classical
  have key {φ : ι → B.X → k} {e : ι → B.Pt} {φ' e'} (r : ∀ i, B.IsRow N χ h (φ i)) (c : ∀ i, B.IsCol N χ h (e i)) (r' : B.IsRow N χ h φ') (c' : B.IsCol N χ h e')
      (a b : ι → k) : defect f x (∑ i, a i • φ i) φ' (∑ i, b i • e i) e' = ∑ i, ∑ j, a i * b j * defect f x φ' (φ i) e' (e j) := by
    have eq (φ e) : defect f x φ' φ e' e = f x * lin f (x + φ' • e') φ e - f (x + φ' • e') * lin f x φ e + lin f x φ e' * lin f x φ' e := by
      simp only [defect, mix, lin]; ring
    have h1 : lin f x (∑ i, a i • φ i) e' = ∑ i, a i * lin f x (φ i) e' := by simpa using lin_sum hf hx r (fun _ => c') a fun i => if i = default then 1 else 0
    have h2 : lin f x φ' (∑ i, b i • e i) = ∑ i, b i * lin f x φ' (e i) := by simpa using lin_sum hf hx (fun _ => r') c (fun i => if i = default then 1 else 0) b
    rw [defect_symm, eq, h1, h2, lin_sum hf hx r c, lin_sum hf (inv_add hx (smul_mem_directions_singleton r' c')) r c, Finset.sum_mul_sum]
    simp only [eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr! 2; ring
  simp only [key r c (row_sum r' a') (col_sum c' b'), fun i j => key r' c' (r i) (c j)]

theorem defect_alt (hf : B.IsForm N χ f) (hx : Inv N x) (r : B.IsRow N χ h φ) (c : B.IsCol N χ h e) (r' : B.IsRow N χ h φ') (c' : B.IsCol N χ h e') :
    defect f x φ φ' e e' + defect f x φ' φ e e' = 0 := by
  have z {φ} (r : B.IsRow N χ h φ) : defect f x φ φ e e' = 0 := by
    have := lin_sum (e := ![e, e']) hf hx (fun _ => r) (Fin.forall_fin_two.2 ⟨c, c'⟩) ![1, 0] 1
    simp [lin, ← add_assoc] at this
    simp only [defect, mix]; linear_combination f x * this
  have R : ∀ i, B.IsRow N χ h (![φ, φ'] i) := Fin.forall_fin_two.2 ⟨r, r'⟩
  simpa [z r, z r', z (row_iff.2 (add_mem (row_iff.1 r) (row_iff.1 r')))] using (defect_sum hf hx R (fun _ => c) R (fun _ => c') 1 ![1, 0] 1 ![1, 0]).symm

variable (t : B.Tower N L χ F)
include t

omit [CharZero k] in
theorem top : B.IsForm N χ (F N 1) := mul_one χ ▸ t.isForm N 1 le_rfl t.reach charOf_one

omit [CharZero k] in
theorem top_conj (hl : l ∈ L) (hx : Inv N x) {y} (e : ∀ r, x (l • r) = y r) : F N 1 y = F N 1 x := by
  rw [← t.conj N 1 le_rfl t.reach charOf_one l⁻¹ (inv_mem hl) (fun m h => ⟨t.galois.2 _ (inv_mem hl) m h, rfl⟩) x hx]
  exact congrArg _ (funext fun r => by rw [tr, inv_inv, e])

theorem defect_conj (hl : l ∈ L) (hx : Inv L x) (r : B.IsRow N χ h φ) (c : B.IsCol N χ h e) (r' : B.IsRow N χ h φ') (c' : B.IsCol N χ h e') :
    defect (F N 1) x (fun r => φ (l • r)) (fun r => φ' (l • r)) (fun r => e (l • r)) (fun r => e' (l • r)) = defect (F N 1) x φ φ' e e' := by
  have hN : Inv N x := fun l m => hx l (t.galois.1 m)
  have key {d} (m : d ∈ B.dirs N χ {h}) : F N 1 (x + fun r => d (l • r)) = F N 1 (x + d) := top_conj t hl (inv_add hN m) fun r => by simp [hx l hl r]
  simp only [defect, mix, add_assoc x]
  rw [← key (smul_mem_directions_singleton r c), ← key (smul_mem_directions_singleton r' c), ← key (smul_mem_directions_singleton r c'), ← key (smul_mem_directions_singleton r' c'), ← key (add_mem (smul_mem_directions_singleton r c) (smul_mem_directions_singleton r' c'))]; rfl

theorem defect_weight (hl : l ∈ L) (hx : Inv L x) (r : B.IsRow N χ h φ) (c : B.IsCol N χ h e) (r' : B.IsRow N χ h φ') (c' : B.IsCol N χ h e') {a b a' b' : k}
    (h1 : ActsByScalar₄ l a φ) (h2 : ActsByScalar₄ l b e) (h3 : ActsByScalar₄ l a' φ') (h4 : ActsByScalar₄ l b' e') (ne : defect (F N 1) x φ φ' e e' ≠ 0) : a * b * (a' * b') = 1 := by
  have s := defect_sum (ι := Unit) (top t) (fun l m => hx l (t.galois.1 m)) (fun _ => r) (fun _ => c) (fun _ => r') (fun _ => c')
    (fun _ => a) (fun _ => b) (fun _ => a') fun _ => b'
  have := defect_conj t hl hx r c r' c'
  simp only [Fintype.sum_unique, h1 _, h2 _, h3 _, h4 _] at s this
  exact (mul_eq_right₀ ne).1 ((mul_assoc _ _ _).trans (s.symm.trans this))

theorem factors [Fintype ι] {θ : ι → Γ → kˣ} (li : Lists N M θ) (re : Reach L M) (ns : NonSplit N M h) :
    (∃ c, ∀ x, Inv M x → F N 1 x = c * ∏ i, F M (θ i) x) ∧
      ∀ i j, i ≠ j → ∀ d ∈ B.dirs M (χ * θ j) {h}, ∀ x, Inv M x → F M (θ i) (x + d) = F M (θ i) x := by
  have hf (i) := t.isForm M _ li.le re (li.char i)
  refine ⟨by simpa only [one_mul] using t.artin M N 1 le_rfl re charOf_one ι θ li, fun i j n d m x hx => (hf i).null _ _ (inv_add hx m) hx fun r => ?_⟩
  rw [Pi.add_apply, add_sub_cancel_left]
  refine mem_null_of_mem_dirs_of_not_sameAt (hf i).isChar (hf j).isChar ?_ m r
  rintro s rfl same
  refine n (li.inj i j fun g hg => ?_)
  obtain ⟨u, hu, e⟩ := ns g hg
  simpa [(li.char _).1 _ (li.le (inv_mem hu)) _ hg, (li.char _).2 _ (inv_mem hu)] using same _ (mul_mem (li.le (inv_mem hu)) hg) (by rw [mul_smul, ← e, inv_smul_smul])

theorem orth [IsAlgClosed k] (le : N ≤ M) (le' : M ≤ L) (ab : ⁅M, M⁆ ≤ N) (re : Reach L M) (ns : NonSplit N L h) (hx : Inv L x)
    (r : B.IsRow N χ h φ) (c : B.IsCol N χ h e) (r' : B.IsRow N χ h φ') (c' : B.IsCol N χ h e') (s : M ≤ stab φ e) (s' : M ≤ stab φ' e')
    (hl : l ∈ M) {a b : k} (ha : ActsByScalar₄ l a e) (hb : ActsByScalar₄ l b e') (ne : a ≠ b) : defect (F N 1) x φ φ' e e' = 0 := by
  obtain rfl | e0 := eq_or_ne e 0
  · simp [defect, mix]
  obtain rfl | e0' := eq_or_ne e' 0
  · simp [defect, mix, mul_comm]
  have := (top t).finite
  have hχ : IsChar M χ := mul_one χ ▸ (t.isForm M 1 le re charOf_one).isChar
  obtain ⟨ι, _, θ, li, -, su⟩ := exists_lists le ab χ
  obtain ⟨⟨C, hC⟩, nul⟩ := factors t li re fun l m => ns l (le' m)
  have key {φ e a} (r : B.IsRow N χ h φ) (c : B.IsCol N χ h e) (s : M ≤ stab φ e) (e0 : e ≠ 0) (ha : ActsByScalar₄ l a e) :
      ∃ i, φ • e ∈ B.dirs M (χ * θ i) {h} ∧ a = (χ * θ i) l := by
    choose! ψ h1 h2 using fun g (m : g ∈ M) => s m
    replace h1 {g} := h1 g
    replace h2 {g} := h2 g
    obtain ⟨i, hi⟩ := su (ψ / χ) ⟨fun u hu v hv => by
      simp only [Pi.div_apply, hχ u hu v hv, div_mul_div_comm]
      exact congrArg (· / _) (Units.ext (ev_unique e0 (h2 (mul_mem hu hv)) fun r => by rw [mul_smul, h2 hu, h2 hv, smul_smul]; rfl)),
      fun g hg => div_eq_one.2 (Units.ext (ev_unique e0 (h2 (le hg)) (c.eig g hg)))⟩
    replace hi (g) (m : g ∈ M) : (χ * θ i) g = @ψ g := by simp [hi g m]
    have sub : orb N h ⊆ orb M h := fun _ ⟨l, m, e⟩ => ⟨l, le m, e⟩
    exact ⟨i, smul_mem_directions_singleton ⟨fun g m => by rw [Pi.inv_apply, hi g m]; exact h1 m, fun x n => r.on x fun m => n (sub m)⟩
      ⟨c.1, fun g m => hi g m ▸ h2 m, fun x n => c.on x fun m => n (sub m)⟩, hi l hl ▸ ev_unique e0 ha (h2 hl)⟩
  obtain ⟨i, mi, ei⟩ := key r c s e0 ha
  obtain ⟨j, mj, ej⟩ := key r' c' s' e0' hb
  have hM : Inv M x := fun l m => hx l (le' m)
  have hN : Inv N x := fun l m => hM l (le m)
  have z : F N 1 (x + φ • e') - F N 1 x = 0 := by
    obtain ⟨u, h1, h2⟩ := s hl
    have := top_conj t (le' hl) (inv_add hN (smul_mem_directions_singleton r c')) (y := x + (b / a) • φ • e') fun r => by
      simp [hx l (le' hl) r, h1 r, hb r, ev_unique e0 h2 ha]; module
    rw [(top t).affine x h _ _ hN r c'] at this
    exact eq_zero_of_mul_eq_self_left (div_ne_one_of_ne ne.symm) (by linear_combination this)
  rw [defect, z, zero_mul, add_zero, mix, hC _ hM, hC _ (inv_add hM mi), hC _ (inv_add hM mj), hC _ (inv_add (inv_add hM mi) mj), sub_eq_zero,
    mul_mul_mul_comm, eq_comm, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun n _ => ?_)
  obtain rfl | nj := eq_or_ne n j
  · have := nul n i (fun e => ne (by rw [ei, ej, e])) _ mi
    rw [add_right_comm, this _ hM, this _ (inv_add hM mj)]
  · rw [nul n j nj _ mj _ hM, nul n j nj _ mj _ (inv_add hM mi), mul_comm]

end ArtinSoluble.L.Purity₂.WreathDefect
