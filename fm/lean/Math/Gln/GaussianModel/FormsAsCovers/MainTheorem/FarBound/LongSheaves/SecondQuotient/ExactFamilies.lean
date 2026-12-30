import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Koszul

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open QuaternionForms RamanujanBound Filter Topology Submodule
open scoped ENNReal Pointwise

section
variable {A R V J : Type} [Ring A] [Ring R] [AddCommGroup V] [Module R V] {n : ℕ} (G : Gauge R) (ρ : A →+* Module.End R V) (x : Fin n → Subring.center A) {M M' N N' : Submodule R V}

variable (J) in
def onAll : A →+* Module.End R (J → V) := .comp (.mk' ⟨⟨(·.compLeft J), rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl) ρ

def delta : Module.End R (Finset (Fin n) → V) := Regular.matrix ρ (Regular.koszul (x · |>.1))

abbrev chains (M : Submodule R V) : Submodule R (J → V) := pi .univ fun _ => M

def gap (M M' : Submodule R V) : ℝ≥0∞ := G (chains M' ⊓ (delta ρ x).ker) ((chains M).map (delta ρ x))

def spent (M : Submodule R V) : ℝ≥0∞ := G ((chains M).map (delta ρ x)) ⊥

def IsWhole : Prop := ∃ w : Fin n → A, ∑ j, w j * x j = 1

variable {G ρ x}

theorem onAll_apply (s) (c : J → V) (T) : onAll J ρ s c T = ρ s (c T) := rfl

theorem delta_apply (c T) : delta ρ x c T = ∑ j ∈ T, Koszul.sign j T • ρ (x j) (c (T.erase j)) := Regular.matrix_koszul ..

theorem delta_delta (c) : delta ρ x (delta ρ x c) = 0 := funext fun T => by
  let _ := Module.compHom V (ρ.comp (Subring.center A).subtype)
  simp only [delta_apply]; exact congrFun (Koszul.d_d x c) T

theorem delta_contract {c} (z : delta ρ x c = 0) (j) : delta ρ x (Koszul.contract j c) = onAll _ ρ (x j) c := funext fun T => by
  let _ := Module.compHom V (ρ.comp (Subring.center A).subtype)
  have e (c) : Koszul.d x c = delta ρ x c := funext fun T => (delta_apply c T).symm
  simpa [e, z, Koszul.contract] using! Koszul.d_contract x j c T

theorem delta_comp {φ : Module.End R V} (h : ∀ j v, φ (ρ (x j) v) = ρ (x j) (φ v)) (c) : delta ρ x (φ.compLeft _ c) = φ.compLeft _ (delta ρ x c) := by ext; simp [delta_apply, h]

theorem delta_onAll (s c) : delta ρ x (onAll _ ρ s c) = onAll _ ρ s (delta ρ x c) := delta_comp (fun j => LinearMap.congr_fun (((x j).2.comm s).map ρ).symm.eq) c

theorem delta_mem (k : ∀ j, M ≤ M'.comap (ρ (x j))) : (chains M).map (delta ρ x) ≤ chains M' ⊓ (delta ρ x).ker := map_le_iff_le_comap.2 fun c m =>
  ⟨fun T _ => by rw [delta_apply]; exact sum_mem fun j _ => zsmul_mem (S := Submodule R V) (K := M') (k j (m _ trivial)) _, delta_delta c⟩

theorem IsWhole.first (h : IsWhole x) {c} (z : delta ρ x c = 0) : c ∅ = 0 := by
  obtain ⟨w, e⟩ := h
  have zero j : ρ (x j) (c ∅) = 0 := by simpa [delta_apply, Koszul.sign] using congrFun z {j}
  simpa [zero] using congr(ρ $e (c ∅)).symm

theorem gauge_chains : G (chains (J := Finset (Fin n)) M) (chains N) = 2 ^ n * G M N := by simp

theorem gap_add (k : ∀ j, M ≤ M'.comap (ρ (x j))) : spent G ρ x M' + (gap G ρ x M M' + spent G ρ x M) = 2 ^ n * G M' ⊥ := by
  rw [gap, spent, spent, G.add_of_le (delta_mem k) bot_le, G.map_add_ker, ← gauge_chains, chains, chains, pi_univ_bot]

theorem gap_near : gap G ρ x N N' ≤ 2 ^ n * G N' M' + (gap G ρ x M M' + 2 ^ n * G M N) := (G.triangle _ (chains M' ⊓ (delta ρ x).ker) _).trans <|
  add_le_add ((G.inf_inf ..).trans_eq (by rw [G.self, add_zero, gauge_chains])) ((G.triangle ..).trans (add_le_add_right ((G.map_le ..).trans gauge_chains.le) _))

theorem gap_pi [Fintype J] (M M' : J → Submodule R V) : gap G (onAll J ρ) x (pi .univ M) (pi .univ M') ≤ ∑ T, gap G ρ x (M T) (M' T) := by
  let swap : (Finset (Fin n) → J → V) →ₗ[R] J → Finset (Fin n) → V := ⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e c T : delta ρ x (swap c T) = swap (delta (onAll J ρ) x c) T := by ext; simp [swap, Function.swap, delta_apply, onAll_apply]
  refine (G.mono (fun c m T _ => ?_) fun c m => ?_).trans ((G.comap_le (f := swap) ..).trans (G.pi ..).le)
  · exact ⟨fun S _ => m.1 S trivial T trivial, (e c T).trans (by rw [LinearMap.mem_ker.1 m.2]; rfl)⟩
  choose b k eq using fun T => m T trivial
  exact ⟨fun S T => b T S, fun S _ T _ => k T S trivial, funext₂ fun S T => congrFun ((e (fun S T => b T S) T).symm.trans (eq T)) S⟩

theorem gap_map {φ : Module.End R V} (h : ∀ j v, φ (ρ (x j) v) = ρ (x j) (φ v)) (k : ∀ j, M' ≤ N.comap (ρ (x j))) :
    gap G ρ x (M.map φ) (M'.map φ) ≤ gap G ρ x (M' ⊓ φ.ker) (N ⊓ φ.ker) + gap G ρ x M M' := by
  let U := chains M' ⊓ (chains φ.ker).comap (delta ρ x); let Z := chains (J := Finset (Fin n)) (M' ⊓ φ.ker)
  refine (G.mono (fun c m => ?_) ?_).trans ((G.map_le (f := φ.compLeft _) U (Z ⊔ (chains M).map (delta ρ x))).trans
    ((G.triangle _ (chains M' ⊓ (Z ⊔ (delta ρ x).ker)) _).trans (add_le_add ?_ ?_)))
  · choose b i e using fun T => m.1 T trivial
    obtain rfl : φ.compLeft _ b = c := funext e
    exact ⟨b, ⟨fun T _ => i T, fun T _ => congrFun ((delta_comp h b).symm.trans m.2) T⟩, rfl⟩
  · refine map_le_iff_le_comap.2 (sup_le (fun c m => ⟨0, zero_mem _, (map_zero _).trans (funext fun T => (m T trivial).2.symm)⟩) ?_)
    rintro _ ⟨c, m, rfl⟩; exact ⟨_, fun T _ => mem_map_of_mem (m T trivial), delta_comp h c⟩
  · rw [G.inf_right, G.eq_zero inf_le_left, zero_add, ← comap_map_eq, ← G.map_left]
    exact G.mono_left (map_le_iff_le_comap.2 fun c m => ⟨fun T _ => ⟨(delta_mem k ⟨c, m.2, rfl⟩).1 T trivial, m.1.2 T trivial⟩, delta_delta c⟩)
  grw [inf_comm, sup_inf_assoc_of_le _ (show Z ≤ chains M' from Submodule.pi_mono fun _ _ => inf_le_left), G.sup_sup, G.self, zero_add, inf_comm]; rfl

theorem IsWhole.saturated (h : IsWhole x) : G N M ≤ ∑ j, G (N.map (ρ (x j))) M' + gap G ρ x M M' := by
  simp only [G.map_left]
  refine (G.triangle ..).trans (add_le_add (G.iInf_le_sum ..) ((G.mono (fun v m => ?_) ?_).trans (G.comap_le (f := delta ρ x ∘ₗ .pi fun _ => .id) ..)))
  · exact delta_mem (M := ⨅ j, M'.comap (ρ (x j))) (iInf_le _) ⟨_, fun _ _ => m, rfl⟩
  rintro v ⟨c, m, e⟩
  exact sub_eq_zero.1 (show c ∅ - v = 0 from h.first (ρ := ρ) (c := c - fun _ => v) ((map_sub ..).trans (sub_eq_zero.2 e))) ▸ m ∅ trivial

def level (p : ℕ) (M : Submodule R V) : Submodule R (Finset (Fin n) → V) := pi .univ fun T => if T.card = p then M else ⊥

theorem mem_level {p} {c : Finset (Fin n) → V} : c ∈ level p M ↔ (∀ T, c T ∈ M) ∧ ∀ T, T.card ≠ p → c T = 0 := by
  simp only [level, Submodule.mem_pi, Set.mem_univ, true_imp_iff, ← forall_and]
  exact forall_congr' fun T => by split <;> simp_all +contextual

theorem delta_level {p} (k : ∀ j, M ≤ M'.comap (ρ (x j))) : (level p M).map (delta ρ x) ≤ level (p + 1) M' ⊓ (delta ρ x).ker := map_le_iff_le_comap.2 fun c m =>
  ⟨mem_level.2 ⟨fun T => (delta_mem k ⟨c, fun T _ => (mem_level.1 m).1 T, rfl⟩).1 T trivial, fun T ne => (delta_apply ..).trans (Finset.sum_eq_zero fun j i => by
    rw [(mem_level.1 m).2 _ (by have := Finset.card_erase_add_one i; omega)]; simp)⟩, delta_delta c⟩

theorem gauge_kill (p) (c : Fin n → A) :
    G ((level (p + 1) M ⊓ (delta ρ x).ker).map (onAll _ ρ (∑ j, x j * c j))) ((level p N).map (delta ρ x)) ≤ 2 ^ n * ∑ j, G (M.map (ρ (c j))) N := by
  simp only [G.map_left]
  grw [← G.iInf_le_sum, ← gauge_chains]
  refine (G.anti_right ?_).trans ((G.self_inf ..).trans_le (G.mono_left fun v m T _ => (mem_level.1 m.1).1 T))
  rintro v ⟨⟨a, z⟩, m⟩
  refine ⟨∑ j, onAll _ ρ (c j) (Koszul.contract j v), sum_mem fun j _ => mem_level.2 ⟨fun T => ?_, fun T ne => ?_⟩, ?_⟩
  · exact ite_mem (s := (N.comap (ρ (c j)) : Set V)).2 ⟨fun _ => zero_mem _, fun _ => zsmul_mem ((mem_iInf _).1 (m _ trivial) j) _⟩
  · by_cases i : j ∈ T <;> simp [onAll_apply, Koszul.contract, i, (mem_level.1 a).2 (insert j T), ne]
  simp only [map_sum, delta_onAll, delta_contract z, LinearMap.sum_apply, fun j => ((x j).2.comm (c j)).eq, map_mul, Module.End.mul_apply]

theorem IsWhole.gap_le (h : IsWhole x) : gap G ρ x M M' ≤ ∑ p ∈ .range n, G (level (p + 1) M' ⊓ (delta ρ x).ker) ((level p M).map (delta ρ x)) := by
  refine (G.mono_left fun c m => ?_).trans ((G.finsetSup_le ..).trans (Finset.sum_le_sum fun p _ => G.anti_right (map_mono fun c m T _ => (mem_level.1 m).1 T)))
  have e : ∑ p ∈ .range n, (fun T => if T.card = p + 1 then c T else 0) = c := funext fun T => by
    obtain rfl | ne := T.eq_empty_or_nonempty
    · simp [h.first m.2]
    obtain ⟨p, e⟩ := Nat.exists_eq_add_one.2 ne.card_pos
    simp [e, show p < n by have := T.card_le_univ; simpa [e] using this]
  refine e ▸ sum_mem fun p i => Finset.le_sup (f := fun p => level (p + 1) M' ⊓ (delta ρ x).ker) i ⟨fun T _ => ?_, funext fun T => ?_⟩
  · dsimp only; split; exacts [m.1 T trivial, zero_mem _]
  rw [delta_apply]
  obtain e | e := eq_or_ne T.card (p + 2)
  · exact (Finset.sum_congr rfl fun j i => by simp [i, e]).trans ((delta_apply c T).symm.trans (congrFun m.2 T))
  exact Finset.sum_eq_zero fun j i => by simp [show (T.erase j).card ≠ p + 1 by have := Finset.card_erase_add_one i; omega]

end

variable {A I Γ : Type} [Ring A] [AddCommMonoid Γ] {R V : I → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)] (l : Filter I) (G : ∀ i, Gauge (R i))
  (ρ : ∀ i, A →+* Module.End (R i) (V i)) (M : Γ → ∀ i, Submodule (R i) (V i)) {n : ℕ} {u v : I → ℝ≥0∞}

def TendsToZero (u : I → ℝ≥0∞) : Prop := Tendsto u l (𝓝 0)

structure IsFamily (x : I → Fin n → Subring.center A) (g : Γ) : Prop where
  whole (i) : IsWhole (x i)
  keeps (a i j) : M a i ≤ (M (a + g) i).comap (ρ i (x i j))

structure IsExact (x : I → Fin n → Subring.center A) (g : Γ) : Prop extends IsFamily ρ M x g where
  fades (a) : TendsToZero l fun i => gap (G i) (ρ i) (x i) (M a i) (M (a + g) i)

inductive AreWords : Γ → Set (I → A) → Prop
  | nil : AreWords 0 {1}
  | cons {n : ℕ} {x : I → Fin n → Subring.center A} {g g' S} : IsExact l G ρ M x g → AreWords g' S → AreWords (g + g') (S * .range fun j i => (x i j).1)

variable {l G ρ M}

namespace TendsToZero

theorem mono (h : TendsToZero l u) (le : ∀ i, v i ≤ u i) : TendsToZero l v := tendsto_nhds_bot_mono' h le

theorem of_le (h : TendsToZero l u) (le : v ≤ᶠ[l] u) : TendsToZero l v := tendsto_nhds_bot_mono h le

theorem zero (e : ∀ i, u i = 0) : TendsToZero l u := tendsto_const_nhds.congr (e · |>.symm)

theorem add (h : TendsToZero l u) (k : TendsToZero l v) : TendsToZero l fun i => u i + v i := by simpa only [add_zero] using! Tendsto.add h k

theorem mul (h : TendsToZero l u) (c : ℝ≥0∞) (fin : c ≠ ∞ := by simp) : TendsToZero l (c * u ·) := by simpa only [mul_zero] using! ENNReal.Tendsto.const_mul h (.inr fin)

theorem sum {J : Type} {s : Finset J} {u : J → I → ℝ≥0∞} (h : ∀ j ∈ s, TendsToZero l (u j)) : TendsToZero l (∑ j ∈ s, u j ·) := by simpa only [Finset.sum_const_zero] using! tendsto_finsetSum s h

end TendsToZero

theorem AreWords.saturated {J g S} (h : AreWords l G ρ M g S) {N} (k : ∀ ⦃n⦄ ⦃x : I → Fin n → _⦄ ⦃g⦄, IsExact l G ρ M x g → IsExact l G (onAll J <| ρ ·) N x g) {a}
    {U : ∀ i, Submodule (R i) (J → V i)} (z : ∀ w ∈ S, TendsToZero l fun i => G i ((U i).map (onAll J (ρ i) (w i))) (N (a + g) i)) : TendsToZero l fun i => G i (U i) (N a i) := by
  induction h generalizing a U with
  | nil => simpa [Module.End.one_eq_id] using z 1 rfl
  | cons e _ ih =>
    refine ((TendsToZero.sum fun j _ => ih fun w m => ?_).add ((k e).fades a)).mono fun i => (e.whole i).saturated
    simpa only [Pi.mul_apply, map_mul, Module.End.mul_eq_comp, map_comp, add_assoc] using z _ (Set.mul_mem_mul m (Set.mem_range_self j))

theorem AreWords.fades {g S} (words : AreWords l G ρ M g S) {x : I → Fin n → _} {h} (k : IsFamily ρ M x h)
    (kill : ∀ w ∈ S, ∀ a, ∀ ε > 0, ∀ᶠ i in l, ∃ c : Fin n → A, ∑ j, x i j * c j = w i ∧ ∀ j, G i ((M (a + h) i).map (ρ i (c j))) (M (a + g) i) ≤ ε) (a) :
    TendsToZero l fun i => gap (G i) (ρ i) (x i) (M (a + n • h) i) (M (a + n • h + h) i) := by
  let C p a i := level (n := n) p (M (a + p • h) i); let Z p a i := C p a i ⊓ (delta (ρ i) (x i)).ker; let B p a i := (C p a i).map (delta (ρ i) (x i))
  let Good N := ∀ ⦃m⦄ ⦃y : I → Fin m → _⦄ ⦃g⦄, IsExact l G ρ M y g → IsExact l G (onAll (Finset (Fin n)) <| ρ ·) N y g
  have all p : Good (C p) := fun m y g e => by
    refine ⟨⟨e.whole, fun a i j c m => mem_level.2 ?_⟩, fun a => (TendsToZero.sum fun T _ => ?_).mono fun i => gap_pi ..⟩ <;> rw [add_right_comm]
    · exact (mem_level.1 m).imp (fun m T => e.keeps _ i j (m T)) fun z T ne => (congrArg (ρ i _) (z T ne)).trans (map_zero _)
    split; exacts [e.fades _, .zero fun i => by simp [gap, chains]]
  have next p (z : Good (Z p)) : Good (B p) := fun m y g e => ⟨⟨e.whole, fun a i j => map_le_iff_le_comap.2 fun c m => ⟨_, (all p e).keeps a i j m, delta_onAll ..⟩⟩,
    fun a => (((z e).fades (a + g)).add ((all p e).fades a)).mono fun i => gap_map (fun _ => delta_onAll _) ((all p e).keeps _ i)⟩
  have small p (z : Good (Z p)) a : TendsToZero l fun i => G i (Z (p + 1) a i) (B p a i) := words.saturated (next p z) fun w m => ENNReal.tendsto_nhds_zero.2 fun ε pos => by
    filter_upwards [kill w m (a + p • h) (ε / (2 ^ n * n)) (ENNReal.div_pos pos.ne' (by finiteness))] with i ⟨c, e, le⟩
    simp only [Z, B, C, ← e, succ_nsmul, ← add_assoc, add_right_comm a g]
    grw [gauge_kill, Finset.sum_le_card_nsmul _ _ _ fun j _ => le j]; simpa [← mul_assoc] using ENNReal.mul_div_le
  have good p : Good (Z p) := by
    have family p ⦃m⦄ ⦃y : I → Fin m → _⦄ ⦃g⦄ (e : IsExact l G ρ M y g) : IsFamily (onAll _ <| ρ ·) (Z p) y g :=
      ⟨e.whole, fun a i j c m => ⟨(all p e).keeps a i j m.1, (delta_onAll ..).trans (by rw [LinearMap.mem_ker.1 m.2, map_zero])⟩⟩
    induction p with
    | zero =>
      have zero a i : Z 0 a i = ⊥ := bot_unique fun c m => funext fun T => by
        obtain rfl | ne := eq_or_ne T ∅; exacts [(k.whole i).first m.2, (mem_level.1 m.1).2 T (by simpa)]
      exact fun m y g e => ⟨family 0 e, fun a => .zero fun i => by simp [gap, chains, zero]⟩
    | succ p ih => exact fun m y g e => ⟨family _ e, fun a => (((small p ih (a + g)).mul (2 ^ m)).add (((next p ih e).fades a).add ((TendsToZero.zero fun i =>
      (G i).eq_zero (delta_level fun j => by rw [succ_nsmul, ← add_assoc]; exact k.keeps _ i j : B p a i ≤ Z (p + 1) a i)).mul (2 ^ m)))).mono fun i => gap_near⟩
  refine (TendsToZero.sum fun p m => ?_).mono fun i => (k.whole i).gap_le
  obtain ⟨q, e⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range.1 m).le
  simpa only [Z, B, C, show n • h = q • h + p • h by rw [e, add_nsmul], succ_nsmul, add_assoc] using small p (good p) (a + q • h)

end FormsAsCovers.Summit.Far.Second
