import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.FlandersLemma
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MultipleCoverTest

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open QuaternionForms Submodule Diagonal Double
open Grand.Limit (Divisors)
open scoped ENNReal NNReal Pointwise

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section
variable {R M B ι : Type} [Ring R] [AddCommGroup M] [Module R M] [Ring B] (G : Gauge R) (y : B →+* Module.End R M) (S : Set B) {n k : ℕ} {ε : ℝ≥0∞}

theorem exists_plateau [Fintype ι] {F : ι → ℕ → Submodule R M} (mono : ∀ i, Monotone (F i)) (pos : n ≠ 0) : ∃ k < n, ∀ i, n * G (F i (k + 1)) (F i k) ≤ ∑ i, G (F i n) ⊥ := by
  obtain ⟨k, m, l⟩ := (Finset.range n).exists_min_image (fun k => ∑ i, G (F i (k + 1)) (F i k)) (by simpa)
  refine ⟨k, Finset.mem_range.1 m, fun i => le_trans ?_ ((Finset.card_nsmul_le_sum _ _ _ l).trans ?_)⟩
  · rw [Finset.card_range, nsmul_eq_mul]; exact mul_le_mul_right (Finset.single_le_sum (f := fun i => G (F i (k + 1)) (F i k)) (fun _ _ => bot_le) (Finset.mem_univ i)) _
  rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => (G.sum_chain' (mono i) n).trans_le (G.anti_right bot_le)

structure IsLadder (n : ℕ) (F N : ℕ → Submodule R M) : Prop where
  mono : Monotone F
  step ⦃k : ℕ⦄ ⦃s : B⦄ : k < n → s ∈ S → (F k).map (y s) ≤ F (k + 1) ⊔ N (k + 1)

def Raises (N : ℕ → Submodule R M) : Prop := ∀ k, ∀ s ∈ S, (N k).map (y s) ≤ N (k + 1)

variable {y S} {F N Y : ℕ → Submodule R M} {V : Submodule R M}

theorem map_mul_eq (a b : B) (V : Submodule R M) : V.map (y (a * b)) = (V.map (y b)).map (y a) := by rw [y.map_mul]; exact map_comp ..

theorem Raises.mono (h : Raises y S N) (one : 1 ∈ S) : Monotone N := monotone_nat_of_le_succ fun k => by simpa [Module.End.one_eq_id] using h k 1 one

theorem IsLadder.from (h : IsLadder y S (k + n) F N) : IsLadder y S n (F <| k + ·) (N <| k + ·) :=
  ⟨fun _ _ l => h.mono (by omega), fun _ _ l => h.step (by omega)⟩

theorem IsLadder.power (h : IsLadder y S n F N) (up : Raises y S N) (le : k ≤ n) : ∀ s ∈ S ^ k, (F 0).map (y s) ≤ F k ⊔ N k := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ']; rintro _ ⟨s, a, t, b, rfl⟩
    rw [map_mul_eq]; refine (map_mono (ih (by omega) t b)).trans ?_
    rw [Submodule.map_sup]; exact sup_le (h.step le a) (le_sup_of_le_right (up k s a))

theorem exists_ladder (one : 1 ∈ S) (up : Raises y S N) (mono : Monotone Y) (le : ∀ k ≤ n, ∀ s ∈ S ^ k, V.map (y s) ≤ Y k ⊔ N k) :
    IsLadder y S n (fun k => Y k ⊓ ((⨆ s ∈ S ^ k, V.map (y s)) ⊔ N k)) N where
  mono _ _ l := inf_le_inf (mono l) (sup_le_sup (biSup_mono (Set.pow_subset_pow_right one l)) (up.mono one l))
  step k s l m := by
    rw [inf_comm (Y (k + 1)), inf_sup_assoc_of_le _ le_sup_right]
    refine (map_mono inf_le_right).trans (le_trans ?_ (le_inf le_rfl (sup_le (iSup₂_le (le _ l)) le_sup_right)))
    simp only [Submodule.map_sup, Submodule.map_iSup, ← map_mul_eq]
    exact sup_le_sup (iSup₂_le fun t i => le_iSup₂_of_le (s * t) (pow_succ' S k ▸ Set.mul_mem_mul m i) le_rfl) (up k s m)

theorem exists_core [Algebra ℚ R] [Fintype ι] (y : B →+* Module.End R M) (few : S.Finite) {X : ι → Submodule R M} (Y : ι → Submodule R M) (fin : ∀ i, G (X i) ⊥ ≠ ∞) (pos : ε ≠ 0) :
    ∃ c ∈ AddSubmonoid.closure S, ∀ i, G (X i) (⨅ s ∈ S, ((X i).map (y c) ⊔ Y i).comap (y s)) ≤ G ((X i).map (y c)) (Y i) + ε := by
  lift S to Finset B using few
  obtain ⟨_, ⟨c, m, rfl⟩, h⟩ := exists_general G ((AddSubmonoid.closure S).map y) (X := X) Y (s := .univ) (fun i _ => fin i) (τ := ε / S.card) (by simpa)
  refine ⟨c, m, fun i => (G.triangle _ (X i ⊓ (Y i).comap (y c)) _).trans (add_le_add (by rw [G.self_inf, G.map_left]) ?_)⟩
  simp only [Finset.mem_coe, ← Finset.inf_eq_iInf]
  exact (G.finsetInf_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun s k => (G.map_left ..).ge.trans (h _ ⟨s, AddSubmonoid.subset_closure k, rfl⟩ i (by simp))).trans
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_div_le))

theorem map_closure {U : Submodule R M} (h : ∀ s ∈ S, V.map (y s) ≤ U) {c} (m : c ∈ AddSubmonoid.closure S) : V.map (y c) ≤ U :=
  AddSubmonoid.closure_induction h (by simp) (fun _ _ _ _ a b => by rw [y.map_add]; exact (map_add_le ..).trans (sup_le a b)) m

end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {h : (convex P).Convex} {A : Native X} {U V : A.Sub} {S : Set X.self.Ring} {g G : Deg h} {s : X.self.Ring} {n : ℕ}

variable (A) in
abbrev acting : X.self.Ring →+* Module.End A.R A.N := A.y.comp X.self.fn

theorem full_inf (a : A.Full U) (b : A.Full V) : A.Full (U ⊓ V) := fun c => inf_le_inf (a c) (b c)

theorem full_iSup {ι : Sort*} {U : ι → A.Sub} (a : ∀ i, A.Full (U i)) : A.Full (⨆ i, U i) := fun c => iSup_le fun i => (a i c).trans (comap_mono (le_iSup U i))

theorem full_join (a : A.Full U) (b : A.Full V) : A.Full (U ⊔ V) := fun c => sup_le ((a c).trans (comap_mono le_sup_left)) ((b c).trans (comap_mono le_sup_right))

theorem full_iInf {ι : Sort*} {U : ι → A.Sub} (a : ∀ i, A.Full (U i)) : A.Full (⨅ i, U i) := fun c => by rw [comap_iInf]; exact iInf_mono (a · c)

theorem acting_comm (m : s ∈ Subring.center X.self.Ring) (x v) : acting A s (A.y x v) = A.y x (acting A s v) :=
  LinearMap.congr_fun (Commute.map (Subring.mem_center_iff.1 (PartialClassEmbedding.fn_central ⟨s, m⟩) x).symm A.y).eq v

theorem full_map (m : s ∈ Subring.center X.self.Ring) (a : A.Full U) : A.Full (U.map (acting A s)) := fun c _ ⟨v, k, e⟩ => ⟨_, a c k, e ▸ acting_comm m _ v⟩

theorem full_comap (m : s ∈ Subring.center X.self.Ring) (a : A.Full U) : A.Full (U.comap (acting A s)) := fun c v k => Set.mem_of_eq_of_mem (s := U) (acting_comm m _ v) (a c k)

variable (X) in
def scalars (g : Deg h) : AddSubmonoid X.self.Ring := (Subring.center _).toAddSubmonoid ⊓ (X.self.all.sec g).toAddSubmonoid

variable (S g) in
structure AreScalars : Prop where
  finite : S.Finite
  one : 1 ∈ S
  le : S ⊆ scalars X g
  nonneg : 0 ≤ g.1

theorem mul_scalars {t} (a : s ∈ scalars X g) (b : t ∈ scalars X G) : s * t ∈ scalars X (g + G) := ⟨Subring.mul_mem _ a.1 b.1, X.self.all.mul a.2 b.2⟩

theorem one_scalars (l : 0 ≤ g.1) : 1 ∈ scalars X g := ⟨Subring.one_mem _, X.self.all.one l⟩

theorem scalars_mono (l : g.1 ≤ G.1) : scalars X g ≤ scalars X G := fun _ m => by simpa using mul_scalars m (one_scalars (g := G - g) (sub_nonneg.2 l))

theorem AreScalars.pow (k : AreScalars S g) : ∀ n : ℕ, AreScalars (S ^ n) (n • g)
  | 0 => ⟨by simp, by simp, by simpa using one_scalars (g := (0 : Deg h)) le_rfl, by simp⟩
  | n + 1 => by
    rw [pow_succ, succ_nsmul]; have a := k.pow n
    exact ⟨a.finite.mul k.finite, ⟨1, a.one, 1, k.one, one_mul _⟩, Set.mul_subset_iff.2 fun _ x _ y => mul_scalars (a.le x) (k.le y), add_nonneg a.nonneg k.nonneg⟩

theorem map_row {Z : Deg h → A.Sub} (k : A.Lattice Z) (m : s ∈ scalars X g) {a b} (e : a + g = b) : (Z a).map (acting A s) ≤ Z b :=
  map_le_iff_le_comap.2 (k.maps s (by rw [← e, add_sub_cancel_left]; exact m.2))

theorem AreScalars.raises (k : AreScalars S g) {Z : Deg h → A.Sub} (l : A.Lattice Z) (a) : Raises (acting A) S fun n => Z (a + n • g) :=
  fun _ _ m => map_row l (k.le m) (by module)

variable (A) in
abbrev fourfold (c c' : X.self.Ring) (i : Fin 4) := acting A (![1, c, c', c * c'] i)

variable {Γ Z : Deg h → A.Sub}

theorem exists_doubled [Fintype ι] (top : A.Lattice Γ) (bot : A.Lattice Z) (k : AreScalars S g) (n : ℕ) (a : ι → Deg h) {ε : ℝ≥0∞} (pos : ε ≠ 0) : ∃ c ∈ scalars X (n • g), ∀ x, ∃ F,
    letI Z₂ := joint {0, 1} (fourfold A c 0) (n • g) Γ Z
    IsLadder (acting (power (Fin 4) A)) S n F (fun j => Z₂ (a x + n • g + j • g)) ∧ (∀ j, (power (Fin 4) A).Full (F j) ∧ F j ≤ along {0, 1} (Γ (a x))) ∧ Z₂ (a x) ≤ F 0 ∧
      𝔤 (along {0, 1} (Γ (a x))) (F 0) ≤ 2 * equationDefect Γ Z (n • g) (a x) + ε := by
  have all := k.pow n
  obtain ⟨c, m, core⟩ := exists_core 𝔤 (acting A) all.finite (X := (Γ <| a ·)) (fun x => Γ (a x) ⊔ Z (a x + n • g)) (fun _ => top.finite _) pos
  replace m := AddSubmonoid.closure_le.2 all.le m
  refine ⟨c, m, fun x => ?_⟩
  have r : Repeats {0, 1} (fourfold A c 0) (n • g) Γ := by
    have mem (i : Fin 4) : ![1, c, 0, c * 0] i ∈ scalars X (n • g) := by fin_cases i <;> simp [m, one_scalars all.nonneg]
    exact .of_central top all.nonneg ⟨0, by simp⟩ (mem · |>.2) fun i => Subring.mem_center_iff.1 (mem i).1
  specialize core x; generalize a x = a at core ⊢
  have two := r.lattice top bot; have free := r.joint_self ▸ r.lattice top top
  have up {b : Deg h} : b.1 ≤ (b + n • g).1 := le_add_of_nonneg_right all.nonneg
  have rank : 𝔤 ((Γ a).map (acting A c)) (Γ a ⊔ Z (a + n • g)) ≤ equationDefect Γ Z (n • g) a := ((𝔤).mono_left (map_row top m rfl)).trans le_self_add
  obtain ⟨V, full, sub, into, large⟩ : ∃ V, A.Full V ∧ V ≤ Γ a ∧ (∀ s ∈ S ^ n, V ≤ ((Γ a).map (acting A c) ⊔ (Γ a ⊔ Z (a + n • g))).comap (acting A s)) ∧ 𝔤 (Γ a) V ≤ equationDefect Γ Z (n • g) a + ε :=
    ⟨_, full_inf (top.full a) (full_iInf fun s => full_iInf fun i : s ∈ S ^ n => full_comap (all.le i).1 (full_join (full_map m.1 (top.full a)) (full_join (top.full a) (bot.full (a + n • g))))),
      inf_le_left, fun s i => inf_le_right.trans (iInf₂_le s i), ((𝔤).self_inf ..).trans_le (core.trans (add_le_add_left rank _))⟩
  let first := LinearMap.single A.R (fun _ : Fin 4 => A.N) 0
  have sum v : total (fourfold A c 0) (first v) = v := (total_single 0 v).trans (by simp [fourfold])
  have dead {u v} (x : u ∈ Γ (a + n • g)) (y : v ∈ along {0, 1} (Γ a)) (z : u - total (fourfold A c 0) v ∈ Z (a + n • g)) (j : ℕ) :
      first u - v ∈ joint {0, 1} (fourfold A c 0) (n • g) Γ Z (a + n • g + j • g) := two.mono (a := a + n • g) (le_add_of_nonneg_right (k.pow j).nonneg)
    ⟨Submodule.sub_mem _ (single_mem (by simp) x) (along_mono (top.mono up) y), mem_comap.2 (by rw [map_sub, sum]; exact bot.mono up z)⟩
  refine ⟨_, exists_ladder (V := V.map first) (Y := fun _ => along {0, 1} (Γ a)) k.one (k.raises two _) monotone_const ?_, fun j => ⟨full_inf (free.full a) (full_join
    (full_iSup fun s => full_iSup fun i => full_map ((k.pow j).le i).1 ?_) (two.full _)), inf_le_left⟩, le_inf inf_le_left (le_sup_of_le_right (two.mono (by simpa using up (b := a)))), ?_⟩
  · rintro j le s i _ ⟨_, ⟨v, x, rfl⟩, rfl⟩
    replace i := Set.pow_subset_pow_right k.one le i
    obtain ⟨_, ⟨u, p, rfl⟩, _, rest, e⟩ := mem_sup.1 (into s i x)
    obtain ⟨w, q, z, null, rfl⟩ := mem_sup.1 rest
    have mem : first w + Pi.single 1 u ∈ along {0, 1} (Γ a) := add_mem (single_mem (by simp) q) (single_mem (by simp) p)
    refine mem_sup.2 ⟨_, mem, _, dead (map_row top (all.le i) rfl ⟨v, sub x, rfl⟩) mem ?_ j, (add_sub_cancel ..).trans (Pi.single_op (fun _ => acting A s) (fun _ => map_zero _) 0 v)⟩
    rw [map_add, sum, total_single, ← e]; convert null using 1; change _ - (w + acting A c u) = z; abel
  · exact fun x _ ⟨v, i, e⟩ => ⟨_, full x i, e ▸ Pi.single_op (fun _ => A.y (Grand.Variety.emb _ _ x)) (fun _ => map_zero _) 0 v⟩
  have image : 𝔤 ((along {0, 1} (Γ a)).map (total (fourfold A c 0))) (V ⊔ Z (a + n • g)) ≤ 2 * equationDefect Γ Z (n • g) a + ε := by
    rw [two_mul, add_assoc]
    exact ((𝔤).mono_left (map_le_iff_le_comap.2 (r.total_le a))).trans (((𝔤).triangle _ (Γ a ⊔ Z (a + n • g)) _).trans
      (add_le_add le_self_add (((𝔤).sup_sup ..).trans (by rwa [Gauge.self, add_zero]))))
  rw [Gauge.map_left, ← Gauge.self_inf] at image
  refine ((𝔤).anti_right fun v i => ?_).trans image
  obtain ⟨u, p, z, q, e⟩ := mem_sup.1 (mem_comap.1 i.2)
  exact ⟨i.1, sub_sub_cancel (first u) v ▸ sub_mem_sup (mem_iSup_of_mem 1 (mem_iSup_of_mem (by simp) ⟨first u, ⟨u, p, rfl⟩, by simp⟩))
    (dead (top.mono up (sub p)) i.1 (by simpa [← e] using q) 0)⟩

end FormsAsCovers.Summit.Far.Wide
