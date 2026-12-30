import Gln.GaussianModel.Arakelov.GradedModules.GaugeHomology

noncomputable section
namespace Arakelov.Layers
open Finset RamanujanBound.Koszul Function
open GaussianVarieties.Jets (kos kos_apply kos_kos kos_add kos_comp strand)
open QuaternionForms (Gauge)
open scoped ENNReal
variable {σ G Λ M C : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup G] [LinearOrder σ] [CommMonoid C] (μ : Gauge Λ)

theorem mono_sup {X X' Y : Submodule Λ M} (h : X ≤ X' ⊔ Y) : μ X Y ≤ μ X' Y := (μ.mono_left h).trans (by simp)

def kosLength (deg : G → Submodule Λ M) (z : σ → Module.End Λ M) (w : σ → G) (g : G) := μ.homology (kos z) (strand deg w g) (strand deg w g)

theorem kosLength_mul (deg : G → Submodule Λ M) {z : σ → Module.End Λ M} {p q : Module.End Λ M} {a b : G}
    (zz : ∀ i j, Commute (z i) (z j)) (pz : ∀ i, Commute p (z i)) (qz : ∀ i, Commute q (z i)) (pq : Commute p q)
    (hp : ∀ g, ∀ m ∈ deg g, p m ∈ deg (g + a)) (hq : ∀ g, ∀ m ∈ deg g, q m ∈ deg (g + b)) (e : σ → G) (j g) :
    kosLength μ deg (update z j (p * q)) (update e j (a + b)) g ≤
      kosLength μ deg (update z j q) (update e j b) (g + a) + kosLength μ deg (update z j p) (update e j a) g := by
  let ε := kos (Pi.single j (1 : Module.End Λ M))
  let y := update z j 0
  let κ := kos y
  let π : Module.End Λ (Finset σ → M) := .pi fun T => if j ∈ T then 0 else .proj T
  let x (p : Module.End Λ M) : Module.End Λ (Finset σ → M) := p.compLeft _
  have hε (c T) : ε c T = if j ∈ T then sign j T • c (T.erase j) else 0 := by simp [ε, kos_apply, Pi.single_apply, DFunLike.ite_apply]
  have hπ (c T) : π c T = if j ∈ T then 0 else c T := by simp [π, DFunLike.ite_apply]
  have hx (p c T) : x p c T = p (c T) := rfl
  have K (p c) : kos (update z j p) c = κ c + x p (ε c) := by
    have : update z j p = y + Pi.single j p := by funext i; by_cases h : i = j <;> simp [h, y]
    rw [this, kos_add]
    ext; simp [κ, hx, hε, kos_apply, Pi.single_apply, DFunLike.ite_apply, apply_ite p]
  have yy (i l) : Commute (y i) (y l) := by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, zz]
  have εε (c) : ε (ε c) = 0 := by ext; simp [hε]
  have εκ (c) : ε (κ c) = -κ (ε c) := by
    have := kos_kos (x := y + Pi.single j 1) (fun i l => by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, zz]) c
    simp only [kos_add, map_add, kos_kos yy] at this
    rw [εε] at this
    exact eq_neg_of_add_eq_zero_left (by simpa using this)
  have κx {p} (h : ∀ i, Commute p (z i)) (c) : κ (x p c) = x p (κ c) :=
    (kos_comp (fun i => LinearMap.congr_fun (show Commute p (y i) by by_cases k : i = j <;> simp [y, h, k])) c).symm
  have εx (a c) : ε (x a c) = x a (ε c) := by ext T; by_cases h : j ∈ T <;> simp [hε, hx, h]
  have πx (a c) : π (x a c) = x a (π c) := by ext T; by_cases h : j ∈ T <;> simp [hπ, hx, h]
  have ππ (c) : π (π c) = π c := by ext T; by_cases h : j ∈ T <;> simp [hπ, h]
  have πε (c) : π (ε c) = 0 := by ext T; by_cases h : j ∈ T <;> simp [hπ, hε, h]
  have επ (c) : ε (π c) = ε c := by ext T; simp [hπ, hε]
  have κπ (c) : κ (π c) = π (κ c) := by
    ext T
    simp only [κ, hπ, kos_apply]
    split
    · exact sum_eq_zero fun i _ => by by_cases h : j = i <;> simp [y, *]
    · simp [*]
  have xx (c) : x (p * q) c = x p (x q c) ∧ x (p * q) c = x q (x p c) := ⟨rfl, pq.eq ▸ rfl⟩
  have S (a) (T : Finset σ) : ∑ i ∈ T, update e j a i = (if j ∈ T then a else 0) + ∑ i ∈ T.erase j, e i := by
    rw [← sum_congr rfl fun i (m : i ∈ T.erase j) => update_of_ne (ne_of_mem_erase m) a e]
    split <;> simp [*]
  have mem (a g c) : c ∈ strand deg (update e j a) g ↔ ∀ T, c T ∈ deg (g + (if j ∈ T then a else 0) + ∑ i ∈ T.erase j, e i) := by
    simp only [Submodule.mem_pi, S, add_assoc, Set.mem_univ, true_imp_iff]
  clear_value ε κ π x
  let α := π + x q * (1 - π)
  let β := x p * π + (1 - π)
  refine (μ.le_inf_add _ (((strand deg (update e j b) (g + a)).map (kos (update z j q))).comap β) _).trans (add_le_add ?_ ?_)
  · rw [← μ.map_left]
    refine μ.mono ?_ le_rfl
    rintro _ ⟨c, ⟨m, z : _ = _⟩, rfl⟩
    refine ⟨(mem ..).2 fun T => ?_, Eq.trans ?_ ((congrArg β z).trans (map_zero _))⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · simpa [β, hx, hπ, h, add_assoc] using this
      · simpa [β, hx, hπ, h, add_right_comm g a] using hp _ _ this
    · simp [β, K, κx pz, εx, πx, πε, επ, κπ, (xx _).1]
      rw [← (xx _).1, ← (xx _).2]; abel
  · refine (mono_sup μ (X' := (strand deg (update e j a) g ⊓ (kos (update z j p)).ker).map α) ?_).trans ?_
    · rintro c ⟨⟨m, z : _ = _⟩, w, n, r⟩
      replace m := (mem ..).1 m
      replace n := (mem ..).1 n
      have z' : π (κ c) = 0 := by simpa [K, πx, πε] using congrArg π z
      have q₁ : π (κ w) = x p (π c) := by simpa [K, β, πx, πε, ππ] using congrArg π r
      have q₂ : -κ (ε w) = x p (ε c) := by simpa [επ, εκ, εx] using congrArg ε q₁
      refine Submodule.mem_sup.2 ⟨_, ⟨π c + ε w, ⟨(mem ..).2 fun T => ?_, ?_⟩, rfl⟩, _, ⟨w - π w, (mem ..).2 fun T => ?_, rfl⟩, ?_⟩
      · by_cases h : j ∈ T
        · simpa [hπ, hε, h] using zsmul_mem (n (T.erase j)) (sign j T)
        · simpa [hπ, hε, h] using m T
      · simp [K, κπ, z', επ, εε, ← q₂]
      · by_cases h : j ∈ T
        · simpa [hπ, h, add_assoc] using n T
        · simp [hπ, h]
      · simp [K, β] at r
        simp [α, K, ππ, πε, κπ, επ, q₁]
        linear_combination (norm := abel) r
    rw [μ.map_left]
    refine μ.mono le_rfl ?_
    rintro _ ⟨c, m, rfl⟩
    refine ⟨α c, (mem ..).2 fun T => ?_, ?_⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · rw [show α c T = q (c T) by simp [α, hx, hπ, h]]
        exact (congrArg deg (by simp only [h, ite_true]; abel)).le (hq _ _ this)
      · simpa [α, hx, hπ, h] using this
    · simp [α, K, κx qz, εx, πx, πε, επ, κπ, (xx _).2]
      abel

structure Acts (δ : C → G) (deg : G → Submodule Λ M) (φ : C →* Module.End Λ M) : Prop where
  add (s t) : δ (s * t) = δ s + δ t
  raises (s g) : ∀ m ∈ deg g, φ s m ∈ deg (g + δ s)

variable {δ : C → G} {deg : G → Submodule Λ M} {φ : C →* Module.End Λ M} {y z : σ → C} {u : C} {g g' : G} {c : Finset σ → M}

theorem commute (s t) : Commute (φ s) (φ t) := (Commute.all ..).map φ

theorem mem_strand {w : σ → G} : c ∈ strand deg w g ↔ ∀ U, c U ∈ deg (g + ∑ j ∈ U, w j) := by simp

variable (φ) in
@[simps] def diag (t : Finset σ → C) : Module.End Λ (Finset σ → M) := ⟨⟨fun c U => φ (t U) (c U), by simp [funext_iff]⟩, by simp [funext_iff]⟩

theorem kos_diag {y' : σ → C} (h : ∀ j, y j * z j = y' j) : kos (φ <| y' ·) (diag φ (u * ∏ j ∈ ·, z j) c) = diag φ (u * ∏ j ∈ ·, z j) (kos (φ <| y ·) c) := by
  ext U
  simp only [kos_apply, diag_apply, map_sum, map_zsmul, ← Module.End.mul_apply, ← map_mul]
  exact sum_congr rfl fun j m => by rw [← h, ← mul_prod_erase _ _ m]; congr 3; ac_rfl

namespace Acts
variable (h : Acts δ deg φ)
include h

theorem mem {m} (s) (k : m ∈ deg g) (e : g + δ s = g') : φ s m ∈ deg g' := e ▸ h.raises s g m k

theorem one : δ 1 = 0 := by simpa using h.add 1 1

theorem prod {ι : Type} (U : Finset ι) (y : ι → C) : δ (∏ j ∈ U, y j) = ∑ j ∈ U, δ (y j) := by
  induction U using Finset.cons_induction <;> simp [h.one, h.add, *]

theorem pow (s) (n : ℕ) : δ (s ^ n) = n • δ s := by simpa using h.prod (range n) fun _ => s

theorem kos_mem (k : c ∈ strand deg (δ <| y ·) g) : kos (φ <| y ·) c ∈ strand deg (δ <| y ·) g := fun U _ => by
  rw [kos_apply]
  exact sum_mem fun j m => zsmul_mem (h.mem _ (k _ trivial) (by rw [add_assoc, sum_erase_add _ _ m])) _

theorem kosLength_pow [Fintype σ] {ε : ℝ≥0∞} (n) (e : σ → ℕ) (l : ∑ j, e j ≤ n)
    (small : ∀ k ≤ e, kosLength μ deg (φ <| y ·) (δ <| y ·) (g + ∑ j, k j • δ (y j)) ≤ ε) :
    kosLength μ deg (fun j => φ (y j ^ (e j + 1))) (fun j => δ (y j ^ (e j + 1))) g ≤ 2 ^ n * ε := by
  induction n using Nat.strong_induction_on generalizing e g with | _ n ih
  by_cases! z : ∀ j, e j = 0
  · exact le_mul_of_one_le_of_le (one_le_pow₀ one_le_two) (by simpa [z] using small 0 bot_le)
  obtain ⟨j, p⟩ := z
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + Pi.single j 1 := ⟨e - Pi.single j 1, funext fun i => by by_cases k : i = j <;> simp [k]; omega⟩
  replace l : ∑ j, e j < n := by simpa [sum_add_distrib] using l
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 l.pos
  have low : update e j 0 ≤ e := by simp
  have a := ih n n.lt_succ_self (g := g + δ (y j)) e (by omega) fun k b => by
    convert small (k + Pi.single j 1) (add_le_add b le_rfl) using 2
    simp [add_smul, sum_add_distrib, Pi.single_apply]; abel
  have b := ih n n.lt_succ_self (update e j 0) ((sum_le_sum fun i _ => low i).trans (by omega)) fun k b => small k (b.trans (low.trans le_self_add))
  rw [pow_succ', mul_assoc, two_mul]
  refine le_trans ?_ (add_le_add a b)
  convert kosLength_mul μ deg (z := fun j => φ (y j ^ (e j + 1))) (fun _ _ => commute ..) (fun _ => commute ..) (fun _ => commute ..) (commute ..)
    (h.raises (y j)) (h.raises (y j ^ (e j + 1))) (fun j => δ (y j ^ (e j + 1))) j g using 2 <;> try congr 1
  all_goals funext i; by_cases k : i = j <;> simp [k, pow_succ' _ (e j + 1), h.add]

end Acts

variable [Fintype σ] {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module Λ (M p)] {deg : ∀ p, G → Submodule Λ (M p)} {φ : ∀ p, C →* Module.End Λ (M p)}
  (h : ∀ p, Acts δ (deg p) (φ p)) {d : ∀ p, M (p + 1) →ₗ[Λ] M p} (mem : ∀ p g, ∀ m ∈ deg (p + 1) g, d p m ∈ deg p g)
  (comm : ∀ p s m, d p (φ (p + 1) s m) = φ p s (d p m))
include h mem comm

theorem stairs (dd : ∀ p m, d p (d (p + 1) m) = 0) {n : ℕ} (card : Fintype.card σ ≤ n) (kills : ∀ p < n, ∀ U : Finset σ, ∀ j, ∀ m ∈ deg (p + 1) (g + p • (δ u + ∑ j ∈ U, δ (y j))), d p m = 0 →
      φ _ (u * y j) m ∈ (deg (p + 2) (g + p • (δ u + ∑ j ∈ U, δ (y j)) + δ (u * y j))).map (d (p + 1))) :
    μ ((deg 1 g ⊓ (d 0).ker).map (φ 1 (u ^ n))) ((deg 2 (g + n • δ u)).map (d 1)) ≤
      ∑ p ∈ range (n + 1), kosLength μ (deg (p + 1)) (fun j => φ _ (y j ^ n)) (fun j => δ (y j ^ n)) (g + n • δ u) := by
  let D (p k : ℕ) := kos fun j => φ p (y j ^ k)
  let K (p k : ℕ) := strand (deg p) (fun j => δ (y j ^ k)) (g + k • δ u)
  let t (p k : ℕ) := diag (φ p) fun U : Finset σ => u ^ k * ∏ j ∈ U, y j ^ k
  let f (p) := (d p).compLeft (Finset σ)
  let V (p k : ℕ) : Submodule Λ (Finset σ → M p) := .pi {U | #U ≤ k} fun _ => ⊥
  let E (p) := μ.homology (D (p + 1) n) (K _ n) (K _ n)
  have Dt (p) {k i} (e : k + i = n) (c) : D p n (t p i c) = t p i (D p k c) := kos_diag (by simp [← e, pow_add])
  have Df (p k c) : f p (D _ k c) = D p k (f p c) := kos_comp (fun _ => comm p _) c
  have tf (p k c) : f p (t _ k c) = t p k (f p c) := funext fun _ => comm ..
  have DD (p k c) : D p k (D p k c) = 0 := kos_kos (fun _ _ => commute ..) c
  have tK {p k i c} (e : k + i = n) (m : c ∈ K p k) : t p i c ∈ K p n := fun U _ => (h p).mem _ (m U trivial) <| by
    simp only [(h 0).add, (h 0).prod, (h 0).pow, ← smul_sum, ← e]; module
  have rest (p) : μ (K (p + 1) n ⊓ (((K (p + 2) n).map (f _)).map (D _ n)).comap (D _ n)) ((K (p + 2) n).map (f _) ⊔ (K _ n).map (D _ n)) ≤ E p := by
    have : (K (p + 2) n).map (f _) ≤ K _ n := Submodule.map_le_iff_le_comap.2 fun c m U t => mem _ _ _ (m U t)
    rw [Submodule.comap_map_eq, sup_comm, ← inf_sup_assoc_of_le _ this, sup_comm]
    exact (μ.sup_sup ..).trans (by simp [E, Gauge.homology])
  have main (i) : ∀ p, p + i = n → μ (K (p + 1) p ⊓ V _ p ⊓ (f p).ker ⊓ (D _ p).ker) ((((K (p + 2) n).map (f _)).map (D _ n)).comap (t _ i)) ≤
      ∑ q ∈ range i, E (p + q + 1) := by
    induction i with
    | zero => exact fun p e => (μ.eq_zero fun c m => by
        rw [show c = 0 from funext fun U => m.1.1.2 U ((card_le_univ U).trans (by omega))]; simp).le
    | succ i ih =>
      intro p e
      have e' : p + 1 + i = n := by omega
      let X := K (p + 2) (p + 1) ⊓ V _ p ⊓ (f _ ∘ₗ D _ (p + 1)).ker
      let Y := (((K (p + 3) n).map (f _)).map (D _ n)).comap (t _ i ∘ₗ D _ (p + 1))
      let Z := (((K (p + 2) n).map (f _)).map (D _ n)).comap (t _ i)
      refine (μ.le_of_map (t _ 1) (X' := X.map (f _)) (Y' := Z) (fun c m => ?_) fun c _ m => ?_).trans ?_
      · have (U : Finset σ) : ∃ b ∈ deg (p + 2) (g + (p + 1) • δ u + ∑ j ∈ U, δ (y j ^ (p + 1))), (#U ≤ p → b = 0) ∧ d _ b = t _ 1 c U := by
          by_cases l : #U ≤ p
          · exact ⟨0, by simp [t, show c U = 0 from m.1.1.2 U l]⟩
          obtain ⟨j, k⟩ : U.Nonempty := card_pos.1 (by omega)
          obtain ⟨b, a, q⟩ := kills p (by omega) U j (c U) (by simpa [(h 0).pow, smul_sum, add_assoc] using m.1.1.1 U trivial) (congrFun m.1.2 U)
          refine ⟨φ _ (∏ i ∈ U.erase j, y i) b, (h _).mem _ a ?_, (absurd · l), ?_⟩
          · simp only [(h 0).add, (h 0).prod, (h 0).pow, ← smul_sum, sum_erase_eq_sub k]; module
          · simp only [comm, q, t, diag_apply, pow_one, ← Module.End.mul_apply, ← map_mul, ← mul_prod_erase _ _ k]; congr 2; ac_rfl
        choose b a v q using this
        replace q : f _ b = _ := funext q
        refine ⟨b, ⟨⟨fun U _ => a U, v⟩, ?_⟩, q⟩
        change f _ (D _ _ b) = 0
        rw [Df, q]
        exact (kos_diag (y := (y · ^ p)) (by simp [pow_add])).trans ((congrArg _ m.2).trans (map_zero _))
      · refine Set.mem_of_eq_of_mem (s := SetLike.coe (Submodule.map ..)) (funext fun U => ?_) m
        simp only [t, diag_apply, ← Module.End.mul_apply, ← map_mul, pow_add, prod_mul_distrib]; congr 2; ac_rfl
      rw [μ.map_left, sum_range_succ']
      refine (μ.le_inf_add _ Y _).trans (add_le_add (le_trans ?_ ((ih _ e').trans (by simp [add_assoc, add_comm 1]))) ?_)
      · refine μ.le_of_map (D _ (p + 1)) (fun c m => ⟨⟨⟨(h _).kos_mem m.1.1, fun U l => ?_⟩, m.2⟩, DD ..⟩) fun _ _ => id
        exact (kos_apply ..).trans (sum_eq_zero fun j k => by rw [show c (U.erase j) = 0 from m.1.2 _ (by simpa [k] using l)]; simp)
      · refine (rest _).trans' (μ.le_of_map (t _ i) (fun c m => ⟨tK e' m.1.1.1, Set.mem_of_eq_of_mem (s := SetLike.coe (Submodule.map ..)) (Dt _ e' c) m.2⟩) fun c _ m => ?_)
        obtain ⟨_, ⟨b, -, rfl⟩, _, ⟨b', m, rfl⟩, q⟩ := Submodule.mem_sup.1 m
        refine ⟨_, ⟨b', m, rfl⟩, ?_⟩
        rw [← tf, ← q, map_add, Df, show f _ (f _ b) = 0 from funext fun _ => dd .., zero_add]
  let s := LinearMap.single Λ (fun _ : Finset σ => M 1) ∅
  have sK {m} (k : m ∈ deg 1 g) : s m ∈ K 1 0 := fun U _ => by by_cases e : U = ∅ <;> simp [s, e, k]
  rw [μ.map_left, sum_range_succ']
  refine (μ.le_inf_add _ ((((K 2 n).map (f 1)).map (D 1 n)).comap (t 1 n ∘ₗ D 1 0 ∘ₗ s)) _).trans (add_le_add ?_ ?_)
  · refine ((main n 0 n.zero_add).trans (sum_le_sum fun q _ => by rw [zero_add]; rfl)).trans'
      (μ.le_of_map (D 1 0 ∘ₗ s) (fun m k => ⟨⟨⟨(h 1).kos_mem (sK k.1), ?_⟩, ?_⟩, DD ..⟩) fun _ _ => id)
    · simp [V, D, kos_apply]
    · have : f 0 (s m) = 0 := funext fun U => by by_cases e : U = ∅ <;> simp [f, s, e, show d 0 m = 0 from k.2]
      exact (Df ..).trans (by rw [this, map_zero])
  · refine (rest 0).trans' (μ.le_of_map (t 1 n ∘ₗ s) (fun m k => ⟨tK n.zero_add (sK k.1.1),
      Set.mem_of_eq_of_mem (s := SetLike.coe (Submodule.map ..)) (Dt _ n.zero_add _) k.2⟩) fun m _ k => ?_)
    obtain ⟨_, ⟨b, k, rfl⟩, _, ⟨b', -, rfl⟩, q⟩ := Submodule.mem_sup.1 k
    exact ⟨b ∅, by simpa using k ∅ trivial, by simpa [f, D, kos_apply, t, s] using congrFun q ∅⟩

end Arakelov.Layers
