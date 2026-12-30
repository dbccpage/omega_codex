import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Mathlib.RingTheory.OrderOfVanishing.Basic
set_option autoImplicit false
open ArtinSoluble.Z
noncomputable section
namespace ArtinGaloisProofs.WittModuleLinearCompactness
variable {p : ℕ} [Fact p.Prime]

theorem limit {n : ℕ} (m : ℕ → Fin n → WittSubring p) : ∃ t : ℕ → Fin n → WittSubring p, ∀ k, t k = m k + (p : WittSubring p) • t (k + 1) := by
  have hp1 : ‖(p : WittSubring p)‖ < 1 := by simpa using WittSubring.norm_p (p := p)
  have hs : ∀ k a, Summable fun l : ℕ => (p : WittSubring p) ^ l * m (k + l) a := fun k a =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hp1) fun l => by
      change ‖(((p : WittSubring p) ^ l * m (k + l) a : WittSubring p) : ℂ_[p])‖ ≤ ‖((p : WittSubring p) : ℂ_[p])‖ ^ l
      rw [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (wittSubring_le_integers (m (k + l) a).2)
  refine ⟨fun k a => ∑' l : ℕ, (p : WittSubring p) ^ l * m (k + l) a, fun k => funext fun a => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [(hs k a).tsum_eq_zero_add, ← (hs (k + 1) a).tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  exact tsum_congr fun l => by rw [pow_succ', mul_assoc, Nat.add_right_comm k 1 l, Nat.add_assoc]

theorem stable {n : ℕ} (N : ℕ → Submodule (WittSubring p) (Fin n → WittSubring p)) (hN : Antitone N) (k : ℕ) :
    ∃ i, ∀ i', i ≤ i' → N i ≤ N i' ⊔ LinearMap.range ((p : WittSubring p) ^ k • (LinearMap.id : (Fin n → WittSubring p) →ₗ[WittSubring p] _)) := by
  let I : Ideal (WittSubring p) := Ideal.span {(p : WittSubring p) ^ k}
  have : IsArtinian (WittSubring p) (WittSubring p ⧸ I) := (isFiniteLength_iff_isNoetherian_isArtinian.1
    (isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero k (WittSubring.irreducible (p := p)).ne_zero)))).2
  let P : (Fin n → WittSubring p) →ₗ[WittSubring p] (Fin n → WittSubring p ⧸ I) := LinearMap.pi fun a => (Submodule.mkQ I).comp (LinearMap.proj a)
  obtain ⟨i, hi⟩ := IsArtinian.monotone_stabilizes
    (⟨fun i => OrderDual.toDual ((N i).map P), fun _ _ h => Submodule.map_mono (hN h)⟩ : ℕ →o (Submodule (WittSubring p) _)ᵒᵈ)
  refine ⟨i, fun i' h x hx => ?_⟩
  have hx' : P x ∈ (N i').map P := by
    have e : (N i).map P = (N i').map P := hi i' h
    exact e ▸ Submodule.mem_map_of_mem hx
  obtain ⟨y, hy, e⟩ := hx'
  have hd : ∀ a, ∃ c, x a - y a = c * (p : WittSubring p) ^ k := fun a => by
    have e1 : (Submodule.Quotient.mk (y a) : WittSubring p ⧸ I) = Submodule.Quotient.mk (x a) := congrFun e a
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.eq I).1 e1.symm)
    exact ⟨c, hc.symm⟩
  choose c hc using hd
  refine Submodule.mem_sup.2 ⟨y, hy, x - y, ⟨c, funext fun a => ?_⟩, add_sub_cancel y x⟩
  simp [hc a, mul_comm]

theorem cosets_free {n : ℕ} (N : ℕ → Submodule (WittSubring p) (Fin n → WittSubring p)) (hN : Antitone N) (x : ℕ → Fin n → WittSubring p)
    (hx : ∀ i, x (i + 1) - x i ∈ N i) : ∃ y, ∀ i, y - x i ∈ N i := by
  have hxx : ∀ i j, i ≤ j → x j - x i ∈ N i := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih => simpa using (N i).add_mem (hN h (hx j)) ih
  choose f hf using stable N hN
  let g : ℕ → ℕ := fun k => Nat.rec (f 0) (fun k g => max (max g (k + 1)) (f (k + 1))) k
  have g_succ : ∀ k, g k ≤ g (k + 1) ∧ k + 1 ≤ g (k + 1) ∧ f (k + 1) ≤ g (k + 1) := fun k =>
    ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), le_max_right _ _⟩
  have gk : ∀ k, f k ≤ g k ∧ k ≤ g k := fun k => by
    cases k with
    | zero => exact ⟨le_rfl, Nat.zero_le _⟩
    | succ k => exact ⟨(g_succ k).2.2, (g_succ k).2.1⟩
  have key : ∀ k (a : Fin n → WittSubring p), a - x (g k) ∈ N (g k) → ∃ m : Fin n → WittSubring p,
      (a + (p : WittSubring p) ^ k • m) - x (g (k + 1)) ∈ N (g (k + 1)) := fun k a ha => by
    have h : x (g (k + 1)) - a ∈ N (g k) := by simpa using (N (g k)).sub_mem (hxx _ _ (g_succ k).1) ha
    obtain ⟨u, hu, v, ⟨m, rfl⟩, e⟩ := Submodule.mem_sup.1
      (hf k _ ((gk k).1.trans (g_succ k).1) (hN (gk k).1 h))
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at e
    refine ⟨m, ?_⟩
    convert (N (g (k + 1))).neg_mem hu using 1
    rw [eq_add_of_sub_eq e.symm]; abel
  choose M hM using key
  let a : (k : ℕ) → {a : Fin n → WittSubring p // a - x (g k) ∈ N (g k)} := fun k =>
    Nat.rec ⟨x (g 0), by simp⟩ (fun k a => ⟨_, hM k a.1 a.2⟩) k
  obtain ⟨t, ht⟩ := limit fun k => M k (a k).1 (a k).2
  have he : ∀ k, (a 0).1 + t 0 = (a k).1 + (p : WittSubring p) ^ k • t k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, ht k, show (a (k + 1)).1 = (a k).1 + (p : WittSubring p) ^ k • M k (a k).1 (a k).2 from rfl, smul_add, smul_smul,
        ← pow_succ, add_assoc]
  refine ⟨(a 0).1 + t 0, fun i => ?_⟩
  have h0 : Submodule.mkQ (N i) ((a 0).1 + t 0 - x i) ∈
      (⨅ k : ℕ, (IsLocalRing.maximalIdeal (WittSubring p)) ^ k • (⊤ : Submodule (WittSubring p) ((Fin n → WittSubring p) ⧸ N i))) := by
    refine Submodule.mem_iInf _ |>.2 fun k => ?_
    let K := max k i
    have hK : i ≤ g K := (le_max_right k i).trans (gk K).2
    have h1 : (a K).1 - x i ∈ N i := by simpa using (N i).add_mem (hN hK (a K).2) (hxx i _ hK)
    have h2 : Submodule.mkQ (N i) ((a K).1 - x i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 h1
    rw [he K, add_sub_right_comm, map_add, h2, zero_add, map_smul]
    refine Submodule.smul_mem_smul (Ideal.pow_le_pow_right (le_max_left k i) ?_) Submodule.mem_top
    exact Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).2 (WittSubring.irreducible (p := p)).1) _
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top, Submodule.mem_bot] at h0
  exact (Submodule.Quotient.mk_eq_zero _).1 h0

variable {V : Type} [AddCommGroup V] [Module (WittSubring p) V]

theorem cosets (N : ℕ → Submodule (WittSubring p) V) (hN : Antitone N) (h0 : (N 0).FG) (x : ℕ → V)
    (hx : ∀ i, x (i + 1) - x i ∈ N i) : ∃ y, ∀ i, y - x i ∈ N i := by
  have : Module.Finite (WittSubring p) (N 0) := Module.Finite.iff_fg.2 h0
  obtain ⟨n, F, hF⟩ := Module.Finite.exists_fin' (WittSubring p) (N 0)
  have hd : ∀ i, x i - x 0 ∈ N 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => simpa using (N 0).add_mem (hN (Nat.zero_le i) (hx i)) ih
  choose z hz using fun i => hF ⟨x i - x 0, hd i⟩
  obtain ⟨y, hy⟩ := cosets_free (fun i => (N i).comap ((N 0).subtype.comp F))
    (fun i j h => Submodule.comap_mono (hN h)) z fun i => by
      show ((F (z (i + 1) - z i) : N 0) : V) ∈ N i
      rw [map_sub, hz, hz]; simpa using hx i
  refine ⟨(F y : V) + x 0, fun i => ?_⟩
  have h : ((F (y - z i) : N 0) : V) ∈ N i := hy i
  rw [map_sub, hz] at h
  simpa [sub_sub_eq_add_sub] using h

end ArtinGaloisProofs.WittModuleLinearCompactness
