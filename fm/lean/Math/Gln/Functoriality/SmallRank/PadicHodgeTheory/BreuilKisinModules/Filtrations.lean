import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DivisionByXi
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

namespace BreuilKisin.PowerSeriesFiltrations
noncomputable section
section
variable {B B' : Type} [AddCommGroup B] [AddCommGroup B']
def Cl (F : ℕ → AddSubgroup B) (T : Set B) : Set B := {b | ∀ k, ∃ t ∈ T, b - t ∈ F k}
def FiltrationContinuous (F : ℕ → AddSubgroup B) (F' : ℕ → AddSubgroup B') (f : B →+ B') : Prop :=
  ∀ k, ∃ N, ∀ b ∈ F N, f b ∈ F' k
structure IsCompleteFiltration (F : ℕ → AddSubgroup B) : Prop where
  anti : Antitone F
  sep : ∀ b, (∀ k, b ∈ F k) → b = 0
  cpl : ∀ x : ℕ → B, (∀ k, x (k + 1) - x k ∈ F k) → ∃ L, ∀ k, L - x k ∈ F k
variable {F : ℕ → AddSubgroup B} {F' : ℕ → AddSubgroup B'}
theorem sub_cl {T : Set B} {b} (h : b ∈ T) : b ∈ Cl F T := fun _ => ⟨b, h, by simp⟩
theorem cl_cl {T : Set B} {b} (h : b ∈ Cl F (Cl F T)) : b ∈ Cl F T := fun k => by
  obtain ⟨t, ht, e⟩ := h k
  obtain ⟨s, hs, e'⟩ := ht k
  exact ⟨s, hs, by simpa using add_mem e e'⟩
theorem FiltrationContinuous.cl {f : B →+ B'} (hf : FiltrationContinuous F F' f) {T T' b} (h : b ∈ Cl F T) (m : ∀ t ∈ T, f t ∈ T') :
    f b ∈ Cl F' T' := fun k => by
  obtain ⟨N, hN⟩ := hf k
  obtain ⟨t, ht, e⟩ := h N
  exact ⟨f t, m t ht, by simpa using hN _ e⟩
theorem FiltrationContinuous.sub (hF : IsCompleteFiltration F) {f g : B →+ B'} (hf : FiltrationContinuous F F' f) (hg : FiltrationContinuous F F' g) : FiltrationContinuous F F' (f - g) :=
  fun k => by
    obtain ⟨N, hN⟩ := hf k
    obtain ⟨M, hM⟩ := hg k
    exact ⟨max N M, fun b hb => sub_mem (hN b (hF.anti (le_max_left _ _) hb))
      (hM b (hF.anti (le_max_right _ _) hb))⟩
theorem FiltrationContinuous.comp {B'' : Type} [AddCommGroup B''] {F'' : ℕ → AddSubgroup B''} {g : B' →+ B''} {f : B →+ B'}
    (hg : FiltrationContinuous F' F'' g) (hf : FiltrationContinuous F F' f) : FiltrationContinuous F F'' (g.comp f) := fun k => by
  obtain ⟨N, hN⟩ := hg k
  obtain ⟨M, hM⟩ := hf N
  exact ⟨M, fun b hb => hN _ (hM b hb)⟩
theorem FiltrationContinuous.sum (hF : IsCompleteFiltration F) {ι : Type} (s : Finset ι) {f : ι → B →+ B'} (hf : ∀ i, FiltrationContinuous F F' (f i)) :
    FiltrationContinuous F F' (∑ i ∈ s, f i) := fun k => by
  choose N hN using fun i => hf i k
  refine ⟨s.sup N, fun b hb => ?_⟩
  rw [AddMonoidHom.finsetSum_apply]
  exact sum_mem fun i hi => hN i b (hF.anti (Finset.le_sup hi) hb)
theorem filtrationContinuous_id : FiltrationContinuous F F (AddMonoidHom.id B) := fun k => ⟨k, fun _ h => h⟩
theorem FiltrationContinuous.eq (hF : IsCompleteFiltration F) (hF' : IsCompleteFiltration F') {f g : B →+ B'} (hf : FiltrationContinuous F F' f) (hg : FiltrationContinuous F F' g) {T b}
    (h : b ∈ Cl F T) (m : ∀ t ∈ T, f t = g t) : f b = g b :=
  sub_eq_zero.1 (hF'.sep _ fun k => by
    obtain ⟨t, rfl, e⟩ := (hf.sub hF hg).cl (T' := {0}) h (fun t ht => by simp [m t ht]) k
    simpa using e)
theorem ex_ext (hF : IsCompleteFiltration F) (hF' : IsCompleteFiltration F') (G : AddSubgroup (B × B'))
    (hd : ∀ b k, ∃ g ∈ G, b - g.1 ∈ F k) (hc : ∀ k, ∃ N, ∀ g ∈ G, g.1 ∈ F N → g.2 ∈ F' k) :
    ∃ l : B →+ B', (∀ g ∈ G, l g.1 = g.2) ∧
      ∀ k N, (∀ g ∈ G, g.1 ∈ F N → g.2 ∈ F' k) → ∀ b ∈ F N, l b ∈ F' k := by
  choose N0 hN0 using hc
  let N : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N0
  have mN : Monotone N := fun a b h => Finset.sup_mono (Finset.range_mono (by omega))
  have hN : ∀ k, ∀ g ∈ G, g.1 ∈ F (N k) → g.2 ∈ F' k := fun k g hg h =>
    hN0 k g hg (hF.anti (Finset.le_sup (f := N0) (Finset.self_mem_range_succ k)) h)
  have ex : ∀ b, ∃ y, ∀ k, ∀ g ∈ G, b - g.1 ∈ F (N k) → y - g.2 ∈ F' k := fun b => by
    choose g hg e using fun k => hd b (N k)
    have key : ∀ k, ∀ g' ∈ G, b - g'.1 ∈ F (N k) → g'.2 - (g k).2 ∈ F' k := fun k g' h1 h2 =>
      hN k (g' - g k) (sub_mem h1 (hg k)) (by simpa using sub_mem (e k) h2)
    obtain ⟨L, hL⟩ := hF'.cpl (fun k => (g k).2) fun k =>
      key k _ (hg _) (hF.anti (mN k.le_succ) (e _))
    exact ⟨L, fun k g' h1 h2 => by simpa using sub_mem (hL k) (key k g' h1 h2)⟩
  choose l hl using ex
  refine ⟨AddMonoidHom.mk' l fun a b => sub_eq_zero.1 (hF'.sep _ fun k => ?_), fun g hg =>
    sub_eq_zero.1 (hF'.sep _ fun k => hl _ k g hg (by simp)), fun k M hM b hb => ?_⟩
  · obtain ⟨g, hg, e⟩ := hd a (N k)
    obtain ⟨g', hg', e'⟩ := hd b (N k)
    have := hl (a + b) k _ (add_mem hg hg') (by convert add_mem e e' using 1; simp; abel)
    convert sub_mem (sub_mem this (hl a k g hg e)) (hl b k g' hg' e') using 1
    simp; abel
  · obtain ⟨g, hg, e⟩ := hd b (max M (N k))
    have := hM g hg (by simpa using sub_mem hb (hF.anti (le_max_left _ _) e))
    simpa using add_mem (hl b k g hg (hF.anti (le_max_right _ _) e)) this
end

variable {p : ℕ} [Fact p.Prime]
variable (p) in
def AinfAdicFiltration (k : ℕ) : AddSubgroup (Ainf p) := (J0 p ^ k).toAddSubgroup
theorem fiJ : IsCompleteFiltration (AinfAdicFiltration p) :=
  have := A_complete (p := p)
  ⟨fun _ _ h _ hx => pow_le_pow_right h hx, fun _ h => haus_eq (J0 p) h, prec_seq (J0 p)⟩
theorem filtrationContinuous_ainf_mulLeft (a : Ainf p) : FiltrationContinuous (AinfAdicFiltration p) (AinfAdicFiltration p) (AddMonoidHom.mulLeft a) :=
  fun k => ⟨k, fun _ h => mul_mem_left (J0 p ^ k) a h⟩
theorem cnJ (f : Ainf p →+* Ainf p) (h : ∀ a ∈ J0 p, f a ∈ J0 p) : FiltrationContinuous (AinfAdicFiltration p) (AinfAdicFiltration p) f :=
  fun k => ⟨k, fun _ hb => map_mem_pow f h hb⟩
variable (p) in
def PrimePowMultiples₃ (k : ℕ) : AddSubgroup (B0 p) where
  carrier := {y | IsPowMultipleOfAmax p _ k y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by rw [map_add, mul_add]⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, by simp⟩
theorem mem_Sm_iff_mem_FB (k : ℕ) (x) : x ∈ PrimePowMultiples₃ p k ↔ x ∈ FB p _ ((0 : ℤ) + k) := by rw [zero_add, mem_FB_natCast_iff_SmB]; rfl
theorem fiS : IsCompleteFiltration (PrimePowMultiples₃ p) :=
  ⟨fun _ _ h _ hx => (mem_Sm_iff_mem_FB _ _).2 (FB_le_FB_of_le (by omega) ((mem_Sm_iff_mem_FB _ _).1 hx)),
    fun b h => eq_zero_of_forall_mem_FB_add (PadicHodge.max _ coef_padicInt₂) 0 b fun k => (mem_Sm_iff_mem_FB _ _).1 (h k), fun x h => by
      simp only [mem_Sm_iff_mem_FB] at h ⊢; exact exists_limit_of_sub_mem_FB_add (PadicHodge.max _ coef_padicInt₂) 0 x h⟩
theorem mul_mem_smallFiltration {a b x y} (hx : x ∈ PrimePowMultiples₃ p a) (hy : y ∈ PrimePowMultiples₃ p b) : x * y ∈ PrimePowMultiples₃ p (a + b) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨z * w, by rw [pow_add, map_mul]; ring⟩
theorem p_pow_mul_mem_Sm_iff (n k : ℕ) (x : B0 p) : (p : B0 p) ^ n * x ∈ PrimePowMultiples₃ p (k + n) ↔ x ∈ PrimePowMultiples₃ p k :=
  exists_congr fun z => by rw [add_comm, pow_add, mul_assoc, (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_right_inj]
theorem exists_p_pow_mul_mem_Sm_zero (x : B0 p) : ∃ c, (p : B0 p) ^ c * x ∈ PrimePowMultiples₃ p 0 :=
  let ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB x; ⟨n, z, by rw [e]; simp⟩
theorem filtrationContinuous_small_mulLeft (x : B0 p) : FiltrationContinuous (PrimePowMultiples₃ p) (PrimePowMultiples₃ p) (AddMonoidHom.mulLeft x) := fun k => by
  obtain ⟨c, hc⟩ := exists_p_pow_mul_mem_Sm_zero x
  refine ⟨k + c, fun b hb => (p_pow_mul_mem_Sm_iff c k _).1 ?_⟩
  simpa [mul_assoc] using mul_mem_smallFiltration hc hb
theorem map_mem_Sm (m : Mor p ℤ_[p] ℤ_[p]) {k x} (h : x ∈ PrimePowMultiples₃ p k) : m.B x ∈ PrimePowMultiples₃ p k :=
  (mem_Sm_iff_mem_FB _ _).2 (map_mem_FB_of_mem_FB m ((mem_Sm_iff_mem_FB _ _).1 h))
theorem filtrationContinuous_morphism (m : Mor p ℤ_[p] ℤ_[p]) : FiltrationContinuous (PrimePowMultiples₃ p) (PrimePowMultiples₃ p) m.B := fun k => ⟨k, fun _ => map_mem_Sm m⟩
theorem mor_i (m : Mor p ℤ_[p] ℤ_[p]) (a) : m.B (iB _ a) = iB _ (m.f a) := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
theorem alg_lid (x : ℤ_[p] ⊗[ℤ_[p]] Ainf p) :
    algebraMap _ (AinfWithCoefficients p ℤ_[p]) x = iR p _ (Algebra.TensorProduct.lid ℤ_[p] (Ainf p) x) := by
  obtain ⟨a, rfl⟩ := (Algebra.TensorProduct.lid ℤ_[p] (Ainf p)).symm.surjective x
  rw [AlgEquiv.apply_symm_apply]; rfl
theorem iB_mem_Sm_iff (k : ℕ) (a : Ainf p) : iB _ a ∈ PrimePowMultiples₃ p k ↔ a ∈ J0 p ^ k := by
  constructor
  · rintro ⟨z, hz⟩
    have h1 : iR p ℤ_[p] a ∈ CompletedAinfIdeal p _ ^ k := aM_dvd coef_padicInt₂ ⟨z, amax_to_bmaxPlus_injective (by
      rw [map_mul, map_pow, map_natCast]; exact hz)⟩
    have h2 := isCpl_algebraMap_JA_JR.mem (1 ⊗ₜ a) k h1
    have := map_mem_pow (Algebra.TensorProduct.lid ℤ_[p] (Ainf p)).toRingHom (K := J0 p)
      (I := TensorAinfIdeal p _) (fun x hx => by
        have : TensorAinfIdeal p ℤ_[p] ≤ (J0 p).comap (Algebra.TensorProduct.lid ℤ_[p] (Ainf p)).toRingHom := by
          rw [TensorAinfIdeal, map_le_iff_le_comap]; intro a ha; simpa using ha
        exact this hx) h2
    simpa using this
  · intro h
    obtain ⟨z, hz⟩ := aM_dvd' (iR_mem_JR_pow (A := ℤ_[p]) h)
    exact ⟨z, by have := congrArg (mB p _) hz; rwa [map_mul, map_pow, map_natCast] at this⟩
theorem iB_mem_Sm_zero (a : Ainf p) : iB _ a ∈ PrimePowMultiples₃ p 0 := (iB_mem_Sm_iff _ _).2 (by simp)
theorem iB_injective_filtration : Function.Injective (iB (p := p) ℤ_[p]) :=
  (injective_iff_map_eq_zero _).2 fun a h => fiJ.sep a fun k => (iB_mem_Sm_iff k a).1 (by rw [h]; exact zero_mem _)
theorem filtrationContinuous_iB : FiltrationContinuous (AinfAdicFiltration p) (PrimePowMultiples₃ p) (iB (p := p) ℤ_[p]) := fun k => ⟨k, fun _ h => (iB_mem_Sm_iff _ _).2 h⟩
def Lc (S : Subring (Ainf p)) : Subring (B0 p) where
  carrier := {b | ∃ c : ℕ, ∃ s ∈ S, (p : B0 p) ^ c * b = iB _ s}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨0, 1, one_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨c, s, hs, e⟩ ⟨d, t, ht, e'⟩
    refine ⟨c + d, p ^ d * s + p ^ c * t, add_mem (mul_mem (pow_mem (natCast_mem _ _) _) hs)
      (mul_mem (pow_mem (natCast_mem _ _) _) ht), ?_⟩
    rw [map_add, map_mul, map_mul, ← e, ← e', map_pow, map_pow, map_natCast]; ring
  mul_mem' := by
    rintro a b ⟨c, s, hs, e⟩ ⟨d, t, ht, e'⟩
    exact ⟨c + d, s * t, mul_mem hs ht, by rw [map_mul, ← e, ← e']; ring⟩
  neg_mem' := by
    rintro a ⟨c, s, hs, e⟩
    exact ⟨c, -s, neg_mem hs, by rw [map_neg, ← e]; ring⟩
theorem i_Lc {S : Subring (Ainf p)} {s} (h : s ∈ S) : iB _ s ∈ Lc S := ⟨0, s, h, by simp⟩
theorem dense (b : B0 p) : b ∈ Cl (PrimePowMultiples₃ p) (Lc (⊤ : Subring (Ainf p))) := fun k => by
  obtain ⟨n, z, e⟩ := exists_p_pow_mul_eq_mB b
  obtain ⟨y, w, hw⟩ := M_dense z (k + n)
  obtain ⟨m, hm⟩ := M0_rep y
  obtain ⟨j, -, hj⟩ := hm m le_rfl
  obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense j (k + (n + m))
  obtain ⟨w', hw'⟩ := aM_dvd' hx
  obtain ⟨q, hq⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow (n + m)
  refine ⟨q⁻¹ * iB ℤ_[p] (Algebra.TensorProduct.lid ℤ_[p] (Ainf p) x), ⟨n + m, _, trivial, by
    rw [← hq, Units.mul_inv_cancel_left]⟩, (p_pow_mul_mem_Sm_iff (n + m) k _).1 ⟨w + w', ?_⟩⟩
  have e1 := congrArg (mB p _) hw
  have e2 := congrArg (mB p _) hw'
  have e3 := congrArg (fun t => mB p _ (m0 p _ t)) hj
  simp only [map_mul, map_sub, map_pow, map_natCast, m0_a0, alg_lid] at e1 e2 e3
  rw [mul_sub, ← hq, Units.mul_inv_cancel_left, hq, map_add]
  change _ - mB p _ (aM p _ (iR p _ _)) = _ * (mB p _ w + mB p _ w')
  linear_combination (p : B0 p) ^ m * e + (p : B0 p) ^ m * e1 + e2 + e3
def ClR {R : Type} [CommRing R] {F : ℕ → AddSubgroup R}
    (cn_mul : ∀ x, FiltrationContinuous F F (AddMonoidHom.mulLeft x)) (S : Subring R) : Subring R where
  carrier := Cl F S
  zero_mem' := sub_cl (zero_mem _)
  one_mem' := sub_cl (one_mem _)
  add_mem' := fun {a b} ha hb => cl_cl fun k => by
    obtain ⟨s, hs, e⟩ := ha k
    obtain ⟨t, ht, e'⟩ := hb k
    exact ⟨s + t, sub_cl (add_mem hs ht), by convert add_mem e e' using 1; ring⟩
  mul_mem' := fun {a b} ha hb => cl_cl ((cn_mul a).cl hb fun t ht => by
    have := (cn_mul t).cl (T' := S) ha fun s hs => mul_mem ht hs
    simpa [mul_comm] using this)
  neg_mem' := fun {a} ha k => by
    obtain ⟨s, hs, e⟩ := ha k
    exact ⟨-s, neg_mem hs, by convert neg_mem e using 1; ring⟩
def DivisionContinuous (x : B0 p) : Prop := ∀ k, ∃ N, ∀ y, x * y ∈ PrimePowMultiples₃ p N → y ∈ PrimePowMultiples₃ p k
theorem DivisionContinuous.mul {x y : B0 p} (h : DivisionContinuous x) (h' : DivisionContinuous y) : DivisionContinuous (x * y) := fun k => by
  obtain ⟨N, hN⟩ := h' k
  obtain ⟨M, hM⟩ := h N
  exact ⟨M, fun z hz => hN _ (hM _ (by rwa [← mul_assoc]))⟩
theorem DivisionContinuous.of_dvd {x y : B0 p} (h : DivisionContinuous y) (d : x ∣ y) : DivisionContinuous x := fun k => by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨N, hN⟩ := h k
  obtain ⟨M, hM⟩ := filtrationContinuous_small_mulLeft c N
  exact ⟨M, fun z hz => hN _ (by simpa [mul_left_comm, mul_assoc] using hM _ hz)⟩
theorem DivisionContinuous.closed {x b : B0 p} (h : DivisionContinuous x) (hb : b ∈ Cl (PrimePowMultiples₃ p) {y | x ∣ y}) : x ∣ b := by
  choose N0 hN0 using h
  let N : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N0 + k
  have mN : Monotone N := fun a b h => add_le_add (Finset.sup_mono (Finset.range_mono (by omega))) h
  have hN : ∀ k y, x * y ∈ PrimePowMultiples₃ p (N k) → y ∈ PrimePowMultiples₃ p k := fun k y h => hN0 k y (fiS.anti
    ((Finset.le_sup (f := N0) (Finset.self_mem_range_succ k)).trans (Nat.le_add_right _ _)) h)
  choose t ht e using fun k => hb (N k)
  choose y hy using ht
  obtain ⟨L, hL⟩ := fiS.cpl y fun k => hN k _ (by
    convert sub_mem (e k) (fiS.anti (mN k.le_succ) (e (k + 1))) using 1; rw [hy, hy]; ring)
  refine ⟨L, sub_eq_zero.1 (fiS.sep _ fun k => ?_)⟩
  obtain ⟨M, hM⟩ := filtrationContinuous_small_mulLeft x k
  have h1 := hM _ (fiS.anti (le_max_right k M) (hL (max k M)))
  have h2 := fiS.anti ((le_max_left k M).trans (Nat.le_add_left _ _)) (e (max k M))
  convert sub_mem h2 h1 using 1
  rw [hy]; simp; ring
theorem divisionContinuous_teichmuller_pFlat_pow (c : ℕ) : DivisionContinuous (iB _ (tm (pb p) ^ c)) := fun k => ⟨k + c, fun y hy => by
  obtain ⟨t, ⟨n, a, -, e⟩, ht⟩ := dense y (k + c)
  have h1 : iB _ (tm (pb p) ^ c) * t ∈ PrimePowMultiples₃ p (k + c) := by
    have := mul_mem_smallFiltration (iB_mem_Sm_zero (tm (pb p) ^ c)) ht
    rw [zero_add] at this
    convert sub_mem hy this using 1; ring
  rw [← p_pow_mul_mem_Sm_iff n, mul_left_comm, e, ← map_mul, iB_mem_Sm_iff, ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat, sup_comm, add_right_comm] at h1
  have h2 := ((A_Reg (b := tm (pb p)) (by rw [coeffZero_teichmuller]; exact pFlat_ne_zero₇)).symm fun x e =>
    (mul_eq_zero.1 e).resolve_left fun h => pFlat_ne_zero₇ (by rw [← coeffZero_teichmuller (pb p), h, map_zero])).mem_pow _ _ _ h1
  rw [sup_comm, ← ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat, ← iB_mem_Sm_iff, ← e, p_pow_mul_mem_Sm_iff] at h2
  simpa using add_mem (fiS.anti (Nat.le_add_right k c) ht) h2⟩
theorem divisionContinuous_teichmuller {v : Fl p} (h : v ≠ 0) : DivisionContinuous (iB _ (tm v)) :=
  let ⟨N, hN⟩ := exists_dvd_pFlat_pow₂ h
  (divisionContinuous_teichmuller_pFlat_pow N).of_dvd (map_dvd _ (by rw [← tiltTeichmuller_pow]; exact map_dvd _ hN))
theorem bd_mu (hR : T.PeriodRingPropertiesAll p) : DivisionContinuous (iB _ (mu p)) := by
  obtain ⟨c, hc⟩ := (hR _ coef_padicInt₂).tdiv 1
  exact DivisionContinuous.of_dvd (y := tB p _) (fun k => ⟨k + c, fun y h => hc k y (by rwa [pow_one])⟩) t_mu.symm.dvd
end
end BreuilKisin.PowerSeriesFiltrations
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Finset

namespace BreuilKisin.PowerSeriesFiltrations
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure IsWittRingOfResidueField (K : PadicCoeffField p) (W : Subring (Ainf p)) : Prop where
  eq : ∀ a, a ∈ W ↔ a ∈ WittResidueFieldSet K
  max : (span {(p : W)}).IsMaximal
  cpl : IsAdicComplete (span {(p : W)}) W
  bij : Set.BijOn φA (WittResidueFieldSet K) (WittResidueFieldSet K)
  sat : ∀ b : Ainf p, p * b ∈ W → b ∈ W
theorem exists_isWittRingOfResidueField (h : T.WkR p) (K : PadicCoeffField p) (hK : FiniteDimensional ℚ_[p] K) : ∃ W, IsWittRingOfResidueField K W := by
  obtain ⟨W, e, h1, h2, h3, -, h4, h5⟩ := h K hK
  have e' : ∀ a, a ∈ W ↔ a ∈ WittResidueFieldSet K := fun a => by rw [← e]; rfl
  exact ⟨W, e', PrincipalIdealRing.isMaximal_of_irreducible h2, h3, h4,
    fun b hb => (e' _).2 (h5 _ ((e' _).1 hb) b rfl)⟩
structure IsTopologicallyNilpotentNeZero (v : Fl p) : Prop where
  ne : v ≠ 0
  lt : nF v < 1
theorem IsTopologicallyNilpotentNeZero.pow {v : Fl p} (h : IsTopologicallyNilpotentNeZero v) {m : ℕ} (hm : 0 < m) : IsTopologicallyNilpotentNeZero (v ^ m) :=
  ⟨pow_ne_zero _ h.ne, by rw [tiltNorm_pow₃]; exact pow_lt_one₀ (tiltNorm_nonneg₄ _) h.lt hm.ne'⟩
theorem Vv_pb₂ : IsTopologicallyNilpotentNeZero (pb p) := ⟨pFlat_ne_zero₇, by rw [tiltNorm_pFlat₄]; exact norm_p_lt⟩
def BreuilKisinRingClosure (W : Subring (Ainf p)) (v : Fl p) : Subring (Ainf p) :=
  ClR filtrationContinuous_ainf_mulLeft (Subring.closure (W ∪ {tm v}))
variable {K : PadicCoeffField p} {W : Subring (Ainf p)} {v : Fl p}
theorem mem_closedAdjoin_of_mem {w} (h : w ∈ W) : w ∈ BreuilKisinRingClosure W v := sub_cl (Subring.subset_closure (.inl h))
theorem teichmuller_mem_closedAdjoin : tm v ∈ BreuilKisinRingClosure W v := sub_cl (Subring.subset_closure (.inr rfl))
theorem mem_SS_of_mem_Cl {x} (h : x ∈ Cl (AinfAdicFiltration p) (BreuilKisinRingClosure W v)) : x ∈ BreuilKisinRingClosure W v := cl_cl h
theorem closedAdjoin_le {S : Subring (Ainf p)} (h1 : W ≤ S) (h2 : tm v ∈ S) (h3 : Cl (AinfAdicFiltration p) S ⊆ S) :
    BreuilKisinRingClosure W v ≤ S := fun _ hx => h3 (filtrationContinuous_id.cl hx fun _ ht =>
  Subring.closure_le.2 (by rintro _ (h | rfl); exacts [h1 h, h2]) ht)
theorem SS_pow_le (m : ℕ) : BreuilKisinRingClosure W (v ^ m) ≤ BreuilKisinRingClosure W v :=
  closedAdjoin_le (fun _ => mem_closedAdjoin_of_mem) (by rw [tiltTeichmuller_pow]; exact pow_mem teichmuller_mem_closedAdjoin _) fun _ => mem_SS_of_mem_Cl
theorem IsTopologicallyNilpotentNeZero.c0 (h : IsTopologicallyNilpotentNeZero v) (n : ℕ) : c0 (tm v ^ n) ≠ 0 := by rw [map_pow, coeffZero_teichmuller]; exact pow_ne_zero _ h.ne
theorem IsTopologicallyNilpotentNeZero.teichmuller_ne_zero_of_topologicallyNilpotent (h : IsTopologicallyNilpotentNeZero v) : tm v ≠ 0 := fun e => h.c0 1 (by simp [e])
theorem IsTopologicallyNilpotentNeZero.memJ (h : IsTopologicallyNilpotentNeZero v) (k : ℕ) : ∃ N, tm v ^ N ∈ J0 p ^ k := by
  obtain ⟨N, hN⟩ := pow_mem_J (b := tm v) (by rw [coeffZero_teichmuller]; exact h.lt)
  exact ⟨N * k, by rw [pow_mul]; exact pow_mem_pow hN k⟩
theorem IsTopologicallyNilpotentNeZero.haus (h : IsTopologicallyNilpotentNeZero v) {x} (hx : ∀ N, tm v ^ N ∣ x) : x = 0 := fiJ.sep x fun k =>
  let ⟨N, hN⟩ := h.memJ k; mem_of_dvd (J0 p ^ k) (hx N) hN
theorem IsTopologicallyNilpotentNeZero.pi (h : IsTopologicallyNilpotentNeZero v) : piA p (tm v) = 0 := ainfProj_teichmuller_eq_zero fl1 h.lt
theorem IsWittRingOfResidueField.pi (h : IsWittRingOfResidueField K W) {w} (hw : w ∈ W) : piA p w = w := WittVector.ext fun i => by
  obtain ⟨f, f1, f2⟩ := ((h.eq _).1 hw i).1
  exact (fl1.pi0_fix _ f f1 f2).1
theorem pi_J_dvd {k : ℕ} {x : Ainf p} (h : x ∈ J0 p ^ (k + 1)) : (p : Ainf p) ^ k ∣ piA p x := by
  obtain ⟨y, z, rfl⟩ := exists_eq_p_pow_add_pFlat_pow_of_mem_ainfIdeal_pow h
  simp [Vv_pb₂.pi]
theorem IsWittRingOfResidueField.sat' (h : IsWittRingOfResidueField K W) (k : ℕ) {b} (hb : (p : Ainf p) ^ k * b ∈ W) : b ∈ W := by
  induction k with
  | zero => simpa using hb
  | succ k ih => exact ih (h.sat _ (by rwa [← mul_assoc, ← pow_succ']))
theorem IsWittRingOfResidueField.lim (h : IsWittRingOfResidueField K W) (x : ℕ → Ainf p) (hx : ∀ k, x k ∈ W)
    (d : ∀ k, (p : Ainf p) ^ k ∣ x (k + 1) - x k) : ∃ w ∈ W, ∀ k, (p : Ainf p) ^ k ∣ w - x k := by
  have := h.cpl
  obtain ⟨L, hL⟩ := prec_dvd (p : W) (fun k => ⟨x k, hx k⟩) fun k => by
    obtain ⟨c, hc⟩ := d k
    exact ⟨⟨c, h.sat' k (hc ▸ sub_mem (hx _) (hx _))⟩, Subtype.ext (by simpa using hc)⟩
  exact ⟨L, L.2, fun k => by simpa using map_dvd W.subtype (hL k)⟩
theorem sum_dvd (a : ℕ → Ainf p) (V : Ainf p) {n m : ℕ} (h : n ≤ m) :
    V ^ n ∣ ∑ i ∈ range m, a i * V ^ i - ∑ i ∈ range n, a i * V ^ i := by
  rw [← sum_Ico_eq_sub _ h]
  exact dvd_sum fun i hi => (pow_dvd_pow _ (mem_Ico.1 hi).1).mul_left _
theorem IsTopologicallyNilpotentNeZero.ex_sum (h : IsTopologicallyNilpotentNeZero v) (a : ℕ → Ainf p) :
    ∃ x, ∀ N, tm v ^ N ∣ x - ∑ i ∈ range N, a i * tm v ^ i := by
  obtain ⟨M, hM⟩ := h.memJ 1
  have hM' : ∀ k, tm v ^ ((M + 1) * k) ∈ J0 p ^ k := fun k => by
    rw [pow_mul, pow_succ]; exact pow_mem_pow (mul_mem_right _ _ (by simpa using hM)) k
  obtain ⟨L, hL⟩ := fiJ.cpl (fun k => ∑ i ∈ range ((M + 1) * k), a i * tm v ^ i) fun k =>
    mem_of_dvd (J0 p ^ k) (sum_dvd a _ (by nlinarith)) (hM' k)
  refine ⟨L, fun N => A_closed _ _ (h.c0 N) fun k => ?_⟩
  have := add_mem (mem_sup_left (T := J0 p ^ k) (mem_span_singleton.2
    (sum_dvd a (tm v) (n := N) (m := (M + 1) * (k + N)) (by nlinarith))))
    (mem_sup_right (fiJ.anti (Nat.le_add_right k N) (hL (k + N))))
  simpa using this
theorem coind {T : Set (Ainf p)} (h : ∀ x ∈ T, ∃ w ∈ WittResidueFieldSet K, ∃ y ∈ T, x = w + tm v * y) :
    T ⊆ Sfr K v := fun x hx => by
  choose! w hw y hy e using h
  have m : ∀ n, y^[n] x ∈ T := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hy _ ih
  refine ⟨fun n => w (y^[n] x), fun n => hw _ (m n), fun N => ⟨y^[N] x, ?_⟩⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Function.iterate_succ_apply']
    linear_combination ih + tm v ^ N * e _ (m N)
theorem exists_eq_add_tm_mul_of_mem_SS (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {x} (hx : x ∈ BreuilKisinRingClosure W v) :
    ∃ w ∈ W, ∃ y ∈ BreuilKisinRingClosure W v, x = w + tm v * y := by
  have d : ∀ t ∈ Subring.closure (W ∪ {tm v}), ∃ w ∈ W, ∃ y ∈ Subring.closure (W ∪ {tm v}),
      t = w + tm v * y := fun t ht => by
    induction ht using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | rfl
      exacts [⟨x, hx, 0, zero_mem _, by simp⟩, ⟨0, zero_mem _, 1, one_mem _, by simp⟩]
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨w, hw, y, hy, rfl⟩ := h1
      obtain ⟨w', hw', y', hy', rfl⟩ := h2
      exact ⟨w + w', add_mem hw hw', y + y', add_mem hy hy', by ring⟩
    | neg a _ h1 =>
      obtain ⟨w, hw, y, hy, rfl⟩ := h1
      exact ⟨-w, neg_mem hw, -y, neg_mem hy, by ring⟩
    | mul a b _ hb h1 h2 =>
      obtain ⟨w, hw, y, hy, rfl⟩ := h1
      obtain ⟨w', hw', y', hy', e⟩ := h2
      exact ⟨w * w', mul_mem hw hw', w * y' + y * b, add_mem
        (mul_mem (Subring.subset_closure (.inl hw)) hy') (mul_mem hy hb), by linear_combination w * e⟩
  choose t ht e using fun k => hx (k + 1)
  choose w hw y hy e' using fun k => d _ (ht k)
  obtain ⟨w0, h0, h1⟩ := h.lim w hw fun k => by
    have := pi_J_dvd (sub_mem (e k) (fiJ.anti (Nat.le_succ _) (e (k + 1))))
    simpa [e', hv.pi, h.pi (hw _)] using this
  have key : ∀ k, x - w0 - tm v * y k ∈ J0 p ^ k := fun k => by
    have := sub_mem (fiJ.anti (Nat.le_succ _) (e k))
      (mem_of_dvd (J0 p ^ k) (h1 k) (pow_mem_pow p_mem_J k))
    rw [e'] at this
    change _ ∈ J0 p ^ k at this
    convert this using 1; ring
  obtain ⟨z, hz⟩ := A_closed (tm v) (x - w0) (by simpa using hv.c0 1) fun k => by
    simpa using add_mem (mem_sup_right (key k))
      (mem_sup_left (T := J0 p ^ k) (mem_span_singleton.2 (dvd_mul_right (tm v) (y k))))
  refine ⟨w0, h0, z, fun k => ?_, by linear_combination hz⟩
  obtain ⟨k', hk⟩ := mul_J (β := tm v) (by simpa using hv.c0 1) k
  exact ⟨y k', hy _, hk _ (by rw [mul_sub, ← hz]; exact key k')⟩
theorem closedAdjoin_eq_breuilKisinRing (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) : (BreuilKisinRingClosure W v : Set (Ainf p)) = Sfr K v := by
  refine (coind fun x hx => ?_).antisymm ?_
  · obtain ⟨w, hw, r⟩ := exists_eq_add_tm_mul_of_mem_SS h hv hx
    exact ⟨w, (h.eq _).1 hw, r⟩
  · rintro x ⟨a, ha, e⟩
    refine mem_SS_of_mem_Cl fun k => ?_
    obtain ⟨N, hN⟩ := hv.memJ k
    exact ⟨_, sum_mem fun i _ => mul_mem (mem_closedAdjoin_of_mem ((h.eq _).2 (ha i))) (pow_mem teichmuller_mem_closedAdjoin i),
      mem_of_dvd (J0 p ^ k) (e N) hN⟩
theorem mem_SS_iff_mem_Sfr (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {x} : x ∈ BreuilKisinRingClosure W v ↔ x ∈ Sfr K v := by rw [← closedAdjoin_eq_breuilKisinRing h hv]; rfl
theorem coind' (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {T : Set (Ainf p)}
    (hT : ∀ x ∈ T, ∃ w ∈ W, ∃ y ∈ T, x = w + tm v * y) {x} (hx : x ∈ T) : x ∈ BreuilKisinRingClosure W v :=
  (mem_SS_iff_mem_Sfr h hv).2 (coind (fun x hx => let ⟨w, a, b⟩ := hT x hx; ⟨w, (h.eq _).1 a, b⟩) hx)
theorem mem_SS_of_p_mul_mem (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {a : Ainf p} (ha : p * a ∈ BreuilKisinRingClosure W v) : a ∈ BreuilKisinRingClosure W v :=
  coind' h hv (T := {a : Ainf p | p * a ∈ BreuilKisinRingClosure W v}) (fun x hx => by
    obtain ⟨w, hw, y, hy, e⟩ := exists_eq_add_tm_mul_of_mem_SS h hv hx
    have e1 := congrArg (piA p) e
    simp only [map_mul, map_natCast, map_add, hv.pi, h.pi hw, zero_mul, add_zero] at e1
    obtain ⟨z, hz⟩ := A_reg (tm v) (x - piA p x) (by simpa using hv.c0 1)
      ⟨y, by linear_combination e - e1⟩
    refine ⟨_, h.sat _ (e1 ▸ hw), z, ?_, by linear_combination hz⟩
    have : p * z = y := mul_left_cancel₀ hv.teichmuller_ne_zero_of_topologicallyNilpotent (by linear_combination e - e1 - (p : Ainf p) * hz)
    exact show p * z ∈ BreuilKisinRingClosure W v from this ▸ hy) ha
theorem mem_SS_of_p_pow_mul_mem (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) (k : ℕ) {b} (hb : (p : Ainf p) ^ k * b ∈ BreuilKisinRingClosure W v) :
    b ∈ BreuilKisinRingClosure W v := by
  induction k with
  | zero => simpa using hb
  | succ k ih => exact ih (mem_SS_of_p_mul_mem h hv (by rwa [← mul_assoc, ← pow_succ']))
theorem φ_inj : Function.Injective (φA (p := p)) := fun a b e => by
  rw [← ΨΦ 1 a, ← ΨΦ 1 b, ← Φ_eq, ← Φ_eq]; exact congrArg _ e
theorem φ_surj (a : Ainf p) : ∃ b, φA b = a := ⟨Ψ 1 a, (Φ_eq 1 _).trans (ΦΨ 1 a)⟩
theorem pp : 0 < p := (Fact.out : p.Prime).pos
theorem frobenius_mem_SS_pow_iff (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {a} : φA a ∈ BreuilKisinRingClosure W (v ^ p) ↔ a ∈ BreuilKisinRingClosure W v := by
  refine ⟨fun ha => coind' h hv (T := {a | φA a ∈ BreuilKisinRingClosure W (v ^ p)}) (fun x hx => ?_) ha,
    fun ha => coind' h (hv.pow pp) (T := φA '' BreuilKisinRingClosure W v) ?_ ⟨a, ha, rfl⟩⟩
  · obtain ⟨w, hw, y, hy, e⟩ := exists_eq_add_tm_mul_of_mem_SS h (hv.pow pp) hx
    obtain ⟨w, hw', rfl⟩ := h.bij.surjOn ((h.eq _).1 hw)
    obtain ⟨y, rfl⟩ := φ_surj y
    exact ⟨w, (h.eq _).2 hw', y, hy, φ_inj (by rw [e, map_add, map_mul, frobenius_teichmuller_ainf₂])⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, y, hy, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS h hv hx
    exact ⟨_, (h.eq _).2 (h.bij.mapsTo ((h.eq _).1 hw)), _, ⟨y, hy, rfl⟩, by rw [map_add, map_mul, frobenius_teichmuller_ainf₂]⟩
theorem teichmuller_digit_eq_zero_of_sum_eq_zero (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) (n : ℕ) (w : Fin n → Ainf p) (hw : ∀ i, w i ∈ W) (y)
    (e : ∑ i, tm v ^ i.val * w i + tm v ^ n * y = 0) : (∀ i, w i = 0) ∧ y = 0 := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    have e' : w 0 + tm v * (∑ i : Fin n, tm v ^ i.val * w i.succ + tm v ^ n * y) = 0 := by
      rw [← e, Fin.sum_univ_succ, mul_add, mul_sum]; simp [pow_succ', mul_assoc, add_assoc]
    have e0 : w 0 = 0 := by simpa [hv.pi, h.pi (hw _)] using congrArg (piA p) e'
    rw [e0, zero_add, mul_eq_zero] at e'
    obtain ⟨a, b⟩ := ih _ (fun i => hw _) (e'.resolve_left hv.teichmuller_ne_zero_of_topologicallyNilpotent)
    exact ⟨Fin.cases e0 a, b⟩
theorem digit_eq_zero_of_sum_tm_pow_mul_eq_zero (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {n : ℕ} (hn : 0 < n) (t : Fin n → Ainf p)
    (ht : ∀ i, t i ∈ BreuilKisinRingClosure W (v ^ n)) (e : ∑ i, tm v ^ i.val * t i = 0) (i) : t i = 0 := by
  refine (hv.pow hn).haus fun N => ?_
  induction N generalizing t with
  | zero => simp
  | succ N ih =>
    choose w hw y hy e' using fun i => exists_eq_add_tm_mul_of_mem_SS h (hv.pow hn) (ht i)
    obtain ⟨a, b⟩ := teichmuller_digit_eq_zero_of_sum_eq_zero h hv n w hw (∑ i, tm v ^ i.val * y i) (by
      rw [← e, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [e', tiltTeichmuller_pow]; ring)
    rw [e', a, zero_add, pow_succ']
    exact mul_dvd_mul_left _ (ih y hy b)
theorem exists_digit_expansion_teichmuller (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {n : ℕ} (hn : 0 < n) {s} (hs : s ∈ BreuilKisinRingClosure W v) :
    ∃ t : Fin n → Ainf p, (∀ i, t i ∈ BreuilKisinRingClosure W (v ^ n)) ∧ s = ∑ i, tm v ^ i.val * t i := by
  obtain ⟨a, ha, e⟩ := (mem_SS_iff_mem_Sfr h hv).1 hs
  choose t ht using fun i : Fin n => (hv.pow hn).ex_sum fun j => a (n * j + i)
  refine ⟨t, fun i => (mem_SS_iff_mem_Sfr h (hv.pow hn)).2 ⟨_, fun j => ha _, ht i⟩,
    sub_eq_zero.1 ((hv.pow hn).haus fun N => ?_)⟩
  have : ∑ j ∈ range (n * N), a j * tm v ^ j =
      ∑ i : Fin n, tm v ^ i.val * ∑ j ∈ range N, a (n * j + i) * tm (v ^ n) ^ j := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [mul_add, mul_one, sum_range_add, ih, sum_range, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [sum_range_succ, tiltTeichmuller_pow]; ring
  have h1 := e (n * N)
  rw [pow_mul, ← tiltTeichmuller_pow, this] at h1
  have h2 := dvd_sum (s := univ) fun (i : Fin n) _ => (ht i N).mul_left (tm v ^ i.val)
  convert dvd_sub h1 h2 using 1
  simp [mul_sub, sum_sub_distrib]
end
end BreuilKisin.PowerSeriesFiltrations
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Finset

namespace BreuilKisin.PowerSeriesFiltrations
noncomputable section
theorem ex_bas {R : Type} [CommRing R] (W : Subring R) (m : Ideal W) [hm : m.IsMaximal] (I : Ideal R)
    (hI : (1 : R) ∉ I) (h : ∀ x ∈ m, (x : R) ∈ I) : ∃ (J : Type) (e : J → R) (j0 : J), e j0 = 1 ∧
    (∀ f : J →₀ W, Finsupp.linearCombination W e f ∈ I → ∀ j, f j ∈ m) ∧
    ∀ a, ∃ f : J →₀ W, a - Finsupp.linearCombination W e f ∈ I := by
  let := Ideal.Quotient.field m
  let : Algebra (W ⧸ m) (R ⧸ I) := (Ideal.quotientMap I W.subtype h).toAlgebra
  have h1 : (1 : R ⧸ I) ≠ 0 := fun e => hI (Ideal.Quotient.eq_zero_iff_mem.1 e)
  have li : LinearIndepOn (W ⧸ m) id {(1 : R ⧸ I)} := LinearIndepOn.singleton h1
  let b := Module.Basis.extend li
  choose r hr using Ideal.Quotient.mk_surjective (I := I)
  let e : _ → R := fun j => if b j = 1 then 1 else r (b j)
  have he : ∀ j, Ideal.Quotient.mk I (e j) = b j := fun j => by
    simp only [e]; split_ifs with c
    · rw [c, map_one]
    · exact hr _
  have key : ∀ f : _ →₀ W, Ideal.Quotient.mk I (Finsupp.linearCombination W e f) =
      Finsupp.linearCombination (W ⧸ m) b (f.mapRange (Ideal.Quotient.mk m) (map_zero _)) := fun f => by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by intro; exact zero_smul _ _), map_finsuppSum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Subring.smul_def, smul_eq_mul, map_mul, he]; rfl
  refine ⟨_, e, ⟨1, Module.Basis.subset_extend li rfl⟩, if_pos (Module.Basis.extend_apply_self _ _),
    fun f hf j => ?_, fun a => ?_⟩
  · have := linearIndependent_iff.1 b.linearIndependent _
      ((key f).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hf))
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using DFunLike.congr_fun this j)
  · obtain ⟨f, hf⟩ := Finsupp.mapRange_surjective _ (map_zero _) (Ideal.Quotient.mk_surjective (I := m))
      (b.repr (Ideal.Quotient.mk I a))
    exact ⟨f, Ideal.Quotient.eq.1 (by rw [key, hf, b.linearCombination_repr])⟩
theorem fs_div {R J : Type} [CommRing R] {c : R} {T : Set R} (f : J →₀ R) (h0 : 0 ∈ T)
    (h : ∀ j, ∃ y ∈ T, f j = c * y) : ∃ g : J →₀ R, (∀ j, g j ∈ T) ∧ f = c • g := by
  choose y hy e using h
  refine ⟨.onFinset f.support (fun j => if f j = 0 then 0 else y j) fun j h => by
    by_contra c; simp_all, fun j => ?_, Finsupp.ext fun j => ?_⟩
  · simp only [Finsupp.onFinset_apply]; split_ifs; exacts [h0, hy j]
  · simp only [Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul]; split_ifs with c
    exacts [by simp [c], e j]

variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {W : Subring (Ainf p)} {v : Fl p}
structure Lam (S : Subring (Ainf p)) (l : Ainf p →+ Ainf p) : Prop where
  lin : ∀ s ∈ S, ∀ a, l (s * a) = s * l a
  mem : ∀ a, l a ∈ S
abbrev lc {J : Type} (e : J → Ainf p) : (J →₀ Ainf p) →ₗ[Ainf p] Ainf p := Finsupp.linearCombination _ e
def MemPrimePowTeichmullerPow (v : Fl p) (a b : ℕ) (x : Ainf p) : Prop := ∃ y z, x = p ^ a * y + tm v ^ b * z
theorem ex_bas' (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) : ∃ (J : Type) (e : J → Ainf p) (j0 : J), e j0 = 1 ∧
    (∀ f, (∀ j, f j ∈ W) → MemPrimePowTeichmullerPow v 1 1 (lc e f) → ∀ j, (p : Ainf p) ∣ f j) ∧
    ∀ a, ∃ f, (∀ j, f j ∈ W) ∧ MemPrimePowTeichmullerPow v 1 1 (a - lc e f) := by
  have := h.max
  have hP : ∀ x, x ∈ span {(p : Ainf p), tm v} ↔ MemPrimePowTeichmullerPow v 1 1 x := fun x => by
    simp [mem_span_pair, MemPrimePowTeichmullerPow, eq_comm, mul_comm]
  obtain ⟨J, e, j0, h1, h2, h3⟩ := ex_bas W (span {(p : W)}) (span {(p : Ainf p), tm v})
    (by
      rw [hP]; rintro ⟨y, z, e⟩
      have := congrArg (fun x => c0 (piA p x)) e
      simp only [map_add, map_mul, map_one, pow_one, hv.pi, map_natCast, zero_mul, add_zero] at this
      simp at this)
    (fun x hx => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx
      exact mul_mem_right _ _ (subset_span (by simp)))
  have key : ∀ f : J →₀ W, Finsupp.linearCombination W e f = lc e (f.mapRange W.subtype (map_zero _)) :=
    fun f => by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by intro; exact zero_smul _ _)]; rfl
  refine ⟨J, e, j0, h1, fun f hf hp j => ?_, fun a => ?_⟩
  · let g : J →₀ W := .onFinset f.support (fun j => ⟨f j, hf j⟩) fun j h => by
      rw [Finsupp.mem_support_iff]; exact fun c => h (Subtype.ext c)
    have : g.mapRange W.subtype (map_zero _) = f := Finsupp.ext fun _ => rfl
    simpa [g] using map_dvd W.subtype (mem_span_singleton.1 (h2 g (by rwa [key, this, hP]) j))
  · obtain ⟨f, hf⟩ := h3 a
    exact ⟨_, fun j => (f j).2, by rwa [key, hP] at hf⟩
theorem IsTopologicallyNilpotentNeZero.reg (hv : IsTopologicallyNilpotentNeZero v) : Reg (tm v) (p : Ainf p) :=
  (A_Reg (by simpa using hv.c0 1)).symm fun _ e => (mul_eq_zero.1 e).resolve_left hv.teichmuller_ne_zero_of_topologicallyNilpotent
section
variable {J : Type} {e : J → Ainf p} (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v)
include h hv
theorem prime_pow_dvd_of_memPrimePowTeichmullerPow (h2 : ∀ f, (∀ j, f j ∈ W) → MemPrimePowTeichmullerPow v 1 1 (lc e f) → ∀ j, (p : Ainf p) ∣ f j) (a : ℕ) (f)
    (hf : ∀ j, f j ∈ W) (hp : MemPrimePowTeichmullerPow v a 1 (lc e f)) (j) : (p : Ainf p) ^ a ∣ f j := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨y, z, e1⟩ := hp
    obtain ⟨g, hg, rfl⟩ := fs_div (c := (p : Ainf p)) (T := W) f (zero_mem W) fun j => by
      obtain ⟨c, hc⟩ := h2 f hf ⟨p ^ a * y, z, by rw [e1]; ring⟩ j
      exact ⟨c, h.sat _ (hc ▸ hf j), hc⟩
    rw [map_smul, smul_eq_mul] at e1
    obtain ⟨c, hc⟩ := hv.reg.reg_pow 1 (lc e g - p ^ a * y) ⟨z, by linear_combination e1⟩
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih g hg ⟨y, c, by linear_combination hc⟩)
theorem memPrimePowTeichmullerPow_coeff (h2 : ∀ f, (∀ j, f j ∈ W) → MemPrimePowTeichmullerPow v 1 1 (lc e f) → ∀ j, (p : Ainf p) ∣ f j) (a b : ℕ) (f)
    (hf : ∀ j, f j ∈ BreuilKisinRingClosure W v) (hp : MemPrimePowTeichmullerPow v a b (lc e f)) (j) : MemPrimePowTeichmullerPow v a b (f j) := by
  induction b generalizing f with
  | zero => exact ⟨0, f j, by simp⟩
  | succ b ih =>
    obtain ⟨y, z, e1⟩ := hp
    let w := f.mapRange (piA p) (map_zero _)
    have d : ∀ j, w j ∈ W ∧ ∃ y ∈ BreuilKisinRingClosure W v, (f - w) j = tm v * y := fun j => by
      obtain ⟨w', h1, y, h2, e⟩ := exists_eq_add_tm_mul_of_mem_SS h hv (hf j)
      have : w j = w' := by simp [w, e, hv.pi, h.pi h1]
      exact ⟨this ▸ h1, y, h2, by rw [Finsupp.sub_apply, this, e]; ring⟩
    obtain ⟨g, hg, e2⟩ := fs_div (T := BreuilKisinRingClosure W v) (f - w) (zero_mem _) fun j => (d j).2
    have e3 := congrArg (lc e) e2
    rw [map_smul, map_sub, smul_eq_mul] at e3
    obtain ⟨w', -, e4⟩ := fs_div (c := (p : Ainf p) ^ a) (T := Set.univ) w trivial fun j => by
      obtain ⟨c, hc⟩ := prime_pow_dvd_of_memPrimePowTeichmullerPow h hv h2 a w (fun j => (d j).1)
        ⟨y, tm v ^ b * z - lc e g, by linear_combination e1 - e3⟩ j
      exact ⟨c, trivial, hc⟩
    have e5 := congrArg (lc e) e4
    rw [map_smul, smul_eq_mul] at e5
    obtain ⟨c, hc⟩ := hv.reg.reg_pow a (y - lc e w')
      ⟨lc e g - tm v ^ b * z, by linear_combination e3 + e5 - e1⟩
    obtain ⟨y', z', e6⟩ := ih g hg ⟨c, z, mul_left_cancel₀ hv.teichmuller_ne_zero_of_topologicallyNilpotent (by
      linear_combination e1 - e3 - e5 + (p : Ainf p) ^ a * hc)⟩
    have e7 := DFunLike.congr_fun e2 j
    have e8 := DFunLike.congr_fun e4 j
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at e7 e8
    exact ⟨w' j + tm v * y', z', by linear_combination e7 + e8 + tm v * e6⟩
end
theorem dens {J : Type} {e : J → Ainf p} (h3 : ∀ a, ∃ f, (∀ j, f j ∈ W) ∧ MemPrimePowTeichmullerPow v 1 1 (a - lc e f))
    (a b : ℕ) (x) : ∃ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) ∧ MemPrimePowTeichmullerPow v a b (x - lc e f) := by
  have k1 : ∀ x, ∃ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) ∧ MemPrimePowTeichmullerPow v 1 b (x - lc e f) := fun x => by
    induction b with
    | zero => exact ⟨0, fun _ => zero_mem _, 0, x, by simp⟩
    | succ b ih =>
      obtain ⟨f, hf, y, z, e1⟩ := ih
      obtain ⟨g, hg, y', z', e2⟩ := h3 z
      exact ⟨f + tm v ^ b • g, fun j => add_mem (hf j) (mul_mem (pow_mem teichmuller_mem_closedAdjoin _) (mem_closedAdjoin_of_mem (hg j))),
        y + tm v ^ b * y', z', by
          rw [map_add, map_smul, smul_eq_mul]; linear_combination e1 + tm v ^ b * e2⟩
  induction a with
  | zero => exact ⟨0, fun _ => zero_mem _, x, 0, by simp⟩
  | succ a ih =>
    obtain ⟨f, hf, y, z, e1⟩ := ih
    obtain ⟨g, hg, y', z', e2⟩ := k1 y
    exact ⟨f + (p : Ainf p) ^ a • g, fun j => add_mem (hf j) (mul_mem (pow_mem (natCast_mem _ _) _) (hg j)),
      y', z + p ^ a * z', by
        rw [map_add, map_smul, smul_eq_mul]; linear_combination e1 + (p : Ainf p) ^ a * e2⟩
theorem MemPrimePowTeichmullerPow.mem {k N x} (hN : tm v ^ N ∈ J0 p ^ k) (h : MemPrimePowTeichmullerPow v k N x) : x ∈ J0 p ^ k := by
  obtain ⟨y, z, rfl⟩ := h
  exact add_mem (mul_mem_right _ _ (pow_mem_pow p_mem_J k)) (mul_mem_right _ _ hN)
theorem ex_lam (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) : ∃ (J : Type) (e : J → Ainf p) (j0 : J)
    (l : J → Ainf p →+ Ainf p), l j0 1 = 1 ∧ (∀ j, Lam (BreuilKisinRingClosure W v) (l j)) ∧
    (∀ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) → ∀ j, l j (lc e f) = f j) ∧
    ∀ x k, ∃ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) ∧ x - lc e f ∈ J0 p ^ k := by
  obtain ⟨J, e, j0, h1, h2, h3⟩ := ex_bas' h hv
  have hd : ∀ x k, ∃ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) ∧ x - lc e f ∈ J0 p ^ k := fun x k => by
    obtain ⟨N, hN⟩ := hv.memJ k
    obtain ⟨f, a, b⟩ := dens h3 k N x
    exact ⟨f, a, b.mem hN⟩
  let G : J → AddSubgroup (Ainf p × Ainf p) := fun j =>
    { carrier := {g | ∃ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) ∧ g = (lc e f, f j)}
      zero_mem' := ⟨0, fun _ => zero_mem _, Prod.ext (map_zero _).symm rfl⟩
      add_mem' := by
        rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨f + g, fun j => add_mem (a j) (b j), by simp⟩
      neg_mem' := by rintro _ ⟨f, a, rfl⟩; exact ⟨-f, fun j => neg_mem (a j), by simp⟩ }
  have hc : ∀ j k, ∃ N, ∀ g ∈ G j, g.1 ∈ AinfAdicFiltration p N → g.2 ∈ AinfAdicFiltration p k := fun j k => by
    obtain ⟨N, hN⟩ := hv.memJ k
    obtain ⟨M, c, hM⟩ := exists_dvd_pFlat_pow₂ (pow_ne_zero N hv.ne)
    refine ⟨k + M, ?_⟩
    rintro _ ⟨f, a, rfl⟩ b
    obtain ⟨y, z, e1⟩ := exists_eq_p_pow_add_pFlat_pow_of_mem_ainfIdeal_pow b
    exact (memPrimePowTeichmullerPow_coeff h hv h2 k N f a ⟨y, tm c * z, by
      rw [← mul_assoc, ← tiltTeichmuller_pow, ← tiltTeichmuller_mul, ← hM, tiltTeichmuller_pow]; exact e1⟩ j).mem hN
  choose l l1 l2 using fun j => ex_ext fiJ fiJ (G j)
    (fun b k => let ⟨f, a, c⟩ := hd b k; ⟨_, ⟨f, a, rfl⟩, c⟩) (hc j)
  have l1' : ∀ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) → ∀ j, l j (lc e f) = f j := fun f a j => l1 j _ ⟨f, a, rfl⟩
  have cn : ∀ j, FiltrationContinuous (AinfAdicFiltration p) (AinfAdicFiltration p) (l j) := fun j k => (hc j k).imp fun N hN => l2 j k N hN
  have dn : ∀ x, x ∈ Cl (AinfAdicFiltration p) {y | ∃ f, (∀ j, f j ∈ BreuilKisinRingClosure W v) ∧ y = lc e f} := fun x k =>
    let ⟨f, a, c⟩ := hd x k; ⟨_, ⟨f, a, rfl⟩, c⟩
  refine ⟨J, e, j0, l, ?_, fun j => ⟨fun s hs a => ?_, fun a => mem_SS_of_mem_Cl ((cn j).cl (dn a) ?_)⟩, l1', hd⟩
  · simpa [h1] using l1' (Finsupp.single j0 1) (fun j => by
      rw [Finsupp.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) j0
  · refine FiltrationContinuous.eq fiJ fiJ ((cn j).comp (filtrationContinuous_ainf_mulLeft s)) ((filtrationContinuous_ainf_mulLeft s).comp (cn j)) (dn a) ?_
    rintro _ ⟨f, a, rfl⟩
    simpa [l1' f a] using l1' (s • f) (fun j => mul_mem hs (a j)) j
  · rintro _ ⟨f, a, rfl⟩
    rw [l1' f a]; exact a j
end
end BreuilKisin.PowerSeriesFiltrations
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Finset

namespace BreuilKisin.PowerSeriesFiltrations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {W : Subring (Ainf p)} {u v : Fl p}
theorem unif_pow {π a : Qp p} (h : IsUnif K π) (ha : a ∈ K) (h0 : a ≠ 0) (h1 : ‖a‖ ≤ 1) :
    ∃ n, ‖a‖ = ‖π‖ ^ n := by
  have hπ := norm_pos_iff.2 h.2.1
  obtain ⟨n, a1, a2⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 h0) h1 hπ h.2.2.1
  refine ⟨n, a2.eq_or_lt.resolve_right fun c => ?_⟩
  have := h.2.2.2 (a / π ^ n) (div_mem ha (pow_mem h.1 n))
    (by rwa [norm_div, norm_pow, div_lt_one (pow_pos hπ n)])
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hπ n), ← pow_succ'] at this
  exact this.not_gt a1
theorem nF_eq_norm_of_untilt_eq {π : Qp p} (e : (u.untilt : ℂ_[p]) = π) : nF u = ‖π‖ := by
  rw [nF, e, PadicComplex.norm_extends]
theorem Vv_of_Un (h : Un K u) : IsTopologicallyNilpotentNeZero u := by
  obtain ⟨-, π, h, e⟩ := h
  exact ⟨fun c => (norm_pos_iff.2 h.2.1).ne' (by rw [← nF_eq_norm_of_untilt_eq e, c, tiltNorm_zero]), nF_eq_norm_of_untilt_eq e ▸ h.2.2.1⟩
theorem exists_norm_pow_eq_norm_prime (h : Un K u) : ∃ e, 0 < e ∧ nF u ^ e = ‖(p : ℂ_[p])‖ := by
  obtain ⟨-, π, h, e⟩ := h
  obtain ⟨n, hn⟩ := unif_pow h (natCast_mem K p) (Nat.cast_ne_zero.2 pp.ne')
    (by rw [npQ]; exact norm_p_lt.le)
  rw [npQ, ← nF_eq_norm_of_untilt_eq e] at hn
  exact ⟨n, Nat.pos_of_ne_zero fun c => (norm_p_lt (p := p)).ne (by simpa [c] using hn), hn.symm⟩
theorem teichmuller_dvd_of_dvd {x y : Fl p} (h : x ∣ y) : tm x ∣ tm y := map_dvd (WittVector.teichmuller p) h
theorem Lam.bd (h : Un K u) {l} (hl : Lam (BreuilKisinRingClosure W (u ^ p)) l) (k a) (ha : a ∈ J0 p ^ (k + p)) :
    l a ∈ J0 p ^ k := by
  obtain ⟨e, e0, he⟩ := exists_norm_pow_eq_norm_prime h
  have hv := Vv_of_Un h
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [add_right_comm, ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat, sup_comm] at ha
    obtain ⟨y, z, hz, rfl⟩ := sup_pow_dec ha
    rw [sup_comm, ← ainfIdeal_eq_span_p_sup_span_teichmuller_pFlat] at hz
    rw [map_add, hl.lin _ (natCast_mem _ _)]
    refine add_mem ?_ (by rw [pow_succ']; exact mul_mem_mul p_mem_J (ih z hz))
    have a1 := Nat.lt_mul_div_succ (e * (k + 1)) (pp (p := p))
    have a2 := Nat.mul_div_le (e * (k + 1)) p
    generalize e * (k + 1) / p = q at a1 a2
    obtain ⟨c, hc⟩ : tm (u ^ p) ^ (q + 1) ∣ tm (pb p) ^ (k + p + 1) := by
      rw [← tiltTeichmuller_pow, ← tiltTeichmuller_pow]
      refine teichmuller_dvd_of_dvd ((tilt_dvd_iff_nF_le _ _).2 ?_)
      simp only [tiltNorm_pow₃, tiltNorm_pFlat₄, ← he, ← pow_mul]
      exact pow_le_pow_of_le_one (tiltNorm_nonneg₄ _) hv.lt.le (by nlinarith)
    rw [hc, mul_assoc, hl.lin _ (pow_mem teichmuller_mem_closedAdjoin _)]
    refine mul_mem_right _ _ (mem_of_dvd _ ?_ (pow_mem_pow tm_pb_mem_J0 (k + 1)))
    rw [← tiltTeichmuller_pow, ← tiltTeichmuller_pow]
    refine teichmuller_dvd_of_dvd ((tilt_dvd_iff_nF_le _ _).2 ?_)
    simp only [tiltNorm_pow₃, tiltNorm_pFlat₄, ← he, ← pow_mul]
    exact pow_le_pow_of_le_one (tiltNorm_nonneg₄ _) hv.lt.le a1.le
def OO (W : Subring (Ainf p)) (v : Fl p) : Subring (B0 p) := ClR filtrationContinuous_small_mulLeft (Lc (BreuilKisinRingClosure W v))
theorem mem_OO_iff_mem_rigidDiscClosure (h : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero v) {b} : b ∈ OO W v ↔ b ∈ RigidDiscClosure K v :=
  forall_congr' fun _ => ⟨fun ⟨t, ⟨c, s, hs, e⟩, e'⟩ => ⟨c, t, s, (mem_SS_iff_mem_Sfr h hv).1 hs, e, e'⟩,
    fun ⟨c, t, s, hs, e, e'⟩ => ⟨t, ⟨c, s, (mem_SS_iff_mem_Sfr h hv).2 hs, e⟩, e'⟩⟩
theorem inclusion_mem_of_mem_breuilKisinRing {s} (hs : s ∈ BreuilKisinRingClosure W v) : iB _ s ∈ OO W v := sub_cl (i_Lc hs)
theorem pc {n : ℕ} {x y : B0 p} (h : (p : B0 p) ^ n * x = p ^ n * y) : x = y :=
  (isUnit_p_bmaxPlusWithCoefficients.pow n).mul_left_cancel h
theorem add_p (l : B0 p →+ B0 p) (n : ℕ) (b) : l ((p : B0 p) ^ n * b) = p ^ n * l b := by
  have := map_nsmul l (p ^ n) b
  simpa using this
theorem ex_l (hW : IsWittRingOfResidueField K W) (h : Un K u) {l} (hl : Lam (BreuilKisinRingClosure W (u ^ p)) l) :
    ∃ L, IsBoundedPowerSeriesFunctional K (u ^ p) L ∧ ∀ a, L (iB _ a) = iB _ (l a) := by
  have hv := (Vv_of_Un h).pow (pp (p := p))
  have lp : ∀ c a, l (p ^ c * a) = p ^ c * l a := fun c a => hl.lin _ (pow_mem (natCast_mem _ _) _) _
  let G : AddSubgroup (B0 p × B0 p) :=
    { carrier := {g | ∃ (c : ℕ) (a : Ainf p), (p : B0 p) ^ c * g.1 = iB _ a ∧ (p : B0 p) ^ c * g.2 = iB _ (l a)}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨c, a, e1, e2⟩ ⟨d, b, e3, e4⟩
        refine ⟨c + d, p ^ d * a + p ^ c * b, ?_, ?_⟩ <;>
          simp only [map_add, lp, map_mul, map_pow, map_natCast, ← e1, ← e2, ← e3, ← e4, Prod.fst_add,
            Prod.snd_add] <;> ring
      neg_mem' := by
        rintro x ⟨c, a, e1, e2⟩
        exact ⟨c, -a, by rw [map_neg, ← e1]; simp, by rw [map_neg, map_neg, ← e2]; simp⟩ }
  have hc : ∀ k, ∀ g ∈ G, g.1 ∈ PrimePowMultiples₃ p (k + p) → g.2 ∈ PrimePowMultiples₃ p k := by
    rintro k g ⟨c, a, e1, e2⟩ hg
    rw [← p_pow_mul_mem_Sm_iff c, e1, iB_mem_Sm_iff, add_right_comm] at hg
    rw [← p_pow_mul_mem_Sm_iff c, e2, iB_mem_Sm_iff]
    exact hl.bd h _ _ hg
  obtain ⟨L, L1, L2⟩ := ex_ext fiS fiS G (fun b k => by
    obtain ⟨t, ⟨c, a, -, e⟩, ht⟩ := dense b k
    obtain ⟨q, hq⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow c
    exact ⟨(t, q⁻¹ * iB ℤ_[p] (l a)), ⟨c, a, e, by rw [← hq, Units.mul_inv_cancel_left]⟩, ht⟩)
    fun k => ⟨_, hc k⟩
  have bd : ∀ k b, b ∈ PrimePowMultiples₃ p (k + p) → L b ∈ PrimePowMultiples₃ p k := fun k => L2 k _ (hc k)
  have cn : FiltrationContinuous (PrimePowMultiples₃ p) (PrimePowMultiples₃ p) L := fun k => ⟨_, bd k⟩
  have Li : ∀ a, L (iB _ a) = iB _ (l a) := fun a => L1 (_, _) ⟨0, a, by simp⟩
  refine ⟨L, ⟨fun o ho b => ?_, fun b => (mem_OO_iff_mem_rigidDiscClosure hW hv).1 (cn.cl (dense b) ?_),
    fun a => ⟨_, (mem_SS_iff_mem_Sfr hW hv).1 (hl.mem a), Li a⟩, bd⟩, Li⟩
  · have := FiltrationContinuous.eq fiS fiS (cn.comp (filtrationContinuous_small_mulLeft b)) (filtrationContinuous_small_mulLeft (L b)) ((mem_OO_iff_mem_rigidDiscClosure hW hv).2 ho) (by
      rintro t ⟨c, s, hs, e⟩
      have := FiltrationContinuous.eq fiS fiS (cn.comp (filtrationContinuous_small_mulLeft t)) ((filtrationContinuous_small_mulLeft t).comp cn) (dense b) (by
        rintro t' ⟨d, a, -, e'⟩
        refine pc (n := c + d) ?_
        change _ * L (t * t') = _ * (t * L t')
        rw [← add_p, show (p : B0 p) ^ (c + d) * (t * t') = iB _ (s * a) by rw [map_mul, ← e, ← e']; ring,
          Li, hl.lin s hs, map_mul, ← Li, ← e, ← e', add_p]; ring)
      simpa [mul_comm] using this)
    simpa [mul_comm] using this
  · rintro t ⟨c, a, -, e⟩
    exact ⟨c, _, hl.mem a, by rw [← add_p, e, Li]⟩
theorem filtrationContinuous_of_boundedPowerSeriesFunctional {l} (hl : IsBoundedPowerSeriesFunctional K v l) : FiltrationContinuous (PrimePowMultiples₃ p) (PrimePowMultiples₃ p) l := fun k => ⟨_, hl.bdd k⟩
theorem exists_boundedFunctional_expansion (hW : IsWittRingOfResidueField K W) (h : Un K u) : (∃ (J : Type) (e : J → Ainf p) (l : J → B0 p →+ B0 p),
    (∀ j, IsBoundedPowerSeriesFunctional K (u ^ p) (l j)) ∧ ∀ b k, {j | ¬ IsPowMultipleOfAmax p _ k (l j b)}.Finite ∧ ∃ F₀ : Finset J, ∀ F ⊇ F₀,
      IsPowMultipleOfAmax p _ k (b - ∑ j ∈ F, iB _ (e j) * l j b)) ∧ ∃ l, IsBoundedPowerSeriesFunctional K (u ^ p) l ∧ l 1 = 1 := by
  obtain ⟨J, e, j0, l, l0, l1, l2, l3⟩ := ex_lam hW ((Vv_of_Un h).pow (pp (p := p)))
  choose L L1 L2 using fun j => ex_l hW h (l1 j)
  refine ⟨⟨J, e, L, L1, fun b k => ?_⟩, L j0, L1 j0, by simpa [l0] using L2 j0 1⟩
  obtain ⟨t, ⟨c, a, -, e1⟩, ht⟩ := dense b (k + p)
  obtain ⟨f, f1, f2⟩ := l3 a (k + p + c)
  have z : (p : B0 p) ^ c * b - iB _ (lc e f) ∈ PrimePowMultiples₃ p (k + c + p) := by
    rw [add_right_comm]
    convert add_mem ((p_pow_mul_mem_Sm_iff c _ _).2 ht) ((iB_mem_Sm_iff _ _).2 f2) using 1
    rw [map_sub, ← e1]; ring
  have z1 : ∀ j, (p : B0 p) ^ c * L j b - iB _ (f j) ∈ PrimePowMultiples₃ p (k + c) := fun j => by
    have := (L1 j).bdd _ _ z
    rwa [map_sub, add_p, L2, l2 f f1] at this
  refine ⟨f.hasFiniteSupport.subset fun j hj c' => hj ((p_pow_mul_mem_Sm_iff c k _).1 (by simpa [c'] using z1 j)),
    f.support, fun F hF => (p_pow_mul_mem_Sm_iff c k _).1 ?_⟩
  have e2 : lc e f = ∑ j ∈ F, e j * f j := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hF _ (by simp)]
    simp [mul_comm]
  have z2 := sum_mem (S := PrimePowMultiples₃ p (0 + (k + c))) (t := F) fun j _ => mul_mem_smallFiltration (iB_mem_Sm_zero (e j)) (z1 j)
  rw [zero_add] at z2
  convert sub_mem (fiS.anti (Nat.le_add_right _ _) z) z2 using 1
  rw [e2, map_sum, mul_sub, mul_sum, sub_sub, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring
theorem exists_functional_frobenius_eq_sum (hW : IsWittRingOfResidueField K W) (h : Un K u) (l) (hl : IsBoundedPowerSeriesFunctional K (u ^ p) l) :
    ∃ l' : Fin p → B0 p →+ B0 p, (∀ i, IsBoundedPowerSeriesFunctional K (u ^ p) (l' i)) ∧
    ∀ b, l (fB _ b) = ∑ i, iB _ (tm (u ^ p)) ^ i.val * fB _ (l' i b) := by
  have hv := (Vv_of_Un h).pow (pp (p := p))
  have : ∀ a, ∃ t : Fin p → Ainf p, (∀ i, t i ∈ BreuilKisinRingClosure W (u ^ p)) ∧
      l (iB _ (φA a)) = iB _ (∑ i, tm (u ^ p) ^ i.val * φA (t i)) := fun a => by
    obtain ⟨s, hs, e⟩ := hl.int (φA a)
    obtain ⟨t, ht, rfl⟩ := exists_digit_expansion_teichmuller hW hv (pp (p := p)) ((mem_SS_iff_mem_Sfr hW hv).2 hs)
    choose t' ht' using fun i => φ_surj (t i)
    exact ⟨t', fun i => (frobenius_mem_SS_pow_iff hW hv).1 (ht' i ▸ ht i), by simp only [ht', e]⟩
  choose t t1 t2 using this
  have uq : ∀ a (s : Fin p → Ainf p), (∀ i, s i ∈ BreuilKisinRingClosure W (u ^ p)) →
      l (iB _ (φA a)) = iB _ (∑ i, tm (u ^ p) ^ i.val * φA (s i)) → ∀ i, t a i = s i :=
    fun a s hs e i => φ_inj (sub_eq_zero.1 (digit_eq_zero_of_sum_tm_pow_mul_eq_zero hW hv (pp (p := p)) (fun i => φA (t a i) - φA (s i))
      (fun i => sub_mem ((frobenius_mem_SS_pow_iff hW hv).2 (t1 a i)) ((frobenius_mem_SS_pow_iff hW hv).2 (hs i)))
      (by simp only [mul_sub, sum_sub_distrib]; exact sub_eq_zero.2 (iB_injective_filtration ((t2 a).symm.trans e))) i))
  let m : Fin p → Ainf p →+ Ainf p := fun i => AddMonoidHom.mk' (fun a => t a i) fun a b =>
    uq (a + b) (fun i => t a i + t b i) (fun i => add_mem (t1 a i) (t1 b i)) (by
      rw [map_add, map_add, map_add, t2, t2, ← map_add, ← sum_add_distrib]
      simp only [map_add, mul_add]) i
  have hm : ∀ i, Lam (BreuilKisinRingClosure W (u ^ p)) (m i) := fun i => ⟨fun s hs a =>
    uq (s * a) (fun i => s * t a i) (fun i => mul_mem hs (t1 a i)) (by
      rw [map_mul, map_mul, hl.lin _ ((mem_OO_iff_mem_rigidDiscClosure hW hv).1 (inclusion_mem_of_mem_breuilKisinRing (SS_pow_le p ((frobenius_mem_SS_pow_iff hW hv).2 hs)))), t2,
        ← map_mul, mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [map_mul φA s]; ring)) i, fun a => t1 a i⟩
  choose L L1 L2 using fun i => ex_l hW h (hm i)
  refine ⟨L, L1, fun b => ?_⟩
  have := FiltrationContinuous.eq fiS fiS ((filtrationContinuous_of_boundedPowerSeriesFunctional hl).comp (filtrationContinuous_morphism (mφ p _))) (FiltrationContinuous.sum fiS univ fun i : Fin p =>
    (filtrationContinuous_small_mulLeft (iB _ (tm (u ^ p)) ^ i.val)).comp ((filtrationContinuous_morphism (mφ p _)).comp (filtrationContinuous_of_boundedPowerSeriesFunctional (L1 i)))) (dense b) (by
      rintro x ⟨c, a, -, e⟩
      refine pc (n := c) ?_
      rw [← add_p, ← add_p, e, AddMonoidHom.finsetSum_apply]
      change l (fB _ (iB _ a)) = ∑ i : Fin p, _ * fB _ (L i (iB _ a))
      simp only [L2, mor_i]
      exact (t2 a).trans (by rw [map_sum]; simp only [map_mul, map_pow]; rfl))
  rw [AddMonoidHom.finsetSum_apply] at this
  exact this
end
end BreuilKisin.PowerSeriesFiltrations
theorem BreuilKisin.proj {p : ℕ} [Fact p.Prime] (hW : BreuilKisin.T.WkR p) : BreuilKisin.T.Proj p := fun K _ h =>
  let ⟨_, w⟩ := BreuilKisin.PowerSeriesFiltrations.exists_isWittRingOfResidueField hW K h.1
  ⟨(BreuilKisin.PowerSeriesFiltrations.exists_boundedFunctional_expansion w h).1, (BreuilKisin.PowerSeriesFiltrations.exists_boundedFunctional_expansion w h).2, BreuilKisin.PowerSeriesFiltrations.exists_functional_frobenius_eq_sum w h⟩
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Finset

namespace BreuilKisin.PowerSeriesFiltrations
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {W : Subring (Ainf p)} {u v : Fl p}
theorem IsWittRingOfResidueField.zp (h : IsWittRingOfResidueField K W) (z : ℤ_[p]) : algebraMap _ _ z ∈ W := (h.eq _).2 fun i =>
  ⟨⟨1, one_pos, by rw [pow_one]; exact congrArg (fun x : Ainf p => x.coeff i) (φA.commutes z)⟩,
    fun g _ => congrArg (fun x : Ainf p => x.coeff i) ((σA g).commutes z)⟩
theorem IsWittRingOfResidueField.σ (h : IsWittRingOfResidueField K W) {w} (hw : w ∈ W) {g} (hg : g ∈ K.fixingSubgroup) : σA g w = w :=
  WittVector.ext fun i => ((h.eq _).1 hw i).2 g hg
theorem IsWittRingOfResidueField.tm (h : IsWittRingOfResidueField K W) {r} (h1 : IsFrobeniusPeriodic r) (h2 : ∀ g ∈ K.fixingSubgroup, σF g r = r) : tm r ∈ W :=
  (h.eq _).2 fun i => by
    cases i with
    | zero => rw [WittVector.teichmuller_coeff_zero]; exact ⟨h1, h2⟩
    | succ i =>
      rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos]
      exact ⟨⟨1, one_pos, zero_pow (by simpa using pp.ne')⟩, fun g _ => map_zero _⟩
theorem K0_iff (h : IsWittRingOfResidueField K W) {b} : b ∈ K0 ℤ_[p] K ↔ b ∈ Lc W := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, s, hs, e⟩ =>
    ⟨c, AddSubgroup.subset_closure ⟨1, s, (h.eq _).1 hs, by rw [e, map_one, one_mul]⟩⟩⟩
  obtain ⟨s, hs, e⟩ := (AddSubgroup.closure_le (K := (W.map (iB ℤ_[p])).toAddSubgroup)).2 (by
    rintro _ ⟨a, w, hw, rfl⟩
    exact ⟨_, mul_mem (h.zp a) ((h.eq _).2 hw), by
      rw [map_mul]; exact congrArg (fun x => rB p _ x * _) (aR_alg a).symm⟩) hc
  exact ⟨c, s, hs, e.symm⟩
theorem LcW (h : IsWittRingOfResidueField K W) {k t} (ht : t ∈ Lc W) (hs : t ∈ PrimePowMultiples₃ p (k + 1)) :
    ∃ w ∈ W, (p : Ainf p) ^ k ∣ w ∧ t = iB _ w := by
  obtain ⟨c, s, h1, e⟩ := ht
  rw [← p_pow_mul_mem_Sm_iff c, e, iB_mem_Sm_iff, add_right_comm] at hs
  obtain ⟨y, hy⟩ := pi_J_dvd hs
  rw [h.pi h1, add_comm, pow_add, mul_assoc] at hy
  exact ⟨p ^ k * y, h.sat' c (hy ▸ h1), dvd_mul_right _ _, pc (n := c) (by
    rw [e, hy, map_mul, map_pow, map_natCast])⟩
theorem mem_invertPrimeSubring_of_mem_closure (h : IsWittRingOfResidueField K W) {b} (hb : b ∈ Cl (PrimePowMultiples₃ p) (Lc W)) : b ∈ Lc W := by
  choose t ht e using fun k => hb (k + 1)
  have d : ∀ k m, k ≤ m → t m - t k ∈ PrimePowMultiples₃ p (k + 1) := fun k m c => by
    simpa using sub_mem (e k) (fiS.anti (Nat.succ_le_succ c) (e m))
  choose x hx _ ex using fun k => LcW h (sub_mem (ht k) (ht 0)) (d 0 k k.zero_le)
  obtain ⟨w, hw, e1⟩ := h.lim x hx fun k => by
    obtain ⟨y, -, a, c⟩ := LcW h (sub_mem (ht (k + 1)) (ht k)) (d k _ k.le_succ)
    rwa [show x (k + 1) - x k = y from iB_injective_filtration (by rw [map_sub, ← ex, ← ex, ← c]; ring)]
  have : b = t 0 + iB _ w := sub_eq_zero.1 (fiS.sep _ fun k => by
    have := (iB_mem_Sm_iff k _).2 (mem_of_dvd (J0 p ^ k) (e1 k) (pow_mem_pow p_mem_J k))
    convert sub_mem (fiS.anti k.le_succ (e k)) this using 1
    rw [map_sub, ← ex]; ring)
  exact this ▸ add_mem (ht 0) (i_Lc hw)
theorem dvd_map_sub_of_mem_SS (f : Ainf p →+* Ainf p) (hf : ∀ a ∈ J0 p, f a ∈ J0 p) {β : Ainf p}
    (hβ : ∀ b, (∀ k, b ∈ span {β} ⊔ J0 p ^ k) → β ∣ b) (h1 : ∀ w ∈ W, f w = w)
    (h2 : β ∣ f (tm v) - tm v) {s} (hs : s ∈ BreuilKisinRingClosure W v) : β ∣ f s - s := by
  let S := ((Ideal.Quotient.mk (span {β})).comp f).eqLocus (Ideal.Quotient.mk _)
  have hS : ∀ s, s ∈ S ↔ β ∣ f s - s := fun s => Ideal.Quotient.eq.trans mem_span_singleton
  refine (hS s).1 (closedAdjoin_le (fun w hw => (hS w).2 (by simp [h1 w hw])) ((hS _).2 h2)
    (fun x hx => (hS x).2 (hβ _ fun k => ?_)) hs)
  obtain ⟨t, ht, e⟩ := hx k
  convert add_mem (mem_sup_left (T := J0 p ^ k) (mem_span_singleton.2 ((hS t).1 ht)))
    (mem_sup_right (sub_mem (map_mem_pow f hf e) e)) using 1
  rw [map_sub]; ring
theorem map_sub_mem_Cl_dvd_of_mem_OO (m : Mor p ℤ_[p] ℤ_[p]) {β} (h : ∀ s ∈ BreuilKisinRingClosure W v, β ∣ m.f s - s) {b} (hb : b ∈ OO W v) :
    m.B b - b ∈ Cl (PrimePowMultiples₃ p) {y | iB _ β ∣ y} :=
  ((filtrationContinuous_morphism m).sub fiS filtrationContinuous_id).cl hb (by
    rintro t ⟨c, s, hs, e⟩
    refine (isUnit_p_bmaxPlusWithCoefficients.pow c).dvd_mul_left.1 ?_
    have := congrArg m.B e
    rw [map_mul, map_pow, map_natCast, mor_i] at this
    change _ ∣ _ * (m.B t - t)
    rw [mul_sub, this, e, ← map_sub]
    exact map_dvd _ (h s hs))
theorem map_mem_Cl_Lc (m : Mor p ℤ_[p] ℤ_[p]) {S T : Subring (Ainf p)} (h : ∀ s ∈ S, m.f s ∈ T) {b}
    (hb : b ∈ Cl (PrimePowMultiples₃ p) (Lc S)) : m.B b ∈ Cl (PrimePowMultiples₃ p) (Lc T) :=
  (filtrationContinuous_morphism m).cl hb (by
    rintro t ⟨c, s, hs, e⟩
    have := congrArg m.B e
    rw [map_mul, map_pow, map_natCast, mor_i] at this
    exact ⟨c, _, h s hs, this⟩)
theorem ex_kappa (h : Un K u) {g} (hg : g ∈ K.fixingSubgroup) : ∃ κ, κ.untilt = 1 ∧ σF g u = u * κ := by
  obtain ⟨κ, e⟩ := (tilt_dvd_iff_nF_le u (σF g u)).2 (tiltNorm_galois₃ g u).le
  refine ⟨κ, Subtype.ext ?_, e⟩
  obtain ⟨-, π, h, e'⟩ := h
  have := congrArg (fun x : Fl p => (x.untilt : ℂ_[p])) e
  simp only [untilt_σF, map_mul] at this
  change σC g (u.untilt : ℂ_[p]) = u.untilt * κ.untilt at this
  rw [e', σC_coe, show g π = π from hg ⟨π, h.1⟩] at this
  exact (mul_eq_left₀ fun c => h.2.1 (coe_inj (c.trans (map_zero (algebraMap (Qp p) ℂ_[p])).symm))).1 this.symm
abbrev Θ : Ainf p →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype.comp (θ p)
theorem th_step (hW : IsWittRingOfResidueField K W) (h : FiniteDimensional ℚ_[p] K) {π} (hπ : IsUnif K π) (a : OE K) :
    ∃ w ∈ W, ∃ a' : OE K, ((a : Qp p) : ℂ_[p]) = Θ w + π * (a' : Qp p) := by
  obtain ⟨x, hx⟩ := untilt_surj (p := p) ⟨((a : Qp p) : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends]; exact a.2.2)⟩
  have fx : ∀ g ∈ K.fixingSubgroup, σF g (pi0 p x) = pi0 p x := fun g hg => by
    rw [← fl1.pi0_σ]
    refine pi0_eq (pi0_spec x).2 ((tiltNorm_sub_le_max_sub_sub _ x _).trans_lt (max_lt ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_) (pi0_spec x).1))
    rw [untilt_σF, hx]
    change ‖σC g (a : Qp p) - (a : Qp p)‖ < 1
    rw [σC_coe, show g a = a from hg ⟨a, a.2.1⟩]; simp
  obtain ⟨r, r1, r2⟩ := (tate _ (GaloisInvariantsOfPeriods.K_open K) ((pi0 p x).untilt : ℂ_[p])).1 fun g hg => by
    have := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (untilt_σF g (pi0 p x))
    rw [fx g hg] at this
    exact this.symm
  have h1 := (tiltNorm_sub_lt_one_iff_untilt _ _).1 (pi0_spec x).1
  rw [hx, r2] at h1
  change ‖algebraMap (Qp p) ℂ_[p] a - algebraMap (Qp p) ℂ_[p] r‖ < 1 at h1
  rw [← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at h1
  have h2 := sub_mem a.2.1 (GaloisInvariantsOfPeriods.fix_mem r1)
  refine ⟨_, hW.tm (pi0_spec x).2 fx, ⟨(a - r) / π, div_mem h2 hπ.1, by
    rw [norm_div, div_le_one (norm_pos_iff.2 hπ.2.1)]; exact hπ.2.2.2 _ h2 h1⟩, ?_⟩
  rw [RingHom.comp_apply, theta_teichmuller_eq_untilt₂]
  change _ = ((pi0 p x).untilt : ℂ_[p]) + _
  simp only [r2, PadicComplex.coe_eq, ← map_mul, ← map_add]
  rw [mul_div_cancel₀ _ hπ.2.1, add_sub_cancel]
theorem th_surj (hW : IsWittRingOfResidueField K W) (h : Un K u) (a : OE K) : ∃ s ∈ BreuilKisinRingClosure W u, Θ s = (a : Qp p) := by
  have hv := Vv_of_Un h
  obtain ⟨h, π, hπ, e⟩ := h
  choose w hw nx e1 using th_step hW h hπ
  obtain ⟨s, hs⟩ := hv.ex_sum fun i => w (nx^[i] a)
  refine ⟨s, (mem_SS_iff_mem_Sfr hW hv).2 ⟨_, fun i => (hW.eq _).1 (hw _), hs⟩, sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  have tu : Θ (tm u) = π := by rw [RingHom.comp_apply, theta_teichmuller_eq_untilt₂]; exact e
  have e2 : ∀ N, ((a : Qp p) : ℂ_[p]) = Θ (∑ i ∈ range N, w (nx^[i] a) * tm u ^ i) +
      (π : ℂ_[p]) ^ N * (nx^[N] a : Qp p) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, map_add, map_mul, map_pow, tu, Function.iterate_succ_apply']
      linear_combination ih + (π : ℂ_[p]) ^ N * e1 (nx^[N] a)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg π) hπ.2.2.1) fun N => ?_
  obtain ⟨c, hc⟩ := hs N
  have e3 := congrArg Θ hc
  rw [map_sub, map_mul, map_pow, tu] at e3
  rw [show Θ s - (a : Qp p) = (π : ℂ_[p]) ^ N * (Θ c + -((nx^[N] a : Qp p) : ℂ_[p])) by
    linear_combination e3 - e2 N, norm_mul, norm_pow, PadicComplex.norm_extends]
  refine mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (nOC _) ?_))
  rw [norm_neg, PadicComplex.norm_extends]; exact (nx^[N] a).2.2
theorem eis (hW : IsWittRingOfResidueField K W) (h : Un K u) : ∃ E ∈ BreuilKisinRingClosure W u, Associated E (xi p) := by
  obtain ⟨e, -, he⟩ := exists_norm_pow_eq_norm_prime h
  obtain ⟨-, π, hπ, e'⟩ := id h
  have n0 := pow_pos (norm_pos_iff.2 hπ.2.1) e
  have n1 : ‖(p : Qp p) / π ^ e‖ = 1 := by
    rw [norm_div, norm_pow, npQ, ← he, nF_eq_norm_of_untilt_eq e', div_self n0.ne']
  obtain ⟨s, hs, e1⟩ := th_surj hW h ⟨p / π ^ e, div_mem (natCast_mem _ _) (pow_mem hπ.1 _), n1.le⟩
  refine ⟨p - tm u ^ e * s, sub_mem (natCast_mem _ _) (mul_mem (pow_mem teichmuller_mem_closedAdjoin _) hs), xi_gen _ ?_ ?_⟩
  · refine Subtype.ext (show Θ _ = 0 from ?_)
    rw [map_sub, map_mul, map_pow, e1, map_natCast, RingHom.comp_apply, theta_teichmuller_eq_untilt₂]
    change _ - (u.untilt : ℂ_[p]) ^ e * _ = 0
    simp only [e', PadicComplex.coe_eq, ← map_pow, ← map_mul]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hπ.2.1), map_natCast, sub_self]
  · rw [map_sub, c0_p, zero_sub, tiltNorm_neg, map_mul, map_pow, coeffZero_teichmuller, tiltNorm_mul₂, tiltNorm_pow₃, he]
    refine mul_right_eq_self₀.2 (.inl ((integerTilt_isUnit_iff_tiltNorm_eq_one _).1 ((A_unit _).1 ?_)))
    obtain ⟨s', -, e2⟩ := th_surj hW h ⟨π ^ e / p, div_mem (pow_mem hπ.1 _) (natCast_mem _ _), by
      rw [← inv_div, norm_inv, n1, inv_one]⟩
    obtain ⟨c, hc⟩ := (xi_dvd (1 - s * s')).2 (Subtype.ext (show Θ _ = 0 by
      rw [map_sub, map_mul, e1, e2, map_one]
      simp only [PadicComplex.coe_eq, ← map_mul]
      rw [← inv_div, inv_mul_cancel₀ (div_ne_zero (pow_ne_zero _ hπ.2.1) (Nat.cast_ne_zero.2 pp.ne')),
        map_one, sub_self]))
    have := A_complete (p := p)
    have := unit_one_add (J0 p) (neg_mem (mul_mem_right c _ xi_mem_J))
    rw [← hc, show 1 + -(1 - s * s') = s * s' by ring] at this
    exact isUnit_of_mul_isUnit_left this
theorem aeval_mem {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (S : Subring T)
    (h : ∀ c, algebraMap R T c ∈ S) {y} (hy : y ∈ S) (f : Polynomial R) : f.aeval y ∈ S := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (h _) (pow_mem hy _)
theorem ex_scale (a : Qp p) : ∃ c : ℕ, ‖(p : Qp p) ^ c * a‖ ≤ 1 := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : 0 < ‖a‖ + 1))
    (npQ (p := p) ▸ norm_p_lt)
  refine ⟨c, ?_⟩
  rw [norm_mul, norm_pow]
  exact (mul_le_mul hc.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (by positivity)).trans
    (inv_mul_cancel₀ (by positivity)).le
theorem rat (hW : IsWittRingOfResidueField K W) (h : Un K u) (n : ℕ) (a) (ha : a ∈ K) :
    ∃ y ∈ (Lc (BreuilKisinRingClosure W u)).map ιp, xiBdRPlus p ^ (n + 1) ∣ fD p a - y := by
  have b0 : ∀ a ∈ K, ∃ y ∈ (Lc (BreuilKisinRingClosure W u)).map ιp, xiBdRPlus p ∣ fD p a - y := fun a ha => by
    obtain ⟨c, hc⟩ := ex_scale a
    obtain ⟨s, hs, e⟩ := th_surj hW h ⟨_, mul_mem (pow_mem (natCast_mem _ _) _) ha, hc⟩
    obtain ⟨q, hq⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow c
    have e1 : (p : B0 p) ^ c * (q⁻¹.val * iB ℤ_[p] s) = iB _ s := by rw [← hq, Units.mul_inv_cancel_left]
    refine ⟨_, ⟨_, ⟨c, s, hs, e1⟩, rfl⟩, (q.isUnit.map ιp).dvd_mul_left.1 ((thetaBdR_eq_zero_iff_xi_dvd _).1 ?_)⟩
    rw [mul_sub, ← map_mul ιp, hq, e1, map_sub, map_pow, map_natCast, ← map_natCast (fD p), ← map_pow,
      ← map_mul, thetaBdR_algClosureToBdRPlus, ← e, sub_eq_zero]
    exact ((congrArg _ (ιp_i s)).trans (thetaBdR_ainfToBdRPlus s)).symm
  have b1 : ∀ c : ℚ_[p], algebraMap _ (BdRPlus p) c ∈ (Lc (BreuilKisinRingClosure W u)).map ιp := fun c => by
    obtain ⟨k, hk⟩ := ex_scale (algebraMap _ (Qp p) c)
    rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), ← map_pow, ← map_mul] at hk
    refine ⟨padicToBmaxPlus c, ⟨k, _, mem_closedAdjoin_of_mem (hW.zp ⟨p ^ k * c, (PadicAlgCl.norm_extends p _).symm.le.trans hk⟩), ?_⟩,
      ιp_q c⟩
    rw [← map_natCast padicToBmaxPlus, ← map_pow, ← map_mul]
    exact qB_coe_eq_zB ⟨_, _⟩
  induction n with
  | zero => simpa using b0 a ha
  | succ n ih =>
    obtain ⟨y, hy, c, e⟩ := ih
    let f := minpoly ℚ_[p] a
    have hd : f.derivative.aeval a ≠ 0 :=
      (Algebra.IsSeparable.isSeparable ℚ_[p] a).aeval_derivative_ne_zero (minpoly.aeval _ _)
    obtain ⟨z, hz, c', e'⟩ := b0 _ (inv_mem (aeval_mem K.toSubfield.toSubring K.algebraMap_mem ha f.derivative))
    obtain ⟨k, hk⟩ := (f.map (algebraMap ℚ_[p] (BdRPlus p))).binomExpansion (fD p a) (y - fD p a)
    have m : ∀ g : Polynomial ℚ_[p], g.aeval (fD p a) = fD p (g.aeval a) := fun g =>
      Polynomial.aeval_algHom_apply algClosureToBdRPlusAlgHom a g
    rw [Polynomial.derivative_map, add_sub_cancel] at hk
    simp only [Polynomial.eval_map_algebraMap, m] at hk
    rw [minpoly.aeval, map_zero] at hk
    have e2 : fD p (f.derivative.aeval a) * fD p (f.derivative.aeval a)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd, map_one]
    refine ⟨y - f.aeval y * z, sub_mem hy (mul_mem (aeval_mem _ b1 hy f) hz),
      c * (fD p (f.derivative.aeval a) * c' + k * z * xiBdRPlus p ^ n * c), ?_⟩
    rw [hk, show y = fD p a - xiBdRPlus p ^ (n + 1) * c by rw [← e]; ring,
      show z = fD p (f.derivative.aeval a)⁻¹ - xiBdRPlus p * c' by rw [← e']; ring]
    linear_combination (-(xiBdRPlus p ^ (n + 1) * c)) * e2
theorem sfA (hR : T.PeriodRingPropertiesAll p) (hW : IsWittRingOfResidueField K W) (h : Un K u) : T.BreuilKisinRing p K u := by
  have hu := Vv_of_Un h
  have hv := hu.pow (pp (p := p))
  refine ⟨fun m hm => ⟨_, closedAdjoin_eq_breuilKisinRing hW (hu.pow hm)⟩, fun m hm => ⟨OO W (u ^ m),
    Set.ext fun _ => mem_OO_iff_mem_rigidDiscClosure hW (hu.pow hm), fun b hb => ?_⟩, ⟨?_, ?_, fun b hb => ?_⟩,
    fun m hm a => ?_, fun m hm a ha => ?_, fun a ha => ?_, fun b hb => ?_, fun b hb g hg => ⟨?_, fun e => ?_⟩,
    ?_, fun a ha n => ?_⟩
  · obtain ⟨c, s, hs, e⟩ := (K0_iff hW).1 hb
    exact sub_cl ⟨c, s, mem_closedAdjoin_of_mem hs, e⟩
  · rw [← closedAdjoin_eq_breuilKisinRing hW hu, ← closedAdjoin_eq_breuilKisinRing hW hv]
    refine ⟨fun a => (frobenius_mem_SS_pow_iff hW hu).2, φ_inj.injOn, fun a ha => ?_⟩
    obtain ⟨a, rfl⟩ := φ_surj a
    exact ⟨a, (frobenius_mem_SS_pow_iff hW hu).1 ha, rfl⟩
  · rw [← closedAdjoin_eq_breuilKisinRing hW hu, ← closedAdjoin_eq_breuilKisinRing hW hv]; exact SS_pow_le p
  · exact (mem_OO_iff_mem_rigidDiscClosure hW hv).1 (map_mem_Cl_Lc (mφ p _) (fun s hs => SS_pow_le p ((frobenius_mem_SS_pow_iff hW hv).2 hs))
      ((mem_OO_iff_mem_rigidDiscClosure hW hv).2 hb))
  · rw [← closedAdjoin_eq_breuilKisinRing hW (hu.pow hm)]; exact mem_SS_of_p_mul_mem hW (hu.pow hm)
  · rw [← closedAdjoin_eq_breuilKisinRing hW (hu.pow hm)] at ha ⊢; exact mem_SS_of_mem_Cl ha
  · obtain ⟨l, hl, e⟩ := (exists_boundedFunctional_expansion hW h).2
    obtain ⟨s, hs, e'⟩ := hl.int a
    have := hl.lin _ ha 1
    rw [mul_one, e, mul_one, e'] at this
    exact iB_injective_filtration this ▸ hs
  · rw [← mem_OO_iff_mem_rigidDiscClosure hW hv] at hb
    refine ⟨(K0_iff hW).2 (mem_invertPrimeSubring_of_mem_closure hW (map_mem_Cl_Lc (mP p) (fun s hs => ?_) hb)),
      dvd_sub_comm.1 ((divisionContinuous_teichmuller hv.ne).closed (map_sub_mem_Cl_dvd_of_mem_OO (mP p) (fun s hs => ?_) hb))⟩ <;>
    obtain ⟨w, hw, y, -, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hs
    · simpa [mP, hu.pi, (pp (p := p)).ne', hW.pi hw] using hw
    · simp [mP, hu.pi, (pp (p := p)).ne', hW.pi hw]
  · obtain ⟨κ, k1, k2⟩ := ex_kappa h hg
    refine DivisionContinuous.closed (by rw [map_mul]; exact (bd_mu hR).mul (divisionContinuous_teichmuller hv.ne))
      (map_sub_mem_Cl_dvd_of_mem_OO (mσ _ g) (fun s => dvd_map_sub_of_mem_SS (σA g).toRingHom (mσ ℤ_[p] g).hf (fun b => A_closed _ b (by
        rw [map_mul, coeffZero_teichmuller]; exact mul_ne_zero mu_c0 hv.ne)) (fun w hw => hW.σ hw hg) ?_)
        ((mem_OO_iff_mem_rigidDiscClosure hW hv).2 hb))
    change _ ∣ σA g _ - _
    rw [galois_teichmuller_ainf, map_pow, k2, mul_pow, tiltTeichmuller_mul, ← mul_sub_one, mul_comm]
    exact mul_dvd_mul_left _ (mu_dvd (by rw [map_pow, k1, one_pow]))
  · have := map_sub_mem_Cl_dvd_of_mem_OO (β := 0) (mσ _ g) (fun s => dvd_map_sub_of_mem_SS (σA g).toRingHom (mσ ℤ_[p] g).hf (fun b c =>
      zero_dvd_iff.2 (fiJ.sep b fun k => by simpa [AinfAdicFiltration] using c k)) (fun w hw => hW.σ hw hg) (by
        change _ ∣ σA g _ - _
        rw [galois_teichmuller_ainf, map_pow, e, sub_self])) ((mem_OO_iff_mem_rigidDiscClosure hW hv).2 hb)
    refine sub_eq_zero.1 (fiS.sep _ fun k => ?_)
    obtain ⟨t, ht, e⟩ := this k
    rw [Set.mem_ofPred, map_zero, zero_dvd_iff] at ht
    rwa [ht, sub_zero] at e
  · rw [← closedAdjoin_eq_breuilKisinRing hW hu]; exact eis hW h
  · obtain ⟨_, ⟨y, ⟨c, s, hs, e⟩, rfl⟩, e'⟩ := rat hW h n a ha
    refine ⟨c, s, (mem_SS_iff_mem_Sfr hW hu).1 hs, ?_⟩
    have := congrArg ιp e
    rw [map_mul, map_pow, map_natCast] at this
    rw [← coe_algClosureToBdRPlus, ← ιp_i s, ← show _ = ιp (rB p _ (iR p _ s)) from this, ← mul_sub]
    exact ((pow_dvd_pow _ n.le_succ).trans e').mul_left _
end
end BreuilKisin.PowerSeriesFiltrations
theorem BreuilKisin.sf {p : ℕ} [Fact p.Prime] (hR : BreuilKisin.T.PeriodRingPropertiesAll p) (hW : BreuilKisin.T.WkR p) : BreuilKisin.T.BreuilKisinRingAll p := fun K _ h =>
  let ⟨_, w⟩ := BreuilKisin.PowerSeriesFiltrations.exists_isWittRingOfResidueField hW K h.1
  BreuilKisin.PowerSeriesFiltrations.sfA hR w h
end
section

open PadicHodge PadicHodge.G Ideal Polynomial IntermediateField

namespace BreuilKisin.FreenessAndGeneration
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p}

theorem c_add (a b : Qp p) : ((a + b : Qp p) : ℂ_[p]) = a + b := map_add (algebraMap (Qp p) ℂ_[p]) _ _
theorem c_sub (a b : Qp p) : ((a - b : Qp p) : ℂ_[p]) = a - b := map_sub (algebraMap (Qp p) ℂ_[p]) _ _
theorem c_mul (a b : Qp p) : ((a * b : Qp p) : ℂ_[p]) = a * b := map_mul (algebraMap (Qp p) ℂ_[p]) _ _
theorem c_pow (a : Qp p) (n : ℕ) : ((a ^ n : Qp p) : ℂ_[p]) = a ^ n := map_pow (algebraMap (Qp p) ℂ_[p]) _ _
theorem mem_K {a : Qp p} (h : ∀ g ∈ K.fixingSubgroup, g a = a) : a ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact fun g => h g g.2

theorem span_b (β : ℕ → Qp p) (hβ : ∀ m, β (m + 1) ^ p = β m) (h0 : β 0 ∈ K) {a : Qp p}
    (ha : ∀ g ∈ K.fixingSubgroup, (∀ m, g (β m) = β m) → g a = a) :
    ∃ m, ∃ c : ℕ → K, a = ∑ i ∈ Finset.range (p ^ m), c i * β m ^ i := by
  let L : ℕ → PadicCoeffField p := fun m => (K⟮β m⟯).restrictScalars ℚ_[p]
  have mono : Monotone L := monotone_nat_of_le_succ fun m x hx =>
    (adjoin_simple_le_iff.2 (hβ m ▸ pow_mem (mem_adjoin_simple_self K (β (m + 1))) p) : K⟮β m⟯ ≤ K⟮β (m + 1)⟯) hx
  have h1 : a ∈ iSup L := mem_K fun g hg => by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    exact ha g ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hg x (le_iSup L 0 ((K⟮β 0⟯).algebraMap_mem ⟨x, hx⟩)))
      fun m => hg _ (le_iSup L m (mem_adjoin_simple_self K (β m)))
  rw [← SetLike.mem_coe, coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at h1
  obtain ⟨m, hm⟩ := h1
  have h2 : a ∈ Algebra.adjoin K {β m} := by
    rwa [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _)]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨f, rfl⟩ := h2
  have e : ∀ m, β m ^ p ^ m = β 0 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, hβ, ih]
  have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have mo := monic_X_pow_sub_C (⟨β 0, h0⟩ : K) n0
  refine ⟨m, (f %ₘ (X ^ p ^ m - C ⟨β 0, h0⟩)).coeff, ?_⟩
  have := aeval_eq_sum_range' ((natDegree_modByMonic_lt f mo (fun h => n0 (by
    simpa using congrArg natDegree h))).trans_le natDegree_X_pow_sub_C.le) (β m)
  rw [aeval_modByMonic_eq_self_of_root (by simp [e])] at this
  exact this

theorem coef_le {π β : Qp p} (h : IsUnif K π) {n : ℕ} (e : β ^ n = π) (c : ℕ → K)
    (hc : ‖∑ i ∈ Finset.range n, c i * β ^ i‖ ≤ 1) {i : ℕ} (hi : i < n) : ‖(c i : Qp p)‖ ≤ 1 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b0 : 0 < ‖β‖ := norm_pos_iff.2 fun z => h2 (by rw [← e, z, zero_pow (by omega)])
  have b1 : ‖β‖ < 1 := lt_of_not_ge fun z => h3.not_ge (by rw [← e, norm_pow]; exact one_le_pow₀ z)
  have gap : ∀ (x : K) k, k < n → ‖β‖ ^ k ≤ ‖(x : Qp p)‖ → 1 ≤ ‖(x : Qp p)‖ := fun x k hk z =>
    le_of_not_gt fun w => (z.trans (h4 x x.2 w)).not_gt (by
      rw [← e, norm_pow]; exact pow_lt_pow_right_of_lt_one₀ b0 b1 hk)
  have ne : ∀ i j, i < j → j < n → c j ≠ 0 → ‖c i * β ^ i‖ ≠ ‖c j * β ^ j‖ := fun i j ij jn cj z => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ij
    have c0 : 0 < ‖(c (i + k + 1) : Qp p)‖ := norm_pos_iff.2 (by simpa using cj)
    have : ‖((c i / c (i + k + 1) : K) : Qp p)‖ = ‖β‖ ^ (k + 1) := by
      push_cast
      rw [norm_div, div_eq_iff c0.ne']
      simp only [norm_mul, norm_pow] at z
      exact mul_right_cancel₀ (pow_ne_zero i b0.ne') (by rw [z]; ring)
    exact (gap _ (k + 1) (by omega) this.ge).not_gt (this ▸ pow_lt_one₀ b0.le b1 k.succ_ne_zero)
  by_cases ci : c i = 0
  · simp [ci]
  have c0 : 0 < ‖(c i : Qp p)‖ := norm_pos_iff.2 (by simpa using ci)
  let s := (Finset.range n).filter fun i => c i ≠ 0
  have hs : i ∈ s := by simp [s, hi, ci]
  rw [← Finset.sum_filter_of_ne (p := fun i => c i ≠ 0) (fun x _ z w => z (by simp [w])),
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne (show s.Nonempty from ⟨i, hs⟩) fun a ha b hb ab => by
      simp only [s, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact (lt_or_gt_of_ne ab).elim (fun l => ne a b l hb.1 hb.2) fun l => (ne b a l ha.1 ha.2).symm,
    Finset.sup'_le_iff] at hc
  have := hc i hs
  have := gap (c i)⁻¹ i hi (by
    push_cast
    rw [norm_inv, ← one_div, le_div_iff₀ c0, mul_comm]
    simpa using this)
  push_cast at this
  rwa [norm_inv, one_le_inv₀ c0] at this

def kk (K : PadicCoeffField p) (x : Fl p) : Prop := IsFrobeniusPeriodic x ∧ ∀ g ∈ K.fixingSubgroup, σF g x = x

theorem untilt_galois_equivariant (g : Γ p) (x : Fl p) : ((σF g x).untilt : ℂ_[p]) = σC g x.untilt := by rw [untilt_σF]; rfl
theorem alg_root {a : ℂ_[p]} {n : ℕ} (h : n ≠ 0) {b : Qp p} (e : a ^ n = b) : ∃ c : Qp p, (c : ℂ_[p]) = a :=
  exists_padicAlgClosure_coe_eq_of_isIntegral (IsIntegral.of_pow (Nat.pos_of_ne_zero h) (e ▸ isIntegral_algebraMap))

theorem res_k {π : Qp p} (h : IsUnif K π) (c : K) (hc : ‖(c : Qp p)‖ ≤ 1) :
    ∃ ζ, kk K ζ ∧ ‖((c : Qp p) : ℂ_[p]) - ζ.untilt‖ ≤ ‖π‖ := by
  obtain ⟨x, hx⟩ := untilt_surj (p := p) ⟨(c : Qp p), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
  have hx' : (x.untilt : ℂ_[p]) = (c : Qp p) := by rw [hx]
  obtain ⟨h1, h2⟩ := pi0_spec x
  have k1 : ∀ g ∈ K.fixingSubgroup, σF g (pi0 p x) = pi0 p x := fun g hg => by
    rw [← fl1.pi0_σ]
    refine pi0_eq h2 ((tiltNorm_sub_le_max_sub_sub _ x _).trans_lt (max_lt ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_) h1))
    rw [untilt_galois_equivariant, hx', σC_coe, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ c.2]; simp
  refine ⟨_, ⟨h2, k1⟩, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : Qp p, (b : ℂ_[p]) = (pi0 p x).untilt := by
    obtain ⟨n, n0, e⟩ := h2
    have n1 : 1 < p ^ n := Nat.one_lt_pow n0.ne' (Fact.out : p.Prime).one_lt
    have e1 : ((pi0 p x).untilt : ℂ_[p]) ^ p ^ n = (pi0 p x).untilt := by
      conv_rhs => rw [← e]
      simp
    by_cases z : ((pi0 p x).untilt : ℂ_[p]) = 0
    · exact ⟨0, by simp [z]⟩
    · exact alg_root (n := p ^ n - 1) (b := 1) (by omega) (mul_right_cancel₀ z (by
        rw [← pow_succ, Nat.sub_add_cancel n1.le, e1]
        exact ((congrArg (· * _) (map_one (algebraMap (Qp p) ℂ_[p]))).trans (one_mul _)).symm))
  have bK : b ∈ K := mem_K fun g hg => coe_inj (by rw [← σC_coe, hb, ← untilt_galois_equivariant, k1 g hg])
  rw [tiltNorm_sub_lt_one_iff_untilt, hx', ← hb] at h1
  rw [← hb]
  have e : ((c : Qp p) : ℂ_[p]) - b = ((c - b : Qp p) : ℂ_[p]) := (c_sub _ _).symm
  rw [e, PadicComplex.norm_extends] at h1 ⊢
  exact h.2.2.2 _ (sub_mem c.2 bK) h1

theorem approx {u y : Fl p} (hu : Un K u) (hy : ∀ g ∈ K.fixingSubgroup, σF g u = u → σF g y = y) :
    ∃ m, ∀ T : Subring (Fl p), (∀ ζ, kk K ζ → ζ ∈ T) → rt m u ∈ T → ∃ y' ∈ T, u ∣ y - y' := by
  obtain ⟨-, π, h, e⟩ := hu
  have hp := (Fact.out : p.Prime)
  have p0 : 0 < ‖π‖ := norm_pos_iff.2 h.2.1
  have pπ : ‖(p : ℂ_[p])‖ ≤ ‖π‖ := npQ (p := p) ▸ h.2.2.2 _ (K.natCast_mem p) (npQ (p := p) ▸ norm_p_lt)
  have e1 : ∀ m, ((rt m u).untilt : ℂ_[p]) ^ p ^ m = π := fun m => by
    rw [← e, ← untilt_rt_pow_pow_eq_untilt m u]; simp
  choose β hβ using fun m => alg_root (pow_ne_zero m hp.ne_zero) (e1 m)
  have pp : (0 : ℝ) < (p : ℝ) ^ p := by have := hp.pos; positivity
  obtain ⟨a, a1, a2⟩ := axC (K.fixingSubgroup ⊓ ⨅ m, MulAction.stabilizer _ (β m)) y.untilt (‖π‖ / p ^ p)
    (by positivity) fun g hg => by
      rw [← untilt_galois_equivariant, hy g hg.1 (tilt_ext_untilt_rt fun m => Subtype.ext (by
        rw [rt_galois_comm, untilt_galois_equivariant, ← hβ, σC_coe]
        exact congrArg _ (Subgroup.mem_iInf.1 hg.2 m))), sub_self, norm_zero]
      positivity
  rw [mul_div_cancel₀ _ pp.ne'] at a2
  obtain ⟨m, c, hc⟩ := span_b (K := K) β (fun m => coe_inj (by
      rw [c_pow, hβ, hβ, ← tiltRoot_succ_pow m u]; simp))
    (by rw [show β 0 = π from coe_inj ((hβ 0).trans e)]; exact h.1)
    fun g h1 h2 => a1 g ⟨h1, Subgroup.mem_iInf.2 h2⟩
  have an : ‖a‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends, show (a : ℂ_[p]) = y.untilt + -(y.untilt - a) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (nOC _) (by
      rw [norm_neg]; exact a2.trans h.2.2.1.le))
  have bm : β m ^ p ^ m = π := coe_inj (by rw [c_pow, hβ, e1])
  refine ⟨m, fun T hT hu => ?_⟩
  obtain ⟨y', h1, h2⟩ : ∃ y' ∈ T, ‖(a : ℂ_[p]) - y'.untilt‖ ≤ ‖π‖ := by
    have cl := fun i => coef_le h bm c (hc ▸ an) (i := i)
    rw [hc]
    refine Finset.sum_induction _ (fun z : Qp p => ∃ y' ∈ T, ‖(z : ℂ_[p]) - y'.untilt‖ ≤ ‖π‖) ?_
      ⟨0, zero_mem _, by simp [untilt_zero]⟩ fun i hi => ?_
    · rintro x z ⟨x', x1, x2⟩ ⟨z', z1, z2⟩
      refine ⟨x' + z', add_mem x1 z1, ?_⟩
      rw [show ((x + z : Qp p) : ℂ_[p]) - (x' + z').untilt = ((x - x'.untilt) + (z - z'.untilt)) +
        -((x' + z').untilt - (x'.untilt + z'.untilt)) by rw [c_add]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le x2 z2))
        (by rw [norm_neg]; exact (untilt_add _ _).trans pπ))
    · obtain ⟨ζ, z1, z2⟩ := res_k h (c i) (cl i (Finset.mem_range.1 hi))
      refine ⟨ζ * rt m u ^ i, mul_mem (hT ζ z1) (pow_mem hu i), ?_⟩
      rw [map_mul, map_pow]
      push_cast
      rw [c_pow, hβ, ← sub_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (nOC _))).trans z2
  refine ⟨y', h1, (tilt_dvd_iff_nF_le _ _).2 ?_⟩
  rw [nF, nF, e, PadicComplex.norm_extends, show ((y - y').untilt : ℂ_[p]) =
    ((y - y').untilt - (y.untilt - y'.untilt)) + ((y.untilt - a) + (a - y'.untilt)) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((untilt_sub _ _).trans pπ)
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a2 h2)))
end
end BreuilKisin.FreenessAndGeneration
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal Matrix

namespace BreuilKisin.FreenessAndGeneration
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {v : Fl p} {N : ℕ}

def Ex (K : PadicCoeffField p) (v x : Fl p) : Prop := ∃ a : ℕ → Fl p, (∀ i, kk K (a i)) ∧
  ∀ n, v ^ n ∣ x - ∑ i ∈ Finset.range n, a i * v ^ i
theorem kk0 : kk K 0 := ⟨⟨1, one_pos, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩, fun _ _ => map_zero _⟩
theorem kk1 : kk K 1 := ⟨⟨1, one_pos, one_pow _⟩, fun _ _ => map_one _⟩
theorem tm_mem_Wk₂ {x : Fl p} (h : kk K x) : tm x ∈ WittResidueFieldSet K := fun i => by
  rcases i with _ | i
  · rw [WittVector.teichmuller_coeff_zero]; exact h
  · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos]; exact kk0
theorem haus_v (hv : nF v < 1) {d : Fl p} (h : ∀ n, v ^ n ∣ d) : d = 0 := by_contra fun d0 => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos d0) hv
  exact hn.not_ge (tiltNorm_pow₃ v n ▸ (tilt_dvd_iff_nF_le _ _).1 (h n))
theorem c0_dvd {a : ℕ → Ainf p} {x : Ainf p} {n : ℕ}
    (h : tm v ^ n ∣ x - ∑ i ∈ Finset.range n, a i * tm v ^ i) :
    v ^ n ∣ c0 x - ∑ i ∈ Finset.range n, c0 (a i) * v ^ i := by
  have := map_dvd c0 h
  simpa only [map_sub, map_sum, map_mul, map_pow, coeffZero_teichmuller] using this
theorem ex_lim (hv : nF v < 1) (a : ℕ → Fl p) (h : ∀ i, kk K (a i)) : ∃ x ∈ c0 '' Sfr K v,
    ∀ n, v ^ n ∣ x - ∑ i ∈ Finset.range n, a i * v ^ i := by
  obtain ⟨k, hk⟩ := pow_mem_J (b := tm v) (by rwa [coeffZero_teichmuller])
  have := A_complete (p := p)
  have := complete_span (J0 p) (π := tm v ^ (k + 1)) (pow_succ (tm v) k ▸ mul_mem_right _ _ hk)
  have := z_complete (a := tm v) (dvd_pow_self _ k.succ_ne_zero) dvd_rfl
  obtain ⟨L, hL⟩ := prec_dvd (tm v) (fun n => ∑ i ∈ Finset.range n, tm (a i) * tm v ^ i) fun n => by
    simp [Finset.sum_range_succ]
  exact ⟨_, ⟨L, ⟨_, fun i => tm_mem_Wk₂ (h i), hL⟩, rfl⟩, fun n => by simpa only [coeffZero_teichmuller] using c0_dvd (hL n)⟩
theorem ex_iff (hv : nF v < 1) {x : Fl p} : x ∈ c0 '' Sfr K v ↔ Ex K v x := by
  refine ⟨?_, fun ⟨a, h1, h2⟩ => ?_⟩
  · rintro ⟨_, ⟨a, h1, h2⟩, rfl⟩
    exact ⟨fun i => c0 (a i), fun i => h1 i 0, fun n => c0_dvd (h2 n)⟩
  · obtain ⟨y, h3, h4⟩ := ex_lim hv a h1
    rwa [sub_eq_zero.1 (haus_v hv (d := x - y) fun n => by simpa using dvd_sub (h2 n) (h4 n))]
theorem ex_mono {ζ : Fl p} (h : kk K ζ) (j : ℕ) : Ex K v (ζ * v ^ j) :=
  ⟨fun i => if i = j then ζ else 0, fun i => by dsimp only; split_ifs; exacts [h, kk0], fun n => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with e
    · simp
    · rw [sub_zero]; exact (pow_dvd_pow _ (not_lt.1 e)).mul_left _⟩
theorem Ex.div (hv : nF v < 1) (v0 : v ≠ 0) {x : Fl p} (h : Ex K v (v * x)) : Ex K v x := by
  obtain ⟨a, h1, h2⟩ := h
  have a0 : a 0 = 0 := IsFrobeniusPeriodic.eq (h1 0).1 (kk0 (K := K)).1 (by
    have : v ∣ a 0 := (dvd_sub_right (dvd_mul_right v x)).1 (by simpa using h2 1)
    rw [sub_zero]; exact ((tilt_dvd_iff_nF_le _ _).1 this).trans_lt hv)
  refine ⟨fun i => a (i + 1), fun i => h1 _, fun n => (mul_dvd_mul_iff_left v0).1 ?_⟩
  have := h2 (n + 1)
  rw [Finset.sum_range_succ', a0, zero_mul, add_zero, pow_succ'] at this
  convert this using 1
  rw [mul_sub, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
theorem normal (hv : nF v < 1) (v0 : v ≠ 0) (n : ℕ) : ∀ z : Fin N → Fl p, (∀ j, Ex K v (z j)) →
    (∃ j, ¬ v ^ n ∣ z j) → ∃ e z', z = v ^ e • z' ∧ (∀ j, Ex K v (z' j)) ∧ ∃ j, ¬ v ∣ z' j := by
  induction n with
  | zero => rintro z - ⟨j, h⟩; simp at h
  | succ n ih =>
    rintro z h1 ⟨j, h2⟩
    by_cases h : ∃ j, ¬ v ∣ z j
    · exact ⟨0, z, by simp, h1, h⟩
    push Not at h
    choose y hy using h
    obtain ⟨e, z', h3, h4⟩ := ih y (fun i => Ex.div hv v0 (hy i ▸ h1 i))
      ⟨j, fun d => h2 (by rw [hy, pow_succ']; exact mul_dvd_mul_left _ d)⟩
    exact ⟨e + 1, z', funext fun i => by rw [hy, h3]; simp [pow_succ', mul_assoc], h4⟩

theorem finite_residueField₂ (hW : T.WkR p) (hK : FiniteDimensional ℚ_[p] K) : {x | kk K x}.Finite := by
  obtain ⟨S, h1, -, -, -, h2, -⟩ := hW K hK
  refine (Set.finite_range (Ideal.Quotient.lift (span {(p : S)}) (c0.comp S.subtype) fun a ha => ?_)).subset
    fun x hx => ⟨Ideal.Quotient.mk _ ⟨tm x, by rw [← SetLike.mem_coe, h1]; exact tm_mem_Wk₂ hx⟩, coeffZero_teichmuller x⟩
  obtain ⟨b, rfl⟩ := mem_span_singleton.1 ha
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

theorem mv_dvd {d : Fl p} (r : Matrix (Fin N) (Fin N) (Fl p)) {x : Fin N → Fl p} (h : ∀ j, d ∣ x j) (i) :
    d ∣ (r *ᵥ x) i := Finset.dvd_sum (s := Finset.univ) fun j _ => (h j).mul_left (r i j)

theorem lim (hv : nF v < 1) (hf : {x | kk K x}.Finite) (r : Matrix (Fin N) (Fin N) (Fl p))
    (h : ∀ n, ∃ z : Fin N → Fl p, (∀ j, Ex K v (z j)) ∧ (∃ j, ¬ v ∣ z j) ∧ ∀ i, v ^ n ∣ (r *ᵥ z) i) :
    ∃ x : Fin N → Fl p, (∀ j, x j ∈ c0 '' Sfr K v) ∧ r *ᵥ x = 0 ∧ x ≠ 0 := by
  choose z h1 h2 h3 using h
  choose a a1 a2 using h1
  have : ∀ j i, ∃ b, kk K b ∧ ∀ᶠ n in Filter.hyperfilter ℕ, a n j i = b := fun j i => by
    obtain ⟨b, b1, b2⟩ := Ultrafilter.eq_pure_of_finite_mem (f := (Filter.hyperfilter ℕ).map (a · j i)) hf
      (Filter.mem_map.2 (Filter.univ_mem' fun n => a1 n j i))
    have : {b} ∈ (Filter.hyperfilter ℕ).map (a · j i) := by rw [b2]; simp
    exact ⟨b, b1, this⟩
  choose b b1 b2 using this
  choose x x1 x2 using fun j => ex_lim hv (b j) (b1 j)
  have key : ∀ k, ∃ n, k ≤ n ∧ ∀ j, v ^ k ∣ z n j - x j := fun k => by
    obtain ⟨n, n1, n2⟩ := (Filter.Eventually.and (f := (Filter.hyperfilter ℕ : Filter ℕ)) (p := (k ≤ ·))
      (q := fun n => ∀ j, ∀ i ∈ Finset.range k, a n j i = b j i) (Filter.hyperfilter_le_cofinite
      (Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop k)) (Filter.eventually_all.2 fun j =>
        (Filter.eventually_all_finset (Finset.range k)).2 fun i _ => b2 j i)).exists
    refine ⟨n, n1, fun j => ?_⟩
    have := a2 n j k
    rw [Finset.sum_congr rfl fun i hi => by rw [n2 j i hi]] at this
    simpa using dvd_sub this (x2 j k)
  refine ⟨x, x1, funext fun i => haus_v hv fun k => ?_, fun e => ?_⟩
  · obtain ⟨n, n1, n2⟩ := key k
    have := dvd_sub ((pow_dvd_pow _ n1).trans (h3 n i)) (mv_dvd r (x := z n - x) n2 i)
    simpa [mulVec_sub] using this
  · obtain ⟨n, -, n2⟩ := key 1
    obtain ⟨j, hj⟩ := h2 n
    exact hj (by simpa [e] using n2 j)

theorem inv_vec {r : Matrix (Fin N) (Fin N) (Fl p)} (h : r.det = 0) : ∃ w j, r *ᵥ w = 0 ∧ w j = 1 ∧
    ∀ f : Fl p →+* Fl p, r *ᵥ (f ∘ w) = 0 → f ∘ w = w := by
  classical
  have ex : ∃ n, ∃ w ≠ 0, r *ᵥ w = 0 ∧ (Finset.univ.filter fun i => w i ≠ 0).card = n :=
    let ⟨w, h1, h2⟩ := exists_mulVec_eq_zero_iff.2 h; ⟨_, w, h1, h2, rfl⟩
  obtain ⟨w₀, h1, h2, h3⟩ := Nat.find_spec ex
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 h1
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := ex_div w₀
  choose w hw using hj
  have j0 : w₀ j ≠ 0 := fun e => h1 (funext fun i => by rw [hw i, e, zero_mul]; rfl)
  have w1 : w j = 1 := mul_left_cancel₀ j0 (by rw [← hw, mul_one])
  have e : r *ᵥ w = 0 := smul_right_injective _ j0 (by
    simp only [← mulVec_smul, smul_zero]; rw [← h2]; exact congrArg _ (funext fun i => (hw i).symm))
  refine ⟨w, j, e, w1, fun f hf => sub_eq_zero.1 (by_contra fun n0 => Nat.find_min ex ?_
    ⟨_, n0, by rw [mulVec_sub, hf, e, sub_zero], rfl⟩)⟩
  rw [← h3]
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun s => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun z => hi (by simp [(mul_eq_zero.1 ((hw i).symm.trans z)).resolve_left j0])
  · simpa [w1] using s (x := j) (by simpa using j0)

theorem iter {r 𝒜 : Matrix (Fin N) (Fin N) (Fl p)} (T : Subring (Fl p))
    (h𝒜 : ∀ i j, 𝒜 i j ∈ T) (e : r.map (frobenius _ p) = r * 𝒜) (m : ℕ) :
    ∃ B : Matrix (Fin N) (Fin N) (Fl p), (∀ i j, B i j ∈ T) ∧ r.map (iterateFrobenius _ p m) = r * B ∧
      𝒜.det * B.det ∣ 𝒜.det ^ p ^ m := by
  induction m with
  | zero => exact ⟨1, fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
      ext; simp, by simp⟩
  | succ m ih =>
    obtain ⟨B, h1, h2, h3⟩ := ih
    refine ⟨𝒜 * B.map (frobenius _ p), fun i j => mul_apply (M := 𝒜) ▸ T.sum_mem fun k _ =>
      mul_mem (h𝒜 i k) (pow_mem (h1 k j) p), ?_, ?_⟩
    · rw [← mul_assoc, ← e, ← Matrix.map_mul, ← h2]
      ext; simp [iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
    · rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, frobenius_def, ← mul_assoc, ← pow_two,
        pow_succ p, pow_mul]
      refine .trans ?_ (pow_dvd_pow_of_dvd h3 p)
      rw [mul_pow]
      exact mul_dvd_mul_right (pow_dvd_pow _ (Fact.out : p.Prime).two_le) _

theorem _root_.BreuilKisin.fInd (hW : T.WkR p) (hS : T.BreuilKisinRingAll p) : T.LaurentIndependenceImpliesTilt p := by
  intro K u N ρ r 𝒜 hu hρ h𝒜 d0 e ind d
  have hp := (Fact.out : p.Prime)
  have hu1 : 0 < nF u ∧ nF u < 1 := by
    obtain ⟨-, π, h, e⟩ := hu
    rw [nF, e, PadicComplex.norm_extends]
    exact ⟨norm_pos_iff.2 h.2.1, h.2.2.1⟩
  have v0 : u ^ p ≠ 0 := pow_ne_zero _ fun z => hu1.1.ne' (z ▸ tiltNorm_zero)
  have hv : nF (u ^ p) < 1 := by rw [tiltNorm_pow₃]; exact pow_lt_one₀ hu1.1.le hu1.2 hp.ne_zero
  obtain ⟨S, hs⟩ := (hS K u hu).ring p hp.pos
  have mT : ∀ {x}, x ∈ S.map c0 ↔ x ∈ c0 '' Sfr K (u ^ p) := by rw [← hs]; exact Iff.rfl
  have hT' : ∀ k, ∀ x ∈ S.map c0, x ^ p ^ k ∈ S.map c0 := fun k x hx => pow_mem hx _
  obtain ⟨w, j, w0, w1, wf⟩ := inv_vec d
  have wi : ∀ g ∈ K.fixingSubgroup, σF g u = u → ∀ i, σF g (w i) = w i := fun g hg gu =>
    congrFun (wf _ (by
      have : r.map (σF g) *ᵥ (σF g ∘ w) = 0 := funext fun i => by
        rw [← RingHom.map_mulVec, w0]; exact map_zero _
      rw [← hρ g hg gu, ← mulVec_mulVec, this, mulVec_zero]))
  obtain ⟨n, hn⟩ : ∃ n, u ^ p * 𝒜.det ∣ u ^ p ^ n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos (mul_ne_zero v0 d0)) hu1.2
    exact ⟨n, ((tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_pow₃]; exact hn.le)).trans (pow_dvd_pow _ (self_le_prime_pow n))⟩
  have : ∀ i, ∃ m y, y ^ p ^ m ∈ S.map c0 ∧ u ^ p * 𝒜.det ∣ w i - y := fun i => by
    obtain ⟨m, hm⟩ := approx (y := rt n (w i)) hu fun g hg gu => by rw [← rt_galois_comm, wi g hg gu]
    obtain ⟨y, y1, y2⟩ := hm ((S.map c0).comap (iterateFrobenius _ p (m + 1)))
      (fun ζ z => hT' (m + 1) _ (mT.2 ((ex_iff hv).2 (by simpa using ex_mono (v := u ^ p) z 0))))
      (by
        rw [Subring.mem_comap, iterateFrobenius_def, pow_succ, pow_mul, tiltRoot_pow₂]
        exact mT.2 ((ex_iff hv).2 (by simpa using ex_mono (v := u ^ p) (kk1 (K := K)) 1)))
    refine ⟨m + 1, y ^ p ^ n, by rw [pow_right_comm]; exact hT' _ _ y1, hn.trans ?_⟩
    have := pow_dvd_pow_of_dvd y2 (p ^ n)
    rwa [sub_pow_char_pow, tiltRoot_pow₂] at this
  choose m y y1 y2 using this
  obtain ⟨M, hM⟩ := (Set.finite_range m).bddAbove
  obtain ⟨x, x1, x2, x3⟩ := lim hv (finite_residueField₂ hW hu.1) r fun k => by
    obtain ⟨B, b1, b2, b3⟩ := iter (S.map c0) (fun i j => mT.2 (h𝒜 i j)) e (M + k)
    let F := iterateFrobenius (Fl p) p (M + k)
    have z1 : ∀ i, (B *ᵥ (F ∘ y)) i ∈ S.map c0 := fun i => (S.map c0).sum_mem (t := Finset.univ)
      (f := fun l => B i l * F (y l)) fun l _ => mul_mem (b1 _ _) (by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le ((hM ⟨l, rfl⟩).trans (Nat.le_add_right M k))
      change y l ^ p ^ (M + k) ∈ _
      rw [hc, pow_add, pow_mul]; exact pow_mem (y1 l) _)
    have yu : IsUnit (y j) := (integerTilt_isUnit_iff_tiltNorm_eq_one _).2 (le_antisymm (tiltNorm_le_one₃ _) (le_of_not_gt fun l => by
      have h1 := (tilt_dvd_iff_nF_le _ _).1 ((dvd_mul_right _ _).trans (y2 j))
      have h2 := tiltNorm_add_le_max (w j - y j) (y j)
      rw [sub_add_cancel, w1, tiltNorm_one₃, ← w1] at h2
      exact (max_lt (h1.trans_lt hv) l).not_ge h2))
    have low : ∀ d, (∀ i, d ∣ (B *ᵥ (F ∘ y)) i) → d ∣ 𝒜.det ^ p ^ (M + k) := fun d hd => by
      have := mv_dvd B.adjugate hd j
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at this
      exact ((yu.map F).dvd_mul_right.1 this).trans ((dvd_mul_left _ _).trans b3)
    have D0 := pow_ne_zero (p ^ (M + k)) d0
    obtain ⟨n', hn'⟩ : ∃ n', ∃ i, ¬ (u ^ p) ^ n' ∣ (B *ᵥ (F ∘ y)) i := by
      by_contra! c
      exact D0 (haus_v hv fun n' => low _ (c n'))
    obtain ⟨c, z, h1, h2, h3⟩ := normal hv v0 n' _ (fun i => (ex_iff hv).1 (mT.1 (z1 i))) hn'
    refine ⟨z, h2, h3, fun i => (pow_dvd_pow _ ((Nat.le_add_left k M).trans (self_le_prime_pow (p := p) _))).trans
      ((mul_dvd_mul_iff_left (pow_ne_zero c v0)).1 ?_)⟩
    have h4 : (u ^ p) ^ c * (r *ᵥ z) i = F ((r *ᵥ (y - w)) i) := by
      rw [mulVec_sub, w0, sub_zero, RingHom.map_mulVec, b2, ← mulVec_mulVec, h1, mulVec_smul]; rfl
    rw [h4, mul_comm]
    refine (mul_dvd_mul_left _ (low _ fun i => h1 ▸ dvd_mul_right _ _)).trans ?_
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd (mv_dvd r (fun l => dvd_sub_comm.1 (y2 l)) i) _
  exact x3 (ind x x1 x2)
end
end BreuilKisin.FreenessAndGeneration
end
section

namespace BreuilKisin
variable (p : ℕ) [Fact p.Prime]
theorem iv' : T.PeriodRingInvariantsAll p := iv (rg p) (fn p)
theorem sf' : T.BreuilKisinRingAll p := sf (rg p) wkR
theorem desc' : T.Desc p := desc (rg p) (fn p) (sf' p) (proj wkR) (farguesModuleFree_of_Rg (rg p)) (fInd wkR (sf' p))
theorem int' : T.Int p := int (rg p) (fn p) (ops p)
theorem ub' : T.CrystallineUniformBound p := ub (iv' p) (sf' p) (desc' p)
theorem eg : PadicHodge.EmertonGeeBreuilKisinModules p := mainStatement_of_hypotheses₂ (rg p) (iv' p) (sf' p) wkR (proj wkR) (ops p) (desc' p) (int' p)
end BreuilKisin
end
