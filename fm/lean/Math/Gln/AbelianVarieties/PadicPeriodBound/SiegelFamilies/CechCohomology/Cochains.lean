import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset
variable {ι : Type} [LinearOrder ι] {L W W' : Type} [CommRing L] [AddCommGroup W] [Module L W] [AddCommGroup W'] [Module L W']

def sg (i j : ι) : ℤ := if i < j then -1 else 1
def ep (j : ι) (s : Finset ι) : ℤ := ∏ i ∈ s, sg i j
def dd (F : Finset ι → W) : Finset ι → W := fun s => ∑ j ∈ s, ep j s • F (s.erase j)
def ct (v : ι) (F : Finset ι → W) : Finset ι → W := fun s => if v ∈ s then 0 else ep v s • F (insert v s)

lemma pairSign_mul_self (i j : ι) : sg i j * sg i j = 1 := by unfold sg; split_ifs <;> norm_num
lemma pairSign_self (i : ι) : sg i i = 1 := by simp [sg]
lemma pairSign_swap {i j : ι} (h : i ≠ j) : sg j i = -sg i j := by
  unfold sg
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]
lemma insertionSign_mul_self (j : ι) (s : Finset ι) : ep j s * ep j s = 1 := by
  unfold ep; rw [← prod_mul_distrib]; exact prod_eq_one fun i _ => pairSign_mul_self i j
lemma cochainSign_erase {j : ι} {s : Finset ι} (h : j ∈ s) (k : ι) : ep k (s.erase j) = ep k s * sg j k := by
  unfold ep; rw [← prod_erase_mul s _ h, mul_assoc, pairSign_mul_self, mul_one]
lemma cochainSign_insert {j : ι} {s : Finset ι} (h : j ∉ s) (k : ι) : ep k (insert j s) = ep k s * sg j k := by
  unfold ep; rw [prod_insert h, mul_comm]

lemma coboundary_coboundary_eq_zero (F : Finset ι → W) : dd (dd F) = 0 := by
  funext s
  have : dd (dd F) s = ∑ p ∈ s ×ˢ s, if p.2 = p.1 then 0 else (ep p.1 s * (ep p.2 s * sg p.1 p.2)) • F ((s.erase p.1).erase p.2) := by
    rw [sum_product]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_sum_erase s _ hj, if_pos rfl, zero_add, dd, smul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [if_neg (ne_of_mem_erase hk), cochainSign_erase hj, smul_smul]
  rw [this]
  refine sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ h e => h ?_) (fun p hp => ?_) (fun p _ => rfl)
  · by_cases h : p.2 = p.1
    · simp [h]
    · simp only [Prod.fst_swap, Prod.snd_swap]
      rw [if_neg h, if_neg (Ne.symm h), erase_right_comm (a := p.2), ← add_smul, pairSign_swap h]
      convert zero_smul ℤ _ using 2
      ring
  · exact if_pos (congrArg Prod.fst e)
  · simp only [mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact hp.symm

lemma coboundary_contraction (v : ι) {F : Finset ι → W} (h : dd F = 0) : dd (ct v F) = F := by
  funext s
  by_cases hv : v ∈ s
  · rw [dd, sum_eq_single_of_mem v hv]
    · rw [ct, if_neg (notMem_erase v s), insert_erase hv, cochainSign_erase hv, pairSign_self, mul_one, smul_smul, insertionSign_mul_self, one_smul]
    · intro j _ hj
      rw [ct, if_pos (mem_erase.2 ⟨hj.symm, hv⟩), smul_zero]
  · have h1 := congrFun h (insert v s)
    rw [dd, sum_insert hv, erase_insert hv, cochainSign_insert hv, pairSign_self, mul_one, Pi.zero_apply] at h1
    have h2 : F s = ep v s • ep v s • F s := by rw [smul_smul, insertionSign_mul_self, one_smul]
    rw [h2, eq_neg_of_add_eq_zero_left h1, dd, ← sum_neg_distrib, smul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hne : j ≠ v := fun e => hv (e ▸ hj)
    rw [ct, if_neg (fun h => hv (mem_of_mem_erase h)), erase_insert_of_ne hne.symm, cochainSign_erase hj, cochainSign_insert hv, pairSign_swap hne,
      ← neg_smul, smul_smul, smul_smul]
    congr 1
    ring

lemma coboundary_map_addMonoidHom (π : W →+ W') (F : Finset ι → W) : dd (fun s => π (F s)) = fun s => π (dd F s) := by
  funext s; simp [dd, map_sum]

variable (L) in
def dL : (Finset ι → W) →ₗ[L] (Finset ι → W) where
  toFun := dd
  map_add' F G := by funext s; simp [dd, sum_add_distrib]
  map_smul' c F := by funext s; simp [dd, smul_sum, smul_comm c]
lemma coboundaryLinear_apply (F : Finset ι → W) : dL L F = dd F := rfl
lemma coboundary_sub₃ (F G : Finset ι → W) : dd (F - G) = dd F - dd G := map_sub (dL ℤ) F G
lemma coboundary_add₄ (F G : Finset ι → W) : dd (F + G) = dd F + dd G := map_add (dL ℤ) F G

def Co (M : Finset ι → Submodule L W) (r : ℕ) : Submodule L (Finset ι → W) :=
  Submodule.pi Set.univ fun s => if s.card = r then M s else ⊥
lemma mem_Co {M : Finset ι → Submodule L W} {r : ℕ} {F : Finset ι → W} :
    F ∈ Co M r ↔ ∀ s, F s ∈ M s ∧ (s.card ≠ r → F s = 0) := by
  simp only [Co, Submodule.mem_pi, Set.mem_univ, true_imp_iff]
  refine forall_congr' fun s => ?_
  by_cases h : s.card = r
  · simp [h]
  · simp only [if_neg h, Submodule.mem_bot]
    exact ⟨fun e => ⟨e ▸ zero_mem _, fun _ => e⟩, fun e => e.2 h⟩
lemma Co_mono {M M' : Finset ι → Submodule L W} (h : ∀ s, M s ≤ M' s) (r : ℕ) : Co M r ≤ Co M' r :=
  fun _ hF => mem_Co.2 fun s => ⟨h s (mem_Co.1 hF s).1, (mem_Co.1 hF s).2⟩
lemma coboundary_eq_zero_of_card_ne {r : ℕ} {F : Finset ι → W} (h : ∀ s, s.card ≠ r → F s = 0) (s : Finset ι) (hs : s.card ≠ r + 1) : dd F s = 0 :=
  sum_eq_zero fun j hj => by
    rw [h _ fun e => hs (by rw [← e, card_erase_add_one hj]), smul_zero]
lemma contraction_eq_zero_of_card_ne (v : ι) {r : ℕ} {F : Finset ι → W} (h : ∀ s, s.card ≠ r + 1 → F s = 0) (s : Finset ι) (hs : s.card ≠ r) : ct v F s = 0 := by
  unfold ct
  split_ifs with hv
  · rfl
  · rw [h _ (by rw [card_insert_of_notMem hv]; omega), smul_zero]
lemma coboundary_mem_cochains_succ {M : Finset ι → Submodule L W} (hM : Monotone M) {r : ℕ} {F : Finset ι → W} (h : F ∈ Co M r) : dd F ∈ Co M (r + 1) :=
  mem_Co.2 fun s => ⟨sum_mem fun j _ => zsmul_mem (hM (erase_subset j s) (mem_Co.1 h _).1) _, coboundary_eq_zero_of_card_ne (fun s => (mem_Co.1 h s).2) s⟩

def FinQ (Z E : Submodule L W) : Prop := ∃ S : Submodule L W, S.FG ∧ Z ≤ S ⊔ E
lemma FinQ.mono {Z Z' E E' : Submodule L W} (h : FinQ Z E) (h1 : Z' ≤ Z) (h2 : E ≤ E') : FinQ Z' E' :=
  let ⟨S, a, b⟩ := h; ⟨S, a, h1.trans (b.trans (sup_le_sup_left h2 _))⟩
lemma FinQ.pull [IsNoetherianRing L] {Z E : Submodule L W} (h : FinQ Z E) (f : W' →ₗ[L] W) (P : Submodule L W') (hP : P.map f ≤ Z) :
    ∃ S : Submodule L W', S.FG ∧ S ≤ P ∧ P ≤ S ⊔ (P ⊓ E.comap f) := by
  obtain ⟨S, a, b⟩ := h
  have h1 : (P.map (E.mkQ ∘ₗ f)).FG := by
    refine Submodule.FG.of_le (a.map E.mkQ) ?_
    rw [Submodule.map_comp]
    refine (Submodule.map_mono (hP.trans b)).trans ?_
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h1
  have h2 : ∀ i, ∃ p ∈ P, (E.mkQ ∘ₗ f) p = t i := fun i => by
    have : t i ∈ P.map (E.mkQ ∘ₗ f) := ht ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  choose p hp hpt using h2
  have h3 : Submodule.span L (Set.range p) ≤ P := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hp i)
  refine ⟨_, Submodule.fg_span (Set.finite_range p), h3, fun x hx => ?_⟩
  have h4 : (E.mkQ ∘ₗ f) x ∈ (Submodule.span L (Set.range p)).map (E.mkQ ∘ₗ f) := by
    rw [Submodule.map_span, ← Set.range_comp, show (E.mkQ ∘ₗ f) ∘ p = t from funext hpt, ht]
    exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := h4
  refine Submodule.mem_sup.2 ⟨y, hy, x - y, ⟨sub_mem hx (h3 hy), ?_⟩, by abel⟩
  show f (x - y) ∈ E
  rw [map_sub]
  exact (Submodule.Quotient.eq E).1 e.symm

def HasFiniteCechGroup (M : Finset ι → Submodule L W) (r : ℕ) : Prop := FinQ (Co M (r + 1) ⊓ LinearMap.ker (dL L)) ((Co M r).map (dL L))

lemma step [IsNoetherianRing L] {M K : Finset ι → Submodule L W} (hK : ∀ s, K s ≤ M s) {r : ℕ} (h1 : HasFiniteCechGroup M r) (h2 : HasFiniteCechGroup K (r + 1)) :
    FinQ (Co M (r + 1) ⊓ (Co K (r + 2)).comap (dL L)) ((Co M r).map (dL L) ⊔ Co K (r + 1)) := by
  obtain ⟨S, a, -, b⟩ := FinQ.pull h2 (dL L) (Co M (r + 1) ⊓ (Co K (r + 2)).comap (dL L))
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx.2, coboundary_coboundary_eq_zero x⟩)
  obtain ⟨S', a', b'⟩ := h1
  refine ⟨S ⊔ S', a.sup a', b.trans (sup_le (le_sup_left.trans le_sup_left) ?_)⟩
  rintro x ⟨⟨hx, -⟩, k, hk, e⟩
  have : x - k ∈ S' ⊔ (Co M r).map (dL L) := b' ⟨sub_mem hx (Co_mono hK _ hk), by
    show dL L (x - k) = 0
    rw [map_sub, e, sub_self]⟩
  rw [show x = x - k + k by abel]
  exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_right le_sup_left) this) (Submodule.mem_sup_right (Submodule.mem_sup_right hk))

lemma Co_lift (π : W' →ₗ[L] W) (M : Finset ι → Submodule L W') (r : ℕ) :
    Co (fun s => (M s).map π) r = (Co M r).map (π.compLeft _) := by
  apply le_antisymm
  · intro F hF
    have : ∀ s, ∃ x, (x ∈ M s ∧ (s.card ≠ r → x = 0)) ∧ π x = F s := fun s => by
      by_cases h : s.card = r
      · obtain ⟨x, a, b⟩ := (mem_Co.1 hF s).1
        exact ⟨x, ⟨a, fun e => (e h).elim⟩, b⟩
      · exact ⟨0, ⟨zero_mem _, fun _ => rfl⟩, by rw [(mem_Co.1 hF s).2 h, map_zero]⟩
    choose G a b using this
    exact ⟨G, mem_Co.2 a, funext b⟩
  · rintro _ ⟨G, hG, rfl⟩
    exact mem_Co.2 fun s => ⟨⟨_, (mem_Co.1 hG s).1, rfl⟩, fun h => by
      show π (G s) = 0
      rw [(mem_Co.1 hG s).2 h, map_zero]⟩

lemma step_map [IsNoetherianRing L] (π : W' →ₗ[L] W) {M : Finset ι → Submodule L W'} (hM : Monotone M) {r : ℕ} (h1 : HasFiniteCechGroup M r)
    (h2 : HasFiniteCechGroup (fun s => M s ⊓ LinearMap.ker π) (r + 1)) : HasFiniteCechGroup (fun s => (M s).map π) r := by
  obtain ⟨S, a, b⟩ := step (fun s => inf_le_left) h1 h2
  have hd : ∀ F : Finset ι → W', dd (π.compLeft _ F) = π.compLeft _ (dd F) := fun F => coboundary_map_addMonoidHom π.toAddMonoidHom F
  refine ⟨S.map (π.compLeft _), a.map _, ?_⟩
  rw [Co_lift, Co_lift]
  rintro _ ⟨⟨G, hG, rfl⟩, hz⟩
  have hz' : π.compLeft _ (dd G) = 0 := (hd G).symm.trans hz
  have := mem_Co.1 (coboundary_mem_cochains_succ hM hG)
  obtain ⟨y, hy, z, hq, rfl⟩ := Submodule.mem_sup.1 (b ⟨hG, mem_Co.2 fun s => ⟨⟨(this s).1, congrFun hz' s⟩, (this s).2⟩⟩)
  obtain ⟨_, ⟨h, hh, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hq
  have hk0 : π.compLeft _ k = 0 := funext fun s => (mem_Co.1 hk s).1.2
  rw [map_add, map_add, hk0, add_zero]
  exact add_mem (Submodule.mem_sup_left ⟨y, hy, rfl⟩) (Submodule.mem_sup_right ⟨_, ⟨h, hh, rfl⟩, hd h⟩)

end MumfordTateTateForms.LG.LevelRing.P
