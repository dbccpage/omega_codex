import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.IntegralThetaRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}

def Kills {A : Type} [AddCommGroup A] [Module ℂ A] (κ : ℂ) (S N : List I → AddSubgroup A) (r : ℕ) : Prop :=
  ∀ c : List I → A, (∀ s, s.length = r → c s ∈ S s) → (∀ s, s.length = r + 1 → cob c s ∈ N s) →
    ∃ c' : List I → A, (∀ s, s.length + 1 = r → c' s ∈ S s) ∧ ∀ s, s.length = r → κ • c s - cob c' s ∈ N s

theorem kills_of_double {A : Type} [AddCommGroup A] [Module ℂ A] {κ : ℂ} {S N : List I → List I' → AddSubgroup A} {r : ℕ}
    (hS : ∀ {s s' t t'}, s ⊆ s' → t ⊆ t' → S s t ≤ S s' t') (hN : ∀ {s s' t t'}, s ⊆ s' → t ⊆ t' → N s t ≤ N s' t')
    (kS : ∀ {s t a}, a ∈ S s t → κ • a ∈ S s t) (kN : ∀ {s t a}, a ∈ N s t → κ • a ∈ N s t)
    (edge : Kills κ (S []) (N []) r) (row : ∀ s ≠ [], ∀ j, Kills 1 (S s) (N s) j)
    (col : ∀ t ≠ [], ∀ i, Kills 1 (S · t) (N · t) i) : Kills κ (S · []) (N · []) r := by
  have key (i) : ∀ j, i + j = r → ∀ c : List I → List I' → A, (∀ s t, s.length = i → t.length = j → c s t ∈ S s t) →
      (∀ s t, s.length = i + 1 → t.length = j + 1 → cob (fun t => cob (c · t) s) t ∈ N s t) →
      ∃ a b : List I → List I' → A, (∀ s t, s.length + 1 = i → t.length = j → a s t ∈ S s t) ∧
        ∀ s, s.length = i → (∀ t, t.length + 1 = j → b s t ∈ S s t) ∧
          ∀ t, t.length = j → κ • c s t - cob (a · t) s - cob (b s) t ∈ N s t := by
    induction i using Nat.strong_induction_on with | _ i ih
    intro j hr c cS cN
    have (t : List I') (ht : t.length = j + 1) := col t (List.ne_nil_of_length_pos (by omega)) i (fun s => cob (c s) t)
      (fun s hs => cob_mem fun u h e => hS (List.Subset.refl _) h (cS _ _ hs (by omega))) fun s hs => by rw [cob_comm]; exact cN _ _ hs ht
    simp only [one_smul] at this
    choose! e eS eN using this
    rcases i with _ | i
    · obtain rfl : j = r := by omega
      obtain ⟨b, bS, bN⟩ := edge (c []) (fun t => cS [] t rfl) fun t ht => by simpa using eN t ht [] rfl
      exact ⟨0, fun _ => b, by simp, fun s hs => by obtain rfl := List.eq_nil_of_length_eq_zero hs; exact ⟨bS, by simpa using bN⟩⟩
    obtain ⟨a, b, -, hb⟩ := ih i (by omega) (j + 1) (by omega) (fun s t => e t s) (fun s t hs ht => eS t ht s (by omega))
      fun s t hs ht => by
        have : cob (fun t => cob (c s) t - cob (e t) s) t ∈ N s t := cob_mem fun u h e => hN (List.Subset.refl _) h (eN _ (by omega) _ hs)
        rwa [cob_sub, cob_cob, zero_sub, neg_mem_iff] at this
    have (s : List I) (hs : s.length = i + 1) := row s (List.ne_nil_of_length_pos (by omega)) j (fun t => κ • c s t - cob (b · t) s)
      (fun t ht => sub_mem (kS (cS _ _ hs ht)) (cob_mem fun u h e => hS h (List.Subset.refl _) ((hb u (by omega)).1 t (by omega))))
      fun t ht => by
        have : cob (fun s => κ • e t s - cob (a · t) s - cob (b s) t) s ∈ N s t :=
          cob_mem fun u h e => hN h (List.Subset.refl _) ((hb u (by omega)).2 t ht)
        convert add_mem (kN (eN t ht s hs)) this using 1
        simp only [cob_sub, cob_smul, cob_cob, cob_comm b s t]; module
    simp only [one_smul] at this
    choose! b' hb' using this
    exact ⟨b, b', fun s t hs ht => (hb s (by omega)).1 t (by omega), hb'⟩
  intro c cS cN
  obtain ⟨a, b, ha, hb⟩ := key r 0 rfl (fun s _ => c s) (fun s t hs _ => hS (List.Subset.refl _) t.nil_subset (cS s hs))
    fun s t hs _ => cob_mem fun _ _ _ => hN (List.Subset.refl _) t.nil_subset (cN s hs)
  exact ⟨(a · []), fun s hs => ha s [] hs rfl, fun s hs => by simpa using (hb s hs).2 [] rfl⟩

variable {l l' : List (Ch v D L)}

def deg (l : List (Ch v D L)) : Matrix J J ℂ := (l.map (·.H)).sum

def eqn (l : List (Ch v D L)) (z : J → ℂ) : ℂ := (l.map (·.f z)).prod

@[simp] theorem deg_cons {c} : deg (c :: l) = c.H + deg l := rfl
@[simp] theorem eqn_cons {c} : eqn (c :: l) = c.f * eqn l := rfl
@[simp] theorem deg_append : deg (l ++ l') = deg l + deg l' := by simp [deg]
@[simp] theorem eqn_append : eqn (l ++ l') = eqn l * eqn l' := by ext; simp [eqn]

theorem eqn_ne : eqn l z ≠ 0 ↔ ∀ c ∈ l, c.f z ≠ 0 := by simp [eqn]

theorem eqn_anti (h : l ⊆ l') (n : eqn l' z ≠ 0) : eqn l z ≠ 0 := eqn_ne.2 fun c m => eqn_ne.1 n c (h m)

theorem eqn_mem : ∀ l : List (Ch v D L), eqn l ∈ IntegralThetaSubgroup v D L (deg l) 1
  | [] => in_one
  | c :: l => in_mul c.mem (eqn_mem l) rfl

theorem deg_pol : ∀ {l : List (Ch v D L)}, l ≠ [] → IsPol L (deg l)
  | [c], _ => by simpa [deg] using c.pol
  | c :: _ :: _, _ => c.pol.add (deg_pol (List.cons_ne_nil _ _))

@[simps] def productChart (h : l ≠ []) : Ch v D L := ⟨deg l, eqn l, deg_pol h, eqn_mem l⟩

def Sec (y : AddChar L ℂ) (l : List (Ch v D L)) : AddSubgroup ((J → ℂ) → ℂ) where
  carrier := {G | (l = [] → G = 0) ∧ ∃ t ⊆ l, ∃ f ∈ IntegralThetaSubgroup v D L (deg t) y, ∀ z, eqn l z ≠ 0 → G z = f z / eqn t z}
  zero_mem' := ⟨fun _ => rfl, [], l.nil_subset, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨n, t, s, f, h, e⟩ ⟨n', t', s', f', h', e'⟩ => ⟨fun h => by simp [n h, n' h], t ++ t', by simp [s, s'], _,
    add_mem (in_mul (eqn_mem t') h (by simp [add_comm])) (in_mul (eqn_mem t) h' (by simp)), fun z hz => by
      simp [e z hz, e' z hz, div_add_div _ _ (eqn_anti s hz) (eqn_anti s' hz), mul_comm]⟩
  neg_mem' := fun ⟨n, t, s, f, h, e⟩ => ⟨by simpa, t, s, _, neg_mem h, fun z hz => by simp [e z hz, neg_div]⟩

def NullFunctions (l : List (Ch v D L)) : AddSubgroup ((J → ℂ) → ℂ) where
  carrier := {G | ∀ z, eqn l z ≠ 0 → G z = 0}
  zero_mem' := by simp
  add_mem' h h' z n := by simp [h z n, h' z n]
  neg_mem' := by simp

theorem sec_mono (h : l ⊆ l') : Sec y l ≤ Sec y l' := fun _ ⟨n, t, s, f, m, e⟩ =>
  ⟨fun e => n (List.subset_nil.1 (e ▸ h)), t, List.Subset.trans s h, f, m, fun z hz => e z (eqn_anti h hz)⟩

theorem sec_smul {a : ℂ} (ha : v a ≤ 1) : G ∈ Sec y l → a • G ∈ Sec y l := fun ⟨n, t, s, f, m, e⟩ =>
  ⟨fun e => by simp [n e], t, s, _, in_smul ha m, fun z hz => by simp [e z hz, mul_div_assoc]⟩

theorem mem_sec (hl : l ≠ []) (m : ℕ) (hf : f ∈ IntegralThetaSubgroup v D L (m • deg l) y) (e : ∀ z, eqn l z ≠ 0 → G z = f z / eqn l z ^ m) :
    G ∈ Sec y l :=
  ⟨(absurd · hl), (List.replicate m l).flatten, fun c => by simp +contextual, f, in_cast hf (by simp [deg]),
    fun z hz => (e z hz).trans (by simp [eqn])⟩

theorem sec_pow (h : G ∈ Sec y l) : ∀ᶠ m in Filter.atTop, eqn l ^ m * G ∈ IntegralThetaSubgroup v D L (m • deg l) y := by
  obtain ⟨-, t, s, f, hf, e⟩ := h
  obtain ⟨q, hq, e'⟩ : ∃ q ∈ IntegralThetaSubgroup v D L (t.length • deg l - deg t) 1, eqn l ^ t.length = q * eqn t := by
    clear hf e
    induction t with
    | nil => exact ⟨1, in_cast in_one (by simp [deg]), by ext; simp [eqn]⟩
    | cons c t ih =>
      obtain ⟨q, hq, e⟩ := ih (List.cons_subset.1 s).2
      obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.cons_subset.1 s).1
      exact ⟨_, in_mul hq (eqn_mem (a ++ b)) (by simp only [deg_append, deg_cons, List.length_cons]; module), by
        rw [List.length_cons, pow_succ, e]; simp only [eqn_append, eqn_cons]; ring⟩
  filter_upwards [Filter.eventually_gt_atTop t.length] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  convert in_mul (H'' := (t.length + k + 1) • deg l) (in_pow (eqn_mem l) (k + 1)) (in_mul hq hf rfl) (by module) using 1
  ext z
  by_cases hz : eqn l z = 0
  · simp [hz]
  have := eqn_anti s hz
  rw [add_assoc, pow_add, e']; simp only [Pi.mul_apply, e z hz]; field_simp

theorem exists_pow [Finite I] {l : List I → List (Ch v D L)} {c : List I → (J → ℂ) → ℂ} {r : ℕ}
    (h : ∀ s, s.length = r → c s ∈ Sec y (l s)) :
    ∃ m ≠ 0, ∀ s, s.length = r → eqn (l s) ^ m * c s ∈ IntegralThetaSubgroup v D L (m • deg (l s)) y :=
  ((Filter.eventually_ne_atTop 0).and ((List.finite_length_eq I r).eventually_all.2 fun s hs => sec_pow (h s hs))).exists

def Local (y : AddChar L ℂ) (d : I → Ch v D L) : Prop :=
  ∀ l ≠ [], ∀ r, Kills 1 (fun s => Sec y (s.map d ++ l)) (fun s => NullFunctions (s.map d ++ l)) r

theorem Good.local (h : Good v D L) [Fintype I] {d : I → Ch v D L} (hd : Covers v D fun i => (d i).f) : Local y d := by
  intro l hl r c cS cN
  obtain ⟨m, hm, hc⟩ := exists_pow cS
  obtain ⟨k, g, hg, e⟩ := h.null (fun i => (d i).pow hm) (hd.pow m) (productChart hl)
  simp only [Ch.pow, productChart_H, productChart_f, Pi.pow_apply] at hg e
  refine ⟨fun s z => ∑ i, g i z * (d i).f z ^ m / eqn l z ^ k * c (i :: s) z, fun s hs => ?_, fun s hs z hz => ?_⟩
  · dsimp only; rw [← Finset.sum_fn]
    refine sum_mem fun i _ => mem_sec (by simp [hl]) (m + k)
      (in_mul (in_mul (in_pow (eqn_mem (s.map d)) k) (hg i) rfl) (hc (i :: s) hs) ?_) fun z hz => ?_
    · simp only [deg_append, List.map_cons, deg_cons]; module
    · simp only [eqn_append, List.map_cons, eqn_cons, Pi.mul_apply, Pi.pow_apply] at hz ⊢
      rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ (right_ne_zero_of_mul hz)) (pow_ne_zero _ hz)]; ring
  · have n := eqn_anti (List.subset_append_right _ l) hz
    rw [one_smul, Pi.sub_apply, sub_eq_zero, cob_apply, cob_sum]
    calc _ = ∑ i, g i z * (d i).f z ^ m / eqn l z ^ k * c s z := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← e, div_self (pow_ne_zero _ n), one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
        by_cases hi : (d i).f z = 0
        · simp [hi, hm]
        have := cN (i :: s) (by simp [hs]) z (mul_ne_zero hi hz)
        rw [cob_apply, cob_cons, sub_eq_zero] at this
        rw [cob_mul, this]

def Killed (κ : ℂ) (y : AddChar L ℂ) (d : I → Ch v D L) : Prop :=
  ∀ r, Kills κ (fun s => Sec y (s.map d)) (fun s => NullFunctions (s.map d)) r

theorem nullFunctions_mono (h : l ⊆ l') : NullFunctions l ≤ NullFunctions l' := fun _ e z n => e z (eqn_anti h n)

theorem Killed.compare {κ : ℂ} (hκ : v κ ≤ 1) {d : I → Ch v D L} {d' : I' → Ch v D L} (h : Killed κ y d') (h' : Local y d')
    (col : ∀ t : List I', t ≠ [] → ∀ r, Kills 1 (fun s => Sec y (s.map d ++ t.map d')) (fun s => NullFunctions (s.map d ++ t.map d')) r) :
    Killed κ y d := fun r => by
  have sub {s s' : List I} {t t' : List I'} (a : s ⊆ s') (b : t ⊆ t') : t.map d' ++ s.map d ⊆ t'.map d' ++ s'.map d :=
    fun c m => List.mem_append.2 ((List.mem_append.1 m).imp (List.map_subset _ b ·) (List.map_subset _ a ·))
  refine kills_of_double (S := fun s t => Sec y (t.map d' ++ s.map d)) (N := fun s t => NullFunctions (t.map d' ++ s.map d))
    (fun a b => sec_mono (sub a b)) (fun a b => nullFunctions_mono (sub a b)) (sec_smul hκ) (fun e z n => by simp [e z n])
    (by simpa using h r) (fun s hs => h' _ (by simpa)) fun t ht i => ?_
  convert col t ht i using 2
  · exact (sec_mono (by simp)).antisymm (sec_mono (by simp))
  · exact (nullFunctions_mono (by simp)).antisymm (nullFunctions_mono (by simp))

theorem Killed.any {κ : ℂ} (hκ : v κ ≤ 1) (good : Good v D L) [Fintype I'] {d' : I' → Ch v D L} (h : Killed κ y d')
    (h' : Covers v D fun i => (d' i).f) {d : I → Ch v D L} {u : Finset I} (hd : Covers v D fun i : u => (d i).f) : Killed κ y d := by
  refine (h.compare hκ (good.local h') fun t ht => good.local hd _ (by simpa)).compare hκ (good.local hd) fun t ht r c cS cN => ?_
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil t ht
  have sub (s : List I) : (i.1 :: s).map d ++ t.map (d ·.1) ⊆ s.map d ++ t.map (d ·.1) :=
    List.cons_subset.2 ⟨List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩), List.Subset.refl _⟩
  exact ⟨fun s => c (i.1 :: s), fun s hs => sec_mono (sub s) (cS _ hs), fun s hs => by
    rw [one_smul]; exact nullFunctions_mono (sub s) (cN (i.1 :: s) (by simp [hs]))⟩

end ArtinSoluble.Z.K.CechAcyclicity
