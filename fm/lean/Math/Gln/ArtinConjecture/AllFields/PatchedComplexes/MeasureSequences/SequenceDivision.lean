import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences.SequenceDivision
open IsLocalRing Function
variable {A P R C ι : Type} [CommRing A] [CommRing P] [Algebra A P] [CommRing R] [CommRing C]

theorem artin [IsLocalRing R] [IsNoetherianRing R] {J : Ideal R} {k : ℕ} (le : maximalIdeal R ^ k ≤ J) : IsArtinianRing (R ⧸ J) := by
  refine isArtinianRing_iff_krullDimLE_zero.2 (.mk₀ fun I h => ?_)
  have : (I.comap (Ideal.Quotient.mk J)).IsPrime := inferInstance
  have e := (maximalIdeal.isMaximal R).eq_of_le this.ne_top (this.le_of_pow_le (le.trans (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))))
  have := Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (maximalIdeal.isMaximal R)
  rw [e, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  exact this.resolve_left h.ne_top

theorem of_eq {I : Ideal R} {a b : R} (h : a ∈ I) (e : a = b := by
    (try simp only [map_add, map_sub, map_smul, Pi.mul_apply]); (try simp only [Algebra.smul_def, map_mul]); (try ring)) : b ∈ I := e ▸ h

variable (P) in
abbrev up (I : Ideal A) : Ideal P := I.map (algebraMap A P)

section
variable {I J : Ideal A} {f θ M : P} {c c' d d' : A}

@[elab_as_elim] theorem up_ind {Q : P → Prop} (m : f ∈ up P I) (s : ∀ a ∈ I, ∀ g : P, Q (a • g)) (add : ∀ f g, Q f → Q g → Q (f + g)) : Q f :=
  Submodule.smul_induction_on ((Ideal.smul_top_eq_map I).ge m) (fun a m g _ => s a m g) add

theorem smul_up (m : c ∈ I) (f : P) : c • f ∈ up P I := by rw [Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ m)
theorem mul_up (a : f ∈ up P I) (b : M ∈ up P J) : f * M ∈ up P (I * J) := (Ideal.map_mul ..).ge (Ideal.mul_mem_mul a b)
theorem sm (c : A) (m : f ∈ up P I) : c • f ∈ up P I := Submodule.smul_of_tower_mem _ c m

theorem form_up (Λ : P →ₗ[A] A) (m : f ∈ up P I) : Λ f ∈ I :=
  up_ind m (fun a m g => by rw [map_smul]; exact I.mul_mem_right _ m) fun _ _ a b => by rw [map_add]; exact add_mem a b

structure IsDivisionWithRemainder (β : (ι → A) →ₗ[A] P) (θ : P) (I : Ideal A) (d : A) : Prop where
  ex : ∀ f : P, ∃ a h, d • f - β a - h * θ ∈ up P I
  un : ∀ {K L} a h, I * L ≤ K → h ∈ up P L → β a + h * θ ∈ up P K → (∀ i, d * a i ∈ K) ∧ d • h ∈ up P K

variable {β : (ι → A) →ₗ[A] P}

theorem IsDivisionWithRemainder.of_bij (b : Bijective fun z : (ι → A) × P => β z.1 + z.2 * θ) : IsDivisionWithRemainder β θ ⊥ 1 := by
  refine ⟨b.2.forall.2 fun z => ⟨z.1, z.2, by simp⟩, fun {K _} a h _ _ m => ?_⟩
  obtain ⟨E, e⟩ : ∃ E : P →ₗ[A] (ι → A) × P, E (β a + h * θ) = (a, h) :=
    let E := LinearEquiv.ofBijective (β.coprod (LinearMap.mulRight A θ)) b
    ⟨E.symm, E.symm_apply_apply (a, h)⟩
  generalize β a + h * θ = f at e m
  have : (E f).2 ∈ up P K := up_ind m (fun a m g => by rw [map_smul]; exact smul_up m _) fun _ _ a b => by rw [map_add]; exact add_mem a b
  exact ⟨fun i => by simpa [e] using form_up (LinearMap.proj i ∘ₗ .fst .. ∘ₗ E) m, by simpa [e] using this⟩

theorem IsDivisionWithRemainder.mul (s : IsDivisionWithRemainder β θ I d) (t : IsDivisionWithRemainder β θ J d') : IsDivisionWithRemainder β θ (I * J) (d * d') := by
  refine ⟨fun f => ?_, fun {K L} a h le l m => ?_⟩
  · have {g : P} (m : g ∈ up P J) : ∃ a h, d • g - β a - h * θ ∈ up P (I * J) := by
      refine up_ind m (fun c m g => ?_) fun _ _ ⟨a, h, m⟩ ⟨b, k, n⟩ => ⟨a + b, h + k, of_eq (add_mem m n) (by rw [map_add, smul_add]; ring)⟩
      obtain ⟨a, h, k⟩ := s.ex g
      exact ⟨c • a, c • h, of_eq (mul_up k (smul_up m 1))⟩
    obtain ⟨a, h, m⟩ := t.ex f
    obtain ⟨b, k, m⟩ := this m
    exact ⟨d • a + b, d • h + k, of_eq m⟩
  · simpa only [mul_smul, mul_assoc, Pi.smul_apply, smul_eq_mul] using s.un (K := K) (d' • a) (d' • h)
      (by rw [Ideal.mul_sup, ← mul_assoc]; exact sup_le (Ideal.mul_le_inf.trans inf_le_right) le)
      (t.un (K := K ⊔ J * L) a h le_sup_right l (Ideal.map_mono le_sup_left m)).2 (of_eq (sm d' m))

theorem IsDivisionWithRemainder.pow (s : IsDivisionWithRemainder β θ I d) : ∀ k : ℕ, IsDivisionWithRemainder β θ (I ^ (k + 1)) (d ^ (k + 1))
  | 0 => by simpa
  | k + 1 => by rw [pow_succ I, pow_succ d]; exact (s.pow k).mul s

theorem IsDivisionWithRemainder.near (s : IsDivisionWithRemainder β θ I d) (e : c' • M - c • θ ∈ up P J) : IsDivisionWithRemainder β M (I ⊔ J) (d * c * c') := by
  refine ⟨fun f => ?_, fun {K L} a h le l m => ?_⟩
  · obtain ⟨a, h, m⟩ := s.ex (c' • f)
    exact ⟨c • a, c' • h, of_eq (sub_mem (Ideal.map_mono le_sup_left (sm c m)) (Ideal.map_mono le_sup_right (Ideal.mul_mem_left _ h e)))⟩
  · rw [Ideal.sup_mul, sup_le_iff] at le
    obtain ⟨x, y⟩ := s.un (c' • a) (c • h) le.1 (sm c l) (of_eq (sub_mem (sm c' m) (Ideal.map_mono le.2 (mul_up e l))))
    exact ⟨fun i => of_eq (K.mul_mem_left c (x i)) (by rw [Pi.smul_apply, smul_eq_mul]; ring), of_eq (sm c' y)⟩
end

variable (β : (ι → A) →ₗ[A] P) (x : (ℕ → A) →+* R) (K : Ideal R) (M X : ℕ → P)

def MapsIdealSequenceInto (I : ℕ → Ideal A) : Prop := ∀ a : ℕ → A, (∀ n, a n ∈ I n) → x a ∈ K
def Tame : Prop := ∀ ⦃K L : Ideal R⦄ ⦃s : ℕ → Set A⦄ ⦃J⦄, (∀ n, 0 ∈ s n) → (∀ a : ℕ → A, (∀ n, a n ∈ s n) → x a ∈ K) → MapsIdealSequenceInto x L J →
  MapsIdealSequenceInto x (K * L) fun n => Ideal.span (s n) * J n
def IsNullSequence : Prop := ∃ I, MapsIdealSequenceInto x K I ∧ ∀ n, M n ∈ up P (I n)
def Dvd : Prop := ∃ I, MapsIdealSequenceInto x K I ∧ ∀ n, ∃ h, X n - h * M n ∈ up P (I n)
def IsPreparedSequence : Prop := ∃ I d, MapsIdealSequenceInto x K I ∧ IsUnit (x d) ∧ ∀ n, IsDivisionWithRemainder β (M n) (I n) (d n)
def Rem (f : P) (i : ι) (r : R) : Prop := ∃ (d : _) (a : ℕ → ι → A), IsUnit (x d) ∧ x d * r = x (a · i) ∧ Dvd x K M fun n => d n • f - β (a n)

variable {β x K M X} {L : Ideal R} {I J : ℕ → Ideal A} {N : ℕ → P} {c c' : ℕ → A} {f : P} {i : ι} {r r' : R}

theorem MapsIdealSequenceInto.mono (h : MapsIdealSequenceInto x K I) (le : K ≤ L) : MapsIdealSequenceInto x L I := fun a m => le (h a m)

theorem MapsIdealSequenceInto.sup (h : MapsIdealSequenceInto x K I) (k : MapsIdealSequenceInto x K J) : MapsIdealSequenceInto x K (I ⊔ J) := fun a m => by
  choose b u c v e using fun n => Submodule.mem_sup.1 (m n)
  rw [← show b + c = a from funext e, map_add]; exact add_mem (h b u) (k c v)

theorem in_const [IsNoetherianRing A] : MapsIdealSequenceInto x K fun _ => K.comap (x.comp (Pi.constRingHom ℕ A)) := fun a m => by
  obtain ⟨r, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (K.comap (x.comp (Pi.constRingHom ℕ A))))
  choose c h using fun n => Ideal.mem_span_range_iff_exists_fun.1 (e.ge (m n))
  rw [show a = ∑ i, (c · i) * fun _ => g i by ext; simp [h], map_sum]
  exact sum_mem fun i _ => by rw [map_mul]; exact K.mul_mem_left _ (e.le (Submodule.subset_span ⟨i, rfl⟩))

theorem bounded [IsArtinianRing C] (φ : A →+* C) : ∃ r, ∀ I : Set A, 0 ∈ I → ∃ c : Fin r → A, (∀ i, c i ∈ I) ∧ (Ideal.span I).map φ ≤ (Ideal.span (.range c)).map φ := by
  have (I : Set A) (z : 0 ∈ I) (r : ℕ) : ∃ c : Fin r → A, (∀ i, c i ∈ I) ∧ (Order.height ((Ideal.span (.range c)).map φ) < r → (Ideal.span I).map φ ≤ (Ideal.span (.range c)).map φ) := by
    induction r with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨c, m, h⟩ := ih
      have le (a : A) : (Ideal.span (.range c)).map φ ≤ (Ideal.span (.range (Fin.cons a c : _ → A))).map φ := Ideal.map_mono (Ideal.span_mono (by simp))
      by_cases k : (Ideal.span I).map φ ≤ (Ideal.span (.range c)).map φ
      · exact ⟨Fin.cons 0 c, Fin.cases z m, fun _ => k.trans (le 0)⟩
      obtain ⟨a, ha, n⟩ := Set.not_subset.1 (mt Ideal.span_le.2 (mt Ideal.map_le_iff_le_comap.2 k))
      refine ⟨Fin.cons a c, Fin.cases ha m, fun l => (l.not_ge ?_).elim⟩
      exact (add_le_add (not_lt.1 (mt h k)) (le_refl 1)).trans
        (Order.height_add_one_le ((le a).lt_of_not_ge fun l => n (l (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)))))
  obtain ⟨r, h⟩ := ENat.exists_nat_gt (Module.length_ne_top (R := C) (M := C))
  rw [Module.length_eq_height] at h
  exact ⟨r, fun I z => (this I z r).imp fun _ k => ⟨k.1, k.2 ((Order.height_mono le_top).trans_lt h)⟩⟩

theorem tame [IsNoetherianRing A] [IsLocalRing R] [IsNoetherianRing R] {𝔷} (e : 𝔷 = (maximalIdeal R).comap (x.comp (Pi.constRingHom ℕ A))) (mv : OperatorCalculus.IsMove 𝔷 x)
    (krull : ∀ (K : Ideal R) r, (∀ k : ℕ, r ∈ K ⊔ maximalIdeal R ^ k) → r ∈ K) : Tame x := by
  refine fun K L I J zero hI hJ a m => krull _ _ fun k => ?_
  have : 𝔷.IsPrime := e ▸ inferInstance
  have := artin (J := up (Localization.AtPrime 𝔷) (𝔷 ^ k)) (k := k) (by rw [up, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal])
  obtain ⟨r, h⟩ := bounded ((Ideal.Quotient.mk (up (Localization.AtPrime 𝔷) (𝔷 ^ k))).comp (algebraMap A _))
  choose c hc le using fun n => h (I n) (zero n)
  have (n : ℕ) : ∃ d ∉ 𝔷, ∃ b : Fin r → A, (∀ i, b i ∈ J n) ∧ d * a n - ∑ i, b i * c n i ∈ 𝔷 ^ k := by
    have := Ideal.mul_mono_left (le n) ((Ideal.map_mul _ (.span (I n)) (J n)).le (Ideal.mem_map_of_mem _ (m n)))
    rw [← Ideal.map_mul, ← Ideal.map_map, RingHom.comp_apply, Ideal.mem_quotient_iff_mem_sup, ← Ideal.map_sup, mul_comm,
      IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔷.primeCompl] at this
    obtain ⟨d, u, m⟩ := this
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (J n) (c n) y).1 hy
    exact ⟨d, u, b, hb, by simpa [← e, Finsupp.sum_fintype]⟩
  choose d u b hb z using this
  rw [← Ideal.unit_mul_mem_iff_mem _ (mv.unit d u), ← map_mul,
    show d * a = ∑ i, (b · i) * (c · i) + fun n => d n * a n - ∑ i, b n i * c n i by ext; simp, map_add, map_sum]
  exact Submodule.add_mem_sup (sum_mem fun i _ => by rw [map_mul]; exact Ideal.mul_mem_mul_rev (hI _ (hc · i)) (hJ _ (hb · i)))
    (in_const _ fun n => Ideal.le_comap_pow _ k (e ▸ z n))

theorem Tame.map (t : Tame x) (g : R →+* C) : Tame (g.comp x) := fun K L _ _ z h k a m => Ideal.le_comap_mul g (t (K := K.comap g) (L := L.comap g) z h k a m)

theorem Tame.span (t : Tame x) {s : ℕ → Set A} (z : ∀ n, 0 ∈ s n) (h : ∀ a : ℕ → A, (∀ n, a n ∈ s n) → x a ∈ K) : MapsIdealSequenceInto x K fun n => .span (s n) := by
  simpa using t (L := ⊤) (J := ⊤) z h fun _ _ => trivial

theorem Tame.pow (t : Tame x) (h : MapsIdealSequenceInto x K I) : ∀ k : ℕ, MapsIdealSequenceInto x (K ^ k) (I ^ k)
  | 0 => by simp [MapsIdealSequenceInto]
  | k + 1 => by simpa only [pow_succ, Ideal.span_eq, Pi.mul_def] using t (s := fun n => ((I ^ k) n : Ideal A)) (fun _ => Ideal.zero_mem _) (t.pow h k) h

theorem IsPreparedSequence.const (h : IsDivisionWithRemainder β f ⊥ 1) : IsPreparedSequence β x K fun _ => f := ⟨⊥, 1, fun a z => by simp [show a = 0 from funext z], by simp, fun _ => h⟩

theorem IsPreparedSequence.near (u : IsUnit (x c)) (v : IsUnit (x c')) : IsPreparedSequence β x K N → IsNullSequence x K (fun n => c' n • M n - c n • N n) → IsPreparedSequence β x K M :=
  fun ⟨_, d, h, w, s⟩ ⟨_, k, e⟩ => ⟨_, d * c * c', h.sup k, by simp [u, v, w], fun n => (s n).near (e n)⟩

theorem IsPreparedSequence.pow (t : Tame x) {k : ℕ} (le : K ^ k ≤ L) : IsPreparedSequence β x K M → IsPreparedSequence β x L M := fun ⟨_, d, h, u, s⟩ =>
  ⟨_, d ^ (k + 1), (t.pow h (k + 1)).mono ((Ideal.pow_le_pow_right k.le_succ).trans le), by rw [map_pow]; exact u.pow _, fun n => (s n).pow k⟩

theorem IsPreparedSequence.move [IsNoetherianRing A] [IsLocalRing R] [IsNoetherianRing R] (mv : OperatorCalculus.IsMove ((maximalIdeal R).comap (x.comp (Pi.constRingHom ℕ A))) x)
    (t : Tame x) (g : R →+* C) (L) : IsPreparedSequence β x (maximalIdeal R) M → IsPreparedSequence β (g.comp x) L M := by
  classical
  refine fun ⟨I, d, h, u, s⟩ => ⟨fun n => I n ^ (n + 1), fun n => d n ^ (n + 1), fun a m => ?_, .map g ?_, fun n => (s n).pow n⟩
  · suffices x a = 0 by simp [this]
    refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top).le (Ideal.mem_iInf.2 fun k => ?_)
    have := mv.zero (a - fun n => if k ≤ n then a n else 0) fun _ => (Filter.eventually_ge_atTop k).mono (by simp +contextual)
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    exact t.pow h k _ fun n => by split_ifs; exacts [Ideal.pow_le_pow_right (by omega) (m n), zero_mem _]
  have k := in_const (x := x) (K := maximalIdeal R)
  have pr : ((maximalIdeal R).comap (x.comp (Pi.constRingHom ℕ A))).IsPrime := inferInstance
  generalize (maximalIdeal R).comap (x.comp (Pi.constRingHom ℕ A)) = 𝔷 at mv k pr
  let e (n : ℕ) : A := if d n ∈ 𝔷 then 1 - d n ^ (n + 1) else 0
  have m := k (d * e) fun n => by by_cases h : d n ∈ 𝔷; exacts [𝔷.mul_mem_right _ h, by simp [e, h]]
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ u] at m
  have := mv.unit (e + fun n => d n ^ (n + 1)) fun n => by
    by_cases h : d n ∈ 𝔷 <;> simp [e, h, pr.pow_mem_iff_mem, pr.one_notMem]
  rw [map_add] at this
  exact (isUnit_or_isUnit_of_isUnit_add this).resolve_left m

theorem Dvd.near : Dvd x K M X → IsNullSequence x K (fun n => c' n • M n - c n • N n) → Dvd x K N fun n => c' n • X n :=
  fun ⟨_, a, s⟩ ⟨_, b, e⟩ => ⟨_, a.sup b, fun n => let ⟨h, m⟩ := s n
    ⟨c n • h, of_eq (add_mem (Ideal.map_mono le_sup_left (sm (c' n) m)) (Ideal.map_mono le_sup_right (Ideal.mul_mem_left _ h (e n))))⟩⟩

theorem Rem.near (u : IsUnit (x c')) (e : IsNullSequence x K fun n => c' n • M n - c n • N n) : Rem β x K M f i r → Rem β x K N f i r := fun ⟨d, a, v, h, s⟩ =>
  ⟨c' * d, fun n => c' n • a n, by simp [u, v], by rw [map_mul, mul_assoc, h, ← map_mul]; rfl, by simpa only [Pi.mul_apply, mul_smul, map_smul, smul_sub] using s.near e⟩

theorem Rem.mono (le : K ≤ L) : Rem β x K M f i r → Rem β x L M f i r := fun ⟨d, a, u, e, I, h, s⟩ => ⟨d, a, u, e, I, h.mono le, s⟩

theorem IsPreparedSequence.ex (f i) : IsPreparedSequence β x K M → ∃ r, Rem β x K M f i r := fun ⟨I, d, h, u, s⟩ => by
  choose a m using fun n => (s n).ex f
  exact (u.dvd (a := x (a · i))).imp fun r e => ⟨d, a, u, e.symm, I, h, m⟩

theorem IsPreparedSequence.un : IsPreparedSequence β x K M → Rem β x K M f i r → Rem β x K M f i r' → r - r' ∈ K := by
  intro ⟨I, c, h, u, s⟩ ⟨d, a, v, e, J, k, t⟩ ⟨d', a', v', e', J', k', t'⟩
  refine (K.unit_mul_mem_iff_mem (u.mul (v.mul v'))).1 (of_eq (h.sup (k.sup k') (c * (d' * (a · i) - d * (a' · i))) fun n => ?_)
    (by simp only [map_mul, map_sub, ← e, ← e']; ring))
  obtain ⟨g, m⟩ := t n
  obtain ⟨g', m'⟩ := t' n
  exact ((s n).un (K := I n ⊔ (J n ⊔ J' n)) (L := ⊤) (d' n • a n - d n • a' n) (d' n • g - d n • g') (by simp) (by simp [Ideal.map_top])
    (Ideal.map_mono le_sup_right (of_eq (sub_mem (Ideal.map_mono le_sup_right (sm (d n) m')) (Ideal.map_mono le_sup_left (sm (d' n) m)))))).1 i

theorem Dvd.form [IsNoetherianRing A] (Λ : P →ₗ[A] A) (z : ∀ n h, x (fun _ => Λ (h * M n)) ∈ K) : Dvd x K M X → x (fun n => Λ (X n)) ∈ K :=
  fun ⟨_, a, s⟩ => a.sup in_const _ fun n => let ⟨h, m⟩ := s n; Submodule.mem_sup.2 ⟨_, form_up Λ m, Λ (h * M n), z n h, by simp⟩

variable {τ : A →+* A} (inv : ∀ a, τ (τ a) = a)
include inv

theorem Rem.conj {ρ : R →+* R} (hρ : ∀ a, ρ (x a) = x (τ ∘ a)) (le : K ≤ L.comap ρ) (T : P →+* P) (hT : ∀ (a : A) (g : P), T (a • g) = τ a • T g) (hf : T f = f)
    (hβ : ∀ a, T (β a) = β (τ ∘ a)) : Rem β x K M f i r → Rem β x L (fun n => T (M n)) f i (ρ r) := by
  refine fun ⟨d, a, u, e, I, h, s⟩ => ⟨τ ∘ d, (τ ∘ a ·), hρ d ▸ u.map ρ, by rw [← hρ, ← map_mul, e, hρ]; rfl, fun n => (I n).comap τ,
    fun b m => by simpa [hρ, comp_def, inv] using le (h (τ ∘ b) m), fun n => ?_⟩
  have {g} (m : g ∈ up P (I n)) : T g ∈ up P ((I n).comap τ) :=
    up_ind m (fun a m g => by rw [hT]; exact smul_up (by simpa [inv]) _) fun _ _ a b => by rw [map_add]; exact add_mem a b
  obtain ⟨g, m⟩ := s n
  exact ⟨T g, by simpa only [map_sub, map_mul, hT, hf, hβ, comp_apply] using this m⟩

end ArtinAllFields.CyclicPatchedModules.MeasureSequences.SequenceDivision
