import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.TameSchwartzDefs
open Function
namespace ArtinSoluble.L.Op
variable {p m c c' : ℕ} {k V V' A B : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup A] [AddCommGroup B] {𝔠 𝔠' : Cut p} {𝒰 𝒰' : Set (Submodule k V)} {U U' : Submodule k V} {φ ψ : V → A}

namespace Tm
variable {L P Q H H' : AddSubgroup V} {v : V}

def Full (Q : AddSubgroup V) : Prop := ∀ x, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Q

theorem mem_of_dvd {a b : ℕ} (h : a • v ∈ Q) : a ∣ b → b • v ∈ Q := by rintro ⟨e, rfl⟩; rw [mul_nsmul]; exact nsmul_mem h e

theorem Full.mono (h : Full P) (le : P ≤ Q) : Full Q := fun x => (h x).imp fun _ k => ⟨k.1, le k.2⟩
theorem Full.comap (h : Full P) (f : V' →+ V) : Full (P.comap f) := fun x => by simpa using h (f x)
theorem Full.inf (h : Full P) (h' : Full Q) : Full (P ⊓ Q) := fun x =>
  let ⟨a, a0, ha⟩ := h x; let ⟨b, b0, hb⟩ := h' x
  ⟨a * b, mul_ne_zero a0 b0, mem_of_dvd ha (dvd_mul_right _ _), mem_of_dvd hb (dvd_mul_left _ _)⟩

theorem Full.all (h : Full P) {I : Type} [Fintype I] (v : I → V) : ∃ n : ℕ, n ≠ 0 ∧ ∀ i, n • v i ∈ P := by
  choose n h0 h using h
  exact ⟨∏ i, n (v i), Finset.prod_ne_zero_iff.2 fun _ _ => h0 _, fun i => mem_of_dvd (h _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩

theorem fg_iff : L.FG ↔ L.toIntSubmodule.FG := (Submodule.fg_iff_addSubgroup_fg L.toIntSubmodule).symm
theorem fg_map (h : L.FG) (f : V →+ V') : (L.map f).FG := fg_iff.2 ((fg_iff.1 h).map f.toIntLinearMap)
theorem lat_inf (h : IsLattice L) (k : Full Q) : IsLattice (L ⊓ Q) :=
  ⟨fg_iff.2 ((fg_iff.1 h.fg).of_le fun _ h => h.1), Full.inf h.full k⟩
theorem lat_sup (h : IsLattice L) (k : Q.FG) : IsLattice (L ⊔ Q) := ⟨h.fg.sup k, Full.mono h.full le_sup_left⟩
theorem lat_map (h : IsLattice L) (f : V →+ V') (hf : Surjective f) : IsLattice (L.map f) :=
  ⟨fg_map h.fg f, hf.forall.2 fun x => (h.full x).imp fun _ k => ⟨k.1, _, k.2, map_nsmul f _ _⟩⟩
theorem lat_comap (h : IsLattice L) (e : V' ≃+ V) : IsLattice (L.comap e.toAddMonoidHom) := by
  rw [AddSubgroup.comap_equiv_eq_map_symm']; exact lat_map h _ e.symm.surjective

theorem le_away : L ≤ away m L := fun _ h => ⟨0, by simpa⟩
theorem away_mono (le : P ≤ Q) : away m P ≤ away m Q := fun _ ⟨n, h⟩ => ⟨n, le h⟩
theorem away_dvd (d : c ∣ c') : away c P ≤ away c' P := fun _ ⟨n, h⟩ => ⟨n, mem_of_dvd h (pow_dvd_pow_of_dvd d n)⟩
theorem away_comap {f : V' →+ V} {x} : x ∈ away m (P.comap f) ↔ f x ∈ away m P := exists_congr fun _ => by simp
theorem away_map (f : V →+ V') {Q} (le : ∀ x ∈ P, f x ∈ Q) (h : v ∈ away m P) : f v ∈ away m Q := away_comap.1 (away_mono le h)

theorem mem_of_coprime {e : ℕ} (cop : c.Coprime e) (h : v ∈ away c P) (k : e • v ∈ P) : v ∈ P := by
  obtain ⟨n, h⟩ := h
  rw [← QuotientAddGroup.eq_zero_iff] at *
  exact (nsmul_eq_zero_iff_of_coprime (cop.pow_left n)).1 ⟨h, k⟩

theorem Full.split (h : Full Q) (c : ℕ) (v : V) : ∃ (z : ℤ) (e : ℕ), c.Coprime e ∧ z • v ∈ away c Q ∧ e • (v - z • v) ∈ Q := by
  obtain ⟨n, h0, h⟩ := h v
  obtain ⟨r, e, cop, d⟩ : ∃ r e, c.Coprime e ∧ n ∣ c ^ r * e := by
    clear h
    induction n using induction_on_primes with
    | zero => exact (h0 rfl).elim
    | one => exact ⟨0, 1, by simp⟩
    | prime_mul q n hq ih =>
      obtain ⟨r, e, cop, d⟩ := ih (right_ne_zero_of_mul h0)
      rcases Nat.coprime_or_dvd_of_prime hq c with k | k
      · exact ⟨r, q * e, k.symm.mul_right cop, by rw [mul_left_comm]; exact mul_dvd_mul_left q d⟩
      · exact ⟨r + 1, e, cop, by rw [pow_succ', mul_assoc]; exact mul_dvd_mul k d⟩
  obtain ⟨a, b, ab⟩ := (cop.pow_left r).isCoprime
  refine ⟨b * e, e, cop, ⟨r, ?_⟩, ?_⟩
  · convert zsmul_mem (mem_of_dvd h d) b using 1; module
  · rw [eq_sub_of_add_eq' ab]; convert zsmul_mem (mem_of_dvd h d) a using 1; module

theorem Full.move (h : Full Q) (hP : Full P) (hv : v ∈ away c P) : ∃ z : ℤ, z • v ∈ away c Q ∧ v - z • v ∈ P :=
  let ⟨z, _, cop, h1, h2⟩ := (h.inf hP).split c v
  ⟨z, away_mono inf_le_left h1, mem_of_coprime cop (sub_mem hv (zsmul_mem hv z)) h2.2⟩

def per {X : Type} (φ : V → X) : AddSubgroup V where
  carrier := {a | Periodic φ a}
  zero_mem' := periodic_with_period_zero φ
  add_mem' := Periodic.add_period
  neg_mem' := Periodic.neg

theorem per_eq {X : Type} {φ : V → X} {x y} (h : x - y ∈ per φ) : φ x = φ y := by simpa using h y
theorem per_add {X : Type} {φ : V → X} {y z} (h : y - z ∈ per φ) (x) : φ (x + y) = φ (x + z) := per_eq (by simpa)

theorem full_per (h : IsTame m φ) : Full (per φ) := let ⟨_, h, k⟩ := h.per; Full.mono h.full fun a h => k a (le_away h)

theorem finite_image {X : Type} {φ : V → X} (hL : IsLattice L) (hQ : Full Q) (h : away m Q ≤ per φ) : (φ '' away m L).Finite := by
  have := (AddGroup.fg_iff_addSubgroup_fg _).2 (fg_map hL.fg (QuotientAddGroup.mk' Q))
  have : Finite (L.map (QuotientAddGroup.mk' Q)) := AddCommGroup.finite_of_fg_torsion _ (by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨n, h0, h⟩ := hQ x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, h0.bot_lt, Subtype.ext ((QuotientAddGroup.eq_zero_iff _).2 h)⟩)
  refine (Set.finite_range fun x : L.map (QuotientAddGroup.mk' Q) => φ x.1.out).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, h1, h2⟩ := hQ.move hL.full hx
  exact ⟨⟨_, _, h2, rfl⟩, (per_eq (h (le_away (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _))))).trans
    (Periodic.sub_eq (h h1) x)⟩

variable (c H φ) in
def HasVanishingTranslateSum : Prop := ∃ (I : Type) (_ : Fintype I) (v : I → V) (r : ℕ), Fintype.card I ∣ c ^ r ∧ (∀ i, v i ∈ H) ∧ ∀ x, ∑ i, φ (x + v i) = 0

theorem HasVanishingTranslateSum.move (h : HasVanishingTranslateSum c φ H) (le : ∀ v ∈ H, ∃ w ∈ H', v - w ∈ per φ) : HasVanishingTranslateSum c φ H' := by
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := h
  choose w h4 h5 using fun i => le _ (h2 i)
  exact ⟨I, _, w, r, h1, h4, by simpa only [per_add (h5 _)] using h3⟩

theorem HasVanishingTranslateSum.mono (h : HasVanishingTranslateSum c φ H) (le : H ≤ H') : HasVanishingTranslateSum c φ H' := h.move fun v h => ⟨v, le h, by simp⟩

theorem HasVanishingTranslateSum.add (h : HasVanishingTranslateSum c φ H) (h' : HasVanishingTranslateSum c ψ H) : HasVanishingTranslateSum c (φ + ψ) H := by
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := h
  obtain ⟨J, _, w, s, h4, h5, h6⟩ := h'
  refine ⟨I × J, inferInstance, fun a => v a.1 + w a.2, r + s, by rw [Fintype.card_prod, pow_add]; exact mul_dvd_mul h1 h4,
    fun _ => add_mem (h2 _) (h5 _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_prod_type, ← add_assoc, h6]
  rw [Finset.sum_comm]
  simp [add_right_comm x (v _), h3]

theorem box_periodic {n N : ℕ} {u : Fin n → V} (i) (h : N • u i ∈ per φ) :
    Periodic (fun x => ∑ a : Fin n → Fin N, φ (x + ∑ i, (a i : ℕ) • u i)) (u i) := fun x => by
  cases n with
  | zero => exact i.elim0
  | succ n =>
  simp only [← (Fin.insertNthEquiv (fun _ => Fin N) i).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.sum_univ_succAbove _ i, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  generalize ∑ j : Fin n, (a j : ℕ) • u (i.succAbove j) = y
  have := Finset.sum_range_sub (fun j => φ (x + y + j • u i)) N
  rw [h (x + y), zero_smul, add_zero, sub_self, Finset.sum_range, Finset.sum_sub_distrib, sub_eq_zero] at this
  convert this using 3 <;> module

theorem kill_iff : Kill c U φ ↔ HasVanishingTranslateSum c φ (U.toAddSubgroup ⊓ away c (per φ)) := by
  constructor
  · rintro ⟨r, n, u, h1, h2⟩
    exact ⟨Fin n → Fin (c ^ r), inferInstance, fun a => ∑ i, (a i : ℕ) • u i, r * n, by simp [pow_mul],
      fun a => AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (by exact ⟨(h1 i).1, r, (h1 i).2⟩) _, h2⟩
  · rintro ⟨I, _, v, r₀, h1, h2, h3⟩
    obtain ⟨r, ⟨d, hd⟩, hr⟩ : ∃ r, Fintype.card I ∣ c ^ r ∧ ∀ i, c ^ r • v i ∈ per φ := by
      choose s hs using fun i => (h2 i).2
      exact ⟨r₀ ⊔ Finset.univ.sup s, h1.trans (pow_dvd_pow _ le_sup_left),
        fun i => mem_of_dvd (hs i) (pow_dvd_pow _ (le_sup_of_le_right (Finset.le_sup (Finset.mem_univ i))))⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
    refine ⟨r, n + 1, Fin.cons 0 (v ∘ e.symm), Fin.cases (by simp) fun i => ⟨(h2 _).1, hr _⟩, fun x => ?_⟩
    have h4 := Finset.sum_congr (s₁ := .univ) rfl fun i _ => box_periodic (u := v ∘ e.symm) (e i) (hr _) x
    beta_reduce at h4
    rw [Finset.sum_comm] at h4
    simp only [comp_apply, e.symm_apply_apply, add_right_comm x (v _), h3, Finset.sum_const, smul_zero, Finset.card_univ] at h4
    replace h4 := congrArg (d • ·) h4.symm
    simp only [← mul_nsmul, ← hd, smul_zero] at h4
    rw [← (Fin.consEquiv fun _ => Fin (c ^ r)).sum_comp, Fintype.sum_prod_type]
    simpa [Fin.sum_univ_succ] using h4

theorem kl_of_kill (h : Kill c U φ) (t : IsTame m φ) (hQ : Full Q) : HasVanishingTranslateSum c φ (U.toAddSubgroup ⊓ away c Q) :=
  (kill_iff.1 h).move fun v hv => let ⟨z, h1, h2⟩ := hQ.move (full_per t) hv.2; ⟨z • v, ⟨U.toAddSubgroup.zsmul_mem hv.1 z, h1⟩, h2⟩

theorem tame_add (h : IsTame m φ) (h' : IsTame m ψ) : IsTame m (φ + ψ) := by
  obtain ⟨⟨L, hL, s⟩, P, hP, q⟩ := h
  obtain ⟨⟨L', hL', s'⟩, P', hP', q'⟩ := h'
  refine ⟨⟨_, lat_sup hL hL'.fg, fun x h => ?_⟩, _, lat_inf hP hP'.full,
    fun a h => (q a (away_mono inf_le_left h)).add (q' a (away_mono inf_le_right h))⟩
  by_cases e : φ x = 0
  exacts [away_mono le_sup_right (s' x (by simpa [e] using h)), away_mono le_sup_left (s x e)]

theorem miss_add : Miss c U φ → Miss c U ψ → Miss c U (φ + ψ) := fun ⟨_, hL, h⟩ ⟨_, hL', h'⟩ =>
  ⟨_, lat_inf hL hL'.full, fun u hu a k => by simp [h u hu a (away_mono inf_le_left k), h' u hu a (away_mono inf_le_right k)]⟩

theorem kill_add (t : IsTame m φ) (t' : IsTame m ψ) (h : Kill c U φ) (h' : Kill c U ψ) : Kill c U (φ + ψ) :=
  have f := full_per (tame_add t t'); kill_iff.2 ((kl_of_kill h t f).add (kl_of_kill h' t' f))

theorem tame_map (h : IsTame m φ) (f : A →+ B) : IsTame m (f ∘ φ) :=
  ⟨h.supp.imp fun _ h => ⟨h.1, fun x k => h.2 x fun e => k (by simp [e])⟩, h.per.imp fun _ h => ⟨h.1, fun a k => (h.2 a k).comp f⟩⟩

theorem miss_map (f : A →+ B) : Miss c U φ → Miss c U (f ∘ φ) := fun ⟨L, hL, h⟩ => ⟨L, hL, fun u hu a k => by simp [h u hu a k]⟩

theorem kill_map (f : A →+ B) : Kill c U φ → Kill c U (f ∘ φ) := fun ⟨r, n, u, h, k⟩ =>
  ⟨r, n, u, fun i => ⟨(h i).1, (h i).2.comp f⟩, fun x => by simpa using congrArg f (k x)⟩

theorem tame_comp (e : V' ≃+ V) : IsTame m φ → IsTame m (φ ∘ e) := fun ⟨⟨_, hL, s⟩, _, hP, q⟩ =>
  ⟨⟨_, lat_comap hL e, fun _ h => away_comap.2 (s _ h)⟩, _, lat_comap hP e, fun a h x => by simpa using q _ (away_comap.1 h) (e x)⟩

theorem miss_comp (e : V' ≃ₗ[k] V) : Miss c U φ → Miss c (U.comap e.toLinearMap) (φ ∘ e) := fun ⟨_, hL, h⟩ =>
  ⟨_, lat_comap hL e.toAddEquiv, fun u hu a k => (congrArg φ (map_add e u a)).trans (h _ hu _ (away_comap.1 k))⟩

theorem kill_comp (e : V' ≃ₗ[k] V) {𝒯} (le : 𝒯 ⊆ Submodule.comap e.toLinearMap '' 𝒰) (ne : sInf 𝒯 ≠ ⊥) :
    ∃ 𝒮 ⊆ 𝒰, sInf 𝒮 ≠ ⊥ ∧ ∀ c, Kill c (sInf 𝒮) φ → Kill c (sInf 𝒯) (φ ∘ e) := by
  obtain ⟨𝒮, h, rfl⟩ := Set.subset_image_iff.1 le
  rw [show sInf (Submodule.comap e.toLinearMap '' 𝒮) = (sInf 𝒮).comap e.toLinearMap by ext; simp] at ne ⊢
  exact ⟨𝒮, h, fun k => ne (by simp [k]), fun c ⟨r, n, u, h, k⟩ => ⟨r, n, e.symm ∘ u,
    fun i => ⟨by simpa using (h i).1, fun x => by simpa using (h i).2 (e x)⟩, fun x => by simpa using k (e x)⟩⟩

variable (k V) in
theorem exists_lat [NumberField k] [FiniteDimensional k V] : ∃ L : AddSubgroup V, IsLattice L := by
  let _ := Module.compHom V (algebraMap ℚ k)
  obtain ⟨s, hs⟩ := (Module.Finite.trans (R := ℚ) k V).fg_top
  refine ⟨(Submodule.span ℤ (s : Set V)).toAddSubgroup, fg_iff.2 ⟨s, rfl⟩, fun x => ?_⟩
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (s : Set V) x (hs.ge trivial)
  refine ⟨t.1.natAbs, by simp, ?_⟩
  rw [← natCast_zsmul, ← Int.sign_mul_self, mul_smul]
  exact Submodule.smul_mem _ _ ht

end Tm
open Tm

theorem IsTame.finite_range (h : IsTame m φ) : m ≠ 0 → ∀ [Module ℚ V], (Set.range φ).Finite := fun _ _ => by
  obtain ⟨⟨L, hL, s⟩, P, hP, q⟩ := h
  exact ((finite_image (φ := φ) hL hP.full q).insert 0).subset (Set.range_subset_iff.2 fun x => (em _).imp_right fun h => ⟨x, s x h, rfl⟩)

theorem Kill.mono (h : Kill c U φ) (t : IsTame m φ) (hU : U ≤ U') (hc : c ∣ c') : Kill c' U' φ :=
  let ⟨I, _, v, r, h1, h2, h3⟩ := kill_iff.1 h
  kill_iff.2 ⟨I, _, v, r, h1.trans (pow_dvd_pow_of_dvd hc r), fun i => ⟨hU (h2 i).1, away_dvd hc (h2 i).2⟩, h3⟩

theorem Good.zero [NumberField k] [FiniteDimensional k V] : Good 𝔠 𝒰 (0 : V → A) :=
  let ⟨L, h⟩ := exists_lat k V
  ⟨⟨⟨L, h, by simp⟩, L, h, by simp⟩, ⟨L, h, by simp⟩, fun _ _ => ⟨L, h, by simp⟩, fun _ _ _ => ⟨0, 0, 0, by simp⟩⟩

theorem Good.add (h : Good 𝔠 𝒰 φ) (h' : Good 𝔠 𝒰 ψ) : Good 𝔠 𝒰 (φ + ψ) :=
  ⟨tame_add h.1 h'.1, miss_add h.2 h'.2, fun U k => miss_add (h.3 U k) (h'.3 U k), fun T a b => kill_add h.1 h'.1 (h.4 T a b) (h'.4 T a b)⟩

theorem Good.map (h : Good 𝔠 𝒰 φ) (f : A →+ B) : Good 𝔠 𝒰 (f ∘ φ) :=
  ⟨tame_map h.1 f, miss_map f h.2, fun U k => miss_map f (h.3 U k), fun T a b => kill_map f (h.4 T a b)⟩

theorem Tm.good_of_map {f : A →+ B} (hf : Injective f) (h : Good 𝔠 𝒰 (f ∘ φ)) : Good 𝔠 𝒰 φ := by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  simp only [Miss, Kill, Periodic, comp_apply, ← map_sum, ne_eq, hf.eq_iff, map_eq_zero_iff f hf] at h1 h2 h3 h4 h5
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

theorem Good.mono (h : Good 𝔠 𝒰 φ) (h𝔠 : 𝔠 ≤ 𝔠') (h𝒰 : 𝒰' ⊆ 𝒰) : Good 𝔠' 𝒰' φ :=
  have f : ∀ U : Submodule k V, Miss 𝔠.d U φ → Miss 𝔠'.d U φ := fun _ ⟨L, hL, h⟩ => ⟨L, hL, fun u hu a k => h u hu a (away_dvd h𝔠.2 k)⟩
  ⟨h.1, f _ h.2, fun U k => f U (h.3 U (h𝒰 k)), fun T a b => (h.4 T (a.trans h𝒰) b).mono h.1 le_rfl h𝔠.1⟩

theorem Good.comp (h : Good 𝔠 𝒰 φ) (e : V' ≃ₗ[k] V) : Good 𝔠 (Submodule.comap e.toLinearMap '' 𝒰) (φ ∘ e) :=
  ⟨tame_comp e.toAddEquiv h.1, by simpa using miss_comp e h.2, Set.forall_mem_image.2 fun U k => miss_comp e (h.3 U k),
    fun _ a b => let ⟨S, a, b, k⟩ := kill_comp (φ := φ) e a b; k _ (h.4 S a b)⟩

theorem Good.thetaAdmissible_of_good (h : Good 𝔠 𝒰 φ) : IsThetaAdmissible p 𝒰 φ :=
  have f : ∀ U : Submodule k V, Miss 𝔠.d U φ → ∀ u ∈ U, φ u = 0 := fun _ ⟨_, _, h⟩ u hu => by simpa using h u hu 0 (zero_mem _)
  ⟨h.1, f _ h.2 0 rfl, fun U k => f U (h.3 U k), fun T a b => ⟨𝔠.c, fun e => 𝔠.coprime ((dvd_zero p).trans (e ▸ 𝔠.dvd)), h.4 T a b⟩⟩

theorem IsThetaAdmissible.add (h : IsThetaAdmissible m 𝒰 φ) (h' : IsThetaAdmissible m 𝒰 ψ) : IsThetaAdmissible m 𝒰 (φ + ψ) :=
  ⟨tame_add h.1 h'.1, by simp [h.2, h'.2], fun U a u b => by simp [h.3 U a u b, h'.3 U a u b], fun T a b =>
    let ⟨c, c0, k⟩ := h.4 T a b; let ⟨d, d0, l⟩ := h'.4 T a b
    ⟨c * d, mul_ne_zero c0 d0, kill_add h.1 h'.1 (k.mono h.1 le_rfl (dvd_mul_right _ _)) (l.mono h'.1 le_rfl (dvd_mul_left _ _))⟩⟩

theorem IsThetaAdmissible.map (h : IsThetaAdmissible m 𝒰 φ) (f : A →+ B) : IsThetaAdmissible m 𝒰 (f ∘ φ) :=
  ⟨tame_map h.1 f, by simp [h.2], fun U a u b => by simp [h.3 U a u b], fun T a b => (h.4 T a b).imp fun _ k => ⟨k.1, kill_map f k.2⟩⟩

theorem IsThetaAdmissible.comp (h : IsThetaAdmissible m 𝒰 φ) (e : V' ≃ₗ[k] V) : IsThetaAdmissible m (Submodule.comap e.toLinearMap '' 𝒰) (φ ∘ e) :=
  ⟨tame_comp e.toAddEquiv h.1, by simp [h.2], Set.forall_mem_image.2 fun U k u => h.3 U k (e u),
    fun _ a b => let ⟨S, a, b, k⟩ := kill_comp (φ := φ) e a b; (h.4 S a b).imp fun c => And.imp_right (k c)⟩

theorem IsThetaAdmissible.mul [hp : Fact p.Prime] {φ Ψ : V → ℂ} (h : IsThetaAdmissible p 𝒰 φ) {L L' : AddSubgroup V} (hL : IsLattice L) (hL' : IsLattice L')
    (supp : ∀ x, Ψ x ≠ 0 → ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ L) (per : ∀ a (n : ℕ), ¬ p ∣ n → n • a ∈ L' → Function.Periodic Ψ a) :
    IsThetaAdmissible 1 𝒰 (φ * Ψ) := by
  obtain ⟨⟨M, hM, s⟩, P, hP, q⟩ := h.tame
  simp only [← hp.out.coprime_iff_not_dvd] at supp per
  have t : IsTame 1 (φ * Ψ) := by
    refine ⟨⟨_, lat_sup hM hL.fg, fun x k => ?_⟩, _, lat_inf hP hL'.full, fun a ⟨n, k⟩ =>
      (q a (le_away (by simpa using k.1))).mul (per a _ (by simp) k.2)⟩
    obtain ⟨n, h1, h2⟩ := supp x (right_ne_zero_of_mul k)
    exact le_away (mem_of_coprime h1 (away_mono le_sup_left (s x (left_ne_zero_of_mul k))) (AddSubgroup.mem_sup_right h2))
  refine ⟨t, by simp [h.2], fun U a u b => by simp [h.3 U a u b], fun T a b => ?_⟩
  obtain ⟨c, c0, kl⟩ := h.4 T a b
  obtain ⟨I, _, v, r, h1, h2, h3⟩ := kill_iff.1 kl
  choose z e cop h4 h5 using fun i => (Full.inf hP.full hL'.full).split p (v i)
  obtain ⟨n, n0, hn⟩ := (full_per t).all fun i => v i - z i • v i
  refine ⟨c * n, mul_ne_zero c0 n0, kill_iff.2 ⟨I, _, fun i => v i - z i • v i, r, h1.trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) r),
    fun i => ⟨AddSubgroup.sub_mem _ (h2 i).1 (AddSubgroup.zsmul_mem _ (h2 i).1 _), 1, mem_of_dvd (hn i) (by simp)⟩, fun x => ?_⟩⟩
  simp only [Pi.mul_apply, per _ _ (cop _) (h5 _).2 x]
  simp only [← add_sub_assoc, (q _ (away_mono inf_le_left (h4 _))).sub_eq, ← Finset.sum_mul, h3, zero_mul]

end ArtinSoluble.L.Op
