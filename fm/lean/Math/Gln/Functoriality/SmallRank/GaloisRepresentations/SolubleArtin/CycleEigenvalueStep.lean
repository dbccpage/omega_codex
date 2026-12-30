import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialObjects
open scoped Classical
open MulAction
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.L6
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {Ω : Type} [MulAction Γ Ω]

theorem c1 (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have := c.cocycle_mul₂ 1 1 x
  rw [one_mul, one_smul] at this
  exact left_eq_mul.1 this
theorem cpow (c : Coc Γ X) {h : Γ} {x : X} (hx : h • x = x) (k : ℕ) : c.1 (h ^ k) x = c.1 h x ^ k := by
  induction k with
  | zero => simp [c1]
  | succ k ih => rw [pow_succ, c.cocycle_mul₂, hx, ih, pow_succ]
theorem cconj (c : Coc Γ X) (γ i : Γ) (u : X) (hi : i • γ • u = γ • u) : c.1 (γ⁻¹ * i * γ) u = c.1 i (γ • u) := by
  have h := c.cocycle_mul₂ γ⁻¹ γ u
  rw [inv_mul_cancel, c1] at h
  rw [c.cocycle_mul₂, c.cocycle_mul₂, hi, mul_right_comm, ← h, one_mul]
theorem cyc_pow (c : Coc Γ X) {g : Γ} {x : X} {L : ℕ} (hL : g ^ L • x = x) (hp : 0 < period g x) {e : ℂ}
    (he : e ∈ Sys.cyc c g x) : e ^ L = c.1 (g ^ L) x := by
  obtain ⟨k, rfl⟩ := pow_smul_eq_iff_period_dvd.1 hL
  rw [Sys.cyc, Polynomial.mem_nthRoots hp] at he
  rw [pow_mul, he, pow_mul, cpow c (pow_period_smul g x), Units.val_pow_eq_pow_val]

theorem filter_fin {ι : Type} [Finite ι] (F : ι → Multiset ℂ) (P : ℂ → Prop) [DecidablePred P] (i₀ : ι) (h : ∀ i, ∀ b ∈ F i, P b → i = i₀) :
    (∑ᶠ i, F i).filter P = (F i₀).filter P := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Multiset.filter_add,
    (Multiset.filter_eq_nil (s := ∑ x ∈ Finset.univ.erase i₀, F x)).2, add_zero]
  intro b hb hP
  obtain ⟨i, hi, hb⟩ := Multiset.mem_sum.1 hb
  exact (Finset.mem_erase.1 hi).1 (h i b hb hP)

theorem filter_bind (s s' : Multiset ℂ) (P Q T : ℂ → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred T] (t : ℂ) (h : ∀ a ∈ s, ∀ b ∈ s', P (a * b) ↔ Q a ∧ T b)
    (ht : s'.filter T = {t}) : (s.bind fun a => s'.map (a * ·)).filter P = (s.filter Q).map (t * ·) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.filter_add, ih fun a' ha => h a' (Multiset.mem_cons_of_mem ha), Multiset.filter_map]
    have h' := h a (Multiset.mem_cons_self _ _)
    by_cases hQ : Q a
    · rw [Multiset.filter_cons_of_pos _ hQ, Multiset.map_cons, Multiset.filter_congr (q := T), ht, Multiset.map_singleton,
        Multiset.singleton_add, mul_comm]
      intro b hb
      simpa [hQ] using h' b hb
    · rw [Multiset.filter_cons_of_neg _ hQ, Multiset.filter_eq_nil.2, Multiset.map_zero, zero_add]
      intro b hb hP
      exact hQ ((h' b hb).1 hP).1

theorem coset {P : Multiset ℂ} {f p : ℕ} (hf : 0 < f) (hp : 0 < p) {μ η r u : ℂ} (hu : u ≠ 0) (hμ : IsPrimitiveRoot μ f)
    (hη : IsPrimitiveRoot η p) (hr : r ^ p = μ) (hst : ∀ b ∈ P, r * b ∈ P) (hc : (Polynomial.nthRoots f u).card = f)
    (hn : (Polynomial.nthRoots f u).Nodup) (hP : P.map (· ^ p) = (Polynomial.nthRoots f u).map (· ^ p)) :
    ∃ a : ℕ, P = (Polynomial.nthRoots f u).map (η ^ a * ·) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero f := ⟨hf.ne'⟩
  have hcP : P.card = f := by simpa [hc] using congrArg Multiset.card hP
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 (hcP ▸ hf)
  obtain ⟨e, he, hbe⟩ := Multiset.mem_map.1 (hP ▸ Multiset.mem_map_of_mem (· ^ p) hb)
  rw [Polynomial.mem_nthRoots hf] at he
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hu (by rw [← he, zero_pow hf.ne'])
  obtain ⟨a, -, ha⟩ := hη.eq_pow_of_pow_eq_one (ξ := b / e) (by rw [div_pow, ← hbe, div_self (pow_ne_zero _ he0)])
  have hk : ∀ k : ℕ, r ^ k * b ∈ P := fun k => by
    induction k with
    | zero => simpa using hb
    | succ k ih => rw [pow_succ', mul_assoc]; exact hst _ ih
  refine ⟨a, (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (hn.map (mul_right_injective₀ (pow_ne_zero _ (hη.ne_zero hp.ne'))))).2 ?_) (by simp [hc, hcP])).symm⟩
  intro v hv
  obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 hv
  rw [Polynomial.mem_nthRoots hf] at he'
  obtain ⟨k, -, hk'⟩ := hμ.eq_pow_of_pow_eq_one (ξ := e' / e) (by rw [div_pow, he, he', div_self hu])
  have : η ^ a * e' = r ^ (p * k) * b := by
    rw [pow_mul, hr, hk', ha]; field_simp
  rw [this]; exact hk _

def eig (c : Coc Γ X) (g : Γ) : Multiset ℂ := ∑ᶠ j : Sys.Cy g X, Sys.cyc c g j.out

theorem eig_mem (E : Eig) [Finite X] (c : Coc Γ X) {g : Γ} {L : ℕ} (hL : ∀ x : X, g ^ L • x = x) {e : ℂ} (he : e ∈ eig c g) :
    ∃ x, e ^ L = c.1 (g ^ L) x := by
  have := Fintype.ofFinite (Sys.Cy g X)
  rw [eig, finsum_eq_sum_of_fintype] at he
  obtain ⟨i, -, hb⟩ := Multiset.mem_sum.1 he
  exact ⟨_, cyc_pow c (hL _) ((E.2 Γ X c g).2.1 _).1 hb⟩

theorem eig_filter (E : Eig) [Finite X] (c : Coc Γ X) {g : Γ} {L : ℕ} (hL : ∀ x : X, g ^ L • x = x) (x : X)
    (hi : ∀ x', c.1 (g ^ L) x' = c.1 (g ^ L) x → x' ∈ orbit (Subgroup.zpowers g) x) :
    (eig c g).filter (fun b : ℂ => b ^ L = c.1 (g ^ L) x) = Sys.cyc c g x := by
  have H := (E.2 Γ X c g).2.1
  rw [eig, filter_fin _ _ (Quotient.mk _ x)]
  · have : (Quotient.mk (orbitRel (Subgroup.zpowers g) X) x).out ∈ orbit (Subgroup.zpowers g) x :=
      orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _))
    rw [(H x).2.2.2.1 _ this, Multiset.filter_eq_self]
    exact fun e he => cyc_pow c (hL _) (H x).1 he
  · intro i b hb hP
    rw [cyc_pow c (hL _) (H _).1 hb] at hP
    rw [← Quotient.out_eq i]
    exact Quotient.sound (orbitRel_apply.2 (hi _ (Units.val_injective hP)))

variable {S : Sys Γ}
abbrev LL (S : Sys Γ) : ℕ := S.p * S.A.index

theorem powA (hS : S.Ax) (g : Γ) : g ^ LL S ∈ S.A := by
  have := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).1
  rw [LL, mul_comm, pow_mul]
  exact S.A.pow_mem (S.A.pow_index_mem g) _

theorem satake_pow_eq_eigenvalues_pow (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl} (hw : S.Good c w) :
    (S.sat y w).map (· ^ S.p) = (eig c (S.Fr w)).map (· ^ S.p) := by
  have := hc.1.1
  refine E.1 _ _ fun j => ?_
  rw [(hS.pw X c hc y hy w hw).1 j, ← pow_mul, ← (E.2 Γ X c (S.Fr w)).1 (S.p * j), Multiset.map_map]
  simp only [Function.comp_def, pow_mul, eig]

theorem sat_mem (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl} (hw : S.Good c w)
    {b : ℂ} (hb : b ∈ S.sat y w) : ∃ x, b ^ LL S = c.1 (S.Fr w ^ LL S) x := by
  have := hc.1.1
  obtain ⟨e, he, hbe⟩ := Multiset.mem_map.1 (satake_pow_eq_eigenvalues_pow E hS hc hy hw ▸ Multiset.mem_map_of_mem (· ^ S.p) hb)
  obtain ⟨x, hx⟩ := eig_mem E c (hc.1.2.1 _ (powA hS _)) he
  exact ⟨x, by rw [← hx, LL, pow_mul, pow_mul, hbe]⟩

theorem sat_filter (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl} (hw : S.Good c w)
    (x : X) (hi : ∀ x', c.1 (S.Fr w ^ LL S) x' = c.1 (S.Fr w ^ LL S) x → x' ∈ orbit (Subgroup.zpowers (S.Fr w)) x) :
    ((S.sat y w).filter (fun b : ℂ => b ^ LL S = c.1 (S.Fr w ^ LL S) x)).map (· ^ S.p) = (Sys.cyc c (S.Fr w) x).map (· ^ S.p) := by
  have := hc.1.1
  rw [← eig_filter E c (hc.1.2.1 _ (powA hS _)) x hi]
  have h := congrArg (Multiset.filter fun b => b ^ S.A.index = (c.1 (S.Fr w ^ LL S) x : ℂ)) (satake_pow_eq_eigenvalues_pow E hS hc hy hw)
  rw [Multiset.filter_map, Multiset.filter_map] at h
  simp only [Function.comp_def, ← pow_mul] at h
  convert h using 2

theorem admissible_orb (hS : S.Ax) {c : Coc Γ X} (hc : S.Adm c) (hr : c.Reg S.A) (q : X) : S.Ok (c.orb q) := by
  obtain ⟨h1, h2, N, hN, h3⟩ := hc
  refine ⟨⟨inferInstance, fun a ha u => Subtype.ext (h2 a ha u), N, hN, fun n hn u => ⟨Subtype.ext (h3 n hn u).1, (h3 n hn u).2⟩⟩,
    ⟨⟨⟨q, mem_orbit_self q⟩⟩, fun u v => ?_⟩, fun u v h => Subtype.ext (hr _ _ h)⟩
  obtain ⟨h, hh⟩ := exists_smul_eq Γ u v
  exact ⟨h, trivial, hh⟩
theorem good_orb {c : Coc Γ X} {w : S.Pl} (h : S.Good c w) (q : X) : S.Good (c.orb q) w :=
  ⟨h.1, fun n hn u => ⟨Subtype.ext (h.2 n hn u).1, (h.2 n hn u).2⟩⟩
theorem kill_prod {c : Coc Γ X} {φ : Coc Γ Ω} {N N' M : Subgroup Γ} (h : c.Kill N) (h' : φ.Kill N') (m : M ≤ N) (m' : M ≤ N') :
    (c.prod φ).Kill M := fun n hn u => ⟨Prod.ext (h n (m hn) _).1 (h' n (m' hn) _).1, by
  show c.1 n u.1 * φ.1 n u.2 = 1
  rw [(h n (m hn) _).2, (h' n (m' hn) _).2, one_mul]⟩
theorem adm_prod (hS : S.Ax) {c : Coc Γ X} {φ : Coc Γ Ω} (hc : S.Adm c) (hφ : S.Adm φ) : S.Adm (c.prod φ) := by
  obtain ⟨h1, h2, N, hN, h3⟩ := hc
  obtain ⟨k1, k2, N', hN', k3⟩ := hφ
  exact ⟨inferInstance, fun a ha u => Prod.ext (h2 a ha _) (k2 a ha _), _, (hS.base.2.2.2.2.2.1 _ hN).2.2 _ hN',
    kill_prod h3 k3 inf_le_left inf_le_right⟩

theorem reg_mark (hS : S.Ax) {c : Coc Γ X} {φ : Coc Γ Ω} {N : Subgroup Γ} (hN : N.Normal) (hk : c.Kill N) (hr : c.Reg S.A)
    (hF : Fix Ω S.A) (hT : Trs Ω (⊤ : Subgroup Γ)) {i : Γ} (hi : i ∈ N ⊓ S.A) {u₀ : Ω} (h0 : φ.1 i u₀ ≠ 1)
    (h1 : ∀ u ≠ u₀, φ.1 i u = 1) : φ.Reg S.A ∧ (c.prod φ).Reg S.A := by
  have hA := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).1
  have key : ∀ u v : Ω, (∀ a ∈ N ⊓ S.A, φ.1 a u = φ.1 a v) → u = v := fun u v h => by
    obtain ⟨γ, -, hγ⟩ := hT.2 u u₀
    have := h (γ⁻¹ * i * γ) ⟨hN.conj_mem' _ hi.1 _, hA.conj_mem' _ hi.2 _⟩
    rw [cconj _ _ _ _ (hF _ hi.2 _), cconj _ _ _ _ (hF _ hi.2 _), hγ] at this
    by_contra hne
    refine h0 (this.trans (h1 _ fun e => hne ?_))
    exact (smul_left_cancel_iff γ).1 (hγ.trans e.symm)
  refine ⟨fun u v h => key u v fun a ha => h a ha.2, fun u v h => ?_⟩
  have h' : ∀ a ∈ S.A, c.1 a u.1 * φ.1 a u.2 = c.1 a v.1 * φ.1 a v.2 := h
  have e2 : u.2 = v.2 := key _ _ fun a ha => by simpa [(hk a ha.1 _).2] using h' a ha.2
  exact Prod.ext (hr _ _ fun a ha => by simpa [e2] using h' a ha) e2

theorem step (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl} (hw : S.Good c w)
    (x : X) (hi : ∀ x', c.1 (S.Fr w ^ LL S) x' = c.1 (S.Fr w ^ LL S) x → x' ∈ orbit (Subgroup.zpowers (S.Fr w)) x)
    {M : ℕ} (hM : ∀ x', c.1 (S.Fr w ^ LL S) x' ^ M = 1) {φ : Coc Γ Ω} (hφ : S.Ok φ) (hw' : S.Good φ w)
    (hr : (c.prod φ).Reg S.A) {ω : Ω} (hω : S.Fr w • ω = ω) (h0 : φ.1 (S.Fr w ^ LL S) ω = 1)
    (h1 : ∀ u ≠ ω, φ.1 (S.Fr w ^ LL S) u ^ M ≠ 1) :
    ∃ (z : S.Y) (t : ℂ), S.Dn z ((c.prod φ).orb (Quotient.mk (orbitRel Γ (X × Ω)) (x, ω)).out).ch ∧
      t ^ S.p = (φ.1 (S.Fr w) ω : ℂ) ^ S.p ∧ (S.sat z w).filter (fun b : ℂ => b ^ LL S = c.1 (S.Fr w ^ LL S) x) =
        ((S.sat y w).filter (fun b : ℂ => b ^ LL S = c.1 (S.Fr w ^ LL S) x)).map (t * ·) := by
  have := hc.1.1
  have := hφ.1.1
  obtain ⟨y', hy'⟩ := hS.ex Ω φ hφ
  obtain ⟨z, hz, hsum⟩ := hS.ten X c hc Ω φ hφ hr y y' hy hy'
  have key : ∀ (x' : X) (u : Ω), c.1 (S.Fr w ^ LL S) x' * φ.1 (S.Fr w ^ LL S) u = c.1 (S.Fr w ^ LL S) x → u = ω := by
    intro x' u h
    by_contra hne
    have := congrArg (· ^ M) h
    simp only [mul_pow, hM, one_mul] at this
    exact h1 u hne this
  have ht := sat_filter E hS hφ hy' hw' ω fun u hu => by
    have : u = ω := by
      by_contra hne
      exact h1 u hne (by rw [hu, h0, one_pow])
    rw [this]; exact mem_orbit_self _
  rw [((E.2 Γ Ω φ (S.Fr w)).2.1 ω).2.2.2.2.1 hω, Multiset.map_singleton, Multiset.map_eq_singleton] at ht
  obtain ⟨t, ht, ht'⟩ := ht
  refine ⟨z (Quotient.mk _ (x, ω)), t, hz _, ht', ?_⟩
  rw [← filter_bind (S.sat y w) (S.sat y' w) (fun b : ℂ => b ^ LL S = c.1 (S.Fr w ^ LL S) x) _ _ t ?_ ht,
    ← hsum w hw hw', filter_fin _ _ (Quotient.mk (orbitRel Γ (X × Ω)) (x, ω))]
  · intro o b hb hP
    obtain ⟨⟨⟨x', u⟩, hq⟩, h⟩ := sat_mem E hS (admissible_orb hS (adm_prod hS hc.1 hφ.1) hr o.out) (hz o)
      (good_orb ⟨hw.1, kill_prod hw.2 hw'.2 le_rfl le_rfl⟩ _) hb
    have h2 : c.1 (S.Fr w ^ LL S) x' * φ.1 (S.Fr w ^ LL S) u = c.1 (S.Fr w ^ LL S) x := Units.val_injective (h.symm.trans hP)
    obtain rfl := key _ _ h2
    rw [h0, mul_one] at h2
    obtain ⟨k, hk⟩ := hi _ h2
    have hku : (k : Γ) • u = u := (Subgroup.zpowers_le (H := stabilizer Γ u)).2 hω k.2
    rw [← Quotient.out_eq o, ← Quotient.sound (s := orbitRel Γ (X × Ω)) (orbitRel_apply.2 hq)]
    exact Quotient.sound (orbitRel_apply.2 ⟨k, Prod.ext hk hku⟩)
  · intro a ha b hb
    obtain ⟨x', ha'⟩ := sat_mem E hS hc hy hw ha
    obtain ⟨u, hb'⟩ := sat_mem E hS hφ hy' hw' hb
    simp only [mul_pow, ha', hb', ← Units.val_mul, Units.val_inj]
    constructor
    · intro h
      obtain rfl := key _ _ h
      rw [h0, mul_one] at h
      exact ⟨h, rfl⟩
    · rintro ⟨h, h'⟩
      rw [h, h', h0, mul_one]
end SolubleTowers.L6
