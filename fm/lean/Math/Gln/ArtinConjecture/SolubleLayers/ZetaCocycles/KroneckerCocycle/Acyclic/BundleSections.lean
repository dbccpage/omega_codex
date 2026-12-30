import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Acyclic.CechAnnihilator
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}
  {l : List (Ch v D L)}

theorem div_period (hf : f ∈ NormalisedThetaFunctions₂ L y H) (hg : g ∈ NormalisedThetaFunctions₂ L 1 H) (a : L) (z : J → ℂ) : f (z + a) / g (z + a) = y a * (f z / g z) := by
  rw [hf.2, hg.2, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]; simp [mul_div_assoc]

theorem zero_period (hg : g ∈ NormalisedThetaFunctions₂ L 1 H) (a : L) : g (z + a) = 0 ↔ g z = 0 := by simp [hg.2]

theorem eqn_unit (hx : x ∈ D) : v (eqn l x) = 1 ↔ ∀ c ∈ l, v (c.f x) = 1 := by
  induction l with
  | nil => simp [eqn]
  | cons c l ih =>
    rw [List.forall_mem_cons, ← ih, eqn_cons, Pi.mul_apply, map_mul]
    have a := c.mem.2 x hx; have b := (eqn_mem l).2 x hx
    exact ⟨fun e => ⟨a.antisymm (e ▸ mul_le_of_le_one_right' b), b.antisymm (e ▸ mul_le_of_le_one_left' a)⟩, fun e => by simp [e]⟩

def LineBundleSections₂ (y : AddChar L ℂ) (U : Set (J → ℂ)) : Set ((J → ℂ) → ℂ) :=
  {G | (∃ L' ≤ L, IsReg L' U G) ∧ ∀ a : L, ∀ z ∈ U, G (z + a) = y a * G z}

theorem exists_triv (h : G ∈ LineBundleSections₂ y {z | eqn l z ≠ 0}) (hz : eqn l z ≠ 0) (h0 : G z ≠ 0) : ∃ L', Triv y L' := by
  obtain ⟨⟨L', le, r⟩, e⟩ := h
  exact ⟨L', r.choose_spec.1.lat, le, fun a ha =>
    (mul_eq_right₀ h0).1 ((e a z hz).symm.trans (r.periodic ha hz (mt (zero_period (eqn_mem l).1 a).1 hz)))⟩

theorem mem_sec_iff (t : Triv y L') (good : ∀ L' ≤ L, IsLat L' → Good v D L') (hl : l ≠ []) :
    G ∈ Sec y l ↔ G ∈ LineBundleSections₂ y {z | eqn l z ≠ 0} ∧ ∀ x ∈ D, v (eqn l x) = 1 → v (G x) ≤ 1 := by
  have zp := fun z a => zero_period (z := z) (eqn_mem l).1 a
  constructor
  · intro h
    obtain ⟨m, hm, h⟩ := ((Filter.eventually_ne_atTop 0).and (sec_pow h)).exists
    have p := (in_pow (eqn_mem l) m).1
    obtain ⟨a, ha, ea⟩ := exists_theta (t.triv.nm p)
    obtain ⟨b, hb, eb⟩ := exists_theta (t.nm h.1)
    refine ⟨⟨⟨L', t.le, _, ((deg_pol hl).nsmul hm).mono t.lat t.le, a, ha, b, hb, fun z (hz : _ ≠ _) => ?_⟩,
      fun a z (hz : _ ≠ _) => by simpa [zp, hz] using div_period h.1 p a z⟩, fun x hx e => by simpa [e] using h.2 x hx⟩
    rw [Ne, ← Th.normalizedValue_eq_zero_iff (f := a) (H := m • deg l), ← normalizedValue_div (H := m • deg l), ea, eb]; simp [hz]
  · rintro ⟨⟨⟨L', le, r⟩, e⟩, b⟩
    have t : Triv (1 : AddChar L ℂ) L' := ⟨r.choose_spec.1.lat, le, fun _ _ => rfl⟩
    obtain ⟨m, f, hf, ef⟩ := (good L' le t.lat).reg ((productChart hl).down t) r b
    have h := in_mul (H'' := (m + 1) • deg l) hf ((productChart hl).down t).mem (succ_nsmul _ _).symm
    simp only [Ch.down, productChart] at h ef
    rw [show f * eqn l = eqn l ^ (m + 1) * G from funext fun z => by
      by_cases n : eqn l z = 0
      · simp [n]
      · simp [ef z n, pow_succ, field]] at h
    refine mem_sec hl (m + 1) ⟨⟨h.1.1, fun a z => ?_⟩, h.2⟩ fun z n => by simp [n]
    rw [Pi.mul_apply, (in_pow (eqn_mem l) _).1.2]
    by_cases n : eqn l z = 0
    · simp [n]
    · rw [e a z n, AddChar.one_apply, Pi.mul_apply]; ring

theorem Killed.modulo (t : Triv y L') (good : ∀ L' ≤ L, IsLat L' → Good v D L') {d : I → Ch v D L} (h : Killed 1 y d)
    (hn : ∀ i, ∃ x ∈ D, v ((d i).f x) = 1) (a : ℂ) (r : ℕ) :
    ExactAt (A := (J → ℂ) → ℂ) (fun s => Sec y (s.map d)) (fun s => {G | ∀ x ∈ D, v (eqn (s.map d) x) = 1 → v (G x) ≤ v a}) r := by
  intro c cS cN
  have g := good L' t.le t.lat
  have dS (s : List I) (hs : s.length = r + 1) : cob c s ∈ Sec y (s.map d) :=
    cob_mem fun u h e => sec_mono (List.map_subset _ h) (cS u (by omega))
  have ne (s : List I) (hs : s.length = r + 1) : s.map d ≠ [] := List.ne_nil_of_length_pos (by simp [hs])
  rcases le_total 1 (v a) with ha | ha
  · refine ⟨fun _ => 0, fun _ _ => (Sec y _).zero_mem, fun s hs x hx e => le_trans ?_ ha⟩
    obtain ⟨m, h⟩ := (sec_pow (cS s hs)).exists
    simpa [e] using h.2 x hx
  obtain ⟨e, eS, eN⟩ : ∃ e : List I → _, (∀ s, s.length = r → e s ∈ Sec y (s.map d)) ∧
      ∀ s, s.length = r + 1 → cob c s - a • cob e s ∈ NullFunctions (s.map d) := by
    rcases eq_or_ne a 0 with rfl | a0
    · refine ⟨c, cS, fun s hs z hz => by_contra fun n => ?_⟩
      have tube (s : List I) : ∃ x ∈ D, v (eqn (s.map d) x) = 1 := by
        induction s with
        | nil => exact ⟨0, D.zero_mem, by simp [eqn]⟩
        | cons i s ih =>
          rcases eq_or_ne (s.map d) [] with e | e
          · simpa [e, eqn] using hn i
          obtain ⟨x₀, h₀, u⟩ := ih
          obtain ⟨x, hx, e, -, mx⟩ := g.max ((d i).down t) ((productChart e).down t).pol ((productChart e).down t).mem.1
            (fun e => v_ne u (congrFun e x₀)) (hn i)
          exact ⟨x, hx, (eqn_unit hx).2 (List.forall_mem_cons.2
            ⟨e, (eqn_unit hx).1 (((eqn_mem _).2 x hx).antisymm (u.ge.trans (mx x₀ h₀)))⟩)⟩
      obtain ⟨m, hm, h⟩ := ((Filter.eventually_ne_atTop 0).and (sec_pow (dS s hs))).exists
      obtain ⟨x, hx, e, x0, -⟩ := g.max ((productChart (ne s hs)).down t) (((productChart (ne s hs)).down t).pol.nsmul hm) (t.nm h.1)
        (fun e => n (by simpa [hz] using congrFun e z)) (tube s)
      exact right_ne_zero_of_mul x0 (by simpa using cN s hs x hx e)
    obtain ⟨e, eS, eN⟩ := h (r + 1) (fun s => a⁻¹ • cob c s) (fun s hs => by
      obtain ⟨⟨⟨L', le, r⟩, e⟩, -⟩ := (mem_sec_iff t good (ne s hs)).1 (dS s hs)
      exact (mem_sec_iff t good (ne s hs)).2 ⟨⟨⟨L', le, r.smul _⟩, fun b z hz => by simp [e b z hz, mul_left_comm]⟩,
        fun x hx u => by simpa using inv_mul_le_one_of_le₀ (cN s hs x hx u) (by positivity)⟩) (by simp [cob_smul])
    exact ⟨e, fun s hs => eS s (by omega), fun s hs z hz => by
      simpa [sub_eq_zero, inv_mul_eq_iff_eq_mul₀ a0] using eN s hs z hz⟩
  obtain ⟨b, bS, bN⟩ := h r (fun s => c s - a • e s) (fun s hs => sub_mem (cS s hs) (sec_smul ha (eS s hs)))
    (by simpa only [cob_sub, cob_smul] using eN)
  refine ⟨b, bS, fun s hs x hx u => ?_⟩
  have := bN s hs x (v_ne u)
  rw [one_smul, sub_right_comm, Pi.sub_apply, sub_eq_zero] at this
  obtain ⟨m, h⟩ := (sec_pow (eS s hs)).exists
  rw [this, Pi.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_of_le_one_right' (by simpa [u] using h.2 x hx)

theorem Good.covers (h : Good v D L) {a : ℂ} (a0 : a ≠ 0) (a1 : v a < 1) [Fintype I] {d : I → Ch v D L}
    (hd : ∀ x ∈ D, ∃ i, v ((d i).f x) = 1) : Covers v D fun i => (d i).f := by
  refine ⟨fun z => ?_, hd⟩
  by_contra! hz
  obtain ⟨i, -⟩ := hd 0 D.zero_mem
  obtain ⟨I', _, e, he, hc⟩ := h.exists_cover (d i).pol
  obtain ⟨M, hM, hI⟩ := h.strong (Sum.elim d fun j => ⟨_, _, (d i).pol.nsmul two_ne_zero, in_smul a1.le (he j)⟩)
    ⟨fun z => let ⟨j, h⟩ := hc.gen z; ⟨.inr j, mul_ne_zero a0 h⟩, fun x hx => let ⟨j, h⟩ := hd x hx; ⟨.inl j, h⟩⟩ (d i).pol 0
  have pol := (d i).pol.nsmul hM.ne'
  obtain ⟨s, b, hs, hb, ex⟩ := h.gens pol
  obtain ⟨θ, hθ, n⟩ := pol.exists_ne_zero z
  obtain ⟨w, hw, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((ex _ (normalizedValue_mem_Nm hθ) z).symm.trans_ne (mt Th.normalizedValue_eq_zero_iff.1 n))
  obtain ⟨u, hu, mx⟩ := s.exists_max_image (fun u => v (b u z)) ⟨w, hw⟩
  have pos : 0 < v (b u z) := (v.pos_iff.2 (right_ne_zero_of_mul n)).trans_le (mx w hw)
  obtain ⟨g, hg, eg⟩ := hI _ (hb u)
  refine (congrArg v (eg z)).not_gt (v.map_sum_lt pos.ne' ?_)
  rintro (j | j) -
  · simpa only [Sum.elim_inl, hz, mul_zero, map_zero] using pos
  have m := in_mul (hg (.inr j)) (he j) (sub_add_cancel _ _)
  show v (g (.inr j) z * (a * e j z)) < _
  rw [mul_left_comm, map_mul, ← Pi.mul_apply, ex _ m.1]
  refine (mul_le_mul_right (v.map_sum_le fun w hw => ?_) _).trans_lt (mul_lt_of_lt_one_left pos a1)
  rw [map_mul]; exact (mul_le_of_le_one_left' (m.2 w (hs w hw))).trans (mx w hw)

end ArtinSoluble.Z.K.CechAcyclicity
