import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.AbstractGroupSolutions
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble Gal RankInduction₂
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {G Q : Type} [Group G] [Group Q] {q : G →* Q} {x y m x' y' m' : G}

variable (q) in
structure Halves : Prop where
  comm : ∀ x y, q x = 1 → q y = 1 → x * y = y * x
  half : ∀ y, q y = 1 → ∃! x, q x = 1 ∧ x * x = y

variable (q x m y) in
def Mid : Prop := q m = q x ∧ m * x⁻¹ * m = y

theorem Halves.mid (h : Halves q) (e : q x = q y) : ∃ m, Mid q x y m := by
  obtain ⟨z, ⟨a, b⟩, -⟩ := h.half (y * x⁻¹) (by simp [e])
  exact ⟨z * x, by simp [a], by simp [← mul_assoc, b]⟩
theorem Halves.unique (h : Halves q) (a : Mid q x y m) (b : Mid q x y m') : m = m' :=
  mul_right_cancel (b := x⁻¹) ((h.half (y * x⁻¹) (by simp [← a.2, a.1])).unique ⟨by simp [a.1], by rw [← mul_assoc, a.2]⟩ ⟨by simp [b.1], by rw [← mul_assoc, b.2]⟩)
theorem Halves.mul (h : Halves q) (a : Mid q x y m) (b : Mid q x' y' m') : Mid q (x * x') (y * y') (m * m') := by
  refine ⟨by simp [a.1, b.1], ?_⟩
  simpa only [← a.2, ← b.2, mul_assoc, mul_inv_rev] using congr(m * $(h.comm (m' * x'⁻¹) (x⁻¹ * m) (by simp [b.1]) (by simp [a.1])) * m')
theorem Mid.symm (a : Mid q x y m) : Mid q y x m := ⟨by simp [← a.2, a.1], by rw [← a.2]; group⟩

variable [MulDistribMulAction (𝔾 p) G] [MulDistribMulAction (𝔾 p) Q] {c : ∀ v : WildPrime D.K, Dec v.1 →* G} {r : 𝔾 p → Q} {j : WildPrime D.K → Q} {s : 𝔾 p → G}

variable (S q c r j s) in
structure LiftOn (k : Subgroup (𝔾 p)) : Prop where
  mul : ∀ a ∈ k, ∀ b ∈ k, s (a * b) = s a * s b
  lift : ∀ a ∈ k, q (s a) = r a
  unr : ∀ a ∈ k, ∀ w ∉ S.set, a ∈ w.I → s a = 1
  frame : ∀ w ∈ pPlaces p, ∃ v : WildPrime D.K, ∃ a ∈ k, a • v.1.place = w ∧ ∃ x, q x = j v ∧ ∀ g : Dec v.1, s g.1 * x = x * c v g

variable (triv : ∀ g ∈ D.E.E, ∀ x : G, g • x = x)
include triv

theorem LiftOn.plain (l : LiftOn S q c r j s D.K.G) (h : GroupValuedSolution S D.K.G (fun v g => q (c v g)) r j) :
    ∃ r' j', GroupValuedSolution S D.K.G (fun v => c v) r' j' ∧ (∀ g, q (r' g) = r g) ∧ (∀ v, q (j' v) = j v) ∧ ∀ g ∈ D.K.G, r' g = s g := by
  have (v : WildPrime D.K) : ∃ x, q x = j v ∧ ∀ g : Dec v.1, s g.1 * x = x * c v g := by
    obtain ⟨u, a, m, e, h⟩ := l.frame _ v.2
    rwa [← wp_ext m e]
  choose x qx fx using this
  have one : s 1 = 1 := by simpa using l.mul 1 (one_mem _) 1 (one_mem _)
  refine ⟨fun g => if g ∈ D.K.G then s g else 1, x, ⟨?_, fun a x b y => ?_, fun g ⟨w, a, b⟩ => ?_, fun v g => ?_, fun v m => ?_⟩, fun g => ?_, qx, fun g m => if_pos m⟩
  · rintro g (n | rfl | rfl)
    exacts [if_neg n, by simp [one], if_neg fun h => D.c_notMem (D.K_le_k h)]
  · rw [if_pos x, if_pos y, if_pos (mul_mem x y), triv a (D.K.le x), l.mul a x b y]
  · simp [l.unr g g.2 w a b]
  · rw [if_pos g.1.2, fx]
  · simp [carry, wp_ext m (carry_spec v).2, one]
  · dsimp only; split_ifs with m
    exacts [l.lift g m, by rw [h.junk g (.inl m), map_one]]

theorem LiftOn.parallel (l : LiftOn S q c r j s D.k) (h : GroupValuedSolution S D.F (fun v g => q (c v g)) r j) (st : IsStable D.F S.set) (lk : Linked D.F c)
    (eq : ∀ (g : 𝔾 p) x, q (g • x) = g • q x) (hv : Halves q) :
    ∃ r' j', GroupValuedSolution S D.F (fun v => c v) r' j' ∧ (∀ g, q (r' g) = r g) ∧ (∀ v, q (j' v) = j v) ∧
      ∀ g ∈ D.k, Mid q (s g) (complexConjugation p • s (complexConjugation p * g * (complexConjugation p)⁻¹)) (r' g) := by
  have two (g h : 𝔾 p) : g * h ∈ D.E.E ↔ (g ∈ D.E.E ↔ h ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
  obtain ⟨z, ez⟩ : ∃ z, complexConjugation p = z := ⟨_, rfl⟩
  have zF : z ∈ D.F := ez ▸ D.c_mem
  have zE : z ∉ D.E.E := ez ▸ fun h => D.c_notMem ⟨D.c_mem, h⟩
  have zz : z * z = 1 := ez ▸ complexConjugation_sq₂
  have zi := inv_eq_of_mul_eq_one_right zz
  have zc (g) : z * (z * g) = g := by rw [← mul_assoc, zz, one_mul]
  have rz := h.junk z (by simp [ez])
  have ck {g} (m : g ∈ D.k) : z * g * z⁻¹ ∈ D.k := D.galois_k.conj_mem z zF g m
  have fr (b : WildPrime D.K) (hb : base D b = b) (γ) (hγ : γ ∈ D.F) : ∃ x, q x = r γ * γ • j b ∧ ∀ g : Dec b.1, s (γ * g.1 * γ⁻¹) * x = x * γ • c b g := by
    obtain ⟨v, a, ha, e, x, qx, fx⟩ := l.frame (γ • b.1.place) (Place.smul_mem_pPlaces.2 b.2)
    obtain rfl : b = base D v := hb.symm.trans (base_eq (D.F.mul_mem (D.F.inv_mem ha.1) hγ) (by rw [mul_smul, ← e, inv_smul_smul]))
    obtain ⟨κF, κe⟩ := carry_spec v
    obtain ⟨δ, rfl⟩ : ∃ δ, δ * carry D v = γ := mul_right_surjective _ γ
    have δF : δ ∈ D.F := (mul_mem_cancel_right κF).1 hγ
    rw [mul_smul, κe] at e
    have δk : δ ∈ D.k := Place.Aux.mem ha (D.K_le_k (mem_K v (Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul])) (D.F.mul_mem (D.F.inv_mem ha.1) δF)))
    refine ⟨s δ * x, ?_, fun g => ?_⟩
    · rw [h.mul _ δF _ κF, mul_smul, mul_assoc, ← smul_mul', ← h.j_link v κF, ← qx, ← eq, triv _ δk.2, map_mul, l.lift _ δk]
    obtain ⟨g', e⟩ := exists_conj κF κe g
    have gk := D.K_le_k g'.1.2
    rw [mul_smul, triv δ δk.2, ← lk v κF g' g (by simp [e]), mul_assoc (s δ), ← fx, ← mul_assoc, ← mul_assoc,
      show δ * carry D v * g.1.1 * (δ * carry D v)⁻¹ = δ * g'.1.1 * δ⁻¹ by rw [e]; group,
      ← l.mul _ (D.galois_k.conj_mem δ δF _ gk) _ δk, inv_mul_cancel_right, l.mul _ δk _ gk]
  choose! m hm using fun g (k : g ∈ D.k) => hv.mid (x := s g) (y := z • s (z * g * z⁻¹)) <| by
    rw [eq, l.lift _ k, l.lift _ (ck k), zi, h.mul _ (D.F.mul_mem zF k.1) _ zF, h.mul _ zF _ k.1]; simp [rz, smul_smul, zz]
  have mul {a b} (x : a ∈ D.k) (y : b ∈ D.k) : m (a * b) = m a * m b := hv.unique (hm _ (mul_mem x y)) <| by
    rw [l.mul a x b y, ← conj_mul, l.mul _ (ck x) _ (ck y), smul_mul']; exact hv.mul (hm a x) (hm b y)
  have one : m 1 = 1 := by simpa using mul (one_mem _) (one_mem _)
  have sym {g} (k : g ∈ D.k) : m (z * g * z⁻¹) = z • m g := hv.unique (hm _ (ck k)).symm <| by
    rw [show z * (z * g * z⁻¹) * z⁻¹ = g by simp [zi, mul_assoc, zz, zc]]
    exact ⟨by rw [eq, eq, (hm g k).1], by rw [← smul_inv', ← smul_mul', ← smul_mul', (hm g k).2, smul_smul, zz, one_smul]⟩
  have (b : WildPrime D.K) (hb : base D b = b) : ∃ x, q x = j b ∧ ∀ g : Dec b.1, m g.1 * x = x * c b g := by
    obtain ⟨x, qx, fx⟩ := fr b hb 1 (one_mem _)
    obtain ⟨y, qy, fy⟩ := fr b hb z zF
    simp only [h.junk 1 (by simp), one_mul, one_smul, inv_one, mul_one] at qx fx
    obtain ⟨u, hu⟩ := hv.mid (x := x) (y := z • y) (by simp [eq, qx, qy, rz, smul_smul, zz])
    refine ⟨u, hu.1.trans qx, fun g => hv.unique (hv.mul (hm _ (D.K_le_k g.1.2)) hu) ?_⟩
    rw [fx, ← smul_mul', fy, smul_mul', smul_smul, zz, one_smul]
    exact hv.mul hu ⟨rfl, by simp⟩
  choose! x qx fx using this
  obtain ⟨R, R0, R1, R2⟩ : ∃ R : 𝔾 p → G, (∀ g ∉ D.F, R g = 1) ∧ (∀ g ∈ D.k, R g = m g) ∧ ∀ g ∈ D.k, R (g * z) = m g :=
    ⟨fun g => if g ∈ D.F then if g ∈ D.E.E then m g else m (g * z) else 1, fun g n => if_neg n, fun g k => by simp [D.k_le_F k, D.k_le_E k],
      fun g k => by simp [mul_mem (D.k_le_F k) zF, two, D.k_le_E k, zE, mul_assoc, zz]⟩
  have cs {g} (h : g ∈ D.F) : g ∈ D.k ∨ ∃ a ∈ D.k, a * z = g :=
    (em (g ∈ D.E.E)).imp (⟨h, ·⟩) fun n => ⟨g * z, ⟨D.F.mul_mem h zF, (two _ _).2 (iff_of_false n zE)⟩, by rw [mul_assoc, zz, mul_one]⟩
  have Rm (a) (x0 : a ∈ D.F) (b) (y0 : b ∈ D.F) : R (a * b) = R a * a • R b := by
    obtain x | ⟨a, x, rfl⟩ := cs x0 <;> obtain y | ⟨b, y, rfl⟩ := cs y0
    · rw [R1 _ (mul_mem x y), R1 _ x, R1 _ y, mul x y, triv _ x.2]
    · rw [← mul_assoc, R2 _ (mul_mem x y), R1 _ x, R2 _ y, mul x y, triv _ x.2]
    · rw [R2 _ x, R1 _ y, mul_smul, triv _ x.2, ← sym y, ← mul x (ck y), ← R2 _ (mul_mem x (ck y))]; simp [mul_assoc]
    · rw [R2 _ x, R2 _ y, mul_smul, triv _ x.2, ← sym y, ← mul x (ck y), ← R1 _ (mul_mem x (ck y))]; simp [mul_assoc, zi]
  have qR (g) : q (R g) = r g := by
    by_cases n : g ∈ D.F
    · obtain x | ⟨a, x, rfl⟩ := cs n
      · rw [R1 _ x, (hm _ x).1, l.lift _ x]
      · rw [R2 _ x, (hm _ x).1, l.lift _ x, h.mul _ x.1 _ zF, rz, smul_one, mul_one]
    · rw [R0 g n, h.junk g (.inl n), map_one]
  refine ⟨R, fun v => R (carry D v) * carry D v • x (base D v), ⟨?_, Rm, fun g ⟨w, a, b⟩ => ?_, fun v g => ?_, fun v _ => ?_⟩, qR, fun v => ?_, fun g k => ?_⟩
  · rintro g (n | rfl | rfl)
    exacts [R0 g n, (R1 1 (one_mem _)).trans one, by simpa [ez, one] using R2 1 (one_mem _)]
  · have k := D.K_le_k g.2
    refine (R1 _ k).trans (hv.unique (hm _ k) ?_)
    simp [Mid, l.unr _ k w a b, l.unr _ (ck k) (z • w) (mt (st.smul_mem_iff zF).1 a) (Place.conj_mem_I_smul.2 b)]
  · obtain ⟨κF, κe⟩ := carry_spec v
    obtain ⟨g', e⟩ := exists_conj (inv_mem κF) (inv_smul_eq_iff.2 κe.symm) g
    have e : g.1.1 * carry D v = carry D v * g'.1.1 := by rw [e]; group
    rw [lk v κF g g' e, mul_assoc, ← smul_mul', ← fx _ (base_base v), smul_mul', ← R1 _ (D.K_le_k g'.1.2), ← mul_assoc, ← mul_assoc,
      ← Rm _ κF _ (D.K_le_F g'.1.2), ← e, Rm _ (D.K_le_F g.1.2) _ κF, triv _ (D.K.le g.1.2)]
  · rw [show carry D (base D v) = 1 from if_pos (base_base v), base_base, R1 1 (one_mem _), one, one_smul, one_mul]
  · rw [map_mul, qR, eq, qx _ (base_base v), ← h.j_link v (carry_spec v).1]
  · rw [ez, R1 g k]; exact hm g k

end ArtinAllFields.EF.LocalAtP.Smo
