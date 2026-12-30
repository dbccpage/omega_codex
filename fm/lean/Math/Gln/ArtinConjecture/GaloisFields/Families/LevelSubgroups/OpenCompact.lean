import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelSubgroupCompactOpen
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem natCast_mem_asIdeal_iff_of_liesOver {A A' : Fld} {w : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A} (h : PlaceLiesAbove w v) (m : ℕ) :
    (m : 𝓞 A') ∈ w.asIdeal ↔ (m : 𝓞 A) ∈ v.asIdeal := by
  obtain ⟨P, -, hw, hv⟩ := h
  rw [← hw, ← hv, Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast]

theorem P_sub : D.P ⊆ (D.S0 : Set (RamanujanSelberg.Pl D.F)) := by
  intro v hv
  unfold Datum.P at hv
  split at hv
  · obtain ⟨w, h1, -, h3⟩ := hv
    exact D.hS0 v ((natCast_mem_asIdeal_iff_of_liesOver h1 B.p).1 ((natCast_mem_asIdeal_iff_of_liesOver h3 B.p).2 D.hvv))
  · exact hv.elim

theorem In_finite {Z : Set (RamanujanSelberg.Pl D.F)} (hZ : Z.Finite) : {w | D.LiesAbovePlaceSet₂ Z w}.Finite := by
  have e : {w | D.LiesAbovePlaceSet₂ Z w} = ⋃ v ∈ Z, {w | PlaceLiesAbove w v} := by ext w; simp [Datum.LiesAbovePlaceSet₂]
  rw [e]
  refine hZ.biUnion fun v _ => ?_
  have hm : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hI : Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 D.K)} ≠ 0 := by
    simpa using hm
  refine (Ideal.finite_factors hI).subset fun w hw => ?_
  exact Ideal.dvd_span_singleton.2 ((natCast_mem_asIdeal_iff_of_liesOver hw _).2 (Ideal.absNorm_mem _))

theorem bad_finite (n : ℕ) : {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w}.Finite := by
  refine In_finite ((D.S0.finite_toSet.union (D.S0.finite_toSet.subset P_sub)).union ?_)
  unfold Datum.AuxiliaryPlaceSet₂
  split
  · exact Set.finite_empty
  · exact Set.finite_range _

abbrev LocalMatrixRing (D : Datum B) (w : RamanujanSelberg.Pl D.K) : Type := Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)

def blk (D : Datum B) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (i j : Fin D.N) : Prop :=
  if Str D w then k ≤ i.val ∧ j.val < k else i.val < k ∧ k ≤ j.val

theorem v_mul_le {w : RamanujanSelberg.Pl D.K} {a b : w.adicCompletion D.K} {r : WithZero (Multiplicative ℤ)}
    (h : Valued.v a ≤ r ∧ Valued.v b ≤ 1 ∨ Valued.v a ≤ 1 ∧ Valued.v b ≤ r) : Valued.v (a * b) ≤ r := by
  rw [map_mul]
  rcases h with h | h
  · simpa using mul_le_mul' h.1 h.2
  · simpa using mul_le_mul' h.1 h.2

theorem int_mul {w : RamanujanSelberg.Pl D.K} {g h : LocalMatrixRing D w} (hg : ∀ i j, Valued.v (g i j) ≤ 1) (hh : ∀ i j, Valued.v (h i j) ≤ 1)
    (i j : Fin D.N) : Valued.v ((g * h) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  exact Valued.v.map_sum_le fun l _ => v_mul_le (Or.inl ⟨hg i l, hh l j⟩)

theorem blk_mul {w : RamanujanSelberg.Pl D.K} {g h : LocalMatrixRing D w} (hg : ∀ i j, Valued.v (g i j) ≤ 1) (hh : ∀ i j, Valued.v (h i j) ≤ 1)
    (k : ℕ) (r : WithZero (Multiplicative ℤ)) (hg' : ∀ i j, blk D w k i j → Valued.v (g i j) ≤ r)
    (hh' : ∀ i j, blk D w k i j → Valued.v (h i j) ≤ r) (i j : Fin D.N) (hij : blk D w k i j) :
    Valued.v ((g * h) i j) ≤ r := by
  rw [Matrix.mul_apply]
  refine Valued.v.map_sum_le fun l _ => v_mul_le ?_
  have : blk D w k i l ∨ blk D w k l j := by
    unfold blk at hij ⊢
    by_cases hs : Str D w <;> simp only [hs, if_true, if_false] at hij ⊢ <;> omega
  rcases this with h1 | h1
  · exact Or.inl ⟨hg' i l h1, hh l j⟩
  · exact Or.inr ⟨hg i l, hh' l j h1⟩

theorem cong_mul {w : RamanujanSelberg.Pl D.K} {g h : LocalMatrixRing D w} (hg : ∀ i j, Valued.v (g i j) ≤ 1) (hh : ∀ i j, Valued.v (h i j) ≤ 1)
    (P : WithZero (Multiplicative ℤ) → Prop) (hmono : ∀ s t, s ≤ t → P t → P s) (h0 : P 0)
    (hg' : ∀ i j, P (Valued.v (g i j - if i = j then 1 else 0)))
    (hh' : ∀ i j, P (Valued.v (h i j - if i = j then 1 else 0))) (i j : Fin D.N) :
    P (Valued.v ((g * h) i j - if i = j then 1 else 0)) := by
  have add : ∀ a b : w.adicCompletion D.K, P (Valued.v a) → P (Valued.v b) → P (Valued.v (a + b)) := fun a b ha hb => by
    rcases le_max_iff.1 (Valued.v.map_add a b) with h | h
    exacts [hmono _ _ h ha, hmono _ _ h hb]
  have e : (g * h) i j - (if i = j then 1 else 0) = ((g - 1) * h) i j + (h i j - if i = j then 1 else 0) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]; ring
  rw [e]
  refine add _ _ ?_ (hh' i j)
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun a => P (Valued.v a)) add (by simpa using h0) fun l _ => ?_
  refine hmono _ _ (v_mul_le (Or.inl ⟨le_rfl, hh l j⟩)) ?_
  simpa [Matrix.one_apply] using hg' i l

def LevelEntrySet (D : Datum B) (n c : ℕ) (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : Set (w.adicCompletion D.K) :=
  {y | Valued.v y ≤ 1} ∩ {y | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∃ x ∈ D.nn, Valued.v (y - if i = j then 1 else 0) ≤ Valued.v (baseToCompletion w (x : D.F))} ∩
    {y | D.LiesAbovePlaceSet₂ D.P w → blk D w (D.N - 1) i j → Valued.v y ≤ WithZero.exp (-(c : ℤ))} ∩
    {y | D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → blk D w (B.b + 1) i j → Valued.v y ≤ WithZero.exp (-((1 : ℕ) : ℤ))}

theorem clopen_le (w : RamanujanSelberg.Pl D.K) (m : ℤ) : IsClopen {y : w.adicCompletion D.K | Valued.v y ≤ WithZero.exp m} := by
  obtain ⟨x, hx⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective D.K w (WithZero.exp m)
  have hx0 : x ≠ 0 := fun h => WithZero.exp_ne_zero (by rw [← hx, h, map_zero])
  have h := clopen_ball (0 : w.adicCompletion D.K) (fun t => t ≤ WithZero.exp m) (fun s t h h' => h.trans h') hx0 hx.le
  simpa using h

theorem isClopen_Cset (n c : ℕ) (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : IsClopen (LevelEntrySet D n c w i j) := by
  have imp : ∀ (p : Prop) (s : Set (w.adicCompletion D.K)), IsClopen s → IsClopen {y | p → y ∈ s} := fun p s hs => by
    by_cases hp : p <;> simp [hp, hs, isClopen_univ]
  refine (((?_ : IsClopen _).inter ?_).inter ?_).inter ?_
  · simpa using clopen_le w 0
  · refine imp _ {y | ∃ x ∈ D.nn, Valued.v (y - if i = j then 1 else 0) ≤ Valued.v (baseToCompletion w (x : D.F))} ?_
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
    refine clopen_ball _ (fun t => ∃ x ∈ D.nn, t ≤ Valued.v (baseToCompletion w (x : D.F))) ?_ (x := baseToCompletion w (x : D.F)) ?_ ⟨x, hx, le_rfl⟩
    · exact fun s t h ⟨x, hx, h'⟩ => ⟨x, hx, h.trans h'⟩
    · unfold baseToCompletion
      rw [map_ne_zero, map_ne_zero]
      exact_mod_cast hx0
  · exact imp _ {y | blk D w (D.N - 1) i j → Valued.v y ≤ _} (imp _ {y | Valued.v y ≤ _} (clopen_le w _))
  · exact imp _ {y | blk D w (B.b + 1) i j → Valued.v y ≤ _} (imp _ {y | Valued.v y ≤ _} (clopen_le w _))

theorem in_mono {Z Z' : Set (RamanujanSelberg.Pl D.F)} {w : RamanujanSelberg.Pl D.K} (h : Z ⊆ Z') : D.LiesAbovePlaceSet₂ Z w → D.LiesAbovePlaceSet₂ Z' w :=
  fun ⟨v, hv, h'⟩ => ⟨v, h hv, h'⟩

theorem ent (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : (atW D w g).val i j = (g.val i j) w := rfl

theorem ent' (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : (atW D w g)⁻¹.val i j = (g⁻¹.val i j) w := by
  rw [← map_inv]; rfl

theorem mem_set (n c : ℕ) (g : FiniteAdelicGL₁₁ D) : g ∈ LevelSubgroupConditions D n c ↔
    (∀ i j, ∀ w, (g.val i j) w ∈ LevelEntrySet D n c w i j) ∧ ∀ i j, ∀ w, Valued.v ((g⁻¹.val i j) w) ≤ 1 := by
  constructor
  · intro hg
    have hGO : ∀ w, atW D w g ∈ IntegralGeneralLinear₃ D w := by
      intro w
      obtain ⟨h1, h2, h3, h4⟩ := hg w
      by_cases hb : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w
      · obtain ⟨v, hv, hov⟩ := hb
        rcases hv with (hv | hv) | hv
        · by_cases hP : v ∈ D.P
          · exact (h2 ⟨v, hP, hov⟩).1
          · exact ⟨(h1 ⟨v, ⟨hv, hP⟩, hov⟩).1, (h1 ⟨v, ⟨hv, hP⟩, hov⟩).2.1⟩
        · exact (h2 ⟨v, hv, hov⟩).1
        · exact (h3 ⟨v, hv, hov⟩).1
      · exact h4 hb
    refine ⟨fun i j w => ⟨⟨⟨?_, fun h => ?_⟩, fun h hb => ?_⟩, fun h hb => ?_⟩, fun i j w => ?_⟩
    · exact (hGO w).1 i j
    · exact ((hg w).1 h).2.2 i j
    · exact ((hg w).2.1 h).2 i j hb
    · exact ((hg w).2.2.1 h).2 i j hb
    · rw [← ent']; exact (hGO w).2 i j
  · rintro ⟨hC, hI⟩ w
    have hGO : atW D w g ∈ IntegralGeneralLinear₃ D w := ⟨fun i j => (hC i j w).1.1.1, fun i j => by rw [ent']; exact hI i j w⟩
    exact ⟨fun h => ⟨hGO.1, hGO.2, fun i j => (hC i j w).1.1.2 h⟩, fun h => ⟨hGO, fun i j hb => (hC i j w).1.2 h hb⟩,
      fun h => ⟨hGO, fun i j hb => (hC i j w).2 h hb⟩, fun _ => hGO⟩

theorem integralPoints_mul_mem {w : RamanujanSelberg.Pl D.K} {g h : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ IntegralGeneralLinear₃ D w) (hh : h ∈ IntegralGeneralLinear₃ D w) :
    g * h ∈ IntegralGeneralLinear₃ D w := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [Units.val_mul]; exact int_mul hg.1 hh.1 i j
  · rw [_root_.mul_inv_rev, Units.val_mul]; exact int_mul hh.2 hg.2 i j

theorem integralPoints_one_mem (w : RamanujanSelberg.Pl D.K) : (1 : GL (Fin D.N) (w.adicCompletion D.K)) ∈ IntegralGeneralLinear₃ D w := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> simp [Matrix.one_apply] <;> split <;> simp

def Mon (D : Datum B) (n c : ℕ) : Submonoid (FiniteAdelicGL₁₁ D) where
  carrier := LevelSubgroupConditions D n c
  one_mem' w := by
    have hb : ∀ k i j, blk D w k i j → i ≠ j := by
      intro k i j h e; subst e; unfold blk at h; split at h <;> omega
    rw [map_one]
    refine ⟨fun _ => ⟨(integralPoints_one_mem w).1, (integralPoints_one_mem w).2, fun i j => ⟨0, D.nn.zero_mem, ?_⟩⟩,
      fun _ => ⟨integralPoints_one_mem w, fun i j h => ?_⟩, fun _ => ⟨integralPoints_one_mem w, fun i j h => ?_⟩, fun _ => integralPoints_one_mem w⟩
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply_ne (hb _ i j h)]
    · simp [Matrix.one_apply_ne (hb _ i j h)]
  mul_mem' {a b} ha hb w := by
    rw [map_mul]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => integralPoints_mul_mem ((ha w).2.2.2 h) ((hb w).2.2.2 h)⟩
    · obtain ⟨a1, a2, a3⟩ := (ha w).1 h
      obtain ⟨b1, b2, b3⟩ := (hb w).1 h
      have hab := integralPoints_mul_mem (D := D) ⟨a1, a2⟩ ⟨b1, b2⟩
      refine ⟨hab.1, hab.2, fun i j => ?_⟩
      rw [Units.val_mul]
      exact cong_mul a1 b1 (fun t => ∃ x ∈ D.nn, t ≤ Valued.v (baseToCompletion w (x : D.F)))
        (fun s t h ⟨x, hx, h'⟩ => ⟨x, hx, h.trans h'⟩) ⟨0, D.nn.zero_mem, zero_le'⟩ a3 b3 i j
    · refine ⟨integralPoints_mul_mem ((ha w).2.1 h).1 ((hb w).2.1 h).1, fun i j hij => ?_⟩
      rw [Units.val_mul]
      exact blk_mul ((ha w).2.1 h).1.1 ((hb w).2.1 h).1.1 _ _ ((ha w).2.1 h).2 ((hb w).2.1 h).2 i j hij
    · refine ⟨integralPoints_mul_mem ((ha w).2.2.1 h).1 ((hb w).2.2.1 h).1, fun i j hij => ?_⟩
      rw [Units.val_mul]
      exact blk_mul ((ha w).2.2.1 h).1.1 ((hb w).2.2.1 h).1.1 _ _ ((ha w).2.2.1 h).2 ((hb w).2.2.1 h).2 i j hij

def Hint (D : Datum B) : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := {g | ∀ w, atW D w g ∈ IntegralGeneralLinear₃ D w}
  one_mem' w := by rw [map_one]; exact integralPoints_one_mem w
  mul_mem' ha hb w := by rw [map_mul]; exact integralPoints_mul_mem (ha w) (hb w)
  inv_mem' {a} ha w := by rw [map_inv]; exact ⟨(ha w).2, by rw [inv_inv]; exact (ha w).1⟩

theorem main (D : Datum B) (n c : ℕ) : (LevelSubgroup D n c : Set (FiniteAdelicGL₁₁ D)) = LevelSubgroupConditions D n c ∧
    IsOpen (LevelSubgroup D n c : Set (FiniteAdelicGL₁₁ D)) ∧ IsCompact (LevelSubgroup D n c : Set (FiniteAdelicGL₁₁ D)) := by
  have := finiteAdeleRing_t2Space (K := D.K)
  let O : ∀ w : RamanujanSelberg.Pl D.K, Set (w.adicCompletion D.K) := fun w => {y | Valued.v y ≤ 1}
  have hOc : ∀ w, IsClopen (O w) := fun w => by simpa [O] using clopen_le w 0
  have hOs : ∀ w, O w ⊆ w.adicCompletionIntegers D.K := fun w y hy =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hy
  have hOf : {w | ¬ (w.adicCompletionIntegers D.K : Set (w.adicCompletion D.K)) ⊆ O w}.Finite :=
    Set.finite_empty.subset fun w hw => hw fun y hy => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hy
  have hY := mat_pi (N := Fin D.N) (fun _ _ => {x : FiniteAdeleRing (𝓞 D.K) D.K | ∀ w, x w ∈ O w})
    (fun _ _ => (finiteAdele_pi_isOpen_and_isCompact O hOc hOs hOf).1) (fun _ _ => (finiteAdele_pi_isOpen_and_isCompact O hOc hOs hOf).2)
  have hP := fun i j => finiteAdele_pi_isOpen_and_isCompact (fun w => LevelEntrySet D n c w i j) (fun w => isClopen_Cset n c w i j)
    (fun w y hy => hOs w hy.1.1.1) ((bad_finite (D := D) n).subset fun w hw => by
      by_contra hb
      refine hw fun y hy => ⟨⟨⟨(HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hy, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
      · exact (hb (in_mono (fun v hv => Or.inl (Or.inl hv.1)) h)).elim
      · exact (hb (in_mono (fun v hv => Or.inl (Or.inr hv)) h)).elim
      · exact (hb (in_mono (fun v hv => Or.inr hv) h)).elim)
  have hX := mat_pi (N := Fin D.N) (fun i j => {x : FiniteAdeleRing (𝓞 D.K) D.K | ∀ w, x w ∈ LevelEntrySet D n c w i j})
    (fun i j => (hP i j).1) (fun i j => (hP i j).2)
  obtain ⟨ho, hc⟩ := gl_pair hX.1 hX.2 hY.1 hY.2
  have e : LevelSubgroupConditions D n c = {u : FiniteAdelicGL₁₁ D | u.val ∈ {m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) |
        ∀ i j, m i j ∈ {x : FiniteAdeleRing (𝓞 D.K) D.K | ∀ w, x w ∈ LevelEntrySet D n c w i j}} ∧
      u⁻¹.val ∈ {m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) |
        ∀ i j, m i j ∈ {x : FiniteAdeleRing (𝓞 D.K) D.K | ∀ w, x w ∈ O w}}} := Set.ext fun g => mem_set n c g
  obtain ⟨-, hH⟩ := gl_pair hY.1 hY.2 hY.1 hY.2
  have eH : (Hint D : Set (FiniteAdelicGL₁₁ D)) = {u : FiniteAdelicGL₁₁ D | u.val ∈ {m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) |
        ∀ i j, m i j ∈ {x : FiniteAdeleRing (𝓞 D.K) D.K | ∀ w, x w ∈ O w}} ∧
      u⁻¹.val ∈ {m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) |
        ∀ i j, m i j ∈ {x : FiniteAdeleRing (𝓞 D.K) D.K | ∀ w, x w ∈ O w}}} := Set.ext fun g =>
    ⟨fun h => ⟨fun i j w => (h w).1 i j, fun i j w => by
        show Valued.v ((g⁻¹.val i j) w) ≤ 1
        rw [← ent']; exact (h w).2 i j⟩,
      fun h w => ⟨fun i j => h.1 i j w, fun i j => by rw [ent']; exact h.2 i j w⟩⟩
  rw [← eH] at hH
  rw [← e] at ho hc
  have hle : (Mon D n c : Set (FiniteAdelicGL₁₁ D)) ⊆ Hint D := fun g hg w =>
    ⟨fun i j => ((mem_set n c g).1 hg).1 i j w |>.1.1.1, fun i j => by rw [ent']; exact ((mem_set n c g).1 hg).2 i j w⟩
  let S : Subgroup (FiniteAdelicGL₁₁ D) :=
    { Mon D n c with inv_mem' := fun hg => inv_mem_of_compact (Hint D) hH (Mon D n c) hc.isClosed hle hg }
  have heq : (LevelSubgroup D n c : Set (FiniteAdelicGL₁₁ D)) = LevelSubgroupConditions D n c := by
    show ((Subgroup.closure (S : Set (FiniteAdelicGL₁₁ D)) : Subgroup (FiniteAdelicGL₁₁ D)) : Set (FiniteAdelicGL₁₁ D)) = S
    rw [Subgroup.closure_eq]
  exact ⟨heq, by rw [heq]; exact ho, by rw [heq]; exact hc⟩

end ArtinGaloisProofs.LevelSubgroupCompactOpen
namespace ArtinGalois.Fam

theorem levelSubgroupOpenCompact_holds {B : Base} : LevelSubgroupOpenCompact (B := B) := fun D n cc _ => ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc

theorem levelSubgroupOpenCompactAllBases_holds : LevelSubgroupOpenCompactAllBases := fun B => levelSubgroupOpenCompact_holds (B := B)

end ArtinGalois.Fam
