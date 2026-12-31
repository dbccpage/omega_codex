import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeepDilation.Dilation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeepDilation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinSoluble ArtinSoluble.L
open ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

section
variable (C : Const p) (𝒦 : PField p)

theorem coe_Z (E : PField p) (i : Fin C.N) (d : ℕ) :
    (((1 + (p : IntegerSubring₂ E)) ^ (2 ^ (i.val + 1) * d) : IntegerSubring₂ E) : PadicAlgCl p) = zs C i ^ d := by
  rw [← Subring.subtype_apply, map_pow, map_add, map_one, map_natCast, pow_mul, zs]

theorem norm_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem basePointMarks_ne_zero (hp1 : ‖(p : PadicAlgCl p)‖ < 1) (i : Fin C.N) : basePointMarks C 𝒦 i ≠ 0 := by
  refine pow_ne_zero _ (pow_ne_zero _ fun h => hp1.ne ?_)
  rw [add_eq_zero_iff_neg_eq] at h
  rw [← h, norm_neg, norm_one]

theorem psi_marks (w₁ k : ℕ) {E : PField p} {N : Dom E} (γ : Fin C.N → N) (n : N.Pt) (i : Fin C.N) :
    psiRoots C 𝒦 w₁ (fun i => rootMarks C 𝒦 w₁ k γ i n) i = n.f (γ i) * (p : PadicAlgCl p) ^ (-(k : ℤ)) := by
  have cancel : ∀ (a b : PadicAlgCl p) (d : ℤ), (p : PadicAlgCl p) ^ (-d) * (a * b * (p : PadicAlgCl p) ^ d) = a * b := fun a b d => by
    rw [mul_left_comm, ← zpow_add₀ (NeZero.ne _ : (p : PadicAlgCl p) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
  unfold psiRoots rootMarks
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    subst hi
    have hn : ¬ (Fin.last (2 * C.b)).val + 1 < C.N := Nat.lt_irrefl (2 * C.b + 1)
    rw [if_pos h]; beta_reduce
    rw [dif_neg hn]
    exact cancel _ _ _
  · have hlt : i.val - 1 + 1 < C.N := by omega
    rw [if_neg h]; beta_reduce
    rw [dif_pos hlt]
    have hi : (⟨i.val - 1 + 1, hlt⟩ : Fin C.N) = i := Fin.ext (show i.val - 1 + 1 = i.val by omega)
    rw [hi]
    exact cancel _ _ _

end

theorem uniformizer_mul_maximalIdeal_le {E : PField p} (ϖ : IntegerSubring₂ E) (B : Dom E) : piM ϖ B ≤ IsLocalRing.maximalIdeal B :=
  Ideal.mul_le.2 fun r _ _ hs => Ideal.mul_mem_left _ r hs

omit [Fact p.Prime] in
theorem dvd_cast (R : Type) [CommRing R] {w : ℕ} (h : p ^ 2 ∣ w) : (p : R) ∣ (w : R) := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨(p : R) * (d : R), by push_cast; ring⟩

set_option maxHeartbeats 400000 in
theorem main : ST.splittingComponentDeepDilation (p := p) := by
  intro C 𝒦 _ w₁ V' hV hw I _ E ϖ hcoef hVE N ρN γ k n' hρ hn' hγ hpts
  classical
  obtain ⟨-, -, -, hϖ1, -, hϖ3⟩ := hcoef
  let Z : Fin C.N → IntegerSubring₂ E := fun i => (1 + (p : IntegerSubring₂ E)) ^ (2 ^ (i.val + 1) * (resDeg 𝒦 / 2))
  have hZ : ∀ i, (Z i).1 = basePointMarks C 𝒦 i := fun i => coe_Z C E i _
  have hZdvd : ∀ i, (p : IntegerSubring₂ E) ∣ Z i - 1 := fun i => by
    have := sub_dvd_pow_sub_pow (1 + (p : IntegerSubring₂ E)) 1 (2 ^ (i.val + 1) * (resDeg 𝒦 / 2))
    rwa [add_sub_cancel_left, one_pow] at this
  have hp0 : (p : PadicAlgCl p) ≠ 0 := NeZero.ne _
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := norm_lt
  have hz0 : ∀ i, basePointMarks C 𝒦 i ≠ 0 := basePointMarks_ne_zero C 𝒦 hp1
  let j : Fin C.N → Fin C.N := fun i => if h : i.val + 1 < C.N then ⟨i.val + 1, h⟩ else 0
  let e : Fin C.N → ℤ := fun i => if i.val + 1 < C.N then (resDeg 𝒦 : ℤ) * C.h i
    else (resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w₁ / 2 : ℕ) : ℤ))
  have hroot : ∀ u i (n : N.Pt), rootMarks C 𝒦 w₁ k (γ u) i n =
      n.f (γ u (j i)) * (p : PadicAlgCl p) ^ (-(k : ℤ)) * (p : PadicAlgCl p) ^ (e i) := fun u i n => by
    unfold rootMarks
    simp only [j, e]
    by_cases h : i.val + 1 < C.N
    · rw [dif_pos h, dif_pos h, if_pos h]
    · rw [dif_neg h, dif_neg h, if_neg h]
  have hψ : ∀ u (n : N.Pt) i, psiRoots C 𝒦 w₁ (fun i => rootMarks C 𝒦 w₁ k (γ u) i n) i =
      n.f (γ u i) * (p : PadicAlgCl p) ^ (-(k : ℤ)) := fun u n i => psi_marks C 𝒦 w₁ k (γ u) n i
  let c : Fin C.N → PadicAlgCl p := fun i => (p : PadicAlgCl p) ^ k * ((p : PadicAlgCl p) ^ (-(e i)) * basePointMarks C 𝒦 i)
  have hc : ∀ u i, n'.f (γ u (j i)) = c i := fun u i => by
    by_cases h : i.val + 1 < C.N
    · rw [show j i = ⟨i.val + 1, h⟩ from dif_pos h, hγ]
      simp only [c, e, if_pos h]
      congr 1
    · rw [show j i = 0 from dif_neg h, hγ]
      simp only [c, e, if_neg h]
      congr 1
      unfold psiRoots
      rw [if_pos (show ((0 : Fin C.N) : ℕ) = 0 from rfl), show i = Fin.last (2 * C.b) from Fin.ext (by
        have := i.isLt
        change i.val < 2 * C.b + 1 at this
        change ¬ i.val + 1 < 2 * C.b + 1 at h
        show i.val = 2 * C.b
        omega)]
  have hcE : ∀ i, c i ∈ E := fun i =>
    mul_mem (pow_mem (natCast_mem E p) _) (mul_mem (zpow_mem (natCast_mem E p) _) (hZ i ▸ (Z i).2.1))
  have hc0 : ∀ i, c i ≠ 0 := fun i => mul_ne_zero (pow_ne_zero _ hp0) (mul_ne_zero (zpow_ne_zero _ hp0) (hz0 i))
  choose m hm using fun i => exists_pow_lt_of_lt_one (norm_pos_iff.2 (hc0 i)) hp1
  let M := Finset.univ.sup m
  obtain ⟨B, h, b', hinj, hmap, hb', hK⟩ :=
    exists_dil N n' ((p : IntegerSubring₂ E) ^ (M + 1)) (pow_ne_zero _ fun h => hp0 (by simpa using congrArg Subtype.val h))
  have hlin := hmap.lin
  have hloc := hmap.loc
  have hx : ∀ u i, ∃ x : B, h (γ u (j i)) = algebraMap (IntegerSubring₂ E) B ⟨c i, hcE i, hc u i ▸ n'.le _⟩ * (1 + (p : B) * x) := fun u i => by
    let cI : IntegerSubring₂ E := ⟨c i, hcE i, hc u i ▸ n'.le _⟩
    obtain ⟨t, ht⟩ := hK (γ u (j i)) cI (hc u i)
    obtain ⟨q, hq⟩ : cI ∣ (p : IntegerSubring₂ E) ^ M := DomainFamilyAlgebra.dvd_iff.2 (by
      simp only [SubmonoidClass.coe_pow, SubringClass.coe_natCast, norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg _) hp1.le (Finset.le_sup (Finset.mem_univ i))).trans (hm i).le)
    refine ⟨algebraMap (IntegerSubring₂ E) B q * t, ?_⟩
    rw [eq_add_of_sub_eq ht, pow_succ, hq, map_mul, map_mul, map_natCast]
    ring
  choose x hx using hx
  let zB : I → Fin C.N → B := fun u i => algebraMap (IntegerSubring₂ E) B (Z i) * (1 + (p : B) * x u i)
  have key : ∀ (b : B.Pt) u i,
      b.f (zB u i) = b.f (h (γ u (j i))) * (p : PadicAlgCl p) ^ (-(k : ℤ)) * (p : PadicAlgCl p) ^ (e i) := fun b u i => by
    simp only [zB, hx, map_mul, b.lin, hZ, c, zpow_neg, zpow_natCast]
    have := pow_ne_zero k hp0
    have := zpow_ne_zero (e i) hp0
    field_simp
  have hdz : ∀ u i, (p : B) ∣ zB u i - 1 := fun u i => by
    have h1 : (p : B) ∣ algebraMap (IntegerSubring₂ E) B (Z i - 1) := map_natCast (algebraMap (IntegerSubring₂ E) B) p ▸ map_dvd _ (hZdvd i)
    rw [map_sub, map_one] at h1
    have h2 : zB u i - 1 = (algebraMap (IntegerSubring₂ E) B (Z i) - 1) + (p : B) * (algebraMap (IntegerSubring₂ E) B (Z i) * x u i) := by
      simp only [zB]; ring
    exact h2 ▸ dvd_add h1 (dvd_mul_right _ _)
  have hdρ : ∀ u s a b, (p : B) ∣ ((ρN u s).map h - 1) a b := fun u s a b => by
    have hv : n'.f (ρN u s a b) = (V' s.1).val a b := congrFun (congrFun (congrFun (hn' u) s) a) b
    let v : IntegerSubring₂ E := ⟨(V' s.1).val a b, hVE s a b, hv ▸ n'.le _⟩
    have h1 : (p : IntegerSubring₂ E) ∣ v - (1 : Mat (2 * C.b) (IntegerSubring₂ E)) a b := DomainFamilyAlgebra.dvd_iff.2 (by
      have := hV.one s.1 s.2 a b
      by_cases hab : a = b
      · subst hab; simpa [v] using this
      · simpa [v, Matrix.one_apply_ne hab] using this)
    have h2 : (p : B) ∣ algebraMap (IntegerSubring₂ E) B ((p : IntegerSubring₂ E) ^ (M + 1)) :=
      map_natCast (algebraMap (IntegerSubring₂ E) B) p ▸ map_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero M))
    have h3 := dvd_add (h2.trans (hK (ρN u s a b) v hv)) (map_natCast (algebraMap (IntegerSubring₂ E) B) p ▸ map_dvd (algebraMap (IntegerSubring₂ E) B) h1)
    have h4 : ((ρN u s).map h - 1) a b = (h (ρN u s a b) - algebraMap (IntegerSubring₂ E) B v) +
        algebraMap (IntegerSubring₂ E) B (v - (1 : Mat (2 * C.b) (IntegerSubring₂ E)) a b) := by
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    exact h4 ▸ h3
  have hwp : (p : B) ∣ (w₁ : B) := dvd_cast B hV.wt.2.2
  have hpi : ∀ y : B, (p : B) ∣ y → y ∈ piM ϖ B := fun _ hy => mem_uniformizer_mul_maximalIdeal_of_prime_dvd hϖ1 hϖ3 hy
  have hmax : ∀ y : B, (p : B) ∣ y → y ∈ IsLocalRing.maximalIdeal B := fun y hy => uniformizer_mul_maximalIdeal_le ϖ B (hpi y hy)
  have hzu : ∀ u i, IsUnit (zB u i) := fun u i => by
    by_contra hn
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2
      (by simpa using sub_mem ((IsLocalRing.mem_maximalIdeal _).2 hn) (hmax _ (hdz u i))))
  let pb : B.Pt → N.Pt := fun b =>
    { f := b.f.comp h
      lin := fun a => by rw [RingHom.comp_apply, hlin, b.lin]
      le := fun a => b.le _
      lt := fun a ha => b.lt _ fun hu => ha (hloc.map_nonunit a hu) }
  have hkeyn : ∀ (b : B.Pt) u i, b.f (zB u i) = rootMarks C 𝒦 w₁ k (γ u) i (pb b) := fun b u i => by
    rw [hroot, key]
    rfl
  have hpt : ∀ u (b : B.Pt), pt (fun s => (ρN u s).map h) b = pt (ρN u) (pb b) := fun u b => funext fun s => Matrix.map_map
  refine ⟨B, h, zB, b', hinj, ⟨(IsLocalRing.mem_maximalIdeal _).1 (hmax _ hwp), fun u => IsLift.map (hρ u) h hloc, fun u i => ⟨fun b => (((hzu u i).map b.f).ne_zero), 0, zB u i, fun b => by simp⟩⟩,
    { toIsMap := hmap, w := map_natCast h w₁, rep := fun u s => rfl, mark := ?_ },
    hpi _ hwp, fun u i => hpi _ (hdz u i), fun u s a b => hpi _ (hdρ u s a b), ?_, ?_, ?_⟩
  · intro u i b n hn
    rw [hroot, key, hn]
    rfl
  · intro b
    refine ⟨w₁, map_natCast b.f w₁, hV.wt.1, hV.wt.2.1, fun u => ?_⟩
    rw [hpt]
    refine ⟨(hpts (pb b) u).1, ?_⟩
    rw [show psiRoots C 𝒦 w₁ (fun i => b.f (zB u i)) = fun i => (pb b).f (γ u i) * (p : PadicAlgCl p) ^ (-(k : ℤ)) from
      funext fun i => by simp only [hkeyn]; exact hψ u _ i]
    exact (hpts (pb b) u).2
  · intro u
    rw [← hn' u]
    funext s
    show ((ρN u s).map h).map b'.f = (ρN u s).map n'.f
    rw [Matrix.map_map, ← RingHom.coe_comp, hb']
  · intro u i
    rw [key, ← RingHom.comp_apply, hb', hc u i]
    simp only [c, zpow_neg, zpow_natCast]
    have := pow_ne_zero k hp0
    have := zpow_ne_zero (e i) hp0
    field_simp


end ArtinAllFieldsProofs.DeepDilation
