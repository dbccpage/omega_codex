import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.FixedConjugates
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.PrimeDegreeStep
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.UnramifiedQuadratic

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Pointwise Classical Matrix
open IsDedekindDomain NumberField ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.CoboundaryFieldConstruction

theorem build (hB : ArtinGalois.BNodes7.H1SurjectsOntoLocalClasses) {p : ℕ} [hpf : Fact p.Prime] {d1 : I1} {d2 : I2 d1}
    {d3 : I3 p d1 d2} {d4 : I4 d3} (d5 : I5 d4) (P6 : Ideal CharactersWithLocalConditions.Zb) [hP6 : P6.IsMaximal] (l6 : ℕ)
    (hl6P : (l6 : CharactersWithLocalConditions.Zb) ∈ P6) (hP6B : ∀ q ∈ insert p d5.T, (q : CharactersWithLocalConditions.Zb) ∉ P6)
    (hnew : New p d5.T d5.T' (d1.L ⊔ d2.k') l6) (hspl : SplitIn (d2.k' ⊔ DworkFamily.St.cyc p) l6)
    (χ : CharactersWithLocalConditions.G → ZMod p) (hχadd : ∀ a b, χ (a * b) = χ a + χ b) (F1χ : CharactersWithLocalConditions.Fld) [FiniteDimensional ℚ F1χ]
    (hχc : ∀ a, ∀ h ∈ CharactersWithLocalConditions.Gal F1χ, χ (a * h) = χ a) (g0 : CharactersWithLocalConditions.G) (hg0I : g0 ∈ CharactersWithLocalConditions.Ine P6) (hg0 : χ g0 ≠ 0)
    (hωD : ∀ g ∈ CharactersWithLocalConditions.Dec P6, d2.ω g = 1) (hkpD : ∀ g ∈ CharactersWithLocalConditions.Dec P6, g ∈ CharactersWithLocalConditions.Gal d2.kp)
    (s : CharactersWithLocalConditions.G) (hs : s ∈ CharactersWithLocalConditions.Gal d2.kp) (hs1 : d2.ω s = -1) : Nonempty (I6 d5) := by
  have hp : p.Prime := hpf.out
  have h7 := d3.ge7
  have hωm : ∀ g h : CharactersWithLocalConditions.G, d2.ω (g * h) = d2.ω g * d2.ω h := ArtinGaloisProofs.DihedralFieldConstruction.ω_mul d2
  have hωv : ∀ g : CharactersWithLocalConditions.G, d2.ω g = 1 ∨ d2.ω g = -1 := ArtinGaloisProofs.DihedralFieldConstruction.ω_val d2
  have hω1 : d2.ω 1 = 1 := ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_one.2 rfl
  have hωne : ∀ g : CharactersWithLocalConditions.G, ((d2.ω g : ℤ) : ZMod p) ≠ 0 := fun g => by
    rcases hωv g with h | h <;> rw [h] <;> simp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hTp : ∀ l ∈ insert p d5.T, l.Prime := fun l hl => by
    rcases Finset.mem_insert.1 hl with rfl | h
    · exact hp
    · exact d5.prime l (Finset.mem_union_left _ h)
  obtain ⟨R, hR1, hR2, hR3⟩ := ArtinGaloisProofs.b1_b21.exists_reps d2.kp (insert p d5.T) hTp
  have hRP6 : ∀ P ∈ R, ¬ LieOverSamePlace d2.kp P6 P := fun P hP h => by
    obtain ⟨-, l, hl, hlP⟩ := hR1 P hP
    exact hP6B l hl (ArtinGaloisProofs.b1_b21.samePl_nat h hlP)
  have hRne : ∀ P ∈ R, P ≠ P6 := fun P hP e => hRP6 P hP (by rw [e]; rfl)
  let ρ : CharactersWithLocalConditions.G → Matrix (Fin 1) (Fin 1) (ZMod p) := fun g => Matrix.of fun _ _ => ((d2.ω g : ℤ) : ZMod p)
  have hρv : ∀ g (v : Fin 1 → ZMod p) i, (ρ g *ᵥ v) i = ((d2.ω g : ℤ) : ZMod p) * v 0 := by
    intro g v i
    simp [ρ, Matrix.mulVec, dotProduct]
  have hρmul : ∀ a ∈ CharactersWithLocalConditions.Gal d2.kp, ∀ b ∈ CharactersWithLocalConditions.Gal d2.kp, ρ (a * b) = ρ a * ρ b := by
    intro a _ b _; ext i j; simp [ρ, Matrix.mul_apply, hωm]
  have hρcont : ∃ F1 : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ F1 ∧ ∀ h ∈ CharactersWithLocalConditions.Gal F1 ⊓ CharactersWithLocalConditions.Gal d2.kp, ρ h = 1 := by
    refine ⟨sqrtF (d2.l1 : ℚ), inferInstance, fun h hh => ?_⟩
    have e : d2.ω h = 1 :=
      ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_one.2 (ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt.1 (Subgroup.mem_inf.1 hh).1)
    ext i j; fin_cases i; fin_cases j; simp [ρ, e]
  have hcop : Nat.Coprime (Nat.card (ρ '' (CharactersWithLocalConditions.Gal d2.kp : Set CharactersWithLocalConditions.G))) p := by
    set M1 : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ => 1
    set Mm : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ => -1
    have hsub : ρ '' (CharactersWithLocalConditions.Gal d2.kp : Set CharactersWithLocalConditions.G) ⊆ {M1, Mm} := by
      rintro _ ⟨g, -, rfl⟩
      rcases hωv g with h | h
      · left; ext i j; simp [ρ, M1, h]
      · right; ext i j; simp [ρ, Mm, h]
    have hfin : (ρ '' (CharactersWithLocalConditions.Gal d2.kp : Set CharactersWithLocalConditions.G)).Finite := (Set.toFinite _).subset hsub
    have hle : (ρ '' (CharactersWithLocalConditions.Gal d2.kp : Set CharactersWithLocalConditions.G)).ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
    have hpos : 0 < (ρ '' (CharactersWithLocalConditions.Gal d2.kp : Set CharactersWithLocalConditions.G)).ncard :=
      (Set.ncard_pos hfin).2 ⟨ρ 1, 1, (CharactersWithLocalConditions.Gal d2.kp).one_mem, rfl⟩
    rw [Nat.card_coe_set_eq]
    obtain ⟨n, hn⟩ : ∃ n, (ρ '' (CharactersWithLocalConditions.Gal d2.kp : Set CharactersWithLocalConditions.G)).ncard = n := ⟨_, rfl⟩
    rw [hn] at hle hpos ⊢
    interval_cases n
    · exact Nat.coprime_one_left p
    · exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  let Z : Finset PlaceOfAlgebraicClosure := insert (Sum.inl P6) (R.image Sum.inl)
  let cv : PlaceOfAlgebraicClosure → CharactersWithLocalConditions.G → Fin 1 → ZMod p := fun v g _ => if v = Sum.inl P6 then χ g else 0
  have hZmax : ∀ v ∈ Z, ∀ P, v = Sum.inl P → P.IsMaximal := by
    intro v hv P e
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [Sum.inl.injEq] at e; subst e; exact hP6
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hv
      rw [Sum.inl.injEq] at e; subst e; exact (hR1 P' hP').1
  have hZd : ∀ v ∈ Z, ∀ v' ∈ Z, IsSamePlace d2.kp v v' → v = v' := by
    intro v hv v' hv' h
    rcases Finset.mem_insert.1 hv with rfl | hv <;> rcases Finset.mem_insert.1 hv' with rfl | hv'
    · rfl
    · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hv'
      have h' : LieOverSamePlace d2.kp P6 P' := h
      exact absurd h' (hRP6 P' hP')
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv
      have h' : LieOverSamePlace d2.kp P P6 := h
      exact absurd h'.symm (hRP6 P hP)
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hv'
      rw [hR2 P hP P' hP' h]
  have hZc : ∀ v ∈ Z, IsContinuousOneCocycle ρ (DecompositionGroupAt₂ d2.kp v) (cv v) := by
    intro v _
    by_cases e : v = Sum.inl P6
    · subst e
      have hcv : cv (Sum.inl P6) = fun g _ => χ g := by funext g i; simp [cv]
      rw [hcv]
      change IsContinuousOneCocycle ρ (CharactersWithLocalConditions.Dec P6 ⊓ CharactersWithLocalConditions.Gal d2.kp) _
      refine ⟨fun a ha b _ => funext fun i => ?_, F1χ, inferInstance,
        fun a _ h hh => funext fun _ => hχc a h (Subgroup.mem_inf.1 hh).2⟩
      rw [Pi.add_apply, hρv]; dsimp only
      rw [hχadd, hωD a (Subgroup.mem_inf.1 ha).1]; simp
    · have hcv : cv v = fun _ _ => 0 := by funext g i; simp [cv, e]
      rw [hcv]
      exact ⟨fun a _ b _ => funext fun i => by rw [Pi.add_apply, hρv]; simp, ⊥, inferInstance, fun _ _ _ _ => rfl⟩
  obtain ⟨c', ⟨hc'1, F1c, fF1c, hc'2⟩, hcoh⟩ :=
    hB d2.kp inferInstance p hp 1 ρ hρmul hρcont hcop Z cv hZmax hZd hZc
  haveI := fF1c
  set c : CharactersWithLocalConditions.G → ZMod p := fun g => c' g 0 with hcdef
  have hcoc : ∀ a ∈ CharactersWithLocalConditions.Gal d2.kp, ∀ b ∈ CharactersWithLocalConditions.Gal d2.kp,
      c (a * b) = c a + ((d2.ω a : ℤ) : ZMod p) * c b := by
    intro a ha b hb
    have := congrFun (hc'1 a ha b hb) 0
    rw [Pi.add_apply, hρv] at this
    exact this
  have hc1 : c 1 = 0 := by
    have := hcoc 1 (CharactersWithLocalConditions.Gal d2.kp).one_mem 1 (CharactersWithLocalConditions.Gal d2.kp).one_mem
    rw [mul_one, hω1] at this; push_cast at this
    linear_combination -this
  have hcont : ∀ a ∈ CharactersWithLocalConditions.Gal d2.kp, ∀ h ∈ CharactersWithLocalConditions.Gal (d2.kp ⊔ F1c), c (a * h) = c a := by
    intro a ha h hh
    rw [CharactersWithLocalConditions.Gal_sup] at hh
    exact congrFun (hc'2 a ha h (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1, (Subgroup.mem_inf.1 hh).2⟩)) 0
  have hcoh6 : ∀ a ∈ CharactersWithLocalConditions.Dec P6, c a = χ a := by
    intro a ha
    obtain ⟨m, hm⟩ := hcoh (Sum.inl P6) (Finset.mem_insert_self _ _)
    have := congrFun (hm a (Subgroup.mem_inf.2 ⟨ha, hkpD a ha⟩)) 0
    rw [Pi.sub_apply, Pi.sub_apply, hρv, hωD a ha] at this
    have e : cv (Sum.inl P6) a 0 = χ a := by simp [cv]
    rw [e] at this
    show c' a 0 = χ a
    push_cast at this
    linear_combination this
  have htriv : ∀ l, (l ∈ d5.T ∨ l = p) → ∀ P, Over l P → ∃ m : ZMod p,
      ∀ g ∈ CharactersWithLocalConditions.Dec P ⊓ CharactersWithLocalConditions.Gal d2.kp, c g = ((d2.ω g : ℤ) : ZMod p) * m - m := by
    intro l hl P hP
    have hl' : l ∈ insert p d5.T := by
      rcases hl with h | rfl
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert_self _ _
    obtain ⟨P', hP'R, hsame⟩ := hR3 P hP.1 ⟨l, hl', hP.2⟩
    haveI := hP.1.isPrime
    haveI := (hR1 P' hP'R).1.isPrime
    obtain ⟨σ, hσ, e⟩ := CharactersWithLocalConditions.trans_primes d2.kp P' P hsame.symm
    obtain ⟨m, hm⟩ := hcoh (Sum.inl P') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP'R))
    have hne : (Sum.inl P' : PlaceOfAlgebraicClosure) ≠ Sum.inl P6 := fun h => hRne P' hP'R (Sum.inl_injective h)
    have hm' : ∀ a ∈ CharactersWithLocalConditions.Dec P' ⊓ CharactersWithLocalConditions.Gal d2.kp, c a = ((d2.ω a : ℤ) : ZMod p) * m 0 - m 0 := by
      intro a ha
      have := congrFun (hm a ha) 0
      rw [Pi.sub_apply, Pi.sub_apply, hρv] at this
      have e0 : cv (Sum.inl P') a 0 = 0 := by simp [cv, hne]
      rw [e0, sub_zero] at this
      exact this
    refine ⟨((d2.ω σ : ℤ) : ZMod p) * m 0 - c σ, fun g hg => ?_⟩
    have hg' := Subgroup.mem_inf.1 hg
    have h1 : σ⁻¹ * g * σ ∈ CharactersWithLocalConditions.Dec P' := by
      have := hg'.1
      rw [CharactersWithLocalConditions.mem_Dec, e] at this
      rw [CharactersWithLocalConditions.mem_Dec, mul_smul, mul_smul, this, inv_smul_smul]
    have h2 : σ⁻¹ * g * σ ∈ CharactersWithLocalConditions.Gal d2.kp :=
      (CharactersWithLocalConditions.Gal d2.kp).mul_mem ((CharactersWithLocalConditions.Gal d2.kp).mul_mem ((CharactersWithLocalConditions.Gal d2.kp).inv_mem hσ) hg'.2) hσ
    exact conj_cob (CharactersWithLocalConditions.Gal d2.kp) d2.ω c (fun a _ b _ => hωm a b) (fun a _ => hωv a) hcoc hσ hg'.2 (m 0)
      (hm' _ (Subgroup.mem_inf.2 ⟨h1, h2⟩))
  have hg0D : g0 ∈ CharactersWithLocalConditions.Dec P6 := CharactersWithLocalConditions.Ine_le_Dec P6 hg0I
  have hcg0 : c g0 = χ g0 := hcoh6 g0 hg0D
  have hram : ∃ P, Over l6 P ∧ ¬ ∃ m : ZMod p,
      ∀ g ∈ CharactersWithLocalConditions.Ine P ⊓ CharactersWithLocalConditions.Gal d2.kp, c g = ((d2.ω g : ℤ) : ZMod p) * m - m := by
    refine ⟨P6, ⟨hP6, hl6P⟩, fun ⟨m, hm⟩ => hg0 ?_⟩
    have := hm g0 (Subgroup.mem_inf.2 ⟨hg0I, hkpD g0 hg0D⟩)
    rw [hωD g0 hg0D, hcg0] at this
    simpa using this
  have hyp406 := hkpD g0 hg0D
  have hpow : ∀ n : ℕ, g0 ^ n ∈ CharactersWithLocalConditions.Gal d2.kp ∧ d2.ω (g0 ^ n) = 1 ∧ c (g0 ^ n) = n * χ g0 := by
    intro n
    induction n with
    | zero => simp [hω1, hc1]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [pow_succ]
      refine ⟨(CharactersWithLocalConditions.Gal d2.kp).mul_mem h1 hyp406, by rw [hωm, h2, hωD g0 hg0D]; norm_num, ?_⟩
      rw [hcoc _ h1 _ hyp406, h2, h3, hcg0]; push_cast; ring
  have honto : ∀ (a : ZMod p) (e : ℤ), (e = 1 ∨ e = -1) →
      ∃ g ∈ CharactersWithLocalConditions.Gal d2.kp, c g = a ∧ d2.ω g = e := by
    intro a e he
    rcases he with rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := hpow (a / χ g0).val
      refine ⟨_, h1, ?_, h2⟩
      rw [h3, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hg0]
    · obtain ⟨h1, h2, h3⟩ := hpow ((c s - a) / χ g0).val
      refine ⟨s * g0 ^ ((c s - a) / χ g0).val, (CharactersWithLocalConditions.Gal d2.kp).mul_mem hs h1, ?_, ?_⟩
      · rw [hcoc _ hs _ h1, h3, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hg0, hs1]; push_cast; ring
      · rw [hωm, hs1, h2]; norm_num
  have hcinv : ∀ a ∈ CharactersWithLocalConditions.Gal d2.kp, c a = 0 → c a⁻¹ = 0 := by
    intro a ha h0
    have := hcoc a ha a⁻¹ ((CharactersWithLocalConditions.Gal d2.kp).inv_mem ha)
    rw [mul_inv_cancel, hc1, h0, zero_add] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hωne a)
  have hωinv : ∀ a : CharactersWithLocalConditions.G, d2.ω a = 1 → d2.ω a⁻¹ = 1 := by
    intro a h
    have := hωm a a⁻¹
    rw [mul_inv_cancel, hω1, h, one_mul] at this
    exact this.symm
  let H1 : Subgroup CharactersWithLocalConditions.G :=
    { carrier := {g | g ∈ CharactersWithLocalConditions.Gal d2.kp ∧ c g = 0 ∧ d2.ω g = 1}
      mul_mem' := fun {a b} ha hb => ⟨(CharactersWithLocalConditions.Gal d2.kp).mul_mem ha.1 hb.1,
        by rw [hcoc a ha.1 b hb.1, ha.2.1, hb.2.1]; simp, by rw [hωm, ha.2.2, hb.2.2]; norm_num⟩
      one_mem' := ⟨(CharactersWithLocalConditions.Gal d2.kp).one_mem, hc1, hω1⟩
      inv_mem' := fun {a} ha => ⟨(CharactersWithLocalConditions.Gal d2.kp).inv_mem ha.1, hcinv a ha.1 ha.2.1, hωinv a ha.2.2⟩ }
  let H2 : Subgroup CharactersWithLocalConditions.G :=
    { carrier := {g | g ∈ CharactersWithLocalConditions.Gal d2.kp ∧ c g = 0}
      mul_mem' := fun {a b} ha hb => ⟨(CharactersWithLocalConditions.Gal d2.kp).mul_mem ha.1 hb.1,
        by rw [hcoc a ha.1 b hb.1, ha.2, hb.2]; simp⟩
      one_mem' := ⟨(CharactersWithLocalConditions.Gal d2.kp).one_mem, hc1⟩
      inv_mem' := fun {a} ha => ⟨(CharactersWithLocalConditions.Gal d2.kp).inv_mem ha.1, hcinv a ha.1 ha.2⟩ }
  have hopen : ∀ h ∈ CharactersWithLocalConditions.Gal (d2.kp ⊔ F1c), h ∈ CharactersWithLocalConditions.Gal d2.kp ∧ c h = 0 := fun h hh => by
    refine ⟨(Subgroup.mem_inf.1 ((CharactersWithLocalConditions.Gal_sup _ _) ▸ hh)).1, ?_⟩
    have := hcont 1 (CharactersWithLocalConditions.Gal d2.kp).one_mem h hh
    rwa [one_mul, hc1] at this
  have hle1 : CharactersWithLocalConditions.Gal (d2.kp ⊔ F1c ⊔ sqrtF (d2.l1 : ℚ)) ≤ H1 := fun h hh => by
    rw [CharactersWithLocalConditions.Gal_sup] at hh
    obtain ⟨h1, h2⟩ := hopen h (Subgroup.mem_inf.1 hh).1
    exact ⟨h1, h2, ArtinGaloisProofs.DihedralFieldConstruction.quad_eq_one.2 (ArtinGaloisProofs.DihedralFieldConstruction.mem_Gal_sqrt.1 (Subgroup.mem_inf.1 hh).2)⟩
  have hle2 : CharactersWithLocalConditions.Gal (d2.kp ⊔ F1c) ≤ H2 := fun h hh => hopen h hh
  obtain ⟨Mt, hMt⟩ := fix_field H1 _ hle1
  obtain ⟨M, hM⟩ := fix_field H2 _ hle2
  exact ⟨I6.mk l6 hnew hspl c hcoc ⟨_, inferInstance, hcont⟩ htriv hram honto Mt hMt M hM⟩

end ArtinGaloisProofs.CoboundaryFieldConstruction
