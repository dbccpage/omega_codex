import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
section
open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {F E₀ : Fld}

theorem conj_mem_gal_sup_imaginaryQuadratic (hE : ImaginaryQuadratic E₀) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal (F ⊔ E₀)) : s⁻¹ * g * s ∈ Gal (F ⊔ E₀) :=
  mem_Gal_sup.2 ⟨mul_mem (mul_mem (inv_mem hs) (Gal_sup_le_left hg)) hs, hE.conj s (Gal_sup_le_right hg)⟩
theorem rel_two (hF : TR F) (hE : ImaginaryQuadratic E₀) : F.relfinrank (F ⊔ E₀) = 2 := by
  have := fd_sup hF.1 hE.fd
  obtain ⟨s, s1, s2⟩ := exists_cc hF hE
  rw [(relfinrank_eq le_sup_left).1, Subgroup.relIndex, Subgroup.index_eq_two_iff']
  refine ⟨⟨s, s1⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, mem_Gal_sup, Subgroup.coe_mul, mul_mem s1 b.2, b.2, true_and]
  by_cases h : (b : G) ∈ Gal E₀
  · exact .inr ⟨h, fun c => s2 ((mul_mem_cancel_right h).1 c)⟩
  · exact .inl ⟨by simpa using inv_mul_mem_gal_of_imaginaryQuadratic hE (mt (inv_mem_iff).1 s2) h, h⟩
theorem conj_sq {k v c} (h : IsConjAt k v c) : c * c = 1 := by
  obtain ⟨φ, -, h⟩ := h
  ext z; apply φ.injective; simp [h]
theorem eps_c {k v c} (h : IsConjAt k v c) {e : ℤ} (he : Even e) : integralCyclotomicCharacter₂ l c ^ e = 1 := by
  obtain ⟨a, rfl⟩ := he
  rw [zpow_add, ← mul_zpow, ← map_mul, conj_sq h]; simp

theorem exists_crystalline_character_split (h : CMCharacterExistence) (hX : T.Trans l) (hL : T.HodgeTateDeRhamProperties l) (hF : TR F) (hE : ImaginaryQuadratic E₀) {I : Type} [Finite I]
    (P : I → Ideal Zb) (ψ : I → G → (Ol l)ˣ) (e : ℤ) (he : Even e)
    (hm : ∀ i, (P i).IsMaximal ∧ SplitAt (P i) F E₀) (hd : ∀ i i', Same F (P i) (P i') → i = i')
    (hl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ i, Same F (P i) Q)
    (hψ : ∀ i, IsRep (AutomorphyLiftingStatement.loc (F ⊔ E₀) (P i)) (r1 (ψ i)) ∧
      ((l : Zb) ∈ P i → cris 1 l (F ⊔ E₀) (P i) (r1 (ψ i)))) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal (F ⊔ E₀)) (r1 θ) ∧
      (∀ s ∈ Gal F, s ∉ Gal E₀ → ∀ g ∈ Gal (F ⊔ E₀),
        eps l g ^ e * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → cris 1 l (F ⊔ E₀) Q (r1 θ)) ∧
      ∀ i, ∀ g ∈ LocalInertiaGroup (F ⊔ E₀) (P i), θ g = ψ i g := by
  have fd := fd_sup hF.1 hE.fd
  obtain ⟨s, s1, s2⟩ := exists_cc hF hE
  let t : Bool → G := fun b => _root_.cond b s 1
  have t1 : ∀ b, t b ∈ Gal F := fun b => by cases b; exacts [one_mem _, s1]
  let P' : I × Bool → Ideal Zb := fun x => t x.2 • P x.1
  let ψ' : I × Bool → G → (Ol l)ˣ := fun x g =>
    _root_.cond x.2 (integralCyclotomicCharacter₂ l g ^ (-e) * (ψ x.1 (s⁻¹ * g * s))⁻¹) (ψ x.1 g)
  have key : ∀ x y, ∀ g ∈ Gal F, P' y = g • P' x →
      x.1 = y.1 ∧ (t y.2)⁻¹ * g * t x.2 ∈ AutomorphyLiftingStatement.loc (F ⊔ E₀) (P x.1) := fun x y g hg e => by
    have m := mul_mem (mul_mem (inv_mem (t1 y.2)) hg) (t1 x.2)
    have e' : P y.1 = ((t y.2)⁻¹ * g * t x.2) • P x.1 := by
      rw [mul_smul, mul_smul, eq_inv_smul_iff]; exact e
    have i := hd _ _ ⟨_, m, e'⟩
    have d : _ ∈ Dec (P x.1) := e'.symm.trans (by rw [i])
    exact ⟨i, d, mem_Gal_sup.2 ⟨m, (hm _).2 ⟨d, m⟩⟩⟩
  have all : ∀ i, ∀ g ∈ Gal F, ∃ b, Same (F ⊔ E₀) (P' (i, b)) (g • P i) := fun i g hg => by
    by_cases c : g ∈ Gal E₀
    · exact ⟨false, g, mem_Gal_sup.2 ⟨hg, c⟩, by simp [P', t]⟩
    · exact ⟨true, g * s⁻¹, mem_Gal_sup.2 ⟨mul_mem hg (inv_mem s1), by
        simpa using inv_mul_mem_gal_of_imaginaryQuadratic hE (mt inv_mem_iff.1 c) (mt inv_mem_iff.1 s2)⟩, by simp [P', t, mul_smul]⟩
  have cov : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ x, Same (F ⊔ E₀) (P' x) Q := fun Q a b => by
    obtain ⟨i, g, hg, rfl⟩ := hl Q a b
    exact (all i g hg).elim fun b hb => ⟨_, hb⟩
  have rp : ∀ x, TensorProductLifting.IsCh (AutomorphyLiftingStatement.loc (F ⊔ E₀) (P' x)) (ψ' x) := fun ⟨i, b⟩ => by
    cases b
    · simpa [P', t, ψ'] using isRep_rankOne_iff_isWeilCharacter.1 (hψ i).1
    · exact isWeilCharacter_mul (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _) (isWeilCharacter_inv (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 (hψ i).1) s
        (fun g hg => ⟨mem_Dec_smul.1 hg.1, conj_mem_gal_sup_imaginaryQuadratic hE s1 hg.2⟩) fun _ _ => rfl))
  have cr : ∀ x, (l : Zb) ∈ P' x → cris 1 l (F ⊔ E₀) (P' x) (r1 (ψ' x)) := fun ⟨i, b⟩ hb => by
    have := (hψ i).2 (Same.nat (Same.symm ⟨_, t1 b, rfl⟩) hb)
    cases b
    · simpa [P', t, ψ'] using this
    · exact cris_tw hX hL (cris_inv hX hL (cris_conj hX hL this s fd (fun g hg => conj_mem_gal_sup_imaginaryQuadratic hE s1 hg.2)
        fun _ _ => rfl)) _
  obtain ⟨θ, a1, a2, a3⟩ := h l F (F ⊔ E₀) (I × Bool) P' (fun g => integralCyclotomicCharacter₂ l g ^ (-e)) ψ' hF le_sup_left
    (rel_two hF hE) (by have := (isCMField_sup_of_totallyReal_imaginaryQuadratic hF hE).2; have := nf (F ⊔ E₀); infer_instance)
    (fun x => max_smul (hm _).1 _) (fun ⟨i, b⟩ ⟨i', b'⟩ ⟨g, hg, e⟩ => by
      obtain ⟨rfl, c⟩ := key _ _ g (Gal_sup_le_left hg) e
      have c := Gal_sup_le_right c.2
      have hg := Gal_sup_le_right hg
      cases b <;> cases b' <;> simp [t, mul_mem_cancel_left hg, mul_mem_cancel_right hg, s2] at c ⊢) cov
    (fun x g hg => by
      obtain ⟨b, hb⟩ := all x.1 _ (mul_mem hg (t1 x.2))
      exact ⟨_, by simpa only [mul_smul] using hb⟩)
    (isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter _)) (fun x => isRep_rankOne_iff_isWeilCharacter.2 (rp x)) (fun ⟨i, b⟩ ⟨i', b'⟩ g hg hg' e x hx => by
      obtain ⟨rfl, c⟩ := key _ _ g hg e
      have hg' : g ∉ Gal E₀ := fun c => hg' (mem_Gal_sup.2 ⟨hg, c⟩)
      have c' := Gal_sup_le_right c.2
      have x1 : (t b)⁻¹ * x * t b ∈ AutomorphyLiftingStatement.loc (F ⊔ E₀) (P i) :=
        ⟨mem_Dec_smul.1 (Ine_le_Dec _ hx.1), conj_mem_gal_sup_imaginaryQuadratic hE (t1 b) hx.2⟩
      have k := hom_conj (isRep_rankOne_iff_isWeilCharacter.1 (hψ i).1).1 (inv_mem c) x1
      cases b <;> cases b'
      · simp [t, hg'] at c'
      · simp only [t, cond_true, cond_false, ψ'] at k ⊢
        rw [show s⁻¹ * (g * x * g⁻¹) * s = (s⁻¹ * g * 1)⁻¹⁻¹ * (1⁻¹ * x * 1) * (s⁻¹ * g * 1)⁻¹ by group, k]
        simp [mul_comm (ψ i x)]
      · simp only [t, cond_true, cond_false, ψ'] at k ⊢
        rw [← k, show g * x * g⁻¹ = (1⁻¹ * g * s)⁻¹⁻¹ * (s⁻¹ * x * s) * (1⁻¹ * g * s)⁻¹ by group]
        simp
      · exact absurd (by simpa [t, mul_assoc] using hE.conj s⁻¹ c') hg')
    (fun x hx j hj => hL.cris_dR _ _ _ ((cr x hx).2 j hj))
    (fun x g hg => by
      have m := mul_mem (mul_mem (inv_mem (t1 x.2)) hg.2) (t1 x.2)
      have := hE.conj (t x.2)⁻¹ ((hm x.1).2 ⟨mem_Dec_smul.1 (Ine_le_Dec _ hg.1), m⟩)
      exact mem_Gal_sup.2 ⟨hg.2, by simpa [mul_assoc] using this⟩)
    (fun v v' c c' a b => by rw [eps_c a he.neg, eps_c b he.neg])
  refine ⟨θ, a1, fun s hs hs' g hg => ?_, fun Q a b => ?_, fun i g hg => a3 (i, false) g (by simpa [P', t])⟩
  · have := congrArg (fun x => (uq l x : Ql l)) (a2 s hs (fun c => hs' (Gal_sup_le_right c)) g hg)
    simp only [map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter] at this
    rw [this, ← zpow_add₀ (eps_ne g)]; simp
  · obtain ⟨x, g, hg, rfl⟩ := cov Q a b
    have c := isRep_rankOne_iff_isWeilCharacter.1 a1
    exact cris_conj hX hL (crystalline_of_eq_on_inertia hX hL (cr x (Same.nat (Same.symm ⟨g, hg, rfl⟩) b))
      ⟨fun a ha b hb => c.1 a ha.2 b hb.2, c.2.mono fun _ h => h.2⟩ (a3 x)) g fd
      (fun y hy => mul_mem (mul_mem (inv_mem hg) hy.2) hg) fun y hy => (hom_conj c.1 hg hy.2).symm
end WeilDeligneTheory.A
end
end
section
open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting NumberField
noncomputable section
namespace WeilDeligneTheory
open A
theorem exists_character_mul_conj_cyclotomic_pow (h : CMCharacterExistence) {l : ℕ} [Fact l.Prime] (hX : T.Trans l) (hL : T.HodgeTateDeRhamProperties l) {m : ℕ} (hm : 0 < m)
    {F F' E₀ : Fld} {σ : Fin m → G} (T : Finset (Ideal Zb)) (ψ : Ideal Zb → Fin m → G → (Ol l)ˣ) (e : ℤ)
    (he : Even e) (hE : ImaginaryQuadratic E₀) (c : Cyc m F F' E₀ σ)
    (h1 : ∀ P ∈ T, P.IsMaximal ∧ SplitAt P F (F' ⊔ E₀)) (h2 : ∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P')
    (h3 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P)
    (h4 : ∀ P ∈ T, ∀ j, IsRep (AutomorphyLiftingStatement.loc (F ⊔ E₀) P) (r1 (ψ P j)) ∧
      ((l : Zb) ∈ P → cris 1 l (F ⊔ E₀) P (r1 (ψ P j)))) :
    ∃ θ : G → (Ol l)ˣ, IsRep (Gal (F' ⊔ E₀)) (r1 θ) ∧
      (∀ s ∈ Gal F', s ∉ Gal E₀ → ∀ g ∈ Gal (F' ⊔ E₀),
        eps l g ^ e * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → cris 1 l (F' ⊔ E₀) Q (r1 θ)) ∧
      ∀ P ∈ T, ∀ j, ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), θ ((σ j)⁻¹ * g * σ j) = ψ P j g := by
  have fd := fd_sup c.tr.1 hE.fd
  have le : Gal F' ≤ Gal F := Gal_anti c.sol.1
  have s1 : ∀ j, σ j ∈ Gal F := fun j => Gal_sup_le_left (c.mem j)
  have s2 : ∀ j, σ j ∈ Gal E₀ := fun j => Gal_sup_le_right (c.mem j)
  have cj : ∀ j, ∀ g ∈ Gal (F' ⊔ E₀), (σ j)⁻¹⁻¹ * g * (σ j)⁻¹ ∈ Gal (F ⊔ E₀) := fun j g hg =>
    Gal_anti c.le (c.conjugation₂ hE (inv_mem (c.mem j)) hg)
  let P' : T × Fin m → Ideal Zb := fun x => (σ x.2)⁻¹ • x.1.1
  let ψ' : T × Fin m → G → (Ol l)ˣ := fun x g => ψ x.1 x.2 ((σ x.2)⁻¹⁻¹ * g * (σ x.2)⁻¹)
  have b1 : ∀ x, (P' x).IsMaximal ∧ SplitAt (P' x) F' E₀ :=
    (fun x => ⟨A.max_smul (h1 _ x.1.2).1 _, fun g hg => by
      have m := mul_mem (mul_mem (inv_mem (inv_mem (s1 x.2))) (le hg.2)) (inv_mem (s1 x.2))
      have := hE.conj (σ x.2) (Gal_sup_le_right ((h1 _ x.1.2).2 ⟨mem_Dec_smul.1 hg.1, m⟩))
      simpa [mul_assoc] using this⟩)
  have b2 : ∀ x y, Same F' (P' x) (P' y) → x = y :=
    (fun ⟨⟨P, hP⟩, j⟩ ⟨⟨P', hP'⟩, j'⟩ ⟨g, hg, e⟩ => by
      have m := mul_mem (mul_mem (s1 j') (le hg)) (inv_mem (s1 j))
      have e' : P' = (σ j' * g * (σ j)⁻¹) • P := by
        rw [mul_smul, mul_smul, ← inv_smul_eq_iff]; exact e
      obtain rfl := h2 P hP P' hP' ⟨_, m, e'⟩
      have u := (h1 P hP).2 ⟨e'.symm, m⟩
      have g2 : g ∈ Gal E₀ := by
        simpa [mul_mem_cancel_right (s2 j), mul_mem_cancel_right (inv_mem (s2 j)), mul_mem_cancel_left (s2 j')]
          using Gal_sup_le_right u
      obtain rfl := c.mem_iff u (i := j') (j := j) (by simpa [mul_assoc] using mem_Gal_sup.2 ⟨hg, g2⟩)
      rfl)
  have b3 : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∃ x, Same F' (P' x) Q :=
    (fun Q a b => by
      obtain ⟨P, hP, g, hg, rfl⟩ := h3 Q a b
      obtain ⟨s, t1, t2⟩ : ∃ s ∈ Gal F', s⁻¹ * g ∈ Gal E₀ := by
        by_cases x : g ∈ Gal E₀
        · exact ⟨1, one_mem _, by simpa⟩
        · obtain ⟨s, t1, t2⟩ := exists_cc c.tr hE
          exact ⟨s, t1, inv_mul_mem_gal_of_imaginaryQuadratic hE t2 x⟩
      obtain ⟨j, hj⟩ := c.rep hm (inv_mem (mem_Gal_sup.2 ⟨mul_mem (inv_mem (le t1)) hg, t2⟩))
      refine ⟨(⟨P, hP⟩, j), g * σ j, ?_, by simp [P', mul_smul]⟩
      simpa [mul_assoc] using mul_mem t1 (inv_mem (Gal_sup_le_left hj)))
  have b4 : ∀ x, IsRep (AutomorphyLiftingStatement.loc (F' ⊔ E₀) (P' x)) (r1 (ψ' x)) ∧
      ((l : Zb) ∈ P' x → cris 1 l (F' ⊔ E₀) (P' x) (r1 (ψ' x))) :=
    (fun x => ⟨isRep_rankOne_iff_isWeilCharacter.2 (A.isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 (h4 _ x.1.2 x.2).1) _
        (fun g hg => ⟨mem_Dec_smul.1 hg.1, cj _ g hg.2⟩) fun _ _ => rfl),
      fun b => cris_conj hX hL ((h4 _ x.1.2 x.2).2 (Same.nat (Same.symm ⟨_, inv_mem (s1 _), rfl⟩) b)) _ fd
        (fun g hg => cj _ g hg.2) fun _ _ => rfl⟩)
  obtain ⟨θ, a1, a2, a3, a4⟩ := exists_crystalline_character_split h hX hL c.tr hE P' ψ' e he b1 b2 b3 b4
  refine ⟨θ, a1, a2, a3, fun P hP j g hg => ?_⟩
  rw [a4 (⟨P, hP⟩, j) _ ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1), c.conjugation₂ hE (c.mem j)
    ((h1 P hP).2 ⟨Ine_le_Dec _ hg.1, Gal_sup_le_left hg.2⟩)⟩]
  simp [ψ', mul_assoc]

theorem a25 (h : CMCharacterExistence) (hX : ∀ l [Fact l.Prime], T.Trans l) (hL : ∀ l [Fact l.Prime], T.HodgeTateDeRhamProperties l) {m : ℕ}
    (W : World m) (hW : W.cris = cris m) :
    ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] (T : Finset (Ideal Zb))
    (ψ : Ideal Zb → Fin m → G → (Ol l)ˣ), Odd m → TR F → ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ →
    (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F (F' ⊔ E₀)) → (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) →
    (∀ P ∈ T, IsRep (AutomorphyLiftingStatement.loc (F ⊔ E₀) P) (TensorProductLifting.dg (ψ P)) ∧
      ((l : Zb) ∈ P → W.cris l (F ⊔ E₀) P (TensorProductLifting.dg (ψ P)))) →
    ∃ θ, Ch W F' E₀ θ ∧ ∀ P ∈ T, ∀ j, ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), θ ((σ j)⁻¹ * g * σ j) = ψ P j g := by
  intro F F' E₀ σ l _ T ψ hm _ hE c h1 h2 h3 h4
  rw [hW] at h4
  obtain ⟨θ, a1, a2, a3, a4⟩ := exists_character_mul_conj_cyclotomic_pow h (hX l) (hL l) hm.pos T ψ ((m * m - m : ℕ) : ℤ)
    ((Int.even_coe_nat _).2 (by simpa [Nat.mul_sub_one] using Nat.even_mul_pred_self m)) hE c h1 h2 h3
    fun P hP j => ⟨isRep_rankOne_iff_isWeilCharacter.2 (isRep_diagonalCharacters_iff.1 (h4 P hP).1 j), fun b => crystalline_rankOne_of_diagonal (hX l) (hL l) ((h4 P hP).2 b) j⟩
  exact ⟨θ, ⟨isRep_diagonalCharacters_iff.2 fun _ => isRep_rankOne_iff_isWeilCharacter.1 a1, by simpa only [zpow_natCast] using a2, fun P a b =>
    ⟨_, le_rfl, fd_sup c.tr.1 hE.fd, hW ▸ cris_const (hX l) (hL l) (a3 P a b)⟩⟩, a4⟩
theorem cmCharacterExistence_of_classFieldTheory (hc : CFT) : CMCharacterExistence := cmCharacterExistence_of_cft hc
end WeilDeligneTheory
end
end
