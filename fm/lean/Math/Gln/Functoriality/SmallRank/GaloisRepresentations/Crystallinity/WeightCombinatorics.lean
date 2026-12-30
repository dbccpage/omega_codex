import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.BrauerNesbitt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TowerInductionStep

theorem sa_val {n : ℕ} (t : Fin (n + 1)) (i : Fin n) :
    ((t.succAbove i : Fin (n + 1)) : ℕ) = if i.1 < t.1 then i.1 else i.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem card_c {n : ℕ} (t : Fin (n + 1 + 1)) : ({t}ᶜ : Finset (Fin (n + 1 + 1))).card = n + 1 := by
  simp [Finset.card_compl]

theorem emb_c {n : ℕ} (t : Fin (n + 1 + 1)) (h : ({t}ᶜ : Finset (Fin (n + 1 + 1))).card = n + 1) (i : Fin (n + 1)) :
    ({t}ᶜ : Finset (Fin (n + 1 + 1))).orderEmbOfFin h i = t.succAbove i := by
  have := Finset.orderEmbOfFin_unique h (f := t.succAbove) (fun x => by simp [Fin.succAbove_ne]) (Fin.strictMono_succAbove t)
  exact (congrFun this i).symm

theorem sub_c {n : ℕ} (b : Fin (n + 1 + 1) → ℤ) (t : Fin (n + 1 + 1)) (i : Fin (n + 1)) :
    sub b {t}ᶜ (n + 1) i = b (t.succAbove i) + ((n + 1 + 1 : ℕ) - 1 - ((t.succAbove i : Fin _) : ℕ)) - (((n + 1 : ℕ) : ℤ) - 1 - (i : ℕ)) := by
  rw [sub, dif_pos (card_c t), emb_c]

theorem sub_anti {n : ℕ} {b : Fin (n + 1 + 1) → ℤ} (h : Antitone b) (t : Fin (n + 1 + 1)) :
    Antitone (sub b {t}ᶜ (n + 1)) := fun x y hxy => by
  rw [sub_c, sub_c]
  have h1 := h ((Fin.strictMono_succAbove t).monotone hxy)
  have h2 : (x : ℕ) ≤ y := hxy
  have h3 := sa_val t x
  have h4 := sa_val t y
  split_ifs at h3 h4 <;> push_cast <;> omega

theorem gap {n M : ℕ} (a : Fin (n + 1) → ℤ) (ha : Antitone a) (h0 : 0 ≤ a (Fin.last n)) (h1 : a 0 + n ≤ M) (hn : n < M) :
    ∃ (t : ℕ) (g : ℤ), t ≤ n + 1 ∧ 0 ≤ g ∧ g ≤ M ∧ (∀ j : Fin (n + 1), j.1 < t → g < a j + n - j.1) ∧
      ∀ j : Fin (n + 1), t ≤ j.1 → a j + n - j.1 < g := by
  let h : Fin (n + 1) → ℤ := fun j => a j + n - j.1
  have hs : StrictAnti h := fun x y hxy => by
    have := ha hxy.le
    have e : x.1 < y.1 := hxy
    simp only [h]
    omega
  have hb : ∀ j, 0 ≤ h j ∧ h j ≤ M := fun j => by
    have a1 := ha (Fin.le_last j)
    have a2 := ha (Fin.zero_le j)
    have := j.2
    simp only [h]
    omega
  obtain ⟨g, hg⟩ : ∃ g ∈ Finset.Icc (0 : ℤ) M, g ∉ Finset.univ.image h := by
    by_contra c
    push Not at c
    have : (Finset.Icc (0 : ℤ) M).card ≤ (Finset.univ.image h).card := Finset.card_le_card c
    have e : (Finset.univ.image h).card ≤ n + 1 := by simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (n + 1)))) (f := h)
    simp at this
    omega
  have gm := Finset.mem_Icc.1 hg.1
  have gn : ∀ j, h j ≠ g := fun j e => hg.2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let Pd : ℕ → Prop := fun t => n + 1 ≤ t ∨ ∃ c : t < n + 1, h ⟨t, c⟩ < g
  have ex : ∃ t, Pd t := ⟨n + 1, .inl le_rfl⟩
  refine ⟨Nat.find ex, g, ?_, gm.1, gm.2, fun j hj => ?_, fun j hj => ?_⟩
  · exact Nat.find_min' ex (.inl le_rfl)
  · have := Nat.find_min ex hj
    simp only [Pd, not_or, not_exists, not_lt] at this
    exact lt_of_le_of_ne (this.2 j.2) (gn j).symm
  · rcases Nat.find_spec ex with c | ⟨c, e⟩
    · have := j.2
      omega
    · exact lt_of_le_of_lt (hs.antitone (show (⟨Nat.find ex, c⟩ : Fin (n + 1)) ≤ j from hj)) e

theorem fill {n M : ℕ} (a : Fin (n + 1) → ℤ) (ha : Antitone a) (h0 : 0 ≤ a (Fin.last n)) (h1 : a 0 + n ≤ M) (hn : n < M) :
    ∃ (b : Fin (n + 1 + 1) → ℤ) (t : Fin (n + 1 + 1)), Antitone b ∧ 0 ≤ b (Fin.last _) ∧ b 0 + (n + 1 : ℕ) ≤ M ∧
      sub b {t}ᶜ (n + 1) = a := by
  obtain ⟨t, g, ht, g0, gM, lo, hi⟩ := gap a ha h0 h1 hn
  let tt : Fin (n + 1 + 1) := ⟨t, by omega⟩
  let b : Fin (n + 1 + 1) → ℤ := tt.insertNth (g - (n + 1 - t)) fun i =>
    a i + (n - i.1) - (n + 1 - ((tt.succAbove i : Fin _) : ℕ))
  have bs : ∀ i, b (tt.succAbove i) = a i + (n - i.1) - (n + 1 - ((tt.succAbove i : Fin _) : ℕ)) := fun i => by
    simp [b]
  have bt : b tt = g - (n + 1 - t) := by simp [b]
  have hb : ∀ x y : Fin (n + 1 + 1), x < y → b y + (n + 1 - y.1) < b x + (n + 1 - x.1) := fun x y hxy => by
    have hxy' : x.1 < y.1 := hxy
    rcases Fin.eq_self_or_eq_succAbove tt x with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_self_or_eq_succAbove tt y with rfl | ⟨j, rfl⟩
      · omega
      · have s1 := sa_val tt j
        have : (tt : ℕ) = t := rfl
        split_ifs at s1 with c
        · omega
        · have := hi j (by omega)
          rw [bs, bt]
          omega
    · rcases Fin.eq_self_or_eq_succAbove tt y with rfl | ⟨j, rfl⟩
      · have s1 := sa_val tt i
        have : (tt : ℕ) = t := rfl
        split_ifs at s1 with c
        · have := lo i (by omega)
          rw [bs, bt]
          omega
        · omega
      · have s1 := sa_val tt i
        have s2 := sa_val tt j
        have ij : i < j := (Fin.strictMono_succAbove tt).lt_iff_lt.1 hxy
        have ij' : i.1 < j.1 := ij
        have := ha ij.le
        rw [bs, bs]
        split_ifs at s1 s2 <;> omega
  have bn : Antitone b := Fin.antitone_iff_succ_le.2 fun i => by
    have := hb i.castSucc i.succ (Fin.castSucc_lt_succ)
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    push_cast at this
    omega
  have tv : (tt : ℕ) = t := rfl
  refine ⟨b, tt, bn, ?_, ?_, ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove tt (Fin.last _) with e | ⟨i, e⟩
    · have : t = n + 1 := by
        have := congrArg Fin.val e
        simp only [Fin.val_last] at this
        omega
      rw [e, bt]
      omega
    · have s1 := sa_val tt i
      rw [← e] at s1
      simp only [Fin.val_last] at s1
      have hi' := i.2
      have iv : i.1 = n := by split_ifs at s1 <;> omega
      have ie : i = Fin.last n := Fin.ext iv
      have c : ¬ i.1 < tt.1 := by
        intro c
        rw [if_pos c] at s1
        omega
      rw [e, bs, ← e, ie]
      simp only [Fin.val_last]
      push_cast
      omega
  · rcases Fin.eq_self_or_eq_succAbove tt 0 with e | ⟨i, e⟩
    · have : t = 0 := by
        have := congrArg Fin.val e
        simpa [tv] using this.symm
      rw [e, bt]
      push_cast
      omega
    · have s1 := sa_val tt i
      rw [← e] at s1
      simp only [Fin.val_zero] at s1
      have iv : i.1 = 0 := by split_ifs at s1 <;> omega
      have ie : i = 0 := Fin.ext iv
      rw [e, bs, ← e, ie]
      simp only [Fin.val_zero]
      push_cast
      omega
  · funext i
    rw [sub_c, bs]
    push_cast
    ring

theorem sign_eq_one_or_neg_one {E : Type} [Field E] [NumberField E] [IsCMField E] (W : UnitaryTraceComparison.Half E) (μ : AutomorphicRepresentationsGL.Hecke E) (a b : ℕ) :
    UnitaryTraceFormula.centralSignProduct W μ a b = 1 ∨ UnitaryTraceFormula.centralSignProduct W μ a b = -1 := by
  unfold UnitaryTraceFormula.centralSignProduct
  refine finprod_mem_induction (fun z : ℂ => z = 1 ∨ z = -1) (.inl rfl) (fun x y hx hy => ?_) fun w _ => ?_
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · have h : (μ.loc w ((-1) ^ (a * b))) ^ 2 = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, map_one]
    have h' : ((μ.loc w ((-1) ^ (a * b)) : ℂˣ) : ℂ) * (μ.loc w ((-1) ^ (a * b)) : ℂˣ) = 1 := by
      rw [← Units.val_mul, ← sq, h, Units.val_one]
    exact mul_self_eq_one_iff.1 h'

theorem ex_pos {C : Type} [Fintype C] {n M : ℕ} (k₀ : ℕ) (hk : 1 ≤ k₀) (a : C → Fin (n + 1) → ℤ) (I : Set C) (i₀ i₁ : C)
    (h0 : i₀ ∉ I) (h1 : i₁ ∉ I) (hn : n < M)
    (hI : ∀ i ∈ I, Antitone (a i) ∧ 0 ≤ a i (Fin.last n) ∧ a i 0 + n ≤ M) (e : ℂ) (he : e = 1 ∨ e = -1) :
    ∃ (f : C → Fin (n + 1 + 1) → ℤ) (pos : C → Fin (n + 1 + 1)), (∀ i, Antitone (f i)) ∧
      (∀ i ∈ I, sub (f i) {pos i}ᶜ (n + 1) = a i ∧ 0 ≤ f i (Fin.last _) ∧ f i 0 + (n + 1 : ℕ) ≤ M) ∧
      (∀ j, f i₀ j = 0 - ((k₀ : ℤ) - 1) * (j : ℕ)) ∧ (∀ j, f i₁ j = 0 - ((k₀ : ℤ) - 1) * (j : ℕ)) ∧
      e * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1 := by
  have : ∀ i, ∃ (b : Fin (n + 1 + 1) → ℤ) (t : Fin (n + 1 + 1)), Antitone b ∧ (i ∈ I → 0 ≤ b (Fin.last _) ∧
      b 0 + (n + 1 : ℕ) ≤ M ∧ sub b {t}ᶜ (n + 1) = a i) := fun i => by
    by_cases c : i ∈ I
    · obtain ⟨x, y, z⟩ := hI i c
      obtain ⟨b, t, h2, h3, h4, h5⟩ := fill (a i) x y z hn
      exact ⟨b, t, h2, fun _ => ⟨h3, h4, h5⟩⟩
    · exact ⟨0, 0, fun _ _ _ => le_rfl, fun d => (c d).elim⟩
  choose B T hB hB' using this
  let prog : Fin (n + 1 + 1) → ℤ := fun j => 0 - ((k₀ : ℤ) - 1) * (j : ℕ)
  have hp : Antitone prog := fun x y h => by
    have : ((x : ℕ) : ℤ) ≤ (y : ℕ) := by exact_mod_cast h
    have k : (0 : ℤ) ≤ (k₀ : ℤ) - 1 := by omega
    simp only [prog]
    nlinarith
  let f : C → Fin (n + 1 + 1) → ℤ := fun i => if i = i₀ ∨ i = i₁ then prog else if i ∈ I then B i else 0
  let p0 : C → Fin (n + 1 + 1) := fun i => if i ∈ I then T i else 0
  have pm : ∀ s : Finset C, (∏ i ∈ s, (-1 : ℂ) ^ (p0 i : ℕ)) = 1 ∨ (∏ i ∈ s, (-1 : ℂ) ^ (p0 i : ℕ)) = -1 := fun s => by
    refine Finset.prod_induction _ (fun z : ℂ => z = 1 ∨ z = -1) (fun x y hx hy => ?_) (.inl rfl) fun i _ => neg_one_pow_eq_or _ _
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  let T0 : ℂ := ∏ i ∈ Finset.univ.erase i₀, (-1 : ℂ) ^ (p0 i : ℕ)
  let b : Fin (n + 1 + 1) := if e * T0 = 1 then 0 else 1
  let pos : C → Fin (n + 1 + 1) := fun i => if i = i₀ then b else p0 i
  have nI : ∀ i ∈ I, ¬ (i = i₀ ∨ i = i₁) := fun i c d => d.elim (fun e => h0 (e ▸ c)) fun e => h1 (e ▸ c)
  refine ⟨f, pos, fun i => ?_, fun i c => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · simp only [f]
    split_ifs
    exacts [hp, hB i, fun _ _ _ => le_rfl]
  · have e1 : f i = B i := by simp only [f]; rw [if_neg (nI i c), if_pos c]
    have e2 : pos i = T i := by
      have : i ≠ i₀ := fun d => nI i c (.inl d)
      simp only [pos, p0]; rw [if_neg this, if_pos c]
    obtain ⟨x, y, z⟩ := hB' i c
    rw [e1, e2]
    exact ⟨z, x, y⟩
  · exact congrFun (if_pos (.inl rfl) : f i₀ = prog) j
  · exact congrFun (if_pos (.inr rfl) : f i₁ = prog) j
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have e1 : pos i₀ = b := if_pos rfl
    have e2 : ∏ i ∈ Finset.univ.erase i₀, (-1 : ℂ) ^ (pos i : ℕ) = T0 :=
      Finset.prod_congr rfl fun i hi => by
        simp only [pos]
        rw [if_neg (Finset.ne_of_mem_erase hi)]
    rw [e1, e2]
    by_cases c : e * T0 = 1
    · simp only [b]
      rw [if_pos c]
      simpa using c
    · simp only [b]
      rw [if_neg c]
      have hT := pm (Finset.univ.erase i₀)
      have : e * T0 = -1 := by
        rcases he with rfl | rfl <;> rcases hT with h | h <;> simp only [T0, h] at c ⊢ <;> simp at c ⊢
      simp only [Fin.val_one, pow_one]
      linear_combination (-1 : ℂ) * this
end Crystallinity.TowerInductionStep
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace Crystallinity
open PolarisedDeformation
def CrystallineTwistInWeightRange : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π : Cusp K (Fin n)) (R R' : Rep n (Ol l))
  (a : (K →+* ℂ) → Fin n → ℤ) (c b : ℕ), Odd n → 1 < n → IsUnitaryConjSelfDual π → π.Wt a → IsAttachedIntegerExponent π ι (hf n) R → Irr (Gal K) (red R) →
  (∀ τ i, 0 ≤ a τ i + c ∧ a τ i + c + n ≤ b + 1) → (∀ g ∈ Gal K, eps l g ^ c • (gen R' g).val = (gen R g).val) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P → PadicHodge.D.cris n l K P R ∧ TameTaylorWilesSystems.Box n b K P R'
def CrystallineTwistReduction : Prop := Rmf → CrW → CrystallineTwistInWeightRange
end Crystallinity
end
end
section
open scoped Matrix Classical Kronecker
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.WeightCharacterTwist
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def e1 (n : ℕ) : Fin (n * 1) ≃ Fin n := finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin n) (Fin 1))
def up (ρ : LRep l n) : LRep l (n * 1) := fun γ =>
  Units.map (Matrix.reindexAlgEquiv (Ql l) (Ql l) (e1 n).symm).toMonoidHom (ρ γ)
theorem up_val (ρ : LRep l n) (γ) : (up ρ γ).val = (ρ γ).val.submatrix (e1 n) (e1 n) := by
  simp [up, Matrix.reindex_apply]
theorem up_tens {H : Subgroup (Γ l)} {ρ ρ' : LRep l n} {q : LRep l 1}
    (h : ∀ g ∈ H, (ρ' g).val = (q g).val 0 0 • (ρ g).val) :
    ∀ g ∈ H, (up ρ' g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (q g).val) := fun g hg => by
  rw [up_val, h g hg]
  ext a b
  obtain ⟨⟨a1, a2⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b1, b2⟩, rfl⟩ := finProdFinEquiv.surjective b
  fin_cases a2; fin_cases b2
  simp [e1, mul_comm]

variable (hL : T.HodgeTateDeRhamProperties l)
include hL
theorem tw_crys {H : Subgroup (Γ l)} {ρ ρ' : LRep l n} {q : LRep l 1}
    (h : ∀ g ∈ H, (ρ' g).val = (q g).val 0 0 • (ρ g).val) (c : Crys H ρ) (cq : Crys H q) : Crys H ρ' :=
  (UnitarySimilitudeShimura.Cr.CW_reindex (e1 n) (τ := up ρ') (S := Set.univ) (fun g _ => up_val ρ' g)
    ⟨(hL.tens n 1 H ρ q (up ρ') (up_tens h)).1 c cq, fun _ _ _ => trivial⟩).1
theorem tw_wt {H : Subgroup (Γ l)} {ρ ρ' : LRep l n} {q : LRep l 1} {S : Set ℤ}
    (h : ∀ g ∈ H, (ρ' g).val = (q g).val 0 0 • (ρ g).val) (hρ : IsHodgeTateLocal H ρ) (hq : IsHodgeTateLocal H q)
    (cw : PerfectRingCohomology.IsCrystallineWithWeights H ρ' S) (γ M a) (hM : HasHT H ρ γ M) (ha : HasHT H q γ {a}) (x : ℤ) (hx : x ∈ M) : x + a ∈ S := by
  have cw' : PerfectRingCohomology.IsCrystallineWithWeights H (up ρ') S := UnitarySimilitudeShimura.Cr.CW_reindex (e1 n).symm (fun g _ => by
    rw [up_val]; ext a b; simp) cw
  have t := ((hL.tens n 1 H ρ q (up ρ') (up_tens h)).2.2 hρ hq).2 γ M {a} hM ha
  refine cw'.2 γ _ ?_
  rw [← t (x + a), Multiset.count_ne_zero]
  exact Multiset.mem_bind.2 ⟨x, hx, by simp⟩
omit hL

def dl (ρ : LRep l n) : LRep l n := fun g =>
  ⟨(ρ g)⁻¹.valᵀ, (ρ g).valᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

include hL
theorem core {H : Subgroup (Γ l)} {N : ℕ} (hN : 0 < N) {ρ ρ' σ σ' : LRep l N} {q : LRep l 1}
    (cρ : Crys H ρ) (cq : Crys H q) (h1 : ∀ g ∈ H, (ρ' g).val = (q g).val 0 0 • (ρ g).val)
    (h2 : ∀ g ∈ H, (σ' g).val = (q g).val 0 0 • (σ g).val)
    (h3 : ∀ g ∈ H, (σ g).val = ((epsL g ^ (1 - (N : ℤ)) : (Qp l)ˣ) : Qp l) • (dl ρ g).val)
    (w1 : PerfectRingCohomology.IsCrystallineWithWeights H ρ' (Set.Icc 0 (N : ℤ))) (w2 : PerfectRingCohomology.IsCrystallineWithWeights H σ' (Set.Icc 0 (N : ℤ))) :
    PerfectRingCohomology.IsCrystallineWithWeights H ρ (Set.Icc 0 ((N - 1 : ℕ) : ℤ)) := by
  refine ⟨cρ, fun γ i hi => ?_⟩
  have dρ := hL.cris_dR _ _ _ cρ
  have Hρ := hL.hodgeTateOfDeRham _ _ _ dρ
  have Hq := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ cq)
  have dD := hL.dual N H ρ (dl ρ) (fun g _ => rfl)
  have tw := hL.twist N H (dl ρ) σ (1 - (N : ℤ)) h3
  have Hσ := hL.hodgeTateOfDeRham _ _ _ (tw.2.2.1 (dD.2.1 dρ))
  have HD := dD.2.2 Hρ
  obtain ⟨M, -, hM⟩ := Hρ.2 γ
  obtain ⟨Ms, -, hMs⟩ := Hσ.2 γ
  obtain ⟨Mq, cq1, hMq⟩ := Hq.2 γ
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 cq1
  have iM : i ∈ M := by rw [← Multiset.count_ne_zero, hM i]; exact hi
  have jM : (N : ℤ) - 1 - i ∈ Ms := by
    rw [← Multiset.count_ne_zero, hMs, tw.2.2.2 γ, ← HD.2 γ M hM, Multiset.count_ne_zero]
    exact Multiset.mem_map.2 ⟨i, iM, by ring⟩
  have A := tw_wt hL h1 Hρ Hq w1 γ M a hM hMq i iM
  have B := tw_wt hL h2 Hσ Hq w2 γ Ms a hMs hMq _ jM
  simp only [Set.mem_Icc] at A B ⊢
  omega
omit hL

theorem pull_tw {r r' : AutomorphyLiftingStatement.Rep n (Ol l)} {a : G → (Ol l)ˣ} {j : Qb →+* Ql l} {g : Γ l}
    (h : (r' (res j g)).val = (a (res j g) : Ol l) • (r (res j g)).val) :
    (localPullbackRep j r' g).val = (localPullbackRep j (WeilDeligneTheory.r1 a) g).val 0 0 • (localPullbackRep j r g).val := by
  rw [WeilDeligneTheory.A.pullback_rankOne_val]
  ext x y
  simp [localPullbackRep, gen, h, WeilDeligneTheory.A.coe_integralUnit_inclusion]

theorem cwB {r : AutomorphyLiftingStatement.Rep n (Ol l)} {d : ℕ} {k : Fld} {P : Ideal Zb} (h : TameTaylorWilesSystems.Box n d k P r)
    {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) : PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc 0 (d : ℤ)) := by
  obtain ⟨c, M, hM, hw⟩ := h
  refine ⟨c.2 j hj, fun γ i hi => ?_⟩
  rw [← PadicHodge.deRhamWithHodgeTateWeights.ht hM hj γ i, Multiset.count_ne_zero] at hi
  exact hw _ (LarsenPink.Ind.gal hj γ) i hi
end Crystallinity.WeightCharacterTwist

namespace Crystallinity
open WeightCharacterTwist
theorem twBox : TwBox := by
  intro l _ N k _ P r r' s s' ν hP hl hN hr cν hr' hs' hd b1 b2
  have hL := local_admissibility_laws l
  have hX := PadicHodge.trans l
  have locr : PadicHodge.Loc l k P r := UnitarySimilitudeShimura.Cr.loc_of b1.1.1 hr
  have cνi := WeilDeligneTheory.A.cris_inv hX hL cν
  have key : ∀ j, PadicHodge.Ind j P → PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc 0 ((N - 1 : ℕ) : ℤ)) := fun j hj => by
    have w1 := cwB b1 hj
    have w2 := cwB b2 hj
    have cρ : Crys (localGaloisComap j k P) (localPullbackRep j r) := tw_crys hL (ρ := localPullbackRep j r') (q := localPullbackRep j (WeilDeligneTheory.r1 fun g => (ν g)⁻¹))
      (fun g hg => pull_tw (by
        rw [hr' _ (UnitarySimilitudeShimura.Cr.gal_of hg), smul_smul, Units.inv_mul, one_smul])) w1.1 (cνi.2 j hj)
    refine core hL hN cρ (cν.2 j hj) (fun g hg => pull_tw (hr' _ (UnitarySimilitudeShimura.Cr.gal_of hg)))
      (fun g hg => pull_tw (hs' _ (UnitarySimilitudeShimura.Cr.gal_of hg))) (fun g hg => ?_) w1 w2
    have e := hd _ (UnitarySimilitudeShimura.Cr.gal_of hg)
    have u : ((epsL g ^ (1 - (N : ℤ)) : (Qp l)ˣ)) * (epsL g) ^ (N - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add, show 1 - (N : ℤ) + ((N - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    have u' := congrArg Units.val u
    rw [show (dl (localPullbackRep j r) g).val = ((gen r (res j g))⁻¹).valᵀ from rfl, ← e, hX.eps, smul_smul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at u'
    rw [u', one_smul]
    rfl
  obtain ⟨c, M, hM, w⟩ := UnitarySimilitudeShimura.Cr.boxOf locr key
  exact ⟨c, M, hM, fun j _ a ha => w j a ha⟩
end Crystallinity
end
end
section
open scoped Matrix Classical
open Polynomial AutomorphyLiftingStatement CharactersWithLocalConditions UnitaryTraceFormula.HeckePolynomialLimits
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResiduallyMultiplicityFree
section lin
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]
theorem exists_rank_one_projector (y : Matrix n n k) (hs : y.charpoly.Separable) (α : k) (hα : y.charpoly.IsRoot α) :
    ∃ q : k[X], q.eval α = 1 ∧ ∀ x : Matrix n n k, ∃ c : k, aeval y q * x * aeval y q = c • aeval y q := by
  obtain ⟨q₀, hq⟩ := dvd_iff_isRoot.2 hα
  have h0 : q₀.eval α ≠ 0 := by
    intro h
    obtain ⟨q₁, h1⟩ := dvd_iff_isRoot.2 h
    have : (X - C α) * (X - C α) ∣ y.charpoly := ⟨q₁, by rw [hq, h1, mul_assoc]⟩
    exact not_isUnit_X_sub_C α (hs.squarefree _ this)
  refine ⟨C (q₀.eval α)⁻¹ * q₀, by simp [h0], fun x => ?_⟩
  set e := aeval y (C (q₀.eval α)⁻¹ * q₀) with he
  have ye : y * e = α • e := by
    have h1 : aeval y ((X - C α) * (C (q₀.eval α)⁻¹ * q₀)) = 0 := by
      rw [mul_left_comm, ← hq, map_mul, Matrix.aeval_self_charpoly, mul_zero]
    rw [map_mul, ← he, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero] at h1
    rw [h1, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  let f : Module.End k (n → k) := Matrix.toLin' y
  have hfin : Module.finrank k (f.eigenspace α) ≤ 1 :=
    (LinearMap.finrank_eigenspace_le f α).trans (by
      rw [show f.charpoly = y.charpoly from Matrix.charpoly_toLin' y]
      exact rootMultiplicity_le_one_of_separable hs α)
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hfin
  have hE : ∀ w : n → k, e *ᵥ w ∈ f.eigenspace α := fun w => by
    rw [Module.End.mem_eigenspace_iff]
    show Matrix.toLin' y (e *ᵥ w) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ye, Matrix.smul_mulVec]
  obtain ⟨c, hc⟩ := hv ⟨e *ᵥ (x *ᵥ v.1), hE _⟩
  have hc' : c • v.1 = e *ᵥ (x *ᵥ v.1) := congrArg Subtype.val hc
  refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun w => ?_)⟩
  obtain ⟨a, ha⟩ := hv ⟨e *ᵥ w, hE _⟩
  have ha' : a • v.1 = e *ᵥ w := congrArg Subtype.val ha
  simp only [Matrix.toLin'_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ha', Matrix.mulVec_smul, Matrix.mulVec_smul, ← hc',
    Matrix.smul_mulVec, ← ha', smul_comm]
end lin
section alg
variable {k : Type} [Field k] [Infinite k] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
theorem ker_ne (S : Subalgebra k (Matrix n n k × (ι → k))) {s₀ : Matrix n n k × (ι → k)} (h₀ : s₀ ∈ S)
    (hs : s₀.1.charpoly.Separable) (hc : Fintype.card n < Fintype.card ι)
    (hd : ∀ i j, i ≠ j → ∃ s ∈ S, s.2 i ≠ s.2 j) : ∃ i, ∃ z ∈ S, z.1 = 0 ∧ z.2 i ≠ 0 := by
  by_contra h
  push Not at h
  let ψ : ι → (Matrix n n k × (ι → k)) →ₐ[k] k := fun i => (Pi.evalAlgHom k (fun _ => k) i).comp (AlgHom.snd k _ _)
  let π : (Matrix n n k × (ι → k)) →ₐ[k] Matrix n n k := AlgHom.fst k _ _
  have hψ : ∀ (q : k[X]) i, (aeval s₀ q).2 i = q.eval (s₀.2 i) := fun q i => by
    have := aeval_algHom_apply (ψ i) s₀ q
    rw [coe_aeval_eq_eval] at this
    exact this.symm
  have hπ : ∀ q : k[X], (aeval s₀ q).1 = aeval s₀.1 q := fun q => (aeval_algHom_apply π s₀ q).symm
  have hS : ∀ q : k[X], aeval s₀ q ∈ S := fun q => by
    have := aeval_algHom_apply S.val (⟨s₀, h₀⟩ : S) q
    exact (show aeval s₀ q = _ from this) ▸ (aeval (⟨s₀, h₀⟩ : S) q).2
  have root : ∀ i, s₀.1.charpoly.IsRoot (s₀.2 i) := fun i => by
    rw [IsRoot, ← hψ]
    exact h i _ (hS _) (by rw [hπ, Matrix.aeval_self_charpoly])
  have hne : s₀.1.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hcard : (s₀.1.charpoly.roots.toFinset).card < (Finset.univ : Finset ι).card := by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)) hc
    rw [Matrix.charpoly_natDegree_eq_dim]
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun i => s₀.2 i) (fun i _ => by simpa [hne] using root i)
  obtain ⟨q, q1, q2⟩ := exists_rank_one_projector s₀.1 hs _ (root i)
  obtain ⟨s, sS, sne⟩ := hd i j hij
  obtain ⟨c, hc'⟩ := q2 s.1
  let E := aeval s₀ q
  have eS : E ∈ S := hS q
  have key : ∀ t, s₀.2 t = s₀.2 i → s.2 t = c := fun t ht => by
    have hz := h t (E * s * E - c • E) (sub_mem (mul_mem (mul_mem eS sS) eS) (S.smul_mem eS c)) (by
      show E.1 * s.1 * E.1 - c • E.1 = 0
      rw [hπ, hc', sub_self])
    have e1 : E.2 t = 1 := by rw [hψ, ht, q1]
    have : E.2 t * s.2 t * E.2 t - c * E.2 t = 0 := hz
    rw [e1] at this
    simpa [sub_eq_zero] using this
  exact sne ((key i rfl).trans (key j e.symm).symm)
theorem ex_sep (S : Subalgebra k (Matrix n n k × (ι → k))) {s₀ : Matrix n n k × (ι → k)} (h₀ : s₀ ∈ S)
    (hs : s₀.1.charpoly.Separable) (hc : Fintype.card n < Fintype.card ι)
    (hd : ∀ i j, i ≠ j → ∃ s ∈ S, s.2 i ≠ s.2 j) :
    ∃ i, ∃ s ∈ S, s.1.charpoly.Separable ∧ ¬ s.1.charpoly.IsRoot (s.2 i) := by
  obtain ⟨i, z, zS, z1, z2⟩ := ker_ne S h₀ hs hc hd
  have hne : s₀.1.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset
    ((s₀.1.charpoly.roots.toFinset).image fun t => (t - s₀.2 i) / z.2 i)
  refine ⟨i, s₀ + μ • z, add_mem h₀ (S.smul_mem zS μ), ?_, fun hr => hμ ?_⟩
  · simpa [z1] using hs
  · have e : (s₀ + μ • z).1 = s₀.1 := by simp [z1]
    rw [e] at hr
    refine Finset.mem_image.2 ⟨_, by simpa [hne] using hr, ?_⟩
    simp [z2]
end alg
end ResiduallyMultiplicityFree
end Crystallinity
end
end
section
open scoped Matrix Classical
open Polynomial AutomorphyLiftingStatement CharactersWithLocalConditions UnitaryTraceFormula.HeckePolynomialLimits
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResiduallyMultiplicityFree
variable {l N : ℕ} [Fact l.Prime] {H : Subgroup G}
def ResidualImageSpan (H : Subgroup G) (r : Rep N (Ol l)) : Submodule (kl l) (Matrix (Fin N) (Fin N) (kl l)) :=
  Submodule.span (kl l) ((fun g => (red r g).val) '' H)
theorem isResiduallyMultiplicityFree_iff {r : Rep N (Ol l)} : IsResiduallyMultiplicityFree H r ↔ ∃ x ∈ ResidualImageSpan H r, x.charpoly.Separable := by
  constructor
  · rintro ⟨y, h1, h2⟩
    refine ⟨_, ?_, h2⟩
    exact Finsupp.mem_span_image_iff_linearCombination (kl l) |>.2 ⟨y, Finsupp.mem_supported _ _ |>.2 fun g hg => h1 g hg, rfl⟩
  · rintro ⟨x, h1, h2⟩
    obtain ⟨y, hy, rfl⟩ := Finsupp.mem_span_image_iff_linearCombination (kl l) |>.1 h1
    exact ⟨y, fun g hg => (Finsupp.mem_supported _ _ |>.1 hy) hg, h2⟩
theorem red_hom {n : ℕ} {r : Rep n (Ol l)} (hr : IsHom H r) : IsHom H (red r) := fun a ha b hb => by
  simp only [red, hr a ha b hb, map_mul]
theorem cl1 {r : Rep N (Ol l)} (hr : IsHom H r) (hI : Irr H (red r)) : IsResiduallyMultiplicityFree H r := by
  rw [isResiduallyMultiplicityFree_iff]
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨0, zero_mem _, by simp [Matrix.charpoly, Matrix.det_isEmpty, separable_one]⟩
  · have b := burnside hN (red_hom hr) hI
    let d : Fin N → kl l := fun i => Infinite.natEmbedding (kl l) i
    have hd : Function.Injective d := fun i j e => Fin.ext ((Infinite.natEmbedding (kl l)).injective e)
    refine ⟨Matrix.diagonal d, ?_, ?_⟩
    · show _ ∈ Submodule.span (kl l) _
      rw [b]
      trivial
    · rw [Matrix.charpoly_diagonal]
      exact separable_prod_X_sub_C_iff.2 hd
theorem span_le_of_isTwist {r r' : Rep N (Ol l)} {ν : G → (Ol l)ˣ} (h : IsTw H ν r r') : ResidualImageSpan H r' ≤ ResidualImageSpan H r := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  have : (red r' g).val = IsLocalRing.residue (Ol l) (ν g : Ol l) • (red r g).val := by
    ext i j
    simp [red, h g hg]
  show (red r' g).val ∈ ResidualImageSpan H r
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
theorem tw_inv {r r' : Rep N (Ol l)} {ν : G → (Ol l)ˣ} (h : IsTw H ν r r') : IsTw H ν⁻¹ r' r := fun g hg => by
  rw [h g hg, smul_smul]
  simp
theorem cl2 {r r' : Rep N (Ol l)} {ν : G → (Ol l)ˣ} (h : IsTw H ν r r') : IsResiduallyMultiplicityFree H r ↔ IsResiduallyMultiplicityFree H r' := by
  rw [isResiduallyMultiplicityFree_iff, isResiduallyMultiplicityFree_iff]
  exact ⟨fun ⟨x, a, b⟩ => ⟨x, span_le_of_isTwist (tw_inv h) a, b⟩, fun ⟨x, a, b⟩ => ⟨x, span_le_of_isTwist h a, b⟩⟩
theorem cl3 {r : Rep N (Ol l)} {H' : Subgroup G} (h : ∀ g ∈ H, ∃ g' ∈ H', red r g' = red r g) (hR : IsResiduallyMultiplicityFree H r) :
    IsResiduallyMultiplicityFree H' r := by
  rw [isResiduallyMultiplicityFree_iff] at hR ⊢
  obtain ⟨x, a, b⟩ := hR
  refine ⟨x, (Submodule.span_le.2 ?_ : ResidualImageSpan H r ≤ ResidualImageSpan H' r) a, b⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨g', h1, h2⟩ := h g hg
  exact Submodule.subset_span ⟨g', h1, by simp only [h2]⟩
def v1 (c : Rep 1 (Ol l)) (g : G) : kl l := (red c g).val 0 0
def jointResidualImage (r : Rep N (Ol l)) (c : Fin (N + 1) → Rep 1 (Ol l)) (g : G) : Matrix (Fin N) (Fin N) (kl l) × (Fin (N + 1) → kl l) :=
  ((red r g).val, fun i => v1 (c i) g)
theorem isHom_map_one₇ {n : ℕ} {A : Type} [CommRing A] {τ : Rep n A} (h : IsHom H τ) : τ 1 = 1 := Crystallinity.InterpolationAveraging.hom_one h
theorem jf_map_one {r : Rep N (Ol l)} {c : Fin (N + 1) → Rep 1 (Ol l)} (hr : IsHom H r) (hc : ∀ i, IsHom H (c i)) :
    jointResidualImage r c 1 = 1 := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [jointResidualImage, isHom_map_one₇ (red_hom hr)]
  · simp [jointResidualImage, v1, isHom_map_one₇ (red_hom (hc i))]
theorem jf_map_mul {r : Rep N (Ol l)} {c : Fin (N + 1) → Rep 1 (Ol l)} (hr : IsHom H r) (hc : ∀ i, IsHom H (c i))
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : jointResidualImage r c (a * b) = jointResidualImage r c a * jointResidualImage r c b := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [jointResidualImage, red_hom hr a ha b hb]
  · simp [jointResidualImage, v1, red_hom (hc i) a ha b hb, Matrix.mul_apply]
def jS (r : Rep N (Ol l)) (c : Fin (N + 1) → Rep 1 (Ol l)) (hr : IsHom H r) (hc : ∀ i, IsHom H (c i)) :
    Subalgebra (kl l) (Matrix (Fin N) (Fin N) (kl l) × (Fin (N + 1) → kl l)) :=
  (Submodule.span (kl l) (jointResidualImage r c '' H)).toSubalgebra
    (Submodule.subset_span ⟨1, one_mem _, jf_map_one hr hc⟩) fun x y hx hy => by
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, mul_mem ha hb, jf_map_mul hr hc ha hb⟩
def bl (i : Fin (N + 1)) : (Matrix (Fin N) (Fin N) (kl l) × (Fin (N + 1) → kl l)) →ₗ[kl l]
    Matrix (Fin (N + 1)) (Fin (N + 1)) (kl l) :=
  (Matrix.reindexLinearEquiv (kl l) (kl l) finSumFinEquiv finSumFinEquiv).toLinearMap ∘ₗ
    { toFun := fun s => Matrix.fromBlocks s.1 0 0 (Matrix.diagonal fun _ : Fin 1 => s.2 i)
      map_add' := fun s t => by
        rw [Matrix.fromBlocks_add]
        simp [Matrix.diagonal_add]
      map_smul' := fun a s => by
        rw [RingHom.id_apply, Matrix.fromBlocks_smul]
        simp
        ext p q
        simp [Matrix.diagonal_apply] }
theorem charpoly_bl (i : Fin (N + 1)) (s) : (bl (l := l) i s).charpoly = s.1.charpoly * (X - C (s.2 i)) := by
  show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks s.1 0 0 (Matrix.diagonal fun _ : Fin 1 => s.2 i))).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_diagonal]
  simp
theorem cl4 {r : Rep N (Ol l)} (hr : IsHom H r) (c : Fin (N + 1) → Rep 1 (Ol l)) (hc : ∀ i, IsHom H (c i))
    (hd : ∀ i j, i ≠ j → ∃ g ∈ H, red (c i) g ≠ red (c j) g) (hR : IsResiduallyMultiplicityFree H r) :
    ∃ i, ∀ R : Rep (N + 1) (Ol l), (∀ g ∈ H, (R g).val =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (r g).val 0 0 (c i g).val)) → IsResiduallyMultiplicityFree H R := by
  obtain ⟨x, x1, x2⟩ := isResiduallyMultiplicityFree_iff.1 hR
  let S := jS r c hr hc
  have : x ∈ (Submodule.span (kl l) (jointResidualImage r c '' H)).map (LinearMap.fst (kl l) _ _) := by
    rw [Submodule.map_span, ← Set.image_comp]
    exact x1
  obtain ⟨s₀, h₀, rfl⟩ := this
  obtain ⟨i, s, sS, s1, s2⟩ := ex_sep S (s₀ := s₀) h₀ x2 (by simp) fun i j hij => by
    obtain ⟨g, hg, ne⟩ := hd i j hij
    refine ⟨jointResidualImage r c g, Submodule.subset_span ⟨g, hg, rfl⟩, fun e => ne ?_⟩
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact e
  refine ⟨i, fun R hRb => isResiduallyMultiplicityFree_iff.2 ⟨bl i s, ?_, ?_⟩⟩
  · have : ∀ t ∈ Submodule.span (kl l) (jointResidualImage r c '' H), bl i t ∈ ResidualImageSpan H R := fun t ht => by
      refine (Submodule.span_le (p := (ResidualImageSpan H R).comap (bl i))).2 ?_ ht
      rintro _ ⟨g, hg, rfl⟩
      refine Submodule.subset_span ⟨g, hg, ?_⟩
      show (red R g).val = _
      have e1 : (red R g).val = (R g).val.map (IsLocalRing.residue (Ol l)) := rfl
      rw [e1, hRb g hg]
      have e2 : (c i g).val.map (IsLocalRing.residue (Ol l)) = Matrix.diagonal fun _ : Fin 1 => v1 (c i) g := by
        ext a b
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        rfl
      show _ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (red r g).val 0 0 (Matrix.diagonal fun _ : Fin 1 => v1 (c i) g))
      rw [← e2]
      ext a b
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
      rcases a with a | a <;> rcases b with b | b <;> simp [red]
    exact this s sS
  · rw [charpoly_bl]
    refine Separable.mul s1 (separable_X_sub_C) ?_
    exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (fun h => s2 (dvd_iff_isRoot.1 h))).symm
end ResiduallyMultiplicityFree
end Crystallinity
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero Polynomial
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC Hecke Cusp)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
open UnramifiedReciprocity CMHeckeCharacter ResiduallyMultiplicityFree
theorem residually_multiplicity_free_statement : Rmf := fun l N _ H r hr =>
  ⟨ResiduallyMultiplicityFree.cl1 hr, fun _ _ h => ResiduallyMultiplicityFree.cl2 h, fun _ _ h => ResiduallyMultiplicityFree.cl3 h, fun c hc hd hR => ResiduallyMultiplicityFree.cl4 hr c hc hd hR⟩
theorem existsCharactersOfWeight_holds : ExistsCharactersOfWeight := by
  intro E _ _ hU T a m ha
  obtain ⟨h, hh, hcl⟩ := idele_exp (E := E)
  obtain ⟨v₀, p, hv, hT, pp, hB, pv⟩ := ex_place (E := E) (T ∪ T.image (AutomorphyLiftingStatement.conjPlace E))
    (max (max m h) {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}.ncard)
  have hmp : m < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hB
  have hhp : h < p := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hB
  have hWp : {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}.ncard < p := lt_of_le_of_lt (le_max_right _ _) hB
  obtain ⟨ε₀, e0, _, key₀, _⟩ := sep hv
  have q0 : 0 < (SymplecticTransfer.qv v₀)⁻¹ := inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v₀)
  have q1 : (SymplecticTransfer.qv v₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v₀)
  have h0 : 0 < min ε₀ (((SymplecticTransfer.qv v₀)⁻¹) ^ 2) := lt_min e0 (by positivity)
  have key : ∀ q : Eˣ, fI E (principalIdele₂ E q) ∈ DeepLevelSubgroup v₀ h0 → st q = q := fun q hq =>
    key₀ q ⟨hq.1, lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
  have xn : ‖1 + (SymplecticTransfer.unif v₀).val‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one, SymplecticTransfer.norm_unif]; exact q1.ne'),
      norm_one, SymplecticTransfer.norm_unif]
    exact max_eq_left q1.le
  have x0 : 1 + (SymplecticTransfer.unif v₀).val ≠ 0 := fun e => by simp [e] at xn
  have hy := y_not hv pp pv hh hhp hcl hWp h0 (min_le_right _ _) (Units.mk0 _ x0) rfl xn
  let a₀ : (E →+* ℂ) → ℤ := fun τ => a τ 0
  let b : CP E → ℤ := fun i => a₀ i.1.embedding
  have ea : (fun τ (_ : Fin 1) => a₀ τ) = a := funext fun τ => funext fun i => by rw [Subsingleton.elim i 0]
  have ha₀ : ∀ τ, a₀ (AutomorphicRepresentationsGL.conjugation₂ τ) = -a₀ τ := fun τ => ha τ 0
  obtain ⟨κ, κU, κn, κr⟩ := ex_kap key (MonoidHom.comp (tH b) (MonoidHom.comp (fI E) (principalIdele₂ E))) (fun q => norm_tH _ _) (fun q h => by
    show tH b (fI E (principalIdele₂ E q)) = 1
    rw [show fI E (principalIdele₂ E q) = 1 by rw [divIdeleConj_apply, ideleConj_principal₂, h, div_self'], map_one])
  obtain ⟨κ', κ'H, κ'n, κ'y⟩ := ex_ne _ hy
  have κc := cont_of_open κ _ (isOpen_deepLevelSubgroup v₀ h0) κU
  have c1 : Continuous (tH b * κ) := (tH_cont b).mul κc
  have r1 : ∀ q, (tH b * κ) (fI E (principalIdele₂ E q)) = 1 := fun q => by
    show tH b _ * κ _ = 1
    rw [κr]
    exact mul_inv_cancel _
  have n1 : ∀ x, ‖(((tH b * κ) x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    show ‖((tH b x * κ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, norm_tH, κn, one_mul]
  have i1 : ∀ (i : CP E) (z : ℂˣ), (tH b * κ) (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a₀ i.1.embedding := fun i z => by
    show tH b _ * κ _ = _
    rw [κU _ (fI_mem_UU_of_snd_eq_one rfl h0), mul_one, tH_fin]
  have wT : ∀ w ∈ T, ∀ y : (Fv E w)ˣ, ‖y.val‖ = 1 → fI E (localIdeleEmbedding₂ w y) ∈ DeepLevelSubgroup v₀ h0 := fun w hw y hy' =>
    fI_jI_mem_UU_of_norm_eq_one h0 (fun e : v₀ = w => hT (by rw [e]; exact Finset.mem_union_left _ hw))
      (fun e : v₀ = AutomorphyLiftingStatement.conjPlace E w => hT (by rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))) y hy'
  have mR : ∀ q : Eˣ, fI E (principalIdele₂ E q) ∈ R0 E ⊔ DeepLevelSubgroup v₀ h0 ⊔ Pw E p := fun q =>
    Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨q, rfl⟩)
  have mU : ∀ u ∈ DeepLevelSubgroup v₀ h0, u ∈ R0 E ⊔ DeepLevelSubgroup v₀ h0 ⊔ Pw E p := fun u hu =>
    Subgroup.mem_sup_left (Subgroup.mem_sup_right hu)
  have one : ∀ (l : IdeleGroup₃ E →* ℂˣ), (∀ u ∈ DeepLevelSubgroup v₀ h0, l u = 1) → (∀ q, l (fI E (principalIdele₂ E q)) = 1) → (∀ x, ‖(l x : ℂ)‖ = 1) →
      ∃ (c : Continuous (tH b * κ * l)) (r : ∀ q, (tH b * κ * l) (fI E (principalIdele₂ E q)) = 1),
        Coh a (hk _ c r).cusp ∧ SphIn (hk _ c r).cusp ∧ ∀ w ∈ T, ((hk _ c r).cusp.loc w).Sph := fun l lU lr ln => by
    have lc := cont_of_open l _ (isOpen_deepLevelSubgroup v₀ h0) lU
    have c2 : Continuous (tH b * κ * l) := c1.mul lc
    have r2 : ∀ q, (tH b * κ * l) (fI E (principalIdele₂ E q)) = 1 := fun q => by
      show (tH b * κ) _ * l _ = 1
      rw [r1, lr, one_mul]
    have n2 : ∀ x, ‖(((tH b * κ * l) x : ℂˣ) : ℂ)‖ = 1 := fun x => by
      show ‖(((tH b * κ) x * l x : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, n1, ln, one_mul]
    have i2 : ∀ (i : CP E) (z : ℂˣ), (tH b * κ * l) (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a₀ i.1.embedding := fun i z => by
      show (tH b * κ) _ * l _ = _
      rw [lU _ (fI_mem_UU_of_snd_eq_one rfl h0), mul_one, i1]
    have u2 : ∀ (w : AdelicSymplecticBasics.Pl E) (y : (Fv E w)ˣ), fI E (localIdeleEmbedding₂ w y) ∈ DeepLevelSubgroup v₀ h0 → (hk _ c2 r2).loc w y = 1 := fun w y m =>
      loc_eq_one_of_divIdeleConj_localIdele _ c2 r2 y (by
        show (tH b * κ) _ * l _ = 1
        rw [lU _ m, mul_one]
        show tH b _ * κ _ = 1
        rw [infinityTypeChar_divIdeleConj_localIdele, κU _ m, one_mul])
    have C2 := coh _ c2 r2 a₀ ha₀ n2 i2
    rw [ea] at C2
    exact ⟨c2, r2, C2, fun w h => LocalCoefficients.Lift.sph_of fun y _ => u2 w y (fI_jI_mem_UU_of_cPl_eq_self h0 hv h y),
      fun w hw => LocalCoefficients.Lift.sph_of fun y hy' => u2 w y (wT w hw y hy')⟩
  have κ'c := cont_of_open κ' _ (isOpen_deepLevelSubgroup v₀ h0) fun u hu => κ'H u (mU u hu)
  have κ'r : ∀ q, κ' (fI E (principalIdele₂ E q)) = 1 := fun q => κ'H _ (mR q)
  refine ⟨hk _ c1 r1, hk κ' κ'c κ'r, p, pp, hmp, fun x => ?_, ⟨localIdeleEmbedding₂ v₀ (Units.mk0 _ x0), κ'y⟩, fun i => ?_⟩
  · show κ' (fI E x) ^ p = 1
    rw [← map_pow]
    exact κ'H _ (Subgroup.mem_sup_right ⟨x, rfl⟩)
  · obtain ⟨c, r, C2, S2, T2⟩ := one (κ' ^ i) (fun u hu => by simp [κ'H u (mU u hu)])
      (fun q => by simp [κ'r q]) fun x => by simp [κ'n]
    have e : (hk _ c1 r1).mul ((hk κ' κ'c κ'r).pow i) = hk _ c r := Hecke.ext' fun x => by
      simp only [Hecke.mul, Hecke.pow, MonoidHom.mul_apply, Units.val_mul]
      show (((tH b * κ) (fI E x) : ℂˣ) : ℂ) * (((κ' ^ i) (fI E x) : ℂˣ) : ℂ) =
        (((tH b * κ) (fI E x) * (κ' ^ i) (fI E x) : ℂˣ) : ℂ)
      rw [Units.val_mul]
    rw [e]
    exact ⟨C2, S2, T2⟩
end Crystallinity
end
end
